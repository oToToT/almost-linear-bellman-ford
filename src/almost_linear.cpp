#include "solver_internal.hpp"
#include "ball_radix_queue.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <queue>
#include <stdexcept>
#include <utility>
#include <vector>

namespace albf {
namespace {

using V = Vertex;
using Vertices = std::vector<V>;
using Labels = std::vector<Weight>;
using Adjacency = std::vector<std::vector<std::pair<V, EdgeId>>>;
using HeapEntry = std::pair<Weight, V>;
constexpr V missing = std::numeric_limits<V>::max();

unsigned bits(std::uint64_t x) {
  unsigned n = 0;
  while (x) {
    ++n;
    x >>= 1;
  }
  return n;
}

// Signed two's complement with four unsigned limbs. For at most 64-bit
// indices and weights the scaled path lengths and prices need < 200 bits.
struct Wide {
  std::array<std::uint64_t, 4> limb{};

  Wide() = default;
  explicit Wide(Weight x) {
    limb.fill(x < 0 ? UINT64_MAX : 0);
    limb[0] = static_cast<std::uint64_t>(x);
  }
  bool negative() const { return (limb.back() >> 63) != 0; }
  friend bool operator==(const Wide &a, const Wide &b) { return a.limb == b.limb; }
  friend bool operator<(const Wide &a, const Wide &b) {
    if (a.negative() != b.negative()) return a.negative();
    return std::lexicographical_compare(a.limb.rbegin(), a.limb.rend(),
                                        b.limb.rbegin(), b.limb.rend());
  }
  friend Wide operator+(Wide a, const Wide &b) {
    std::uint64_t carry = 0;
    for (std::size_t i = 0; i < a.limb.size(); ++i) {
      const auto sum = a.limb[i] + b.limb[i];
      const auto total = sum + carry;
      carry = sum < a.limb[i] || total < sum;
      a.limb[i] = total;
    }
    return a;
  }
  friend Wide operator-(Wide a, Wide b) {
    for (auto &word : b.limb) word = ~word;
    return a + b + Wide(1);
  }
  Wide left(unsigned count) const {
    Wide out;
    const unsigned words = count / 64, shift = count % 64;
    for (unsigned i = words; i < 4; ++i) {
      out.limb[i] = limb[i - words] << shift;
      if (shift && i > words) out.limb[i] |= limb[i - words - 1] >> (64 - shift);
    }
    return out;
  }
  Wide floor_shift(unsigned count) const {
    Wide out;
    const auto word = [&](unsigned i) {
      return i < 4 ? limb[i] : (negative() ? UINT64_MAX : UINT64_C(0));
    };
    for (unsigned i = 0; i < 4; ++i) {
      const unsigned j = i + count / 64, shift = count % 64;
      out.limb[i] = word(j) >> shift;
      if (shift) out.limb[i] |= word(j + 1) << (64 - shift);
    }
    return out;
  }
  Weight narrow() const {
    if (*this < Wide(INT64_MIN) || Wide(INT64_MAX) < *this)
      throw std::overflow_error("shortest distance exceeds int64");
    if (!negative()) return static_cast<Weight>(limb[0]);
    return -1 - static_cast<Weight>(~limb[0]);
  }
};

// Build only the reachable component, even for a huge sparse public ID space.
// DFS finish order also supplies one inexpensive candidate for exact distances.
struct Graph {
  std::map<V, V> ids;
  Vertices order;
  std::vector<Edge> edges;
  std::array<Adjacency, 2> adj;
  Graph(const DirectedGraph &input, V source) {
    struct Frame { V vertex; EdgeIdRange row; std::size_t next; };
    ids.emplace(source, 0);
    Vertices names{source};
    std::vector<Frame> stack{{0, input.outgoing_edges(source), 0}};
    while (!stack.empty()) {
      auto &top = stack.back();
      if (top.next == top.row.size()) {
        order.push_back(top.vertex);
        stack.pop_back();
        continue;
      }
      V target = input.edge(top.row.begin()[top.next++]).to;
      if (ids.emplace(target, names.size()).second) {
        const auto v = names.size();
        names.push_back(target);
        stack.push_back({v, input.outgoing_edges(target), 0});
      }
    }
    std::reverse(order.begin(), order.end());
    for (auto &side : adj) side.resize(names.size());
    Vertices last(names.size(), missing);
    for (V u = 0; u < names.size(); ++u) {
      for (auto id : input.outgoing_edges(names[u])) {
        const Edge &e = input.edge(id);
        const V v = ids.at(e.to);
        const auto old = last[v];
        if (old != missing && edges[old].from == u) {
          edges[old].weight = std::min(edges[old].weight, e.weight);
        } else {
          last[v] = edges.size();
          adj[0][u].emplace_back(v, edges.size());
          adj[1][v].emplace_back(u, edges.size());
          edges.push_back({u, v, e.weight});
        }
      }
    }
  }

  std::optional<std::vector<Wide>> ordered_distances(AlmostLinearStats &stats) const {
    std::vector<Wide> labels(order.size());
    std::vector<bool> finite(order.size());
    finite[0] = true;
    for (V u : order) {
      if (!finite[u]) continue;
      for (auto [v, id] : adj[0][u]) {
        ++stats.edge_scans;
        Wide value = labels[u] + Wide(edges[id].weight);
        if (!finite[v] || value < labels[v]) {
          labels[v] = value;
          finite[v] = true;
        }
      }
    }
    for (const auto &e : edges) {
      ++stats.edge_scans;
      if (!finite[e.to] || labels[e.from] + Wide(e.weight) < labels[e.to])
        return std::nullopt;
    }
    return labels;
  }
};

struct NegativeCycle {};
struct Piece { Vertices vertices; bool half = false; };
struct Solved { Vertices vertices; Labels values; };
using Cover = std::vector<Piece>;

// floor(value * numerator / denominator), with numerator <= denominator.
// The denominator depends only on logarithms of the addressable graph size.
std::size_t fraction(std::size_t value, std::size_t numerator, std::size_t denominator) {
  const auto remainder = static_cast<std::uint64_t>(value % denominator);
  return value / denominator * numerator + remainder * numerator / denominator;
}

class Scaling {
  static constexpr std::size_t radius_divisor = 64;
  static constexpr std::size_t growth_divisor = 24;
  static constexpr std::size_t heavy_shell_factor = 384;

  const Graph &g;
  AlmostLinearStats &stats;
  Vertices mass, member, index, seen;
  std::array<Vertices, 2> banned;
  Labels cost, distance;
  detail::BallRadixQueue ball_queue;
  std::size_t region_epoch = 0, ball_epoch = 0, ban_epoch = 0, log_mass, shell_count;
  static std::size_t renew(Vertices &marks, std::size_t &epoch) {
    if (epoch == missing - 1) {
      std::fill(marks.begin(), marks.end(), 0);
      epoch = 0;
    }
    return ++epoch;
  }
  std::size_t region(const Vertices &vertices) {
    const auto t = renew(member, region_epoch);
    for (V i = 0; i < vertices.size(); ++i) {
      member[vertices[i]] = t;
      index[vertices[i]] = i;
    }
    return t;
  }
  std::size_t volume(const Vertices &vs) const {
    std::size_t sum = 0;
    for (V v : vs) sum += mass[v];
    return sum;
  }

  struct Ball {
    std::vector<HeapEntry> points;
    Weight incomplete_at = INT64_MAX;
  };
  // Settle only complete distance layers when comparing a core with its pad.
  Ball ball(V center, int side, std::size_t region_id, std::size_t excluded,
            Weight cap, std::size_t budget) {
    ball_queue.clear();
    const auto t = renew(seen, ball_epoch);
    ball_queue.push({0, center});
    seen[center] = t;
    distance[center] = 0;
    Ball result;
    while (!ball_queue.empty()) {
      const auto [key, v] = ball_queue.pop();
      const auto k = static_cast<Weight>(key);
      if (distance[v] != k) continue;
      if (mass[v] > budget) {
        result.incomplete_at = k;
        break;
      }
      budget -= mass[v];
      result.points.emplace_back(k, v);
      for (auto [u, id] : g.adj[side][v]) {
        ++stats.edge_scans;
        if (member[u] != region_id || banned[side][u] == excluded) continue;
        const Weight next = k + std::max<Weight>(0, cost[id]);
        if (next <= cap && (seen[u] != t || next < distance[u])) {
          seen[u] = t;
          distance[u] = next;
          ball_queue.push({static_cast<std::size_t>(next), u});
        }
      }
    }
    return result;
  }

  struct Shell { Vertices core, pad; };
  static Shell shell(const Ball &ball, std::size_t core, std::size_t pad) {
    Shell s;
    for (std::size_t j = 0; j < pad; ++j) s.pad.push_back(ball.points[j].second);
    s.core.assign(s.pad.begin(), s.pad.begin() + core);
    return s;
  }
  enum class Search { light, heavy, unfinished };
  Search light_shell(const Ball &b, std::size_t d, std::size_t total, Shell &out) const {
    std::size_t i = 0, size = 0;
    for (std::size_t j = 0; j <= shell_count; ++j) {
      const auto core = i, old = size;
      const auto radius = static_cast<Weight>(fraction(d, j, radius_divisor * shell_count));
      if (b.incomplete_at <= radius) return Search::unfinished;
      while (i < b.points.size() && b.points[i].first <= radius)
        size += mass[b.points[i++].second];
      if (j && size - old <= fraction(old, bits(total / old) - 1, growth_divisor * log_mass)) {
        out = shell(b, core, i);
        return Search::light;
      }
      if (size >= (total + 7) / 8) return Search::heavy;
    }
    throw std::logic_error("light ball exceeded its growth bound");
  }
  Shell heavy_shell(V center, int side, std::size_t region_id, std::size_t d,
                    std::size_t total) {
    const auto h = heavy_shell_factor * log_mass;
    auto b = ball(center, side, region_id, missing, static_cast<Weight>(d / (radius_divisor / 2)), total);
    std::size_t i = 0;
    while (i < b.points.size() && b.points[i].first <= static_cast<Weight>(d / radius_divisor)) ++i;
    for (std::size_t j = 1; j <= h; ++j) {
      const auto core = i;
      std::size_t added = 0;
      const auto radius = static_cast<Weight>(fraction(d, h + j, radius_divisor * h));
      while (i < b.points.size() && b.points[i].first <= radius)
        added += mass[b.points[i++].second];
      if (added <= total / h) return shell(b, core, i);
    }
    throw std::logic_error("missing heavy shell");
  }
  // Outgoing cores keep a short path suffix in their pad. Incoming cores keep its prefix.
  Cover split(const Vertices &vs, std::size_t d) {
    // These three marks are live only during this split.
    if (ban_epoch >= missing - 4) {
      for (auto &side : banned) std::fill(side.begin(), side.end(), 0);
      ban_epoch = 0;
    }
    const auto r = region(vs), total = volume(vs), excluded = ++ban_epoch;
    std::array<Cover, 2> pads;
    std::array<std::size_t, 2> removed{};
    for (V center : vs) {
      if (banned[0][center] == excluded || banned[1][center] == excluded) continue;
      std::array<bool, 2> heavy{};
      bool accepted = false;
      for (std::size_t budget = 1; !accepted; budget = std::min(2 * budget, total)) {
        for (int side = 0; side < 2; ++side) {
          if (heavy[side]) continue;
          auto b = ball(center, side, r, excluded, static_cast<Weight>(d / radius_divisor), budget);
          Shell s;
          auto result = light_shell(b, d, total, s);
          if (result == Search::heavy) heavy[side] = true;
          if (result != Search::light) continue;
          for (V v : s.core) banned[side][v] = excluded;
          removed[side] += volume(s.core);
          pads[side].push_back({std::move(s.pad), false});
          if (removed[side] >= (total + 3) / 4) {
            Vertices rest;
            for (V v : vs) if (banned[side][v] != excluded) rest.push_back(v);
            auto &cover = pads[side];
            cover.push_back({std::move(rest), false});
            if (side == 1) std::reverse(cover.begin(), cover.end());
            return std::move(cover);
          }
          accepted = true;
          break;
        }
        if (heavy[0] && heavy[1]) {
          auto out = heavy_shell(center, 0, r, d, total);
          auto in = heavy_shell(center, 1, r, d, total);
          const auto core = ++ban_epoch, pad = ++ban_epoch;
          for (V v : out.core) banned[0][v] = core;
          for (V v : in.pad) banned[1][v] = pad;
          for (V v : in.core) banned[1][v] = core;
          Cover groups(3);
          groups[1].half = true;
          for (V v : out.pad) {
            if (banned[1][v] != core) groups[0].vertices.push_back(v);
            if (banned[1][v] == core || banned[1][v] == pad) groups[1].vertices.push_back(v);
          }
          for (V v : vs) if (banned[0][v] != core) groups[2].vertices.push_back(v);
          return groups;
        }
      }
    }
    throw std::logic_error("light cores cover too little mass");
  }

  Labels merge(const Vertices &vs, const std::vector<Solved> &children, std::size_t bound) {
    ++stats.ordered_merges;
    const auto r = region(vs);
    std::vector<std::vector<std::pair<V, V>>> copies(vs.size()); // (color, copy)
    Vertices original;
    Labels offsets;
    Weight shift = 0;
    for (V color = 0; color < children.size(); ++color) {
      const auto &child = children[color];
      shift += 2 * static_cast<Weight>(child.vertices.size()) + 2;
      for (V i = 0; i < child.vertices.size(); ++i) {
        const V u = index[child.vertices[i]];
        copies[u].emplace_back(color, original.size());
        original.push_back(u);
        offsets.push_back(shift + child.values[i]);
      }
    }
    using Arc = std::pair<V, Weight>;
    // Choosing the largest legal destination color preserves every possible
    // descending continuation. Memberships at both endpoints are sorted.
    std::vector<std::vector<Arc>> down(original.size());
    std::vector<Edge> edges;
    for (V u = 0; u < vs.size(); ++u) {
      for (auto [w, e] : g.adj[0][vs[u]]) {
        ++stats.edge_scans;
        if (member[w] != r) continue;
        const V v = index[w];
        edges.push_back({u, v, cost[e]});
        const auto &heads = copies[v];
        V eligible = 0;
        for (auto [color, from] : copies[u]) {
          while (eligible < heads.size() && heads[eligible].first <= color) ++eligible;
          if (eligible) {
            const V to = heads[eligible - 1].second;
            const Weight length = cost[e] + offsets[from] - offsets[to];
            if (length < 0) throw std::logic_error("infeasible child potential");
            down[from].emplace_back(to, length);
          }
        }
      }
    }
    stats.peak_vertices = std::max(stats.peak_vertices, original.size());
    std::size_t arc_count = 0;
    for (const auto &row : down) arc_count += row.size();
    stats.peak_edges = std::max(stats.peak_edges, arc_count);
    const Weight floor = -2 * static_cast<Weight>(vs.size());
    const Weight low = floor - shift;
    Labels labels(vs.size(), 0), key(original.size());
    // Each closure traverses a descending segment. The synchronous physical
    // sweep can then cross one cut before the next closure.
    for (V round = 0; round <= std::min(bound, vs.size() - 1); ++round) {
      std::vector<Vertices> buckets(static_cast<V>(1 - low));
      for (V i = 0; i < original.size(); ++i) {
        key[i] = labels[original[i]] - offsets[i];
        buckets[static_cast<V>(key[i] - low)].push_back(i);
      }
      for (V i = 0; i < buckets.size(); ++i) {
        const auto level = low + static_cast<Weight>(i);
        auto &bucket = buckets[i];
        while (!bucket.empty()) {
          const V u = bucket.back();
          bucket.pop_back();
          if (key[u] != level) continue;
          for (auto [v, length] : down[u]) {
            ++stats.edge_scans;
            const Weight next = level + length;
            if (next < key[v]) {
              key[v] = next;
              buckets[static_cast<V>(next - low)].push_back(v);
            }
          }
        }
      }
      for (V i = 0; i < key.size(); ++i) {
        auto &out = labels[original[i]];
        out = std::min(out, key[i] + offsets[i]);
        if (out < floor) throw NegativeCycle{};
      }
      Labels next = labels;
      for (const auto &e : edges) {
        ++stats.edge_scans;
        next[e.to] = std::min(next[e.to], labels[e.from] + e.weight);
        if (next[e.to] < floor) throw NegativeCycle{};
      }
      if (next == labels) return labels;
      labels.swap(next);
    }
    throw NegativeCycle{};
  }

  Labels potential(const Vertices &vs, std::size_t d, unsigned depth) {
    ++stats.recursion_calls;
    stats.max_recursion_depth = std::max<std::uint64_t>(stats.max_recursion_depth, depth);
    const auto r = region(vs);
    const auto n = vs.size();
    d = std::min(d, 4 * n);
    Labels labels(n, 0);
    const Weight floor = -2 * static_cast<Weight>(n);
    for (V pass = 0; pass < (n <= 16 ? n : 2); ++pass) {
      bool changed = false;
      for (V i = 0; i < n; ++i) {
        for (auto [v, e] : g.adj[0][vs[i]]) {
          ++stats.edge_scans;
          if (member[v] != r) continue;
          Weight next = labels[i] + cost[e];
          auto &target = labels[index[v]];
          if (next < target) {
            if (next < floor) throw NegativeCycle{};
            target = next;
            changed = true;
          }
        }
      }
      if (!changed) return labels;
    }
    if (n <= 16 || d < 2) throw NegativeCycle{};
    auto cover = split(vs, d);
    std::vector<Solved> children;
    for (auto &piece : cover) {
      if (piece.vertices.empty()) continue;
      auto values = potential(piece.vertices, piece.half ? d / 2 : d, depth + 1);
      children.push_back({std::move(piece.vertices), std::move(values)});
    }
    // A shortest path in a piece of weak diameter d has at most d edges, so
    // its positive part is at most 2d. Each cut costs it d / (64 S), which
    // bounds the cuts by 128 S. See proof/math/Correctness.thy.
    return merge(vs, children, 2 * radius_divisor * shell_count);
  }

public:
  Scaling(const Graph &graph, AlmostLinearStats &statistics)
      : g(graph), stats(statistics), mass(g.order.size()), member(mass.size()),
        index(mass.size()), seen(mass.size()), banned{Vertices(mass.size()), Vertices(mass.size())},
        cost(g.edges.size()), distance(mass.size()), ball_queue(mass.size() / 8) {
    for (V i = 0; i < mass.size(); ++i)
      mass[i] = 1 + g.adj[0][i].size() + g.adj[1][i].size();
    log_mass = std::max(1U, bits(volume(g.order) - 1));
    // For L <= 64 the light search needs at most 25 * L * bits(L-1) shells.
    shell_count = heavy_shell_factor * log_mass;
  }

#ifdef ALBF_TESTING
  Labels merge_for_testing(const Vertices &vertices, const std::vector<Solved> &children) {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    return merge(vertices, children, 0);
  }
#endif

  std::vector<Wide> solve() {
    const V n = mass.size();
    const unsigned shift = bits(n) + 1;
    std::uint64_t negative = 0;
    std::vector<Wide> scaled;
    for (const auto &e : g.edges) {
      scaled.push_back(Wide(e.weight).left(shift));
      if (e.weight < 0)
        negative = std::max(negative, UINT64_C(0) - static_cast<std::uint64_t>(e.weight));
    }
    std::vector<Wide> price(n);
    // Capping keeps local arithmetic small. A simple cycle using a capped
    // edge stays positive even after subtracting one from every edge.
    const Weight limit = static_cast<Weight>(4 * n + 4);
    const unsigned scales = negative ? bits(negative) + shift : 0;
    for (unsigned j = scales; j-- > 0;) {
      ++stats.integer_scales;
      for (auto &p : price) p = p.left(1);
      for (V i = 0; i < cost.size(); ++i) {
        const auto &e = g.edges[i];
        const Wide c = scaled[i].floor_shift(j) + Wide(2) + price[e.from] - price[e.to];
        cost[i] = Wide(limit) < c ? limit : c.narrow();
        if (cost[i] < -2) throw std::logic_error("infeasible bit-scaling potential");
      }
      auto correction = potential(g.order, 4 * n, 0);
      for (V i = 0; i < n; ++i) price[g.order[i]] = price[g.order[i]] + Wide(correction[i]);
    }

    using Entry = std::pair<Wide, V>;
    std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> heap;
    std::vector<Wide> dist(n);
    std::vector<bool> finite(n);
    finite[0] = true;
    heap.emplace(Wide(0), 0);
    while (!heap.empty()) {
      auto [key, u] = heap.top();
      heap.pop();
      if (!(dist[u] == key)) continue;
      for (auto [v, id] : g.adj[0][u]) {
        ++stats.edge_scans;
        const Wide length = scaled[id] + Wide(2) + price[u] - price[v];
        if (length.negative()) throw std::logic_error("negative final reduced cost");
        const Wide next = key + length;
        if (!finite[v] || next < dist[v]) {
          finite[v] = true;
          dist[v] = next;
          heap.emplace(next, v);
        }
      }
    }
    for (V v = 0; v < n; ++v)
      dist[v] = (dist[v] + price[v] - price[0]).floor_shift(shift);
    return dist;
  }
};

} // namespace

#ifdef ALBF_TESTING
namespace detail {
void verify_integer_overlap_for_testing() {
  DirectedGraph input(5);
  for (V i = 0; i < 4; ++i) input.add_edge(i, i + 1, -2);
  Graph graph(input, 0);
  AlmostLinearStats stats;
  Scaling instance(graph, stats);
  // At vertex 1 choosing the lowest possible color strands the path before
  // vertex 2. Its four edges have to fit into a single descending segment.
  std::vector<Solved> children{{{1, 3, 4}, {0, 0, -2}}, {{1, 2, 3}, {0, -2, -4}},
                               {{0, 1, 3}, {0, -2, 0}}};
  if (instance.merge_for_testing(graph.order, children) != Labels{0, -2, -4, -6, -8})
    throw std::runtime_error("overlapping copy graph failed to recover a descending path");
}
} // namespace detail
#endif

static SparseAlmostLinearResult compact_distances(const DirectedGraph &input, Vertex source,
                                                 AlmostLinearStats initial_stats) {
  if (source >= input.vertex_count()) {
    throw std::out_of_range("source vertex is outside the graph");
  }
  static_assert(sizeof(V) <= sizeof(std::uint64_t), "indices must fit in 64 bits");
  Graph graph(input, source);
  SparseAlmostLinearResult result;
  result.stats = initial_stats;
  auto &stats = result.stats;
  stats.peak_vertices = std::max(stats.peak_vertices, graph.ids.size());
  stats.peak_edges = std::max(stats.peak_edges, graph.edges.size());
  auto values = graph.ordered_distances(stats);
  stats.ordered_scan_solved = values.has_value();
  if (!values) {
    try {
      values = Scaling(graph, stats).solve();
    } catch (const NegativeCycle &) {
      result.sssp.status = SsspStatus::reachable_negative_cycle;
      return result;
    }
  }
  result.sssp.distance.reserve(graph.ids.size());
  for (auto [original, compact] : graph.ids)
    result.sssp.distance.push_back({original, (*values)[compact].narrow()});
  return result;
}

SparseAlmostLinearResult
reference::almost_linear_bellman_ford_sparse(const DirectedGraph &input, Vertex source) {
  SparseAlmostLinearResult result;
  if (auto labels = detail::alternating_distances(input, source, result.stats)) {
    const auto reached = std::count_if(labels->begin(), labels->end(), [](const DistanceLabel &label) {
      return label.kind == DistanceKind::finite;
    });
    result.sssp.distance.reserve(reached);
    for (V v = 0; v < labels->size(); ++v) {
      if ((*labels)[v].kind == DistanceKind::finite)
        result.sssp.distance.push_back({v, (*labels)[v].value});
    }
    return result;
  }
  return compact_distances(input, source, result.stats);
}

AlmostLinearResult
detail::dense_from_sparse(const DirectedGraph &graph, Vertex source, AlmostLinearStats stats) {
  auto sparse = compact_distances(graph, source, stats);

  AlmostLinearResult output;
  output.stats = sparse.stats;
  output.stats.peak_vertices =
      std::max(output.stats.peak_vertices, graph.vertex_count());
  output.stats.peak_edges =
      std::max(output.stats.peak_edges, graph.edge_count());
  output.sssp.status = sparse.sssp.status;
  if (sparse.sssp.status == SsspStatus::reachable_negative_cycle) {
    return output;
  }

  output.sssp.distance.assign(
      graph.vertex_count(), DistanceLabel{DistanceKind::unreachable, 0});
  for (const VertexDistance &label : sparse.sssp.distance) {
    output.sssp.distance[label.vertex] =
        DistanceLabel{DistanceKind::finite, label.distance};
  }
  return output;
}

AlmostLinearResult
reference::almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source) {
  AlmostLinearResult result;
  if (auto labels = detail::alternating_distances(graph, source, result.stats)) {
    result.sssp.distance = std::move(*labels);
    return result;
  }
  return detail::dense_from_sparse(graph, source, result.stats);
}

#ifndef ALBF_USE_VERIFIED
AlmostLinearResult almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source) {
  return reference::almost_linear_bellman_ford(graph, source);
}

SparseAlmostLinearResult almost_linear_bellman_ford_sparse(const DirectedGraph &graph,
                                                           Vertex source) {
  return reference::almost_linear_bellman_ford_sparse(graph, source);
}
#endif

} // namespace albf
