#include "solver_internal.hpp"
#include "ball_radix_queue.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <functional>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <queue>
#include <stdexcept>
#include <utility>
#include <vector>

namespace mikan {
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
  // Greatest value at most *this with the specified low bits.
  Wide round_down_residue(std::uint64_t residue, std::uint64_t mask) const {
    Wide excess;
    excess.limb[0] = (limb[0] - residue) & mask;
    return *this - excess;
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

  std::optional<std::vector<Wide>> ordered_distances(SolverStats &stats) const {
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
struct Piece { Vertices vertices; bool half = false; V center = missing; };
struct Solved { Vertices vertices; Labels values; };
using Cover = std::vector<Piece>;

// The constructor of the recursion: the band split of Mikan (Sections 6 and 7 of paper/paper.tex),
// the short local split with the staged fallback, the staged split alone, or
// the experimental deep split, which merges several levels of band cuts at once.
enum class Constructor { band, adaptive, staged, deep };

// floor(value * numerator / denominator), exact whenever numerator times
// denominator fits in a word. Both depend only on logarithms of the graph size.
std::size_t fraction(std::size_t value, std::size_t numerator, std::size_t denominator) {
  const auto remainder = static_cast<std::uint64_t>(value % denominator);
  return value / denominator * numerator + remainder * numerator / denominator;
}

class Scaling {
  static constexpr std::size_t radius_divisor = 64;
  static constexpr std::size_t growth_divisor = 24;
  static constexpr std::size_t heavy_shell_factor = 384;

  const Graph &g;
  SolverStats &stats;
  Vertices mass, member, index, seen;
  std::array<Vertices, 2> banned;
  Labels cost, distance;
  unsigned cutoff;
  Constructor constructor;
  struct NoThinShell {};
  std::optional<detail::BallRadixQueue> outer_queue;
  std::vector<unsigned> bit_lengths;
  detail::BallRadixQueue ball_queue;
  std::size_t region_epoch = 0, ball_epoch = 0, ban_epoch = 0, log_mass, shell_count;
  // Parameters of Mikan (paper/paper.tex, Sections 6 and 7): the deficit scale L, the band width G
  // in shells, and the numbers N and H of blocks of 4G shells in the light and
  // in the thin heavy search. The light radii use S = 4GN shells up to d/64.
  std::size_t band_L = 0, band_G = 0, band_N = 0, band_H = 0;
  // A block may grow by the fraction deficit * G / band_unit of its start
  // mass, and a shell by half of that per shell. The unit is 12L.
  std::size_t band_unit = 0;
  // Parameters of the deep split: the residual is divided until its leaves hold
  // at most the fraction 2^-deep_bits of the mass, and a wide cut around a
  // stored center tests deep_N blocks. Zero bits select Mikan's split.
  unsigned deep_bits = 0;
  // A call below this mass uses Mikan's split: x^4, or 4^deep_bits in tests.
  std::size_t deep_floor = 0;
  std::size_t deep_N = 0;
  Vertices band_mark, band_rank, leaf_mark;
  std::size_t band_epoch = 0, leaf_epoch = 0, merge_rounds = 0;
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
    auto &queue = static_cast<V>(cap) <= mass.size() / 8 ? ball_queue : *outer_queue;
    queue.clear();
    const auto t = renew(seen, ball_epoch);
    queue.push({0, center});
    seen[center] = t;
    distance[center] = 0;
    Ball result;
    while (!queue.empty()) {
      const auto [key, v] = queue.pop();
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
          queue.push({static_cast<std::size_t>(next), u});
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
  Search light_shell(const Ball &b, std::size_t d, std::size_t total, Shell &out, std::size_t shells) const {
    std::size_t i = 0, size = 0;
    for (std::size_t j = 0; j <= shells; ++j) {
      const auto core = i, old = size;
      const auto radius = static_cast<Weight>(fraction(d, j, radius_divisor * shells));
      if (b.incomplete_at <= radius) return Search::unfinished;
      while (i < b.points.size() && b.points[i].first <= radius)
        size += mass[b.points[i++].second];
      const auto ratio = old ? total / old : 0;
      const unsigned digits = bit_lengths.empty() ? bits(ratio) : bit_lengths[ratio];
      if (j && size - old <= fraction(old, digits - 1, growth_divisor * log_mass)) {
        out = shell(b, core, i);
        return Search::light;
      }
      if (size >= (total + 7) / 8) return Search::heavy;
    }
    throw NoThinShell{};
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
  void reserve_ban_marks() {
    if (ban_epoch >= missing - 4) {
      for (auto &side : banned) std::fill(side.begin(), side.end(), 0);
      ban_epoch = 0;
    }
  }
  Cover heavy_cover(const Vertices &vs, const Shell &out, const Shell &in, V center) {
    reserve_ban_marks();
    const auto core = ++ban_epoch, pad = ++ban_epoch;
    for (V v : out.core) banned[0][v] = core;
    for (V v : in.pad) banned[1][v] = pad;
    for (V v : in.core) banned[1][v] = core;
    Cover groups(3);
    groups[1].half = true;
    groups[1].center = center;
    for (V v : out.pad) {
      if (banned[1][v] != core) groups[0].vertices.push_back(v);
      if (banned[1][v] == core || banned[1][v] == pad) groups[1].vertices.push_back(v);
    }
    for (V v : vs) if (banned[0][v] != core) groups[2].vertices.push_back(v);
    return groups;
  }
  // Outgoing cores keep a short path suffix in their pad. Incoming cores keep its prefix.
  Cover split(const Vertices &vs, std::size_t d, std::size_t shells) {
    reserve_ban_marks();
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
          auto result = light_shell(b, d, total, s, shells);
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
          return heavy_cover(vs, out, in, center);
        }
      }
    }
    throw std::logic_error("light cores cover too little mass");
  }

  // `ascent` is the caller's lower bound on the positive cost that a walk
  // pays between two forced ascents. It justifies `bound`. Test builds check it.
  Labels merge(const Vertices &vs, const std::vector<Solved> &children, std::size_t bound,
               [[maybe_unused]] Weight ascent = 0) {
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
#ifdef MIKAN_TESTING
    // The same arcs with the positive parts of the costs, and `missing` as
    // the head where a walk of that color is forced to ascend.
    std::vector<std::vector<Arc>> walk(ascent > 1 ? original.size() : 0);
#endif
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
#ifdef MIKAN_TESTING
          if (ascent > 1)
            walk[from].emplace_back(eligible ? heads[eligible - 1].second : missing,
                                    std::max<Weight>(0, cost[e]));
#endif
        }
      }
    }
#ifdef MIKAN_TESTING
    if (ascent > 1) {
      // A descent starts in the highest color of its first vertex.
      std::vector<Weight> paid(original.size(), std::numeric_limits<Weight>::max());
      std::priority_queue<HeapEntry, std::vector<HeapEntry>, std::greater<HeapEntry>> heap;
      for (const auto &list : copies) {
        if (list.empty()) throw std::logic_error("a merge does not cover its piece");
        paid[list.back().second] = 0;
        heap.emplace(0, list.back().second);
      }
      while (!heap.empty()) {
        const auto [key, from] = heap.top();
        heap.pop();
        if (key != paid[from]) continue;
        for (auto [to, climb] : walk[from]) {
          if (to == missing) {
            if (key + climb < ascent) throw std::logic_error("an ascent is cheaper than promised");
          } else if (key + climb < paid[to]) {
            paid[to] = key + climb;
            heap.emplace(paid[to], to);
          }
        }
      }
      ++stats.deep_checked_merges;
    }
#endif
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
      if (next == labels) {
        merge_rounds = round + 1;
        return labels;
      }
      labels.swap(next);
    }
    throw NegativeCycle{};
  }

  // Residual nodes inherit one radius so their covers can be flattened.
  // Only the recursive solves of the final leaves reduce d.
  V residual(Piece piece, std::size_t gap, std::size_t limit, Cover &leaves) {
    if (piece.vertices.empty()) return missing;
    if (volume(piece.vertices) <= limit) {
      leaves.push_back(std::move(piece));
      return missing;
    }
    if (piece.half) return piece.center;
    auto children = split(piece.vertices, 64 * gap, shell_count);
    for (auto &child : children) {
      V center = residual(std::move(child), gap, limit, leaves);
      if (center != missing) return center;
    }
    return missing;
  }

  struct CenterBall { int side; Ball records; };
  struct Stage {
    Vertices parent;
    std::array<Cover, 2> pads;
    std::size_t rounds;
  };

  // Filter a cached ambient ball by membership in the current remainder.
  // The sorted records let a pair of cursors charge every failed shell to
  // a newly scanned vertex, even when consecutive integer radii coincide.
  Shell choose_shell(const Ball &points, std::size_t start, std::size_t gap,
                     std::size_t divisor, std::size_t count, std::size_t total,
                     unsigned deficit, bool peeling) const {
    std::size_t pos = 0, weight = 0;
    const auto advance = [&](std::size_t radius) {
      while (pos < points.points.size() && static_cast<std::size_t>(points.points[pos].first) <= radius)
        weight += mass[points.points[pos++].second];
    };
    advance(start + (peeling ? gap / divisor : 0));
    if (peeling && weight < 1 + ((total - 1) >> deficit)) return {};
    for (std::size_t i = 1; i <= count; ++i) {
      auto end = pos, before = weight;
      // During peeling divisor >= 2, so count+i <= divisor*count.
      auto numerator = peeling ? count + i : i;
      advance(start + fraction(gap, numerator, divisor * count));
      auto allowed = peeling ? fraction(before, deficit, 48 * log_mass) : total / count;
      if (weight - before <= allowed) return shell(points, end, pos);
    }
    throw std::logic_error("staged shell exceeded its growth bound");
  }

  Labels merge_cover(const Vertices &vs, Cover &cover, std::size_t d, unsigned depth,
                     std::size_t bound) {
    std::vector<Solved> children;
    for (auto &piece : cover) {
      if (piece.vertices.empty()) continue;
      auto values = potential(piece.vertices, piece.half ? d / 2 : d, depth + 1);
      children.push_back({std::move(piece.vertices), std::move(values)});
    }
    return merge(vs, children, bound);
  }

  Labels staged(const Vertices &vs, std::size_t d, unsigned depth) {
    const auto gap = d / 32, total = volume(vs), limit = total >> cutoff;
    if (!outer_queue) {
      outer_queue.emplace(mass.size());
      bit_lengths.resize(volume(g.order) + 1);
      for (V i = 1; i < bit_lengths.size(); ++i) bit_lengths[i] = 1 + bit_lengths[i / 2];
    }
    const auto trials = 100 * log_mass;
    std::vector<CenterBall> centers;
    for (;;) {
      Vertices active = vs;
      std::vector<Stage> stages;
      const auto live = region(vs);
      for (unsigned deficit = 4; deficit <= cutoff && !centers.empty(); deficit *= 2) {
        const auto divisor = deficit / 2;
        Stage stage{{}, {}, 64 * divisor * trials};
        for (auto it = centers.rbegin(); it != centers.rend(); ++it) {
          Ball filtered;
          for (auto record : it->records.points)
            if (member[record.second] == live) filtered.points.push_back(record);
          auto pad = choose_shell(filtered, 6 * gap, gap, divisor, trials, total, deficit, true);
          if (pad.core.empty()) continue;
          for (V v : pad.core) member[v] = 0;
          stage.pads[it->side].push_back({std::move(pad.pad)});
        }
        if (stage.pads[0].empty() && stage.pads[1].empty()) continue;
        stage.parent = std::move(active);
        active.clear();
        for (V v : stage.parent) if (member[v] == live) active.push_back(v);
        stages.push_back(std::move(stage));
      }
      Cover leaves;
      V center = residual({active}, gap, limit, leaves);
      if (center == missing) {
        ++stats.staged_frontiers;
        Labels values;
        if (!active.empty()) values = merge_cover(active, leaves, d, depth, 64 * shell_count);
        while (!stages.empty()) {
          Stage stage = std::move(stages.back());
          stages.pop_back();
          std::vector<Solved> children;
          auto solve_pad = [&](Piece &piece) {
            auto child = potential(piece.vertices, d, depth + 1);
            children.push_back({std::move(piece.vertices), std::move(child)});
          };
          for (auto &pad : stage.pads[0]) solve_pad(pad);
          if (!active.empty()) children.push_back({std::move(active), std::move(values)});
          for (auto it = stage.pads[1].rbegin(); it != stage.pads[1].rend(); ++it) solve_pad(*it);
          active = std::move(stage.parent);
          values = merge(active, children, stage.rounds);
        }
        return values;
      }
      const auto r = region(vs);
      std::array<Shell, 2> outer;
      bool restart = false;
      for (int side = 0; side < 2; ++side) {
        auto records = ball(center, side, r, missing, 8 * gap, total);
        std::size_t inner = 0;
        for (auto [key, v] : records.points) {
          if (static_cast<std::size_t>(key) > 7 * gap) break;
          inner += mass[v];
        }
        if (inner <= total / 4) {
          centers.push_back({side, std::move(records)});
          ++stats.staged_restarts;
          restart = true;
          break;
        }
        outer[side] = choose_shell(records, 7 * gap, gap, 1, 384 * log_mass, total, 0, false);
      }
      if (restart) continue;
      ++stats.staged_heavy;
      auto cover = heavy_cover(vs, outer[0], outer[1], center);
      return merge_cover(vs, cover, d, depth, 64 * 384 * log_mass);
    }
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
    if (constructor == Constructor::staged) return staged(vs, d, depth);
    if (constructor == Constructor::band) return band(vs, d, depth);
    if (constructor == Constructor::deep) return deep(vs, d, depth);
    return adaptive(vs, d, depth, heavy_shell_factor * log_mass);
  }

  Labels adaptive(const Vertices &vs, std::size_t d, unsigned depth, std::size_t light_limit) {
    Cover cover;
    try {
      cover = split(vs, d, light_limit);
    } catch (const NoThinShell &) {
      ++stats.staged_fallbacks;
      return staged(vs, d, depth);
    }
    // The heavy split always uses 384L shells, including tests which
    // deliberately shorten the light search to exercise the fallback.
    const auto bound = 2 * radius_divisor * std::max(light_limit, heavy_shell_factor * log_mass);
    return merge_cover(vs, cover, d, depth, bound);
  }

  // ---- The band split and the two-level merge of Mikan (paper/paper.tex, Sections 6 and 7) ----

  void band_parameters(std::size_t L, std::size_t G, std::size_t b, std::size_t e) {
    band_L = L;
    band_G = G;
    band_unit = 12 * L;
    band_N = 1 + L / b + (std::size_t{1} << e) + e * (band_unit / G);
    band_H = (32 * band_unit + G - 1) / G;
  }

  unsigned deficit(std::size_t total, std::size_t part) const {
    const auto ratio = total / part;
    return (bit_lengths.empty() ? bits(ratio) : bit_lengths[ratio]) - 1;
  }

  // Ball masses at increasing radii, by a monotone cursor over sorted records.
  struct Prefix {
    const Ball &ball;
    const Vertices &mass;
    std::size_t pos = 0, weight = 0;
    std::size_t at(Weight radius) {
      while (pos < ball.points.size() && ball.points[pos].first <= radius)
        weight += mass[ball.points[pos++].second];
      return weight;
    }
  };

  // The core is the ball through radius r, the pad the ball through the next
  // radius, and the band the records with distance in (r - w, r + w].
  struct Cut { Vertices core, pad, band; };
  static Cut cut_at(const Ball &b, const Prefix &core, const Prefix &pad, Weight r, Weight w) {
    Cut cut;
    for (std::size_t j = 0; j < pad.pos; ++j) cut.pad.push_back(b.points[j].second);
    cut.core.assign(cut.pad.begin(), cut.pad.begin() + core.pos);
    for (auto [key, v] : b.points)
      if (r - w < key && key <= r + w) cut.band.push_back(v);
    return cut;
  }

  // In a light block that starts at shell `first`, the first of the 2G middle
  // shells whose pad and band are both light gives the cut.
  template <class Radius>
  Cut middle_cut(const Ball &b, Radius radius, std::size_t first, std::size_t total, Weight w) const {
    const auto G = band_G, unit = band_unit;
    Prefix below{b, mass}, core{b, mass}, pad{b, mass}, above{b, mass};
    for (auto i = first + G; i < first + 3 * G; ++i) {
      const auto r = radius(i);
      const auto u = core.at(r), next = pad.at(radius(i + 1));
      const auto low = below.at(radius(i - G)), high = above.at(radius(i + G));
      const auto du = deficit(total, u);
      if (next - u > fraction(u, du, 2 * unit) || high - low > fraction(u, du * G, unit))
        continue;
      return cut_at(b, core, pad, r, w);
    }
    throw std::logic_error("light block without a band cut");
  }

  // One direction at one center, radii r_i = floor(d i / (64 S)). Blocks of 4G
  // shells are tested at their ends: heavy, light, or failed. A failed block
  // contains a new record, so the scan is linear in the records. The band
  // reaches G shells to each side of the cut, or less if `thickness` says so.
  Search band_light(const Ball &b, std::size_t d, std::size_t total, Cut &out, Weight thickness) const {
    const auto G = band_G, S = 4 * band_G * band_N;
    const auto radius = [&](std::size_t i) {
      return static_cast<Weight>(fraction(d, i, radius_divisor * S));
    };
    Prefix end{b, mass};
    auto start = end.at(radius(0));
    for (std::size_t k = 0; k < band_N; ++k) {
      const auto last = radius(4 * G * (k + 1));
      if (b.incomplete_at <= last) return Search::unfinished;
      const auto z = end.at(last);
      if (z >= (total + 7) / 8) return Search::heavy;
      if (z - start <= fraction(start, deficit(total, z) * G, band_unit)) {
        const auto w = static_cast<Weight>(fraction(d, G, radius_divisor * S));
        out = middle_cut(b, radius, 4 * G * k, total, std::min(w, thickness));
        return Search::light;
      }
      start = z;
    }
    throw std::logic_error("band search exceeded its block count");
  }

  // A thin cut: H disjoint blocks gain at most the piece's mass, so one gains
  // at most T/H, and one of its 2G middle shells at most T/(2GH).
  template <class Radius>
  Cut thin_cut(const Ball &b, Radius radius, Weight w, std::size_t total) const {
    const auto G = band_G, H = band_H;
    Prefix end{b, mass};
    auto start = end.at(radius(0));
    for (std::size_t k = 0; k < H; ++k) {
      const auto z = end.at(radius(4 * G * (k + 1)));
      if (z - start <= total / H) {
        Prefix core{b, mass}, pad{b, mass};
        for (auto i = 4 * G * k + G; i < 4 * G * k + 3 * G; ++i) {
          const auto r = radius(i);
          const auto u = core.at(r);
          if (pad.at(radius(i + 1)) - u > total / (2 * G * H)) continue;
          return cut_at(b, core, pad, r, w);
        }
        throw std::logic_error("thin block without a thin shell");
      }
      start = z;
    }
    throw std::logic_error("missing thin heavy block");
  }

  // The thin heavy cut of Mikan, between the radii d/64 and d/32.
  Cut band_thin(V center, int side, std::size_t region_id, std::size_t d, std::size_t total,
                Weight thickness) {
    const auto S = 4 * band_G * band_H;
    const auto b = ball(center, side, region_id, missing,
                        static_cast<Weight>(d / (radius_divisor / 2)), total);
    const auto w = static_cast<Weight>(fraction(d, band_G, radius_divisor * S));
    return thin_cut(b, [&](std::size_t i) {
      return static_cast<Weight>(fraction(d, S + i, radius_divisor * S));
    }, std::min(w, thickness), total);
  }

  // Padded child i is solved recursively and contains exact leaf i. The outer
  // merge uses the exact leaves and the bands in the order of the cut tree.
  struct BandPlan {
    Cover padded;
    std::vector<Vertices> exact, bands;
    std::vector<std::pair<bool, std::size_t>> order; // (band?, index)
    std::size_t inner_bound = 0, outer_bound = 0;
    // What an ascent costs at least in the inner and in the outer merge: the
    // width of a shell plus one, and the width of a band plus one.
    Weight skin = 0, peel = 0;
  };

  BandPlan light_plan(const Vertices &vs, int side, std::size_t excluded, std::vector<Cut> &cuts) {
    BandPlan plan;
    Vertices rest;
    for (V v : vs) if (banned[side][v] != excluded) rest.push_back(v);
    const auto k = cuts.size();
    for (std::size_t i = 0; i < k; ++i) {
      plan.padded.push_back({std::move(cuts[i].pad)});
      plan.exact.push_back(std::move(cuts[i].core));
      plan.bands.push_back(std::move(cuts[i].band));
      plan.order.push_back({false, i});
      plan.order.push_back({true, i});
    }
    plan.padded.push_back({rest});
    plan.exact.push_back(std::move(rest));
    plan.order.push_back({false, k});
    // An inward core is the high side of its cut: the order is reversed.
    if (side == 1) {
      std::reverse(plan.padded.begin(), plan.padded.end());
      std::reverse(plan.exact.begin(), plan.exact.end());
      std::reverse(plan.order.begin(), plan.order.end());
      for (auto &[is_band, i] : plan.order)
        if (!is_band) i = k - i;
    }
    const auto S = 4 * band_G * band_N;
    plan.inner_bound = 2 * radius_divisor * S;
    plan.outer_bound = 2 * radius_divisor * S / band_G;
    return plan;
  }

  // Both directions are heavy: thin cuts O and I around the center in the whole
  // piece. The inward cut is exact only inside O. The caller sets the bounds.
  BandPlan heavy_plan(const Vertices &vs, V center, Cut out, Cut in) {
    reserve_ban_marks();
    const auto core = ++ban_epoch, pad = ++ban_epoch;
    for (V v : out.core) banned[0][v] = core;
    for (V v : in.pad) banned[1][v] = pad;
    for (V v : in.core) banned[1][v] = core;
    BandPlan plan;
    plan.padded.resize(3);
    plan.exact.resize(3);
    plan.padded[1].half = true;
    plan.padded[1].center = center;
    for (V v : out.pad) {
      if (banned[1][v] != core) plan.padded[0].vertices.push_back(v);
      if (banned[1][v] == core || banned[1][v] == pad) plan.padded[1].vertices.push_back(v);
    }
    for (V v : out.core) plan.exact[banned[1][v] == core ? 1 : 0].push_back(v);
    for (V v : vs) if (banned[0][v] != core) plan.padded[2].vertices.push_back(v);
    plan.exact[2] = plan.padded[2].vertices;
    Vertices inward;
    for (V v : in.band) if (banned[0][v] == core) inward.push_back(v);
    plan.bands.push_back(std::move(inward));
    plan.bands.push_back(std::move(out.band));
    plan.order = {{false, 0}, {true, 0}, {false, 1}, {true, 1}, {false, 2}};
    return plan;
  }

  // The local split of the companion paper with the band search: centers in
  // vertex order outside both sets of removed cores, doubling budgets, out and
  // in alternately, until one side has removed a quarter of the mass.
  BandPlan band_split(const Vertices &vs, std::size_t d,
                      Weight thickness = std::numeric_limits<Weight>::max()) {
    reserve_ban_marks();
    const auto r = region(vs), total = volume(vs), excluded = ++ban_epoch;
    const auto cap = static_cast<Weight>(d / radius_divisor);
    std::array<std::vector<Cut>, 2> cuts;
    std::array<std::size_t, 2> removed{};
    for (V center : vs) {
      if (banned[0][center] == excluded || banned[1][center] == excluded) continue;
      std::array<bool, 2> heavy{};
      bool accepted = false;
      for (std::size_t budget = 1; !accepted; budget = std::min(2 * budget, total)) {
        for (int side = 0; side < 2; ++side) {
          if (heavy[side]) continue;
          auto b = ball(center, side, r, excluded, cap, budget);
          Cut cut;
          auto result = band_light(b, d, total, cut, thickness);
          if (result == Search::heavy) heavy[side] = true;
          if (result != Search::light) continue;
          for (V v : cut.core) banned[side][v] = excluded;
          removed[side] += volume(cut.core);
          cuts[side].push_back(std::move(cut));
          if (removed[side] >= (total + 3) / 4) {
            ++stats.band_light;
            auto plan = light_plan(vs, side, excluded, cuts[side]);
            const auto S = radius_divisor * 4 * band_G * band_N;
            plan.skin = 1 + static_cast<Weight>(fraction(d, 1, S));
            plan.peel = 1 + std::min(static_cast<Weight>(fraction(d, band_G, S)), thickness);
            return plan;
          }
          accepted = true;
          break;
        }
        if (heavy[0] && heavy[1]) {
          ++stats.band_heavy;
          auto out = band_thin(center, 0, r, d, total, thickness);
          auto in = band_thin(center, 1, r, d, total, thickness);
          auto plan = heavy_plan(vs, center, std::move(out), std::move(in));
          const auto S = 4 * band_G * band_H;
          plan.inner_bound = 2 * radius_divisor * S;
          plan.outer_bound = 2 * radius_divisor * S / band_G;
          plan.skin = 1 + static_cast<Weight>(fraction(d, 1, radius_divisor * S));
          plan.peel = 1 + std::min(static_cast<Weight>(fraction(d, band_G, radius_divisor * S)), thickness);
          return plan;
        }
      }
    }
    throw std::logic_error("light cores cover too little mass");
  }

  // Indices of nonpositive integer values in ascending order, in time linear
  // in their number and range (at most twice the size of the piece).
  static Vertices ascending(const Labels &values) {
    Weight low = 0, high = 0;
    for (auto x : values) {
      low = std::min(low, x);
      high = std::max(high, x);
    }
    std::vector<std::size_t> start(static_cast<std::size_t>(high - low) + 2);
    for (auto x : values) ++start[static_cast<std::size_t>(x - low) + 1];
    for (std::size_t i = 1; i < start.size(); ++i) start[i] += start[i - 1];
    Vertices order(values.size());
    for (V j = 0; j < values.size(); ++j) order[start[static_cast<std::size_t>(values[j] - low)]++] = j;
    return order;
  }

  // Restricting a price to a part keeps it feasible on the part. Replacing
  // every gap above 2 by 2 keeps it feasible, since costs are at least -2, and
  // puts it into [-2|part|, 0], the range the merge expects of a piece.
  static Solved squeeze(const std::vector<std::pair<V, Weight>> &up) {
    Solved out;
    out.vertices.resize(up.size());
    out.values.resize(up.size());
    Weight value = 0;
    for (std::size_t j = up.size(); j-- > 0;) {
      if (j + 1 < up.size()) value -= std::min<Weight>(2, up[j + 1].second - up[j].second);
      out.vertices[j] = up[j].first;
      out.values[j] = value;
    }
    return out;
  }
  template <class Keep>
  static Solved restrict_to(const Solved &child, const Vertices &order, Keep keep) {
    std::vector<std::pair<V, Weight>> kept;
    for (V j : order)
      if (keep(child.vertices[j])) kept.emplace_back(child.vertices[j], child.values[j]);
    return squeeze(kept);
  }

  Labels band(const Vertices &vs, std::size_t d, unsigned depth) {
    if (bit_lengths.empty()) {
      bit_lengths.resize(volume(g.order) + 1);
      for (V i = 1; i < bit_lengths.size(); ++i) bit_lengths[i] = 1 + bit_lengths[i / 2];
    }
    auto plan = band_split(vs, d);
    return reconstruct(vs, plan, d, depth);
  }

  // The two merges of Mikan on a plan. The padded pieces are solved
  // recursively, except piece `ready_index`, whose price is already known.
  Labels reconstruct(const Vertices &vs, BandPlan &plan, std::size_t d, unsigned depth,
                     std::size_t ready_index = missing, Solved ready = {}) {
    const auto count = plan.padded.size();
    std::vector<Solved> kids(count);
    std::vector<Vertices> sorted(count);
    for (std::size_t i = 0; i < count; ++i) {
      auto &piece = plan.padded[i];
      if (piece.vertices.empty()) continue;
      if (i == ready_index) {
        kids[i] = std::move(ready);
      } else {
        auto values = potential(piece.vertices, piece.half ? d / 2 : d, depth + 1);
        kids[i] = {std::move(piece.vertices), std::move(values)};
      }
      sorted[i] = ascending(kids[i].values);
    }
    // Inner merge: the union U of the bands, from the padded children cut down to U.
    const auto in_band = renew(band_mark, band_epoch);
    for (const auto &b : plan.bands) for (V v : b) band_mark[v] = in_band;
    Vertices region_u;
    for (V v : vs) if (band_mark[v] == in_band) region_u.push_back(v);
    std::vector<Solved> pieces, banded(plan.bands.size());
    if (!region_u.empty()) {
      for (std::size_t i = 0; i < count; ++i) {
        if (kids[i].vertices.empty()) continue;
        auto piece = restrict_to(kids[i], sorted[i], [&](V v) { return band_mark[v] == in_band; });
        if (!piece.vertices.empty()) pieces.push_back(std::move(piece));
      }
      ++stats.band_inner_merges;
      const auto inner = merge(region_u, pieces, plan.inner_bound, plan.skin);
      stats.band_inner_rounds = std::max<std::uint64_t>(stats.band_inner_rounds, merge_rounds);
      pieces.clear();
      // Rank U by its price once, then hand each band its vertices in that order.
      const auto up = ascending(inner);
      for (V j = 0; j < up.size(); ++j) band_rank[region_u[up[j]]] = j;
      std::vector<std::size_t> start(region_u.size() + 1);
      for (const auto &b : plan.bands) for (V v : b) ++start[band_rank[v] + 1];
      for (std::size_t j = 1; j < start.size(); ++j) start[j] += start[j - 1];
      std::vector<std::pair<std::size_t, V>> members(start.back());
      for (std::size_t j = 0; j < plan.bands.size(); ++j)
        for (V v : plan.bands[j]) members[start[band_rank[v]]++] = {j, v};
      std::vector<std::vector<std::pair<V, Weight>>> lists(plan.bands.size());
      for (auto [j, v] : members) lists[j].emplace_back(v, inner[up[band_rank[v]]]);
      for (std::size_t j = 0; j < lists.size(); ++j) banded[j] = squeeze(lists[j]);
    }
#ifdef MIKAN_TESTING
    {
      // The exact leaves partition the piece, so the outer merge has one copy
      // of every vertex besides the bands.
      const auto all = renew(leaf_mark, leaf_epoch);
      std::size_t covered = 0;
      for (const auto &leaf : plan.exact)
        for (V v : leaf) {
          if (leaf_mark[v] == all) throw std::logic_error("exact leaves overlap");
          leaf_mark[v] = all;
          ++covered;
        }
      if (covered != vs.size()) throw std::logic_error("exact leaves miss a vertex");
    }
#endif
    // Outer merge: exact leaves and bands in the order of the cut tree.
    for (auto [is_band, i] : plan.order) {
      if (is_band) {
        if (!banded[i].vertices.empty()) pieces.push_back(std::move(banded[i]));
        continue;
      }
      if (plan.exact[i].empty()) continue;
      const auto leaf = renew(leaf_mark, leaf_epoch);
      for (V v : plan.exact[i]) leaf_mark[v] = leaf;
      auto piece = restrict_to(kids[i], sorted[i], [&](V v) { return leaf_mark[v] == leaf; });
      if (piece.vertices.size() != plan.exact[i].size())
        throw std::logic_error("exact leaf outside its padded child");
      pieces.push_back(std::move(piece));
    }
    ++stats.band_outer_merges;
    auto labels = merge(vs, pieces, plan.outer_bound, plan.peel);
    stats.band_outer_rounds = std::max<std::uint64_t>(stats.band_outer_rounds, merge_rounds);
    return labels;
  }

  // ---- The deep split (experimental): one pair of merges for several levels of cuts ----
  //
  // Mikan pays its long merge for cuts that may gain one bit each. Here a call
  // divides its piece on one grid of radii until every leaf holds at most the
  // fraction 2^-deep_bits of the mass, and merges the whole division with one
  // pair of Mikan's merges. A compact piece above that limit cannot be divided
  // on the grid. Its center is stored and the call starts again: before the
  // division, a wide band cut around every stored center removes what its ball
  // still holds. A center that is heavy at radius 7D in both directions ends
  // the call with a heavy split between 7D and 8D, where D = d/32.

  // A wide cut in the records of a stored ball that are still present: deep_N
  // blocks of 4G shells between 6D and 7D. The ball holds at most a quarter of
  // the mass at 7D and more than the limit at 6D, so a block is light before
  // the deficits run out. No cut is made when the ball is below the limit.
  Cut wide_cut(const Ball &b, std::size_t gap, std::size_t total, std::size_t limit) const {
    const auto G = band_G, S = 4 * band_G * deep_N;
    const auto radius = [&](std::size_t i) {
      return static_cast<Weight>(6 * gap + fraction(gap, i, S));
    };
    Prefix end{b, mass};
    auto start = end.at(radius(0));
    if (start <= limit) return {};
    for (std::size_t k = 0; k < deep_N; ++k) {
      const auto z = end.at(radius(4 * G * (k + 1)));
      if (z - start <= fraction(start, deficit(total, z) * G, band_unit))
        return middle_cut(b, radius, 4 * G * k, total, static_cast<Weight>(fraction(gap, G, S)));
      start = z;
    }
    throw std::logic_error("wide search exceeded its block count");
  }

  // Divides a piece of the residual with Mikan's split on the common grid,
  // down to leaves below the limit. A cut made inside a padded piece counts
  // only on the exact part of that piece. Appends the padded leaves, their
  // exact parts and the bands in merge order, or returns the center of a
  // compact piece above the limit.
  V divide(Piece piece, Vertices exact, std::size_t grid, Weight thickness, std::size_t limit,
           unsigned level, BandPlan &flat) {
    if (piece.vertices.empty()) return missing;
    if (volume(piece.vertices) <= limit) {
      flat.order.push_back({false, flat.padded.size()});
      flat.padded.push_back(std::move(piece));
      flat.exact.push_back(std::move(exact));
      return missing;
    }
    if (piece.half) return piece.center;
    stats.deep_levels = std::max<std::uint64_t>(stats.deep_levels, level);
    // Every level keeps at most 7/8 of the mass, and (8/7)^6 > 2.
    if (level > 6 * deep_bits + 1) throw std::logic_error("the residual division is too deep");
    auto plan = band_split(piece.vertices, grid, thickness);
    for (const auto &child : plan.padded)
      if (child.half && volume(child.vertices) > limit) return child.center;
    const auto kept = renew(leaf_mark, leaf_epoch);
    for (V v : exact) leaf_mark[v] = kept;
    const auto cut_down = [&](Vertices &part) {
      part.erase(std::remove_if(part.begin(), part.end(),
                                [&](V v) { return leaf_mark[v] != kept; }),
                 part.end());
    };
    for (auto &part : plan.exact) cut_down(part);
    for (auto &part : plan.bands) cut_down(part);
    for (auto [is_band, i] : plan.order) {
      if (is_band) {
        if (!plan.bands[i].empty())
          stats.deep_band_levels = std::max<std::uint64_t>(stats.deep_band_levels, level);
        flat.order.push_back({true, flat.bands.size()});
        flat.bands.push_back(std::move(plan.bands[i]));
        continue;
      }
      const V center = divide(std::move(plan.padded[i]), std::move(plan.exact[i]), grid, thickness,
                              limit, level + 1, flat);
      if (center != missing) return center;
    }
    return missing;
  }

  // A walk of positive length below 2d has fewer than 2d/width ascents of
  // length at least `width` each.
  static std::size_t rounds(std::size_t d, std::size_t width) { return (2 * d + width - 1) / width; }

  Labels deep(const Vertices &vs, std::size_t d, unsigned depth) {
    const auto total = volume(vs);
    if (!deep_bits || total < deep_floor) return band(vs, d, depth);
    if (!outer_queue) outer_queue.emplace(mass.size());
    const auto G = band_G, gap = d / (radius_divisor / 2), limit = total >> deep_bits;
    std::vector<CenterBall> centers;
    for (;;) {
      const auto live = region(vs);
      std::array<std::vector<Cut>, 2> cuts;
      for (auto it = centers.rbegin(); it != centers.rend(); ++it) {
        Ball present;
        for (auto record : it->records.points)
          if (member[record.second] == live) present.points.push_back(record);
        auto cut = wide_cut(present, gap, total, limit);
        if (cut.core.empty()) continue;
        ++stats.deep_wide_cuts;
        for (V v : cut.core) member[v] = 0;
        cuts[it->side].push_back(std::move(cut));
      }
      Vertices active;
      for (V v : vs) if (member[v] == live) active.push_back(v);
      // Light radii up to D and thin heavy radii between D and 2D, with the
      // band width of the finer of the two grids.
      const auto grid = radius_divisor * gap, fine = radius_divisor * 4 * G * std::max(band_N, band_H);
      const auto thickness = static_cast<Weight>(fraction(grid, G, fine));
      BandPlan flat;
      const V center = divide({active}, active, grid, thickness, limit, 1, flat);
      if (center == missing) {
        ++stats.deep_frontiers;
        Solved rest;
        if (!active.empty()) {
          flat.skin = 1 + static_cast<Weight>(fraction(grid, 1, fine));
          flat.peel = 1 + thickness;
          flat.inner_bound = rounds(d, static_cast<std::size_t>(flat.skin));
          flat.outer_bound = rounds(d, static_cast<std::size_t>(flat.peel));
          auto values = reconstruct(active, flat, d, depth);
          rest = {std::move(active), std::move(values)};
        }
        if (cuts[0].empty() && cuts[1].empty()) return std::move(rest.values);
        // Outward cores in the order of their cuts, the rest, and the inward
        // cores in reverse order. A band lies between its core and the rest.
        BandPlan plan;
        const auto add = [&](Cut &cut, bool outward) {
          const auto leaf = plan.padded.size(), band = plan.bands.size();
          if (!cut.band.empty()) ++stats.deep_wide_bands;
          plan.padded.push_back({std::move(cut.pad)});
          plan.exact.push_back(std::move(cut.core));
          plan.bands.push_back(std::move(cut.band));
          if (outward) plan.order.push_back({false, leaf});
          plan.order.push_back({true, band});
          if (!outward) plan.order.push_back({false, leaf});
        };
        stats.deep_out_chains += cuts[0].size() > 1;
        stats.deep_in_chains += cuts[1].size() > 1;
        for (auto &cut : cuts[0]) add(cut, true);
        const auto rest_index = rest.vertices.empty() ? missing : plan.padded.size();
        if (rest_index != missing) {
          plan.order.push_back({false, rest_index});
          plan.padded.push_back({rest.vertices});
          plan.exact.push_back(rest.vertices);
        }
        for (auto it = cuts[1].rbegin(); it != cuts[1].rend(); ++it) add(*it, false);
        const auto S = 4 * G * deep_N;
        plan.skin = 1 + static_cast<Weight>(fraction(gap, 1, S));
        plan.peel = 1 + static_cast<Weight>(fraction(gap, G, S));
        plan.inner_bound = rounds(d, static_cast<std::size_t>(plan.skin));
        plan.outer_bound = rounds(d, static_cast<std::size_t>(plan.peel));
        return reconstruct(vs, plan, d, depth, rest_index, std::move(rest));
      }
      // A compact piece above the limit. Its center is stored on a side whose
      // ball of radius 7D holds at most a quarter of the mass.
      const auto r = region(vs);
      std::array<Ball, 2> around;
      bool stored = false;
      for (int side = 0; side < 2 && !stored; ++side) {
        around[side] = ball(center, side, r, missing, static_cast<Weight>(8 * gap), total);
        Prefix inner{around[side], mass};
        if (inner.at(static_cast<Weight>(7 * gap)) > total / 4) continue;
        centers.push_back({side, std::move(around[side])});
        ++stats.deep_restarts;
        stored = true;
        // The compact pieces of the stored centers are disjoint and above the limit.
        if (centers.size() > total / (limit + 1))
          throw std::logic_error("more stored centers than compact pieces fit");
      }
      if (stored) continue;
      ++stats.deep_heavy;
      const auto S = 4 * G * band_H;
      const auto radius = [&](std::size_t i) {
        return static_cast<Weight>(7 * gap + fraction(gap, i, S));
      };
      const auto w = static_cast<Weight>(fraction(gap, G, S));
      auto out = thin_cut(around[0], radius, w, total);
      auto in = thin_cut(around[1], radius, w, total);
      auto plan = heavy_plan(vs, center, std::move(out), std::move(in));
      plan.skin = 1 + static_cast<Weight>(fraction(gap, 1, S));
      plan.peel = 1 + w;
      plan.inner_bound = rounds(d, static_cast<std::size_t>(plan.skin));
      plan.outer_bound = rounds(d, static_cast<std::size_t>(plan.peel));
      return reconstruct(vs, plan, d, depth);
    }
  }

  void deep_parameters(unsigned bits_gained) {
    deep_bits = bits_gained;
    deep_floor = std::size_t{1} << (2 * bits_gained);
    deep_N = bits_gained + bits(bits_gained) * (band_unit / band_G) + 1;
  }

public:
  // The cutoff grows with log(graph mass), independently of the word width.
  static unsigned stage_cutoff(std::size_t volume) {
    const unsigned L = std::max(1U, bits(volume - 1));
    const auto quarter = (bits(L) - 1) / 4;
    return quarter ? (1U << (bits(quarter) - 1)) : 1;
  }

  // A nonzero test cutoff forces the staged constructor with that cutoff, or
  // sets the bits of the deep split if that constructor is chosen.
  Scaling(const Graph &graph, SolverStats &statistics, unsigned test_cutoff = 0,
          Constructor chosen = Constructor::band)
      : g(graph), stats(statistics), mass(g.order.size()), member(mass.size()),
        index(mass.size()), seen(mass.size()), banned{Vertices(mass.size()), Vertices(mass.size())},
        cost(g.edges.size()), distance(mass.size()),
        cutoff(test_cutoff ? test_cutoff : std::max(2U, stage_cutoff(mass.size() + 2 * graph.edges.size()))),
        constructor(test_cutoff && chosen != Constructor::deep ? Constructor::staged : chosen),
        ball_queue(mass.size() / 8),
        band_mark(mass.size()), band_rank(mass.size()), leaf_mark(mass.size()) {
    for (V i = 0; i < mass.size(); ++i)
      mass[i] = 1 + g.adj[0][i].size() + g.adj[1][i].size();
    const auto total = volume(g.order);
    log_mass = std::max(1U, bits(total - 1));
    shell_count = std::max(heavy_shell_factor, std::size_t{25} * bits(log_mass - 1)) * log_mass;
    // The least b >= 1 with 2^(8b) >= lg V, then x = 2^b, L = x^8 >= lg V,
    // G = 16x^2 and e = 7b. Below 2^256 mass this is b = 1 and L = 256.
    const unsigned lg = bits(std::max<std::size_t>(total, 2) - 1);
    std::size_t b = 1;
    while ((std::size_t{1} << (8 * b)) < lg) ++b;
    const std::size_t x = std::size_t{1} << b, x2 = x * x, x4 = x2 * x2;
    band_parameters(x4 * x4, 16 * x2, b, 7 * b);
    // The deep split pays for its restarts only with t >= 4 bits such that
    // 2^t t^2 b <= x^2. No graph that fits in a computer reaches b = 6.
    unsigned t = chosen == Constructor::deep ? test_cutoff : 0;
    if (chosen == Constructor::deep && !test_cutoff)
      for (unsigned u = 4; u < 32 && (std::size_t{1} << u) * u * u * b <= x2; u *= 2) t = u;
    deep_parameters(t);
    if (!test_cutoff) deep_floor = x4;
  }

#ifdef MIKAN_TESTING
  // Accessible graph sizes reach bands of positive width only with the actual
  // bit length for L and b = 1. Every parameter choice keeps the merges exact;
  // the block count N still covers every mass sequence up to 2^L.
  void shrink_band_parameters_for_testing(std::size_t G) {
    const std::size_t L = std::max(1U, bits(volume(g.order) - 1));
    std::size_t e = 0;
    while ((std::size_t{1} << e) * G < 2 * 12 * L) ++e;
    band_parameters(L, G, 1, e);
  }

  std::size_t band_width_for_testing(std::size_t d) const {
    return fraction(d, band_G, radius_divisor * 4 * band_G * band_N);
  }

  void check_band_for_testing() {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    const auto labels = band(g.order, 4 * g.order.size(), 0);
    Vertices position(g.order.size());
    for (V i = 0; i < position.size(); ++i) position[g.order[i]] = i;
    for (const auto &edge : g.edges)
      if (labels[position[edge.to]] > labels[position[edge.from]] + edge.weight)
        throw std::runtime_error("band reconstruction returned an infeasible potential");
  }

  // Bands of positive width at accessible sizes, as above, and the bits of
  // the deep split. Every choice keeps the merges exact.
  void shrink_deep_parameters_for_testing(std::size_t G, unsigned bits_gained) {
    shrink_band_parameters_for_testing(G);
    deep_parameters(bits_gained);
  }

  // Coarse grids, so that shells and bands are several units wide on small
  // graphs. A block that fails while the deficit is positive more than doubles
  // the mass when G >= unit, so the actual bit length bounds their number, and
  // any H >= 1 gives a thin block by the pigeonhole principle.
  void coarse_deep_parameters_for_testing(std::size_t unit, std::size_t G, std::size_t H,
                                          unsigned bits_gained) {
    if (G < unit) throw std::logic_error("coarse parameters need G >= unit");
    band_L = std::max(1U, bits(volume(g.order) - 1));
    band_G = G;
    band_unit = unit;
    band_N = band_L + 3;
    band_H = H;
    deep_parameters(bits_gained);
  }

  void check_deep_for_testing() {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    const auto labels = deep(g.order, 4 * g.order.size(), 0);
    Vertices position(g.order.size());
    for (V i = 0; i < position.size(); ++i) position[g.order[i]] = i;
    for (const auto &edge : g.edges)
      if (labels[position[edge.to]] > labels[position[edge.from]] + edge.weight)
        throw std::runtime_error("deep reconstruction returned an infeasible potential");
  }

  void check_stages_for_testing(bool shorten_probe = false) {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    auto d = 4 * g.order.size();
    auto labels = shorten_probe ? adaptive(g.order, d, 0, 1) : staged(g.order, d, 0);
    Vertices position(g.order.size());
    for (V i = 0; i < position.size(); ++i) position[g.order[i]] = i;
    for (const auto &edge : g.edges)
      if (labels[position[edge.to]] > labels[position[edge.from]] + edge.weight)
        throw std::runtime_error("staged reconstruction returned an infeasible potential");
  }

  Labels merge_for_testing(const Vertices &vertices, const std::vector<Solved> &children) {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    return merge(vertices, children, 0);
  }
#endif

  // Compact vertices are numbered on discovery, and edges are grouped by
  // tail. Each non-source row therefore has an incoming discovery edge from
  // an earlier row. Its representative is fixed before we scan its edges.
  unsigned residue_bits(unsigned cap, std::vector<std::uint64_t> &sums) const {
    sums.assign(g.order.size(), 0);
    std::vector<bool> assigned(sums.size());
    assigned[0] = true;
    unsigned h = cap;
    auto mask = h == std::numeric_limits<std::uint64_t>::digits ? UINT64_MAX : (UINT64_C(1) << h) - 1;
    for (const auto &e : g.edges) {
      assigned[e.from] = true;
      const auto candidate = sums[e.from] + static_cast<std::uint64_t>(e.weight);
      if (!assigned[e.to]) {
        assigned[e.to] = true;
        sums[e.to] = candidate;
      } else {
        while ((candidate ^ sums[e.to]) & mask) {
          mask >>= 1;
          if (--h == 0) return 0;
        }
      }
    }
    return h;
  }

  std::vector<Wide> solve() {
    const V n = mass.size();
    const unsigned full_shift = bits(n) + 1;
    std::vector<std::uint64_t> sums;
    constexpr unsigned digits = std::numeric_limits<std::uint64_t>::digits;
    const unsigned h = residue_bits(std::min(full_shift, digits), sums);
    const auto mask = h == digits ? UINT64_MAX : (UINT64_C(1) << h) - 1;
    const unsigned shift = full_shift - h;
    stats.saved_scale_bits = h;
    std::uint64_t negative = 0;
    std::vector<Wide> scaled;
    scaled.reserve(g.edges.size());
    for (const auto &e : g.edges) {
      scaled.push_back(Wide(e.weight).left(shift));
      if (e.weight < 0)
        negative = std::max(negative, UINT64_C(0) - static_cast<std::uint64_t>(e.weight));
    }
    std::vector<Wide> price(n);
    // Capping keeps local arithmetic small. A simple cycle using a capped
    // edge stays positive even after subtracting one from every edge.
    const Weight limit = static_cast<Weight>(4 * n + 4);
    const bool already_feasible = negative == 0 || (shift <= 1 && negative <= (2U >> shift));
    const unsigned scales = already_feasible ? 0 : bits(negative) + shift;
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
    for (V v = 0; v < n; ++v) {
      auto rounded = (dist[v] + price[v] - price[0]).floor_shift(shift);
      dist[v] = h ? rounded.round_down_residue(sums[v], mask) : rounded;
    }
    return dist;
  }
};

} // namespace

#ifdef MIKAN_TESTING
namespace detail {
void verify_stages_for_testing() {
  SolverStats stats;
  // Cliques separated by expensive arcs supply compact pieces of several
  // sizes. The price perturbation preserves a mean cycle cost of at least one.
  for (V clusters : {1, 3, 8, 32}) {
    const V width = 16, n = width * clusters;
    DirectedGraph input(n);
    for (V g = 0; g < clusters; ++g) {
      V start = g * width;
      for (V u = 0; u < width; ++u)
        for (V v = 0; v < width; ++v)
          if (u != v) input.add_edge(start + u, start + v, 1 + Weight(v % 4) - Weight(u % 4));
      input.add_edge(start, (start + width) % n, 4 * n);
    }
    Graph graph(input, 0);
    for (unsigned cutoff : {2, 4, 8}) Scaling(graph, stats, cutoff).check_stages_for_testing();
  }
  DirectedGraph path(256);
  for (V v = 1; v < path.vertex_count(); ++v) path.add_edge(v - 1, v, 1);
  path.add_edge(path.vertex_count() - 1, 0, 1);
  Graph path_graph(path, 0);
  Scaling(path_graph, stats, 0, Constructor::adaptive).check_stages_for_testing(true);
  if (!stats.staged_fallbacks) throw std::runtime_error("short-shell exhaustion missed the fallback");
  if (!stats.staged_frontiers || !stats.staged_restarts || !stats.staged_heavy)
    throw std::runtime_error("staged fixtures missed a constructor outcome");
}

void verify_band_for_testing() {
  SolverStats stats;
  // The clique fixtures of the staged check: heavy pieces and light cliques
  // separated by expensive arcs, at the real parameters (bands of width zero).
  for (V clusters : {1, 3, 8, 32}) {
    const V width = 16, n = width * clusters;
    DirectedGraph input(n);
    for (V g = 0; g < clusters; ++g) {
      V start = g * width;
      for (V u = 0; u < width; ++u)
        for (V v = 0; v < width; ++v)
          if (u != v) input.add_edge(start + u, start + v, 1 + Weight(v % 4) - Weight(u % 4));
      input.add_edge(start, (start + width) % n, 4 * n);
    }
    Graph graph(input, 0);
    Scaling(graph, stats).check_band_for_testing();
  }
  if (!stats.band_light || !stats.band_heavy || !stats.band_outer_merges)
    throw std::runtime_error("band fixtures missed a split outcome");
  // Bidirectional paths with costs in [1, 16] perturbed by prices in {0, 1, 2}:
  // every cycle stays positive and costs stay at least -2. With the actual
  // bit length for L and wide bands G >= 24L the root bands have positive
  // width, so the inner merge on their union runs.
  for (V n : {2048, 4096}) {
    DirectedGraph input(n);
    std::uint64_t state = n;
    const auto next = [&] {
      state = state * 6364136223846793005ULL + 1442695040888963407ULL;
      return static_cast<Weight>(state >> 33);
    };
    std::vector<Weight> price(n);
    for (auto &p : price) p = next() % 3;
    for (V v = 1; v < n; ++v) {
      input.add_edge(v - 1, v, 1 + next() % 16 + price[v - 1] - price[v]);
      input.add_edge(v, v - 1, 1 + next() % 16 + price[v] - price[v - 1]);
    }
    for (V i = 0; i < n; ++i) {
      const V u = static_cast<V>(next()) % n, v = (u + 1 + static_cast<V>(next()) % 8) % n;
      input.add_edge(u, v, 1 + 4 * ((u > v ? u - v : v - u) + next() % 4) + price[u] - price[v]);
    }
    Graph graph(input, 0);
    const auto before = stats.band_inner_merges;
    for (std::size_t width : {std::size_t{1}, std::size_t{2}}) {
      Scaling instance(graph, stats);
      const std::size_t L = std::max(1U, bits(n + 2 * graph.edges.size() - 1));
      instance.shrink_band_parameters_for_testing(24 * L * width);
      if (!instance.band_width_for_testing(4 * n))
        throw std::runtime_error("band fixture has zero root width");
      instance.check_band_for_testing();
    }
    if (stats.band_inner_merges == before)
      throw std::runtime_error("wide bands missed the inner merge");
  }
}

// Inputs for the deep split. An edge costs max(-2, c + p(u) - p(v)) with
// c >= 1, so every cycle costs at least its length and every edge at least
// -2. Prices that fall steadily along the vertex order give long negative
// walks, and random prices give walks that turn often.
static DirectedGraph deep_fixture(int shape, int prices, V n, std::uint64_t seed) {
  DirectedGraph input(n);
  std::uint64_t state = seed * 0x9E3779B97F4A7C15ULL + n + 16 * shape + prices;
  const auto next = [&] {
    state = state * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<Weight>(state >> 33);
  };
  std::vector<Weight> price(n);
  for (V v = 0; v < n; ++v) {
    if (prices == 0) price[v] = next() % 3;
    else if (prices == 1) price[v] = (v ? price[v - 1] : 0) - next() % 4;
    else if (prices == 2) price[v] = (v ? price[v - 1] : 0) + (next() % 8 < 5 ? -3 : 9) * (next() % 2);
    else price[v] = next() % (prices == 3 ? 24 : static_cast<Weight>(n));
  }
  const auto edge = [&](V u, V v, Weight c) {
    input.add_edge(u, v, std::max<Weight>(-2, c + price[u] - price[v]));
  };
  if (shape == 0) {
    // A two-way path with chords: balls grow slowly, so cuts are light at every level.
    for (V v = 1; v < n; ++v) {
      edge(v - 1, v, 1 + next() % 4);
      edge(v, v - 1, 1 + next() % 4);
    }
    for (V i = 0; i < n; ++i) {
      const V u = static_cast<V>(next()) % n, v = (u + 1 + static_cast<V>(next()) % 8) % n;
      edge(u, v, 1 + 2 * ((u > v ? u - v : v - u) + next() % 4));
    }
  } else if (shape == 1) {
    // Cliques of several sizes along a two-way path: compact pieces above the limit.
    V v = 0;
    for (V size = 2; v < n; size = 2 + (size * 5 + 3) % 23) {
      const V end = std::min(n, v + size);
      for (V a = v; a < end; ++a)
        for (V b = v; b < end; ++b)
          if (a != b) edge(a, b, 1 + next() % 3);
      if (end < n) {
        edge(end - 1, end, 1 + next() % 40);
        edge(end, end - 1, 1 + next() % 40);
      }
      v = end;
    }
  } else if (shape == 2) {
    // One dense block in the middle of a two-way path.
    const V size = std::max<V>(4, static_cast<V>(bits(n)) * 3), start = n / 2 - size / 2;
    for (V v = 1; v < n; ++v) {
      edge(v - 1, v, 1 + next() % 16);
      edge(v, v - 1, 1 + next() % 16);
    }
    for (V a = start; a < start + size; ++a)
      for (V b = start; b < start + size; ++b)
        if (a != b && (a + b) % 2) edge(a, b, 1 + next() % 2);
  } else if (shape == 4) {
    // Hubs on a two-way path of long edges. A source hub reaches every third
    // vertex cheaply and is hard to reach, and a sink hub is the reverse. So
    // around a source hub only the inward ball is small, and around a sink
    // hub only the outward ball.
    for (V v = 1; v < n; ++v) {
      edge(v - 1, v, 16 + next() % 16);
      edge(v, v - 1, 16 + next() % 16);
    }
    const V size = 6;
    for (V hub = 0; hub < 4; ++hub) {
      const V start = n * (hub < 2 ? 6 + hub : 12 + hub) / 20;
      for (V a = start; a < start + size; ++a)
        for (V b = start; b < start + size; ++b)
          if (a != b) edge(a, b, 1 + next() % 2);
      for (V v = hub; v < n; v += 3) {
        if (v >= start && v < start + size) continue;
        for (V a = start; a < start + 2; ++a)
          hub < 2 ? edge(a, v, 1 + next() % 2) : edge(v, a, 1 + next() % 2);
      }
    }
  } else if (shape == 5) {
    // Ten dense blocks, each a tenth of the mass, that only cheap one-way
    // edges join. A block is a compact piece, so each one becomes a stored
    // center, and its ball holds every block that it reaches or that reaches
    // it. Blocks 0 and 1 both reach block 2 and are cut outward. Blocks 4
    // and 5 are both reached from block 3, and they reach blocks 6 and 7, so
    // their outward balls are too heavy and they are cut inward. Two balls of
    // the same direction then share a block, the later cut gets only what the
    // earlier one left, and cheap edges join the two cores. So the order of
    // two cuts of the same direction matters.
    const V size = n / 10;
    const auto link = [&](V from, V to) {
      for (V i = 0; i < 3; ++i) edge(from * size + 1 + i, to * size + 1 + 2 * i, 1);
    };
    for (V block = 0; block < 10; ++block) {
      const V start = block * size, end = block == 9 ? n : start + size;
      for (V v = start; v < end; ++v) {
        edge(v, v + 1 < end ? v + 1 : start, 1);
        for (int i = 0; i < 8; ++i)
          edge(v, start + static_cast<V>(next()) % (end - start), 1 + next() % 2);
      }
      if (block) edge(0, start, 2 * static_cast<Weight>(n));
    }
    for (V source : {0, 1}) link(source, 2);
    for (V middle : {4, 5}) {
      link(3, middle);
      link(middle, 6);
      link(middle, 7);
    }
  } else {
    // Hops on a ring whose costs grow with their length, with short cycles.
    for (V i = 0; i < 3 * n; ++i) {
      const V u = static_cast<V>(next()) % n;
      const V hop = 1 + static_cast<V>(next()) % (1 + static_cast<V>(next()) % 64);
      edge(u, (u + hop) % n, 1 + static_cast<Weight>(hop) * (1 + next() % 3));
      if (next() % 4 == 0) edge((u + hop) % n, u, 1 + next() % 8);
    }
    for (V v = 0; v < n; ++v) edge(v, (v + 1) % n, 1 + next() % 32);
  }
  return input;
}

void verify_deep_for_testing() {
  SolverStats stats;
  // The clique fixtures of the staged check at the real parameters, where
  // bands have width zero: restarts, wide cuts and the heavy outcome.
  for (V clusters : {1, 3, 8, 32}) {
    const V width = 16, n = width * clusters;
    DirectedGraph input(n);
    for (V g = 0; g < clusters; ++g) {
      V start = g * width;
      for (V u = 0; u < width; ++u)
        for (V v = 0; v < width; ++v)
          if (u != v) input.add_edge(start + u, start + v, 1 + Weight(v % 4) - Weight(u % 4));
      input.add_edge(start, (start + width) % n, 4 * n);
    }
    Graph graph(input, 0);
    for (unsigned gained : {2, 4}) Scaling(graph, stats, gained, Constructor::deep).check_deep_for_testing();
  }
  if (!stats.deep_frontiers || !stats.deep_restarts || !stats.deep_heavy || !stats.deep_wide_cuts)
    throw std::runtime_error("deep fixtures missed a constructor outcome");
  // Shells and bands of positive width: the actual bit length for L with a
  // wide band, and coarse grids. One call on restricted costs at a time.
  SolverStats wide;
  for (int shape = 0; shape < 6; ++shape)
    for (int prices = 0; prices < 5; ++prices)
      for (V n : {600, 1500, 4000}) {
        const auto input = deep_fixture(shape, prices, n, 1 + n % 7);
        Graph graph(input, 0);
        const std::size_t L = std::max(1U, bits(graph.order.size() + 2 * graph.edges.size() - 1));
        for (int grid = 0; grid < 4; ++grid)
          for (unsigned gained : {2, 4, 8}) {
            Scaling instance(graph, wide, gained, Constructor::deep);
            if (grid == 0) instance.shrink_deep_parameters_for_testing(24 * L, gained);
            if (grid == 1) instance.coarse_deep_parameters_for_testing(1, 2, 2, gained);
            if (grid == 2) instance.coarse_deep_parameters_for_testing(2, 4, 3, gained);
            if (grid == 3) instance.coarse_deep_parameters_for_testing(3, 3, 1, gained);
            instance.check_deep_for_testing();
          }
      }
  if (!wide.deep_frontiers || !wide.deep_restarts || !wide.deep_heavy)
    throw std::runtime_error("wide deep fixtures missed a constructor outcome");
  if (wide.deep_band_levels <= 10 || !wide.deep_wide_bands)
    throw std::runtime_error("deep fixtures missed deeply nested bands or the band of a wide cut");
  if (!wide.deep_out_chains || !wide.deep_in_chains)
    throw std::runtime_error("deep fixtures missed two wide cuts of one direction");
  if (wide.band_inner_rounds < 3 || wide.band_outer_rounds < 3 || !wide.deep_checked_merges)
    throw std::runtime_error("deep fixtures did not exercise the merge rounds");
  // Whole solves through every scaling round, against Bellman-Ford.
  std::uint64_t state = 99;
  const auto next = [&] {
    state = state * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<Weight>(state >> 33);
  };
  for (int trial = 0; trial < 60; ++trial) {
    const V n = 200 + static_cast<V>(next()) % 1800;
    DirectedGraph input(n);
    std::vector<Weight> price(n);
    for (auto &p : price) p = next() % 100000 - 50000;
    for (V v = 1; v < n; ++v) {
      const V u = trial % 2 ? v - 1 : static_cast<V>(next()) % v;
      input.add_edge(u, v, price[v] - price[u] + next() % 50);
      if (next() % 3) input.add_edge(v, u, price[u] - price[v] + next() % 50);
    }
    for (V i = 0; i < 2 * n; ++i) {
      const V u = static_cast<V>(next()) % n, v = static_cast<V>(next()) % n;
      input.add_edge(u, v, price[v] - price[u] + next() % 400);
    }
    if (trial % 10 == 9) {
      const auto e = input.edge(static_cast<EdgeId>(next()) % input.edge_count());
      input.add_edge(e.to, e.from, -e.weight - 1);
    }
    const auto oracle = bellman_ford(input, 0);
    Graph graph(input, 0);
    const std::size_t L = std::max(1U, bits(graph.order.size() + 2 * graph.edges.size() - 1));
    for (int grid = 0; grid < 3; ++grid) {
      const unsigned gained = 2 << (trial % 3);
      Scaling instance(graph, wide, gained, Constructor::deep);
      if (grid == 0) instance.shrink_deep_parameters_for_testing(24 * L, gained);
      if (grid == 1) instance.coarse_deep_parameters_for_testing(1, 2, 2, gained);
      if (grid == 2) instance.coarse_deep_parameters_for_testing(2, 4, 3, gained);
      std::vector<Wide> values;
      bool cycle = false;
      try {
        values = instance.solve();
      } catch (const NegativeCycle &) {
        cycle = true;
      }
      if (cycle != (oracle.status == SsspStatus::reachable_negative_cycle))
        throw std::runtime_error("deep solve disagrees with Bellman-Ford on the cycle");
      if (cycle) continue;
      for (auto [original, compact] : graph.ids)
        if (values[compact].narrow() != oracle.distance[original].value)
          throw std::runtime_error("deep solve disagrees with Bellman-Ford on a distance");
    }
  }
}

void verify_residue_scaling_for_testing() {
  // Exercise limb boundaries too large to reach through an allocated graph.
  for (unsigned h : {0U, 1U, 31U, 63U, 64U}) {
    const auto mask = h == 64 ? UINT64_MAX : (UINT64_C(1) << h) - 1;
    for (auto r : {UINT64_C(0), UINT64_C(1), UINT64_MAX}) {
      Wide low;
      low.limb[0] = r & mask;
      for (Wide q : {Wide(INT64_MIN).left(3), Wide(-1), Wide(0), Wide(INT64_MAX).left(3)}) {
        if (!(q.round_down_residue(r, mask) == (q - low).floor_shift(h).left(h) + low))
          throw std::runtime_error("residue subtraction crossed a limb incorrectly");
      }
    }
  }
  const V n = 65;
  const unsigned full = bits(n) + 1;
  for (unsigned h : {0U, 1U, 3U, full}) {
    DirectedGraph input(n);
    for (V v = 1; v < n; ++v) {
      input.add_edge(v - 1, v, -1);
      input.add_edge(v, v - 1, 1);
    }
    const Weight gap = Weight{1} << h;
    input.add_edge(n - 1, n - 1, gap);
    SolverStats stats;
    Graph graph(input, 0);
    auto answer = Scaling(graph, stats).solve();
    const unsigned shift = full - h;
    if (stats.saved_scale_bits != h || stats.integer_scales != (shift <= 1 ? 0 : shift + 1))
      throw std::runtime_error("residue certificate used the wrong number of scales");
    for (auto [v, i] : graph.ids)
      if (answer[i].narrow() != -static_cast<Weight>(v))
        throw std::runtime_error("incorrect signed residue rounding");
    input.add_edge(n - 1, n - 1, -gap);
    Graph cyclic(input, 0);
    try {
      Scaling(cyclic, stats).solve();
    } catch (const NegativeCycle &) {
      continue;
    }
    throw std::runtime_error("residue scaling masked a negative cycle");
  }
}

void verify_integer_overlap_for_testing() {
  DirectedGraph input(5);
  for (V i = 0; i < 4; ++i) input.add_edge(i, i + 1, -2);
  Graph graph(input, 0);
  SolverStats stats;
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

static SparseSolverResult compact_distances(const DirectedGraph &input, Vertex source,
                                            SolverStats initial_stats, unsigned cutoff = 0,
                                            Constructor constructor = Constructor::band) {
  if (source >= input.vertex_count()) {
    throw std::out_of_range("source vertex is outside the graph");
  }
  static_assert(sizeof(V) <= sizeof(std::uint64_t), "indices must fit in 64 bits");
  Graph graph(input, source);
  SparseSolverResult result;
  result.stats = initial_stats;
  auto &stats = result.stats;
  stats.peak_vertices = std::max(stats.peak_vertices, graph.ids.size());
  stats.peak_edges = std::max(stats.peak_edges, graph.edges.size());
  auto values = graph.ordered_distances(stats);
  stats.ordered_scan_solved = values.has_value();
  if (!values) {
    try {
      values = Scaling(graph, stats, cutoff, constructor).solve();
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

// A label always witnesses a source walk. Once the queue drains, every
// outgoing row has been checked since its tail's last improvement.
static std::optional<std::vector<DistanceLabel>>
queue_certificate(const DirectedGraph &graph, Vertex source, SolverStats &stats) {
  if (stats.alternating_passes != 3) return std::nullopt;
  const auto m = graph.edge_count();
  auto remaining = m > missing / 4 ? missing : 4 * m;
  std::vector<DistanceLabel> labels(graph.vertex_count());
  std::vector<bool> queued(labels.size());
  std::deque<Vertex> queue{source};
  labels[source] = {DistanceKind::finite, 0};
  queued[source] = true;
  try {
    while (!queue.empty()) {
      auto u = queue.front();
      queue.pop_front();
      queued[u] = false;
      auto row = graph.outgoing_edges(u);
      if (row.size() > remaining) return std::nullopt;
      remaining -= row.size();
      for (auto id : row) {
        ++stats.edge_scans;
        const auto &edge = graph.edge(id);
        auto next = checked_weight_add(labels[u].value, edge.weight);
        auto &head = labels[edge.to];
        if (head.kind == DistanceKind::finite && head.value <= next) continue;
        head = {DistanceKind::finite, next};
        if (!queued[edge.to]) {
          queue.push_back(edge.to);
          queued[edge.to] = true;
        }
      }
    }
  } catch (const std::overflow_error &) {
    return std::nullopt;
  }
  stats.queue_scan_solved = true;
  return labels;
}

static SparseSolverResult
sparse_solver(const DirectedGraph &input, Vertex source, unsigned cutoff, bool repair,
              Constructor constructor = Constructor::band) {
  SparseSolverResult result;
  auto labels = detail::alternating_distances(input, source, result.stats);
  if (!labels && repair) labels = queue_certificate(input, source, result.stats);
  if (labels) {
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
  return compact_distances(input, source, result.stats, cutoff, constructor);
}

SparseSolverResult
reference::shortest_paths_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, true);
}

SparseSolverResult
detail::staged_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 4, false);
}

SparseSolverResult
detail::local_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, false, Constructor::adaptive);
}

SparseSolverResult
detail::band_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, false, Constructor::band);
}

SparseSolverResult
detail::deep_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 2, false, Constructor::deep);
}

SolverResult
detail::dense_from_sparse(const DirectedGraph &graph, Vertex source, SolverStats stats) {
  auto sparse = compact_distances(graph, source, stats);

  SolverResult output;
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

SolverResult
reference::shortest_paths(const DirectedGraph &graph, Vertex source) {
  SolverResult result;
  auto labels = detail::alternating_distances(graph, source, result.stats);
  if (!labels) labels = queue_certificate(graph, source, result.stats);
  if (labels) {
    result.sssp.distance = std::move(*labels);
    return result;
  }
  return detail::dense_from_sparse(graph, source, result.stats);
}

#ifndef MIKAN_USE_VERIFIED
SolverResult shortest_paths(const DirectedGraph &graph, Vertex source) {
  return reference::shortest_paths(graph, source);
}

SparseSolverResult shortest_paths_sparse(const DirectedGraph &graph,
                                         Vertex source) {
  return reference::shortest_paths_sparse(graph, source);
}
#endif

} // namespace mikan
