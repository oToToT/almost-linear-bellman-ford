// Compares the solver with Bellman-Ford and its practical variants: on inputs
// shaped like applications, on inputs that are hard for queue-based
// Bellman-Ford, and on the hard families of the experimental literature.
//
// Every solver gets the same edge list and source, and its timer covers
// everything from the edge list to the distance array. The baselines are
// lean: 32-bit vertex IDs, unchecked additions, a deadline. A baseline that
// misses the deadline skips the larger sizes of that family. All answers on
// an instance are compared. Output is CSV on stdout.
//
//   benchmark_practical [--quick] [--limit SECONDS] [--only FAMILY] [--solvers A,B]
#include "albf/almost_linear.hpp"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#ifdef ALBF_DUONG
#include "negsssp.hpp"
#endif

namespace {
using albf::Vertex;
using albf::Weight;
using Clock = std::chrono::steady_clock;
using Id = std::uint32_t;
constexpr Weight far = std::numeric_limits<Weight>::max();
constexpr Id nil = std::numeric_limits<Id>::max();
using Edges = std::vector<albf::Edge>;

struct Answer {
  enum Kind { distances, negative_cycle, timeout, unsupported } kind = distances;
  std::vector<Weight> distance; // far for an unreachable vertex
  std::uint64_t arc_scans = 0;  // baselines only
};

struct Instance {
  std::string family;
  albf::DirectedGraph graph;
  Vertex source = 0;
};

template <class F> double seconds(F&& run) {
  const auto start = Clock::now();
  run();
  return std::chrono::duration<double>(Clock::now() - start).count();
}

// ---------------------------------------------------------------- baselines

struct Arc {
  Id head;
  Weight weight;
};

// Outgoing arcs grouped by tail with one counting sort.
struct Rows {
  std::vector<Id> first;
  std::vector<Arc> arcs;
  explicit Rows(const albf::DirectedGraph& graph)
      : first(graph.vertex_count() + 2), arcs(graph.edge_count()) {
    for (const auto& e : graph.edges()) ++first[e.from + 2];
    for (std::size_t v = 2; v < first.size(); ++v) first[v] += first[v - 1];
    for (const auto& e : graph.edges()) arcs[first[e.from + 1]++] = {static_cast<Id>(e.to), e.weight};
    first.pop_back();
  }
};

struct Deadline {
  Clock::time_point end;
  std::uint32_t ticks = 0;
  bool passed() { return (++ticks & 1023U) == 0 && Clock::now() > end; }
};

struct Queue { // each vertex is queued at most once
  std::vector<Id> slots;
  std::vector<char> queued;
  std::size_t head = 0, size = 0;
  explicit Queue(std::size_t n) : slots(n), queued(n) {}
  void push(Id v) {
    if (queued[v]) return;
    queued[v] = 1;
    std::size_t at = head + size++;
    slots[at >= slots.size() ? at - slots.size() : at] = v;
  }
  Id pop() {
    const Id v = slots[head];
    head = head + 1 == slots.size() ? 0 : head + 1;
    --size;
    queued[v] = 0;
    return v;
  }
};

// The textbook: passes over the edge list in input order until nothing changes.
Answer bellman_ford(const albf::DirectedGraph& graph, Vertex source, Clock::time_point end) {
  const auto& edges = graph.edges();
  Answer a;
  auto& d = a.distance;
  d.assign(graph.vertex_count(), far);
  d[source] = 0;
  for (std::size_t pass = 0; pass < d.size(); ++pass) {
    bool changed = false;
    for (const auto& e : edges)
      if (d[e.from] != far && d[e.from] + e.weight < d[e.to]) d[e.to] = d[e.from] + e.weight, changed = true;
    a.arc_scans += edges.size();
    if (!changed) return a;
    if (Clock::now() > end) return {Answer::timeout, {}, a.arc_scans};
  }
  return {Answer::negative_cycle, {}, a.arc_scans};
}

// Bellman-Ford with a FIFO queue (SPFA). A label whose walk has n edges
// witnesses a negative cycle.
Answer spfa(const albf::DirectedGraph& graph, Vertex source, Clock::time_point end) {
  const Rows rows(graph);
  const Id n = static_cast<Id>(graph.vertex_count());
  Answer a;
  auto& d = a.distance;
  d.assign(n, far);
  d[source] = 0;
  std::vector<Id> hops(n);
  Queue queue(n);
  queue.push(static_cast<Id>(source));
  Deadline deadline{end};
  while (queue.size) {
    const Id u = queue.pop();
    if (deadline.passed()) return {Answer::timeout, {}, a.arc_scans};
    const Weight du = d[u];
    for (Id i = rows.first[u]; i < rows.first[u + 1]; ++i) {
      const Arc arc = rows.arcs[i];
      if (du + arc.weight >= d[arc.head]) continue;
      d[arc.head] = du + arc.weight;
      if ((hops[arc.head] = hops[u] + 1) >= n) return {Answer::negative_cycle, {}, a.arc_scans};
      queue.push(arc.head);
    }
    a.arc_scans += rows.first[u + 1] - rows.first[u];
  }
  return a;
}

// SPFA with Tarjan's subtree disassembly (BFCT). The shortest-path tree is a
// preorder list. Improving v removes the subtree of v, whose labels are now
// stale. If the improving tail is in that subtree, the tree closes a negative
// cycle. It gives up after `budget` arc scans and can return the depths of
// the vertices in its final tree.
Answer bfct(const albf::DirectedGraph& graph, Vertex source, Clock::time_point end,
            std::uint64_t budget = std::numeric_limits<std::uint64_t>::max(), std::vector<Id>* depths = nullptr) {
  const Rows rows(graph);
  const Id n = static_cast<Id>(graph.vertex_count());
  Answer a;
  auto& d = a.distance;
  d.assign(n, far);
  d[source] = 0;
  std::vector<Id> depth(n), before(n, nil), after(n, nil);
  std::vector<char> in_tree(n);
  in_tree[source] = 1;
  Queue queue(n);
  queue.push(static_cast<Id>(source));
  Deadline deadline{end};
  while (queue.size) {
    const Id u = queue.pop();
    if (!in_tree[u]) continue;
    if (a.arc_scans > budget || deadline.passed()) return {Answer::timeout, {}, a.arc_scans};
    const Weight du = d[u];
    for (Id i = rows.first[u]; i < rows.first[u + 1]; ++i) {
      const Id v = rows.arcs[i].head;
      if (du + rows.arcs[i].weight >= d[v]) continue;
      if (v == u) return {Answer::negative_cycle, {}, a.arc_scans};
      if (in_tree[v]) {
        Id next = after[v];
        for (; next != nil && depth[next] > depth[v]; next = after[next]) {
          if (next == u) return {Answer::negative_cycle, {}, a.arc_scans};
          in_tree[next] = 0;
          ++a.arc_scans;
        }
        if (before[v] == nil) return {Answer::negative_cycle, {}, a.arc_scans}; // v is the source
        after[before[v]] = next;
        if (next != nil) before[next] = before[v];
      }
      d[v] = du + rows.arcs[i].weight;
      depth[v] = depth[u] + 1;
      before[v] = u;
      after[v] = after[u];
      if (after[u] != nil) before[after[u]] = v;
      after[u] = v;
      in_tree[v] = 1;
      queue.push(v);
    }
    a.arc_scans += rows.first[u + 1] - rows.first[u];
  }
  if (depths) *depths = std::move(depth);
  return a;
}

// Goldberg and Radzik's variant. Each pass orders the vertices reachable from
// the labeled ones along arcs of nonpositive reduced cost and scans them in
// that order. A cycle of such arcs with a negative one is a negative cycle.
Answer goldberg_radzik(const albf::DirectedGraph& graph, Vertex source, Clock::time_point end) {
  const Rows rows(graph);
  const Id n = static_cast<Id>(graph.vertex_count());
  Answer a;
  auto& d = a.distance;
  d.assign(n, far);
  d[source] = 0;
  enum : char { idle, labeled, on_path, ordered };
  std::vector<char> state(n, idle);
  std::vector<Id> cursor(n), negative(n); // negative arcs on the search path to a vertex
  std::vector<Id> labels{static_cast<Id>(source)}, path, order;
  state[source] = labeled;
  Deadline deadline{end};
  for (Id pass = 0; !labels.empty(); ++pass) {
    if (pass > n) return {Answer::negative_cycle, {}, a.arc_scans};
    while (!labels.empty()) {
      Id u = labels.back();
      labels.pop_back();
      if (state[u] != labeled) continue;
      bool improves = false;
      for (Id i = rows.first[u]; i < rows.first[u + 1] && !improves; ++i)
        improves = d[u] + rows.arcs[i].weight < d[rows.arcs[i].head];
      a.arc_scans += rows.first[u + 1] - rows.first[u];
      if (!improves) {
        state[u] = idle;
        continue;
      }
      state[u] = on_path, cursor[u] = rows.first[u], negative[u] = 0;
      for (;;) { // depth-first search
        bool descended = false;
        while (cursor[u] < rows.first[u + 1]) {
          const Arc arc = rows.arcs[cursor[u]++];
          const Weight label = d[u] + arc.weight;
          if (label > d[arc.head] || state[arc.head] == ordered) continue;
          const bool strict = label < d[arc.head];
          if (state[arc.head] == on_path) {
            if (strict || negative[u] > negative[arc.head]) return {Answer::negative_cycle, {}, a.arc_scans};
            continue; // a cycle of weight zero
          }
          path.push_back(u);
          negative[arc.head] = negative[u] + strict;
          u = arc.head;
          // An unreached vertex gets its label when its parent is scanned.
          state[u] = on_path, cursor[u] = rows.first[d[u] == far ? u + 1 : u];
          descended = true;
          break;
        }
        if (descended) continue;
        a.arc_scans += rows.first[u + 1] - rows.first[u];
        state[u] = ordered;
        order.push_back(u);
        if (path.empty()) break;
        u = path.back();
        path.pop_back();
      }
    }
    while (!order.empty()) {
      const Id u = order.back();
      order.pop_back();
      state[u] = idle;
      if (deadline.passed()) return {Answer::timeout, {}, a.arc_scans};
      const Weight du = d[u];
      for (Id i = rows.first[u]; i < rows.first[u + 1]; ++i) {
        const Arc arc = rows.arcs[i];
        if (du + arc.weight >= d[arc.head]) continue;
        d[arc.head] = du + arc.weight;
        if (state[arc.head] == idle) state[arc.head] = labeled, labels.push_back(arc.head);
      }
      a.arc_scans += rows.first[u + 1] - rows.first[u];
    }
  }
  return a;
}

// ------------------------------------------------------------------ solvers

Answer from_labels(const albf::SsspResult& result) {
  Answer a;
  if (result.status == albf::SsspStatus::reachable_negative_cycle) return {Answer::negative_cycle, {}, 0};
  a.distance.resize(result.distance.size());
  for (std::size_t v = 0; v < a.distance.size(); ++v)
    a.distance[v] = result.distance[v].kind == albf::DistanceKind::finite ? result.distance[v].value : far;
  return a;
}

struct Solver {
  const char* name;
  std::function<Answer(const Instance&, Clock::time_point, double&)> run;
};

template <class F> Solver baseline(const char* name, F solve) {
  return {name, [solve](const Instance& in, Clock::time_point end, double& time) {
            Answer a;
            time = seconds([&] { a = solve(in.graph, in.source, end); });
            return a;
          }};
}

template <class F> Solver library(const char* name, F solve) {
  return {name, [solve](const Instance& in, Clock::time_point, double& time) {
            const auto graph = in.graph; // a cold adjacency index for every run
            albf::AlmostLinearResult result;
            time = seconds([&] { result = solve(graph, in.source); });
            return from_labels(result.sssp);
          }};
}

std::vector<Solver> solvers() {
  std::vector<Solver> all{
      baseline("bellman-ford", bellman_ford),
      baseline("spfa", spfa),
      baseline("bfct", [](const albf::DirectedGraph& g, Vertex s, Clock::time_point end) { return bfct(g, s, end); }),
      baseline("goldberg-radzik", goldberg_radzik),
      library("albf", [](const albf::DirectedGraph& g, Vertex s) { return albf::almost_linear_bellman_ford(g, s); }),
      library("albf-cpp",
              [](const albf::DirectedGraph& g, Vertex s) { return albf::reference::almost_linear_bellman_ford(g, s); }),
      // BFCT with a budget of 2 m bits(n) arc scans proposes an order of the
      // input, and the verified solver computes the answer. When BFCT finds
      // distances, the edges are sorted by the depth of their tails in its
      // tree. One forward pass in that order computes the distances, so the
      // input-order certificate of the solver succeeds after two passes.
      // Otherwise the solver gets the edges as they are.
      {"bfct-order-albf",
       [](const Instance& in, Clock::time_point, double& time) {
         albf::AlmostLinearResult result;
         time = seconds([&] {
           const auto& edges = in.graph.edges();
           const std::size_t n = in.graph.vertex_count();
           std::uint64_t bits = 0;
           for (auto size = n; size > 0; size >>= 1) ++bits;
           std::vector<Id> depth;
           const Answer guess = bfct(in.graph, in.source, Clock::time_point::max(), 2 * bits * edges.size(), &depth);
           if (guess.kind != Answer::distances) {
             result = albf::almost_linear_bellman_ford(in.graph, in.source);
             return;
           }
           const auto key = [&](const albf::Edge& e) { return guess.distance[e.from] == far ? n : depth[e.from]; };
           std::vector<std::size_t> start(n + 2);
           for (const auto& e : edges) ++start[key(e) + 1];
           for (std::size_t k = 1; k < start.size(); ++k) start[k] += start[k - 1];
           Edges sorted(edges.size());
           for (const auto& e : edges) sorted[start[key(e)]++] = e;
           albf::DirectedGraph ordered(n);
           for (const auto& e : sorted) ordered.add_edge(e.from, e.to, e.weight);
           result = albf::almost_linear_bellman_ford(ordered, in.source);
         });
         return from_labels(result.sssp);
       }},
  };
#ifdef ALBF_DUONG
  // A direct implementation of arXiv:2609.05590. It rejects large weights.
  all.push_back({"duong", [](const Instance& in, Clock::time_point, double& time) {
                   std::vector<negsssp::Edge> edges;
                   for (const auto& e : in.graph.edges())
                     edges.push_back({static_cast<int>(e.from), static_cast<int>(e.to), e.weight});
                   negsssp::Result result;
                   try {
                     time = seconds([&] {
                       result = negsssp::shortest_paths(static_cast<int>(in.graph.vertex_count()), edges,
                                                        static_cast<int>(in.source));
                     });
                   } catch (const std::overflow_error&) {
                     time = 0;
                     return Answer{Answer::unsupported, {}, 0};
                   }
                   if (result.negative_cycle) return Answer{Answer::negative_cycle, {}, 0};
                   Answer a;
                   a.distance.assign(result.dist.begin(), result.dist.end());
                   for (auto& x : a.distance)
                     if (x == negsssp::kInf) x = far;
                   return a;
                 }});
#endif
  return all;
}

// ---------------------------------------------------------------- instances

struct Random { // SplitMix64, so that the graphs do not depend on the standard library
  std::uint64_t state;
  std::uint64_t next() {
    std::uint64_t z = state += UINT64_C(0x9e3779b97f4a7c15);
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
  }
  std::uint64_t below(std::uint64_t bound) {
    const std::uint64_t threshold = (UINT64_C(0) - bound) % bound;
    for (;;)
      if (const auto x = next(); x >= threshold) return x % bound;
  }
  Weight between(Weight low, Weight high) { return low + static_cast<Weight>(below(static_cast<std::uint64_t>(high - low) + 1)); }
  template <class T> void shuffle(std::vector<T>& items) {
    for (std::size_t i = items.size(); i > 1; --i) std::swap(items[i - 1], items[below(i)]);
  }
};

Instance instance(std::string family, std::size_t n, const Edges& edges, Vertex source = 0) {
  Instance in{std::move(family), albf::DirectedGraph(n), source};
  for (const auto& e : edges) in.graph.add_edge(e.from, e.to, e.weight);
  return in;
}

// A random graph in which every vertex is reachable, with weights
// cost + price(head) - price(tail): many negative edges and no negative cycle.
// With a planted cycle of weight -1 it has one.
Instance random_prices(std::size_t n, bool cycle) {
  Random random{n + cycle};
  std::vector<Weight> price(n);
  for (auto& p : price) p = random.between(0, 1000);
  Edges edges;
  const auto add = [&](Vertex u, Vertex v, Weight cost) { edges.push_back({u, v, cost + price[v] - price[u]}); };
  for (Vertex v = 1; v < n; ++v) add(random.below(v), v, random.between(0, 100));
  while (edges.size() < 4 * n) {
    const Vertex u = random.below(n), v = random.below(n);
    if (u != v) add(u, v, random.between(0, 100));
  }
  if (cycle) {
    std::vector<Vertex> ring(n);
    for (Vertex v = 0; v < n; ++v) ring[v] = v;
    random.shuffle(ring);
    ring.resize(16);
    for (std::size_t i = 0; i < ring.size(); ++i) add(ring[i], ring[(i + 1) % ring.size()], i == 0 ? -1 : 0);
  }
  random.shuffle(edges);
  return instance(cycle ? "random-negative-cycle" : "random-prices", n, edges);
}

// Energy use of an electric vehicle on a grid of roads: a positive cost per
// road plus the change in height, which is negative downhill. Row-major order.
Instance terrain_grid(std::size_t side) {
  Random random{side};
  const auto wave = [](std::size_t t, std::size_t period, Weight amplitude) {
    const auto phase = static_cast<Weight>(t % period), half = static_cast<Weight>(period / 2);
    return amplitude * (phase < half ? phase : static_cast<Weight>(period) - phase) / half;
  };
  const auto height = [&](std::size_t x, std::size_t y) {
    return wave(x + 2 * y, 64, 160) + wave(3 * x + 5 * side - y, 48, 96);
  };
  Edges edges;
  const auto road = [&](std::size_t x, std::size_t y, std::size_t x2, std::size_t y2) {
    edges.push_back({y * side + x, y2 * side + x2, random.between(1, 10) + height(x2, y2) - height(x, y)});
  };
  for (std::size_t y = 0; y < side; ++y)
    for (std::size_t x = 0; x < side; ++x) {
      if (x + 1 < side) road(x, y, x + 1, y), road(x + 1, y, x, y);
      if (y + 1 < side) road(x, y, x, y + 1), road(x, y + 1, x, y);
    }
  return instance("terrain-grid", side * side, edges);
}

// A feasible system of difference constraints (a simple temporal network).
// Event 0 is the origin and every event lies in [0, horizon] after it. A
// constraint low <= x_j - x_i <= high gives the edges i -> j of weight high
// and j -> i of weight -low. The distances are the latest feasible times.
Instance constraints(std::size_t n) {
  Random random{n};
  constexpr Weight horizon = Weight{1} << 19;
  std::vector<Weight> time(n);
  for (Vertex v = 1; v < n; ++v) time[v] = random.between(0, horizon);
  Edges edges;
  for (Vertex v = 1; v < n; ++v) edges.push_back({0, v, horizon}), edges.push_back({v, 0, 0});
  while (edges.size() < 5 * n) {
    const Vertex i = 1 + random.below(n - 1), j = 1 + random.below(n - 1);
    if (i == j) continue;
    const Weight gap = time[j] - time[i];
    edges.push_back({i, j, gap + random.between(0, 30)});
    edges.push_back({j, i, random.between(0, 30) - gap});
  }
  return instance("difference-constraints", n, edges);
}

// A chain of edges of weight -1 with a back edge of weight 2 beside each, and
// an expensive edge from the source to every vertex. Queue-based Bellman-Ford
// lowers every label once per round.
Instance spoked_chain(std::size_t n) {
  Edges edges;
  for (Vertex v = n - 1; v > 1; --v) edges.push_back({0, v, 8 * static_cast<Weight>(n)});
  for (Vertex v = n - 1; v > 0; --v) edges.push_back({v - 1, v, -1});
  for (Vertex v = 1; v < n; ++v) edges.push_back({v, v - 1, 2});
  return instance("spoked-chain", n, edges);
}

// A chain of edges of weight -1 with random forward shortcuts of weight 0 and
// backward edges of weight n, in random order.
Instance shortcut_chain(std::size_t n) {
  Random random{n};
  Edges edges;
  for (Vertex v = 1; v < n; ++v) edges.push_back({v - 1, v, -1});
  for (std::size_t i = 0; i < n; ++i) {
    const Vertex u = random.below(n), v = random.below(n);
    if (u != v) edges.push_back({u, v, u < v ? 0 : static_cast<Weight>(n)});
  }
  random.shuffle(edges);
  return instance("shortcut-chain", n, edges);
}

// The acyclic families of Cherkassky, Georgiadis, Goldberg, Tarjan and Werneck
// (JEA 2009), each hard for one label-correcting algorithm, as generated by
// Cassis, Karrenbauer, Nusser and Rinaldi (SEA 2025). The source is the vertex
// where the hard behavior starts. `augmented` adds five times as many random
// edges of weight 6k, which makes the graph strongly connected without a
// negative cycle, and renames the vertices at random.
Instance hard_family(const std::string& name, std::size_t edges_wanted, bool augmented) {
  Edges edges;
  std::size_t n = 0, k = 0;
  Vertex source = 0;
  const auto arc = [&](std::size_t u, std::size_t v, Weight w) { edges.push_back({u, v, w}); };
  const auto size = [&](std::size_t edges_per_k) { return k = std::max<std::size_t>(4, edges_wanted / edges_per_k / (augmented ? 6 : 1)); };
  if (name == "bfct") {
    n = 4 * size(5) - 1, source = 3 * k - 3;
    for (std::size_t i = 0; i + 3 < 3 * k; ++i) arc(i + 1, i, -1);
    for (std::size_t i = 0; i + 2 < 3 * k; i += 3) arc(i, 3 * k - 2, -1);
    for (std::size_t i = 3 * k - 1; i < n; ++i) arc(3 * k - 2, i, -1);
  } else if (name == "gor") {
    n = 2 * size(3) + 1;
    arc(0, 1, -3 * static_cast<Weight>(k)), arc(0, k, -1);
    for (std::size_t i = 1; i + 1 < k; ++i) arc(i, i + 1, 1);
    for (std::size_t i = 0; i < k; ++i) arc(k, k + 1 + i, -1);
    for (std::size_t i = 2; i <= k; ++i) arc(i - 1, k, 2 * static_cast<Weight>(k - i));
  } else if (name == "rd" || name == "rdb") {
    n = name == "rd" ? 2 * size(3) : 3 * size(5) + 1;
    for (std::size_t i = 0; i < k; ++i) arc(2 * i, 2 * i + 1, -1);
    for (std::size_t i = 0; i + 1 < k; ++i) arc(2 * i + 1, 2 * i + 2, -1), arc(2 * i, 2 * i + 2, -1);
    if (name == "rdb") {
      for (std::size_t i = 0; i < k; ++i) arc(2 * i + 1, 2 * k, -1);
      for (std::size_t i = 2 * k + 1; i < n; ++i) arc(2 * k, i, -1);
    }
  } else if (name == "dfs") {
    n = 2 * size(4);
    for (std::size_t i = 0; i + 1 < k; ++i) arc(i, i + 1, -1), arc(i + k, i + k + 1, -1), arc(i + k, i + 1, -1);
    for (std::size_t i = 0; i < k; ++i) arc(i, i + k, -1);
  } else {
    throw std::invalid_argument("unknown hard family " + name);
  }
  if (augmented) {
    Random random{edges_wanted};
    for (std::size_t extra = 5 * edges.size(); extra > 0;) {
      const Vertex u = random.below(n), v = random.below(n);
      if (u != v) edges.push_back({u, v, 6 * static_cast<Weight>(k)}), --extra;
    }
    std::vector<Vertex> rename(n);
    for (Vertex v = 0; v < n; ++v) rename[v] = v;
    random.shuffle(rename);
    for (auto& e : edges) e.from = rename[e.from], e.to = rename[e.to];
    source = rename[source];
  }
  std::sort(edges.begin(), edges.end(), [](const albf::Edge& a, const albf::Edge& b) {
    return a.from != b.from ? a.from < b.from : a.to != b.to ? a.to < b.to : a.weight < b.weight;
  });
  return instance((augmented ? "augmented-" : "bad-") + name, n, edges, source);
}

std::vector<std::function<Instance(std::size_t)>> families() {
  // The argument is a number of vertices. The hard families get four times
  // as many edges.
  std::vector<std::function<Instance(std::size_t)>> all{
      [](std::size_t n) { return random_prices(n, false); },
      [](std::size_t n) {
        std::size_t side = 1;
        while (side * side < n) side *= 2;
        return terrain_grid(side);
      },
      constraints,
      [](std::size_t n) { return random_prices(n, true); },
      spoked_chain,
      shortcut_chain,
  };
  for (const bool augmented : {false, true})
    for (const char* name : {"bfct", "gor", "rd", "rdb", "dfs"})
      all.push_back([=](std::size_t edges) { return hard_family(name, 4 * edges, augmented); });
  return all;
}

// ------------------------------------------------------------- measurement

bool same(const Answer& a, const Answer& b) { return a.kind == b.kind && a.distance == b.distance; }

// Small random graphs, with and without negative cycles, checked against the
// textbook algorithm.
void self_test(const std::vector<Solver>& all) {
  Random random{1};
  for (int round = 0; round < 400; ++round) {
    const std::size_t n = 2 + random.below(24);
    Edges edges;
    for (std::size_t m = n + random.below(3 * n); m > 0; --m)
      edges.push_back({random.below(n), random.below(n), random.between(round % 2 ? -2 : -1, 12)});
    const auto in = instance("self-test", n, edges, random.below(n));
    Answer expected;
    for (const auto& solver : all) {
      double time;
      const auto answer = solver.run(in, Clock::now() + std::chrono::seconds(10), time);
      if (&solver == &all.front()) expected = answer;
      if (answer.kind != Answer::unsupported && !same(answer, expected))
        throw std::runtime_error(std::string("self-test: wrong answer from ") + solver.name);
    }
  }
}

} // namespace

int main(int argc, char** argv) {
  try {
    double limit = 30;
    bool quick = false;
    std::string only, chosen;
    for (int i = 1; i < argc; ++i) {
      const std::string arg = argv[i];
      if (arg == "--quick") quick = true;
      else if (arg == "--limit" && i + 1 < argc) limit = std::atof(argv[++i]);
      else if (arg == "--only" && i + 1 < argc) only = argv[++i];
      else if (arg == "--solvers" && i + 1 < argc) chosen = "," + std::string(argv[++i]) + ",";
      else throw std::runtime_error("usage: benchmark_practical [--quick] [--limit SECONDS] [--only FAMILY] [--solvers A,B]");
    }
    auto all = solvers();
    self_test(all);
    if (!chosen.empty())
      all.erase(std::remove_if(all.begin(), all.end(),
                               [&](const Solver& s) { return chosen.find("," + std::string(s.name) + ",") == std::string::npos; }),
                all.end());
    std::printf("family,n,m,solver,status,seconds,runs,arc_scans\n");
    const std::vector<std::size_t> sizes = quick ? std::vector<std::size_t>{1 << 10, 1 << 12}
                                                 : std::vector<std::size_t>{1 << 14, 1 << 16, 1 << 18};
    for (const auto& family : families()) {
      std::vector<bool> gave_up(all.size()); // a baseline that timed out skips the larger sizes
      for (const auto size : sizes) {
        const auto in = family(size);
        if (in.family.find(only) == std::string::npos) break;
        Answer expected;
        bool have_expected = false;
        for (std::size_t s = 0; s < all.size(); ++s) {
          std::vector<double> times;
          Answer answer{Answer::timeout, {}, 0};
          for (double total = 0; !gave_up[s] && times.size() < 5 && total < 1;) {
            double time;
            answer = all[s].run(in, Clock::now() + std::chrono::duration_cast<Clock::duration>(
                                                       std::chrono::duration<double>(limit)), time);
            if (answer.kind == Answer::timeout || answer.kind == Answer::unsupported) {
              times.clear();
              break;
            }
            if (have_expected && !same(answer, expected))
              throw std::runtime_error("different answers on " + in.family + " from " + all[s].name);
            if (!have_expected) expected = answer, have_expected = true;
            times.push_back(time);
            total += time;
          }
          if (answer.kind == Answer::timeout) gave_up[s] = true;
          std::sort(times.begin(), times.end());
          static const char* const status[] = {"distances", "negative-cycle", "timeout", "unsupported"};
          std::printf("%s,%zu,%zu,%s,%s,%.6f,%zu,%llu\n", in.family.c_str(), in.graph.vertex_count(),
                      in.graph.edge_count(), all[s].name, status[answer.kind],
                      times.empty() ? 0.0 : times[times.size() / 2], times.size(),
                      static_cast<unsigned long long>(answer.arc_scans));
          std::fflush(stdout);
        }
      }
    }
  } catch (const std::exception& e) {
    std::fprintf(stderr, "%s\n", e.what());
    return 1;
  }
  return 0;
}
