#include "mikan/mikan.hpp"
#include "ball_radix_queue.hpp"
#include "solver_internal.hpp"
#include "three_vertex_inputs.hpp"

#include <iostream>
#include <limits>
#include <random>
#include <set>
#include <stdexcept>

namespace mikan::detail {
void verify_integer_overlap_for_testing();
void verify_stages_for_testing();
void verify_band_for_testing();
void verify_deep_for_testing();
void verify_residue_scaling_for_testing();
}

namespace {
using namespace mikan;

void check(bool ok, const char *message) {
  if (!ok) throw std::runtime_error(message);
}

SolverStats compare(const DirectedGraph &g, Vertex source) {
  auto result = reference::shortest_paths(g, source);
  const auto reference = bellman_ford(g, source);
  for (auto schedule : {BellmanFordSchedule::shuffled, BellmanFordSchedule::alternating,
                        BellmanFordSchedule::frontier}) {
    BellmanFordStats stats;
    const auto other = bellman_ford(g, source, stats, schedule, 42);
    check(other.status == reference.status && other.distance.size() == reference.distance.size(),
          "Bellman-Ford schedules disagree on cycle status or output size");
    for (Vertex i = 0; i < other.distance.size(); ++i) {
      const auto &a = other.distance[i], &b = reference.distance[i];
      check(a.kind == b.kind && (a.kind != DistanceKind::finite || a.value == b.value),
            "Bellman-Ford schedules disagree on labels");
    }
  }
  const auto sparse = reference::shortest_paths_sparse(g, source);
  check(result.sssp.status == reference.status && sparse.sssp.status == reference.status,
        "cycle status differs");
  check(sparse.stats.alternating_passes == result.stats.alternating_passes &&
        sparse.stats.edge_scans == result.stats.edge_scans,
        "sparse and dense entries performed different search work");
  if (reference.status == SsspStatus::success) {
    check(result.sssp.distance.size() == reference.distance.size(), "wrong dense size");
    std::size_t reached = 0;
    for (Vertex i = 0; i < reference.distance.size(); ++i) {
      auto a = result.sssp.distance[i], b = reference.distance[i];
      check(a.kind == b.kind && (a.kind != DistanceKind::finite || a.value == b.value),
            "distance differs from Bellman-Ford");
      if (b.kind == DistanceKind::finite) {
        check(reached < sparse.sssp.distance.size() && sparse.sssp.distance[reached].vertex == i &&
              sparse.sssp.distance[reached].distance == b.value, "sparse label or order differs");
        ++reached;
      }
    }
    check(reached == sparse.sssp.distance.size(), "unexpected sparse labels");
  } else {
    check(result.sssp.distance.empty() && sparse.sssp.distance.empty(), "cycle result has labels");
  }
  return result.stats;
}

void differential() {
  for_each_three_vertex_input(compare);
  SolverStats band;
  std::mt19937_64 rng(32451);
  for (int trial = 0; trial < 1200; ++trial) {
    const Vertex n = 2 + rng() % 72, source = rng() % n;
    DirectedGraph g(n);
    std::vector<Weight> price(n);
    for (auto &p : price) p = static_cast<Weight>(rng() % 1999) - 999;
    for (Vertex i = 0; i < 4 * n; ++i) {
      const Vertex u = rng() % n, v = rng() % n;
      g.add_edge(u, v, price[v] - price[u] + static_cast<Weight>(rng() % 10));
    }
    if (trial % 3 == 0) {
      const auto e = g.edge(rng() % g.edge_count());
      g.add_edge(e.to, e.from, -e.weight - 1);
    }
    const auto stats = compare(g, source);
    band.band_light += stats.band_light;
    band.band_heavy += stats.band_heavy;
    band.band_inner_merges += stats.band_inner_merges;
    band.band_outer_merges += stats.band_outer_merges;
    const auto oracle = bellman_ford(g, source);
    // Each constructor without the FIFO repair of the reference entry.
    for (auto solver : {detail::staged_sparse, detail::local_sparse, detail::band_sparse,
                        detail::deep_sparse}) {
      const auto other = solver(g, source).sssp;
      check(other.status == oracle.status, "constructor cycle status differs");
      std::size_t i = 0;
      if (oracle.status == SsspStatus::success)
        for (Vertex v = 0; v < n; ++v) {
          if (oracle.distance[v].kind != DistanceKind::finite) continue;
          check(i < other.distance.size() && other.distance[i].vertex == v &&
                other.distance[i].distance == oracle.distance[v].value, "constructor distance differs");
          ++i;
        }
      check(i == other.distance.size(), "extra labels from a constructor");
    }
  }
  check(band.band_light && band.band_heavy && band.band_outer_merges,
        "random inputs missed a band outcome");
}

void rounding_and_recursion() {
  constexpr Vertex n = 129;
  DirectedGraph g(n);
  for (Vertex i = n - 1; i > 0; --i) g.add_edge(0, i, 2 * n);
  for (Vertex i = n - 1; i > 0; --i) g.add_edge(i - 1, i, -1);
  for (Vertex i = 1; i < n; ++i) g.add_edge(i, i - 1, 2);
  g.add_edge(n - 1, 0, n - 1);
  const auto dense = compare(g, 0);
  check(dense.alternating_scan_solved && dense.alternating_passes == 3, "expected third-pass certificate");
  const auto sparse = reference::shortest_paths_sparse(g, 0);
  check(sparse.stats.alternating_scan_solved && sparse.stats.integer_scales == 0,
        "sparse entry missed its third-pass certificate");

  DirectedGraph hard(n);
  for (Vertex i = n - 1; i > 0; --i) hard.add_edge(0, i, 2 * n);
  for (unsigned parity : {0u, 1u})
    for (Vertex i = n - 1; i > 0; --i)
      if (i % 2 == parity) hard.add_edge(i - 1, i, -1);
  for (Vertex i = 1; i < n; ++i) hard.add_edge(i, i - 1, 2);
  const auto stats = compare(hard, 0);
  check(stats.integer_scales && stats.ordered_merges && !stats.ordered_scan_solved,
        "expected scaling and ordered decomposition");
  g.add_edge(n - 1, 0, n - 2);
  compare(g, 0);
}

void radix_records() {
  using Queue = detail::BallRadixQueue;
  std::mt19937 rng(20261207);
  for (std::size_t cap : {0, 1, 15, 16, 255, 256, 65536}) {
    Queue queue(cap);
    for (unsigned trial = 0; trial < 4; ++trial) {
      std::multiset<Queue::Entry> live;
      std::size_t last = 0;
      auto extract = [&] {
        const auto entry = queue.pop();
        check(entry.first == live.begin()->first && live.count(entry), "radix extraction lost a record");
        live.erase(live.find(entry));
        last = entry.first;
      };
      for (unsigned i = 0; i < 200; ++i) {
        Queue::Entry entry{last + rng() % (cap - last + 1), rng() % 8};
        queue.push(entry);
        live.insert(entry);
        if (i % 3 == 0) extract();
      }
      if (trial % 2 == 0) {
        while (!live.empty()) extract();
        check(queue.empty(), "empty radix queue retained a bucket");
      }
      queue.clear();
      check(queue.empty(), "interrupted radix search retained a bucket");
    }
  }
}

void baseline_schedules() {
  constexpr Vertex n = 32;
  DirectedGraph g(n);
  for (Vertex v = n - 1; v > 0; --v) g.add_edge(v - 1, v, -1);
  BellmanFordStats plain, alternating, frontier, shuffled, replay;
  (void)bellman_ford(g, 0, plain);
  (void)bellman_ford(g, 0, alternating, BellmanFordSchedule::alternating);
  (void)bellman_ford(g, 0, frontier, BellmanFordSchedule::frontier);
  (void)bellman_ford(g, 0, shuffled, BellmanFordSchedule::shuffled, 17);
  (void)bellman_ford(g, 0, replay, BellmanFordSchedule::shuffled, 17);
  check(plain.relaxation_passes == n - 1 && alternating.relaxation_passes == 3,
        "expected reverse scan to propagate the chain in one pass");
  check(frontier.edge_scans == 2 * (n - 1), "frontier missed or rescanned chain arcs");
  check(shuffled.relaxation_passes == replay.relaxation_passes &&
        shuffled.edge_scans == replay.edge_scans, "shuffle seed did not replay");
}

void bounded_scans() {
  // From source 2, path edges appear in positions 1, 3, 0, 2. The last
  // distance improves on the third pass, so the fallback must certify it.
  DirectedGraph g(5);
  g.add_edge(0, 1, -1);
  g.add_edge(2, 3, -1);
  g.add_edge(1, 4, -1);
  g.add_edge(3, 0, -1);
  auto stats = compare(g, 2);
  check(!stats.alternating_scan_solved && stats.alternating_passes == 3 &&
        stats.queue_scan_solved && stats.edge_scans == 3 * g.edge_count() + g.edge_count(),
        "uncertified third pass or missing fallback work");

  DirectedGraph easy(4);
  easy.add_edge(1, 2, -5);
  easy.add_edge(2, 3, 1);
  easy.add_edge(0, 0, -1);
  stats = compare(easy, 1);
  check(stats.alternating_passes == 2 && stats.alternating_scan_solved &&
        stats.edge_scans == 2 * easy.edge_count(), "unreachable cycle affected certificate");

  DirectedGraph trivial(1);
  auto zero = reference::shortest_paths(trivial, 0);
  check(zero.stats.alternating_scan_solved && zero.stats.alternating_passes == 1 &&
        zero.sssp.distance[0].value == 0, "empty graph did not certify the source");
  bool invalid_source = false;
  try { (void)reference::shortest_paths(trivial, 1); }
  catch (const std::out_of_range&) { invalid_source = true; }
  check(invalid_source, "invalid source reached the dense scan");
  invalid_source = false;
  try { (void)reference::shortest_paths_sparse(trivial, 1); }
  catch (const std::out_of_range&) { invalid_source = true; }
  check(invalid_source, "invalid source reached the sparse scan");

  DirectedGraph huge(std::numeric_limits<Vertex>::max());
  huge.add_edge(1, 1, -1);
  const auto cycle = reference::shortest_paths(huge, 1);
  check(cycle.sssp.status == SsspStatus::reachable_negative_cycle &&
        cycle.sssp.distance.empty() && cycle.stats.alternating_passes == 0,
        "allocated speculative dense labels for a sparse universe");
}

void index_order(Vertex count) {
  DirectedGraph g(count);
  const Vertex tail = count - 1;
  g.add_edge(tail, 1, 5);
  g.add_edge(0, tail, -1);
  g.add_edge(tail, 1, 2);
  const auto first = g.outgoing_edges(tail);
  check(first.size() == 2 && first.begin()[0] == 0 && first.begin()[1] == 2,
        "adjacency reordered parallel edges");
  g.add_edge(tail, 0, 9);
  const auto rebuilt = g.outgoing_edges(tail);
  check(rebuilt.size() == 3 && rebuilt.begin()[0] == 0 && rebuilt.begin()[1] == 2 &&
        rebuilt.begin()[2] == 3 && g.outgoing_edges(1).empty(), "incorrect rebuilt index");
}

void wide_and_sparse() {
  DirectedGraph g(4);
  g.add_edge(0, 3, INT64_MAX);
  g.add_edge(3, 2, 1);
  g.add_edge(2, 1, 1);
  g.add_edge(0, 1, INT64_MIN);
  g.add_edge(1, 2, INT64_MAX);
  g.add_edge(2, 3, 0);
  g.add_edge(3, 0, 1);
  const auto exact = reference::shortest_paths(g, 0);
  check(exact.stats.alternating_passes == 1 && !exact.stats.alternating_scan_solved,
        "intermediate overflow should abandon the first scan");
  check(exact.sssp.status == SsspStatus::success && exact.stats.integer_scales > 64,
        "expected full-width scaling");
  check(exact.sssp.distance.at(0).value == 0 && exact.sssp.distance.at(1).value == INT64_MIN &&
        exact.sssp.distance.at(2).value == -1 && exact.sssp.distance.at(3).value == -1,
        "incorrect rounding of full-width distances");
  const auto recovered = reference::shortest_paths_sparse(g, 0);
  check(recovered.sssp.status == SsspStatus::success && recovered.sssp.distance.size() == 4 &&
        recovered.stats.alternating_passes == 1 && !recovered.stats.alternating_scan_solved,
        "sparse scan failed to recover from an overflowing detour");
  for (Vertex v = 0; v < 4; ++v)
    check(recovered.sssp.distance[v].vertex == v &&
          recovered.sssp.distance[v].distance == exact.sssp.distance[v].value,
          "sparse recovery returned the wrong full-width label");
  g.add_edge(3, 0, 0);
  check(reference::shortest_paths(g, 0).sssp.status == SsspStatus::reachable_negative_cycle,
        "missed full-width negative cycle");
  const auto with_cycle = reference::shortest_paths_sparse(g, 0).sssp;
  check(with_cycle.status == SsspStatus::reachable_negative_cycle && with_cycle.distance.empty(),
        "sparse scan overflow hid a reachable negative cycle");

  const Vertex last = std::numeric_limits<Vertex>::max() - 1;
  DirectedGraph sparse(last + 1);
  sparse.add_edge(last, 5, 8);
  sparse.add_edge(last, 5, -7);
  sparse.add_edge(1, 1, INT64_MIN);
  auto labels = reference::shortest_paths_sparse(sparse, last).sssp.distance;
  check(labels.size() == 2 && labels[0].vertex == 5 && labels[0].distance == -7 &&
        labels[1].vertex == last && labels[1].distance == 0, "sparse labels or order");
  sparse.add_edge(5, 1, 0);
  check(reference::shortest_paths_sparse(sparse, last).sssp.status ==
        SsspStatus::reachable_negative_cycle, "missed minimum-weight self-loop");

  for (Weight edge : {INT64_MAX, INT64_MIN}) {
    DirectedGraph overflow(3);
    overflow.add_edge(0, 1, edge);
    overflow.add_edge(1, 2, edge > 0 ? 1 : -1);
    bool rejected = false;
    try { (void)reference::shortest_paths(overflow, 0); }
    catch (const std::overflow_error &) { rejected = true; }
    check(rejected, "unrepresentable output accepted");
    rejected = false;
    try { (void)reference::shortest_paths_sparse(overflow, 0); }
    catch (const std::overflow_error &) { rejected = true; }
    check(rejected, "unrepresentable sparse output accepted");
  }
}
} // namespace

int main() {
  try {
    mikan::detail::verify_integer_overlap_for_testing();
    mikan::detail::verify_stages_for_testing();
    mikan::detail::verify_band_for_testing();
    mikan::detail::verify_deep_for_testing();
    mikan::detail::verify_residue_scaling_for_testing();
    radix_records();
    baseline_schedules();
    bounded_scans();
    index_order(3);
    index_order(std::numeric_limits<Vertex>::max());
    differential();
    rounding_and_recursion();
    wide_and_sparse();
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
