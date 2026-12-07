// Differential test of the public (machine-checked) solver against the C++
// reference implementation and plain Bellman-Ford. The proofs establish the contract
// and the input checks; this checks the glue: the C declarations, the result layout,
// the frees and the mapping of statuses to exceptions.
#include <cstdio>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>

#include "albf/checked.hpp"
#include "../src/hint_abi.hpp"
#include "../src/verified_order.hpp"
#include "three_vertex_inputs.hpp"

namespace {

void check(bool ok, const std::string &what) {
  if (!ok) throw std::runtime_error(what);
}

bool same_dense(const albf::SsspResult &a, const albf::SsspResult &b) {
  if (a.status != b.status) return false;
  if (a.status == albf::SsspStatus::reachable_negative_cycle) return true;
  if (a.distance.size() != b.distance.size()) return false;
  for (std::size_t v = 0; v < a.distance.size(); ++v) {
    if (a.distance[v].kind != b.distance[v].kind) return false;
    if (a.distance[v].kind == albf::DistanceKind::finite && a.distance[v].value != b.distance[v].value)
      return false;
  }
  return true;
}

albf::DirectedGraph random_graph(std::mt19937_64 &rng, std::size_t n, std::size_t m, int low, int high) {
  albf::DirectedGraph g(n);
  for (std::size_t i = 0; i < m; ++i)
    g.add_edge(rng() % n, rng() % n, low + static_cast<int>(rng() % static_cast<unsigned>(high - low + 1)));
  return g;
}

} // namespace

int main() {
  {
    // A repeated ID and an invalid proposal must preserve the original arcs.
    const std::vector<albf::Edge> input{{0, 1, -7}, {1, 0, 8}, {0, 1, -4}};
    const std::vector<std::uint64_t> ids{2, 99, std::numeric_limits<std::uint64_t>::max(), 2};
    std::vector<albf::Edge> out(input.size() + ids.size());
    auto* filled = albf_hint_fill(input.data(), ids.data(), 3, 4, 7, out.data());
    check(filled == out.data(), "native prefix buffer address");
    const std::vector<std::size_t> order{2, 0, 0, 2, 0, 1, 2};
    for (std::size_t i = 0; i < order.size(); ++i) {
      const auto& e = input[order[i]];
      check(out[i].from == e.from && out[i].to == e.to && out[i].weight == e.weight,
            "native prefix changed an original edge");
    }
    albf::DirectedGraph graph(3);
    for (const auto& e : input) graph.add_edge(e.from, e.to, e.weight);
    const auto result = albf::detail::solve_dense_with_order(graph, 0, ids).sssp;
    check(same_dense(result, albf::bellman_ford(graph, 0)), "invalid IDs changed the dense answer");
    graph.add_edge(1, 0, 6);
    const auto cycle = albf::detail::solve_sparse_with_order(graph, 0, ids).sssp;
    check(cycle.status == albf::SsspStatus::reachable_negative_cycle && cycle.distance.empty(),
          "invalid IDs hid a negative cycle in the original suffix");
  }
  for_each_three_vertex_input([](const albf::DirectedGraph& graph, albf::Vertex source) {
    const auto expected = albf::bellman_ford(graph, source);
    check(same_dense(albf::checked_adaptive_sssp(graph, source).sssp, expected),
          "exhaustive checked dense answer differs");
    const auto sparse = albf::checked_adaptive_sssp_sparse(graph, source).sssp;
    check(sparse.status == expected.status, "exhaustive checked sparse status differs");
    std::size_t finite = 0;
    if (expected.status == albf::SsspStatus::success) {
      for (albf::Vertex v = 0; v < 3; ++v) {
        const auto label = expected.distance[v];
        if (label.kind != albf::DistanceKind::finite) continue;
        check(finite < sparse.distance.size() && sparse.distance[finite].vertex == v &&
                  sparse.distance[finite].distance == label.value,
              "exhaustive checked sparse distance differs");
        ++finite;
      }
    }
    check(finite == sparse.distance.size(), "exhaustive checked sparse count differs");
  });
  std::mt19937_64 rng(20261203);
  std::size_t cycles = 0, solved = 0;
  for (int round = 0; round < 400; ++round) {
    const std::size_t n = 1 + rng() % 60;
    const std::size_t m = rng() % (4 * n + 1);
    const int low = round % 3 == 0 ? -3 : (round % 3 == 1 ? -1 : 0);
    auto g = random_graph(rng, n, m, low, 20);
    const albf::Vertex s = rng() % n;
    const auto expect = albf::bellman_ford(g, s);
    const auto checked = albf::checked_adaptive_sssp(g, s).sssp;
    check(same_dense(checked, expect), "checked adaptive dense result differs");
    const auto certified_sparse = albf::checked_adaptive_sssp_sparse(g, s).sssp;
    const auto dense = albf::almost_linear_bellman_ford(g, s).sssp;
    check(same_dense(expect, dense), "dense answer differs in round " + std::to_string(round));
    const auto sparse = albf::almost_linear_bellman_ford_sparse(g, s).sssp;
    const auto cpp = albf::reference::almost_linear_bellman_ford_sparse(g, s).sssp;
    check(sparse.status == cpp.status && sparse.distance.size() == cpp.distance.size(),
          "sparse answer differs in round " + std::to_string(round));
    check(certified_sparse.status == sparse.status && certified_sparse.distance.size() == sparse.distance.size(),
          "checked adaptive sparse result differs");
    for (std::size_t i = 0; i < certified_sparse.distance.size(); ++i)
      check(certified_sparse.distance[i].vertex == sparse.distance[i].vertex &&
                certified_sparse.distance[i].distance == sparse.distance[i].distance,
            "checked adaptive sparse labels differ");
    for (std::size_t i = 0; i < sparse.distance.size(); ++i)
      check(sparse.distance[i].vertex == cpp.distance[i].vertex &&
                sparse.distance[i].distance == cpp.distance[i].distance,
            "sparse label differs in round " + std::to_string(round));
    check(sparse.status == expect.status, "sparse status differs from Bellman-Ford");
    if (expect.status == albf::SsspStatus::reachable_negative_cycle) {
      check(sparse.distance.empty(), "negative-cycle output has labels");
      ++cycles;
      continue;
    }
    std::size_t finite = 0;
    for (albf::Vertex v = 0; v < expect.distance.size(); ++v) {
      if (expect.distance[v].kind != albf::DistanceKind::finite) continue;
      check(finite < sparse.distance.size() && sparse.distance[finite].vertex == v &&
                sparse.distance[finite].distance == expect.distance[v].value,
            "sparse label differs from Bellman-Ford in round " + std::to_string(round));
      ++finite;
    }
    check(finite == sparse.distance.size(), "sparse output has extra vertices");
    ++solved;
  }
  check(cycles > 20 && solved > 20, "test graphs are not varied enough");

  // At the probe's n = m + 1 boundary the finite flags have gaps.
  // Emit reached IDs in order even when the source comes last.
  albf::DirectedGraph gapped(7);
  gapped.add_edge(6, 1, -4);
  gapped.add_edge(1, 3, 2);
  gapped.add_edge(3, 1, 1);
  gapped.add_edge(0, 0, -1);
  gapped.add_edge(2, 4, -2);
  gapped.add_edge(4, 5, 0);
  const auto gapped_labels = albf::almost_linear_bellman_ford_sparse(gapped, 6).sssp;
  check(gapped_labels.status == albf::SsspStatus::success && gapped_labels.distance.size() == 3 &&
            gapped_labels.distance[0].vertex == 1 && gapped_labels.distance[0].distance == -4 &&
            gapped_labels.distance[1].vertex == 3 && gapped_labels.distance[1].distance == -2 &&
            gapped_labels.distance[2].vertex == 6 && gapped_labels.distance[2].distance == 0,
        "sparse probe packed the wrong vertices or distances");

  // A spoked chain defeats the dense probe, so the dense answer comes from the
  // fallback: the generated solver and the generated per-vertex fill.
  for (std::size_t n : {64u, 1000u}) {
    albf::DirectedGraph chain(n + 5); // five unreachable vertices
    for (std::size_t v = n - 1; v > 0; --v) chain.add_edge(0, v, 2 * static_cast<albf::Weight>(n));
    for (unsigned parity : {0u, 1u})
      for (std::size_t v = n - 1; v > 0; --v)
        if ((v & 1) == parity) chain.add_edge(v - 1, v, -1);
    for (std::size_t v = 1; v < n; ++v) chain.add_edge(v, v - 1, 2);
    check(!albf::reference::almost_linear_bellman_ford(chain, 0).stats.alternating_scan_solved,
          "expected the dense fallback");
    const auto dense = albf::almost_linear_bellman_ford(chain, 0);
    check(same_dense(albf::bellman_ford(chain, 0), dense.sssp), "dense fallback answer differs");
  }

  // Overflow: a distance below the signed 64-bit range.
  albf::DirectedGraph big(3);
  big.add_edge(0, 1, std::numeric_limits<albf::Weight>::min());
  big.add_edge(1, 2, -1);
  bool threw = false;
  try {
    (void)albf::almost_linear_bellman_ford_sparse(big, 0);
  } catch (const std::overflow_error &) {
    threw = true;
  }
  check(threw, "overflow not reported");

  threw = false;
  try {
    (void)albf::checked_adaptive_sssp_sparse(big, 0);
  } catch (const std::overflow_error &) {
    threw = true;
  }
  check(threw, "checked adaptive solver missed a distance overflow");

  // A checked addition can overflow on a path that is never shortest.
  albf::DirectedGraph detour(3);
  detour.add_edge(0, 1, std::numeric_limits<albf::Weight>::max());
  detour.add_edge(1, 2, 1);
  detour.add_edge(0, 2, -5);
  const auto detour_result = albf::almost_linear_bellman_ford_sparse(detour, 0).sssp;
  check(detour_result.status == albf::SsspStatus::success && detour_result.distance.size() == 3 &&
            detour_result.distance[1].distance == std::numeric_limits<albf::Weight>::max() &&
            detour_result.distance[2].distance == -5,
        "overflow on a longer path hid a finite distance");
  big.add_edge(1, 1, -1);
  check(albf::almost_linear_bellman_ford_sparse(big, 0).sssp.status ==
            albf::SsspStatus::reachable_negative_cycle,
        "overflow hid a reachable negative cycle");

  // The generated code checks the source itself.
  albf::DirectedGraph small(2);
  small.add_edge(0, 1, 1);
  for (bool dense : {false, true}) {
    bool rejected = false;
    try {
      if (dense) (void)albf::almost_linear_bellman_ford(small, 2);
      else (void)albf::almost_linear_bellman_ford_sparse(small, 2);
    } catch (const std::out_of_range &) {
      rejected = true;
    }
    check(rejected, "invalid source accepted");
  }

  bool checked_rejected = false;
  try {
    (void)albf::checked_adaptive_sssp_sparse(small, 2);
  } catch (const std::out_of_range &) {
    checked_rejected = true;
  }
  check(checked_rejected, "checked adaptive solver accepted an invalid source");

  // Any 64-bit vertex count works for the sparse answer and for a negative
  // cycle; one label per vertex needs fewer than 2^63 vertices.
  albf::DirectedGraph huge(std::numeric_limits<albf::Vertex>::max());
  huge.add_edge(1, 7, -2);
  huge.add_edge(7, 1ull << 40, 5);
  const auto far = albf::almost_linear_bellman_ford_sparse(huge, 1).sssp;
  check(far.status == albf::SsspStatus::success && far.distance.size() == 3 &&
            far.distance[2].vertex == (1ull << 40) && far.distance[2].distance == 3,
        "sparse answer on a huge vertex set differs");
  const auto checked_far = albf::checked_adaptive_sssp_sparse(huge, 1).sssp;
  check(checked_far.status == far.status && checked_far.distance.size() == 3 &&
            checked_far.distance[2].vertex == (1ull << 40) && checked_far.distance[2].distance == 3,
        "checked adaptive solver changed a sparse result on a huge vertex set");
  bool too_many = false;
  try {
    (void)albf::almost_linear_bellman_ford(huge, 1);
  } catch (const std::length_error &) {
    too_many = true;
  }
  check(too_many, "dense answer on a huge vertex set not rejected");
  huge.add_edge(1ull << 40, 1, -4);
  check(albf::almost_linear_bellman_ford(huge, 1).sssp.status == albf::SsspStatus::reachable_negative_cycle &&
            albf::almost_linear_bellman_ford_sparse(huge, 1).sssp.status ==
                albf::SsspStatus::reachable_negative_cycle,
        "negative cycle on a huge vertex set missed");
  std::printf("verified solver: %zu solved, %zu negative cycles\n", solved, cycles);
  return 0;
}
