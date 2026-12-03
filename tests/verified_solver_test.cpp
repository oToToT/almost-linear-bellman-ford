// Differential test of the public (machine-checked) solver against the C++
// reference implementation and plain Bellman-Ford. The proofs establish the contract
// and the input checks; this checks the glue: the C declarations, the result layout,
// the frees and the mapping of statuses to exceptions.
#include <cstdio>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>

#include "albf/almost_linear.hpp"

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
  std::mt19937_64 rng(20261203);
  std::size_t cycles = 0, solved = 0;
  for (int round = 0; round < 400; ++round) {
    const std::size_t n = 1 + rng() % 60;
    const std::size_t m = rng() % (4 * n + 1);
    const int low = round % 3 == 0 ? -3 : (round % 3 == 1 ? -1 : 0);
    auto g = random_graph(rng, n, m, low, 20);
    const albf::Vertex s = rng() % n;
    const auto expect = albf::bellman_ford(g, s);
    const auto dense = albf::almost_linear_bellman_ford(g, s).sssp;
    check(same_dense(expect, dense), "dense answer differs in round " + std::to_string(round));
    const auto sparse = albf::almost_linear_bellman_ford_sparse(g, s).sssp;
    const auto cpp = albf::reference::almost_linear_bellman_ford_sparse(g, s).sssp;
    check(sparse.status == cpp.status && sparse.distance.size() == cpp.distance.size(),
          "sparse answer differs in round " + std::to_string(round));
    for (std::size_t i = 0; i < sparse.distance.size(); ++i)
      check(sparse.distance[i].vertex == cpp.distance[i].vertex &&
                sparse.distance[i].distance == cpp.distance[i].distance,
            "sparse label differs in round " + std::to_string(round));
    (expect.status == albf::SsspStatus::reachable_negative_cycle ? cycles : solved)++;
  }
  check(cycles > 20 && solved > 20, "test graphs are not varied enough");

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

  // Any 64-bit vertex count works for the sparse answer and for a negative
  // cycle; one label per vertex needs fewer than 2^63 vertices.
  albf::DirectedGraph huge(std::numeric_limits<albf::Vertex>::max());
  huge.add_edge(1, 7, -2);
  huge.add_edge(7, 1ull << 40, 5);
  const auto far = albf::almost_linear_bellman_ford_sparse(huge, 1).sssp;
  check(far.status == albf::SsspStatus::success && far.distance.size() == 3 &&
            far.distance[2].vertex == (1ull << 40) && far.distance[2].distance == 3,
        "sparse answer on a huge vertex set differs");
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
