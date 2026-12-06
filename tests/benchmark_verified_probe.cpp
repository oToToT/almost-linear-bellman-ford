#include "solver_internal.hpp"
#include "verified_probe_abi.hpp"
#include "verified_index_abi.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <stdexcept>
#include <vector>

enum class Order { forward, reverse, shuffled };

void compare(Order order, const char *name) {
  constexpr std::size_t side = 128, n = side * side;
  std::vector<albf::Edge> edges;
  for (std::size_t v = 0; v < n; ++v) {
    if ((v + 1) % side) edges.push_back({v, v + 1, -1});
    if (v + side < n) edges.push_back({v, v + side, 2});
  }
  if (order == Order::reverse) std::reverse(edges.begin(), edges.end());
  if (order == Order::shuffled) std::shuffle(edges.begin(), edges.end(), std::mt19937_64(42));
  albf::DirectedGraph graph(n);
  for (const auto &edge : edges) graph.add_edge(edge.from, edge.to, edge.weight);

  using Clock = std::chrono::steady_clock;
  std::array<std::vector<double>, 2> samples;
  bool accepted = false;
  for (int rep = 0; rep < 35; ++rep) {
    albf::AlmostLinearResult cpp;
    albf_probe_result llvm{};
    for (int trial = 0; trial < 2; ++trial) {
      const int which = (rep + trial) % 2;
      const auto start = Clock::now();
      if (which == 0) {
        auto labels = albf::detail::alternating_distances(graph, 0, cpp.stats);
        accepted = labels.has_value();
        if (labels) cpp.sssp.distance = std::move(*labels);
      } else albf_dense_probe(n, graph.edge_count(), 0, graph.edges().data(), &llvm);
      const auto us = std::chrono::duration<double, std::micro>(Clock::now() - start).count();
      if (rep >= 4) samples[which].push_back(us);
    }
    if (accepted != llvm.solved) throw std::runtime_error("probe decisions differ");
    if (accepted) {
      for (std::size_t v = 0; v < n; ++v) {
        const auto label = cpp.sssp.distance[v];
        if (llvm.reached[v] != (label.kind == albf::DistanceKind::finite) ||
            (llvm.reached[v] && llvm.labels[v] != label.value))
          throw std::runtime_error("probe distances differ");
      }
    }
    std::free(llvm.labels);
    std::free(llvm.reached);
  }
  for (auto &times : samples) std::sort(times.begin(), times.end());
  std::printf("%s n=%zu m=%zu %s C++ %.1f us LLVM %.1f us\n", name, n, edges.size(),
              accepted ? "accepted" : "fallback", samples[0][15], samples[1][15]);
}

// The cheap edges alternate between two blocks in input order. The public
// probe falls back and DFS order also leaves work for the recursive solver.
void compare_scaling_fixture() {
  constexpr std::size_t n = 16'384;
  albf::DirectedGraph fixture(n);
  for (std::size_t v = n - 1; v > 0; --v) fixture.add_edge(0, v, 2 * n);
  for (unsigned parity : {0u, 1u})
    for (std::size_t v = n - 1; v > 0; --v)
      if ((v & 1) == parity) fixture.add_edge(v - 1, v, -1);
  for (std::size_t v = 1; v < n; ++v) fixture.add_edge(v, v - 1, 2);

  albf_probe_result probe{};
  albf_dense_probe(n, fixture.edge_count(), 0, fixture.edges().data(), &probe);
  std::free(probe.labels);
  std::free(probe.reached);
  if (probe.solved) throw std::runtime_error("expected the generated probe to fall back");

  std::vector<double> dfs_samples;
  for (int rep = 0; rep < 13; ++rep) {
    albf_prepared_dfs prepared{};
    const auto start = std::chrono::steady_clock::now();
    albf_prepare_dfs(fixture.edges().data(), fixture.edge_count(), 0, &prepared);
    const auto ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count();
    const auto& dfs = prepared.traversal;
    if (dfs.count != n || dfs.discovery[0] != 0 || dfs.finish[n - 1] != 0)
      throw std::runtime_error("wrong reachable set on the scaling fixture");
    for (std::size_t i = 1; i < n; ++i)
      if (dfs.discovery[i] != n - i || dfs.finish[i - 1] != i)
        throw std::runtime_error("wrong DFS order on the scaling fixture");
    if (rep >= 2) dfs_samples.push_back(ms);
    std::free(dfs.discovery);
    std::free(dfs.finish);
    std::free(dfs.marks);
    std::free(prepared.directory);
    std::free(prepared.keys);
  }
  std::sort(dfs_samples.begin(), dfs_samples.end());
  std::printf("Spoked chain n=%zu m=%zu, LLVM indexes and DFS %.2f ms\n",
              n, fixture.edge_count(), dfs_samples[5]);

  std::vector<double> compact_samples;
  for (int rep = 0; rep < 13; ++rep) {
    albf_prepared_graph graph{};
    const auto start = std::chrono::steady_clock::now();
    albf_prepare_graph(fixture.edges().data(), fixture.edge_count(), 0, &graph);
    const auto ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count();
    // The spoke 0 -> 1 and the chain edge 0 -> 1 coalesce at the last spoke position.
    if (graph.arcs.count != static_cast<int64_t>(fixture.edge_count() - 1) ||
        graph.arcs.data[n - 2].from != 0 || graph.arcs.data[n - 2].to != n - 1 ||
        graph.arcs.data[n - 2].weight != -1)
      throw std::runtime_error("wrong compact graph on the scaling fixture");
    if (rep >= 2) compact_samples.push_back(ms);
    std::free(graph.arcs.data);
    std::free(graph.dfs.traversal.discovery);
    std::free(graph.dfs.traversal.finish);
    std::free(graph.dfs.traversal.marks);
    std::free(graph.dfs.directory);
    std::free(graph.dfs.keys);
  }
  std::sort(compact_samples.begin(), compact_samples.end());
  std::printf("Spoked chain n=%zu m=%zu, LLVM indexes, DFS and compact edges %.2f ms\n",
              n, fixture.edge_count(), compact_samples[5]);

  std::vector<double> samples;
  albf::AlmostLinearStats stats;
  for (int rep = 0; rep < 12; ++rep) {
    auto graph = fixture; // Time first-use adjacency construction on every call.
    const auto start = std::chrono::steady_clock::now();
    const auto result = albf::reference::almost_linear_bellman_ford(graph, 0);
    const auto ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count();
    stats = result.stats;
    if (stats.alternating_scan_solved || !stats.integer_scales || !stats.ordered_merges ||
        result.sssp.distance.size() != n)
      throw std::runtime_error("expected a dense result through recursive scaling");
    for (std::size_t v = 0; v < n; ++v) {
      const auto label = result.sssp.distance[v];
      if (label.kind != albf::DistanceKind::finite || label.value != -static_cast<std::int64_t>(v))
        throw std::runtime_error("wrong distance on the scaling fixture");
    }
    if (rep > 0) samples.push_back(ms);
  }
  std::sort(samples.begin(), samples.end());
  std::printf("Spoked chain n=%zu m=%zu fallback, full C++ %.2f ms, %llu scales, %llu merges\n",
              n, fixture.edge_count(), samples[5], static_cast<unsigned long long>(stats.integer_scales),
              static_cast<unsigned long long>(stats.ordered_merges));
}

int main() {
  compare(Order::forward, "Ordered grid");
  compare(Order::reverse, "Reversed grid");
  compare(Order::shuffled, "Shuffled grid");
  compare_scaling_fixture();
}
