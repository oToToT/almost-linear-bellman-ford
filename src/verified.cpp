#include "albf/verified.hpp"

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>

// Entry points generated from the proofs. The layouts follow the LLVM types of
// the exported functions on the 64-bit host ABI.
extern "C" {
// { i64 status, { i64 count, { i64* vertices, i64* distances } } }
struct albf_solve_result {
  std::int64_t status; // 0 distances, 1 negative cycle, 2 overflow
  std::int64_t count;
  std::uint64_t *vertices;
  std::int64_t *distances;
};
void albf_solve(const albf::Edge *edges, std::int64_t m, std::int64_t source,
                albf_solve_result *out);

// { i64* labels, { i1* reached, i1 solved } }
struct albf_probe_result {
  std::int64_t *labels;
  bool *reached;
  bool solved;
};
void albf_dense_probe(std::int64_t n, std::int64_t m, std::int64_t source,
                      const albf::Edge *edges, albf_probe_result *out);
}

static_assert(sizeof(albf::Edge) == 24 && offsetof(albf::Edge, to) == 8 &&
              offsetof(albf::Edge, weight) == 16);
static_assert(sizeof(albf_solve_result) == 32);
static_assert(sizeof(bool) == 1 && sizeof(albf_probe_result) == 24 &&
              offsetof(albf_probe_result, solved) == 16);

namespace albf {
namespace {

constexpr std::size_t edge_limit = std::size_t{1} << 50;

void check(const DirectedGraph &graph, Vertex source) {
  if (source >= graph.vertex_count())
    throw std::out_of_range("source vertex is outside the graph");
  if (graph.edge_count() >= edge_limit)
    throw std::length_error("too many edges for the verified solver");
}

} // namespace

SparseSsspResult verified_bellman_ford_sparse(const DirectedGraph &graph,
                                              Vertex source) {
  check(graph, source);
  albf_solve_result out{};
  albf_solve(graph.edges().data(), static_cast<std::int64_t>(graph.edge_count()),
             static_cast<std::int64_t>(source), &out);
  SparseSsspResult result;
  if (out.status == 0) {
    result.distance.reserve(static_cast<std::size_t>(out.count));
    for (std::int64_t i = 0; i < out.count; ++i)
      result.distance.push_back({static_cast<Vertex>(out.vertices[i]), out.distances[i]});
  }
  std::free(out.vertices);
  std::free(out.distances);
  if (out.status == 1) result.status = SsspStatus::reachable_negative_cycle;
  if (out.status == 2)
    throw std::overflow_error("a shortest distance is outside the signed 64-bit range");
  return result;
}

SsspResult verified_bellman_ford(const DirectedGraph &graph, Vertex source) {
  check(graph, source);
  const std::size_t n = graph.vertex_count();
  SsspResult result;
  if (n - 1 <= graph.edge_count()) {
    albf_probe_result probe{};
    albf_dense_probe(static_cast<std::int64_t>(n), static_cast<std::int64_t>(graph.edge_count()),
                     static_cast<std::int64_t>(source), graph.edges().data(), &probe);
    if (probe.solved) {
      result.distance.assign(n, DistanceLabel{});
      for (std::size_t v = 0; v < n; ++v)
        if (probe.reached[v]) result.distance[v] = {DistanceKind::finite, probe.labels[v]};
    }
    std::free(probe.labels);
    std::free(probe.reached);
    if (probe.solved) return result;
  }
  SparseSsspResult sparse = verified_bellman_ford_sparse(graph, source);
  result.status = sparse.status;
  if (sparse.status == SsspStatus::reachable_negative_cycle) return result;
  result.distance.assign(n, DistanceLabel{});
  for (const VertexDistance &label : sparse.distance)
    result.distance[label.vertex] = {DistanceKind::finite, label.distance};
  return result;
}

} // namespace albf
