#include "albf/almost_linear.hpp"

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>

// Entry points generated from the proofs (proof/entry/Entry.thy). They check
// their input themselves; this file only passes the edge array and copies the
// result into the C++ types. The layouts follow the LLVM types of the exported
// functions on the 64-bit host ABI.
extern "C" {
// { i64 status, { i64 count, { i64* vertices, i64* distances } } }
struct albf_sparse_result {
  std::int64_t status;
  std::int64_t count;
  std::uint64_t *vertices;
  std::int64_t *distances;
};
void albf_sparse(const albf::Edge *edges, std::int64_t m, std::uint64_t n, std::uint64_t source,
                 albf_sparse_result *out);

// { i64 status, { i64* labels, i1* reached } }
struct albf_dense_result {
  std::int64_t status;
  std::int64_t *labels;
  bool *reached;
};
void albf_dense(const albf::Edge *edges, std::int64_t m, std::uint64_t n, std::uint64_t source,
                albf_dense_result *out);
}

static_assert(sizeof(albf::Edge) == 24 && offsetof(albf::Edge, to) == 8 &&
              offsetof(albf::Edge, weight) == 16);
static_assert(sizeof(albf_sparse_result) == 32 && sizeof(albf_dense_result) == 24);
static_assert(sizeof(bool) == 1 && sizeof(std::size_t) == 8);

namespace albf {
namespace {

// Status 0 distances, 1 negative cycle; the others are reported as exceptions.
void raise(std::int64_t status) {
  switch (status) {
  case 2: throw std::overflow_error("a shortest distance is outside the signed 64-bit range");
  case 3: throw std::out_of_range("source vertex is outside the graph");
  case 4: throw std::invalid_argument("an edge endpoint is outside the graph");
  case 5: throw std::length_error("too many edges for the verified solver");
  case 6: throw std::length_error("too many vertices for one label per vertex");
  default: break;
  }
}

} // namespace

SparseAlmostLinearResult almost_linear_bellman_ford_sparse(const DirectedGraph &graph,
                                                           Vertex source) {
  albf_sparse_result out{};
  albf_sparse(graph.edges().data(), static_cast<std::int64_t>(graph.edge_count()),
              graph.vertex_count(), source, &out);
  SparseAlmostLinearResult result;
  result.stats.peak_vertices = static_cast<std::size_t>(out.count);
  result.stats.peak_edges = graph.edge_count();
  if (out.status == 0) {
    result.sssp.distance.reserve(static_cast<std::size_t>(out.count));
    for (std::int64_t i = 0; i < out.count; ++i)
      result.sssp.distance.push_back({static_cast<Vertex>(out.vertices[i]), out.distances[i]});
  }
  if (out.status == 1) result.sssp.status = SsspStatus::reachable_negative_cycle;
  std::free(out.vertices);
  std::free(out.distances);
  raise(out.status);
  return result;
}

AlmostLinearResult almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source) {
  const std::size_t n = graph.vertex_count();
  albf_dense_result out{};
  albf_dense(graph.edges().data(), static_cast<std::int64_t>(graph.edge_count()), n, source,
             &out);
  AlmostLinearResult result;
  result.stats.peak_vertices = n;
  result.stats.peak_edges = graph.edge_count();
  if (out.status == 0) {
    result.sssp.distance.assign(n, DistanceLabel{});
    for (std::size_t v = 0; v < n; ++v)
      if (out.reached[v]) result.sssp.distance[v] = {DistanceKind::finite, out.labels[v]};
  }
  if (out.status == 1) result.sssp.status = SsspStatus::reachable_negative_cycle;
  std::free(out.labels);
  std::free(out.reached);
  raise(out.status);
  return result;
}

} // namespace albf
