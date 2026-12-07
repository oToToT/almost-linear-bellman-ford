#include "verified_order.hpp"

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>

// Entry points generated from the proofs (proof/entry/Hinted_Entry.thy). They check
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
void albf_replay_dense(const albf::Edge*, const std::uint64_t*, std::uint64_t m, std::int64_t k,
                       std::int64_t t, albf::Edge* scratch, std::uint64_t n, std::uint64_t source,
                       albf_dense_result* out);
void albf_replay_sparse(const albf::Edge*, const std::uint64_t*, std::uint64_t m, std::int64_t k,
                        std::int64_t t, albf::Edge* scratch, std::uint64_t n, std::uint64_t source,
                        albf_sparse_result* out);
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

// The generated replay call receives the immutable input and an independently
// sized scratch buffer. The IDs may contain any unsigned 64-bit values.
template<class Output, class Plain, class Replay>
void run_entry(const DirectedGraph& graph, Vertex source, const std::vector<std::uint64_t>& ids,
               Output* out, Plain plain, Replay replay) {
  const auto& edges = graph.edges();
  const auto m = edges.size();
  constexpr std::size_t limit = std::size_t{1} << 50;
  if (ids.empty() || m == 0 || m >= limit || ids.size() >= limit - m) {
    plain(edges.data(), static_cast<std::int64_t>(m), graph.vertex_count(), source, out);
    return;
  }
  std::vector<Edge> scratch(m + ids.size());
  replay(edges.data(), ids.data(), m, static_cast<std::int64_t>(ids.size()),
         static_cast<std::int64_t>(scratch.size()), scratch.data(), graph.vertex_count(), source, out);
}

} // namespace

SparseAlmostLinearResult detail::solve_sparse_with_order(const DirectedGraph& graph, Vertex source,
                                                       const std::vector<std::uint64_t>& ids) {
  albf_sparse_result out{};
  run_entry(graph, source, ids, &out, albf_sparse, albf_replay_sparse);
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

AlmostLinearResult detail::solve_dense_with_order(const DirectedGraph& graph, Vertex source,
                                                const std::vector<std::uint64_t>& ids) {
  const auto n = graph.vertex_count();
  albf_dense_result out{};
  run_entry(graph, source, ids, &out, albf_dense, albf_replay_dense);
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

SparseAlmostLinearResult almost_linear_bellman_ford_sparse(const DirectedGraph &graph, Vertex source) {
  return detail::solve_sparse_with_order(graph, source, {});
}

AlmostLinearResult almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source) {
  return detail::solve_dense_with_order(graph, source, {});
}

} // namespace albf
