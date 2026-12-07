#include "albf/checked.hpp"
#include "verified_order.hpp"

#include <cstdint>
#include <stdexcept>
#include <vector>

namespace albf {
namespace {

std::vector<std::uint64_t> proposed_order(const DirectedGraph& graph, Vertex source) {
  const auto& edges = graph.edges();
  const auto n = graph.vertex_count();
  const auto m = edges.size();
  constexpr std::size_t edge_limit = std::size_t{1} << 50;
  // The verified entry already handles sparse vertex universes and bad inputs.
  if (m == 0 || m >= edge_limit || n > m + 1 || source >= n) return {};

  // An input already ordered by a topological vertex numbering can use
  // the verified entry's own forward sweep immediately.
  Vertex last_tail = 0;
  bool topological = true;
  for (const auto& e : edges) {
    if (e.from < last_tail || e.to <= e.from) {
      topological = false;
      break;
    }
    last_tail = e.from;
  }
  if (topological) return {};

  AlmostLinearResult proposal;
  try {
    proposal = reference::almost_linear_bellman_ford(graph, source);
  } catch (const std::logic_error&) {
    return {};
  } catch (const std::runtime_error&) {
    return {};
  }
  if (proposal.stats.alternating_scan_solved) return {};
  const auto& labels = proposal.sssp.distance;
  if (proposal.sssp.status != SsspStatus::success || labels.size() != n) return {};

  // Store the tight arcs in per-tail lists in original edge order. The sentinel
  // m is outside the edge array. Both construction and traversal are linear.
  std::vector<EdgeId> first(n, m);
  std::vector<EdgeId> next(m);
  for (EdgeId end = m; end > 0; --end) {
    const EdgeId id = end - 1;
    const auto& e = edges[id];
    if (labels[e.from].kind != DistanceKind::finite || labels[e.to].kind != DistanceKind::finite)
      continue;
    Weight sum;
    if (__builtin_add_overflow(labels[e.from].value, e.weight, &sum) || sum != labels[e.to].value)
      continue;
    next[id] = first[e.from];
    first[e.from] = id;
  }

  std::vector<bool> seen(n);
  std::vector<Vertex> queue{source};
  std::vector<std::uint64_t> ids;
  seen[source] = true;
  for (std::size_t i = 0; i < queue.size(); ++i) {
    for (auto id = first[queue[i]]; id != m; id = next[id]) {
      const auto v = edges[id].to;
      if (seen[v]) continue;
      seen[v] = true;
      queue.push_back(v);
      ids.push_back(id);
    }
  }
  return ids;
}

} // namespace

AlmostLinearResult checked_adaptive_sssp(const DirectedGraph& graph, Vertex source) {
  return detail::solve_dense_with_order(graph, source, proposed_order(graph, source));
}

SparseAlmostLinearResult checked_adaptive_sssp_sparse(const DirectedGraph& graph, Vertex source) {
  return detail::solve_sparse_with_order(graph, source, proposed_order(graph, source));
}

} // namespace albf
