#pragma once

#include "mikan/mikan.hpp"

namespace mikan::detail {

SolverResult solve_dense_with_order(const DirectedGraph& graph, Vertex source,
                                    const std::vector<std::uint64_t>& ids);
SparseSolverResult solve_sparse_with_order(const DirectedGraph& graph, Vertex source,
                                           const std::vector<std::uint64_t>& ids);

} // namespace mikan::detail
