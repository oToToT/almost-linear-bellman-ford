#pragma once

#include "albf/almost_linear.hpp"

namespace albf::detail {

AlmostLinearResult solve_dense_with_order(const DirectedGraph& graph, Vertex source,
                                          const std::vector<std::uint64_t>& ids);
SparseAlmostLinearResult solve_sparse_with_order(const DirectedGraph& graph, Vertex source,
                                                 const std::vector<std::uint64_t>& ids);

} // namespace albf::detail
