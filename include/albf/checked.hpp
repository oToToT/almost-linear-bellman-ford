#pragma once

#include "albf/almost_linear.hpp"

namespace albf {

// Link albf_checked. The adaptive C++ solver proposes an order for replaying
// original edges. Generated LLVM computes the authoritative result. Statistics
// follow the native dense and sparse entry conventions.
[[nodiscard]] AlmostLinearResult checked_adaptive_sssp(const DirectedGraph& graph, Vertex source);
[[nodiscard]] SparseAlmostLinearResult checked_adaptive_sssp_sparse(const DirectedGraph& graph,
                                                                   Vertex source);

} // namespace albf
