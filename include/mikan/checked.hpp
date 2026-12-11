#pragma once

#include "mikan/mikan.hpp"

namespace mikan {

// Link mikan_checked. The adaptive C++ solver proposes an order for replaying
// original edges. Generated LLVM computes the authoritative result. Statistics
// follow the native dense and sparse entry conventions.
[[nodiscard]] SolverResult checked_adaptive_sssp(const DirectedGraph& graph, Vertex source);
[[nodiscard]] SparseSolverResult checked_adaptive_sssp_sparse(const DirectedGraph& graph,
                                                              Vertex source);

} // namespace mikan
