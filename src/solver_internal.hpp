#pragma once

#include "mikan/mikan.hpp"

#include <optional>
#include <vector>

namespace mikan::detail {

// Exercise the first peeling stage at accessible graph sizes.
SparseSolverResult local_sparse(const DirectedGraph& graph, Vertex source);
SparseSolverResult staged_sparse(const DirectedGraph& graph, Vertex source);
// The band split and two-level merge of Mikan (Sections 6 and 7 of paper/paper.tex), without the FIFO
// repair of the reference entry, for paired comparisons with the two above.
SparseSolverResult band_sparse(const DirectedGraph& graph, Vertex source);
// The experimental deep split, which gains two bits per long merge here.
SparseSolverResult deep_sparse(const DirectedGraph& graph, Vertex source);

// The dense DFS/scaling path also serves as the control in paired benchmarks.
SolverResult dense_from_sparse(const DirectedGraph& graph, Vertex source,
                               SolverStats stats = {});
std::optional<std::vector<DistanceLabel>> alternating_distances(
    const DirectedGraph& graph, Vertex source, SolverStats& stats);

} // namespace mikan::detail
