#pragma once

#include "albf/almost_linear.hpp"

#include <optional>
#include <vector>

namespace albf::detail {

// Exercise the first peeling stage at accessible graph sizes.
SparseAlmostLinearResult local_sparse(const DirectedGraph& graph, Vertex source);
SparseAlmostLinearResult staged_sparse(const DirectedGraph& graph, Vertex source);

// The dense DFS/scaling path also serves as the control in paired benchmarks.
AlmostLinearResult dense_from_sparse(const DirectedGraph& graph, Vertex source,
                                    AlmostLinearStats stats = {});
std::optional<std::vector<DistanceLabel>> alternating_distances(
    const DirectedGraph& graph, Vertex source, AlmostLinearStats& stats);

} // namespace albf::detail
