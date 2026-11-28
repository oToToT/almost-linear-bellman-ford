#pragma once

#include "albf/almost_linear.hpp"

namespace albf::detail {

// The dense DFS/scaling path also serves as the control in paired benchmarks.
AlmostLinearResult dense_from_sparse(const DirectedGraph& graph, Vertex source);
bool try_alternating_scans(const DirectedGraph& graph, Vertex source, AlmostLinearResult& result);

} // namespace albf::detail
