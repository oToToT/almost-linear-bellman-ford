#pragma once

#include "albf/layered.hpp"
#include "albf/theorem_graph.hpp"

#include <vector>

namespace albf {

// A dense DirectedGraph projection of one active theorem view.  Directed edge
// IDs are positions in theorem_edge_ids, allowing layered results and ordinary
// graph algorithms to be mapped back without relying on endpoint uniqueness.
struct MaterializedTheoremView {
    DirectedGraph graph;
    LayeredInputMetadata layered_metadata;
    std::vector<TheoremEdgeId> theorem_edge_ids;
};

[[nodiscard]] MaterializedTheoremView materialize_theorem_view(
    const TheoremGraph& graph,
    TheoremGraphViewKind kind = TheoremGraphViewKind::Search);

// Convenience spelling for the view used by both layered constructions.
[[nodiscard]] MaterializedTheoremView materialize_theorem_search_graph(
    const TheoremGraph& graph);

// Projects a DirectedGraph edge ID from a materialized view back to its stable
// theorem edge ID.  Throws std::out_of_range for an invalid projected ID.
[[nodiscard]] TheoremEdgeId theorem_edge_id(
    const MaterializedTheoremView& materialized, EdgeId projected_edge);

}  // namespace albf
