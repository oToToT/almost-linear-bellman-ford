#include "albf/theorem_adapter.hpp"

#include <stdexcept>
#include <utility>

namespace albf {

MaterializedTheoremView materialize_theorem_view(
    const TheoremGraph& graph, TheoremGraphViewKind kind) {
    const TheoremGraphView view = graph.view(kind);
    const std::vector<TheoremEdgeId> ids = view.edge_ids();

    DirectedGraph projected(graph.vertex_count());
    projected.reserve_edges(ids.size());
    LayeredInputMetadata metadata;
    metadata.edge.reserve(ids.size());
    metadata.original_vertex.reserve(graph.vertex_count());

    for (TheoremVertexId vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        metadata.original_vertex.push_back(
            graph.vertex(vertex).steiner_level == 0);
    }

    for (const TheoremEdgeId id : ids) {
        const TheoremEdgeRecord& edge = graph.edge(id);
        projected.add_edge(edge.from, edge.to, edge.weight);
        metadata.edge.push_back(LayeredInputEdgeMetadata{
            edge.role == TheoremEdgeRole::Real ? LayeredEdgeRole::real
                                                : LayeredEdgeRole::auxiliary,
            true,
            edge.is_negative_hop(),
        });
    }

    return MaterializedTheoremView{
        std::move(projected), std::move(metadata), ids};
}

MaterializedTheoremView materialize_theorem_search_graph(
    const TheoremGraph& graph) {
    return materialize_theorem_view(graph, TheoremGraphViewKind::Search);
}

TheoremEdgeId theorem_edge_id(
    const MaterializedTheoremView& materialized, EdgeId projected_edge) {
    if (projected_edge >= materialized.theorem_edge_ids.size()) {
        throw std::out_of_range(
            "projected edge ID is outside the materialized theorem view");
    }
    return materialized.theorem_edge_ids[projected_edge];
}

}  // namespace albf
