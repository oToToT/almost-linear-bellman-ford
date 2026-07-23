#include "albf/theorem_adapter.hpp"

#include <iostream>
#include <stdexcept>
#include <string>

namespace {

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

void test_materialized_metadata_and_edge_mapping() {
    albf::TheoremGraph graph;
    const auto a = graph.add_original_vertex();
    const auto b = graph.add_original_vertex();
    const auto s = graph.add_steiner_vertex(1);
    const auto real = graph.add_edge(a, b, -2.0);
    const auto fake = graph.add_edge(
        b, s, 3.0, albf::TheoremEdgeRole::Auxiliary);
    const auto hidden = graph.add_edge(
        s, a, 4.0, albf::TheoremEdgeRole::Auxiliary,
        albf::TheoremEdgeVisibility::Potential);
    graph.freeze_negative_hops();
    graph.reweight({0.0, -5.0, -5.0});

    const albf::MaterializedTheoremView materialized =
        albf::materialize_theorem_search_graph(graph);
    require(materialized.graph.vertex_count() == 3 &&
                materialized.graph.edge_count() == 2,
            "search materialization used the wrong view");
    require(materialized.layered_metadata.original_vertex[0] &&
                materialized.layered_metadata.original_vertex[1] &&
                !materialized.layered_metadata.original_vertex[2],
            "Steiner levels were not projected");
    require(materialized.layered_metadata.edge[0].frozen_negative,
            "frozen classification was recomputed from the reweighted sign");
    require(materialized.layered_metadata.edge[0].role ==
                albf::LayeredEdgeRole::real &&
                materialized.layered_metadata.edge[1].role ==
                    albf::LayeredEdgeRole::auxiliary,
            "semantic edge roles were not projected");
    require(albf::theorem_edge_id(materialized, 0) == real &&
                albf::theorem_edge_id(materialized, 1) == fake,
            "materialized IDs do not map back to stable theorem IDs");
    require(hidden != fake, "test setup did not create distinct edges");
}

}  // namespace

int main() {
    try {
        test_materialized_metadata_and_edge_mapping();
    } catch (const std::exception& error) {
        std::cerr << "theorem_adapter_test failed: " << error.what() << '\n';
        return 1;
    }
    std::cout << "theorem_adapter_test passed\n";
    return 0;
}
