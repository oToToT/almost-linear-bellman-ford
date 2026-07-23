#include "albf/theorem_normalize.hpp"

#include "albf/hybrid.hpp"

#include <cmath>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

void require_same_distances(const albf::DirectedGraph& before,
                            const albf::DirectedGraph& after,
                            std::size_t original_vertices) {
    for (albf::Vertex source = 0; source < original_vertices; ++source) {
        const albf::SsspResult expected = albf::bellman_ford(before, source);
        const albf::SsspResult actual = albf::bellman_ford(after, source);
        require(!expected.has_reachable_negative_cycle() &&
                    !actual.has_reachable_negative_cycle(),
                "normalization test unexpectedly contains a negative cycle");
        for (albf::Vertex vertex = 0; vertex < original_vertices; ++vertex) {
            require(expected.distance[vertex] == actual.distance[vertex],
                    "versioned normalization changed a distance");
        }
    }
}

void test_weight_hop_and_replacement_preservation() {
    albf::DirectedGraph input(4);
    input.add_edge(0, 1, -5.0);
    input.add_edge(0, 2, -2.0);
    input.add_edge(1, 3, 7.0);
    input.add_edge(2, 3, 1.0);

    albf::TheoremGraph graph = albf::TheoremGraph::from_directed_graph(input);
    const albf::VersionedNormalizationResult normalized =
        albf::normalize_current_negative_search_edges(graph);

    require(normalized.stars.size() == 1 &&
                normalized.replaced_edge_count == 2,
            "one negative tail must produce one two-spoke star");
    const auto& star = normalized.stars.front();
    require(graph.edge(star.negative_center).weight == -5.0,
            "center did not retain the minimum negative weight");
    require(graph.edge(star.spokes[0]).weight == 0.0 &&
                graph.edge(star.spokes[1]).weight == 3.0,
            "spoke weights do not telescope to logical weights");
    require(graph.edge(star.connector).canonical_signature ==
                    albf::canonical_zero_signature() &&
                graph.edge(star.negative_center).canonical_signature ==
                    albf::canonical_zero_signature(),
            "a shared normalization edge acquired path-semantic mass");

    for (std::size_t index = 0; index < star.replaced_edges.size(); ++index) {
        const albf::TheoremEdgeId old = star.replaced_edges[index];
        require(!graph.edge(old).active,
                "a replaced logical negative edge stayed active");
        const std::vector<albf::TheoremEdgeId> path =
            graph.resolve_to_active_edges(old);
        require(path.size() == 3 && path[1] == star.negative_center,
                "logical edge did not resolve through exactly one center");
        require(graph.edge(star.spokes[index]).canonical_signature ==
                    graph.edge(old).canonical_signature &&
                    graph.canonical_signature_of_path(path) ==
                        graph.edge(old).canonical_signature,
                "normalization did not preserve the exact additive path signature");
    }

    albf::TheoremValidationOptions validation;
    validation.require_replacement_for_inactive_edges = true;
    validation.require_frozen_class_to_match_current_sign = true;
    graph.validate(validation).throw_if_invalid();
    require_same_distances(input, graph.real_objective_view().materialize(), 4);
}

void test_fresh_versions_repair_endpoint_collisions() {
    albf::DirectedGraph input(4);
    input.add_edge(0, 1, -4.0);
    input.add_edge(2, 3, -3.0);
    input.add_edge(1, 2, 8.0);

    albf::TheoremGraph graph = albf::TheoremGraph::from_directed_graph(input);
    const auto first = albf::normalize_current_negative_search_edges(graph);
    require(first.stars.size() == 2,
            "two tails must produce two initial stars");

    // This models an S4/S5 batch: an old constrained negative tail points to
    // the old constrained head of the other star.  A persistent-center scheme
    // cannot retain one-hop semantics and I1 simultaneously here.
    const albf::TheoremVertexId old_tail = first.stars[0].entry;
    const albf::TheoremVertexId old_head = first.stars[1].exit;
    const albf::TheoremEdgeId batch_edge =
        graph.add_edge(old_tail, old_head, -2.0);

    const auto second = albf::normalize_current_negative_search_edges(graph);
    require(!second.stars.empty(),
            "second normalization installed no fresh version");
    require(second.replaced_edge_count == 3,
            "second normalization must retire both old centers and the batch edge");

    albf::TheoremValidationOptions validation;
    validation.require_replacement_for_inactive_edges = true;
    validation.require_replacements_to_resolve_to_active_edges = true;
    validation.require_frozen_class_to_match_current_sign = true;
    graph.validate(validation).throw_if_invalid();

    const std::vector<albf::TheoremEdgeId> expanded =
        graph.resolve_to_active_edges(batch_edge);
    std::size_t negative_hops = 0;
    for (const albf::TheoremEdgeId edge : expanded) {
        negative_hops += graph.edge(edge).is_negative_hop() ? 1U : 0U;
    }
    require(negative_hops == 1,
            "an S4/S5-style logical edge no longer resolves to one hop");
}

void test_auxiliary_spoke_stays_out_of_objective() {
    albf::TheoremGraph graph;
    const auto u = graph.add_original_vertex();
    const auto v = graph.add_original_vertex();
    const auto w = graph.add_original_vertex();
    const auto real =
        graph.add_edge(u, v, -7.0, albf::TheoremEdgeRole::Real);
    const auto auxiliary =
        graph.add_edge(u, w, -9.0, albf::TheoremEdgeRole::Auxiliary);

    const auto normalized =
        albf::normalize_current_negative_search_edges(graph);
    require(normalized.stars.size() == 1,
            "mixed-role edges with one tail should share a center");
    require(graph.real_objective_view().edge_count() == 3,
            "auxiliary spoke leaked into the real objective view");
    require(graph.search_view().edge_count() == 4,
            "search view did not retain both logical paths");
    for (const auto& star : normalized.stars) {
        for (std::size_t index = 0; index < star.replaced_edges.size();
             ++index) {
            const auto old = star.replaced_edges[index];
            require(graph.edge(star.spokes[index]).canonical_signature ==
                        graph.edge(old).canonical_signature,
                    "mixed-role normalization changed a private spoke signature");
        }
    }
    require(graph.edge(real).canonical_signature.objective_defect ==
                    albf::CanonicalValue{} &&
                graph.edge(auxiliary).canonical_signature.objective_defect ==
                    albf::CanonicalValue{0, 1},
            "primitive role semantics did not survive mixed normalization");
}

void test_inactive_negative_macro_keeps_birth_hop_class() {
    albf::TheoremGraph graph;
    const auto u = graph.add_original_vertex();
    const auto v = graph.add_original_vertex();
    const auto logical = graph.add_edge(u, v, -5.0);

    const auto first =
        albf::normalize_current_negative_search_edges(graph);
    require(first.stars.size() == 1 && !graph.edge(logical).active &&
                graph.edge(logical).is_negative_hop(),
            "first normalization did not create a negative logical macro");

    // Reweight the historical u->v macro from -5 to +1.  Its active
    // replacement still telescopes to the same weight, but the macro's hop
    // class is historical and must not follow its new sign.
    graph.freeze_negative_hops();
    std::vector<double> potential(graph.vertex_count(), 0.0);
    potential[u] = 6.0;
    graph.reweight(potential);
    require(graph.edge(logical).weight == 1.0 &&
                graph.edge(logical).is_negative_hop(),
            "frozen inactive macro did not preserve its birth hop class");

    const auto second =
        albf::normalize_current_negative_search_edges(graph);
    require(!second.stars.empty() && !graph.edge(logical).active &&
                graph.edge(logical).weight == 1.0 &&
                graph.edge(logical).is_negative_hop(),
            "second round reclassified an inactive negative macro by sign");

    const auto expanded = graph.resolve_to_active_edges(logical);
    std::size_t negative_hops = 0;
    for (const albf::TheoremEdgeId edge : expanded) {
        negative_hops += graph.edge(edge).is_negative_hop() ? 1U : 0U;
    }
    require(negative_hops == 1,
            "historical macro no longer resolves through one negative hop");
}

}  // namespace

int main() {
    try {
        test_weight_hop_and_replacement_preservation();
        test_fresh_versions_repair_endpoint_collisions();
        test_auxiliary_spoke_stays_out_of_objective();
        test_inactive_negative_macro_keeps_birth_hop_class();
    } catch (const std::exception& error) {
        std::cerr << "theorem_normalize_test failed: " << error.what() << '\n';
        return 1;
    }
    std::cout << "theorem_normalize_test passed\n";
    return 0;
}
