#include "albf/theorem_potential.hpp"
#include "albf/theorem_normalize.hpp"

#include <algorithm>
#include <cmath>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

template <typename Exception, typename Function>
void require_throws(Function&& function, const std::string& message) {
    try {
        function();
    } catch (const Exception&) {
        return;
    } catch (...) {
        throw std::runtime_error(message + " (wrong exception type)");
    }
    throw std::runtime_error(message + " (no exception)");
}

void require_close(double actual, double expected,
                   const std::string& message) {
    const double scale =
        std::max({1.0, std::abs(actual), std::abs(expected)});
    require(std::abs(actual - expected) <= 1e-10 * scale,
            message);
}

struct Fixture {
    albf::TheoremGraph graph;
    albf::TheoremVertexId negative_vertex = 0;
    albf::TheoremVertexId steiner = 0;
    albf::TheoremVertexId steiner_copy = 0;
    albf::TheoremEdgeId real_negative = 0;
    albf::TheoremEdgeId auxiliary_nonnegative = 0;
    albf::TheoremEdgeId frozen_positive = 0;
    albf::TheoremEdgeId potential_only = 0;
};

Fixture make_fixture() {
    albf::TheoremGraph graph;
    const auto a = graph.add_original_vertex();
    const auto negative_vertex = graph.add_original_vertex();
    const auto negative_head = graph.add_original_vertex();
    const auto x = graph.add_original_vertex();
    const auto y = graph.add_original_vertex();
    const auto steiner = graph.add_steiner_vertex(2);
    const auto steiner_copy = graph.add_vertex_copy(steiner);

    graph.add_edge(a, negative_vertex, 3.0);
    const auto real_negative =
        graph.add_edge(negative_vertex, negative_head, -4.0);
    const auto auxiliary_nonnegative = graph.add_edge(
        negative_head, x, 100.0, albf::TheoremEdgeRole::Auxiliary);
    const auto frozen_positive = graph.add_edge(
        x, y, -1.0, albf::TheoremEdgeRole::Auxiliary);
    graph.add_edge(y, a, 4.0);
    graph.add_edge(negative_head, steiner, 100.0,
                   albf::TheoremEdgeRole::Auxiliary);
    graph.add_edge(steiner, x, 3.0);
    const auto potential_only = graph.add_edge(
        steiner_copy, a, 8.0, albf::TheoremEdgeRole::Auxiliary,
        albf::TheoremEdgeVisibility::Potential);

    graph.freeze_negative_hops();
    // The auxiliary x->y edge becomes positive but remains a frozen hop.
    graph.reweight({0.0, 0.0, 0.0, 2.0, 0.0, 0.0, 0.0});
    require(graph.edge(frozen_positive).weight == 1.0 &&
                graph.edge(frozen_positive).is_negative_hop() &&
                !graph.edge(frozen_positive).is_currently_negative(),
            "fixture did not create a frozen-positive edge");
    require(graph.validate().ok(), "fixture theorem graph is invalid");

    return Fixture{std::move(graph),
                   negative_vertex,
                   steiner,
                   steiner_copy,
                   real_negative,
                   auxiliary_nonnegative,
                   frozen_positive,
                   potential_only};
}

std::vector<double> edge_weights(const albf::TheoremGraph& graph) {
    std::vector<double> result;
    result.reserve(graph.edge_count());
    for (albf::TheoremEdgeId id = 0; id < graph.edge_count(); ++id) {
        result.push_back(graph.edge(id).weight);
    }
    return result;
}

std::vector<albf::NegativeHopClass> hop_classes(
    const albf::TheoremGraph& graph) {
    std::vector<albf::NegativeHopClass> result;
    result.reserve(graph.edge_count());
    for (albf::TheoremEdgeId id = 0; id < graph.edge_count(); ++id) {
        result.push_back(graph.edge(id).negative_hop);
    }
    return result;
}

void test_child_construction_callback_and_projection() {
    Fixture fixture = make_fixture();
    const std::vector<double> before = edge_weights(fixture.graph);
    bool called = false;
    std::vector<double> callback_labels;

    const albf::TheoremPotentialOracle oracle =
        [&](const albf::TheoremGraph& child,
            const std::vector<albf::DistanceSeed>& seeds,
            const std::vector<albf::TheoremVertexId>& child_to_parent,
            const std::vector<albf::InvariantTreeSpec>& child_forest) {
            called = true;
            require(child_forest.empty(),
                    "empty parent unexpectedly produced child trees");
            require(child.negative_hops_frozen(),
                    "child hop classes were not frozen");
            require(child.validate().ok(),
                    "oracle received an invalid child theorem graph");
            require(seeds.size() == child.vertex_count(),
                    "implicit universal source omitted child vertices");
            require(child_to_parent.size() == child.vertex_count(),
                    "oracle omitted the immediate child-to-parent map");
            for (albf::Vertex vertex = 0; vertex < seeds.size(); ++vertex) {
                require(seeds[vertex].vertex == vertex &&
                            seeds[vertex].distance == 0.0,
                        "implicit source seed does not preserve child IDs");
            }

            // The parent has two vertices in canonical class 5 at level 2.
            // Lemma 4.2 makes five copies of each when q=2.
            require(child.vertices_at_steiner_level(2).size() == 10,
                    "child layered copies lost parent Steiner levels");
            require(child.vertex(fixture.steiner).original_vertex ==
                        fixture.steiner &&
                        child.vertex(fixture.steiner_copy).original_vertex ==
                            fixture.steiner,
                    "child central copies lost parent canonical identity");

            std::size_t real_negative_hops = 0;
            std::size_t auxiliary_negative_hops = 0;
            std::size_t currently_negative = 0;
            for (albf::TheoremEdgeId id = 0; id < child.edge_count(); ++id) {
                const albf::TheoremEdgeRecord& edge = child.edge(id);
                if (edge.is_negative_hop()) {
                    if (edge.role == albf::TheoremEdgeRole::Real) {
                        ++real_negative_hops;
                    } else {
                        ++auxiliary_negative_hops;
                    }
                }
                currently_negative +=
                    edge.is_currently_negative() ? 1U : 0U;
            }
            // One sampled connector is the only real negative hop.  Each of
            // the parent's two frozen hops is also retained as an auxiliary
            // shadow in all five G+ copies.
            require(real_negative_hops == 1 &&
                        auxiliary_negative_hops == 10 &&
                        currently_negative == 6,
                    "the recursive child has the wrong real/auxiliary "
                    "negative-hop split");

            albf::SsspResult result =
                albf::exact_hybrid_theorem_potential_oracle_for_tests(
                    child, seeds, child_to_parent, child_forest);
            callback_labels = result.distance;
            return result;
        };

    const albf::TheoremPotentialBridgeResult result =
        albf::compute_theorem_betweenness_potential(
            fixture.graph, {fixture.negative_vertex}, 2, oracle);
    require(called, "recursive theorem-potential callback was not invoked");
    require(!result.has_negative_cycle() && !result.applied_to_parent,
            "successful no-apply bridge has the wrong status");
    require(edge_weights(fixture.graph) == before,
            "no-apply bridge mutated the parent graph");
    require(result.parent_potential.size() == fixture.graph.vertex_count(),
            "projected parent potential has the wrong size");
    for (albf::TheoremVertexId vertex = 0;
         vertex < fixture.graph.vertex_count(); ++vertex) {
        require_close(
            result.parent_potential[vertex],
            callback_labels[result.layered.central_copy[vertex]],
            "successful child labels were projected through the wrong copy");
        require(result.child_vertex_to_parent[
                    result.layered.central_copy[vertex]] == vertex,
                "central child-to-parent vertex mapping is not stable");
    }
    const albf::Vertex steiner_forward =
        result.layered.forward_copy[1][fixture.steiner_copy];
    require(result.child_vertex_to_parent[steiner_forward] ==
                fixture.steiner_copy &&
                result.child.vertex(steiner_forward).steiner_level == 2 &&
                result.child.vertex(steiner_forward).original_vertex ==
                    fixture.steiner,
            "a noncentral child copy lost its parent mapping or canonical "
            "Steiner class");

    const std::vector<albf::TheoremEdgeId> expected_search_ids =
        fixture.graph.active_edge_ids(albf::TheoremGraphViewKind::Search);
    require(result.materialized_search.theorem_edge_ids ==
                expected_search_ids,
            "the bridge did not retain stable Search edge mapping");
    require(std::find(expected_search_ids.begin(), expected_search_ids.end(),
                      fixture.potential_only) == expected_search_ids.end(),
            "Potential-only edge leaked into the Lemma 4.2 Search view");

    bool mapped_auxiliary_constraint = false;
    bool mapped_frozen_positive_shift = false;
    bool mapped_potential_only = false;
    bool saw_frozen_positive_shadow = false;
    bool saw_potential_only_shadow = false;
    for (albf::TheoremEdgeId child_edge = 0;
         child_edge < result.child.edge_count(); ++child_edge) {
        const albf::TheoremEdgeRecord& child_record =
            result.child.edge(child_edge);
        const std::optional<albf::TheoremEdgeId> parent_edge =
            result.child_edge_to_parent[child_edge];
        mapped_auxiliary_constraint =
            mapped_auxiliary_constraint ||
            parent_edge == fixture.auxiliary_nonnegative;
        mapped_frozen_positive_shift =
            mapped_frozen_positive_shift ||
            parent_edge == fixture.frozen_positive;
        mapped_potential_only = mapped_potential_only ||
                                parent_edge == fixture.potential_only;

        const bool in_recursive_objective =
            child_edge < result.layered.recursive_objective.edge_count();
        if (in_recursive_objective) {
            require(child_record.canonical_signature.objective_defect ==
                        albf::CanonicalValue{},
                    "a recursive-objective edge retained an auxiliary defect");
        }
        if (parent_edge.has_value()) {
            bool inherits_parent_signature = !in_recursive_objective;
            if (in_recursive_objective) {
                const albf::EdgeId layered_edge =
                    result.layered
                        .recursive_edge_to_layered_edge[child_edge];
                const albf::LayeredEdgeOrigin origin =
                    result.layered.edge_metadata[layered_edge].origin;
                inherits_parent_signature =
                    origin == albf::LayeredEdgeOrigin::copied_nonnegative ||
                    origin == albf::LayeredEdgeOrigin::shifted_frozen ||
                    origin == albf::LayeredEdgeOrigin::sampled_negative;
            }
            if (inherits_parent_signature) {
                const albf::CanonicalSignature& parent_signature =
                    fixture.graph.edge(*parent_edge).canonical_signature;
                require(
                    child_record.canonical_signature.isolation_primary ==
                            parent_signature.isolation_primary &&
                        child_record.canonical_signature.isolation_secondary ==
                            parent_signature.isolation_secondary,
                    "a semantic child copy changed its parent isolation lanes");
            }
        }
        if (parent_edge == fixture.auxiliary_nonnegative) {
            require(in_recursive_objective &&
                        child_record.role ==
                            albf::TheoremEdgeRole::Real,
                    "an existing fake constraint was not promoted into "
                    "the recursive objective");
        }
        if (parent_edge == fixture.frozen_positive &&
            in_recursive_objective) {
            const albf::EdgeId layered_edge =
                result.layered.recursive_edge_to_layered_edge[child_edge];
            require(result.layered.edge_metadata[layered_edge].origin ==
                        albf::LayeredEdgeOrigin::shifted_frozen &&
                        child_record.weight >= 0.0 &&
                        !child_record.is_negative_hop(),
                    "frozen-positive edge was copied or reclassified by its "
                    "current sign");
        }
        if (parent_edge == fixture.frozen_positive &&
            !in_recursive_objective && child_record.active) {
            saw_frozen_positive_shadow = true;
            require(child_record.role == albf::TheoremEdgeRole::Auxiliary &&
                        child_record.canonical_signature.objective_defect ==
                            albf::CanonicalValue{0, 1},
                    "an active frozen-hop shadow has the wrong child-role defect");
        }
        if (parent_edge == fixture.potential_only) {
            require(!in_recursive_objective &&
                        child_record.role == albf::TheoremEdgeRole::Auxiliary &&
                        child_record.canonical_signature.objective_defect ==
                            albf::CanonicalValue{0, 1},
                    "a Potential-only shadow has the wrong child-role defect");
            saw_potential_only_shadow = true;
        }
    }
    require(mapped_auxiliary_constraint && mapped_frozen_positive_shift &&
                mapped_potential_only && saw_frozen_positive_shadow &&
                saw_potential_only_shadow,
            "child stable-edge provenance has the wrong theorem-view "
            "boundary");
    albf::verify_theorem_search_potential(fixture.graph,
                                          result.parent_potential);
}

void test_optional_application_preserves_frozen_state_and_history() {
    Fixture fixture = make_fixture();
    const std::vector<double> before = edge_weights(fixture.graph);
    const std::vector<albf::NegativeHopClass> classes =
        hop_classes(fixture.graph);

    albf::TheoremPotentialOptions options;
    options.apply_to_parent = true;
    const albf::TheoremPotentialBridgeResult result =
        albf::compute_theorem_betweenness_potential(
            fixture.graph, {fixture.negative_vertex}, 2,
            albf::exact_hybrid_theorem_potential_oracle_for_tests, options);
    require(result.applied_to_parent && !result.has_negative_cycle(),
            "successful apply bridge did not report application");
    require(fixture.graph.negative_hops_frozen() &&
                hop_classes(fixture.graph) == classes,
            "applying the parent potential changed frozen hop classes");

    for (albf::TheoremEdgeId id = 0; id < fixture.graph.edge_count(); ++id) {
        const albf::TheoremEdgeRecord& edge = fixture.graph.edge(id);
        const double expected = before[id] +
                                result.parent_potential[edge.from] -
                                result.parent_potential[edge.to];
        require_close(edge.weight, expected,
                      "optional application skipped a theorem edge");
    }
    require(fixture.graph.edge(fixture.potential_only).weight !=
                    before[fixture.potential_only] ||
                result.parent_potential[fixture.steiner_copy] ==
                    result.parent_potential[0],
            "test did not account for the Potential-only edge");
    require(fixture.graph.validate().ok(),
            "applying a verified potential invalidated theorem history");

    // The potential is now represented in edge weights; check directly that
    // every non-frozen active Search edge is nonnegative.
    for (const albf::TheoremEdgeId id : fixture.graph.active_edge_ids(
             albf::TheoremGraphViewKind::Search)) {
        const auto& edge = fixture.graph.edge(id);
        if (!edge.is_negative_hop()) {
            require(edge.weight >= -1e-10,
                    "applied potential left a Search edge negative");
        }
    }
}

void test_recursive_forest_is_copied_per_layer() {
    albf::TheoremGraph graph;
    const auto root = graph.add_original_vertex();
    const auto negative_head = graph.add_original_vertex();
    const auto leaf = graph.add_original_vertex();
    const auto steiner = graph.add_steiner_vertex(1);
    const auto logical_negative = graph.add_edge(root, negative_head, -5.0);
    const auto suffix = graph.add_edge(negative_head, leaf, 6.0);
    albf::TheoremEdgeSpec boundary_spec;
    boundary_spec.from = steiner;
    boundary_spec.to = leaf;
    boundary_spec.weight = 2.0;
    boundary_spec.canonical_signature =
        graph.canonical_signature_of_path({logical_negative, suffix});
    const auto boundary = graph.add_edge(std::move(boundary_spec));

    const albf::VersionedNormalizationResult normalized =
        albf::normalize_current_negative_search_edges(graph);
    require(normalized.stars.size() == 1 &&
                !graph.edge(logical_negative).active,
            "forest-copy fixture did not create a stable negative macro");

    // Tombstones outside the live forest/replacement closure must not enlarge
    // a recursive child snapshot merely because their stable IDs exist.
    for (std::size_t index = 0; index < 128; ++index) {
        const auto unrelated = graph.add_edge(
            root, leaf, 100.0 + static_cast<double>(index));
        graph.deactivate_edge(unrelated);
    }

    albf::MaintainInvariant invariant(graph);
    invariant.register_stable_negative_macro(logical_negative);
    albf::InvariantTreeSpec tree;
    tree.direction = albf::InvariantTreeDirection::Out;
    tree.level = 1;
    tree.root = root;
    tree.steiner = steiner;
    tree.delta = 1.0;
    tree.negative_head = negative_head;
    tree.tree_edges = {logical_negative, suffix};
    tree.boundary_shortcuts = {{leaf, boundary}};
    tree.stable_negative_macros = {logical_negative};
    static_cast<void>(invariant.insert_tree(std::move(tree)));
    invariant.validate_or_throw();
    const std::vector<albf::InvariantTreeSpec> forest =
        invariant.snapshot_tree_specs();
    graph.freeze_negative_hops();

    bool called = false;
    const albf::TheoremPotentialOracle oracle =
        [&](const albf::TheoremGraph& child,
            const std::vector<albf::DistanceSeed>& seeds,
            const std::vector<albf::TheoremVertexId>& child_to_parent,
            const std::vector<albf::InvariantTreeSpec>& child_forest) {
            called = true;
            require(child_forest.size() == 5,
                    "one maintained tree was not copied into all five G+ "
                    "layers");
            std::set<albf::TheoremVertexId> roots;
            std::set<albf::TheoremEdgeId> macros;
            for (const albf::InvariantTreeSpec& copy : child_forest) {
                require(copy.tree_edges.size() == 2 &&
                            copy.stable_negative_macros.size() == 1 &&
                            copy.boundary_shortcuts.size() == 1,
                        "a copied maintained tree lost live state");
                const albf::TheoremEdgeId macro =
                    copy.stable_negative_macros.front();
                require(!child.edge(macro).active &&
                            child.edge(macro).role ==
                                albf::TheoremEdgeRole::Auxiliary &&
                            child.edge(macro).is_negative_hop() &&
                            child.edge(macro).canonical_signature ==
                                child.canonical_signature_of_path(
                                    child.edge(macro).replacement) &&
                            child.edge(macro)
                                    .canonical_signature.objective_defect ==
                                albf::CanonicalValue{0, 1},
                        "a copied stable macro lost its logical state");
                roots.insert(copy.root);
                macros.insert(macro);
            }
            require(roots.size() == 5 && macros.size() == 5,
                    "recursive layers share mutable maintained-tree IDs");

            albf::TheoremGraph independent = child;
            albf::MaintainInvariant imported(independent);
            for (const albf::InvariantTreeSpec& copy : child_forest) {
                static_cast<void>(imported.insert_tree(copy));
            }
            imported.validate_or_throw();
            require(imported.tree_count() == 5,
                    "child forest could not initialize an independent data "
                    "structure");

            return albf::exact_hybrid_theorem_potential_oracle_for_tests(
                child, seeds, child_to_parent, child_forest);
        };

    albf::TheoremPotentialOptions options;
    options.parent_invariant_forest = &forest;
    options.validate_structures = true;
    const albf::TheoremPotentialBridgeResult result =
        albf::compute_theorem_betweenness_potential(
            graph, {normalized.stars.front().entry}, 2, oracle, options);
    require(called && !result.has_negative_cycle() &&
                result.child_initial_forest.size() == 5,
            "recursive forest-copy bridge did not complete successfully");
    require(result.forest_signature_stats.live_closure_records <
                    graph.edge_count() &&
                result.forest_signature_stats.live_closure_records >=
                    result.forest_signature_stats.active_parent_records &&
                result.forest_signature_stats.replacement_closure_arcs > 0,
            "recursive snapshot copied unrelated tombstones or lost its "
            "reachable replacement closure");
}

void test_many_small_trees_use_output_sensitive_signature_scratch() {
    constexpr std::size_t unrelated_vertices = 2048;
    constexpr std::size_t tree_count = 64;
    albf::TheoremGraph graph;
    for (std::size_t index = 0; index < unrelated_vertices; ++index) {
        static_cast<void>(graph.add_original_vertex());
    }

    std::vector<albf::InvariantTreeSpec> forest;
    forest.reserve(tree_count);
    for (std::size_t index = 0; index < tree_count; ++index) {
        const auto root = graph.add_original_vertex();
        const auto leaf = graph.add_original_vertex();
        const auto steiner = graph.add_steiner_vertex(1);
        const auto tree_edge = graph.add_edge(root, leaf, 1.0);

        albf::TheoremEdgeSpec boundary_spec;
        boundary_spec.from = steiner;
        boundary_spec.to = leaf;
        boundary_spec.weight = 2.0;
        boundary_spec.canonical_signature =
            graph.canonical_signature_of_path({tree_edge});
        const auto boundary = graph.add_edge(std::move(boundary_spec));

        albf::InvariantTreeSpec tree;
        tree.direction = albf::InvariantTreeDirection::Out;
        tree.level = 1;
        tree.root = root;
        tree.steiner = steiner;
        tree.delta = 1.0;
        tree.tree_edges = {tree_edge};
        tree.boundary_shortcuts = {{leaf, boundary}};
        forest.push_back(std::move(tree));
    }
    graph.freeze_negative_hops();

    albf::TheoremPotentialOptions options;
    options.parent_invariant_forest = &forest;
    const albf::TheoremPotentialBridgeResult result =
        albf::compute_theorem_betweenness_potential(
            graph, {}, 1,
            albf::exact_hybrid_theorem_potential_oracle_for_tests,
            options);
    const std::size_t copy_count = result.layered.forward_copy.size() +
                                   result.layered.backward_copy.size() - 1;
    const std::size_t copied_tree_count = tree_count * copy_count;
    require(!result.has_negative_cycle() &&
                result.child_initial_forest.size() == copied_tree_count,
            "many-small-trees fixture did not copy the complete forest");
    require(result.forest_signature_stats.edge_occurrences_examined ==
                    2 * copied_tree_count &&
                result.forest_signature_stats.trees_reconstructed ==
                    copied_tree_count &&
                result.forest_signature_stats.boundary_lookups ==
                    copied_tree_count &&
                result.forest_signature_stats
                        .dense_workspace_vertices ==
                    result.child.vertex_count() &&
                result.forest_signature_stats.peak_tree_vertices == 2,
            "forest signature work scaled with the child graph instead of "
            "tree occurrences");
    require(result.child.vertex_count() > unrelated_vertices * copy_count,
            "many-small-trees fixture did not create a large child graph");
}

void test_explicit_tolerance_and_oracle_failures() {
    {
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        graph.add_edge(a, b, 0.0);
        graph.freeze_negative_hops();
        const std::vector<double> noisy = {0.0, 5e-13};
        albf::verify_theorem_search_potential(
            graph, noisy, albf::TheoremPotentialTolerance{1e-12, 0.0});
        require_throws<std::logic_error>(
            [&] {
                albf::verify_theorem_search_potential(
                    graph, noisy,
                    albf::TheoremPotentialTolerance{0.0, 0.0});
            },
            "zero-tolerance potential verification accepted a negative "
            "reduced edge");
        require_throws<std::invalid_argument>(
            [&] {
                albf::verify_theorem_search_potential(
                    graph, noisy,
                    albf::TheoremPotentialTolerance{-1.0, 0.0});
            },
            "negative theorem-potential tolerance was accepted");
    }

    {
        Fixture fixture = make_fixture();
        const albf::TheoremPotentialOracle wrong_size =
            [](const albf::TheoremGraph& child,
               const std::vector<albf::DistanceSeed>&,
               const std::vector<albf::TheoremVertexId>&,
               const std::vector<albf::InvariantTreeSpec>&) {
                albf::SsspResult result;
                result.distance.assign(child.vertex_count() - 1, 0.0);
                return result;
            };
        require_throws<std::invalid_argument>(
            [&] {
                (void)albf::compute_theorem_betweenness_potential(
                    fixture.graph, {fixture.negative_vertex}, 2,
                    wrong_size);
            },
            "successful oracle with the wrong label count was accepted");
    }

    {
        Fixture fixture = make_fixture();
        const albf::TheoremPotentialOracle infeasible =
            [](const albf::TheoremGraph& child,
               const std::vector<albf::DistanceSeed>&,
               const std::vector<albf::TheoremVertexId>&,
               const std::vector<albf::InvariantTreeSpec>&) {
                albf::SsspResult result;
                result.distance.assign(child.vertex_count(), 0.0);
                result.distance[1] = 100.0;
                return result;
            };
        require_throws<std::logic_error>(
            [&] {
                (void)albf::compute_theorem_betweenness_potential(
                    fixture.graph, {fixture.negative_vertex}, 2,
                    infeasible);
            },
            "oracle labels that violate a Search constraint were accepted");
    }

    {
        Fixture fixture = make_fixture();
        albf::TheoremPotentialOptions options;
        options.apply_to_parent = true;
        const albf::TheoremPotentialOracle negative_cycle =
            [](const albf::TheoremGraph& child,
               const std::vector<albf::DistanceSeed>&,
               const std::vector<albf::TheoremVertexId>&,
               const std::vector<albf::InvariantTreeSpec>&) {
                albf::SsspResult result;
                result.status =
                    albf::SsspStatus::reachable_negative_cycle;
                result.distance.assign(
                    child.vertex_count(),
                    -std::numeric_limits<double>::infinity());
                result.affected_by_negative_cycle.assign(
                    child.vertex_count(), true);
                return result;
            };
        const std::vector<double> before = edge_weights(fixture.graph);
        const albf::TheoremPotentialBridgeResult result =
            albf::compute_theorem_betweenness_potential(
                fixture.graph, {fixture.negative_vertex}, 2,
                negative_cycle, options);
        require(result.has_negative_cycle() &&
                    result.parent_potential.empty() &&
                    !result.applied_to_parent &&
                    edge_weights(fixture.graph) == before,
                "negative-cycle oracle result was projected or applied");
    }

    {
        albf::TheoremGraph unfrozen;
        unfrozen.add_original_vertex();
        require_throws<std::logic_error>(
            [&] {
                (void)albf::compute_theorem_betweenness_potential(
                    unfrozen, {}, 1,
                    albf::exact_hybrid_theorem_potential_oracle_for_tests);
            },
            "unfrozen parent graph was accepted by the bridge");
    }
}

}  // namespace

int main() {
    try {
        test_child_construction_callback_and_projection();
        test_optional_application_preserves_frozen_state_and_history();
        test_recursive_forest_is_copied_per_layer();
        test_many_small_trees_use_output_sensitive_signature_scratch();
        test_explicit_tolerance_and_oracle_failures();
    } catch (const std::exception& error) {
        std::cerr << "theorem_potential_test failed: " << error.what()
                  << '\n';
        return 1;
    }
    std::cout << "theorem_potential_test passed\n";
    return 0;
}
