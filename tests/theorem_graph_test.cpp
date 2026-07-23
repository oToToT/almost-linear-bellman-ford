#include "albf/theorem_graph.hpp"

#include <algorithm>
#include <cmath>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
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

bool has_issue(const albf::TheoremValidationReport& report,
               albf::TheoremViolationCode code) {
    return std::any_of(
        report.issues.begin(), report.issues.end(),
        [&](const albf::TheoremValidationIssue& issue) {
            return issue.code == code;
        });
}

albf::TheoremEdgeId add_represented_edge(
    albf::TheoremGraph& graph, albf::TheoremVertexId from,
    albf::TheoremVertexId to, double weight,
    const std::vector<albf::TheoremEdgeId>& path,
    albf::TheoremEdgeRole role = albf::TheoremEdgeRole::Real) {
    albf::TheoremEdgeSpec spec;
    spec.from = from;
    spec.to = to;
    spec.weight = weight;
    spec.role = role;
    spec.canonical_signature = graph.canonical_signature_of_path(path);
    return graph.add_edge(std::move(spec));
}

void test_canonical_collision_shadow_build_mode() {
    albf::CanonicalValue left{7, 11};
    albf::CanonicalValue right{7, 11};
    const albf::CanonicalValue lower{7, 10};
    require(left == right && !(left != right) && !(left < right) &&
                lower < left,
            "ordinary canonical comparison semantics are incorrect");

#if ALBF_ENABLE_RUNTIME_PROOF_CHECKS
    left.proof_shadow_active = true;
    left.proof_shadow_high = 13;
    left.proof_shadow_low = 17;
    right.proof_shadow_active = true;
    right.proof_shadow_high = 13;
    right.proof_shadow_low = 19;

    require_throws<albf::RuntimeProofCheckError>(
        [&] { static_cast<void>(left == right); },
        "equality missed a fixed-width canonical collision");
    require_throws<albf::RuntimeProofCheckError>(
        [&] { static_cast<void>(left < right); },
        "ordering missed a fixed-width canonical collision");

    albf::CanonicalValue first{
        2, std::numeric_limits<std::uint64_t>::max()};
    first.proof_shadow_active = true;
    first.proof_shadow_high = 23;
    first.proof_shadow_low = 29;
    albf::CanonicalValue second{3, 1};
    second.proof_shadow_active = true;
    second.proof_shadow_high = 31;
    second.proof_shadow_low = 37;
    const albf::CanonicalValue sum =
        albf::canonical_value_add(first, second);
    require(sum.high == 6 && sum.low == 0 &&
                sum.proof_shadow_active &&
                sum.proof_shadow_high == 54 &&
                sum.proof_shadow_low == 66,
            "canonical addition did not propagate the proof collision "
            "shadow");
#endif
}

void test_additive_canonical_signatures_and_provenance() {
    albf::TheoremGraph graph(UINT64_C(0x123456789abcdef0));
    const auto a = graph.add_original_vertex();
    const auto middle = graph.add_original_vertex();
    const auto b = graph.add_original_vertex();

    albf::CanonicalSignature first_signature;
    first_signature.isolation_primary =
        albf::CanonicalValue{0, std::numeric_limits<std::uint64_t>::max()};
    first_signature.isolation_secondary = albf::CanonicalValue{0, 7};
    albf::TheoremEdgeSpec first_spec;
    first_spec.from = a;
    first_spec.to = middle;
    first_spec.weight = 1.0;
    first_spec.canonical_signature = first_signature;
    const auto first = graph.add_edge(std::move(first_spec));

    albf::CanonicalSignature second_signature =
        albf::canonical_auxiliary_structural_signature();
    second_signature.isolation_primary = albf::CanonicalValue{0, 1};
    second_signature.isolation_secondary = albf::CanonicalValue{0, 11};
    albf::TheoremEdgeSpec second_spec;
    second_spec.from = middle;
    second_spec.to = b;
    second_spec.weight = 2.0;
    second_spec.role = albf::TheoremEdgeRole::Auxiliary;
    second_spec.canonical_signature = second_signature;
    const auto second = graph.add_edge(std::move(second_spec));

    const albf::CanonicalSignature expected =
        albf::canonical_signature_add(first_signature, second_signature);
    require(expected.objective_defect == albf::CanonicalValue{0, 1} &&
                expected.isolation_primary == albf::CanonicalValue{1, 0} &&
                expected.isolation_secondary == albf::CanonicalValue{0, 18},
            "canonical signature addition wrapped or lost objective defect");
    require(graph.canonical_signature_of_path({first, second}) == expected,
            "path signature is not the exact componentwise sum");

    albf::TheoremEdgeSpec represented_spec;
    represented_spec.from = a;
    represented_spec.to = b;
    represented_spec.weight = 3.0;
    represented_spec.role = albf::TheoremEdgeRole::Auxiliary;
    represented_spec.witness = {first, second};
    const auto represented = graph.add_edge(std::move(represented_spec));
    require(graph.edge(represented).canonical_signature == expected,
            "a witnessed edge did not derive its semantic path signature");
    graph.replace_edge(represented, {first, second});
    require(!graph.edge(represented).active &&
                graph.edge(represented).replacement ==
                    std::vector<albf::TheoremEdgeId>({first, second}),
            "an exactly signature-preserving replacement was rejected");

    albf::CanonicalSignature mismatched_signature = expected;
    mismatched_signature.isolation_secondary.low += 1;
    albf::TheoremEdgeSpec mismatched_spec;
    mismatched_spec.from = a;
    mismatched_spec.to = b;
    mismatched_spec.weight = 3.0;
    mismatched_spec.role = albf::TheoremEdgeRole::Auxiliary;
    mismatched_spec.canonical_signature = mismatched_signature;
    const auto mismatched = graph.add_edge(std::move(mismatched_spec));
    require_throws<std::invalid_argument>(
        [&] { graph.set_witness(mismatched, {first, second}); },
        "a same-weight witness with the wrong canonical signature was accepted");
    require_throws<std::invalid_argument>(
        [&] { graph.replace_edge(mismatched, {first, second}); },
        "a same-weight replacement with the wrong canonical signature was accepted");
    require(graph.edge(mismatched).active &&
                graph.edge(mismatched).witness.empty() &&
                graph.edge(mismatched).replacement.empty(),
            "signature rejection partially mutated the logical edge");
    require(graph.validate().ok(),
            "additive canonical-signature fixture failed graph validation");
}

void test_stable_vertices_copies_and_generations() {
    albf::TheoremGraph graph;
    graph.reserve_vertices(8);
    graph.reserve_edges(8);

    const albf::TheoremVertexId a = graph.add_original_vertex();
    const albf::TheoremVertexId b = graph.add_original_vertex();
    const albf::TheoremVertexId steiner = graph.add_steiner_vertex(3);
    const albf::TheoremVertexId a_copy = graph.add_vertex_copy(a);
    const albf::TheoremVertexId steiner_copy =
        graph.add_vertex_copy(steiner);
    const albf::TheoremVertexId copy_of_copy =
        graph.add_vertex_copy(steiner_copy);

    require(a == 0 && b == 1 && steiner == 2 && a_copy == 3 &&
                steiner_copy == 4 && copy_of_copy == 5,
            "vertex IDs are not stable dense insertion IDs");
    require(graph.vertex(a).original_vertex == a &&
                !graph.vertex(a).is_copy() &&
                graph.vertex(a_copy).original_vertex == a &&
                graph.vertex(a_copy).steiner_level == 0,
            "level-zero copy mapping is incorrect");
    require(graph.vertex(steiner_copy).original_vertex == steiner &&
                graph.vertex(copy_of_copy).original_vertex == steiner &&
                graph.vertex(copy_of_copy).steiner_level == 3 &&
                graph.vertex(copy_of_copy).is_steiner(),
            "layered Steiner copies lost canonical identity or level");
    require(graph.copies_of(steiner) ==
                std::vector<albf::TheoremVertexId>(
                    {steiner, steiner_copy, copy_of_copy}),
            "copies_of() did not return the canonical copy class");
    require(graph.vertices_at_steiner_level(3).size() == 3,
            "Steiner-level index view is incomplete");
    require_throws<std::invalid_argument>(
        [&] { static_cast<void>(graph.add_steiner_vertex(0)); },
        "zero-level Steiner vertex was accepted");
    require_throws<std::invalid_argument>(
        [&] { static_cast<void>(graph.copies_of(a_copy)); },
        "copies_of() accepted a noncanonical ID");

    const albf::TheoremEdgeId edge0 = graph.add_edge(a, b, 1.0);
    require(edge0 == 0 && graph.edge(edge0).generation == 0,
            "initial edge generation is incorrect");
    require(graph.advance_generation() == 1,
            "generation did not advance to one");
    const albf::TheoremEdgeId edge1 = graph.add_edge(b, a, 2.0);
    require(edge1 == 1 && graph.edge(edge1).generation == 1,
            "new edge did not inherit current generation");

    albf::TheoremEdgeSpec future;
    future.from = a;
    future.to = a;
    future.weight = 0.0;
    future.generation = 7;
    const albf::TheoremEdgeId edge2 = graph.add_edge(future);
    require(edge2 == 2 && graph.edge(edge2).generation == 7 &&
                graph.current_generation() == 7,
            "explicit imported generation was not retained");
    require_throws<std::invalid_argument>(
        [&] { graph.advance_to_generation(6); },
        "generation moved backwards");
    require(graph.validate().ok(),
            "basic copied graph failed invariant validation");
}

void test_filtered_views_roles_and_active_adjacency() {
    albf::TheoremGraph graph;
    const auto a = graph.add_original_vertex();
    const auto b = graph.add_original_vertex();
    const auto c = graph.add_original_vertex();

    const auto real = graph.add_edge(a, b, 2.0);
    const auto auxiliary = graph.add_edge(
        b, c, 3.0, albf::TheoremEdgeRole::Auxiliary);
    const auto constraint = graph.add_edge(
        c, a, 4.0, albf::TheoremEdgeRole::Auxiliary,
        albf::TheoremEdgeVisibility::Potential);

    const albf::TheoremGraphView objective = graph.real_objective_view();
    const albf::TheoremGraphView search = graph.search_view();
    const albf::TheoremGraphView potential = graph.potential_view();
    require(objective.edge_ids() ==
                std::vector<albf::TheoremEdgeId>({real}),
            "real-objective view leaked an auxiliary edge");
    require(search.edge_ids() ==
                std::vector<albf::TheoremEdgeId>({real, auxiliary}),
            "search view has the wrong role filtering");
    require(potential.edge_ids() ==
                std::vector<albf::TheoremEdgeId>(
                    {real, auxiliary, constraint}),
            "potential view omitted a constraint-only edge");
    require(graph.all_outgoing_edges(c) ==
                std::vector<albf::TheoremEdgeId>({constraint}) &&
                graph.active_outgoing_edges(
                    c, albf::TheoremGraphViewKind::Search)
                    .empty(),
            "raw and active adjacency were not distinguished");

    const albf::DirectedGraph objective_graph = objective.materialize();
    const albf::DirectedGraph search_graph = search.materialize();
    const albf::DirectedGraph potential_graph = potential.materialize();
    require(objective_graph.vertex_count() == graph.vertex_count() &&
                objective_graph.edge_count() == 1 &&
                search_graph.edge_count() == 2 &&
                potential_graph.edge_count() == 3,
            "materialized filtered views have incorrect sizes");

    graph.deactivate_edge(auxiliary);
    require(graph.edge(auxiliary).id == auxiliary &&
                !graph.edge(auxiliary).active &&
                graph.all_outgoing_edges(b).size() == 1 &&
                graph.search_view().edge_count() == 1,
            "deactivation removed a stable ID or leaked through a view");
    const auto later = graph.add_edge(b, c, 5.0,
                                      albf::TheoremEdgeRole::Auxiliary);
    require(later == 3 && graph.search_view().contains_edge(later),
            "edge ID was recycled after deactivation");

    require_throws<std::invalid_argument>(
        [&] {
            graph.set_edge_visibility(
                later, albf::TheoremEdgeVisibility::Objective |
                           albf::TheoremEdgeVisibility::Search |
                           albf::TheoremEdgeVisibility::Potential);
        },
        "auxiliary edge was admitted to the objective view");
    require_throws<std::invalid_argument>(
        [&] {
            static_cast<void>(graph.add_edge(
                a, c, 1.0, albf::TheoremEdgeRole::Real,
                albf::TheoremEdgeVisibility::Potential));
        },
        "real edge without objective visibility was accepted");
    require(graph.validate().ok(),
            "valid role/view graph failed validation");
}

void test_frozen_sign_and_reweighting_all_history() {
    {
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto negative = graph.add_edge(a, b, -2.0);

        graph.freeze_negative_hops();
        graph.reweight({5.0, 0.0});
        require(graph.edge(negative).weight == 3.0 &&
                    graph.edge(negative).is_negative_hop() &&
                    !graph.edge(negative).is_currently_negative(),
                "frozen negative-hop class followed the reweighted sign");
        graph.freeze_negative_hops();
        require(graph.edge(negative).is_negative_hop(),
                "repeated freeze unexpectedly reclassified an edge");
        require(graph.validate().ok(),
                "frozen sign disagreement should be valid by default");

        albf::TheoremValidationOptions strict;
        strict.require_frozen_class_to_match_current_sign = true;
        require(has_issue(graph.validate(strict),
                          albf::TheoremViolationCode::FrozenSignMismatch),
                "strict frozen-sign validator missed disagreement");
        graph.reclassify_negative_hops_from_current_signs();
        require(!graph.edge(negative).is_negative_hop(),
                "explicit reclassification did not use current sign");
    }

    {
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto middle = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto first = graph.add_edge(a, middle, 1.0);
        const auto second = graph.add_edge(middle, b, 2.0);

        albf::TheoremEdgeSpec shortcut_spec;
        shortcut_spec.from = a;
        shortcut_spec.to = b;
        shortcut_spec.weight = 3.0;
        shortcut_spec.witness = {first, second};
        const auto shortcut = graph.add_edge(shortcut_spec);
        graph.replace_edge(shortcut, {first, second});

        graph.freeze_negative_hops();
        graph.reweight({5.0, 2.0, 0.0});
        require(graph.edge(first).weight == 4.0 &&
                    graph.edge(second).weight == 4.0 &&
                    graph.edge(shortcut).weight == 8.0 &&
                    !graph.edge(shortcut).active,
                "batch reweight skipped inactive/provenance edges");
        require(graph.validate().ok(),
                "reweighting broke witness or replacement equality");

        const std::vector<double> before = {
            graph.edge(first).weight, graph.edge(second).weight,
            graph.edge(shortcut).weight};
        require_throws<std::invalid_argument>(
            [&] { graph.reweight({0.0, 0.0}); },
            "wrong-size potential was accepted");
        require_throws<std::invalid_argument>(
            [&] {
                graph.reweight(
                    {0.0, std::numeric_limits<double>::quiet_NaN(), 0.0});
            },
            "NaN potential was accepted");
        require(before ==
                    std::vector<double>({graph.edge(first).weight,
                                         graph.edge(second).weight,
                                         graph.edge(shortcut).weight}),
                "failed reweighting was not atomic");
    }
}

void test_controlled_weight_updates() {
    albf::TheoremGraph graph;
    const auto a = graph.add_original_vertex();
    const auto middle = graph.add_original_vertex();
    const auto b = graph.add_original_vertex();
    const auto first = graph.add_edge(a, middle, 2.0);
    const auto second = graph.add_edge(middle, b, 3.0);

    albf::TheoremEdgeSpec shortcut_spec;
    shortcut_spec.from = a;
    shortcut_spec.to = b;
    shortcut_spec.weight = 5.0;
    shortcut_spec.witness = {first, second};
    const auto shortcut = graph.add_edge(shortcut_spec);
    graph.replace_edge(shortcut, {first, second});

    require_throws<std::invalid_argument>(
        [&] { graph.update_edge_weight(first, 4.0); },
        "partial dependent weight update was accepted");
    require(graph.edge(first).weight == 2.0 &&
                graph.edge(shortcut).weight == 5.0,
            "rejected weight update mutated graph state");

    graph.update_edge_weights(
        {{first, 4.0}, {shortcut, 7.0}});
    require(graph.edge(first).weight == 4.0 &&
                graph.edge(second).weight == 3.0 &&
                graph.edge(shortcut).weight == 7.0 &&
                graph.validate().ok(),
            "atomic dependent weight update did not preserve provenance");
    require_throws<std::invalid_argument>(
        [&] {
            graph.update_edge_weights({{first, 4.0}, {first, 4.0}});
        },
        "duplicate edge in update batch was accepted");
    require_throws<std::invalid_argument>(
        [&] {
            graph.update_edge_weight(
                first, std::numeric_limits<double>::infinity());
        },
        "infinite in-place weight was accepted");

    albf::TheoremGraph classification;
    const auto x = classification.add_original_vertex();
    const auto y = classification.add_original_vertex();
    const auto edge = classification.add_edge(x, y, -1.0);
    classification.freeze_negative_hops();
    classification.update_edge_weight(edge, 1.0);
    require(classification.edge(edge).is_negative_hop(),
            "default in-place update changed a frozen hop class");
    classification.update_edge_weight(
        edge, 2.0,
        albf::TheoremWeightClassificationPolicy::
            ReclassifyUpdatedEdgesFromSign);
    require(!classification.edge(edge).is_negative_hop(),
            "explicit in-place reclassification was ignored");
}

void test_replacement_expansion_and_historical_witnesses() {
    albf::TheoremGraph graph;
    const auto a = graph.add_original_vertex();
    const auto x = graph.add_original_vertex();
    const auto y = graph.add_original_vertex();
    const auto b = graph.add_original_vertex();

    const auto ay = graph.add_edge(a, y, 0.4);
    const auto yx = graph.add_edge(y, x, 0.6);
    const auto ax = add_represented_edge(graph, a, x, 1.0, {ay, yx});
    const auto xb = graph.add_edge(x, b, 2.0);
    const auto old = add_represented_edge(graph, a, b, 3.0, {ax, xb});
    graph.replace_edge(old, {ax, xb});
    graph.replace_edge(ax, {ay, yx});

    require(graph.resolve_to_active_edges(old) ==
                std::vector<albf::TheoremEdgeId>({ay, yx, xb}),
            "nested inactive replacement did not resolve to active edges");

    albf::TheoremEdgeSpec historical;
    historical.from = a;
    historical.to = b;
    historical.weight = 3.0;
    historical.witness = {old};
    const auto newest = graph.add_edge(historical);
    require(graph.edge(newest).witness ==
                std::vector<albf::TheoremEdgeId>({old}) &&
                !graph.edge(old).active && graph.validate().ok(),
            "witness could not retain an inactive historical edge ID");

    require_throws<std::invalid_argument>(
        [&] { graph.set_witness(newest, {newest}); },
        "self-referential witness was accepted");
    const auto cycle_candidate =
        add_represented_edge(graph, a, x, 1.0, {ax});
    graph.replace_edge(cycle_candidate, {ax});
    require_throws<std::invalid_argument>(
        [&] { graph.set_replacement(ax, {cycle_candidate}); },
        "cyclic replacement dependency was accepted");

    albf::TheoremGraph deleted;
    const auto p = deleted.add_original_vertex();
    const auto q = deleted.add_original_vertex();
    const auto removed = deleted.add_edge(p, q, 1.0);
    deleted.deactivate_edge(removed);
    require(deleted.validate().ok(),
            "plain deletion should be valid under default policy");
    albf::TheoremValidationOptions strict;
    strict.require_replacement_for_inactive_edges = true;
    require(has_issue(deleted.validate(strict),
                      albf::TheoremViolationCode::ReplacementUnresolved),
            "strict replacement validator missed a deleted edge");
    require_throws<std::logic_error>(
        [&] {
            static_cast<void>(deleted.resolve_to_active_edges(removed));
        },
        "unresolved inactive edge expanded successfully");
}

void test_long_shared_prefix_replacement_expansion() {
    constexpr std::size_t path_length = 4096;
    albf::TheoremGraph graph;
    std::vector<albf::TheoremVertexId> vertices;
    vertices.reserve(path_length + 1);
    for (std::size_t index = 0; index <= path_length; ++index) {
        vertices.push_back(graph.add_original_vertex());
    }

    std::vector<albf::TheoremEdgeId> physical;
    physical.reserve(path_length);
    for (std::size_t index = 0; index < path_length; ++index) {
        physical.push_back(
            graph.add_edge(vertices[index], vertices[index + 1], 1.0));
    }

    std::vector<albf::TheoremEdgeReplacementRequest> replacements;
    replacements.reserve(path_length - 1);
    std::vector<albf::TheoremEdgeId> macros;
    macros.reserve(path_length - 1);
    albf::TheoremEdgeId prefix = physical.front();
    for (std::size_t index = 0; index + 1 < path_length; ++index) {
        const auto macro = add_represented_edge(
            graph, vertices.front(), vertices[index + 2],
            static_cast<double>(index + 2),
            {prefix, physical[index + 1]});
        macros.push_back(macro);
        replacements.push_back(albf::TheoremEdgeReplacementRequest{
            macro, {prefix, physical[index + 1]}});
        prefix = macro;
    }
    graph.replace_edges_batch(std::move(replacements));

    require(graph.resolve_to_active_edges(prefix) == physical,
            "a long shared-prefix certificate did not expand in path order");
}

void test_atomic_bulk_replacements() {
    using albf::TheoremEdgeReplacementRequest;

    {
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto x = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto ax = graph.add_edge(a, x, 1.0);
        const auto xb = graph.add_edge(x, b, 2.0);
        const auto middle =
            add_represented_edge(graph, a, b, 3.0, {ax, xb});
        const auto top =
            add_represented_edge(graph, a, b, 3.0, {middle});

        // Deliberately submit the dependent edge first.  Validation must use
        // the prospective state rather than request order.
        graph.replace_edges_batch({
            TheoremEdgeReplacementRequest{top, {middle}},
            TheoremEdgeReplacementRequest{middle, {ax, xb}},
        });
        require(!graph.edge(top).active && !graph.edge(middle).active &&
                    graph.resolve_to_active_edges(top) ==
                        std::vector<albf::TheoremEdgeId>({ax, xb}),
                "acyclic interdependent batch did not fully resolve");
    }

    {
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto left = graph.add_edge(a, b, 1.0);
        const auto right = graph.add_edge(a, b, 1.0);
        require_throws<std::invalid_argument>(
            [&] {
                graph.replace_edges_batch({
                    TheoremEdgeReplacementRequest{left, {right}},
                    TheoremEdgeReplacementRequest{right, {left}},
                });
            },
            "cyclic replacement batch was accepted");
        require(graph.edge(left).active && graph.edge(right).active &&
                    graph.edge(left).replacement.empty() &&
                    graph.edge(right).replacement.empty(),
                "cycle rejection partially committed a replacement batch");
    }

    {
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto x = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto ax = graph.add_edge(a, x, 1.0);
        const auto xb = graph.add_edge(x, b, 2.0);
        const auto valid =
            add_represented_edge(graph, a, b, 3.0, {ax, xb});
        const auto invalid =
            add_represented_edge(graph, a, b, 4.0, {ax, xb});
        require_throws<std::invalid_argument>(
            [&] {
                graph.replace_edges_batch({
                    TheoremEdgeReplacementRequest{valid, {ax, xb}},
                    TheoremEdgeReplacementRequest{invalid, {ax, xb}},
                });
            },
            "wrong-weight member of a replacement batch was accepted");
        require(graph.edge(valid).active && graph.edge(invalid).active &&
                    graph.edge(valid).replacement.empty() &&
                    graph.edge(invalid).replacement.empty(),
                "invalid replacement batch committed its valid prefix");

        require_throws<std::invalid_argument>(
            [&] {
                graph.replace_edges_batch({
                    TheoremEdgeReplacementRequest{valid, {ax}},
                });
            },
            "wrong-endpoint bulk replacement was accepted");
        require_throws<std::invalid_argument>(
            [&] {
                graph.replace_edges_batch({
                    TheoremEdgeReplacementRequest{
                        valid, {graph.edge_count() + 10}},
                });
            },
            "out-of-range bulk replacement reference was accepted");
        require(graph.edge(valid).active &&
                    graph.edge(valid).replacement.empty(),
                "endpoint/reference failure mutated its target edge");
    }

    {
        // This size is large enough to expose the old per-request O(E)
        // history scan without making the test timing-dependent.
        constexpr std::size_t batch_size = 8192;
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto base = graph.add_edge(a, b, 1.0);
        std::vector<TheoremEdgeReplacementRequest> requests;
        requests.reserve(batch_size);
        for (std::size_t index = 0; index < batch_size; ++index) {
            const auto logical =
                add_represented_edge(graph, a, b, 1.0, {base});
            requests.push_back(
                TheoremEdgeReplacementRequest{logical, {base}});
        }
        graph.replace_edges_batch(std::move(requests));
        require(graph.active_edge_ids().size() == 1 &&
                    graph.edge(1).replacement ==
                        std::vector<albf::TheoremEdgeId>({base}) &&
                    graph.edge(batch_size).replacement ==
                        std::vector<albf::TheoremEdgeId>({base}),
                "large replacement batch was not committed completely");
    }
}

void test_i1_i2_i4_and_provenance_validation() {
    {
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto c = graph.add_original_vertex();
        graph.add_edge(a, b, -1.0, albf::TheoremEdgeRole::Auxiliary);
        graph.add_edge(a, c, -2.0, albf::TheoremEdgeRole::Auxiliary);
        const auto report = graph.validate();
        require(has_issue(report,
                          albf::TheoremViolationCode::I1NegativeIncidence),
                "I1 validator missed two negative edges at one vertex");
    }

    {
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto c = graph.add_original_vertex();
        const auto negative = graph.add_edge(a, b, -1.0);
        graph.add_edge(a, c, 1.0, albf::TheoremEdgeRole::Auxiliary);
        graph.add_edge(c, b, 1.0, albf::TheoremEdgeRole::Auxiliary);
        const auto report = graph.validate();
        require(has_issue(
                    report,
                    albf::TheoremViolationCode::I1RealNegativeTailOutgoing) &&
                    has_issue(
                        report,
                        albf::TheoremViolationCode::
                            I1RealNegativeHeadIncoming),
                "I1 validator missed real-negative endpoint exclusivity");
        require(report.issues.front().edge.has_value() ||
                    report.issues.front().vertex.has_value(),
                "validation issue did not identify its object");
        require_throws<std::logic_error>(
            [&] { report.throw_if_invalid(); },
            "invalid report did not throw");
        require(graph.edge(negative).is_negative_hop(),
                "negative edge setup was unexpectedly reclassified");
    }

    {
        // Potential-only constraints at the protected endpoints are ignored
        // by I1 because they never enter the hop-search graph.
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto c = graph.add_original_vertex();
        graph.add_edge(a, b, -1.0);
        graph.add_edge(a, c, 0.0, albf::TheoremEdgeRole::Auxiliary,
                       albf::TheoremEdgeVisibility::Potential);
        graph.add_edge(c, b, 0.0, albf::TheoremEdgeRole::Auxiliary,
                       albf::TheoremEdgeVisibility::Potential);
        require(graph.validate().ok() &&
                    graph.search_view().edge_count() == 1 &&
                    graph.potential_view().edge_count() == 3,
                "potential-only constraints interfered with I1/search view");
    }

    {
        albf::TheoremGraph graph;
        const auto s1 = graph.add_steiner_vertex(1);
        const auto s2 = graph.add_steiner_vertex(1);
        graph.add_edge(s1, s2, 1.0,
                       albf::TheoremEdgeRole::Auxiliary);
        require(has_issue(
                    graph.validate(),
                    albf::TheoremViolationCode::I2SameLevelSteinerEdge),
                "I2 validator missed a same-level Steiner edge");
    }

    {
        albf::TheoremGraph graph;
        const auto original = graph.add_original_vertex();
        const auto steiner = graph.add_steiner_vertex(2);
        graph.add_edge(steiner, original, -1.0,
                       albf::TheoremEdgeRole::Auxiliary);
        require(has_issue(
                    graph.validate(),
                    albf::TheoremViolationCode::
                        I4NegativeEdgeAtSteinerLevel),
                "I4 validator missed a negative Steiner edge");
    }

    {
        albf::TheoremGraph graph;
        const auto a = graph.add_original_vertex();
        const auto b = graph.add_original_vertex();
        const auto base = graph.add_edge(a, b, 1.0);

        albf::TheoremEdgeSpec wrong_weight;
        wrong_weight.from = a;
        wrong_weight.to = b;
        wrong_weight.weight = 2.0;
        wrong_weight.witness = {base};
        require_throws<std::invalid_argument>(
            [&] { static_cast<void>(graph.add_edge(wrong_weight)); },
            "wrong-weight witness was accepted");

        albf::TheoremEdgeSpec wrong_endpoints;
        wrong_endpoints.from = b;
        wrong_endpoints.to = a;
        wrong_endpoints.weight = 1.0;
        wrong_endpoints.witness = {base};
        require_throws<std::invalid_argument>(
            [&] { static_cast<void>(graph.add_edge(wrong_endpoints)); },
            "wrong-endpoint witness was accepted");
    }
}

void test_directed_graph_conversion_and_differential_edge_order() {
    albf::DirectedGraph input(4);
    input.add_edge(0, 1, 2.0);
    input.add_edge(1, 2, -1.0);
    input.add_edge(0, 3, 7.0);

    albf::TheoremGraph state =
        albf::TheoremGraph::from_directed_graph(input);
    require(state.vertex_count() == input.vertex_count() &&
                state.edge_count() == input.edge_count(),
            "DirectedGraph conversion changed graph size");
    const std::vector<albf::TheoremEdgeId> ids =
        state.real_objective_view().edge_ids();
    const albf::DirectedGraph output =
        state.real_objective_view().materialize();
    require(ids == std::vector<albf::TheoremEdgeId>({0, 1, 2}) &&
                output.edge_count() == input.edge_count(),
            "materialized edge order is not stable-ID order");
    for (albf::EdgeId id = 0; id < input.edge_count(); ++id) {
        require(output.edge(id).from == input.edge(id).from &&
                    output.edge(id).to == input.edge(id).to &&
                    output.edge(id).weight == input.edge(id).weight,
                "DirectedGraph differential projection changed an edge");
    }
}

void test_live_record_index_tracks_retirement_and_reactivation() {
    albf::TheoremGraph graph;
    const auto a = graph.add_original_vertex();
    const auto b = graph.add_original_vertex();
    std::vector<albf::TheoremEdgeId> edges;
    for (std::size_t index = 0; index < 6; ++index) {
        edges.push_back(graph.add_edge(
            a, b, static_cast<double>(index + 1)));
    }

    graph.deactivate_edge(edges[1]);
    graph.deactivate_edge(edges[4]);
    require(graph.active_record_ids() ==
                std::vector<albf::TheoremEdgeId>(
                    {edges[0], edges[2], edges[3], edges[5]}),
            "live-record index retained a tombstone or lost a live edge");
    require(graph.active_edge_ids() == graph.active_record_ids(),
            "default Search view diverged from all-visible live records");

    graph.reactivate_edge(edges[1]);
    require(graph.active_record_ids() ==
                std::vector<albf::TheoremEdgeId>(
                    {edges[0], edges[1], edges[2], edges[3], edges[5]}),
            "live-record index did not restore a reactivated stable ID");
    require(graph.validate().ok(),
            "live-record index fixture broke theorem graph validity");
}

}  // namespace

int main() {
    try {
        test_canonical_collision_shadow_build_mode();
        test_additive_canonical_signatures_and_provenance();
        test_stable_vertices_copies_and_generations();
        test_filtered_views_roles_and_active_adjacency();
        test_frozen_sign_and_reweighting_all_history();
        test_controlled_weight_updates();
        test_replacement_expansion_and_historical_witnesses();
        test_long_shared_prefix_replacement_expansion();
        test_atomic_bulk_replacements();
        test_i1_i2_i4_and_provenance_validation();
        test_directed_graph_conversion_and_differential_edge_order();
        test_live_record_index_tracks_retirement_and_reactivation();
    } catch (const std::exception& error) {
        std::cerr << "theorem_graph_test failed: " << error.what() << '\n';
        return 1;
    }

    std::cout << "theorem_graph_test passed\n";
    return 0;
}
