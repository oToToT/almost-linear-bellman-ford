#include "albf/theorem_shortcuts.hpp"

#include "albf/sssp.hpp"
#include "albf/theorem_normalize.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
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

bool close(double left, double right) {
    if (std::isinf(left) || std::isinf(right)) {
        return left == right;
    }
    const double scale = std::max({1.0, std::fabs(left), std::fabs(right)});
    return std::fabs(left - right) <= 1e-10 * scale;
}

albf::TheoremEdgeId add_ranked_edge(
    albf::TheoremGraph& graph, albf::TheoremVertexId from,
    albf::TheoremVertexId to, double weight, std::uint64_t rank,
    albf::TheoremEdgeRole role = albf::TheoremEdgeRole::Real) {
    albf::TheoremEdgeSpec spec;
    spec.from = from;
    spec.to = to;
    spec.weight = weight;
    spec.role = role;
    spec.canonical_signature = albf::CanonicalSignature{
        albf::CanonicalValue{0, role == albf::TheoremEdgeRole::Auxiliary
                                    ? 1U
                                    : 0U},
        albf::CanonicalValue{0, rank},
        albf::CanonicalValue{0, rank ^ UINT64_C(0x9e3779b97f4a7c15)}};
    return graph.add_edge(std::move(spec));
}

double witness_weight(const albf::TheoremGraph& graph,
                      const std::vector<albf::TheoremEdgeId>& witness) {
    long double result = 0.0L;
    for (const auto edge : witness) {
        result += static_cast<long double>(graph.edge(edge).weight);
    }
    return static_cast<double>(result);
}

std::vector<albf::TheoremEdgeId> expand_witness(
    const albf::TheoremGraph& graph,
    const std::vector<albf::TheoremEdgeId>& witness) {
    std::vector<albf::TheoremEdgeId> result;
    for (const albf::TheoremEdgeId edge : witness) {
        if (graph.edge(edge).active) {
            result.push_back(edge);
        } else {
            const std::vector<albf::TheoremEdgeId> expanded =
                graph.resolve_to_active_edges(edge);
            result.insert(result.end(), expanded.begin(), expanded.end());
        }
    }
    return result;
}

const albf::TheoremEdgeRecord& find_edge(
    const albf::TheoremGraph& graph,
    const std::vector<albf::TheoremEdgeId>& ids, albf::TheoremVertexId from,
    albf::TheoremVertexId to, albf::TheoremEdgeRole role) {
    const auto found = std::find_if(
        ids.begin(), ids.end(), [&](albf::TheoremEdgeId id) {
            const auto& edge = graph.edge(id);
            return edge.from == from && edge.to == to && edge.role == role;
        });
    if (found == ids.end()) {
        throw std::runtime_error("expected shortcut edge was not found");
    }
    return graph.edge(*found);
}

const albf::TheoremShortcutTreeLabel& find_tree_label(
    const std::vector<albf::TheoremShortcutTreeLabel>& labels,
    albf::TheoremVertexId vertex) {
    const auto found = std::find_if(
        labels.begin(), labels.end(),
        [&](const albf::TheoremShortcutTreeLabel& label) {
            return label.vertex == vertex;
        });
    if (found == labels.end()) {
        throw std::runtime_error("expected compact tree label was not found");
    }
    return *found;
}

struct FormulaFixture {
    albf::TheoremGraph graph;
    albf::TheoremVertexId r = 0;
    albf::TheoremVertexId head = 0;
    albf::TheoremVertexId a = 0;
    albf::TheoremVertexId x = 0;
    albf::TheoremVertexId p = 0;
    albf::TheoremVertexId c = 0;
    albf::TheoremVertexId q = 0;
    albf::TheoremVertexId t = 0;
    albf::TheoremVertexId z = 0;
    albf::TheoremEdgeId center = 0;
    albf::TheoremEdgeId head_a = 0;
    albf::TheoremEdgeId a_x = 0;
    albf::TheoremEdgeId p_c = 0;
    albf::TheoremEdgeId c_r = 0;
    albf::TheoremEdgeId q_r = 0;
    albf::TheoremEdgeId t_q = 0;
    albf::TheoremEdgeId head_z_aux = 0;
    albf::TheoremEdgeId head_z_real = 0;
};

FormulaFixture make_formula_fixture() {
    FormulaFixture f;
    f.r = f.graph.add_original_vertex();
    f.head = f.graph.add_original_vertex();
    f.a = f.graph.add_original_vertex();
    f.x = f.graph.add_original_vertex();
    f.p = f.graph.add_original_vertex();
    f.c = f.graph.add_original_vertex();
    f.q = f.graph.add_original_vertex();
    f.t = f.graph.add_original_vertex();
    f.z = f.graph.add_original_vertex();

    f.center = f.graph.add_edge(f.r, f.head, -5.0);
    f.head_a = f.graph.add_edge(f.head, f.a, 1.0);
    f.a_x = f.graph.add_edge(f.a, f.x, -2.0);
    f.p_c = f.graph.add_edge(f.p, f.c, -1.0);
    f.c_r = f.graph.add_edge(f.c, f.r, 1.0);
    f.q_r = f.graph.add_edge(f.q, f.r, 1.0);
    f.t_q = f.graph.add_edge(f.t, f.q, 3.0);
    f.graph.add_edge(f.t, f.q, 4.0);  // dominated parallel S3 witness

    // Auxiliary path is shorter; the real paths still create a separate Real
    // S2 class, and the two real parallels aggregate to their minimum.
    f.head_z_aux = f.graph.add_edge(
        f.head, f.z, 5.0, albf::TheoremEdgeRole::Auxiliary);
    f.head_z_real = f.graph.add_edge(f.head, f.z, 6.0);
    f.graph.add_edge(f.head, f.z, 8.0);

    f.graph.freeze_negative_hops();
    require(f.graph.validate().ok(),
            "formula fixture does not satisfy input invariants");
    return f;
}

void require_old_objective_distances_preserved(
    const albf::DirectedGraph& before, const albf::TheoremGraph& after) {
    const albf::DirectedGraph projected =
        after.real_objective_view().materialize();
    for (albf::Vertex source = 0; source < before.vertex_count(); ++source) {
        const albf::SsspResult expected = albf::bellman_ford(before, source);
        const albf::SsspResult actual =
            albf::bellman_ford(projected, source);
        require(expected.status == actual.status,
                "shortcutting changed negative-cycle status");
        for (albf::Vertex target = 0; target < before.vertex_count();
             ++target) {
            require(close(expected.distance[target], actual.distance[target]),
                    "shortcutting decreased an old objective distance");
        }
    }
}

void test_formulas_roles_witnesses_and_tree_specs() {
    FormulaFixture fixture = make_formula_fixture();
    const std::size_t old_vertices = fixture.graph.vertex_count();
    const albf::DirectedGraph before =
        fixture.graph.real_objective_view().materialize();

    const albf::TheoremShortcutResult result =
        albf::add_theorem_shortcuts(
            fixture.graph, {{fixture.center, 2.0}}, 1);
    require(result.centers.size() == 1 &&
                result.stats.processed_centers == 1 &&
                result.stats.skipped_neutralized == 0 &&
                result.stats.steiner_vertices_added == 1 &&
                result.generation.has_value(),
            "shortcut batch statistics are inconsistent");
    const auto& center = result.centers[0];
    require(center.steiner.has_value() && *center.steiner == old_vertices &&
                fixture.graph.vertex(*center.steiner).steiner_level == 1,
            "S1 did not add the expected Steiner level/ID");
    require(center.delta == 2.0 && !center.clamped_to_lower &&
                !center.clamped_to_upper,
            "interior Delta was unexpectedly clamped");

    require(close(find_tree_label(center.out_tree, fixture.head).distance,
                  -5.0) &&
                close(find_tree_label(center.out_tree, fixture.a).distance,
                      -4.0) &&
                close(find_tree_label(center.in_tree, fixture.c).distance,
                      1.0) &&
                close(find_tree_label(center.in_tree, fixture.q).distance,
                      1.0),
            "exact frozen-hop d0/d1 values are incorrect");
    require(std::find(center.out.begin(), center.out.end(), fixture.a) !=
                center.out.end() &&
                std::find(center.in.begin(), center.in.end(), fixture.c) !=
                    center.in.end() &&
                std::find(center.in.begin(), center.in.end(), fixture.q) !=
                    center.in.end(),
            "strict actual in/out search sets are incorrect");

    const auto& s2_aux = find_edge(
        fixture.graph, center.s2_edges, *center.steiner, fixture.z,
        albf::TheoremEdgeRole::Auxiliary);
    const auto& s2_real = find_edge(
        fixture.graph, center.s2_edges, *center.steiner, fixture.z,
        albf::TheoremEdgeRole::Real);
    require(close(s2_aux.weight, 2.0) && close(s2_real.weight, 3.0) &&
                s2_aux.witness.empty() && s2_real.witness.empty(),
            "S2 shift/role/aggregation formula is wrong");

    const auto& s3 = find_edge(
        fixture.graph, center.s3_edges, fixture.t, *center.steiner,
        albf::TheoremEdgeRole::Real);
    require(close(s3.weight, 2.0) && s3.witness.empty(),
            "S3 boundary formula or aggregation is wrong");

    const auto& s4 = find_edge(
        fixture.graph, center.s4_edges, fixture.r, fixture.x,
        albf::TheoremEdgeRole::Real);
    require(close(s4.weight, -6.0) &&
                expand_witness(fixture.graph, s4.witness) ==
                    std::vector<albf::TheoremEdgeId>(
                        {fixture.center, fixture.head_a, fixture.a_x}) &&
                close(witness_weight(fixture.graph, s4.witness), s4.weight),
            "S4 formula or exact witness is wrong");

    const auto& s5 = find_edge(
        fixture.graph, center.s5_edges, fixture.p, fixture.head,
        albf::TheoremEdgeRole::Real);
    require(close(s5.weight, -5.0) &&
                expand_witness(fixture.graph, s5.witness) ==
                    std::vector<albf::TheoremEdgeId>(
                        {fixture.p_c, fixture.c_r, fixture.center}) &&
                close(witness_weight(fixture.graph, s5.witness), s5.weight),
            "S5 formula or exact witness is wrong");

    const auto& s6_forward = find_edge(
        fixture.graph, center.s6_edges, *center.steiner, fixture.r,
        albf::TheoremEdgeRole::Auxiliary);
    const auto& s6_reverse = find_edge(
        fixture.graph, center.s6_edges, fixture.head, *center.steiner,
        albf::TheoremEdgeRole::Auxiliary);
    require(close(s6_forward.weight, 2.0) &&
                close(s6_reverse.weight, 3.0),
            "S6 anchor weights are wrong");

    const auto canonical_out = std::find_if(
        center.boundaries.begin(), center.boundaries.end(),
        [&](const albf::TheoremBoundaryShortcutAssociation& boundary) {
            return boundary.direction == albf::TheoremBoundaryDirection::Out &&
                   boundary.leaf == fixture.z &&
                   boundary.canonical_tree_boundary;
        });
    const auto canonical_in = std::find_if(
        center.boundaries.begin(), center.boundaries.end(),
        [&](const albf::TheoremBoundaryShortcutAssociation& boundary) {
            return boundary.direction == albf::TheoremBoundaryDirection::In &&
                   boundary.leaf == fixture.t &&
                   boundary.canonical_tree_boundary;
        });
    require(canonical_out != center.boundaries.end() &&
                canonical_out->boundary_edge == fixture.head_z_aux &&
                canonical_out->selected_minimum_witness &&
                canonical_in != center.boundaries.end() &&
                canonical_in->boundary_edge == fixture.t_q,
            "canonical boundary ownership/mapping is wrong");
    require(center.out_tree_spec.has_value() &&
                center.in_tree_spec.has_value(),
            "ready invariant-tree specs were not returned");

    // This is the integration gate for arborescence ordering, boundary leaf
    // ownership, and shifted boundary weights.
    albf::MaintainInvariant invariant(fixture.graph);
    static_cast<void>(invariant.insert_tree(*center.out_tree_spec));
    static_cast<void>(invariant.insert_tree(*center.in_tree_spec));
    invariant.validate_or_throw();

    require(result.stats.parallel_candidates_merged >= 2,
            "parallel S2/S3 candidates were not aggregated");
    require(result.stats.witnessed_edges_added >= 2,
            "S4/S5 witnesses were not stored");
    require(result.stats.compact_tree_labels ==
                    center.in_tree.size() + center.out_tree.size() &&
                result.stats.bounded_search_edge_scans > 0,
            "bounded-search/compact-tree work was not reported");
    require_old_objective_distances_preserved(before, fixture.graph);
}

void test_objective_first_canonical_tie_breaking() {
    albf::TheoremGraph graph;
    const auto r = graph.add_original_vertex();
    const auto head = graph.add_original_vertex();
    const auto leaf = graph.add_original_vertex();
    const auto center = graph.add_edge(r, head, -5.0);
    const auto auxiliary = graph.add_edge(
        head, leaf, 5.0, albf::TheoremEdgeRole::Auxiliary);
    const auto real = graph.add_edge(head, leaf, 5.0);
    require(auxiliary < real,
            "tie-break fixture did not place auxiliary edge first");
    graph.freeze_negative_hops();

    const auto result =
        albf::add_theorem_shortcuts(graph, {{center, 2.0}}, 1);
    const auto& search = result.centers[0];
    const auto canonical = std::find_if(
        search.boundaries.begin(), search.boundaries.end(),
        [&](const albf::TheoremBoundaryShortcutAssociation& boundary) {
            return boundary.leaf == leaf &&
                   boundary.canonical_tree_boundary;
        });
    require(canonical != search.boundaries.end() &&
                canonical->boundary_edge == real &&
                graph.edge(canonical->shortcut_edge).role ==
                    albf::TheoremEdgeRole::Real,
            "equal auxiliary path defeated the objective-first tie-break");
}

void test_full_prefix_signature_beats_smaller_last_edge_id() {
    albf::TheoremGraph graph;
    const auto r = graph.add_original_vertex();
    const auto head = graph.add_original_vertex();
    const auto a = graph.add_original_vertex();
    const auto v = graph.add_original_vertex();
    const auto b = graph.add_original_vertex();
    const auto leaf = graph.add_original_vertex();

    const auto center = graph.add_edge(r, head, -5.0);
    // Allocate Q's final edge first.  The former suffix-local rule therefore
    // selected Q regardless of its worse prefix.
    const auto q_final = add_ranked_edge(graph, b, v, 1.0, 10);
    const auto p_first = add_ranked_edge(graph, head, a, 1.0, 1);
    const auto q_first = add_ranked_edge(graph, head, b, 1.0, 10);
    const auto p_final = add_ranked_edge(graph, a, v, 1.0, 1);
    const auto boundary = add_ranked_edge(graph, v, leaf, 4.0, 3);
    require(q_final < p_final,
            "prefix fixture did not give Q the smaller last edge ID");
    graph.freeze_negative_hops();

    const auto result =
        albf::add_theorem_shortcuts(graph, {{center, 2.0}}, 1);
    const auto& search = result.centers.front();
    const auto& v_label = find_tree_label(search.out_tree, v);
    require(v_label.parent_edge == p_final,
            "smaller immediate edge ID defeated the full prefix signature");

    const auto canonical = std::find_if(
        search.boundaries.begin(), search.boundaries.end(),
        [&](const albf::TheoremBoundaryShortcutAssociation& candidate) {
            return candidate.boundary_edge == boundary &&
                   candidate.canonical_tree_boundary;
        });
    require(canonical != search.boundaries.end(),
            "full-prefix canonical boundary was not selected");
    const albf::CanonicalSignature expected =
        graph.canonical_signature_of_path(
            {center, p_first, p_final, boundary});
    require(graph.edge(canonical->shortcut_edge).canonical_signature ==
                expected,
            "S2 did not compose prefix and boundary signatures");
    require(graph.edge(canonical->shortcut_edge).canonical_signature !=
                graph.canonical_signature_of_path(
                    {center, q_first, q_final, boundary}),
            "adversarial paths unexpectedly received one signature");
}

void test_auxiliary_witnesses_downgrade_s4_s5() {
    albf::TheoremGraph graph;
    const auto r = graph.add_original_vertex();
    const auto head = graph.add_original_vertex();
    const auto out_vertex = graph.add_original_vertex();
    const auto out_head = graph.add_original_vertex();
    const auto in_tail = graph.add_original_vertex();
    const auto in_vertex = graph.add_original_vertex();
    const auto center = graph.add_edge(r, head, -5.0);
    graph.add_edge(head, out_vertex, 1.0);
    graph.add_edge(out_vertex, out_head, -2.0,
                   albf::TheoremEdgeRole::Auxiliary);
    graph.add_edge(in_tail, in_vertex, -1.0,
                   albf::TheoremEdgeRole::Auxiliary);
    graph.add_edge(in_vertex, r, 1.0);
    graph.freeze_negative_hops();
    require(graph.validate().ok(),
            "auxiliary downgrade fixture violates frozen invariants");

    const auto result =
        albf::add_theorem_shortcuts(graph, {{center, 2.0}}, 1);
    const auto& shortcuts = result.centers[0];
    const auto& s4 = find_edge(graph, shortcuts.s4_edges, r, out_head,
                               albf::TheoremEdgeRole::Auxiliary);
    const auto& s5 = find_edge(graph, shortcuts.s5_edges, in_tail, head,
                               albf::TheoremEdgeRole::Auxiliary);
    require(close(s4.weight, -6.0) && !s4.witness.empty() &&
                close(s5.weight, -5.0) && !s5.witness.empty(),
            "auxiliary complete witness did not downgrade S4/S5 role");
}

void test_neutralized_frozen_center_is_skipped() {
    albf::TheoremGraph graph;
    const auto tail = graph.add_original_vertex();
    const auto head = graph.add_original_vertex();
    const auto center = graph.add_edge(tail, head, -2.0);
    graph.freeze_negative_hops();
    graph.reweight({3.0, 0.0});
    require(graph.edge(center).weight == 1.0 &&
                graph.edge(center).is_negative_hop(),
            "neutralized-center fixture lost its frozen classification");
    const auto vertices = graph.vertex_count();
    const auto edges = graph.edge_count();
    const auto generation = graph.current_generation();

    const auto result =
        albf::add_theorem_shortcuts(graph, {{center, 1.0}}, 1);
    require(result.stats.skipped_neutralized == 1 &&
                result.stats.processed_centers == 0 &&
                result.centers[0].skipped_neutralized &&
                !result.centers[0].steiner.has_value() &&
                !result.generation.has_value() &&
                graph.vertex_count() == vertices &&
                graph.edge_count() == edges &&
                graph.current_generation() == generation,
            "neutralized frozen center produced shortcut artifacts");
}

void test_clamps_are_search_visible_and_require_normalization() {
    albf::TheoremGraph graph;
    const auto r0 = graph.add_original_vertex();
    const auto h0 = graph.add_original_vertex();
    const auto r1 = graph.add_original_vertex();
    const auto h1 = graph.add_original_vertex();
    const auto e0 = graph.add_edge(r0, h0, -2.0);
    const auto e1 = graph.add_edge(r1, h1, -3.0);
    graph.freeze_negative_hops();

    const auto result = albf::add_theorem_shortcuts(
        graph,
        {{e0, -std::numeric_limits<double>::infinity()},
         {e1, std::numeric_limits<double>::infinity()}},
        1);
    require(result.centers[0].clamped_to_lower &&
                result.centers[0].delta == 0.0 &&
                result.centers[1].clamped_to_upper &&
                result.centers[1].delta == 3.0,
            "Delta lower/upper clamping is incorrect");

    const auto& lower_equality = find_edge(
        graph, result.centers[0].s6_edges, r0,
        *result.centers[0].steiner, albf::TheoremEdgeRole::Auxiliary);
    const auto& upper_equality = find_edge(
        graph, result.centers[1].s6_edges,
        *result.centers[1].steiner, h1,
        albf::TheoremEdgeRole::Auxiliary);
    require(lower_equality.weight == 0.0 &&
                upper_equality.weight == 0.0 &&
                albf::has_visibility(lower_equality.visibility,
                                     albf::TheoremEdgeVisibility::Search) &&
                albf::has_visibility(upper_equality.visibility,
                                     albf::TheoremEdgeVisibility::Search),
            "clamp equality was hidden from Search/potential projection");
    require(!graph.validate().ok(),
            "clamp equality should temporarily violate old-center I1");

    // Required sequencing: versioned normalization retires the old centers
    // before the next search/full validation.
    const auto normalized =
        albf::normalize_current_negative_search_edges(graph);
    require(normalized.replaced_edge_count >= 2,
            "post-shortcut normalization did not retire old centers");
    graph.freeze_negative_hops();
    require(graph.validate().ok(),
            "versioned normalization did not restore invariants after clamp");
}

void test_projection_and_input_validation() {
    albf::MaterializedTheoremView materialized{
        albf::DirectedGraph(2), {}, {17, 23}};
    albf::StrongMultiHopSearchResult search;
    search.original_negative_edge = 1;
    search.delta = 4.5;
    search.in = {0};
    search.out = {1};
    const auto projected = albf::project_theorem_shortcut_requests(
        materialized, {search});
    require(projected.size() == 1 && projected[0].negative_edge == 23 &&
                projected[0].proposed_delta == 4.5 &&
                projected[0].has_multi_hop_supersets &&
                projected[0].multi_hop_in_superset ==
                    std::vector<albf::TheoremVertexId>({0}) &&
                projected[0].multi_hop_out_superset ==
                    std::vector<albf::TheoremVertexId>({1}),
            "strong-search request projection lost stable edge mapping");

    albf::TheoremGraph unfrozen;
    const auto a = unfrozen.add_original_vertex();
    const auto b = unfrozen.add_original_vertex();
    const auto edge = unfrozen.add_edge(a, b, -1.0);
    require_throws<std::invalid_argument>(
        [&] {
            static_cast<void>(
                albf::add_theorem_shortcuts(unfrozen, {{edge, 0.0}}, 1));
        },
        "unfrozen shortcut input was accepted");

    albf::TheoremGraph bounded;
    const auto tail = bounded.add_original_vertex();
    const auto head = bounded.add_original_vertex();
    const auto negative = bounded.add_edge(tail, head, -2.0);
    bounded.freeze_negative_hops();
    albf::TheoremShortcutRequest bad_superset(negative, 1.0);
    bad_superset.has_multi_hop_supersets = true;
    require_throws<std::logic_error>(
        [&] {
            static_cast<void>(albf::add_theorem_shortcuts(
                bounded, {bad_superset}, 1));
        },
        "bounded direct search escaped an unchecked strong-search superset");
}

void test_searches_stop_at_threshold_and_use_sparse_trees() {
    constexpr std::size_t chain_length = 160;
    albf::TheoremGraph graph;
    const auto tail = graph.add_original_vertex();
    const auto head = graph.add_original_vertex();
    const auto center = graph.add_edge(tail, head, -10.0);

    albf::TheoremVertexId previous = head;
    for (std::size_t index = 0; index < chain_length; ++index) {
        const auto next = graph.add_original_vertex();
        graph.add_edge(previous, next, 1.0);
        previous = next;
    }
    previous = tail;
    for (std::size_t index = 0; index < chain_length; ++index) {
        const auto next = graph.add_original_vertex();
        graph.add_edge(next, previous, 1.0);
        previous = next;
    }
    graph.freeze_negative_hops();

    const auto result =
        albf::add_theorem_shortcuts(graph, {{center, 1.0}}, 1);
    const auto& search = result.centers[0];
    require(search.in.size() == 1 && search.out.size() == 9,
            "threshold fixture produced the wrong strict search sizes");
    require(result.stats.bounded_search_edge_scans < 40 &&
                result.stats.compact_tree_labels < 20,
            "shortcut search materialized a whole-graph distance/path state");
    require(graph.vertex_count() >
                20 * result.stats.compact_tree_labels,
            "sparse-tree fixture is too small to distinguish dense output");
}

void test_objective_negative_closed_walk_is_reported_before_mutation() {
    albf::TheoremGraph graph;
    const auto tail = graph.add_original_vertex();
    const auto head = graph.add_original_vertex();
    const auto negative = graph.add_edge(tail, head, -3.0);
    graph.add_edge(head, tail, 2.0);
    graph.freeze_negative_hops();
    const std::size_t vertices = graph.vertex_count();
    const std::size_t edges = graph.edge_count();
    const albf::TheoremGeneration generation = graph.current_generation();

    const auto result =
        albf::add_theorem_shortcuts(graph, {{negative, 0.5}}, 1);
    require(result.objective_negative_cycle_detected &&
                result.negative_cycle_center == negative &&
                !result.generation.has_value(),
            "negative objective return path was not reported");
    require(graph.vertex_count() == vertices &&
                graph.edge_count() == edges &&
                graph.current_generation() == generation &&
                result.stats.steiner_vertices_added == 0,
            "negative-cycle certificate mutated the shortcut graph");

    // A Search-only auxiliary return path is not an objective certificate.
    // It may influence later shortcut structure, but must never by itself be
    // reported as a Real negative cycle.
    albf::TheoremGraph auxiliary_graph;
    const auto auxiliary_tail = auxiliary_graph.add_original_vertex();
    const auto auxiliary_head = auxiliary_graph.add_original_vertex();
    const auto auxiliary_center =
        auxiliary_graph.add_edge(auxiliary_tail, auxiliary_head, -3.0);
    auxiliary_graph.add_edge(auxiliary_head, auxiliary_tail, 2.0,
                             albf::TheoremEdgeRole::Auxiliary);
    auxiliary_graph.freeze_negative_hops();
    const auto auxiliary_result = albf::add_theorem_shortcuts(
        auxiliary_graph, {{auxiliary_center, 0.5}}, 1);
    require(!auxiliary_result.objective_negative_cycle_detected,
            "auxiliary return path was misreported as an objective cycle");
}

}  // namespace

int main() {
    try {
        test_formulas_roles_witnesses_and_tree_specs();
        test_objective_first_canonical_tie_breaking();
        test_full_prefix_signature_beats_smaller_last_edge_id();
        test_auxiliary_witnesses_downgrade_s4_s5();
        test_neutralized_frozen_center_is_skipped();
        test_clamps_are_search_visible_and_require_normalization();
        test_projection_and_input_validation();
        test_searches_stop_at_threshold_and_use_sparse_trees();
        test_objective_negative_closed_walk_is_reported_before_mutation();
    } catch (const std::exception& error) {
        std::cerr << "theorem_shortcuts_test failed: " << error.what()
                  << '\n';
        return 1;
    }
    std::cout << "theorem_shortcuts_test passed\n";
    return 0;
}
