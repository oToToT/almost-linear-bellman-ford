#pragma once

#include "albf/hybrid.hpp"

#include <cstddef>
#include <optional>
#include <vector>

namespace albf {

// The paper distinguishes edges used by the recursive shortest-path objective
// from auxiliary ("fake") edges used only by searches and invariant
// maintenance.  The distinction cannot be recovered from DirectedGraph, so it
// is deliberately part of the input to every layered construction.
enum class LayeredEdgeRole {
    real,
    auxiliary,
};

struct LayeredInputEdgeMetadata {
    LayeredEdgeRole role = LayeredEdgeRole::real;

    // Inactive logical edges are not copied into either layered graph.
    bool active = true;

    // This is the frozen hop classification, not a fresh test of weight < 0.
    // A valid reweighting can make such an edge currently nonnegative while it
    // must continue to consume a hop for the rest of the shortcutting round.
    bool frozen_negative = false;
};

struct LayeredInputMetadata {
    // Must have exactly graph.edge_count() entries.
    std::vector<LayeredInputEdgeMetadata> edge;

    // Must have exactly graph.vertex_count() entries.  Lemma 4.2 permits hop
    // padding only at original (level-zero) vertices, not at Steiner vertices.
    std::vector<bool> original_vertex;
};

enum class LayeredEdgeOrigin {
    copied_nonnegative,
    shifted_frozen,
    hop_padding,
    sampled_tail_entry,
    sampled_negative,
    sampled_head_exit,
    strong_tail_entry,
    strong_negative,
    strong_head_exit,
};

// Metadata aligned with the edge IDs of a constructed graph.
struct LayeredConstructedEdgeMetadata {
    LayeredEdgeRole role = LayeredEdgeRole::real;
    bool frozen_negative = false;
    LayeredEdgeOrigin origin = LayeredEdgeOrigin::copied_nonnegative;
    std::optional<EdgeId> input_edge;
};

// Controls whether already-auxiliary nonnegative edges are promoted into the
// recursive objective.  The theorem-potential bridge uses
// include_all_active_nonnegative.  This is the executable constraint
// interpretation required by Claim 4.20: fake edges created in an earlier
// round must constrain every later projected potential.  The v1 paper's
// Section 3 sentence excluding fake edges from recursive SSSP is inconsistent
// with that claim.
enum class BetweennessConstraintPolicy {
    // Useful for callers that need every active non-frozen edge to constrain a
    // potential directly.  Frozen edges occur only as shifted inter-layer
    // constraints, leaving sampled connectors as the only negative objective
    // edges.
    include_all_active_nonnegative,

    // Literal Section 3 semantics: non-frozen auxiliary copies remain visible
    // in graph but are omitted from recursive_objective.  This policy is not
    // sufficient for the multi-round theorem-potential bridge because it can
    // violate an earlier S6/shortcut constraint.
    preserve_auxiliary_roles,
};

enum class BetweennessVertexKind {
    central,
    forward,
    backward,
    sampled_tail,
    sampled_head,
};

struct BetweennessVertexMapping {
    Vertex original_vertex = 0;
    BetweennessVertexKind kind = BetweennessVertexKind::central;
    std::size_t layer = 0;
};

// The explicit 2q+1-copy graph in Lemma 4.2.  forward_copy[0] and
// backward_copy[0] both alias central_copy; positive indices name distinct
// copies.  Vertex IDs are also preserved in recursive_objective.
struct BetweennessFixingGraph {
    DirectedGraph graph;
    DirectedGraph recursive_objective;

    std::size_t original_vertex_count = 0;
    std::size_t hop_bound = 0;
    double shift = 0.0;
    BetweennessConstraintPolicy constraint_policy =
        BetweennessConstraintPolicy::include_all_active_nonnegative;

    std::vector<Vertex> central_copy;
    std::vector<std::vector<Vertex>> forward_copy;
    std::vector<std::vector<Vertex>> backward_copy;
    std::vector<std::optional<Vertex>> sampled_tail;
    std::vector<std::optional<Vertex>> sampled_head;
    std::vector<Vertex> sampled_vertices;

    std::vector<BetweennessVertexMapping> vertex_mapping;
    std::vector<LayeredConstructedEdgeMetadata> edge_metadata;

    // Maps each recursive-objective edge back to its edge ID in graph.
    std::vector<EdgeId> recursive_edge_to_layered_edge;

    // These labels are the materialized API representation of the paper's
    // implicit universal source with a zero edge to every layered vertex.
    std::vector<DistanceSeed> implicit_source_seeds;
};

[[nodiscard]] BetweennessFixingGraph build_betweenness_fixing_graph(
    const DirectedGraph& graph,
    const LayeredInputMetadata& metadata,
    const std::vector<Vertex>& sampled_negative_vertices,
    std::size_t hop_bound,
    BetweennessConstraintPolicy constraint_policy,
    std::optional<double> shift = std::nullopt);

struct BetweennessFixingResult {
    SsspResult oracle_result;

    // Empty when the recursive objective contains a negative cycle.  On
    // success this is oracle_result.distance restricted to the central copy.
    std::vector<double> potential;

    [[nodiscard]] bool has_negative_cycle() const noexcept {
        return oracle_result.has_reachable_negative_cycle();
    }
};

// Exact hybrid Bellman--Ford is used here only as a stand-in for the recursive
// SSSP oracle in the theorem.  Replacing this call does not change the exposed
// graph, source labels, or projection mapping.
[[nodiscard]] BetweennessFixingResult solve_betweenness_fixing_graph(
    const BetweennessFixingGraph& construction,
    RelaxationTolerance tolerance = {});

[[nodiscard]] std::vector<double> project_betweenness_potential(
    const BetweennessFixingGraph& construction,
    const std::vector<double>& layered_potential);

enum class StrongLayeredVertexKind {
    in_copy,
    out_copy,
    negative_tail,
    negative_head,
};

struct StrongLayeredVertexMapping {
    Vertex original_vertex = 0;
    StrongLayeredVertexKind kind = StrongLayeredVertexKind::in_copy;
    std::size_t layer = 0;
};

// The 2h+3-copy graph H from Lemma 4.8, after applying its internal
// (generally invalid) reweighting.  Frozen input edges advance a layer even if
// their current weight is nonnegative.  Only strong_negative connector edges
// remain frozen in H.
struct StrongMultiHopLayeredGraph {
    DirectedGraph graph;

    std::size_t original_vertex_count = 0;
    std::size_t hop_bound = 0;

    // in_copy has layers [0,h], out_copy has layers [0,h+1].
    std::vector<std::vector<Vertex>> in_copy;
    std::vector<std::vector<Vertex>> out_copy;

    // Indexed by original vertex and present exactly at tails of active real
    // frozen edges.
    std::vector<std::optional<Vertex>> negative_tail;
    std::vector<std::optional<Vertex>> negative_head;
    std::vector<std::optional<EdgeId>> connector_edge;
    std::vector<std::optional<EdgeId>> real_negative_input_edge;
    std::vector<Vertex> real_negative_vertices;

    std::vector<StrongLayeredVertexMapping> vertex_mapping;
    std::vector<LayeredConstructedEdgeMetadata> edge_metadata;

    // Aligned with graph edge IDs and recorded before the internal potential
    // is applied.  graph.edge(id).weight equals this value plus
    // internal_potential[from] - internal_potential[to].
    std::vector<double> unreweighted_edge_weight;
    std::vector<double> internal_potential;

    // Exact frozen-hop distances used by the construction.
    // from_any_hop_distance[i][v] = \tilde d^i(V,v).
    // to_any_hop_distance[i][v]   = \tilde d^i(v,V).
    std::vector<std::vector<double>> from_any_hop_distance;
    std::vector<std::vector<double>> to_any_hop_distance;
};

[[nodiscard]] StrongMultiHopLayeredGraph
build_strong_multi_hop_layered_graph(
    const DirectedGraph& graph,
    const LayeredInputMetadata& metadata,
    std::size_t hop_bound);

struct StrongMultiHopSearchResult {
    Vertex negative_vertex = 0;
    EdgeId original_negative_edge = 0;
    Vertex layered_tail = 0;
    Vertex layered_head = 0;
    EdgeId layered_negative_edge = 0;

    // The one-hop paired search runs with layered_delta in H.  Projection back
    // to G must undo H's internal potential:
    //   delta = layered_delta + internal_potential[layered_tail].
    double layered_delta = 0.0;
    double delta = 0.0;

    struct LayeredDistanceLabel {
        Vertex vertex = 0;
        double distance = 0.0;
    };

    // Sparse exact labels for the strict sets.  The forward value is the
    // distance after traversing the center's negative connector; the backward
    // value is the nonnegative reverse-search distance to layered_tail.
    std::vector<LayeredDistanceLabel> layered_in_distance;
    std::vector<LayeredDistanceLabel> layered_out_distance;
    std::vector<Vertex> layered_in;
    std::vector<Vertex> layered_out;
    std::vector<Vertex> in;
    std::vector<Vertex> out;

    std::size_t queue_pops = 0;
    std::size_t edge_scans = 0;
};

// Runs the weighted balanced paired Dijkstra rule of Lemma 4.6 on H, then
// projects the selected in/out copies and Delta as required by Lemma 4.8.
// vertex_weight is lambda on the original graph and must be finite,
// nonnegative, and have original_vertex_count entries.
[[nodiscard]] std::vector<StrongMultiHopSearchResult>
balanced_strong_multi_hop_searches(
    const StrongMultiHopLayeredGraph& construction,
    const std::vector<double>& vertex_weight);

}  // namespace albf
