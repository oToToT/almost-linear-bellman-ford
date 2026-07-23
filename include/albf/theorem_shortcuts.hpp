#pragma once

#include "albf/invariant.hpp"
#include "albf/theorem_adapter.hpp"

#include <cstddef>
#include <optional>
#include <vector>

namespace albf {

// Stable theorem-level input for one projected Lemma 4.8 search.  The
// projected strong result supplies Delta, but this module deliberately
// recomputes d^0/d^1 and canonical stable-edge paths in the current frozen
// Search view instead of depending on layered edge IDs.  Equal-distance
// labels use the complete additive semantic signature, hop count, and
// additive physical-encoding sums before an immediate-parent equivalence tie.
struct TheoremShortcutRequest {
    TheoremShortcutRequest() = default;
    TheoremShortcutRequest(TheoremEdgeId edge, double delta)
        : negative_edge(edge), proposed_delta(delta) {}

    TheoremEdgeId negative_edge = 0;
    double proposed_delta = 0.0;

    // Optional projected Lemma 4.8 supersets.  The direct 0/1-hop searches
    // below are threshold-bounded; when these sets are supplied, every
    // strict-search vertex is checked against the corresponding multi-hop
    // superset.  This is both a theorem integration check and an explicit
    // certificate that the bounded work is chargeable to Lemma 4.8.
    bool has_multi_hop_supersets = false;
    std::vector<TheoremVertexId> multi_hop_in_superset;
    std::vector<TheoremVertexId> multi_hop_out_superset;
};

// Converts StrongMultiHopSearchResult::original_negative_edge from the dense
// projected graph back to its stable theorem ID.
[[nodiscard]] std::vector<TheoremShortcutRequest>
project_theorem_shortcut_requests(
    const MaterializedTheoremView& materialized,
    const std::vector<StrongMultiHopSearchResult>& searches);

enum class TheoremShortcutFamily : std::uint8_t {
    S2,
    S3,
    S4,
    S5,
    S6,
};

enum class TheoremBoundaryDirection : std::uint8_t {
    Out,
    In,
};

// An S2/S3 edge and the old Search edge that generated it.  leaf is the
// endpoint owned by the maintained tree; interior_vertex is the endpoint on
// the searched side of boundary_edge.  The exact compact underlying witness
// is the center's predecessor-tree path to/from interior_vertex followed or
// preceded by boundary_edge; no full path is duplicated in this record.
struct TheoremBoundaryShortcutAssociation {
    TheoremBoundaryDirection direction = TheoremBoundaryDirection::Out;
    TheoremVertexId leaf = 0;
    TheoremVertexId interior_vertex = 0;
    TheoremEdgeId boundary_edge = 0;
    TheoremEdgeId shortcut_edge = 0;

    // Parallel formulas can aggregate to a smaller edge with the same key.
    // Only the contributor whose witness supplied the retained minimum has
    // exact shifted weight equality with shortcut_edge.
    bool selected_minimum_witness = false;

    // True exactly when the compact underlying witness is the selected
    // canonical shortest path to/from leaf and crosses the strict search
    // threshold.  Only these associations appear in the ready
    // InvariantTreeSpec boundary list.
    bool canonical_tree_boundary = false;
};

struct TheoremShortcutTreeLabel {
    TheoremVertexId vertex = 0;
    double distance = 0.0;

    // Out-tree: edge parent -> vertex.  In-tree: edge vertex -> parent.
    // Empty only at the root.  Thus the union of these labels is a compact
    // exact representation of every canonical path used by the batch.
    std::optional<TheoremEdgeId> parent_edge;
};

struct TheoremShortcutCenterResult {
    TheoremEdgeId negative_edge = 0;
    TheoremVertexId tail = 0;
    TheoremVertexId head = 0;
    double proposed_delta = 0.0;
    double delta = 0.0;

    // A frozen edge can become nonnegative after a valid reweighting.  The
    // paper's interval [0,-w(e)] is then empty.  Such a center is skipped and
    // disappears as a hop when the round subsequently unfreezes.
    bool skipped_neutralized = false;
    bool clamped_to_lower = false;
    bool clamped_to_upper = false;
    std::optional<TheoremVertexId> steiner;

    // Exact sparse labels for the strict 0/1-hop sets, their mandatory root
    // arcs, and selected canonical boundary leaves.  Full n-entry distance
    // arrays and one vector-per-path are deliberately not materialized.
    std::vector<TheoremVertexId> in;
    std::vector<TheoremVertexId> out;
    std::vector<TheoremShortcutTreeLabel> in_tree;
    std::vector<TheoremShortcutTreeLabel> out_tree;

    std::vector<TheoremEdgeId> s2_edges;
    std::vector<TheoremEdgeId> s3_edges;
    std::vector<TheoremEdgeId> s4_edges;
    std::vector<TheoremEdgeId> s5_edges;
    std::vector<TheoremEdgeId> s6_edges;
    std::vector<TheoremBoundaryShortcutAssociation> boundaries;

    // Ready inputs for MaintainInvariant::insert_tree().  They contain the
    // exact stable predecessor arborescences and canonical boundary leaves.
    std::optional<InvariantTreeSpec> out_tree_spec;
    std::optional<InvariantTreeSpec> in_tree_spec;
};

struct TheoremShortcutStats {
    std::size_t requested_centers = 0;
    std::size_t processed_centers = 0;
    std::size_t skipped_neutralized = 0;
    std::size_t steiner_vertices_added = 0;

    std::size_t raw_edge_candidates = 0;
    std::size_t parallel_candidates_merged = 0;
    // Total historical TheoremGraph records added by the batch, including
    // immediately retired certificate macros.  Subtract
    // certificate_macro_edges_added to count S1--S6/clamp shortcut records.
    std::size_t edges_added = 0;
    std::size_t real_edges_added = 0;
    std::size_t auxiliary_edges_added = 0;
    std::size_t witnessed_edges_added = 0;

    std::size_t s2_uses = 0;
    std::size_t s3_uses = 0;
    std::size_t s4_uses = 0;
    std::size_t s5_uses = 0;
    std::size_t s6_uses = 0;

    // Work performed by the two threshold-bounded direct searches.  Dense
    // scratch storage is allocated once per batch and reused for all centers;
    // these counters exclude the O(n) one-time allocation/reset-by-touch.
    std::size_t bounded_search_queue_pops = 0;
    std::size_t bounded_search_edge_scans = 0;
    std::size_t compact_tree_labels = 0;
    std::size_t certificate_macro_edges_added = 0;
};

struct TheoremShortcutResult {
    std::size_t steiner_level = 0;
    std::optional<TheoremGeneration> generation;

    // The outgoing direct search is seeded by the center edge tail -> head.
    // If it reaches tail again with a negative all-objective label, its
    // predecessor path is an explicit Real negative closed walk.  The batch
    // then returns before mutating the graph; the recursive driver needs only
    // report cycle existence and lets the top-level SCC wrapper classify the
    // affected vertices.
    bool objective_negative_cycle_detected = false;
    std::optional<TheoremEdgeId> negative_cycle_center;

    std::vector<TheoremShortcutCenterResult> centers;
    TheoremShortcutStats stats;
};

// Adds one simultaneous S1--S6 batch.  Requirements:
//
//  * graph has frozen hop classifications and satisfies I1/I2/I4,
//  * every requested edge is active, Search-visible, real, and frozen,
//  * every active non-frozen Search edge is currently nonnegative, and
//  * steiner_level is positive and newer than every existing Steiner level.
//
// Candidate paths are computed before any S1--S6 mutation.  The direct d0/d1
// Dijkstra searches stop at their strict thresholds and retain compact parent
// arcs for only visited and boundary vertices.  Their queue and aggregation
// keys use complete prefix-compatible additive ranks; an S2/S3 boundary or
// S4/S5 shortcut inherits the exact semantic sum of its complete represented
// path.  S2--S5 are Real
// iff every edge of their complete old-graph witness is objective-visible;
// otherwise they are Auxiliary.  Exact endpoint/weight witnesses are stored
// on S4/S5.  S2/S3 retain their shifted underlying path in boundaries because
// their new Steiner endpoint prevents that old path from being a literal
// TheoremEdgeRecord witness.  S6 and clamp-equality edges are ordinary
// Auxiliary Search|Potential edges.  At a clamped endpoint the equality edge
// temporarily violates I1 at the old negative tail/head; callers must run
// versioned global normalization immediately after this batch, before another
// search or full invariant validation.  A returned
// objective_negative_cycle_detected flag certifies that the center edge and
// its all-objective direct-search return path form a negative closed walk; in
// that case the graph is unchanged and generation is empty.
[[nodiscard]] TheoremShortcutResult add_theorem_shortcuts(
    TheoremGraph& graph,
    const std::vector<TheoremShortcutRequest>& requests,
    std::size_t steiner_level);

}  // namespace albf
