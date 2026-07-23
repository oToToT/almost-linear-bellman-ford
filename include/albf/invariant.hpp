#pragma once

#include "albf/theorem_graph.hpp"

#include <cstddef>
#include <memory>
#include <optional>
#include <stdexcept>
#include <vector>

namespace albf {

using InvariantTreeId = std::size_t;
using InvariantNodeId = std::size_t;
using InvariantOccurrenceId = std::size_t;

enum class InvariantTreeDirection : std::uint8_t {
    Out,
    In,
};

// One leaf shortcut owned by a maintained tree.  Out-trees own
// (steiner, leaf) edges and in-trees own (leaf, steiner) edges.
struct InvariantBoundarySpec {
    TheoremVertexId leaf = 0;
    TheoremEdgeId shortcut = 0;
};

// The shortest-path tree is supplied explicitly by Insert's search routine.
// For an out-tree every tree edge is directed parent -> child.  For an
// in-tree it is directed child -> parent.  The edge list must form one
// arborescence rooted at root and may contain inactive edges only when they
// are listed in stable_negative_macros.
//
// stable_negative_macros is the deliberate executable relaxation of the
// physical-edge clause in arXiv:2607.19346v1, Lemma 4.19: repeated Lemma 1.2
// normalization retires a negative edge and gives it an exact replacement
// containing one negative hop.  A later reweighting may neutralize that hop,
// after which refreshed classifications give the replacement zero negative
// hops.  Historical trees retain the logical root atomically in either state
// instead of splicing the normalization gadget into a nonnegative suffix.
struct InvariantTreeSpec {
    InvariantTreeDirection direction = InvariantTreeDirection::Out;
    std::size_t level = 0;
    TheoremVertexId root = 0;
    TheoremVertexId steiner = 0;
    double delta = 0.0;

    // The unique head of the negative macro at the root of an out-tree.  It
    // is the r' exception in Lemma 4.19.  In-trees must leave this empty.
    std::optional<TheoremVertexId> negative_head;

    std::vector<TheoremEdgeId> tree_edges;
    std::vector<InvariantBoundarySpec> boundary_shortcuts;
    std::vector<TheoremEdgeId> stable_negative_macros;

    // Retained as tree-template metadata for snapshot/recursive cloning.
    // A frontier recreated during pruning derives its role path-locally from
    // the root-to-frontier semantic signature: zero objective defect is Real
    // and a positive defect is Auxiliary.
    TheoremEdgeRole shortcut_role = TheoremEdgeRole::Real;
    TheoremEdgeVisibility shortcut_visibility =
        default_visibility(TheoremEdgeRole::Real);
};

struct MaintainInvariantStats {
    std::size_t repaired_occurrences = 0;
    std::size_t inserted_tree_nodes = 0;
    std::size_t pruned_tree_nodes = 0;
    std::size_t created_boundary_edges = 0;
    std::size_t retired_boundary_edges = 0;

    // Child references inspected while validating and streaming replacement
    // DAGs.  A memoized tree-segment jump counts once, independent of the
    // number of active edges represented by that segment.
    std::size_t replacement_dag_arcs_examined = 0;
};

struct InvariantNodeView {
    InvariantNodeId id = 0;
    TheoremVertexId vertex = 0;
    bool live = false;
    std::optional<InvariantNodeId> parent;
    std::optional<TheoremEdgeId> parent_edge;
    std::optional<TheoremEdgeId> boundary_shortcut;
};

// reweight_and_maintain() validates all preconditions before changing graph
// weights.  If the subsequent structural repair fails, this exception tells
// a caller that the potential was already committed.  The theorem driver
// propagates the failure and does not attempt to continue from that state.
class InvariantReweightMaintenanceError : public std::logic_error {
public:
    using std::logic_error::logic_error;
};

// Executable maintenance core for the trees in Lemma 4.19.  It deliberately
// does not compute the initial shortest-path trees; the forward/backward
// search supplies those through insert_tree().  All mutation after insertion
// is handled here: lazy replacement expansion, reverse occurrence tracking,
// level-ordered pruning, and propagation of retired leaf shortcuts.  If a
// replacement path intersects an existing tree vertex, both root paths must
// have the same weight and exact additive semantic signature; only then is the
// existing prefix retained.  The search layer chooses the canonical tree, and
// maintenance propagates and validates that signature through repairs,
// suffix macros, and recreated path-local frontier shortcuts.
class MaintainInvariant {
public:
    // Disabling automatic validation skips the expensive full-forest check
    // after insert/maintenance mutations.  Explicit validate_or_throw()
    // calls remain available and always validate.
    explicit MaintainInvariant(TheoremGraph& graph,
                               bool validate_after_mutation = true);
    ~MaintainInvariant();

    MaintainInvariant(const MaintainInvariant&) = delete;
    MaintainInvariant& operator=(const MaintainInvariant&) = delete;
    MaintainInvariant(MaintainInvariant&&) noexcept;
    MaintainInvariant& operator=(MaintainInvariant&&) noexcept;

    InvariantTreeId insert_tree(InvariantTreeSpec spec);

    // Registers a negative logical edge retired by versioned Lemma 1.2
    // normalization.  Existing and future tree occurrences keep this edge as
    // an atomic certificate arc; active graph algorithms still see only its
    // replacement path through TheoremGraph's filtered views.  Batch
    // registration validates the union replacement DAG once, and registering
    // an already-registered stable ID is a no-op.
    void register_stable_negative_macro(TheoremEdgeId edge);
    void register_stable_negative_macros(
        const std::vector<TheoremEdgeId>& edges);

    // Applies the potential to the history-preserving graph, updates every
    // Delta by phi(steiner)-phi(root), repairs replaced nonnegative tree arcs,
    // and prunes in increasing Steiner-level order.  A structural failure
    // after the potential commit throws InvariantReweightMaintenanceError.
    [[nodiscard]] MaintainInvariantStats reweight_and_maintain(
        const std::vector<double>& potential);

    // Repairs/prunes after replacements were installed by another component
    // (for example shortcut maintenance).  Delta values are unchanged.
    [[nodiscard]] MaintainInvariantStats maintain();

    [[nodiscard]] std::size_t tree_count() const noexcept;
    [[nodiscard]] double delta(InvariantTreeId tree) const;
    [[nodiscard]] bool contains_vertex(InvariantTreeId tree,
                                       TheoremVertexId vertex) const;
    [[nodiscard]] std::optional<InvariantNodeView> find_node(
        InvariantTreeId tree, TheoremVertexId vertex) const;
    [[nodiscard]] std::vector<InvariantNodeView> live_nodes(
        InvariantTreeId tree) const;

    // Exports the current live forest in the same compact form accepted by
    // insert_tree().  Stable edge and vertex IDs are retained.  This is the
    // state-transfer primitive needed when a recursive layered construction
    // makes independent copies of the current MaintainInvariant data
    // structure.  The operation is linear in the number of live tree nodes
    // and owned boundary shortcuts; tombstoned history is not copied.
    [[nodiscard]] std::vector<InvariantTreeSpec> snapshot_tree_specs() const;

    // Live tree-arc occurrences that currently name edge.  Tombstoned
    // occurrences are filtered out.
    [[nodiscard]] std::vector<InvariantOccurrenceId> edge_users(
        TheoremEdgeId edge) const;

    // Expensive internal-consistency check intended for tests and debug
    // builds.  It verifies arborescences, endpoint orientation, level order,
    // boundary weights, threshold invariants, and the reverse-use index.
    void validate_or_throw() const;

private:
    struct Impl;
    std::unique_ptr<Impl> impl_;
};

}  // namespace albf
