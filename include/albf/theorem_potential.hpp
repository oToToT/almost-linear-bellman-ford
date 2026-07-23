#pragma once

#include "albf/invariant.hpp"
#include "albf/theorem_adapter.hpp"

#include <cstddef>
#include <functional>
#include <optional>
#include <vector>

namespace albf {

// Floating-point feasibility policy for the projected parent potential.  A
// reduced Search-edge weight x is accepted when
//
//   x >= -(absolute + relative * scale),
//
// where scale includes the edge weight and both endpoint labels.
struct TheoremPotentialTolerance {
    double absolute = 1e-12;
    double relative = 1e-10;
};

struct TheoremPotentialOptions {
    TheoremPotentialTolerance tolerance;
    std::optional<double> layer_shift;

    // Whole-history validation recursively expands retired replacement
    // certificates and is intended for tests/debugging, not the recursive
    // solver's work profile.  Local construction and potential checks remain
    // enabled regardless of this flag.
    bool validate_structures = true;

    // When true, a successful verified potential is applied atomically to the
    // parent TheoremGraph.  The bridge requires the parent hop classes to have
    // been frozen first, so TheoremGraph::reweight() preserves them.
    bool apply_to_parent = false;

    // Non-owning snapshot of the parent's live MaintainInvariant forest.
    // Lemma 4.2 requires an independent copy in every G+ layer.  The pointed
    // vector must remain alive for this function call.  Null denotes an empty
    // forest.
    const std::vector<InvariantTreeSpec>* parent_invariant_forest = nullptr;
};

// A recursive implementation receives the child theorem graph, the zero
// labels representing the implicit universal source, and the immediate
// child-to-parent vertex map.  The latter must be used for per-vertex history
// rather than child.original_vertex, which is a transitive canonical identity
// and can collapse distinct parent copies.  Vertex IDs in the seed list are
// child stable IDs.  On success the oracle must return one finite distance
// label per child vertex.
using TheoremPotentialOracle = std::function<SsspResult(
    const TheoremGraph&, const std::vector<DistanceSeed>&,
    const std::vector<TheoremVertexId>&,
    const std::vector<InvariantTreeSpec>&)>;

// Narrow work counters for path-local signature reconstruction while copying
// the maintenance forest.  A fixed number of dense vertex arrays is allocated
// once per child construction; epoch stamps and touched buckets make each tree
// cost proportional only to its own occurrences and boundaries.
struct TheoremForestSignatureStats {
    // Parent snapshot size.  live_closure_records includes active records and
    // only the replacement closure reachable from the live forest; it must
    // not be confused with the parent's largest stable edge ID/history size.
    std::size_t active_parent_records = 0;
    std::size_t live_closure_records = 0;
    std::size_t replacement_closure_arcs = 0;
    std::size_t dense_workspace_vertices = 0;
    std::size_t trees_reconstructed = 0;
    std::size_t edge_occurrences_examined = 0;
    std::size_t boundary_lookups = 0;
    std::size_t peak_tree_vertices = 0;
};

struct TheoremPotentialBridgeResult {
    // Frozen active Search view of the parent.  Directed edge IDs map back via
    // materialized_search.theorem_edge_ids.
    MaterializedTheoremView materialized_search;

    // Lemma 4.2 construction.  Active non-frozen fake edges are promoted to
    // recursive constraints so every later potential respects shortcuts from
    // earlier rounds (the Claim 4.20 interpretation).
    BetweennessFixingGraph layered;

    // TheoremGraph form of layered.recursive_objective supplied to the oracle.
    // Copied, shifted, and sampled-negative records inherit both isolation
    // sums, while objective defect is recomputed for the child's
    // Real/Auxiliary role context.  Structural connectors carry zero semantic
    // signature.  A maintenance boundary gets a path-local owner clone when
    // that remapping makes its forest-path defect differ from the promoted
    // recursive record.
    TheoremGraph child;

    // Indexed by child vertex.  This is the parent Search-view vertex from
    // layered.vertex_mapping; central vertices therefore map identically.
    std::vector<TheoremVertexId> child_vertex_to_parent;

    // Indexed by child edge.  Structural edges have no parent edge.  Copied,
    // shifted, sampled-negative, and path-local boundary-clone edges map
    // through the materialized Search view to stable parent edge IDs.
    std::vector<std::optional<TheoremEdgeId>> child_edge_to_parent;

    // Independent mapped copies of the parent's live maintenance forest, one
    // for every central/forward/backward G+ copy.
    std::vector<InvariantTreeSpec> child_initial_forest;

    TheoremForestSignatureStats forest_signature_stats;

    SsspResult oracle_result;

    // Empty when the oracle reports a negative cycle.  Otherwise indexed by
    // stable parent vertex ID and already checked for Search-edge feasibility.
    std::vector<double> parent_potential;
    bool applied_to_parent = false;

    [[nodiscard]] bool has_negative_cycle() const noexcept {
        return oracle_result.has_reachable_negative_cycle();
    }
};

// Checks that potential is finite, has one label per parent vertex, and keeps
// every active, non-frozen Search edge nonnegative under the explicit numeric
// tolerance.  Potential-only edges are intentionally outside Lemmas 4.2/4.8.
// Throws std::invalid_argument for malformed inputs/tolerances and
// std::logic_error when a Search edge violates feasibility.
void verify_theorem_search_potential(
    const TheoremGraph& parent,
    const std::vector<double>& potential,
    TheoremPotentialTolerance tolerance = {});

// Materializes the parent's frozen Search view, builds Lemma 4.2 with the
// repaired all-active-nonnegative constraint policy, creates the recursive
// child graph with inherited canonical vertex mappings and Steiner levels,
// role-remapped additive edge signatures, and mapped maintenance trees;
// invokes oracle, projects successful labels, verifies them, and optionally
// applies them to parent.
[[nodiscard]] TheoremPotentialBridgeResult
compute_theorem_betweenness_potential(
    TheoremGraph& parent,
    const std::vector<TheoremVertexId>& sampled_negative_vertices,
    std::size_t hop_bound,
    const TheoremPotentialOracle& oracle,
    TheoremPotentialOptions options = {});

// Exact reference oracle used by this module's tests.  It materializes the
// child's real-objective view and runs the existing hybrid Bellman--Ford.  It
// is not the theorem's recursive almost-linear oracle.
[[nodiscard]] SsspResult exact_hybrid_theorem_potential_oracle_for_tests(
    const TheoremGraph& child,
    const std::vector<DistanceSeed>& implicit_source_seeds,
    const std::vector<TheoremVertexId>& child_to_parent,
    const std::vector<InvariantTreeSpec>& child_initial_forest);

}  // namespace albf
