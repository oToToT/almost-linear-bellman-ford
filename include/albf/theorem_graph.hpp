#pragma once

#include "albf/config.hpp"
#include "albf/graph.hpp"
#include "albf/runtime_proof_checks.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace albf {

// The shortcutting proof needs more state than DirectedGraph deliberately
// exposes.  In particular, deleting a shortcut must not invalidate an ID used
// by a maintained tree, and reweighting must not change which edges count as
// negative hops.  TheoremGraph is the owning, history-preserving graph used by
// those proof-level algorithms.  Its IDs are dense and are never recycled.
using TheoremVertexId = std::size_t;
using TheoremEdgeId = std::size_t;
using TheoremGeneration = std::uint64_t;

// Canonical path components use a checked two-word unsigned integer.  Edge
// atoms occupy one word, so the sum of at most 2^64-1 atoms cannot overflow.
// This gives O(1) addition/comparison in the 64-bit word-RAM model without
// modular wraparound (which would not preserve prefix order).
struct CanonicalValue {
    std::uint64_t high = 0;
    std::uint64_t low = 0;

    CanonicalValue() = default;
    CanonicalValue(std::uint64_t high_word,
                   std::uint64_t low_word) noexcept
        : high(high_word), low(low_word) {}

    // Verification builds may attach a separately domain-separated 128-bit
    // additive shadow.  It does not participate in ordering: disagreement
    // after the normal fixed-width value ties is reported as an observed
    // collision.  This keeps the checked execution identical unless the
    // collision detector fires.  It is finite-run evidence, not a replacement
    // for the paper's unspecified variable-width independent tag family.
#if ALBF_ENABLE_RUNTIME_PROOF_CHECKS
    std::uint64_t proof_shadow_high = 0;
    std::uint64_t proof_shadow_low = 0;
    bool proof_shadow_active = false;
#endif

    [[nodiscard]] friend bool operator==(
        const CanonicalValue& left,
        const CanonicalValue& right) {
        if (left.high != right.high || left.low != right.low) {
            return false;
        }
#if ALBF_ENABLE_RUNTIME_PROOF_CHECKS
        if (left.proof_shadow_active != right.proof_shadow_active ||
            left.proof_shadow_high != right.proof_shadow_high ||
            left.proof_shadow_low != right.proof_shadow_low) {
            throw RuntimeProofCheckError(
                "runtime proof check detected a fixed-width canonical "
                "collision");
        }
#endif
        return true;
    }

    [[nodiscard]] friend bool operator!=(
        const CanonicalValue& left,
        const CanonicalValue& right) {
        return !(left == right);
    }

    [[nodiscard]] friend bool operator<(
        const CanonicalValue& left,
        const CanonicalValue& right) {
        if (left.high != right.high) {
            return left.high < right.high;
        }
        if (left.low != right.low) {
            return left.low < right.low;
        }
#if ALBF_ENABLE_RUNTIME_PROOF_CHECKS
        if (left.proof_shadow_active != right.proof_shadow_active ||
            left.proof_shadow_high != right.proof_shadow_high ||
            left.proof_shadow_low != right.proof_shadow_low) {
            throw RuntimeProofCheckError(
                "runtime proof check detected a fixed-width canonical "
                "ordering collision");
        }
#endif
        return false;
    }
};

[[nodiscard]] inline CanonicalValue canonical_value_add(
    CanonicalValue left, CanonicalValue right) {
    CanonicalValue result;
    result.low = left.low + right.low;
    const std::uint64_t carry = result.low < left.low ? 1U : 0U;
    const std::uint64_t high = left.high + right.high;
    if (high < left.high ||
        (carry != 0U &&
         high == std::numeric_limits<std::uint64_t>::max())) {
        throw std::overflow_error("canonical path signature overflowed");
    }
    result.high = high + carry;
#if ALBF_ENABLE_RUNTIME_PROOF_CHECKS
    result.proof_shadow_active =
        left.proof_shadow_active || right.proof_shadow_active;
    // The shadow is a collision detector, not an ordering coordinate, so
    // modular addition is intentional.
    result.proof_shadow_high =
        left.proof_shadow_high + right.proof_shadow_high;
    result.proof_shadow_low =
        left.proof_shadow_low + right.proof_shadow_low;
#endif
    return result;
}

// The first component is an additive refinement of the old all-objective
// boolean: zero paths are preferred, while positive values remain ordered
// after extension.  The isolation lanes are domain-separated pseudorandom
// functions of one uint64 graph seed and the stable edge ID.  Their path sums
// are exact checked CanonicalValues, but the two lanes are not independent
// entropy: a run has at most 64 random bits and this fixed-width convention
// cannot by itself establish an arbitrary n^-C isolation guarantee.
struct CanonicalSignature {
    CanonicalValue objective_defect;
    CanonicalValue isolation_primary;
    CanonicalValue isolation_secondary;

    [[nodiscard]] friend bool operator==(
        const CanonicalSignature& left,
        const CanonicalSignature& right) {
        return left.objective_defect == right.objective_defect &&
               left.isolation_primary == right.isolation_primary &&
               left.isolation_secondary == right.isolation_secondary;
    }

    [[nodiscard]] friend bool operator!=(
        const CanonicalSignature& left,
        const CanonicalSignature& right) {
        return !(left == right);
    }

    [[nodiscard]] friend bool operator<(
        const CanonicalSignature& left,
        const CanonicalSignature& right) {
        if (left.objective_defect != right.objective_defect) {
            return left.objective_defect < right.objective_defect;
        }
        if (left.isolation_primary != right.isolation_primary) {
            return left.isolation_primary < right.isolation_primary;
        }
        return left.isolation_secondary < right.isolation_secondary;
    }
};

[[nodiscard]] inline CanonicalSignature canonical_signature_add(
    const CanonicalSignature& left, const CanonicalSignature& right) {
    return CanonicalSignature{
        canonical_value_add(left.objective_defect,
                            right.objective_defect),
        canonical_value_add(left.isolation_primary,
                            right.isolation_primary),
        canonical_value_add(left.isolation_secondary,
                            right.isolation_secondary)};
}

[[nodiscard]] inline CanonicalSignature canonical_zero_signature() {
    return {};
}

[[nodiscard]] inline CanonicalSignature
canonical_auxiliary_structural_signature() noexcept {
    return CanonicalSignature{CanonicalValue{0, 1}, {}, {}};
}

enum class TheoremEdgeRole : std::uint8_t {
    Real,
    Auxiliary,
};

// Visibility is independent of role.  This is important for anchoring
// constraints such as the reverse equality edge used when an S6 delta is
// clamped: such an edge can constrain a potential without becoming an
// objective edge or a negative-hop search edge.
enum class TheoremEdgeVisibility : std::uint8_t {
    None = 0,
    Objective = 1U << 0U,
    Search = 1U << 1U,
    Potential = 1U << 2U,
};

[[nodiscard]] constexpr TheoremEdgeVisibility operator|(
    TheoremEdgeVisibility left, TheoremEdgeVisibility right) noexcept {
    return static_cast<TheoremEdgeVisibility>(
        static_cast<std::uint8_t>(left) |
        static_cast<std::uint8_t>(right));
}

[[nodiscard]] constexpr TheoremEdgeVisibility operator&(
    TheoremEdgeVisibility left, TheoremEdgeVisibility right) noexcept {
    return static_cast<TheoremEdgeVisibility>(
        static_cast<std::uint8_t>(left) &
        static_cast<std::uint8_t>(right));
}

constexpr TheoremEdgeVisibility& operator|=(
    TheoremEdgeVisibility& left, TheoremEdgeVisibility right) noexcept {
    left = left | right;
    return left;
}

[[nodiscard]] constexpr bool has_visibility(
    TheoremEdgeVisibility flags,
    TheoremEdgeVisibility requested) noexcept {
    return (static_cast<std::uint8_t>(flags) &
            static_cast<std::uint8_t>(requested)) != 0U;
}

[[nodiscard]] constexpr TheoremEdgeVisibility default_visibility(
    TheoremEdgeRole role) noexcept {
    return role == TheoremEdgeRole::Real
               ? TheoremEdgeVisibility::Objective |
                     TheoremEdgeVisibility::Search |
                     TheoremEdgeVisibility::Potential
               : TheoremEdgeVisibility::Search |
                     TheoremEdgeVisibility::Potential;
}

enum class TheoremGraphViewKind : std::uint8_t {
    RealObjective,
    Search,
    Potential,
};

enum class NegativeHopClass : std::uint8_t {
    Nonnegative,
    Negative,
};

struct TheoremVertexRecord {
    TheoremVertexId id = 0;

    // Level zero contains original vertices and their level-zero gadget or
    // layered copies.  Positive levels contain the Steiner batches S_i.
    std::size_t steiner_level = 0;

    // Canonical identity before layered copying.  A canonical vertex maps to
    // itself; every copy maps directly to the same canonical vertex (rather
    // than forming a chain of copies).  Copies retain the Steiner level of the
    // canonical vertex.
    TheoremVertexId original_vertex = 0;

    [[nodiscard]] bool is_steiner() const noexcept {
        return steiner_level != 0;
    }

    [[nodiscard]] bool is_copy() const noexcept {
        return id != original_vertex;
    }
};

struct TheoremEdgeRecord {
    TheoremEdgeId id = 0;
    TheoremVertexId from = 0;
    TheoremVertexId to = 0;
    double weight = 0.0;
    TheoremEdgeRole role = TheoremEdgeRole::Real;
    TheoremEdgeVisibility visibility = default_visibility(
        TheoremEdgeRole::Real);
    bool active = true;

    // This classification is the hop-counting sign frozen by the algorithm.
    // It intentionally need not agree with weight < 0 after reweighting.
    NegativeHopClass negative_hop = NegativeHopClass::Nonnegative;
    TheoremGeneration generation = 0;

    // A witness is a historical path represented by this logical edge.  A
    // replacement is the path installed when this edge becomes inactive.
    // Empty vectors mean that no such path is represented in this state.
    std::vector<TheoremEdgeId> witness;
    std::vector<TheoremEdgeId> replacement;

    // Semantic signature is invariant under witness/replacement expansion.
    // Its objective defect is explicitly remapped when a recursive child
    // changes the edge's objective role.  Encoding atoms are fresh per
    // physical record and only break ties between two current encodings of
    // the same semantic path.  Both kinds of path total use checked additive
    // CanonicalValue arithmetic.
    CanonicalSignature canonical_signature;
    CanonicalValue encoding_primary;
    CanonicalValue encoding_secondary;

    [[nodiscard]] bool is_negative_hop() const noexcept {
        return negative_hop == NegativeHopClass::Negative;
    }

    [[nodiscard]] bool is_currently_negative() const noexcept {
        return weight < 0.0;
    }
};

struct TheoremEdgeSpec {
    TheoremVertexId from = 0;
    TheoremVertexId to = 0;
    double weight = 0.0;
    TheoremEdgeRole role = TheoremEdgeRole::Real;

    // If omitted, the role's default visibility, the sign of weight, and the
    // graph's current generation are used, respectively.
    std::optional<TheoremEdgeVisibility> visibility;
    std::optional<NegativeHopClass> negative_hop;
    std::optional<TheoremGeneration> generation;
    std::vector<TheoremEdgeId> witness;

    // A witnessed edge derives this automatically when omitted.  A
    // witnessless omitted signature denotes a new primitive edge.  Gadget,
    // copy, and macro constructors must pass an explicit zero/inherited/sum
    // signature instead.  The graph rejects any nonempty witness whose sum
    // differs from the supplied or derived semantic signature.
    std::optional<CanonicalSignature> canonical_signature;
};

struct TheoremEdgeWeightUpdate {
    TheoremEdgeId edge = 0;
    double weight = 0.0;
};

// One active logical edge and the equal-weight path that supersedes it.
// Batch replacement permits paths to reference other edges retired by the
// same batch; the prospective dependency graph must remain acyclic and end
// in active edges.
struct TheoremEdgeReplacementRequest {
    TheoremEdgeId edge = 0;
    std::vector<TheoremEdgeId> replacement;
};

enum class TheoremWeightClassificationPolicy : std::uint8_t {
    PreserveFrozenClass,
    ReclassifyUpdatedEdgesFromSign,
};

enum class TheoremViolationCode : std::uint8_t {
    ActiveIndex,
    OriginalMapping,
    RoleVisibility,
    I1NegativeIncidence,
    I1RealNegativeTailOutgoing,
    I1RealNegativeHeadIncoming,
    I2SameLevelSteinerEdge,
    I4NegativeEdgeAtSteinerLevel,
    WitnessReference,
    WitnessEndpoints,
    WitnessWeight,
    WitnessCanonicalSignature,
    ReplacementState,
    ReplacementReference,
    ReplacementEndpoints,
    ReplacementWeight,
    ReplacementCanonicalSignature,
    ReplacementCycle,
    ReplacementUnresolved,
    FrozenSignMismatch,
};

struct TheoremValidationIssue {
    TheoremViolationCode code = TheoremViolationCode::OriginalMapping;
    std::optional<TheoremVertexId> vertex;
    std::optional<TheoremEdgeId> edge;
    std::string message;
};

struct TheoremValidationOptions {
    bool check_original_mapping = true;
    bool check_role_visibility = true;
    bool check_i1 = true;
    bool check_i2 = true;
    bool check_i4 = true;
    bool check_witnesses = true;
    bool check_replacements = true;

    // Deletion without replacement is useful for edges that are no longer
    // needed.  Algorithms that require every inactive edge to remain
    // expandable can opt into the stricter condition.
    bool require_replacement_for_inactive_edges = false;
    bool require_replacements_to_resolve_to_active_edges = true;

    // Normally false: disagreement is expected after a frozen graph is
    // reweighted.  This is useful immediately before freezing or in tests.
    bool require_frozen_class_to_match_current_sign = false;

    double absolute_weight_tolerance = 1e-12;
    double relative_weight_tolerance = 1e-10;
};

struct TheoremValidationReport {
    std::vector<TheoremValidationIssue> issues;

    [[nodiscard]] bool ok() const noexcept { return issues.empty(); }

    // Throws std::logic_error containing all issue messages if !ok().
    void throw_if_invalid() const;
};

class TheoremGraphView;

class TheoremGraph {
public:
    // All pseudorandom signature and encoding lanes are domain-separated
    // outputs of this single seed.  A fixed nonzero seed is reproducible; it
    // must not be interpreted as independent entropy per lane.
    explicit TheoremGraph(
        std::uint64_t canonical_seed =
            UINT64_C(0x6a09e667f3bcc909),
        bool enable_runtime_proof_collision_shadow = false);

    [[nodiscard]] static TheoremGraph from_directed_graph(
        const DirectedGraph& graph,
        std::uint64_t canonical_seed =
            UINT64_C(0x6a09e667f3bcc909),
        bool enable_runtime_proof_collision_shadow = false);

    void reserve_vertices(std::size_t count);
    void reserve_edges(std::size_t count);

    // Adds a new canonical vertex.  add_original_vertex() is the level-zero
    // spelling; add_steiner_vertex() rejects level zero.
    TheoremVertexId add_vertex(std::size_t steiner_level);
    TheoremVertexId add_original_vertex();
    TheoremVertexId add_steiner_vertex(std::size_t steiner_level);

    // A layered copy retains the source's canonical original and Steiner
    // level, even when the source is itself already a copy.
    TheoremVertexId add_vertex_copy(TheoremVertexId source);

    [[nodiscard]] std::size_t vertex_count() const noexcept;
    [[nodiscard]] std::size_t edge_count() const noexcept;

    [[nodiscard]] const TheoremVertexRecord& vertex(
        TheoremVertexId id) const;
    [[nodiscard]] const TheoremEdgeRecord& edge(TheoremEdgeId id) const;

    [[nodiscard]] CanonicalSignature canonical_signature_of_path(
        const std::vector<TheoremEdgeId>& path) const;
    [[nodiscard]] std::uint64_t canonical_seed() const noexcept;
    [[nodiscard]] bool runtime_proof_collision_shadow_enabled()
        const noexcept;

    [[nodiscard]] std::vector<TheoremVertexId> copies_of(
        TheoremVertexId canonical_vertex) const;
    [[nodiscard]] std::vector<TheoremVertexId> vertices_at_steiner_level(
        std::size_t level) const;

    TheoremEdgeId add_edge(TheoremVertexId from, TheoremVertexId to,
                           double weight,
                           TheoremEdgeRole role = TheoremEdgeRole::Real);
    TheoremEdgeId add_edge(TheoremVertexId from, TheoremVertexId to,
                           double weight, TheoremEdgeRole role,
                           TheoremEdgeVisibility visibility);
    TheoremEdgeId add_edge(TheoremEdgeSpec spec);

    // Provenance updates are checked before committing.  A nonempty sequence
    // must be a contiguous path with the logical edge's endpoints, weight,
    // and exact additive semantic signature.
    void set_witness(TheoremEdgeId edge,
                     std::vector<TheoremEdgeId> witness);
    void clear_witness(TheoremEdgeId edge);

    void deactivate_edge(TheoremEdgeId edge);
    void replace_edge(TheoremEdgeId edge,
                      std::vector<TheoremEdgeId> replacement);

    // Atomically retires a set of active edges.  The complete prospective
    // state is validated with generation-stamped shared state in amortized
    // O(requests + reachable replacement references) time before any edge is
    // changed.  Thus requests may depend on one another in any input order,
    // but cycles, unresolved dependencies, duplicate owners, and paths with
    // mismatched endpoints, weight, or semantic signature leave the graph
    // unchanged.
    void replace_edges_batch(
        std::vector<TheoremEdgeReplacementRequest> requests);
    void set_replacement(TheoremEdgeId inactive_edge,
                         std::vector<TheoremEdgeId> replacement);
    void clear_replacement(TheoremEdgeId inactive_edge);
    void reactivate_edge(TheoremEdgeId edge);

    // Returns {edge} when it is active.  Otherwise recursively expands its
    // replacement edges until only active IDs remain.  Missing replacements,
    // dependency cycles, or malformed paths throw std::logic_error.
    [[nodiscard]] std::vector<TheoremEdgeId> resolve_to_active_edges(
        TheoremEdgeId edge) const;

    // Atomic controlled mutation for persistent normalization gadgets.  All
    // IDs and weights are checked first, duplicate IDs are rejected, and every
    // represented witness/replacement must still have the right total weight
    // after the complete batch.  Thus dependent gadget spokes can be shifted
    // together without exposing a partially updated state.
    void update_edge_weight(
        TheoremEdgeId edge, double weight,
        TheoremWeightClassificationPolicy classification_policy =
            TheoremWeightClassificationPolicy::PreserveFrozenClass);
    void update_edge_weights(
        const std::vector<TheoremEdgeWeightUpdate>& updates,
        TheoremWeightClassificationPolicy classification_policy =
            TheoremWeightClassificationPolicy::PreserveFrozenClass);

    void set_edge_visibility(TheoremEdgeId edge,
                             TheoremEdgeVisibility visibility);

    [[nodiscard]] TheoremGeneration current_generation() const noexcept;
    TheoremGeneration advance_generation();
    void advance_to_generation(TheoremGeneration generation);

    // Before freezing, reweighting keeps classifications of active physical
    // edges synchronized with their new signs.  Inactive logical/provenance
    // edges always retain their historical hop class unless explicitly
    // reclassified; maintained trees may still use that class as a macro.
    void freeze_negative_hops();
    void unfreeze_negative_hops();
    void reclassify_active_negative_hops_from_current_signs();

    // Explicit whole-history operation.  Most round-boundary code should use
    // the active-only variant above.
    void reclassify_negative_hops_from_current_signs();
    void reclassify_edge(TheoremEdgeId edge,
                         NegativeHopClass classification);
    [[nodiscard]] bool negative_hops_frozen() const noexcept;

    // Applies w'(u,v)=w(u,v)+potential[u]-potential[v] atomically to every
    // edge, including inactive edges used by witnesses and replacements.
    void reweight(const std::vector<double>& potential);

    // Raw adjacency preserves inactive IDs for dependency maintenance.
    [[nodiscard]] const std::vector<TheoremEdgeId>& all_outgoing_edges(
        TheoremVertexId vertex) const;
    [[nodiscard]] const std::vector<TheoremEdgeId>& all_incoming_edges(
        TheoremVertexId vertex) const;

    // Active adjacency is filtered by the requested theorem graph view.
    [[nodiscard]] std::vector<TheoremEdgeId> active_edge_ids(
        TheoremGraphViewKind kind = TheoremGraphViewKind::Search) const;

    // All active records, independent of visibility.  The implementation
    // maintains this set on insertion/retirement, so enumerating a live
    // recursive snapshot is proportional to the live graph rather than to
    // the stable-ID history.  IDs are returned in increasing order.
    [[nodiscard]] std::vector<TheoremEdgeId> active_record_ids() const;
    [[nodiscard]] std::vector<TheoremEdgeId> active_outgoing_edges(
        TheoremVertexId vertex,
        TheoremGraphViewKind kind = TheoremGraphViewKind::Search) const;
    [[nodiscard]] std::vector<TheoremEdgeId> active_incoming_edges(
        TheoremVertexId vertex,
        TheoremGraphViewKind kind = TheoremGraphViewKind::Search) const;

    [[nodiscard]] TheoremGraphView view(TheoremGraphViewKind kind) const;
    [[nodiscard]] TheoremGraphView real_objective_view() const;
    [[nodiscard]] TheoremGraphView search_view() const;
    [[nodiscard]] TheoremGraphView potential_view() const;

    [[nodiscard]] TheoremValidationReport validate(
        const TheoremValidationOptions& options = {}) const;

private:
    friend class TheoremGraphView;

    [[nodiscard]] bool edge_is_visible(
        const TheoremEdgeRecord& edge, TheoremGraphViewKind kind) const;
    void register_active_edge(TheoremEdgeId edge);
    void unregister_active_edge(TheoremEdgeId edge) noexcept;
    void validate_vertex_id(TheoremVertexId id) const;
    void validate_edge_id(TheoremEdgeId id) const;

    std::vector<TheoremVertexRecord> vertices_;
    std::vector<TheoremEdgeRecord> edges_;
    std::vector<std::vector<TheoremEdgeId>> outgoing_;
    std::vector<std::vector<TheoremEdgeId>> incoming_;

    // Dense live set with O(1) swap deletion.  Stable IDs still index every
    // historical record, but ordinary live-state enumeration never scans
    // tombstones.  Public enumeration sorts a copy for reproducibility.
    std::vector<TheoremEdgeId> active_edges_;
    std::vector<std::size_t> active_edge_position_;
    TheoremGeneration current_generation_ = 0;
    bool negative_hops_frozen_ = false;

    // Reused by replace_edges_batch().  Epoch stamps make a small batch touch
    // only its requests and reachable replacement DAG; resizing occurs only
    // when stable edge history grows and is therefore amortized over inserts.
    std::vector<std::uint64_t> replacement_request_stamp_;
    std::vector<std::size_t> replacement_request_index_;
    std::vector<std::uint64_t> replacement_state_stamp_;
    std::vector<std::uint8_t> replacement_state_;
    std::uint64_t replacement_scratch_epoch_ = 0;
    std::uint64_t canonical_seed_ = 0;
    bool runtime_proof_collision_shadow_enabled_ = false;
};

// A lightweight non-owning filtered view.  All vertices keep their stable IDs;
// edge iteration and adjacency contain active edges with the corresponding
// visibility bit.  materialize() preserves vertex IDs and emits edges in the
// same order as edge_ids(), which makes differential testing straightforward.
class TheoremGraphView {
public:
    [[nodiscard]] TheoremGraphViewKind kind() const noexcept;
    [[nodiscard]] std::size_t vertex_count() const noexcept;
    [[nodiscard]] std::size_t edge_count() const;
    [[nodiscard]] bool contains_edge(TheoremEdgeId edge) const;

    [[nodiscard]] const TheoremVertexRecord& vertex(
        TheoremVertexId id) const;
    [[nodiscard]] const TheoremEdgeRecord& edge(TheoremEdgeId id) const;

    [[nodiscard]] std::vector<TheoremEdgeId> edge_ids() const;
    [[nodiscard]] std::vector<TheoremEdgeId> outgoing_edges(
        TheoremVertexId vertex) const;
    [[nodiscard]] std::vector<TheoremEdgeId> incoming_edges(
        TheoremVertexId vertex) const;

    [[nodiscard]] DirectedGraph materialize() const;

private:
    friend class TheoremGraph;
    TheoremGraphView(const TheoremGraph& graph, TheoremGraphViewKind kind)
        : graph_(&graph), kind_(kind) {}

    const TheoremGraph* graph_;
    TheoremGraphViewKind kind_;
};

}  // namespace albf
