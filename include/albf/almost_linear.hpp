#pragma once

#include "albf/runtime_proof_checks.hpp"
#include "albf/sssp.hpp"
#include "albf/theorem_parameters.hpp"

#include <cstddef>
#include <cstdint>
#include <vector>

namespace albf {

struct AlmostLinearOptions {
    // Zero draws a fresh 64-bit run seed.  Sampling and all domain-separated
    // canonical/encoding lanes derive from it; a nonzero value makes the
    // entire run reproducible (primarily for tests and benchmarks).  It is
    // one seed, not independent entropy for each displayed isolation lane.
    std::uint64_t random_seed = 0;
    TheoremParameterOverrides parameters;

    // Expensive whole-history structural checks after normalization,
    // reweighting, and maintenance.  They do not compare against
    // Bellman--Ford and are disabled by default so debug validation is not
    // charged to the solver's normal work profile.
    bool validate_invariants = false;
};

enum class RuntimeProofCheckStatus : std::uint8_t {
    not_compiled,
    passed,
};

// Finite-run evidence for the quantities used by Lemmas 4.8, 4.12, and
// 4.15--4.18.  Big-O-tilde statements contain hidden constants, so the
// observed ratios are evidence rather than a boolean asymptotic certificate.
struct RuntimeProofRoundCertificate {
    std::size_t instance = 0;
    std::size_t depth = 0;
    std::size_t round = 0;
    std::size_t vertices = 0;
    std::size_t initial_edges = 0;
    std::size_t stable_edges_before = 0;
    std::size_t stable_edges_after = 0;
    std::size_t hop_bound_before = 0;
    std::size_t hop_bound_after = 0;
    std::size_t negative_vertices = 0;
    std::size_t sampled_negative_vertices = 0;

    double lambda_total = 0.0;
    double lambda_normalization_divisor = 1.0;
    double weighted_search_total = 0.0;
    double weighted_search_ratio = 0.0;
    std::size_t strong_queue_pops = 0;
    std::size_t strong_edge_scans = 0;
    std::size_t direct_queue_pops = 0;
    std::size_t direct_edge_scans = 0;
    std::size_t raw_shortcut_candidates = 0;
    std::size_t shortcut_records_added = 0;
    std::size_t certificate_macro_records = 0;

    std::size_t transferred_live_records = 0;
    std::size_t transferred_replacement_arcs = 0;
    std::size_t transferred_tree_edge_visits = 0;
    std::size_t maintained_replacement_arcs = 0;
    std::size_t maintained_pruned_nodes = 0;

    bool hop_bound_before_verified = false;
    bool hop_reduction_applicable = false;
    bool hop_reduction_verified = false;
};

struct RuntimeProofCheckStats {
    bool compiled = runtime_proof_checks_enabled;
    bool exact_integral_arithmetic_required =
        runtime_proof_checks_enabled;
    bool fixed_width_collision_shadow =
        runtime_proof_checks_enabled;
    bool promoted_auxiliary_constraint_policy = true;
    RuntimeProofCheckStatus status =
        runtime_proof_checks_enabled
            ? RuntimeProofCheckStatus::passed
            : RuntimeProofCheckStatus::not_compiled;
    std::size_t exact_arithmetic_checks = 0;
    std::size_t structural_checks = 0;
    std::size_t potential_checks = 0;
    std::size_t transfer_checks = 0;
    std::size_t hop_reduction_checks = 0;
    std::size_t bounded_base_checks = 0;
    std::size_t final_result_checks = 0;
    std::vector<RuntimeProofRoundCertificate> rounds;
};

struct AlmostLinearRecursionStats {
    std::size_t depth = 0;
    std::size_t input_vertices = 0;
    std::size_t input_edges = 0;
    std::size_t initial_negative_vertices = 0;
    std::size_t shortcut_rounds = 0;
    std::size_t recursive_potential_calls = 0;
    std::size_t sampled_negative_vertices = 0;
    std::size_t neutralized_frozen_vertices_skipped = 0;
    // S1--S6/clamp edge records, excluding certificate-only macros.
    std::size_t shortcuts_added = 0;
    std::size_t normalization_edges_replaced = 0;
    std::size_t peak_vertices = 0;
    std::size_t peak_edges = 0;
    TheoremParameters parameters;
};

struct AlmostLinearStats {
    std::uint64_t random_seed = 0;
    TheoremParameters top_level_parameters;
    std::size_t recursion_calls = 0;
    std::size_t maximum_recursion_depth = 0;
    std::size_t total_shortcut_rounds = 0;
    std::size_t total_recursive_potential_calls = 0;
    // S1--S6/clamp edge records, excluding certificate-only macros.
    std::size_t total_shortcuts_added = 0;
    // The public SsspResult classifies every vertex downstream of a reachable
    // negative cycle, whereas Lemma 4.2 only reports cycle existence.  The
    // top-level wrapper performs linear-time SCC/condensation bookkeeping,
    // invokes the recursive theorem solver in report-only mode on mutually
    // edge-disjoint candidate components, then closes the detected components
    // forward in the condensation DAG.  Including the initial full report and
    // clean-remainder solve, direct theorem-call inputs total at most 3n
    // vertices and 3m edges; the theorem calls themselves are not being
    // described as linear work.
    std::size_t negative_cycle_scc_checks = 0;
    std::size_t negative_cycle_sccs_found = 0;
    std::size_t peak_vertices_in_one_instance = 0;
    std::size_t peak_edges_in_one_instance = 0;
    bool used_nonpaper_parameters = false;
    RuntimeProofCheckStats runtime_proof;
    std::vector<AlmostLinearRecursionStats> instances;
};

struct AlmostLinearResult {
    SsspResult sssp;
    AlmostLinearStats stats;
};

// Executes the recursive layered-betweenness/strong-search/S1--S6 flow of
// Hair--Li--Li--Zhang.  Distances are exact in the program's finite-double
// arithmetic model and no conventional O(nm) Bellman--Ford oracle is used.
// The theorem base cases use the exact negative-hop
// Bellman--Ford/Dijkstra primitive.  Engineering guards fail explicitly and
// never substitute that primitive for the recursive theorem path.
//
// arXiv:2607.19346v1 leaves canonical isolation, recursive maintenance
// transfer, and parts of the global charging proof underspecified.  This
// repository uses stable macro edges plus versioned Lemma 1.2 witnesses; the
// live-closure transfer and conservative b^3 charge are formalized in
// docs/PROOF_COMPLETION.md.  The implementation is still not advertised as a
// formal complexity-certified transcription: its fixed-width tags derive
// from one 64-bit seed instead of the proof's variable-width independent
// isolation family, and it uses finite double arithmetic.  See also
// docs/PAPER_NOTES.md.
[[nodiscard]] AlmostLinearResult almost_linear_bellman_ford(
    const DirectedGraph& graph,
    Vertex source,
    AlmostLinearOptions options = {});

[[nodiscard]] const char* almost_linear_implementation_note() noexcept;

[[nodiscard]] const char* runtime_proof_check_status_name(
    RuntimeProofCheckStatus status) noexcept;

}  // namespace albf
