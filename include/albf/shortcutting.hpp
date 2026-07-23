#pragma once

#include "albf/sssp.hpp"

#include <cstddef>
#include <vector>

namespace albf {

// This is a correctness-first implementation of the shortcutting core in
// Hair--Li--Li--Zhang, "Bellman-Ford in Almost-Linear Time" (2026).  It
// implements negative-incidence normalization, balanced forward/backward
// searches, and shortcuts (S1)--(S6), but deliberately omits the recursive
// betweenness-reduction algorithm and the complexity-critical
// MaintainInvariant data structure.  Consequently, it is NOT a certified
// m^{1+o(1)} implementation: its exact searches can take substantially more
// time and space.  An edge budget can be used to cap graph growth safely.
struct ShortcuttingOptions {
    // Maximum number of edges retained in a transformed graph.  Zero means
    // unlimited.  If a normalization or shortcutting round would exceed this
    // budget, the solver falls back to the exact k-negative-hop hybrid solver
    // on the last distance-equivalent graph.
    std::size_t edge_budget = 0;
};

struct ShortcuttingRoundStats {
    std::size_t hop_bound_before = 0;
    std::size_t hop_bound_after = 0;
    std::size_t vertices_before = 0;
    std::size_t edges_before = 0;
    std::size_t shortcut_vertices = 0;

    // Number of shortcut endpoint/sign classes whose retained, deduplicated
    // weight was new or strictly better than the pre-round edge in that class.
    // Negative and nonnegative parallel edges are kept separately because they
    // consume different numbers of negative hops.
    std::size_t shortcuts_added = 0;

    // Sizes after shortcut insertion and negative-incidence normalization.
    std::size_t vertices_after = 0;
    std::size_t edges_after = 0;
};

struct ShortcuttingStats {
    std::size_t rounds = 0;
    std::size_t initial_hop_bound = 0;
    std::size_t final_hop_bound = 0;

    std::size_t initial_vertices = 0;
    std::size_t initial_edges = 0;
    std::size_t final_vertices = 0;
    std::size_t final_edges = 0;
    std::size_t peak_vertices = 0;
    std::size_t peak_edges = 0;

    std::size_t shortcuts_added = 0;
    bool budget_fallback = false;
    std::size_t fallback_hop_bound = 0;
    std::vector<ShortcuttingRoundStats> round_history;
};

struct ShortcuttingResult {
    SsspResult sssp;
    ShortcuttingStats stats;
};

// Computes SSSP through the paper-inspired shortcutting prototype.  The
// returned distance, affected_by_negative_cycle, and predecessor arrays have
// exactly graph.vertex_count() entries.  Predecessors are cleared when the
// transformed graph contains normalization or Steiner vertices, because a
// predecessor in that expanded graph cannot in general be represented by the
// input graph's vertex-only predecessor API.
//
// Throws std::out_of_range when source is invalid.
[[nodiscard]] ShortcuttingResult shortcutting_sssp(
    const DirectedGraph& graph,
    Vertex source,
    ShortcuttingOptions options = {});

// A short runtime-facing disclaimer suitable for CLIs and benchmark reports.
[[nodiscard]] const char* shortcutting_implementation_note() noexcept;

}  // namespace albf
