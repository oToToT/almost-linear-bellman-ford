#pragma once

#include "albf/sssp.hpp"

#include <cstddef>
#include <cstdint>

namespace albf {

// Zero-valued parameters select the generalized asymptotic regime:
//   b = ceil(2^sqrt(log_2 n)),
//   h = ceil(2^(2*(log_2 n)^(1/4))),
//   base = b^3.
// Here n is the source-reachable vertex count. The schedule is selected once
// at the top-level call and reused in every recursive instance; it does not
// switch according to graph family or measured behavior.
//
// This is a generalized, not literal, instantiation of the paper's
// h=Theta(log^10 n). It eventually dominates every fixed polylogarithm, while
// its product over O(sqrt(log n)) recursion levels is
//   h^O(sqrt(log n)) = 2^O(log^(3/4) n) = n^o(1).
// The implementation's core/history potential and ghost insertion-capacity
// accounting keeps copied shortcut/tree state within that root-input bound
// under the explicit proof assumptions in docs/implementation-notes.md.
//
// Let h_effective=min(h,max(k,1)) for k frozen negative-hop arcs. StrongGraph
// physically materializes 2*h_effective+3 copies. Fixing uses h_effective+1
// on each asymmetric side and has the same logical copy count; an
// already-terminal fixing child is evaluated implicitly, while a nonterminal
// child remains materialized. This is an exact finite-hop clamp on instances
// without reachable negative cycles, not a hybrid fallback.
// The wider exact base is still 2^O(sqrt(log n)); it trades more leaf work for
// fewer recursive layered instances while keeping the leaf routine within a
// subpolynomial factor of its local logical input.
//
// Explicit values are useful for structural tests. They are reported as
// overrides because the library cannot infer how one value scales with n.
struct AlmostLinearOptions {
  // Zero obtains a fresh seed from std::random_device.
  std::uint64_t random_seed = 0;
  std::size_t branching_factor = 0;
  std::size_t hop_bound = 0;
  std::size_t base_negative_vertices = 0;
};

struct AlmostLinearStats {
  // The parameter schedule selected for this call.
  std::size_t branching_factor = 0;
  std::size_t hop_bound = 0;
  std::size_t base_negative_vertices = 0;

  std::uint64_t recursion_calls = 0;
  std::uint64_t max_recursion_depth = 0;
  std::uint64_t shortcut_rounds = 0;
  // Maxima for any one logical graph-shaped state, not aggregate live memory.
  // A streamed terminal fixing product contributes the size of the equivalent
  // explicit product even though that product is never allocated. The dense
  // overload includes its declared public graph/output universe here.
  std::size_t peak_vertices = 0;
  std::size_t peak_edges = 0;
  std::size_t peak_maintenance_tree_nodes = 0;

  // Search examinations actually performed by explicit or synthesized search
  // routines. This excludes construction, normalization, copying, indexing,
  // and owner/tree maintenance; wall time remains the total-work measurement.
  std::uint64_t edge_scans = 0;
  std::uint64_t shortcut_edges_added = 0;
  std::uint64_t auxiliary_shortcut_edges_added = 0;
  // Sum of the immutable local |E_0| values over all visited recursion nodes.
  std::uint64_t recursion_tree_input_edges = 0;
  std::uint64_t recursion_tree_input_maintenance_nodes = 0;
  std::uint64_t maintenance_rebuilds = 0;
  std::uint64_t maintenance_tree_nodes_pruned = 0;
  // Higher-level insertion-tree parent arcs resolved through persistent exact
  // lower-owner replacement paths during Section 4.6 maintenance.
  std::uint64_t maintenance_tree_arc_splices = 0;
  // Universal-source label sets that were already closed under every
  // nonnegative edge and therefore did not need a no-op Dijkstra pass.
  std::uint64_t uniform_initial_closures_skipped = 0;

  bool asymptotic_parameters = true;
};

struct AlmostLinearResult {
  SsspResult sssp;
  AlmostLinearStats stats;
};

struct SparseAlmostLinearResult {
  SparseSsspResult sssp;
  AlmostLinearStats stats;
};

// Integer-only implementation of the recursive shortcutting algorithm in
// arXiv:2607.19346v1. The cross-recursion algebra gives m^{1+o(1)} work and
// space on a source-reachable instance without a negative cycle conditional
// on the uniform local core-potential and current-owner ghost-capacity bounds
// stated in docs/complexity-audit.md. Neither local bound is completely proved
// by the v1 text or this repository; this is not an unconditional or
// machine-checked complexity theorem. Managed replacements preserve their
// complete (weight,tag) labels through per-owner direction offsets.
//
// The dense overload necessarily takes Omega(n) time and space to return n
// labels; the sparse overload below omits unreachable labels. Isolation tags
// contain 192 random bits in a checked 256-bit accumulator. Detected
// collisions restart, but this fixed-width finite-machine mechanism is not the
// paper's arbitrary-constant asymptotic failure parameter. Reachable
// negative-cycle reporting is a tested extension whose completeness is
// outside the proof scope. Explicit nonzero tuning parameters are intended
// for structural tests and finite-size engineering runs.
//
// Exact arithmetic is checked in Weight, and the internal isolation-label
// accumulator is checked separately. The function throws overflow_error if a
// path label, potential, fixing value, transformed edge, or isolation sum
// leaves its respective range, even when every input edge and final distance
// would fit.
[[nodiscard]] AlmostLinearResult
almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source,
                           const AlmostLinearOptions &options = {});

// Runs the same shortcutting algorithm but returns only finite
// source-reachable labels. Unlike the dense overload, its graph-indexing and
// result storage do not depend on the declared vertex universe. This is the
// appropriate API when vertex IDs are sparse or vertex_count() is enormous.
[[nodiscard]] SparseAlmostLinearResult
almost_linear_bellman_ford_sparse(const DirectedGraph &graph, Vertex source,
                                  const AlmostLinearOptions &options = {});

} // namespace albf
