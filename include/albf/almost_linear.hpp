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
// Thus the explicit layered factors preserve the m^{1+o(1)} recurrence.
//
// A recursive instance with k frozen negative-hop arcs materializes only
// min(h,max(k,1)) strong layers; the fixing construction uses one additional
// layer for its asymmetric h/h+1 sides. This is an exact finite-hop clamp on
// instances without reachable negative cycles, not a hybrid fallback.
// The wider exact base is still 2^O(sqrt(log n)) and avoids costly recursive
// layered instances without changing the m^{1+o(1)} bound.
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
  // Maxima for any one WorkGraph observed by the solver, not aggregate live
  // memory across temporary graphs.
  std::size_t peak_vertices = 0;
  std::size_t peak_edges = 0;
  std::size_t peak_maintenance_tree_nodes = 0;

  // Search volume; wall time remains the total-work measurement.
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

// Integer-only implementation of the recursive shortcutting algorithm in
// arXiv:2607.19346v1. The default H schedule above preserves the paper's
// m^{1+o(1)} recurrence under its fixed-E_0 accounting and canonical-path
// event, for the proved operation-bound scope of inputs without a reachable
// negative cycle. The fixed-width isolation tags are a finite-machine
// instantiation rather than the paper's arbitrary-constant high-probability
// parameter. Explicit nonzero tuning parameters are intended for tests and
// finite-size engineering runs.
//
// Exact arithmetic is checked in Weight, and the internal isolation-label
// accumulator is checked separately. The function throws overflow_error if a
// path label, potential, fixing value, transformed edge, or isolation sum
// leaves its respective range, even when every input edge and final distance
// would fit.
[[nodiscard]] AlmostLinearResult
almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source,
                           const AlmostLinearOptions &options = {});

} // namespace albf
