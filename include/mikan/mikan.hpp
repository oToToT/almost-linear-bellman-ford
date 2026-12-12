#pragma once

#include "mikan/sssp.hpp"

#include <cstddef>
#include <cstdint>

namespace mikan {

struct SolverStats {
  bool ordered_scan_solved = false;
  std::uint64_t integer_scales = 0;
  std::uint64_t recursion_calls = 0;
  std::uint64_t max_recursion_depth = 0;
  std::uint64_t ordered_merges = 0;
  // Edge examinations during search and relaxation, excluding preprocessing.
  std::uint64_t edge_scans = 0;
  // Largest individual graph encountered, including the input for dense output.
  std::size_t peak_vertices = 0;
  std::size_t peak_edges = 0;
  // Input-order probe. Includes a partial pass if a walk sum overflowed.
  unsigned alternating_passes = 0;
  bool alternating_scan_solved = false;
  bool queue_scan_solved = false;
  unsigned saved_scale_bits = 0;
  // Local shell exhaustion, completed staged outcomes, and abandoned attempts.
  std::uint64_t staged_fallbacks = 0, staged_frontiers = 0, staged_heavy = 0, staged_restarts = 0;
  // Band splits (Mikan, Sections 6 and 7 of paper/paper.tex) with a light or a heavy outcome, the
  // merges on the union of the bands and on the whole piece, and the largest
  // number of rounds either kind of merge used.
  std::uint64_t band_light = 0, band_heavy = 0, band_inner_merges = 0, band_outer_merges = 0;
  std::uint64_t band_inner_rounds = 0, band_outer_rounds = 0;
  // The experimental deep split: completed divisions, heavy outcomes, restarts,
  // wide cuts and those with a nonempty band, and the deepest level of a
  // division, overall and among the cuts with a nonempty band.
  std::uint64_t deep_frontiers = 0, deep_heavy = 0, deep_restarts = 0;
  std::uint64_t deep_wide_cuts = 0, deep_wide_bands = 0, deep_levels = 0, deep_band_levels = 0;
  // Final merges with two or more wide cuts outward, and inward.
  std::uint64_t deep_out_chains = 0, deep_in_chains = 0;
  // Test builds: merges whose bound on the cost of an ascent was checked.
  std::uint64_t deep_checked_merges = 0;
};

struct SolverResult {
  SsspResult sssp;
  SolverStats stats;
};

struct SparseSolverResult {
  SparseSsspResult sssp;
  SolverStats stats;
};

// Both entry points return empty labels for a source-reachable negative cycle.
// They throw std::out_of_range for an invalid source and std::overflow_error
// when a finite shortest distance is outside the signed 64-bit range.
//
// Built with Clang (CMake option MIKAN_VERIFIED), they run LLVM code generated
// by the Isabelle proofs in proof/, which also bound its running time. That
// code runs the baseline algorithm of the paper, with one merge per split.
// Graphs with 2^50 or more edges and dense answers with 2^63 or more vertices
// raise std::length_error. The statistics record only the sizes.
// Without MIKAN_VERIFIED both entry points run mikan::reference.
[[nodiscard]] SolverResult
shortest_paths(const DirectedGraph &graph, Vertex source);

// Returns only source-reachable labels, sorted by vertex ID. Storage is
// independent of the declared vertex count.
[[nodiscard]] SparseSolverResult
shortest_paths_sparse(const DirectedGraph &graph, Vertex source);

// The hand-written C++ solver, with full statistics. It runs Mikan. It is the
// reference in tests and benchmarks; with MIKAN_VERIFIED it is in the separate
// mikan_reference library target.
namespace reference {
[[nodiscard]] SolverResult
shortest_paths(const DirectedGraph &graph, Vertex source);
[[nodiscard]] SparseSolverResult
shortest_paths_sparse(const DirectedGraph &graph, Vertex source);
} // namespace reference

} // namespace mikan
