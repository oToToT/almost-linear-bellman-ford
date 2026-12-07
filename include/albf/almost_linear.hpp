#pragma once

#include "albf/sssp.hpp"

#include <cstddef>
#include <cstdint>

namespace albf {

struct AlmostLinearStats {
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
};

struct AlmostLinearResult {
  SsspResult sssp;
  AlmostLinearStats stats;
};

struct SparseAlmostLinearResult {
  SparseSsspResult sssp;
  AlmostLinearStats stats;
};

// Both entry points return empty labels for a source-reachable negative cycle.
// They throw std::out_of_range for an invalid source and std::overflow_error
// when a finite shortest distance is outside the signed 64-bit range.
//
// Built with Clang (CMake option ALBF_VERIFIED), they run LLVM code generated
// by the Isabelle proofs in proof/, which also bound its running time. That
// code checks its input itself: graphs with 2^50 or more edges raise
// std::length_error, as does a dense answer with 2^63 or more vertices. The
// statistics then record only the sizes. Without ALBF_VERIFIED they run
// albf::reference.
[[nodiscard]] AlmostLinearResult
almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source);

// Returns only source-reachable labels, sorted by vertex ID. Storage is
// independent of the declared vertex count.
[[nodiscard]] SparseAlmostLinearResult
almost_linear_bellman_ford_sparse(const DirectedGraph &graph, Vertex source);

// The hand-written C++ implementation of the same algorithm, with full
// statistics. It is the reference in tests and benchmarks; with ALBF_VERIFIED
// it is in the separate albf_reference library target.
namespace reference {
[[nodiscard]] AlmostLinearResult
almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source);
[[nodiscard]] SparseAlmostLinearResult
almost_linear_bellman_ford_sparse(const DirectedGraph &graph, Vertex source);
} // namespace reference

} // namespace albf
