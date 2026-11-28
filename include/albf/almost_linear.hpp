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
  // Dense input-order probe. Includes a partial pass if a walk sum overflowed.
  unsigned alternating_passes = 0;
  bool alternating_scan_solved = false;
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
[[nodiscard]] AlmostLinearResult
almost_linear_bellman_ford(const DirectedGraph &graph, Vertex source);

// Returns only source-reachable labels, sorted by vertex ID. Storage is
// independent of the declared vertex count.
[[nodiscard]] SparseAlmostLinearResult
almost_linear_bellman_ford_sparse(const DirectedGraph &graph, Vertex source);

} // namespace albf
