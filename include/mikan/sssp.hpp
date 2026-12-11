#pragma once

#include "mikan/graph.hpp"

#include <cstdint>
#include <limits>
#include <stdexcept>
#include <vector>

namespace mikan {

enum class DistanceKind {
  finite,
  unreachable,
  negative_infinity,
};

struct DistanceLabel {
  DistanceKind kind = DistanceKind::unreachable;
  Weight value = 0;
};

enum class SsspStatus {
  success,
  reachable_negative_cycle,
};

struct SsspResult {
  SsspStatus status = SsspStatus::success;
  // Defined for every vertex on success. A solver that reports a reachable
  // negative cycle may leave this empty; Bellman-Ford additionally returns
  // the exact downstream negative-infinity closure.
  std::vector<DistanceLabel> distance;
};

struct VertexDistance {
  Vertex vertex = 0;
  Weight distance = 0;
};

// Source-reachable finite labels in increasing vertex order. On success every
// omitted vertex is unreachable. A negative-cycle result has no labels.
struct SparseSsspResult {
  SsspStatus status = SsspStatus::success;
  std::vector<VertexDistance> distance;
};

enum class BellmanFordSchedule { insertion_order, shuffled, alternating, frontier };

struct BellmanFordStats {
  // Number of relaxation sweeps (active-vertex rounds for frontier). A terminating
  // sweep that makes no change is included.
  std::uint64_t relaxation_passes = 0;
  // Every edge inspected by a relaxation sweep, the negative-cycle witness
  // scan, or the downstream-closure traversal.
  std::uint64_t edge_scans = 0;
};

[[nodiscard]] inline Weight checked_weight_add(Weight left, Weight right) {
  constexpr Weight minimum = std::numeric_limits<Weight>::min();
  constexpr Weight maximum = std::numeric_limits<Weight>::max();
  if ((right > 0 && left > maximum - right) ||
      (right < 0 && left < minimum - right)) {
    throw std::overflow_error("weight addition overflow");
  }
  return left + right;
}

[[nodiscard]] inline Weight checked_weight_sub(Weight left, Weight right) {
  constexpr Weight minimum = std::numeric_limits<Weight>::min();
  constexpr Weight maximum = std::numeric_limits<Weight>::max();
  if ((right > 0 && left < minimum + right) ||
      (right < 0 && left > maximum + right)) {
    throw std::overflow_error("weight subtraction overflow");
  }
  return left - right;
}

[[nodiscard]] inline Weight checked_weight_mul(Weight left, Weight right) {
  constexpr Weight minimum = std::numeric_limits<Weight>::min();
  constexpr Weight maximum = std::numeric_limits<Weight>::max();
  if (left == 0 || right == 0) {
    return 0;
  }
  if ((left == -1 && right == minimum) ||
      (right == -1 && left == minimum) ||
      (left > 0 && right > 0 && left > maximum / right) ||
      (left > 0 && right < 0 && right < minimum / left) ||
      (left < 0 && right > 0 && left < minimum / right) ||
      (left < 0 && right < 0 && left < maximum / right)) {
    throw std::overflow_error("weight multiplication overflow");
  }
  return left * right;
}

// Throws std::out_of_range if source is not a graph vertex and
// std::overflow_error if a path-weight calculation exceeds Weight's range.
[[nodiscard]] SsspResult bellman_ford(const DirectedGraph &graph,
                                      Vertex source);
// Resets stats on entry and returns the same result as the two-argument API.
[[nodiscard]] SsspResult bellman_ford(const DirectedGraph &graph, Vertex source,
                                      BellmanFordStats &stats);

// Shuffled scans one seeded permutation on every pass. Alternating reverses
// the scan direction on each pass. Frontier visits tails changed in the previous
// round. Each uses the same checked relaxation and negative-cycle semantics.
[[nodiscard]] SsspResult bellman_ford(const DirectedGraph &graph, Vertex source,
                                      BellmanFordStats &stats, BellmanFordSchedule schedule,
                                      std::uint64_t shuffle_seed = 1);

} // namespace mikan
