#pragma once

#include "albf/graph.hpp"

#include <limits>
#include <stdexcept>
#include <vector>

namespace albf {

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

} // namespace albf
