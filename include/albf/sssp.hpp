#pragma once

#include "albf/graph.hpp"

#include <optional>
#include <vector>

namespace albf {

enum class SsspStatus {
    success,
    reachable_negative_cycle,
};

// The default {0, 0} policy uses exact IEEE comparisons: a relaxation happens
// precisely when candidate < current. This is the conventional Bellman-Ford
// policy and does not hide a real, representable negative cycle.
//
// Nonzero tolerances are opt-in for noisy floating-point data. A relaxation is
// accepted only when
//
//   current - candidate > absolute + relative * max(|current|, |candidate|).
//
// The same policy is used for negative-cycle detection. Consequently, a cycle
// whose per-pass improvement falls within the requested tolerance is deliberately
// treated as numerically zero and may not be reported.
struct RelaxationTolerance {
    double absolute = 0.0;
    double relative = 0.0;
};

struct SsspResult {
    SsspStatus status = SsspStatus::success;

    // +infinity means unreachable. -infinity means the vertex is on, or is
    // reachable from, a negative cycle that is itself reachable from the source.
    std::vector<double> distance;

    // A predecessor is present only for vertices with a well-defined finite
    // shortest path, excluding the source. It is cleared for all vertices marked
    // affected_by_negative_cycle.
    std::vector<std::optional<Vertex>> predecessor;
    std::vector<bool> affected_by_negative_cycle;

    [[nodiscard]] bool has_reachable_negative_cycle() const noexcept {
        return status == SsspStatus::reachable_negative_cycle;
    }
};

// Throws std::out_of_range for an invalid source and std::invalid_argument for
// negative or non-finite tolerance components.
[[nodiscard]] SsspResult bellman_ford(
    const DirectedGraph& graph,
    Vertex source,
    RelaxationTolerance tolerance = {});

}  // namespace albf
