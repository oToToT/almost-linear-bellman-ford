#include "albf/sssp.hpp"

#include <algorithm>
#include <cmath>
#include <limits>
#include <queue>
#include <stdexcept>

namespace albf {
namespace {

void validate_tolerance(const RelaxationTolerance& tolerance) {
    if (!std::isfinite(tolerance.absolute) || tolerance.absolute < 0.0 ||
        !std::isfinite(tolerance.relative) || tolerance.relative < 0.0) {
        throw std::invalid_argument(
            "relaxation tolerances must be finite and nonnegative");
    }
}

bool improves(double candidate, double current,
              const RelaxationTolerance& tolerance) {
    if (!(candidate < current)) {
        return false;
    }

    // An ordinary candidate always improves an unreachable (+infinity) vertex.
    // Handling infinity here also avoids inf-inf below.
    if (std::isinf(current)) {
        return true;
    }
    if (std::isinf(candidate)) {
        return candidate < 0.0;
    }

    if (tolerance.absolute == 0.0 && tolerance.relative == 0.0) {
        return true;
    }

    const double scale = std::max(std::abs(current), std::abs(candidate));
    const double threshold =
        tolerance.absolute + tolerance.relative * scale;
    const double improvement = current - candidate;
    return improvement > threshold;
}

}  // namespace

SsspResult bellman_ford(const DirectedGraph& graph, Vertex source,
                        RelaxationTolerance tolerance) {
    if (source >= graph.vertex_count()) {
        throw std::out_of_range("source vertex is outside the graph");
    }
    validate_tolerance(tolerance);

    const std::size_t vertex_count = graph.vertex_count();
    const double infinity = std::numeric_limits<double>::infinity();

    SsspResult result;
    result.distance.assign(vertex_count, infinity);
    result.predecessor.resize(vertex_count);
    result.affected_by_negative_cycle.assign(vertex_count, false);
    result.distance[source] = 0.0;

    // Each completed pass makes every shortest simple path of one additional
    // edge available. In-place relaxations can only converge sooner.
    for (std::size_t pass = 1; pass < vertex_count; ++pass) {
        bool changed = false;
        for (const Edge& edge : graph.edges()) {
            if (result.distance[edge.from] == infinity) {
                continue;
            }

            const double candidate = result.distance[edge.from] + edge.weight;
            if (improves(candidate, result.distance[edge.to], tolerance)) {
                result.distance[edge.to] = candidate;
                result.predecessor[edge.to] = edge.from;
                changed = true;
            }
        }
        if (!changed) {
            break;
        }
    }

    // After |V|-1 passes, an additional possible relaxation witnesses a
    // source-reachable negative cycle. Every vertex downstream of such a witness
    // also has an unbounded shortest-path value, so propagate through outgoing
    // edges. We deliberately do not mutate distances during the witness scan.
    std::queue<Vertex> work;
    for (const Edge& edge : graph.edges()) {
        if (result.distance[edge.from] == infinity) {
            continue;
        }

        const double candidate = result.distance[edge.from] + edge.weight;
        if (improves(candidate, result.distance[edge.to], tolerance) &&
            !result.affected_by_negative_cycle[edge.to]) {
            result.affected_by_negative_cycle[edge.to] = true;
            work.push(edge.to);
        }
    }

    while (!work.empty()) {
        const Vertex vertex = work.front();
        work.pop();
        for (const EdgeId id : graph.outgoing_edges(vertex)) {
            const Vertex next = graph.edge(id).to;
            if (!result.affected_by_negative_cycle[next]) {
                result.affected_by_negative_cycle[next] = true;
                work.push(next);
            }
        }
    }

    bool found_negative_cycle = false;
    for (Vertex vertex = 0; vertex < vertex_count; ++vertex) {
        if (result.affected_by_negative_cycle[vertex]) {
            found_negative_cycle = true;
            result.distance[vertex] = -infinity;
            result.predecessor[vertex].reset();
        }
    }
    if (found_negative_cycle) {
        result.status = SsspStatus::reachable_negative_cycle;
    }

    // The source has no predecessor unless it was affected by a negative cycle,
    // in which case all predecessors are undefined anyway.
    result.predecessor[source].reset();
    return result;
}

}  // namespace albf
