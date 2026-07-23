#include "albf/sssp.hpp"

#include <stdexcept>
#include <vector>

namespace albf {

SsspResult bellman_ford(const DirectedGraph& graph, Vertex source) {
    const std::size_t vertex_count = graph.vertex_count();
    if (source >= vertex_count) {
        throw std::out_of_range("source vertex is outside the graph");
    }

    SsspResult result;
    result.distance.assign(
        vertex_count, {DistanceKind::unreachable, 0});
    result.distance[source] = {DistanceKind::finite, 0};

    // After pass k, all shortest paths using at most k edges are represented.
    // In-place updates can only make convergence earlier.
    for (std::size_t pass = 1; pass < vertex_count; ++pass) {
        bool changed = false;
        for (const Edge& edge : graph.edges()) {
            const DistanceLabel& from = result.distance[edge.from];
            if (from.kind != DistanceKind::finite) {
                continue;
            }

            const Weight candidate =
                checked_weight_add(from.value, edge.weight);
            DistanceLabel& to = result.distance[edge.to];
            if (to.kind == DistanceKind::unreachable ||
                candidate < to.value) {
                to = {DistanceKind::finite, candidate};
                changed = true;
            }
        }
        if (!changed) {
            break;
        }
    }

    // Any further relaxation is downstream of a reachable negative cycle.
    // Propagating those witnesses marks exactly the cycle/downstream closure.
    std::vector<bool> affected(vertex_count, false);
    std::vector<Vertex> work;
    for (const Edge& edge : graph.edges()) {
        const DistanceLabel& from = result.distance[edge.from];
        if (from.kind != DistanceKind::finite) {
            continue;
        }

        const Weight candidate =
            checked_weight_add(from.value, edge.weight);
        const DistanceLabel& to = result.distance[edge.to];
        if ((to.kind == DistanceKind::unreachable ||
             candidate < to.value) &&
            !affected[edge.to]) {
            affected[edge.to] = true;
            work.push_back(edge.to);
        }
    }

    for (std::size_t cursor = 0; cursor < work.size(); ++cursor) {
        const Vertex vertex = work[cursor];
        for (const EdgeId id : graph.outgoing_edges(vertex)) {
            const Vertex next = graph.edge(id).to;
            if (!affected[next]) {
                affected[next] = true;
                work.push_back(next);
            }
        }
    }

    if (!work.empty()) {
        result.status = SsspStatus::reachable_negative_cycle;
        for (const Vertex vertex : work) {
            result.distance[vertex] =
                {DistanceKind::negative_infinity, 0};
        }
    }
    return result;
}

}  // namespace albf
