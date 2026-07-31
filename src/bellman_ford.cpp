#include "albf/sssp.hpp"

#include <limits>
#include <stdexcept>
#include <vector>

namespace albf {
namespace {

void add_counter(std::uint64_t &counter, std::size_t amount,
                 const char *message) {
    const std::uint64_t room =
        std::numeric_limits<std::uint64_t>::max() - counter;
    if (static_cast<std::uintmax_t>(amount) >
        static_cast<std::uintmax_t>(room)) {
        throw std::overflow_error(message);
    }
    counter += static_cast<std::uint64_t>(amount);
}

void record_pass(BellmanFordStats *stats, std::size_t edge_count) {
    if (stats == nullptr) {
        return;
    }
    add_counter(stats->relaxation_passes, 1,
                "Bellman-Ford pass counter overflow");
    add_counter(stats->edge_scans, edge_count,
                "Bellman-Ford edge-scan counter overflow");
}

void record_scans(BellmanFordStats *stats, std::size_t edge_count) {
    if (stats != nullptr) {
        add_counter(stats->edge_scans, edge_count,
                    "Bellman-Ford edge-scan counter overflow");
    }
}

SsspResult bellman_ford_impl(const DirectedGraph& graph, Vertex source,
                             BellmanFordStats *stats) {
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
        record_pass(stats, graph.edge_count());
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
    record_scans(stats, graph.edge_count());

    for (std::size_t cursor = 0; cursor < work.size(); ++cursor) {
        const Vertex vertex = work[cursor];
        const EdgeIdRange outgoing = graph.outgoing_edges(vertex);
        for (const EdgeId id : outgoing) {
            const Vertex next = graph.edge(id).to;
            if (!affected[next]) {
                affected[next] = true;
                work.push_back(next);
            }
        }
        record_scans(stats, outgoing.size());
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

}  // namespace

SsspResult bellman_ford(const DirectedGraph& graph, Vertex source) {
    return bellman_ford_impl(graph, source, nullptr);
}

SsspResult bellman_ford(const DirectedGraph& graph, Vertex source,
                        BellmanFordStats& stats) {
    stats = {};
    return bellman_ford_impl(graph, source, &stats);
}

}  // namespace albf
