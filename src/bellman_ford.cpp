#include "solver_internal.hpp"

#include <limits>
#include <numeric>
#include <random>
#include <stdexcept>
#include <utility>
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

bool relax(std::vector<DistanceLabel>& labels, Vertex from, Vertex to, Weight weight) {
    const DistanceLabel& tail = labels[from];
    if (tail.kind != DistanceKind::finite) return false;
    const Weight candidate = checked_weight_add(tail.value, weight);
    DistanceLabel& head = labels[to];
    if (head.kind == DistanceKind::unreachable || candidate < head.value) {
        head = {DistanceKind::finite, candidate};
        return true;
    }
    return false;
}

template <typename Iterator>
bool sweep(Iterator first, Iterator last, std::vector<DistanceLabel>& labels,
           std::uint64_t* examined = nullptr) {
    bool changed = false;
    for (; first != last; ++first) {
        if (examined) ++*examined;
        if (relax(labels, first->from, first->to, first->weight)) changed = true;
    }
    return changed;
}

void full_passes(const DirectedGraph& graph, std::vector<DistanceLabel>& labels,
                 BellmanFordStats* stats, BellmanFordSchedule schedule, std::uint64_t seed) {
    std::vector<Edge> shuffled;
    if (schedule == BellmanFordSchedule::shuffled) {
        shuffled = graph.edges();
        std::mt19937_64 random(seed);
        // Fisher-Yates with a specified draw mapping for reproducible schedules.
        for (std::size_t n = shuffled.size(); n > 1; --n) {
            const std::uint64_t threshold = (UINT64_C(0) - n) % n;
            auto draw = random();
            while (draw < threshold) draw = random();
            std::swap(shuffled[n - 1], shuffled[draw % n]);
        }
    }
    const auto& edges = schedule == BellmanFordSchedule::shuffled ? shuffled : graph.edges();
    for (std::size_t pass = 1; pass < labels.size(); ++pass) {
        const bool reverse = schedule == BellmanFordSchedule::alternating && pass % 2 == 0;
        const bool changed = reverse ? sweep(edges.rbegin(), edges.rend(), labels)
                                     : sweep(edges.begin(), edges.end(), labels);
        record_pass(stats, edges.size());
        if (!changed) break;
    }
}

void frontier_passes(const DirectedGraph& graph, Vertex source,
                     std::vector<DistanceLabel>& labels, BellmanFordStats* stats) {
    // Dense output already costs O(n). Group outgoing arcs once in O(n + m)
    // and retain insertion order within each row.
    struct Arc { Vertex to; Weight weight; };
    std::vector<std::size_t> offsets(labels.size() + 1);
    for (const auto& e : graph.edges()) ++offsets[e.from + 1];
    std::partial_sum(offsets.begin(), offsets.end(), offsets.begin());
    std::vector<Arc> arcs(graph.edge_count());
    {
        auto cursor = offsets;
        for (const auto& e : graph.edges()) arcs[cursor[e.from]++] = {e.to, e.weight};
    }

    std::vector<Vertex> active{source}, next;
    std::vector<std::size_t> queued(labels.size());
    for (std::size_t pass = 1; pass < labels.size() && !active.empty(); ++pass) {
        std::size_t scanned = 0;
        for (Vertex u : active) {
            scanned += offsets[u + 1] - offsets[u];
            for (auto i = offsets[u]; i < offsets[u + 1]; ++i) {
                const auto& arc = arcs[i];
                if (relax(labels, u, arc.to, arc.weight) && queued[arc.to] != pass) {
                    queued[arc.to] = pass;
                    next.push_back(arc.to);
                }
            }
        }
        record_pass(stats, scanned);
        active.swap(next);
        next.clear();
    }
}

SsspResult bellman_ford_impl(const DirectedGraph& graph, Vertex source,
                             BellmanFordStats *stats, BellmanFordSchedule schedule,
                             std::uint64_t seed) {
    const std::size_t vertex_count = graph.vertex_count();
    if (source >= vertex_count) {
        throw std::out_of_range("source vertex is outside the graph");
    }

    SsspResult result;
    result.distance.assign(
        vertex_count, {DistanceKind::unreachable, 0});
    result.distance[source] = {DistanceKind::finite, 0};

    if (schedule == BellmanFordSchedule::frontier)
        frontier_passes(graph, source, result.distance, stats);
    else
        full_passes(graph, result.distance, stats, schedule, seed);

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

std::optional<std::vector<DistanceLabel>> detail::alternating_distances(
    const DirectedGraph& graph, Vertex source, AlmostLinearStats& stats) {
    if (source >= graph.vertex_count())
        throw std::out_of_range("source vertex is outside the graph");
    // A sparse graph may declare far more vertex IDs than it stores edges.
    if (graph.vertex_count() - 1 > graph.edge_count()) return std::nullopt;

    std::vector<DistanceLabel> labels(graph.vertex_count());
    labels[source] = {DistanceKind::finite, 0};
    const auto& edges = graph.edges();
    stats.peak_vertices = labels.size();
    stats.peak_edges = edges.size();
    try {
        for (unsigned pass = 0; pass < 3; ++pass) {
            ++stats.alternating_passes;
            const bool changed = pass == 1
                ? sweep(edges.rbegin(), edges.rend(), labels, &stats.edge_scans)
                : sweep(edges.begin(), edges.end(), labels, &stats.edge_scans);
            if (!changed) {
                // Every finite label is a walk cost and all edge inequalities hold.
                stats.alternating_scan_solved = true;
                return labels;
            }
        }
    } catch (const std::overflow_error&) {
        // An intermediate walk can overflow even when every shortest distance fits.
        // The full solver decides between finite output, overflow, and a negative cycle.
    }
    return std::nullopt;
}

SsspResult bellman_ford(const DirectedGraph& graph, Vertex source) {
    return bellman_ford_impl(graph, source, nullptr, BellmanFordSchedule::insertion_order, 1);
}

SsspResult bellman_ford(const DirectedGraph& graph, Vertex source,
                        BellmanFordStats& stats) {
    return bellman_ford(graph, source, stats, BellmanFordSchedule::insertion_order);
}

SsspResult bellman_ford(const DirectedGraph& graph, Vertex source, BellmanFordStats& stats,
                        BellmanFordSchedule schedule, std::uint64_t shuffle_seed) {
    stats = {};
    return bellman_ford_impl(graph, source, &stats, schedule, shuffle_seed);
}

}  // namespace albf
