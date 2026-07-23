#include "albf/shortcutting.hpp"

#include "albf/hybrid.hpp"

#include <algorithm>
#include <cmath>
#include <functional>
#include <limits>
#include <map>
#include <optional>
#include <queue>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace albf {
namespace {

// Hop-bounded distances distinguish a negative edge from a nonnegative one.
// Consequently it is only safe to deduplicate parallel edges within the same
// sign class, even though ordinary unrestricted distances would only need the
// single minimum weight for each endpoint pair.
using EdgeKey = std::tuple<Vertex, Vertex, bool>;
using EdgeMap = std::map<EdgeKey, double>;

constexpr double infinity = std::numeric_limits<double>::infinity();

struct ShortcutRound {
    DirectedGraph graph;
    std::size_t shortcut_vertices = 0;
    std::size_t shortcuts_added = 0;
};

void retain_minimum_edge(EdgeMap& edges, Vertex from, Vertex to,
                         double weight) {
    const EdgeKey key{from, to, weight < 0.0};
    const auto found = edges.find(key);
    if (found == edges.end()) {
        edges.emplace(key, weight);
    } else if (weight < found->second) {
        found->second = weight;
    }
}

[[nodiscard]] EdgeMap deduplicated_edges(const DirectedGraph& graph) {
    EdgeMap result;
    for (const Edge& edge : graph.edges()) {
        retain_minimum_edge(result, edge.from, edge.to, edge.weight);
    }
    return result;
}

[[nodiscard]] DirectedGraph materialize_graph(std::size_t vertex_count,
                                              const EdgeMap& edges) {
    DirectedGraph result(vertex_count);
    result.reserve_edges(edges.size());
    for (const auto& [key, weight] : edges) {
        result.add_edge(std::get<0>(key), std::get<1>(key), weight);
    }
    return result;
}

[[nodiscard]] double checked_shortcut_weight(long double value) {
    const long double limit =
        static_cast<long double>(std::numeric_limits<double>::max());
    if (!std::isfinite(value) || value > limit || value < -limit) {
        throw std::overflow_error(
            "a shortcut path weight is outside the finite double range");
    }
    return static_cast<double>(value);
}

// Dijkstra restricted to the nonnegative edges.  reverse=true computes
// distances to start by traversing the incoming adjacency lists.
[[nodiscard]] std::vector<double> nonnegative_dijkstra(
    const DirectedGraph& graph, Vertex start, bool reverse) {
    using QueueEntry = std::pair<double, Vertex>;
    std::priority_queue<QueueEntry, std::vector<QueueEntry>,
                        std::greater<QueueEntry>>
        queue;

    std::vector<double> distance(graph.vertex_count(), infinity);
    distance[start] = 0.0;
    queue.emplace(0.0, start);

    while (!queue.empty()) {
        const auto [current_distance, vertex] = queue.top();
        queue.pop();
        if (current_distance != distance[vertex]) {
            continue;
        }

        const std::vector<EdgeId>& adjacency =
            reverse ? graph.incoming_edges(vertex)
                    : graph.outgoing_edges(vertex);
        for (const EdgeId id : adjacency) {
            const Edge& edge = graph.edge(id);
            if (edge.weight < 0.0) {
                continue;
            }
            const Vertex next = reverse ? edge.from : edge.to;
            const double candidate = current_distance + edge.weight;
            if (candidate < distance[next]) {
                distance[next] = candidate;
                queue.emplace(candidate, next);
            }
        }
    }
    return distance;
}

[[nodiscard]] std::vector<Vertex> finite_distance_order(
    const std::vector<double>& distance) {
    std::vector<Vertex> order;
    order.reserve(distance.size());
    for (Vertex vertex = 0; vertex < distance.size(); ++vertex) {
        if (std::isfinite(distance[vertex])) {
            order.push_back(vertex);
        }
    }
    std::sort(order.begin(), order.end(), [&](Vertex left, Vertex right) {
        if (distance[left] != distance[right]) {
            return distance[left] < distance[right];
        }
        return left < right;
    });
    return order;
}

[[nodiscard]] long double balanced_vertex_weight(
    const DirectedGraph& graph, Vertex vertex) {
    // Lemma 4.8 uses lambda'(v) = lambda(v) +
    // deg(v) Lambda/(2m).  We take lambda(v)=1 and Lambda=n.
    const long double degree = static_cast<long double>(
        graph.outgoing_edges(vertex).size() +
        graph.incoming_edges(vertex).size());
    const long double vertices =
        static_cast<long double>(graph.vertex_count());
    const long double edges = static_cast<long double>(graph.edge_count());
    return 1.0L + degree * vertices / (2.0L * edges);
}

// Simulates the paper's paired-search scheduling rule using the exact distance
// labels computed above.  Processing an order sorted by (distance, vertex ID)
// is a deterministic Dijkstra finalization order.  The final search sets are
// nevertheless formed from exact strict distance inequalities below, so ties
// at Delta do not depend on this deterministic tie-breaking choice.
[[nodiscard]] double choose_balanced_delta(
    const DirectedGraph& graph, const std::vector<double>& forward,
    const std::vector<double>& backward, double negative_edge_weight) {
    const std::vector<Vertex> out_order = finite_distance_order(forward);
    const std::vector<Vertex> in_order = finite_distance_order(backward);

    std::size_t out_index = 0;
    std::size_t in_index = 0;
    long double out_processed_weight = 0.0L;
    long double in_processed_weight = 0.0L;
    const long double negative_magnitude =
        -static_cast<long double>(negative_edge_weight);

    for (;;) {
        const double next_out = out_index == out_order.size()
                                    ? infinity
                                    : forward[out_order[out_index]];
        const double next_in = in_index == in_order.size()
                                   ? infinity
                                   : backward[in_order[in_index]];

        if (static_cast<long double>(next_in) +
                static_cast<long double>(next_out) >=
            negative_magnitude) {
            return next_in;
        }

        // Both next vertices are finite here: an infinite next distance would
        // already have triggered the stopping condition above.
        const Vertex out_vertex = out_order[out_index];
        const Vertex in_vertex = in_order[in_index];
        const long double prospective_out =
            out_processed_weight +
            balanced_vertex_weight(graph, out_vertex);
        const long double prospective_in =
            in_processed_weight + balanced_vertex_weight(graph, in_vertex);

        if (prospective_out <= prospective_in) {
            out_processed_weight = prospective_out;
            ++out_index;
        } else {
            in_processed_weight = prospective_in;
            ++in_index;
        }
    }
}

[[nodiscard]] double clamp_delta(double delta,
                                 double negative_edge_weight) {
    const double upper = -negative_edge_weight;
    if (!(delta > 0.0)) {
        return 0.0;
    }
    if (!(delta < upper)) {
        return upper;
    }
    return delta;
}

[[nodiscard]] ShortcutRound add_shortcut_round(
    const NegativeEdgeNormalization& normalized) {
    const DirectedGraph& graph = normalized.graph;
    const std::size_t old_vertex_count = graph.vertex_count();
    const std::size_t negative_count = normalized.negative_edges.size();

    EdgeMap old_edges = deduplicated_edges(graph);
    EdgeMap candidate_edges;

    std::vector<std::optional<EdgeId>> negative_edge_to_head(
        old_vertex_count);
    for (const EdgeId id : normalized.negative_edges) {
        const Edge& edge = graph.edge(id);
        if (edge.weight >= 0.0 ||
            !normalized.negative_edge_from_tail[edge.from].has_value() ||
            *normalized.negative_edge_from_tail[edge.from] != id ||
            negative_edge_to_head[edge.to].has_value()) {
            throw std::logic_error(
                "negative-edge normalization did not establish unique "
                "negative incidence");
        }
        negative_edge_to_head[edge.to] = id;
    }

    auto add_candidate = [&](Vertex from, Vertex to, long double weight) {
        retain_minimum_edge(candidate_edges, from, to,
                            checked_shortcut_weight(weight));
    };

    for (std::size_t negative_index = 0;
         negative_index < negative_count; ++negative_index) {
        const Edge& negative =
            graph.edge(normalized.negative_edges[negative_index]);
        const Vertex r = negative.from;
        const Vertex r_prime = negative.to;
        const Vertex steiner = old_vertex_count + negative_index;  // (S1)

        const std::vector<double> forward =
            nonnegative_dijkstra(graph, r_prime, false);
        const std::vector<double> backward =
            nonnegative_dijkstra(graph, r, true);
        const double raw_delta = choose_balanced_delta(
            graph, forward, backward, negative.weight);
        const double delta = clamp_delta(raw_delta, negative.weight);

        std::vector<bool> in_search(old_vertex_count, false);
        std::vector<bool> out_search(old_vertex_count, false);
        for (Vertex vertex = 0; vertex < old_vertex_count; ++vertex) {
            if (backward[vertex] < delta) {
                in_search[vertex] = true;
            }
            if (std::isfinite(forward[vertex]) &&
                static_cast<long double>(negative.weight) +
                        static_cast<long double>(forward[vertex]) <
                    -static_cast<long double>(delta)) {
                out_search[vertex] = true;
            }
        }

        // (S2): cross the unique negative edge, remain inside the forward
        // search, then take one boundary edge.
        for (Vertex vertex = 0; vertex < old_vertex_count; ++vertex) {
            if (!out_search[vertex] && vertex != r_prime) {
                continue;
            }
            const long double d_one =
                static_cast<long double>(negative.weight) +
                static_cast<long double>(forward[vertex]);
            for (const EdgeId id : graph.outgoing_edges(vertex)) {
                const Edge& boundary = graph.edge(id);
                const long double weight =
                    d_one + static_cast<long double>(delta) +
                    static_cast<long double>(boundary.weight);
                if (weight >= 0.0L) {
                    add_candidate(steiner, boundary.to, weight);
                }
            }
        }

        // (S3): take one boundary edge, then remain inside the backward
        // nonnegative search up to r.
        for (Vertex vertex = 0; vertex < old_vertex_count; ++vertex) {
            if (!in_search[vertex] && vertex != r) {
                continue;
            }
            for (const EdgeId id : graph.incoming_edges(vertex)) {
                const Edge& boundary = graph.edge(id);
                const long double weight =
                    static_cast<long double>(boundary.weight) +
                    static_cast<long double>(backward[vertex]) -
                    static_cast<long double>(delta);
                if (weight >= 0.0L) {
                    add_candidate(boundary.from, steiner, weight);
                }
            }
        }

        // (S4): combine this negative edge with the unique negative out-edge
        // at a forward-search vertex.
        for (Vertex vertex = 0; vertex < old_vertex_count; ++vertex) {
            if (!out_search[vertex] ||
                !normalized.negative_edge_from_tail[vertex].has_value()) {
                continue;
            }
            const Edge& second_negative = graph.edge(
                *normalized.negative_edge_from_tail[vertex]);
            const long double weight =
                static_cast<long double>(negative.weight) +
                static_cast<long double>(forward[vertex]) +
                static_cast<long double>(second_negative.weight);
            add_candidate(r, second_negative.to, weight);
        }

        // (S5): combine the unique negative in-edge at a backward-search
        // vertex with this negative edge.
        for (Vertex vertex = 0; vertex < old_vertex_count; ++vertex) {
            if (!in_search[vertex] ||
                !negative_edge_to_head[vertex].has_value()) {
                continue;
            }
            const Edge& first_negative =
                graph.edge(*negative_edge_to_head[vertex]);
            const long double weight =
                static_cast<long double>(first_negative.weight) +
                static_cast<long double>(backward[vertex]) +
                static_cast<long double>(negative.weight);
            add_candidate(first_negative.from, r_prime, weight);
        }

        // (S6): anchoring edges.  The paper treats these as auxiliary edges
        // for MaintainInvariant.  Keeping them in this prototype's graph is
        // distance-safe (Claim 4.10) and lets every subsequent exact search
        // observe the intended clamped Delta boundary.
        add_candidate(steiner, r, static_cast<long double>(delta));
        add_candidate(r_prime, steiner,
                      -static_cast<long double>(negative.weight) -
                          static_cast<long double>(delta));
        if (delta == 0.0) {
            add_candidate(r, steiner, 0.0L);
        }
        if (delta == -negative.weight) {
            add_candidate(steiner, r_prime, 0.0L);
        }
    }

    std::size_t retained_shortcuts = 0;
    for (const auto& [key, weight] : candidate_edges) {
        const auto old = old_edges.find(key);
        if (old == old_edges.end() || weight < old->second) {
            ++retained_shortcuts;
        }
        retain_minimum_edge(old_edges, std::get<0>(key), std::get<1>(key),
                            weight);
    }

    return ShortcutRound{
        materialize_graph(old_vertex_count + negative_count, old_edges),
        negative_count,
        retained_shortcuts,
    };
}

void update_peaks(ShortcuttingStats& stats, const DirectedGraph& graph) {
    stats.peak_vertices =
        std::max(stats.peak_vertices, graph.vertex_count());
    stats.peak_edges = std::max(stats.peak_edges, graph.edge_count());
}

void set_final_graph_stats(ShortcuttingStats& stats,
                           const DirectedGraph& graph,
                           std::size_t hop_bound) {
    stats.final_vertices = graph.vertex_count();
    stats.final_edges = graph.edge_count();
    stats.final_hop_bound = hop_bound;
}

[[nodiscard]] SsspResult project_result(SsspResult result,
                                        std::size_t original_vertex_count,
                                        bool expanded_graph) {
    result.distance.resize(original_vertex_count);
    result.affected_by_negative_cycle.resize(original_vertex_count);
    if (expanded_graph) {
        result.predecessor.assign(original_vertex_count, std::nullopt);
    } else {
        result.predecessor.resize(original_vertex_count);
    }
    return result;
}

[[nodiscard]] SsspResult hop_result_to_sssp(
    HopBoundedResult result, std::size_t original_vertex_count,
    bool expanded_graph) {
    SsspResult sssp;
    sssp.distance = std::move(result.distance);
    sssp.predecessor = std::move(result.predecessor);
    sssp.affected_by_negative_cycle.assign(sssp.distance.size(), false);
    return project_result(std::move(sssp), original_vertex_count,
                          expanded_graph);
}

[[nodiscard]] bool exceeds_budget(const ShortcuttingOptions& options,
                                  const DirectedGraph& graph) {
    return options.edge_budget != 0 &&
           graph.edge_count() > options.edge_budget;
}

}  // namespace

const char* shortcutting_implementation_note() noexcept {
    return "correctness-first Hair--Li--Li--Zhang shortcutting prototype; "
           "recursive betweenness reduction and MaintainInvariant are "
           "omitted, so this implementation is not certified m^{1+o(1)}";
}

ShortcuttingResult shortcutting_sssp(const DirectedGraph& graph,
                                     Vertex source,
                                     ShortcuttingOptions options) {
    if (source >= graph.vertex_count()) {
        throw std::out_of_range("source vertex is outside the graph");
    }

    ShortcuttingResult output;
    ShortcuttingStats& stats = output.stats;
    stats.initial_vertices = graph.vertex_count();
    stats.initial_edges = graph.edge_count();
    stats.peak_vertices = graph.vertex_count();
    stats.peak_edges = graph.edge_count();

    NegativeEdgeNormalization normalized = normalize_negative_edges(graph);
    std::size_t hop_bound = normalized.negative_edges.size();
    stats.initial_hop_bound = hop_bound;
    update_peaks(stats, normalized.graph);

    // The hop-reduction statement assumes finite shortest paths.  Detect a
    // source-reachable negative cycle first using the hybrid solver's exact
    // k-versus-(k+1) test.  This is still a hybrid negative-hop computation,
    // not a hidden O(VE) Bellman--Ford preflight.
    SsspResult cycle_check = hybrid_bellman_ford(normalized.graph, source);
    if (cycle_check.has_reachable_negative_cycle()) {
        set_final_graph_stats(stats, normalized.graph, hop_bound);
        output.sssp = project_result(
            std::move(cycle_check), graph.vertex_count(),
            normalized.graph.vertex_count() != graph.vertex_count());
        return output;
    }

    if (exceeds_budget(options, normalized.graph)) {
        stats.budget_fallback = true;
        stats.fallback_hop_bound = hop_bound;
        set_final_graph_stats(stats, normalized.graph, hop_bound);
        output.sssp = hop_result_to_sssp(
            hop_bounded_shortest_paths(normalized.graph, source, hop_bound),
            graph.vertex_count(),
            normalized.graph.vertex_count() != graph.vertex_count());
        return output;
    }

    while (hop_bound > 2) {
        const std::size_t next_hop_bound = hop_bound - hop_bound / 3;

        ShortcutRound shortcut = add_shortcut_round(normalized);
        update_peaks(stats, shortcut.graph);
        if (exceeds_budget(options, shortcut.graph)) {
            stats.budget_fallback = true;
            stats.fallback_hop_bound = hop_bound;
            set_final_graph_stats(stats, normalized.graph, hop_bound);
            output.sssp = hop_result_to_sssp(
                hop_bounded_shortest_paths(normalized.graph, source,
                                           hop_bound),
                graph.vertex_count(), true);
            return output;
        }

        NegativeEdgeNormalization next_normalized =
            normalize_negative_edges(shortcut.graph);
        update_peaks(stats, next_normalized.graph);
        if (exceeds_budget(options, next_normalized.graph)) {
            stats.budget_fallback = true;
            stats.fallback_hop_bound = hop_bound;
            set_final_graph_stats(stats, normalized.graph, hop_bound);
            output.sssp = hop_result_to_sssp(
                hop_bounded_shortest_paths(normalized.graph, source,
                                           hop_bound),
                graph.vertex_count(), true);
            return output;
        }

        ShortcuttingRoundStats round_stats;
        round_stats.hop_bound_before = hop_bound;
        round_stats.hop_bound_after = next_hop_bound;
        round_stats.vertices_before = normalized.graph.vertex_count();
        round_stats.edges_before = normalized.graph.edge_count();
        round_stats.shortcut_vertices = shortcut.shortcut_vertices;
        round_stats.shortcuts_added = shortcut.shortcuts_added;
        round_stats.vertices_after = next_normalized.graph.vertex_count();
        round_stats.edges_after = next_normalized.graph.edge_count();
        stats.round_history.push_back(round_stats);
        ++stats.rounds;
        stats.shortcuts_added += shortcut.shortcuts_added;

        normalized = std::move(next_normalized);
        hop_bound = next_hop_bound;
    }

    set_final_graph_stats(stats, normalized.graph, hop_bound);

    // The shortcut theorem has reduced the necessary negative-hop bound to at
    // most two.  Run the requested exact 2-hop hybrid phase even when the
    // proven bound is zero or one.
    output.sssp = hop_result_to_sssp(
        hop_bounded_shortest_paths(normalized.graph, source, 2),
        graph.vertex_count(),
        normalized.graph.vertex_count() != graph.vertex_count());
    return output;
}

}  // namespace albf
