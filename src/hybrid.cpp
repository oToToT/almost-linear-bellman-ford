#include "albf/hybrid.hpp"

#include <algorithm>
#include <cmath>
#include <functional>
#include <limits>
#include <queue>
#include <stdexcept>
#include <utility>

namespace albf {
namespace {

constexpr double infinity = std::numeric_limits<double>::infinity();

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
    const double threshold = tolerance.absolute + tolerance.relative * scale;
    return current - candidate > threshold;
}

bool should_replace(double candidate_distance, std::size_t candidate_hops,
                    double current_distance, std::size_t current_hops,
                    const RelaxationTolerance& tolerance) {
    return improves(candidate_distance, current_distance, tolerance) ||
           (candidate_distance == current_distance &&
            candidate_hops < current_hops);
}

struct QueueLabel {
    double distance;
    std::size_t negative_hops;
    Vertex vertex;
};

struct QueueLabelGreater {
    bool operator()(const QueueLabel& lhs, const QueueLabel& rhs) const {
        if (lhs.distance != rhs.distance) {
            return lhs.distance > rhs.distance;
        }
        if (lhs.negative_hops != rhs.negative_hops) {
            return lhs.negative_hops > rhs.negative_hops;
        }
        return lhs.vertex > rhs.vertex;
    }
};

using LabelQueue =
    std::priority_queue<QueueLabel, std::vector<QueueLabel>, QueueLabelGreater>;

void close_over_nonnegative_edges(const DirectedGraph& graph,
                                  HopBoundedResult& result,
                                  LabelQueue& queue,
                                  const RelaxationTolerance& tolerance) {
    while (!queue.empty()) {
        const QueueLabel label = queue.top();
        queue.pop();

        if (label.distance != result.distance[label.vertex] ||
            label.negative_hops != result.negative_hops[label.vertex]) {
            continue;
        }

        for (const EdgeId edge_id : graph.outgoing_edges(label.vertex)) {
            const Edge& edge = graph.edge(edge_id);
            if (edge.weight < 0.0) {
                continue;
            }

            const double candidate = label.distance + edge.weight;
            if (!should_replace(candidate, label.negative_hops,
                                result.distance[edge.to],
                                result.negative_hops[edge.to], tolerance)) {
                continue;
            }

            result.distance[edge.to] = candidate;
            result.negative_hops[edge.to] = label.negative_hops;
            result.predecessor[edge.to] = edge.from;
            queue.push(QueueLabel{candidate, label.negative_hops, edge.to});
        }
    }
}

HopBoundedResult initialize_labels(const DirectedGraph& graph,
                                   const std::vector<DistanceSeed>& seeds,
                                   const RelaxationTolerance& tolerance,
                                   bool allow_empty_seeds) {
    validate_tolerance(tolerance);
    if (seeds.empty() && !allow_empty_seeds) {
        throw std::invalid_argument("at least one distance seed is required");
    }

    HopBoundedResult result;
    result.distance.assign(graph.vertex_count(), infinity);
    result.predecessor.resize(graph.vertex_count());
    result.negative_hops.assign(graph.vertex_count(), no_negative_hop_count);

    LabelQueue queue;
    for (const DistanceSeed& seed : seeds) {
        if (seed.vertex >= graph.vertex_count()) {
            throw std::out_of_range("distance seed vertex is outside the graph");
        }
        if (!std::isfinite(seed.distance)) {
            throw std::invalid_argument("distance seed label must be finite");
        }

        if (should_replace(seed.distance, 0, result.distance[seed.vertex],
                           result.negative_hops[seed.vertex], tolerance)) {
            result.distance[seed.vertex] = seed.distance;
            result.negative_hops[seed.vertex] = 0;
            result.predecessor[seed.vertex].reset();
            queue.push(QueueLabel{seed.distance, 0, seed.vertex});
        }
    }

    close_over_nonnegative_edges(graph, result, queue, tolerance);
    return result;
}

void add_one_negative_hop(const DirectedGraph& graph,
                          HopBoundedResult& result,
                          const RelaxationTolerance& tolerance) {
    // Negative edges must be relaxed from a snapshot. Reading labels written
    // earlier in this scan would incorrectly allow several negative edges in a
    // single hop layer and make the answer depend on edge insertion order.
    const std::vector<double> previous_distance = result.distance;
    const std::vector<std::size_t> previous_hops = result.negative_hops;

    LabelQueue queue;
    for (const Edge& edge : graph.edges()) {
        if (edge.weight >= 0.0 ||
            previous_distance[edge.from] == infinity) {
            continue;
        }

        const std::size_t old_hops = previous_hops[edge.from];
        if (old_hops == no_negative_hop_count ||
            old_hops == no_negative_hop_count - 1) {
            continue;
        }
        const std::size_t candidate_hops = old_hops + 1;
        const double candidate = previous_distance[edge.from] + edge.weight;
        if (!should_replace(candidate, candidate_hops,
                            result.distance[edge.to],
                            result.negative_hops[edge.to], tolerance)) {
            continue;
        }

        result.distance[edge.to] = candidate;
        result.negative_hops[edge.to] = candidate_hops;
        result.predecessor[edge.to] = edge.from;
        queue.push(QueueLabel{candidate, candidate_hops, edge.to});
    }

    close_over_nonnegative_edges(graph, result, queue, tolerance);
}

HopBoundedResult run_hybrid(const DirectedGraph& graph,
                            const std::vector<DistanceSeed>& seeds,
                            std::size_t max_negative_hops,
                            const RelaxationTolerance& tolerance,
                            bool allow_empty_seeds = false) {
    HopBoundedResult result =
        initialize_labels(graph, seeds, tolerance, allow_empty_seeds);
    for (std::size_t hop = 0; hop < max_negative_hops; ++hop) {
        add_one_negative_hop(graph, result, tolerance);
    }
    return result;
}

std::size_t negative_tail_count(const DirectedGraph& graph) {
    std::vector<bool> is_negative_tail(graph.vertex_count(), false);
    std::size_t count = 0;
    for (const Edge& edge : graph.edges()) {
        if (edge.weight < 0.0 && !is_negative_tail[edge.from]) {
            is_negative_tail[edge.from] = true;
            ++count;
        }
    }
    return count;
}

SsspResult detect_cycles_with_extra_hop(
    const DirectedGraph& graph,
    const std::vector<DistanceSeed>& seeds,
    const RelaxationTolerance& tolerance,
    bool allow_empty_seeds = false) {
    validate_tolerance(tolerance);
    if (seeds.empty() && !allow_empty_seeds) {
        throw std::invalid_argument("at least one distance seed is required");
    }

    const std::size_t hop_limit = negative_tail_count(graph);
    HopBoundedResult bounded =
        run_hybrid(graph, seeds, hop_limit, tolerance, allow_empty_seeds);
    HopBoundedResult extra = bounded;
    add_one_negative_hop(graph, extra, tolerance);

    SsspResult result;
    result.distance = std::move(bounded.distance);
    result.predecessor = std::move(bounded.predecessor);
    result.affected_by_negative_cycle.assign(graph.vertex_count(), false);

    std::queue<Vertex> work;
    for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        if (improves(extra.distance[vertex], result.distance[vertex],
                     tolerance)) {
            result.affected_by_negative_cycle[vertex] = true;
            work.push(vertex);
        }
    }

    while (!work.empty()) {
        const Vertex vertex = work.front();
        work.pop();
        for (const EdgeId edge_id : graph.outgoing_edges(vertex)) {
            const Vertex next = graph.edge(edge_id).to;
            if (!result.affected_by_negative_cycle[next]) {
                result.affected_by_negative_cycle[next] = true;
                work.push(next);
            }
        }
    }

    for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        if (result.affected_by_negative_cycle[vertex]) {
            result.status = SsspStatus::reachable_negative_cycle;
            result.distance[vertex] = -infinity;
            result.predecessor[vertex].reset();
        }
    }
    return result;
}

std::vector<DistanceSeed> zero_seeds(const DirectedGraph& graph) {
    std::vector<DistanceSeed> seeds;
    seeds.reserve(graph.vertex_count());
    for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        seeds.push_back(DistanceSeed{vertex, 0.0});
    }
    return seeds;
}

}  // namespace

HopBoundedResult hop_bounded_shortest_paths(
    const DirectedGraph& graph, Vertex source,
    std::size_t max_negative_hops, RelaxationTolerance tolerance) {
    HopBoundedResult result = run_hybrid(
        graph, std::vector<DistanceSeed>{{source, 0.0}}, max_negative_hops,
        tolerance);
    result.predecessor[source].reset();
    return result;
}

HopBoundedResult hop_bounded_shortest_paths(
    const DirectedGraph& graph, const std::vector<DistanceSeed>& seeds,
    std::size_t max_negative_hops, RelaxationTolerance tolerance) {
    return run_hybrid(graph, seeds, max_negative_hops, tolerance);
}

HopBoundedResult all_vertices_hop_bounded_shortest_paths(
    const DirectedGraph& graph, std::size_t max_negative_hops,
    RelaxationTolerance tolerance) {
    return run_hybrid(graph, zero_seeds(graph), max_negative_hops, tolerance,
                      true);
}

SsspResult hybrid_bellman_ford(const DirectedGraph& graph, Vertex source,
                               RelaxationTolerance tolerance) {
    SsspResult result = detect_cycles_with_extra_hop(
        graph, std::vector<DistanceSeed>{{source, 0.0}}, tolerance);
    result.predecessor[source].reset();
    return result;
}

SsspResult hybrid_bellman_ford(const DirectedGraph& graph,
                               const std::vector<DistanceSeed>& seeds,
                               RelaxationTolerance tolerance) {
    return detect_cycles_with_extra_hop(graph, seeds, tolerance);
}

SsspResult hybrid_bellman_ford_all_vertices(
    const DirectedGraph& graph, RelaxationTolerance tolerance) {
    return detect_cycles_with_extra_hop(graph, zero_seeds(graph), tolerance,
                                        true);
}

NegativeEdgeNormalization normalize_negative_edges(
    const DirectedGraph& graph) {
    const std::size_t original_vertex_count = graph.vertex_count();
    const std::size_t negative_vertices = negative_tail_count(graph);

    NegativeEdgeNormalization result{
        DirectedGraph(original_vertex_count + 2 * negative_vertices),
        original_vertex_count,
        {},
        {},
        {},
        {},
        {}};
    result.graph.reserve_edges(graph.edge_count() + 2 * negative_vertices);
    result.original_to_normalized.resize(original_vertex_count);
    result.normalized_to_original.resize(result.graph.vertex_count());
    result.original_edge_paths.resize(graph.edge_count());
    result.negative_edges.reserve(negative_vertices);
    result.negative_edge_from_tail.resize(result.graph.vertex_count());

    for (Vertex vertex = 0; vertex < original_vertex_count; ++vertex) {
        result.original_to_normalized[vertex] = vertex;
        result.normalized_to_original[vertex] = vertex;
    }

    std::vector<std::optional<Vertex>> gadget_entry(original_vertex_count);
    std::vector<std::optional<Vertex>> gadget_exit(original_vertex_count);
    std::vector<double> minimum_negative_weight(original_vertex_count,
                                                infinity);

    Vertex next_gadget_vertex = original_vertex_count;
    for (Vertex vertex = 0; vertex < original_vertex_count; ++vertex) {
        for (const EdgeId edge_id : graph.outgoing_edges(vertex)) {
            const Edge& edge = graph.edge(edge_id);
            if (edge.weight < minimum_negative_weight[vertex]) {
                minimum_negative_weight[vertex] = edge.weight;
            }
        }
        if (minimum_negative_weight[vertex] < 0.0) {
            gadget_entry[vertex] = next_gadget_vertex++;
            gadget_exit[vertex] = next_gadget_vertex++;
        }
    }

    // Original nonnegative edges stay unchanged.
    for (EdgeId original_id = 0; original_id < graph.edge_count();
         ++original_id) {
        const Edge& edge = graph.edge(original_id);
        if (edge.weight >= 0.0) {
            const EdgeId normalized_id =
                result.graph.add_edge(edge.from, edge.to, edge.weight);
            result.original_edge_paths[original_id] = {normalized_id};
        }
    }

    for (Vertex vertex = 0; vertex < original_vertex_count; ++vertex) {
        if (!gadget_entry[vertex].has_value()) {
            continue;
        }

        const Vertex entry = *gadget_entry[vertex];
        const Vertex exit = *gadget_exit[vertex];
        const EdgeId connector = result.graph.add_edge(vertex, entry, 0.0);
        const EdgeId negative_edge = result.graph.add_edge(
            entry, exit, minimum_negative_weight[vertex]);
        result.negative_edges.push_back(negative_edge);
        result.negative_edge_from_tail[entry] = negative_edge;

        for (const EdgeId original_id : graph.outgoing_edges(vertex)) {
            const Edge& edge = graph.edge(original_id);
            if (edge.weight >= 0.0) {
                continue;
            }
            const EdgeId replacement = result.graph.add_edge(
                exit, edge.to,
                edge.weight - minimum_negative_weight[vertex]);
            result.original_edge_paths[original_id] = {
                connector, negative_edge, replacement};
        }
    }

    return result;
}

std::vector<double> project_normalized_distances(
    const NegativeEdgeNormalization& normalization,
    const std::vector<double>& normalized_distances) {
    if (normalized_distances.size() != normalization.graph.vertex_count()) {
        throw std::invalid_argument(
            "normalized distance vector has the wrong size");
    }

    std::vector<double> projected(normalization.original_vertex_count);
    for (Vertex original = 0;
         original < normalization.original_vertex_count; ++original) {
        projected[original] =
            normalized_distances[normalization.original_to_normalized[original]];
    }
    return projected;
}

std::vector<std::optional<Vertex>> project_normalized_predecessors(
    const NegativeEdgeNormalization& normalization,
    const std::vector<std::optional<Vertex>>& normalized_predecessors) {
    const std::size_t normalized_vertex_count =
        normalization.graph.vertex_count();
    if (normalized_predecessors.size() != normalized_vertex_count) {
        throw std::invalid_argument(
            "normalized predecessor vector has the wrong size");
    }

    for (const std::optional<Vertex> predecessor : normalized_predecessors) {
        if (predecessor.has_value() && *predecessor >= normalized_vertex_count) {
            throw std::invalid_argument(
                "normalized predecessor is outside the normalized graph");
        }
    }

    std::vector<std::optional<Vertex>> projected(
        normalization.original_vertex_count);
    for (Vertex original = 0;
         original < normalization.original_vertex_count; ++original) {
        std::optional<Vertex> predecessor = normalized_predecessors[
            normalization.original_to_normalized[original]];

        std::size_t steps = 0;
        while (predecessor.has_value() &&
               !normalization.normalized_to_original[*predecessor].has_value() &&
               steps < normalized_vertex_count) {
            predecessor = normalized_predecessors[*predecessor];
            ++steps;
        }

        if (predecessor.has_value() && steps < normalized_vertex_count) {
            projected[original] =
                normalization.normalized_to_original[*predecessor];
        }
    }
    return projected;
}

}  // namespace albf
