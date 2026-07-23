#include "albf/layered.hpp"

#include "albf/config.hpp"
#include "albf/runtime_proof_checks.hpp"

#include <algorithm>
#include <cmath>
#include <functional>
#include <limits>
#include <queue>
#include <stdexcept>
#include <string>
#include <utility>

namespace albf {
namespace {

constexpr double infinity = std::numeric_limits<double>::infinity();

std::size_t checked_add(std::size_t left, std::size_t right,
                        const char* what) {
    if (right > std::numeric_limits<std::size_t>::max() - left) {
        throw std::overflow_error(what);
    }
    return left + right;
}

std::size_t checked_multiply(std::size_t left, std::size_t right,
                             const char* what) {
    if (left != 0 &&
        right > std::numeric_limits<std::size_t>::max() / left) {
        throw std::overflow_error(what);
    }
    return left * right;
}

double checked_weight(long double value, const char* what) {
    const long double limit =
        static_cast<long double>(std::numeric_limits<double>::max());
    if (!std::isfinite(value) || value > limit || value < -limit) {
        throw std::overflow_error(what);
    }
    return static_cast<double>(value);
}

struct ValidatedMetadata {
    std::vector<EdgeId> active_nonnegative;
    std::vector<EdgeId> active_frozen;
    std::vector<std::optional<EdgeId>> real_frozen_from_tail;
};

ValidatedMetadata validate_metadata(const DirectedGraph& graph,
                                    const LayeredInputMetadata& metadata) {
    if (metadata.edge.size() != graph.edge_count()) {
        throw std::invalid_argument(
            "layered edge metadata must match graph.edge_count()");
    }
    if (metadata.original_vertex.size() != graph.vertex_count()) {
        throw std::invalid_argument(
            "original-vertex metadata must match graph.vertex_count()");
    }

    ValidatedMetadata result;
    result.real_frozen_from_tail.resize(graph.vertex_count());
    std::vector<std::optional<EdgeId>> frozen_incident(graph.vertex_count());

    for (EdgeId id = 0; id < graph.edge_count(); ++id) {
        const LayeredInputEdgeMetadata& info = metadata.edge[id];
        if (!info.active) {
            continue;
        }

        const Edge& edge = graph.edge(id);
        if (!info.frozen_negative) {
            if (edge.weight < 0.0) {
                throw std::invalid_argument(
                    "an active negative-weight edge must be explicitly "
                    "marked frozen_negative");
            }
            result.active_nonnegative.push_back(id);
            continue;
        }

        auto record_incidence = [&](Vertex vertex) {
            if (frozen_incident[vertex].has_value() &&
                *frozen_incident[vertex] != id) {
                throw std::invalid_argument(
                    "a vertex is incident to more than one active frozen "
                    "edge");
            }
            frozen_incident[vertex] = id;
        };
        record_incidence(edge.from);
        record_incidence(edge.to);
        result.active_frozen.push_back(id);

        if (info.role == LayeredEdgeRole::real) {
            if (result.real_frozen_from_tail[edge.from].has_value()) {
                throw std::invalid_argument(
                    "a real negative vertex has more than one frozen "
                    "out-edge");
            }
            result.real_frozen_from_tail[edge.from] = id;
        }
    }

    // This is the executable form of invariant (I1) for real frozen edges.
    // Auxiliary frozen edges need only satisfy unique incidence.
    for (Vertex tail = 0; tail < graph.vertex_count(); ++tail) {
        if (!result.real_frozen_from_tail[tail].has_value()) {
            continue;
        }
        const EdgeId negative_id = *result.real_frozen_from_tail[tail];
        const Edge& negative = graph.edge(negative_id);
        for (const EdgeId id : graph.outgoing_edges(tail)) {
            if (metadata.edge[id].active && id != negative_id) {
                throw std::invalid_argument(
                    "a real frozen edge must be its tail's only active "
                    "outgoing edge");
            }
        }
        for (const EdgeId id : graph.incoming_edges(negative.to)) {
            if (metadata.edge[id].active && id != negative_id) {
                throw std::invalid_argument(
                    "a real frozen edge must be its head's only active "
                    "incoming edge");
            }
        }
    }

    return result;
}

double choose_shift(const DirectedGraph& graph,
                    const std::vector<EdgeId>& frozen_edges,
                    std::optional<double> requested) {
    long double required = 0.0L;
    for (const EdgeId id : frozen_edges) {
        required = std::max(
            required,
            -static_cast<long double>(graph.edge(id).weight));
    }
    required = std::max(required, 0.0L);

    if (requested.has_value()) {
        if (!std::isfinite(*requested) || *requested < 0.0) {
            throw std::invalid_argument(
                "the betweenness-layer shift must be finite and "
                "nonnegative");
        }
        if (static_cast<long double>(*requested) < required) {
            throw std::invalid_argument(
                "the betweenness-layer shift leaves a shifted frozen edge "
                "negative");
        }
        return *requested;
    }
    return checked_weight(required,
                          "the required betweenness-layer shift is outside "
                          "the finite double range");
}

std::vector<std::vector<double>> all_vertices_frozen_hop_distances(
    const DirectedGraph& graph,
    const LayeredInputMetadata& metadata,
    const ValidatedMetadata& validated,
    std::size_t max_hops,
    bool reverse) {
    using QueueEntry = std::pair<double, Vertex>;
    using Queue = std::priority_queue<QueueEntry, std::vector<QueueEntry>,
                                      std::greater<QueueEntry>>;

    auto close_nonnegative = [&](std::vector<double>& distance,
                                 Queue& queue) {
        while (!queue.empty()) {
            const auto [current, vertex] = queue.top();
            queue.pop();
            if (current != distance[vertex]) {
                continue;
            }

            const std::vector<EdgeId>& adjacency =
                reverse ? graph.incoming_edges(vertex)
                        : graph.outgoing_edges(vertex);
            for (const EdgeId id : adjacency) {
                const LayeredInputEdgeMetadata& info = metadata.edge[id];
                if (!info.active || info.frozen_negative) {
                    continue;
                }
                const Edge& edge = graph.edge(id);
                const Vertex next = reverse ? edge.from : edge.to;
                const double candidate = current + edge.weight;
                if (!std::isfinite(candidate)) {
                    if (candidate < 0.0) {
                        throw std::overflow_error(
                            "a frozen-hop distance underflowed");
                    }
                    continue;
                }
                if (candidate < distance[next]) {
                    distance[next] = candidate;
                    queue.emplace(candidate, next);
                }
            }
        }
    };

    std::vector<std::vector<double>> table(
        checked_add(max_hops, 1,
                    "the frozen-hop table has too many layers"),
        std::vector<double>(graph.vertex_count(), 0.0));

    Queue initial;
    for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        initial.emplace(0.0, vertex);
    }
    close_nonnegative(table[0], initial);

    for (std::size_t hop = 1; hop <= max_hops; ++hop) {
        table[hop] = table[hop - 1];
        Queue queue;
        for (const EdgeId id : validated.active_frozen) {
            const Edge& edge = graph.edge(id);
            const Vertex from = reverse ? edge.to : edge.from;
            const Vertex to = reverse ? edge.from : edge.to;
            const double candidate = table[hop - 1][from] + edge.weight;
            if (!std::isfinite(candidate)) {
                throw std::overflow_error(
                    "a frozen-hop distance is outside the finite double "
                    "range");
            }
            if (candidate < table[hop][to]) {
                table[hop][to] = candidate;
                queue.emplace(candidate, to);
            }
        }
        close_nonnegative(table[hop], queue);
    }
    return table;
}

double sanitized_reweighted_weight(double weight, double from_potential,
                                   double to_potential,
                                   bool may_be_negative) {
    const long double value = static_cast<long double>(weight) +
                              static_cast<long double>(from_potential) -
                              static_cast<long double>(to_potential);
    double result = checked_weight(
        value, "a strong-layer edge weight is outside the finite double range");

    if (!may_be_negative && result < 0.0) {
#if ALBF_ENABLE_RUNTIME_PROOF_CHECKS
        throw RuntimeProofCheckError(
            "runtime proof check rejected a negative non-connector strong "
            "layer edge instead of clamping it");
#else
        const long double scale =
            std::max({1.0L, std::abs(static_cast<long double>(weight)),
                      std::abs(static_cast<long double>(from_potential)),
                      std::abs(static_cast<long double>(to_potential))});
        const long double roundoff =
            128.0L * static_cast<long double>(
                         std::numeric_limits<double>::epsilon()) *
            scale;
        if (value < -roundoff) {
            throw std::logic_error(
                "the strong layered potential made a non-connector edge "
                "negative");
        }
        result = 0.0;
#endif
    }
    if (may_be_negative && result > 0.0) {
#if ALBF_ENABLE_RUNTIME_PROOF_CHECKS
        throw RuntimeProofCheckError(
            "runtime proof check rejected a positive strong connector "
            "instead of clamping it");
#else
        const long double scale =
            std::max({1.0L, std::abs(static_cast<long double>(weight)),
                      std::abs(static_cast<long double>(from_potential)),
                      std::abs(static_cast<long double>(to_potential))});
        const long double roundoff =
            128.0L * static_cast<long double>(
                         std::numeric_limits<double>::epsilon()) *
            scale;
        if (value > roundoff) {
            throw std::logic_error(
                "the strong layered connector unexpectedly became positive");
        }
        result = 0.0;
#endif
    }
    return result;
}

class DijkstraFrontier {
public:
    using QueueEntry = std::pair<double, Vertex>;
    using Queue = std::priority_queue<QueueEntry, std::vector<QueueEntry>,
                                      std::greater<QueueEntry>>;

    DijkstraFrontier(const StrongMultiHopLayeredGraph& input,
                     bool run_in_reverse)
        : construction_(&input), reverse_(run_in_reverse),
          distance_(input.graph.vertex_count()),
          distance_epoch_(input.graph.vertex_count(), 0),
          settled_epoch_(input.graph.vertex_count(), 0) {}

    void start(Vertex start) {
        if (start >= construction_->graph.vertex_count()) {
            throw std::out_of_range(
                "a paired-Dijkstra source is outside the layered graph");
        }
        if (epoch_ == std::numeric_limits<std::size_t>::max()) {
            std::fill(distance_epoch_.begin(), distance_epoch_.end(), 0);
            std::fill(settled_epoch_.begin(), settled_epoch_.end(), 0);
            epoch_ = 1;
        } else {
            ++epoch_;
        }
        queue_ = Queue{};
        processed_.clear();
        distance_[start] = 0.0;
        distance_epoch_[start] = epoch_;
        queue_.emplace(0.0, start);
    }

    [[nodiscard]] double next_distance() {
        discard_stale();
        return queue_.empty() ? infinity : queue_.top().first;
    }

    [[nodiscard]] Vertex next_vertex() {
        discard_stale();
        if (queue_.empty()) {
            throw std::logic_error(
                "an exhausted paired Dijkstra has no next vertex");
        }
        return queue_.top().second;
    }

    Vertex process_next() {
        const Vertex vertex = next_vertex();
        const double current = queue_.top().first;
        queue_.pop();
        ++queue_pops_;
        if (is_settled(vertex) || current != tentative_distance(vertex)) {
            throw std::logic_error(
                "paired Dijkstra selected a stale queue entry");
        }
        settled_epoch_[vertex] = epoch_;
        processed_.push_back(vertex);

        const std::vector<EdgeId>& adjacency =
            reverse_ ? construction_->graph.incoming_edges(vertex)
                     : construction_->graph.outgoing_edges(vertex);
        for (const EdgeId id : adjacency) {
            ++edge_scans_;
            if (construction_->edge_metadata[id].frozen_negative) {
                continue;
            }
            const Edge& edge = construction_->graph.edge(id);
            if (edge.weight < 0.0) {
                throw std::logic_error(
                    "a non-frozen edge in the strong layered graph is "
                    "negative");
            }
            const Vertex next = reverse_ ? edge.from : edge.to;
            if (is_settled(next)) {
                continue;
            }
            const double candidate = current + edge.weight;
            if (candidate < tentative_distance(next)) {
                distance_[next] = candidate;
                distance_epoch_[next] = epoch_;
                queue_.emplace(candidate, next);
            }
        }
        return vertex;
    }

    [[nodiscard]] const std::vector<Vertex>& processed() const noexcept {
        return processed_;
    }

    [[nodiscard]] double finalized_distance(Vertex vertex) const {
        return is_settled(vertex) ? distance_[vertex] : infinity;
    }

    [[nodiscard]] std::size_t queue_pops() const noexcept {
        return queue_pops_;
    }

    [[nodiscard]] std::size_t edge_scans() const noexcept {
        return edge_scans_;
    }

private:
    [[nodiscard]] bool is_settled(Vertex vertex) const noexcept {
        return settled_epoch_[vertex] == epoch_;
    }

    [[nodiscard]] double tentative_distance(Vertex vertex) const noexcept {
        return distance_epoch_[vertex] == epoch_ ? distance_[vertex]
                                                  : infinity;
    }

    void discard_stale() {
        while (!queue_.empty()) {
            const auto [candidate, vertex] = queue_.top();
            if (!is_settled(vertex) &&
                candidate == tentative_distance(vertex)) {
                break;
            }
            queue_.pop();
            ++queue_pops_;
        }
    }

    const StrongMultiHopLayeredGraph* construction_;
    bool reverse_;
    std::vector<double> distance_;
    std::vector<std::size_t> distance_epoch_;
    std::vector<std::size_t> settled_epoch_;
    std::size_t epoch_ = 0;
    std::vector<Vertex> processed_;
    Queue queue_;
    std::size_t queue_pops_ = 0;
    std::size_t edge_scans_ = 0;
};

struct PairedDijkstraResult {
    double delta = 0.0;
    std::size_t queue_pops = 0;
    std::size_t edge_scans = 0;
};

PairedDijkstraResult run_balanced_paired_dijkstra(
    DijkstraFrontier& forward, DijkstraFrontier& backward,
    Vertex tail, Vertex head, double frozen_edge_weight,
    const std::vector<long double>& balanced_weight) {
    forward.start(head);
    backward.start(tail);
    const std::size_t queue_pops_before =
        forward.queue_pops() + backward.queue_pops();
    const std::size_t edge_scans_before =
        forward.edge_scans() + backward.edge_scans();
    long double forward_weight = 0.0L;
    long double backward_weight = 0.0L;
    const long double magnitude =
        -static_cast<long double>(frozen_edge_weight);
    if (magnitude < 0.0L) {
        throw std::logic_error(
            "a balanced paired search received a positive connector");
    }

    double delta = 0.0;
    for (;;) {
        const double next_forward = forward.next_distance();
        const double next_backward = backward.next_distance();
        if (static_cast<long double>(next_backward) +
                static_cast<long double>(next_forward) >=
            magnitude) {
            delta = next_backward;
            break;
        }

        // A finite magnitude and a strict failure of the stopping test imply
        // that both queues have a next vertex.
        const Vertex forward_vertex = forward.next_vertex();
        const Vertex backward_vertex = backward.next_vertex();
        const long double prospective_forward =
            forward_weight + balanced_weight[forward_vertex];
        const long double prospective_backward =
            backward_weight + balanced_weight[backward_vertex];
        if (prospective_forward <= prospective_backward) {
            static_cast<void>(forward.process_next());
            forward_weight = prospective_forward;
        } else {
            static_cast<void>(backward.process_next());
            backward_weight = prospective_backward;
        }
    }

    PairedDijkstraResult result;
    result.delta = delta;
    result.queue_pops = forward.queue_pops() + backward.queue_pops() -
                        queue_pops_before;
    result.edge_scans = forward.edge_scans() + backward.edge_scans() -
                        edge_scans_before;
    return result;
}

}  // namespace

BetweennessFixingGraph build_betweenness_fixing_graph(
    const DirectedGraph& graph, const LayeredInputMetadata& metadata,
    const std::vector<Vertex>& sampled_negative_vertices,
    std::size_t hop_bound,
    BetweennessConstraintPolicy constraint_policy,
    std::optional<double> shift) {
    const ValidatedMetadata validated = validate_metadata(graph, metadata);
    const std::size_t n = graph.vertex_count();
    const double layer_shift =
        choose_shift(graph, validated.active_frozen, shift);

    std::vector<bool> sampled(n, false);
    for (const Vertex vertex : sampled_negative_vertices) {
        if (vertex >= n) {
            throw std::out_of_range(
                "a sampled negative vertex is outside the graph");
        }
        if (sampled[vertex]) {
            throw std::invalid_argument(
                "sampled negative vertices must be unique");
        }
        if (!validated.real_frozen_from_tail[vertex].has_value()) {
            throw std::invalid_argument(
                "a sampled vertex must be the tail of an active real frozen "
                "edge");
        }
        if (!metadata.original_vertex[vertex]) {
            throw std::invalid_argument(
                "a sampled negative vertex must be original (level zero)");
        }
        sampled[vertex] = true;
    }

    const std::size_t copy_count = checked_add(
        checked_multiply(2, hop_bound,
                         "the betweenness construction has too many copies"),
        1, "the betweenness construction has too many copies");
    const std::size_t copy_vertices = checked_multiply(
        copy_count, n,
        "the betweenness construction has too many vertices");
    const std::size_t extra_vertices = checked_multiply(
        2, sampled_negative_vertices.size(),
        "the betweenness construction has too many sampled vertices");
    const std::size_t layered_vertex_count = checked_add(
        copy_vertices, extra_vertices,
        "the betweenness construction has too many vertices");

    std::vector<Vertex> central(n);
    std::vector<std::vector<Vertex>> forward(
        checked_add(hop_bound, 1,
                    "the betweenness construction has too many layers"),
        std::vector<Vertex>(n));
    std::vector<std::vector<Vertex>> backward = forward;
    std::vector<BetweennessVertexMapping> vertex_mapping(
        layered_vertex_count);

    for (Vertex vertex = 0; vertex < n; ++vertex) {
        central[vertex] = vertex;
        forward[0][vertex] = vertex;
        backward[0][vertex] = vertex;
        vertex_mapping[vertex] = BetweennessVertexMapping{
            vertex, BetweennessVertexKind::central, 0};
    }
    for (std::size_t layer = 1; layer <= hop_bound; ++layer) {
        const std::size_t forward_base =
            checked_multiply(layer, n, "forward layer ID overflow");
        const std::size_t backward_copy_index =
            checked_add(hop_bound, layer,
                        "backward copy index overflow");
        const std::size_t backward_base = checked_multiply(
            backward_copy_index, n, "backward layer ID overflow");
        for (Vertex vertex = 0; vertex < n; ++vertex) {
            forward[layer][vertex] = forward_base + vertex;
            backward[layer][vertex] = backward_base + vertex;
            vertex_mapping[forward[layer][vertex]] =
                BetweennessVertexMapping{
                    vertex, BetweennessVertexKind::forward, layer};
            vertex_mapping[backward[layer][vertex]] =
                BetweennessVertexMapping{
                    vertex, BetweennessVertexKind::backward, layer};
        }
    }

    std::vector<std::optional<Vertex>> sampled_tail(n);
    std::vector<std::optional<Vertex>> sampled_head(n);
    std::size_t next_extra = copy_vertices;
    for (const Vertex vertex : sampled_negative_vertices) {
        sampled_tail[vertex] = next_extra++;
        sampled_head[vertex] = next_extra++;
        vertex_mapping[*sampled_tail[vertex]] = BetweennessVertexMapping{
            vertex, BetweennessVertexKind::sampled_tail, hop_bound};
        vertex_mapping[*sampled_head[vertex]] = BetweennessVertexMapping{
            vertex, BetweennessVertexKind::sampled_head, hop_bound};
    }

    DirectedGraph layered(layered_vertex_count);
    std::vector<LayeredConstructedEdgeMetadata> edge_metadata;
    auto add_edge = [&](Vertex from, Vertex to, double weight,
                        LayeredEdgeRole role, bool frozen_negative,
                        LayeredEdgeOrigin origin,
                        std::optional<EdgeId> input_edge) {
        const EdgeId id = layered.add_edge(from, to, weight);
        if (id != edge_metadata.size()) {
            throw std::logic_error("layered edge metadata lost alignment");
        }
        edge_metadata.push_back(LayeredConstructedEdgeMetadata{
            role, frozen_negative, origin, input_edge});
    };

    auto copy_nonnegative_edges = [&](const std::vector<Vertex>& copy) {
        for (const EdgeId id : validated.active_nonnegative) {
            const Edge& edge = graph.edge(id);
            LayeredEdgeRole role = metadata.edge[id].role;
            if (constraint_policy ==
                BetweennessConstraintPolicy::
                    include_all_active_nonnegative) {
                role = LayeredEdgeRole::real;
            }
            add_edge(copy[edge.from], copy[edge.to], edge.weight, role,
                     false, LayeredEdgeOrigin::copied_nonnegative, id);
        }
    };
    copy_nonnegative_edges(central);
    for (std::size_t layer = 1; layer <= hop_bound; ++layer) {
        copy_nonnegative_edges(forward[layer]);
        copy_nonnegative_edges(backward[layer]);
    }

    for (std::size_t layer = 0; layer < hop_bound; ++layer) {
        for (const EdgeId id : validated.active_frozen) {
            const Edge& edge = graph.edge(id);
            const double weight = checked_weight(
                static_cast<long double>(layer_shift) +
                    static_cast<long double>(edge.weight),
                "a shifted frozen edge is outside the finite double range");
            if (weight < 0.0) {
                throw std::logic_error(
                    "a shifted frozen edge remained negative");
            }
            add_edge(forward[layer][edge.from],
                     forward[layer + 1][edge.to], weight,
                     LayeredEdgeRole::real, false,
                     LayeredEdgeOrigin::shifted_frozen, id);
            add_edge(backward[layer + 1][edge.from],
                     backward[layer][edge.to], weight,
                     LayeredEdgeRole::real, false,
                     LayeredEdgeOrigin::shifted_frozen, id);
        }
        for (Vertex vertex = 0; vertex < n; ++vertex) {
            if (!metadata.original_vertex[vertex]) {
                continue;
            }
            add_edge(forward[layer][vertex], forward[layer + 1][vertex],
                     layer_shift, LayeredEdgeRole::real, false,
                     LayeredEdgeOrigin::hop_padding, std::nullopt);
            add_edge(backward[layer + 1][vertex], backward[layer][vertex],
                     layer_shift, LayeredEdgeRole::real, false,
                     LayeredEdgeOrigin::hop_padding, std::nullopt);
        }
    }

    const double sampled_weight = checked_weight(
        -2.0L * static_cast<long double>(hop_bound) *
            static_cast<long double>(layer_shift),
        "a sampled connector weight is outside the finite double range");
    for (const Vertex vertex : sampled_negative_vertices) {
        add_edge(forward[hop_bound][vertex], *sampled_tail[vertex], 0.0,
                 LayeredEdgeRole::real, false,
                 LayeredEdgeOrigin::sampled_tail_entry, std::nullopt);
        add_edge(*sampled_tail[vertex], *sampled_head[vertex],
                 sampled_weight, LayeredEdgeRole::real, true,
                 LayeredEdgeOrigin::sampled_negative,
                 *validated.real_frozen_from_tail[vertex]);
        add_edge(*sampled_head[vertex], backward[hop_bound][vertex], 0.0,
                 LayeredEdgeRole::real, false,
                 LayeredEdgeOrigin::sampled_head_exit, std::nullopt);
    }

    DirectedGraph recursive_objective(layered_vertex_count);
    std::vector<EdgeId> recursive_edge_to_layered;
    recursive_edge_to_layered.reserve(layered.edge_count());
    for (EdgeId id = 0; id < layered.edge_count(); ++id) {
        if (edge_metadata[id].role != LayeredEdgeRole::real) {
            continue;
        }
        const Edge& edge = layered.edge(id);
        recursive_objective.add_edge(edge.from, edge.to, edge.weight);
        recursive_edge_to_layered.push_back(id);
    }

    std::vector<DistanceSeed> source_seeds;
    source_seeds.reserve(layered_vertex_count);
    for (Vertex vertex = 0; vertex < layered_vertex_count; ++vertex) {
        source_seeds.push_back(DistanceSeed{vertex, 0.0});
    }

    return BetweennessFixingGraph{
        std::move(layered),
        std::move(recursive_objective),
        n,
        hop_bound,
        layer_shift,
        constraint_policy,
        std::move(central),
        std::move(forward),
        std::move(backward),
        std::move(sampled_tail),
        std::move(sampled_head),
        sampled_negative_vertices,
        std::move(vertex_mapping),
        std::move(edge_metadata),
        std::move(recursive_edge_to_layered),
        std::move(source_seeds),
    };
}

std::vector<double> project_betweenness_potential(
    const BetweennessFixingGraph& construction,
    const std::vector<double>& layered_potential) {
    if (layered_potential.size() != construction.graph.vertex_count()) {
        throw std::invalid_argument(
            "the layered potential has the wrong vertex count");
    }
    std::vector<double> result(construction.original_vertex_count);
    for (Vertex vertex = 0; vertex < construction.original_vertex_count;
         ++vertex) {
        const double value =
            layered_potential[construction.central_copy[vertex]];
        if (!std::isfinite(value)) {
            throw std::invalid_argument(
                "a projected betweenness potential must be finite");
        }
        result[vertex] = value;
    }
    return result;
}

BetweennessFixingResult solve_betweenness_fixing_graph(
    const BetweennessFixingGraph& construction,
    RelaxationTolerance tolerance) {
    SsspResult oracle_result = hybrid_bellman_ford(
        construction.recursive_objective,
        construction.implicit_source_seeds, tolerance);
    BetweennessFixingResult result{std::move(oracle_result), {}};
    if (!result.oracle_result.has_reachable_negative_cycle()) {
        result.potential = project_betweenness_potential(
            construction, result.oracle_result.distance);
    }
    return result;
}

StrongMultiHopLayeredGraph build_strong_multi_hop_layered_graph(
    const DirectedGraph& graph, const LayeredInputMetadata& metadata,
    std::size_t hop_bound) {
    const ValidatedMetadata validated = validate_metadata(graph, metadata);
    const std::size_t n = graph.vertex_count();
    const std::size_t out_hop_bound = checked_add(
        hop_bound, 1, "the strong layered hop bound is too large");
    std::vector<std::vector<double>> from_any =
        all_vertices_frozen_hop_distances(
            graph, metadata, validated, hop_bound, false);
    std::vector<std::vector<double>> to_any =
        all_vertices_frozen_hop_distances(
            graph, metadata, validated, out_hop_bound, true);

    std::vector<EdgeId> real_negative_edges;
    for (const EdgeId id : validated.active_frozen) {
        if (metadata.edge[id].role == LayeredEdgeRole::real) {
            real_negative_edges.push_back(id);
        }
    }

    const std::size_t copy_count = checked_add(
        checked_multiply(2, hop_bound,
                         "the strong construction has too many copies"),
        3, "the strong construction has too many copies");
    const std::size_t copy_vertices = checked_multiply(
        copy_count, n, "the strong construction has too many vertices");
    const std::size_t extra_vertices = checked_multiply(
        2, real_negative_edges.size(),
        "the strong construction has too many negative connectors");
    const std::size_t layered_vertex_count = checked_add(
        copy_vertices, extra_vertices,
        "the strong construction has too many vertices");

    std::vector<std::vector<Vertex>> in_copy(
        checked_add(hop_bound, 1,
                    "the strong construction has too many in-layers"),
        std::vector<Vertex>(n));
    std::vector<std::vector<Vertex>> out_copy(
        checked_add(out_hop_bound, 1,
                    "the strong construction has too many out-layers"),
        std::vector<Vertex>(n));
    std::vector<StrongLayeredVertexMapping> vertex_mapping(
        layered_vertex_count);

    for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
        const std::size_t base = checked_multiply(
            layer, n, "a strong in-layer vertex ID overflowed");
        for (Vertex vertex = 0; vertex < n; ++vertex) {
            in_copy[layer][vertex] = base + vertex;
            vertex_mapping[in_copy[layer][vertex]] =
                StrongLayeredVertexMapping{
                    vertex, StrongLayeredVertexKind::in_copy, layer};
        }
    }
    const std::size_t out_base = checked_multiply(
        checked_add(hop_bound, 1, "strong out-layer base overflow"), n,
        "strong out-layer base overflow");
    for (std::size_t layer = 0; layer <= out_hop_bound; ++layer) {
        const std::size_t base = checked_add(
            out_base,
            checked_multiply(layer, n,
                             "a strong out-layer vertex ID overflowed"),
            "a strong out-layer vertex ID overflowed");
        for (Vertex vertex = 0; vertex < n; ++vertex) {
            out_copy[layer][vertex] = base + vertex;
            vertex_mapping[out_copy[layer][vertex]] =
                StrongLayeredVertexMapping{
                    vertex, StrongLayeredVertexKind::out_copy, layer};
        }
    }

    std::vector<std::optional<Vertex>> negative_tail(n);
    std::vector<std::optional<Vertex>> negative_head(n);
    std::vector<std::optional<EdgeId>> connector_edge(n);
    std::vector<std::optional<EdgeId>> real_negative_input_edge(n);
    std::vector<Vertex> real_negative_vertices;
    real_negative_vertices.reserve(real_negative_edges.size());
    std::size_t next_extra = copy_vertices;
    for (const EdgeId id : real_negative_edges) {
        const Vertex vertex = graph.edge(id).from;
        negative_tail[vertex] = next_extra++;
        negative_head[vertex] = next_extra++;
        real_negative_input_edge[vertex] = id;
        real_negative_vertices.push_back(vertex);
        vertex_mapping[*negative_tail[vertex]] = StrongLayeredVertexMapping{
            vertex, StrongLayeredVertexKind::negative_tail, 0};
        vertex_mapping[*negative_head[vertex]] = StrongLayeredVertexMapping{
            vertex, StrongLayeredVertexKind::negative_head, 0};
    }

    std::vector<double> internal_potential(layered_vertex_count, 0.0);
    for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
        for (Vertex vertex = 0; vertex < n; ++vertex) {
            internal_potential[in_copy[layer][vertex]] =
                from_any[hop_bound - layer][vertex];
        }
    }
    for (std::size_t layer = 0; layer <= out_hop_bound; ++layer) {
        for (Vertex vertex = 0; vertex < n; ++vertex) {
            internal_potential[out_copy[layer][vertex]] =
                -to_any[out_hop_bound - layer][vertex];
        }
    }
    for (const Vertex vertex : real_negative_vertices) {
        internal_potential[*negative_tail[vertex]] =
            internal_potential[in_copy[0][vertex]];
        internal_potential[*negative_head[vertex]] =
            internal_potential[out_copy[0][vertex]];
    }

    struct PendingEdge {
        Vertex from;
        Vertex to;
        double weight;
        LayeredConstructedEdgeMetadata metadata;
    };
    std::vector<PendingEdge> pending;
    auto add_pending = [&](Vertex from, Vertex to, double weight,
                           LayeredEdgeRole role, bool frozen_negative,
                           LayeredEdgeOrigin origin,
                           std::optional<EdgeId> input_edge) {
        pending.push_back(PendingEdge{
            from,
            to,
            weight,
            LayeredConstructedEdgeMetadata{
                role, frozen_negative, origin, input_edge},
        });
    };

    auto copy_nonnegative_edges = [&](const std::vector<Vertex>& copy) {
        for (const EdgeId id : validated.active_nonnegative) {
            const Edge& edge = graph.edge(id);
            add_pending(copy[edge.from], copy[edge.to], edge.weight,
                        metadata.edge[id].role, false,
                        LayeredEdgeOrigin::copied_nonnegative, id);
        }
    };
    for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
        copy_nonnegative_edges(in_copy[layer]);
    }
    for (std::size_t layer = 0; layer <= out_hop_bound; ++layer) {
        copy_nonnegative_edges(out_copy[layer]);
    }

    for (std::size_t layer = 0; layer < out_hop_bound; ++layer) {
        for (const EdgeId id : validated.active_frozen) {
            const Edge& edge = graph.edge(id);
            add_pending(out_copy[layer][edge.from],
                        out_copy[layer + 1][edge.to], edge.weight,
                        metadata.edge[id].role, false,
                        LayeredEdgeOrigin::shifted_frozen, id);
        }
        for (Vertex vertex = 0; vertex < n; ++vertex) {
            add_pending(out_copy[layer][vertex],
                        out_copy[layer + 1][vertex], 0.0,
                        LayeredEdgeRole::real, false,
                        LayeredEdgeOrigin::hop_padding, std::nullopt);
        }
    }
    for (std::size_t layer = 0; layer < hop_bound; ++layer) {
        for (const EdgeId id : validated.active_frozen) {
            const Edge& edge = graph.edge(id);
            add_pending(in_copy[layer + 1][edge.from],
                        in_copy[layer][edge.to], edge.weight,
                        metadata.edge[id].role, false,
                        LayeredEdgeOrigin::shifted_frozen, id);
        }
        for (Vertex vertex = 0; vertex < n; ++vertex) {
            add_pending(in_copy[layer + 1][vertex], in_copy[layer][vertex],
                        0.0, LayeredEdgeRole::real, false,
                        LayeredEdgeOrigin::hop_padding, std::nullopt);
        }
    }

    std::vector<std::size_t> connector_pending_index(n,
                                                      pending.max_size());
    for (const Vertex vertex : real_negative_vertices) {
        const EdgeId input_edge = *real_negative_input_edge[vertex];
        add_pending(in_copy[0][vertex], *negative_tail[vertex], 0.0,
                    LayeredEdgeRole::real, false,
                    LayeredEdgeOrigin::strong_tail_entry, input_edge);
        connector_pending_index[vertex] = pending.size();
        add_pending(*negative_tail[vertex], *negative_head[vertex], 0.0,
                    LayeredEdgeRole::real, true,
                    LayeredEdgeOrigin::strong_negative, input_edge);
        add_pending(*negative_head[vertex], out_copy[0][vertex], 0.0,
                    LayeredEdgeRole::real, false,
                    LayeredEdgeOrigin::strong_head_exit, input_edge);
    }

    DirectedGraph layered(layered_vertex_count);
    layered.reserve_edges(pending.size());
    std::vector<LayeredConstructedEdgeMetadata> edge_metadata;
    std::vector<double> unreweighted;
    edge_metadata.reserve(pending.size());
    unreweighted.reserve(pending.size());
    for (const PendingEdge& edge : pending) {
        const double weight = sanitized_reweighted_weight(
            edge.weight, internal_potential[edge.from],
            internal_potential[edge.to], edge.metadata.frozen_negative);
        const EdgeId id = layered.add_edge(edge.from, edge.to, weight);
        if (id != edge_metadata.size()) {
            throw std::logic_error("strong edge metadata lost alignment");
        }
        edge_metadata.push_back(edge.metadata);
        unreweighted.push_back(edge.weight);
    }
    for (const Vertex vertex : real_negative_vertices) {
        connector_edge[vertex] = connector_pending_index[vertex];
    }

    return StrongMultiHopLayeredGraph{
        std::move(layered),
        n,
        hop_bound,
        std::move(in_copy),
        std::move(out_copy),
        std::move(negative_tail),
        std::move(negative_head),
        std::move(connector_edge),
        std::move(real_negative_input_edge),
        std::move(real_negative_vertices),
        std::move(vertex_mapping),
        std::move(edge_metadata),
        std::move(unreweighted),
        std::move(internal_potential),
        std::move(from_any),
        std::move(to_any),
    };
}

std::vector<StrongMultiHopSearchResult>
balanced_strong_multi_hop_searches(
    const StrongMultiHopLayeredGraph& construction,
    const std::vector<double>& vertex_weight) {
    if (vertex_weight.size() != construction.original_vertex_count) {
        throw std::invalid_argument(
            "strong-search vertex weights have the wrong size");
    }
    for (const double weight : vertex_weight) {
        if (!std::isfinite(weight) || weight < 0.0) {
            throw std::invalid_argument(
                "strong-search vertex weights must be finite and "
                "nonnegative");
        }
    }
    if (construction.edge_metadata.size() !=
            construction.graph.edge_count() ||
        construction.vertex_mapping.size() !=
            construction.graph.vertex_count() ||
        construction.internal_potential.size() !=
            construction.graph.vertex_count()) {
        throw std::invalid_argument(
            "the strong layered construction has inconsistent metadata");
    }

    const std::size_t layered_n = construction.graph.vertex_count();
    std::vector<long double> balanced_weight(layered_n, 0.0L);
    long double total_weight = 0.0L;
    for (Vertex vertex = 0; vertex < layered_n; ++vertex) {
        const double base =
            vertex_weight[construction.vertex_mapping[vertex]
                              .original_vertex];
        balanced_weight[vertex] = static_cast<long double>(base);
        total_weight += static_cast<long double>(base);
    }

    if (!construction.real_negative_vertices.empty()) {
        if (construction.graph.edge_count() == 0) {
            throw std::logic_error(
                "a strong layered graph with negative connectors has no "
                "edges");
        }
        const long double denominator =
            2.0L * static_cast<long double>(
                       construction.graph.edge_count());
        for (Vertex vertex = 0; vertex < layered_n; ++vertex) {
            const std::size_t degree =
                construction.graph.outgoing_edges(vertex).size() +
                construction.graph.incoming_edges(vertex).size();
            balanced_weight[vertex] +=
                static_cast<long double>(degree) * total_weight /
                denominator;
        }
    }

    std::vector<StrongMultiHopSearchResult> results;
    results.reserve(construction.real_negative_vertices.size());
    DijkstraFrontier forward_frontier(construction, false);
    DijkstraFrontier backward_frontier(construction, true);
    for (const Vertex negative_vertex :
         construction.real_negative_vertices) {
        if (!construction.negative_tail[negative_vertex].has_value() ||
            !construction.negative_head[negative_vertex].has_value() ||
            !construction.connector_edge[negative_vertex].has_value() ||
            !construction.real_negative_input_edge[negative_vertex]
                 .has_value()) {
            throw std::logic_error(
                "a strong negative connector is missing its mapping");
        }
        const Vertex tail = *construction.negative_tail[negative_vertex];
        const Vertex head = *construction.negative_head[negative_vertex];
        const EdgeId connector =
            *construction.connector_edge[negative_vertex];
        if (!construction.edge_metadata[connector].frozen_negative) {
            throw std::logic_error(
                "a strong connector is not marked frozen-negative");
        }
        const Edge& negative = construction.graph.edge(connector);

        PairedDijkstraResult paired = run_balanced_paired_dijkstra(
            forward_frontier, backward_frontier, tail, head,
            negative.weight, balanced_weight);
        const double layered_delta = paired.delta;

        StrongMultiHopSearchResult result;
        result.negative_vertex = negative_vertex;
        result.original_negative_edge =
            *construction.real_negative_input_edge[negative_vertex];
        result.layered_tail = tail;
        result.layered_head = head;
        result.layered_negative_edge = connector;
        result.layered_delta = layered_delta;
        if (std::isinf(layered_delta)) {
            result.delta = layered_delta;
        } else {
            result.delta = checked_weight(
                static_cast<long double>(layered_delta) +
                    static_cast<long double>(
                        construction.internal_potential[tail]),
                "the projected strong-search Delta is outside the finite "
                "double range");
        }
        result.queue_pops = paired.queue_pops;
        result.edge_scans = paired.edge_scans;
        for (const Vertex vertex : backward_frontier.processed()) {
            const double distance =
                backward_frontier.finalized_distance(vertex);
            if (distance < layered_delta) {
                result.layered_in.push_back(vertex);
                result.layered_in_distance.push_back(
                    StrongMultiHopSearchResult::LayeredDistanceLabel{
                        vertex, distance});
            }
        }
        for (const Vertex vertex : forward_frontier.processed()) {
            const double nonnegative_distance =
                forward_frontier.finalized_distance(vertex);
            const long double distance =
                static_cast<long double>(negative.weight) +
                static_cast<long double>(nonnegative_distance);
            if (std::isfinite(distance) && distance <
                    -static_cast<long double>(layered_delta)) {
                result.layered_out.push_back(vertex);
                result.layered_out_distance.push_back(
                    StrongMultiHopSearchResult::LayeredDistanceLabel{
                        vertex,
                        checked_weight(
                            distance,
                            "a strong forward-search distance is outside "
                            "the finite double range")});
            }
        }

        result.in.reserve(result.layered_in.size());
        for (const Vertex vertex : result.layered_in) {
            result.in.push_back(
                construction.vertex_mapping[vertex].original_vertex);
        }
        std::sort(result.in.begin(), result.in.end());
        result.in.erase(std::unique(result.in.begin(), result.in.end()),
                        result.in.end());
        result.out.reserve(result.layered_out.size());
        for (const Vertex vertex : result.layered_out) {
            result.out.push_back(
                construction.vertex_mapping[vertex].original_vertex);
        }
        std::sort(result.out.begin(), result.out.end());
        result.out.erase(std::unique(result.out.begin(), result.out.end()),
                         result.out.end());
        results.push_back(std::move(result));
    }
    return results;
}

}  // namespace albf
