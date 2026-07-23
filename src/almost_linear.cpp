#include "albf/almost_linear.hpp"

#include "albf/hybrid.hpp"
#include "albf/invariant.hpp"
#include "albf/layered.hpp"
#include "albf/runtime_proof_checks.hpp"
#include "albf/theorem_adapter.hpp"
#include "albf/theorem_graph.hpp"
#include "albf/theorem_normalize.hpp"
#include "albf/theorem_potential.hpp"
#include "albf/theorem_shortcuts.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <functional>
#include <limits>
#include <optional>
#include <queue>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace albf {
namespace {

constexpr double infinity = std::numeric_limits<double>::infinity();

[[nodiscard]] std::uint64_t entropy_seed() {
    std::random_device source;
    std::uint64_t seed = 0;
    for (unsigned int part = 0; part < 4; ++part) {
        seed ^= static_cast<std::uint64_t>(source())
                << (part * 16U);
        seed = (seed << 17U) | (seed >> 47U);
        seed *= UINT64_C(0x9e3779b97f4a7c15);
    }
    // Keep zero as the API's entropy sentinel rather than as an observed run
    // seed, including on implementations with a deterministic random_device.
    return seed == 0 ? UINT64_C(0xd1b54a32d192ed03) : seed;
}

struct ReachableProjection {
    DirectedGraph graph;
    Vertex source = 0;
    std::vector<Vertex> local_to_input;
    std::vector<std::optional<Vertex>> input_to_local;
};

struct HistoryCounters {
    std::vector<std::size_t> forward;
    std::vector<std::size_t> backward;
};

struct ConservativeVertexWeights {
    std::vector<double> value;
    double total = 0.0;
    double normalization_divisor = 1.0;
};

struct StrongComponents {
    std::vector<std::size_t> component_of;
    std::vector<std::vector<Vertex>> vertices;
    std::vector<std::vector<EdgeId>> internal_edges;
    std::vector<std::vector<std::size_t>> outgoing_components;
};

[[nodiscard]] std::size_t saturating_add(std::size_t left,
                                         std::size_t right,
                                         bool& overflow) {
    if (right > std::numeric_limits<std::size_t>::max() - left) {
        overflow = true;
        return std::numeric_limits<std::size_t>::max();
    }
    return left + right;
}

[[nodiscard, maybe_unused]] std::size_t saturating_multiply(
    std::size_t left, std::size_t right, bool& overflow) {
    if (left != 0 &&
        right > std::numeric_limits<std::size_t>::max() / left) {
        overflow = true;
        return std::numeric_limits<std::size_t>::max();
    }
    return left * right;
}

void saturating_increment(std::size_t& value) {
    if (value != std::numeric_limits<std::size_t>::max()) {
        ++value;
    }
}

[[nodiscard]] ReachableProjection restrict_to_source_reachable(
    const DirectedGraph& input, Vertex source) {
    if (source >= input.vertex_count()) {
        throw std::out_of_range("source vertex is outside the graph");
    }

    std::vector<bool> reachable(input.vertex_count(), false);
    std::queue<Vertex> work;
    reachable[source] = true;
    work.push(source);
    while (!work.empty()) {
        const Vertex vertex = work.front();
        work.pop();
        for (const EdgeId id : input.outgoing_edges(vertex)) {
            const Vertex next = input.edge(id).to;
            if (!reachable[next]) {
                reachable[next] = true;
                work.push(next);
            }
        }
    }

    std::vector<Vertex> local_to_input;
    std::vector<std::optional<Vertex>> input_to_local(input.vertex_count());
    local_to_input.reserve(input.vertex_count());
    for (Vertex vertex = 0; vertex < input.vertex_count(); ++vertex) {
        if (!reachable[vertex]) {
            continue;
        }
        input_to_local[vertex] = local_to_input.size();
        local_to_input.push_back(vertex);
    }

    DirectedGraph graph(local_to_input.size());
    graph.reserve_edges(input.edge_count());
    for (const Edge& edge : input.edges()) {
        if (!reachable[edge.from] || !reachable[edge.to]) {
            continue;
        }
        graph.add_edge(*input_to_local[edge.from],
                       *input_to_local[edge.to], edge.weight);
    }

    return ReachableProjection{
        std::move(graph), *input_to_local[source],
        std::move(local_to_input), std::move(input_to_local)};
}

// Iterative Kosaraju decomposition.  Besides avoiding a native-stack bound,
// retaining the internal-edge buckets lets the cycle classifier build all of
// its induced candidate graphs in total O(m+n) time.
[[nodiscard]] StrongComponents strongly_connected_components(
    const DirectedGraph& graph) {
    const std::size_t n = graph.vertex_count();
    std::vector<bool> visited(n, false);
    std::vector<Vertex> finish_order;
    finish_order.reserve(n);

    struct DfsFrame {
        Vertex vertex = 0;
        std::size_t next_edge = 0;
    };
    std::vector<DfsFrame> dfs;
    for (Vertex start = 0; start < n; ++start) {
        if (visited[start]) {
            continue;
        }
        visited[start] = true;
        dfs.push_back(DfsFrame{start, 0});
        while (!dfs.empty()) {
            DfsFrame& frame = dfs.back();
            const std::vector<EdgeId>& outgoing =
                graph.outgoing_edges(frame.vertex);
            if (frame.next_edge == outgoing.size()) {
                finish_order.push_back(frame.vertex);
                dfs.pop_back();
                continue;
            }
            const Vertex next = graph.edge(outgoing[frame.next_edge++]).to;
            if (!visited[next]) {
                visited[next] = true;
                dfs.push_back(DfsFrame{next, 0});
            }
        }
    }

    const std::size_t no_component =
        std::numeric_limits<std::size_t>::max();
    StrongComponents result;
    result.component_of.assign(n, no_component);
    std::vector<Vertex> work;
    for (auto order = finish_order.rbegin(); order != finish_order.rend();
         ++order) {
        if (result.component_of[*order] != no_component) {
            continue;
        }
        const std::size_t component = result.vertices.size();
        result.vertices.emplace_back();
        result.component_of[*order] = component;
        work.push_back(*order);
        while (!work.empty()) {
            const Vertex vertex = work.back();
            work.pop_back();
            result.vertices.back().push_back(vertex);
            for (const EdgeId id : graph.incoming_edges(vertex)) {
                const Vertex next = graph.edge(id).from;
                if (result.component_of[next] == no_component) {
                    result.component_of[next] = component;
                    work.push_back(next);
                }
            }
        }
    }

    result.internal_edges.resize(result.vertices.size());
    result.outgoing_components.resize(result.vertices.size());
    for (EdgeId id = 0; id < graph.edge_count(); ++id) {
        const Edge& edge = graph.edge(id);
        const std::size_t from = result.component_of[edge.from];
        const std::size_t to = result.component_of[edge.to];
        if (from == to) {
            result.internal_edges[from].push_back(id);
        } else {
            result.outgoing_components[from].push_back(to);
        }
    }
    return result;
}

[[nodiscard]] std::vector<TheoremEdgeId> current_real_negative_edges(
    const TheoremGraph& graph) {
    std::vector<TheoremEdgeId> result;
    std::vector<bool> seen_tail(graph.vertex_count(), false);
    for (const TheoremEdgeId id :
         graph.active_edge_ids(TheoremGraphViewKind::Search)) {
        const TheoremEdgeRecord& edge = graph.edge(id);
        if (edge.role != TheoremEdgeRole::Real ||
            !edge.is_negative_hop()) {
            continue;
        }
        if (seen_tail[edge.from]) {
            throw std::logic_error(
                "a theorem instance has two real negative hops at one tail");
        }
        seen_tail[edge.from] = true;
        result.push_back(id);
    }
    return result;
}

[[nodiscard]] std::size_t maximum_steiner_level(
    const TheoremGraph& graph) {
    std::size_t result = 0;
    for (TheoremVertexId vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        result = std::max(result, graph.vertex(vertex).steiner_level);
    }
    return result;
}

[[nodiscard]] bool close_distance(double left, double right) {
    if (left == right) {
        return true;
    }
    if constexpr (runtime_proof_checks_enabled) {
        return false;
    }
    if (!std::isfinite(left) || !std::isfinite(right)) {
        return false;
    }
    const double scale = std::max({1.0, std::abs(left), std::abs(right)});
    return std::abs(left - right) <=
           256.0 * std::numeric_limits<double>::epsilon() * scale;
}

[[nodiscard]] double checked_distance_add(double left, double right,
                                          const char* what) {
    const long double value = static_cast<long double>(left) +
                              static_cast<long double>(right);
    const long double limit =
        static_cast<long double>(std::numeric_limits<double>::max());
    if (!std::isfinite(value) || value > limit || value < -limit) {
        throw std::overflow_error(what);
    }
    return static_cast<double>(value);
}

[[noreturn]] void proof_failure(const std::string& message) {
    throw RuntimeProofCheckError("runtime proof check failed: " + message);
}

void proof_check_exact_value(double value, const char* context) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)value;
        (void)context;
        return;
    }
    constexpr double exact_integer_limit = 4503599627370496.0;  // 2^52
    if (!std::isfinite(value) || std::trunc(value) != value ||
        std::abs(value) > exact_integer_limit) {
        proof_failure(
            std::string(context) +
            " is not an exactly audited integer in [-2^52,2^52]");
    }
}

void proof_check_exact_graph(const DirectedGraph& graph,
                             RuntimeProofCheckStats& stats,
                             const char* context) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)graph;
        (void)stats;
        (void)context;
        return;
    }
    long double maximum = 0.0L;
    for (const Edge& edge : graph.edges()) {
        proof_check_exact_value(edge.weight, context);
        maximum = std::max(
            maximum, std::abs(static_cast<long double>(edge.weight)));
    }
    constexpr long double exact_integer_limit = 4503599627370496.0L;
    if (maximum *
            static_cast<long double>(
                std::max<std::size_t>(graph.vertex_count(), 1)) >
        exact_integer_limit) {
        proof_failure(
            std::string(context) +
            " can produce a simple-path sum outside the exact binary64 "
            "integer range");
    }
    ++stats.exact_arithmetic_checks;
}

void proof_check_exact_graph(const TheoremGraph& graph,
                             RuntimeProofCheckStats& stats,
                             const char* context) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)graph;
        (void)stats;
        (void)context;
        return;
    }
    long double maximum = 0.0L;
    for (TheoremEdgeId id = 0; id < graph.edge_count(); ++id) {
        const double weight = graph.edge(id).weight;
        proof_check_exact_value(weight, context);
        maximum = std::max(
            maximum, std::abs(static_cast<long double>(weight)));
    }
    constexpr long double exact_integer_limit = 4503599627370496.0L;
    if (maximum *
            static_cast<long double>(
                std::max<std::size_t>(graph.vertex_count(), 1)) >
        exact_integer_limit) {
        proof_failure(
            std::string(context) +
            " can produce a simple-path sum outside the exact binary64 "
            "integer range");
    }
    ++stats.exact_arithmetic_checks;
}

void proof_check_exact_potential(const std::vector<double>& potential,
                                 RuntimeProofCheckStats& stats) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)potential;
        (void)stats;
        return;
    }
    for (const double value : potential) {
        proof_check_exact_value(value, "a projected potential label");
    }
    ++stats.exact_arithmetic_checks;
    ++stats.potential_checks;
}

void proof_check_exact_seeds(
    const std::vector<DistanceSeed>& seeds,
    RuntimeProofCheckStats& stats, const char* context) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)seeds;
        (void)stats;
        (void)context;
        return;
    }
    for (const DistanceSeed& seed : seeds) {
        proof_check_exact_value(seed.distance, context);
    }
    ++stats.exact_arithmetic_checks;
}

void proof_check_exact_labels(
    const std::vector<double>& labels,
    RuntimeProofCheckStats& stats, const char* context,
    bool allow_infinite) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)labels;
        (void)stats;
        (void)context;
        (void)allow_infinite;
        return;
    }
    for (const double value : labels) {
        if (allow_infinite && std::isinf(value)) {
            continue;
        }
        proof_check_exact_value(value, context);
    }
    ++stats.exact_arithmetic_checks;
}

[[maybe_unused]] void proof_validate_state(
    const TheoremGraph& graph,
    const MaintainInvariant& invariant,
    RuntimeProofCheckStats& stats) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)graph;
        (void)invariant;
        (void)stats;
        return;
    }
    TheoremValidationOptions options;
    options.absolute_weight_tolerance = 0.0;
    options.relative_weight_tolerance = 0.0;
    try {
        graph.validate(options).throw_if_invalid();
        invariant.validate_or_throw();
    } catch (const RuntimeProofCheckError&) {
        throw;
    } catch (const std::exception& error) {
        proof_failure(error.what());
    }
    proof_check_exact_graph(graph, stats, "a theorem graph edge weight");
    ++stats.structural_checks;
}

[[maybe_unused]] void proof_require_same_result(
    const SsspResult& actual,
    const SsspResult& expected,
    const char* context) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)actual;
        (void)expected;
        (void)context;
        return;
    }
    if (actual.status != expected.status ||
        actual.distance.size() != expected.distance.size() ||
        actual.affected_by_negative_cycle !=
            expected.affected_by_negative_cycle) {
        proof_failure(std::string(context) +
                      " disagrees with the exact reference classification");
    }
    for (Vertex vertex = 0; vertex < actual.distance.size(); ++vertex) {
        if (actual.distance[vertex] != expected.distance[vertex]) {
            proof_failure(
                std::string(context) +
                " disagrees with the exact reference distance at vertex " +
                std::to_string(vertex));
        }
    }
}

[[maybe_unused]] void proof_validate_predecessor_certificate(
    const DirectedGraph& graph, Vertex source,
    const SsspResult& result) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)graph;
        (void)source;
        (void)result;
        return;
    }
    const std::size_t n = graph.vertex_count();
    if (source >= n || result.distance.size() != n ||
        result.predecessor.size() != n ||
        result.affected_by_negative_cycle.size() != n) {
        proof_failure(
            "the final predecessor certificate has inconsistent dimensions");
    }

    for (Vertex vertex = 0; vertex < n; ++vertex) {
        const bool affected =
            result.affected_by_negative_cycle[vertex];
        const bool reachable = std::isfinite(result.distance[vertex]);
        if (affected || !reachable || vertex == source) {
            if (result.predecessor[vertex].has_value()) {
                proof_failure(
                    "the final predecessor certificate assigns an invalid "
                    "predecessor at vertex " +
                    std::to_string(vertex));
            }
            continue;
        }
        if (!result.predecessor[vertex].has_value() ||
            *result.predecessor[vertex] >= n) {
            proof_failure(
                "the final predecessor certificate omits reachable vertex " +
                std::to_string(vertex));
        }
        const Vertex predecessor = *result.predecessor[vertex];
        bool witnessed = false;
        for (const EdgeId id : graph.outgoing_edges(predecessor)) {
            const Edge& edge = graph.edge(id);
            if (edge.to != vertex ||
                !std::isfinite(result.distance[predecessor])) {
                continue;
            }
            witnessed =
                witnessed ||
                checked_distance_add(
                    result.distance[predecessor], edge.weight,
                    "a predecessor certificate distance overflowed") ==
                    result.distance[vertex];
        }
        if (!witnessed) {
            proof_failure(
                "the final predecessor certificate has a non-tight edge at "
                "vertex " +
                std::to_string(vertex));
        }
    }

    for (Vertex vertex = 0; vertex < n; ++vertex) {
        if (!std::isfinite(result.distance[vertex]) ||
            result.affected_by_negative_cycle[vertex]) {
            continue;
        }
        Vertex current = vertex;
        std::size_t steps = 0;
        while (current != source &&
               result.predecessor[current].has_value() &&
               steps < n) {
            current = *result.predecessor[current];
            ++steps;
        }
        if (current != source) {
            proof_failure(
                "the final predecessor certificate does not lead to the "
                "source from vertex " +
                std::to_string(vertex));
        }
    }
}

using ProofDistanceTable = std::vector<std::vector<double>>;

[[nodiscard]] std::vector<double> proof_frozen_hop_distances(
    const TheoremGraph& graph, TheoremVertexId source,
    std::size_t hop_bound,
    TheoremGraphViewKind view =
        TheoremGraphViewKind::RealObjective,
    bool reverse = false) {
    const std::size_t n = graph.vertex_count();
    if (source >= n) {
        proof_failure("an all-pairs hop source is outside the graph");
    }
    using Entry = std::pair<double, TheoremVertexId>;
    std::vector<double> distance(n, infinity);
    distance[source] = 0.0;

    const auto close_nonnegative = [&](std::vector<double>& labels) {
        std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>>
            queue;
        for (TheoremVertexId vertex = 0; vertex < n; ++vertex) {
            if (std::isfinite(labels[vertex])) {
                queue.emplace(labels[vertex], vertex);
            }
        }
        while (!queue.empty()) {
            const auto [current, vertex] = queue.top();
            queue.pop();
            if (current != labels[vertex]) {
                continue;
            }
            const std::vector<TheoremEdgeId> adjacency =
                reverse ? graph.active_incoming_edges(vertex, view)
                        : graph.active_outgoing_edges(vertex, view);
            for (const TheoremEdgeId id : adjacency) {
                const TheoremEdgeRecord& edge = graph.edge(id);
                if (edge.is_negative_hop()) {
                    continue;
                }
                if (edge.weight < 0.0) {
                    proof_failure(
                        "a non-frozen objective edge is negative during "
                        "the hop audit");
                }
                const double candidate = checked_distance_add(
                    current, edge.weight,
                    "a runtime proof hop distance overflowed");
                const TheoremVertexId next =
                    reverse ? edge.from : edge.to;
                if (candidate < labels[next]) {
                    labels[next] = candidate;
                    queue.emplace(candidate, next);
                }
            }
        }
    };

    close_nonnegative(distance);
    const std::vector<TheoremEdgeId> objective_edges =
        graph.active_edge_ids(view);
    for (std::size_t hop = 0; hop < hop_bound; ++hop) {
        const std::vector<double> previous = distance;
        for (const TheoremEdgeId id : objective_edges) {
            const TheoremEdgeRecord& edge = graph.edge(id);
            const TheoremVertexId from =
                reverse ? edge.to : edge.from;
            const TheoremVertexId to =
                reverse ? edge.from : edge.to;
            if (!edge.is_negative_hop() ||
                !std::isfinite(previous[from])) {
                continue;
            }
            const double candidate = checked_distance_add(
                previous[from], edge.weight,
                "a runtime proof hop distance overflowed");
            if (candidate < distance[to]) {
                distance[to] = candidate;
            }
        }
        close_nonnegative(distance);
    }
    return distance;
}

[[nodiscard]] ProofDistanceTable proof_all_pairs_frozen_hop_distances(
    const TheoremGraph& graph, std::size_t hop_bound,
    std::size_t restricted_vertices = 0,
    TheoremGraphViewKind view =
        TheoremGraphViewKind::RealObjective) {
    const std::size_t source_count =
        restricted_vertices == 0 ? graph.vertex_count()
                                 : restricted_vertices;
    ProofDistanceTable result;
    result.reserve(source_count);
    for (TheoremVertexId source = 0; source < source_count; ++source) {
        result.push_back(
            proof_frozen_hop_distances(
                graph, source, hop_bound, view));
    }
    return result;
}

[[maybe_unused]] void proof_verify_hop_bound_is_exact(
    const ProofDistanceTable& bounded,
    const DirectedGraph& objective) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)bounded;
        (void)objective;
        return;
    }
    const std::size_t n = objective.vertex_count();
    if (bounded.size() != n) {
        proof_failure(
            "an all-pairs pre-shortcut hop table has the wrong size");
    }
    for (Vertex source = 0; source < n; ++source) {
        const SsspResult exact =
            hybrid_bellman_ford(objective, source);
        if (exact.has_reachable_negative_cycle()) {
            proof_failure(
                "a cycle-free hop-bound audit encountered a negative cycle");
        }
        if (bounded[source].size() != n) {
            proof_failure(
                "an all-pairs pre-shortcut hop row has the wrong size");
        }
        for (Vertex target = 0; target < n; ++target) {
            if (bounded[source][target] != exact.distance[target]) {
                proof_failure(
                    "the claimed pre-shortcut hop bound is not exact for "
                    "pair (" +
                    std::to_string(source) + "," +
                    std::to_string(target) + ")");
            }
        }
    }
}

[[maybe_unused]] void proof_verify_hop_reduction(
    const ProofDistanceTable& before,
    const TheoremGraph& after,
    std::size_t hop_bound_after,
    RuntimeProofCheckStats& stats) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)before;
        (void)after;
        (void)hop_bound_after;
        (void)stats;
        return;
    }
    const std::size_t old_vertices = before.size();
    const ProofDistanceTable reduced =
        proof_all_pairs_frozen_hop_distances(
            after, hop_bound_after, old_vertices);
    for (TheoremVertexId source = 0; source < old_vertices; ++source) {
        if (before[source].size() < old_vertices ||
            reduced[source].size() < old_vertices) {
            proof_failure("an all-pairs hop table has inconsistent size");
        }
        for (TheoremVertexId target = 0; target < old_vertices; ++target) {
            if (reduced[source][target] !=
                before[source][target]) {
                proof_failure(
                    "Claim 4.10/Lemma 4.12 distance-preserving hop "
                    "reduction failed for pair (" +
                    std::to_string(source) + "," +
                    std::to_string(target) + ")");
            }
        }
    }
    ++stats.hop_reduction_checks;
}

void proof_verify_sample_is_fixed(
    const TheoremGraph& graph,
    const std::vector<TheoremVertexId>& sampled,
    std::size_t hop_bound,
    const std::vector<double>& potential,
    RuntimeProofCheckStats& stats) {
    if constexpr (!runtime_proof_checks_enabled) {
        (void)graph;
        (void)sampled;
        (void)hop_bound;
        (void)potential;
        (void)stats;
        return;
    }
    if (potential.size() != graph.vertex_count()) {
        proof_failure("the Lemma 4.2 potential has the wrong dimension");
    }
    for (const TheoremVertexId center : sampled) {
        if (center >= graph.vertex_count()) {
            proof_failure("the Lemma 4.2 sample contains an invalid center");
        }
        const std::vector<double> from_center =
            proof_frozen_hop_distances(
                graph, center, hop_bound,
                TheoremGraphViewKind::Search);
        const std::vector<double> to_center =
            proof_frozen_hop_distances(
                graph, center, hop_bound,
                TheoremGraphViewKind::Search, true);
        long double minimum_to = infinity;
        long double minimum_from = infinity;
        for (TheoremVertexId vertex = 0;
             vertex < graph.vertex_count(); ++vertex) {
            if (std::isfinite(to_center[vertex])) {
                minimum_to = std::min(
                    minimum_to,
                    static_cast<long double>(to_center[vertex]) +
                        static_cast<long double>(potential[vertex]) -
                        static_cast<long double>(potential[center]));
            }
            if (std::isfinite(from_center[vertex])) {
                minimum_from = std::min(
                    minimum_from,
                    static_cast<long double>(from_center[vertex]) +
                        static_cast<long double>(potential[center]) -
                        static_cast<long double>(potential[vertex]));
            }
        }
        if (minimum_to + minimum_from < 0.0L) {
            proof_failure(
                "Lemma 4.2 fixes-U inequality failed for sampled "
                "center " +
                std::to_string(center));
        }
    }
    ++stats.potential_checks;
}

void accumulate_maintenance_stats(
    MaintainInvariantStats& total,
    const MaintainInvariantStats& increment) {
    total.repaired_occurrences += increment.repaired_occurrences;
    total.inserted_tree_nodes += increment.inserted_tree_nodes;
    total.pruned_tree_nodes += increment.pruned_tree_nodes;
    total.created_boundary_edges += increment.created_boundary_edges;
    total.retired_boundary_edges += increment.retired_boundary_edges;
    total.replacement_dag_arcs_examined +=
        increment.replacement_dag_arcs_examined;
}

[[nodiscard]] bool potential_is_exactly_maintainable(
    const TheoremGraph& graph, const std::vector<double>& potential) {
    if (potential.size() != graph.vertex_count()) {
        return false;
    }
    for (const double value : potential) {
        if (!std::isfinite(value)) {
            return false;
        }
    }
    for (const TheoremEdgeId id :
         graph.active_edge_ids(TheoremGraphViewKind::Potential)) {
        const TheoremEdgeRecord& edge = graph.edge(id);
        if (edge.weight < 0.0) {
            continue;
        }
        const long double reduced =
            static_cast<long double>(edge.weight) +
            static_cast<long double>(potential[edge.from]) -
            static_cast<long double>(potential[edge.to]);
        if (!(reduced >= 0.0L)) {
            return false;
        }
    }
    return true;
}

void rebuild_predecessors(const DirectedGraph& baseline,
                          const std::vector<DistanceSeed>& baseline_seeds,
                          SsspResult& result) {
    const std::size_t n = baseline.vertex_count();
    if (result.distance.size() != n ||
        result.affected_by_negative_cycle.size() != n) {
        throw std::logic_error(
            "cannot rebuild predecessors for mismatched baseline labels");
    }
    result.predecessor.assign(n, std::nullopt);

    std::vector<double> seed_label(n, infinity);
    for (const DistanceSeed& seed : baseline_seeds) {
        if (seed.vertex >= n || !std::isfinite(seed.distance)) {
            throw std::invalid_argument("baseline seed is malformed");
        }
        seed_label[seed.vertex] =
            std::min(seed_label[seed.vertex], seed.distance);
    }

    std::vector<bool> reached(n, false);
    std::queue<Vertex> work;
    for (Vertex vertex = 0; vertex < n; ++vertex) {
        if (!result.affected_by_negative_cycle[vertex] &&
            std::isfinite(result.distance[vertex]) &&
            close_distance(result.distance[vertex], seed_label[vertex])) {
            reached[vertex] = true;
            work.push(vertex);
        }
    }

    while (!work.empty()) {
        const Vertex from = work.front();
        work.pop();
        for (const EdgeId id : baseline.outgoing_edges(from)) {
            const Edge& edge = baseline.edge(id);
            if (reached[edge.to] ||
                result.affected_by_negative_cycle[edge.to] ||
                !std::isfinite(result.distance[edge.to])) {
                continue;
            }
            const double candidate = result.distance[from] + edge.weight;
            if (close_distance(candidate, result.distance[edge.to])) {
                reached[edge.to] = true;
                result.predecessor[edge.to] = from;
                work.push(edge.to);
            }
        }
    }
}

[[nodiscard]] HistoryCounters inherit_history(
    const TheoremGraph& child, const HistoryCounters& parent,
    const std::vector<TheoremVertexId>& child_to_parent) {
    if (parent.forward.size() != parent.backward.size() ||
        child_to_parent.size() != child.vertex_count()) {
        throw std::invalid_argument(
            "recursive history mapping has inconsistent dimensions");
    }
    HistoryCounters result;
    result.forward.resize(child.vertex_count(), 0);
    result.backward.resize(child.vertex_count(), 0);
    for (TheoremVertexId vertex = 0; vertex < child.vertex_count(); ++vertex) {
        const TheoremVertexId parent_vertex = child_to_parent[vertex];
        if (parent_vertex >= parent.forward.size()) {
            throw std::logic_error(
                "recursive child vertex " + std::to_string(vertex) +
                " maps to parent " + std::to_string(parent_vertex) +
                " outside history size " +
                std::to_string(parent.forward.size()));
        }
        result.forward[vertex] = parent.forward[parent_vertex];
        result.backward[vertex] = parent.backward[parent_vertex];
    }
    return result;
}

[[nodiscard]] ConservativeVertexWeights conservative_vertex_weights(
    const TheoremGraph& graph, const HistoryCounters& history,
    std::size_t initial_edge_count, const TheoremParameters& parameters) {
    const std::size_t n = graph.vertex_count();
    if (history.forward.size() != n || history.backward.size() != n) {
        throw std::logic_error("shortcut history has the wrong size");
    }

    std::vector<long double> raw(n, 0.0L);
    std::vector<std::size_t> degree(n, 0);
    for (const TheoremEdgeId id :
         graph.active_edge_ids(TheoremGraphViewKind::Search)) {
        const TheoremEdgeRecord& edge = graph.edge(id);
        if (graph.vertex(edge.from).steiner_level != 0 ||
            graph.vertex(edge.to).steiner_level != 0) {
            continue;
        }
        saturating_increment(degree[edge.from]);
        saturating_increment(degree[edge.to]);
        raw[edge.from] +=
            static_cast<long double>(history.backward[edge.to]);
        raw[edge.to] +=
            static_cast<long double>(history.forward[edge.from]);
    }

    const long double count_n = static_cast<long double>(
        std::max<std::size_t>(n, 1));
    const long double h = static_cast<long double>(parameters.h);
    const long double b = static_cast<long double>(parameters.b);
    const long double base =
        (static_cast<long double>(initial_edge_count) * h * b +
         count_n * h * b * b) /
        count_n;

    // The paper hides a sufficiently large *fixed* exponent C in
    // h*log^(C+1)(n)*b.  The executable uses the explicit fixed choice stored
    // in TheoremParameters.  This matches the theorem's parameter shape but
    // cannot certify an omitted manuscript constant.
    const long double logarithm = std::max(
        1.0L,
        std::log2(static_cast<long double>(std::max<std::size_t>(n, 2))));
    const long double degree_coefficient =
        h * b *
        std::pow(logarithm,
                 static_cast<long double>(
                     parameters.lambda_log_exponent));
    long double maximum = 0.0L;
    for (TheoremVertexId vertex = 0; vertex < n; ++vertex) {
        if (graph.vertex(vertex).steiner_level != 0) {
            raw[vertex] = 0.0L;
            continue;
        }
        raw[vertex] += base + degree_coefficient *
                                  static_cast<long double>(degree[vertex]);
        maximum = std::max(maximum, raw[vertex]);
    }

    // Multiplying every lambda by one positive scalar leaves the balanced
    // scheduling choices unchanged.  Normalize only when double conversion
    // would otherwise overflow.
    const long double double_limit =
        static_cast<long double>(std::numeric_limits<double>::max()) / 4.0L;
    const long double divisor =
        maximum > double_limit ? maximum / double_limit : 1.0L;
    ConservativeVertexWeights result;
    result.value.resize(n, 0.0);
    result.normalization_divisor = static_cast<double>(divisor);
    long double total = 0.0L;
    for (TheoremVertexId vertex = 0; vertex < n; ++vertex) {
        const long double value = raw[vertex] / divisor;
        if (!std::isfinite(value) || value < 0.0L || value > double_limit) {
            throw std::overflow_error("paper vertex weight is not finite");
        }
        result.value[vertex] = static_cast<double>(value);
        total += value;
    }
    if (!std::isfinite(total) ||
        total > static_cast<long double>(
                    std::numeric_limits<double>::max())) {
        throw std::overflow_error(
            "paper total vertex weight is not finite");
    }
    result.total = static_cast<double>(total);
    return result;
}

[[nodiscard]] std::vector<TheoremEdgeId> replaced_negative_macros(
    const VersionedNormalizationResult& normalization) {
    std::vector<TheoremEdgeId> result;
    result.reserve(normalization.replaced_edge_count);
    for (const VersionedNegativeStar& star : normalization.stars) {
        result.insert(result.end(), star.replaced_edges.begin(),
                      star.replaced_edges.end());
    }
    return result;
}

class RecursiveSolver {
public:
    explicit RecursiveSolver(AlmostLinearOptions input_options)
        : options_(std::move(input_options)),
          random_seed_(options_.random_seed == 0 ? entropy_seed()
                                                 : options_.random_seed),
          rng_(random_seed_) {
        stats_.random_seed = random_seed_;
    }

    [[nodiscard]] AlmostLinearResult solve(const DirectedGraph& graph,
                                            Vertex source) {
        proof_check_exact_graph(
            graph, stats_.runtime_proof, "an input edge weight");
        const ReachableProjection projection =
            restrict_to_source_reachable(graph, source);
        stats_.top_level_parameters = instantiate_theorem_parameters(
            std::max<std::size_t>(projection.graph.vertex_count(), 1),
            options_.parameters);
        SsspResult local = classify_cycles_and_solve(
            projection.graph, projection.source);

        SsspResult result;
        result.status = local.status;
        result.distance.assign(graph.vertex_count(), infinity);
        result.predecessor.assign(graph.vertex_count(), std::nullopt);
        result.affected_by_negative_cycle.assign(graph.vertex_count(), false);
        for (Vertex local_vertex = 0;
             local_vertex < projection.local_to_input.size(); ++local_vertex) {
            const Vertex input_vertex =
                projection.local_to_input[local_vertex];
            result.distance[input_vertex] = local.distance[local_vertex];
            result.affected_by_negative_cycle[input_vertex] =
                local.affected_by_negative_cycle[local_vertex];
            if (local.predecessor[local_vertex].has_value()) {
                result.predecessor[input_vertex] =
                    projection.local_to_input[*local.predecessor[local_vertex]];
            }
        }
        result.predecessor[source].reset();
        if constexpr (runtime_proof_checks_enabled) {
            const SsspResult reference = bellman_ford(graph, source);
            proof_require_same_result(
                result, reference, "the final almost-linear result");
            proof_validate_predecessor_certificate(
                graph, source, result);
            ++stats_.runtime_proof.final_result_checks;
        }
        return AlmostLinearResult{std::move(result), std::move(stats_)};
    }

private:
    [[nodiscard]] SsspResult solve_theorem_instance(
        const DirectedGraph& graph, Vertex source) {
        TheoremGraph theorem = TheoremGraph::from_directed_graph(
            graph, random_seed_ ^ UINT64_C(0x6a09e667f3bcc909),
            runtime_proof_checks_enabled);
        HistoryCounters history;
        history.forward.assign(theorem.vertex_count(), 0);
        history.backward.assign(theorem.vertex_count(), 0);
        return solve_instance(std::move(theorem), {{source, 0.0}},
                              std::move(history), 0, {}, false);
    }

    [[nodiscard]] static SsspResult negative_cycle_report(
        std::size_t vertex_count) {
        SsspResult result;
        result.status = SsspStatus::reachable_negative_cycle;
        // Recursive Lemma 4.2 calls consume only the status.  The top-level
        // SCC wrapper, not this intentionally report-only value, constructs
        // the public exact per-vertex classification.
        result.distance.assign(vertex_count, infinity);
        result.predecessor.assign(vertex_count, std::nullopt);
        result.affected_by_negative_cycle.assign(vertex_count, false);
        return result;
    }

    [[nodiscard]] SsspResult classify_cycles_and_solve(
        const DirectedGraph& graph, Vertex source) {
        // In the overwhelmingly common cycle-free case the theorem solver's
        // successful labels are already the final answer.  Only a report-only
        // negative-cycle result needs the SCC classification pass below.
        SsspResult initial = solve_theorem_instance(graph, source);
        if (!initial.has_reachable_negative_cycle()) {
            return initial;
        }

        const StrongComponents components =
            strongly_connected_components(graph);
        const std::size_t component_count = components.vertices.size();
        std::vector<bool> negative_component(component_count, false);
        const std::size_t unmapped =
            std::numeric_limits<std::size_t>::max();
        std::vector<std::size_t> local_id(graph.vertex_count(), unmapped);

        // A negative cycle must lie wholly in an SCC containing a negative
        // internal edge.  Candidate SCCs are vertex- and edge-disjoint, so
        // all induced construction work and all theorem-solver input sizes
        // add rather than multiply.
        for (std::size_t component = 0; component < component_count;
             ++component) {
            bool has_negative_internal_edge = false;
            for (const EdgeId id : components.internal_edges[component]) {
                if (graph.edge(id).weight < 0.0) {
                    has_negative_internal_edge = true;
                    break;
                }
            }
            if (!has_negative_internal_edge) {
                continue;
            }

            const std::vector<Vertex>& vertices =
                components.vertices[component];
            DirectedGraph candidate(vertices.size());
            candidate.reserve_edges(
                components.internal_edges[component].size());
            for (std::size_t local = 0; local < vertices.size(); ++local) {
                local_id[vertices[local]] = local;
            }
            for (const EdgeId id : components.internal_edges[component]) {
                const Edge& edge = graph.edge(id);
                candidate.add_edge(local_id[edge.from], local_id[edge.to],
                                   edge.weight);
            }

            ++stats_.negative_cycle_scc_checks;
            const SsspResult report = solve_theorem_instance(candidate, 0);
            if (report.has_reachable_negative_cycle()) {
                negative_component[component] = true;
                ++stats_.negative_cycle_sccs_found;
            }
            for (const Vertex vertex : vertices) {
                local_id[vertex] = unmapped;
            }
        }

        // Close negative-cycle SCCs forward in the condensation DAG.  Every
        // vertex in a marked SCC is downstream of a reachable negative cycle,
        // and no unmarked SCC can be reached from one afterwards.
        std::queue<std::size_t> affected_queue;
        std::vector<bool> affected_component = negative_component;
        for (std::size_t component = 0; component < component_count;
             ++component) {
            if (affected_component[component]) {
                affected_queue.push(component);
            }
        }
        while (!affected_queue.empty()) {
            const std::size_t component = affected_queue.front();
            affected_queue.pop();
            for (const std::size_t next :
                 components.outgoing_components[component]) {
                if (!affected_component[next]) {
                    affected_component[next] = true;
                    affected_queue.push(next);
                }
            }
        }

        const bool has_negative_cycle =
            stats_.negative_cycle_sccs_found != 0;
        if (!has_negative_cycle) {
            throw std::logic_error(
                "SCC classification missed a reported negative cycle");
        }

        SsspResult result;
        result.status = SsspStatus::reachable_negative_cycle;
        result.distance.assign(graph.vertex_count(), infinity);
        result.predecessor.assign(graph.vertex_count(), std::nullopt);
        result.affected_by_negative_cycle.assign(graph.vertex_count(), false);

        std::vector<Vertex> clean_to_input;
        clean_to_input.reserve(graph.vertex_count());
        for (Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
            if (affected_component[components.component_of[vertex]]) {
                result.distance[vertex] = -infinity;
                result.affected_by_negative_cycle[vertex] = true;
            } else {
                local_id[vertex] = clean_to_input.size();
                clean_to_input.push_back(vertex);
            }
        }

        if (result.affected_by_negative_cycle[source]) {
            // The input was restricted to vertices reachable from source.  If
            // a negative cycle reaches source, source in turn reaches every
            // retained vertex, so the forward closure must contain them all.
            if (!clean_to_input.empty()) {
                throw std::logic_error(
                    "negative-cycle SCC closure left a reachable vertex clean");
            }
            return result;
        }

        DirectedGraph clean(clean_to_input.size());
        clean.reserve_edges(graph.edge_count());
        for (const Edge& edge : graph.edges()) {
            if (local_id[edge.from] == unmapped ||
                local_id[edge.to] == unmapped) {
                continue;
            }
            clean.add_edge(local_id[edge.from], local_id[edge.to],
                           edge.weight);
        }
        const SsspResult clean_result =
            solve_theorem_instance(clean, local_id[source]);
        if (clean_result.has_reachable_negative_cycle()) {
            throw std::logic_error(
                "cycle-free SCC remainder reported a negative cycle");
        }
        for (Vertex local = 0; local < clean_to_input.size(); ++local) {
            const Vertex input = clean_to_input[local];
            result.distance[input] = clean_result.distance[local];
            if (clean_result.predecessor[local].has_value()) {
                result.predecessor[input] =
                    clean_to_input[*clean_result.predecessor[local]];
            }
        }
        return result;
    }

    void update_peak(std::size_t instance, const TheoremGraph& graph) {
        AlmostLinearRecursionStats& record = stats_.instances[instance];
        record.peak_vertices =
            std::max(record.peak_vertices, graph.vertex_count());
        record.peak_edges = std::max(record.peak_edges, graph.edge_count());
        stats_.peak_vertices_in_one_instance = std::max(
            stats_.peak_vertices_in_one_instance, record.peak_vertices);
        stats_.peak_edges_in_one_instance =
            std::max(stats_.peak_edges_in_one_instance, record.peak_edges);
    }

    [[nodiscard]] SsspResult project_to_baseline(
        SsspResult current, const DirectedGraph& baseline,
        const std::vector<DistanceSeed>& baseline_seeds,
        const std::vector<double>& cumulative_potential) {
        const std::size_t n = baseline.vertex_count();
        if (current.distance.size() < n ||
            current.affected_by_negative_cycle.size() < n ||
            cumulative_potential.size() < n) {
            throw std::logic_error(
                "current solver result cannot be projected to its input");
        }
        current.distance.resize(n);
        current.predecessor.resize(n);
        current.affected_by_negative_cycle.resize(n);
        for (Vertex vertex = 0; vertex < n; ++vertex) {
            if (std::isfinite(current.distance[vertex])) {
                current.distance[vertex] = checked_distance_add(
                    current.distance[vertex], cumulative_potential[vertex],
                    "a recovered shortest-path distance is outside the "
                    "finite double range");
            }
        }
        proof_check_exact_labels(
            current.distance, stats_.runtime_proof,
            "a recovered recursive shortest-path label", true);
        rebuild_predecessors(baseline, baseline_seeds, current);
        return current;
    }

    [[nodiscard]] SsspResult solve_theorem_base_case(
        const TheoremGraph& graph, const std::vector<DistanceSeed>& seeds,
        const DirectedGraph& baseline,
        const std::vector<DistanceSeed>& baseline_seeds,
        const std::vector<double>& cumulative_potential) {
        SsspResult result = hybrid_bellman_ford(
            graph.real_objective_view().materialize(), seeds);
        return project_to_baseline(std::move(result), baseline,
                                   baseline_seeds, cumulative_potential);
    }

    [[nodiscard]] SsspResult final_two_hop(
        const TheoremGraph& graph, const std::vector<DistanceSeed>& seeds,
        const DirectedGraph& baseline,
        const std::vector<DistanceSeed>& baseline_seeds,
        const std::vector<double>& cumulative_potential) {
        const DirectedGraph objective =
            graph.real_objective_view().materialize();
        if constexpr (runtime_proof_checks_enabled) {
            for (Vertex source = 0; source < objective.vertex_count();
                 ++source) {
                const SsspResult exact =
                    hybrid_bellman_ford(objective, source);
                if (exact.has_reachable_negative_cycle()) {
                    continue;
                }
                const std::vector<double> bounded =
                    proof_frozen_hop_distances(graph, source, 2);
                if (bounded != exact.distance) {
                    proof_failure(
                        "the terminal two-hop claim disagrees with exact "
                        "all-pairs distances at source " +
                        std::to_string(source));
                }
            }
            ++stats_.runtime_proof.hop_reduction_checks;
        }
        HopBoundedResult two =
            hop_bounded_shortest_paths(objective, seeds, 2);
        const HopBoundedResult three =
            hop_bounded_shortest_paths(objective, seeds, 3);

        // Once the shortcut invariant certifies q <= 2, a strict third-hop
        // improvement is precisely the extra-relaxation certificate used by
        // the negative-hop Bellman--Ford primitive.  Seed every improved
        // vertex and close forward in the real objective: this marks exactly
        // the vertices downstream of a source-reachable negative cycle in
        // O(m+n), without restarting from an earlier exact computation.
        SsspResult result;
        result.distance = std::move(two.distance);
        result.predecessor = std::move(two.predecessor);
        result.affected_by_negative_cycle.assign(
            objective.vertex_count(), false);
        std::queue<Vertex> affected;
        for (Vertex vertex = 0; vertex < objective.vertex_count(); ++vertex) {
            if (three.distance[vertex] < result.distance[vertex]) {
                result.affected_by_negative_cycle[vertex] = true;
                affected.push(vertex);
            }
        }
        while (!affected.empty()) {
            const Vertex vertex = affected.front();
            affected.pop();
            for (const EdgeId edge_id : objective.outgoing_edges(vertex)) {
                const Vertex next = objective.edge(edge_id).to;
                if (result.affected_by_negative_cycle[next]) {
                    continue;
                }
                result.affected_by_negative_cycle[next] = true;
                affected.push(next);
            }
        }
        for (Vertex vertex = 0; vertex < objective.vertex_count(); ++vertex) {
            if (!result.affected_by_negative_cycle[vertex]) {
                continue;
            }
            result.status = SsspStatus::reachable_negative_cycle;
            result.distance[vertex] = -infinity;
            result.predecessor[vertex].reset();
        }
        return project_to_baseline(std::move(result), baseline,
                                   baseline_seeds, cumulative_potential);
    }

    [[nodiscard]] SsspResult solve_instance(
        TheoremGraph graph, std::vector<DistanceSeed> seeds,
        HistoryCounters history, std::size_t depth,
        std::vector<InvariantTreeSpec> initial_forest,
        bool pre_normalized) {
        const DirectedGraph baseline =
            graph.real_objective_view().materialize();
        const std::vector<DistanceSeed> baseline_seeds = seeds;
        const std::size_t baseline_n = graph.vertex_count();
        const std::size_t initial_edge_count = baseline.edge_count();
        if (seeds.empty()) {
            throw std::invalid_argument(
                "recursive theorem SSSP requires at least one seed");
        }
        for (const DistanceSeed& seed : seeds) {
            if (seed.vertex >= baseline_n || !std::isfinite(seed.distance)) {
                throw std::invalid_argument(
                    "recursive theorem SSSP seed is malformed");
            }
        }
        if (history.forward.size() != baseline_n ||
            history.backward.size() != baseline_n) {
            throw std::invalid_argument(
                "recursive theorem SSSP history has the wrong size");
        }

        const TheoremParameters parameters = instantiate_theorem_parameters(
            std::max<std::size_t>(baseline_n, 1), options_.parameters);
        const std::size_t instance = stats_.instances.size();
        stats_.instances.push_back(AlmostLinearRecursionStats{});
        AlmostLinearRecursionStats& initial_record = stats_.instances.back();
        initial_record.depth = depth;
        initial_record.input_vertices = baseline_n;
        initial_record.input_edges = initial_edge_count;
        initial_record.parameters = parameters;
        ++stats_.recursion_calls;
        stats_.maximum_recursion_depth =
            std::max(stats_.maximum_recursion_depth, depth);
        stats_.used_nonpaper_parameters =
            stats_.used_nonpaper_parameters ||
            !parameters.paper_parameterization;
        update_peak(instance, graph);
        proof_check_exact_graph(
            graph, stats_.runtime_proof,
            "a recursive theorem-instance edge weight");
        proof_check_exact_seeds(
            seeds, stats_.runtime_proof,
            "a recursive theorem-instance seed label");

        const bool full_validation =
            options_.validate_invariants ||
            runtime_proof_checks_enabled;
        // Proof builds validate completed phase boundaries explicitly and
        // report failed obligations with their dedicated exception type.
        MaintainInvariant invariant(
            graph, options_.validate_invariants &&
                       !runtime_proof_checks_enabled);
        VersionedNormalizationResult normalization;
        if (pre_normalized) {
            if (!graph.negative_hops_frozen()) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_failure(
                        "a recursive layered child lost its frozen hop "
                        "state");
                }
                throw std::logic_error(
                    "a recursive layered child lost its frozen hop state");
            }
            try {
                for (InvariantTreeSpec& spec : initial_forest) {
                    static_cast<void>(
                        invariant.insert_tree(std::move(spec)));
                }
            } catch (const std::logic_error& error) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_failure(error.what());
                } else {
                    throw;
                }
            }
        } else {
            normalization = normalize_current_negative_search_edges(graph);
            stats_.instances[instance].normalization_edges_replaced +=
                normalization.replaced_edge_count;
            try {
                invariant.register_stable_negative_macros(
                    replaced_negative_macros(normalization));
                static_cast<void>(invariant.maintain());
            } catch (const std::logic_error& error) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_failure(error.what());
                } else {
                    throw;
                }
            }
            graph.freeze_negative_hops();
        }
        if (full_validation) {
            if constexpr (runtime_proof_checks_enabled) {
                proof_validate_state(
                    graph, invariant, stats_.runtime_proof);
            } else {
                graph.validate().throw_if_invalid();
                invariant.validate_or_throw();
            }
        }
        update_peak(instance, graph);

        history.forward.resize(graph.vertex_count(), 0);
        history.backward.resize(graph.vertex_count(), 0);
        std::vector<double> cumulative_potential(graph.vertex_count(), 0.0);
        std::vector<TheoremEdgeId> negative =
            current_real_negative_edges(graph);
        stats_.instances[instance].initial_negative_vertices =
            negative.size();

        if (negative.size() <= parameters.base_negative_vertices) {
            if constexpr (runtime_proof_checks_enabled) {
                const DirectedGraph objective =
                    graph.real_objective_view().materialize();
                const SsspResult exact =
                    hybrid_bellman_ford(objective, seeds);
                if (!exact.has_reachable_negative_cycle()) {
                    const HopBoundedResult bounded =
                        hop_bounded_shortest_paths(
                            objective, seeds, negative.size());
                    if (bounded.distance != exact.distance) {
                        proof_failure(
                            "the theorem base-case k-hop primitive did not "
                            "reach the exact labels");
                    }
                    ++stats_.runtime_proof.bounded_base_checks;
                }
            }
            return solve_theorem_base_case(
                graph, seeds, baseline, baseline_seeds,
                cumulative_potential);
        }

        std::size_t hop_bound = negative.size();
        bool index_overflow = false;
        std::size_t next_steiner_level = saturating_add(
            maximum_steiner_level(graph), 1, index_overflow);
        if (index_overflow) {
            throw std::overflow_error(
                "the next Steiner level is not representable");
        }
        while (hop_bound > 2) {
            negative = current_real_negative_edges(graph);
            if (negative.size() <= 2) {
                return final_two_hop(graph, seeds, baseline,
                                     baseline_seeds,
                                     cumulative_potential);
            }
            RuntimeProofRoundCertificate proof_round;
            if constexpr (runtime_proof_checks_enabled) {
                proof_round.instance = instance;
                proof_round.depth = depth;
                proof_round.round =
                    stats_.instances[instance].shortcut_rounds;
                proof_round.vertices = graph.vertex_count();
                proof_round.initial_edges = initial_edge_count;
                proof_round.stable_edges_before = graph.edge_count();
                proof_round.hop_bound_before = hop_bound;
                proof_round.negative_vertices = negative.size();
            }
            std::vector<TheoremVertexId> sampled;
            sampled.reserve(negative.size());
            // Theorem 2.1 samples every negative vertex independently with
            // probability 1/b.  In particular, an empty sample is a valid
            // outcome; the recursive instance then has no sampled negative
            // connector.
            std::bernoulli_distribution select(
                1.0 / static_cast<double>(parameters.b));
            for (const TheoremEdgeId id : negative) {
                if (select(rng_)) {
                    sampled.push_back(graph.edge(id).from);
                }
            }
            stats_.instances[instance].sampled_negative_vertices +=
                sampled.size();
            if constexpr (runtime_proof_checks_enabled) {
                proof_round.sampled_negative_vertices = sampled.size();
            }

            index_overflow = false;
            const std::size_t potential_hop_bound =
                saturating_add(parameters.h, 1, index_overflow);
            if (index_overflow) {
                throw std::overflow_error(
                    "the recursive potential hop bound is not representable");
            }
            const std::vector<InvariantTreeSpec> forest_snapshot =
                invariant.snapshot_tree_specs();

            ++stats_.instances[instance].recursive_potential_calls;
            ++stats_.total_recursive_potential_calls;
            const HistoryCounters parent_history = history;
            const TheoremPotentialOracle oracle =
                [&](const TheoremGraph& child,
                    const std::vector<DistanceSeed>& child_seeds,
                    const std::vector<TheoremVertexId>& child_to_parent,
                    const std::vector<InvariantTreeSpec>&
                        child_initial_forest) {
                    HistoryCounters child_history = inherit_history(
                        child, parent_history, child_to_parent);
                    return solve_instance(child, child_seeds,
                                          std::move(child_history),
                                          depth + 1,
                                          child_initial_forest, true);
                };

            std::vector<double> potential;
            TheoremForestSignatureStats transfer_stats;
            {
                TheoremPotentialOptions potential_options;
                potential_options.apply_to_parent = false;
                potential_options.validate_structures =
                    full_validation;
                if constexpr (runtime_proof_checks_enabled) {
                    potential_options.tolerance = {0.0, 0.0};
                }
                potential_options.parent_invariant_forest =
                    &forest_snapshot;
                TheoremPotentialBridgeResult bridge =
                    compute_theorem_betweenness_potential(
                        graph, sampled, potential_hop_bound, oracle,
                        potential_options);
                if (bridge.has_negative_cycle()) {
                    // Lemma 4.2 maps every child negative cycle to a parent
                    // closed walk.  Only existence is needed by the recursive
                    // call.  Exact downstream classification is performed by
                    // the top-level SCC wrapper without restarting the solve.
                    return negative_cycle_report(baseline_n);
                }
                if constexpr (runtime_proof_checks_enabled) {
                    bool transfer_overflow = false;
                    const std::size_t copy_count = saturating_add(
                        saturating_multiply(
                            2, potential_hop_bound,
                            transfer_overflow),
                        1, transfer_overflow);
                    const std::size_t expected_trees =
                        saturating_multiply(
                            forest_snapshot.size(), copy_count,
                            transfer_overflow);
                    if (transfer_overflow ||
                        bridge.child_initial_forest.size() !=
                            expected_trees) {
                        proof_failure(
                            "the recursive MaintainInvariant forest was not "
                            "copied independently into every G+ layer");
                    }
                    transfer_stats = bridge.forest_signature_stats;
                    ++stats_.runtime_proof.transfer_checks;
                }
                potential = std::move(bridge.parent_potential);
            }
            if (potential.size() != graph.vertex_count()) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_failure(
                        "the recursive potential has the wrong parent "
                        "dimension");
                }
                throw std::logic_error(
                    "recursive potential has the wrong parent dimension");
            }
            if (!potential_is_exactly_maintainable(graph, potential)) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_failure(
                        "the recursive potential is not exactly "
                        "maintainable");
                } else {
                    throw std::logic_error(
                        "the recursive potential is not exactly "
                        "maintainable");
                }
            }
            proof_check_exact_potential(
                potential, stats_.runtime_proof);
            proof_verify_sample_is_fixed(
                graph, sampled, potential_hop_bound, potential,
                stats_.runtime_proof);

            std::vector<DistanceSeed> transformed_seeds = seeds;
            std::vector<double> transformed_cumulative =
                cumulative_potential;
            transformed_cumulative.resize(graph.vertex_count(), 0.0);
            for (DistanceSeed& seed : transformed_seeds) {
                seed.distance = checked_distance_add(
                    seed.distance, -potential[seed.vertex],
                    "a transformed source label is outside the finite "
                    "double range");
            }
            for (TheoremVertexId vertex = 0; vertex < graph.vertex_count();
                 ++vertex) {
                transformed_cumulative[vertex] = checked_distance_add(
                    transformed_cumulative[vertex], potential[vertex],
                    "the accumulated theorem potential is outside the "
                    "finite double range");
            }
            proof_check_exact_seeds(
                transformed_seeds, stats_.runtime_proof,
                "a transformed recursive seed label");
            proof_check_exact_labels(
                transformed_cumulative, stats_.runtime_proof,
                "an accumulated theorem potential", false);
            MaintainInvariantStats round_maintenance;
            try {
                round_maintenance =
                    invariant.reweight_and_maintain(potential);
            } catch (const InvariantReweightMaintenanceError& error) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_failure(error.what());
                } else {
                    throw;
                }
            }
            seeds = std::move(transformed_seeds);
            cumulative_potential = std::move(transformed_cumulative);
            history.forward.resize(graph.vertex_count(), 0);
            history.backward.resize(graph.vertex_count(), 0);
            if (full_validation) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_validate_state(
                        graph, invariant, stats_.runtime_proof);
                } else {
                    graph.validate().throw_if_invalid();
                    invariant.validate_or_throw();
                }
            }

            const MaterializedTheoremView materialized =
                materialize_theorem_search_graph(graph);
            const StrongMultiHopLayeredGraph strong =
                build_strong_multi_hop_layered_graph(
                    materialized.graph, materialized.layered_metadata,
                    parameters.h);
            const ConservativeVertexWeights lambda =
                conservative_vertex_weights(
                    graph, history, initial_edge_count, parameters);
            const std::vector<StrongMultiHopSearchResult> searches =
                balanced_strong_multi_hop_searches(
                    strong, lambda.value);
            const std::vector<TheoremShortcutRequest> requests =
                project_theorem_shortcut_requests(materialized, searches);

            for (const StrongMultiHopSearchResult& search : searches) {
                for (const Vertex vertex : search.out) {
                    saturating_increment(history.forward[vertex]);
                }
                for (const Vertex vertex : search.in) {
                    saturating_increment(history.backward[vertex]);
                }
                if constexpr (runtime_proof_checks_enabled) {
                    proof_round.strong_queue_pops += search.queue_pops;
                    proof_round.strong_edge_scans += search.edge_scans;
                    for (const Vertex vertex : search.out) {
                        proof_round.weighted_search_total +=
                            lambda.value.at(vertex);
                    }
                    for (const Vertex vertex : search.in) {
                        proof_round.weighted_search_total +=
                            lambda.value.at(vertex);
                    }
                }
            }

            std::optional<ProofDistanceTable> before_shortcut_distances;
            if constexpr (runtime_proof_checks_enabled) {
                proof_round.lambda_total = lambda.total;
                proof_round.lambda_normalization_divisor =
                    lambda.normalization_divisor;
                const long double denominator =
                    static_cast<long double>(lambda.total) *
                    static_cast<long double>(parameters.h) *
                    static_cast<long double>(parameters.b);
                proof_round.weighted_search_ratio =
                    denominator == 0.0L
                        ? 0.0
                        : static_cast<double>(
                              static_cast<long double>(
                                  proof_round.weighted_search_total) /
                              denominator);
                const DirectedGraph objective_before =
                    graph.real_objective_view().materialize();
                if (!hybrid_bellman_ford_all_vertices(
                         objective_before)
                         .has_reachable_negative_cycle()) {
                    before_shortcut_distances =
                        proof_all_pairs_frozen_hop_distances(
                            graph, hop_bound);
                    proof_verify_hop_bound_is_exact(
                        *before_shortcut_distances,
                        objective_before);
                    proof_round.hop_bound_before_verified = true;
                    proof_round.hop_reduction_applicable = true;
                }
            }

            const TheoremShortcutResult shortcut = add_theorem_shortcuts(
                graph, requests, next_steiner_level);
            if (shortcut.objective_negative_cycle_detected) {
                // The center's Real frozen edge plus its all-objective
                // nonnegative return path is an explicit parent negative
                // closed walk.  Recursive calls only report existence; the
                // top-level SCC wrapper performs exact affected-set
                // classification without restarting from an earlier bound.
                return negative_cycle_report(baseline_n);
            }
            if (!shortcut.generation.has_value()) {
                static_cast<void>(graph.advance_generation());
            }
            try {
                for (const TheoremShortcutCenterResult& center :
                     shortcut.centers) {
                    if (center.out_tree_spec.has_value()) {
                        static_cast<void>(
                            invariant.insert_tree(*center.out_tree_spec));
                    }
                    if (center.in_tree_spec.has_value()) {
                        static_cast<void>(
                            invariant.insert_tree(*center.in_tree_spec));
                    }
                }
            } catch (const std::logic_error& error) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_failure(error.what());
                } else {
                    throw;
                }
            }
            stats_.instances[instance].neutralized_frozen_vertices_skipped +=
                shortcut.stats.skipped_neutralized;
            if (shortcut.stats.certificate_macro_edges_added >
                shortcut.stats.edges_added) {
                throw std::logic_error(
                    "shortcut certificate count exceeds batch edge count");
            }
            const std::size_t shortcut_edges_added =
                shortcut.stats.edges_added -
                shortcut.stats.certificate_macro_edges_added;
            stats_.instances[instance].shortcuts_added +=
                shortcut_edges_added;
            stats_.total_shortcuts_added += shortcut_edges_added;
            if constexpr (runtime_proof_checks_enabled) {
                proof_round.direct_queue_pops =
                    shortcut.stats.bounded_search_queue_pops;
                proof_round.direct_edge_scans =
                    shortcut.stats.bounded_search_edge_scans;
                proof_round.raw_shortcut_candidates =
                    shortcut.stats.raw_edge_candidates;
                proof_round.shortcut_records_added =
                    shortcut_edges_added;
                proof_round.certificate_macro_records =
                    shortcut.stats.certificate_macro_edges_added;
            }
            history.forward.resize(graph.vertex_count(), 0);
            history.backward.resize(graph.vertex_count(), 0);
            cumulative_potential.resize(graph.vertex_count(), 0.0);
            update_peak(instance, graph);

            normalization = normalize_current_negative_search_edges(graph);
            stats_.instances[instance].normalization_edges_replaced +=
                normalization.replaced_edge_count;
            try {
                invariant.register_stable_negative_macros(
                    replaced_negative_macros(normalization));
                accumulate_maintenance_stats(
                    round_maintenance, invariant.maintain());
            } catch (const std::logic_error& error) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_failure(error.what());
                } else {
                    throw;
                }
            }
            graph.freeze_negative_hops();
            if (full_validation) {
                if constexpr (runtime_proof_checks_enabled) {
                    proof_validate_state(
                        graph, invariant, stats_.runtime_proof);
                } else {
                    graph.validate().throw_if_invalid();
                    invariant.validate_or_throw();
                }
            }
            history.forward.resize(graph.vertex_count(), 0);
            history.backward.resize(graph.vertex_count(), 0);
            cumulative_potential.resize(graph.vertex_count(), 0.0);
            update_peak(instance, graph);

            ++stats_.instances[instance].shortcut_rounds;
            ++stats_.total_shortcut_rounds;
            const std::size_t reduction = hop_bound / 3;
            if (reduction == 0) {
                break;
            }
            const std::size_t next_hop_bound =
                hop_bound - reduction;
            if constexpr (runtime_proof_checks_enabled) {
                proof_round.hop_bound_after = next_hop_bound;
                proof_round.stable_edges_after = graph.edge_count();
                proof_round.transferred_live_records =
                    transfer_stats.live_closure_records;
                proof_round.transferred_replacement_arcs =
                    transfer_stats.replacement_closure_arcs;
                proof_round.transferred_tree_edge_visits =
                    transfer_stats.edge_occurrences_examined;
                proof_round.maintained_replacement_arcs =
                    round_maintenance.replacement_dag_arcs_examined;
                proof_round.maintained_pruned_nodes =
                    round_maintenance.pruned_tree_nodes;
                if (before_shortcut_distances.has_value()) {
                    proof_verify_hop_reduction(
                        *before_shortcut_distances, graph,
                        next_hop_bound, stats_.runtime_proof);
                    proof_round.hop_reduction_verified = true;
                }
                stats_.runtime_proof.rounds.push_back(
                    std::move(proof_round));
            }
            hop_bound = next_hop_bound;
            index_overflow = false;
            next_steiner_level =
                saturating_add(next_steiner_level, 1, index_overflow);
            if (index_overflow) {
                throw std::overflow_error(
                    "the next Steiner level is not representable");
            }
        }

        return final_two_hop(graph, seeds, baseline, baseline_seeds,
                             cumulative_potential);
    }

    AlmostLinearOptions options_;
    std::uint64_t random_seed_;
    std::mt19937_64 rng_;
    AlmostLinearStats stats_;
};

}  // namespace

AlmostLinearResult almost_linear_bellman_ford(
    const DirectedGraph& graph, Vertex source, AlmostLinearOptions options) {
    return RecursiveSolver(std::move(options)).solve(graph, source);
}

const char* almost_linear_implementation_note() noexcept {
    return "Hair--Li--Li--Zhang theorem-architecture implementation with "
           "recursive layered potentials, strong searches, versioned "
           "normalization, and explicit invariant maintenance; the "
           "live-closure transfer and conservative b^3 charge are documented "
           "in PROOF_COMPLETION.md; runtime-proof builds audit executable "
           "obligations but hidden asymptotic constants, finite-run "
           "probability, promoted auxiliary constraints, and finite-double "
           "normal builds mean this is not a formal complexity certificate";
}

const char* runtime_proof_check_status_name(
    RuntimeProofCheckStatus status) noexcept {
    switch (status) {
        case RuntimeProofCheckStatus::not_compiled:
            return "not-compiled";
        case RuntimeProofCheckStatus::passed:
            return "passed";
    }
    return "unknown";
}

}  // namespace albf
