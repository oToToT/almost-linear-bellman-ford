#include "albf/almost_linear.hpp"

#include "albf/hybrid.hpp"
#include "albf/invariant.hpp"
#include "albf/layered.hpp"
#include "albf/theorem_adapter.hpp"
#include "albf/theorem_graph.hpp"
#include "albf/theorem_normalize.hpp"
#include "albf/theorem_potential.hpp"
#include "albf/theorem_shortcuts.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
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

struct SizeEstimate {
    std::size_t vertices = 0;
    std::size_t edges = 0;
    bool overflow = false;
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

[[nodiscard]] std::size_t saturating_multiply(std::size_t left,
                                              std::size_t right,
                                              bool& overflow) {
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

[[nodiscard]] SizeEstimate estimate_betweenness(
    const TheoremGraph& graph, std::size_t hop_bound,
    std::size_t sample_count, std::size_t inherited_inactive_records) {
    bool overflow = false;
    const std::size_t n = graph.vertex_count();
    std::size_t frozen = 0;
    std::size_t active = 0;
    std::size_t original = 0;
    for (TheoremVertexId vertex = 0; vertex < n; ++vertex) {
        original += graph.vertex(vertex).steiner_level == 0 ? 1U : 0U;
    }
    for (const TheoremEdgeId id :
         graph.active_edge_ids(TheoremGraphViewKind::Search)) {
        frozen += graph.edge(id).is_negative_hop() ? 1U : 0U;
    }
    for (TheoremEdgeId id = 0; id < graph.edge_count(); ++id) {
        active += graph.edge(id).active ? 1U : 0U;
    }

    const std::size_t twice_h = saturating_multiply(2, hop_bound, overflow);
    const std::size_t copies = saturating_add(twice_h, 1, overflow);
    SizeEstimate result;
    result.vertices = saturating_add(
        saturating_multiply(copies, n, overflow),
        saturating_multiply(2, sample_count, overflow), overflow);
    // One within-layer record is retained for every active parent edge.  Real
    // non-frozen records are already part of the layered objective; auxiliary,
    // frozen, and Potential-only records are shadow copies used by the cloned
    // invariant state.
    const std::size_t copied_records = saturating_add(
        active, inherited_inactive_records, overflow);
    result.edges = saturating_multiply(copies, copied_records, overflow);
    result.edges = saturating_add(
        result.edges, saturating_multiply(twice_h, frozen, overflow),
        overflow);
    result.edges = saturating_add(
        result.edges, saturating_multiply(twice_h, original, overflow),
        overflow);
    result.edges = saturating_add(
        result.edges, saturating_multiply(3, sample_count, overflow),
        overflow);
    result.overflow = overflow;
    return result;
}

[[nodiscard]] std::size_t inherited_inactive_record_count(
    const TheoremGraph& graph,
    const std::vector<InvariantTreeSpec>& forest) {
    std::vector<bool> seen(graph.edge_count(), false);
    std::queue<TheoremEdgeId> pending;
    const auto include = [&](TheoremEdgeId id) {
        if (id >= graph.edge_count()) {
            throw std::logic_error(
                "a maintained forest references a nonexistent edge");
        }
        if (!seen[id]) {
            seen[id] = true;
            pending.push(id);
        }
    };
    for (const InvariantTreeSpec& tree : forest) {
        for (const TheoremEdgeId id : tree.tree_edges) {
            include(id);
        }
        for (const TheoremEdgeId id : tree.stable_negative_macros) {
            include(id);
        }
        for (const InvariantBoundarySpec& boundary :
             tree.boundary_shortcuts) {
            include(boundary.shortcut);
        }
    }

    std::size_t inactive = 0;
    while (!pending.empty()) {
        const TheoremEdgeId id = pending.front();
        pending.pop();
        const TheoremEdgeRecord& edge = graph.edge(id);
        inactive += edge.active ? 0U : 1U;
        for (const TheoremEdgeId replacement : edge.replacement) {
            include(replacement);
        }
    }
    return inactive;
}

[[nodiscard]] SizeEstimate estimate_strong(const TheoremGraph& graph,
                                           std::size_t hop_bound) {
    bool overflow = false;
    const std::size_t n = graph.vertex_count();
    std::size_t nonfrozen = 0;
    std::size_t frozen = 0;
    std::size_t real_frozen = 0;
    for (const TheoremEdgeId id :
         graph.active_edge_ids(TheoremGraphViewKind::Search)) {
        const TheoremEdgeRecord& edge = graph.edge(id);
        if (edge.is_negative_hop()) {
            ++frozen;
            real_frozen += edge.role == TheoremEdgeRole::Real ? 1U : 0U;
        } else {
            ++nonfrozen;
        }
    }

    const std::size_t twice_h = saturating_multiply(2, hop_bound, overflow);
    const std::size_t copies = saturating_add(twice_h, 3, overflow);
    SizeEstimate result;
    result.vertices = saturating_add(
        saturating_multiply(copies, n, overflow),
        saturating_multiply(2, real_frozen, overflow), overflow);
    result.edges = saturating_multiply(copies, nonfrozen, overflow);
    const std::size_t transition_layers =
        saturating_add(twice_h, 1, overflow);
    result.edges = saturating_add(
        result.edges,
        saturating_multiply(transition_layers,
                            saturating_add(frozen, n, overflow), overflow),
        overflow);
    result.edges = saturating_add(
        result.edges, saturating_multiply(3, real_frozen, overflow),
        overflow);
    result.overflow = overflow;
    return result;
}

[[nodiscard]] bool exceeds_limits(const SizeEstimate& estimate,
                                  const AlmostLinearOptions& options) {
    return estimate.overflow ||
           (options.materialized_vertex_limit != 0 &&
            estimate.vertices > options.materialized_vertex_limit) ||
           (options.materialized_edge_limit != 0 &&
            estimate.edges > options.materialized_edge_limit);
}

[[nodiscard]] bool current_graph_exceeds_limits(
    const TheoremGraph& graph, const AlmostLinearOptions& options) {
    return (options.materialized_vertex_limit != 0 &&
            graph.vertex_count() > options.materialized_vertex_limit) ||
           (options.materialized_edge_limit != 0 &&
            graph.edge_count() > options.materialized_edge_limit);
}

[[nodiscard]] bool close_distance(double left, double right) {
    if (left == right) {
        return true;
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

[[nodiscard]] std::vector<double> conservative_vertex_weights(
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
    // h*log^(C+1)(n)*b.  Using a guessed constant cannot instantiate that
    // requirement.  Let the exponent grow as sqrt(log n) instead: it
    // eventually dominates every fixed C, while
    //
    //   log(n)^sqrt(log n) = n^o(1),
    //
    // so it leaves the claimed m^(1+o(1)) recurrence unchanged.  Keep five
    // as the finite-instance floor used by the earlier implementation.
    const long double logarithm = std::max(
        1.0L,
        std::log2(static_cast<long double>(std::max<std::size_t>(n, 2))));
    const long double degree_exponent = std::max(
        5.0L, std::ceil(std::sqrt(logarithm)) + 1.0L);
    const long double degree_coefficient =
        h * b * std::pow(logarithm, degree_exponent);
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
    std::vector<double> result(n, 0.0);
    for (TheoremVertexId vertex = 0; vertex < n; ++vertex) {
        const long double value = raw[vertex] / divisor;
        if (!std::isfinite(value) || value < 0.0L || value > double_limit) {
            throw std::overflow_error("paper vertex weight is not finite");
        }
        result[vertex] = static_cast<double>(value);
    }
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
        return AlmostLinearResult{std::move(result), std::move(stats_)};
    }

private:
    [[nodiscard]] SsspResult solve_theorem_instance(
        const DirectedGraph& graph, Vertex source) {
        TheoremGraph theorem = TheoremGraph::from_directed_graph(
            graph, random_seed_ ^ UINT64_C(0x6a09e667f3bcc909));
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

    void mark_resource_fallback(std::size_t instance) {
        stats_.instances[instance].exact_resource_fallback = true;
        stats_.used_exact_resource_fallback = true;
    }

    void mark_safety_fallback(std::size_t instance) {
        stats_.instances[instance].exact_safety_fallback = true;
        stats_.used_exact_safety_fallback = true;
    }

    [[nodiscard]] SsspResult project_to_baseline(
        SsspResult current, const DirectedGraph& baseline,
        const std::vector<DistanceSeed>& baseline_seeds,
        const std::vector<double>& cumulative_potential) const {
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
        rebuild_predecessors(baseline, baseline_seeds, current);
        return current;
    }

    [[nodiscard]] SsspResult exact_current(
        const TheoremGraph& graph, const std::vector<DistanceSeed>& seeds,
        const DirectedGraph& baseline,
        const std::vector<DistanceSeed>& baseline_seeds,
        const std::vector<double>& cumulative_potential) const {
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
        HopBoundedResult two =
            hop_bounded_shortest_paths(objective, seeds, 2);
        const HopBoundedResult three =
            hop_bounded_shortest_paths(objective, seeds, 3);

        // Once the shortcut invariant certifies q <= 2, a strict third-hop
        // improvement is precisely the extra-relaxation certificate used by
        // the negative-hop Bellman--Ford primitive.  Seed every improved
        // vertex and close forward in the real objective: this marks exactly
        // the vertices downstream of a source-reachable negative cycle in
        // O(m+n), without returning to a k-hop exact fallback.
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

        // Protect the native call stack at the explicit engineering guard.
        // With the paper parameters, a size_t-addressable instance has far
        // fewer than 64 recursion levels; zero disables this guard.
        const bool depth_limited =
            options_.maximum_recursion_depth != 0 &&
            depth >= options_.maximum_recursion_depth;
        if (depth_limited) {
            mark_safety_fallback(instance);
            return exact_current(
                graph, seeds, baseline, baseline_seeds,
                std::vector<double>(graph.vertex_count(), 0.0));
        }

        MaintainInvariant invariant(graph, options_.validate_invariants);
        VersionedNormalizationResult normalization;
        if (pre_normalized) {
            if (!graph.negative_hops_frozen()) {
                throw std::logic_error(
                    "a recursive layered child lost its frozen hop state");
            }
            try {
                for (InvariantTreeSpec& spec : initial_forest) {
                    static_cast<void>(
                        invariant.insert_tree(std::move(spec)));
                }
            } catch (const std::logic_error&) {
                mark_safety_fallback(instance);
                return exact_current(
                    graph, seeds, baseline, baseline_seeds,
                    std::vector<double>(graph.vertex_count(), 0.0));
            }
        } else {
            normalization = normalize_current_negative_search_edges(graph);
            stats_.instances[instance].normalization_edges_replaced +=
                normalization.replaced_edge_count;
            try {
                invariant.register_stable_negative_macros(
                    replaced_negative_macros(normalization));
                static_cast<void>(invariant.maintain());
            } catch (const std::logic_error&) {
                mark_safety_fallback(instance);
                return exact_current(
                    graph, seeds, baseline, baseline_seeds,
                    std::vector<double>(graph.vertex_count(), 0.0));
            }
            graph.freeze_negative_hops();
        }
        if (options_.validate_invariants) {
            graph.validate().throw_if_invalid();
            invariant.validate_or_throw();
        }
        update_peak(instance, graph);

        history.forward.resize(graph.vertex_count(), 0);
        history.backward.resize(graph.vertex_count(), 0);
        std::vector<double> cumulative_potential(graph.vertex_count(), 0.0);
        std::vector<TheoremEdgeId> negative =
            current_real_negative_edges(graph);
        stats_.instances[instance].initial_negative_vertices =
            negative.size();

        if (negative.size() <= parameters.base_negative_vertices ||
            parameters.b == 1) {
            return exact_current(graph, seeds, baseline, baseline_seeds,
                                 cumulative_potential);
        }

        std::size_t hop_bound = negative.size();
        bool index_overflow = false;
        std::size_t next_steiner_level = saturating_add(
            maximum_steiner_level(graph), 1, index_overflow);
        if (index_overflow) {
            mark_resource_fallback(instance);
            return exact_current(graph, seeds, baseline, baseline_seeds,
                                 cumulative_potential);
        }
        while (hop_bound > 2) {
            if (current_graph_exceeds_limits(graph, options_)) {
                mark_resource_fallback(instance);
                return exact_current(graph, seeds, baseline, baseline_seeds,
                                     cumulative_potential);
            }

            negative = current_real_negative_edges(graph);
            if (negative.size() <= 2) {
                return final_two_hop(graph, seeds, baseline,
                                     baseline_seeds,
                                     cumulative_potential);
            }
            std::vector<TheoremVertexId> sampled;
            sampled.reserve(negative.size());
            for (const TheoremEdgeId id : negative) {
                sampled.push_back(graph.edge(id).from);
            }

            // Use a uniform sample without replacement of size ceil(k/b).
            // Every center is selected with probability at least 1/b, and
            // the probability of missing any fixed witness set is no larger
            // than under the paper's independent 1/b sampling.  Unlike an
            // uncapped Bernoulli sample, this also gives the deterministic
            // child-size bound required by the recurrence when k/b is small.
            const std::size_t sample_count =
                negative.size() / parameters.b +
                (negative.size() % parameters.b == 0 ? 0U : 1U);
            for (std::size_t index = 0; index < sample_count; ++index) {
                std::uniform_int_distribution<std::size_t> choose(
                    index, sampled.size() - 1);
                const std::size_t selected = choose(rng_);
                std::swap(sampled[index], sampled[selected]);
            }
            sampled.resize(sample_count);
            stats_.instances[instance].sampled_negative_vertices +=
                sampled.size();

            index_overflow = false;
            const std::size_t potential_hop_bound =
                saturating_add(parameters.h, 1, index_overflow);
            if (index_overflow) {
                mark_resource_fallback(instance);
                return exact_current(graph, seeds, baseline, baseline_seeds,
                                     cumulative_potential);
            }
            const std::vector<InvariantTreeSpec> forest_snapshot =
                invariant.snapshot_tree_specs();
            const std::size_t inherited_inactive_records =
                inherited_inactive_record_count(graph, forest_snapshot);
            const SizeEstimate potential_estimate = estimate_betweenness(
                graph, potential_hop_bound, sampled.size(),
                inherited_inactive_records);
            if (exceeds_limits(potential_estimate, options_)) {
                mark_resource_fallback(instance);
                return exact_current(graph, seeds, baseline, baseline_seeds,
                                     cumulative_potential);
            }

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
            {
                TheoremPotentialOptions potential_options;
                potential_options.apply_to_parent = false;
                potential_options.validate_structures =
                    options_.validate_invariants;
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
                    // the top-level SCC wrapper without a k-hop fallback.
                    return negative_cycle_report(baseline_n);
                }
                potential = std::move(bridge.parent_potential);
            }
            if (potential.size() != graph.vertex_count()) {
                throw std::logic_error(
                    "recursive potential has the wrong parent dimension");
            }
            if (!potential_is_exactly_maintainable(graph, potential)) {
                mark_safety_fallback(instance);
                return exact_current(graph, seeds, baseline, baseline_seeds,
                                     cumulative_potential);
            }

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
            try {
                static_cast<void>(
                    invariant.reweight_and_maintain(potential));
            } catch (const InvariantReweightMaintenanceError&) {
                // The graph and tree Deltas already carry this potential.
                // Commit the matching label transforms before solving the
                // distance-equivalent objective exactly.
                seeds = std::move(transformed_seeds);
                cumulative_potential =
                    std::move(transformed_cumulative);
                mark_safety_fallback(instance);
                return exact_current(graph, seeds, baseline,
                                     baseline_seeds,
                                     cumulative_potential);
            }
            seeds = std::move(transformed_seeds);
            cumulative_potential = std::move(transformed_cumulative);
            history.forward.resize(graph.vertex_count(), 0);
            history.backward.resize(graph.vertex_count(), 0);
            if (options_.validate_invariants) {
                graph.validate().throw_if_invalid();
                invariant.validate_or_throw();
            }

            const SizeEstimate strong_estimate =
                estimate_strong(graph, parameters.h);
            if (exceeds_limits(strong_estimate, options_)) {
                mark_resource_fallback(instance);
                return exact_current(graph, seeds, baseline, baseline_seeds,
                                     cumulative_potential);
            }
            const MaterializedTheoremView materialized =
                materialize_theorem_search_graph(graph);
            const StrongMultiHopLayeredGraph strong =
                build_strong_multi_hop_layered_graph(
                    materialized.graph, materialized.layered_metadata,
                    parameters.h);
            const std::vector<double> lambda = conservative_vertex_weights(
                graph, history, initial_edge_count, parameters);
            const std::vector<StrongMultiHopSearchResult> searches =
                balanced_strong_multi_hop_searches(strong, lambda);
            const std::vector<TheoremShortcutRequest> requests =
                project_theorem_shortcut_requests(materialized, searches);

            for (const StrongMultiHopSearchResult& search : searches) {
                for (const Vertex vertex : search.out) {
                    saturating_increment(history.forward[vertex]);
                }
                for (const Vertex vertex : search.in) {
                    saturating_increment(history.backward[vertex]);
                }
            }

            const TheoremShortcutResult shortcut = add_theorem_shortcuts(
                graph, requests, next_steiner_level);
            if (shortcut.objective_negative_cycle_detected) {
                // The center's Real frozen edge plus its all-objective
                // nonnegative return path is an explicit parent negative
                // closed walk.  Recursive calls only report existence; the
                // top-level SCC wrapper performs exact affected-set
                // classification without a k-hop fallback.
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
            } catch (const std::logic_error&) {
                // An all-objective negative return to a center tail was
                // already reported above from its explicit closed-walk
                // certificate.  A remaining rejection can involve auxiliary
                // Search structure or another malformed-tree condition and
                // is not by itself a sound Real-cycle certificate.  The
                // S1--S6 batch consists only of exact represented paths, so
                // its objective remains safe for the exact classifier.
                mark_safety_fallback(instance);
                return exact_current(graph, seeds, baseline, baseline_seeds,
                                     cumulative_potential);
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
                static_cast<void>(invariant.maintain());
            } catch (const std::logic_error&) {
                mark_safety_fallback(instance);
                return exact_current(graph, seeds, baseline,
                                     baseline_seeds,
                                     cumulative_potential);
            }
            graph.freeze_negative_hops();
            if (options_.validate_invariants) {
                graph.validate().throw_if_invalid();
                invariant.validate_or_throw();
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
            hop_bound -= reduction;
            index_overflow = false;
            next_steiner_level =
                saturating_add(next_steiner_level, 1, index_overflow);
            if (index_overflow) {
                mark_resource_fallback(instance);
                return exact_current(graph, seeds, baseline, baseline_seeds,
                                     cumulative_potential);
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
           "in PROOF_COMPLETION.md, but fixed-width one-seed isolation tags, "
           "finite-double arithmetic, and exact safety fallbacks mean this is "
           "not a complexity-certified m^(1+o(1)) transcription";
}

}  // namespace albf
