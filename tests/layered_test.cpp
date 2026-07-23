#include "albf/layered.hpp"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

constexpr double infinity = std::numeric_limits<double>::infinity();

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

template <typename Exception, typename Function>
void require_throws(Function&& function, const std::string& message) {
    try {
        function();
    } catch (const Exception&) {
        return;
    } catch (...) {
        throw std::runtime_error(message + " (wrong exception type)");
    }
    throw std::runtime_error(message + " (no exception)");
}

void require_distance(double actual, double expected,
                      const std::string& message) {
    if (std::isinf(actual) || std::isinf(expected)) {
        require(std::isinf(actual) && std::isinf(expected) &&
                    std::signbit(actual) == std::signbit(expected),
                message + " (actual=" + std::to_string(actual) +
                    ", expected=" + std::to_string(expected) + ")");
        return;
    }
    const double scale =
        std::max({1.0, std::abs(actual), std::abs(expected)});
    require(std::abs(actual - expected) <= 1e-10 * scale,
            message + " (actual=" + std::to_string(actual) +
                ", expected=" + std::to_string(expected) + ")");
}

struct Fixture {
    albf::DirectedGraph graph;
    albf::LayeredInputMetadata metadata;
    albf::EdgeId real_negative = 0;
    albf::EdgeId auxiliary_negative = 0;
    albf::EdgeId auxiliary_nonnegative = 0;
};

Fixture make_fixture() {
    albf::DirectedGraph graph(6);
    albf::LayeredInputMetadata metadata;
    metadata.original_vertex.assign(6, true);

    auto add = [&](albf::Vertex from, albf::Vertex to, double weight,
                   albf::LayeredEdgeRole role, bool frozen) {
        const albf::EdgeId id = graph.add_edge(from, to, weight);
        metadata.edge.push_back(
            albf::LayeredInputEdgeMetadata{role, true, frozen});
        return id;
    };

    add(0, 1, 3.0, albf::LayeredEdgeRole::real, false);
    const albf::EdgeId real_negative =
        add(1, 2, -4.0, albf::LayeredEdgeRole::real, true);
    const albf::EdgeId auxiliary_nonnegative =
        add(2, 3, 2.0, albf::LayeredEdgeRole::auxiliary, false);
    add(3, 4, 1.0, albf::LayeredEdgeRole::real, false);
    const albf::EdgeId auxiliary_negative =
        add(4, 5, -1.0, albf::LayeredEdgeRole::auxiliary, true);
    add(5, 0, 4.0, albf::LayeredEdgeRole::real, false);
    add(3, 0, 6.0, albf::LayeredEdgeRole::auxiliary, false);
    add(5, 3, 2.0, albf::LayeredEdgeRole::real, false);

    return Fixture{std::move(graph), std::move(metadata), real_negative,
                   auxiliary_negative, auxiliary_nonnegative};
}

void close_bruteforce(const albf::DirectedGraph& graph,
                      const albf::LayeredInputMetadata& metadata,
                      std::vector<double>& distance) {
    const std::size_t n = graph.vertex_count();
    for (std::size_t pass = 0; pass < n; ++pass) {
        bool changed = false;
        for (albf::EdgeId id = 0; id < graph.edge_count(); ++id) {
            const auto& info = metadata.edge[id];
            if (!info.active || info.frozen_negative) {
                continue;
            }
            const albf::Edge& edge = graph.edge(id);
            if (!std::isfinite(distance[edge.from])) {
                continue;
            }
            const double candidate = distance[edge.from] + edge.weight;
            if (candidate < distance[edge.to]) {
                distance[edge.to] = candidate;
                changed = true;
            }
        }
        if (!changed) {
            return;
        }
    }
    throw std::runtime_error(
        "the non-frozen brute-force reference has a negative cycle");
}

// Independent Bellman--Ford closure on hop layers.  It intentionally uses the
// explicit metadata instead of weight signs or the production hybrid routine.
std::vector<std::vector<double>> brute_hop_distances(
    const albf::DirectedGraph& graph,
    const albf::LayeredInputMetadata& metadata,
    albf::Vertex source,
    std::size_t max_hops) {
    std::vector<std::vector<double>> result(
        max_hops + 1,
        std::vector<double>(graph.vertex_count(), infinity));
    result[0][source] = 0.0;
    close_bruteforce(graph, metadata, result[0]);

    for (std::size_t hop = 1; hop <= max_hops; ++hop) {
        result[hop] = result[hop - 1];
        for (albf::EdgeId id = 0; id < graph.edge_count(); ++id) {
            const auto& info = metadata.edge[id];
            if (!info.active || !info.frozen_negative) {
                continue;
            }
            const albf::Edge& edge = graph.edge(id);
            if (!std::isfinite(result[hop - 1][edge.from])) {
                continue;
            }
            result[hop][edge.to] =
                std::min(result[hop][edge.to],
                         result[hop - 1][edge.from] + edge.weight);
        }
        close_bruteforce(graph, metadata, result[hop]);
    }
    return result;
}

using AllPairsHop = std::vector<std::vector<std::vector<double>>>;

AllPairsHop brute_all_pairs_hops(
    const albf::DirectedGraph& graph,
    const albf::LayeredInputMetadata& metadata,
    std::size_t max_hops) {
    AllPairsHop result;
    result.reserve(graph.vertex_count());
    for (albf::Vertex source = 0; source < graph.vertex_count(); ++source) {
        result.push_back(
            brute_hop_distances(graph, metadata, source, max_hops));
    }
    return result;
}

std::vector<bool> vertex_flags(std::size_t count,
                               const std::vector<albf::Vertex>& vertices) {
    std::vector<bool> result(count, false);
    for (const albf::Vertex vertex : vertices) {
        require(vertex < count, "a projected search vertex is out of range");
        result[vertex] = true;
    }
    return result;
}

albf::DirectedGraph reverse_graph(const albf::DirectedGraph& graph) {
    albf::DirectedGraph reverse(graph.vertex_count());
    reverse.reserve_edges(graph.edge_count());
    for (const albf::Edge& edge : graph.edges()) {
        reverse.add_edge(edge.to, edge.from, edge.weight);
    }
    return reverse;
}

void verify_betweenness_construction(const Fixture& fixture,
                                     std::size_t hop_bound) {
    const albf::BetweennessFixingGraph construction =
        albf::build_betweenness_fixing_graph(
            fixture.graph, fixture.metadata, {1}, hop_bound,
            albf::BetweennessConstraintPolicy::
                include_all_active_nonnegative);
    require(construction.forward_copy.size() == hop_bound + 1 &&
                construction.backward_copy.size() == hop_bound + 1,
            "the betweenness graph has the wrong number of copies");
    require(construction.implicit_source_seeds.size() ==
                construction.graph.vertex_count(),
            "the implicit universal source is incomplete");
    for (albf::Vertex vertex = 0;
         vertex < construction.graph.vertex_count(); ++vertex) {
        require(construction.implicit_source_seeds[vertex].vertex == vertex &&
                    construction.implicit_source_seeds[vertex].distance == 0.0,
                "an implicit universal-source edge is incorrect");
    }

    std::size_t recursive_negative_edges = 0;
    for (const albf::Edge& edge : construction.recursive_objective.edges()) {
        if (edge.weight < 0.0) {
            ++recursive_negative_edges;
        }
    }
    require(recursive_negative_edges == (hop_bound == 0 ? 0U : 1U),
            "only sampled-U connectors may be negative recursively");

    bool promoted_auxiliary_copy = false;
    bool saw_real_frozen_only_shifted = false;
    bool saw_auxiliary_frozen_only_shifted = false;
    for (albf::EdgeId id = 0; id < construction.graph.edge_count(); ++id) {
        const auto& info = construction.edge_metadata[id];
        if (info.input_edge == fixture.auxiliary_nonnegative &&
            info.origin == albf::LayeredEdgeOrigin::copied_nonnegative) {
            require(info.role == albf::LayeredEdgeRole::real,
                    "the repaired policy did not promote an active auxiliary "
                    "Dijkstra edge to a potential constraint");
            promoted_auxiliary_copy = true;
        }
        if (info.input_edge == fixture.real_negative) {
            require(info.origin !=
                        albf::LayeredEdgeOrigin::copied_nonnegative,
                    "a frozen real edge was copied inside a layer");
            saw_real_frozen_only_shifted =
                saw_real_frozen_only_shifted ||
                info.origin == albf::LayeredEdgeOrigin::shifted_frozen;
        }
        if (info.input_edge == fixture.auxiliary_negative) {
            require(info.origin !=
                        albf::LayeredEdgeOrigin::copied_nonnegative,
                    "a frozen auxiliary edge was copied inside a layer");
            saw_auxiliary_frozen_only_shifted =
                saw_auxiliary_frozen_only_shifted ||
                info.origin == albf::LayeredEdgeOrigin::shifted_frozen;
        }
        if (info.origin == albf::LayeredEdgeOrigin::shifted_frozen) {
            require(construction.graph.edge(id).weight >= 0.0 &&
                        info.role == albf::LayeredEdgeRole::real &&
                        !info.frozen_negative,
                    "a shifted hop edge is not a nonnegative recursive "
                    "constraint");
        }
    }
    require(promoted_auxiliary_copy,
            "the fixture's active auxiliary nonnegative edge was not copied");
    if (hop_bound != 0) {
        require(saw_real_frozen_only_shifted &&
                    saw_auxiliary_frozen_only_shifted,
                "a frozen input edge was not represented between layers");
    }

    const albf::BetweennessFixingResult solved =
        albf::solve_betweenness_fixing_graph(construction);
    require(!solved.has_negative_cycle(),
            "the acyclic-potential fixture reported a negative cycle");
    require(solved.potential.size() == fixture.graph.vertex_count(),
            "the central potential projection has the wrong size");

    for (albf::EdgeId id = 0; id < fixture.graph.edge_count(); ++id) {
        const auto& info = fixture.metadata.edge[id];
        if (!info.active || info.frozen_negative) {
            continue;
        }
        const albf::Edge& edge = fixture.graph.edge(id);
        require(edge.weight + solved.potential[edge.from] -
                        solved.potential[edge.to] >=
                    -1e-10,
                "the projected potential introduced a negative Dijkstra "
                "edge");
    }

    const AllPairsHop hop = brute_all_pairs_hops(
        fixture.graph, fixture.metadata, hop_bound);
    const albf::Vertex sampled = 1;
    for (albf::Vertex source = 0;
         source < fixture.graph.vertex_count(); ++source) {
        for (albf::Vertex target = 0;
             target < fixture.graph.vertex_count(); ++target) {
            if (!std::isfinite(hop[source][hop_bound][sampled]) ||
                !std::isfinite(hop[sampled][hop_bound][target])) {
                continue;
            }
            const double fixed = hop[source][hop_bound][sampled] +
                                 hop[sampled][hop_bound][target] +
                                 solved.potential[source] -
                                 solved.potential[target];
            require(fixed >= -1e-10,
                    "the central potential does not fix sampled U");
        }
    }

    // Verify both directed layer identities against ordinary Bellman--Ford on
    // the corresponding forward/central and backward/central portions.  The
    // complete graph also permits a whole sampled-gadget lap before entering a
    // layer, which represents a longer walk and is intentionally excluded from
    // these local copy identities.
    albf::DirectedGraph forward_layers(construction.graph.vertex_count());
    albf::DirectedGraph backward_layers(construction.graph.vertex_count());
    auto is_forward = [&](albf::Vertex vertex) {
        const auto kind = construction.vertex_mapping[vertex].kind;
        return kind == albf::BetweennessVertexKind::central ||
               kind == albf::BetweennessVertexKind::forward;
    };
    auto is_backward = [&](albf::Vertex vertex) {
        const auto kind = construction.vertex_mapping[vertex].kind;
        return kind == albf::BetweennessVertexKind::central ||
               kind == albf::BetweennessVertexKind::backward;
    };
    for (const albf::Edge& edge : construction.graph.edges()) {
        if (is_forward(edge.from) && is_forward(edge.to)) {
            forward_layers.add_edge(edge.from, edge.to, edge.weight);
        }
        if (is_backward(edge.from) && is_backward(edge.to)) {
            backward_layers.add_edge(edge.from, edge.to, edge.weight);
        }
    }
    for (albf::Vertex source = 0;
         source < fixture.graph.vertex_count(); ++source) {
        const albf::SsspResult forward = albf::bellman_ford(
            forward_layers, construction.central_copy[source]);
        require(!forward.has_reachable_negative_cycle(),
                "the betweenness construction created a negative cycle");
        for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
            const albf::SsspResult backward = albf::bellman_ford(
                backward_layers,
                construction.backward_copy[layer][source]);
            require(!backward.has_reachable_negative_cycle(),
                    "a backward layer reaches a negative cycle");
            for (albf::Vertex target = 0;
                 target < fixture.graph.vertex_count(); ++target) {
                const double expected =
                    hop[source][layer][target] +
                    static_cast<double>(layer) * construction.shift;
                require_distance(
                    forward.distance[construction.forward_copy[layer]
                                                           [target]],
                    expected, "the shifted forward-copy identity failed");
                require_distance(
                    backward.distance[construction.central_copy[target]],
                    expected, "the shifted backward-copy identity failed");
            }
        }
    }
}

void verify_strong_construction(const Fixture& fixture,
                                std::size_t hop_bound) {
    const albf::StrongMultiHopLayeredGraph construction =
        albf::build_strong_multi_hop_layered_graph(
            fixture.graph, fixture.metadata, hop_bound);
    require(construction.in_copy.size() == hop_bound + 1 &&
                construction.out_copy.size() == hop_bound + 2,
            "the strong graph has the wrong number of copies");
    require(construction.real_negative_vertices ==
                std::vector<albf::Vertex>{1},
            "auxiliary frozen tails were treated as real negative vertices");

    std::size_t frozen_connectors = 0;
    bool preserved_auxiliary_copy = false;
    for (albf::EdgeId id = 0; id < construction.graph.edge_count(); ++id) {
        const auto& info = construction.edge_metadata[id];
        const albf::Edge& edge = construction.graph.edge(id);
        const double expected = construction.unreweighted_edge_weight[id] +
                                construction.internal_potential[edge.from] -
                                construction.internal_potential[edge.to];
        require_distance(edge.weight, expected,
                         "the strong internal reweighting identity failed");
        if (info.frozen_negative) {
            ++frozen_connectors;
            require(info.origin == albf::LayeredEdgeOrigin::strong_negative &&
                        edge.weight <= 1e-10,
                    "a non-connector is frozen in the strong graph");
        } else {
            require(edge.weight >= -1e-10,
                    "the strong internal potential left a non-connector "
                    "negative");
        }
        if (info.input_edge == fixture.auxiliary_nonnegative &&
            info.origin == albf::LayeredEdgeOrigin::copied_nonnegative) {
            require(info.role == albf::LayeredEdgeRole::auxiliary,
                    "the strong search lost explicit auxiliary provenance");
            preserved_auxiliary_copy = true;
        }
    }
    require(frozen_connectors == 1,
            "the strong graph does not have exactly one real connector");
    require(preserved_auxiliary_copy,
            "the strong graph omitted an active auxiliary Dijkstra edge");

    const std::size_t max_hops = hop_bound + 1;
    const AllPairsHop hop = brute_all_pairs_hops(
        fixture.graph, fixture.metadata, max_hops);
    for (std::size_t bound = 0; bound <= hop_bound; ++bound) {
        for (albf::Vertex vertex = 0;
             vertex < fixture.graph.vertex_count(); ++vertex) {
            double expected_from_any = infinity;
            double expected_to_any = infinity;
            for (albf::Vertex other = 0;
                 other < fixture.graph.vertex_count(); ++other) {
                expected_from_any = std::min(
                    expected_from_any, hop[other][bound][vertex]);
                expected_to_any = std::min(
                    expected_to_any, hop[vertex][bound][other]);
            }
            require_distance(
                construction.from_any_hop_distance[bound][vertex],
                expected_from_any,
                "the strong from-any frozen-hop table is wrong");
            require_distance(construction.to_any_hop_distance[bound][vertex],
                             expected_to_any,
                             "the strong to-any frozen-hop table is wrong");
        }
    }
    for (albf::Vertex vertex = 0;
         vertex < fixture.graph.vertex_count(); ++vertex) {
        double expected_to_any = infinity;
        for (albf::Vertex other = 0;
             other < fixture.graph.vertex_count(); ++other) {
            expected_to_any = std::min(
                expected_to_any, hop[vertex][max_hops][other]);
        }
        require_distance(
            construction.to_any_hop_distance[max_hops][vertex],
            expected_to_any,
            "the final strong to-any frozen-hop layer is wrong");
    }

    // Equations (4.8's two layered distance identities).
    for (albf::Vertex source = 0;
         source < fixture.graph.vertex_count(); ++source) {
        const albf::SsspResult out_distance = albf::bellman_ford(
            construction.graph, construction.out_copy[0][source]);
        require(!out_distance.has_reachable_negative_cycle(),
                "the strong graph unexpectedly has a negative cycle");
        for (std::size_t layer = 0; layer <= max_hops; ++layer) {
            const albf::SsspResult in_distance = albf::bellman_ford(
                construction.graph, construction.in_copy[
                                        std::min(layer, hop_bound)][source]);
            for (albf::Vertex target = 0;
                 target < fixture.graph.vertex_count(); ++target) {
                const double expected_out =
                    hop[source][layer][target] +
                    construction.internal_potential[
                        construction.out_copy[0][source]] -
                    construction.internal_potential[
                        construction.out_copy[layer][target]];
                require_distance(
                    out_distance.distance[
                        construction.out_copy[layer][target]],
                    expected_out,
                    "the strong out-layer distance identity failed");
                if (layer <= hop_bound) {
                    const double expected_in =
                        hop[source][layer][target] +
                        construction.internal_potential[
                            construction.in_copy[layer][source]] -
                        construction.internal_potential[
                            construction.in_copy[0][target]];
                    require_distance(
                        in_distance.distance[
                            construction.in_copy[0][target]],
                        expected_in,
                        "the strong in-layer distance identity failed");
                }
            }
        }
    }

    const std::vector<double> weights = {1.0, 2.0, 3.0,
                                         1.0, 4.0, 2.0};
    const std::vector<albf::StrongMultiHopSearchResult> searches =
        albf::balanced_strong_multi_hop_searches(construction, weights);
    require(searches.size() == 1 && searches[0].negative_vertex == 1,
            "the strong paired search used the wrong negative vertices");
    const auto& search = searches[0];
    if (std::isfinite(search.layered_delta)) {
        require_distance(
            search.delta,
            search.layered_delta +
                construction.internal_potential[search.layered_tail],
            "the strong Delta projection omitted the internal potential");
    } else {
        require(std::isinf(search.delta),
                "an infinite layered Delta projected to a finite value");
    }

    // Brute-force the paired one-hop search in H itself.
    const albf::SsspResult from_tail =
        albf::bellman_ford(construction.graph, search.layered_tail);
    const albf::DirectedGraph reversed = reverse_graph(construction.graph);
    const albf::SsspResult to_tail =
        albf::bellman_ford(reversed, search.layered_tail);
    require(!from_tail.has_reachable_negative_cycle() &&
                !to_tail.has_reachable_negative_cycle(),
            "the paired-search reference found a negative cycle");
    std::vector<bool> expected_layered_in(
        construction.graph.vertex_count(), false);
    std::vector<bool> expected_layered_out(
        construction.graph.vertex_count(), false);
    for (albf::Vertex vertex = 0;
         vertex < construction.graph.vertex_count(); ++vertex) {
        expected_layered_in[vertex] =
            to_tail.distance[vertex] < search.layered_delta;
        expected_layered_out[vertex] =
            from_tail.distance[vertex] < -search.layered_delta;
    }
    require(vertex_flags(construction.graph.vertex_count(),
                         search.layered_in) == expected_layered_in,
            "the balanced layered in-set is wrong");
    require(vertex_flags(construction.graph.vertex_count(),
                         search.layered_out) == expected_layered_out,
            "the balanced layered out-set is wrong");
    require(search.layered_in_distance.size() == search.layered_in.size() &&
                search.layered_out_distance.size() ==
                    search.layered_out.size(),
            "the paired search did not retain exactly one sparse label per "
            "strict-set vertex");
    for (std::size_t index = 0;
         index < search.layered_in_distance.size(); ++index) {
        const auto& label = search.layered_in_distance[index];
        require(label.vertex == search.layered_in[index],
                "a sparse incoming label lost its vertex association");
        require_distance(label.distance, to_tail.distance[label.vertex],
                         "a sparse incoming label has the wrong distance");
    }
    for (std::size_t index = 0;
         index < search.layered_out_distance.size(); ++index) {
        const auto& label = search.layered_out_distance[index];
        require(label.vertex == search.layered_out[index],
                "a sparse outgoing label lost its vertex association");
        require_distance(label.distance, from_tail.distance[label.vertex],
                         "a sparse outgoing label has the wrong distance");
    }

    // Independently evaluate the two "vertex lies on a bounded-hop path"
    // characterizations in the original graph.
    std::vector<bool> expected_in(fixture.graph.vertex_count(), false);
    std::vector<bool> expected_out(fixture.graph.vertex_count(), false);
    const albf::Vertex negative_vertex = search.negative_vertex;
    for (albf::Vertex vertex = 0;
         vertex < fixture.graph.vertex_count(); ++vertex) {
        double in_value = infinity;
        for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
            double prefix = infinity;
            for (albf::Vertex start = 0;
                 start < fixture.graph.vertex_count(); ++start) {
                prefix = std::min(prefix,
                                  hop[start][hop_bound - layer][vertex]);
            }
            in_value = std::min(
                in_value,
                prefix + hop[vertex][layer][negative_vertex]);
        }
        expected_in[vertex] = in_value < search.delta;

        double out_value = infinity;
        for (std::size_t layer = 0; layer <= max_hops; ++layer) {
            double suffix = infinity;
            for (albf::Vertex target = 0;
                 target < fixture.graph.vertex_count(); ++target) {
                suffix = std::min(
                    suffix, hop[vertex][max_hops - layer][target]);
            }
            out_value = std::min(
                out_value,
                hop[negative_vertex][layer][vertex] + suffix);
        }
        expected_out[vertex] = out_value < -search.delta;
    }
    require(vertex_flags(fixture.graph.vertex_count(), search.in) ==
                expected_in,
            "the projected strong in-set is wrong");
    require(vertex_flags(fixture.graph.vertex_count(), search.out) ==
                expected_out,
            "the projected strong out-set is wrong");
}

void test_constraint_policy_and_validation() {
    const Fixture fixture = make_fixture();
    const albf::BetweennessFixingGraph preserve =
        albf::build_betweenness_fixing_graph(
            fixture.graph, fixture.metadata, {1}, 2,
            albf::BetweennessConstraintPolicy::preserve_auxiliary_roles);
    std::size_t auxiliary_edges = 0;
    for (const auto& info : preserve.edge_metadata) {
        if (info.role == albf::LayeredEdgeRole::auxiliary) {
            ++auxiliary_edges;
        }
    }
    require(auxiliary_edges != 0 &&
                preserve.recursive_objective.edge_count() + auxiliary_edges ==
                    preserve.graph.edge_count(),
            "the literal auxiliary-role policy is not reflected in the "
            "recursive objective");

    require_throws<std::invalid_argument>(
        [&] {
            albf::LayeredInputMetadata bad = fixture.metadata;
            bad.edge.pop_back();
            (void)albf::build_strong_multi_hop_layered_graph(
                fixture.graph, bad, 1);
        },
        "mismatched edge metadata was accepted");
    require_throws<std::invalid_argument>(
        [&] {
            albf::LayeredInputMetadata bad = fixture.metadata;
            bad.edge[fixture.real_negative].frozen_negative = false;
            (void)albf::build_strong_multi_hop_layered_graph(
                fixture.graph, bad, 1);
        },
        "a negative active edge without explicit frozen metadata was "
        "accepted");
    require_throws<std::invalid_argument>(
        [&] {
            (void)albf::build_betweenness_fixing_graph(
                fixture.graph, fixture.metadata, {1}, 2,
                albf::BetweennessConstraintPolicy::
                    include_all_active_nonnegative,
                3.0);
        },
        "an insufficient M shift was accepted");
    require_throws<std::invalid_argument>(
        [&] {
            (void)albf::build_betweenness_fixing_graph(
                fixture.graph, fixture.metadata, {4}, 2,
                albf::BetweennessConstraintPolicy::
                    include_all_active_nonnegative);
        },
        "an auxiliary frozen tail was accepted into sampled U");
    require_throws<std::invalid_argument>(
        [&] {
            (void)albf::balanced_strong_multi_hop_searches(
                albf::build_strong_multi_hop_layered_graph(
                    fixture.graph, fixture.metadata, 1),
                std::vector<double>(fixture.graph.vertex_count(), -1.0));
        },
        "negative vertex weights were accepted");
}

void test_frozen_selection_is_not_reinferred_from_sign() {
    albf::DirectedGraph graph(4);
    albf::LayeredInputMetadata metadata;
    metadata.original_vertex.assign(4, true);
    auto add = [&](albf::Vertex from, albf::Vertex to, double weight,
                   bool frozen) {
        graph.add_edge(from, to, weight);
        metadata.edge.push_back(albf::LayeredInputEdgeMetadata{
            albf::LayeredEdgeRole::real, true, frozen});
    };
    add(0, 1, 0.0, false);
    add(1, 2, 1.0, true);  // Frozen even after becoming nonnegative.
    add(2, 3, 0.0, false);
    add(3, 0, 0.0, false);

    const albf::StrongMultiHopLayeredGraph construction =
        albf::build_strong_multi_hop_layered_graph(graph, metadata, 1);
    bool copied_frozen = false;
    bool layered_frozen = false;
    for (const auto& info : construction.edge_metadata) {
        if (info.input_edge == 1 &&
            info.origin == albf::LayeredEdgeOrigin::copied_nonnegative) {
            copied_frozen = true;
        }
        if (info.input_edge == 1 &&
            info.origin == albf::LayeredEdgeOrigin::shifted_frozen) {
            layered_frozen = true;
        }
    }
    require(!copied_frozen && layered_frozen,
            "a currently nonnegative frozen edge was reclassified by sign");
    require(construction.real_negative_vertices ==
                std::vector<albf::Vertex>{1},
            "a frozen-positive real edge lost its negative vertex");
}

Fixture make_random_acyclic_fixture(std::mt19937_64& random) {
    std::uniform_int_distribution<int> nonnegative(0, 7);
    std::uniform_int_distribution<int> negative(1, 6);
    std::bernoulli_distribution auxiliary(0.35);

    albf::DirectedGraph graph(6);
    albf::LayeredInputMetadata metadata;
    metadata.original_vertex.assign(6, true);
    auto add = [&](albf::Vertex from, albf::Vertex to, double weight,
                   albf::LayeredEdgeRole role, bool frozen) {
        const albf::EdgeId id = graph.add_edge(from, to, weight);
        metadata.edge.push_back(
            albf::LayeredInputEdgeMetadata{role, true, frozen});
        return id;
    };
    auto random_role = [&] {
        return auxiliary(random) ? albf::LayeredEdgeRole::auxiliary
                                 : albf::LayeredEdgeRole::real;
    };

    add(0, 1, nonnegative(random), random_role(), false);
    const albf::EdgeId real_negative =
        add(1, 2, -negative(random), albf::LayeredEdgeRole::real, true);
    const albf::EdgeId auxiliary_nonnegative =
        add(2, 3, nonnegative(random),
            albf::LayeredEdgeRole::auxiliary, false);
    add(2, 5, nonnegative(random), random_role(), false);
    const double auxiliary_frozen_weight =
        (random() & 1U) == 0U ? -static_cast<double>(negative(random))
                             : static_cast<double>(nonnegative(random));
    const albf::EdgeId auxiliary_negative =
        add(3, 4, auxiliary_frozen_weight,
            albf::LayeredEdgeRole::auxiliary, true);
    add(4, 5, nonnegative(random), random_role(), false);
    add(0, 3, nonnegative(random), random_role(), false);
    add(0, 5, nonnegative(random), random_role(), false);

    return Fixture{std::move(graph), std::move(metadata), real_negative,
                   auxiliary_negative, auxiliary_nonnegative};
}

void test_random_small_graphs() {
    std::mt19937_64 random(0x4c415945524544ULL);
    for (std::size_t trial = 0; trial < 24; ++trial) {
        const Fixture fixture = make_random_acyclic_fixture(random);
        const std::size_t hop_bound = 1 + trial % 2;
        verify_betweenness_construction(fixture, hop_bound);
        verify_strong_construction(fixture, hop_bound);
    }
}

}  // namespace

int main() {
    try {
        const Fixture fixture = make_fixture();
        verify_betweenness_construction(fixture, 2);
        verify_strong_construction(fixture, 2);
        test_constraint_policy_and_validation();
        test_frozen_selection_is_not_reinferred_from_sign();
        test_random_small_graphs();
    } catch (const std::exception& error) {
        std::cerr << "layered_test: " << error.what() << '\n';
        return 1;
    }
    std::cout << "layered_test: all checks passed\n";
    return 0;
}
