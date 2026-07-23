#include "albf/hybrid.hpp"

#include <cmath>
#include <cstddef>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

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

void require_same_distance(double actual, double expected,
                           const std::string& message) {
    if (std::isinf(actual) || std::isinf(expected)) {
        require(std::isinf(actual) && std::isinf(expected) &&
                    std::signbit(actual) == std::signbit(expected),
                message);
        return;
    }
    require(actual == expected, message);
}

std::vector<double> layered_reference(
    const albf::DirectedGraph& graph,
    const std::vector<albf::DistanceSeed>& seeds,
    std::size_t hop_bound) {
    const std::size_t n = graph.vertex_count();
    const albf::Vertex super_source = n * (hop_bound + 1);
    albf::DirectedGraph layered(super_source + 1);

    for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
        for (const albf::Edge& edge : graph.edges()) {
            if (edge.weight < 0.0) {
                if (layer < hop_bound) {
                    layered.add_edge(layer * n + edge.from,
                                     (layer + 1) * n + edge.to,
                                     edge.weight);
                }
            } else {
                layered.add_edge(layer * n + edge.from,
                                 layer * n + edge.to, edge.weight);
            }
        }
    }
    for (const albf::DistanceSeed& seed : seeds) {
        layered.add_edge(super_source, seed.vertex, seed.distance);
    }

    const albf::SsspResult reference =
        albf::bellman_ford(layered, super_source);
    require(!reference.has_reachable_negative_cycle(),
            "the layered reference graph must be cycle-free in hop layers");

    const double infinity = std::numeric_limits<double>::infinity();
    std::vector<double> distance(n, infinity);
    for (albf::Vertex vertex = 0; vertex < n; ++vertex) {
        for (std::size_t layer = 0; layer <= hop_bound; ++layer) {
            distance[vertex] =
                std::min(distance[vertex], reference.distance[layer * n + vertex]);
        }
    }
    return distance;
}

void test_exact_hop_layers_and_predecessors() {
    albf::DirectedGraph graph(7);
    // Deliberately insert the second negative edge first. A correct hop layer
    // uses a snapshot and cannot traverse both during its one-edge scan.
    graph.add_edge(2, 3, -4.0);
    graph.add_edge(0, 1, 2.0);
    graph.add_edge(1, 2, -5.0);
    graph.add_edge(3, 4, 1.0);
    graph.add_edge(0, 4, 20.0);
    graph.add_edge(4, 5, 0.0);

    const albf::HopBoundedResult zero =
        albf::hop_bounded_shortest_paths(graph, 0, 0);
    require(zero.distance[0] == 0.0 && zero.distance[1] == 2.0,
            "zero-hop closure must run Dijkstra on nonnegative edges");
    require(std::isinf(zero.distance[2]) && zero.distance[4] == 20.0,
            "zero-hop result used a negative edge");

    const albf::HopBoundedResult one =
        albf::hop_bounded_shortest_paths(graph, 0, 1);
    require(one.distance[2] == -3.0,
            "one negative edge after a nonnegative prefix was missed");
    require(std::isinf(one.distance[3]),
            "one hop layer traversed two negative edges");
    require(one.distance[4] == 20.0 && one.distance[5] == 20.0,
            "nonnegative closure after one hop is incorrect");
    require(one.negative_hops[2] == 1 &&
                one.negative_hops[6] == albf::no_negative_hop_count,
            "negative-hop witness counts are incorrect");
    require(one.predecessor[1] == 0 && one.predecessor[2] == 1,
            "bounded predecessors do not record the chosen edges");

    const albf::HopBoundedResult two =
        albf::hop_bounded_shortest_paths(graph, 0, 2);
    require(two.distance[3] == -7.0 && two.distance[4] == -6.0 &&
                two.distance[5] == -6.0,
            "second negative hop or its Dijkstra closure is incorrect");
    require(two.negative_hops[5] == 2,
            "hop count was not propagated over nonnegative edges");
    require(!two.predecessor[0].has_value(),
            "source predecessor must remain empty");
}

void test_multisource_and_all_vertices_initialization() {
    albf::DirectedGraph graph(5);
    graph.add_edge(0, 1, 10.0);
    graph.add_edge(2, 1, 1.0);
    graph.add_edge(1, 3, -4.0);
    graph.add_edge(3, 4, 2.0);

    const std::vector<albf::DistanceSeed> seeds = {
        {0, 5.0}, {2, -2.0}, {0, 7.0}};
    const albf::HopBoundedResult result =
        albf::hop_bounded_shortest_paths(graph, seeds, 1);
    require(result.distance[0] == 5.0 && result.distance[2] == -2.0,
            "multi-source labels or duplicate-label minimum is incorrect");
    require(result.distance[1] == -1.0 && result.distance[3] == -5.0 &&
                result.distance[4] == -3.0,
            "multi-source hybrid distances are incorrect");

    const albf::HopBoundedResult all =
        albf::all_vertices_hop_bounded_shortest_paths(graph, 1);
    require(all.distance[0] == 0.0 && all.distance[1] == 0.0 &&
                all.distance[2] == 0.0 && all.distance[3] == -4.0 &&
                all.distance[4] == -2.0,
            "all-vertices zero initialization is incorrect");

    const albf::SsspResult potential =
        albf::hybrid_bellman_ford_all_vertices(graph);
    require(!potential.has_reachable_negative_cycle(),
            "acyclic graph was reported as having a negative cycle");
    for (const albf::Edge& edge : graph.edges()) {
        require(potential.distance[edge.to] <=
                    potential.distance[edge.from] + edge.weight,
                "all-vertices result is not a feasible potential");
    }
}

void test_k_vs_k_plus_one_negative_cycle_detection() {
    albf::DirectedGraph graph(7);
    graph.add_edge(0, 1, 0.0);
    graph.add_edge(1, 2, -3.0);
    graph.add_edge(2, 1, 1.0);
    graph.add_edge(2, 3, 5.0);
    graph.add_edge(3, 4, 0.0);
    graph.add_edge(0, 5, 8.0);
    graph.add_edge(6, 6, -1.0);  // Unreachable from source 0.

    const albf::SsspResult result = albf::hybrid_bellman_ford(graph, 0);
    require(result.has_reachable_negative_cycle(),
            "the k versus k+1 hop comparison missed a reachable cycle");
    for (const albf::Vertex vertex : {1U, 2U, 3U, 4U}) {
        require(result.affected_by_negative_cycle[vertex],
                "a cycle or downstream vertex was not marked");
        require(std::isinf(result.distance[vertex]) &&
                    result.distance[vertex] < 0.0,
                "cycle-affected distance is not -infinity");
        require(!result.predecessor[vertex].has_value(),
                "cycle-affected predecessor was not cleared");
    }
    for (const albf::Vertex vertex : {0U, 5U, 6U}) {
        require(!result.affected_by_negative_cycle[vertex],
                "a vertex outside the reachable downstream closure was marked");
    }
    require(result.distance[0] == 0.0 && result.distance[5] == 8.0 &&
                std::isinf(result.distance[6]) && result.distance[6] > 0.0,
            "bounded distances outside the negative cycle were damaged");

    const albf::SsspResult global =
        albf::hybrid_bellman_ford_all_vertices(graph);
    require(global.affected_by_negative_cycle[6],
            "all-vertices initialization missed a disconnected cycle");
}

void test_hop_distances_against_layered_reference() {
    std::mt19937 random(0x484f5055U);
    for (std::size_t trial = 0; trial < 80; ++trial) {
        const std::size_t n = 2 + random() % 6;
        albf::DirectedGraph graph(n);
        const std::size_t m = random() % (n * n + 1);
        for (std::size_t edge = 0; edge < m; ++edge) {
            const albf::Vertex from = random() % n;
            const albf::Vertex to = random() % n;
            const double weight =
                static_cast<int>(random() % 12) - 4;
            graph.add_edge(from, to, weight);
        }

        const albf::Vertex source = random() % n;
        for (std::size_t hops = 0; hops <= 4; ++hops) {
            const albf::HopBoundedResult actual =
                albf::hop_bounded_shortest_paths(graph, source, hops);
            const std::vector<double> expected = layered_reference(
                graph, std::vector<albf::DistanceSeed>{{source, 0.0}}, hops);
            for (albf::Vertex vertex = 0; vertex < n; ++vertex) {
                require_same_distance(
                    actual.distance[vertex], expected[vertex],
                    "hybrid result disagrees with layered Bellman-Ford");
            }
        }
    }
}

void test_full_hybrid_against_bellman_ford() {
    std::mt19937 random(0x4359434cU);
    for (std::size_t trial = 0; trial < 120; ++trial) {
        const std::size_t n = 2 + random() % 6;
        albf::DirectedGraph graph(n);
        const std::size_t m = random() % (n * n + 1);
        for (std::size_t edge = 0; edge < m; ++edge) {
            graph.add_edge(random() % n, random() % n,
                           static_cast<int>(random() % 11) - 5);
        }
        const albf::Vertex source = random() % n;

        const albf::SsspResult expected = albf::bellman_ford(graph, source);
        const albf::SsspResult actual =
            albf::hybrid_bellman_ford(graph, source);
        require(actual.status == expected.status,
                "hybrid and Bellman-Ford disagree on cycle status");
        for (albf::Vertex vertex = 0; vertex < n; ++vertex) {
            require(actual.affected_by_negative_cycle[vertex] ==
                        expected.affected_by_negative_cycle[vertex],
                    "hybrid and Bellman-Ford disagree on cycle closure");
            require_same_distance(
                actual.distance[vertex], expected.distance[vertex],
                "hybrid and Bellman-Ford distances disagree");
        }
    }
}

void test_negative_edge_normalization() {
    albf::DirectedGraph graph(5);
    const albf::EdgeId e01 = graph.add_edge(0, 1, -5.0);
    const albf::EdgeId e02 = graph.add_edge(0, 2, -2.0);
    const albf::EdgeId e04 = graph.add_edge(0, 4, 7.0);
    graph.add_edge(2, 3, 1.0);
    graph.add_edge(3, 4, -1.0);

    const albf::NegativeEdgeNormalization normalized =
        albf::normalize_negative_edges(graph);
    require(normalized.original_vertex_count == 5 &&
                normalized.graph.vertex_count() == 9,
            "normalization must add two vertices per negative tail");
    require(normalized.graph.edge_count() == graph.edge_count() + 4,
            "normalization edge count is not m+2k");
    require(normalized.negative_edges.size() == 2,
            "normalization did not create one negative edge per tail");

    for (albf::Vertex vertex = 0; vertex < 5; ++vertex) {
        require(normalized.original_to_normalized[vertex] == vertex &&
                    normalized.normalized_to_original[vertex] == vertex,
                "normalization did not preserve original vertex IDs");
    }

    std::vector<std::size_t> incident_negative(
        normalized.graph.vertex_count(), 0);
    for (const albf::Edge& edge : normalized.graph.edges()) {
        if (edge.weight < 0.0) {
            ++incident_negative[edge.from];
            ++incident_negative[edge.to];
            require(normalized.graph.outgoing_edges(edge.from).size() == 1,
                    "negative-edge tail has another outgoing edge");
            require(normalized.graph.incoming_edges(edge.to).size() == 1,
                    "negative-edge head has another incoming edge");
        }
    }
    for (albf::Vertex vertex = 0;
         vertex < normalized.graph.vertex_count(); ++vertex) {
        require(incident_negative[vertex] <= 1,
                "a normalized vertex is incident to two negative edges");
        if (normalized.negative_edge_from_tail[vertex].has_value()) {
            const albf::EdgeId id =
                *normalized.negative_edge_from_tail[vertex];
            require(normalized.graph.edge(id).from == vertex &&
                        normalized.graph.edge(id).weight < 0.0,
                    "tail-to-negative-edge metadata is invalid");
        }
    }

    for (albf::EdgeId original_id = 0;
         original_id < graph.edge_count(); ++original_id) {
        const albf::Edge& original = graph.edge(original_id);
        const std::vector<albf::EdgeId>& path =
            normalized.original_edge_paths[original_id];
        require(path.size() == (original.weight < 0.0 ? 3U : 1U),
                "original edge has the wrong normalized path length");
        require(normalized.graph.edge(path.front()).from == original.from &&
                    normalized.graph.edge(path.back()).to == original.to,
                "normalized replacement path has wrong endpoints");
        double weight = 0.0;
        for (std::size_t index = 0; index < path.size(); ++index) {
            const albf::Edge& replacement = normalized.graph.edge(path[index]);
            weight += replacement.weight;
            if (index + 1 < path.size()) {
                require(replacement.to ==
                            normalized.graph.edge(path[index + 1]).from,
                        "normalized replacement edges are not contiguous");
            }
        }
        require(weight == original.weight,
                "normalized replacement path changed edge weight");
    }
    require(normalized.original_edge_paths[e01][1] ==
                normalized.original_edge_paths[e02][1] &&
                normalized.original_edge_paths[e04].size() == 1,
            "negative edges from one tail must share the unique bridge");

    for (std::size_t hops = 0; hops <= 3; ++hops) {
        const albf::HopBoundedResult original =
            albf::hop_bounded_shortest_paths(graph, 0, hops);
        const albf::HopBoundedResult transformed =
            albf::hop_bounded_shortest_paths(normalized.graph, 0, hops);
        const std::vector<double> projected =
            albf::project_normalized_distances(normalized,
                                                transformed.distance);
        for (albf::Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
            require_same_distance(
                projected[vertex], original.distance[vertex],
                "normalization changed an h-negative-hop distance");
        }
    }

    const albf::HopBoundedResult transformed =
        albf::hop_bounded_shortest_paths(normalized.graph, 0, 2);
    const std::vector<std::optional<albf::Vertex>> predecessors =
        albf::project_normalized_predecessors(normalized,
                                              transformed.predecessor);
    require(!predecessors[0].has_value() && predecessors[1] == 0 &&
                predecessors[2] == 0 && predecessors[3] == 2 &&
                predecessors[4] == 3,
            "projected predecessors did not contract normalization gadgets");

    require_throws<std::invalid_argument>(
        [&] {
            static_cast<void>(albf::project_normalized_distances(
                normalized, std::vector<double>(1)));
        },
        "projection must reject a wrong-sized distance vector");
}

void test_randomized_normalization_equivalence() {
    std::mt19937 random(0x4e4f524dU);
    for (std::size_t trial = 0; trial < 80; ++trial) {
        const std::size_t n = 1 + random() % 6;
        albf::DirectedGraph graph(n);
        const std::size_t m = random() % (n * n + 1);
        std::vector<bool> negative_tail(n, false);
        for (std::size_t edge_index = 0; edge_index < m; ++edge_index) {
            const albf::Vertex from = random() % n;
            const double weight =
                static_cast<int>(random() % 11) - 5;
            graph.add_edge(from, random() % n, weight);
            if (weight < 0.0) {
                negative_tail[from] = true;
            }
        }

        std::size_t negative_tail_count = 0;
        for (const bool is_negative : negative_tail) {
            negative_tail_count += is_negative ? 1U : 0U;
        }
        const albf::NegativeEdgeNormalization normalized =
            albf::normalize_negative_edges(graph);
        require(normalized.graph.vertex_count() ==
                    n + 2 * negative_tail_count &&
                    normalized.graph.edge_count() ==
                        m + 2 * negative_tail_count,
                "random normalization has incorrect graph size");

        const albf::Vertex source = random() % n;
        for (std::size_t hops = 0; hops <= 3; ++hops) {
            const albf::HopBoundedResult original =
                albf::hop_bounded_shortest_paths(graph, source, hops);
            const albf::HopBoundedResult transformed =
                albf::hop_bounded_shortest_paths(normalized.graph, source,
                                                  hops);
            const std::vector<double> projected =
                albf::project_normalized_distances(normalized,
                                                    transformed.distance);
            for (albf::Vertex vertex = 0; vertex < n; ++vertex) {
                require_same_distance(
                    projected[vertex], original.distance[vertex],
                    "random normalization changed a hop-bounded distance");
            }
        }

        const albf::SsspResult original_full =
            albf::bellman_ford(graph, source);
        const albf::SsspResult normalized_full =
            albf::hybrid_bellman_ford(normalized.graph, source);
        const std::vector<double> projected_full =
            albf::project_normalized_distances(normalized,
                                                normalized_full.distance);
        for (albf::Vertex vertex = 0; vertex < n; ++vertex) {
            require_same_distance(
                projected_full[vertex], original_full.distance[vertex],
                "random normalization changed an unrestricted distance");
            require(normalized_full.affected_by_negative_cycle[vertex] ==
                        original_full.affected_by_negative_cycle[vertex],
                    "random normalization changed a negative-cycle closure");
        }
    }
}

void test_validation_and_empty_graph() {
    albf::DirectedGraph graph(2);
    graph.add_edge(0, 1, -1.0);

    require_throws<std::out_of_range>(
        [&] {
            static_cast<void>(albf::hop_bounded_shortest_paths(graph, 2, 1));
        },
        "bounded hybrid must reject an invalid source");
    require_throws<std::invalid_argument>(
        [&] {
            static_cast<void>(albf::hop_bounded_shortest_paths(
                graph, std::vector<albf::DistanceSeed>{}, 1));
        },
        "bounded hybrid must reject an empty explicit seed set");
    require_throws<std::invalid_argument>(
        [&] {
            static_cast<void>(albf::hop_bounded_shortest_paths(
                graph,
                std::vector<albf::DistanceSeed>{{
                    0, std::numeric_limits<double>::infinity()}},
                1));
        },
        "bounded hybrid must reject a non-finite seed label");
    require_throws<std::invalid_argument>(
        [&] {
            static_cast<void>(albf::hybrid_bellman_ford(
                graph, 0, albf::RelaxationTolerance{-1.0, 0.0}));
        },
        "full hybrid must reject an invalid tolerance");

    albf::DirectedGraph empty(0);
    require(albf::all_vertices_hop_bounded_shortest_paths(empty, 3)
                .distance.empty(),
            "all-vertices bounded query should support an empty graph");
    require(albf::hybrid_bellman_ford_all_vertices(empty).distance.empty(),
            "all-vertices full query should support an empty graph");
    const albf::NegativeEdgeNormalization normalized =
        albf::normalize_negative_edges(empty);
    require(normalized.graph.vertex_count() == 0 &&
                normalized.graph.edge_count() == 0,
            "normalizing an empty graph should produce an empty graph");
}

}  // namespace

int main() {
    try {
        test_exact_hop_layers_and_predecessors();
        test_multisource_and_all_vertices_initialization();
        test_k_vs_k_plus_one_negative_cycle_detection();
        test_hop_distances_against_layered_reference();
        test_full_hybrid_against_bellman_ford();
        test_negative_edge_normalization();
        test_randomized_normalization_equivalence();
        test_validation_and_empty_graph();
    } catch (const std::exception& error) {
        std::cerr << "hybrid_test failed: " << error.what() << '\n';
        return 1;
    }

    std::cout << "hybrid_test passed\n";
    return 0;
}
