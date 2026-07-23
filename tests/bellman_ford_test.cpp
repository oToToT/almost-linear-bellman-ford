#include "albf/sssp.hpp"

#include <cmath>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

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

void test_shortest_paths_and_adjacency() {
    albf::DirectedGraph graph(6);
    const albf::EdgeId first = graph.add_edge(0, 1, 6.0);
    graph.add_edge(0, 2, 7.0);
    graph.add_edge(1, 2, 8.0);
    graph.add_edge(1, 3, 5.0);
    graph.add_edge(1, 4, -4.0);
    graph.add_edge(2, 3, -3.0);
    graph.add_edge(2, 4, 9.0);
    graph.add_edge(3, 1, -2.0);
    graph.add_edge(4, 0, 2.0);
    graph.add_edge(4, 3, 7.0);

    require(first == 0, "edge IDs start at zero");
    require(graph.edge(first).from == 0 && graph.edge(first).to == 1,
            "edge lookup preserves endpoints");
    require(graph.outgoing_edges(0).size() == 2,
            "outgoing adjacency contains both edges");
    require(graph.incoming_edges(3).size() == 3,
            "incoming adjacency contains all edges");

    const albf::SsspResult result = albf::bellman_ford(graph, 0);
    require(!result.has_reachable_negative_cycle(),
            "negative edges alone do not imply a negative cycle");

    const double expected[] = {0.0, 2.0, 7.0, 4.0, -2.0};
    for (albf::Vertex vertex = 0; vertex < 5; ++vertex) {
        require(result.distance[vertex] == expected[vertex],
                "classic Bellman-Ford distance mismatch");
        require(!result.affected_by_negative_cycle[vertex],
                "bounded vertex marked cycle-affected");
    }
    require(std::isinf(result.distance[5]) && result.distance[5] > 0.0,
            "unreachable vertex must have +infinity distance");
    require(!result.predecessor[0].has_value(),
            "source predecessor must be empty");
    require(result.predecessor[1] == 3 && result.predecessor[2] == 0 &&
                result.predecessor[3] == 2 && result.predecessor[4] == 1,
            "predecessors must describe the shortest-path tree");
    require(!result.predecessor[5].has_value(),
            "unreachable predecessor must be empty");
}

void test_reachable_negative_cycle_marks_exact_downstream_set() {
    albf::DirectedGraph graph(6);
    graph.add_edge(0, 1, 1.0);
    graph.add_edge(1, 2, 1.0);
    graph.add_edge(2, 1, -3.0);
    graph.add_edge(2, 3, 5.0);
    graph.add_edge(3, 4, 2.0);
    graph.add_edge(0, 5, 9.0);

    const albf::SsspResult result = albf::bellman_ford(graph, 0);
    require(result.status == albf::SsspStatus::reachable_negative_cycle,
            "reachable negative cycle must set status");

    for (const albf::Vertex vertex : {1U, 2U, 3U, 4U}) {
        require(result.affected_by_negative_cycle[vertex],
                "cycle or downstream vertex was not marked");
        require(std::isinf(result.distance[vertex]) &&
                    result.distance[vertex] < 0.0,
                "cycle-affected distance must be -infinity");
        require(!result.predecessor[vertex].has_value(),
                "cycle-affected predecessor must be undefined");
    }
    require(!result.affected_by_negative_cycle[0] &&
                !result.affected_by_negative_cycle[5],
            "vertices outside the cycle's downstream closure were marked");
    require(result.distance[0] == 0.0 && result.distance[5] == 9.0,
            "bounded distances must survive cycle reporting");
}

void test_unreachable_negative_cycle_is_ignored() {
    albf::DirectedGraph graph(5);
    graph.add_edge(0, 1, 2.0);
    graph.add_edge(2, 3, -1.0);
    graph.add_edge(3, 2, -1.0);
    graph.add_edge(3, 4, 1.0);

    const albf::SsspResult result = albf::bellman_ford(graph, 0);
    require(result.status == albf::SsspStatus::success,
            "unreachable negative cycle must not affect source query");
    for (const albf::Vertex vertex : {2U, 3U, 4U}) {
        require(std::isinf(result.distance[vertex]) &&
                    result.distance[vertex] > 0.0,
                "unreachable cycle component must stay unreachable");
        require(!result.affected_by_negative_cycle[vertex],
                "unreachable cycle component must not be marked");
    }
}

void test_negative_self_loop_can_affect_source() {
    albf::DirectedGraph graph(2);
    graph.add_edge(0, 0, -1.0);
    graph.add_edge(0, 1, 4.0);

    const albf::SsspResult result = albf::bellman_ford(graph, 0);
    require(result.affected_by_negative_cycle[0] &&
                result.affected_by_negative_cycle[1],
            "source self-loop must affect source and downstream vertices");
}

void test_validation_and_tolerance_policy() {
    albf::DirectedGraph graph(2);
    graph.add_edge(0, 1, 0.0);
    graph.add_edge(1, 1, -0.5);

    require(albf::bellman_ford(graph, 0).has_reachable_negative_cycle(),
            "exact default policy must detect a representable negative cycle");
    const albf::SsspResult tolerant =
        albf::bellman_ford(graph, 0, albf::RelaxationTolerance{0.6, 0.0});
    require(!tolerant.has_reachable_negative_cycle(),
            "opt-in absolute tolerance must suppress sub-tolerance changes");

    require_throws<std::out_of_range>(
        [&] { static_cast<void>(albf::bellman_ford(graph, 2)); },
        "invalid source must be rejected");
    require_throws<std::invalid_argument>(
        [&] {
            static_cast<void>(albf::bellman_ford(
                graph, 0, albf::RelaxationTolerance{-1.0, 0.0}));
        },
        "negative tolerance must be rejected");
    require_throws<std::invalid_argument>(
        [&] {
            graph.add_edge(0, 1, std::numeric_limits<double>::infinity());
        },
        "infinite edge weight must be rejected");
    require_throws<std::invalid_argument>(
        [&] {
            graph.add_edge(0, 1, std::numeric_limits<double>::quiet_NaN());
        },
        "NaN edge weight must be rejected");
    require_throws<std::out_of_range>(
        [&] { graph.add_edge(0, 2, 1.0); },
        "invalid edge endpoint must be rejected");
    require_throws<std::out_of_range>(
        [&] { static_cast<void>(graph.incoming_edges(2)); },
        "invalid adjacency vertex must be rejected");
    require_throws<std::out_of_range>(
        [&] { static_cast<void>(graph.edge(graph.edge_count())); },
        "invalid edge ID must be rejected");

    albf::DirectedGraph empty(0);
    require_throws<std::out_of_range>(
        [&] { static_cast<void>(albf::bellman_ford(empty, 0)); },
        "an empty graph has no valid source");
}

}  // namespace

int main() {
    try {
        test_shortest_paths_and_adjacency();
        test_reachable_negative_cycle_marks_exact_downstream_set();
        test_unreachable_negative_cycle_is_ignored();
        test_negative_self_loop_can_affect_source();
        test_validation_and_tolerance_policy();
    } catch (const std::exception& error) {
        std::cerr << "bellman_ford_test failed: " << error.what() << '\n';
        return 1;
    }

    std::cout << "bellman_ford_test passed\n";
    return 0;
}
