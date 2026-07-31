#include "albf/sssp.hpp"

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
        throw std::runtime_error(message + " (wrong exception)");
    }
    throw std::runtime_error(message + " (no exception)");
}

void require_label(
    const albf::SsspResult& result,
    albf::Vertex vertex,
    albf::DistanceKind kind,
    albf::Weight value,
    const std::string& message) {
    const albf::DistanceLabel& actual = result.distance[vertex];
    require(actual.kind == kind, message + " (kind)");
    if (kind == albf::DistanceKind::finite) {
        require(actual.value == value, message + " (value)");
    }
}

void test_graph_and_shortest_paths() {
    albf::DirectedGraph graph(6);
    const albf::EdgeId first = graph.add_edge(0, 1, 6);
    graph.add_edge(0, 2, 7);
    graph.add_edge(1, 2, 8);
    graph.add_edge(1, 3, 5);
    graph.add_edge(1, 4, -4);
    graph.add_edge(2, 3, -3);
    graph.add_edge(2, 4, 9);
    graph.add_edge(3, 1, -2);
    graph.add_edge(4, 0, 2);
    graph.add_edge(4, 3, 7);
    const albf::EdgeId parallel = graph.add_edge(0, 1, 20);

    require(graph.vertex_count() == 6 && graph.edge_count() == 11,
            "graph sizes");
    require(first == 0 && parallel == 10, "stable edge IDs");
    require(graph.edge(first).from == 0 &&
                graph.edge(first).to == 1 &&
                graph.edge(first).weight == 6,
            "edge lookup");
    require(graph.edges()[parallel].weight == 20, "parallel edge");
    require(graph.outgoing_edges(0).size() == 3, "outgoing adjacency");

    const albf::SsspResult result = albf::bellman_ford(graph, 0);
    require(result.status == albf::SsspStatus::success,
            "ordinary graph status");
    const albf::Weight expected[] = {0, 2, 7, 4, -2};
    for (albf::Vertex vertex = 0; vertex < 5; ++vertex) {
        require_label(result, vertex, albf::DistanceKind::finite,
                      expected[vertex], "shortest path");
    }
    require_label(result, 5, albf::DistanceKind::unreachable, 0,
                  "unreachable vertex");
}

void test_sparse_vertex_universe_adjacency() {
    constexpr std::size_t vertex_count = 1000000000;
    constexpr albf::Vertex tail = vertex_count - 1;
    albf::DirectedGraph graph(vertex_count);
    const albf::EdgeId first = graph.add_edge(tail, 17, 3);
    require(graph.outgoing_edges(tail).size() == 1,
            "sparse-universe initial adjacency");

    const albf::EdgeId second = graph.add_edge(tail, 23, 4);
    const albf::EdgeIdRange outgoing = graph.outgoing_edges(tail);
    require(outgoing.size() == 2,
            "sparse-universe adjacency rebuild after insertion");
    require(*outgoing.begin() == first && *(outgoing.begin() + 1) == second,
            "sparse-universe adjacency preserves stable edge order");
    require(graph.outgoing_edges(vertex_count / 2).empty(),
            "sparse-universe empty adjacency");
}

void test_stats_and_adversarial_chain_identity() {
    constexpr std::size_t vertex_count = 32;
    albf::DirectedGraph chain(vertex_count);
    for (albf::Vertex vertex = vertex_count - 1; vertex > 0; --vertex) {
        chain.add_edge(vertex - 1, vertex, -1);
    }

    albf::BellmanFordStats stats{99, 99};
    const albf::SsspResult measured = albf::bellman_ford(chain, 0, stats);
    const albf::SsspResult unmeasured = albf::bellman_ford(chain, 0);

    require(measured.status == albf::SsspStatus::success &&
                unmeasured.status == measured.status,
            "instrumented Bellman-Ford status");
    for (albf::Vertex vertex = 0; vertex < vertex_count; ++vertex) {
        require_label(measured, vertex, albf::DistanceKind::finite,
                      -static_cast<albf::Weight>(vertex),
                      "instrumented chain distance");
        require(unmeasured.distance[vertex].kind ==
                    measured.distance[vertex].kind &&
                    unmeasured.distance[vertex].value ==
                    measured.distance[vertex].value,
                "instrumented and original APIs agree");
    }

    require(stats.relaxation_passes == vertex_count - 1,
            "descending chain needs n-1 Bellman-Ford passes");
    const std::uint64_t expected_scans =
        static_cast<std::uint64_t>(vertex_count) *
        static_cast<std::uint64_t>(chain.edge_count());
    require(stats.edge_scans == expected_scans,
            "descending chain scans exactly n*m edges");
}

void test_stats_include_negative_cycle_closure() {
    albf::DirectedGraph graph(3);
    graph.add_edge(0, 1, 0);
    graph.add_edge(1, 1, -1);
    graph.add_edge(1, 2, 0);

    albf::BellmanFordStats stats;
    const albf::SsspResult result = albf::bellman_ford(graph, 0, stats);
    require(result.status == albf::SsspStatus::reachable_negative_cycle,
            "instrumented negative-cycle status");
    require(stats.relaxation_passes == 2,
            "negative self-loop uses every relaxation pass");
    // Two relaxation passes and one witness scan inspect all three edges.
    // The downstream traversal then inspects the self-loop and edge to vertex 2.
    require(stats.edge_scans == 11,
            "edge scans include the downstream negative-cycle closure");
}

void test_negative_cycle_downstream_closure() {
    albf::DirectedGraph graph(8);
    graph.add_edge(0, 1, 1);
    graph.add_edge(1, 2, 1);
    graph.add_edge(2, 1, -3);
    graph.add_edge(2, 3, 5);
    graph.add_edge(3, 4, 2);
    graph.add_edge(2, 5, 1);
    graph.add_edge(0, 6, 9);

    const albf::SsspResult result = albf::bellman_ford(graph, 0);
    require(result.status == albf::SsspStatus::reachable_negative_cycle,
            "reachable negative cycle status");
    for (const albf::Vertex vertex : {1U, 2U, 3U, 4U, 5U}) {
        require_label(result, vertex,
                      albf::DistanceKind::negative_infinity, 0,
                      "cycle/downstream classification");
    }
    require_label(result, 0, albf::DistanceKind::finite, 0,
                  "source outside downstream closure");
    require_label(result, 6, albf::DistanceKind::finite, 9,
                  "finite branch outside closure");
    require_label(result, 7, albf::DistanceKind::unreachable, 0,
                  "unreachable vertex outside closure");
}

void test_unreachable_cycle_and_zero_cycles() {
    albf::DirectedGraph unreachable(5);
    unreachable.add_edge(0, 1, 2);
    unreachable.add_edge(2, 3, -1);
    unreachable.add_edge(3, 2, -1);
    unreachable.add_edge(3, 4, 1);

    const albf::SsspResult first = albf::bellman_ford(unreachable, 0);
    require(first.status == albf::SsspStatus::success,
            "unreachable negative cycle ignored");
    for (albf::Vertex vertex = 2; vertex < 5; ++vertex) {
        require_label(first, vertex, albf::DistanceKind::unreachable, 0,
                      "unreachable cycle component");
    }

    albf::DirectedGraph zero(4);
    zero.add_edge(0, 1, 5);
    zero.add_edge(0, 1, 3);
    zero.add_edge(1, 2, -2);
    zero.add_edge(2, 1, 2);
    zero.add_edge(2, 2, 0);
    zero.add_edge(2, 3, 4);

    const albf::SsspResult second = albf::bellman_ford(zero, 0);
    require(second.status == albf::SsspStatus::success,
            "zero-weight cycles are bounded");
    const albf::Weight expected[] = {0, 3, 1, 5};
    for (albf::Vertex vertex = 0; vertex < 4; ++vertex) {
        require_label(second, vertex, albf::DistanceKind::finite,
                      expected[vertex], "zero-cycle distance");
    }
}

void test_self_loop_and_large_fanout() {
    constexpr std::size_t fanout = 128;
    albf::DirectedGraph graph(fanout + 3);
    graph.add_edge(0, 1, 0);
    graph.add_edge(1, 1, -1);
    for (albf::Vertex vertex = 2; vertex < fanout + 2; ++vertex) {
        graph.add_edge(1, vertex, static_cast<albf::Weight>(vertex));
        graph.add_edge(vertex, fanout + 2, 0);
    }

    const albf::SsspResult result = albf::bellman_ford(graph, 0);
    require_label(result, 0, albf::DistanceKind::finite, 0,
                  "fanout source");
    for (albf::Vertex vertex = 1; vertex < graph.vertex_count(); ++vertex) {
        require_label(result, vertex,
                      albf::DistanceKind::negative_infinity, 0,
                      "negative self-loop fanout");
    }
}

void test_checked_arithmetic_and_algorithm_overflow() {
    constexpr albf::Weight minimum =
        std::numeric_limits<albf::Weight>::min();
    constexpr albf::Weight maximum =
        std::numeric_limits<albf::Weight>::max();

    require(albf::checked_weight_add(maximum, -1) == maximum - 1,
            "checked addition");
    require(albf::checked_weight_add(minimum, 1) == minimum + 1,
            "checked negative addition");
    require(albf::checked_weight_sub(minimum, minimum) == 0,
            "checked subtraction");
    require(albf::checked_weight_mul(minimum / 2, 2) == minimum,
            "checked multiplication");
    require(albf::checked_weight_mul(maximum, 0) == 0,
            "multiplication by zero");

    require_throws<std::overflow_error>(
        [&] { static_cast<void>(albf::checked_weight_add(maximum, 1)); },
        "addition positive overflow");
    require_throws<std::overflow_error>(
        [&] { static_cast<void>(albf::checked_weight_add(minimum, -1)); },
        "addition negative overflow");
    require_throws<std::overflow_error>(
        [&] { static_cast<void>(albf::checked_weight_sub(minimum, 1)); },
        "subtraction negative overflow");
    require_throws<std::overflow_error>(
        [&] { static_cast<void>(albf::checked_weight_sub(maximum, -1)); },
        "subtraction positive overflow");
    require_throws<std::overflow_error>(
        [&] { static_cast<void>(albf::checked_weight_mul(maximum, 2)); },
        "multiplication positive overflow");
    require_throws<std::overflow_error>(
        [&] { static_cast<void>(albf::checked_weight_mul(minimum, -1)); },
        "multiplication negative overflow");

    albf::DirectedGraph positive(3);
    positive.add_edge(0, 1, maximum);
    positive.add_edge(1, 2, 1);
    require_throws<std::overflow_error>(
        [&] { static_cast<void>(albf::bellman_ford(positive, 0)); },
        "path addition positive overflow");

    albf::DirectedGraph negative(3);
    negative.add_edge(0, 1, minimum);
    negative.add_edge(1, 2, -1);
    require_throws<std::overflow_error>(
        [&] { static_cast<void>(albf::bellman_ford(negative, 0)); },
        "path addition negative overflow");

}

void test_validation() {
    albf::DirectedGraph graph(2);
    graph.add_edge(0, 1, 0);
    require_throws<std::out_of_range>(
        [&] { graph.add_edge(2, 0, 1); }, "invalid from vertex");
    require_throws<std::out_of_range>(
        [&] { graph.add_edge(0, 2, 1); }, "invalid to vertex");
    require_throws<std::out_of_range>(
        [&] { static_cast<void>(graph.edge(1)); }, "invalid edge ID");
    require_throws<std::out_of_range>(
        [&] { static_cast<void>(graph.outgoing_edges(2)); },
        "invalid outgoing vertex");
    require_throws<std::out_of_range>(
        [&] { static_cast<void>(albf::bellman_ford(graph, 2)); },
        "invalid source");

    albf::DirectedGraph empty(0);
    require_throws<std::out_of_range>(
        [&] { static_cast<void>(albf::bellman_ford(empty, 0)); },
        "empty graph source");
}

}  // namespace

int main() {
    try {
        test_graph_and_shortest_paths();
        test_sparse_vertex_universe_adjacency();
        test_stats_and_adversarial_chain_identity();
        test_stats_include_negative_cycle_closure();
        test_negative_cycle_downstream_closure();
        test_unreachable_cycle_and_zero_cycles();
        test_self_loop_and_large_fanout();
        test_checked_arithmetic_and_algorithm_overflow();
        test_validation();
    } catch (const std::exception& error) {
        std::cerr << "bellman_ford_test failed: " << error.what() << '\n';
        return 1;
    }

    std::cout << "bellman_ford_test passed\n";
    return 0;
}
