#include "albf/almost_linear.hpp"
#include "albf/sssp.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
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

void require_same_result(const albf::SsspResult& actual,
                         const albf::SsspResult& expected,
                         const std::string& context) {
    require(actual.status == expected.status,
            context + ": status differs from Bellman--Ford");
    require(actual.distance.size() == expected.distance.size(),
            context + ": distance dimension differs");
    require(actual.affected_by_negative_cycle ==
                expected.affected_by_negative_cycle,
            context + ": negative-cycle affected set differs");
    for (albf::Vertex vertex = 0; vertex < actual.distance.size(); ++vertex) {
        const double left = actual.distance[vertex];
        const double right = expected.distance[vertex];
        if (left == right) {
            continue;
        }
        require(std::isfinite(left) && std::isfinite(right),
                context + ": infinity classification differs at vertex " +
                    std::to_string(vertex));
        const double scale =
            std::max({1.0, std::abs(left), std::abs(right)});
        require(std::abs(left - right) <= 1e-9 * scale,
                context + ": distance differs at vertex " +
                    std::to_string(vertex));
    }
}

void require_predecessor_certificate(const albf::DirectedGraph& graph,
                                     albf::Vertex source,
                                     const albf::SsspResult& result,
                                     const std::string& context) {
    for (albf::Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        if (vertex == source || !std::isfinite(result.distance[vertex]) ||
            result.affected_by_negative_cycle[vertex]) {
            require(!result.predecessor[vertex].has_value(),
                    context + ": root/unbounded vertex has predecessor");
            continue;
        }
        require(result.predecessor[vertex].has_value(),
                context + ": finite non-source vertex lacks predecessor");
        const albf::Vertex predecessor = *result.predecessor[vertex];
        bool witnessed = false;
        for (const albf::EdgeId id : graph.outgoing_edges(predecessor)) {
            const albf::Edge& edge = graph.edge(id);
            if (edge.to != vertex) {
                continue;
            }
            const double candidate = result.distance[predecessor] + edge.weight;
            const double scale = std::max(
                {1.0, std::abs(candidate), std::abs(result.distance[vertex])});
            witnessed = witnessed ||
                        std::abs(candidate - result.distance[vertex]) <=
                            1e-9 * scale;
        }
        require(witnessed,
                context + ": predecessor is not a tight input edge");
    }
}

albf::AlmostLinearOptions test_options(std::uint64_t seed) {
    albf::AlmostLinearOptions options;
    options.random_seed = seed;
    options.parameters.b = 2;
    options.parameters.h = 1;
    options.parameters.base_negative_vertices = 1;
    options.validate_invariants = true;
    return options;
}

albf::DirectedGraph recursive_fixture() {
    albf::DirectedGraph graph(6);
    for (albf::Vertex vertex = 1; vertex < 6; ++vertex) {
        graph.add_edge(0, vertex, static_cast<double>(10 * vertex));
        graph.add_edge(vertex, vertex - 1, -9.0);
    }
    graph.add_edge(1, 5, 41.0);
    graph.add_edge(3, 5, 21.0);
    return graph;
}

void test_recursive_pipeline_and_determinism() {
    const albf::DirectedGraph graph = recursive_fixture();
    const albf::SsspResult expected = albf::bellman_ford(graph, 0);
    // With exact ceil(k/b) sampling, this fixture reaches recursion depth two
    // and performs S1--S6 insertion in both parent and child instances.
    const albf::AlmostLinearOptions options = test_options(UINT64_C(3));
    const albf::AlmostLinearResult first =
        albf::almost_linear_bellman_ford(graph, 0, options);
    const albf::AlmostLinearResult second =
        albf::almost_linear_bellman_ford(graph, 0, options);

    require_same_result(first.sssp, expected, "recursive fixture");
    require_same_result(second.sssp, expected,
                        "deterministic recursive fixture");
    require_predecessor_certificate(graph, 0, first.sssp,
                                    "recursive fixture");
    require(first.stats.recursion_calls > 1,
            "low-threshold fixture did not invoke recursive potential SSSP");
    require(first.stats.maximum_recursion_depth >= 2,
            "recursive fixture did not exercise a copied child forest");
    require(first.stats.total_recursive_potential_calls > 0 &&
                first.stats.total_shortcut_rounds > 0 &&
                first.stats.total_shortcuts_added > 0,
            "recursive fixture omitted a theorem shortcutting stage: calls=" +
                std::to_string(first.stats.total_recursive_potential_calls) +
                ", rounds=" +
                std::to_string(first.stats.total_shortcut_rounds) +
                ", edges=" +
                std::to_string(first.stats.total_shortcuts_added));
    require(first.stats.used_nonpaper_parameters,
            "test parameter overrides were reported as paper parameters");
    require(!first.stats.used_exact_resource_fallback &&
                !first.stats.used_exact_safety_fallback,
            "recursive forest handoff fell back to an exact safety solver");
    require(first.stats.recursion_calls == second.stats.recursion_calls &&
                first.stats.maximum_recursion_depth ==
                    second.stats.maximum_recursion_depth &&
                first.stats.total_shortcut_rounds ==
                    second.stats.total_shortcut_rounds &&
                first.stats.total_shortcuts_added ==
                    second.stats.total_shortcuts_added,
            "fixed random seed did not reproduce structural statistics");
}

albf::DirectedGraph auxiliary_constraint_regression_fixture() {
    constexpr std::size_t q = 6;
    albf::DirectedGraph graph(4 * q);
    const albf::Vertex head_base = q;
    const albf::Vertex backward_base = 2 * q;
    const albf::Vertex forward_base = 3 * q;

    for (albf::Vertex vertex = 0; vertex < q; ++vertex) {
        graph.add_edge(vertex, head_base + vertex, -1.0);
    }
    for (albf::Vertex offset = 0; offset + 1 < q; ++offset) {
        graph.add_edge(backward_base + offset,
                       backward_base + offset + 1, 0.0);
        graph.add_edge(forward_base + offset,
                       forward_base + offset + 1, 0.0);
    }
    for (albf::Vertex vertex = 0; vertex < q; ++vertex) {
        graph.add_edge(backward_base + q - 1, vertex, 0.0);
        graph.add_edge(head_base + vertex, forward_base, 0.0);
    }
    return graph;
}

void test_recursive_auxiliary_constraints_remain_feasible() {
    constexpr albf::Vertex source = 12;
    const albf::DirectedGraph graph =
        auxiliary_constraint_regression_fixture();
    const albf::SsspResult expected = albf::bellman_ford(graph, source);
    albf::AlmostLinearOptions options = test_options(UINT64_C(3));
    options.materialized_vertex_limit = 0;
    options.materialized_edge_limit = 0;
    options.maximum_recursion_depth = 0;

    const albf::AlmostLinearResult actual =
        albf::almost_linear_bellman_ford(graph, source, options);
    require_same_result(actual.sssp, expected,
                        "recursive auxiliary-constraint regression");
    require_predecessor_certificate(
        graph, source, actual.sssp,
        "recursive auxiliary-constraint regression");
    require(actual.stats.recursion_calls > 1 &&
                actual.stats.total_recursive_potential_calls > 0 &&
                actual.stats.total_shortcut_rounds > 0,
            "auxiliary-constraint regression did not enter the recursive "
            "shortcut pipeline");
    require(!actual.stats.used_exact_resource_fallback &&
                !actual.stats.used_exact_safety_fallback,
            "auxiliary-constraint regression left the theorem path");
}

albf::DirectedGraph neutralized_stable_macro_regression_fixture() {
    albf::DirectedGraph graph(12);
    graph.add_edge(0, 1, -2.0);
    graph.add_edge(1, 2, 37.0);
    graph.add_edge(2, 3, -9.0);
    graph.add_edge(3, 4, -16.0);
    graph.add_edge(4, 5, 46.0);
    graph.add_edge(5, 6, 6.0);
    graph.add_edge(6, 7, 13.0);
    graph.add_edge(7, 8, -72.0);
    graph.add_edge(8, 9, 73.0);
    graph.add_edge(9, 10, -53.0);
    graph.add_edge(10, 11, 88.0);
    graph.add_edge(0, 3, 1.0);
    graph.add_edge(0, 10, -53.0);
    graph.add_edge(1, 6, 30.0);
    graph.add_edge(1, 7, 39.0);
    graph.add_edge(1, 10, -46.0);
    graph.add_edge(2, 1, -17.0);
    graph.add_edge(2, 4, -28.0);
    graph.add_edge(2, 7, 9.0);
    graph.add_edge(2, 11, 19.0);
    graph.add_edge(4, 8, -36.0);
    graph.add_edge(4, 10, -32.0);
    graph.add_edge(5, 1, -10.0);
    graph.add_edge(5, 2, 3.0);
    graph.add_edge(5, 3, -14.0);
    graph.add_edge(5, 4, -36.0);
    graph.add_edge(5, 11, 23.0);
    graph.add_edge(6, 8, -65.0);
    graph.add_edge(7, 2, 2.0);
    graph.add_edge(7, 3, -17.0);
    graph.add_edge(7, 9, -9.0);
    graph.add_edge(7, 10, -74.0);
    graph.add_edge(8, 7, 82.0);
    graph.add_edge(9, 11, 28.0);
    graph.add_edge(10, 1, 47.0);
    graph.add_edge(10, 4, 39.0);
    graph.add_edge(10, 5, 75.0);
    graph.add_edge(10, 9, 68.0);
    graph.add_edge(11, 0, -20.0);
    graph.add_edge(11, 3, -32.0);
    graph.add_edge(11, 4, -45.0);
    return graph;
}

void test_neutralized_stable_macro_child_import() {
    const albf::DirectedGraph graph =
        neutralized_stable_macro_regression_fixture();
    const albf::SsspResult expected = albf::bellman_ford(graph, 0);
    require(expected.status == albf::SsspStatus::success,
            "neutralized-macro regression unexpectedly has a negative cycle");

    albf::AlmostLinearOptions options =
        test_options(UINT64_C(11400714819323215987));
    options.validate_invariants = false;
    const albf::AlmostLinearResult actual =
        albf::almost_linear_bellman_ford(graph, 0, options);
    require_same_result(actual.sssp, expected,
                        "neutralized stable-macro child import");
    require(actual.stats.recursion_calls > 1 &&
                actual.stats.total_shortcut_rounds > 0,
            "neutralized-macro regression did not enter recursion");
    require(!actual.stats.used_exact_resource_fallback &&
                !actual.stats.used_exact_safety_fallback,
            "neutralized stable macro forced an exact fallback");
}

albf::DirectedGraph random_potential_graph(std::mt19937_64& random,
                                           std::size_t n) {
    std::uniform_int_distribution<int> potential_distribution(-15, 15);
    std::uniform_int_distribution<int> reduced_distribution(0, 7);
    std::bernoulli_distribution include(0.34);
    std::vector<double> potential(n, 0.0);
    for (double& value : potential) {
        value = static_cast<double>(potential_distribution(random));
    }

    albf::DirectedGraph graph(n);
    for (albf::Vertex vertex = 1; vertex < n; ++vertex) {
        const double reduced =
            static_cast<double>(reduced_distribution(random));
        graph.add_edge(vertex - 1, vertex,
                       reduced + potential[vertex] -
                           potential[vertex - 1]);
    }
    for (albf::Vertex from = 0; from < n; ++from) {
        for (albf::Vertex to = 0; to < n; ++to) {
            if (from == to || !include(random)) {
                continue;
            }
            const double reduced =
                static_cast<double>(reduced_distribution(random));
            graph.add_edge(from, to,
                           reduced + potential[to] - potential[from]);
        }
    }
    return graph;
}

void test_random_differential() {
    std::mt19937_64 random(UINT64_C(0xd1b54a32d192ed03));
    for (std::size_t trial = 0; trial < 24; ++trial) {
        const std::size_t n = 4 + trial % 4;
        const albf::DirectedGraph graph =
            random_potential_graph(random, n);
        const albf::SsspResult expected = albf::bellman_ford(graph, 0);
        const albf::AlmostLinearResult actual =
            albf::almost_linear_bellman_ford(
                graph, 0,
                test_options(UINT64_C(0x9e3779b97f4a7c15) + trial));
        require_same_result(actual.sssp, expected,
                            "random potential graph " +
                                std::to_string(trial));
        require_predecessor_certificate(
            graph, 0, actual.sssp,
            "random potential graph " + std::to_string(trial));
    }
}

void test_cycles_and_unreachable_projection() {
    // With exactly two negative tails the driver goes straight to its
    // certified two-hop terminal phase.  The third-hop improvement must be
    // classified by linear forward closure, not by a k-hop safety fallback.
    {
        albf::DirectedGraph graph(3);
        graph.add_edge(0, 1, -1.0);
        graph.add_edge(1, 2, -1.0);
        graph.add_edge(2, 0, 1.0);
        const albf::SsspResult expected = albf::bellman_ford(graph, 0);
        const albf::AlmostLinearResult actual =
            albf::almost_linear_bellman_ford(
                graph, 0, test_options(UINT64_C(10)));
        require_same_result(actual.sssp, expected,
                            "terminal extra-hop negative cycle");
        require(!actual.stats.used_exact_safety_fallback,
                "terminal extra-hop classification used an exact fallback");
    }
    {
        albf::DirectedGraph graph(4);
        graph.add_edge(0, 1, 2.0);
        graph.add_edge(1, 2, -3.0);
        graph.add_edge(2, 1, 1.0);
        graph.add_edge(2, 3, 4.0);
        const albf::SsspResult expected = albf::bellman_ford(graph, 0);
        const albf::AlmostLinearResult actual =
            albf::almost_linear_bellman_ford(
                graph, 0, test_options(UINT64_C(11)));
        require_same_result(actual.sssp, expected,
                            "reachable negative cycle");
    }
    {
        albf::DirectedGraph graph(6);
        graph.add_edge(0, 1, 3.0);
        graph.add_edge(1, 2, -1.0);
        graph.add_edge(3, 4, -2.0);
        graph.add_edge(4, 3, 1.0);
        graph.add_edge(4, 5, 0.0);
        const albf::SsspResult expected = albf::bellman_ford(graph, 0);
        const albf::AlmostLinearResult actual =
            albf::almost_linear_bellman_ford(
                graph, 0, test_options(UINT64_C(12)));
        require_same_result(actual.sssp, expected,
                            "unreachable negative cycle");
        require(actual.sssp.status == albf::SsspStatus::success &&
                    actual.sssp.distance[3] ==
                        std::numeric_limits<double>::infinity(),
                "unreachable cycle poisoned source-local result");
    }

    // Exercise every SCC-wrapper projection dimension in one fixture: a
    // nonzero source, a reachable negative-cycle component with a proper
    // downstream subset, a separate finite branch, and unreachable vertices
    // (including an unreachable negative cycle).
    {
        albf::DirectedGraph graph(10);
        graph.add_edge(0, 1, 2.0);
        graph.add_edge(1, 1, -1.0);
        graph.add_edge(2, 3, 1.0);
        graph.add_edge(3, 4, 2.0);
        graph.add_edge(2, 8, 4.0);
        graph.add_edge(2, 5, 0.0);
        graph.add_edge(5, 6, -2.0);
        graph.add_edge(6, 5, 1.0);
        graph.add_edge(6, 7, 3.0);
        graph.add_edge(9, 9, -1.0);
        const albf::SsspResult expected = albf::bellman_ford(graph, 2);
        const albf::AlmostLinearResult actual =
            albf::almost_linear_bellman_ford(
                graph, 2, test_options(UINT64_C(14)));
        require_same_result(actual.sssp, expected,
                            "mixed SCC projection with nonzero source");
        require_predecessor_certificate(
            graph, 2, actual.sssp,
            "mixed SCC projection with nonzero source");
        require(actual.stats.negative_cycle_sccs_found == 1 &&
                    actual.sssp.affected_by_negative_cycle[5] &&
                    actual.sssp.affected_by_negative_cycle[6] &&
                    actual.sssp.affected_by_negative_cycle[7] &&
                    !actual.sssp.affected_by_negative_cycle[4] &&
                    actual.sssp.distance[0] ==
                        std::numeric_limits<double>::infinity() &&
                    actual.sssp.distance[9] ==
                        std::numeric_limits<double>::infinity(),
                "mixed SCC projection classified the wrong vertices");
    }

    // Regression: this reachable negative cycle used to reach shortcut-tree
    // insertion and fall back to a full k-hop classifier.  The SCC wrapper
    // now obtains the same affected set without leaving the theorem profile.
    {
        albf::DirectedGraph graph(8);
        graph.add_edge(0, 5, -5.0);
        graph.add_edge(1, 5, -3.0);
        graph.add_edge(2, 5, -5.0);
        graph.add_edge(3, 2, -1.0);
        graph.add_edge(4, 1, -3.0);
        graph.add_edge(4, 7, 0.0);
        graph.add_edge(5, 0, 2.0);
        graph.add_edge(5, 4, 5.0);
        graph.add_edge(7, 3, -3.0);
        const albf::SsspResult expected = albf::bellman_ford(graph, 0);
        const albf::AlmostLinearResult actual =
            albf::almost_linear_bellman_ford(
                graph, 0,
                test_options(UINT64_C(11400714819323198542)));
        require_same_result(actual.sssp, expected,
                            "shortcut-tree negative-cycle regression");
        require(!actual.stats.used_exact_safety_fallback,
                "negative-cycle tree regression used a safety fallback");
        require(actual.stats.negative_cycle_sccs_found != 0,
                "negative-cycle tree regression bypassed SCC detection");
    }

    // Regression for the direct-search return-to-tail certificate.  Before
    // the explicit check, the center edge 4 -> 7 and its all-objective return
    // path made the generated out-tree cyclic; insertion rejected it and the
    // driver used an exact safety fallback.  The negative closed walk is now
    // reported before any shortcut mutation and SCC classification remains
    // responsible for the precise affected set.
    {
        albf::DirectedGraph graph(10);
        graph.add_edge(1, 8, 0.0);
        graph.add_edge(1, 3, 4.0);
        graph.add_edge(3, 0, -3.0);
        graph.add_edge(0, 2, -2.0);
        graph.add_edge(8, 4, 0.0);
        graph.add_edge(4, 7, 0.0);
        graph.add_edge(4, 7, 0.0);
        graph.add_edge(7, 8, -5.0);
        graph.add_edge(7, 8, -5.0);
        graph.add_edge(8, 9, -3.0);
        graph.add_edge(8, 9, -3.0);
        graph.add_edge(3, 0, -3.0);
        graph.add_edge(3, 0, -3.0);
        graph.add_edge(0, 3, 4.0);
        graph.add_edge(0, 2, -2.0);
        graph.add_edge(8, 4, 8.0);
        graph.add_edge(8, 7, 3.0);
        graph.add_edge(4, 8, -2.0);
        graph.add_edge(4, 7, -6.0);
        graph.add_edge(7, 4, 4.0);
        graph.add_edge(6, 6, 1.0);
        graph.add_edge(5, 5, 7.0);
        albf::AlmostLinearOptions options =
            test_options(UINT64_C(0x17a061098da9baa5));
        options.validate_invariants = false;
        const albf::SsspResult expected = albf::bellman_ford(graph, 1);
        const albf::AlmostLinearResult actual =
            albf::almost_linear_bellman_ford(graph, 1, options);
        require_same_result(actual.sssp, expected,
                            "return-to-tail negative-cycle certificate");
        require(!actual.stats.used_exact_safety_fallback &&
                    !actual.stats.used_exact_resource_fallback,
                "return-to-tail certificate left the theorem profile");
        require(actual.stats.negative_cycle_sccs_found != 0,
                "return-to-tail certificate bypassed SCC detection");
    }

    // The old bridge fallback took Theta(km) on this family: every reachable
    // singleton SCC has a negative self-loop.  Candidate SCC inputs are now
    // edge-disjoint and each is checked once, followed by one clean solve for
    // the source SCC.
    {
        // Keep the concrete test modest: with the deliberately tiny b=2,h=1
        // engineering profile, the explicit recursive child expands by a
        // constant factor at every halving level.  The family and size-sum
        // assertions are parameterized, so 32 still catches whole-graph-per-
        // SCC regressions without making this unit test a stress benchmark.
        constexpr std::size_t cycle_count = 16;
        albf::DirectedGraph graph(cycle_count + 1);
        for (albf::Vertex vertex = 1; vertex <= cycle_count; ++vertex) {
            graph.add_edge(0, vertex, 0.0);
            graph.add_edge(vertex, vertex, -1.0);
        }
        const albf::SsspResult expected = albf::bellman_ford(graph, 0);
        const albf::AlmostLinearResult actual =
            albf::almost_linear_bellman_ford(
                graph, 0, test_options(UINT64_C(13)));
        require_same_result(actual.sssp, expected,
                            "many disjoint negative-cycle SCCs");
        require(actual.stats.negative_cycle_scc_checks == cycle_count &&
                    actual.stats.negative_cycle_sccs_found == cycle_count,
                "negative-cycle SCC family was not classified componentwise");
        std::size_t depth_zero_vertices = 0;
        std::size_t depth_zero_edges = 0;
        std::size_t depth_zero_instances = 0;
        for (const albf::AlmostLinearRecursionStats& instance :
             actual.stats.instances) {
            if (instance.depth != 0) {
                continue;
            }
            ++depth_zero_instances;
            depth_zero_vertices += instance.input_vertices;
            depth_zero_edges += instance.input_edges;
        }
        require(depth_zero_instances == cycle_count + 2 &&
                    depth_zero_vertices <= 2 * graph.vertex_count() &&
                    depth_zero_edges <= 2 * graph.edge_count(),
                "SCC probes duplicated the full input instead of disjoint "
                "components");
        require(!actual.stats.used_exact_safety_fallback,
                "negative-cycle SCC family used a safety fallback");
    }
}

void test_random_general_graphs() {
    std::mt19937_64 random(UINT64_C(0xa0761d6478bd642f));
    std::uniform_int_distribution<int> weight(-6, 8);
    std::bernoulli_distribution include(0.30);
    for (std::size_t trial = 0; trial < 48; ++trial) {
        const std::size_t n = 4 + trial % 5;
        albf::DirectedGraph graph(n);
        // Make every vertex source-reachable while retaining arbitrary
        // negative cycles through the remaining random edges.
        for (albf::Vertex vertex = 1; vertex < n; ++vertex) {
            graph.add_edge(vertex - 1, vertex,
                           static_cast<double>(weight(random)));
        }
        for (albf::Vertex from = 0; from < n; ++from) {
            for (albf::Vertex to = 0; to < n; ++to) {
                if (from == to || !include(random)) {
                    continue;
                }
                graph.add_edge(from, to,
                               static_cast<double>(weight(random)));
            }
        }
        const albf::SsspResult expected = albf::bellman_ford(graph, 0);
        const albf::AlmostLinearResult actual =
            albf::almost_linear_bellman_ford(
                graph, 0,
                test_options(UINT64_C(0xe7037ed1a0b428db) + trial));
        require_same_result(actual.sssp, expected,
                            "random general graph " +
                                std::to_string(trial));
    }
}

void test_resource_fallback_and_source_validation() {
    const albf::DirectedGraph graph = recursive_fixture();
    albf::AlmostLinearOptions options = test_options(UINT64_C(42));
    options.materialized_vertex_limit = 1;
    const albf::AlmostLinearResult result =
        albf::almost_linear_bellman_ford(graph, 0, options);
    require_same_result(result.sssp, albf::bellman_ford(graph, 0),
                        "resource fallback");
    require(result.stats.used_exact_resource_fallback,
            "materialization limit did not report exact fallback");

    require_throws<std::out_of_range>(
        [&] {
            static_cast<void>(
                albf::almost_linear_bellman_ford(graph, graph.vertex_count(),
                                                 options));
        },
        "out-of-range source was accepted");
}

}  // namespace

int main() {
    try {
        test_recursive_pipeline_and_determinism();
        test_recursive_auxiliary_constraints_remain_feasible();
        test_neutralized_stable_macro_child_import();
        test_random_differential();
        test_cycles_and_unreachable_projection();
        test_random_general_graphs();
        test_resource_fallback_and_source_validation();
    } catch (const std::exception& error) {
        std::cerr << "almost_linear_test failed: " << error.what() << '\n';
        return 1;
    }
    std::cout << "almost_linear_test passed\n";
    return 0;
}
