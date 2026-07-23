#include "albf/shortcutting.hpp"

#include "albf/sssp.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <random>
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

bool equal_distance(double left, double right) {
    if (std::isinf(left) || std::isinf(right)) {
        return left == right;
    }
    const double scale = std::max({1.0, std::abs(left), std::abs(right)});
    return std::abs(left - right) <= 1e-10 * scale;
}

void require_matches_bellman_ford(const albf::DirectedGraph& graph,
                                  albf::Vertex source,
                                  albf::ShortcuttingOptions options = {}) {
    const albf::SsspResult expected = albf::bellman_ford(graph, source);
    const albf::ShortcuttingResult actual =
        albf::shortcutting_sssp(graph, source, options);

    require(actual.sssp.status == expected.status,
            "shortcutting and Bellman-Ford status differ");
    require(actual.sssp.distance.size() == graph.vertex_count(),
            "shortcutting distance vector leaked expanded vertices");
    require(actual.sssp.predecessor.size() == graph.vertex_count(),
            "shortcutting predecessor vector leaked expanded vertices");
    require(actual.sssp.affected_by_negative_cycle.size() ==
                graph.vertex_count(),
            "shortcutting affected vector leaked expanded vertices");

    for (albf::Vertex vertex = 0; vertex < graph.vertex_count(); ++vertex) {
        require(equal_distance(actual.sssp.distance[vertex],
                               expected.distance[vertex]),
                "shortcutting and Bellman-Ford distances differ at vertex " +
                    std::to_string(vertex));
        require(actual.sssp.affected_by_negative_cycle[vertex] ==
                    expected.affected_by_negative_cycle[vertex],
                "shortcutting and Bellman-Ford affected sets differ");
    }
}

albf::DirectedGraph make_four_negative_edge_graph() {
    albf::DirectedGraph graph(10);
    graph.add_edge(0, 1, -4.0);
    graph.add_edge(1, 2, 5.0);
    graph.add_edge(2, 3, -6.0);
    graph.add_edge(3, 4, 2.0);
    graph.add_edge(4, 5, -3.0);
    graph.add_edge(5, 6, 4.0);
    graph.add_edge(6, 7, -5.0);
    graph.add_edge(7, 8, 3.0);
    graph.add_edge(8, 9, 1.0);

    graph.add_edge(0, 3, 4.0);
    graph.add_edge(1, 5, 8.0);
    graph.add_edge(2, 6, 3.0);
    graph.add_edge(3, 8, 9.0);
    graph.add_edge(0, 9, 20.0);
    return graph;
}

void test_hand_graphs_and_round_recurrence() {
    albf::DirectedGraph classic(6);
    classic.add_edge(0, 1, 6.0);
    classic.add_edge(0, 2, 7.0);
    classic.add_edge(1, 2, 8.0);
    classic.add_edge(1, 3, 5.0);
    classic.add_edge(1, 4, -4.0);
    classic.add_edge(2, 3, -3.0);
    classic.add_edge(2, 4, 9.0);
    classic.add_edge(3, 1, -2.0);
    classic.add_edge(4, 0, 2.0);
    classic.add_edge(4, 3, 7.0);
    require_matches_bellman_ford(classic, 0);

    // Multiple negative out-edges from one original tail exercise the paper's
    // negative-incidence normalization gadget.
    albf::DirectedGraph shared_tail(6);
    shared_tail.add_edge(0, 1, -2.0);
    shared_tail.add_edge(0, 2, -5.0);
    shared_tail.add_edge(0, 2, -3.0);  // parallel, dominated negative edge
    shared_tail.add_edge(1, 3, 4.0);
    shared_tail.add_edge(2, 3, 1.0);
    shared_tail.add_edge(3, 4, 2.0);
    require_matches_bellman_ford(shared_tail, 0);
    const albf::ShortcuttingResult normalized =
        albf::shortcutting_sssp(shared_tail, 0);
    require(normalized.stats.initial_hop_bound == 1,
            "normalization must leave one negative edge per negative tail");

    const albf::DirectedGraph graph = make_four_negative_edge_graph();
    require_matches_bellman_ford(graph, 0);
    const albf::ShortcuttingResult result =
        albf::shortcutting_sssp(graph, 0);

    require(result.stats.initial_hop_bound == 4,
            "unexpected initial negative-hop bound");
    require(result.stats.rounds == 2 &&
                result.stats.round_history.size() == 2,
            "q=4 must take rounds 4->3->2");
    require(result.stats.round_history[0].hop_bound_before == 4 &&
                result.stats.round_history[0].hop_bound_after == 3 &&
                result.stats.round_history[1].hop_bound_before == 3 &&
                result.stats.round_history[1].hop_bound_after == 2,
            "round history does not follow q-floor(q/3)");
    require(result.stats.final_hop_bound == 2,
            "shortcutting did not reach the two-hop terminal phase");
    require(result.stats.shortcuts_added > 0,
            "paper shortcut construction retained no edges");
    require(result.stats.peak_vertices >= result.stats.initial_vertices &&
                result.stats.peak_edges >= result.stats.initial_edges,
            "graph growth statistics are inconsistent");
    require(!result.stats.budget_fallback,
            "unlimited edge budget unexpectedly fell back");
    require(std::all_of(result.sssp.predecessor.begin(),
                        result.sssp.predecessor.end(),
                        [](const auto& predecessor) {
                            return !predecessor.has_value();
                        }),
            "expanded-graph predecessors must not leak gadget vertices");
}

void test_nonnegative_and_unreachable_vertices() {
    albf::DirectedGraph singleton(1);
    require_matches_bellman_ford(singleton, 0);
    const albf::ShortcuttingResult singleton_result =
        albf::shortcutting_sssp(singleton, 0);
    require(singleton_result.sssp.distance[0] == 0.0,
            "singleton source distance must be zero");

    albf::DirectedGraph graph(6);
    graph.add_edge(0, 1, 3.0);
    graph.add_edge(0, 2, 8.0);
    graph.add_edge(1, 2, 1.0);
    graph.add_edge(2, 3, 2.0);
    graph.add_edge(4, 5, 1.0);

    require_matches_bellman_ford(graph, 0);
    const albf::ShortcuttingResult result =
        albf::shortcutting_sssp(graph, 0);
    require(result.stats.initial_hop_bound == 0 && result.stats.rounds == 0,
            "nonnegative graph should go directly to the terminal phase");
    require(std::isinf(result.sssp.distance[4]) &&
                result.sssp.distance[4] > 0.0,
            "unreachable distance must remain +infinity");
}

void test_random_potential_generated_graphs() {
    std::mt19937_64 random(0x6a09e667f3bcc909ULL);

    for (std::size_t trial = 0; trial < 256; ++trial) {
        const std::size_t vertex_count = 3 + random() % 7;
        albf::DirectedGraph graph(vertex_count);
        std::vector<int> potential(vertex_count);
        for (int& value : potential) {
            value = static_cast<int>(random() % 21) - 10;
        }

        auto add_potential_edge = [&](albf::Vertex from, albf::Vertex to) {
            const int reduced_cost = static_cast<int>(random() % 8);
            // Reweighting by potential[] makes this edge reduced_cost >= 0,
            // so every generated cycle is nonnegative.
            const double weight = static_cast<double>(
                reduced_cost + potential[to] - potential[from]);
            graph.add_edge(from, to, weight);
        };

        // Ensure every vertex is source-reachable, then add a moderately dense
        // mix of reverse edges, self-loops, and occasional parallel edges.
        for (albf::Vertex vertex = 1; vertex < vertex_count; ++vertex) {
            add_potential_edge(vertex - 1, vertex);
        }
        for (albf::Vertex from = 0; from < vertex_count; ++from) {
            for (albf::Vertex to = 0; to < vertex_count; ++to) {
                if (random() % 100 < 31) {
                    add_potential_edge(from, to);
                    if (random() % 9 == 0) {
                        add_potential_edge(from, to);
                    }
                }
            }
        }

        require_matches_bellman_ford(graph, 0);
    }
}

void test_reachable_and_unreachable_negative_cycles() {
    albf::DirectedGraph self_loop(2);
    self_loop.add_edge(0, 0, -1.0);
    self_loop.add_edge(0, 1, 3.0);
    require_matches_bellman_ford(self_loop, 0);

    albf::DirectedGraph reachable(7);
    reachable.add_edge(0, 1, 2.0);
    reachable.add_edge(1, 2, -4.0);
    reachable.add_edge(2, 3, -3.0);
    reachable.add_edge(3, 1, 6.0);  // cycle weight -1
    reachable.add_edge(3, 4, 2.0);
    reachable.add_edge(4, 5, 1.0);
    reachable.add_edge(0, 6, 9.0);
    require_matches_bellman_ford(reachable, 0);
    const albf::ShortcuttingResult cycle =
        albf::shortcutting_sssp(reachable, 0);
    require(cycle.sssp.has_reachable_negative_cycle(),
            "hybrid preflight did not report reachable negative cycle");
    require(cycle.sssp.distance[0] == 0.0 &&
                cycle.sssp.distance[6] == 9.0,
            "cycle reporting damaged bounded distances");

    albf::DirectedGraph unreachable(6);
    unreachable.add_edge(0, 1, 2.0);
    unreachable.add_edge(1, 2, 3.0);
    unreachable.add_edge(3, 4, -2.0);
    unreachable.add_edge(4, 3, 1.0);
    unreachable.add_edge(4, 5, 1.0);
    require_matches_bellman_ford(unreachable, 0);
    const albf::ShortcuttingResult ignored =
        albf::shortcutting_sssp(unreachable, 0);
    require(!ignored.sssp.has_reachable_negative_cycle(),
            "unreachable negative cycle affected the source query");
}

void test_edge_budget_falls_back_exactly() {
    const albf::DirectedGraph graph = make_four_negative_edge_graph();
    const albf::ShortcuttingResult unlimited =
        albf::shortcutting_sssp(graph, 0);
    require(!unlimited.stats.round_history.empty(),
            "budget test graph did not enter shortcutting");

    // This admits the initial normalized graph but not its first S1--S6
    // expansion, exercising the mid-round exact-k-hop fallback.
    albf::ShortcuttingOptions options;
    options.edge_budget = unlimited.stats.round_history.front().edges_before;
    const albf::ShortcuttingResult bounded =
        albf::shortcutting_sssp(graph, 0, options);
    require(bounded.stats.budget_fallback,
            "edge budget did not trigger fallback");
    require(bounded.stats.fallback_hop_bound == 4 &&
                bounded.stats.final_hop_bound == 4,
            "fallback did not use the last proven exact hop bound");
    require(bounded.stats.rounds == 0,
            "a rejected over-budget round was counted as completed");
    require_matches_bellman_ford(graph, 0, options);
}

void test_validation_and_disclaimer() {
    albf::DirectedGraph graph(1);
    require_throws<std::out_of_range>(
        [&] { static_cast<void>(albf::shortcutting_sssp(graph, 1)); },
        "invalid source must be rejected");

    const std::string note = albf::shortcutting_implementation_note();
    require(note.find("not certified") != std::string::npos &&
                note.find("MaintainInvariant") != std::string::npos,
            "runtime disclaimer must make the prototype limitation explicit");
}

}  // namespace

int main() {
    try {
        test_hand_graphs_and_round_recurrence();
        test_nonnegative_and_unreachable_vertices();
        test_random_potential_generated_graphs();
        test_reachable_and_unreachable_negative_cycles();
        test_edge_budget_falls_back_exactly();
        test_validation_and_disclaimer();
    } catch (const std::exception& error) {
        std::cerr << "shortcutting_test failed: " << error.what() << '\n';
        return 1;
    }

    std::cout << "shortcutting_test passed\n";
    return 0;
}
