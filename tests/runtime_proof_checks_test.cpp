#include "albf/almost_linear.hpp"
#include "albf/runtime_proof_checks.hpp"
#include "albf/sssp.hpp"

#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {

void require(bool condition, const std::string& message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

void require_same_result(const albf::SsspResult& actual,
                         const albf::SsspResult& expected,
                         const std::string& context) {
    require(actual.status == expected.status,
            context + ": status differs from Bellman--Ford");
    require(actual.distance == expected.distance,
            context + ": distances differ from Bellman--Ford");
    require(actual.affected_by_negative_cycle ==
                expected.affected_by_negative_cycle,
            context + ": negative-cycle classification differs from "
                      "Bellman--Ford");
}

albf::AlmostLinearOptions recursive_options() {
    albf::AlmostLinearOptions options;
    options.random_seed = UINT64_C(19);
    options.parameters.b = 2;
    options.parameters.h = 1;
    options.parameters.base_negative_vertices = 1;
    options.validate_invariants = false;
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

[[maybe_unused]] bool has_no_proof_work(
    const albf::RuntimeProofCheckStats& proof) {
    return proof.exact_arithmetic_checks == 0 &&
           proof.structural_checks == 0 &&
           proof.potential_checks == 0 &&
           proof.transfer_checks == 0 &&
           proof.hop_reduction_checks == 0 &&
           proof.bounded_base_checks == 0 &&
           proof.final_result_checks == 0 &&
           proof.rounds.empty();
}

void test_recursive_run_matches_build_mode() {
    const albf::DirectedGraph graph = recursive_fixture();
    const albf::AlmostLinearResult result =
        albf::almost_linear_bellman_ford(graph, 0, recursive_options());
    require_same_result(result.sssp, albf::bellman_ford(graph, 0),
                        "recursive proof-check fixture");
    require(result.stats.recursion_calls > 1 &&
                result.stats.total_shortcut_rounds > 0 &&
                result.stats.total_shortcuts_added > 0,
            "recursive proof-check fixture did not exercise the theorem "
            "pipeline");

    const albf::RuntimeProofCheckStats& proof =
        result.stats.runtime_proof;
    require(proof.compiled == albf::runtime_proof_checks_enabled,
            "runtime proof stats disagree with the linked build mode");

    if constexpr (!albf::runtime_proof_checks_enabled) {
        require(proof.status ==
                    albf::RuntimeProofCheckStatus::not_compiled,
                "normal build did not report not_compiled");
        require(has_no_proof_work(proof),
                "normal build recorded runtime proof-check work");
        return;
    }

    require(proof.status == albf::RuntimeProofCheckStatus::passed,
            "proof build did not report a passing recursive run");
    require(proof.exact_arithmetic_checks > 0 &&
                proof.structural_checks > 0 &&
                proof.potential_checks > 0 &&
                proof.transfer_checks > 0 &&
                proof.hop_reduction_checks > 0 &&
                proof.bounded_base_checks > 0 &&
                proof.final_result_checks > 0,
            "proof build left one or more proof-obligation counters empty");
    require(!proof.rounds.empty(),
            "proof build emitted no per-round certificates");

    std::size_t strong_work = 0;
    std::size_t direct_work = 0;
    std::size_t raw_candidates = 0;
    for (const albf::RuntimeProofRoundCertificate& round : proof.rounds) {
        require(round.hop_bound_before > round.hop_bound_after,
                "proof certificate did not reduce its claimed hop bound");
        require(round.hop_bound_before_verified &&
                    round.hop_reduction_applicable &&
                    round.hop_reduction_verified,
                "proof certificate did not ground and verify an applicable "
                "hop reduction");
        require(round.lambda_total > 0.0,
                "proof certificate omitted the round's total vertex weight");
        require(std::isfinite(round.lambda_normalization_divisor) &&
                    round.lambda_normalization_divisor >= 1.0,
                "proof certificate omitted the common lambda scaling");
        require(round.stable_edges_after >= round.stable_edges_before,
                "proof certificate reports shrinking stable-edge history");
        strong_work += round.strong_queue_pops + round.strong_edge_scans;
        direct_work += round.direct_queue_pops + round.direct_edge_scans;
        raw_candidates += round.raw_shortcut_candidates;
    }
    require(strong_work > 0 && direct_work > 0 && raw_candidates > 0,
            "proof certificates did not capture search/candidate work");
}

void test_fractional_input_is_proof_only_rejection() {
    albf::DirectedGraph graph(2);
    graph.add_edge(0, 1, 0.5);

    bool proof_rejected = false;
    try {
        const albf::AlmostLinearResult result =
            albf::almost_linear_bellman_ford(
                graph, 0, recursive_options());
        if constexpr (!albf::runtime_proof_checks_enabled) {
            require_same_result(result.sssp, albf::bellman_ford(graph, 0),
                                "normal fractional input");
            require(result.stats.runtime_proof.status ==
                        albf::RuntimeProofCheckStatus::not_compiled &&
                        has_no_proof_work(result.stats.runtime_proof),
                    "normal fractional input performed proof-check work");
        }
    } catch (const albf::RuntimeProofCheckError&) {
        proof_rejected = true;
    }

    require(proof_rejected == albf::runtime_proof_checks_enabled,
            "fractional input rejection did not match the proof-check build "
            "mode");
}

void test_large_integral_predecessor_certificate() {
    constexpr double large = 1125899906842624.0;  // 2^50
    albf::DirectedGraph graph(3);
    // Insert the near-tight edge first.  A scale-based comparison regards it
    // as equal at this magnitude, but proof mode must select the exact path
    // 0->2->1 and validate the predecessor chain edge-for-edge.
    graph.add_edge(0, 1, large + 1.0);
    graph.add_edge(0, 2, 0.0);
    graph.add_edge(2, 1, large);

    const albf::AlmostLinearResult result =
        albf::almost_linear_bellman_ford(
            graph, 0, recursive_options());
    require_same_result(result.sssp, albf::bellman_ford(graph, 0),
                        "large integral predecessor fixture");
    if constexpr (albf::runtime_proof_checks_enabled) {
        require(result.sssp.predecessor[1].has_value() &&
                    *result.sssp.predecessor[1] == 2,
                "proof mode accepted a near-tight predecessor edge");
        require(result.stats.runtime_proof.final_result_checks == 1,
                "proof mode omitted the final predecessor audit");
    }
}

}  // namespace

int main() {
    try {
        test_recursive_run_matches_build_mode();
        test_fractional_input_is_proof_only_rejection();
        test_large_integral_predecessor_certificate();
    } catch (const std::exception& error) {
        std::cerr << "runtime_proof_checks_test failed: "
                  << error.what() << '\n';
        return 1;
    }
    std::cout << "runtime_proof_checks_test passed (mode="
              << (albf::runtime_proof_checks_enabled ? "proof" : "normal")
              << ")\n";
    return 0;
}
