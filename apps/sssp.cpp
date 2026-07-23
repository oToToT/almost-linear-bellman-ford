#include "albf/almost_linear.hpp"
#include "albf/hybrid.hpp"
#include "albf/shortcutting.hpp"
#include "albf/sssp.hpp"

#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

enum class Algorithm {
    bellman_ford,
    hybrid,
    shortcutting,
    almost_linear,
};

struct Configuration {
    Algorithm algorithm = Algorithm::almost_linear;
    std::optional<std::size_t> hop_bound;
    bool algorithm_was_set = false;
    albf::AlmostLinearOptions almost_linear_options;
    bool almost_linear_seed_was_set = false;
    bool branching_factor_was_set = false;
    bool layered_hops_was_set = false;
    bool base_negative_vertices_was_set = false;
    bool lambda_log_exponent_was_set = false;
    bool invariant_validation_was_set = false;
};

struct GraphInput {
    albf::DirectedGraph graph;
    albf::Vertex source;
};

[[noreturn]] void usage_error(const std::string& message) {
    throw std::invalid_argument(message + " (use --help for usage)");
}

[[noreturn]] void input_error(const std::string& message) {
    throw std::runtime_error("invalid input: " + message);
}

void print_usage(std::ostream& output) {
    output
        << "Usage: albf_sssp [ALGORITHM] [options] < graph.txt\n"
        << "       albf_sssp --algorithm ALGORITHM [options] < graph.txt\n"
        << "\n"
        << "Input is whitespace-separated: n m source, followed by exactly m\n"
        << "triples u v weight. Vertices are numbered 0 through n-1.\n"
        << "\n"
        << "Algorithms:\n"
        << "  bellman-ford   conventional O(nm) baseline\n"
        << "  hybrid         exact negative-edge-hop Bellman-Ford/Dijkstra hybrid\n"
        << "  shortcutting   paper-inspired shortcutting prototype\n"
        << "  almost-linear  recursive layered/shortcutting implementation (default)\n"
        << "\n"
        << "Options:\n"
        << "  -a, --algorithm NAME   choose an algorithm\n"
        << "  --hop-bound H          in hybrid mode, compute only H-negative-hop\n"
        << "                         distances (not a full SSSP/cycle check)\n"
        << "\n"
        << "Almost-linear options (valid only with almost-linear):\n"
        << "  --seed N                       reproducible random seed; 0 uses entropy\n"
        << "  --branching-factor B           override theorem parameter b (B >= 2)\n"
        << "  --layered-hops H               override theorem parameter h\n"
        << "  --base-negative-vertices K     override recursive base threshold\n"
        << "  --lambda-log-exponent C        override fixed lambda log exponent\n"
        << "                                  (default: 16)\n"
        << "  --[no-]validate-invariants     enable/disable structural checks\n"
        << "                                  (disabled by default)\n"
        << "  -h, --help             show this help\n";
}

std::uint64_t parse_uint64(std::string_view text, std::string_view context) {
    if (text.empty() || text.front() == '-' || text.front() == '+') {
        usage_error(std::string(context) + " requires an unsigned integer");
    }
    std::uint64_t value = 0;
    const char* const begin = text.data();
    const char* const end = begin + text.size();
    const auto parsed = std::from_chars(begin, end, value);
    if (parsed.ec != std::errc{} || parsed.ptr != end) {
        usage_error(std::string(context) + " has an invalid unsigned integer: " +
                    std::string(text));
    }
    return value;
}

std::size_t parse_size_argument(std::string_view text,
                                std::string_view context) {
    const std::uint64_t value = parse_uint64(text, context);
    if (value > std::numeric_limits<std::size_t>::max()) {
        usage_error(std::string(context) + " is too large for this platform");
    }
    return static_cast<std::size_t>(value);
}

std::size_t parse_positive_size_argument(std::string_view text,
                                         std::string_view context) {
    const std::size_t value = parse_size_argument(text, context);
    if (value == 0) {
        usage_error(std::string(context) + " requires a positive integer");
    }
    return value;
}

Algorithm parse_algorithm(std::string_view name) {
    if (name == "bellman-ford") {
        return Algorithm::bellman_ford;
    }
    if (name == "hybrid") {
        return Algorithm::hybrid;
    }
    if (name == "shortcutting") {
        return Algorithm::shortcutting;
    }
    if (name == "almost-linear") {
        return Algorithm::almost_linear;
    }
    usage_error("unknown algorithm: " + std::string(name));
}

std::string_view algorithm_name(Algorithm algorithm) {
    switch (algorithm) {
        case Algorithm::bellman_ford:
            return "bellman-ford";
        case Algorithm::hybrid:
            return "hybrid";
        case Algorithm::shortcutting:
            return "shortcutting";
        case Algorithm::almost_linear:
            return "almost-linear";
    }
    throw std::logic_error("unrecognized algorithm enum");
}

Configuration parse_arguments(int argc, char** argv) {
    Configuration configuration;
    for (int index = 1; index < argc; ++index) {
        std::string_view argument(argv[index]);
        if (argument == "-h" || argument == "--help") {
            print_usage(std::cout);
            std::exit(0);
        }

        if (!argument.empty() && argument.front() != '-') {
            if (configuration.algorithm_was_set) {
                usage_error("algorithm was specified more than once");
            }
            configuration.algorithm = parse_algorithm(argument);
            configuration.algorithm_was_set = true;
            continue;
        }

        std::string_view option = argument;
        std::optional<std::string_view> inline_value;
        const std::size_t equals = argument.find('=');
        if (equals != std::string_view::npos) {
            option = argument.substr(0, equals);
            inline_value = argument.substr(equals + 1);
        }

        const auto take_value = [&]() -> std::string_view {
            if (inline_value.has_value()) {
                return *inline_value;
            }
            if (index + 1 >= argc) {
                usage_error(std::string(option) + " requires a value");
            }
            ++index;
            return argv[index];
        };

        const auto reject_inline_value = [&]() {
            if (inline_value.has_value()) {
                usage_error(std::string(option) + " does not take a value");
            }
        };

        if (option == "-a" || option == "--algorithm") {
            if (configuration.algorithm_was_set) {
                usage_error("algorithm was specified more than once");
            }
            configuration.algorithm = parse_algorithm(take_value());
            configuration.algorithm_was_set = true;
        } else if (option == "--hop-bound") {
            if (configuration.hop_bound.has_value()) {
                usage_error("--hop-bound was specified more than once");
            }
            configuration.hop_bound =
                parse_size_argument(take_value(), option);
        } else if (option == "--seed") {
            if (configuration.almost_linear_seed_was_set) {
                usage_error("--seed was specified more than once");
            }
            configuration.almost_linear_options.random_seed =
                parse_uint64(take_value(), option);
            configuration.almost_linear_seed_was_set = true;
        } else if (option == "--branching-factor") {
            if (configuration.branching_factor_was_set) {
                usage_error("--branching-factor was specified more than once");
            }
            const std::size_t branching_factor =
                parse_positive_size_argument(take_value(), option);
            if (branching_factor < 2) {
                usage_error("--branching-factor must be at least two");
            }
            configuration.almost_linear_options.parameters.b =
                branching_factor;
            configuration.branching_factor_was_set = true;
        } else if (option == "--layered-hops") {
            if (configuration.layered_hops_was_set) {
                usage_error("--layered-hops was specified more than once");
            }
            configuration.almost_linear_options.parameters.h =
                parse_positive_size_argument(take_value(), option);
            configuration.layered_hops_was_set = true;
        } else if (option == "--base-negative-vertices") {
            if (configuration.base_negative_vertices_was_set) {
                usage_error(
                    "--base-negative-vertices was specified more than once");
            }
            configuration.almost_linear_options.parameters
                .base_negative_vertices =
                parse_positive_size_argument(take_value(), option);
            configuration.base_negative_vertices_was_set = true;
        } else if (option == "--lambda-log-exponent") {
            if (configuration.lambda_log_exponent_was_set) {
                usage_error(
                    "--lambda-log-exponent was specified more than once");
            }
            configuration.almost_linear_options.parameters
                .lambda_log_exponent =
                parse_positive_size_argument(take_value(), option);
            configuration.lambda_log_exponent_was_set = true;
        } else if (option == "--validate-invariants" ||
                   option == "--no-validate-invariants") {
            reject_inline_value();
            if (configuration.invariant_validation_was_set) {
                usage_error(
                    "invariant validation was specified more than once");
            }
            configuration.almost_linear_options.validate_invariants =
                option == "--validate-invariants";
            configuration.invariant_validation_was_set = true;
        } else {
            usage_error("unknown option: " + std::string(option));
        }
    }

    if (configuration.hop_bound.has_value() &&
        configuration.algorithm != Algorithm::hybrid) {
        usage_error("--hop-bound is only valid with the hybrid algorithm");
    }
    const bool has_almost_linear_option =
        configuration.almost_linear_seed_was_set ||
        configuration.branching_factor_was_set ||
        configuration.layered_hops_was_set ||
        configuration.base_negative_vertices_was_set ||
        configuration.lambda_log_exponent_was_set ||
        configuration.invariant_validation_was_set;
    if (has_almost_linear_option &&
        configuration.algorithm != Algorithm::almost_linear) {
        usage_error(
            "almost-linear options are only valid with the almost-linear "
            "algorithm");
    }
    return configuration;
}

std::string read_required_token(std::istream& input,
                                const std::string& description) {
    std::string token;
    if (!(input >> token)) {
        input_error("missing " + description);
    }
    return token;
}

std::size_t parse_input_size(const std::string& token,
                             const std::string& description) {
    if (token.empty() || token.front() == '-' || token.front() == '+') {
        input_error(description + " must be an unsigned integer");
    }
    std::uint64_t value = 0;
    const char* const begin = token.data();
    const char* const end = begin + token.size();
    const auto parsed = std::from_chars(begin, end, value);
    if (parsed.ec != std::errc{} || parsed.ptr != end ||
        value > std::numeric_limits<std::size_t>::max()) {
        input_error("invalid " + description + ": " + token);
    }
    return static_cast<std::size_t>(value);
}

double parse_weight(const std::string& token, std::size_t edge_index) {
    std::size_t parsed_characters = 0;
    double weight = 0.0;
    try {
        weight = std::stod(token, &parsed_characters);
    } catch (const std::exception&) {
        input_error("invalid weight for edge " + std::to_string(edge_index) +
                    ": " + token);
    }
    if (parsed_characters != token.size() || !std::isfinite(weight)) {
        input_error("weight for edge " + std::to_string(edge_index) +
                    " must be finite: " + token);
    }
    return weight;
}

GraphInput read_graph(std::istream& input) {
    const std::size_t vertex_count = parse_input_size(
        read_required_token(input, "vertex count"), "vertex count");
    const std::size_t edge_count = parse_input_size(
        read_required_token(input, "edge count"), "edge count");
    const std::size_t source = parse_input_size(
        read_required_token(input, "source vertex"), "source vertex");

    if (vertex_count == 0) {
        input_error("vertex count must be positive");
    }
    if (source >= vertex_count) {
        input_error("source vertex " + std::to_string(source) +
                    " is outside [0, " + std::to_string(vertex_count) + ")");
    }

    albf::DirectedGraph graph(vertex_count);
    graph.reserve_edges(edge_count);
    for (std::size_t edge_index = 0; edge_index < edge_count; ++edge_index) {
        const std::string prefix = "edge " + std::to_string(edge_index);
        const std::size_t from = parse_input_size(
            read_required_token(input, prefix + " tail"), prefix + " tail");
        const std::size_t to = parse_input_size(
            read_required_token(input, prefix + " head"), prefix + " head");
        const double weight = parse_weight(
            read_required_token(input, prefix + " weight"), edge_index);
        if (from >= vertex_count || to >= vertex_count) {
            input_error(prefix + " endpoint is outside [0, " +
                        std::to_string(vertex_count) + ")");
        }
        graph.add_edge(from, to, weight);
    }

    std::string trailing;
    if (input >> trailing) {
        input_error("unexpected trailing token after " +
                    std::to_string(edge_count) + " edges: " + trailing);
    }
    if (!input.eof()) {
        input_error("I/O failure while reading the graph");
    }
    return GraphInput{std::move(graph), source};
}

std::string distance_text(double distance) {
    if (std::isinf(distance)) {
        return std::signbit(distance) ? "-INF" : "+INF";
    }
    if (std::isnan(distance)) {
        return "NaN";
    }
    std::ostringstream output;
    output << std::setprecision(std::numeric_limits<double>::max_digits10)
           << distance;
    return output.str();
}

std::string predecessor_text(const std::optional<albf::Vertex>& predecessor) {
    return predecessor.has_value() ? std::to_string(*predecessor) : "-";
}

void print_full_result(const albf::SsspResult& result) {
    const bool has_cycle = result.has_reachable_negative_cycle();
    std::cout << "mode full_sssp\n"
              << "status "
              << (has_cycle ? "reachable_negative_cycle" : "success") << '\n'
              << "reachable_negative_cycle " << (has_cycle ? "true" : "false")
              << '\n'
              << "vertex\tdistance\tpredecessor\tnegative_cycle_affected\n";
    for (albf::Vertex vertex = 0; vertex < result.distance.size(); ++vertex) {
        std::cout << vertex << '\t' << distance_text(result.distance[vertex])
                  << '\t' << predecessor_text(result.predecessor[vertex]) << '\t'
                  << (result.affected_by_negative_cycle[vertex] ? "true" : "false")
                  << '\n';
    }
}

void print_bounded_result(const albf::HopBoundedResult& result,
                          std::size_t hop_bound) {
    std::cout << "mode hop_bounded\n"
              << "status bounded_result\n"
              << "reachable_negative_cycle not_checked\n"
              << "hop_bound " << hop_bound << '\n'
              << "vertex\tdistance\tpredecessor\tnegative_hops\n";
    for (albf::Vertex vertex = 0; vertex < result.distance.size(); ++vertex) {
        std::cout << vertex << '\t' << distance_text(result.distance[vertex])
                  << '\t' << predecessor_text(result.predecessor[vertex]) << '\t';
        if (result.negative_hops[vertex] == albf::no_negative_hop_count) {
            std::cout << '-';
        } else {
            std::cout << result.negative_hops[vertex];
        }
        std::cout << '\n';
    }
}

struct GraphStats {
    std::size_t negative_edges = 0;
    std::size_t negative_tails = 0;
};

GraphStats graph_stats(const albf::DirectedGraph& graph) {
    GraphStats stats;
    std::vector<bool> is_negative_tail(graph.vertex_count(), false);
    for (const albf::Edge& edge : graph.edges()) {
        if (edge.weight < 0.0) {
            ++stats.negative_edges;
            is_negative_tail[edge.from] = true;
        }
    }
    for (const bool value : is_negative_tail) {
        if (value) {
            ++stats.negative_tails;
        }
    }
    return stats;
}

template <typename TimePoint>
double elapsed_seconds(const TimePoint& start, const TimePoint& finish) {
    return std::chrono::duration<double>(finish - start).count();
}

void print_common_stats(const Configuration& configuration,
                        const GraphInput& input, const GraphStats& stats,
                        double seconds) {
    std::cerr << "algorithm=" << algorithm_name(configuration.algorithm)
              << " vertices=" << input.graph.vertex_count()
              << " edges=" << input.graph.edge_count()
              << " source=" << input.source
              << " negative_edges=" << stats.negative_edges
              << " negative_tails=" << stats.negative_tails << " seconds="
              << std::setprecision(9) << seconds << '\n';
}

void run(const Configuration& configuration, const GraphInput& input) {
    const GraphStats input_stats = graph_stats(input.graph);

    if (configuration.algorithm == Algorithm::bellman_ford) {
        const auto start = std::chrono::steady_clock::now();
        const albf::SsspResult result =
            albf::bellman_ford(input.graph, input.source);
        const auto finish = std::chrono::steady_clock::now();
        print_full_result(result);
        print_common_stats(configuration, input, input_stats,
                           elapsed_seconds(start, finish));
        return;
    }

    if (configuration.algorithm == Algorithm::hybrid) {
        if (configuration.hop_bound.has_value()) {
            const auto start = std::chrono::steady_clock::now();
            const albf::HopBoundedResult result =
                albf::hop_bounded_shortest_paths(
                    input.graph, input.source, *configuration.hop_bound);
            const auto finish = std::chrono::steady_clock::now();
            print_bounded_result(result, *configuration.hop_bound);
            print_common_stats(configuration, input, input_stats,
                               elapsed_seconds(start, finish));
            std::cerr << "hybrid_hop_bound=" << *configuration.hop_bound
                      << " full_sssp=false negative_cycle_check=false\n";
        } else {
            const auto start = std::chrono::steady_clock::now();
            const albf::SsspResult result =
                albf::hybrid_bellman_ford(input.graph, input.source);
            const auto finish = std::chrono::steady_clock::now();
            print_full_result(result);
            print_common_stats(configuration, input, input_stats,
                               elapsed_seconds(start, finish));
            std::cerr << "hybrid_hop_bound=" << input_stats.negative_tails
                      << " full_sssp=true negative_cycle_check=true\n";
        }
        return;
    }

    if (configuration.algorithm == Algorithm::almost_linear) {
        const auto start = std::chrono::steady_clock::now();
        const albf::AlmostLinearResult result =
            albf::almost_linear_bellman_ford(
                input.graph, input.source,
                configuration.almost_linear_options);
        const auto finish = std::chrono::steady_clock::now();
        print_full_result(result.sssp);
        print_common_stats(configuration, input, input_stats,
                           elapsed_seconds(start, finish));
        std::cerr
            << "almost_linear_recursion_calls=" << result.stats.recursion_calls
            << " observed_maximum_recursion_depth="
            << result.stats.maximum_recursion_depth
            << " shortcut_rounds=" << result.stats.total_shortcut_rounds
            << " recursive_potential_calls="
            << result.stats.total_recursive_potential_calls
            << " shortcuts_added=" << result.stats.total_shortcuts_added
            << " peak_vertices="
            << result.stats.peak_vertices_in_one_instance
            << " peak_edges=" << result.stats.peak_edges_in_one_instance
            << " nonpaper_parameters="
            << (result.stats.used_nonpaper_parameters ? "true" : "false")
            << " random_seed="
            << result.stats.random_seed
            << " validate_invariants="
            << ((configuration.almost_linear_options.validate_invariants ||
                 albf::runtime_proof_checks_enabled)
                    ? "true"
                    : "false");
        const albf::TheoremParameters& parameters =
            result.stats.top_level_parameters;
        std::cerr << " branching_factor=" << parameters.b
                  << " layered_hops=" << parameters.h
                  << " base_negative_vertices="
                  << parameters.base_negative_vertices
                  << " lambda_log_exponent="
                  << parameters.lambda_log_exponent
                  << " negative_cycle_scc_checks="
                  << result.stats.negative_cycle_scc_checks
                  << " negative_cycle_sccs_found="
                  << result.stats.negative_cycle_sccs_found
                  << " runtime_proof_checks="
                  << (result.stats.runtime_proof.compiled ? "true" : "false")
                  << " runtime_proof_status="
                  << albf::runtime_proof_check_status_name(
                         result.stats.runtime_proof.status)
                  << " proof_exact_integral_arithmetic="
                  << (result.stats.runtime_proof
                              .exact_integral_arithmetic_required
                          ? "true"
                          : "false")
                  << " proof_fixed_width_collision_shadow="
                  << (result.stats.runtime_proof
                              .fixed_width_collision_shadow
                          ? "true"
                          : "false")
                  << " proof_promoted_auxiliary_constraints="
                  << (result.stats.runtime_proof
                              .promoted_auxiliary_constraint_policy
                          ? "true"
                          : "false")
                  << " proof_exact_arithmetic_checks="
                  << result.stats.runtime_proof.exact_arithmetic_checks
                  << " proof_structural_checks="
                  << result.stats.runtime_proof.structural_checks
                  << " proof_potential_checks="
                  << result.stats.runtime_proof.potential_checks
                  << " proof_transfer_checks="
                  << result.stats.runtime_proof.transfer_checks
                  << " proof_hop_reduction_checks="
                  << result.stats.runtime_proof.hop_reduction_checks
                  << " proof_bounded_base_checks="
                  << result.stats.runtime_proof.bounded_base_checks
                  << " proof_final_result_checks="
                  << result.stats.runtime_proof.final_result_checks
                  << " proof_round_certificates="
                  << result.stats.runtime_proof.rounds.size();
        std::cerr << '\n'
                  << "implementation_note="
                  << albf::almost_linear_implementation_note() << '\n';
        for (const albf::RuntimeProofRoundCertificate& certificate :
             result.stats.runtime_proof.rounds) {
            std::cerr
                << "proof_round_instance=" << certificate.instance
                << " proof_round_depth=" << certificate.depth
                << " proof_round_index=" << certificate.round
                << " vertices=" << certificate.vertices
                << " initial_edges=" << certificate.initial_edges
                << " stable_edges_before="
                << certificate.stable_edges_before
                << " stable_edges_after="
                << certificate.stable_edges_after
                << " hop_bound_before="
                << certificate.hop_bound_before
                << " hop_bound_after=" << certificate.hop_bound_after
                << " negative_vertices="
                << certificate.negative_vertices
                << " sampled_negative_vertices="
                << certificate.sampled_negative_vertices
                << " lambda_total=" << certificate.lambda_total
                << " lambda_normalization_divisor="
                << certificate.lambda_normalization_divisor
                << " weighted_search_total="
                << certificate.weighted_search_total
                << " weighted_search_ratio="
                << certificate.weighted_search_ratio
                << " strong_queue_pops="
                << certificate.strong_queue_pops
                << " strong_edge_scans="
                << certificate.strong_edge_scans
                << " direct_queue_pops="
                << certificate.direct_queue_pops
                << " direct_edge_scans="
                << certificate.direct_edge_scans
                << " raw_shortcut_candidates="
                << certificate.raw_shortcut_candidates
                << " shortcut_records_added="
                << certificate.shortcut_records_added
                << " certificate_macro_records="
                << certificate.certificate_macro_records
                << " transferred_live_records="
                << certificate.transferred_live_records
                << " transferred_replacement_arcs="
                << certificate.transferred_replacement_arcs
                << " transferred_tree_edge_visits="
                << certificate.transferred_tree_edge_visits
                << " maintained_replacement_arcs="
                << certificate.maintained_replacement_arcs
                << " maintained_pruned_nodes="
                << certificate.maintained_pruned_nodes
                << " hop_bound_before_verified="
                << (certificate.hop_bound_before_verified ? "true" : "false")
                << " hop_reduction_applicable="
                << (certificate.hop_reduction_applicable ? "true" : "false")
                << " hop_reduction_verified="
                << (certificate.hop_reduction_verified ? "true" : "false")
                << '\n';
        }
        return;
    }

    const auto start = std::chrono::steady_clock::now();
    const albf::ShortcuttingResult result =
        albf::shortcutting_sssp(input.graph, input.source);
    const auto finish = std::chrono::steady_clock::now();
    print_full_result(result.sssp);
    print_common_stats(configuration, input, input_stats,
                       elapsed_seconds(start, finish));
    std::cerr << "shortcutting_rounds=" << result.stats.rounds
              << " initial_hop_bound=" << result.stats.initial_hop_bound
              << " final_hop_bound=" << result.stats.final_hop_bound
              << " peak_vertices=" << result.stats.peak_vertices
              << " peak_edges=" << result.stats.peak_edges
              << " shortcuts_added=" << result.stats.shortcuts_added;
    std::cerr << '\n'
              << "implementation_note="
              << albf::shortcutting_implementation_note() << '\n';
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const Configuration configuration = parse_arguments(argc, argv);
        const GraphInput input = read_graph(std::cin);
        run(configuration, input);
    } catch (const std::exception& error) {
        std::cerr << "albf_sssp: " << error.what() << '\n';
        return 1;
    }
    return 0;
}
