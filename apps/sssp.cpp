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
    Configuration() {
        // Match the theorem-profile library defaults.  Resource caps remain
        // available as explicit engineering options, but enabling one can
        // leave the claimed almost-linear execution path.
        almost_linear_options.materialized_vertex_limit = 0;
        almost_linear_options.materialized_edge_limit = 0;
        almost_linear_options.validate_invariants = false;
    }

    Algorithm algorithm = Algorithm::almost_linear;
    std::optional<std::size_t> hop_bound;
    std::size_t edge_budget = 1000000;
    bool algorithm_was_set = false;
    bool edge_budget_was_set = false;
    albf::AlmostLinearOptions almost_linear_options;
    bool almost_linear_seed_was_set = false;
    bool branching_factor_was_set = false;
    bool layered_hops_was_set = false;
    bool base_negative_vertices_was_set = false;
    bool materialized_vertex_limit_was_set = false;
    bool materialized_edge_limit_was_set = false;
    bool maximum_recursion_depth_was_set = false;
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
        << "  --edge-budget M        shortcut transformed-edge cap; 0 is unlimited\n"
        << "                         (default: 1000000)\n"
        << "\n"
        << "Almost-linear options (valid only with almost-linear):\n"
        << "  --seed N                       reproducible random seed; 0 uses entropy\n"
        << "  --branching-factor B           override theorem parameter b\n"
        << "  --layered-hops H               override theorem parameter h\n"
        << "  --base-negative-vertices K     override recursive base threshold\n"
        << "  --materialized-vertex-limit N  exact-fallback vertex limit; 0 unlimited\n"
        << "                                  (default: 0)\n"
        << "  --materialized-edge-limit M    exact-fallback edge limit; 0 unlimited\n"
        << "                                  (default: 0)\n"
        << "  --max-recursion-depth D        exact-fallback recursion guard; 0 unlimited\n"
        << "                                  (default: 0)\n"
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
        } else if (option == "--edge-budget") {
            if (configuration.edge_budget_was_set) {
                usage_error("--edge-budget was specified more than once");
            }
            configuration.edge_budget =
                parse_size_argument(take_value(), option);
            configuration.edge_budget_was_set = true;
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
            configuration.almost_linear_options.parameters.b =
                parse_positive_size_argument(take_value(), option);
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
        } else if (option == "--materialized-vertex-limit") {
            if (configuration.materialized_vertex_limit_was_set) {
                usage_error(
                    "--materialized-vertex-limit was specified more than once");
            }
            configuration.almost_linear_options.materialized_vertex_limit =
                parse_size_argument(take_value(), option);
            configuration.materialized_vertex_limit_was_set = true;
        } else if (option == "--materialized-edge-limit") {
            if (configuration.materialized_edge_limit_was_set) {
                usage_error(
                    "--materialized-edge-limit was specified more than once");
            }
            configuration.almost_linear_options.materialized_edge_limit =
                parse_size_argument(take_value(), option);
            configuration.materialized_edge_limit_was_set = true;
        } else if (option == "--max-recursion-depth") {
            if (configuration.maximum_recursion_depth_was_set) {
                usage_error(
                    "--max-recursion-depth was specified more than once");
            }
            configuration.almost_linear_options.maximum_recursion_depth =
                parse_size_argument(take_value(), option);
            configuration.maximum_recursion_depth_was_set = true;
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
    if (configuration.edge_budget_was_set &&
        configuration.algorithm != Algorithm::shortcutting) {
        usage_error("--edge-budget is only valid with the shortcutting algorithm");
    }
    const bool has_almost_linear_option =
        configuration.almost_linear_seed_was_set ||
        configuration.branching_factor_was_set ||
        configuration.layered_hops_was_set ||
        configuration.base_negative_vertices_was_set ||
        configuration.materialized_vertex_limit_was_set ||
        configuration.materialized_edge_limit_was_set ||
        configuration.maximum_recursion_depth_was_set ||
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
            << " resource_fallback="
            << (result.stats.used_exact_resource_fallback ? "true" : "false")
            << " safety_fallback="
            << (result.stats.used_exact_safety_fallback ? "true" : "false")
            << " random_seed="
            << result.stats.random_seed
            << " validate_invariants="
            << (configuration.almost_linear_options.validate_invariants
                    ? "true"
                    : "false")
            << " materialized_vertex_limit="
            << configuration.almost_linear_options.materialized_vertex_limit
            << " materialized_edge_limit="
            << configuration.almost_linear_options.materialized_edge_limit
            << " maximum_recursion_depth_limit="
            << configuration.almost_linear_options.maximum_recursion_depth;
        const albf::TheoremParameters& parameters =
            result.stats.top_level_parameters;
        std::cerr << " branching_factor=" << parameters.b
                  << " layered_hops=" << parameters.h
                  << " base_negative_vertices="
                  << parameters.base_negative_vertices
                  << " negative_cycle_scc_checks="
                  << result.stats.negative_cycle_scc_checks
                  << " negative_cycle_sccs_found="
                  << result.stats.negative_cycle_sccs_found;
        std::cerr << '\n'
                  << "implementation_note="
                  << albf::almost_linear_implementation_note() << '\n';
        return;
    }

    albf::ShortcuttingOptions options;
    options.edge_budget = configuration.edge_budget;
    const auto start = std::chrono::steady_clock::now();
    const albf::ShortcuttingResult result =
        albf::shortcutting_sssp(input.graph, input.source, options);
    const auto finish = std::chrono::steady_clock::now();
    print_full_result(result.sssp);
    print_common_stats(configuration, input, input_stats,
                       elapsed_seconds(start, finish));
    std::cerr << "shortcutting_rounds=" << result.stats.rounds
              << " initial_hop_bound=" << result.stats.initial_hop_bound
              << " final_hop_bound=" << result.stats.final_hop_bound
              << " peak_vertices=" << result.stats.peak_vertices
              << " peak_edges=" << result.stats.peak_edges
              << " shortcuts_added=" << result.stats.shortcuts_added
              << " budget_fallback="
              << (result.stats.budget_fallback ? "true" : "false");
    if (result.stats.budget_fallback) {
        std::cerr << " fallback_hop_bound=" << result.stats.fallback_hop_bound;
    }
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
