#include "albf/almost_linear.hpp"
#include "albf/shortcutting.hpp"
#include "albf/sssp.hpp"

#include <algorithm>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <optional>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

struct Configuration {
    std::size_t minimum_vertices = 16;
    std::size_t maximum_vertices = 2048;
    std::size_t growth_factor = 2;
    std::size_t edges_per_vertex = 6;
    std::size_t repeats = 1;
    std::uint64_t seed = 1;
    std::size_t edge_budget = 250000;
    std::size_t almost_linear_b = 2;
    std::size_t almost_linear_h = 1;
    std::size_t almost_linear_base = 1;
    std::size_t materialized_vertex_limit = 250000;
    std::size_t materialized_edge_limit = 1000000;
    std::optional<std::size_t> single_vertex_count;
    std::optional<std::size_t> single_edge_count;
    bool range_was_set = false;
};

struct RawEdge {
    albf::Vertex from;
    albf::Vertex to;
    double weight;
};

struct GeneratedGraph {
    albf::DirectedGraph graph;
    std::size_t negative_edge_count;
};

struct TimedBellmanFord {
    albf::SsspResult result;
    double seconds;
};

struct TimedShortcutting {
    albf::ShortcuttingResult result;
    double seconds;
};

struct TimedAlmostLinear {
    albf::AlmostLinearResult result;
    double seconds;
};

[[noreturn]] void usage_error(const std::string& message) {
    throw std::invalid_argument(message + " (use --help for usage)");
}

void print_usage(std::ostream& output) {
    output
        << "Usage: albf_benchmark [options]\n"
        << "\n"
        << "Generate potential-reweighted graphs with no negative cycles, run\n"
        << "Bellman-Ford, the earlier shortcut prototype, and the recursive\n"
        << "theorem-architecture solver; verify all results and emit CSV.\n"
        << "\n"
        << "Options:\n"
        << "  --min-n N              first vertex count (default: 16)\n"
        << "  --max-n N              last vertex count (default: 2048)\n"
        << "  --growth N             integer size multiplier (default: 2)\n"
        << "  --vertices N           benchmark one vertex count\n"
        << "  --edges-per-vertex N   density when using a size range (default: 6)\n"
        << "  --edges M              exact edge count; requires --vertices\n"
        << "  --repeats N            timed pairs per graph (default: 1)\n"
        << "  --seed N               64-bit generator seed (default: 1)\n"
        << "  --edge-budget N        shortcut edge budget; 0 means unlimited\n"
        << "                         (default: 250000)\n"
        << "  --almost-b N           recursive benchmark branching factor\n"
        << "                         (default: 2; engineering profile)\n"
        << "  --almost-h N           recursive benchmark layered hop bound\n"
        << "                         (default: 1; engineering profile)\n"
        << "  --almost-base N        exact-base negative-vertex threshold\n"
        << "                         (default: 1; engineering profile)\n"
        << "  --materialized-vertex-limit N\n"
        << "                         recursive construction cap; 0 is unlimited\n"
        << "                         (default: 250000)\n"
        << "  --materialized-edge-limit N\n"
        << "                         recursive construction cap; 0 is unlimited\n"
        << "                         (default: 1000000)\n"
        << "  -h, --help              show this help\n";
}

std::uint64_t parse_uint64(std::string_view text, std::string_view option) {
    if (text.empty() || text.front() == '-' || text.front() == '+') {
        usage_error(std::string(option) + " requires an unsigned integer");
    }

    std::uint64_t value = 0;
    const char* const begin = text.data();
    const char* const end = begin + text.size();
    const auto parsed = std::from_chars(begin, end, value);
    if (parsed.ec != std::errc{} || parsed.ptr != end) {
        usage_error(std::string(option) + " has an invalid unsigned integer: " +
                    std::string(text));
    }
    return value;
}

std::size_t parse_size(std::string_view text, std::string_view option) {
    const std::uint64_t value = parse_uint64(text, option);
    if (value > std::numeric_limits<std::size_t>::max()) {
        usage_error(std::string(option) + " is too large for this platform");
    }
    return static_cast<std::size_t>(value);
}

Configuration parse_arguments(int argc, char** argv) {
    Configuration configuration;

    for (int index = 1; index < argc; ++index) {
        std::string_view argument(argv[index]);
        if (argument == "-h" || argument == "--help") {
            print_usage(std::cout);
            std::exit(0);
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

        if (option == "--min-n") {
            configuration.minimum_vertices = parse_size(take_value(), option);
            configuration.range_was_set = true;
        } else if (option == "--max-n") {
            configuration.maximum_vertices = parse_size(take_value(), option);
            configuration.range_was_set = true;
        } else if (option == "--growth") {
            configuration.growth_factor = parse_size(take_value(), option);
        } else if (option == "--vertices") {
            configuration.single_vertex_count = parse_size(take_value(), option);
        } else if (option == "--edges-per-vertex") {
            configuration.edges_per_vertex = parse_size(take_value(), option);
        } else if (option == "--edges") {
            configuration.single_edge_count = parse_size(take_value(), option);
        } else if (option == "--repeats") {
            configuration.repeats = parse_size(take_value(), option);
        } else if (option == "--seed") {
            configuration.seed = parse_uint64(take_value(), option);
        } else if (option == "--edge-budget") {
            configuration.edge_budget = parse_size(take_value(), option);
        } else if (option == "--almost-b") {
            configuration.almost_linear_b = parse_size(take_value(), option);
        } else if (option == "--almost-h") {
            configuration.almost_linear_h = parse_size(take_value(), option);
        } else if (option == "--almost-base") {
            configuration.almost_linear_base = parse_size(take_value(), option);
        } else if (option == "--materialized-vertex-limit") {
            configuration.materialized_vertex_limit =
                parse_size(take_value(), option);
        } else if (option == "--materialized-edge-limit") {
            configuration.materialized_edge_limit =
                parse_size(take_value(), option);
        } else {
            usage_error("unknown option: " + std::string(option));
        }
    }

    if (configuration.single_vertex_count.has_value() &&
        configuration.range_was_set) {
        usage_error("--vertices cannot be combined with --min-n or --max-n");
    }
    if (configuration.single_edge_count.has_value() &&
        !configuration.single_vertex_count.has_value()) {
        usage_error("--edges requires --vertices");
    }
    if (configuration.repeats == 0) {
        usage_error("--repeats must be positive");
    }
    if (configuration.growth_factor < 2) {
        usage_error("--growth must be at least 2");
    }
    if (configuration.edges_per_vertex == 0) {
        usage_error("--edges-per-vertex must be positive");
    }
    if (configuration.almost_linear_b == 0 ||
        configuration.almost_linear_h == 0 ||
        configuration.almost_linear_base == 0) {
        usage_error("--almost-b, --almost-h, and --almost-base must be positive");
    }

    if (configuration.single_vertex_count.has_value()) {
        configuration.minimum_vertices = *configuration.single_vertex_count;
        configuration.maximum_vertices = *configuration.single_vertex_count;
    }
    if (configuration.minimum_vertices < 2) {
        usage_error("benchmarked graphs must contain at least two vertices");
    }
    if (configuration.minimum_vertices > configuration.maximum_vertices) {
        usage_error("--min-n cannot exceed --max-n");
    }

    // Potentials are multiples of 64 and all path arithmetic is deliberately
    // kept in the exact-integer range of IEEE-754 doubles.
    constexpr std::uint64_t maximum_exact_vertex_count =
        std::uint64_t{1} << 46U;
    if (static_cast<std::uint64_t>(configuration.maximum_vertices) >
        maximum_exact_vertex_count) {
        usage_error("vertex count is too large for exact generated weights");
    }
    return configuration;
}

std::uint64_t splitmix64(std::uint64_t value) {
    value += UINT64_C(0x9e3779b97f4a7c15);
    value = (value ^ (value >> 30U)) * UINT64_C(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> 27U)) * UINT64_C(0x94d049bb133111eb);
    return value ^ (value >> 31U);
}

std::uint64_t seed_for_size(std::uint64_t base_seed, std::size_t vertices) {
    return splitmix64(base_seed ^ splitmix64(static_cast<std::uint64_t>(vertices)));
}

std::size_t checked_edge_count(const Configuration& configuration,
                               std::size_t vertices) {
    if (configuration.single_edge_count.has_value()) {
        const std::size_t edges = *configuration.single_edge_count;
        if (edges < vertices - 1) {
            usage_error("--edges must be at least vertices - 1");
        }
        return edges;
    }
    if (vertices > std::numeric_limits<std::size_t>::max() /
                       configuration.edges_per_vertex) {
        usage_error("vertex count times edge density overflows");
    }
    return vertices * configuration.edges_per_vertex;
}

GeneratedGraph generate_graph(std::size_t vertex_count, std::size_t edge_count,
                              std::uint64_t seed) {
    std::mt19937_64 generator(seed);
    std::uniform_int_distribution<int> reduced_cost(0, 15);
    std::uniform_int_distribution<std::size_t> random_vertex(0,
                                                             vertex_count - 1);

    std::vector<std::size_t> ranks(vertex_count - 1);
    for (std::size_t rank = 0; rank < ranks.size(); ++rank) {
        ranks[rank] = rank;
    }
    std::shuffle(ranks.begin(), ranks.end(), generator);

    std::vector<double> potential(vertex_count);
    potential[0] = 64.0 * static_cast<double>(vertex_count - 1);
    for (std::size_t vertex = 1; vertex < vertex_count; ++vertex) {
        potential[vertex] = 64.0 * static_cast<double>(ranks[vertex - 1]);
    }

    std::vector<RawEdge> raw_edges;
    raw_edges.reserve(edge_count);
    std::size_t negative_edge_count = 0;

    const auto add_reweighted_edge = [&](albf::Vertex from, albf::Vertex to) {
        // Around a directed cycle the potential terms telescope, leaving only
        // the sum of nonnegative reduced costs. Thus negative cycles are
        // impossible even though many individual weights below are negative.
        const double weight = static_cast<double>(reduced_cost(generator)) +
                              potential[to] - potential[from];
        raw_edges.push_back(RawEdge{from, to, weight});
        if (weight < 0.0) {
            ++negative_edge_count;
        }
    };

    // This source star both reaches every vertex and is entirely negative: the
    // source has the unique largest potential, separated by at least 64 while a
    // reduced cost is at most 15.
    for (std::size_t vertex = 1;
         vertex < vertex_count && raw_edges.size() < edge_count; ++vertex) {
        add_reweighted_edge(0, vertex);
    }

    while (raw_edges.size() < edge_count) {
        albf::Vertex from = random_vertex(generator);
        albf::Vertex to = random_vertex(generator);
        while (to == from) {
            to = random_vertex(generator);
        }

        // At least every other non-backbone edge is forced downhill in the
        // potential, hence negative. The other half keeps the graph structurally
        // varied and may be positive or negative.
        const bool force_negative =
            ((raw_edges.size() - (vertex_count - 1)) % 2U) == 0U;
        if (force_negative && potential[from] < potential[to]) {
            std::swap(from, to);
        }
        add_reweighted_edge(from, to);
    }

    // Bellman-Ford is order-sensitive in practice. Shuffling prevents the source
    // star from making every run converge in a single conveniently ordered pass.
    std::shuffle(raw_edges.begin(), raw_edges.end(), generator);

    albf::DirectedGraph graph(vertex_count);
    graph.reserve_edges(edge_count);
    for (const RawEdge& edge : raw_edges) {
        graph.add_edge(edge.from, edge.to, edge.weight);
    }
    return GeneratedGraph{std::move(graph), negative_edge_count};
}

TimedBellmanFord time_bellman_ford(const albf::DirectedGraph& graph) {
    const auto start = std::chrono::steady_clock::now();
    albf::SsspResult result = albf::bellman_ford(graph, 0);
    const auto finish = std::chrono::steady_clock::now();
    return TimedBellmanFord{
        std::move(result), std::chrono::duration<double>(finish - start).count()};
}

TimedShortcutting time_shortcutting(const albf::DirectedGraph& graph,
                                    std::size_t edge_budget) {
    albf::ShortcuttingOptions options;
    options.edge_budget = edge_budget;
    const auto start = std::chrono::steady_clock::now();
    albf::ShortcuttingResult result = albf::shortcutting_sssp(graph, 0, options);
    const auto finish = std::chrono::steady_clock::now();
    return TimedShortcutting{
        std::move(result), std::chrono::duration<double>(finish - start).count()};
}

TimedAlmostLinear time_almost_linear(
    const albf::DirectedGraph& graph, const Configuration& configuration,
    std::uint64_t algorithm_seed) {
    albf::AlmostLinearOptions options;
    options.random_seed = algorithm_seed;
    options.parameters.b = configuration.almost_linear_b;
    options.parameters.h = configuration.almost_linear_h;
    options.parameters.base_negative_vertices =
        configuration.almost_linear_base;
    options.materialized_vertex_limit =
        configuration.materialized_vertex_limit;
    options.materialized_edge_limit = configuration.materialized_edge_limit;
    options.validate_invariants = false;

    const auto start = std::chrono::steady_clock::now();
    albf::AlmostLinearResult result =
        albf::almost_linear_bellman_ford(graph, 0, options);
    const auto finish = std::chrono::steady_clock::now();
    return TimedAlmostLinear{
        std::move(result),
        std::chrono::duration<double>(finish - start).count()};
}

std::string distance_text(double distance) {
    if (std::isinf(distance)) {
        return distance < 0.0 ? "-INF" : "+INF";
    }
    if (std::isnan(distance)) {
        return "NaN";
    }
    std::ostringstream output;
    output << std::setprecision(std::numeric_limits<double>::max_digits10)
           << distance;
    return output.str();
}

void verify_equal(const albf::SsspResult& baseline,
                  const albf::SsspResult& candidate,
                  std::string_view algorithm) {
    if (baseline.status != candidate.status) {
        throw std::runtime_error("status mismatch between Bellman-Ford and " +
                                 std::string(algorithm));
    }
    if (baseline.distance.size() != candidate.distance.size()) {
        throw std::runtime_error("distance vector size mismatch");
    }
    for (std::size_t vertex = 0; vertex < baseline.distance.size(); ++vertex) {
        if (baseline.distance[vertex] != candidate.distance[vertex]) {
            throw std::runtime_error(
                "distance mismatch at vertex " + std::to_string(vertex) +
                ": Bellman-Ford=" + distance_text(baseline.distance[vertex]) +
                ", " + std::string(algorithm) + "=" +
                distance_text(candidate.distance[vertex]));
        }
    }
    if (baseline.affected_by_negative_cycle !=
        candidate.affected_by_negative_cycle) {
        throw std::runtime_error("negative-cycle affected-set mismatch");
    }
    if (baseline.status != albf::SsspStatus::success) {
        throw std::runtime_error(
            "generated graph unexpectedly reported a reachable negative cycle");
    }
}

void emit_rows(std::size_t vertex_count, std::size_t edge_count,
               std::size_t negative_edge_count, std::uint64_t seed,
               std::size_t repeat, const TimedBellmanFord& baseline,
               const TimedShortcutting& shortcutting,
               const TimedAlmostLinear& almost_linear) {
    std::cout << vertex_count << ',' << edge_count << ',' << negative_edge_count
              << ',' << seed << ',' << repeat << ",bellman-ford,"
              << std::setprecision(9) << baseline.seconds
              << ",,,,,,,,,\n";
    std::cout << vertex_count << ',' << edge_count << ',' << negative_edge_count
              << ',' << seed << ',' << repeat << ",shortcutting,"
              << std::setprecision(9) << shortcutting.seconds << ','
              << shortcutting.result.stats.rounds << ",,,"
              << shortcutting.result.stats.peak_vertices << ','
              << shortcutting.result.stats.peak_edges << ','
              << shortcutting.result.stats.shortcuts_added << ','
              << (shortcutting.result.stats.budget_fallback ? 1 : 0)
              << ",,1\n";
    std::cout << vertex_count << ',' << edge_count << ',' << negative_edge_count
              << ',' << seed << ',' << repeat
              << ",almost-linear-engineering," << std::setprecision(9)
              << almost_linear.seconds << ','
              << almost_linear.result.stats.total_shortcut_rounds << ','
              << almost_linear.result.stats.recursion_calls << ','
              << almost_linear.result.stats.maximum_recursion_depth << ','
              << almost_linear.result.stats.peak_vertices_in_one_instance << ','
              << almost_linear.result.stats.peak_edges_in_one_instance << ','
              << almost_linear.result.stats.total_shortcuts_added << ','
              << (almost_linear.result.stats.used_exact_resource_fallback ? 1
                                                                           : 0)
              << ','
              << (almost_linear.result.stats.used_exact_safety_fallback ? 1
                                                                         : 0)
              << ','
              << (almost_linear.result.stats.used_nonpaper_parameters ? 1 : 0)
              << '\n';
}

void benchmark_size(const Configuration& configuration,
                    std::size_t vertex_count) {
    const std::size_t edge_count =
        checked_edge_count(configuration, vertex_count);
    const std::uint64_t graph_seed =
        seed_for_size(configuration.seed, vertex_count);
    GeneratedGraph generated =
        generate_graph(vertex_count, edge_count, graph_seed);

    for (std::size_t repeat = 0; repeat < configuration.repeats; ++repeat) {
        // Alternate execution order to reduce systematic cache/temperature bias.
        std::optional<TimedBellmanFord> baseline;
        std::optional<TimedShortcutting> shortcutting;
        std::optional<TimedAlmostLinear> almost_linear;
        const std::uint64_t algorithm_seed =
            splitmix64(graph_seed ^ static_cast<std::uint64_t>(repeat));
        if (repeat % 3U == 0U) {
            baseline = time_bellman_ford(generated.graph);
            shortcutting =
                time_shortcutting(generated.graph, configuration.edge_budget);
            almost_linear = time_almost_linear(
                generated.graph, configuration, algorithm_seed);
        } else if (repeat % 3U == 1U) {
            shortcutting =
                time_shortcutting(generated.graph, configuration.edge_budget);
            almost_linear = time_almost_linear(
                generated.graph, configuration, algorithm_seed);
            baseline = time_bellman_ford(generated.graph);
        } else {
            almost_linear = time_almost_linear(
                generated.graph, configuration, algorithm_seed);
            baseline = time_bellman_ford(generated.graph);
            shortcutting =
                time_shortcutting(generated.graph, configuration.edge_budget);
        }

        verify_equal(baseline->result, shortcutting->result.sssp,
                     "shortcutting");
        verify_equal(baseline->result, almost_linear->result.sssp,
                     "almost-linear-engineering");
        emit_rows(vertex_count, edge_count, generated.negative_edge_count,
                  configuration.seed, repeat, *baseline, *shortcutting,
                  *almost_linear);
    }
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const Configuration configuration = parse_arguments(argc, argv);
        std::cout << "n,m,negative_edges,seed,repeat,algorithm,seconds,rounds,"
                     "recursion_calls,max_depth,peak_vertices,peak_edges,"
                     "shortcuts_added,resource_fallback,safety_fallback,"
                     "nonpaper_parameters\n";

        std::size_t vertex_count = configuration.minimum_vertices;
        while (true) {
            benchmark_size(configuration, vertex_count);
            if (vertex_count == configuration.maximum_vertices) {
                break;
            }
            if (vertex_count > configuration.maximum_vertices /
                                   configuration.growth_factor) {
                vertex_count = configuration.maximum_vertices;
            } else {
                vertex_count *= configuration.growth_factor;
            }
        }
    } catch (const std::exception& error) {
        std::cerr << "albf_benchmark: " << error.what() << '\n';
        return 1;
    }
    return 0;
}
