#include "albf/almost_linear.hpp"
#include "albf/sssp.hpp"

#include <algorithm>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {

enum class GraphFamily {
  negative_chain,
  random_potential,
};

enum class FamilySelection {
  negative_chain,
  random_potential,
  both,
};

struct Configuration {
  std::vector<std::size_t> sizes{768, 1152, 1728, 2592, 3888};
  std::size_t edges_per_vertex = 4;
  std::size_t samples = 3;
  std::uint64_t master_seed = 1;
  FamilySelection families = FamilySelection::both;
  // Zero uses the library's generalized asymptotic schedule. A nonzero
  // value is an explicit experiment and is labelled non-asymptotic.
  std::size_t hop_bound = 0;
  std::size_t branching_factor = 0;
  std::size_t base_negative_vertices = 0;
};

[[nodiscard]] bool asymptotic_schedule(const Configuration &configuration) {
  return configuration.hop_bound == 0 && configuration.branching_factor == 0 &&
         configuration.base_negative_vertices == 0;
}

struct GeneratedGraph {
  albf::DirectedGraph graph;
  std::size_t negative_edges = 0;
  std::size_t negative_vertices = 0;
};

struct RawRun {
  bool asymptotic_parameters = true;
  GraphFamily family = GraphFamily::negative_chain;
  std::size_t branching_factor = 0;
  std::size_t hop_bound = 0;
  std::size_t base_negative_vertices = 0;
  std::size_t vertices = 0;
  std::size_t edges = 0;
  std::size_t negative_edges = 0;
  std::size_t negative_vertices = 0;
  bool almost_linear_used_recursion = false;
  std::size_t sample = 0;
  std::uint64_t graph_seed = 0;
  std::uint64_t algorithm_seed = 0;
  double seconds = 0.0;
  double bellman_ford_seconds = 0.0;
  std::uint64_t bellman_ford_passes = 0;
  std::uint64_t bellman_ford_edge_scans = 0;
  std::uint64_t edge_scans = 0;
  std::uint64_t recursion_input_edges = 0;
  std::uint64_t recursion_input_tree_nodes = 0;
  std::size_t peak_edges = 0;
  std::size_t peak_tree_nodes = 0;
  std::uint64_t recursion_calls = 0;
  std::uint64_t shortcut_rounds = 0;
  std::uint64_t uniform_closures_skipped = 0;
  // Which parts of the paper a row actually reached. A run that stays at
  // recursion depth 1 with a single shortcut round has not exercised the
  // Section 4.5 cross-iteration charge or the Section 4.6 data structure, so
  // its scaling numbers say nothing about either.
  std::uint64_t max_recursion_depth = 0;
  std::uint64_t maintenance_rebuilds = 0;
  std::uint64_t maintenance_tree_nodes_pruned = 0;
  std::uint64_t maintenance_tree_arc_splices = 0;
  std::uint64_t shortcut_edges_added = 0;
  std::uint64_t auxiliary_shortcut_edges_added = 0;
};

// Running maxima of the coverage counters across every row of one family.
struct Coverage {
  std::uint64_t recursion_depth = 0;
  std::uint64_t shortcut_rounds = 0;
  std::uint64_t maintenance_rebuilds = 0;
  std::uint64_t maintenance_tree_nodes_pruned = 0;
  std::uint64_t maintenance_tree_arc_splices = 0;

  void observe(const albf::AlmostLinearStats &stats) {
    recursion_depth = std::max(recursion_depth, stats.max_recursion_depth);
    shortcut_rounds = std::max(shortcut_rounds, stats.shortcut_rounds);
    maintenance_rebuilds =
        std::max(maintenance_rebuilds, stats.maintenance_rebuilds);
    maintenance_tree_nodes_pruned =
        std::max(maintenance_tree_nodes_pruned,
                 stats.maintenance_tree_nodes_pruned);
    maintenance_tree_arc_splices =
        std::max(maintenance_tree_arc_splices,
                 stats.maintenance_tree_arc_splices);
  }
};

[[noreturn]] void usage_error(const std::string &message) {
  throw std::invalid_argument(message + " (use --help for usage)");
}

void print_usage(std::ostream &output) {
  output
      << "Usage: albf_benchmark [options]\n"
      << "\n"
      << "Reproducible integer-only scaling benchmark. Every timed result is\n"
      << "checked against Bellman-Ford before it is emitted. CSV is written\n"
      << "to stdout; min/median/max measurements and log slopes go to stderr.\n"
      << "The shared public adjacency index is built before timing. ALBF's\n"
      << "edge_scans field counts search adjacency, not normalization/tree\n"
      << "passes; Bellman-Ford's counter covers all of its edge inspections.\n"
      << "\n"
      << "Options:\n"
      << "  --family chain|random|both  graph families (default: both)\n"
      << "  --sizes N,N,...             increasing vertex counts\n"
      << "                               (default: 768,1152,1728,2592,3888)\n"
      << "  --density N                 edges per vertex (default: 4)\n"
      << "  --samples N                 paired graph/algorithm samples\n"
      << "                               per family and size (default: 3)\n"
      << "  --seed N                    master seed (default: 1)\n"
      << "  --hop-bound N               explicit h override (default: library's\n"
      << "                               generalized asymptotic schedule)\n"
      << "  --branching-factor N        explicit b override (default: schedule)\n"
      << "  --base N                    explicit base-case |N| threshold\n"
      << "                               (default: b^3)\n"
      << "  -h, --help                  show this help\n"
      << "\n"
      << "Any explicit parameter labels every row explicit_non_asymptotic.\n"
      << "The default schedule only starts a shortcut round once the instance\n"
      << "has more than b^3 negative vertices, and only reaches a second\n"
      << "recursion level past roughly b^4, so at ordinary sizes it stays at\n"
      << "depth 1 with one round and never runs Section 4.6 maintenance. Lower\n"
      << "--branching-factor and --base to exercise that part of the algorithm;\n"
      << "the per-family coverage line reports what each run actually reached.\n";
}

std::uint64_t parse_uint64(std::string_view text, std::string_view option) {
  if (text.empty() || text.front() == '-' || text.front() == '+') {
    usage_error(std::string(option) + " requires an unsigned integer");
  }
  std::uint64_t value = 0;
  const char *const begin = text.data();
  const char *const end = begin + text.size();
  const auto parsed = std::from_chars(begin, end, value);
  if (parsed.ec != std::errc{} || parsed.ptr != end) {
    usage_error(std::string(option) + " has an invalid integer");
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

std::vector<std::size_t> parse_sizes(std::string_view text) {
  std::vector<std::size_t> sizes;
  for (std::size_t begin = 0; begin <= text.size();) {
    const std::size_t comma = text.find(',', begin);
    const std::size_t end =
        comma == std::string_view::npos ? text.size() : comma;
    if (begin == end) {
      usage_error("--sizes contains an empty item");
    }
    sizes.push_back(parse_size(text.substr(begin, end - begin), "--sizes"));
    if (comma == std::string_view::npos) {
      break;
    }
    begin = comma + 1;
  }
  for (std::size_t index = 0; index < sizes.size(); ++index) {
    if (sizes[index] < 2) {
      usage_error("every --sizes entry must be at least 2");
    }
    if (index != 0 && sizes[index - 1] >= sizes[index]) {
      usage_error("--sizes entries must be strictly increasing");
    }
  }
  return sizes;
}

Configuration parse_arguments(int argc, char **argv) {
  Configuration configuration;
  for (int index = 1; index < argc; ++index) {
    const std::string_view option(argv[index]);
    if (option == "-h" || option == "--help") {
      print_usage(std::cout);
      std::exit(EXIT_SUCCESS);
    }
    const auto value = [&]() -> std::string_view {
      if (++index >= argc) {
        usage_error(std::string(option) + " requires a value");
      }
      return argv[index];
    };

    if (option == "--family") {
      const std::string_view family = value();
      if (family == "chain") {
        configuration.families = FamilySelection::negative_chain;
      } else if (family == "random") {
        configuration.families = FamilySelection::random_potential;
      } else if (family == "both") {
        configuration.families = FamilySelection::both;
      } else {
        usage_error("--family must be chain, random, or both");
      }
    } else if (option == "--sizes") {
      configuration.sizes = parse_sizes(value());
    } else if (option == "--density") {
      configuration.edges_per_vertex = parse_size(value(), option);
    } else if (option == "--samples") {
      configuration.samples = parse_size(value(), option);
    } else if (option == "--seed") {
      configuration.master_seed = parse_uint64(value(), option);
    } else if (option == "--hop-bound") {
      configuration.hop_bound = parse_size(value(), option);
    } else if (option == "--branching-factor") {
      configuration.branching_factor = parse_size(value(), option);
      if (configuration.branching_factor < 2) {
        usage_error("--branching-factor must be at least 2");
      }
    } else if (option == "--base") {
      configuration.base_negative_vertices = parse_size(value(), option);
      if (configuration.base_negative_vertices == 0) {
        usage_error("--base must be positive");
      }
    } else {
      usage_error("unknown option: " + std::string(option));
    }
  }
  if (configuration.edges_per_vertex == 0 || configuration.samples == 0) {
    usage_error("--density and --samples must be positive");
  }
  return configuration;
}

std::string_view family_name(GraphFamily family) {
  return family == GraphFamily::negative_chain ? "chain" : "random";
}

std::vector<GraphFamily> selected_families(FamilySelection selection) {
  if (selection == FamilySelection::negative_chain) {
    return {GraphFamily::negative_chain};
  }
  if (selection == FamilySelection::random_potential) {
    return {GraphFamily::random_potential};
  }
  return {GraphFamily::negative_chain, GraphFamily::random_potential};
}

std::uint64_t splitmix64(std::uint64_t value) {
  value += UINT64_C(0x9e3779b97f4a7c15);
  value = (value ^ (value >> 30U)) * UINT64_C(0xbf58476d1ce4e5b9);
  value = (value ^ (value >> 27U)) * UINT64_C(0x94d049bb133111eb);
  return value ^ (value >> 31U);
}

std::uint64_t uniform_below(std::mt19937_64 &random,
                            std::uint64_t exclusive_upper_bound) {
  if (exclusive_upper_bound == 0) {
    throw std::logic_error("uniform_below requires a positive bound");
  }
  // Reject the short prefix so the remaining 2^64 - threshold outcomes divide
  // evenly by the bound. This fixes the seed-to-value mapping independently of
  // the standard library's uniform_int_distribution implementation.
  const std::uint64_t threshold =
      (UINT64_C(0) - exclusive_upper_bound) % exclusive_upper_bound;
  for (;;) {
    const std::uint64_t value = random();
    if (value >= threshold) {
      return value % exclusive_upper_bound;
    }
  }
}

std::uint64_t derived_seed(std::uint64_t master, std::uint64_t stream,
                           std::uint64_t item) {
  const std::uint64_t seed =
      splitmix64(master ^ splitmix64(stream) ^ splitmix64(item));
  return seed == 0 ? 1 : seed;
}

std::uint64_t sample_key(GraphFamily family, std::size_t vertices,
                         std::size_t sample) {
  const std::uint64_t family_key =
      family == GraphFamily::negative_chain ? UINT64_C(0x434841494e)
                                            : UINT64_C(0x52414e444f4d);
  return splitmix64(family_key) ^
         splitmix64(static_cast<std::uint64_t>(vertices)) ^
         splitmix64(static_cast<std::uint64_t>(sample));
}

std::size_t target_edge_count(const Configuration &configuration,
                              std::size_t vertices) {
  if (vertices > std::numeric_limits<std::size_t>::max() /
                     configuration.edges_per_vertex) {
    usage_error("vertex count times density overflows");
  }
  return std::max(vertices - 1, vertices * configuration.edges_per_vertex);
}

GeneratedGraph generate_graph(std::size_t vertex_count, std::size_t edge_count,
                              std::uint64_t seed, GraphFamily family) {
  static_assert(sizeof(std::size_t) <= sizeof(std::uint64_t),
                "the benchmark requires size_t to fit in uint64_t");
  std::mt19937_64 random(seed);
  constexpr albf::Weight maximum_potential_magnitude = INT64_C(1000000000000);
  const std::uint64_t scaled_vertices =
      vertex_count > static_cast<std::size_t>(maximum_potential_magnitude / 8)
          ? static_cast<std::uint64_t>(maximum_potential_magnitude)
          : static_cast<std::uint64_t>(vertex_count) * 8U;
  const albf::Weight potential_magnitude =
      static_cast<albf::Weight>(scaled_vertices);

  std::vector<albf::Weight> potential(vertex_count);
  if (family == GraphFamily::negative_chain) {
    constexpr albf::Weight step = 64;
    if (vertex_count - 1 >
        static_cast<std::size_t>(std::numeric_limits<albf::Weight>::max() /
                                 step)) {
      usage_error("chain potential does not fit int64");
    }
    for (albf::Vertex vertex = 0; vertex < vertex_count; ++vertex) {
      potential[vertex] =
          albf::checked_weight_mul(-step, static_cast<albf::Weight>(vertex));
    }
  } else {
    for (albf::Weight &value : potential) {
      const std::uint64_t offset =
          uniform_below(random, 2U * scaled_vertices + 1U);
      value = albf::checked_weight_sub(
          static_cast<albf::Weight>(offset), potential_magnitude);
    }
    potential[0] = 0;
  }

  GeneratedGraph generated{albf::DirectedGraph(vertex_count), 0, 0};
  std::vector<bool> has_negative_out_edge(vertex_count, false);
  const auto add_edge = [&](albf::Vertex from, albf::Vertex to,
                            albf::Weight reduced_cost) {
    const albf::Weight weight = albf::checked_weight_add(
        reduced_cost,
        albf::checked_weight_sub(potential[to], potential[from]));
    generated.graph.add_edge(from, to, weight);
    if (weight < 0) {
      ++generated.negative_edges;
      if (!has_negative_out_edge[from]) {
        has_negative_out_edge[from] = true;
        ++generated.negative_vertices;
      }
    }
  };

  if (family == GraphFamily::negative_chain) {
    // The graph is still the forward source-reachable chain, but descending
    // insertion prevents in-place Bellman-Ford from settling it in one pass.
    for (albf::Vertex vertex = vertex_count - 1; vertex > 0; --vertex) {
      add_edge(vertex - 1, vertex, 0);
    }
  } else {
    for (albf::Vertex vertex = 1; vertex < vertex_count; ++vertex) {
      add_edge(vertex - 1, vertex,
               static_cast<albf::Weight>(uniform_below(random, 32)));
    }
  }
  while (generated.graph.edge_count() < edge_count) {
    const albf::Weight reduced_cost =
        family == GraphFamily::negative_chain
            ? static_cast<albf::Weight>(1 + uniform_below(random, 31))
            : static_cast<albf::Weight>(uniform_below(random, 32));
    // Keep seed-to-graph mapping independent of function-argument evaluation
    // order and compiler optimization.
    const albf::Vertex from = static_cast<albf::Vertex>(
        uniform_below(random, static_cast<std::uint64_t>(vertex_count)));
    const albf::Vertex to = static_cast<albf::Vertex>(
        uniform_below(random, static_cast<std::uint64_t>(vertex_count)));
    add_edge(from, to, reduced_cost);
  }
  return generated;
}

void verify_equal(const albf::SsspResult &actual,
                  const albf::SsspResult &expected) {
  if (actual.status != expected.status) {
    throw std::runtime_error("solver and Bellman-Ford statuses differ");
  }
  if (actual.distance.size() != expected.distance.size()) {
    throw std::runtime_error(
        "solver and Bellman-Ford result sizes differ (" +
        std::to_string(actual.distance.size()) + " versus " +
        std::to_string(expected.distance.size()) + ")");
  }
  for (albf::Vertex vertex = 0; vertex < actual.distance.size(); ++vertex) {
    const albf::DistanceLabel &left = actual.distance[vertex];
    const albf::DistanceLabel &right = expected.distance[vertex];
    if (left.kind != right.kind ||
        (left.kind == albf::DistanceKind::finite &&
         left.value != right.value)) {
      throw std::runtime_error("solver differs from Bellman-Ford at vertex " +
                               std::to_string(vertex));
    }
  }
}

albf::AlmostLinearOptions benchmark_options(
    std::uint64_t seed, const Configuration &configuration) {
  albf::AlmostLinearOptions options;
  options.random_seed = seed;
  options.hop_bound = configuration.hop_bound;
  options.branching_factor = configuration.branching_factor;
  options.base_negative_vertices = configuration.base_negative_vertices;
  return options;
}

void require_parameter_mode(const albf::AlmostLinearResult &result,
                            bool expect_asymptotic) {
  if (result.stats.asymptotic_parameters != expect_asymptotic) {
    throw std::logic_error(
        "benchmark result reported the wrong parameter mode");
  }
}

void warm_up(const Configuration &configuration) {
  constexpr std::size_t vertices = 16;
  constexpr std::size_t edges = 64;
  const std::uint64_t graph_seed = derived_seed(
      configuration.master_seed, UINT64_C(0x5741524d47524150), 0);
  const std::uint64_t algorithm_seed = derived_seed(
      configuration.master_seed, UINT64_C(0x5741524d414c474f), 0);
  const GeneratedGraph generated =
      generate_graph(vertices, edges, graph_seed, GraphFamily::negative_chain);
  generated.graph.prepare_adjacency();
  const albf::SsspResult reference = albf::bellman_ford(generated.graph, 0);
  albf::AlmostLinearOptions options =
      benchmark_options(algorithm_seed, configuration);
  options.base_negative_vertices = 1;
  const albf::AlmostLinearResult result = albf::almost_linear_bellman_ford(
      generated.graph, 0, options);
  if (reference.status != albf::SsspStatus::success) {
    throw std::logic_error("warm-up graph unexpectedly has a negative cycle");
  }
  require_parameter_mode(result, false);
  verify_equal(result.sssp, reference);
}

struct SampleSummary {
  double minimum = 0.0;
  double median = 0.0;
  double maximum = 0.0;
};

SampleSummary summarize(std::vector<double> values) {
  if (values.empty()) {
    throw std::logic_error("cannot summarize no samples");
  }
  std::sort(values.begin(), values.end());
  const std::size_t middle = values.size() / 2;
  const double sample_median =
      values.size() % 2 == 0
          ? (values[middle - 1] + values[middle]) / 2.0
          : values[middle];
  return SampleSummary{values.front(), sample_median, values.back()};
}

struct LogFit {
  double slope = 0.0;
  double r_squared = 0.0;
};

LogFit log_fit(const std::vector<double> &x, const std::vector<double> &y) {
  if (x.size() != y.size() || x.size() < 2) {
    throw std::logic_error("a log fit needs matching nontrivial samples");
  }
  double mean_x = 0.0;
  double mean_y = 0.0;
  for (std::size_t index = 0; index < x.size(); ++index) {
    if (x[index] <= 0.0 || y[index] <= 0.0) {
      throw std::logic_error("a log fit needs positive samples");
    }
    mean_x += std::log(x[index]);
    mean_y += std::log(y[index]);
  }
  mean_x /= static_cast<double>(x.size());
  mean_y /= static_cast<double>(y.size());

  double covariance = 0.0;
  double variance_x = 0.0;
  double variance_y = 0.0;
  for (std::size_t index = 0; index < x.size(); ++index) {
    const double centered_x = std::log(x[index]) - mean_x;
    const double centered_y = std::log(y[index]) - mean_y;
    covariance += centered_x * centered_y;
    variance_x += centered_x * centered_x;
    variance_y += centered_y * centered_y;
  }
  if (variance_x == 0.0) {
    throw std::logic_error("a log fit needs distinct graph sizes");
  }
  const double r_squared =
      variance_y == 0.0 ? 1.0
                        : covariance * covariance / (variance_x * variance_y);
  return LogFit{covariance / variance_x, r_squared};
}

LogFit log_fit_if_positive(const std::vector<double> &x,
                           const std::vector<double> &y) {
  if (x.size() != y.size() || x.size() < 2) {
    throw std::logic_error("a log fit needs matching nontrivial samples");
  }
  if (std::any_of(y.begin(), y.end(),
                  [](double value) { return value <= 0.0; })) {
    const double unavailable = std::numeric_limits<double>::quiet_NaN();
    return LogFit{unavailable, unavailable};
  }
  return log_fit(x, y);
}

double local_log_slope(double previous_x, double current_x, double previous_y,
                       double current_y) {
  if (previous_x <= 0.0 || current_x <= previous_x || previous_y <= 0.0 ||
      current_y <= 0.0) {
    return std::numeric_limits<double>::quiet_NaN();
  }
  return std::log(current_y / previous_y) /
         std::log(current_x / previous_x);
}

void print_sample_summary(std::string_view metric,
                          const SampleSummary &summary) {
  std::cerr << ' ' << metric << "_min=" << summary.minimum << ' ' << metric
            << "_median=" << summary.median << ' ' << metric
            << "_max=" << summary.maximum;
}

void print_csv_header() {
  std::cout << "mode,b,h,base,family,n,m,negative_edges,negative_vertices,"
               "almost_linear_used_recursion,sample,graph_seed,algorithm_seed,"
               "seconds,bellman_ford_seconds,bellman_ford_passes,"
               "bellman_ford_edge_scans,edge_scans,"
               "recursion_input_edges,recursion_input_tree_nodes,"
               "peak_edges,peak_tree_nodes,recursion_calls,shortcut_rounds,"
               "uniform_closures_skipped,max_recursion_depth,"
               "maintenance_rebuilds,maintenance_tree_nodes_pruned,"
               "maintenance_tree_arc_splices,shortcut_edges_added,"
               "auxiliary_shortcut_edges_added\n";
}

void print_csv_row(const RawRun &run) {
  std::cout << (run.asymptotic_parameters
                    ? "generalized_asymptotic"
                    : "explicit_non_asymptotic")
            << ',' << run.branching_factor << ',' << run.hop_bound << ','
            << run.base_negative_vertices << ',' << family_name(run.family)
            << ',' << run.vertices << ',' << run.edges << ','
            << run.negative_edges << ',' << run.negative_vertices << ','
            << (run.almost_linear_used_recursion ? "true" : "false") << ','
            << run.sample << ',' << run.graph_seed << ','
            << run.algorithm_seed << ','
            << std::setprecision(12) << run.seconds << ','
            << run.bellman_ford_seconds << ',' << run.bellman_ford_passes
            << ',' << run.bellman_ford_edge_scans << ',' << run.edge_scans
            << ','
            << run.recursion_input_edges << ','
            << run.recursion_input_tree_nodes << ',' << run.peak_edges << ','
            << run.peak_tree_nodes << ',' << run.recursion_calls << ','
            << run.shortcut_rounds << ',' << run.uniform_closures_skipped
            << ',' << run.max_recursion_depth << ','
            << run.maintenance_rebuilds << ','
            << run.maintenance_tree_nodes_pruned << ','
            << run.maintenance_tree_arc_splices << ','
            << run.shortcut_edges_added << ','
            << run.auxiliary_shortcut_edges_added << '\n';
}

void run_family(const Configuration &configuration, GraphFamily family) {
  std::vector<std::size_t> fitted_vertices;
  std::vector<double> fitted_edges;
  std::vector<double> fitted_times;
  std::vector<double> fitted_bellman_ford_times;
  std::vector<double> fitted_bellman_ford_passes;
  std::vector<double> fitted_bellman_ford_scans;
  std::vector<double> fitted_scans;
  std::vector<double> fitted_recursion_edges;
  std::vector<double> fitted_recursion_tree_nodes;
  std::vector<double> fitted_peak_edges;
  std::vector<double> fitted_peak_tree_nodes;
  // Global fits use per-size medians over only the samples that actually
  // entered shortcut recursion. The vectors above remain all-sample medians
  // for the adjacent-size diagnostics printed during the run.
  std::vector<double> recursive_fitted_edges;
  std::vector<double> recursive_fitted_times;
  std::vector<double> recursive_fitted_bellman_ford_times;
  std::vector<double> recursive_fitted_bellman_ford_passes;
  std::vector<double> recursive_fitted_bellman_ford_scans;
  std::vector<double> recursive_fitted_scans;
  std::vector<double> recursive_fitted_recursion_edges;
  std::vector<double> recursive_fitted_recursion_tree_nodes;
  std::vector<double> recursive_fitted_peak_edges;
  std::vector<double> recursive_fitted_peak_tree_nodes;
  const std::size_t family_parity =
      family == GraphFamily::negative_chain ? 0U : 1U;
  Coverage coverage;

  for (std::size_t size_index = 0;
       size_index < configuration.sizes.size(); ++size_index) {
    const std::size_t vertices = configuration.sizes[size_index];
    const std::size_t edges = target_edge_count(configuration, vertices);
    std::vector<double> times;
    std::vector<double> bellman_ford_times;
    std::vector<double> bellman_ford_passes;
    std::vector<double> bellman_ford_scans;
    std::vector<double> scans;
    std::vector<double> recursion_edges;
    std::vector<double> recursion_tree_nodes;
    std::vector<double> peak_edges;
    std::vector<double> peak_tree_nodes;
    std::vector<double> recursive_times;
    std::vector<double> recursive_bellman_ford_times;
    std::vector<double> recursive_bellman_ford_passes;
    std::vector<double> recursive_bellman_ford_scans;
    std::vector<double> recursive_scans;
    std::vector<double> recursive_recursion_edges;
    std::vector<double> recursive_recursion_tree_nodes;
    std::vector<double> recursive_peak_edges;
    std::vector<double> recursive_peak_tree_nodes;

    for (std::size_t sample = 0; sample < configuration.samples; ++sample) {
      const std::uint64_t key = sample_key(family, vertices, sample);
      const std::uint64_t graph_seed = derived_seed(
          configuration.master_seed, UINT64_C(0x4752415048), key);
      const std::uint64_t algorithm_seed = derived_seed(
          configuration.master_seed, UINT64_C(0x414c474f), key);
      const GeneratedGraph generated =
          generate_graph(vertices, edges, graph_seed, family);
      generated.graph.prepare_adjacency();

      const albf::AlmostLinearOptions options =
          benchmark_options(algorithm_seed, configuration);
      albf::SsspResult reference;
      albf::BellmanFordStats reference_stats;
      albf::AlmostLinearResult result;
      double reference_seconds = 0.0;
      double seconds = 0.0;
      const auto time_reference = [&] {
        const auto start = std::chrono::steady_clock::now();
        reference =
            albf::bellman_ford(generated.graph, 0, reference_stats);
        const auto stop = std::chrono::steady_clock::now();
        reference_seconds =
            std::chrono::duration<double>(stop - start).count();
      };
      const auto time_solver = [&] {
        const auto start = std::chrono::steady_clock::now();
        result =
            albf::almost_linear_bellman_ford(generated.graph, 0, options);
        const auto stop = std::chrono::steady_clock::now();
        seconds = std::chrono::duration<double>(stop - start).count();
      };
      // Alternate continuously across family/size/sample coordinates so odd
      // sample counts do not reset the same implementation to first place in
      // every group.
      const bool solver_first =
          (family_parity ^ (size_index & 1U) ^ (sample & 1U)) != 0;
      if (solver_first) {
        time_solver();
        time_reference();
      } else {
        time_reference();
        time_solver();
      }
      if (reference.status != albf::SsspStatus::success) {
        throw std::logic_error("potential-generated graph has a negative cycle");
      }
      require_parameter_mode(result, asymptotic_schedule(configuration));
      verify_equal(result.sssp, reference);
      coverage.observe(result.stats);
      const bool used_recursion = result.stats.max_recursion_depth != 0;

      times.push_back(seconds);
      bellman_ford_times.push_back(reference_seconds);
      bellman_ford_passes.push_back(
          static_cast<double>(reference_stats.relaxation_passes));
      bellman_ford_scans.push_back(
          static_cast<double>(reference_stats.edge_scans));
      scans.push_back(static_cast<double>(result.stats.edge_scans));
      recursion_edges.push_back(
          static_cast<double>(result.stats.recursion_tree_input_edges));
      recursion_tree_nodes.push_back(static_cast<double>(
          result.stats.recursion_tree_input_maintenance_nodes));
      peak_edges.push_back(static_cast<double>(result.stats.peak_edges));
      peak_tree_nodes.push_back(
          static_cast<double>(result.stats.peak_maintenance_tree_nodes));
      if (used_recursion) {
        recursive_times.push_back(seconds);
        recursive_bellman_ford_times.push_back(reference_seconds);
        recursive_bellman_ford_passes.push_back(
            static_cast<double>(reference_stats.relaxation_passes));
        recursive_bellman_ford_scans.push_back(
            static_cast<double>(reference_stats.edge_scans));
        recursive_scans.push_back(
            static_cast<double>(result.stats.edge_scans));
        recursive_recursion_edges.push_back(
            static_cast<double>(result.stats.recursion_tree_input_edges));
        recursive_recursion_tree_nodes.push_back(static_cast<double>(
            result.stats.recursion_tree_input_maintenance_nodes));
        recursive_peak_edges.push_back(
            static_cast<double>(result.stats.peak_edges));
        recursive_peak_tree_nodes.push_back(
            static_cast<double>(result.stats.peak_maintenance_tree_nodes));
      }
      print_csv_row(RawRun{result.stats.asymptotic_parameters,
                           family,
                           result.stats.branching_factor,
                           result.stats.hop_bound,
                           result.stats.base_negative_vertices,
                           vertices,
                           edges,
                           generated.negative_edges,
                           generated.negative_vertices,
                           used_recursion,
                           sample,
                           graph_seed,
                           algorithm_seed,
                           seconds,
                           reference_seconds,
                           reference_stats.relaxation_passes,
                           reference_stats.edge_scans,
                           result.stats.edge_scans,
                           result.stats.recursion_tree_input_edges,
                           result.stats
                               .recursion_tree_input_maintenance_nodes,
                           result.stats.peak_edges,
                           result.stats.peak_maintenance_tree_nodes,
                           result.stats.recursion_calls,
                           result.stats.shortcut_rounds,
                           result.stats.uniform_initial_closures_skipped,
                           result.stats.max_recursion_depth,
                           result.stats.maintenance_rebuilds,
                           result.stats.maintenance_tree_nodes_pruned,
                           result.stats.maintenance_tree_arc_splices,
                           result.stats.shortcut_edges_added,
                           result.stats.auxiliary_shortcut_edges_added});
    }

    const SampleSummary time_summary = summarize(times);
    const SampleSummary reference_summary = summarize(bellman_ford_times);
    const SampleSummary reference_pass_summary =
        summarize(bellman_ford_passes);
    const SampleSummary reference_scan_summary = summarize(bellman_ford_scans);
    const SampleSummary scan_summary = summarize(scans);
    const SampleSummary recursion_edge_summary = summarize(recursion_edges);
    const SampleSummary recursion_tree_summary =
        summarize(recursion_tree_nodes);
    const SampleSummary peak_edge_summary = summarize(peak_edges);
    const SampleSummary peak_tree_summary = summarize(peak_tree_nodes);
    std::cerr << std::fixed << std::setprecision(6)
              << "summary family=" << family_name(family)
              << " n=" << vertices << " m=" << edges
              << " samples=" << configuration.samples
              << " sample_scope=all_samples";
    print_sample_summary("seconds", time_summary);
    print_sample_summary("bellman_ford_seconds", reference_summary);
    print_sample_summary("bellman_ford_passes", reference_pass_summary);
    print_sample_summary("bellman_ford_edge_scans", reference_scan_summary);
    print_sample_summary("edge_scans", scan_summary);
    print_sample_summary("recursion_input_edges", recursion_edge_summary);
    print_sample_summary("recursion_input_tree_nodes", recursion_tree_summary);
    print_sample_summary("peak_edges", peak_edge_summary);
    print_sample_summary("peak_tree_nodes", peak_tree_summary);
    std::cerr << '\n';

    if (recursive_times.empty()) {
      std::cerr << "fit_subset family=" << family_name(family)
                << " n=" << vertices << " m=" << edges
                << " recursive_samples=0"
                << " total_samples=" << configuration.samples
                << " included=no"
                << " reason=no_sample_used_shortcut_recursion\n";
    } else {
      const SampleSummary recursive_time_summary = summarize(recursive_times);
      const SampleSummary recursive_reference_summary =
          summarize(recursive_bellman_ford_times);
      const SampleSummary recursive_reference_pass_summary =
          summarize(recursive_bellman_ford_passes);
      const SampleSummary recursive_reference_scan_summary =
          summarize(recursive_bellman_ford_scans);
      const SampleSummary recursive_scan_summary = summarize(recursive_scans);
      const SampleSummary recursive_recursion_edge_summary =
          summarize(recursive_recursion_edges);
      const SampleSummary recursive_recursion_tree_summary =
          summarize(recursive_recursion_tree_nodes);
      const SampleSummary recursive_peak_edge_summary =
          summarize(recursive_peak_edges);
      const SampleSummary recursive_peak_tree_summary =
          summarize(recursive_peak_tree_nodes);

      std::cerr << std::fixed << std::setprecision(6)
                << "fit_subset family=" << family_name(family)
                << " n=" << vertices << " m=" << edges
                << " recursive_samples=" << recursive_times.size()
                << " total_samples=" << configuration.samples
                << " included=yes"
                << " mixed="
                << (recursive_times.size() == configuration.samples ? "no"
                                                                    : "yes");
      print_sample_summary("seconds", recursive_time_summary);
      print_sample_summary("bellman_ford_seconds",
                           recursive_reference_summary);
      print_sample_summary("bellman_ford_passes",
                           recursive_reference_pass_summary);
      print_sample_summary("bellman_ford_edge_scans",
                           recursive_reference_scan_summary);
      print_sample_summary("edge_scans", recursive_scan_summary);
      print_sample_summary("recursion_input_edges",
                           recursive_recursion_edge_summary);
      print_sample_summary("recursion_input_tree_nodes",
                           recursive_recursion_tree_summary);
      print_sample_summary("peak_edges", recursive_peak_edge_summary);
      print_sample_summary("peak_tree_nodes", recursive_peak_tree_summary);
      std::cerr << '\n';

      recursive_fitted_edges.push_back(static_cast<double>(edges));
      recursive_fitted_times.push_back(recursive_time_summary.median);
      recursive_fitted_bellman_ford_times.push_back(
          recursive_reference_summary.median);
      recursive_fitted_bellman_ford_passes.push_back(
          recursive_reference_pass_summary.median);
      recursive_fitted_bellman_ford_scans.push_back(
          recursive_reference_scan_summary.median);
      recursive_fitted_scans.push_back(recursive_scan_summary.median);
      recursive_fitted_recursion_edges.push_back(
          recursive_recursion_edge_summary.median);
      recursive_fitted_recursion_tree_nodes.push_back(
          recursive_recursion_tree_summary.median);
      recursive_fitted_peak_edges.push_back(
          recursive_peak_edge_summary.median);
      recursive_fitted_peak_tree_nodes.push_back(
          recursive_peak_tree_summary.median);
    }

    fitted_vertices.push_back(vertices);
    fitted_edges.push_back(static_cast<double>(edges));
    fitted_times.push_back(time_summary.median);
    fitted_bellman_ford_times.push_back(reference_summary.median);
    fitted_bellman_ford_passes.push_back(reference_pass_summary.median);
    fitted_bellman_ford_scans.push_back(reference_scan_summary.median);
    fitted_scans.push_back(scan_summary.median);
    fitted_recursion_edges.push_back(recursion_edge_summary.median);
    fitted_recursion_tree_nodes.push_back(recursion_tree_summary.median);
    fitted_peak_edges.push_back(peak_edge_summary.median);
    fitted_peak_tree_nodes.push_back(peak_tree_summary.median);

    if (fitted_edges.size() >= 2) {
      const std::size_t current = fitted_edges.size() - 1;
      const std::size_t previous = current - 1;
      const auto slope = [&](const std::vector<double> &measurements) {
        return local_log_slope(fitted_edges[previous], fitted_edges[current],
                               measurements[previous], measurements[current]);
      };
      std::cerr << std::fixed << std::setprecision(6)
                << "local_slope family=" << family_name(family)
                << " sample_scope=all_samples"
                << " from_n=" << fitted_vertices[previous]
                << " to_n=" << fitted_vertices[current]
                << " from_m="
                << static_cast<std::size_t>(fitted_edges[previous])
                << " to_m=" << static_cast<std::size_t>(fitted_edges[current])
                << " seconds=" << slope(fitted_times)
                << " bellman_ford_seconds="
                << slope(fitted_bellman_ford_times)
                << " bellman_ford_passes="
                << slope(fitted_bellman_ford_passes)
                << " bellman_ford_edge_scans="
                << slope(fitted_bellman_ford_scans)
                << " edge_scans=" << slope(fitted_scans)
                << " recursion_input_edges="
                << slope(fitted_recursion_edges)
                << " recursion_input_tree_nodes="
                << slope(fitted_recursion_tree_nodes)
                << " peak_edges=" << slope(fitted_peak_edges)
                << " peak_tree_nodes=" << slope(fitted_peak_tree_nodes)
                << '\n';
    }
  }

  if (recursive_fitted_edges.size() >= 2) {
    const LogFit time =
        log_fit_if_positive(recursive_fitted_edges, recursive_fitted_times);
    const LogFit bellman_ford = log_fit_if_positive(
        recursive_fitted_edges, recursive_fitted_bellman_ford_times);
    const LogFit bellman_ford_passes = log_fit_if_positive(
        recursive_fitted_edges, recursive_fitted_bellman_ford_passes);
    const LogFit bellman_ford_scans = log_fit_if_positive(
        recursive_fitted_edges, recursive_fitted_bellman_ford_scans);
    const LogFit scan =
        log_fit(recursive_fitted_edges, recursive_fitted_scans);
    const LogFit recursion_edges =
        log_fit_if_positive(recursive_fitted_edges,
                            recursive_fitted_recursion_edges);
    const LogFit recursion_tree_nodes = log_fit_if_positive(
        recursive_fitted_edges, recursive_fitted_recursion_tree_nodes);
    const LogFit peak_edges =
        log_fit_if_positive(recursive_fitted_edges,
                            recursive_fitted_peak_edges);
    const LogFit peak_tree_nodes = log_fit_if_positive(
        recursive_fitted_edges, recursive_fitted_peak_tree_nodes);
    std::cerr << std::fixed << std::setprecision(6)
              << "log_fit family=" << family_name(family)
              << " sample_scope=recursive_only"
              << " points=" << recursive_fitted_edges.size()
              << " time_slope=" << time.slope
              << " time_r2=" << time.r_squared
              << " bellman_ford_time_slope=" << bellman_ford.slope
              << " bellman_ford_time_r2=" << bellman_ford.r_squared
              << " bellman_ford_pass_slope=" << bellman_ford_passes.slope
              << " bellman_ford_pass_r2=" << bellman_ford_passes.r_squared
              << " bellman_ford_scan_slope=" << bellman_ford_scans.slope
              << " bellman_ford_scan_r2=" << bellman_ford_scans.r_squared
              << " scan_slope=" << scan.slope
              << " scan_r2=" << scan.r_squared
              << " recursion_input_edges_slope=" << recursion_edges.slope
              << " recursion_input_edges_r2=" << recursion_edges.r_squared
              << " recursion_input_tree_nodes_slope="
              << recursion_tree_nodes.slope
              << " recursion_input_tree_nodes_r2="
              << recursion_tree_nodes.r_squared
              << " peak_edges_slope=" << peak_edges.slope
              << " peak_edges_r2=" << peak_edges.r_squared
              << " peak_tree_nodes_slope=" << peak_tree_nodes.slope
              << " peak_tree_nodes_r2=" << peak_tree_nodes.r_squared << '\n';
  } else {
    std::cerr << "log_fit_unavailable family=" << family_name(family)
              << " sample_scope=recursive_only"
              << " recursive_sizes=" << recursive_fitted_edges.size()
              << " required_recursive_sizes=2\n";
  }

  // Say plainly which parts of the algorithm these numbers measured. Section
  // 4.5's charge only binds once a second shortcut round reads the counters
  // the first one wrote, and Section 4.6 only runs once a reweighting follows
  // an insertion, so a depth-1 single-round run measures neither.
  const bool multi_round = coverage.shortcut_rounds >= 2;
  const bool deep_recursion = coverage.recursion_depth >= 2;
  const bool maintenance = coverage.maintenance_rebuilds >= 1;
  std::cerr << "coverage family=" << family_name(family)
            << " max_recursion_depth=" << coverage.recursion_depth
            << " max_shortcut_rounds=" << coverage.shortcut_rounds
            << " max_maintenance_rebuilds=" << coverage.maintenance_rebuilds
            << " max_tree_nodes_pruned="
            << coverage.maintenance_tree_nodes_pruned
            << " max_tree_arc_splices="
            << coverage.maintenance_tree_arc_splices
            << " iterative_shortcutting=" << (multi_round ? "yes" : "no")
            << " nested_recursion=" << (deep_recursion ? "yes" : "no")
            << " section_4_6_maintenance=" << (maintenance ? "yes" : "no")
            << '\n';
  std::vector<std::string_view> unreached;
  if (!multi_round) {
    unreached.push_back("iterative shortcutting");
  }
  if (!deep_recursion) {
    unreached.push_back("nested recursion");
  }
  if (!maintenance) {
    unreached.push_back("Section 4.6 maintenance");
  }
  if (!unreached.empty()) {
    std::cerr << "coverage-note family=" << family_name(family)
              << " these sizes stayed in the shallow regime; the slopes above "
                 "do not exercise ";
    for (std::size_t index = 0; index < unreached.size(); ++index) {
      if (index != 0) {
        std::cerr << (index + 1 == unreached.size() ? " or " : ", ");
      }
      std::cerr << unreached[index];
    }
    std::cerr << ". Lower --branching-factor and --base to reach it.\n";
  }
}

int run(const Configuration &configuration) {
  warm_up(configuration);
  std::cerr << (asymptotic_schedule(configuration)
                    ? "mode=generalized_asymptotic"
                    : "mode=explicit_non_asymptotic")
            << " (--hop-bound, --branching-factor, and --base are explicit "
               "parameter overrides); "
               "every row is verified against Bellman-Ford\n"
            << "Global fits use m and recursive samples only; adjacent-size "
               "slopes use all samples. Both are diagnostics, not complexity "
               "proofs; nan means a zero median made the log undefined.\n";
  print_csv_header();
  for (const GraphFamily family : selected_families(configuration.families)) {
    run_family(configuration, family);
  }
  return EXIT_SUCCESS;
}

} // namespace

int main(int argc, char **argv) {
  try {
    return run(parse_arguments(argc, argv));
  } catch (const std::exception &error) {
    std::cerr << "albf_benchmark: " << error.what() << '\n';
    return EXIT_FAILURE;
  }
}
