#include "../src/solver_internal.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iterator>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using albf::Vertex;
using albf::Weight;

// The low bit of the original family ID determines which solver runs first.
enum class Family { chain = 0, reverse = 2, forward = 3, permuted = 4, spoked = 5, random = 6, shuffled_chain = 7 };
struct Case {
  Family family;
  const char *name;
};
constexpr Case cases[] = {{Family::reverse, "one-negative-reverse"},
                          {Family::forward, "one-negative-forward"},
                          {Family::chain, "chain"},
                          {Family::permuted, "permuted-chain"},
                          {Family::spoked, "spoked-chain"}};
constexpr std::array<Vertex, 4> sizes{512, 2048, 8192, 16384};

std::uint64_t splitmix64(std::uint64_t value) {
  value += UINT64_C(0x9e3779b97f4a7c15);
  value = (value ^ (value >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  value = (value ^ (value >> 27)) * UINT64_C(0x94d049bb133111eb);
  return value ^ (value >> 31);
}

std::uint64_t seed(std::uint64_t stream, std::uint64_t key) {
  constexpr std::uint64_t master_seed = 1;
  const auto value = splitmix64(master_seed ^ splitmix64(stream) ^ splitmix64(key));
  return value == 0 ? 1 : value;
}

// Specify the mapping from engine output to an integer across standard libraries.
std::uint64_t uniform_below(std::mt19937_64 &random, std::uint64_t bound) {
  const auto threshold = (UINT64_C(0) - bound) % bound;
  auto value = random();
  while (value < threshold) value = random();
  return value % bound;
}

bool order_pair(Family family) {
  return family == Family::forward || family == Family::reverse;
}

struct Fixture {
  albf::DirectedGraph graph;
  std::size_t negative_edges = 0;
  std::size_t negative_vertices = 0;
};

Fixture generate(Family family, Vertex n, std::uint64_t graph_seed) {
  std::mt19937_64 random(graph_seed);
  std::vector<Vertex> names(n);
  std::iota(names.begin(), names.end(), Vertex{0});
  if (family == Family::permuted) {
    std::mt19937_64 shuffle(splitmix64(graph_seed));
    for (Vertex i = n - 1; i > 1; --i)
      std::swap(names[i], names[1 + uniform_below(shuffle, i)]);
  }

  std::vector<Weight> potential(n);
  for (Vertex v = 0; v < n; ++v) {
    if (family == Family::random) potential[v] = static_cast<Weight>(uniform_below(random, 16 * n + 1)) - 8 * static_cast<Weight>(n);
    else if (order_pair(family)) potential[v] = v < n / 2 ? 0 : -1;
    else if (family == Family::spoked) potential[v] = -static_cast<Weight>(v);
    else potential[v] = -64 * static_cast<Weight>(v);
  }

  Fixture fixture{albf::DirectedGraph(n)};
  std::vector<bool> negative_tail(n);
  const auto add = [&](Vertex u, Vertex v, Weight reduced_cost) {
    const Weight weight = reduced_cost + potential[v] - potential[u];
    fixture.graph.add_edge(names[u], names[v], weight);
    if (weight < 0) {
      ++fixture.negative_edges;
      if (!negative_tail[u]) ++fixture.negative_vertices;
      negative_tail[u] = true;
    }
  };
  if (family == Family::spoked) {
    for (Vertex v = n - 1; v > 1; --v) add(0, v, 8 * static_cast<Weight>(n) - potential[v]);
    for (Vertex v = n - 1; v > 0; --v) add(v - 1, v, 0);
    for (Vertex v = 1; v < n; ++v) add(v, v - 1, 1);
    return fixture;
  }
  if (family == Family::random) {
    // A random directed spanning tree gives reachability from zero. Nonnegative
    // reduced costs permit signed weights without negative cycles.
    for (Vertex v = 1; v < n; ++v) {
      const Vertex parent = uniform_below(random, v);
      add(parent, v, uniform_below(random, 32));
    }
  } else if (family == Family::forward) {
    for (Vertex v = 1; v < n; ++v) add(v - 1, v, 0);
  } else {
    for (Vertex v = n - 1; v > 0; --v) add(v - 1, v, 0);
  }
  while (fixture.graph.edge_count() < 4 * n) {
    // Draw separately so argument evaluation order cannot change the graph.
    const Weight cost = 1 + uniform_below(random, 31);
    const Vertex from = uniform_below(random, n);
    const Vertex to = uniform_below(random, n);
    add(from, to, cost);
  }
  if (family == Family::random || family == Family::shuffled_chain) {
    // The shuffled-chain control differs from the negative chain only in
    // insertion order. Use a separate stream from the solver's shuffle.
    std::mt19937_64 order(seed(UINT64_C(0x494e505554), graph_seed));
    auto edges = fixture.graph.edges();
    for (auto i = edges.size(); i > 1; --i)
      std::swap(edges[i - 1], edges[uniform_below(order, i)]);
    fixture.graph = albf::DirectedGraph(n);
    for (const auto& e : edges) fixture.graph.add_edge(e.from, e.to, e.weight);
  }
  return fixture;
}

template <typename Callable>
double seconds(Callable run) {
  const auto start = std::chrono::steady_clock::now();
  run();
  return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
}

void verify(const albf::SsspResult &actual, const albf::SsspResult &reference, Vertex n) {
  if (actual.status != albf::SsspStatus::success || actual.status != reference.status ||
      actual.distance.size() != n || reference.distance.size() != n)
    throw std::runtime_error("expected one finite label for every vertex");
  for (Vertex v = 0; v < n; ++v) {
    const auto &a = actual.distance[v], &b = reference.distance[v];
    if (a.kind != albf::DistanceKind::finite || a.kind != b.kind || a.value != b.value)
      throw std::runtime_error("distance mismatch at vertex " + std::to_string(v));
  }
}

void compare_schedules(const Fixture& fixture, Case test, std::size_t size_index,
                       unsigned sample, std::uint64_t graph_seed, std::uint64_t shuffle_seed) {
  using Schedule = albf::BellmanFordSchedule;
  constexpr std::array<Schedule, 4> schedules{Schedule::insertion_order, Schedule::shuffled,
                                             Schedule::alternating, Schedule::frontier};
  constexpr std::array<const char*, 5> names{"insertion", "shuffled", "alternating", "frontier", "integer"};
  constexpr auto methods = names.size();
  const Vertex n = fixture.graph.vertex_count();
  std::array<albf::SsspResult, methods> results;
  std::array<double, methods> elapsed{};
  std::array<albf::BellmanFordStats, schedules.size()> stats{};
  for (std::size_t i = 0; i < methods; ++i) {
    const auto method = (i + static_cast<unsigned>(test.family) + size_index + sample) % methods;
    // Each solver starts from the same edge list with a cold adjacency index.
    auto graph = fixture.graph;
    if (method == schedules.size()) {
      elapsed[method] = seconds([&] { results[method] = albf::reference::almost_linear_bellman_ford(graph, 0).sssp; });
    } else {
      elapsed[method] = seconds([&] {
        results[method] = albf::bellman_ford(graph, 0, stats[method], schedules[method], shuffle_seed);
      });
    }
  }
  for (std::size_t i = 0; i < methods; ++i) {
    verify(results[i], results[0], n);
    std::cout << test.name << ',' << n << ',' << fixture.graph.edge_count() << ',' << sample
              << ',' << graph_seed << ',' << shuffle_seed << ',' << names[i] << ',' << elapsed[i] << ',';
    if (i == schedules.size()) std::cout << ',';
    else std::cout << stats[i].relaxation_passes << ',' << stats[i].edge_scans;
    std::cout << '\n';
  }
}

// Two workloads held out from the schedule comparison: row-major directed
// grid, and a directed tree with its edge list shuffled before either solve.
albf::DirectedGraph probe_dag(Vertex n, std::uint64_t graph_seed, bool grid) {
  std::mt19937_64 random(graph_seed);
  std::vector<albf::Edge> edges;
  const auto add = [&](Vertex from, Vertex to) {
    edges.push_back({from, to, static_cast<Weight>(uniform_below(random, 33)) - 16});
  };
  if (grid) {
    constexpr Vertex width = 128;
    for (Vertex u = 0; u < n; ++u) {
      if (u % width + 1 < width && u + 1 < n) add(u, u + 1);
      if (u + width < n) add(u, u + width);
    }
  } else {
    for (Vertex v = 1; v < n; ++v) add(uniform_below(random, v), v);
    for (auto i = edges.size(); i > 1; --i)
      std::swap(edges[i - 1], edges[uniform_below(random, i)]);
  }
  albf::DirectedGraph graph(n);
  for (const auto& edge : edges) graph.add_edge(edge.from, edge.to, edge.weight);
  return graph;
}

void measure_probe(const albf::DirectedGraph& fixture, const char* name,
                   unsigned sample, std::uint64_t graph_seed) {
  albf::BellmanFordStats stats;
  const auto reference = albf::bellman_ford(fixture, 0, stats, albf::BellmanFordSchedule::frontier);
  for (unsigned repeat = 0; repeat < 2; ++repeat) {
    for (unsigned run = 0; run < 2; ++run) {
      const bool probe = (sample + repeat + run) % 2;
      auto graph = fixture;
      albf::AlmostLinearResult result;
      const auto time = seconds([&] {
        result = probe ? albf::reference::almost_linear_bellman_ford(graph, 0)
                       : albf::detail::dense_from_sparse(graph, 0);
      });
      verify(result.sssp, reference, graph.vertex_count());
      std::cout << name << ',' << graph.vertex_count() << ',' << graph.edge_count()
                << ',' << sample << ',' << graph_seed << ',' << repeat << ',' << probe
                << ',' << time << ',' << result.stats.alternating_passes
                << ',' << result.stats.alternating_scan_solved << '\n';
    }
  }
}

void compare_probe() {
  constexpr Vertex n = 16384;
  std::cout << "family,n,m,sample,graph_seed,repeat,probe_enabled,seconds,passes,certified\n";
  for (unsigned sample = 0; sample < 3; ++sample) {
    const auto graph_seed = seed(UINT64_C(0x50524f4245), sample);
    for (const auto test : cases)
      measure_probe(generate(test.family, n, graph_seed).graph, test.name, sample, graph_seed);
    measure_probe(generate(Family::shuffled_chain, n, graph_seed).graph, "shuffled-input-chain", sample, graph_seed);
    measure_probe(generate(Family::random, n, graph_seed).graph, "random-signed", sample, graph_seed);
    measure_probe(probe_dag(n, graph_seed, true), "grid-dag", sample, graph_seed);
    measure_probe(probe_dag(n, graph_seed, false), "shuffled-tree", sample, graph_seed);
  }
}

void measure(Case test, std::size_t size_index, unsigned sample, bool compare_baselines) {
  const Vertex n = sizes[size_index];
  const auto family_key = order_pair(test.family) ? UINT64_C(0x4f52444552) : UINT64_C(0x434841494e);
  const auto key = splitmix64(family_key) ^ splitmix64(n) ^ splitmix64(sample);
  const auto graph_seed = seed(UINT64_C(0x4752415048), key);
  const auto algorithm_seed = seed(UINT64_C(0x414c474f), key); // Recorded even for the deterministic solver.
  const auto fixture = generate(test.family, n, graph_seed);
  if (compare_baselines) {
    compare_schedules(fixture, test, size_index, sample, graph_seed, seed(UINT64_C(0x53485546464c45), key));
    return;
  }
  albf::AlmostLinearResult result;
  albf::SsspResult reference;
  albf::BellmanFordStats bf;
  // The archived CSV measures the DFS/scaling solver, including its counters.
  const auto solve = [&] { result = albf::detail::dense_from_sparse(fixture.graph, 0); };
  const auto baseline = [&] { reference = albf::bellman_ford(fixture.graph, 0, bf); };
  double solver_time, baseline_time;
  if ((static_cast<unsigned>(test.family) ^ size_index ^ sample) & 1U) {
    solver_time = seconds(solve);
    baseline_time = seconds(baseline);
  } else {
    baseline_time = seconds(baseline);
    solver_time = seconds(solve);
  }
  verify(result.sssp, reference, n);

  // Zero-valued shortcutting fields preserve the published CSV schema.
  const auto &s = result.stats;
  std::cout << "deterministic_integer,0,0,0," << test.name << ',' << n << ','
            << fixture.graph.edge_count() << ',' << fixture.negative_edges << ','
            << fixture.negative_vertices << ',' << (s.max_recursion_depth ? "true" : "false")
            << ',' << sample << ',' << graph_seed << ',' << algorithm_seed << ','
            << solver_time << ',' << baseline_time << ',' << bf.relaxation_passes
            << ',' << bf.edge_scans << ',' << s.edge_scans << ",0,0," << s.peak_edges
            << ",0," << s.recursion_calls << ",0,0," << s.max_recursion_depth
            << ",0,0,0,0,0," << s.ordered_scan_solved << ',' << s.integer_scales
            << ',' << s.ordered_merges << '\n';
}
} // namespace

int main(int argc, char** argv) {
  try {
    std::cout << std::setprecision(12);
    if (argc == 2 && std::string(argv[1]) == "--probe") {
      compare_probe();
      return std::cout ? 0 : 1;
    }
    const bool compare_baselines = argc == 2 && std::string(argv[1]) == "--baselines";
    if (argc != 1 && !compare_baselines) throw std::runtime_error("usage: reproduce_cpp_integer.sh [--baselines|--probe]");
    const auto warmup = generate(Family::chain, 16, seed(UINT64_C(0x5741524d47524150), 0));
    const auto reference = albf::bellman_ford(warmup.graph, 0);
    verify(albf::reference::almost_linear_bellman_ford(warmup.graph, 0).sssp, reference, 16);
    if (compare_baselines)
      std::cout << "family,n,m,sample,graph_seed,shuffle_seed,method,seconds,bf_passes,bf_edge_scans\n";
    else
      std::cout << "mode,b,h,base,family,n,m,negative_edges,negative_vertices,"
                 "almost_linear_used_recursion,sample,graph_seed,algorithm_seed,"
                 "seconds,bellman_ford_seconds,bellman_ford_passes,bellman_ford_edge_scans,"
                 "edge_scans,recursion_input_edges,recursion_input_tree_nodes,peak_edges,"
                 "peak_tree_nodes,recursion_calls,shortcut_rounds,uniform_closures_skipped,"
                 "max_recursion_depth,maintenance_rebuilds,maintenance_tree_nodes_pruned,"
                 "maintenance_tree_arc_splices,shortcut_edges_added,auxiliary_shortcut_edges_added,"
                 "ordered_scan_solved,integer_scales,ordered_merges\n";
    std::vector<Case> selected(std::begin(cases), std::end(cases));
    if (compare_baselines) {
      selected.push_back({Family::shuffled_chain, "shuffled-input-chain"});
      selected.push_back({Family::random, "random-signed"});
    }
    for (const auto test : selected)
      for (std::size_t i = 0; i < sizes.size(); ++i)
        for (unsigned sample = 0; sample < 3; ++sample)
          measure(test, i, sample, compare_baselines);
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
  return std::cout ? 0 : 1;
}
