// Compares the public (machine-checked) solver with the C++ reference on the
// sparse and the dense contract: same answers, and the median time of repeated runs.
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <functional>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

#include "mikan/checked.hpp"
#include "../src/solver_internal.hpp"

namespace {

template <class F> double median_ms(int reps, F f) {
  std::vector<double> samples;
  for (int rep = 0; rep < reps; ++rep) {
    const auto start = std::chrono::steady_clock::now();
    f();
    samples.push_back(
        std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count());
  }
  std::sort(samples.begin(), samples.end());
  return samples[samples.size() / 2];
}

bool same(const mikan::SparseSsspResult &a, const mikan::SparseSsspResult &b) {
  if (a.status != b.status || a.distance.size() != b.distance.size()) return false;
  for (std::size_t i = 0; i < a.distance.size(); ++i)
    if (a.distance[i].vertex != b.distance[i].vertex ||
        a.distance[i].distance != b.distance[i].distance)
      return false;
  return true;
}

bool same(const mikan::SsspResult &a, const mikan::SsspResult &b) {
  if (a.status != b.status || a.distance.size() != b.distance.size()) return false;
  for (std::size_t v = 0; v < a.distance.size(); ++v)
    if (a.distance[v].kind != b.distance[v].kind ||
        (a.distance[v].kind == mikan::DistanceKind::finite && a.distance[v].value != b.distance[v].value))
      return false;
  return true;
}

void compare(const std::string &name, const mikan::DirectedGraph &graph, int reps = 7) {
  const auto cpp = mikan::reference::shortest_paths_sparse(graph, 0).sssp;
  const auto ver = mikan::shortest_paths_sparse(graph, 0).sssp;
  if (!same(cpp, ver)) throw std::runtime_error("different sparse answers on " + name);
  const auto cpp_dense = mikan::reference::shortest_paths(graph, 0).sssp;
  const auto ver_dense = mikan::shortest_paths(graph, 0).sssp;
  if (!same(cpp_dense, ver_dense)) throw std::runtime_error("different dense answers on " + name);
  const double t_cpp = median_ms(reps, [&] { (void)mikan::reference::shortest_paths_sparse(graph, 0); });
  const double t_ver = median_ms(reps, [&] { (void)mikan::shortest_paths_sparse(graph, 0); });
  const double d_cpp = median_ms(reps, [&] { (void)mikan::reference::shortest_paths(graph, 0); });
  const double d_ver = median_ms(reps, [&] { (void)mikan::shortest_paths(graph, 0); });
  std::printf("%-16s n=%-7zu m=%-7zu sparse: C++ %8.2f ms verified %8.2f ms (%.2f)  "
              "dense: C++ %8.2f ms verified %8.2f ms (%.2f)\n",
              name.c_str(), graph.vertex_count(), graph.edge_count(), t_cpp, t_ver, t_ver / t_cpp, d_cpp,
              d_ver, d_ver / d_cpp);
}

// Spokes from the source and alternating descending chains: the scan cannot
// finish, so the scaling loop and the recursive potential run.
mikan::DirectedGraph spoked_chain(std::size_t n) {
  mikan::DirectedGraph g(n);
  for (std::size_t v = n - 1; v > 0; --v) g.add_edge(0, v, 2 * static_cast<mikan::Weight>(n));
  for (unsigned parity : {0u, 1u})
    for (std::size_t v = n - 1; v > 0; --v)
      if ((v & 1) == parity) g.add_edge(v - 1, v, -1);
  for (std::size_t v = 1; v < n; ++v) g.add_edge(v, v - 1, 2);
  return g;
}

// A random graph with a feasible price: reduced weights are non-negative, so
// distances exist, but edges are negative and arrive in random order.
mikan::DirectedGraph priced_random(std::size_t n, std::size_t m, unsigned seed) {
  std::mt19937_64 rng(seed);
  std::vector<mikan::Weight> price(n);
  for (auto &p : price) p = static_cast<mikan::Weight>(rng() % 1000);
  mikan::DirectedGraph g(n);
  for (std::size_t v = 1; v < n; ++v) {
    const std::size_t u = rng() % v;
    g.add_edge(u, v, price[v] - price[u] + static_cast<mikan::Weight>(rng() % 5));
  }
  while (g.edge_count() < m) {
    const std::size_t u = rng() % n, v = rng() % n;
    g.add_edge(u, v, price[v] - price[u] + static_cast<mikan::Weight>(rng() % 50));
  }
  return g;
}

mikan::DirectedGraph negative_dag(std::size_t n, std::size_t m, unsigned seed) {
  std::mt19937_64 rng(seed);
  mikan::DirectedGraph g(n);
  for (std::size_t v = 1; v < n; ++v) g.add_edge(v - 1, v, -static_cast<mikan::Weight>(rng() % 100));
  while (g.edge_count() < m) {
    std::size_t u = rng() % n, v = rng() % n;
    if (u == v) continue;
    if (u > v) std::swap(u, v);
    g.add_edge(u, v, static_cast<mikan::Weight>(rng() % 200) - 100);
  }
  return g;
}

// The same DAG in topological tail order. Reordering is outside solve time.
mikan::DirectedGraph by_tail(const mikan::DirectedGraph &graph) {
  mikan::DirectedGraph ordered(graph.vertex_count());
  for (std::size_t u = 0; u < graph.vertex_count(); ++u) {
    for (const auto id : graph.outgoing_edges(u)) {
      const auto &edge = graph.edge(id);
      ordered.add_edge(edge.from, edge.to, edge.weight);
    }
  }
  return ordered;
}

mikan::DirectedGraph with_cycle(std::size_t n, unsigned seed) {
  auto g = priced_random(n, 4 * n, seed);
  g.add_edge(n / 2, n / 3, -1'000'000);
  g.add_edge(n / 3, n / 2, -1'000'000);
  return g;
}

// The odd self-loop changes the lattice but cannot change a shortest path.
mikan::DirectedGraph residue_chain(bool odd) {
  constexpr mikan::Weight n = 16384, gap = 4 * n;
  mikan::DirectedGraph g(n);
  for (mikan::Weight v = n - 1; v > 0; --v) g.add_edge(0, v, gap - v);
  for (int parity : {0, 1})
    for (mikan::Weight v = n - 1; v > 0; --v)
      if ((v & 1) == parity) g.add_edge(v - 1, v, -1);
  for (mikan::Weight v = 1; v < n; ++v) g.add_edge(v, v - 1, 1);
  g.add_edge(n - 1, n - 1, gap + odd);
  return g;
}

mikan::DirectedGraph sample_graph(const std::string &family) {
  if (family == "lattice" || family == "lattice-odd") return residue_chain(family == "lattice-odd");
  if (family == "spoked") return spoked_chain(16'384);
  if (family == "large") return spoked_chain(262'144);
  if (family == "priced") return priced_random(20'000, 100'000, 1);
  if (family == "cycle") return with_cycle(20'000, 4);
  if (family == "dag") return negative_dag(50'000, 200'000, 3);
  if (family == "ordered") return by_tail(negative_dag(50'000, 200'000, 3));
  throw std::invalid_argument("unknown sample family " + family);
}

void sample_sparse(const std::string &family, const std::string &mode) {
  const auto graph = sample_graph(family);
  const bool time_cpp = mode != "--sample";
  const auto cpp = mikan::reference::shortest_paths_sparse;
  const auto verified = mikan::shortest_paths_sparse;
  const auto reference = (time_cpp ? verified : cpp)(graph, 0).sssp;
  auto timed_solver = time_cpp ? cpp : verified;
  if (mode == "--sample-checked") timed_solver = mikan::checked_adaptive_sssp_sparse;
  if (mode == "--sample-staged") timed_solver = mikan::detail::staged_sparse;
  if (mode == "--sample-local") timed_solver = mikan::detail::local_sparse;
  if (mode == "--sample-band") timed_solver = mikan::detail::band_sparse;
  auto solve = [&] { return timed_solver(graph, 0).sssp; };
  if (!same(reference, solve())) throw std::runtime_error("warmup differs on " + family);
  const auto start = std::chrono::steady_clock::now();
  const auto result = timed_solver(graph, 0);
  const auto elapsed = std::chrono::steady_clock::now() - start;
  if (!same(reference, result.sssp)) throw std::runtime_error("timed answer differs on " + family);
  std::printf("%s %.6f", family.c_str(), std::chrono::duration<double, std::milli>(elapsed).count());
  if (time_cpp && mode != "--sample-checked" && (family == "lattice" || family == "lattice-odd"))
    std::printf(" h=%u scales=%llu", result.stats.saved_scale_bits,
                static_cast<unsigned long long>(result.stats.integer_scales));
  if (mode == "--sample-band") {
    const auto &s = result.stats;
    std::printf(" light=%llu heavy=%llu inner=%llu outer=%llu rounds=%llu/%llu",
                static_cast<unsigned long long>(s.band_light), static_cast<unsigned long long>(s.band_heavy),
                static_cast<unsigned long long>(s.band_inner_merges),
                static_cast<unsigned long long>(s.band_outer_merges),
                static_cast<unsigned long long>(s.band_inner_rounds),
                static_cast<unsigned long long>(s.band_outer_rounds));
  }
  std::putchar('\n');
}

} // namespace

int main(int argc, char **argv) {
  const std::vector<std::string> modes{"--sample", "--sample-cpp", "--sample-band", "--sample-staged",
                                       "--sample-local", "--sample-checked"};
  if (argc == 3 && std::find(modes.begin(), modes.end(), argv[1]) != modes.end()) {
    sample_sparse(argv[2], argv[1]);
    return 0;
  }
  if (argc != 1) {
    std::fprintf(stderr, "usage: benchmark_verified_solver [--sample|--sample-cpp|--sample-band|--sample-staged|--sample-local|--sample-checked spoked|large|priced|cycle|dag|ordered|lattice|lattice-odd]\n");
    return 2;
  }
  compare("spoked chain", spoked_chain(4'096));
  compare("spoked chain", spoked_chain(16'384), 5);
  compare("priced random", priced_random(20'000, 100'000, 1));
  compare("priced random", priced_random(100'000, 500'000, 2), 5);
  const auto dag = negative_dag(50'000, 200'000, 3);
  compare("negative DAG", dag);
  compare("DAG by tail", by_tail(dag));
  compare("negative cycle", with_cycle(20'000, 4));
  return 0;
}
