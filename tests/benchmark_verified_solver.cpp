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

#include "albf/almost_linear.hpp"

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

bool same(const albf::SparseSsspResult &a, const albf::SparseSsspResult &b) {
  if (a.status != b.status || a.distance.size() != b.distance.size()) return false;
  for (std::size_t i = 0; i < a.distance.size(); ++i)
    if (a.distance[i].vertex != b.distance[i].vertex ||
        a.distance[i].distance != b.distance[i].distance)
      return false;
  return true;
}

bool same(const albf::SsspResult &a, const albf::SsspResult &b) {
  if (a.status != b.status || a.distance.size() != b.distance.size()) return false;
  for (std::size_t v = 0; v < a.distance.size(); ++v)
    if (a.distance[v].kind != b.distance[v].kind ||
        (a.distance[v].kind == albf::DistanceKind::finite && a.distance[v].value != b.distance[v].value))
      return false;
  return true;
}

void compare(const std::string &name, const albf::DirectedGraph &graph, int reps = 7) {
  const auto cpp = albf::reference::almost_linear_bellman_ford_sparse(graph, 0).sssp;
  const auto ver = albf::almost_linear_bellman_ford_sparse(graph, 0).sssp;
  if (!same(cpp, ver)) throw std::runtime_error("different sparse answers on " + name);
  const auto cpp_dense = albf::reference::almost_linear_bellman_ford(graph, 0).sssp;
  const auto ver_dense = albf::almost_linear_bellman_ford(graph, 0).sssp;
  if (!same(cpp_dense, ver_dense)) throw std::runtime_error("different dense answers on " + name);
  const double t_cpp = median_ms(reps, [&] { (void)albf::reference::almost_linear_bellman_ford_sparse(graph, 0); });
  const double t_ver = median_ms(reps, [&] { (void)albf::almost_linear_bellman_ford_sparse(graph, 0); });
  const double d_cpp = median_ms(reps, [&] { (void)albf::reference::almost_linear_bellman_ford(graph, 0); });
  const double d_ver = median_ms(reps, [&] { (void)albf::almost_linear_bellman_ford(graph, 0); });
  std::printf("%-16s n=%-7zu m=%-7zu sparse: C++ %8.2f ms verified %8.2f ms (%.2f)  "
              "dense: C++ %8.2f ms verified %8.2f ms (%.2f)\n",
              name.c_str(), graph.vertex_count(), graph.edge_count(), t_cpp, t_ver, t_ver / t_cpp, d_cpp,
              d_ver, d_ver / d_cpp);
}

// Spokes from the source and alternating descending chains: the scan cannot
// finish, so the scaling loop and the recursive potential run.
albf::DirectedGraph spoked_chain(std::size_t n) {
  albf::DirectedGraph g(n);
  for (std::size_t v = n - 1; v > 0; --v) g.add_edge(0, v, 2 * static_cast<albf::Weight>(n));
  for (unsigned parity : {0u, 1u})
    for (std::size_t v = n - 1; v > 0; --v)
      if ((v & 1) == parity) g.add_edge(v - 1, v, -1);
  for (std::size_t v = 1; v < n; ++v) g.add_edge(v, v - 1, 2);
  return g;
}

// A random graph with a feasible price: reduced weights are non-negative, so
// distances exist, but edges are negative and arrive in random order.
albf::DirectedGraph priced_random(std::size_t n, std::size_t m, unsigned seed) {
  std::mt19937_64 rng(seed);
  std::vector<albf::Weight> price(n);
  for (auto &p : price) p = static_cast<albf::Weight>(rng() % 1000);
  albf::DirectedGraph g(n);
  for (std::size_t v = 1; v < n; ++v) {
    const std::size_t u = rng() % v;
    g.add_edge(u, v, price[v] - price[u] + static_cast<albf::Weight>(rng() % 5));
  }
  while (g.edge_count() < m) {
    const std::size_t u = rng() % n, v = rng() % n;
    g.add_edge(u, v, price[v] - price[u] + static_cast<albf::Weight>(rng() % 50));
  }
  return g;
}

albf::DirectedGraph negative_dag(std::size_t n, std::size_t m, unsigned seed) {
  std::mt19937_64 rng(seed);
  albf::DirectedGraph g(n);
  for (std::size_t v = 1; v < n; ++v) g.add_edge(v - 1, v, -static_cast<albf::Weight>(rng() % 100));
  while (g.edge_count() < m) {
    std::size_t u = rng() % n, v = rng() % n;
    if (u == v) continue;
    if (u > v) std::swap(u, v);
    g.add_edge(u, v, static_cast<albf::Weight>(rng() % 200) - 100);
  }
  return g;
}

albf::DirectedGraph with_cycle(std::size_t n, unsigned seed) {
  auto g = priced_random(n, 4 * n, seed);
  g.add_edge(n / 2, n / 3, -1'000'000);
  g.add_edge(n / 3, n / 2, -1'000'000);
  return g;
}

} // namespace

int main() {
  compare("spoked chain", spoked_chain(4'096));
  compare("spoked chain", spoked_chain(16'384), 5);
  compare("priced random", priced_random(20'000, 100'000, 1));
  compare("priced random", priced_random(100'000, 500'000, 2), 5);
  compare("negative DAG", negative_dag(50'000, 200'000, 3));
  compare("negative cycle", with_cycle(20'000, 4));
  return 0;
}
