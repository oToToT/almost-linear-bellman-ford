// The bounded integer queue proposed for staged ball searches. Compare the
// same truncated Dijkstra searches, including clearing unfinished searches.
#include "ball_radix_queue.hpp"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <limits>
#include <queue>
#include <random>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using Key = std::uint32_t;
using Entry = std::pair<Key, std::size_t>;
using RadixQueue = mikan::detail::BallRadixQueue;

class BinaryQueue {
  std::vector<Entry> keys;
  static bool later(const Entry& x, const Entry& y) { return x.first > y.first; }
public:
  bool empty() const { return keys.empty(); }
  void push(Entry e) {
    keys.push_back(e);
    std::push_heap(keys.begin(), keys.end(), later);
  }
  Entry pop() {
    std::pop_heap(keys.begin(), keys.end(), later);
    const auto e = keys.back();
    keys.pop_back();
    return e;
  }
  void clear() { keys.clear(); }
};

using Graph = std::vector<std::vector<Entry>>;
template<class Queue>
std::vector<Key> search(const Graph& g, std::size_t src, Key radius, Queue& q) {
  std::vector<Key> distance(g.size(), std::numeric_limits<Key>::max());
  distance[src] = 0;
  q.push({0, src});
  while (!q.empty()) {
    const auto [key, u] = q.pop();
    if (key != distance[u]) continue;
    // Stop just before this distance layer. Other entries may remain queued.
    if (key >= radius) break;
    for (auto [w, v] : g[u]) {
      const auto next = key + w;
      if (next <= radius && next < distance[v]) {
        distance[v] = next;
        q.push({next, v});
      }
    }
  }
  q.clear();
  // The search computes the open ball. Boundary keys were tentative.
  for (auto& d : distance)
    if (d == radius) d = std::numeric_limits<Key>::max();
  return distance;
}

void measure(Key span) {
  constexpr std::size_t n = 65536;
  Graph g(n);
  std::mt19937 rng(7126);
  for (std::size_t u = 0; u < n; ++u) {
    g[u].push_back({1, (u+1)%n});
    for (int j = 0; j < 5; ++j) g[u].push_back({static_cast<Key>(rng()%span), rng()%n});
  }
  const Key radius = 4 * span;
  RadixQueue radix(radius);
  BinaryQueue binary;
  std::vector<double> times[2];
  for (int i = 0; i < 11; ++i) {
    std::vector<Key> answers[2];
    for (int order = 0; order < 2; ++order) {
      const int r = (i+order)%2;
      const auto begin = std::chrono::steady_clock::now();
      answers[r] = r ? search(g, i, radius, radix) : search(g, i, radius, binary);
      const auto end = std::chrono::steady_clock::now();
      if (i >= 2) times[r].push_back(std::chrono::duration<double,std::milli>(end-begin).count());
    }
    if (answers[0] != answers[1]) throw std::runtime_error("ball labels differ");
  }
  for (auto& sample : times) std::sort(sample.begin(), sample.end());
  std::printf("n=%zu m=%zu span=%u binary_ms=%.3f radix_ms=%.3f\n",
              n, 6*n, span, times[0][4], times[1][4]);
}
}

int main() {
  for (Key span : {4, 256, 32768}) measure(span);
  return 0;
}
