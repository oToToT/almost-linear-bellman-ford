#include "verified_index_abi.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <random>
#include <stdexcept>
#include <vector>

using Clock = std::chrono::steady_clock;

double milliseconds_since(Clock::time_point start) {
  return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

void compare(bool wide) {
  constexpr std::size_t rows = 16'384, m = 131'072;
  const auto n = wide ? std::numeric_limits<std::size_t>::max() : rows;
  albf::DirectedGraph fixture(n);
  std::mt19937_64 random(13);
  std::vector<albf::Vertex> tails;
  for (std::size_t i = 0; i < rows; ++i) tails.push_back(wide ? random() % n : i);
  for (std::size_t i = 0; i < m; ++i) fixture.add_edge(tails[random() % rows], 0, 1);

  std::array<std::vector<double>, 2> builds, queries;
  for (int repeat = 0; repeat < 13; ++repeat) {
    auto graph = fixture;
    IndexKey *index = nullptr;
    std::vector<albf::EdgeIdRange> cpp(rows);
    std::vector<albf_row_range> llvm(rows);
    for (int trial = 0; trial < 2; ++trial) {
      const auto which = (repeat + trial) % 2;
      const auto start = Clock::now();
      if (which == 0) graph.prepare_adjacency();
      else index = albf_sparse_index(graph.edges().data(), m);
      const auto construction = milliseconds_since(start);
      const auto lookup_start = Clock::now();
      if (which == 0) {
        for (std::size_t i = 0; i < rows; ++i) cpp[i] = graph.outgoing_edges(tails[i]);
      } else {
        for (std::size_t i = 0; i < rows; ++i) albf_sparse_row(index, m, tails[i], &llvm[i]);
      }
      const auto lookup = milliseconds_since(lookup_start);
      if (repeat >= 2) {
        builds[which].push_back(construction);
        queries[which].push_back(lookup);
      }
    }
    for (std::size_t i = 0; i < rows; ++i) {
      auto range = llvm[i];
      if (range.first < 0 || range.last < range.first ||
          static_cast<std::size_t>(range.last) > m ||
          static_cast<std::size_t>(range.last - range.first) != cpp[i].size())
        throw std::runtime_error("row length differs");
      for (auto id : cpp[i])
        if (index[range.first++] != (IndexKey{tails[i]} << 64) + id)
          throw std::runtime_error("row entry differs");
    }
    std::free(index);
  }
  for (auto &s : builds) std::sort(s.begin(), s.end());
  for (auto &s : queries) std::sort(s.begin(), s.end());
  std::printf("%s, build C++ %.3f ms LLVM %.3f ms, queries C++ %.3f ms LLVM %.3f ms\n",
              wide ? "64-bit IDs" : "small IDs", builds[0][5], builds[1][5],
              queries[0][5], queries[1][5]);
}

int main() {
  compare(false);
  compare(true);
}
