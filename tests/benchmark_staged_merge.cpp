// Compare flat and staged reconstruction from the same signed graph in CSR.
// Cover discovery, leaf solution, allocation, and generated LLVM merges are timed.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <vector>

extern "C" {
#include "mikan_rows.h"
}

namespace {
using I = std::int64_t;
struct Result {
  I zero;
  std::unique_ptr<I, decltype(&std::free)> levels;
};

void measure(I blocks, I density, bool cyclic) {
  constexpr I n = 32768, cut = n / 2;
  const I width = (n - cut) / blocks;
  std::vector<I> vertices(n), index(n), starts{0}, heads, ids, costs;
  std::iota(vertices.begin(), vertices.end(), 0);
  std::vector<I> levels(n), expected(n);
  auto add = [&](I head, I weight) {
    heads.push_back(head);
    ids.push_back(static_cast<I>(costs.size()));
    costs.push_back(weight);
  };
  for (I u = 0; u < n; ++u) {
    const I size = u < cut ? cut : width;
    const I offset = u < cut ? u : (u - cut) % width;
    if (u + 1 < n) {
      // The wide split costs 64 to cross, each narrow split costs one.
      const I w = u + 1 == cut ? 64 : offset + 1 == size ? 1 : -1;
      add(u + 1, w);
      expected[u + 1] = std::min<I>(0, expected[u] + w);
    }
    if (cyclic && u > 0) add(u - 1, 3);
    for (I jump = 2; jump <= density && u + jump < cut; ++jump) add(u + jump, 1);
    starts.push_back(static_cast<I>(heads.size()));
  }

  // The forward path witnesses each expected label since its last reset to
  // zero. Check feasibility on every shortcut and backward edge as well.
  for (I u = 0; u < n; ++u)
    for (I i = starts[u]; i < starts[u + 1]; ++i)
      if (expected[heads[i]] > expected[u] + costs[ids[i]])
        throw std::runtime_error("fixture path is not shortest");

  // A cheap forward edge forbids a cut at every position it spans.
  auto cuts = [&](I lo, I hi, I padding) {
    std::vector<I> boundaries{lo};
    I furthest = lo;
    for (I u = lo; u < hi; ++u) {
      for (I i = starts[u]; i < starts[u + 1]; ++i)
        if (heads[i] < hi && costs[ids[i]] < padding)
          furthest = std::max(furthest, heads[i]);
      if (furthest <= u) boundaries.push_back(u + 1);
    }
    return boundaries;
  };
  auto solve_leaf = [&](I lo, I hi) {
    const I zero = 2 * (hi - lo);
    std::fill(levels.begin() + lo, levels.begin() + hi, zero);
    // A zero-cost virtual source reaches every leaf vertex. Terminate on a
    // stable Bellman-Ford pass, also for the fixtures with backward arcs.
    bool changed = false;
    for (I pass = 0; pass < hi - lo; ++pass) {
      changed = false;
      for (I u = lo; u < hi; ++u) {
        for (I i = starts[u]; i < starts[u + 1]; ++i) {
          const I v = heads[i], candidate = levels[u] + costs[ids[i]];
          if (v >= lo && v < hi && candidate < levels[v]) {
            levels[v] = candidate;
            changed = true;
          }
        }
      }
      if (!changed) break;
    }
    if (changed) throw std::runtime_error("negative cycle inside fixture leaf");
    return mikan_solved_child{{hi - lo, zero}, {vertices.data() + lo, levels.data() + lo}};
  };
  auto merge = [&](I lo, I hi, std::vector<mikan_solved_child>& children, I padding) {
    mikan_region_merge_result out{};
    // Both stages inherit the root distance scale.
    constexpr I d = 4 * n;
    const I cap = (2 * d + padding - 1) / padding - 1;
    mikan_merge_region(vertices.data() + lo, hi - lo, index.data(), starts.data(), heads.data(),
                      ids.data(), costs.data(), children.data(), static_cast<I>(children.size()),
                      cap, &out);
    Result result{out.merge.output.zero_level, {out.merge.output.answer.levels, &std::free}};
    if (!out.merge.output.answer.success) throw std::runtime_error("merge exhausted its cap");
    return result;
  };
  auto reconstruct = [&](bool staged) {
    const I root_width = staged ? 64 : 1;
    const auto root_cuts = cuts(0, n, root_width);
    std::vector<mikan_solved_child> root;
    std::vector<Result> buffers;
    for (std::size_t j = 1; j < root_cuts.size(); ++j) {
      const I lo = root_cuts[j - 1], hi = root_cuts[j];
      if (staged) {
        const auto fine = cuts(lo, hi, 1);
        if (fine.size() > 2) {
          std::vector<mikan_solved_child> inner;
          for (std::size_t k = 1; k < fine.size(); ++k)
            inner.push_back(solve_leaf(fine[k - 1], fine[k]));
          buffers.push_back(merge(lo, hi, inner, 1));
          const auto& solved = buffers.back();
          root.push_back({{hi - lo, solved.zero}, {vertices.data() + lo, solved.levels.get()}});
          continue;
        }
      }
      root.push_back(solve_leaf(lo, hi));
    }
    return merge(0, n, root, root_width);
  };
  using Clock = std::chrono::steady_clock;
  std::array<std::vector<double>, 2> samples;
  for (int rep = 0; rep < 11; ++rep) {
    for (int order = 0; order < 2; ++order) {
      const int staged = (rep + order) % 2;
      const auto start = Clock::now();
      auto out = reconstruct(staged);
      const auto elapsed = std::chrono::duration<double, std::milli>(Clock::now() - start).count();
      for (I u = 0; u < n; ++u)
        if (out.levels.get()[u] - out.zero != expected[u])
          throw std::runtime_error("incorrect reconstructed potential");
      if (rep >= 2) samples[staged].push_back(elapsed);
    }
  }
  for (auto& times : samples) std::sort(times.begin(), times.end());
  std::printf("%s n=%lld m=%zu residual_children=%lld flat_ms=%.3f staged_ms=%.3f\n",
              cyclic ? "cyclic" : "dag", static_cast<long long>(n), heads.size(), static_cast<long long>(blocks),
              samples[0][4], samples[1][4]);
}
}

int main() {
  for (bool cyclic : {false, true})
    for (I degree : {1, 16})
      for (I blocks : {2, 8, 64}) measure(blocks, degree, cyclic);
}
