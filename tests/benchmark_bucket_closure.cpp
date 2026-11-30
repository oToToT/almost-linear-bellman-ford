#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <new>
#include <random>
#include <stdexcept>
#include <vector>

extern "C" {
#include "albf_bucket_closure.h"
#include "albf_rows.h"
#include "albf_region_scan.h"
}

namespace {

// Same stack discipline and stale-entry check as the C++ merge, on the
// same packed input rows as the generated pass. Keys are relative to low.
template <class VisitRow>
void cpp_bucket_pass(size_t copies, VisitRow visit, int64_t count, int64_t *keys) {
  std::vector<std::vector<int64_t>> buckets(count);
  for (size_t v = 0; v < copies; ++v) buckets[keys[v]].push_back(v);
  for (int64_t level = 0; level < count; ++level) {
    auto& bucket = buckets[level];
    while (!bucket.empty()) {
      const auto u = bucket.back();
      bucket.pop_back();
      if (keys[u] != level) continue;
      visit(u, [&](const albf_bucket_arc& arc) {
        const auto [v, w] = arc;
        const auto candidate = level + w;
        if (candidate < keys[v]) {
          keys[v] = candidate;
          buckets[candidate].push_back(v);
        }
      });
    }
  }
}

void cpp_pass(const std::vector<int64_t>& starts, const std::vector<albf_bucket_arc>& edges,
              int64_t count, int64_t *keys) {
  cpp_bucket_pass(starts.size() - 1, [&](int64_t u, auto emit) {
    for (auto e = starts[u]; e < starts[u + 1]; ++e) emit(edges[e]);
  }, count, keys);
}

void measure(bool repeated) {
  // One child contains all n parents, with zero child potentials.
  constexpr int64_t n = 65536, shift = 2 * n + 2, count = 4 * n + 3;
  std::vector<int64_t> starts{0}, initial(n, count - 1);
  std::vector<albf_bucket_arc> edges;
  std::vector<int64_t> original(n), offsets(n, shift);
  for (int64_t v = 0; v < n; ++v) original[v] = v;
  initial[0] = shift;
  for (int64_t v = 0; v < n; ++v) {
    if (v + 1 < n) {
      if (repeated && v + 3 < n) edges.push_back({v + 3, 7});
      if (repeated && v + 2 < n) edges.push_back({v + 2, 3});
      edges.push_back({v + 1, 0});
    }
    starts.push_back(edges.size());
  }
  using Clock = std::chrono::steady_clock;
  std::array<std::vector<double>, 2> samples;
  for (int rep = 0; rep < 24; ++rep) {
    for (int order = 0; order < 2; ++order) {
      const int impl = (rep + order) % 2;
      auto *keys = static_cast<int64_t*>(std::malloc(n * sizeof(int64_t)));
      if (!keys) throw std::bad_alloc{};
      std::copy(initial.begin(), initial.end(), keys);
      const auto start = Clock::now();
      if (impl == 0) {
        std::vector<int64_t> copy_keys(n);
        for (int64_t i = 0; i < n; ++i) copy_keys[i] = keys[original[i]] - offsets[i];
        cpp_pass(starts, edges, count, copy_keys.data());
        for (int64_t i = 0; i < n; ++i) {
          auto& parent = keys[original[i]];
          parent = std::min(parent, copy_keys[i] + offsets[i]);
        }
      } else {
        keys = albf_merge_closure(starts.data(), edges.data(), original.data(), offsets.data(),
                                  n, edges.size(), count, keys);
      }
      const double ms = std::chrono::duration<double, std::milli>(Clock::now() - start).count();
      if (rep >= 3) samples[impl].push_back(ms);
      if (!std::all_of(keys, keys + n, [=](int64_t x) { return x == shift; }))
        throw std::runtime_error("incorrect closure on zero-weight chain");
      std::free(keys);
    }
  }
  for (auto& times : samples) std::sort(times.begin(), times.end());
  std::printf("n=%lld arcs=%zu buckets=%lld C++ %.3f ms generated LLVM %.3f ms\n",
              static_cast<long long>(n), edges.size(), static_cast<long long>(count), samples[0][10], samples[1][10]);
}

struct SignedArc { int64_t from, to, weight; };

// C++ merge loop on an already packed copy graph, with relative bucket keys.
template <class VisitRow>
std::vector<int64_t> cpp_merge(VisitRow visit,
                               const std::vector<int64_t>& original,
                               const std::vector<int64_t>& offsets,
                               const std::vector<SignedArc>& physical,
                               int64_t n, int64_t buckets, int64_t cap) {
  std::vector<int64_t> labels(n, buckets - 1), keys(original.size());
  const int64_t floor_level = buckets - 1 - 2 * n;
  for (int64_t round = 0; round <= std::min(cap, n - 1); ++round) {
    for (size_t i = 0; i < keys.size(); ++i) keys[i] = labels[original[i]] - offsets[i];
    cpp_bucket_pass(original.size(), visit, buckets, keys.data());
    for (size_t i = 0; i < keys.size(); ++i) {
      auto& parent = labels[original[i]];
      parent = std::min(parent, keys[i] + offsets[i]);
      if (parent < floor_level) throw std::runtime_error("merge crossed its floor");
    }
    auto next = labels;
    for (const auto& e : physical) {
      next[e.to] = std::min(next[e.to], labels[e.from] + e.weight);
      if (next[e.to] < floor_level) throw std::runtime_error("sweep crossed its floor");
    }
    if (next == labels) return labels;
    labels.swap(next);
  }
  throw std::runtime_error("merge exhausted its round limit");
}

std::vector<int64_t> cpp_child_merge(const std::vector<albf_solved_child>& children,
                                     const std::vector<int64_t>& index,
                                     const std::vector<SignedArc>& physical, int64_t n, int64_t cap) {
  std::vector<int64_t> parents, offsets;
  std::vector<std::vector<std::pair<int64_t,int64_t>>> rows(n);
  int64_t shift = 0;
  for (size_t j = 0; j < children.size(); ++j) {
    const auto& child = children[j];
    shift += 2 * child.shape.size + 2;
    for (int64_t a = 0; a < child.shape.size; ++a) {
      const auto u = index[child.buffers.vertices[a]];
      rows[u].emplace_back(j, parents.size());
      parents.push_back(u);
      offsets.push_back(shift - (child.shape.zero_level - child.buffers.levels[a]));
    }
  }
  std::vector<std::vector<albf_bucket_arc>> down(parents.size());
  for (const auto& edge : physical) {
    const auto& heads = rows[edge.to];
    size_t cut = 0;
    for (auto [colour, c] : rows[edge.from]) {
      while (cut < heads.size() && heads[cut].first <= colour) ++cut;
      if (cut > 0) {
        const auto t = heads[cut - 1].second;
        down[c].push_back({t, edge.weight + offsets[c] - offsets[t]});
      }
    }
  }
  return cpp_merge([&](int64_t c, auto emit) {
    for (const auto& arc : down[c]) emit(arc);
  }, parents, offsets, physical, n, 1 + 2 * n + shift, cap);
}

enum class MergeInput { packed, children, region, scattered_region };

void measure_preliminary(bool reverse) {
  constexpr int64_t n = 65536;
  std::vector<int64_t> vertices(n), workspace(n), marks(n), heads, costs, ids, starts{0};
  for (int64_t u = 0; u < n; ++u) {
    vertices[u] = u;
    const auto v = reverse ? u - 1 : u + 1;
    if (v >= 0 && v < n) {
      heads.push_back(v);
      ids.push_back(costs.size());
      costs.push_back(-1);
    }
    starts.push_back(heads.size());
  }
  using Clock = std::chrono::steady_clock;
  std::array<std::vector<double>, 2> samples;
  for (int rep = 0; rep < 24; ++rep) {
    for (int order = 0; order < 2; ++order) {
      const int impl = (rep + order) % 2;
      std::vector<int64_t> reference;
      albf_region_scan_result result{};
      int64_t status = 2;
      const auto start = Clock::now();
      if (impl) {
        albf_region_scan(vertices.data(), n, workspace.data(), starts.data(), heads.data(), ids.data(),
                         costs.data(), 4 * n, &result);
        status = result.output.answer.status;
      } else {
        const auto epoch = rep + 1;
        for (int64_t u = 0; u < n; ++u) {
          marks[vertices[u]] = epoch;
          workspace[vertices[u]] = u;
        }
        reference.resize(n);
        for (int pass = 0; pass < 2; ++pass) {
          bool changed = false;
          for (int64_t u = 0; u < n; ++u) {
            const auto v = vertices[u];
            for (auto e = starts[v]; e < starts[v + 1]; ++e) {
              if (marks[heads[e]] != epoch) continue;
              auto& target = reference[workspace[heads[e]]];
              const auto next = reference[u] + costs[ids[e]];
              if (next < target) {
                if (next < -2 * n) throw std::runtime_error("unexpected negative cycle");
                target = next;
                changed = true;
              }
            }
          }
          if (!changed) { status = 1; break; }
        }
      }
      const double ms = std::chrono::duration<double, std::milli>(Clock::now() - start).count();
      if (rep >= 3) samples[impl].push_back(ms);
      if (status != (reverse ? 2 : 1)) throw std::runtime_error("wrong preliminary decision");
      if (!reverse) {
        for (int64_t u = 0; u < n; ++u) {
          const auto label = impl ? result.output.answer.levels[u] - result.output.zero_level : reference[u];
          if (label != -u) throw std::runtime_error("wrong preliminary label");
        }
      }
      std::free(result.output.answer.levels);
    }
  }
  for (auto& times : samples) std::sort(times.begin(), times.end());
  std::printf("preliminary %s path n=%lld C++ %.3f ms generated LLVM %.3f ms\n",
              reverse ? "reverse" : "forward", static_cast<long long>(n), samples[0][10], samples[1][10]);
}

void measure_merge(int64_t blocks, MergeInput input = MergeInput::packed) {
  constexpr int64_t n = 65536;
  const int64_t width = n / blocks;
  const int64_t buckets = 1 + 2 * n + blocks * (2 * width + 2);
  std::vector<int64_t> starts{0}, original(n), offsets(n);
  std::vector<albf_bucket_arc> links;
  std::vector<SignedArc> physical;
  std::vector<albf_physical_arc> codes;
  const bool scattered = input == MergeInput::scattered_region;
  const bool from_region = scattered || input == MergeInput::region;
  const int64_t universe = scattered ? 2 * n : n;
  std::vector<int64_t> vertices(n), index(universe, n), workspace(universe);
  std::vector<int64_t> row_starts{0}, heads, ids, costs;
  for (int64_t u = 0; u < n; ++u) vertices[u] = scattered ? 2 * u : u;
  if (scattered) {
    std::mt19937 rng(6481);
    std::shuffle(vertices.begin(), vertices.end(), rng);
  }
  std::vector<std::vector<int64_t>> child_vertices(blocks), child_levels(blocks);
  std::vector<albf_solved_child> children;
  for (int64_t u = 0; u < n; ++u) {
    index[vertices[u]] = u;
    child_vertices[u / width].push_back(vertices[u]);
    child_levels[u / width].push_back(2 * width - u % width);
    original[u] = u;
    offsets[u] = (u / width + 1) * (2 * width + 2) - u % width;
    if (u + 1 < n) {
      physical.push_back({u, u + 1, -1});
      codes.push_back({u, {u + 1, 1}});
      if ((u + 1) % width != 0) links.push_back({u + 1, 0});
    }
    starts.push_back(links.size());
  }
  if (from_region) {
    for (int64_t v = 0; v < universe; ++v) {
      const auto u = index[v];
      if (u < n && scattered) {
        heads.push_back(v + 1);
        ids.push_back(costs.size());
        costs.push_back(-2);
      }
      if (u + 1 < n) {
        heads.push_back(vertices[u + 1]);
        ids.push_back(costs.size());
        costs.push_back(-1);
      }
      row_starts.push_back(heads.size());
    }
  }
  for (int64_t j = 0; j < blocks; ++j)
    children.push_back({{width, 2 * width}, {child_vertices[j].data(), child_levels[j].data()}});
  using Clock = std::chrono::steady_clock;
  std::array<std::vector<double>, 2> samples;
  for (int rep = 0; rep < 24; ++rep) {
    for (int order = 0; order < 2; ++order) {
      const int impl = (rep + order) % 2;
      albf_merge_result result{};
      std::vector<int64_t> reference;
      albf_owned_region_edge *owned = nullptr;
      if (impl && input == MergeInput::children) {
        owned = static_cast<albf_owned_region_edge*>(std::malloc(codes.size() * sizeof(*owned)));
        if (!owned) throw std::bad_alloc{};
        for (size_t i = 0; i < codes.size(); ++i)
          owned[i] = {codes[i].tail, {codes[i].edge.head, codes[i].edge.cost_plus_two}};
      }
      const auto start = Clock::now();
      if (from_region && !impl) {
        for (int64_t u = 0; u < n; ++u) workspace[vertices[u]] = u;
        std::vector<SignedArc> edges;
        for (int64_t u = 0; u < n; ++u) {
          const auto v = vertices[u];
          for (auto e = row_starts[v]; e < row_starts[v + 1]; ++e) {
            const auto j = workspace[heads[e]];
            if (j < n && vertices[j] == heads[e]) edges.push_back({u, j, costs[ids[e]]});
          }
        }
        reference = cpp_child_merge(children, workspace, edges, n, blocks);
      } else if (from_region) {
        albf_region_merge_result region{};
        albf_merge_region(vertices.data(), n, workspace.data(), row_starts.data(), heads.data(), ids.data(),
                          costs.data(), children.data(), blocks, blocks, &region);
        result = {region.merge.output.answer.levels, region.merge.output.answer.success};
        if (region.merge.output.zero_level != buckets - 1) throw std::runtime_error("wrong parent zero level");
      } else if (input == MergeInput::children && !impl) {
        reference = cpp_child_merge(children, index, physical, n, blocks);
      } else if (input == MergeInput::children) {
        albf_child_merge_result child_result{};
        albf_merge_children(children.data(), index.data(), n, blocks, owned, codes.size(), blocks, &child_result);
        result = {child_result.output.answer.levels, child_result.output.answer.success};
        if (child_result.output.zero_level != buckets - 1) throw std::runtime_error("wrong parent zero level");
      } else if (!impl) {
        reference = cpp_merge([&](int64_t c, auto emit) {
          for (auto e = starts[c]; e < starts[c + 1]; ++e) emit(links[e]);
        }, original, offsets, physical, n, buckets, blocks);
      } else {
        albf_merge_prepared(starts.data(), links.data(), original.data(), offsets.data(), n,
                            links.size(), buckets, codes.data(), n, codes.size(), blocks, &result);
      }
      const double ms = std::chrono::duration<double, std::milli>(Clock::now() - start).count();
      if (rep >= 3) samples[impl].push_back(ms);
      if (impl && !result.success) throw std::runtime_error("prepared merge did not converge");
      const auto* levels = impl ? result.levels : reference.data();
      for (int64_t u = 0; u < n; ++u)
        if (levels[u] != buckets - 1 - u) throw std::runtime_error("incorrect prepared merge label");
      std::free(result.levels);
    }
  }
  for (auto& times : samples) std::sort(times.begin(), times.end());
  std::printf("%s n=%lld children=%lld C++ %.3f ms generated LLVM %.3f ms\n",
              scattered ? "merge from scattered CSR" : from_region ? "merge from CSR" :
              input == MergeInput::children ? "merge from children" : "prepared merge", static_cast<long long>(n),
              static_cast<long long>(blocks), samples[0][10], samples[1][10]);
}

void measure_child_copies(int64_t m, int64_t width) {
  constexpr int64_t n = 65536;
  std::vector<int64_t> index(n);
  for (int64_t v = 0; v < n; ++v) index[v] = n - 1 - v;
  std::vector<std::vector<int64_t>> vertices(m), corrections(m), levels(m);
  std::vector<albf_solved_child> children;
  for (int64_t j = 0; j < m; ++j) {
    const int64_t zero = 2 * width + j;
    for (int64_t a = 0; a < width; ++a) {
      vertices[j].push_back(((j * n / m + a) * 17) % n);
      corrections[j].push_back(-a);
      levels[j].push_back(zero - a);
    }
    children.push_back({{width, zero}, {vertices[j].data(), levels[j].data()}});
  }
  using Clock = std::chrono::steady_clock;
  std::array<std::vector<double>, 2> samples;
  for (int rep = 0; rep < 24; ++rep) {
    std::vector<int64_t> parents, offsets;
    std::vector<std::vector<std::pair<int64_t, int64_t>>> rows;
    albf_copy_result got{};
    for (int order = 0; order < 2; ++order) {
      const int impl = (rep + order) % 2;
      const auto start = Clock::now();
      if (impl == 0) {
        rows.resize(n);
        int64_t shift = 0;
        for (int64_t j = 0; j < m; ++j) {
          shift += 2 * vertices[j].size() + 2;
          for (size_t a = 0; a < vertices[j].size(); ++a) {
            const auto u = index[vertices[j][a]];
            rows[u].emplace_back(j, parents.size());
            parents.push_back(u);
            offsets.push_back(shift + corrections[j][a]);
          }
        }
      } else {
        albf_prepare_copies(children.data(), index.data(), n, m, &got);
      }
      const double ms = std::chrono::duration<double, std::milli>(Clock::now() - start).count();
      if (rep >= 3) samples[impl].push_back(ms);
    }
    const auto& data = got.output.data;
    if (got.output.sizes.count != m * width || got.output.sizes.buckets != 1 + 2 * (n + m * (width + 1)) ||
        !std::equal(parents.begin(), parents.end(), data.copies.parents) ||
        !std::equal(offsets.begin(), offsets.end(), data.copies.offsets))
      throw std::runtime_error("incorrect child copy metadata");
    for (int64_t u = 0; u < n; ++u) {
      const int64_t start = data.rows.offsets[u];
      if (data.rows.offsets[u + 1] - start != static_cast<int64_t>(rows[u].size()))
        throw std::runtime_error("incorrect parent row size");
      for (size_t a = 0; a < rows[u].size(); ++a)
        if (data.rows.entries.values[start + a] != rows[u][a].first ||
            data.rows.entries.ids[start + a] != rows[u][a].second)
          throw std::runtime_error("incorrect parent copy entry");
    }
    std::free(data.copies.parents);
    std::free(data.copies.offsets);
    std::free(data.rows.offsets);
    std::free(data.rows.entries.ids);
    std::free(data.rows.entries.values);
  }
  for (auto& times : samples) std::sort(times.begin(), times.end());
  std::printf("child copies n=65536 children=%lld copies=%lld C++ %.3f ms generated LLVM %.3f ms\n",
              static_cast<long long>(m), static_cast<long long>(m * width), samples[0][10], samples[1][10]);
}

void measure_copy_edges(int64_t copies_per_parent) {
  constexpr int64_t n = 65536;
  const int64_t k = n * copies_per_parent;
  std::vector<int64_t> starts(n + 1), ids(k), colours(k), offsets(k);
  std::vector<albf_physical_arc> physical;
  for (int64_t u = 0; u < n; ++u) {
    starts[u + 1] = starts[u] + copies_per_parent;
    for (int64_t j = 0; j < copies_per_parent; ++j) {
      const auto c = j * n + u;
      ids[starts[u] + j] = c;
      colours[starts[u] + j] = j;
      offsets[c] = (j + 1) * (2 * n + 2) - u;
    }
    if (u + 1 < n) physical.push_back({u, {u + 1, 1}});
    if (u + 3 < n) physical.push_back({u, {u + 3, 4}});
  }
  using Clock = std::chrono::steady_clock;
  std::array<std::vector<double>, 2> samples;
  for (int rep = 0; rep < 24; ++rep) {
    std::vector<std::vector<albf_bucket_arc>> reference;
    albf_packed_links packed{};
    for (int order = 0; order < 2; ++order) {
      const int impl = (rep + order) % 2;
      const auto start = Clock::now();
      if (impl == 0) {
        reference.resize(k);
        for (const auto& e : physical) {
          const auto u = e.tail, v = e.edge.head;
          auto cut = starts[v];
          for (auto p = starts[u]; p < starts[u + 1]; ++p) {
            while (cut < starts[v + 1] && colours[cut] <= colours[p]) ++cut;
            if (cut == starts[v]) continue;
            const auto c = ids[p], t = ids[cut - 1];
            reference[c].push_back({t, e.edge.cost_plus_two - 2 + offsets[c] - offsets[t]});
          }
        }
      } else {
        albf_pack_links(starts.data(), ids.data(), colours.data(), offsets.data(), physical.data(),
                        k, physical.size(), &packed);
      }
      const double ms = std::chrono::duration<double, std::milli>(Clock::now() - start).count();
      if (rep >= 3) samples[impl].push_back(ms);
    }
    for (int64_t c = 0; c < k; ++c) {
      if (packed.starts[c + 1] - packed.starts[c] != static_cast<int64_t>(reference[c].size()))
        throw std::runtime_error("copy edge count differs");
      for (size_t i = 0; i < reference[c].size(); ++i) {
        const auto& arc = packed.links[packed.starts[c] + i];
        if (arc.vertex != reference[c][i].vertex || arc.length != reference[c][i].length)
          throw std::runtime_error("copy edge payload differs");
      }
    }
    std::free(packed.starts);
    std::free(packed.links);
  }
  for (auto& times : samples) std::sort(times.begin(), times.end());
  std::printf("copy edges parents=%lld physical=%zu copies/parent=%lld C++ %.3f ms generated LLVM %.3f ms\n",
              static_cast<long long>(n), physical.size(), static_cast<long long>(copies_per_parent),
              samples[0][10], samples[1][10]);
}
}

int main() {
  measure_preliminary(false);
  measure_preliminary(true);
  measure(false);
  measure(true);
  measure_merge(1);
  measure_merge(8);
  measure_merge(1, MergeInput::children);
  measure_merge(8, MergeInput::children);
  measure_merge(1, MergeInput::region);
  measure_merge(8, MergeInput::region);
  measure_merge(8, MergeInput::scattered_region);
  measure_child_copies(1, 65536);
  measure_child_copies(32, 4096);
  measure_copy_edges(1);
  measure_copy_edges(2);
}
