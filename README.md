# Almost-linear Bellman–Ford

An experimental, integer-only C++17 implementation of
[*Bellman–Ford in Almost-Linear Time*](https://arxiv.org/html/2607.19346),
alongside a conventional `O(nm)` Bellman–Ford reference and a reproducible
differential benchmark.

## The point

On a sparse adversarial graph with `Θ(n)` negative edges along the shortest
path, the reference follows its quadratic worst-case trend while the
shortcutting solver grows much more slowly. On random graphs that let
Bellman–Ford settle in a few passes, the simpler reference remains faster.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="bench/plots/runtime_scaling-dark.png">
  <img src="bench/plots/runtime_scaling.png" alt="Runtime scaling comparison. On the adversarial chain family, almost-linear Bellman–Ford fits m^1.33 while conventional Bellman–Ford fits m^2.09. On the easy random family, conventional Bellman–Ford is faster.">
</picture>

The chart shows medians of three samples on source-reachable graphs with
`m = 4n`; the band spans the minimum and maximum. Over sizes that enter the
recursive regime, the adversarial-family fits are `m^1.33` for this
implementation and `m^2.09` for the reference. At the largest measured input
(`n = 19,683`, `m = 78,732`) they are near parity.

This is scaling evidence, not a complexity proof or a claim that the new
solver is always faster. These practical default-schedule runs reach one
shortcut round at recursion depth 1; the tests and explicit-parameter runs
exercise deeper recursion and Section 4.6 maintenance. See the
[implementation and benchmark notes](docs/implementation-notes.md) for the
algorithm, parameter derivation, benchmark coverage, and limitations.

## Build and test

```sh
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build
ctest --test-dir build --output-on-failure
```

The tests compare the implementation against Bellman–Ford on deterministic
and randomized signed-integer graphs, including parallel edges, unreachable
components, zero cycles, negative cycles, recursive fixing copies, and
insertion-tree maintenance.

## Use the library

```cpp
#include <albf/almost_linear.hpp>

albf::DirectedGraph graph(3);
graph.add_edge(0, 1, -2);
graph.add_edge(1, 2, 5);

const auto result = albf::almost_linear_bellman_ford(graph, 0);
if (result.sssp.status == albf::SsspStatus::success) {
  const auto distance_to_2 = result.sssp.distance[2]; // finite, value = 3
}
```

Graph weights, potentials, and distances are checked signed 64-bit integers.
The solver throws `std::overflow_error` if an intermediate value leaves its
supported range.

## Reproduce the benchmark

```sh
./build/albf_benchmark \
  --family both --density 4 --samples 3 \
  --sizes 768,1152,1728,2592,3888,5832,8748,13122,19683 \
  > bench/results/scaling.csv

uv run bench/plot_scaling.py bench/results/scaling.csv --out bench/plots
```

Every timed result is checked against Bellman–Ford before its CSV row is
emitted. Run `./build/albf_benchmark --help` for all options. The plotting
script declares its Python dependencies inline for `uv` and produces light
and dark versions of:

- `runtime_scaling.png`: wall-clock scaling and fitted slopes
- `speedup.png`: the ratio between both solvers
- `work_scaling.png`: edge relaxations and peak graph size
- `cost_per_edge.png`: runtime per input edge

## Repository layout

```text
include/albf/   graph and solver APIs
src/            almost-linear solver and Bellman–Ford reference
bench/          benchmark, CSV plotter, and generated figures
tests/          correctness and invariant tests
docs/           detailed implementation and benchmark notes
```
