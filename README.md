# Almost-linear Bellman–Ford

An experimental, integer-only C++17 implementation of
[*Bellman–Ford in Almost-Linear Time*](https://arxiv.org/html/2607.19346),
alongside a conventional `O(nm)` Bellman–Ford reference and a reproducible
differential benchmark.

The implementation uses one asymptotic schedule and never switches to the
reference solver. The
[root-input complexity bridge](docs/implementation-notes.md#root-input-complexity-bridge)
separates copied core state from ghost insertion-tree capacity. Its
`m^(1+o(1))` exponent calculation closes only after assuming three explicit
local premises: a noncompounding core-potential bound, a current-owner
ghost-capacity bound, and a local work/state bound, along with the paper's
search/unfolding and canonical-shortest-path isolation events. No local
premise is completely proved by the v1 paper or this repository. The
[complexity verification](docs/complexity-audit.md) gives the conditional
theorem, the exact exponent calculation, and the proof gaps. The
implementation notes also describe the finite-width randomness caveats and
the much less flattering physical-memory constants.

## The point

On a sparse adversarial graph with `Θ(n)` negative edges along the shortest
path, the reference follows its quadratic worst-case trend while the
shortcutting solver grows much more slowly. On random graphs that let
Bellman–Ford settle in a few passes, the simpler reference remains faster.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="bench/plots/runtime_scaling-dark.png">
  <img src="bench/plots/runtime_scaling.png" alt="Runtime scaling comparison. On the adversarial chain family, almost-linear Bellman–Ford fits m^1.40 while conventional Bellman–Ford fits m^2.10. On the easy random family, conventional Bellman–Ford is faster.">
</picture>

The chart points and min--max bands use all three samples at each size on
source-reachable graphs with `m = 4n`. Fits use per-size medians of samples for
which a logical recursive child was evaluated. On the adversarial chain
family, the included run fits `m^1.40` for this implementation
(`R² = 0.980`) and `m^2.10` for Bellman--Ford (`R² = 0.996`). At the largest
plotted three-sample input (`n = 19,683`, `m = 78,732`), median times are
5.97 s and 4.39 s: the shortcutting solver takes `1.36x` as long
(`BF/ALBF = 0.74x`).
Bellman--Ford reports 1.550 billion edge inspections versus 146.46 million
shortcutting search scans; those counters have different scopes.

This is scaling evidence, not a complexity proof or a claim that the new
solver is always faster. The included run reaches at most logical recursion
depth 1, one shortcut round, and no maintenance rebuild. Every chain row
executes one round; only one random row does. Tests and explicit-parameter runs
provide deeper-recursion and Section 4.6 coverage. See the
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

For a sparse vertex-ID universe, use
`almost_linear_bellman_ford_sparse`. Neither `DirectedGraph` nor this result
stores per-declared-vertex arrays; returned `(vertex, distance)` labels cover
only the source-reachable component. The test suite exercises this path with
one billion declared vertices.

That test has a tiny reachable component. It does not claim support for one
billion reachable vertices: internal work arrays and the remaining explicit
strong/nonterminal layered graphs scale with the reachable component.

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
emitted. The CSV includes exact Bellman–Ford relaxation passes and edge scans,
as well as the shortcutting solver's search-routine adjacency volume. That
counter includes synthesized transitions and bridges examined by implicit
terminal fixing, but excludes construction, normalization, copying, indexing,
and owner/tree maintenance; it is not a total-operation counter. Run
`./build/albf_benchmark --help` for all options. The plotting script declares
its Python dependencies inline for `uv` and produces light and dark versions
of:

- `runtime_scaling.png`: wall-clock scaling and fitted slopes
- `speedup.png`: the ratio between both solvers
- `work_scaling.png`: search scans and logical peak edge count
- `cost_per_edge.png`: runtime per input edge

## Repository layout

```text
include/albf/   graph and solver APIs
src/            almost-linear solver and Bellman–Ford reference
bench/          benchmark, CSV plotter, and generated figures
tests/          correctness and invariant tests
docs/           detailed implementation and benchmark notes
```
