# Bellman--Ford theorem-architecture reference code

This C++17 project accompanies [*Bellman--Ford in Almost-Linear Time*
(arXiv:2607.19346v1)](https://arxiv.org/abs/2607.19346). It contains:

- a conventional `O(nm)` Bellman--Ford baseline;
- the paper's exact negative-hop Bellman--Ford/Dijkstra primitive;
- the earlier correctness-first S1--S6 shortcutting prototype;
- an end-to-end recursive implementation of the paper's layered-potential,
  strong-search, shortcut, and `MaintainInvariant` architecture; and
- randomized differential tests plus a reproducible three-way CSV benchmark.

> **Claim boundary:** `almost_linear_bellman_ford` is an exact implementation
> in this program's finite-`double` arithmetic model, and its theorem-level
> components are executable and tested. It is **not** a formally certified
> `m^{1+o(1)}` implementation. arXiv v1 omits complexity-critical details and
> contains several transcription-affecting inconsistencies. The
> [proof completion](docs/PROOF_COMPLETION.md) supplies a live-closure transfer
> rule and a conservative global `b^3` charging proof for the documented
> conventions. The executable still uses fixed-width tags derived from one
> 64-bit seed, rather than the proof's variable-width independent isolation
> family, and it uses finite `double` arithmetic. See also the
> [paper and implementation audit](docs/PAPER_NOTES.md).

The name `almost-linear` identifies the theorem architecture being exercised;
it is not a benchmark result or a complexity guarantee. Successful normal runs
do not use conventional Bellman--Ford as an internal oracle. Resource limits
and proof-safety guards switch to the exact negative-hop hybrid when the next
theorem step cannot be executed safely. They preserve results, set a reported
fallback flag, and leave the claimed theorem execution profile.

## Build and test

```sh
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build
ctest --test-dir build --output-on-failure
```

For AddressSanitizer and UndefinedBehaviorSanitizer:

```sh
cmake -S . -B build-sanitize -G Ninja \
  -DCMAKE_BUILD_TYPE=Debug -DALBF_ENABLE_SANITIZERS=ON
cmake --build build-sanitize
ctest --test-dir build-sanitize --output-on-failure
```

The build produces:

- `albf_sssp` -- run one solver on a graph from standard input;
- `albf_benchmark` -- generate controlled graphs and compare three solvers;
- 12 focused test executables plus CLI-dispatch and benchmark integration
  tests, all registered with CTest (14 tests total).

The test suite covers the graph/provenance model, versioned normalization,
both layered constructions, recursive potential projection, S1--S6 witnesses,
invariant-tree repair and propagation, negative-cycle semantics, deterministic
seeded recursion, resource and safety fallbacks, and differential comparisons
with Bellman--Ford. Tests are evidence for this executable interpretation;
they do not prove its asymptotic bound.

## Input and result semantics

`albf_sssp` reads a zero-indexed directed graph:

```text
n m source
from_0 to_0 weight_0
from_1 to_1 weight_1
...
from_(m-1) to_(m-1) weight_(m-1)
```

Weights are finite C++ `double` values. Parallel edges and self-loops are
supported. Result values mean:

- a finite number: the shortest-path distance;
- `+INF`: unreachable from the source;
- `-INF`: on, or downstream of, a source-reachable negative cycle.

The top-level recursive solver first restricts its internal instance to
source-reachable vertices, so an unreachable negative cycle does not poison the
query. Predecessors in its result are rebuilt as tight edges of the input graph.

The library defaults to strict IEEE comparisons. Bellman--Ford also exposes an
explicit tolerance policy for noisy floating-point data; enabling it changes
which very small negative cycles are treated as zero. Binary floating point is
not the exact real-RAM arithmetic assumed by the paper. Integral inputs whose
path sums stay in the exactly representable range are preferable when checking
the theorem invariants.

## Command-line solvers

The available algorithm names are:

```sh
./build/albf_sssp bellman-ford < graph.txt
./build/albf_sssp hybrid < graph.txt
./build/albf_sssp shortcutting < graph.txt
./build/albf_sssp almost-linear < graph.txt
```

`almost-linear` is the default; invoke `shortcutting` explicitly to run the
earlier prototype. The almost-linear mode accepts these mode-specific controls:

```text
--seed N
--branching-factor B
--layered-hops H
--base-negative-vertices K
--materialized-vertex-limit N
--materialized-edge-limit M
--max-recursion-depth D
--validate-invariants
--no-validate-invariants
```

For example, this small engineering profile is useful for inspecting a run:

```sh
./build/albf_sssp almost-linear \
  --seed 7 \
  --branching-factor 2 \
  --layered-hops 2 \
  --base-negative-vertices 2 \
  --materialized-vertex-limit 250000 \
  --materialized-edge-limit 1000000 \
  --max-recursion-depth 64 \
  < examples/classic.txt
```

Distances stay on standard output. Timing, structural statistics, the selected
parameters, fallback state, and the implementation disclaimer go to standard
error. `albf_sssp --help` is the authoritative flag reference.

## Paper parameters and engineering profiles

With no theorem-parameter overrides, each recursive instance instantiates the
paper's asymptotic expressions as

```text
b    = ceil(2^sqrt(max(1, log2 n)))
h    = ceil(max(1, log2 n)^10 * max(1, log2(max(1, log2 n) + 1)))
base = b.
```

The paper does not fix the logarithm base or the sufficiently large leading
constant hidden in `Theta(log^10 n)`. Base two is a reproducibility choice. The
extra unbounded log-log factor eventually dominates every hidden fixed leading
constant while remaining polylogarithmic, so it does not change the claimed
`m^(1+o(1))` time. This is still an explicit interpretation rather than a proof
certificate. The resulting `h` is already impractically large at modest `n`
because this code materializes the layered graphs.

Setting `--branching-factor`, `--layered-hops`, or
`--base-negative-vertices` selects a non-paper engineering profile and is
reported as such in the statistics. The benchmark deliberately does this.

The library API and CLI default both materialization limits to zero
(unlimited), so the ordinary entry points do not silently leave the theorem
path. The explicit layered graph can be enormous; users who prefer a memory
guard can opt into nonzero limits. If a nonzero limit is exceeded, the current
distance-equivalent instance is solved by the exact negative-hop hybrid and the
run reports `resource_fallback=true`.

`--max-recursion-depth` defaults to zero (unlimited). Opting into a nonzero
guard, or reaching another documented proof-safety boundary, invokes the same
exact hybrid and reports `safety_fallback=true`. Resource and safety fallbacks
are correctness paths, but neither follows the theorem execution profile.
Invariant validation is disabled by default in the library and CLI.
`--validate-invariants` enables the expensive whole-history
structure/provenance checks for debugging; it does not compare with
Bellman--Ford and is not part of the intended work profile.

The current safety boundaries are the opt-in recursion-depth guard, a projected
potential that cannot be applied exactly to the maintained nonnegative edges,
and a rejected shortcut-tree insertion or later maintenance splice/repair. A
Real frozen center whose bounded outgoing search returns to its tail with
negative all-objective weight is an explicit negative closed-walk certificate;
it is reported before shortcut mutation rather than treated as a rejected
tree. Recursive negative-cycle reports likewise propagate without an exact
fallback. The top level probes mutually disjoint candidate SCCs with the
theorem solver, closes detected SCCs forward in the condensation DAG, and
solves the clean remainder. Recursive layered calls clone the complete live
maintenance forest independently in every `G+` copy. At the terminal certified
two-hop bound, a third-hop improvement is handled directly as a negative-cycle
relaxation seed followed by linear forward closure.

## Algorithms in the library

| Entry point | Purpose | What this code claims |
| --- | --- | --- |
| `bellman_ford` | Independent reference and reachable-negative-cycle classification | Conventional `O(nm)` baseline |
| `hop_bounded_shortest_paths` | Distances using at most `h` negative hops | `O(h(m+n log n))` primitive |
| `hybrid_bellman_ford` | Full exact SSSP through the negative-hop primitive | Exact finite-`double` result |
| `shortcutting_sssp` | Earlier normalization, balanced-search, and S1--S6 prototype | Exact structural prototype; no almost-linear claim |
| `almost_linear_bellman_ford` | Recursive Lemma 4.2 potential, Lemma 4.8 search, S1--S6, and maintained trees | Exact theorem-architecture implementation; no formal `m^{1+o(1)}` certification |

The recursive implementation is split into proof-facing modules:

- `TheoremGraph` stores stable edge IDs, active history, frozen hop classes,
  real/auxiliary roles, independent objective/search/potential visibility, and
  witness/replacement DAGs.
- `theorem_normalize` installs fresh versioned Lemma 1.2 stars while retaining
  retired logical negative edges as exact stable macros.
- `layered` materializes the Lemma 4.2 and Lemma 4.8 graphs. Its paired strong
  searches reuse epoch-stamped Dijkstra state, stop as soon as the balanced
  threshold is certified, and return only the sparse settled sets.
- `theorem_potential` maps a layered recursive instance to and from stable
  theorem IDs, copies only the active/live replacement closure through sparse
  compact maps, and verifies the projected Johnson potential.
- `theorem_shortcuts` runs threshold-bounded direct searches with compact
  parent labels, constructs and aggregates S1--S6, and represents shared path
  certificates by inactive constant-fan-in macros instead of full path vectors.
- `MaintainInvariant` maintains in/out arborescences with reverse occurrence
  lists, union-DAG replacement validation, streamed path repair, memoized
  tree-segment jumps, level-ordered pruning, and propagation.
- `almost_linear` coordinates sampling, immediate child-to-parent counter
  mapping, recursive calls, reweighting, shortcut rounds, normalization,
  hop-bound reduction, and the guarded terminal two-hop solve.

## Three-way benchmark

The benchmark generates graphs by first choosing vertex potentials `p` and
nonnegative reduced costs `c`, then assigning

```text
w(u,v) = c(u,v) - p(u) + p(v).
```

Every cycle therefore has nonnegative weight, while many individual edges are
negative. Generated values are kept in the exact-integer range of `double`.
This gives repeatable inputs with known absence of negative cycles without
sharing Bellman--Ford's labels with either candidate.

Each repeat runs and emits one row for each of:

- `bellman-ford`;
- `shortcutting`;
- `almost-linear-engineering`.

Execution order rotates across repeats. Both candidate results are compared
with Bellman--Ford before rows are accepted; any status, distance, or
negative-cycle affected-set mismatch fails the benchmark. CSV columns include
time, rounds, recursion calls/depth, peak graph sizes, shortcut count, separate
resource/safety fallback flags, and whether non-paper parameters were used.

The recursive benchmark defaults to `b=2`, `h=1`, base threshold `1`, invariant
validation disabled, a 250,000-vertex materialization limit, and a
1,000,000-edge materialization limit. The corresponding controls are
`--almost-b`, `--almost-h`, `--almost-base`,
`--materialized-vertex-limit`, and `--materialized-edge-limit`. Its label and
`nonpaper_parameters` column intentionally identify that engineering profile.
Use `albf_benchmark --help` for all controls.

```sh
./build/albf_benchmark --vertices 32 --edges 192 --repeats 3
```

These measurements compare repository implementations. They are not empirical
validation of the paper's `m^{1+o(1)}` theorem: the default recursive row uses
non-paper parameters, and the remaining proof gaps are independent of timing.

### Reproducible runtime study and figure

The checked-in runtime-study driver builds `albf_benchmark` in Release mode,
captures raw CSV samples, summarizes them, and renders PNG, SVG, and inline-HTML
figures with Matplotlib in a locked `uv` environment:

```sh
bash bench/run_runtime_study.sh
```

The default capture uses
`n = 8, 16, 32, 48, 64, 96, 128, 256, 512, 1024, 2048`, fixed density
`m = 6n`, seeds `1, 2`, and three repeats per graph. (The old capture stopped
at `n = 64`.) Three repeats exercise all three execution-order rotations built
into the benchmark. Outputs are written to `bench/results/runtime-study/`:
`raw.csv`, `summary.csv`, `summary.md`, `metadata.txt`, and
`runtime-scaling.{png,svg,html}`. The Python environment is defined by
`bench/runtime-study/.python-version`, `pyproject.toml`, and `uv.lock`.

The workload can be changed without editing the script. For example:

```sh
ALBF_RUNTIME_SIZES="16 32 64" \
ALBF_RUNTIME_SEEDS="7 11" \
ALBF_RUNTIME_REPEATS=3 \
bash bench/run_runtime_study.sh
```

Other supported environment controls mirror the benchmark flags:
`ALBF_RUNTIME_EDGES_PER_VERTEX`, `ALBF_RUNTIME_EDGE_BUDGET`,
`ALBF_RUNTIME_ALMOST_B`, `ALBF_RUNTIME_ALMOST_H`,
`ALBF_RUNTIME_ALMOST_BASE`, `ALBF_RUNTIME_VERTEX_LIMIT`, and
`ALBF_RUNTIME_EDGE_LIMIT`. `ALBF_RUNTIME_BUILD_DIR` and
`ALBF_RUNTIME_OUTPUT_DIR` override artifact locations.

The plot shows individual runs, median/IQR trends, and peak intermediate edge
counts. The summary also reports negative-edge density and peak-to-input edge
expansion. Red crosses identify resource or safety fallbacks; those runs remain
exact but leave the theorem execution profile. In particular, a larger graph
can appear faster when it reaches a cap earlier and transfers to the exact
hybrid base solver. Timings below 100 microseconds are explicitly marked as
timer/OS-noise dominated. As with the raw benchmark, the figure compares these
implementations and does not validate the paper's asymptotic theorem.

## Repository layout

```text
include/albf/       public graph, theorem-state, and solver APIs
src/                baseline, prototype, and recursive implementations
apps/sssp.cpp       common command-line driver
bench/benchmark.cpp reproducible three-way comparison benchmark
tests/              unit and randomized differential tests
docs/PAPER_NOTES.md theorem-to-code mapping and implementability audit
```
