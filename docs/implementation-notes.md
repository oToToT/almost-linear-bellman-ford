# Implementation and benchmark notes

This document contains the detailed algorithm, parameter-schedule, benchmark,
and proof-scope notes for the repository. For the project overview and quick
start, see the [README](../README.md).

This repository contains only three things:

- a C++17 implementation of [*Bellman–Ford in Almost-Linear
  Time*](https://arxiv.org/html/2607.19346);
- a conventional `O(nm)` Bellman–Ford reference;
- a reproducible differential scaling benchmark.

Graph weights, potentials, and distances are signed 64-bit integers. Every
arithmetic operation that can affect a path weight is checked. The accepted
domain is the set of instances whose path labels, fixing values (including
`M` and `2hM`), accumulated potentials, and transformed edge weights all fit
in `int64_t`; the solver throws `std::overflow_error` otherwise, even if the
input edges and final answer fit. The internal 256-bit isolation-tag
accumulator is checked as well. Analysis-side vertex weights are separate
arbitrary-precision nonnegative integers, so paired searches make the
paper's smaller-side choice exactly.

## Algorithm and complexity

The implementation follows the paper's recursive shortcutting construction:

1. Group negative outgoing edges so every negative vertex has one negative
   hop.
2. Sample negative vertices and solve the layered fixing instance recursively.
3. Run the weighted multi-hop paired searches and add shortcuts S2--S6.
4. Reweight, repair the insertion trees from earlier shortcut rounds, and
   repeat until a constant negative-hop bound remains.

The sample starts as independent Bernoulli `1/b` choices. A draw larger than
`ceil(2|N|/b)` is rejected so every recursive child has the required size
reduction. In the implementation's default recursive regime `|N| > b^3`,
that conditioning event has overwhelmingly high acceptance probability by
the same Chernoff bound, so conditioning changes the high-probability
guarantee only by a constant factor.

As in Section 3, auxiliary edges participate in tilde hop distances and
weighted searches, but every recursive SSSP objective excludes that
instance's `E_fake`. In a fixing child, the copied frozen-negative arcs are
the new `E_fake`; this implementation treats inherited nonnegative auxiliary
arcs as real child constraints and separately checks their feasibility in the
parent instance.

As required by Section 1.1, each round freezes its negative-edge set before
the fixing potential is applied. An edge neutralized by that potential still
counts as a negative hop until the round finishes; the signs are frozen again
only for the next round. Every hop-bounded search in the round — the weighted
multi-hop searches, the exact zero-hop and one-hop threshold searches, and the
S2/S3 boundary scan — therefore uses the frozen set.

The Steiner centers are the subset of that frozen set which is still negative
after the potential, because `Delta'_r` and the S6 arcs are only defined when
`w(r,r') < 0`. That is not a weaker guarantee. Group the frozen marks along a
shortest path into consecutive triples as in Lemma 4.12. A triple with at most
two still-negative marks already contributes at most two negative edges to the
output graph, because a neutralized mark is an ordinary nonnegative edge there
and costs no hop. A triple with three still-negative marks has all three in the
center set, so S4, S5, and the S2/S3 pair apply exactly as written. Every
triple yields at most two, which is the `h - floor(h/3)` the round claims.

The implementation detail that matters for the edge bound is the scope of
`E_0`. Each call to the recursive solver captures its input edge set once,
after the linear-size I1 normalization and before its first shortcut round.
That immutable local `E_0` is used by every later round in that instance; it
is never reset to the growing current graph. A recursive fixing instance
captures its own input `E_0` when that child starts.

Section 4.5's unfolding argument is analytic, so the code does not attach an
origin ID to every shortcut. It does retain the state needed by the argument:
each S2/S3 owner stores its insertion-time incoming and outgoing shortest-path
trees. After a valid reweighting, path labels change only by their endpoint
potentials. Section 4.6 maintenance therefore:

- updates those labels by telescoping potentials;
- prunes a tree at the first vertex crossing its strict threshold;
- represents removed lower-level shortcuts as persistent borrowed path
  ranges, exposing physical arcs only until the strict threshold is reached;
- batches shared borrowed ranges within one owner by Euler intervals,
  including recursively nested ranges, and retains the shorter canonical
  branch at intersections;
- installs the new nonnegative boundary edge.

Within one owner, a shared path is processed by its union of relevant arcs
plus per-boundary/per-level metadata, rather than once in full for every
leaf. Across owners, distinct materialized tree occurrences are charged to
the paper's globally bounded weighted search/tree volume. Each occurrence is
removed at most once. Recursive layered copies receive independent remapped
copies of the trees, so a tree cannot follow a cross-layer connector. This is
the executable prune/splice realization of `MaintainInvariant`.

Section 4.6 assumes canonical shortest paths. Following its footnote 5, the
implementation compares a checked 256-bit path tag after the integer path
weight. Each newly emitted physical edge receives 192 fresh random bits;
copies preserve the tag and representation-only split arcs contribute zero.
Reweighting changes only the integer component. A detected isolation
collision restarts with the same algorithmic sample stream and a fresh,
deterministically derived tag stream, so a fixed nonzero seed remains
reproducible.

The fixed-width tags are a practical finite-machine instantiation. They do
not by themselves instantiate the paper's arbitrary-constant asymptotic
failure exponent; doing that literally would require a configurable or
growing tag width and a complete collision-certificate argument.

### How the hop bound is chosen

The paper uses

```text
b = ceil(2^sqrt(log2 n))
h = Theta(log2(n)^10).
```

Its particular `log^10 n` expression is sufficient for two different parts of
the proof:

1. `h` must eventually dominate the fixed polylogarithmic lengths needed by
   the unfolding and weighted-search arguments.
2. Multiplying the `O(h)` layered expansion through
   `D = O(sqrt(log n))` recursion levels must still contribute only `n^o(1)`.

A literal `log^10 n` layer count is astronomically large at ordinary machine
sizes. The implementation therefore uses the following single generalized
asymptotic schedule:

```text
L = log2(max(n, 2))
H(n) = ceil(2^(2 * L^(1/4))).
```

Here `n` is the number of vertices reachable from the requested source. `H(n)`
is computed once at the top-level call and reused unchanged in every recursive
instance. It never depends on the graph family, measured running time, edge
order, density, or whether Bellman--Ford would be faster.

Under the paper's fixed-`E_0` recursion bound, each recursive instance has
size `n^(1+o(1))`, so its logarithm remains `O(log n)`. Therefore the
top-level `H(n)` also eventually dominates every fixed polylogarithmic
requirement in a child instance; recomputing a smaller hop bound inside the
recursion is unnecessary.

This schedule satisfies both proof requirements. For every fixed constant
`C`,

```text
H(n) / log^C(n) -> infinity,
```

so it eventually dominates `log^10 n`, the `O(tau^4)` unfolded paths in
Section 4.5, and any other fixed polylogarithm hidden by the analysis. At the
same time,

```text
(H(n)^O(1) * polylog(n))^D
  = 2^O(L^(3/4) + sqrt(L) * log(L))
  = n^o(1).
```

Any fixed power of `H`, such as an `H^2` factor absorbed in one recursion
level, obeys the same calculation. Consequently replacing the paper's
polylogarithmic `h` by `H` preserves the `m^(1+o(1))` recurrence after making
the `H` factors explicit. This is a rederived generalization of the paper's
parameter choice, not the literal `Theta(log^10 n)` instantiation. The
constant `2` controls finite-size behavior but does not change that
asymptotic conclusion.

For orientation, the configured values are:

| source-reachable `n` | configured `H(n)` |
| ---: | ---: |
| 4,096 | 14 |
| 8,192 | 14 |
| 16,384 | 15 |
| 32,768 | 16 |

The word “eventually” matters: this is an asymptotic statement. At practical
64-bit input sizes, `H(n)` is much smaller than `log^10 n` and can also be
smaller than the worst-case `tau^4` bound from the paper. The benchmarks
exercise the finite prefix of the generalized schedule and provide
implementation and scaling evidence; they are not a direct finite-size
instantiation of the paper's literal `h = Theta(log^10 n)` choice.

The configured value is only an upper bound on materialized layers. If the
current recursive instance has `k = |E_hop|` frozen negative-hop arcs, the
strong construction uses

```text
h_effective = min(H(n), max(k, 1)).
```

On an instance without a reachable negative cycle, an optimal walk can be
made simple and therefore uses at most `k` frozen negative arcs; layers beyond
`k` duplicate the last useful layer. The strong graph represents
`h_effective` incoming hops and `h_effective + 1` outgoing hops, for
`2*h_effective + 3` copy layers in total. The fixing call therefore uses
`h_fix = h_effective + 1`; its symmetric layout has the same
`2*h_effective + 3` copies. This additive one is still `Theta(H)` and does not
change the recurrence. The clamp is an exact structural simplification, not a
family-specific fallback. `AlmostLinearStats::hop_bound` and the benchmark
CSV report the configured `H(n)`, while peak graph statistics reveal the
materialized size.

Setting a nonzero `AlmostLinearOptions::hop_bound` bypasses this selection.
Such a run is reported as an explicit override because the library cannot
infer how one manually supplied value scales across a sequence of inputs; the
label does not by itself claim that a user-defined schedule is mathematically
invalid.

The coefficient written as `log^(C+1)(n)` in Observation 4.13 hides an
unspecified fixed constant `C`. The code reuses `H(n)` for that guard. It
eventually dominates `log^C n` for every fixed `C`, and—unlike a generic
per-call `n^o(1)` guard—its product across the recursion depth remains
`n^o(1)`. These are arbitrary-precision analysis weights only; graph weights
and returned distances remain signed 64-bit integers.

Hop-bounded relaxations also stop when a layer changes no label, since every
later layer would then be identical. The finite-hop clamp and the paper's
shortcutting analysis are justified on instances without reachable negative
cycles.

Together, the exact integer weighted-search schedule and Section 4.5 charge
add only
`|E_0|^(1+o(1))` edges across a shortcut round. The recursion depth is
`O(sqrt(log n))`, and the paper's global recursion-tree sum bounds the total
size of all instances by `|E_0|^(1+o(1))`.

The exact base case is widened from the paper's `b` to `b^3`. Up to
polylogarithmic factors, the few-negative-hop routine costs `(m + n log n)b^3`;
under the active-instance assumption `n = O(m)`, this is
`m * 2^O(sqrt(log n)) = m^(1+o(1))`. So both thresholds land in the same
complexity class, and the choice between them is a trade of exponent constants,
not of asymptotics:

- widening `b -> b^3` multiplies the leaf scan by `b^2 = 2^(2 sqrt(log n))`;
- it also removes `2 log(b) / log(b/2)` recursion levels, and every level
  multiplies *every* instance below it by the `2h+3` layer copies.

At `n = 10^9` the schedule is `b = 45`, `h = 26`, so widening costs a factor
`b^2 = 2025` at the leaves and saves about `2.4` levels of `55x` expansion —
roughly `55^2.4 ~ 1.8 * 10^4`. The wider base is therefore the cheaper of the
two at every size where either is feasible, and it grows *less* of the layered
graph rather than more. It is not a small-input escape hatch: it selects no
different algorithm, inspects no graph family, and reads no measured time.
Thus the default is a single generalized `m^(1+o(1))` schedule rather than a
hybrid. This operation-bound statement is conditional on the paper's
fixed-`E_0`/canonical-path analysis and applies to SSSP instances without
reachable negative cycles. Explicit nonzero values for `b`, `h`, or the base
threshold are supported for tests and engineering experiments, but are
reported as non-asymptotic overrides. Note that a fixed explicit `b` is not
merely a constant-factor change: the recursion depth becomes `log_b(n)` and the
layered expansion `(2h+3)^log_b(n)` is then a *polynomial* factor, which is why
those runs are labelled `explicit_non_asymptotic` and are coverage evidence
only.

### Which regime a given input reaches

The widened base case has a visible consequence that the scaling numbers below
do not by themselves reveal. Under the default schedule an instance only starts
a shortcut round once it has more than `b^3` negative vertices, and a fixing
child only recurses again once `|N|/b > b^3`, that is past roughly `b^4`.
At sizes a 64-bit machine can run in seconds those thresholds bite:

| source-reachable `n` | `b` | `b^3` | `b^4` |
| ---: | ---: | ---: | ---: |
| 8,192 | 13 | 2,197 | 28,561 |
| 19,683 | 14 | 2,744 | 38,416 |
| 66,429 | 17 | 4,913 | 83,521 |

So on the benchmark families the default schedule performs **one** shortcut
round at recursion depth 1 and never runs a Section 4.6 rebuild: the first
round creates the insertion trees, and the instance drops under `b^3` before a
second round could reweight them. Section 4.5's cross-iteration charge is also
inert there, since `count^+` and `count^-` are still zero on the only round.

That regime is not a fallback — it is the algorithm answering from its exact
base case — but it does mean the scaling curves measure the betweenness
reduction, the weighted searches, and one shortcut round, and measure nothing
about iterative shortcutting or invariant maintenance. Coverage of Sections 4.5
and 4.6 therefore comes from the test suite (`test_iterative_shortcutting_regime`
pins nested recursion, repeated rounds, and a maintenance rebuild;
`test_higher_tree_path_splicing` pins the higher-tree splice) and from explicit
small `--branching-factor`/`--base` benchmark runs, which the benchmark labels
`explicit_non_asymptotic`. Every benchmark run prints a `coverage` line saying
which of the three it actually reached.

As in the paper, this notation assumes `n = O(m)` for the active instance.
The public API also accepts isolated vertices; on such inputs its full bound is
`O(n + m^(1+o(1)))`, since initializing and returning `n` labels is
unavoidable.

The implementation also reports reachable negative cycles in its tested
cases, using recursive hop-bounded probes, and never invokes Bellman–Ford
internally. The paper's shortest-path hop-reduction proof does not by itself
establish completeness of this extension after the hop certificate reaches
two. Bellman–Ford remains a separate reference implementation and computes
the exact downstream `-INF` closure.

## Build and test

```sh
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build
ctest --test-dir build --output-on-failure
```

The tests compare both solvers on deterministic and randomized signed-integer
graphs, including parallel edges, unreachable components, zero cycles,
reachable and unreachable negative cycles, recursive fixing copies, and
multiple insertion-tree prune/splice updates. Two of them pin the parameter
regime described above: `test_default_schedule_stays_in_base_case` asserts that
a sub-`b^3` instance answers without shortcutting, and
`test_iterative_shortcutting_regime` asserts that small explicit parameters do
reach nested recursion, repeated shortcut rounds, and a Section 4.6 rebuild —
and that the answer still matches Bellman–Ford there.

## Scaling benchmark

The benchmark creates sparse, source-reachable graphs using

```text
w(u,v) = reduced_cost(u,v) + potential(v) - potential(u)
reduced_cost(u,v) >= 0
```

so edges may be negative but cycles are never negative. The `chain` family
forces a shortest path with `Theta(n)` negative edges and inserts its backbone
in descending order so in-place Bellman–Ford cannot settle it in one pass;
`random` uses independent random potentials. Portable rejection sampling
makes a seed map to the same graph across standard-library implementations.
Every timed result is checked against Bellman–Ford before its CSV row is
emitted.

```sh
./build/albf_benchmark > scaling.csv

./build/albf_benchmark \
  --sizes 768,1152,1728,2592,3888,5832 \
  --family both --density 4 --samples 5 \
  > scaling.csv
```

Options are `--family chain|random|both`, `--sizes`, `--density`, `--samples`,
`--seed`, `--hop-bound`, `--branching-factor`, and `--base`. By default it uses
the generalized asymptotic schedule above and labels rows
`generalized_asymptotic`. Any explicit `--hop-bound`, `--branching-factor`, or
`--base` labels every row `explicit_non_asymptotic`.
CSV records `b`, `h`, the base threshold, raw negative-edge count, distinct
negative vertices (the recursion parameter), both seeds, wall times, edge
scans, recursion calls/rounds, local recursion-input edge and maintenance-tree
volumes, skipped universal closures, peak edge/tree state, and the coverage
counters `max_recursion_depth`, `maintenance_rebuilds`,
`maintenance_tree_nodes_pruned`, `maintenance_tree_arc_splices`,
`shortcut_edges_added`, and `auxiliary_shortcut_edges_added`. `stderr` reports
per-size minima, medians, maxima, adjacent-size slopes, and global log-log
slopes with `R^2`, followed by one `coverage` line per family.

The `coverage` line is the guard against reading more into the slopes than they
support. It reports the maximum recursion depth, shortcut rounds, and
maintenance activity observed, and answers three yes/no questions —
`iterative_shortcutting`, `nested_recursion`, `section_4_6_maintenance`. A
default-schedule run at practical sizes answers `no` to all three and says so:

```text
coverage family=chain max_recursion_depth=1 max_shortcut_rounds=1 \
  max_maintenance_rebuilds=0 ... iterative_shortcutting=no \
  nested_recursion=no section_4_6_maintenance=no
```

Lowering `b` and the base threshold puts the same generator into that regime at
small `n`; keep `--hop-bound` small too, since each recursion level expands the
graph by `2h+3` layer copies and a deep recursion with a large `h` exhausts
memory:

```sh
./build/albf_benchmark --family chain --sizes 64,96 --density 4 --samples 1 \
  --branching-factor 3 --base 8 --hop-bound 2
# coverage ... iterative_shortcutting=yes nested_recursion=yes
#              section_4_6_maintenance=yes
```

Those rows are labelled `explicit_non_asymptotic` and are coverage evidence,
not scaling evidence.

`h` is not a free knob. It bounds how many negative hops one shortcut round
can remove, so shrinking it does not trade accuracy for speed — it leaves the
round with hops it cannot charge, and the shortcut set grows superlinearly to
compensate. On the `chain` family at `n=8192, m=32768`, `h=1` adds 7.1M
shortcut edges and takes 212 s, while `h=8` adds 6.9K and takes 1.5 s. Any
`h` used for measurement therefore has to follow a proof-supported growing
schedule; a small constant is not a valid performance shortcut.

The `random` family is deliberately easy for the in-place Bellman–Ford
reference: its ascending backbone often lets Bellman–Ford converge in only a
few passes, so its measured work is close to `O(m)`. A pure shortcutting
algorithm should not be expected to beat that case without becoming a hybrid.
The `chain` family is the adversarial scaling comparison.

The implementation avoids several materialization costs without changing the
algorithm: universal equal labels skip a no-op Dijkstra closure, layered graphs
reserve exact global edge capacities, fixing children carry their universal
source implicitly, reverse searches traverse the existing incoming adjacency,
paired searches use a distance-only workspace, equal analysis weights are
interned across layer copies, repeated full-edge scans are reused, and shortcut
rounds mutate their moved graph instead of deep copying it.

Adjacency itself is a flat compressed-row index over the edge list, rebuilt on
demand rather than appended to per vertex. Every caller either mutates or
searches, never both at once — a layered instance appends its whole edge set
before anything reads it, and a shortcut round installs its new edges only
after the last paired search — so a graph is indexed a constant number of times
per round at `O(n + m)` each. That is the same total as appending into `n`
separate vectors, minus the `n` allocations, their per-vertex headers, and the
two vertex-sized cursor arrays a counting sort would otherwise need, which is
what keeps a layered copy of a very large instance representable at all.

These measurements are regression evidence for actual work growth, not a proof
of an asymptotic statement; the proof comes from the fixed-`E_0` unfolding
charge and the global recursion-tree amortization above. They are also evidence
only about the regime their `coverage` line reports: under the default schedule
they cover the betweenness reduction, the weighted searches, and one shortcut
round, and say nothing about the iterative blowup that Section 4.5's unfolding
argument exists to prevent.

## Plots

`bench/plot_scaling.py` renders the benchmark CSV. It declares its own
dependencies inline (PEP 723), so `uv` resolves them without a project
environment:

```sh
./build/albf_benchmark --family both --density 4 --samples 3 \
  --sizes 768,1152,1728,2592,3888,5832,8748,13122,19683 \
  > bench/results/scaling.csv

uv run bench/plot_scaling.py bench/results/scaling.csv --out bench/plots
```

Several CSVs can be passed at once when a larger size range was measured in a
separate run. Each figure is written in a light and a dark variant:

| File | Shows |
| --- | --- |
| `runtime_scaling.png` | wall time vs `m`, log-log, per family, with fitted slopes and the crossover |
| `speedup.png` | Bellman–Ford time / almost-linear time, against the parity line |
| `work_scaling.png` | edge relaxations and peak graph size vs linear and quadratic guides |
| `cost_per_edge.png` | wall time divided by `m` — flat is linear, rising is the `n^o(1)` factor |

Fitted slopes are taken only over sizes whose negative-vertex count exceeds the
`b^3` base threshold, since below it the solver runs the exact base-case routine
and is not exercising the recursion. The plots shade that prefix.

## Layout

```text
include/albf/   graph and solver APIs
src/            almost-linear solver and Bellman–Ford
bench/          differential scaling benchmark
tests/          correctness and invariant tests
```
