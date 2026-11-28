# Performance on signed-weight shortest paths

## Three alternating passes before the integer solver

The dense solver tries the input edge list in forward, reverse, then forward
order. If a complete pass changes no label, every reachable vertex has a
source-walk label and every edge satisfies its distance inequality. Those
labels are exact. If the third pass still changes a label, or a tentative
sum exceeds signed 64-bit range, the solver discards the tentative labels and
uses its DFS and weight-scaling implementation.

The pass budget was fixed before measuring two new graph families. A directed
grid in row-major order certified in two passes on every run. The shuffled
tree used all three passes and fell back every time. We also reran the seven
earlier families with fresh seeds. Times are median milliseconds per dense
solve at 16,384 vertices, including the full cost of unsuccessful scans.

| Graph family | Previous solver | With three-pass check | Runs certified |
| --- | ---: | ---: | ---: |
| Directed grid (held out) | 4.831 | 0.217 | 6/6 |
| Shuffled tree (held out) | 4.808 | 4.757 | 0/6 |
| One negative edge, reverse chain order | 12.367 | 0.156 | 6/6 |
| One negative edge, forward chain order | 11.954 | 0.123 | 6/6 |
| Negative chain, reverse order | 11.538 | 0.238 | 6/6 |
| Same chain, randomly relabeled vertices | 14.907 | 0.243 | 6/6 |
| Bidirectional chain with expensive source edges | 38.522 | 0.113 | 6/6 |
| Negative chain, shuffled input edges | 653.822 | 653.933 | 0/6 |
| Random signed graph, shuffled input edges | 560.288 | 560.308 | 0/6 |

The dense solver tries the extra scans when the declared vertex count is at
most the number of stored edges plus one. This bounds both speculative work
and label storage by O(m + 1), including on a reachable negative cycle.
The sparse entry point goes directly to reachable-vertex indexing.

Each pair uses the same weighted graph, fresh input copies, and the same
Release flags on arm64 macOS with Apple Clang 21. Each of three seeds runs
twice per method with the execution order reversed. Every output distance
is checked against frontier Bellman–Ford. On the three families that fell
back, small differences between medians were within the observed run-to-run
variation. [All 108 measurements (CSV)](results/alternating-probe.csv)

```sh
./tests/reproduce_cpp_integer.sh --probe > alternating-probe.local.csv
```

## Bellman–Ford schedules before the three-pass check

At revision `13715e4`, on seven synthetic workloads at 16,384 vertices, the fastest Bellman–Ford
schedule beat the integer solver in every family. The choice of schedule
mattered more than the cost of a single pass. All times below are medians of
three samples, in milliseconds.

| Graph family | Integer solver | BF insertion order | BF shuffled | BF alternating | BF frontier |
| --- | ---: | ---: | ---: | ---: | ---: |
| One negative edge, reverse chain order | 12.575 | 1,032.534 | 538.567 | **0.216** | 3.679 |
| One negative edge, forward chain order | 11.988 | **0.181** | 537.328 | 0.195 | 3.581 |
| Negative chain, reverse order | 12.022 | 1,181.991 | 603.994 | **0.372** | 4.776 |
| Same chain, randomly relabeled vertices | 15.008 | 1,271.364 | 635.591 | **0.390** | 5.059 |
| Bidirectional chain with expensive source edges | 39.268 | 536.369 | 585.890 | **0.154** | 343.726 |
| Same negative chain, shuffled input edges | 669.679 | 642.224 | 625.300 | 1,274.370 | **6.407** |
| Random signed graph, shuffled input edges | 566.273 | 2.677 | 2.844 | 3.128 | **1.316** |

**Shuffling once helps when insertion order is unfavorable.** On the
one-negative-edge graph, Bellman–Ford took 16,383 passes in reverse order
and 2 in forward order. A seeded shuffle of all edges, reused for every
pass, took about 8,200 passes in either case. Each pass still scans a
contiguous edge list. The shuffled timings include copying and shuffling it.

**Alternating scan direction exploits ordered paths.** This schedule scans
the stored edges from first to last on odd passes and last to first on even
passes. On the reverse-ordered negative chain the second pass propagates
distances along the entire chain, and the third confirms convergence. When
the input edge list is shuffled once for all solvers, alternating
needs 10,875 passes. Changing input order also changes the integer solver's DFS
order and raises its median time from 12.022 to 669.679 ms.

**Visiting only changed vertices helps on disordered input.** The frontier
implementation groups outgoing arcs by source and starts with just the source
vertex. Each round revisits the outgoing arcs of vertices whose labels improved
in the previous round. It queues each vertex at most once per round. On the
shuffled-input chain it examined 974,404 edges versus 535,232,512 for
insertion-order sweeps (median counts, including the final cycle check).

### How the comparison was run

The benchmark ran on arm64 macOS with Apple Clang 21 and `-O3 -DNDEBUG`.
Each solver received a fresh, unindexed copy of the same edge list. Timings
include solver-specific preprocessing, dense output, and cycle detection.
Fixture generation and the common input copy precede timing. The runner rotates
execution order, records the graph and shuffle seeds, and checks every distance
against insertion-order Bellman–Ford. A sweep or frontier round counts as one
pass. Every schedule has a cap of `n - 1` relaxation rounds.

The shuffled-input chain preserves the original chain's weights, vertex IDs,
and multiset of edges. The random signed family uses a random directed spanning
tree from vertex zero plus random arcs. A vertex potential gives the edges signed
weights while preserving nonnegative cycle costs. Each family was measured at
512, 2,048, 8,192 and 16,384 vertices. [All 420 measurements (CSV)](results/bellman-ford-schedules.csv)

Run this comparison against the current dense solver with the command below.
Use revision `13715e4` for the archived integer solver.

```sh
./tests/reproduce_cpp_integer.sh --baselines > bellman-ford-schedules.local.csv
```

## Adjacency indexing

The current integer solver packs each edge's source and insertion ID into a
single sort key when both fit in 32 bits on a 64-bit build. Sorting those keys
preserves the order of parallel edges and avoids two edge lookups per comparison.
The full-width comparator handles larger IDs. Both paths use the same index
buffer, take O(m log m) time to index m stored edges, and use O(m) space.

The original and current tables give end-to-end measurements for the same five
graph families. To compare index versions on one machine, run the original-case
command below on revision `3b84318` and on the current revision, and compare the
`seconds` column at matching graph seeds.

## Original comparison with insertion-order Bellman–Ford

The archived experiment used the earlier adjacency index and insertion-order
Bellman–Ford. It measured an 80.8× speedup on the reverse-ordered negative
chain. The following tables retain those measurements for comparison.

### Five graph families at 16,384 vertices

Times are medians in milliseconds. Speedup is Bellman–Ford time divided by
integer solver time, calculated before rounding. A value below 1 favors
Bellman–Ford.

| Graph family | Edges | Bellman–Ford passes | Bellman–Ford (ms) | Integer solver (ms) | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: |
| One negative edge, reverse chain order | 65,536 | 16,383 | 1,028.79 | 14.28 | 72.0× |
| One negative edge, forward chain order | 65,536 | 2 | 0.182 | 14.34 | 0.013× |
| Negative chain, reverse order | 65,536 | 16,383 | 1,133.00 | 14.03 | 80.8× |
| Same negative chain, randomly relabeled | 65,536 | 16,383 | 1,185.42 | 17.31 | 68.5× |
| Bidirectional chain with expensive source edges | 49,148 | 16,383 | 574.42 | 39.33 | 14.6× |

The first two rows use the same weighted graphs. Only the insertion order of
the chain edges changes. A forward sweep propagates exact distances along the
whole chain, and a second sweep lets Bellman–Ford stop. A reverse sweep moves
the exact distances one step farther. The integer solver visits vertices in
reverse DFS finish order, then checks the distance inequalities on every edge.
That check succeeded on all four families in the first four rows.

### When the solver needs weight scaling

The fifth family adds return edges along the chain and expensive direct edges
from the source. DFS visits the far end first. The initial distance check fails,
so the solver scales the weights and recursively merges subproblems. It made
15 ordered merges at 16,384 vertices. Bellman–Ford was faster at 512 vertices.
The integer solver first led at the next measured size, 2,048.

| Vertices | Edges | Bellman–Ford (ms) | Integer solver (ms) | Speedup |
| ---: | ---: | ---: | ---: | ---: |
| 512 | 1,532 | 0.561 | 0.896 | 0.625× |
| 2,048 | 6,140 | 8.94 | 3.96 | 2.25× |
| 8,192 | 24,572 | 144.33 | 18.26 | 7.90× |
| 16,384 | 49,148 | 574.42 | 39.33 | 14.6× |

### Measurement and data

The recorded runs used a C++ Release build with Apple Clang 21 on arm64 macOS.
Each pair ran the two solvers from vertex zero on the same in-memory edge list.
The benchmark varied which solver ran first and timed each dense API call with
a monotonic clock. Times include preprocessing, first-use adjacency indexing
for the integer solver, and dense output. Graph generation preceded timing.
After both calls, the benchmark checked cycle status and every distance.

The CSV contains three paired samples for each of five families at four sizes.
To check a table row, select its `family` and `n`, take the medians of
`bellman_ford_seconds` and `seconds` separately, and multiply each by 1,000
for milliseconds. The bidirectional family is labeled `spoked-chain`.
[Original measurements (60 rows, CSV)](results/cpp-integer.csv)

### Reproduce the original cases

Run this command from the repository root on macOS or Linux with a C++17
compiler. Set `CXX` to select the compiler (the default is `c++`).

```sh
./tests/reproduce_cpp_integer.sh > cpp-integer.local.csv
```

With no arguments the script times the original DFS/scaling path from the
current sources with `-O3 -DNDEBUG`. It checks each result
against Bellman–Ford, and writes the same 60 cases in archive order. The seeds,
graph counts, and solver counters can be compared directly. The two timing
columns depend on the compiler, machine, and system load.
