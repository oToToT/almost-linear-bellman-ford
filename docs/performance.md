# Performance on signed-weight shortest paths

## Deterministic adaptive C++ solver

Six paired trials per family, alternating configuration order. Each timed sparse answer matched the generated entry. The constructor comparison disables the FIFO certificate in both configurations. The FIFO comparison uses the default short split in both configurations and ran during an Isabelle build. Compare within each pair. All times are median milliseconds.

| Family | Short split | Forced stages | FIFO off | FIFO on |
|---|---:|---:|---:|---:|
| Ordered DAG | 1.328 | 1.290 | 1.479 | 1.466 |
| Original-order DAG | 39.722 | 40.157 | 53.292 | 88.005 |
| Spoked chain | 38.399 | 121.016 | 50.523 | 54.175 |
| Feasible prices | 554.720 | 351.373 | 698.380 | 6.685 |
| Negative cycle | 21.785 | 24.867 | 22.169 | 30.632 |
| Large spoked chain | 775.086 | 2575.161 | 1750.731 | 1841.178 |

Use `--sample-local`, `--sample-staged` and `--sample-cpp` for the short split alone, the forced first peeling stage, and the public C++ solver with FIFO. On 16,384 vertices the `lattice` and `lattice-odd` inputs differ only in the weight of a positive self-loop. Six paired `--sample-local` trials took 6.19 and 37.68 ms, using zero and seventeen scaling rounds respectively. Section 7 of the paper also reports the five-trial SPFA and Duong comparisons on dense output.

## Public sparse solver

The table compares the previous and current generated LLVM behind
`albf::almost_linear_bellman_ford_sparse`. Both builds use the same C++ API
and benchmark driver. The current code uses the shorter shell limit and can
certify distances on the input edge list before building the compact graph.

| Graph | Vertices | Edges | Previous verified (ms) | Current verified (ms) |
|---|---:|---:|---:|---:|
| Signed DAG, edges grouped by topological tail | 50,000 | 200,000 | 31.11 | 0.54 |
| Same DAG, original edge order | 50,000 | 200,000 | 43.66 | 44.25 |
| Spoked chain | 16,384 | 49,149 | 26.14 | 26.10 |
| Random graph with feasible prices | 20,000 | 100,000 | 555.3 | 552.1 |
| Reachable negative cycle | 20,000 | 80,002 | 21.01 | 20.84 |
| Large spoked chain | 262,144 | 786,429 | 685.2 | 689.0 |

The first two rows use exactly the same weighted arcs and source. Grouping
the arcs happens outside the timed call. The probe certifies the first row.
The other five rows exercise the fallback. Each value is the median of five
paired trials on arm64 macOS with Apple Clang 21. The generated LLVM is
compiled at `-O2`. Execution order alternates by pair. Each process warms
up once, times one public call including output conversion, and compares
both results with the C++ implementation outside the timed region.

```sh
cmake -S . -B build -DCMAKE_CXX_COMPILER=clang++ -DCMAKE_BUILD_TYPE=Release -DALBF_VERIFIED=ON
cmake --build build --target benchmark_verified_solver
for family in ordered dag spoked priced cycle large; do
  build/benchmark_verified_solver --sample "$family"
done
```

## Pure C++ sparse solver

The signed 64-bit C++ implementation uses the same input-order certificate
and shell limit as the generated solver. A reusable monotone radix queue
handles bounded ball-search keys. The final wide-key Dijkstra uses a binary heap.

| Graph | Vertices | Edges | Previous C++ (ms) | Probe + binary heap (ms) | Probe + radix queue (ms) |
|---|---:|---:|---:|---:|---:|
| DAG, by tail | 50,000 | 200,000 | 35.82 | 1.28 | 1.29 |
| Same DAG, input order | 50,000 | 200,000 | 38.12 | 39.82 | 39.90 |
| Spoked chain | 16,384 | 49,149 | 39.07 | 40.61 | 38.46 |
| Feasible prices | 20,000 | 100,000 | 580.8 | 578.3 | 550.7 |
| Negative cycle | 20,000 | 80,002 | 21.26 | 22.38 | 21.90 |
| Large spoked chain | 262,144 | 786,429 | 790.5 | 798.4 | 773.0 |

The first column of times uses the shortened shell cap and enters compaction
directly. The middle column adds the sparse probe. The last column uses the
shipping C++ implementation. Each value is a median of six trials on arm64
macOS with Apple Clang 21 at `-O3`. Each ordering of the three builds was
run once per graph. Each process verified its warmup and timed result against
the generated solver. The warmup can build the graph's lazy edge index.

To time the current C++ implementation with the verified build above, use
`build/benchmark_verified_solver --sample-cpp ordered`, substituting any of
the six family names listed above. Building with `-DALBF_VERIFIED=OFF`
selects this C++ implementation for the public API.

## Sparse input index construction and lookup

Both implementations indexed the same 131,072 input edges. Each test then
requested 16,384 outgoing rows and compared every returned edge ID in order.
The first workload uses consecutive vertex IDs. The second uses unsigned
64-bit IDs distributed across a vertex universe of size `SIZE_MAX`.

| Original IDs | Build C++ | Build LLVM | Query all rows C++ | Query all rows LLVM |
|---|---:|---:|---:|---:|
| Consecutive | 2.028 ms | 5.500 ms | 0.288 ms | 0.655 ms |
| Full-width | 7.330 ms | 5.594 ms | 0.319 ms | 1.022 ms |

The C++ index packs small keys into 64 bits and stores a range per distinct
tail. The generated index sorts 128-bit keys for both workloads and uses two
binary searches per query. Times are medians of 11 pairs after two warmups,
alternating execution order, on arm64 macOS with Apple Clang 21 at `-O2`.
Construction includes the index allocations. Query time covers finding and
storing the ranges. Validation and deallocation occur afterward.

```sh
cmake -S . -B build -DCMAKE_CXX_COMPILER=clang++ -DALBF_VERIFIED=ON
cmake --build build --target albf_verified
clang++ -std=c++17 -O2 -DNDEBUG -Iinclude tests/benchmark_sparse_index.cpp \
  build/libalbf_verified.a -o build/benchmark_sparse_index
build/benchmark_sparse_index
```

## Generated LLVM probe versus the C++ probe

Both implementations read the same original edge array of a 128 × 128 directed
grid with 32,512 edges. Rightward edges weigh −1 and downward edges weigh 2.
The timed call includes allocation and the sweeps. Each implementation returns
its own dense representation. Result checking and deallocation occur afterward.
These are medians of 31 paired calls after four warmups, alternating which
implementation ran first, on arm64 macOS with Apple Clang 21 at `-O2`.

| Input order | Probe decision | C++ probe | Generated LLVM probe |
|---|---|---:|---:|
| Forward | Distances | 342.1 µs | 242.8 µs |
| Reverse | Distances | 267.0 µs | 183.9 µs |
| Shuffled | Fallback | 154.6 µs | 106.2 µs |

A separate 16,384-vertex spoked chain with 49,149 edges forces both the
input probe and the compact ordered scan to fall back. Each timing includes
allocations and starts with the original edges. Times are medians of 11
calls. Each LLVM measurement has two warmups and the full C++ solve has one.

| Timed call | Result checked after timing | Median |
|---|---|---:|
| Generated `albf_prepare_dfs` | Both indexes and DFS, with every discovery and finish position checked | 3.82 ms |
| Generated `albf_prepare_graph` | Indexes, DFS and 49,148 compact edges, including the minimum weight of the parallel pair | 4.66 ms |
| Full C++ solver | Every distance, after 17 scaling rounds and 15 recursive merges | 39.48 ms |

The generated preprocessing calls end before scaling. The public sparse solver table above includes the complete call on the same spoked chain.

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_COMPILER=clang++ -DALBF_VERIFIED=ON
cmake --build build --target benchmark_verified_probe
build/benchmark_verified_probe
```

## Generated merge closure

Both implementations seed the keys of 65,536 child copies, process 262,147
buckets and project the resulting keys back to the parent labels. They read
the same packed input rows. The C++ reference uses the merge’s vector of
bucket stacks. The generated routine uses an array of bucket heads and
preallocated nodes. The timer includes their internal workspace, and the
benchmark checks every output label after each call. These are medians of
21 paired calls after three warmups, alternating call order, on arm64 macOS
with Apple Clang at `-O2`.

| Copy graph | Arcs | C++ reference | Generated LLVM |
|---|---:|---:|---:|
| Zero-weight chain | 65,535 | 1.249 ms | 0.672 ms |
| Chain with forward shortcuts and repeated decreases | 196,602 | 0.863 ms | 0.871 ms |

The shortcuts have lengths 3 and 7. They enqueue a copy at higher levels
before the zero-weight path reaches it. The later pops exercise the stale
entry check. Both timings begin with the copy graph already constructed.

The same benchmark also times the complete merge loop from zero parent
labels on a 65,536-vertex chain. Each physical edge weighs −1. Each child
contains a contiguous block of the chain, with child labels decreasing by
one along its edges. With one child, closure reaches every parent in the
first round. With eight children, each physical sweep carries the improved
labels across one more block boundary. Both implementations start with packed
arrays, allocate their workspaces inside the timed call, and check every
returned parent label against its expected value after timing.

| Children | Physical edges | C++ reference | Generated `albf_merge_prepared` |
|---:|---:|---:|---:|
| 1 | 65,535 | 1.268 ms | 0.494 ms |
| 8 | 65,535 | 5.105 ms | 3.458 ms |

These are medians of 21 paired calls after three warmups, alternating call
order on arm64 macOS with Apple Clang 21 at `-O2`. The C++ reference uses
the bucket stacks, synchronous sweep, floor tests and convergence check from
the merge loop. Constructing child pieces and copy edges precedes both timers.

A second comparison begins with solved children, a parent index and the
same physical edges. Both implementations now build the parent mappings
and copy graph inside the timed call. The C++ reference constructs vectors
of arcs per copy and uses them directly in the bucket pass. The generated
`albf_merge_children` allocates packed rows and returns the parent zero
level with its labels. The generated call takes ownership of the physical
edge array and frees it during timing. Providing the input array precedes
timing for both implementations. The benchmark checks all parent labels
and uses the same alternating order and 21 paired samples.

| Solved children | Physical edges | C++ reference | Generated `albf_merge_children` |
|---:|---:|---:|---:|
| 1 | 65,535 | 2.824 ms | 1.010 ms |
| 8 | 65,535 | 6.912 ms | 3.842 ms |

Starting both timers from the global forward adjacency arrays also measures
rebuilding the parent index and extracting internal edges. The first two
cases use 65,536 vertices in path order with 65,535 internal edges. The
third uses the same path on shuffled even IDs in a 131,072-vertex graph.
Each parent vertex also has one edge to an excluded odd ID.
The C++ reference appends the selected edges in one pass. Generated LLVM
counts them and fills an exactly sized buffer in a second pass. Both then
build the copy graph and compute the parent labels. Every label is checked.
These are medians of 21 paired calls after three warmups.

| Parent vertices | Solved children | C++ reference | Generated `albf_merge_region` |
|---|---:|---:|---:|
| Path order | 1 | 2.898 ms | 1.172 ms |
| Path order | 8 | 7.157 ms | 3.992 ms |
| Shuffled IDs with outgoing boundary edges | 8 | 7.510 ms | 4.393 ms |

The preliminary relaxation benchmark starts from global adjacency on a
65,536-vertex path with edge weights of −1. Both implementations rebuild
the region index, allocate labels and make two passes. The C++ reference
scans the adjacency rows in place. Generated LLVM gathers the internal
edges before relaxing them. In vertex order, the forward path reaches its
final labels in the first pass. The reverse path still changes in the
second pass and requests a split. The benchmark checks both decisions and
every label on the solved path outside the timer.

| Edge direction | Decision | C++ reference | Generated `albf_region_scan` |
|---|---|---:|---:|
| Forward | Solved | 0.488 ms | 0.607 ms |
| Reverse | Split | 0.612 ms | 0.421 ms |

These are medians of 21 paired calls after three warmups on arm64 macOS
at `-O2`, alternating execution order. The timings end when this phase
returns its decision, before any recursive split.

The benchmark also times preparation of the parent indices, potential offsets
and colour-ordered rows from separately stored child solutions. The parent
has 65,536 vertices. The first case assigns each vertex to one child. In the
second, each vertex belongs to two of 32 overlapping children. The C++
reference builds the original per-parent vectors. The generated routine
returns packed rows. Both timers include allocating those outputs, and the
benchmark checks every copy, offset and row entry afterward.

| Children | Copies | C++ reference | Generated `albf_prepare_copies` |
|---:|---:|---:|---:|
| 1 | 65,536 | 0.564 ms | 0.372 ms |
| 32 | 131,072 | 1.336 ms | 0.632 ms |

These medians use the same 21 paired calls and three warmups. The parent
index and the child solutions are inputs to both routines.

The copy-edge benchmark starts from packed parent rows and 131,068 physical
edges on 65,536 parents. Each parent has an edge to the next parent of
weight −1 and an edge three positions ahead of weight 2 wherever the
destination exists. Every child contains the entire chain. The C++ reference
uses the original single traversal with a vector of arcs per copy. The
generated `albf_pack_links` runs both traversals, computes prefix sums and
allocates the packed output inside one call. Every row size, destination and arc length is checked after
timing. The table gives medians of 21 paired calls after three warmups on
arm64 macOS at `-O2`.

| Copies per parent | Output arcs | C++ reference | Generated `albf_pack_links` |
|---:|---:|---:|---:|
| 1 | 131,068 | 1.221 ms | 0.574 ms |
| 2 | 262,136 | 2.268 ms | 0.973 ms |

```sh
cmake --build build --target albf_verified
clang++ -std=c++17 -O2 -DNDEBUG -Iproof/generated tests/benchmark_bucket_closure.cpp \
  build/libalbf_verified.a -o build/benchmark_bucket_closure
build/benchmark_bucket_closure
```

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
The verified sparse entry now uses the same scans under this size condition and packs the reached labels in ascending vertex order. Both entries use reachable-vertex indexing when the scans cannot certify the answer.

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
