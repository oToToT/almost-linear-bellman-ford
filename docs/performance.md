# Performance on signed-weight shortest paths

The largest measured speedup was **80.8×** on a 16,384-vertex negative chain.
Edge order accounts for much of the difference on these synthetic graphs.
A separate bidirectional chain forces the integer solver to use recursive
weight scaling and gives a **14.6×** speedup at the same size.

## Five graph families at 16,384 vertices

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

## When the solver needs weight scaling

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

## Measurement and data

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

## Reproduce the measurements

Run this command from the repository root on macOS or Linux with a C++17
compiler. Set `CXX` to select the compiler (the default is `c++`).

```sh
./tests/reproduce_cpp_integer.sh > cpp-integer.local.csv
```

The script builds the current sources with `-O3 -DNDEBUG`, checks each result
against Bellman–Ford, and writes the same 60 cases in archive order. The seeds,
graph counts, and solver counters can be compared directly. The two timing
columns depend on the compiler, machine, and system load.
