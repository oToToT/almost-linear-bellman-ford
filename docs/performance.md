# Measurements

All times are medians on arm64 macOS with Apple Clang 21. Section 9 and
Appendix E of the [paper](../paper/paper.pdf) discuss them. Every benchmark checks its answers
outside the timed region.

## Band constructor

The current C++ solver, in median milliseconds. The C++ columns use six
trials with rotated order, the LLVM column five. Every timed answer matched
the reference. The sections below measured earlier versions.

| Graph | Public C++ | Band | Local split | Forced stages | LLVM |
|---|---:|---:|---:|---:|---:|
| DAG, edges grouped by tail | 1.262 | 1.247 | 1.253 | 1.257 | 0.544 |
| Same DAG, original edge order | 64.199 | 39.016 | 38.747 | 38.996 | 43.126 |
| Spoked chain | 40.595 | 38.319 | 36.200 | 117.857 | 25.640 |
| Random graph with feasible prices | 5.627 | 654.424 | 550.425 | 348.530 | 542.627 |
| Reachable negative cycle | 37.398 | 29.506 | 21.121 | 23.824 | 19.653 |
| Large spoked chain | 855.567 | 808.360 | 757.479 | 2485.996 | 604.837 |

- **Public C++** is the default solver: the band constructor after the FIFO
  certificate. The next three columns skip the certificate.
- **LLVM** is the verified entry. It runs the local decomposition.
- The band constructor never merged a band union. Its counters were the same
  in every trial: 15 and 19 heavy nodes on the two chains, 292 light cuts and
  7 heavy nodes with feasible prices, 4 light cuts and 1 heavy node on the
  negative cycle, and none on the DAGs. No outer merge used more than three
  rounds.
- At these sizes the band constructor is 6 to 40% slower than the local split
  on the four graphs that reach scaling. Its advantage is the worst-case bound.

```sh
for family in ordered dag spoked priced cycle large; do
  for mode in --sample-cpp --sample-band --sample-local --sample-staged --sample; do
    build/benchmark_verified_solver "$mode" "$family"
  done
done
```

## Public sparse solver before the bounded FIFO scan

One call of `mikan::shortest_paths_sparse`, in milliseconds,
including the conversion to sorted sparse output.

| Graph | Vertices | Edges | LLVM before | LLVM now | C++ before | C++ with probe | C++ now |
|---|---:|---:|---:|---:|---:|---:|---:|
| DAG, edges grouped by tail in topological order | 50,000 | 200,000 | 31.11 | 0.54 | 35.82 | 1.28 | 1.29 |
| Same DAG, original edge order | 50,000 | 200,000 | 43.66 | 44.25 | 38.12 | 39.82 | 39.90 |
| Spoked chain | 16,384 | 49,149 | 26.14 | 26.10 | 39.07 | 40.61 | 38.46 |
| Random graph with feasible prices | 20,000 | 100,000 | 555.3 | 552.1 | 580.8 | 578.3 | 550.7 |
| Reachable negative cycle | 20,000 | 80,002 | 21.01 | 20.84 | 21.26 | 22.38 | 21.90 |
| Large spoked chain | 262,144 | 786,429 | 685.2 | 689.0 | 790.5 | 798.4 | 773.0 |

- **LLVM** is the verified code. "Before" is the previous release, with the
  longer shell limit and no input-order certificate in the sparse entry.
- **C++** is the hand-written solver. "Before" has the shorter shell limit,
  "with probe" adds the certificate, and "now" also uses the radix queue for
  ball searches.
- Only the first row is certified by the input-order passes. The other rows
  fall through to scaling.
- The first two rows contain the same weighted edges. A spoked chain is a
  bidirectional chain with expensive edges from the source.
- The LLVM columns use five paired trials with the generated IR at `-O2`. The
  C++ columns use six trials per configuration at `-O3`.

```sh
cmake -S . -B build -DCMAKE_CXX_COMPILER=clang++ -DCMAKE_BUILD_TYPE=Release -DMIKAN_VERIFIED=ON
cmake --build build --target benchmark_verified_solver
for family in ordered dag spoked priced cycle large; do
  build/benchmark_verified_solver --sample "$family"       # verified LLVM
  build/benchmark_verified_solver --sample-cpp "$family"   # hand-written C++
done
```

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

## The input-order certificate in the dense entry

The dense entry tries the input edge list in forward, reverse and forward
order when the vertex count is at most the edge count plus one. A pass that
changes no label certifies the distances. Times are median milliseconds per
dense solve at 16,384 vertices, including the passes that fail.

| Graph family | Without certificate | With certificate | Runs certified |
|---|---:|---:|---:|
| Directed grid (held out) | 4.831 | 0.217 | 6/6 |
| Shuffled tree (held out) | 4.808 | 4.757 | 0/6 |
| One negative edge, reverse chain order | 12.367 | 0.156 | 6/6 |
| One negative edge, forward chain order | 11.954 | 0.123 | 6/6 |
| Negative chain, reverse order | 11.538 | 0.238 | 6/6 |
| Same chain, randomly relabeled vertices | 14.907 | 0.243 | 6/6 |
| Bidirectional chain with expensive source edges | 38.522 | 0.113 | 6/6 |
| Negative chain, shuffled input edges | 653.822 | 653.933 | 0/6 |
| Random signed graph, shuffled input edges | 560.288 | 560.308 | 0/6 |

The number of passes was fixed before the two held-out families were
measured. Each of three seeds runs twice per method, in both orders.
[All 108 measurements](results/alternating-probe.csv)

```sh
./tests/reproduce_cpp_integer.sh --probe > alternating-probe.local.csv
```

## Bellman–Ford schedules

Before the certificate existed (revision `13715e4`), the fastest
Bellman–Ford schedule beat the solver on all seven families at 16,384
vertices. This comparison led to the certificate. Times are medians of three
samples, in milliseconds.

| Graph family | Solver | Insertion order | Shuffled | Alternating | Frontier |
|---|---:|---:|---:|---:|---:|
| One negative edge, reverse chain order | 12.575 | 1,032.534 | 538.567 | **0.216** | 3.679 |
| One negative edge, forward chain order | 11.988 | **0.181** | 537.328 | 0.195 | 3.581 |
| Negative chain, reverse order | 12.022 | 1,181.991 | 603.994 | **0.372** | 4.776 |
| Same chain, randomly relabeled vertices | 15.008 | 1,271.364 | 635.591 | **0.390** | 5.059 |
| Bidirectional chain with expensive source edges | 39.268 | 536.369 | 585.890 | **0.154** | 343.726 |
| Same negative chain, shuffled input edges | 669.679 | 642.224 | 625.300 | 1,274.370 | **6.407** |
| Random signed graph, shuffled input edges | 566.273 | 2.677 | 2.844 | 3.128 | **1.316** |

- **Shuffled** permutes the edge list once and reuses it for every pass.
- **Alternating** scans the list forward on odd passes and backward on even
  ones.
- **Frontier** groups edges by tail and revisits only the vertices whose
  labels improved in the previous round.

Each solver gets a fresh copy of the same edge list, and every schedule stops
after `n - 1` rounds. Each family was measured at 512, 2,048, 8,192 and 16,384
vertices. [All 420 measurements](results/bellman-ford-schedules.csv)

```sh
./tests/reproduce_cpp_integer.sh --baselines > bellman-ford-schedules.local.csv
```

## Insertion-order Bellman–Ford

The first comparison, with an earlier version of the solver, at 16,384
vertices. Speedup is the Bellman–Ford time divided by the solver's time.

| Graph family | Edges | Bellman–Ford passes | Bellman–Ford (ms) | Solver (ms) | Speedup |
|---|---:|---:|---:|---:|---:|
| One negative edge, reverse chain order | 65,536 | 16,383 | 1,028.79 | 14.28 | 72.0× |
| One negative edge, forward chain order | 65,536 | 2 | 0.182 | 14.34 | 0.013× |
| Negative chain, reverse order | 65,536 | 16,383 | 1,133.00 | 14.03 | 80.8× |
| Same negative chain, randomly relabeled | 65,536 | 16,383 | 1,185.42 | 17.31 | 68.5× |
| Bidirectional chain with expensive source edges | 49,148 | 16,383 | 574.42 | 39.33 | 14.6× |

On the first four families the solver finishes after its relaxation in
depth-first order, without scaling. The fifth needs scaling and 15 merges.
There Bellman–Ford wins at 512 vertices and loses from 2,048 on:

| Vertices | Edges | Bellman–Ford (ms) | Solver (ms) | Speedup |
|---:|---:|---:|---:|---:|
| 512 | 1,532 | 0.561 | 0.896 | 0.625× |
| 2,048 | 6,140 | 8.94 | 3.96 | 2.25× |
| 8,192 | 24,572 | 144.33 | 18.26 | 7.90× |
| 16,384 | 49,148 | 574.42 | 39.33 | 14.6× |

[All 60 measurements](results/cpp-integer.csv)

```sh
./tests/reproduce_cpp_integer.sh > cpp-integer.local.csv
```

## Component experiments

Two targets reproduce the component experiments of the paper.

```sh
cmake --build build --target benchmark_staged_queue benchmark_staged_merge
build/benchmark_staged_queue   # ball search: binary heap against the radix queue
build/benchmark_staged_merge   # one merge at width 1 against merges at widths 64 and 1
```

Ball search on 65,536 vertices and 393,216 edges, binary heap / radix queue,
in milliseconds: 5.65 / 3.16 for weights below 4, 8.58 / 5.28 below 256 and
9.99 / 6.63 below 32,768.

Reconstruction from cuts on 32,768 vertices, flat / staged, in milliseconds:

| Graph | Edges | 2 pieces | 8 pieces | 64 pieces |
|---|---:|---:|---:|---:|
| DAG | 32,767 | 1.37 / 1.68 | 2.76 / 2.47 | 20.30 / 13.17 |
| DAG with shortcuts | 278,392 | 5.54 / 5.91 | 8.60 / 6.78 | 42.65 / 19.93 |
| Cyclic | 65,534 | 2.08 / 2.69 | 4.18 / 3.89 | 25.28 / 17.36 |
| Cyclic with shortcuts | 311,159 | 6.58 / 7.19 | 10.04 / 8.34 | 50.57 / 21.02 |

Both component experiments ran while a proof build was running.
