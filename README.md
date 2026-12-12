# Mikan

Mikan is a deterministic algorithm for exact single-source shortest paths
with negative integer weights. This repository holds its paper, its Isabelle
proofs and a C++17 library for directed graphs with signed 64-bit edge
weights, which detects negative cycles that the source reaches. Built with
Clang, the library runs LLVM code generated from an Isabelle proof of its
correctness and of its running time. That code runs the baseline algorithm of
the paper, with one merge per split. Mikan itself runs in the hand-written
solver `mikan::reference`.

- **Algorithm.** A variant of Duong's deterministic algorithm
  ([arXiv:2609.05590](https://arxiv.org/abs/2609.05590)). It uses bit scaling,
  ball growing, and a merge by rounds of Dial's bucket queue and Bellman–Ford
  sweeps. Each split is merged twice: a thin skin around each piece pays for
  the recursion, and a merge on thicker peels around the cuts (called bands
  in the code and the proofs) lets the merge of the whole piece run few
  rounds. For weights at least −W, W ≥ 1, this takes
  O(n + (m+1) log²n log(nW) / log log n) time on a word RAM, at least a
  factor log log n below Duong's bound for every m. The bound is
  asymptotic: at practical sizes the peels are empty unless a piece has at
  least 46,144 vertices. If all paths to each vertex have the same weight
  modulo g, a power of two found by a linear scan, the scaling factor drops
  to log(2+kW/g) for k reachable vertices. Isabelle checks the general bound
  for a step-counted version on a unit-cost RAM, its comparison with Duong's
  bound, and that every value it stores has O(log(n + m + U)) bits, where U
  is the largest absolute input number.
- **Verified bound.** For 64-bit inputs, the proof bounds the number of LLVM
  instructions that the generated code executes. One scaling round costs
  O(m log² m), with an explicit constant, and there are at most 127 rounds.
- **Fast path.** Up to three Bellman–Ford passes over the input edge list
  certify the distances on many easy inputs. On a DAG whose edges are grouped
  by tail in topological order, the whole call is linear.

[Paper](paper/paper.pdf) · [Proof](proof/README.md) · [Measurements](docs/performance.md)

Section 2 of the paper is an illustrated tour of the algorithm that needs no
background. Sections 6 and 7 present Mikan and prove its bound, Section 8 says
what Isabelle checks and why, and Appendix A tells how we found the algorithm.
Isabelle checks the block search, the merge round bounds and the
tree accounting. An executable HOL version of Mikan has a public correctness
theorem and a Standard ML export. A step-counted version on a unit-cost RAM
starts from the raw edge list and returns the same answer. Isabelle bounds its
steps by O(n + m + (m+1) log²n log(nW) / log log n), with explicit constants
([`proof/ram/Public_RAM.thy`](proof/ram/Public_RAM.thy)), and every value it
stores by 2⁶² (n + m + U + 2)⁴
([`proof/ram/Public_Mag.thy`](proof/ram/Public_Mag.thy)). Two Standard ML
checks, run by the build, show that each step is a constant number of word
operations and that each list can live in one array changed in place. They
are not Isabelle theorems. The [public LLVM refinement](proof/mikan_llvm/Mikan_W.thy)
connects Mikan's step count to LLVM instruction credits. Its
[standalone export](proof/README.md#export-and-run-the-public-band-solver)
uses 1024-bit words for 64-bit inputs. The C++ library still links the
baseline solver.

## Usage

```cpp
#include <mikan/mikan.hpp>

int main() {
    mikan::DirectedGraph graph(3);
    graph.add_edge(0, 1, -2);
    graph.add_edge(1, 2, 5);

    const auto result = mikan::shortest_paths(graph, 0);
    return result.sssp.distance.at(2).value == 3 ? 0 : 1;
}
```

`shortest_paths` returns one label per declared vertex.
`shortest_paths_sparse` returns only the reachable vertices, in increasing
order, so its storage does not depend on the declared vertex count.
Both return `SsspStatus::reachable_negative_cycle` with no labels when the
source reaches a negative cycle.

| Condition | Exception |
|---|---|
| The source is not a vertex | `std::out_of_range` |
| A distance does not fit in a signed 64-bit integer | `std::overflow_error` |
| 2^50 edges or more, or a dense answer with 2^63 vertices or more (verified build only) | `std::length_error` |

Clang builds also provide `mikan::checked_adaptive_sssp` and
`mikan::checked_adaptive_sssp_sparse` in `mikan/checked.hpp`. Link the
`mikan_checked` target. The C++ solver proposes IDs of tight edges.
Generated LLVM replays the original edges and computes the public answer.
[Proof of the composed native calls](proof/entry/Hinted_Entry.thy)

## Build and test

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build
(cd build && ctest --output-on-failure)
```

Link your CMake target to `mikan`. The option `MIKAN_VERIFIED` selects the
generated code. It is on by default for Clang, which is the only compiler that
accepts LLVM IR. With other compilers, or with `-DMIKAN_VERIFIED=OFF`, the
library runs the hand-written C++ solver and needs only the standard library.

## What is verified

[One Isabelle contract](proof/spec/SSSP_Spec.thy) defines the answer for both
interfaces. A sparse result lists reachable vertices once in increasing order.
Looking up a missing vertex gives the same unreachable label as a dense result.

The theorems `mikan_sparse_correct` and `mikan_dense_correct` in
[`proof/entry/Entry.thy`](proof/entry/Entry.thy) have no premises. For every
edge array, vertex count and source, the generated function does one of two
things:

- It rejects bad input: a source or an edge endpoint outside the graph, or
  2^50 edges or more.
- Otherwise it returns the exact distances, a reachable negative cycle, or an
  overflow.

The same theorems bound the number of executed LLVM instructions of each of
the 37 kinds, for n vertices and m edges:

| Entry | Bound for each kind of instruction |
|---|---|
| Sparse | `solve_total m + 180m + 200` |
| Sparse, when the input-order passes certify the distances | `180m + 200` |
| Dense | `solve_total m + 119m + 24n + 100` |

    solve_total m = 37 · 288725124540000 · V (⌊log₂ V⌋ + 2)² + O(m log m),  V = 3(m + 1)

The constant contains the 127 scaling rounds that 64-bit inputs allow. In a
Clang build the `mikan` library contains no other solver code.
`src/verified.cpp` only passes the arrays to the generated code, copies the
results and turns error statuses into exceptions.

The hand-written C++ solver runs Mikan by default and exposes it as
`mikan::reference`. It also contains the local-first adaptive and the
staged constructors of Appendix C of the paper. It is checked against the
generated solver and Bellman–Ford. The end-to-end instruction theorem covers
the generated LLVM solver, which runs the baseline (the proofs call it the
local algorithm).

## Speed

Median times of one sparse call on arm64 macOS:

| Graph | Vertices | Edges | Verified LLVM | C++ |
|---|---:|---:|---:|---:|
| DAG, edges grouped by tail in topological order | 50,000 | 200,000 | 0.54 ms | 1.29 ms |
| Same DAG, original edge order | 50,000 | 200,000 | 44.25 ms | 39.90 ms |
| Random graph with feasible prices | 20,000 | 100,000 | 552.1 ms | 550.7 ms |
| Bidirectional chain with expensive source edges | 262,144 | 786,429 | 689.0 ms | 773.0 ms |

On inputs where insertion-order Bellman–Ford needs many passes, the solver
wins by a factor that grows with the size, 14.6× to 80.8× at 16,384 vertices
in our tests. A Bellman–Ford whose schedule suits the input can still be
faster. [All measurements](docs/performance.md)

## Layout

| Path | Content |
|---|---|
| `include/mikan/` | The public headers. |
| `src/` | The glue to the generated code, the hand-written solver, and Bellman–Ford with the input-order certificate. |
| `proof/` | The Isabelle theories, the generated LLVM IR and the build scripts. |
| `tests/` | Unit and differential tests, and the benchmarks behind the measurements. |
| `paper/` | The paper. `paper/build.sh` rebuilds the PDF with the LaTeX pinned in `flake.nix`. |
| `docs/` | The measurements and their raw data. |
