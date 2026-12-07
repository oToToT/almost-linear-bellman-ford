# Almost-linear Bellman–Ford

A deterministic C++17 library for exact single-source shortest paths on directed
graphs with signed 64-bit edge weights. It detects negative cycles reachable
from the source. With Clang it runs machine-checked code (see below);
otherwise it uses only the C++ standard library.

Both public solvers can certify distances directly from the input edge list
in up to three alternating Bellman–Ford passes. On a DAG whose edges are
grouped by tail in topological order, the first pass establishes the distances
and the second confirms them. The sparse entry takes this path when n ≤ m + 1
and all source-path sums fit in a signed 64-bit integer. Other inputs can
fall back to the verified scaling solver. [Performance measurements and reproduction commands](docs/performance.md)

The adaptive C++ solver uses deterministic padded decompositions. For weights at least −W, W ≥ 1, the adaptive algorithm takes
O(n + (m+1) log²(2+n) log(2+nW)) time on a growing-word RAM. It tries a
short local split and switches to a staged split if a light-shell search
exhausts its allowance. If all paths to each vertex have the same weight
modulo g, a power of two found by a linear scan, the scaling factor drops
to log(2+kW/g) for k reachable vertices. The general bound is a paper
proof with machine-checked components. [Paper](paper/paper.pdf)

## Usage

```cpp
#include <albf/almost_linear.hpp>

int main() {
    albf::DirectedGraph graph(3);
    graph.add_edge(0, 1, -2);
    graph.add_edge(1, 2, 5);

    const auto result = albf::almost_linear_bellman_ford(graph, 0);
    return result.sssp.distance.at(2).value == 3 ? 0 : 1;
}
```

The dense function returns one label per declared vertex. For sparse vertex IDs,
`almost_linear_bellman_ford_sparse(graph, source)` returns reachable labels in
vertex order. Both functions return `SsspStatus::reachable_negative_cycle` with
empty labels for a reachable negative cycle. A finite distance outside the
signed 64-bit range raises `std::overflow_error`.

Clang builds also provide `albf::checked_adaptive_sssp` and
`albf::checked_adaptive_sssp_sparse` in `albf/checked.hpp`. Link the
`albf_checked` target. The adaptive C++ solver proposes IDs of tight edges.
Generated LLVM replays the original edges and computes the public answer.
[Proof of the composed native calls](proof/entry/Hinted_Entry.thy)

## Build and test

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --config Release
(cd build && ctest -C Release --output-on-failure)
```

Link your CMake executable to the `albf` target to use the library.

## Verified solver

When you build with Clang, the two functions above run code that Isabelle
generated from a machine-checked proof. The CMake option `ALBF_VERIFIED`
controls this, and it is on by default for Clang. In that build the `albf`
library contains no other solver code.

The proof covers every input. The theorems `albf_sparse_correct` and
`albf_dense_correct` in `proof/entry/Entry.thy` say that, for any edge list,
vertex count and source, the generated code does one of two things:

- It rejects bad input: a source outside the graph (`std::out_of_range`), an
  edge endpoint outside the graph (`std::invalid_argument`), or 2^50 edges or
  more (`std::length_error`).
- Otherwise it returns the right answer: the exact distances, a reachable
  negative cycle, or `std::overflow_error` when a distance does not fit in a
  signed 64-bit integer.

The dense function also throws `std::length_error` when the distances exist
but there are 2^63 vertices or more, too many to return one label each.

The same theorems bound the number of LLVM instructions of each of the 37 kinds.
For n vertices and m edges the sparse entry gets `solve_total m + 180m + 200`
credits of each kind. When the sparse probe certifies its labels,
`albf_sparse_probe_correct` gives a linear bound of `180m + 200` credits of
each kind plus the final store. This includes topologically ordered DAGs when
n ≤ m + 1 and every source path weight fits in a signed 64-bit integer.
The dense entry gets `solve_total m + 119m + 24n + 100`.
With V = 3(m + 1), the common term is

    solve_total m = 37 · 288725124540000 · V (⌊log₂ V⌋ + 2)² + O(m log m).

The public 64-bit bound is O(n + (m + 1) log²(2 + m)). The constant
288725124540000 includes the maximum of 127 scaling rounds. Counting the
rounds separately, the compact solver spends O(V log²(2 + V)) per scale,
where V is the mass of the compact graph. Scaling runs for at most
bits(W) + bits(k) + 1 rounds, where k is the number of
reachable vertices and W is the magnitude of the most negative weight.

A sharper analysis of the light shells let us reduce the actual search and
merge limits. Both shell searches now use 384L, where L is the ceiling of
the base-two logarithm of the compact mass, with a minimum of one. This
limit suffices throughout the public word width. For a growing word size,
the reconstruction proof bounds work across the recursion tree under a
local cost assumption. The staged constructor still needs a costed LLVM
implementation and integration with scaling. [Shell proof and comparison with Duong's bound](docs/staged-reconstruction.md)

`src/verified.cpp` only passes the edges, vertex count and source to the
generated code, copies the results into the C++ types, and turns error
statuses into the exceptions above.

The hand-written C++ solver uses the same input certificate and shell cap.
Its ball searches reuse a bounded-key radix queue and its final Dijkstra
uses a binary heap for wide keys. The Isabelle theorem covers the generated
LLVM. We check the hand-written implementation by differential testing.
The `albf::reference` namespace in the separate `albf_reference` target
exposes this solver. It reports detailed statistics and is the baseline in tests and
benchmarks. Without Clang, or with `-DALBF_VERIFIED=OFF`, the library runs
this solver instead.

On a signed DAG with 50,000 vertices and 200,000 arcs grouped by topological
tail, the public sparse solver took 0.54 ms, down from 31.11 ms. The same arcs
in their original order took 44.25 ms, compared with 43.66 ms previously.
Both comparisons use medians of five paired trials of the generated solver.
On the ordered DAG the pure C++ sparse entry took 1.29 ms, down from 35.82 ms,
in six trials per configuration.
[Six graph families and benchmark commands](docs/performance.md)

[Paper and derivations](paper/paper.pdf) · [Proof, assumptions and build steps](proof/README.md)
