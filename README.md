# Almost-linear Bellman–Ford

A deterministic C++17 library for exact single-source shortest paths on directed
graphs with signed 64-bit edge weights. It detects negative cycles reachable
from the source. With Clang it runs machine-checked code (see below);
otherwise it uses only the C++ standard library.

The dense solver tries up to three alternating Bellman–Ford passes before
weight scaling. On a held-out directed grid with 16,384 vertices, this reduced
median solve time from **4.83 ms to 0.217 ms**. On a shuffled tree the check
fell back and both versions took about **4.8 ms**. [Performance report and reproduction commands](docs/performance.md)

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

The same theorems bound the running time by counting LLVM instructions. On a
graph with n vertices and m edges, either function executes at most

    solve_total m + 119m + 24n + 100

instructions of each of the 37 kinds, where, with V = 3(m + 1),

    solve_total m = 37 · 288725124540000 · V (⌊log₂ V⌋ + 2)² (⌊log₂(⌊log₂ V⌋ + 2)⌋ + 2) + O(m log m).

So the running time is O(n + m log² m log log m · log(mW)), where W is the
largest absolute value of a negative weight. The log(mW) factor counts the
scaling rounds: the solver runs bits(W) + bits(k) + 1 of them, where k is the
number of reachable vertices. With 64-bit weights and fewer than 2^50 edges
that is at most 127, and the constant 288725124540000 contains this 127. The
constant, about 10¹⁶, is far too loose to predict run times. The bound only
shows how the cost grows.

`src/verified.cpp` only passes the edges, vertex count and source to the
generated code, copies the results into the C++ types, and turns error
statuses into the exceptions above.

The hand-written C++ solver is not verified. It is `albf::reference`, in the
separate `albf_reference` target. It is the readable version of the
algorithm, reports detailed statistics, and is the baseline in tests and
benchmarks. Without Clang, or with `-DALBF_VERIFIED=OFF`, the library runs
this solver instead.

Median times of the sparse function, verified code against `albf::reference`
(`tests/benchmark_verified_solver.cpp`, release build, Apple M-series). The
dense function shows the same ratios.

| Graph | Edges | C++ reference | Verified |
|---|---:|---:|---:|
| Spoked chain (scaling) | 49,149 | 37.4 ms | 26.0 ms |
| Random, feasible prices | 500,000 | 3,783 ms | 3,420 ms |
| Random DAG, negative weights | 200,000 | 37.9 ms | 43.7 ms |
| Reachable negative cycle | 80,002 | 20.2 ms | 19.6 ms |

[Proof, assumptions and build steps](proof/README.md)
