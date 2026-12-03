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

Built with Clang (CMake option `ALBF_VERIFIED`, on by default for Clang), the
two entry points above run LLVM code that Isabelle generates and proves
correct; `albf::reference` keeps the hand-written C++ implementation, which
also reports detailed statistics. For an edge list with fewer than 2^50 edges
and a valid source, the theorem `albf_solve_into_correct` states that the
generated code returns the reachable
vertices in increasing order with their exact distances, or reports a reachable
negative cycle or a distance outside int64. `albf_solve_credits` bounds the
number of LLVM operations by O(m log m) for the preparation plus a constant
times V (log V + 2)² (log(log V + 2) + 2) with V = 3(m + 1). The constant is
very loose (about 10¹⁶): the bound is a theorem about the cost model, not a
prediction. The dense entry point adds the verified dense probe and, after a
fallback, the verified `albf_dense_fill`, which turns the sorted labels into
one entry per declared vertex (`proof/top/Dense_Out.thy`). The unverified
glue in `src/verified.cpp` only checks the input sizes, passes arrays between
the generated functions, and copies them into the C++ result types.

Median times of the sparse entry point against `albf::reference`
(`tests/benchmark_verified_solver.cpp`, release build, Apple M-series):

| Graph | Edges | C++ reference | Verified |
|---|---:|---:|---:|
| Spoked chain (scaling) | 49,149 | 37.2 ms | 25.7 ms |
| Random, feasible prices | 500,000 | 3,734 ms | 3,397 ms |
| Random DAG, negative weights | 200,000 | 37.9 ms | 43.3 ms |
| Reachable negative cycle | 80,002 | 20.2 ms | 19.5 ms |

[Proof, assumptions and build steps](proof/README.md)
