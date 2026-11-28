# Almost-linear Bellman–Ford

A deterministic C++17 library for exact single-source shortest paths on directed
graphs with signed 64-bit edge weights. It detects negative cycles reachable
from the source and uses only the C++ standard library.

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

## Verified core (in progress)

`proof/` holds Isabelle-LLVM with Time proofs that will show the solver returns
exact shortest paths with signed 64-bit weights in almost-linear time. Each proof
generates the LLVM code it is about, and with Clang the build compiles that code
and tests it against the C++. The first verified piece is the `bits` helper.
[Plan, trusted base and build steps](proof/README.md)
