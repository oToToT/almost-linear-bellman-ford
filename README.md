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

Isabelle proves the dense and sparse solver models return the public
shortest-path result from the original edge list. The proof includes reachable
negative cycles, signed 64-bit overflow, and sorted sparse output. The
running-time analysis covers all scaling rounds. Its per-call cost argument
is given at source level. The generated dense probe reads the original edge
list and returns certified shortest distances whenever a pass stabilizes.
Other inputs still require the fallback solver. Its generated preprocessing
entry point builds the sparse indexes, finds the reachable vertices in DFS
discovery and finish order, and coalesces parallel edges at their minimum
signed weight. Isabelle bounds this work by O((m + 1) log(m + 2)) for m
input edges. Clang builds these routines alongside verified kernels for
bit length, the ordered scan, Dijkstra, budgeted ball search, compact adjacency
construction, and merge copy rows and cursor selection. A generated builder
turns separately stored child solutions into parent indices, potential offsets
and colour-ordered copy rows. Given solved children, a parent index and the
physical edges of a region, `albf_merge_children` builds the packed copy
graph and runs the merge in one generated call. Isabelle proves the returned
parent labels or negative-cycle decision and bounds the work from those
inputs through the final store. A second entry point, `albf_merge_region`,
starts from the global adjacency arrays, a list of parent vertices, and
solved children. It rebuilds the parent index and gathers the region's
edges in time linear in the vertex count plus their outgoing degrees.
The generated `albf_region_scan` also handles the preliminary passes of a
recursive call. It returns feasible labels, a negative-cycle decision, or
a request to split the region, with a linear work bound from global adjacency.
The generated `albf_light_trial` then handles one side at one budget. Its
proof covers epoch renewal, the ball search, the decision and the returned
vertex prefixes, with an amortized bound in the budget and piece mass.
[Proof, assumptions and build steps](proof/README.md)
