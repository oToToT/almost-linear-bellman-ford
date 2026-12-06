# Verified core

This directory holds Isabelle proofs that the shortest-path solver in the
`albf` library is correct and runs in almost-linear time. Isabelle-LLVM with
Time generates the solver's code from the proofs and writes it to
`generated/albf_entry.ll`. When the library is built with Clang, its public
functions run that code.

## What is proved

[`entry/Entry.thy`](entry/Entry.thy) ends with two theorems,
`albf_sparse_correct` and `albf_dense_correct`. Each one is a Hoare triple
about a generated function, `albf_sparse` or `albf_dense`. Neither theorem has
a premise, so both hold for every edge array, vertex count and source.

Each function checks its input first. If a check fails, it returns one of
these statuses and no labels:

| Status | Failed check |
|---|---|
| 3 | The source is not a vertex. |
| 4 | An edge endpoint is not a vertex. |
| 5 | There are 2^50 edges or more. |

Otherwise it returns the answer that the contract in
[`spec/SSSP_Spec.thy`](spec/SSSP_Spec.thy) requires:

| Status | Answer |
|---|---|
| 0 | The distances. `albf_sparse` returns the reachable vertices in increasing order, each with its distance. `albf_dense` returns one label per vertex. |
| 1 | The source reaches a negative cycle. |
| 2 | Some shortest distance does not fit in a signed 64-bit integer. |
| 6 | `albf_dense` only: the distances exist, but there are 2^63 vertices or more, too many to return. |

If the source reaches a negative cycle, the answer is 1 even when a distance
would also overflow. A failed allocation aborts the process, so it can never
produce a wrong answer.

## Running time

Isabelle-LLVM with Time charges every LLVM instruction one credit of its own
kind. There are 37 kinds, and allocating n elements costs n. The precondition
of each theorem hands the function a fixed number of credits of every kind,
and the run cannot spend more. For m edges and n vertices:

- `albf_sparse` gets `solve_total m + 20m + 50` credits of each kind.
- `albf_dense` gets `solve_total m + 119m + 24n + 100` credits of each kind.

`solve_total m` (in `Entry.thy`) is O(m log m) for preparing the graph, plus
`37 · 288725124540000 · almost_linear (3(m + 1))`, plus smaller terms. Here
`almost_linear V = V (⌊log V⌋ + 2)² (⌊log (⌊log V⌋ + 2)⌋ + 2)`. The constant
contains a factor 127, the most scaling rounds the input limits allow (see
below). Counting the rounds instead, the cost is O(m log² m log log m ·
log(mW)), where W is the largest absolute value of a negative weight, plus
O(n) for the dense answer. The constant is very loose. The bound says how the
cost grows with m, not how long a run takes.

## How the proof works

The solver works in four steps. The proof first writes each step as a plain
HOL function in `math/` and proves it correct and fast there. It then writes
the step again as an imperative program and refines it to LLVM. That theorem
says the program returns what the HOL function returns, within a stated number
of credits.

1. **Keep the reachable part.** A depth-first search from the source finds the
   k reachable vertices and numbers them 0 to k − 1. Between any two of them,
   only the cheapest edge is kept. This changes no distance and keeps every
   negative cycle that the source reaches, including self-loops.
   ([DFS](math/DFS_Model.thy), [compaction](math/Reachable_Compaction.thy),
   [parallel edges](math/Input_Graph.thy), [graph arrays](math/Solver.thy))
2. **Try a cheap check.** `albf_dense` first runs up to three Bellman–Ford
   passes over the input edges, in alternating order. If a pass changes
   nothing, the labels are exact: each label is the weight of some walk from
   the source, and no edge can lower it. If all three passes change something,
   or a sum leaves the 64-bit range, the full solver runs. The solver itself
   starts with one pass over the compact graph in depth-first order, which
   settles every graph whose reachable cycles have no negative edges.
   ([dense probe](math/Dense_Probe.thy), [ordered scan](math/Scan_Model.thy))
3. **Scale.** Each scaling round either finds a negative cycle or computes
   prices that make every edge cost of that round nonnegative. A recursion
   computes the prices: it splits the graph into pieces with ball searches,
   solves the pieces, and merges their answers.
   ([scaling](math/Scaling_Model.thy), [split](math/Split_Model.thy),
   [merge](math/Merge_Model.thy), [recursion](math/Potential_Model.thy))
4. **Recover the distances.** With the final prices every edge cost is
   nonnegative, so Dijkstra's algorithm finds shortest paths. Removing the
   prices leaves each path's weight times a scale factor, plus 2 per edge. A
   shortest simple path has fewer than k edges and the factor is above 2k, so
   rounding down after dividing by the factor gives the exact distance, even a
   negative one. A checked conversion to int64 reports overflow.
   ([Dijkstra](math/Dijkstra_Model.thy), [compact solver](math/Compact_Solver.thy),
   [sparse answer](math/Sparse_Solver.thy))

The cost bound has four parts. Sorting the edges and the depth-first search
cost O(m log m) ([DFS work](math/DFS_Work.thy)). A split charges each ball
search to the core it finally accepts. Its budgets add up to a constant times
that core, and the accepted cores of one side do not overlap, so a split of a
piece of size x costs O(x log x) ([ball budgets](math/Ball_Budget.thy),
[center search](math/Center_Budget.thy), [whole split](math/Split_Budget.thy)).
A merge round costs time linear in the sizes of the piece and its children
([merge work](math/Merge_Closure_Work.thy)). Summed over the recursion, one
scale costs O(V log² V log log V) for a compact graph of size V
([recursion](math/Recursion_Cost.thy)). There are bits(W) + bits(k) + 1
scales for k reachable vertices. With 64-bit weights and k < 2^62 that is at
most 127 (`scales_le` in [scaling](math/Scaling_Model.thy)), and
`scaling_work` in [the scaling loop](top/Scaling_Prog.thy) multiplies by this
127.

The proofs use the input limits in one more place. The proof that the shell
search never runs out of shells (`lsearch_not_fail` in
[shells](math/Shell_Model.thy)) assumes that the compact graph's volume is at
most 2^64. Both uses hold for every input the entry functions accept, but a
bound for larger inputs would need new proofs.

## Where to find things

| Directory | Session | What it holds |
|---|---|---|
| `spec/` | `ALBF_Spec` | The contract, in plain HOL. |
| `math/` | `ALBF_Math` | The algorithm as HOL functions, with its correctness and cost proofs. |
| `thys/` | `ALBF_Verified` | The building blocks in LLVM: edge index, DFS, heaps, Dijkstra, ball search, merge and the dense probe. |
| `solver/` | `ALBF_Solver` | The split of a piece and the recursion, in LLVM. |
| `top/` | `ALBF_Top` | The scaling loop, the solver on the compact graph with its total cost (`albf_solve_credits`), and the dense output. |
| `entry/` | `ALBF_Entry` | The input checks, the two entry theorems and the export. |
| `generated/` | | The LLVM IR that the build writes. |
| `graph_library/` | `ALBF_Graph_Library` | The contract compared with the Isabelle Graph Library, in a separate Isabelle2025-2 build. |

Only `generated/albf_entry.ll` goes into the `albf` library. The other files
in `generated/` export single building blocks, which
`tests/verified_test.cpp` tests from C++.

## What you have to trust

1. [`spec/SSSP_Spec.thy`](spec/SSSP_Spec.thy), the contract. It imports only
   `Main`. The entry theorems also use `check_status` and the result encodings
   in `entry/Entry.thy`, so read those too.
   [`graph_library/Library_Agreement.thy`](graph_library/Library_Agreement.thy)
   shows that the contract's negative cycles, reachable vertices and distances
   are those of the [Isabelle Graph Library](https://github.com/mabdula/Isabelle-Graph-Library)'s
   Bellman–Ford, so you can also read the contract through that library's definitions.
2. Isabelle2022 and its kernel.
3. Isabelle-LLVM's semantics of LLVM, its code generator and its cost model.
4. Clang. The generator writes an x86-64 target triple and data layout, and
   Clang replaces them with the host's (`--target`).
5. `src/verified.cpp`. It passes `graph.edges()`, its length, the vertex count
   and the source to the generated code and copies the result arrays.
   `static_assert`s check its structs against the LLVM types.
6. The framework's `third_party/isabelle_llvm_time/src/lib_isabelle_llvm.c`,
   which allocates and frees memory. It aborts the process when an allocation
   fails.

The hand-written C++ solver, `albf::reference` (the `albf_reference` target),
is not verified. It is the readable version of the algorithm and the baseline
in tests and benchmarks. A Clang build of `albf` does not contain it.

## Build

You need macOS on Apple silicon, git, Clang and nix with flakes.

```sh
proof/setup.sh     # pinned Isabelle2022, AFP and native helpers in .tools/ (about 2 GB)
proof/build.sh     # check every session and rewrite generated/
git diff --exit-code proof/generated
proof/isabelle.sh jedit   # interactive, with the same settings
```

Everything goes into the gitignored `.tools/`, except the nix store path for
veriT. The first build also builds the framework and its AFP dependencies, so
it takes much longer than later ones.

The Graph Library needs Isabelle2025-2, so the comparison with it has its own
toolchain and build, which read the same `spec/SSSP_Spec.thy`:

```sh
proof/graph_library/setup.sh   # pinned Isabelle2025-2, AFP and the library in .tools/ (about 6 GB)
proof/graph_library/build.sh
```

C++ builds compile the IR committed in `generated/`, so they don't need
Isabelle. With `-DALBF_VERIFIED=OFF`, the library runs the hand-written C++
solver instead.

The framework was last ported to Isabelle2022, which ships z3, veriT and
`bash_process` only for x86-64. `setup.sh` therefore installs native builds of
the same versions: z3 4.4.0pre-8 from Isabelle's components, veriT from
nixpkgs, and `bash_process` compiled from source.
