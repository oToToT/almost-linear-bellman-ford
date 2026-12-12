# Verified core

This directory holds Isabelle proofs that the shortest-path solver in the
`mikan` library is correct and runs in almost-linear time. Isabelle-LLVM with
Time generates the solver's code from the proofs and writes it to
`generated/mikan_entry.ll`. When the library is built with Clang, its public
functions run that code.

## Public Band solver refinement

The `Mikan_LLVM` session completes the word-RAM development
in Isabelle-LLVM with Time. In [Mikan_W.thy](mikan_llvm/Mikan_W.thy),
`mikan_public_llvm` relates the concrete public machine to the counted
`rpublic` program under its explicit word-width bound. The
`mikan_public_credit_bound` theorem transfers the counted running-time
bound to a fixed LLVM credit vector, and `mikan_public_observe` identifies
the public result and its tag. The 1024-bit `mikan_export_llvm` theorem
covers 64-bit endpoints and signed 64-bit weights, including inputs
rejected by the endpoint and source checks.

The standalone export runs Mikan's two-level merge. The C++ library links
the baseline solver in `generated/mikan_entry.ll`, which merges once per split.

### Export and run the public Band solver

From the repository root, use the pinned Isabelle and a 64-bit Clang
toolchain with LLVM IR support. The export can take tens of minutes.

```sh
proof/build.sh Mikan_LLVM
bash proof/mikan_llvm/export.sh
bash proof/mikan_llvm/native/link_cli.sh
printf '3 2 0\n0 1 -2\n1 2 3\n' | .tools/mikan-llvm/mikan_verified_cli
python3 proof/mikan_llvm/native/check_cli.py .tools/mikan-llvm/mikan_verified_cli --random 20
```

The example prints `0 -2 1`. Input starts with vertex count, edge count,
and source. Each following row is a tail, head, and signed 64-bit weight.
The executable prints one exact distance per vertex (`inf` for an
unreachable vertex), `invalid`, or `negative cycle`. Distances are not
narrowed to 64 bits. The exported IR and executable go into
`.tools/mikan-llvm/`, separate from the existing library's generated IR.

The theorem is about the Isabelle-LLVM with Time program and its abstract
instruction credits. The export audits its code equations for oracle
dependencies. The native backend range-checks wide allocation counts
before calling the 64-bit allocator. `mikan_alloc_roundtrip_exact` proves
that the narrowing preserves abstract allocation, including its cost,
when the check passes. `mikan_alloc_checked_cost` accounts for the four
extra shallow LLVM operations in the check. The native allocator rejects
unaddressable objects and aborts on allocation failure. The exporter's
lowering, Clang, the allocator, and the command-line adapter are outside
the Isabelle theorem, as is the native instruction count.

## One shortest-path contract

[`SSSP_Spec.thy`](spec/SSSP_Spec.thy) imports only `Main`. Its predicate
`correct_shortest_paths` specifies negative cycles, overflow, and the label
for each vertex. The C++ entry points use `fits_signed_64_bits` for the
distance range. In the unbounded solver every integer fits.

Dense results supply the labels directly. For sparse results,
`correct_sparse_encoding` checks that the vertex IDs are sorted, distinct,
and in range. It then looks up each vertex in the entries and applies the
same contract. An absent ID gives `None`. This lookup is a mathematical
description of the answer. The sparse implementation only stores reachable
vertices.

```sh
proof/build.sh Mikan_Spec
```

## What is proved

[`entry/Entry.thy`](entry/Entry.thy) ends with two theorems,
`mikan_sparse_correct` and `mikan_dense_correct`. Each one is a Hoare triple
about a generated function, `mikan_sparse` or `mikan_dense`. Neither theorem has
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
| 0 | The distances. `mikan_sparse` returns the reachable vertices in increasing order, each with its distance. `mikan_dense` returns one label per vertex. |
| 1 | The source reaches a negative cycle. |
| 2 | Some shortest distance does not fit in a signed 64-bit integer. |
| 6 | `mikan_dense` only: the distances exist, but there are 2^63 vertices or more, too many to return. |

If the source reaches a negative cycle, the answer is 1 even when a distance
would also overflow. A failed allocation aborts the process, so it can never
produce a wrong answer.

## Running time

Isabelle-LLVM with Time charges every LLVM instruction one credit of its own
kind. There are 37 kinds, and allocating n elements costs n. The precondition
of each theorem hands the function a fixed number of credits of every kind,
and the run cannot spend more. For m edges and n vertices:

- `mikan_sparse` gets `solve_total m + 180m + 200` credits of each kind.
- `mikan_dense` gets `solve_total m + 119m + 24n + 100` credits of each kind.
- When the input-order passes certify the distances, `mikan_sparse` needs only
  `180m + 200` (`mikan_sparse_probe_correct`). This covers every DAG with
  n ≤ m + 1 in which no edge enters a vertex after an edge that leaves it and
  every walk from the source has a weight that fits in a signed 64-bit
  integer (`ordered_probe_finishes` in
  [`entry/Ordered_Probe.thy`](entry/Ordered_Probe.thy)).

`solve_total m` (in `Entry.thy`) is O(m log m) for preparing the graph, plus
`37 · 288725124540000 · almost_linear (3(m + 1))`, plus smaller terms. Here
`almost_linear V = V (⌊log V⌋ + 2)²`. The constant contains a factor 127,
the most scaling rounds the input limits allow (see below). Counting the
rounds instead, the cost is O(m log² m · log(mW)), where W is the largest
absolute value of a negative weight, plus O(n) for the dense answer. This
bound holds for 64-bit inputs: the proof of the shell count uses L ≤ 64.

## How the proof works

The solver works in four steps. The proof first writes each step as a plain
HOL function in `math/` and proves it correct and fast there. It then writes
the step again as an imperative program and refines it to LLVM. That theorem
says the program returns what the HOL function returns, within a stated number
of credits.

1. **Check the input labels.** When n ≤ m + 1, both entries run up to three
   Bellman–Ford passes over the original edges in alternating order.
   A pass with no changes certifies the labels. Each finite label is the
   weight of a walk from the source, and every edge satisfies the distance
   inequality. The sparse entry packs the reachable labels in ascending
   vertex order. If the input is ineligible, all three passes change a
   label, or an addition leaves the signed 64-bit range, the full solver
   runs. [Input probe](math/Dense_Probe.thy) · [Sparse output](entry/Sparse_Probe_Output.thy)
2. **Keep the reachable part.** A depth-first search numbers the k reachable
   vertices from 0 to k − 1. Keeping the cheapest arc between each pair
   preserves distances and reachable negative cycles, including self-loops.
   A scan in depth-first order settles every graph whose reachable cycles
   contain only nonnegative edges. [DFS](math/DFS_Model.thy) · [Compaction](math/Reachable_Compaction.thy) · [Parallel edges](math/Input_Graph.thy) · [Ordered scan](math/Scan_Model.thy)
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
scale costs O(V log² V) for a compact graph of size V
([recursion](math/Recursion_Cost.thy)). There are bits(W) + bits(k) + 1
scales for k reachable vertices. With 64-bit weights and k < 2^62 that is at
most 127 (`scales_le` in [scaling](math/Scaling_Model.thy)), and
`scaling_work` in [the scaling loop](top/Scaling_Prog.thy) multiplies by this
127.

Both ball searches of a split use 384L shells, where L is the bit length of
the compact graph's size. For the light search, `lsearch_size_sensitive`
shows for every L that the ball reaches the heavy threshold after at most
25L · bits(L − 1) failed shells, and `lsearch_not_fail` compares this with
384L for L ≤ 64. This is what removes the nested logarithm from the cost of a
scale. ([light-shell proof](math/Shell_Model.thy))

## Adaptive splitting on a growing-word RAM

The short local split can exhaust its shells as the word size grows.
The C++ solver then discards the attempt and runs the staged constructor.
The two constructors may be mixed in one recursion. Appendix C of the
paper proves a deterministic O(V log²(2+V)) word-operation bound per
scale, including failed attempts. Isabelle proves the public all-staged algorithm on arbitrary integer
weights and graph sizes. `staged_public_correct` covers coalescing, signed
distances, unreachable vertices and reachable negative cycles.
`all_scale_bills` sums the computed stage charges on the correction inputs
actually visited. The C++ radix queue and mutable workspace still need
an instruction-level refinement to attach this bound to that binary.
[Paper](../paper/paper.pdf)

| Theories | What they prove |
|---|---|
| `adaptive/Adaptive_Driver`, `Adaptive_Frontier` | Both outcomes of the computed restart driver, including ambient searches, and the sizes, credits and potential of the actual recursive children. |
| `residue/Word_Scaling` | The scale loop with no bound on word size, its correction contract, and a cost bound from local bills for visited nodes. |
| `residue/Dyadic_Certificate`, `Residue_Scaling` | The largest accepted dyadic modulus, its scan count, negative-cycle preservation and exact signed distance recovery. |
| `residue/Adaptive_SSSP` | The computed modulus equals the common modulus of source-walk differences. The scaling reduction gives the original distance specification given a restricted-correction solver. The direct Dijkstra case requires no corrections. |
| `adaptive/Adaptive_Work` | The per-parent cost of a discarded local attempt can be added throughout the recursion within the quadratic-logarithmic budget. |
| `Shell_Limit` | A sequence of ball masses on which L(log₂ L − 3) shell tests fail. |
| `Reconstruction_Potential`, `Staged_Merge` | The decrease of the split potential pays for merges at several widths (`product_tree_budget`). |
| `Peeling`, `Peel_Padding`, `Stage_Radii`, `Peel_Cursor` | Peeling in stages with integer radii, and the cost of the generated shell cursor. |
| `Residual`, `Residual_Price`, `Budgeted_Divider`, `Center_Doubling`, `Fixed_Shells`, `Local_Division`, `Trace_Divider`, `Budgeted_Trials`, `Queue_Traces` | The residual cover and the budgets of its searches. |
| `Restart_Driver`, `Restart_Scans`, `Ambient_Heavy`, `Stage_Conservation` | The restart driver returns within 2^τ attempts, and both of its outcomes conserve the potential. |
| `Stage_Accounting`, `Reconstruction_Work`, `Completed_Work` | The total work of the searches, the center scans and the merge rounds (`computed_small_work`). |
| `Radix_Search`, `Radix_Encoding`, `Radix_Work`, `Queue_Work`, `Ball_Queue` | A monotone radix queue for the ball searches and its amortized cost. |
| `Staged_LLVM` | The generated merge applied to a padded cover (`padded_region_into_correct`). |
| `Ordered_Cuts` | The cuts that one scan finds in a fixed vertex order (`scan_padded`). |

## Executable residue solver

Isabelle generates a complete Standard ML solver for the local constructor.
Its public entry checks vertex IDs, signed 64-bit input weights and the edge
count. It computes the endpoint modulus and every required correction, then
returns distances, a reachable negative cycle, or signed output overflow.
The public theorem covers every accepted edge list. The final heap on compact
rows also has a separate correctness theorem over arbitrary integer weights.
[Public proof](residue/Residue_Public.thy) · [Code generation](residue/Residue_Code.thy)

From the repository root, regenerate the module and run the standalone
Bellman–Ford comparison with a Standard ML implementation such as Poly/ML.

```sh
proof/build.sh Mikan_Residue
poly --script tests/residue_sml.ML
```

The public entry is `Residue_SSSP.residue_sssp` in the generated module.
Use `nat_of_integer` for nonnegative vertex IDs and `Int_of_integer` for
weights. The signed-distance results can be read with `integer_of_int`.
This export uses ML lists. The instruction bounds for the LLVM program use
array representations. [Generated Standard ML](generated/residue_sssp.ML)

The staged variant accepts arbitrary integer weights and returns exact signed
distances. From the repository root, build and check it with

```sh
proof/build.sh Mikan_Adaptive
poly --script tests/staged_sml.ML
```

`Staged_SSSP.staged_public` uses the same integer conversions. Its public
correctness theorem covers every valid finite edge list. The signed 64-bit
local export also checks the overflow status. [Generated staged Standard ML](generated/staged_sssp.ML)

The band solver of the paper's main theorem has the same interface,
`Band_SSSP.band_public`, and the same correctness statement,
`band_public_correct`. Its constructor runs the block test, keeps the cores
and bands of the accepted cuts and executes the inner and outer merges. Its
searches run under doubling budgets in both directions, and
[`band/Band_Budget`](band/Band_Budget.thy) bounds what they spend: at most
`12(1+G)` times the pad per accepted cut, and `(26(1+G)+8)` times the piece
per constructor. [`band/Band_Bill`](band/Band_Bill.thy) adds the merges, which cost
their round limit plus one times the mass of their pieces, charges searches
`√L+1` per settled unit (radix queue and trace read), and adds the trials.
Over the calls of one correction, recorded by an evaluation proven to return
the solver's answer (`band_traced_answer`), the total is at most
`3·2^25·V·L²/b` (`band_trace_scale_bill`). [`band/Band_Cost`](band/Band_Cost.thy) sums it over the
corrections that scaling visits (`band_all_scale_bills`), as `all_scale_bills`
does for the staged solver. [`band/Band_Cursor`](band/Band_Cursor.thy) reads a
trace for the block test with the staged solver's verified shell cursor: each
pass makes at most `q+1` tests and spends at most `20q+14` LLVM credits on `q`
records.

```sh
proof/build.sh Mikan_Band
poly --script tests/band_sml.ML
```

The session `Mikan_RAM` checks the costs behind these charges on a unit-cost
RAM. Its programs live in the `tick` monad of [`ram/Tick`](ram/Tick.thy),
which pairs a value with a step count and with the largest number that any
step wrote: an array read or write is one step, and a pass over a list costs
its length. Each
program returns exactly the value of the HOL function it implements. They
cover the radix queue, the band searches, trials and constructor, both merges,
the scaling loop, the depth-first search, the compaction, the certificate scan,
the final Dijkstra search and the two tables that the searches read.
[`ram/Public_RAM`](ram/Public_RAM.thy) composes them into `rpublic`, which
starts from the raw edge list. `rpublic_correct` states that it meets the
contract of `band_public_correct` within `public_bound n m W` steps, and
`public_bound_explicit` puts that bound in the form
O(n + m + (min(m,n²)+1) log²n log(nW) / log log n).
[`ram/Public_Rate`](ram/Public_Rate.thy) compares it with Duong's
O((m + n log log n) log²n log(nW)): `public_below_duong` bounds it, times
log₂log₂n, by 2⁶⁶ times Duong's expression for n ≥ 16, and
`public_little_o_duong` makes it at most ε times that expression for all
large n, uniformly in m and W. The `_Mag` theories
bound the numbers. [`ram/Public_Mag`](ram/Public_Mag.thy) proves
`rpublic_mag`: every value that a step of `rpublic` writes is at most
2⁶² (n + m + U + 2)⁴, where U is the largest vertex number or absolute weight
in the input. Words of O(log(n + m + U)) bits therefore hold every stored
value, and `rpublic_word_ram` states the contract, the step bound and this
word bound together. [`ram/Flat_Steps`](ram/Flat_Steps.thy) checks every
program that `rpublic` reaches: each step is an expression of constant size
over word operations, charged at least its work, so its intermediate values
fit in a constant number of words; and each list can be one array changed in
place, since no list is read after a step changed it and no shared list is
changed. The two checks are Standard ML programs
([`ram/Flat_Audit.ML`](ram/Flat_Audit.ML), [`ram/Own_Audit.ML`](ram/Own_Audit.ML))
that read the programs' equations; [`ram/Audit`](ram/Audit.thy) tests them
on programs that break their rules.

```sh
proof/build.sh Mikan_RAM
```

[Generated band Standard ML](generated/band_sssp.ML)

The optional native `mikan_checked` library passes IDs from the adaptive C++
solver to `mikan_hint_fill` and then to the sparse or dense generated entry.
For every sequence of unsigned IDs the resulting walks and distances are
exactly those of the original graph. The composed triples account for the
gather, both function calls, the native entry and its output store. A parent-before-child order of
tight tree edges gives a linear sparse check when all outgoing candidate sums
fit. The standalone C++ computation of the proposal has a separate cost.
[Edge-order and cost proof](residue_llvm/Proposed_Order.thy) · [Native composition](entry/Hinted_Entry.thy)

## Where to find things

| Directory | Session | What it holds |
|---|---|---|
| `spec/` | `Mikan_Spec` | The contract, in plain HOL. |
| `math/` | `Mikan_Math` | The algorithm as HOL functions, with its correctness and cost proofs. |
| `thys/` | `Mikan_Verified` | The building blocks in LLVM: edge index, DFS, heaps, Dijkstra, ball search, merge and the dense probe. |
| `solver/` | `Mikan_Solver` | The split of a piece and the recursion, in LLVM. |
| `top/` | `Mikan_Top` | The scaling loop, the solver on the compact graph with its total cost (`mikan_solve_credits`), and the dense output. |
| `entry/` | `Mikan_Entry` | The input checks, the two entry theorems and the export. |
| `residue/` | `Mikan_Residue` | Streamed certificates, shortened local corrections, signed heap recovery and the public Standard ML export. |
| `residue_llvm/` | `Mikan_Residue_LLVM` | The final heap, signed recovery, and proposed edge orders. |
| `adaptive/` | `Mikan_Adaptive` | The computed staged plan, recursive budgets and adaptive accounting. |
| `band/` | `Mikan_Band` | The wide-block search, its matching mass-profile obstruction, the band-cover merge, the tree bound from local incidence charges, the budgets of the band searches, the bill of one correction, and the executable band solver with its public correctness theorem. Sections 6 and 7 of the [paper](../paper/paper.pdf) give the full word-RAM argument for this algorithm, Mikan. |
| `ram/` | `Mikan_RAM` | Step-counted programs on a unit-cost RAM: the radix queue, the band solver, scaling, Dijkstra and the front end, composed into `rpublic` with its step bound and a bound on every value it stores. |
| `ram_llvm/` | `Mikan_RAM_LLVM` | LLVM refinements of the counted RAM operations, from the array and queue operations to the recursive band solver. |
| `mikan_llvm/` | `Mikan_LLVM` | The public Mikan solver, its LLVM instruction bound, and the word-width proof for 64-bit inputs. |
| `staged/` | `Mikan_Staged` | Accounting and correctness components for the adaptive algorithm. |
| `generated/` | | Generated LLVM IR, C headers, and Standard ML solvers. |
| `graph_library/` | `Mikan_Graph_Library` | The contract compared with the Isabelle Graph Library, in a separate Isabelle2025-2 build. |

Only `generated/mikan_entry.ll` goes into the `mikan` library. The other LLVM
modules expose individual operations for the C++ tests.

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
7. For the word-RAM bound of `Mikan_RAM` only: the audits
   `ram/Flat_Audit.ML` and `ram/Own_Audit.ML`, which are not Isabelle theorems.

The hand-written C++ solver, `mikan::reference` (the `mikan_reference` target),
is not verified. It is the readable version of the algorithm and the baseline
in tests and benchmarks. A Clang build of `mikan` does not contain it.

## Build

You need macOS on Apple silicon, git, Clang and nix with flakes.

```sh
proof/setup.sh     # pinned Isabelle2022, AFP and native helpers in .tools/ (about 2 GB)
proof/build.sh     # check all Isabelle2022 sessions in proof/ROOT and refresh generated/
git diff --exit-code proof/generated
proof/isabelle.sh jedit   # interactive, with the same settings
```

For quick feedback on the contract, run `proof/build.sh Mikan_Spec`.
`proof/build.sh Mikan_Math` also checks the dense and sparse solvers without
building the LLVM refinements.
Set `MIKAN_ISABELLE_JOBS` and `MIKAN_ISABELLE_THREADS` to control parallel
sessions and threads per session. The defaults are two and four.

To limit a solver build to five minutes, including startup and heap saving,
use the system `timeout` command through `MIKAN_BUILD_TIMEOUT`.

```sh
proof/build.sh Mikan_Verified
time env MIKAN_BUILD_TIMEOUT=300s proof/build.sh Mikan_Solver
```

The first command prepares the dependencies. The optional time limit covers
the entire second invocation, including any dependencies that need rebuilding.
Check that the log says `Building Mikan_Solver`. To repeat the measurement
without editing a theory, pass `-c Mikan_Solver` to the second command. This
clears the cached solver and its downstream sessions `Mikan_Top` and
`Mikan_Entry`, keeping the dependencies cached.

[`sepref_solver`](thys/Solver_Refinement.thy) checks common 64-bit literals
once and tracks the components of unpacked pairs. At each branch join,
Sepref works out which arrays to free using only the two branches' resources.
For the split and recursive potential, [`sepref_nested`](solver/Nested_Refinement.thy)
also proves nested expressions separately. Isabelle checks the resulting theorem
against the original goal and returns any outstanding constraints to Sepref.
These rules are local to the two methods.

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
Isabelle. With `-DMIKAN_VERIFIED=OFF`, the library runs the hand-written C++
solver instead.

The framework was last ported to Isabelle2022, which ships z3, veriT and
`bash_process` only for x86-64. `setup.sh` therefore installs native builds of
the same versions: z3 4.4.0pre-8 from Isabelle's components, veriT from
nixpkgs, and `bash_process` compiled from source.
