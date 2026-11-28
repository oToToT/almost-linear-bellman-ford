# Verified core (Isabelle-LLVM with Time)

This directory holds machine-checked proofs that the solver computes exact
shortest paths with signed 64-bit weights, and runs in almost-linear time.
The proofs use [Isabelle-LLVM with Time](https://www21.in.tum.de/~haslbema/llvm-time):
each algorithm is written once in Isabelle/HOL with explicit costs, refined
step by step, and exported as LLVM IR. The exported IR is what the C++ library
links, and its correctness and cost theorems are about that IR. Nobody has to
check by hand that the proof matches the code.

## Status

| Milestone | Scope | State |
|---|---|---|
| M0 | Toolchain, trusted spec, first export (`bits`) linked into CMake | done |
| M1 | Input check plus the DFS-order scan that certifies distances, O(n + m) | planned |
| M2 | Dijkstra on reduced costs with a verified heap, O(m log n) | planned |
| M3 | Bit-scaling outer loop over a specified potential oracle, O(log W) rounds | planned |
| M4 | `potential`: ball growing, light/heavy shells, merge, recursion; the bound and the correctness argument in [COMPLEXITY.md](COMPLEXITY.md) | recursion bound checked; correctness on paper; code planned |
| M5 | Replace the C++ algorithm with the verified LLVM; C++ keeps only API glue | planned |

M1–M3 are small compared with M4. For the running time, M4 has to show two
things: the recursion of every actual run satisfies the split conditions in
`cost/Recursion_Cost.thy`, and each call costs what Lemma 1 of COMPLEXITY.md
says. For correctness, it must show that no `NegativeCycle` exit fires without
a reachable negative cycle, and that no `std::logic_error` is ever thrown.
COMPLEXITY.md proves both on paper. That proof needs `merge` to run up to
128 · S rounds, not 64 · S, so the cap was doubled. [PLAN.md](PLAN.md) gives the
order of work and the design decisions.

The bound to be proved is O(N + M lg M + m · lg²n · lg lg n · lg(nW)) for n
reachable vertices, m reachable edges and largest negative weight W.
[COMPLEXITY.md](COMPLEXITY.md) gives its proof. Sections 3–5 of it are already
machine-checked in `cost/Recursion_Cost.thy`: the volume and depth of the
recursion, and the cost of one scaling round given Lemma 1.

### M0: `bits`

`thys/Bit_Length.thy` verifies the solver's `bits` helper and exports it as
`albf_bits` in `generated/albf_bits.ll`. Its headline theorem is a Hoare triple
over the LLVM semantics:

```
theorem bits_impl_correct:
  assumes "x < max_unat 64"
  shows "llvm_htriple ($bits_cost 64 ** unat_assn' TYPE(64) x xi)
           (bits_impl xi)
           (λr. (EXS n. ↑(n = bit_length x) ** unat_assn' TYPE(64) n r)
                ** unat_assn' TYPE(64) x xi)"
```

Given 65 iterations' worth of credits (65 each of `icmp_ult`, `add`, `udiv`,
`call` and `if`), the generated code returns the number of significant bits of
`x`. `tests/verified_test.cpp` compares it with the C++ `bits` on every power of
two, its neighbors, and a million random words.

## What you have to trust

The proofs reduce trust to the following. Everything else is checked by Isabelle.

1. **The contract**, `spec/SSSP_Spec.thy`. It imports only `Main` and is about 100
   lines. It defines walks, shortest distances, reachable negative cycles, and the
   three possible results. It also proves that at most one result is correct.
2. **The final theorem statements** that connect LLVM arrays to the contract
   (added in M1 and later).
   Until M4 connects `cost/Recursion_Cost.thy` to the code, also trust that its
   split conditions (`light_split`, `heavy_split`) describe the C++, as listed in
   COMPLEXITY.md.
3. **Isabelle2022 and its kernel.**
4. **Isabelle-LLVM's LLVM semantics, printer and cost model.** Arithmetic,
   comparisons, `load`, `store` and pointer offsets each cost one unit of their
   own currency. Allocating n elements costs n. Every loop iteration and call
   pays `call`, and every branch pays `if`. Packing and unpacking pairs
   (`insertvalue`, `extractvalue`) is free, but a program does at most a constant
   number of those per charged instruction. So a time bound counts instructions
   up to a constant factor, and real hardware runs each in bounded time,
   ignoring caches.
5. **Clang** compiling the IR, and `cmake/strip_ir_target.cmake` removing the
   generator's hardcoded x86-64 Linux target so Clang compiles for the host.
6. **The C glue**: the generated headers declare the exported functions, and the
   C++ wrapper converts `DirectedGraph` to arrays. `tests/verified_test.cpp`
   tests this glue. Exported functions take only pointers and scalars, since
   passing structs by value is where C and LLVM IR calling conventions can differ.

## Layout

```
proof/
  ROOT                 three sessions: ALBF_Spec (trusted), ALBF_Cost and ALBF_Verified
  spec/SSSP_Spec.thy   the contract, checked against plain HOL
  cost/Recursion_Cost.thy   recursion volume, depth and per-round cost, in plain HOL
  thys/                algorithms, refinement proofs and export_llvm commands
  generated/           LLVM IR and C headers written by the proofs (committed)
  setup.sh             fetch the pinned toolchain into .tools/
  build.sh             check the proofs and rewrite generated/
  isabelle.sh          run the pinned Isabelle (for example, jedit)
  third_party/isabelle_llvm_time   framework submodule (branch 2022)
```

## Build

You need macOS on Apple silicon, git, Clang and nix with flakes enabled.

```sh
proof/setup.sh     # submodule, AFP-2022, Isabelle2022 and helpers (about 2 GB in .tools/)
proof/build.sh     # check all proofs and rewrite proof/generated/
git diff --exit-code proof/generated   # the committed code is what the proofs produce
```

Everything lives in the gitignored `.tools/` directory. `proof/isabelle.sh`
runs Isabelle with `HOME` and `TMPDIR` pointed there, and with Java's home and
temp directories redirected too, so its settings, heaps and temporary files
never leave the repository. The only outside state is the nix store path for
veriT, kept alive by the `.tools/nix/verit` link. Deleting `.tools/` and running
`nix store gc` removes everything.

The first `build.sh` also builds HOL-Analysis and the framework, including its
AFP dependencies, and re-checks the authors' introsort results. On an Apple M-series
laptop that takes about 12 minutes. Later runs reuse the heaps in `.tools/home`,
and `ALBF_Verified` alone checks in seconds. The framework's own ROOT turns on
HTML presentation, so builds also write browsable theories to
`.tools/home/.isabelle/Isabelle2022/browser_info`.

For interactive work, `proof/isabelle.sh jedit` starts Isabelle/jEdit with the
same settings. macOS itself may record window state for the GUI under
`~/Library`; batch builds write nothing outside the repository.

Normal C++ builds do not need Isabelle. With Clang, CMake compiles the committed
IR from `proof/generated/` into the `albf_verified` library and runs
`verified_test`. Other compilers cannot compile LLVM IR and skip it; to skip it
with Clang, pass `-DALBF_VERIFIED=OFF`.

## Why this toolchain is pinned

Isabelle-LLVM with Time was last ported to Isabelle2022 (April 2023). The
maintained Isabelle-LLVM (no time) tracks current Isabelle, but has no cost
model. Moving to a newer Isabelle means porting the framework first.

The macOS release of Isabelle2022 ships three helpers only as x86-64 binaries,
which Apple silicon cannot run without Rosetta. `setup.sh` replaces each with a
native build of the same release, so the proofs replay as Isabelle2022 expects:

| Helper | Needed for | Native replacement |
|---|---|---|
| z3 4.4.0pre | 167 `smt` steps in the framework and AFP | Isabelle's rebuilt `z3-4.4.0pre-8` component |
| veriT 2021.06.2-rmx | 4 `smt (verit)` steps | nixpkgs, pinned by `flake.lock` |
| bash_process | every build | compiled from the source in Isabelle2022 |

Isabelle reads the user settings in `.tools/home` after its bundled components,
so these settings replace the helpers without patching Isabelle. The one edit
to the distribution passes `-XX:-UsePerfData` to a JVM that Isabelle starts
with a fixed command line, so it does not write to the system temp directory.
