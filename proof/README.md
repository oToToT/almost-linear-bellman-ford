# Verified core (Isabelle-LLVM with Time)

Machine-checked proofs that the solver returns exact shortest paths with signed
64-bit weights in almost-linear time. Each algorithm is written in Isabelle/HOL
with explicit costs, refined to LLVM, and exported. The C++ build links the
exported IR, so the theorems are about the code that runs. The explanations
are in the theories.

| Milestone | Scope | State |
|---|---|---|
| M0 | Toolchain, contract, `bits` (`thys/Bit_Length.thy`) | done |
| M1 | Input pipeline and the DFS-order certificate scan | scan verified (`thys/Ordered_Scan.thy`); pipeline planned |
| M2 | Wide arithmetic and Dijkstra on a verified heap | Dijkstra verified (`thys/Dijkstra.thy`); final shift planned |
| M3 | Bit-scaling loop | planned |
| M4 | `potential`: balls, covers, merge, recursion | cost of the recursion checked (`math/`); rest in progress |
| M5 | C++ keeps only API glue | planned |

## What you have to trust

1. `spec/SSSP_Spec.thy`, the contract. It imports only `Main`.
2. The final theorem statements that connect LLVM arrays to the contract. Until
   M4 is done, also trust that `light_split` and `heavy_split` in
   `math/Recursion_Cost.thy` describe the C++.
3. Isabelle2022 and its kernel.
4. Isabelle-LLVM's semantics, printer and cost model. Each instruction costs a
   unit of its own currency, and allocating n elements costs n.
5. Clang, and `cmake/strip_ir_target.cmake`, which drops the generator's x86-64
   target triple.
6. The C glue, which `tests/verified_test.cpp` tests, and the framework's
   `src/lib_isabelle_llvm.c` (`calloc`/`free` wrappers).

## Build

You need macOS on Apple silicon, git, Clang and nix with flakes.

```sh
proof/setup.sh     # pinned Isabelle2022, AFP and native helpers in .tools/ (about 2 GB)
proof/build.sh     # check ALBF_Spec, ALBF_Math and ALBF_Verified; rewrite generated/
git diff --exit-code proof/generated
proof/isabelle.sh jedit   # interactive, with the same settings
```

All state stays in the gitignored `.tools/`, except the nix store path for
veriT. The first build takes about 12 minutes. Plain C++ builds use the
committed IR in `generated/` and need no Isabelle. Pass `-DALBF_VERIFIED=OFF`
to skip it.

The framework was last ported to Isabelle2022. That release ships z3, veriT and
`bash_process` only for x86-64. `setup.sh` therefore installs native builds of
the same versions: z3 4.4.0pre-8 from Isabelle's components, veriT from
nixpkgs, and `bash_process` compiled from source.
