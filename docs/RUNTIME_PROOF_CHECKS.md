# Runtime proof checks

This repository has two compile-time execution modes. The normal mode runs the
theorem architecture without reference-oracle work. The verification mode adds
exhaustive checks for proof obligations that can be decided on one concrete
run.

The verification mode is deliberately narrower than the paper. It audits exact
integral binary64 executions; it is not a formal real-RAM proof, an asymptotic
complexity certificate, or a proof that a randomized high-probability event
holds.

## Building the two modes

Normal mode is the default:

```sh
cmake -S . -B build -G Ninja \
  -DCMAKE_BUILD_TYPE=Release \
  -DALBF_ENABLE_RUNTIME_PROOF_CHECKS=OFF
cmake --build build
ctest --test-dir build --output-on-failure
```

Verification mode is enabled at configure time:

```sh
cmake -S . -B build-proof -G Ninja \
  -DCMAKE_BUILD_TYPE=Debug \
  -DALBF_ENABLE_RUNTIME_PROOF_CHECKS=ON
cmake --build build-proof
ctest --test-dir build-proof --output-on-failure
```

Use different build directories. `ALBF_ENABLE_RUNTIME_PROOF_CHECKS` is a public
compile definition and changes proof-only state in `TheoremGraph`; the library
and all linked targets must agree. There is intentionally no runtime or CLI
switch that turns a normal binary into a verification binary.

In normal mode:

- expensive reference computations are compiled out;
- proof-only canonical shadows are absent;
- `AlmostLinearStats::runtime_proof.compiled` is `false`;
- the status is `not_compiled`; and
- proof counters and round certificates remain empty.

`--validate-invariants` is separate. In a normal binary it enables expensive
structural debugging checks, but it does not enable the exact arithmetic,
all-pairs hop, Bellman--Ford, or collision-shadow audits below. A verification
binary forces phase-boundary structural validation even if that CLI option is
not supplied.

## Exact-integral scope

Verification mode rejects an input unless every input edge weight is a finite
integer in `[-2^52,2^52]`. It also requires

```text
max_absolute_edge_weight * max(vertex_count, 1) <= 2^52
```

for each audited graph. This conservative condition keeps simple-path integer
sums exactly representable in binary64. The same integer/range check is applied
to historical theorem edges at phase boundaries and to every projected
potential label. Recursive seed labels, accumulated potentials, and recovered
finite distance labels are audited after every update as well.

The restriction is checked for the whole input, including unreachable edges.
A violation throws `RuntimeProofCheckError`; it is not rounded, ignored, or
replaced by a call to another solver. Normal builds continue to accept
arbitrary finite `double` weights under the documented floating-point
semantics.

This exact-integral subset makes equality comparisons meaningful for the
executable checks. It does not implement the paper's exact arithmetic over all
real numbers. In particular, it says nothing about a fractional input that a
normal build accepts, and it does not constitute a floating-point error
analysis.

## Parameters and sampling

The no-override parameter profile is:

```text
b                   = ceil(2^sqrt(max(1, log2 n)))
h                   = ceil(max(1, log2 n)^10)
base                = b
lambda_log_exponent = 16
```

The base-two logarithm, unit leading constant for `h`, and fixed exponent `16`
make the implementation reproducible. The paper leaves the sufficiently large
constants unspecified, so these concrete choices have the right displayed
form but are not certified to dominate the paper's hidden constants. The CLI
exposes the exponent override as `--lambda-log-exponent`; any parameter override
marks the run as a non-paper engineering profile.

Every real frozen negative center is sampled with a separate
`std::bernoulli_distribution` draw of probability `1/b`. An empty sample is a
valid outcome. This replaces the older fixed-size sample-without-replacement
implementation and follows the distribution stated by Theorem 2.1 and
Corollary 2.8. The draws still come from the run's one seeded pseudorandom
generator; observing one run cannot prove a high-probability bound.

## Checked obligations

Verification mode performs the following finite-run audits.

### Arithmetic and structural state

At the input, every recursive instance, and completed graph/maintenance phase
boundary, the checker audits exact-integral range. It runs
`TheoremGraph::validate` with zero absolute and relative weight tolerance and
validates the complete live `MaintainInvariant` forest. These checks cover
active/history indexes, role visibility, I1/I2/I4, witness and replacement
paths, arborescence orientation and level order, strict `Delta` thresholds,
boundary weights and signatures, stable negative macros, and reverse-use
indexes.

The forest checks validate the executable ingredients used to maintain I3.
They are not a machine-checked formal proof of every quantified statement in
the paper.

Strong-layer reweighting normally permits a tiny roundoff-sign repair at zero.
Verification mode disables that repair: a negative non-connector or positive
connector immediately raises `RuntimeProofCheckError`.

### Lemma 4.2 potential

For every sampled center, the checker independently computes frozen-hop
distances to and from all vertices in the Search view. With the same `h+1`
bound used by the driver, it verifies that the projected potential satisfies
the Lemma 4.2 fixes-`U` condition:

```text
d_phi^(h+1)(s,r) + d_phi^(h+1)(r,t) >= 0
```

for every reachable pair of endpoints. It also uses zero tolerance when
checking that the projected potential keeps the maintained nonnegative
constraints nonnegative.

### Recursive maintenance transfer

Lemma 4.2 asks for an independent copy of the current maintenance data
structure in every `G+` layer. The checker verifies the expected
`(2(h+1)+1) * parent_tree_count` child-tree count and runs full structural
validation on the resulting child state. Per-round counters record the live
records, replacement arcs, and tree-edge occurrences traversed by the
code-authored live-closure transfer.

This checks the implemented transfer. It does not make that underspecified
mechanism textually part of arXiv v1.

### Claim 4.10 and Lemma 4.12

This is the executable resolution of the former unverified hop-counter
decrement.

Before an applicable shortcut batch, the checker computes the frozen-hop
distance table for every ordered pair of current vertices at the claimed bound
`q`. It first compares that entire table with unrestricted exact hybrid
distances, grounding the induction for all current vertices, including Steiner
vertices introduced by an earlier batch. After shortcut insertion, tree
maintenance, normalization, and refreezing, it recomputes the table at

```text
q' = q - floor(q/3).
```

For every pair of vertices that existed before the batch, it requires exact
equality:

```text
d_after^q'(s,t) = d_before^q(s,t).
```

The equality jointly checks the relevant distance-preservation and
hop-reduction consequence of Claim 4.10 and Lemma 4.12. The comparison is
all-pairs, not merely from the user's source. New Steiner vertices added by the
current batch are grounded at the beginning of the next round; if the solver
instead reaches the terminal bound, the terminal all-source check covers them.
A round containing a Real negative cycle does not have finite shortest-path
distances, so the all-pairs hop audit is marked inapplicable; cycle existence
and the public affected set are handled by the solver's cycle path and final
reference comparison.

At the terminal bound, every cycle-free source is checked to ensure exact
distances are reachable with at most two frozen negative hops.

### Base and final results

The exact hybrid is itself a bounded negative-hop implementation: it runs to
`k`, the number of negative tails, and uses the `k+1` layer for negative-cycle
detection. At a theorem base case, verification mode separately computes the
explicit `k`-hop labels and requires them to equal the exact hybrid labels when
there is no reachable negative cycle. Thus the base case uses the paper's
negative-hop primitive; it is not conventional unbounded Bellman--Ford.

Finally, the public result is compared exactly with conventional
`bellman_ford`, including status, every distance, and the complete
source-reachable negative-cycle affected set. The checker separately requires
every finite non-source vertex to have an exactly tight input predecessor and
requires every predecessor chain to reach the source without cycling.

### Canonical collision shadow

Normal canonical and encoding ranks remain fixed-width values derived from one
64-bit run seed. A verification build attaches a separately domain-separated
two-word additive shadow. The shadow does not participate in ordering and
therefore does not silently change the checked execution. If the normal rank
ties while the shadow differs, comparison throws `RuntimeProofCheckError`.

This is only a detector for a collision encountered during that execution. The
shadow is also derived from the same run seed, and absence of an observed
collision cannot establish the paper's arbitrary `1-n^-C` isolation
probability or replace a variable-width independent isolation family.

## Status and counters

`AlmostLinearStats::runtime_proof.status` has two values:

- `not_compiled`: the binary is a normal build;
- `passed`: verification checks completed for every theorem phase that the run
  executed.

A failed proof obligation throws and therefore produces no successful result
or status. The implementation no longer substitutes an exact solver when
materialization is large or when an unsupported numeric or structural state is
encountered. The exact negative-hop hybrid used at the theorem's base case is
part of the algorithm described by the paper and is not such a substitution.

The aggregate counters are:

| Field | Meaning |
| --- | --- |
| `exact_arithmetic_checks` | Audited input, recursive graph, phase, and potential ranges |
| `structural_checks` | Zero-tolerance graph and maintenance-forest validations |
| `potential_checks` | Exact projected-potential and fixes-`U` checks |
| `transfer_checks` | Independent layered-forest transfer checks |
| `hop_reduction_checks` | Per-round all-pairs and terminal two-hop checks |
| `bounded_base_checks` | Explicit base `k`-hop comparisons |
| `final_result_checks` | Final Bellman--Ford comparison and predecessor-certificate audit |

Each completed shortcut round also emits a
`RuntimeProofRoundCertificate`. It records:

- instance, recursion depth, round, vertex, initial-edge, and stable-history
  sizes;
- old and new hop bounds, negative centers, and sampled centers;
- the (possibly uniformly scaled) `Lambda`, its normalization divisor,
  realized weighted strong-search total, and the ratio to `Lambda*h*b`;
- strong and direct queue pops and edge scans;
- raw shortcut candidates, installed shortcut records, and certificate macros;
- live-transfer and maintenance replacement/pruning work; and
- whether the incoming hop bound was grounded, and whether hop reduction was
  applicable and verified.

`albf_sssp` prints the aggregate fields on its statistics line and prints one
additional line per round certificate. Library callers can consume the typed
fields directly.

The weighted-search ratio and work/edge counters are measurements, not pass/fail
bounds. The paper's `soft-O` expressions hide constants and polylogarithmic
factors that the executable cannot recover from one instance.

## Unbounded explicit materialization

The library API and `albf_sssp` impose no configured vertex, edge, or recursion
limit. The driver explicitly constructs the Lemma 4.2 and Lemma 4.8 layered
graphs and follows the recursive theorem path until its ordinary
negative-vertex base case.

Size arithmetic is checked before construction; an unrepresentable size throws
instead of selecting another algorithm. Otherwise allocation is attempted
normally and can fail with `std::bad_alloc`, be terminated by the operating
system, or take impractical time. Unsupported numeric or structural states
also propagate as exceptions rather than returning an unaudited answer.

This is consequential because the implementation materializes roughly `2h`
copies, while the no-override `h=ceil(max(1,log2 n)^10)` is enormous at
ordinary input sizes. Removing the former engineering caps makes every
successful result follow the intended execution path; it does not make that
explicit representation practical at paper parameters.

## What this mode cannot certify

A passing verification run still does not certify:

- Theorem 2.1, Corollary 2.8, or Lemmas 4.15--4.18 as asymptotic statements;
  their bounds use hidden constants, soft-`O`, and probability.
- That the particular Bernoulli sample belongs to the paper's
  high-probability good event.
- The paper's isolation probability. The executable has one 64-bit seed and a
  finite-run collision shadow, not a specified arbitrary-width independent
  family.
- Literal Section 3 auxiliary-edge semantics. The bridge deliberately promotes
  active nonnegative auxiliary Search edges into recursive potential
  constraints so later potentials preserve S6/Claim 4.20 inequalities. The
  stats expose `promoted_auxiliary_constraint_policy=true`.
- Correctness for arbitrary exact real weights. Verification mode covers only
  its exact-integral binary64 subset; normal mode remains finite-`double`.
- Practical paper-parameter execution. Explicit layered materialization can
  exhaust memory or take impractical time long before an asymptotic instance
  could be studied.
- A formal proof of the code-authored maintenance-state transfer, SCC affected
  set classifier, or other conventions that arXiv v1 does not specify.

For the paper-to-code audit and the distinction between implemented mechanics
and theorem-level claims, see [`PAPER_NOTES.md`](PAPER_NOTES.md). For the stated
proof completion used by the repository's conventions, see
[`PROOF_COMPLETION.md`](PROOF_COMPLETION.md).
