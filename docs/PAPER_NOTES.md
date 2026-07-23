# Implementation notes for arXiv:2607.19346v1

This repository follows Isaac M. Hair, George Z. Li, Jason Li, and Junkai
Zhang, *Bellman--Ford in Almost-Linear Time*, arXiv:2607.19346v1 (submitted
2026-07-21):

- HTML: <https://arxiv.org/html/2607.19346>
- PDF: <https://arxiv.org/pdf/2607.19346>
- abstract page: <https://arxiv.org/abs/2607.19346>

The paper proves an exact randomized single-source shortest-path algorithm for
directed graphs with real, possibly negative, weights. Its claimed running time
is `m^{1+o(1)}` with high probability. Randomness controls size and running
time, not the returned distance values.

## Scope and claim boundary

This repository now contains an end-to-end implementation of the theorem's
architecture: recursive weighted-betweenness potentials, both explicit layered
graphs, strong balanced searches, S1--S6, historical weights, versioned
normalization, and maintained in/out trees. It is no longer accurate to say
that the recursive or `MaintainInvariant` components are absent.

The implementation returns exact shortest-path and reachable-negative-cycle
results in its finite-`double` arithmetic model, subject to the program's stated
strict comparisons and feasibility tolerances. It has dedicated unit tests and
is differentially checked against conventional Bellman--Ford. A separate
verification build audits finite executions whose weights and path sums lie in
an exactly representable integral subset; see
[`RUNTIME_PROOF_CHECKS.md`](RUNTIME_PROOF_CHECKS.md).

It is nevertheless **not a formal `m^{1+o(1)}` certification**. The paper's
v1 source does not specify its canonical isolation tags, recursive maintenance
transfer, or the dependency/charging structure behind `MaintainInvariant`.
This repository now gives a proof-level completion for the latter two and a
precise variable-width isolation theorem in
[`PROOF_COMPLETION.md`](PROOF_COMPLETION.md).  The completion keeps the
manuscript's displayed conservative `b^3` term, which is already
subpolynomial.  The C++ code implements the live-closure/ownership discipline,
but its fixed-width one-seed tags do not instantiate the proof's independent
arbitrary-`n^-C` randomness. The verification build adds a finite-run collision
shadow without changing that entropy claim, and its exact-integral restriction
still covers less than the paper's exact real-RAM model.

The public entry point is therefore described as a
**theorem-architecture implementation**, not as a complexity-certified
transcription. The executable name `almost-linear` says which architecture it
runs; it is not a measured or proved bound.

## What the proof does

Write

```text
b = 2^sqrt(log n)
h = Theta(log^10 n).
```

The top-level algorithm first applies Lemma 1.2 so that each negative vertex
has one isolated negative out-edge. If there are at most `b` negative vertices,
the `k`-negative-hop Bellman--Ford/Dijkstra hybrid gives exact distances in
`m^{1+o(1)}` time. Otherwise it performs `O(log k)` shortcut rounds. A round:

1. Samples negative vertices and recursively solves a layered graph to obtain
   a betweenness-reducing potential (Lemma 4.2).
2. Runs balanced forward/backward searches in a second layered graph (Lemmas
   4.6 and 4.8).
3. Adds the S1--S6 shortcuts in Section 4.3.
4. Updates the per-level `MaintainInvariant` trees (Lemma 4.19).

One round changes a shortest path with `q` negative hops into an equal-weight
path with at most `q - floor(q/3)` negative hops (Lemma 4.12). After enough
rounds, a two-negative-hop hybrid search is exact. The improved betweenness
analysis, historical vertex weights, and unfolding argument bound work and
graph growth; the shortcut identities themselves establish correctness.

## Theorem-to-code map

| Paper mechanism | Implementation | Executable status |
| --- | --- | --- |
| Conventional reference | `bellman_ford`, `albf_sssp bellman-ford` | Independent `O(nm)` oracle used by tests and the benchmark |
| Negative-hop primitive | `hop_bounded_shortest_paths`, `hybrid_bellman_ford` | Exact Bellman--Ford/Dijkstra hybrid |
| Lemma 1.2 | `theorem_normalize` | Fresh versioned stars, stable retired macros, exact replacement paths |
| Persistent proof graph | `TheoremGraph` | Stable IDs, generations, active history, additive semantic signatures, checked witnesses/replacements, frozen hop classes, filtered views |
| Lemma 4.2 | `build_betweenness_fixing_graph`, `theorem_potential` | Explicit `2h+1` layered construction, implicit-source seeds, recursive child mapping and potential projection |
| Lemmas 4.6/4.8 | `build_strong_multi_hop_layered_graph`, `balanced_strong_multi_hop_searches` | Explicit strong layered graph, internal potential, sparse epoch-stamped early-stopping paired searches, and projection |
| Section 4.3 | `theorem_shortcuts` | Threshold-bounded direct searches, prefix-compatible additive label keys, compact path macros, S1--S6 aggregation, clamping, and initial tree specifications |
| Lemma 4.19 | `MaintainInvariant` | Explicit in/out arborescences, reverse occurrences, signature-aware union-DAG repair, streamed/memoized replacement expansion, level-ordered pruning and propagation |
| Recursive driver | `almost_linear_bellman_ford` | Sampling, recursive potentials, reweighting, maintenance, shortcut rounds, normalization, `q` reduction, terminal solve, SCC cycle classification |
| Executable proof audit | `ALBF_ENABLE_RUNTIME_PROOF_CHECKS`, `RuntimeProofCheckStats` | Exact-integral phase checks, fixes-`U`, transfer, all-pairs hop reduction, base/terminal checks, final Bellman--Ford comparison, and observed-work counters |
| Earlier prototype | `shortcutting_sssp` | Exact-search structural prototype without the recursive theorem machinery |

The `layered`, `theorem_graph`, `theorem_adapter`, `theorem_normalize`,
`theorem_parameters`, `theorem_potential`, `theorem_shortcuts`, `invariant`, and
`almost_linear` tests exercise these boundaries separately. The end-to-end
test additionally checks deterministic seeded recursion, actual shortcut
insertion, reachable and unreachable negative cycles, predecessor
certificates, proof-only input rejection, and randomized potential-generated
graphs.

## End-to-end executable flow

`almost_linear_bellman_ford` performs the following operations:

1. Restrict the internal graph to vertices reachable from the query source.
   This makes recursive negative-cycle handling source-local; omitted vertices
   are restored as `+INF` in the result.
2. Convert to `TheoremGraph`, apply fresh versioned Lemma 1.2 normalization,
   register retired logical negative edges with `MaintainInvariant`, and freeze
   the resulting negative-hop classification.
3. If the negative-vertex count is below the configured base threshold, use
   the exact negative-hop hybrid on the current objective view.
4. Otherwise sample each real frozen negative tail independently with
   probability `1/b`, materialize the Lemma 4.2 graph, clone the live
   maintenance forest independently in every layer, copy each child vertex's
   counters from its explicit immediate parent mapping, and recursively solve
   from labels representing the implicit universal zero source. The sample can
   be empty; this is the Bernoulli distribution stated by Theorem 2.1 and
   Corollary 2.8.
5. Project and verify the parent potential, transform the seed labels, retain a
   cumulative potential for final distance recovery, and reweight the graph and
   maintained trees.
6. Materialize the Lemma 4.8 graph, compute the historical vertex weight, run
   the epoch-stamped balanced searches only until their paired stopping rule is
   met, project the sparse settled sets and centers, and add one simultaneous
   S1--S6 batch.
7. Insert the emitted in/out tree specifications, install fresh normalization
   stars for newly negative search edges, retain old logical negative edges as
   stable macros, repair maintained trees, and refreeze hop classes.
8. Replace `q` by `q - floor(q/3)` and repeat. In a verification build, a
   cycle-free round first compares all-pairs `q`-hop distances before the
   shortcut batch with all-pairs `(q-floor(q/3))`-hop distances after
   maintenance and refreezing, requiring exact equality on the old vertices.
   At the terminal bound, compute two- and three-negative-hop labels. A
   third-hop improvement is the standard extra-relaxation negative-cycle seed;
   close all such seeds forward in the real objective in linear time. Otherwise
   project the two-hop labels and rebuild predecessors in the input graph.
9. If the theorem solver instead reports only that a reachable negative cycle
   exists, decompose the source-reachable input into SCCs. Re-run the theorem
   solver in report-only mode on each SCC that has a negative internal edge,
   mark those that report a cycle, close the marked SCCs forward in the
   condensation DAG, and solve the induced clean remainder for its finite
   labels. The SCC decomposition, induced-graph assembly, and condensation
   closure take `O(m+n)` bookkeeping. Candidate SCC probes are mutually
   vertex- and edge-disjoint; counting the initial full report, all probes, and
   the clean-remainder solve, direct theorem-call input sizes for the reachable
   instance sum to at most `3n` vertices and `3m` edges.

On a normal successful recursive run, no conventional Bellman--Ford oracle is
called internally. The exact negative-hop hybrid is intentionally used only
where the theorem calls for its bounded primitive, including the ordinary base
case. It runs exactly `k` negative-hop layers, where `k` is the number of
negative tails, plus one extra layer for cycle detection; this is not
conventional unbounded Bellman--Ford or a resource-driven substitution. A
verification build separately compares the base labels with an explicit
`k`-hop call. A normal terminal solve returns the two-hop labels directly;
verification mode additionally checks the terminal two-hop claim for every
cycle-free source. A recursive Lemma 4.2 negative-cycle report propagates to
the SCC classifier above. The same report-only path is used when a Real frozen
center's bounded outgoing search reaches its tail with a negative all-objective
label: the center edge plus that predecessor path is an explicit negative
closed walk, and the shortcut batch returns before mutating the graph.

## Explicit executable conventions

The following decisions fill gaps or ambiguities in v1. They are part of this
repository's algorithm and should not be attributed to the paper unless the
paper is revised to say so.

### Stable graph state and versioned normalization

Logical edge IDs are never recycled. An active edge may be retired with an
equal-weight replacement path; witnesses and replacement DAGs preserve its
meaning for historical trees. Batch replacement validates dependencies and
cycles before committing.

Every round normalizes all currently negative search edges with fresh entry and
exit vertices. A retired negative edge remains an inactive stable macro with
the exact three-edge replacement

```text
logical tail -> entry -> exit -> logical head,
```

where only the center edge is a negative hop. Reusing old centers can make an
S4/S5 shortcut collide with another live negative head or cross two negative
centers. Fresh versioned stars avoid those cases. Inactive macros retain their
historical hop class even when active edges are reclassified from their current
sign at a round boundary. The shared connector and center carry zero semantic
signature, while each private spoke inherits the retired edge's full signature;
the replacement therefore preserves objective defect and both isolation sums.

### Role, visibility, and recursive constraints

Real versus auxiliary role is separate from objective, search, and potential
visibility. This permits an auxiliary edge to constrain a search or Johnson
potential without becoming part of the original shortest-path objective.

The Lemma 4.2 repair used here promotes every active non-frozen search edge,
including auxiliary ones, to a recursive potential constraint; shifted frozen
edges are constraints as well, and the sampled connector edges are the only
negative edges in the recursive objective. This resolves an ambiguity about
already-fake edges but is an implementation policy, not a proved reading of
v1.

Canonical objective defect is remapped in the same role context. A copied,
shifted, or sampled-negative edge that enters the recursive objective as Real
has zero child defect while retaining its two isolation lanes. An active
same-layer shadow that is only an Auxiliary child constraint has defect one,
and an inactive child macro gets the exact summed defect of its mapped
replacement DAG. Thus a child's semantic signature describes its child
objective rather than blindly copying the parent's role bit.

Owned maintenance boundaries require one further path-local step. Forests are
copied bottom-up by level, and each boundary signature is recomputed from its
mapped root-to-leaf path. The promoted recursive record is reused when that
signature agrees. If role remapping changes the path defect, the owner instead
gets an Auxiliary boundary clone with the recomputed signature, and every
higher-level forest occurrence is routed through that same clone. This keeps
reverse-dependency retirement and later replacement composition attached to
one physical owner record. Root-to-leaf signatures are reconstructed with one
child-sized dense workspace allocated once per Lemma 4.2 child construction;
epoch stamps and touched adjacency buckets make all later work deterministic
and proportional to copied forest edge occurrences plus boundary leaves, not
the child vertex count once per tree.

The paper's universal source is represented by one finite zero-distance seed
for every layered vertex instead of by physically adding a source and zero
edges. Recursive seed labels are transformed under every projected potential
and final labels are shifted back by the accumulated parent potential.

### Frozen hops, canonical paths, and shortcut aggregation

Negative-hop class is frozen independently of current numeric sign during a
round. A valid reweighting can therefore make a frozen edge nonnegative without
immediately changing which layered transitions it represents.

The paired Lemma 4.8 searches allocate forward/backward Dijkstra arrays once
and reuse them across negative centers with epoch stamps. They settle only until
the balanced stopping inequality is certified, retain sparse processed sets,
and expose queue-pop/edge-scan work. The direct S1--S6 `d^0`/`d^1` searches
likewise stop at their strict thresholds and reset only touched labels. The
projected Lemma 4.8 sets are checked as supersets of those direct settled sets.

Every theorem edge carries a semantic canonical signature with three additive
components: `objective_defect`, `isolation_primary`, and
`isolation_secondary`. A primitive Real edge contributes zero objective defect
and a primitive Auxiliary edge contributes one; zero-defect paths are therefore
preferred without the non-prefix-compatible `all_objective` Boolean. One
`uint64_t` graph seed and the stable edge ID feed domain-separated pseudorandom
functions for the two isolation atoms. Checked two-word unsigned addition
accumulates every component, so no modular wrap can reverse an ordering after
both candidate paths receive the same extension.

The direct-search key is lexicographic by distance, the complete semantic
signature (defect first), hop count, and two checked additive encoding sums.
The encoding atoms are fresh for each physical edge record and distinguish
current encodings of the same semantic path; the immediate parent edge is
consulted only when the entire preceding key is equal. All components before
that final equivalence tie are additive under common prefix or suffix
extension. S2/S3 boundaries and S4/S5 candidates construct this rank from the
complete prefix/suffix and boundary edges, so candidate aggregation does not
fall back to a suffix-local edge ID.

When an S4/S5 or maintenance certificate needs a complete path, each
predecessor node creates an inactive logical macro whose replacement has
constant fan-in (the shared parent macro plus one physical edge). These macros
never enter an objective/search/potential view; later witnesses share and
expand their replacement DAG. A represented edge's semantic signature must
equal the exact sum on its witness, and retirement requires the same equality
for its replacement path. Normalization, recursive copies, S2--S5, path
macros, maintenance suffix macros, and recreated frontier shortcuts all pass
explicit zero, inherited, or summed signatures so those checks compose across
transformations. Encoding sums intentionally need not survive a change of
physical representation.

This is a constant-word executable isolation convention, not a transcription
of an isolation scheme specified by v1. Both isolation lanes (and the encoding
lanes) derive from the same 64-bit run seed, so the canonical-tag randomness has
at most 64 bits of entropy; the two displayed lanes do **not** create an
information-theoretic 128-bit collision event. Reproducible seeded runs are
fully deterministic. Verification builds attach a separately
domain-separated two-word additive shadow that does not participate in
ordering: if a normal fixed-width rank ties while the shadow differs, the run
throws. This detects an encountered collision but is not a retry protocol, is
still derived from the same run seed, and cannot establish failure probability
`n^-C` for arbitrary `n` and `C`. The convention is therefore not a full
canonical-path or complexity certificate for the paper.

Incidence-generated S2/S3/S4/S5 candidates are aggregated by endpoint, role,
visibility, and sign class, retaining the minimum-weight contributor and its
witness. This is needed to reconcile incidence loops with bounds stated in
terms of distinct boundary vertices. S4/S5 store compact exact old-graph
witnesses through shared macros; S2/S3 retain parent/boundary associations
because their new Steiner endpoint prevents the underlying path from being a
literal same-endpoint witness.

S6 and clamp-equality edges are auxiliary search/potential constraints. Their
structural signature has one objective-defect unit and zero isolation mass. A
clamp equality may temporarily violate the normalized negative-incidence
condition, so the driver immediately performs versioned normalization before
another search or full validation. If a frozen center has become nonnegative,
the paper's interval `[0,-w(e)]` is empty; this implementation skips that center
and lets it disappear as a negative hop at the next refreeze.

### Executable `MaintainInvariant`

The search layer supplies explicit predecessor arborescences to
`insert_tree`. The maintenance layer records every live tree-edge occurrence,
validates each requested union replacement DAG once, streams paths in tree
order, memoizes exact macro-to-tree segments as constant-size endpoint jumps,
repairs in increasing Steiner-level order, updates each tree's `Delta` under a
potential, finds the first threshold crossing, retires and recreates frontier
shortcuts, and propagates changes to higher trees. Old normalized negative
roots are permitted as atomic stable macros so that their supposedly
nonnegative suffix is not polluted by a later normalization gadget.

Repair also accumulates the root-to-node semantic signature. It can retain an
existing tree intersection only when both weight and signature agree, and a
new frontier shortcut is Real exactly when that particular root-to-frontier
signature has zero objective defect. This is path-local: an auxiliary branch
elsewhere in the same maintained tree does not demote an all-objective
frontier.

These data structures make the prose routine executable and locally checkable.
The replacement repair itself is output-sensitive in the live tree plus the
reachable replacement DAG; adversarial shared-suffix tests enforce that it does
not flatten the same path per logical root. Lemma HC in
[`PROOF_COMPLETION.md`](PROOF_COMPLETION.md) supplies the omitted global charge:
each positive-level occurrence is assigned to its unique boundary owner and an
unfolded level-zero edge/history event. Insertions, pruning, frontier moves, and
replacement propagation are then charged to raw search/history tokens.

The same boundary applies to shortcut construction. The strong and direct
search routines run once per negative center; on an arbitrary legal theorem
state their standalone work can be `Theta(k M_layered)` and `Theta(km)`, and
compact path macros plus retained candidate contributors scale with raw
settled vertices/incidences rather than only the final endpoint-aggregated
shortcuts. A naive recursive clone would also index the entire retained
historical edge domain. The implementation now enumerates an explicit active
index and uses sparse parent-to-compact and boundary-owner maps, so child
construction is proportional to the live replacement closure. The proof
completion charges raw work rather than only endpoint-aggregated output and retains the conservative
`~O(m0 h^2 b^3)` bound. This is sufficient because `h=polylog(n)` and
`b^3=n^o(1)`.

### Historical vertex weights

The Lemma 4.2 bridge supplies an explicit parent vertex for every child vertex.
Each child copies the forward/backward counters of that immediate parent once.
The code deliberately does not chase a transitive canonical-original identity
or aggregate all copies with the same ultimate ancestor. The implementation
uses the explicit fixed coefficient `h*b*log2(n)^16`. All weights are rescaled
together only to avoid `double` overflow; positive common rescaling does not
change balanced scheduling.

The paper does not state `C` or prove this immediate-parent inheritance and
tree-state convention. Lemmas RT and HC in the proof completion make both
rules explicit. Exponent `16` matches the paper's requirement that the exponent
be fixed, but the manuscript does not establish that this particular value is
sufficient.

## Paper parameters versus engineering parameters

For an instance with `n` vertices, the no-override profile uses

```text
b = ceil(2^sqrt(max(1, log2 n)))
h = ceil(max(1, log2 n)^10)
base_negative_vertices = b
lambda_log_exponent = 16
```

Base-two logarithms, unit leading constant for `h`, and the fixed exponent `16`
are reproducibility choices. Statistics call this the paper parameterization
only to distinguish it from caller overrides; the label does not certify that
the paper's unspecified sufficiently large constants have been met.

Any explicit `b`, `h`, base-threshold, or `lambda_log_exponent` override is
reported as a non-paper engineering profile. An explicit `b` must be at least
two; accepting `b=1` would make Bernoulli sampling nonshrinking and formerly
required an alternate exact solve to terminate. The CLI exposes the last
choice as `--lambda-log-exponent`. The default benchmark deliberately uses
`b=2`, `h=1`, and base threshold `1`, because materializing the literal
`Theta(log^10 n)` layers is impractical even for modest inputs.

The library and `albf_sssp` impose no materialized vertex, materialized edge, or
recursion-depth cap. The layered builders check their construction arithmetic,
but the driver does not switch algorithms when the construction is large. An
unrepresentable size throws; a representable construction is attempted and may
exhaust memory or take impractical time.
This preserves the theorem execution path for successful runs at the cost of
having no large-input availability guarantee for the explicit representation.

The library and `albf_sssp` disable full invariant validation by default. The
CLI's `--validate-invariants` opt-in walks whole historical graph/tree state
and is a debug consistency check, not an operation charged to the intended
theorem work profile. It does not compare answers with Bellman--Ford.
Verification builds force zero-tolerance phase-boundary validation and add
reference checks independently of this flag.

### Verification build and finite-run certificates

`ALBF_ENABLE_RUNTIME_PROOF_CHECKS` is a CMake build option, disabled by default.
When enabled, the solver accepts only exactly representable integral audited
weights and potentials, validates structural state with zero tolerance, checks
the Lemma 4.2 fixes-`U` inequalities, checks independent forest transfer,
disables strong-layer sign clamping, audits base and terminal hop bounds, and
compares the final public result with conventional Bellman--Ford.

For G8 in particular, every applicable cycle-free round records all-pairs
frozen-hop distances before S1--S6 at the current bound `q`, first requires
that table to equal unrestricted exact distances for every current ordered
pair, then recomputes it after maintenance, normalization, and refreezing at
`q-floor(q/3)`. Exact equality for every old ordered vertex pair is required.
Vertices introduced by one batch are grounded at the start of the next round,
or by the terminal all-source check. The verifier therefore checks the actual
semantic premise behind decrementing the counter rather than merely checking
that the integer was decremented.

`RuntimeProofCheckStats` reports aggregate arithmetic, structural, potential,
transfer, hop-reduction, bounded-base, and final-result counts. Its per-round
certificates also record realized weighted search size, the ratio to
`Lambda*h*b`, queue/edge work, raw candidates, installed records, transfer
work, maintenance work, and hop-reduction applicability. These values expose
the finite run underlying G1, but the soft-`O` and high-probability theorems
have hidden constants and cannot be converted into sound runtime thresholds.
The complete mode and field reference is in
[`RUNTIME_PROOF_CHECKS.md`](RUNTIME_PROOF_CHECKS.md).

### Failure semantics and the exact base case

The executable refuses to infer missing proof state or replace the remaining
recursive work with another solver. A projected potential that cannot be
applied consistently, rejection of an emitted shortcut tree, and a failed
maintenance splice, repair, weight, or semantic-signature check all propagate
an exception. Oversized explicit construction likewise fails through checked
size arithmetic, allocation failure, operating-system termination, or
impractical running time rather than an exact-solver substitution. Verification
obligations raise `RuntimeProofCheckError`.

A recursive child negative-cycle report and the all-objective return-to-tail
closed walk above are positive cycle-existence certificates, not unsupported
states. They propagate to the top-level SCC wrapper, which uses report-only
theorem calls on disjoint candidate SCCs and forward closure in the
condensation DAG to construct the public per-vertex classification.

The theorem base case remains different: once the number of negative tails is
at most the configured base threshold, the paper itself calls for the exact
negative-hop hybrid. Reaching that base case is a successful completion of the
intended execution path. Runtime proof status is therefore binary for a given
build: `not_compiled` in a normal binary and `passed` after a verification run
returns; any rejected obligation or unsupported state throws instead of
returning a third, incomplete status.

## Concrete v1 implementability findings

The following findings are preserved separately from the implementation
choices above. They explain why passing tests is not enough to claim the
theorem's time bound.

1. **`MaintainInvariant` is not pseudocode.** Lemma 4.19 describes pruning
   trees, replacing deleted edges by paths, and splicing those paths through
   higher levels, but gives no concrete dependency structure or update
   algorithm. Its total-time argument ends with “a simple charging argument.”
2. **Canonical isolation tags are unspecified.** The maintained canonical
   shortest paths rely on isolation-lemma tags, but v1 gives no tag range,
   inheritance rule for derived shortcuts, collision test, retry policy, or
   constant-/polylog-time comparison representation. This implementation now
   supplies exact additive inheritance and constant-word comparison through a
   three-component semantic signature and compact path-macro DAGs. It still
   does not fill the probabilistic gap: both isolation lanes derive from one
   `uint64_t` seed, so they carry at most 64 bits of entropy and cannot prove
   the paper's `n^-C` guarantee for arbitrary input size and constant `C`.
3. **Required constants are hidden.** The coefficient in the historical
   vertex weight must dominate another hidden `log^C n`; neither `C` nor the
   leading constant in `h = Theta(log^10 n)` is instantiated. The logarithm
   base is also unstated.
4. **The recursive Johnson source is implicit.** Obtaining labels that
   neutralize every relevant edge requires a universal zero-edge source, but
   its construction and projection are not specified as an executable API.
5. **One counting step changes a power of `b`.** Observation 4.14 obtains a
   `~O(m0 h^2 b^3)` term, while the following charging paragraph concludes
   `~O(m0 b^2)`. The extra `b` is still subpolynomial, but the displayed
   intermediate bound does not imply the stated next expression.
6. **Incidences and distinct neighbors are conflated.** Shortcut loops are
   incidence-based, while an edge bound counts distinct boundary vertices.
   Minimum aggregation per endpoint is needed in code but is not stated.
7. **Real/fake semantics are incomplete.** Behavior in recursive instances is
   ambiguous for already-auxiliary nonnegative edges, potential-only
   constraints, and nonnegative S6 edges.
8. **Repeated normalization has no state-transfer rule.** v1 does not say how
   counters, canonical tags, edge witnesses, and maintained trees map when new
   level-zero normalization copies replace an old negative edge.
9. **“Supergraph” conflicts with active deletion.** The theorem calls its
   output a supergraph, while maintenance removes or replaces active shortcut
   edges. A program needs separate logical-history, active-search, and
   witness-path semantics.
10. **The arithmetic models differ.** The proof assumes exact real arithmetic
    and strict comparisons. C++ `double`, overflow checks, and numeric
    feasibility tolerances require a rounding analysis that v1 does not give.
11. **The source contains transcription hazards.** Lemma 4.19 has `Nout` in a
    backward condition and `Tout` in an incoming-tree weight, together with
    active `???`, `TODO`, and internal author-review comments in the source.
12. **A neutralized frozen center makes the clamp interval empty.** After a
    valid potential, a frozen edge may have current weight `w(e) >= 0`, so the
    written interval `[0,-w(e)]` is empty. v1 does not say how that center is
    processed.
13. **Recursive cloning of maintenance state is underspecified.** Layered
    recursive instances copy vertices and edges, but v1 does not fully define
    how existing maintained trees, occurrences, canonical signatures, and
    historical counters are cloned or aggregated across those copies. This
    implementation copies counters from each explicit immediate parent and
    independently maps every live tree plus its required replacement closure
    into each layer. Isolation sums are inherited while objective defect is
    recomputed in the child role context; that is an executable convention,
    not text supplied by v1.

No implementation artifact is included in the v1 source archive, and no
author repository was linked or found when this audit was performed.

## What remains before a complexity certificate

A defensible claim that this concrete program runs in `m^{1+o(1)}` would still
need all of the following:

- implementation of Lemma CI's variable-width independent tag family (or an
  equivalent retry scheme) with enough entropy for arbitrary `n^-C`; the
  current one-seed fixed-width convention is insufficient;
- a code-to-proof conformance audit establishing that every executable
  shortcut/normalization corner case satisfies the expansion and unique-owner
  premises used by Lemmas RT and HC; the proof completion states those premises
  and carries the conservative `b^3` term through the recurrence rather than
  relying on the manuscript's `b^2` line;
- either exact arithmetic compatible with the real-RAM proof or a complete
  floating-point error analysis.

The live-closure transfer rule, immediate-parent counter inheritance, raw
per-center/history charge, and historical-domain-free recursive scratch are no
longer open proof statements; they are specified in
[`PROOF_COMPLETION.md`](PROOF_COMPLETION.md) and implemented by the recursive
bridge.

Until those items are supplied, the strongest accurate description is:

> an exact, tested finite-`double` implementation of the paper's recursive
> theorem architecture under documented executable conventions, with no formal
> certification of the claimed `m^{1+o(1)}` running time.

## Benchmark interpretation

`albf_benchmark` runs Bellman--Ford, the earlier `shortcutting` prototype, and
the recursive `almost-linear-engineering` solver on the same
potential-generated graphs. Every candidate result is checked against
Bellman--Ford before its CSV row is emitted. Execution order rotates across
repeats, and the rows report recursion depth/calls, rounds, peak graph sizes,
shortcuts, and non-paper-parameter status.

The recursive benchmark row intentionally uses `b=2`, `h=1`, base threshold
`1`. It measures this repository's engineering parameterization, not the
asymptotic paper profile. No resource or safety substitution is available: an
unsupported state or an impractically large explicit graph stops the benchmark
instead of emitting a flagged result row. Neither a fast row nor a successful
differential test resolves the certification gaps above.
