# Implementation and benchmark notes

This document contains the detailed algorithm, parameter-schedule, benchmark,
and proof-scope notes for the repository. For the project overview and quick
start, see the [README](../README.md).

This repository contains only three things:

- an experimental C++17 transcription of [*Bellman–Ford in Almost-Linear
  Time*](https://arxiv.org/html/2607.19346);
- a conventional `O(nm)` Bellman–Ford reference;
- a reproducible differential scaling benchmark.

Graph weights, potentials, and distances are signed 64-bit integers. Every
arithmetic operation that can affect a path weight is checked. The accepted
domain is the set of instances whose path labels, fixing values (including
`M` and `2hM`), accumulated potentials, and transformed edge weights all fit
in `int64_t`; the solver throws `std::overflow_error` otherwise, even if the
input edges and final answer fit. The internal 256-bit isolation-tag
accumulator is checked as well. Analysis-side vertex weights are separate
arbitrary-precision nonnegative integers, so paired searches make the
paper's smaller-side choice exactly.

The separate [complexity verification](complexity-audit.md) records the
current proof verdict. The recursion depth, fixing sizes, leaf work, and final
exponent are verified. The title bound remains conditional on a uniform
noncompounding core-potential lemma and a branch-complete current-owner
maintenance lemma, in both its capacity form and its update-cost form, plus
the paper's assumed canonical-shortest-path isolation event; none of these is
established by the v1 paper or by tests.

## Algorithm and complexity

The implementation follows the paper's recursive shortcutting construction:

1. Group negative outgoing edges so every negative vertex has one negative
   hop.
2. Sample negative vertices and solve the layered fixing instance recursively.
3. Run the weighted multi-hop paired searches and add shortcuts S2--S6.
4. Reweight, repair the insertion trees from earlier shortcut rounds, and
   repeat until a constant negative-hop bound remains.

The sample starts as independent Bernoulli `1/b` choices. A draw larger than
`ceil(2|N|/b)` is rejected so every recursive child has the required size
reduction. In the implementation's default recursive regime `|N| > b^3`,
that conditioning event has overwhelmingly high acceptance probability by
the same Chernoff bound, so conditioning changes the high-probability
guarantee only by a constant factor in the ideal independent-random-bit
model. The literal program uses a fixed-state `mt19937_64` stream selected by
a 64-bit seed, so it is a reproducible finite-machine instantiation rather
than that unbounded asymptotic probability space.

As in Section 3, auxiliary edges participate in tilde hop distances and
weighted searches, but every recursive SSSP objective excludes that
instance's `E_fake`. In a fixing child, the copied frozen-negative arcs are
the new `E_fake`; this implementation treats inherited nonnegative auxiliary
arcs as real child constraints and separately checks their feasibility in the
parent instance.

As required by Section 1.1, each round freezes its negative-edge set before
the fixing potential is applied. An edge neutralized by that potential still
counts as a negative hop until the round finishes; the signs are frozen again
only for the next round. Every hop-bounded search in the round — the weighted
multi-hop searches, the exact zero-hop and one-hop threshold searches, and the
S2/S3 boundary scan — therefore uses the frozen set.

The Steiner centers are the subset of that frozen set which is still negative
after the potential, because `Delta'_r` and the S6 arcs are only defined when
`w(r,r') < 0`. That is not a weaker guarantee. Group the frozen marks along a
shortest path into consecutive triples as in Lemma 4.12. A triple with at most
two still-negative marks already contributes at most two negative edges to the
output graph, because a neutralized mark is an ordinary nonnegative edge there
and costs no hop. A triple with three still-negative marks has all three in the
center set, so S4, S5, and the S2/S3 pair apply exactly as written. Every
triple yields at most two, which is the `h - floor(h/3)` the round claims.

The implementation detail that matters for the edge bound is the scope of
`E_0`. Each call to the recursive solver captures its input edge set once,
after the linear-size I1 normalization and before its first shortcut round.
That immutable local `E_0` is used by every later round in that instance; it
is never reset to the growing current graph. A recursive fixing instance
captures its own input `E_0` when that child starts. This is enough for a
per-instance shortcut bound; resetting the measure at each child is not, by
itself, a bound in terms of the root input.

Section 4.5's unfolding argument is analytic, so the code does not attach an
origin ID to every shortcut. It does retain the state needed by the argument:
each S2/S3 owner stores its insertion-time incoming and outgoing shortest-path
trees. After a valid reweighting, path labels change only by their endpoint
potentials. Section 4.6 maintenance therefore:

- updates those labels by telescoping potentials;
- prunes a tree at the first vertex crossing its strict threshold;
- represents removed lower-level shortcuts as persistent borrowed path
  ranges, exposing physical arcs only until the strict threshold is reached;
- batches shared borrowed ranges within one owner by Euler intervals,
  including recursively nested ranges, merges intersections by lexicographic
  `(weight, tag)` order, and rejects any managed replacement whose complete
  canonical label changes;
- installs the new nonnegative boundary edge.

Within one owner, a shared path is processed by its union of relevant arcs
plus per-boundary/per-level metadata, rather than once in full for every
leaf. Each materialized occurrence is removed at most once within an
instance. Recursive layered copies receive independent remapped copies of the
trees, so a tree cannot follow a cross-layer connector. This is the executable
prune/splice realization of `MaintainInvariant`; the separate question of
charging all such copies across the recursion tree is discussed below.

Section 4.6 uses lexicographic `(weight, tag)` labels. Primitive canonical
arcs receive 192 random bits in a checked 256-bit accumulator; copies preserve
their tags and representation-only split arcs contribute zero. Each S2/S3
owner draws one fresh offset for each direction. A managed boundary
representing insertion-tree path `P` stores

```text
tag(boundary) = owner_direction_offset + tag(P).
```

If maintenance cuts `P` at a new boundary, the new boundary carries the same
offset plus the prefix tag and its borrowed suffix contributes the remaining
path tag. The offset therefore occurs exactly once before and after
replacement, so both integer weight and aggregate tag are identical.
Persistent replacement records are keyed by the removed edge's exact
`(owner,endpoints,weight,tag)` label and reject any change to that old edge. An
old boundary and a newly reached threshold leaf can share owner/endpoints while
being different generations with different labels; input and rebuilt labels
are therefore stored separately, while all uses within the rebuilt generation
must agree. Conditional on the isolation event, an accepted replacement
preserves the globally canonical label; it need not search unrelated graph
edges.

Reweighting changes only the integer component. A detected equal-label,
different-parent collision restarts with the same algorithmic sample stream
and a fresh, deterministically derived tag stream, so a fixed nonzero seed
remains reproducible. The fixed entropy and the collisions that can be
detected locally do not constitute a complete certificate for every bad
isolation event. This is a practical finite-machine instantiation, not the
paper's arbitrary `1-n^-C` guarantee for every constant `C`; a literal
arbitrary-size version would grow the random tag width with the input.

### Root-input complexity bridge

A per-node statement of the form `soft-O(M b^2)` cannot simply be substituted
at every recursive level. With `D = log_b(k)` levels, the naïve product is

```text
(b^2)^D = k^2,
```

which is polynomial rather than subpolynomial. The state has to be split into
the core quantity that can create fresh work and the inherited tree capacity
that is only copied. The following accounting makes every multiplier explicit
and isolates the paper results and the additional semantic lemma on which the
title bound depends.

Fix the top-level reachable vertex count `N`, and write `B` and `H` for the
single default parameters chosen from `N`. At one recursion node let

- `p` be the number of directed level-zero-to-level-zero arcs, including
  parallel arcs;
- `n` be the total number of work vertices; and
- `eta_bar` be the birth-relative history mass summed over physical directed
  core arcs.

For a core adjacency `e=(u,v)`, the implementation stores the forward counter
at `u` and backward counter at `v` when that adjacency is born. Its two
history contributions are

```text
count_forward(u)  - forward_birth(e)
count_backward(v) - backward_birth(e).
```

The executable lambda weight aggregates parallel arcs by neighbor pair and
uses the maximum accrued value, equivalently the earliest surviving birth.
That pair-aggregated mass is at most the physical-arc envelope `eta_bar`.
Newly emitted S4/S5 adjacencies are born at their current endpoint counters.
They deliberately do not inherit an older shortcut's age.

Normalization is different because it refines an adjacency which an older
owner may already use. Its shared `tail -> entry` prefix keeps the earliest
forward birth in the group, each `exit -> head` residual keeps its old backward
birth, and the opposite sides plus the synthetic center are fresh. This routes
each old physical directional contribution at most once; the maximum on a
shared prefix is no larger than the sum it replaces. Thus old `eta_bar` is
nonincreasing under normalization. This physical-arc envelope is necessary:
pair-aggregated history can grow by more than a factor two when real,
auxiliary, and already-nonnegative parallel arcs coexist. Fixing copies
preserve both births and therefore multiply `eta_bar` by exactly the copy
count. For a sufficiently large fixed exponent `a`, use the analytic
potential

```text
Phi = p + B*n + eta_bar/(H^a*B).
```

The code implements the corresponding pair-aggregated scaled vertex weights
without floating-point arithmetic; their history total is bounded by
`eta_bar`. The baseline uses the immutable input core-edge count, not inherited
noncore edges; the degree term uses the current core degree; and the history
terms use the accrued values above. The strong graph also has two bridge
vertices per center, both projected to the center tail.
For `C = 2*h_effective + 3`, its unscaled total projected weight is

```text
Lambda_strong =
    C * sum_v lambda(v) + 2 * sum_center lambda(center_tail).
```

After clearing the denominator, a strong-graph vertex receives

```text
2*m_strong * lambda(project(vertex))
  + degree_strong(vertex) * Lambda_strong.
```

Thus the bridge vertices and zero-weight Steiner copies are included in the
paired-search smaller-side choice even though their base `lambda` is zero.
The uniform local inequality required by the global recurrence is

```text
Phi_after <= H^O(1) * Phi_before.                 (1)
```

Here `H^O(1)` has a fixed exponent; it cannot hide one `H^O(1)` loss for each
of `O(log N)` rounds. The v1 paper does not prove (1). In its displayed
Lambda induction it subtracts the baseline and degree-growth terms to define
`Lambda'`, then applies a search bound stated for the full `Lambda` as though
it were a bound in terms of the smaller `Lambda'`. The stated lemma therefore
permits an `H^O(1)` loss per round. A noncompounding amortization may repair
this, but neither the paper nor this repository supplies it. Equation (1) is
an explicit proof premise, not a consequence established here.

#### Why birth-relative history pays the relevant charge

The paper passes raw counters into recursive calls but writes the base case of
its `Lambda'_0` induction as though they were zero. Birth-relative history is
the executable repair. The charge does **not** require every physical arc on
a fully unfolded maintained path to predate the owner search: normalization
can insert split arcs into an old protected negative prefix. It requires the
relevant first- or last-arc directional certificate to predate that search.

The needed terminal-edge statement is narrower. For a boundary occurrence in
the current owner `o`, charge a direct core neighbor to the degree term. For a
Steiner endpoint, recursively follow the final parent arc entering the
corresponding incoming-tree boundary; the backward case follows the first
parent arc leaving an outgoing-tree boundary. Owner levels strictly decrease,
so this reaches a directed terminal core edge `e=(u0,v0)`.

The explicit semantic lemma used here says that the terminal tail lies in the
current `o`'s strong outward insertion reach or is its protected anchor
(`center.to`); the inward statement is symmetric. The unfolding follows only
`o`'s stored snapshot and paths belonging to strictly older lower owners. The
anchor is needed when the outward limit is zero and the strong outward reach
is empty. Under that lemma, the relevant endpoint search occurs after `e`'s
directional birth, or after the transferred directional birth of a
normalization descendant:

- an owner's trees are built from the old graph, and the round's pending
  S2--S6 arcs are appended only after every search and counter increment;
- an S4/S5 adjacency is born fresh and can be used only by later owners;
- normalization transfers the old forward birth only to `tail -> entry` and
  the old backward birth only to `exit -> head`;
- maintenance follows stored snapshots and strictly older lower-owner paths;
  and
- fixing copies preserve births, while new transitions and bridges occur in no
  copied tree.

Consequently the applicable `current-birth` difference contains the
owner-search occurrence used by the history charge. S4/S5 deliberately do
**not** inherit the age of the represented first or last negative edge. Such
inheritance is unnecessary because no already-created owner can use a pending
shortcut, and it would feed old history through the weighted-search bound with
an extra factor `B` on every round. This repairs inherited counters without
pretending that the paper's displayed
`soft-O(m0 h^2 b^3)` is `soft-O(m0 b^2)`: the accounting below deliberately
pays the larger `B^3` once.

#### Ghost insertion capacity

Materialized tree-node count is the wrong recurrence variable. A lower path of
length `L` can be consumed by `K` higher owners: expanding it makes
`Theta(KL)` occurrences even though the stored lower path itself has only
`Theta(L)` nodes.

For owner `o` and direction `sigma`, let `R_o^sigma` be its insertion-time
strong reach, let `a_o^sigma` be its protected anchor, and define

```text
beta_o^sigma =
    protected-prefix capacity
    + closed one-hop boundary capacity of (R_o^sigma union {a_o^sigma}).

Q = sum_(o,sigma) beta_o^sigma.
```

Occurrences are owner- and direction-indexed, so the `K` consumers above
already contribute `Theta(KL)` to `Q`. Under Section 4.6's semantic
maintenance invariant, protected-prefix nodes are counted directly, every
current nonprefix nonleaf unfolds into `R_o^sigma union {a_o^sigma}`, and every
leaf is a one-hop neighbor of that set. Tree vertices are unique within one
owner, giving an injection from physical tree nodes to this ghost capacity.
Euler-interval batching processes the union of shared ranges within an owner;
snapshots and persistent ranges add only an `H^O(1)` factor.

The fresh-capacity inequality needed from the unfolding/neighbor charge is

```text
Delta Q <= H^O(1) * B^3 * Phi,                   (2)
```

independently of inherited `Q`. The `B^3` is the paper's larger displayed
history bound. Direct core boundaries use the degree/volume term. Charge each
Steiner occurrence by `(o,e)`, where `o` is its current owner and `e` is the
recursively unfolded terminal core edge above. For fixed `(o,e)`, multiplicity
must inject into distinct endpoint-owner searches which occur after `e`'s
directional birth but before the current owner `o`. Each such search is counted
by the appropriate directional age of `e`; a normalization descendant is
counted from the directionally transferred birth. Keeping `o` in the charge is
essential: a charge to an unindexed edge is not injective across current
searches. A protected-anchor occurrence is included separately in
`beta_o^sigma`; the one-negative-incidence normalization gives these anchor
charges constant congestion. Conditional on the paper's unfolding result and
the explicit semantic lemma above, this gives (2). It is the root-relative
charge that the v1 text, including its Lemma 4.15 footnote, does not spell out.

The recurrence below therefore has four proof conditions: the paper's
weighted-search and unfolding events, the isolation/canonical-path event, the
uniform local inequality (1), and the explicit semantic lemma needed for (2)
that unfolding/maintenance stays in the current owner's insertion reach or
protected anchor while using only its snapshot and strictly older lower-owner
paths. Equations (1) and (2) are proof premises, not independently
machine-checked theorems. The code implements directional birth transfer and
exact-label checks, and randomized tests attack maintenance branches, but the
repository proves neither the noncompounding local potential lemma nor the
semantic lemma for every branch in `splice_tree`.

#### Fixing transfer and global recurrence

Let `z=|S0|`, let `f` be the frozen negative-arc count, let `u` be the sampled
count, and let `C=2*h_effective+3 <= 2H+3`. One fixing child has exactly

```text
n' = C*n + 2*u
p' = C*p + (C - 1)*(f + z) + 3*u
eta_bar' = C*eta_bar
Q' = C*Q.
```

Here `f<=z<=n` after normalization, old `eta_bar` is nonincreasing under
normalization, and `u<=ceil(2f/B)` by rejection sampling. New transition,
vertical, and bridge arcs have zero accrued history.
Therefore

```text
Phi_child <= H^O(1) * Phi_parent,
Q_child <= (2H+3) *
           (Q_parent + H^O(1)*B^3*Phi_parent).   (3)
```

There are `R=O(log N)` recursive children per node. The recursion depth is

```text
rho_B = 2/B + 1/B^3
D <= 1 + ceil(log(k_root/B^3)/log(1/rho_B))
  = O(sqrt(log N)).
```

The exact `rho_B` retains the ceiling in `u<=ceil(2f/B)`; `B/3` is a simpler
valid asymptotic recursion base for sufficiently large `B`.

If `S_d` and `U_d` are the sums of `Phi` and `Q` at depth `d`, (3) gives

```text
S_(d+1) <= R*H^O(1)*S_d
U_(d+1) <= R*H^O(1)*(U_d + B^3*S_d).
```

Under those proof conditions, total logical state and work are bounded by the
root state times

```text
B^O(1) * (R*H^O(1))^D
  = 2^O(log^(3/4) N + sqrt(log N)*log log N)
  = N^o(1).
```

An ordinary leaf adds at most `B^3` hop layers. An implicit fixing leaf adds
`O(B^3 H)` streamed layers but does not allocate its product. Both are one
additional subpolynomial factor, not a per-depth multiplier. Depth-first
execution gives the same asymptotic bound for peak memory.

At the reachable root before normalization, `N<=m+1`. Normalization may add
two vertices per negative-tail group, so the correct post-normalization bound
is `n=O(N+m)`, not literally `n<=m+1`; also `p=O(m)` and
`eta_bar=Q=0`. Hence `Phi_root=O(m+B*(m+1))=m*N^o(1)`. Conditional on all four
proof conditions stated above, the recursive reachable-instance algorithm
therefore uses

```text
time  = m^(1+o(1))
space = m^(1+o(1)).
```

The dense result additionally needs `Theta(n_declared)` output work and
storage. Fixed 192-bit tags are the finite-machine caveat described above.

### How the hop bound is chosen

The paper uses

```text
b = ceil(2^sqrt(log2 n))
h = Theta(log2(n)^10).
```

Its particular `log^10 n` expression is sufficient for two different parts of
the proof:

1. `h` must eventually dominate the fixed polylogarithmic lengths needed by
   the unfolding and weighted-search arguments.
2. Multiplying the `O(h)` layered expansion through
   `D = O(sqrt(log n))` recursion levels must still contribute only `n^o(1)`.

A literal `log^10 n` layer count is astronomically large at ordinary machine
sizes. The implementation therefore uses the following single generalized
asymptotic schedule:

```text
L = log2(max(n, 2))
H(n) = ceil(2^(2 * L^(1/4))).
```

Here `n` is the number of vertices reachable from the requested source. `H(n)`
is computed once at the top-level call and reused unchanged in every recursive
instance. It never depends on the graph family, measured running time, edge
order, density, or whether Bellman--Ford would be faster.

Under the proof conditions stated in the root-input bridge above, recursive
instances remain root-`n^(1+o(1))` in logical size, so their logarithms remain
`O(log n)`.
The top-level `H(n)` then eventually dominates every fixed polylogarithmic
requirement in a child instance; recomputing a smaller hop bound inside the
recursion is unnecessary.

For every fixed constant `C`,

```text
H(n) / log^C(n) -> infinity,
```

so it eventually dominates `log^10 n`, the `O(tau^4)` unfolded paths in
Section 4.5, and any other fixed polylogarithm hidden by the analysis. At the
same time,

```text
(H(n)^O(1) * polylog(n))^D
  = 2^O(L^(3/4) + sqrt(L) * log(L))
  = n^o(1).
```

Any fixed power of `H`, such as an `H^2` factor absorbed in one recursion
level, obeys the same calculation. Thus replacing the paper's polylogarithmic
`h` by `H` preserves the subpolynomial contribution of the logical layer
factors in the bridged recurrence. This is a rederived generalization of the
paper's parameter choice, not the literal `Theta(log^10 n)` instantiation.
The constant `2` controls finite-size behavior but does not change this
`H`-factor conclusion.

For orientation, the configured values are:

| source-reachable `n` | configured `H(n)` |
| ---: | ---: |
| 4,096 | 14 |
| 8,192 | 14 |
| 16,384 | 15 |
| 32,768 | 16 |

The word “eventually” matters: this is an asymptotic statement. At practical
64-bit input sizes, `H(n)` is much smaller than `log^10 n` and can also be
smaller than the worst-case `tau^4` bound from the paper. The benchmarks
exercise the finite prefix of the generalized schedule and provide
implementation and scaling evidence; they are not a direct finite-size
instantiation of the paper's literal `h = Theta(log^10 n)` choice.

The configured value is only an upper bound on logical layers. If the current
recursive instance has `k = |E_hop|` frozen negative-hop arcs, the strong
construction uses

```text
h_effective = min(H(n), max(k, 1)).
```

On an instance without a reachable negative cycle, an optimal walk can be
made simple and therefore uses at most `k` frozen negative arcs; layers beyond
`k` duplicate the last useful layer. The strong graph represents
`h_effective` incoming hops and `h_effective + 1` outgoing hops, for
`2*h_effective + 3` copy layers in total. The fixing call therefore uses
`h_fix = h_effective + 1`; its symmetric layout has the same
`2*h_effective + 3` copies. Strong search physically materializes them.
Fixing has the same logical count; an already-terminal fixing child is
streamed, while a nonterminal fixing child is still materialized. This
additive one is `Theta(H)` and does not change the layer factor. The clamp is
an exact structural simplification, not a family-specific fallback.
`AlmostLinearStats::hop_bound` and the benchmark CSV report the configured
`H(n)`, while peak statistics report the explicit-equivalent logical shape,
not resident memory.

Setting a nonzero `AlmostLinearOptions::hop_bound` bypasses this selection.
Such a run is reported as an explicit override because the library cannot
infer how one manually supplied value scales across a sequence of inputs; the
label does not by itself claim that a user-defined schedule is mathematically
invalid.

The coefficient written as `log^(C+1)(n)` in Observation 4.13 hides an
unspecified fixed constant `C`. The code reuses `H(n)` for that guard. It
eventually dominates `log^C n` for every fixed `C`, and—unlike a generic
per-call `n^o(1)` guard—its product across the recursion depth remains
`n^o(1)`. These are arbitrary-precision analysis weights only; graph weights
and returned distances remain signed 64-bit integers.

Hop-bounded relaxations also stop when a layer changes no label, since every
later layer would then be identical. The finite-hop clamp and the paper's
shortcutting analysis are justified on instances without reachable negative
cycles.

The paper intends its weighted-search and unfolding lemmas to bound one
instance's shortcut growth by `|E_0|^(1+o(1))`. Its Lambda proof does not
establish the uniform noncompounding inequality (1), so the recurrence above
treats that local statement as a premise. The core/ghost split states the
additional root-relative conditions needed to compose local work through
`O(sqrt(log n))` recursion levels.

The exact base case is widened from the paper's `b` to `b^3`. The
implementation's binary heaps give
`O(b^3 (m + n) log n) = soft-O((m + n)b^3)`. In a source-reachable active
component, `n <= m + 1`, so this is
`m * 2^O(sqrt(log n)) = m^(1+o(1))` for a nontrivial leaf. Both thresholds
therefore have the same local leaf complexity, and the choice between them
trades exponent constants:

- widening `b -> b^3` multiplies the leaf scan by `b^2 = 2^(2 sqrt(log n))`;
- it also removes `2 log(b) / log(b/2)` recursion levels, and every level
  multiplies *every* instance below it by the `2h+3` layer copies.

At `n = 10^9` the schedule is `b = 45`, `h = 26`, so widening costs a factor
`b^2 = 2025` at the leaves and saves about `2.45` levels of `55x` expansion —
roughly `1.8 * 10^4` in logical layer copies. That is only a finite-size
comparison of these two displayed factors, not a universal performance result:
asymptotically the added `b^2 = 2^Theta(sqrt(log n))` leaf factor eventually
dominates the constant number of avoided
`H = 2^Theta(log^(1/4) n)` layer factors. The wider base is not a small-input
escape hatch: it selects no different algorithm, inspects no graph family, and
reads no measured time.
Thus the default is a single generalized schedule rather than a hybrid; it
does not switch to conventional Bellman--Ford or inspect measured behavior.
Its leaf and logical-layer factors are subpolynomial. The global statement is
conditional on the proof conditions in the root-input bridge above. Explicit
nonzero values for `b`, `h`, or the base threshold are supported for tests and
engineering experiments, but are reported as non-asymptotic overrides. Note
that a fixed explicit `b` is not
merely a constant-factor change: the recursion depth becomes `log_b(n)` and the
layered expansion `(2h+3)^log_b(n)` is then a *polynomial* factor, which is why
those runs are labelled `explicit_non_asymptotic` and are coverage evidence
only.

### Which regime a given input reaches

The widened base case has a visible consequence that the scaling numbers below
do not by themselves reveal. Under the default schedule an instance only starts
a shortcut round once it has more than `b^3` negative vertices, and a fixing
child only recurses again once `|N|/b > b^3`, that is past roughly `b^4`.
At sizes a 64-bit machine can run in seconds those thresholds bite:

| source-reachable `n` | `b` | `b^3` | `b^4` |
| ---: | ---: | ---: | ---: |
| 8,192 | 13 | 2,197 | 28,561 |
| 19,683 | 14 | 2,744 | 38,416 |
| 66,429 | 17 | 4,913 | 83,521 |

In the included CSV, every chain sample reaches logical depth 1 and executes
exactly one shortcut round. Random sizes 768 and 1,152 remain at depth 0;
larger random samples reach depth 1, but 20 of those 21 rows execute zero
shortcut rounds. No row reaches depth 2, a second shortcut round, or Section
4.6 maintenance. The chain curve therefore measures one shortcut round, while
the random fit mostly measures terminal fixing and search work. Neither curve
exercises the cross-iteration history charge or invariant maintenance.

That regime is not a fallback—it is the algorithm answering from its exact
base case. Coverage of Sections 4.5 and 4.6 comes from the test suite
(`test_iterative_shortcutting_regime` pins nested recursion, repeated rounds,
and a maintenance rebuild; `test_higher_tree_path_splicing` pins the
higher-tree splice) and from explicit small
`--branching-factor`/`--base` benchmark runs, which are labelled
`explicit_non_asymptotic`. Every benchmark run prints a `coverage` line saying
which regime it actually reached.

For a source-reachable active component, the exact relation is
`n_reachable <= m_reachable + 1`. `DirectedGraph` indexes only vertices that
actually have outgoing edges, and `almost_linear_bellman_ford_sparse` returns
only finite source-reachable labels. Let `M` be the total number of stored
public edges and `m` the number whose tails are source reachable. Building the
public index and inducing the reachable graph still scans all `M` edges, at
`O(M log M)` time and `O(M)` input/index storage, independent of the declared
vertex universe. A test exercises the API with `vertex_count() = 10^9`. The
dense overload necessarily spends `Theta(n_declared)` time and space to return
one label per declared vertex. Conditional on the proof premises in the
root-input bridge, the public bounds are
`O(M log M + m^(1+o(1))) = M^(1+o(1))` for the sparse overload and an
additional `Theta(n_declared)` for the dense overload.

This removes the billion-vertex-ID-universe problem, but not the cost of a
billion *reachable* vertices. The base `WorkGraph` alone needs about 24 GB for
its three eight-byte vertex arrays and another 16 GB for its two CSR offset
arrays, before edges, labels, heaps, and results. `StrongGraph` remains
explicit: at the default `H=26`, its 55 copies need at least roughly 1.32 TB
plus 0.88 TB for those arrays. A nonterminal fixing child is explicit too.

Terminal fixing is now implicit. When the sampled child is already within the
configured base, `FixingLeafLayout` evaluates the same `2h+1` copy product and
connector topology directly from the parent representation without allocating
copied edges, owners, or insertion trees. It consumes the same isolation-tag
stream and reports the explicit product's logical recursion, peak,
edge-volume, and tree-volume statistics. Differential tests compare the
returned potential, non-scan logical statistics, algorithmic random state, and
tag stream against explicit materialization; `edge_scans` intentionally
measures the work actually performed and is not compared.

General nonterminal fixing is harder: reweighting makes copies diverge,
normalization splits individual copies, and new shortcut owners may cross
layers. Avoiding physical copies there requires potential-invariant raw edge
and tree labels plus versioned overlays for changed edges, owners, and
replacement paths. Strong search could likewise decode its read-only product
arithmetically, but does not yet do so. The `10^9` test therefore validates a
sparse declared ID universe only; this implementation does not support a
billion reachable vertices.

The implementation also reports reachable negative cycles in its tested
cases, using recursive hop-bounded probes, and never invokes Bellman–Ford
internally. The paper's shortest-path hop-reduction proof does not by itself
establish completeness of this extension after the hop certificate reaches
two. Bellman–Ford remains a separate reference implementation and computes
the exact downstream `-INF` closure.

## Build and test

```sh
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build
ctest --test-dir build --output-on-failure
```

The tests compare both solvers on deterministic and randomized signed-integer
graphs, including parallel edges, unreachable components, zero cycles,
reachable and unreachable negative cycles, recursive fixing copies, and
multiple insertion-tree prune/splice updates. Two of them pin the parameter
regime described above: `test_default_schedule_stays_in_base_case` asserts that
a sub-`b^3` instance answers without shortcutting, and
`test_iterative_shortcutting_regime` asserts that small explicit parameters do
reach nested recursion, repeated shortcut rounds, and a Section 4.6 rebuild —
and that the answer still matches Bellman–Ford there.
`test_implicit_fixing_leaf_matches_explicit` adds 64 randomized products and a
negative-cycle product, comparing the streamed and materialized fixing
results, logical non-scan statistics, random state, and isolation-tag stream.

## Scaling benchmark

The benchmark creates sparse, source-reachable graphs using

```text
w(u,v) = reduced_cost(u,v) + potential(v) - potential(u)
reduced_cost(u,v) >= 0
```

so edges may be negative but cycles are never negative. The `chain` family
forces a shortest path with `Theta(n)` negative edges and inserts its backbone
in descending order so in-place Bellman–Ford cannot settle it in one pass;
`random` uses independent random potentials. Portable rejection sampling
makes a seed map to the same graph across standard-library implementations.
Every timed result is checked against Bellman–Ford before its CSV row is
emitted.

```sh
./build/albf_benchmark > scaling.csv

./build/albf_benchmark \
  --sizes 768,1152,1728,2592,3888,5832 \
  --family both --density 4 --samples 5 \
  > scaling.csv
```

The included three-sample run used a Release build on a 10-core Apple M5
MacBook Air with 16 GB of memory, macOS 26.5.2, and Apple Clang 21.0.0.
Wall-clock values are machine-specific; the integer work and coverage counters
are the portable part of the artifact.

Options are `--family chain|random|both`, `--sizes`, `--density`, `--samples`,
`--seed`, `--hop-bound`, `--branching-factor`, and `--base`. By default it uses
the generalized asymptotic schedule above and labels rows
`generalized_asymptotic`. Any explicit `--hop-bound`, `--branching-factor`, or
`--base` labels every row `explicit_non_asymptotic`.
CSV records `b`, `h`, the base threshold, raw negative-edge count, distinct
negative vertices (the recursion parameter), whether shortcut recursion was
actually used, both seeds, wall times, exact Bellman--Ford relaxation
passes/edge scans, almost-linear search-adjacency scans, recursion
calls/rounds, local recursion-input edge and maintenance-tree volumes, skipped
universal closures, peak edge/tree state, and the coverage
counters `max_recursion_depth`, `maintenance_rebuilds`,
`maintenance_tree_nodes_pruned`, `maintenance_tree_arc_splices`,
`shortcut_edges_added`, and `auxiliary_shortcut_edges_added`. `stderr` reports
per-size minima, medians, maxima, adjacent-size slopes, and global log-log
slopes with `R^2`, followed by one `coverage` line per family.

The two scan counters have different scopes. Bellman--Ford counts every edge
inspection in its relaxation, witness, and closure phases. The shortcutting
counter covers hop, Dijkstra, paired-search, and synthesized implicit-fixing
arc inspections, but not graph construction, normalization, copying,
owner/tree traversal, or indexing. Accordingly it is a search-volume
diagnostic, not a comparable total-operation counter. The benchmark builds the
public sparse adjacency index once before both timers, matching the old graph
API's construction-time adjacency and preventing the first solver from paying
a shared preprocessing cost.

The `coverage` line is the guard against reading more into the slopes than they
support. It reports the maximum recursion depth, shortcut rounds, and
maintenance activity observed, and answers three yes/no questions —
`iterative_shortcutting`, `nested_recursion`, `section_4_6_maintenance`. The
included run answers `no` to all three and says so:

```text
coverage family=chain max_recursion_depth=1 max_shortcut_rounds=1 \
  max_maintenance_rebuilds=0 ... iterative_shortcutting=no \
  nested_recursion=no section_4_6_maintenance=no
```

Lowering `b` and the base threshold puts the same generator into that regime at
small `n`; keep `--hop-bound` small too, since each recursion level expands the
graph by `2h+3` layer copies and a deep recursion with a large `h` exhausts
memory:

```sh
./build/albf_benchmark --family chain --sizes 64,96 --density 4 --samples 1 \
  --branching-factor 3 --base 8 --hop-bound 2
# coverage ... iterative_shortcutting=yes nested_recursion=yes
#              section_4_6_maintenance=yes
```

Those rows are labelled `explicit_non_asymptotic` and are coverage evidence,
not scaling evidence.

`h` is part of the construction and proof schedule, not a free performance
knob. An explicit fixed-hop run is labelled `explicit_non_asymptotic` and is
engineering or coverage evidence, not evidence for the default recurrence.

The `random` family is deliberately easy for the in-place Bellman–Ford
reference: its ascending backbone often lets Bellman–Ford converge in only a
few passes, so its measured work is close to `O(m)`. A pure shortcutting
algorithm should not be expected to beat that case without becoming a hybrid.
The `chain` family is the adversarial scaling comparison.

The implementation avoids several materialization costs without changing the
algorithm: universal equal labels skip a no-op Dijkstra closure; terminal
fixing streams the exact logical product; nonterminal layered graphs reserve
exact global edge capacities; fixing children carry their universal source
implicitly; reverse searches traverse the existing incoming adjacency;
paired searches use a distance-only workspace; equal analysis weights are
interned across layer copies; repeated full-edge scans are reused; and
shortcut rounds mutate their moved graph instead of deep copying it. I1
normalization always rewrites its moved graph in place, changing only grouped
negative edges, new split vertices/arcs, and affected owner trees.
Fixing-layer vertex and owner IDs are arithmetic, so no layer-by-vertex
mapping matrices or base-copy vector are stored.

Adjacency itself is a flat compressed-row index over the edge list, rebuilt on
demand rather than appended to per vertex. Every caller either mutates or
searches, never both at once — a layered instance appends its whole edge set
before anything reads it, and a shortcut round installs its new edges only
after the last paired search — so a graph is indexed a constant number of times
per round at `O(n + m)` each. That is the same total as appending into `n`
separate vectors, minus the `n` allocations, their per-vertex headers, and the
two vertex-sized cursor arrays a counting sort would otherwise need. This
reduces constants but does not make the explicit layered representation
feasible at billion-vertex scale.

These measurements are regression evidence for actual work growth, not a
proof of an asymptotic statement. They are evidence only about the regime
their `coverage` line reports: the chain family covers the betweenness
reduction, weighted searches, and one shortcut round; the random family is
mostly terminal fixing. Neither curve exercises iterative state expansion,
canonical maintenance, or the fresh ghost-capacity charge.

## Plots

`bench/plot_scaling.py` renders the benchmark CSV. It declares its own
dependencies inline (PEP 723), so `uv` resolves them without a project
environment:

```sh
./build/albf_benchmark --family both --density 4 --samples 3 \
  --sizes 768,1152,1728,2592,3888,5832,8748,13122,19683 \
  > bench/results/scaling.csv

uv run bench/plot_scaling.py bench/results/scaling.csv --out bench/plots
```

Several CSVs can be passed at once when a larger size range was measured in a
separate run. Each figure is written in a light and a dark variant:

| File | Shows |
| --- | --- |
| `runtime_scaling.png` | wall time vs `m`, log-log, per family, with fitted slopes and min--max bands |
| `speedup.png` | Bellman–Ford time / almost-linear time, against the parity line |
| `work_scaling.png` | both solvers' search scans and ALBF logical peak edge count vs linear and quadratic guides |
| `cost_per_edge.png` | wall time divided by `m` — flat is linear; rising shows growing empirical overhead |

Fitted slopes use only samples whose `max_recursion_depth` counter proves that
a logical child was evaluated. That child may be an implicit terminal fixing
product rather than a physical call to `solve_recursive`. A mixed size uses
only its logical-recursive samples for the fit, while its displayed median
still covers every sample. The plots shade sizes with no such samples.

## Layout

```text
include/albf/   graph and solver APIs
src/            almost-linear solver and Bellman–Ford
bench/          differential scaling benchmark
tests/          correctness and invariant tests
```
