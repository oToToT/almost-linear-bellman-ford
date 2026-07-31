# Complexity verification

## Verdict

The cross-recursion algebra can be proved, but the repository does **not**
currently have an unconditional proof that the C++ implementation runs in
`m^(1+o(1))` time and space.

The strongest verified statement is conditional:

> In a random-bit RAM model, assume the uniform per-node core-potential bound,
> the current-owner ghost-capacity bound, and the local work/state bound
> stated below, together with the paper's weighted-search and unfolding events
> and its canonical-shortest-path isolation event. Then the recursive part of
> the sparse solver takes `m^(1+o(1))` time and peak space on a
> source-reachable instance without a negative cycle.

The global recurrence, recursion depth, fixing-product sizes, leaf costs, and
final exponent are verified below. Three local premises are not proved:

1. (P) the available weighted-search argument does not establish a
   noncompounding core-potential bound over all shortcut rounds;
2. (Q) neither the paper nor this repository proves the current-owner
   maintenance/unfolding injection for every `splice_tree` branch; and
3. (W) the per-node work/state accounting is asserted, not derived. It is the
   step that turns a bound on logical state into a bound on time, and its
   hard core is the same omitted argument as (Q).

The paper additionally assumes, rather than proves, the isolation event that
makes shortest paths canonical throughout its Section 4.6.

The fixed-width C++ program also has finite-machine qualifications which rule
out a literal arbitrary-input, arbitrary-failure-exponent asymptotic theorem.

## Parameters and state

Let:

- `N` be the source-reachable vertex count before normalization;
- `m` be the source-reachable input-edge count;
- `M` be the total number of stored public input edges;
- `L = log2(max(N,2))`;
- `B = ceil(2^sqrt(L))`;
- `H = ceil(2^(2*L^(1/4)))`; and
- the leaf threshold be `B^3`.

At one recursive node, let:

- `p` be the number of directed level-zero-to-level-zero arcs;
- `n` be the work-vertex count;
- `eta_bar` be an analytic upper envelope obtained by summing both
  directional ages over physical core arcs; and
- `Q` be the multiplicity-aware, owner-indexed ghost insertion capacity.

The implementation's history term aggregates parallel arcs by directed
neighbor pair using their maximum age. It is therefore at most `eta_bar`.
Using physical-arc mass in the proof is important: normalization can make the
pair-aggregated mass grow by more than a factor two when real, auxiliary, and
already-nonnegative parallel arcs coexist. For physical-arc mass, a grouped
prefix receives the maximum old forward age, which is at most the sum it
replaces, and each residual keeps one old backward age. The remaining sides
are fresh. Thus old `eta_bar` is nonincreasing under normalization; copied
fixing layers multiply it by their copy count, and S4/S5 arcs are born with
zero age.

For a sufficiently large fixed constant `a`, define

```text
Phi = p + B*n + eta_bar/(H^a*B)
A   = B^3*Phi + Q.
```

## Exact recursion facts

### Rounds per node

The hop certificate is updated by

```text
kappa <- kappa - floor(kappa/3).
```

Consequently a node creates at most `R = O(log N)` fixing children.

### Negative-parameter reduction

A valid potential cannot make an unfrozen nonnegative edge negative. S2, S3,
and S6 are nonnegative; a possibly negative S4/S5 edge uses an existing
negative tail; and normalization emits at most one real negative center for a
real negative tail. The negative-tail count therefore does not increase
within a node.

Rejection sampling enforces

```text
k_child <= ceil(2*k_parent/B).
```

For every nonleaf, `k_parent > B^3`, so

```text
k_child/k_parent <= 2/B + 1/B^3 = rho_B.
```

Hence

```text
D <= 1 + ceil(log(N/B^3) / log(1/rho_B))
  = O(sqrt(log N)).
```

Using `B/2` as the exact recursion base is incorrect because it drops the
ceiling. `B/3` is a valid simpler asymptotic base once `B` is sufficiently
large.

### Fixing-product transfer

Let `f` be the frozen negative-arc count, `z` the level-zero vertex count,
`u` the accepted sample size, and

```text
C = 2*h_effective + 3 <= 2H + 3.
```

The materialized fixing layout has exactly

```text
n'       = C*n + 2*u
p'       = C*p + (C-1)*(f+z) + 3*u
edges'   = C*edges + (C-1)*(f+z) + 3*u
eta_bar' = C*eta_bar
Q'       = C*Q.
```

Here `f <= z <= n` and `u <= ceil(2f/B)`. New transitions, vertical arcs,
and bridges have zero directional age.

### Leaves

An ordinary leaf uses at most `B^3` hop layers, for

```text
O(B^3*(edges+n)*log n)
```

time with binary heaps.

An implicit fixing leaf has `u <= B^3`. It performs at most `u+1` bridge
iterations, each streaming `O(H)` copy closures, for

```text
O(B^3*H*(edges+n)*log n)
```

time. It does not allocate the logical `O(H)`-copy product. These are one
outer `B^O(1)` factor, not a factor paid at every recursion depth.

## Conditional recurrence theorem

Assume that one fixed constant `c` works uniformly at every recursion node and
for every prefix of that node's shortcut rounds. Put

```text
K = H^c * log^c(m+2).
```

The required local premises are:

```text
max_prefix Phi <= K*Phi_entry,                         (P)
fresh Delta Q    <= K*B^3*Phi_entry,                  (Q)
local work/state <= K*(B^3*Phi_entry + Q_entry).      (W)
```

All three are premises; none is discharged here. Premise (Q) must be additive
in fresh `Phi`; inherited `Q` may only be copied by an `H^O(1)` factor. A bound
such as `B*Q` at each depth would make the recurrence polynomial.

The exact fixing formulas and (P)--(Q) imply, for every child `y` of node `x`,

```text
A_y <= K1*A_x
```

for `K1 = H^O(1)*log^O(1)(m+2)` containing no power of `B`. If `A_d` is the
sum over all nodes at depth `d`, the `R` children per node give

```text
A_(d+1) <= R*K1*A_d,
A_d     <= (R*K1)^d*A_0.
```

This includes all branches of the recursion tree, not merely one
root-to-leaf path.

Root normalization adds at most two vertices and two arcs per negative-tail
group. Therefore

```text
n_root = O(N+m),  p_root = O(m),  eta_bar_root = Q_root = 0,
A_0 = O(B^4*(m+1)).
```

Put `X = log2(m+2)`. Because a nontrivial reachable component has
`N <= m+1`,

```text
log2(B^O(1)*(R*K1)^D)
  = O(L^(3/4) + sqrt(L)*log X)
  = o(X).
```

It follows from (P)--(W) that recursive time and peak space are

```text
m^(1+o(1)).
```

Execution is depth first. Siblings multiply total time by `R` but do not
multiply peak space; the simultaneous parent/child chain is bounded by the
same geometric state expression.

## Why premise (P) is not proved

The v1 proof defines full vertex weight `Lambda_t`, subtracts the baseline and
degree-growth term to obtain `Lambda'_t`, and then applies the weighted-search
lemma as though the search bound used `Lambda'_(t-1)`. The lemma uses the full
`Lambda_(t-1)`. Since the subtracted terms are nonnegative and can dominate
`Lambda'`, that substitution is invalid.

The same issue is visible directly in the executable weights. Up to the
integer scaling used to clear a denominator, a round has

```text
Lambda_t
  <= p0*H*B + n_t*H*B^2 + 2*p_t*H^2*B + eta_bar_t.
```

If the weighted-search lemma hides the fixed polylogarithm `G`, it supplies
only

```text
X_t <= G*H*B*Lambda_t.
```

The baseline gives the valid but insufficient S4/S5 estimate

```text
Delta p_t <= X_t/(H*B^2) <= (G/B)*Lambda_t.
```

Its current-degree contribution permits

```text
p_(t+1) <= (1 + 2*G*H^2)*p_t + other terms.
```

This is an `H^O(1)` loss per round. Repeating that loose bound for
`R = Theta(log N)` rounds gives `H^Theta(log N)`, not `H^O(1)`. A new
noncompounding amortization may exist, but it is not supplied by the paper or
the repository.

There is also a separate exponent mismatch in the paper: its displayed
history charge is `soft-O(m0*h^2*b^3)`, but the later edge-count paragraph
invokes it as `O(m0*b^2)`.

## Why premise (Q) is not proved

The source enforces useful syntactic facts:

- managed parents are strictly older, lower-level owners;
- all current-round shortcuts are buffered until searches and counter
  increments finish;
- fixing copies owners, trees, counters, and births within one copy;
- normalization changes an old tree only inside its protected negative
  prefix; and
- replacement records preserve endpoints, integer weight, and isolation tag.

The missing semantic theorem must additionally show that every canonical
prefix produced by threshold clipping and late intersections unfolds through
the current owner's insertion snapshot and strictly older owners. It must
then inject every nonanchor Steiner occurrence charged by `(current owner,
terminal core neighbor pair)` into a distinct endpoint-owner search occurring
after that terminal pair's directional birth.

The paper asserts that maintained nonleaves remain in an insertion-time
reach, but ends the efficiency proof with “A simple charging argument”; it
does not prove this owner-indexed multiplicity injection, its anchor cases, or
its preservation through recursive fixing copies. Tests and runtime
assertions verify many necessary invariants but cannot prove the semantic
statement for all executions.

## Why premise (W) is not proved

(W) is the step that converts a bound on logical state into a bound on time.
It is asserted rather than derived. Discharging it requires, at every node and
uniformly in `K = H^c*log^c(m+2)`:

- every search, normalization, and shortcut-emission pass to touch work
  proportional to the core state it reads, with heap and indexing overhead
  inside `log^O(1)`;
- `splice_tree`'s Euler-interval batching, snapshot lookup, and persistent
  borrowed ranges to cost `H^O(1)` per unit of `Q` rather than per unfolded
  occurrence; and
- the implicit fixing leaf to stream its `O(H)` copy closures without
  materializing the logical product.

The third item holds by construction and the first is routine. The second is
premise (Q) restated as a running-time statement instead of a size statement:
it is the same object as the paper's “A simple charging argument shows that
the trees can be updated efficiently.” (W) is therefore not independent of
(Q). It is listed separately because a proof of (Q) alone would bound the
capacity without bounding the per-occurrence update cost.

## The isolation event is assumed, not proved

Lemma 4.19 carries a footnote stating that Section 4.6 assumes a canonical
choice of shortest paths, that this “can be enforced, for example, by
appending a random integer tag to each edge weight ... and then applying the
isolation lemma”, and that “the details are omitted in this subsection for the
sake of readability”. Every replacement, prune, and threshold decision in that
section depends on the canonicity. It is therefore a proof premise of the
maintenance lemma, not only an implementation detail. This repository
instantiates it with fixed 192-bit tags and exact-label rejection; the
resulting finite-machine qualification is listed below.

## Literal C++ and public-API costs

Even if (P)--(W) are proved, an asymptotic theorem about the literal program
needs a qualified model:

- sampling uses a fixed-state `mt19937_64` stream seeded by 64 bits, rather
  than an unbounded independent random-bit source;
- isolation uses fixed 192-bit random tags and does not detect every possible
  bad isolation event;
- rejection and isolation retry loops have no deterministic worst-case
  iteration bound;
- vertices, counters, epochs, and public weights are fixed-width; and
- signed path arithmetic is accepted only while every intermediate fits.

`AnalysisWeight` itself is arbitrary precision. Conditional on the
combinatorial state bound, its values have `O(log M)` bits; linear-limb
addition/comparison and schoolbook multiplication add only a polylogarithmic
bit-cost factor.

The sparse overload still scans and indexes all `M` stored input edges before
inducing the `m` reachable edges. Its public bound is therefore

```text
O(M*log M + m^(1+o(1))) = M^(1+o(1)),
```

conditional on (P)--(W). The dense overload additionally spends
`Theta(n_declared)` time and space on its output.

## Exact conclusion

The exponent calculation is verified. It proves the advertised complexity
from (P), (Q), and (W), and from the paper's search, unfolding, and isolation
events. It does not prove those premises. Until the local noncompounding
potential lemma and the branch-complete current-owner maintenance lemma — in
both its capacity form (Q) and its update-cost form (W) — are supplied, the
implementation's `m^(1+o(1))` claim must remain explicitly conditional.
