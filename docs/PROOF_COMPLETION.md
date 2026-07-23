# Completion of the isolation, transfer, and charging arguments

This note supplies the three proof obligations left implicit in
arXiv:2607.19346v1.  It deliberately proves the coarser bound

```text
~O(m0 * poly(h) * b^3)
```

per shortcutting instance.  Since `h=polylog(n)` and
`b=2^sqrt(log n)=n^o(1)`, this is sufficient for the claimed
`m^{1+o(1)}` running time.  It does **not** use the manuscript's unsupported
transition from `b^3` to `b^2`.

The proof uses the following executable conventions, all of which are present
in this repository except for the fresh variable-width per-instance tags in
Section 1:

1. Every derived edge has an exact equal-weight semantic expansion represented
   by a constant-fan-in witness/replacement DAG.
2. Every maintained tree-edge use is an occurrence, and every frontier
   shortcut has one owning tree.
3. A recursive child receives the active records plus only the replacement
   closure reachable from its live forest.
4. Endpoint aggregation affects the number of active shortcuts, but work is
   charged for every raw contributor before aggregation.

## 1. Canonical isolation

### 1.1 Semantic paths

Fix one recursive SSSP instance at the instant it is created.  Its **base
records** are the active Search records supplied to that instance before its
first shortcutting round.  A semantic path is the ordered base-record path
obtained by fully expanding every derived record through its witness or
replacement DAG.  Structural connectors contribute no semantic atom.

The following invariant is required.

> **Expansion invariant.** Every derived edge has the same endpoints and
> objective weight as its semantic expansion.  Retirement replaces a record
> by another path with the same endpoints, weight, and semantic tag sum.  Base
> records are not retired within their owning instance.

Consequently, every path in every later round expands to a path in the fixed
base graph, and every base path remains available.  If there is no negative
cycle, a minimum canonical expansion is simple: deleting a positive-weight
cycle improves objective weight, while deleting a zero-weight cycle preserves
objective weight and strictly decreases the positive isolation sum.

Auxiliary paths are ordered after Real-objective paths by the additive
`objective_defect` coordinate.  This coordinate is the number of auxiliary
base atoms in the expansion, not the non-compositional predicate “all edges
are Real.”

### 1.2 Tag range and failure probability

Let `M` be the number of base records, let `N` be an upper bound on the number
of vertices that can occur in this recursive instance, and let `C>0` be the
desired failure exponent for the whole top-level call.  Independently choose

```text
xi(e) uniformly from {1, ..., R},
R >= 4 * M * N^2 * n^(C+4)
```

for every base record `e`.  Compare paths lexicographically by

```text
(objective weight, objective defect, sum xi(e)).
```

For fixed endpoints and a fixed minimum objective-defect class, apply the
Isolation Lemma to the family of simple minimum-weight base paths.  The
probability of more than one minimum-tag member is at most `M/R`.  A union
bound over at most `N^2` endpoint pairs gives failure probability at most
`1/(4 n^(C+4))` for this recursive instance.

The shortcut and maintenance constructions do not create a new semantic path
family: they only add encodings of base paths and later retire such encodings.
Because all base paths remain available, the isolated minimum base path for an
endpoint pair remains the canonical semantic path in every later round.
Steiner ports are handled inductively in creation order.  An incident Steiner
edge has a fixed expansion ending at an old vertex plus its owner/direction
port marker; comparisons between incident edges reduce to the already isolated
old-vertex path families.  Port markers are distinct deterministic coordinates
and are inherited by copies.

A top-level execution has at most

```text
(log n)^(O(sqrt(log n))) = n^o(1)
```

recursive instances.  Drawing a fresh independent tag family when each child
is created and conditioning on all earlier randomness is valid because the
child base graph is then fixed.  For sufficiently large `n`, a union bound over
the recursive calls and both path directions is below `n^-C`.  Increasing the
`+4` slack handles the finite prefix.

This is the precise place where independence is needed.  Domain-separating
several hashes of one 64-bit seed does not increase entropy and cannot replace
the tag family above.

### 1.3 Representation and word-RAM cost

All encodings of the same semantic expansion are equivalent for correctness.
The data structure may retain any one of them; the constant-fan-in expansion
DAG is the normal form used for equality and replacement checks.  A local
edge-record rank may be used as a final deterministic implementation tie, but
it is not part of the isolation event.

Every simple path has at most `M` base atoms, so a tag sum fits in

```text
ceil(log2(M*R+1) / w)
```

`w`-bit words.  For fixed `C` and `w=Theta(log(n+m))`, this is `O(C)=O(1)`
words.  Addition and comparison therefore take constant time for the theorem's
fixed failure exponent.  A concrete implementation must allocate this width
from `C`, reject overflow, and obtain the required independent random bits.

### 1.4 Canonical-isolation lemma

> **Lemma CI.** Conditioned on no isolation failure, every endpoint pair in
> every recursive instance has one canonical semantic shortest path.  Every
> shortcut witness, recursive copy, normalization replacement, and maintenance
> splice preserves its canonical sum.  Canonical choices are stable under all
> later rounds in that instance.  The probability that Lemma CI fails anywhere
> in the top-level call is at most `n^-C`.

The first statement follows from the Isolation Lemma and the all-pairs union
bound.  Stability follows from the expansion invariant and continued
availability of the base paths.  The global probability follows from the
conditional union bound above.

The repository's current `CanonicalValue` is a checked two-word value and both
displayed isolation lanes derive from one 64-bit reproducibility seed.  It
implements the expansion algebra but not the variable-width entropy premise of
Lemma CI.  Seeded deterministic runs are therefore outside this probabilistic
claim until that storage/randomness interface is replaced.

## 2. Recursive maintenance transfer

### 2.1 The live-closure object

For a parent state `G`, define:

- `A(G)`: all active logical records, irrespective of view;
- `O(F)`: all edge records named by live occurrences, owned boundaries, and
  registered stable negative macros in the live maintenance forest `F`;
- `cl(X)`: the transitive replacement closure of inactive records in `X`;
- `L(G,F) = A(G) union cl(O(F))`.

No other tombstone is observable by the recursive child.  In particular,
witness-only history that is not referenced by a live occurrence or
replacement closure is excluded.

### 2.2 Transfer algorithm

For every one of the `2h+1` copies of `G+` in the Lemma 4.2 graph, perform the
following operations.

1. Copy vertices with their Steiner level and explicit immediate-parent map.
   Copies do not chase a transitive “original vertex” when transferring
   counters.
2. Copy every record in `L(G,F)`.  Reuse the recursive-objective record when it
   already represents the same parent edge in that layer; otherwise create a
   same-layer Auxiliary shadow.  Cross-layer shifted edges and sampled
   connectors are not forest edges.
3. Recompute `objective_defect` in the child role context.  A copied record
   promoted to the child Real objective has defect zero; a live shadow has
   defect one; an inactive macro has the sum of its replacement children.
   For Lemma CI, assign fresh independent child-instance atoms after the child
   base graph is fixed: two physical records representing the same semantic
   base record in one layer share its atom, while different layer occurrences
   are distinct atoms.  Recompute inactive macro and forest-path sums
   bottom-up.  Deterministic port identities are copied, but parent isolation
   sums are not reused as the child's random experiment.
4. Recreate inactive replacement records bottom-up.  The closure is a DAG, so
   every copied record is processed once per layer.
5. Process forest owners in increasing Steiner level.  Map every tree
   occurrence within its layer.  Recompute each root-to-leaf signature.  If a
   promoted record has a different child-role defect, create one path-local
   owner clone and route all higher-level occurrences of that boundary through
   the clone.
6. Copy `Delta`, direction, root, negative head, and the forward/backward
   history counters from the explicit immediate parent occurrence.

The child has independent forest occurrences in every layer even when two
occurrences name the same semantic record.  Reverse occurrence lists are
rebuilt from those occurrences; they are never shared between layers.

### 2.3 Correctness of transfer

> **Lemma RT (recursive transfer).** If the parent satisfies I1--I4, the
> expansion invariant, and the maintained-tree invariants immediately before
> Lemma 4.2, then the transferred child satisfies the same conditions in every
> `G+` layer.  A child maintenance operation in one layer cannot mutate an
> occurrence in another layer.  Projecting a feasible child potential to the
> central copy gives a feasible parent Search potential.

Proof.  Vertex levels and same-layer endpoints are preserved by construction.
All inter-layer edges have level-zero endpoints, so they cannot violate a
Steiner invariant.  A mapped tree path has the same endpoint sequence and
numeric weight as its parent path.  Step 3 preserves the child semantic role,
and step 5 restores exact path/boundary signature equality when role promotion
would otherwise break it.  Replacement equality follows inductively in
topological order.  Separate occurrence objects and reverse lists give layer
independence.  Finally, the central copy contains every active parent Search
constraint (directly or through the repaired promotion policy), so
nonnegativity of child reduced costs implies nonnegativity of the projected
parent reduced costs.  ∎

### 2.4 Size and construction work

Write `ell = |L(G,F)|`, `f = |F|` for the number of live tree occurrences plus
boundaries, and `a` for the number of arcs in the reachable replacement DAG.
Then

```text
|V(child)| = O(h|V(G)| + |U|),
|E(child)| = O(h(|A(G)| + ell + |V(G)|) + |U|),
|F(child)| = (2h+1)f,
transfer work = ~O(h(|A(G)| + ell + a + f + |V(G)|) + |U|).
```

The tilde covers sorting stable IDs and dictionary operations.  These bounds
contain no term proportional to the largest historical edge ID.  The
implementation now maintains an explicit live-record index and uses sparse
parent-to-compact and boundary-override maps, so its recursive snapshot follows
this bound.  Whole-history validation remains a debug-only operation.

## 3. Global per-center and history charging

### 3.1 Chargeable work tokens

For a shortcutting instance, create one token for each of the following:

- a settled layered-search vertex and every scanned layered edge;
- a settled direct-search vertex and every scanned input incidence;
- every unaggregated S2--S5 contributor;
- every compact prefix/suffix macro;
- every inserted or pruned tree occurrence;
- every boundary creation or retirement;
- every replacement-DAG arc examined for an affected occurrence; and
- every record copied into a recursive live closure.

Counting the raw contributors is essential: endpoint aggregation bounds the
active output graph, not the work used to select its winners.

Let `c_t^+(v)` and `c_t^-(v)` be the number of earlier forward and backward
strong searches containing the level-zero vertex `v`.  At the start of round
`t`, assign level-zero weight

```text
lambda_t(v) = beta
              + alpha * deg_{G[S0]}(v)
              + sum_{(v,w) in E[S0]} c_t^-(w)
              + sum_{(u,v) in E[S0]} c_t^+(u),

beta  = (m0*h*b + n*h*b^2)/n,
alpha = h*b*log^(D+1)(n),
```

where `log^D(n)` upper-bounds the hidden polylogarithm in Lemma 4.8.  Steiner
vertices have weight zero, exactly as in the manuscript.

### 3.2 Original-incidence tokens

The balanced-search lemma gives

```text
sum_r lambda_t(V~_r^in) + lambda_t(V~_r^out)
    <= log^D(n) * Lambda_t * h * b,
```

and its degree augmentation charges all layered Dijkstra edge scans.  Direct
searches are strict-threshold subsets of the projected strong searches.
Because `lambda_t(v) >= alpha*deg_{G[S0]}(v)`, their level-zero incidence scans
are bounded by

```text
~O(Lambda_t) = ~O(m0*h*b + n*h*b^2).
```

The same inequality charges level-zero settled vertices and their compact path
macros through the `beta` term.

### 3.3 Steiner/history tokens

The missing charging statement can be made explicit as follows.

> **Lemma HC (history charging).** In one round, all tokens involving a
> positive-level vertex or a maintained shortcut are at most a
> `poly(h,tau,log n)` factor times
>
> ```text
> I0
> + sum_r sum_{u in V~_r^out intersect S0}
>       sum_{(u,v) in E[S0]} c_t^-(v)
> + sum_r sum_{v in V~_r^in intersect S0}
>       sum_{(u,v) in E[S0]} c_t^+(u),
> ```
>
> where `I0` is the number of level-zero search incidences.

Proof.  Give each maintained boundary its unique owner `(tree, leaf)`.  Apply
the unfolding invariant repeatedly to the owner's root-to-leaf path, always
choosing the first and last level-zero edges of the stored expansion.  Levels
strictly decrease, so this terminates at an oriented level-zero edge
`(u,v)`.  Store this edge as the boundary's charge edge.

Now consider a later token involving that boundary or one of its tree
occurrences.  If a forward search reaches the boundary from its `u` side,
charge the token to `(current center, u, v, owner backward-search event)`.
The owner event is distinct for each independently created boundary occurrence,
and it is counted by `c_t^-(v)`.  The backward case is symmetric and is counted
by `c_t^+(u)`.  Tokens already incident only to level-zero vertices go to
`I0`.

For replacement propagation, use the same charge as the retiring owned
boundary together with the higher-tree occurrence being repaired.  The reverse
occurrence index visits that pair once.  Constant-fan-in path and suffix macros
contribute only a constant number of DAG arcs per charged occurrence.  A tree
node is inserted once and pruned once; moving a frontier toward the root is
charged to the newly pruned node.  Memoized tree-segment jumps prevent a shared
replacement suffix from being expanded once per logical ancestor.  The
unfolding path and level descent contribute only the displayed
`poly(h,tau,log n)` factor.  These assignments are injective after the current
center, charge edge, and owner event are included, proving the lemma.  ∎

The two history sums in Lemma HC are exactly the sums bounded in Observation
4.14.  Retaining its displayed, conservative exponent gives

```text
history tokens per round <= ~O(m0*h^2*b^3).
```

No `b^3 -> b^2` simplification is used.

### 3.4 Growth of Lambda and of stable history

Choose `alpha` with one extra logarithmic factor over Lemma 4.8.  Swapping the
history sums as in Observation 4.14 gives

```text
Lambda_t <= (1 + 1/log n) Lambda_{t-1}
            + ~O(n*h*b^2).
```

There are `O(log n)` rounds, hence

```text
Lambda_t = ~O(m0*h*b + n*h*b^2).
```

Every new S1--S6 record, certificate macro, normalization record, tree
occurrence, suffix macro, or boundary clone is created by `O(1)` charged
tokens.  Every occurrence is retired at most once.  Lemma HC therefore also
implies

```text
total stable records H  = ~O(m0*h^2*b^3),
total live forest F     = ~O(m0*h^2*b^3),
reachable closure arcs  = ~O(m0*h^2*b^3)
```

over the whole shortcutting instance.  Operations that intentionally reweight
all stable provenance records cost `O(H)` per round, which adds only another
polylogarithmic factor.  Debug validation is excluded.

### 3.5 Recursion

Lemma RT and the preceding history bound show that one Lemma 4.2 child has

```text
m_child <= h * m_parent * n^o(1)
```

records and forest occurrences, and its construction takes the same order of
work.  Each shortcutting instance makes `O(log n)` recursive calls, while the
number of negative vertices falls by `b=2^sqrt(log n)` per recursion level.
Thus the depth is `O(sqrt(log n))` and

```text
(h log n)^(O(sqrt(log n))) = n^o(1).
```

Summing the `m_instance * n^o(1)` nonrecursive work over the recursion tree
gives `m0^(1+o(1))`.  Combining this with Lemma CI and the sampling events gives
the claimed high-probability running time for the parameterized proof-level
algorithm.

## 4. What this completes—and what it does not

The three asymptotic obligations are complete under the stated expansion,
ownership, reverse-occurrence, and fresh variable-width isolation invariants:

- canonical paths have an explicit tag range and global failure union bound;
- recursive transfer is live-closure-sized and preserves forest ownership;
- every raw per-center, contributor, maintenance, and history token is charged,
  with the conservative `b^3` bound carried through the recurrence.

For this C++ implementation, Sections 2 and 3 describe the implemented state
and work discipline.  Section 1 remains a precise implementation requirement:
the current one-seed fixed-width tags are inherited across recursive copies.
They must be replaced by fresh per-instance variable-width atoms, followed by
live-closure signature recomputation, before the executable itself can claim
the arbitrary-`n^-C` guarantee.  Exact-real versus finite `double` arithmetic
also remains a separate numerical-model issue.

## References

- Hair, Li, Li, and Zhang, *Bellman--Ford in Almost-Linear Time*,
  <https://arxiv.org/abs/2607.19346>.
- Li, Li, Rao, and Zhang, *Shortcutting for Negative-Weight Shortest Path*,
  <https://arxiv.org/abs/2511.12714>.
- Mulmuley, Vazirani, and Vazirani, *Matching is as Easy as Matrix
  Inversion*, DOI <https://doi.org/10.1007/BF02579206>.
