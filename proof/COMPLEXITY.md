# Running time and correctness of the solver

This is the proof of the solver's running time, followed by the argument that
its answer is right. Sections 3 to 5 are
machine-checked in [`cost/Recursion_Cost.thy`](cost/Recursion_Cost.thy)
(session `ALBF_Cost`). Sections 1 and 2 are about the code itself and are still
paper proofs. They become machine-checked when the code is refined in
Isabelle-LLVM with Time (M1–M4); see [What is machine-checked](#what-is-machine-checked).
Line numbers refer to `src/almost_linear.cpp` as of the commit that contains this file.

## Theorem

Let the input have N declared vertices and M stored edges. Let n be the number
of vertices reachable from the source, and m the number of distinct
(tail, head) pairs among their outgoing edges. Let W be the largest magnitude of
a negative weight on those edges. Write lg for the base-2 logarithm, and take
n, W ≥ 2 inside logarithms.

`almost_linear_bellman_ford` runs in time

```
O(N + M lg M + m · lg n · (lg n + min(n, lg n · lg lg n)) · lg(nW))
  = O(N + M lg M + m · lg²n · lg lg n · lg(nW))
```

`almost_linear_bellman_ford_sparse` has the same bound without the N term. If
no reachable edge is negative, there are no scaling rounds and the last term
becomes O(m lg n).

Time counts operations on 64-bit words. The 256-bit `Wide` arithmetic is a
fixed number of them. This is an upper bound. No input family is known to need
all of it.

The bound holds whether or not the answer is right. Every `throw` exits at
once, and the proof uses only conditions that the code checks before it
recurses.

### What the bound means at practical sizes

The `min` term is the number of rounds `merge` may run. That is at most
B = 128 · S, where S is the shell count defined below. B is about 4.9 million
when n + 2m ≈ 2²⁰. For any graph with fewer vertices than B, the worst-case
guarantee is therefore O(n · m · lg n · lg(nW)). That is weaker than plain
Bellman–Ford's O(nm). The polylogarithmic bound takes over only beyond several
million vertices.

## Notation

These quantities are fixed by the code:

| Symbol | Definition | Where |
|---|---|---|
| mass(v) | 1 + out-degree + in-degree in the compacted graph | 478 |
| vol(P) | sum of mass(v) over v ∈ P | 203 |
| V | vol of all reachable vertices, which is n + 2m | |
| L | max(1, bits(V − 1)), so V ≤ 2^L and L ≤ lg V + 1 | 479 |
| S | 384 · L · max(1, bits(L − 1)), which is Θ(L lg L) | 480 |
| h | 384 · L, the number of heavy-shell candidates | 272 |
| B | 128 · S, the cap on rounds of `merge` | 469 |
| d_P | min(d, 4·\|P\|) for a call `potential(P, d)` | 438 |

Since n ≤ m + 1 and m ≤ n², V = Θ(m) and lg V = Θ(lg n).

## 1. Work outside the recursion

| Step | Where | Cost |
|---|---|---|
| Sort the adjacency index | `DirectedGraph::ensure_index` | O(M lg M) |
| Three alternating scans (dense entry, only if N ≤ M + 1) | `bellman_ford.cpp`, `try_alternating_scans` | O(N + M) |
| DFS with a `std::map`, merging parallel edges | 102–139 | O(M lg M) |
| Scan in DFS order | 141–162 | O(m) |
| Scaling rounds: at most bits(W) + bits(n) + 1 ≤ lg W + lg n + 3 | 504 | each O(n + m) plus one call to `potential` on all vertices with d = 4n |
| Final Dijkstra with a binary heap | 518–539 | O(m lg m) |
| Output | 587–589, 609–614 | O(n) sparse, O(N) dense |

So everything except the recursion costs O(N + M lg M + m lg(nW)). It remains
to show that one top-level call to `potential` costs O(V lg V · (lg V + min(n, B))).

## 2. Cost of one call, without its children

**Lemma 1.** Consider a call on P with x = vol(P), whose children have total
volume Σ. It costs O(x lg x + R · (x + Σ)), where R = min(B, |P| − 1) + 1.

- **Bellman–Ford passes** (441–457). At most 16 passes over the out-edges of P,
  so O(x).
- **`split`** (287–341).
  - **One ball.** A ball with budget b settles vertices of total mass at most b.
    So it scans at most b edges, makes at most b + 1 heap operations, and costs
    O(b lg b). Each `light_shell` iteration that does not return consumes at
    least one settled vertex, so its loop costs no more than the ball.
  - **One center.** The budget doubles until one side is accepted. Suppose
    side s is accepted at budget b > 1. Then at the previous budget, which is
    at least b/2, side s was neither light nor heavy (a heavy side is never
    retried), so it was cut short. Its accepted pad therefore contains every
    vertex that the smaller ball settled, plus the vertex that overflowed it.
    So the pad's mass is more than b/2. The light test keeps a pad within
    25/24 of its core. All balls for this center therefore cost
    O(core · lg x).
  - **All light centers.** Cores accepted on the same side are disjoint,
    because each ball skips vertices already banned on its side. So all light
    centers together cost O(x lg x).
  - **Termination.** At budget x a ball can never be cut short, because it
    settles distinct vertices of P. So each side is light or heavy by then,
    and the doubling loop ends.
  - **Heavy end.** At most one center ends with both sides heavy. That center
    and its two `heavy_shell` calls (budget x) cost O(x lg x). Building the
    pieces costs O(x).
- **`merge`** (343–431).
  - **Copy graph.** A vertex in k children has k copies. Each copy gets one arc
    per out-edge inside P. So there are at most Σ arcs and Σ copies.
  - **One round.** A round allocates 1 + 2|P| + Σ(2|C| + 2) buckets. It then
    sweeps the buckets, processing each copy at most once. That holds because
    keys only decrease and arc lengths are non-negative, which line 378 checks.
    Finally it relaxes every edge of P once. So a round costs O(x + Σ).
  - **Rounds.** There are at most R rounds (393).
- **Exceptions.** Every `throw` leaves immediately, so a call that throws costs
  no more than this bound.

## 3. Volume per recursion level

The code checks the following conditions on a cover before it returns it. In
the formal proof they are the definitions `light_split` and `heavy_split`,
written with the code's own integer arithmetic (`fraction`, `bits`, `div`).

**Light cover** on side s (311–318). It consists of pads pad₁…padₖ with
cores core₁…coreₖ, plus rest = P ∖ ⋃ coreᵢ. Let x = vol(P), cᵢ = vol(coreᵢ) and
pᵢ = vol(padᵢ). Every child keeps d_P.

- (L1) The cores are disjoint.
- (L2) cᵢ < x/8, because the previous shell was not heavy (266).
- (L3) pᵢ − cᵢ ≤ cᵢ · lg(x/cᵢ) / (24L), by the light test (262). The test uses
  bits(⌊x/c⌋) − 1 = ⌊lg ⌊x/c⌋⌋ ≤ lg(x/c).
- (L4) Σ cᵢ ≥ x/4 (311), so vol(rest) ≤ 3x/4.

**Heavy cover** (322–337). Let `out` and `in` be the two `heavy_shell`
results. The cover has three pieces, of volumes g₀, g₁ and g₂:

- G₀ = out.pad ∖ in.core
- G₁ = out.pad ∩ in.pad, which gets ⌊d_P/2⌋
- G₂ = P ∖ out.core

The code guarantees:

- (H1) vol(out.core) ≥ x/8 and vol(in.core) ≥ x/8. Both sides were heavy
  within radius d/64, and the core of `heavy_shell` contains that ball, now
  computed without exclusions (275).
- (H2) vol(out.pad ∖ out.core) ≤ x/h and vol(in.pad ∖ in.core) ≤ x/h (282).
- (H3) G₀ ∪ G₁ = out.pad, G₀ ∩ G₁ ⊆ in.pad ∖ in.core, and
  G₂ ∩ out.pad = out.pad ∖ out.core. Hence g₀ + g₁ + g₂ ≤ x + 2x/h, and by
  (H1) g₀ ≤ 7x/8 and g₂ ≤ 7x/8.

**Lemma 2.** Let Φ(P) = x · (1 + lg x / (12L)) · (1 + lg d_P / (96L)). For every
call that splits, the Φ values of its children sum to at most Φ(P).

*Proof for a light cover.* Let A = lg x / (12L). Then A ≤ 1/12.

1. Take a pad, and let t = lg(x/c) and u = t/L. By (L2) and c ≥ 1, 3 < t ≤ L,
   so 0 < u ≤ 1.
2. By (L3), p ≤ c · (1 + u/24).
3. Since lg(1 + y) ≤ y / ln 2 ≤ 2y, lg p ≤ lg x − t + u/12.
4. Hence lg p / (12L) ≤ A − u/12 + u/(144L) ≤ A − 11u/144.
5. Then

   ```
   p · (1 + lg p / (12L)) ≤ c · (1 + u/24) · (1 + A − 11u/144)
                          ≤ c · (1 + A + u · (A/24 − 5/144))
                          ≤ c · (1 + A).
   ```

   The last step uses A ≤ 1/12.
6. The rest piece satisfies vol(rest) · (1 + lg vol(rest) / (12L)) ≤ vol(rest) · (1 + A).
7. By (L1), Σ cᵢ + vol(rest) = x.
8. Each child's d is at most d_P.

So the children's Φ sum to at most x · (1 + A) · (1 + lg d_P / (96L)) = Φ(P).

*Proof for a heavy cover.* Let F = 1 + lg d_P / (96L).

1. Since g₀, g₂ ≤ 7x/8 and lg(8/7) ≥ 1/8, their middle factor is at most
   1 + A − lg(8/7) / (12L) ≤ 1 + A − 1/(96L).
2. Since lg ⌊d_P/2⌋ ≤ lg d_P − 1, G₁'s last factor is at most F − 1/(96L).
3. Therefore

   ```
   Σ Φ ≤ F(1+A)(g₀+g₁+g₂) − F(g₀+g₂)/(96L) − (1+A)·g₁/(96L)
       ≤ (g₀+g₁+g₂) · (F(1+A) − 1/(96L))
       ≤ x · (1 + 2/h) · (F(1+A) − 1/(96L)).
   ```
4. With h = 384L, this is at most x · F · (1 + A) when
   F(1+A) · 2/h ≤ (1 + 2/h) / (96L). That holds because
   F(1+A) ≤ (1 + 3/96) · (13/12) < 2, using lg d_P ≤ lg 4n ≤ L + 2 ≤ 3L. ∎

**Corollary.** Within one scaling round, the calls at any one recursion depth
have total volume at most Φ(root) ≤ (13/12) · (1 + 3/96) · V < 1.12 · V.

This follows from Lemma 2 because Φ(P) ≥ vol(P) whenever d_P ≥ 1. And d_P ≥ 1
always holds: the root has d = 4n, and children get d or ⌊d/2⌋ from a parent
with d ≥ 2 (458).

## 4. Depth

**Lemma 3.** Let μ(P) = log_{8/7} vol(P) + lg d_P. Then μ(P) ≥ 0, and μ drops by
at least 1 from each call to each of its children. Hence the recursion depth is
at most μ(root) = log_{8/7} V + lg n + 2.

The children shrink as follows:

- Pads have p < (25/24) · (x/8) < 7x/8.
- The rest has volume at most 3x/4.
- G₀ and G₂ are at most 7x/8.
- Each of those keeps d at most d_P.
- G₁ may keep the whole volume, but its d is at most ⌊d_P/2⌋. ∎

## 5. Putting it together

Let D be the depth bound from Lemma 3. Sum Lemma 1 over all calls of one
scaling round.

- By the corollary, Σ_P (x_P + Σ_P) ≤ 2 · (D + 1) · 1.12 · V.
- D = O(lg V).
- R ≤ min(B, n) + 1.

So one round costs O(V lg V · (lg V + min(n, B))). Now substitute:

- V = Θ(m).
- lg V = Θ(lg n).
- B = Θ(lg n · lg lg n).
- There are O(lg(nW)) rounds (section 1).

Together with section 1 this gives the theorem.

In the formal proof, `round_cost` states this with explicit constants. Suppose
every call s costs at most K · (x lg x + R · (x + Σ)), which is Lemma 1. Then
the whole tree costs at most

```
K · (L + 2R) · (log_{8/7} V + lg 4n + 1) · (429/384) · V.
```

`round_cost_code` then substitutes the code's own L and R = B + 1. That
removes every parameter except V:

```
K · 988,447 · V · (lg V + 1)² · (lg(lg V + 1) + 1)
```

Here 988,447 rounds up 98307 · 9 · 429/384.

## Correctness

The time bound holds for every input. This section shows that the answer is
right too. It is a paper proof for now; M4 machine-checks it. It needs a round
cap of 128 · S. Before this change the code used 64 · S, and the argument below
does not cover that.

**Returned labels are feasible.** `potential` returns only after a pass that
changes nothing (456), and `merge` only after one (427). So every potential the
recursion returns is feasible on its piece. The next scale then has every cost
at least −2 (512), and the final Dijkstra never sees a negative length (531).
If a reachable cycle is negative, the last scale has no feasible potential, so
the solver must throw `NegativeCycle`. It remains to prove the converse:
without a reachable negative cycle, no `NegativeCycle` exit fires.

Assume there is none. Fix a scale, let c be its capped costs (511), and let
pos(e) = max(0, c(e)), the length the balls use (235).

**Lemma R.** Every closed walk C has c(C) ≥ |C|.

- A closed walk splits into simple cycles, so take C simple.
- If no edge of C is capped, c(C) = Σ⌊W_e / 2^j⌋ + 2|C| > W(C)/2^j + |C| ≥ |C|.
- If one is capped, c(C) ≥ (4n + 4) − 2(|C| − 1) ≥ |C|.

For a piece P, let dist_P(v) be the least cost of a walk in G[P] that ends at
v, or 0 if that is less. A walk that attains it is a *shortest walk*. The weak
diameter wd(P) is the largest pos-distance in the whole graph from one vertex of
P to another.

**Invariant.** Every call potential(P, d) has wd(P) ≤ d_P or 2(|P| − 1) ≤ d_P.

- The root has d_P = 4n.
- Light pieces, G₀ and G₂ are subsets that keep d, and both conditions pass to
  subsets. Taking min(d, 4|P|) keeps the second.
- G₁ lies within pos-distance ⌊d_P/32⌋ of the center in both directions (273,
  279). So wd(G₁) ≤ 2⌊d_P/32⌋ ≤ ⌊d_P/2⌋.

**Lemma S.** Every v ∈ P has a shortest walk Q in G[P] with pos(Q) < 2 d_P.

- Take Q simple. Then c(Q) = dist_P(v) ≤ 0, and every cost is at least −2, so
  pos(Q) ≤ 2|Q|.
- If 2(|P| − 1) ≤ d_P, then pos(Q) ≤ 2(|P| − 1) ≤ d_P.
- Otherwise let R be a shortest pos-walk from the end of Q back to its start.
  Then pos(R) ≤ d_P. By Lemma R, |Q| < |QR| ≤ c(QR) ≤ c(Q) + pos(R) ≤ d_P, so
  pos(Q) ≤ 2|Q| < 2 d_P.

**Lemma M.** `merge` converges within min(B, |P| − 1) + 1 rounds.

- One round runs Dijkstra on the copy graph, then one Bellman–Ford pass.
  Every copy-graph arc goes to the largest color the head allows (371–380). So
  after round r each label is at most the cost of any walk made of r + 1
  segments joined by single edges. A segment's vertices can be given
  non-increasing colors, each vertex lying in the piece of its color.
- If |P| − 1 ≤ B, the Bellman–Ford passes alone converge in time.
- Otherwise look at where a segment must end. In a light cover on the out side,
  that is when the walk leaves a pad. In one on the in side, it is when the walk
  enters a core from below its color. In a heavy cover, it is when the walk
  leaves `out.pad` or enters `in.core`. In each case the walk first crosses a
  whole shell of that ball, so it has a sub-walk of pos-length at least
  t = ⌊d_P/(64S)⌋ + 1. Shells are at least ⌊d_P/(64S)⌋ wide (258, 279), and the
  ball distances are exact up to the shell (259).
- So the walk Q of Lemma S splits into fewer than 2 d_P / t + 1 ≤ 128 S = B
  segments. The labels reach dist_P within B rounds, and round B confirms.

**The `NegativeCycle` exits.**

- The floors (419, 425, 450): labels never go below dist_P ≥ −2(|P| − 1).
- |P| ≤ 16 (458): then the loop has run |P| full passes, which is Bellman–Ford.
- d_P < 2 (458): the second condition would need |P| ≤ 1, so wd(P) ≤ 1. A
  negative edge in P, closed by a pos-walk of length at most 1, would be a
  closed walk of cost at most 0, against Lemma R. So no edge in P is negative,
  and the first pass returns.
- The round cap (430): Lemma M.

**The `logic_error` throws.**

- 268: if no shell passes the light test, each grows by more than the test
  allows. Then the ball reaches x/8 within S shells. Simulating the slowest such
  growth for every L ≤ 64 uses at most 2.3% of S.
- 284: the h shells are disjoint and hold at most x in total, so one holds at
  most x/h.
- 340: every vertex of P ends up banned on some side. So the cores of one side
  reach x/4 before the centers run out.
- 378: child labels are feasible and lie in [−2|C|, 0], and each color's offset
  exceeds the previous one by 2|C| + 2.
- 512 and 531: by feasibility, as above.

## What is machine-checked

`proof/build.sh ALBF_Cost` checks the following in plain Isabelle/HOL, in about
five seconds.

| Paper | Formal | Status |
|---|---|---|
| Notation: `bits`, `fraction`, L | `bits`, `fraction_eq`, `code_log_mass` | checked |
| (L1)–(L4), (H1)–(H3) imply the real-number bounds | `pad_facts`, `light_volume`, and the heavy case of `children_phi` | checked |
| Lemma 2 | `light_pad_arith`, `heavy_arith`, `children_phi` | checked |
| Corollary, Φ(P) ≥ vol(P), Φ(root) ≤ 1.12V | `vol_le_phi`, `tsum_vol`, `root_facts` | checked |
| Lemma 3 | `child_shrinks`, `mu_shrinks`, `height_le_mu` | checked |
| Section 5 | `round_cost`, `round_cost_code` | checked, with Lemma 1 as a hypothesis |
| Lemma 1 | | paper only; M2 and M4 |
| Section 1 | | paper only; M1–M3 |
| Correctness | | paper only; next step (PLAN.md) |

**Correspondence.** The model describes the recursion as a tree of calls. Each
call that splits must satisfy `light_split` or `heavy_split`. Until M4, someone
has to check by hand that these definitions match the C++. Most conditions copy
a check the code makes, at the lines cited above. Two are derived rather than
checked:

- the disjointness of light cores (L1), which follows from the ban marks;
- the heavy core bound (H1), which follows from monotonicity of ball distances.

**Turning it into a theorem about the code.** M4 refines `potential` in
Isabelle-LLVM with Time. It then proves that the recursion tree of an actual
run satisfies `wf`, and that each call's cost satisfies the hypothesis of
`round_cost_code`. At that point the correspondence above stops being trusted.
The final theorem's time-credit precondition is then a concrete cost function
in N, M, n, m and W.
