# Verified core (Isabelle-LLVM with Time)

This is a machine-checked correctness and running-time theorem for the public
solver on directed graphs with signed 64-bit weights. The generated entry
points check the source, the edge endpoints and the edge count themselves; a
dense result needs fewer than 2^63 vertices, and the entry reports when it has
more. Allocations must succeed; a failed one aborts the process.
`Overflow` in the contract refers to the value of a finite shortest distance.

## Correctness on the input graph

Let n be the declared vertex count, m the input edge count, k the reachable
vertex count, and q the number of distinct reachable ordered pairs joined by
an edge. For a well-formed edge list, a valid source, and representable compact arrays,
`input_graph.dense_solve_correct` and `input_graph.sparse_solve_correct` prove
termination and the public distance contract. The dense result has one entry
per declared vertex. The sparse result contains exactly the reachable IDs, in
increasing order, with their finite distances. A reachable negative cycle
takes precedence over any distance overflow. This is a theorem about the
algorithm in HOL. The same contract holds for generated code, on every input:
`albf_sparse_correct` and `albf_dense_correct` ([checked entries](entry/Entry.thy))
are Hoare triples without premises for `albf_sparse` and `albf_dense` in
`generated/albf_entry.ll`.
These functions check the source, the endpoints and the edge count (below 2^50)
themselves and report a failed check as a status (`check_status`). On valid
input the sparse entry returns the solver's answer and the dense entry the
probe's answer or, after the solver, one label per vertex
([dense output](top/Dense_Out.thy): `dense_of_sparse`, `dense_fill_correct`).
The solver inside is `albf_solve_impl` ([public entry](top/Public_Prog.thy):
`dfs_workspace.albf_solve_impl_correct`). Every currency of its credits is at
most `solve_total m` = `prep_bound m` (O(m log m)) plus
`37 · 288725124540000 · almost_linear (3(m+1))` plus lower-order terms, where
`almost_linear V = V (⌊log V⌋+2)² (⌊log(⌊log V⌋+2)⌋+2)`
(`dfs_workspace.albf_solve_credits`, `solve_cost_le`). The entries need
`sparse_bound m` and `dense_bound n m` credits of each of the 37 currencies.
With a configured Clang build the `albf` target contains `generated/albf_entry.ll`
(the `albf_verified` target), and its public entry points call the two entries
from `src/verified.cpp`. The handwritten C++ solver is not in it: it is the
separate `albf_reference` target, the reference in tests and benchmarks. The
kernel modules are compiled only for `tests/verified_test.cpp`.

1. DFS maintains a pending event for every outgoing neighbor that still needs
   consideration. At termination the discovered set contains the source, is
   closed under outgoing edges, and contains only reachable vertices. The
   finish order is a permutation. For each reachable pair of endpoints,
   compaction retains an input edge of minimum weight. Compact walks lift
   with the same weight and input walks project with no greater weight.
   These two inequalities preserve exact distances and reachable negative
   cycles, including self-loops. Both adjacency arrays cover precisely the
   retained edge IDs. [DFS](math/DFS_Model.thy), [compaction](math/Reachable_Compaction.thy),
   [parallel edges](math/Input_Graph.thy), [array construction](math/Solver.thy).
2. Every finite speculative label has a source-walk witness. An unchanged
   pass certifies the triangle inequality on every edge reachable from a
   finite label. Summing along a walk proves the matching lower bound, and
   summing around a reachable cycle rules out a negative cycle. An
   intermediate sum outside int64 or three changing passes transfers control
   to the compact solver. The compact ordered scan uses the same certificate
   argument with wide labels. [Dense probe](math/Dense_Probe.thy),
   [ordered scan](math/Scan_Model.thy).
3. On fallback, each scaling round either detects a negative cycle or computes
   a feasible price for the next round. The final prices give nonnegative
   reduced edge lengths. For a simple path of h edges, removing the prices
   leaves its original weight times the scale factor, plus 2h. The factor
   exceeds 2k for k compact vertices, so floor division recovers the minimum
   original weight, also for negative distances. The Dijkstra loop terminates
   by charging heap pops and outgoing edges of unsettled vertices. Checked
   conversion to int64 follows recovery of the original distances.
   [Scaling](math/Scaling_Model.thy), [compact solver](math/Compact_Solver.thy),
   [sparse return](math/Sparse_Solver.thy).

The compact array precondition is `k < 2^62` and `q + 1 < 2^62`. A
sufficient condition on the input alone is
`m + 1 < 2^62`. This also covers very large declared vertex universes with
few edges. [Public theorem and size proof](math/Public_Solver.thy).

On the 64-bit ABI, representability of the scaling workspace also controls
the narrow arithmetic inside the recursion. Put B = 2⁵⁹. Both the price
array (k entries) and the scaled-edge array (q entries) have 32-byte entries,
so k and q are each strictly below B whenever scaling runs. Every piece has
mass below 3B. Its light children contain at most 25/24 times the parent mass
in total, by disjointness of the cores on the returned side and the residual
piece. A heavy split has at most three copies per vertex. Thus any one merge
has fewer than 4B copies. There are at most k + 1 nonempty children since a
light core removes at least one fresh vertex and a split occurs only above
the small-piece cutoff. The total shift is below 10B + 2, and every copy
offset lies between zero and that shift. This bounds the largest intermediate
in forming a copy length by 4B + 4 + 10B + 2, below 2⁶³. Bucket levels lie
between minus twice the parent vertex count minus the shift and zero. Their
sum with a nonnegative copy length, each candidate physical relaxation, the
bucket indices, and the doubled ball budgets all fit. A ball key is capped by
the diameter bound, and its one-edge extension adds at most 4k + 4. The
shell fraction routine multiplies the remainder of a division by a numerator
bounded by its denominator. With log_mass ≤ 64 the product of these two
small factors fits in 64 bits.

In the ordered scan each successful relaxation extends a witness by one
edge, so its label magnitude and the final check are bounded by
(q + 1)·2⁶³. During scaling, a correction is in [−2k, 0]. After j rounds
the price magnitude is at most 2k(2ʲ − 1), with j ≤ 127. The scaled input
magnitude is at most 2¹²⁸. Along a path the price terms cancel except at its
endpoints. A settled Dijkstra key is bounded above by the weight of any
simple path to its vertex, hence by k(2¹²⁸ + 2) plus the price difference.
One further relaxation and the final inverse price adjustments fit signed
256-bit arithmetic. Division by a power of two rounds toward minus infinity,
as required for negative distances. [Scaling bounds](math/Scaling_Model.thy),
[Dijkstra bounds](math/Dijkstra_Model.thy), [ordered-scan bounds](math/Scan_Model.thy).

## Running time of the algorithm

Count word operations with constant-time indexing and arithmetic on the fixed
number of limbs, amortized constant-time vector append, logarithmic heap and
ordered-map operations, and linear cost to initialize an array. The graph is
fixed during the call. Its compact volume is `V = k + 2q`. Write
`H = 1 + log₂ V` and `J = 1 + log₂ H`. The sparse algorithm costs

    O((m + 1) log₂(m + 2) + V H² J).

The dense algorithm adds O(n) when it materializes a distance vector. Its
speculative scan costs O(m + 1) even on an early negative-cycle or overflow
exit. Since every reachable vertex except the source needs an incoming edge,
`k ≤ m + 1` and `V ≤ 3m + 1`. These bounds include an initially unprepared
adjacency index and apply to a graph containing only the source as well.

**Preprocessing.** On the actual HOL DFS run, if k vertices are reachable and
r input edges have reachable tails, Isabelle proves the DFS processes exactly
k + r pending events and opens exactly k outgoing rows. The count includes
duplicate discoveries, parallel edges and the initial source row. In particular
there are at most 2m + 1 events and m + 1 row lookups. [DFS work](math/DFS_Work.thy).

Building the input row index sorts m edge IDs by tail and
then by insertion order. Two passes over the reachable rows suffice for DFS
and coalescing. Each lookup of a row costs O(log(m + 2)), and each lookup or
insertion of a compact ID costs O(log(k + 1)). The last-edge array gives
constant additional work per parallel edge. Reversing the finish order,
checking the ordered scan, and initializing scaling cost O(V). The dense
probe initializes n entries only if n ≤ m + 1 and examines at most 3m edges.
Sparse output visits the compact ID map in sorted order once.

**One split.** Give a vertex mass one plus its global in- and out-degree.
Write x for the total mass of the current piece. This charges even edges whose
other endpoint lies outside the piece. With budget b ≥ 1, the ball can settle
vertices of total mass at most b. It scans at most b incident edges and makes
at most b successful insertions in addition to its initial heap entry. Each
pop, including a stale or budget-stopping pop, consumes a previous insertion.
A trial therefore costs O(b log₂(x + 1)). For k nondecreasing radius
queries that consume p settled points in total, Isabelle proves a budget
of 13p + 7k credits for the generated cursor. Each query returns the prefix
length and its mass. [Cursor refinement and total cost](thys/Shell_Cursor.thy).
After the initial radius, a test that continues must consume at least one
new point, since zero growth meets the light criterion. For a ball with q
settled points, Isabelle proves that q + 2 tests suffice to return the
same decision as the original light search. [Light search bound](thys/Light_Trials.thy).
The generated light search also pays for the bit-length loop in every growth
test. For 1 ≤ b ≤ x, the complete trial from global adjacency through the
result store takes O(b log₂(x + 1)) amortized LLVM credits.
[Light-trial refinement and work bound](thys/Light_Trial.thy).

Suppose a side accepts a light pad of mass p at radius r. Any earlier trial
on that side with budget at least p would settle every eligible vertex through
r. To stop at a key at most r, the settled points together with the first
unaffordable vertex would already have mass greater than its budget, although
all belong to that pad. Isabelle proves this comparison between an unfinished
trial and a later accepting trial for the splitter itself in
`split_call.sh_light_retry_budget`.
[Ball-budget proof](math/Ball_Budget.thy).

With all layers through r complete, the earlier trial
makes identical shell decisions through the accepting radius. Thus the last
budget is at most 2p, also when capped at x or when the initial budget
succeeds. The sum of the budgets up to a last budget b is at most 3b,
including the final capped step. Isabelle checks this sum against the
center search with its actual branch decisions. Charging both directions
at every visited budget costs at most six times the last budget.
[Center schedule and doubling bound](math/Center_Budget.thy).
The accepting inequality gives p ≤ (25/24) times the core mass because
floor(log₂(x/core mass)) ≤ log_mass. Accepted cores on each side are
disjoint. Charging both directions to the accepting core gives O(x log₂(x + 1))
over all light acceptances, including work on the side whose pads are discarded.
Isabelle checks this accounting on a run that returns the same cover and
updated marks as `split`. It charges at most 13 times the core mass per
light acceptance. Across all centers, including a final heavy exit with
two full-volume balls, the sum of the charged budgets is at most 34x.
[Whole-split budget and result agreement](math/Split_Budget.thy).
A final two-heavy decision costs another O(x log₂(x + 1)) for its trials,
two full balls, and O(log_mass) extra radius tests. There can be at most one
such decision. Region marks, exclusions, and assembling or discarding pieces
take linear time in the visited vertices and pads. A full clear on epoch
rollover costs O(k), amortized O(1) per renewal across the solve, since each
array permits at least a constant times k renewals between clears and starts
fresh. The heavy radius tests give an additive O(log_mass) per split.

**One merge.** Let y be the sum of the masses of the children, counting
overlap, and c(u) the number of copies of vertex u. Then y is the sum over u
of c(u) times its mass. For each internal edge u→v the source-copy loop takes
O(1 + c(u) + c(v)) operations because its destination cursor only advances.
Summing source contributions charges outgoing degree, and summing destination
contributions charges incoming degree. Scanning all parent rows and building
the copy graph therefore cost O(x + y). The copy graph has at most y arcs.
If a children list contains h nonempty pieces and a total of t vertex copies,
its final shift is 2t + 2h ≤ 4t. Each closure thus initializes O(x + y)
buckets. With nonnegative integer arc lengths and strict improvements, each
copy is popped at its current key once. Once processed at level i its key can
never improve from a level at least i. Every stale entry and every new entry
is charged to an initial insertion or a successful arc relaxation. Isabelle
proves that the full HOL bucket pass uses at most B + C + 2A iterations and
arc visits combined, for B buckets, C copies and A copy arcs. This includes
stale pops and zero-length relaxations. For the copy graph that merge actually
constructs, B ≤ 1 + 2n′ + 4C for n′ parent vertices, and A is at most the
sum of the global out-degrees of all child vertex copies. With constant-time bucket push and
pop, the bucket loop, projection, and synchronous edge sweep cost O(x + y)
per round. For the generated parent merge the complete bound from global
adjacency and solved children through the result store is
200(1 + x + y) + 400R(1 + x + y) credits. Here x is the parent volume,
y sums the volumes of the solved children, and the volume of a piece counts
its vertices and their global incoming and outgoing degrees. Overlapping
vertices count once per child that contains them.
[Generated merge volume bound](thys/Merge_Region_Work.thy),
[bucket pass](math/Dial_Model.thy), [copy-graph bounds](math/Merge_Closure_Work.thy).
There are at most R = 128·shell_count + 1 rounds.

**All calls and both exits.** Isabelle bounds the generated preliminary scans
by 415(1 + x) credits, including rebuilding the region index and extracting
the internal edges. There are at most 16 passes. Combining this with the split and merge bounds
gives O(x log₂ x + R(x + y)) local work, as x ≥ 1 and R also pays for the
heavy radius tests. On interruption, unvisited siblings can be included as
leaves in the accounting tree. All bounds have nonnegative terms. The
per-level volume and depth bounds of `Recursion_Cost.round_cost_code` sum
this expression to O(V H² J) per scale. The exact parameter bounds give at
most 127 scales for signed 64-bit input. Forming costs and updating prices
take O(V) per scale. The final nonnegative Dijkstra pass scans each compact
edge at most once, makes at most q + 1 heap insertions, and costs
O(V log₂(V + 1)) including the inverse shift and checked conversion.
This gives the stated word-operation bound under the source-level cost
argument. Isabelle proves the local bounds for the generated preliminary
scan and merge. Its theorem `scaling_recursion_cost` still takes the work
of each complete recursive call as a premise. Discharging that premise for
the generated splitter and connecting the scaling and output code to the
public entry point are required for an end-to-end executable time bound.


## Executable refinement

| Component | Checked in Isabelle | Compiled LLVM export |
|---|---|---|
| Bit length | Functional result and time credits | `albf_bits.ll` |
| Dense input-order probe | Certified distances on acceptance, agreement with the fallback decision, and linear time credits | `albf_dense_probe.ll` |
| Sparse input index | Stable outgoing edge IDs for each original vertex, with worst-case construction and lookup costs | `albf_sparse_index` and `albf_sparse_row` in `albf_sparse_index.ll` |
| DFS vertex directory | Reachable vertices have distinct slots, with construction and lookup time credits | `albf_dfs_vertices` and `albf_vertex_slot` in `albf_sparse_index.ll` |
| Reachable DFS from original edges | Discovery order, finish order, compact IDs and input-size time credits | `albf_prepare_dfs` in `albf_sparse_index.ll` |
| Reachable compact graph from original edges | Both indexes, DFS orders, and exact minimum-weight edge records with time credits | `albf_prepare_graph` in `albf_sparse_index.ll` |
| Ordered scan | Certificate and wide arithmetic, including INT64_MIN | `albf_scan.ll` |
| Heap and Dijkstra | Reduced distances and time credits | `albf_dijkstra.ll` |
| Budgeted ball search | Settled points, stopping distance, marks and budget-dependent time credits | `albf_ball.ll` |
| One light trial from global adjacency | Renews marks, runs the budgeted ball, and returns the HOL shell decision and settled vertex prefix within an amortized LLVM credit bound | `albf_light_trial.ll` |
| Heavy-shell search | Returns the model’s core and pad prefix lengths on a completed heavy ball, with a linear bound in the settled points and radii | `albf_heavy_shell.ll` |
| Merge copy cursor | Destination copy selection and linear time credits over overlapping child rows | `albf_merge_cursor.ll` |
| Copy-edge count and scatter | Selects destinations for one physical edge, advances row positions and writes reweighted links within a linear credit budget | `albf_count_copy_edge` and `albf_write_copy_edge` in `albf_bucket_closure.ll` |
| Packed copy graph | Counts over all physical edges, builds row offsets, sizes the link array and writes all links in physical-edge order | `albf_pack_links` in `albf_bucket_closure.ll` |
| Merge bucket closure | Initializes child-copy keys, runs the bucket pass, and projects minimum labels back to parents, with linear time credits | `albf_merge_closure` in `albf_bucket_closure.ll` |
| Merge on prepared copy rows and physical edges | Initializes zero parent labels, runs the bounded sequence of closures and synchronous sweeps, and returns the HOL merge result within its time-credit budget | `albf_merge_prepared` in `albf_bucket_closure.ll` |
| Compact adjacency construction | Exact forward and reverse offsets, edge IDs and neighbors, with linear time credits | `albf_compact_adjacency` in `albf_rows.ll` |
| Merge copy rows | Stable packed colour and copy-ID arrays for the merge cursor, with linear time credits | `albf_rows` in `albf_rows.ll` |
| Solved children to merge copy rows | Parent indices, potential offsets, bucket count and stable copy rows from separate child vertex and label buffers | `albf_prepare_copies` in `albf_rows.ll` |
| Merge from solved children and region edges | Builds the copy graph, executes the merge and returns the parent result and its zero level within the composed credit bound | `albf_merge_children` in `albf_rows.ll` |
| Merge from global adjacency and solved children | Rebuilds the region index, gathers internal edges, and executes the parent merge within the composed credit bound | `albf_merge_region` in `albf_rows.ll` |
| Preliminary passes of a recursive call | In-place Gauss–Seidel relaxation, floor and pass limits, split decision, and linear time credits from global adjacency | `albf_region_scan.ll` |
| Recursive potential, scaling, fallback and sparse output | HOL correctness | Open |

`albf_dense_probe` takes n, m, the source, the original contiguous array of
three-word edges and a writable result slot. Counts and vertex IDs must fit
nonnegative signed 64-bit integers. Each sweep reads the same array in forward
or reverse order. The result contains a label pointer, a reachability pointer
and a success flag. On success, the reached labels satisfy the public
shortest-path contract on the input graph. On fallback the caller must run the
remaining solver. The caller frees both arrays on either exit. When n − 1 > m,
the probe skips all sweeps and returns two null pointers.

The LLVM time-credit budget, including the result store, is 2n + 99m + 34
when eligible and 14 when skipped. Since eligibility implies n ≤ m + 1, the
uniform bound is 101m + 36. [Public postcondition](thys/Public_Dense_Probe.thy),
[generated entry point and credit bound](thys/Dense_Probe_LLVM.thy).

`albf_sparse_index` reads the original edge array once to construct an array
of unsigned 128-bit keys. The upper 64 bits hold the tail vertex and the lower
64 bits hold its input edge ID. The framework's verified introsort orders
these keys in place. The caller owns the result and can reuse it for every
vertex query. For m edges and L = ⌊log₂ m⌋ (L = 0 at m = 0), Isabelle bounds
construction by 4701 + 5L + 244m + 455mL LLVM time credits.

`albf_sparse_row` takes that index, m and an unsigned 64-bit vertex ID. It
stores the half-open range of matching keys in a caller-owned result slot.
Reading the edge IDs in that range gives exactly the original outgoing edges
in insertion order, including duplicates. The two binary searches together
need at most 22 · bit_length(m) + 11 credits, including the result store.
Both budgets depend only on the edge count. [Index construction](thys/Sparse_Index.thy),
[row lookup](thys/Sparse_Row_Search.thy).

For fallback DFS, `albf_dfs_vertices` builds a sorted directory containing the
source and one head per input edge. Every reachable vertex has an entry, including
an isolated source. Multiple input edges to the same head share a visited slot.
Two distinct sinks have distinct slots even when both outgoing rows are empty.
For k = m + 1 directory entries, filling and sorting the directory takes at
most 4696 + 240k + (5 + 455k)⌊log₂ k⌋ credits. Each `albf_vertex_slot` lookup
takes at most 11 · bit_length(k) + 3 credits. The caller owns the directory.
[Directory and lookup proofs](thys/DFS_Vertices.thy).

The generated `albf_prepare_dfs` takes the original edge array, its length,
the source ID and a result slot. It builds both indexes and runs DFS in one
call. It returns ownership of the sorted edge keys, vertex directory, discovery
array, finish array and compact-ID marks. The first d entries of each order
array are valid, where d is the number of reachable vertices. A reachable
vertex's mark at its directory slot is one plus its zero-based discovery index.

The traversal uses a heap-allocated cursor stack. Each iteration handles one
outgoing edge of a reachable vertex or finishes one vertex, so at most 2m + 1
iterations execute. Each iteration costs at most 41 + 11 · bit_length(m + 1) +
22 · bit_length(m) credits including the loop guard and call. The theorem
`dfs_workspace.preparation_input_credits` also includes both sorts, all
workspace allocations, initialization and the result store. The resulting
bound is O((m + 1) log(m + 2)) under the LLVM cost model. [Cursor stack](math/DFS_Frames.thy),
[event counts](math/DFS_Work.thy), [array traversal](thys/DFS_Execute.thy),
[composition and cost](thys/DFS_Prepare.thy).

The parallel-edge row proof relates a single pass over compact target IDs to
the solver’s `records` list. Each first occurrence appends a record. A repeat
updates its weight to the smaller of the two. A table of one-based positions
distinguishes entries for the current row from earlier rows by comparing with
the current row’s output offset. The next row can reuse the table without
clearing it. [Parallel-edge coalescing](math/Coalesce_Row.thy).

`albf_prepare_graph` runs both index builds, DFS and coalescing in a single
LLVM call. It accepts the same inputs as `albf_prepare_dfs`. Its result
contains the five owned DFS arrays plus a count q and an owned array of m
edge records. Its first q triples are exactly `records (rev seen)` in the HOL
solver, using zero-based discovery IDs. A self-loop is retained at its minimum
weight, and edges with unreachable tails occupy no output positions.

For m input edges and d reachable vertices, the additional budget for
coalescing, including one result store, is
`m + d + 15 + d(19 + 22 bit_length(m)) + m(29 + 11 bit_length(m+1))`
unit credits. Each row uses two binary searches in the edge index. Each
original edge in a reachable row uses one lookup in the vertex directory.
The sum of these row lengths is at most m, and d is at most m + 1.
The fused entry point pays for one final result store across both phases.
[LLVM refinement and cost](thys/Compact_Edges.thy).

The exported `albf_ball` takes one CSR direction, region and exclusion marks,
a centre, a distance cap, a budget b, and reusable labels, marks and epoch.
Each vertex mass must exceed its out-degree. The input and capacity bounds are
stated in `split_ball_prog_correct`. The caller supplies a writable result slot
and the disjoint arrays specified by the separation-logic precondition.
`split_ctx.split_ball_into_correct` covers the LLVM call from epoch renewal
through the final store. Its result agrees with `split_ctx.ball`, including the
updated marks, the ordered points and the stopping distance. The search uses
at most 156(b + 1)(1 + ⌊log₂(b + 1)⌋) instruction credits, including four
work-array allocations. Renewal costs three credits on an ordinary call and
k + 7 credits to clear the compact graph’s k marks on rollover. The epoch potential in
`renew_amortized` pays at most eight credits per renewal across successive
calls from epoch zero. Storing the result costs one additional credit.
The combined amortized bound is proved in `split_ball_credit_bound`. The
caller owns the four returned arrays.
[Search bound](thys/Ball.thy), [LLVM refinement](thys/Ball_LLVM.thy),
[split contract and export](thys/Split_Ball.thy).

For one side of a split, `albf_light_trial` starts from the same global
adjacency and reusable marks as the ball search. It computes the cap from
the diameter, runs the ball and tests its settled distance layers. Status 0
requests a retry, 1 accepts a light core and pad, and 2 reports heavy. The
proof excludes the model’s failure branch for a valid splitter call. The
first q returned vertex IDs are in settlement order. On acceptance, the core
and pad are prefixes of this array. The caller owns the returned labels,
marks and vertex buffer. The function releases the temporary keys.

Let b be the budget, T the piece mass and H(x) = 1 + ⌊log₂ x⌋ for positive x.
For 1 ≤ b ≤ T, the complete trial through the result store uses at most

    26 + 156(b + 1) H(b + 1) + (b + 2)(39 + 5H(T)) + 13b

amortized credits with the same epoch potential as the ball. The theorem
assumes a valid center, marks and membership arrays, the splitter’s radius
parameters, T ≤ 2ᴸ, representable arrays and arithmetic, and successful
allocations. [Full trial and cost theorem](thys/Light_Trial.thy),
[shell decision](thys/Light_Search.thy).

`albf_heavy_shell` reads the first q settled keys and vertex IDs, the vertex
masses, diameter d, radius count h and total mass T. On the splitter's
heavy-ball input, h = 384·log_mass. Isabelle proves that the search succeeds
and returns the same core and pad prefix lengths as the HOL model. Equal
keys at a radius are included in the pad. The complete search through its
result store costs at most 13q + 21h + 16 credits. Computing the input
ball precedes this call. [Heavy-shell export and work bound](thys/Heavy_Search.thy).

`albf_compact_adjacency` takes compact tail and head arrays of length m,
with every endpoint below the compact vertex count n. It returns both
directions in input order within each row. The offsets, edge IDs and
neighbors are exactly the six arrays used by `compact_run`. The caller
owns the three arrays per direction. The LLVM entry point requires at most
32n + 60m + 63 instruction credits, including allocations, loops in both
directions and the final store. This stage depends on the reachable compact
vertex count. The original input uses the unsigned sparse index above.
[Compact solver](math/Solver.thy), [row construction and cost](thys/Build_Rows.thy).

The same counting, prefix-sum and scatter loops pack child memberships
using the local vertex as key and the child colour as payload. The output
satisfies the merge cursor’s row preconditions given the copy origins and
colours. The single-direction bound is 16n + 30m + 32 credits, with n parent
vertices and m copies. [Stable slot proof](math/Stable_Rows.thy).

For each source copy of u on a physical edge u→v, `albf_merge_cursor` finds
the end of the eligible prefix of v’s copies. An empty prefix represents a
missing target. Otherwise its last copy is exactly the one selected by
`merge_ctx.target`. The caller supplies packed colour rows and a disjoint
writable output array, which can be reused for the next edge. The generated
loop allocates no storage. For row lengths a and b, Isabelle bounds the cost
by 14(a + b) + 3 credits. Summing these budgets over the region gives three
credits per physical edge plus 14 per incident edge of each child vertex
copy. Both ends of a self-loop contribute. For the two compact arrays built
above, Isabelle bounds the sum of cursor advances by the sum of global
in- and out-degrees over the child copies. Each internal physical edge uses
a distinct forward row position, and its head contributes to the matching
reverse row.
[LLVM cursor](thys/Merge_Cursor.thy),
[incidence accounting](math/Merge_Copy_Work.thy), [compact degree bound](math/Merge_Incidence.thy).

`albf_prepare_copies` takes a writable directory of solved children and an index
mapping each parent vertex to its position in the piece. Each child supplies
its size, the encoded level corresponding to zero, and separate vertex and
level arrays in disjoint storage. The vertex and level at each position describe the same child
vertex. A returned merge with B buckets uses B − 1 as its zero level.
The proof covers overlapping children and distinct zero levels across calls.
It assumes the merge model’s child conditions, a zero level at least twice
each child’s size, representable arrays and bucket count, and successful
allocation.

The function returns the child directory, the copy count and bucket count,
each copy’s parent index and potential offset, and the colour and copy ID
entries grouped by parent. Child storage remains caller-owned. The caller
frees five output arrays. The builder computes each offset by subtracting
the child’s distance below its zero level from the accumulated shift.
For n parent vertices, m children and K copies the exported call has a
budget of 16n + 24m + 52K + 57 LLVM credits. This includes counting the
copies before allocation and building the parent rows. [LLVM refinement and credit bound](thys/Merge_Children.thy).

`albf_count_copy_edge` and `albf_write_copy_edge` process one physical
edge using these parent rows. For each source copy with an eligible
destination, the count call increments its row count. The write call places
the selected destination and its reweighted length at the current row
position, then advances that position. Both calls reuse the cut and position
arrays. The write call uses caller-supplied link storage. If a and b are
the numbers of source and destination copies, each call has a budget of
45a + 14b + 19 LLVM credits, including the result store. The sum over
physical edges is bounded by the incident degrees of child copies plus
linear work in the number of physical edges.

`albf_pack_links` runs both passes. It counts arcs per source copy, computes
prefix sums and allocates exactly the final number of links. Each source
copy occurs once in its parent's row. After processing a physical edge,
each write cursor has advanced by exactly the number of contributions for
its copy. This proves that each write fits and that every row has the HOL
targets and lengths in the prescribed order. The caller frees both returned
arrays. Write H for the number of physical edges, A for the copy arcs, K for
the copies and D for the sum of the incident physical-edge counts of the
child copies. The exported call costs at most 17K + A + 44H + 90D + 39
LLVM credits. [Edge selection](thys/Merge_Links.thy), [driver and allocation proof](thys/Merge_Pack.thy).

The generated closure consumes packed copy-graph rows, a parent index and
offset for each copy, and writable parent labels. Each label is encoded as
its value minus the merge’s lower bound. `albf_merge_closure` returns the
encoded labels of the HOL `closure`. The enclosing merge uses these labels
for its floor check and synchronous physical-edge sweep. The theorem assumes
the merge model’s input-label bounds, representable arrays, a representable
bucket count B, and room for C + A nodes for C copies and A copy arcs.

Each bucket is a stack with a one-based head into a preallocated array. A
live pop scans its outgoing row and a stale pop moves the head once. Each
successful relaxation appends one node. The proof charges each row to its
vertex once, including zero-length arcs that add work at the current level.
The complete closure budget is 48B + 92C + 95A + 28 LLVM credits. Isabelle
also bounds this budget using the parent size and the global outgoing
degrees of the child copies. [Bucket pass](thys/Dial_Buckets.thy),
[merge closure and work bound](thys/Merge_Buckets.thy).

`albf_merge_prepared` takes the packed copy graph and parent mappings above,
the bucket count B, the physical edges of the region, the parent vertex
count n and the merge bound. Each physical record contains a local tail,
a local head and the signed edge cost plus two. The merge model guarantees
that each physical cost is at least −2. The arrays, counts, encoded costs,
C + A arena entries and B + 1 must fit their representations, and allocations
must succeed. On success, subtract B − 1 from each returned level to recover
the corresponding HOL parent label. A zero success flag represents the HOL
`NegCycle` branch, which includes round-limit exhaustion. The caller frees
the returned array on either outcome.

The sweep reads each source from the closed labels and accumulates destination
minima in a separate array. Every swept label is at most its closed value,
so one floor check after the sweep detects a crossing in either phase. The
loop exits immediately on a stable sweep or a floor crossing. With H physical
edges and R = 1 + min(bound, n − 1) rounds (natural subtraction), the exported
call needs at most

    R (48B + 92C + 95A + 25n + 18H + 48) + 7n + 23

LLVM credits, including initialization, the final guard and the result store.
Isabelle bounds H by the outgoing degrees of the parent vertices and A by
the outgoing degrees of the child copies. [Executable refinement and incidence bound](thys/Merge_Rounds.thy).

`albf_merge_children` starts with solved children, their parent index and
the region's physical edge array. It builds the copy metadata and packed
arcs, runs the bounded merge, and returns the child directory, B − 1 as
the parent zero level, and the parent result. A successful level minus
that zero level equals the corresponding HOL parent potential. The physical
edge array transfers to the callee, which frees it on either outcome. Use a
separate allocation compatible with `free` for this input. The child
directory and its buffers return to the caller, who also frees the returned
parent levels on either outcome.

For m children, the bound from these inputs through the result store is

    16n + 69K + 24m + A + 44H + 90D
      + R (48B + 92K + 95A + 25n + 18H + 48) + 7n + 120.

The theorem assumes the merge model's child conditions, valid encoded child
levels, representable buffers, reweighted arc lengths, counts and bucket
arithmetic, and successful allocations. [Combined program, correctness and credit bound](thys/Merge_Pack.thy).

`albf_merge_region` starts one step earlier. It accepts the parent vertices,
global forward CSR offsets, heads and edge IDs, signed scaling costs, solved
children, and a reusable global index array. It writes the local index for
each parent vertex. To test a head, it checks that the candidate index is in
range and maps back to that head. This permits stale entries elsewhere in the
workspace. Two passes count and fill the physical edge array in row order.
The combined entry point returns the workspace, the child directory, and the
merge result. The enclosing recursion still has to produce the solved children.

For a parent with n vertices, F outgoing adjacency entries including edges
that leave the region, and H internal edges, the additional budget sums to
36n + 46F + H + 19 credits. The theorem requires representable CSR lengths,
a representable signed cost plus two, and a workspace with one entry per
global vertex. The LLVM array assertions require valid and disjoint storage.
[Region merge and setup credits](thys/Merge_Region.thy).

`albf_region_scan` takes the same parent vertices, index workspace, forward
CSR arrays and signed scaling costs, plus the incoming diameter bound. It
runs up to n passes when n ≤ 16 and up to two otherwise. Status 1 returns
the solved labels encoded relative to the returned zero level 2n. Those
buffers can be used as a solved child in a later merge. Status 0 is the
model's negative-cycle branch. Status 2 requests a split. A changed final
pass on a large region can request a split even on an acyclic path.
The caller owns the returned levels on all three branches.

The refinement starts with any representable index workspace of the compact
graph's length. It assumes distinct valid parent vertices, valid compact
adjacency and scaling costs, successful allocation, and representability
of 2n + 2 and the cost-plus-two encoding. If F outgoing entries belong to
parent rows, including edges going outside the piece, the complete call
through the result store costs at most 415(1 + n + F) credits.
[Scan program, decision and work bound](thys/Region_Scan.thy).

## What you have to trust

1. `spec/SSSP_Spec.thy`, the contract. It imports only `Main`. The entry
   theorems state their results through it, plus `check_status` and the result
   encodings in `entry/Entry.thy`.
2. Isabelle2022 and its kernel.
3. Isabelle-LLVM's semantics, code generator and cost model. Each instruction
   costs a unit of its own currency, and allocating n elements costs n.
4. Clang, which replaces the x86-64 target triple and data layout that the
   generator writes with the host's (`--target`).
5. `src/verified.cpp`: it passes `graph.edges()` with its length, the vertex
   count and the source, and copies the result arrays; `static_assert`s check
   the struct layouts against the LLVM types. The framework's
   `src/lib_isabelle_llvm.c` allocates and frees; a failed allocation aborts
   the process, so it never yields a wrong answer.

The handwritten `albf::reference` (the `albf_reference` target) and its
statistics are not verified and not part of the `albf` library in a Clang
build; the local-work argument above is about it. The C glue for the kernel modules is
tested by `tests/verified_test.cpp`.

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
