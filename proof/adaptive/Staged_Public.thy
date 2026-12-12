section \<open>Staged shortest paths from the original unbounded edge list\<close>
theory Staged_Public imports Staged_Cost Word_Compaction begin

definition weight_bound where "weight_bound A=Max(insert 1 (set(map (\<lambda>z. nat(-z)) (weights A))))"
definition row_ids where "row_ids n A out=concat(edge_rows n (if out then tails A else targets A))"
definition row_offsets where "row_offsets n A out=offsets(edge_rows n (if out then tails A else targets A))"
definition row_heads where "row_heads n A out=map ((!) (if out then targets A else tails A)) (row_ids n A out)"

definition solve_from_rows where
  "solve_from_rows solver compact_edges vertex_count edge_cost =
     (let offsets = row_offsets vertex_count compact_edges;
          heads = row_heads vertex_count compact_edges;
          ids = row_ids vertex_count compact_edges;
          raw = map ((!) (weights compact_edges)) (ids True);
          width = Suc (bits vertex_count);
          (_, certificate) = row_certificate width width
            (arcs vertex_count (offsets True) (heads True) raw)
      in solver vertex_count offsets heads ids (tails compact_edges) (targets compact_edges)
           (weight_bound compact_edges) raw edge_cost certificate)"

definition core_answer where "core_answer = solve_from_rows staged_sssp.answer"

text \<open>Both solvers run depth-first search on the endpoints, solve the compact
  graph with its original weights, then restore the original vertex numbers.\<close>

definition solve_reachable where
  "solve_reachable solver vertex_count edges source =
     (if valid_unbounded_input vertex_count edges source then
        case dfs_data.dfs (erase_weights edges) source of
          None \<Rightarrow> None
        | Some (_, seen, _) \<Rightarrow>
            (let vertices = rev seen;
                 compact = weighted_records edges vertices;
                 cost = (\<lambda>i j. least_weight edges (vertices ! i) (vertices ! j))
             in map_option (compact_graph.restore vertex_count vertices)
                  (solver compact (length vertices) cost))
      else None)"

definition staged_public where
  "staged_public = solve_reachable core_answer"

lemma same_arc_walk:
  assumes "set A=set B"
  shows "is_arc_walk A u p v=is_arc_walk B u p v"
  by (induction p arbitrary: u) (auto simp: assms split: prod.splits)

lemma weight_extent:
  "0<weight_bound A" "(u,v,z)\<in>set A \<Longrightarrow> -int(weight_bound A)\<le>z"
proof -
  let ?ns="insert 1 (set(map (\<lambda>z. nat(-z)) (weights A)))"
  have f: "finite ?ns" by simp
  have "1\<le>Max ?ns" by (rule Max_ge[OF f]) simp
  then show "0<weight_bound A" unfolding weight_bound_def by arith
  assume e: "(u,v,z)\<in>set A"
  have "nat(-z)\<in>?ns" using e by (force simp: image_iff)
  then have "nat(-z)\<le>Max ?ns" by (rule Max_ge[OF f])
  then show "-int(weight_bound A)\<le>z" unfolding weight_bound_def by linarith
qed

context unbounded_compaction
begin

interpretation D: compact_graph n "erase_weights A" source ns "records ns" by (rule records_rep[OF ns reached])

abbreviation "edgeweight i j \<equiv> least_weight A (ns!i) (ns!j)"

lemma compact_ends: "i < length C \<Longrightarrow> fst (C ! i) < length ns \<and> fst (snd (C ! i)) < length ns"
proof -
  assume i: "i < length C"
  obtain u v z where pair: "C ! i = (u, v, z)" by (cases "C ! i")
  have mem: "(u, v, z) \<in> set C" using nth_mem[OF i] by (simp only: pair)
  obtain x where arc: "(u, v, x) \<in> set (records ns)" using mem[unfolded arc_rep] by blast
  show ?thesis using D.lift_edge[OF arc] by (simp only: pair fst_conv snd_conv; blast)
qed

text \<open>The staged, band and RAM solvers use the same two adjacency layouts.
  The forward rows contain exactly the compact arcs, so reordering them
  preserves the walks used in the shortest path contract.\<close>

lemma compact_rows:
  shows "staged_sssp (length ns) (row_offsets (length ns) C) (row_heads (length ns) C) (row_ids (length ns) C) (tails C) (targets C)
     (weight_bound C) (map ((!) (weights C)) (row_ids (length ns) C True)) edgeweight"
    and "set (arcs (length ns) (row_offsets (length ns) C True) (row_heads (length ns) C True)
           (map ((!) (weights C)) (row_ids (length ns) C True))) = set C"
proof -
  let ?n="length ns" and ?f="tails C" and ?t="targets C" and ?w="weights C"
  let ?st="row_offsets ?n C" and ?to="row_heads ?n C" and ?eid="row_ids ?n C"
  let ?raw="map ((!) ?w) (?eid True)" and ?B="weight_bound C"
  have nz: "0<?n" using ns by simp
  note facts = compact_ends
  interpret F: adjacency ?n ?f ?t by unfold_locales (use facts in auto)
  interpret B: adjacency ?n ?t ?f by unfold_locales (use facts in auto)
  have forward: "?st True=F.st" "?to True=F.dest" "?eid True=F.ids" and
    backward: "?st False=B.st" "?to False=B.dest" "?eid False=B.ids"
    by (simp_all add: row_offsets_def row_heads_def row_ids_def)
  interpret G: word_rows ?n ?st ?to ?eid ?f ?t
  proof
    show "0<?n" by fact
    show "length ?t=length ?f" by simp
    show "length(?st out)=Suc ?n" "sorted(?st out)" "?st out!?n=length(?to out)" "length(?eid out)=length(?to out)"
      for out by (cases out; simp_all only: forward backward F.layout B.layout)+
    show "?to out!i<?n \<and> ?eid out!i<length ?f" if "i<length(?to out)" for out i
      using that F.heads[of i] B.heads[of i] by (cases out; simp_all add: forward backward)
    show "(?f!(?eid out!i),?t!(?eid out!i))=(if out then (u,?to out!i) else (?to out!i,u))"
      if u: "u<?n" and i: "i\<in>set(out_edges(?st out) u)" for out u i
      using i F.member[OF u, of i] B.member[OF u, of i] by (cases out; simp_all only: forward backward if_True if_False; blast)
    show "(let u=if out then ?f!i else ?t!i in u<?n \<and> (\<exists>e\<in>set(out_edges(?st out) u). ?eid out!e=i))"
      if i: "i<length ?f" for out i
      using F.covers[OF i] B.covers[of i] facts[of i] i by (cases out; simp_all add: forward backward Let_def)
  qed
  have heads: "\<forall>e<length F.dest. F.dest!e<?n" by (intro allI impI, drule F.heads, erule conjunct1)
  have count: "length ?raw=length F.dest" by (simp add: forward)
  have rows: "csr ?n (?st True) (?to True) ?raw"
    unfolding csr_def forward by (intro conjI; (rule F.layout | rule count[unfolded forward] | rule heads))
  let ?es="arcs ?n (?st True) (?to True) ?raw"
  have costs: "set ?es=set C"
  proof (intro set_eqI)
    fix a :: arc obtain u v z where a: "a=(u,v,z)" by (cases a)
    show "(a\<in>set ?es)=(a\<in>set C)"
    proof
      assume "a\<in>set ?es"
      then obtain i where i: "u<?n" "i\<in>set(out_edges(?st True) u)" "v=?to True!i" "z=?raw!i"
        by (simp only: a in_arcs; blast)
      have b: "i<length(?to True)" by (rule out_edges_bound[OF rows i(1,2)])
      have ix: "?eid True!i<length C" using F.heads[of i] b by (simp add: forward)
      have xy: "?f!(?eid True!i)=u" "?t!(?eid True!i)=v" using G.row[OF i(1,2)] by (simp_all add: i)
      have w: "z=?w!(?eid True!i)" using i(4) b by (simp add: forward)
      obtain x y t where e: "C!(?eid True!i)=(x,y,t)" by (cases "C!(?eid True!i)")
      have "a=C!(?eid True!i)" using xy w by (simp add: a e ix)
      then show "a\<in>set C" using nth_mem[OF ix] by simp
    next
      assume "a\<in>set C" then obtain i where i: "i<length C" "C!i=a" by (auto simp: in_set_conv_nth)
      have uv: "?f!i=u" "?t!i=v" "?w!i=z" using i by (simp_all add: a)
      have u: "u<?n" using i facts[OF i(1)] by (simp add: a)
      obtain e where e: "e\<in>set(out_edges(?st True) u)" "?eid True!e=i" using F.covers[of i] i(1) uv(1) by (simp only: forward length_map; blast)
      have b: "e<length(?to True)" by (rule out_edges_bound[OF rows u e(1)])
      show "a\<in>set ?es" unfolding a in_arcs
        using u e uv b G.row[OF u e(1)] by (intro exI[of _ e]; simp add: forward)
    qed
  qed
  have walks: "\<And>u p v. is_arc_walk ?es u p v=is_arc_walk C u p v" by (rule same_arc_walk[OF costs])
  show "set ?es = set C" by (rule costs)
  show "staged_sssp ?n ?st ?to ?eid ?f ?t ?B ?raw edgeweight"
  proof (rule staged_sssp.intro[OF G.word_rows_axioms], rule residue_csr.intro, rule compact_integer_graph.intro)
    show "0<?n" by fact
    show "0<?B" by (rule weight_extent)
    show "u<?n \<and> v<?n \<and> z=edgeweight u v \<and> -int ?B\<le>z" if a: "(u,v,z)\<in>set ?es" for u v z
    proof -
      obtain x where x: "(u,v,x)\<in>set(records ns)" "z=edgeweight u v" using a[unfolded costs] arc_rep by blast
      show ?thesis using D.lift_edge[OF x(1)] weight_extent(2)[OF a[unfolded costs]] x(2) by blast
    qed
    show "reachable ?es 0 i" if "i<?n" for i using compact_live[OF that] by (simp only: reachable_def walks)
    show "residue_csr_axioms ?n (?st True) (?to True) ?raw" by (rule residue_csr_axioms.intro, rule rows)
  qed
qed

lemma solve_from_rows_correct:
  assumes solve: "\<And>n st dest ids tails heads bound raw cost certificate.
    staged_sssp n st dest ids tails heads bound raw cost \<Longrightarrow>
    \<exists>r. solver n st dest ids tails heads bound raw cost certificate = Some r \<and>
        correct_unbounded_shortest_paths n (arcs n (st True) (dest True) raw) 0 r"
  shows "\<exists>r. solve_from_rows solver C (length ns) edgeweight = Some r \<and>
        correct_unbounded_shortest_paths (length ns) C 0 r"
proof -
  let ?n = "length ns"
  let ?raw = "map ((!) (weights C)) (row_ids ?n C True)"
  let ?edges = "arcs ?n (row_offsets ?n C True) (row_heads ?n C True) ?raw"
  let ?width = "Suc (bits ?n)"
  obtain h certificate where scan: "row_certificate ?width ?width ?edges = (h, certificate)"
    by (cases "row_certificate ?width ?width ?edges")
  have walks: "\<And>u p v. is_arc_walk ?edges u p v = is_arc_walk C u p v"
    by (rule same_arc_walk[OF compact_rows(2)])
  show ?thesis using solve[OF compact_rows(1), of certificate]
    unfolding solve_from_rows_def Let_def scan prod.case correct_shortest_paths_def
      correct_distance_label_def reachable_negative_cycle_def reachable_def is_shortest_distance_def walks .
qed

theorem public_core:
  "\<exists>r. core_answer C (length ns) edgeweight = Some r \<and>
        correct_unbounded_shortest_paths (length ns) C 0 r"
  unfolding core_answer_def by (rule solve_from_rows_correct[where solver=staged_sssp.answer, OF staged_sssp.staged_sssp_correct])

lemma restore_word:
  assumes ok: "correct_unbounded_shortest_paths (length ns) C 0 r"
  shows "correct_unbounded_shortest_paths n A source (D.restore r)"
proof (cases r)
  case Negative_Cycle then show ?thesis using ok cycle_transfer by (simp add: D.restore_def correct_shortest_paths_def)
next
  case Overflow then show ?thesis using ok by (simp add: correct_shortest_paths_def)
next
  case (Distances ds)
  have nc: "\<not>reachable_negative_cycle A source" and len: "length ds=length ns" using Distances ok cycle_transfer by (simp_all add: correct_shortest_paths_def)
  have each: "\<And>i. i<length ns \<Longrightarrow> correct_distance_label (\<lambda>_. True) C 0 i (ds ! i)"
    using Distances ok by (simp add: correct_shortest_paths_def)
  let ?look="map_of(zip ns [0..<length ns])"
  have point: "correct_distance_label (\<lambda>_. True) A source v (Option.bind (?look v) ((!) ds))" for v
  proof (cases "v\<in>set ns")
    case False then have none: "?look v=None" by (auto simp: map_of_eq_None_iff set_zip)
    have "\<not>reachable A source v" using False reach_index nth_mem by blast
    then show ?thesis by (simp add: none correct_distance_label_def)
  next
    case True then obtain i where i: "i<length ns" "ns!i=v" by (auto simp: in_set_conv_nth)
    have key: "?look v=Some i" using map_of_zip_nth[of ns "[0..<length ns]" i] ns(1) i by simp
    obtain d where d: "ds!i=Some d" "is_shortest_distance C 0 i d" using compact_live[OF i(1)] each[OF i(1)] by (cases "ds!i") (auto simp: correct_distance_label_def)
    show ?thesis using distance_transfer[OF conjI[OF i] d(2)] by (simp add: key d correct_distance_label_def)
  qed
  show ?thesis using nc len point by (simp add: D.restore_def correct_shortest_paths_def Distances)
qed
end

lemma solve_reachable_correct:
  assumes solve: "\<And>ns. unbounded_compaction n A s ns \<Longrightarrow>
    \<exists>r. solver (weighted_records A ns) (length ns) (\<lambda>i j. least_weight A (ns ! i) (ns ! j)) = Some r \<and>
        correct_unbounded_shortest_paths (length ns) (weighted_records A ns) 0 r"
  shows "(\<exists>r. solve_reachable solver n A s=Some r) \<longleftrightarrow> valid_unbounded_input n A s"
  "solve_reachable solver n A s=Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r"
proof -
  have ok: "\<exists>r. solve_reachable solver n A s=Some r \<and> correct_unbounded_shortest_paths n A s r" if valid: "valid_unbounded_input n A s"
  proof -
    interpret G: input_graph n "erase_weights A" s
      by (rule erased_input_graph[OF valid])
    obtain seen ord where run: "G.dfs=Some([],seen,ord)" and good: "G.dfs_inv([],seen,ord)" by (rule G.dfs_final)
    note g=G.dfs_reachable[OF good]
    interpret C: unbounded_compaction n A s "rev seen"
      by (rule unbounded_compaction.intro[OF G.input_graph_axioms], rule unbounded_compaction_axioms.intro)
         (use g in \<open>simp_all add: rev_nth last_conv_nth\<close>)
    obtain r where res: "solver C.C (length (rev seen)) C.edgeweight = Some r"
      "correct_unbounded_shortest_paths (length(rev seen)) C.C 0 r"
      using solve[OF C.unbounded_compaction_axioms] by blast
    have got: "solve_reachable solver n A s=Some(compact_graph.restore n (rev seen) r)"
      by (simp only: solve_reachable_def if_P[OF valid] run option.case prod.case Let_def res(1) option.map)
    show ?thesis using got C.restore_word[OF res(2)] by blast
  qed
  have fail: "solve_reachable solver n A s=None" if "\<not>valid_unbounded_input n A s" using that by (simp add: solve_reachable_def)
  show "(\<exists>r. solve_reachable solver n A s=Some r) \<longleftrightarrow> valid_unbounded_input n A s" using ok fail by (cases "valid_unbounded_input n A s"; fastforce)
  show "solve_reachable solver n A s=Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r" using ok fail by (cases "valid_unbounded_input n A s"; fastforce)
qed

theorem staged_public_correct:
  "(\<exists>r. staged_public n A s=Some r) \<longleftrightarrow> valid_unbounded_input n A s"
  "staged_public n A s=Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r"
  unfolding staged_public_def
  by (rule solve_reachable_correct[OF unbounded_compaction.public_core] | assumption)+

text \<open>Keep executable regression evaluations outside the proof of the public result.\<close>
ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms staged_public_correct}) then ()
  else error "The public staged SSSP theorem depends on an oracle"
\<close>

end
