section \<open>Sorted sparse output in original vertex IDs\<close>
theory Sparse_Solver
  imports Solver
begin

datatype sparse_result = Sparse_Negative_Cycle | Sparse_Overflow | Sparse_Distances "(nat \<times> int) list"

definition sparse_labels where
  "sparse_labels ns ds = map (\<lambda>v. (v,the (ds ! compact_id ns v))) (sort ns)"

fun sparse_restore where
  "sparse_restore ns Negative_Cycle = Sparse_Negative_Cycle"
| "sparse_restore ns Overflow = Sparse_Overflow"
| "sparse_restore ns (Distances ds) = Sparse_Distances (sparse_labels ns ds)"

definition sparse_correct where
  "sparse_correct n es s r \<longleftrightarrow> (case r of
      Sparse_Negative_Cycle \<Rightarrow> sssp_correct n es s Negative_Cycle
    | Sparse_Overflow \<Rightarrow> sssp_correct n es s Overflow
    | Sparse_Distances xs \<Rightarrow> \<not> reachable_negative_cycle es s \<and> sorted (map fst xs) \<and> distinct (map fst xs)
         \<and> set (map fst xs) = {v. reachable es s v}
         \<and> (\<forall>(v,d)\<in>set xs. v < n \<and> is_distance es s v d \<and> in_int64 d))"

context compact_graph
begin

lemma sparse_restore_correct:
  assumes correct: "sssp_correct N C 0 r"
  shows "sparse_correct n A source (sparse_restore names r)"
proof (cases r)
  case Negative_Cycle then show ?thesis using restore_correct[OF correct] by (simp add: sparse_correct_def restore_def)
next
  case Overflow then show ?thesis using restore_correct[OF correct] by (simp add: sparse_correct_def restore_def)
next
  case (Distances ds)
  have nc: "\<not> reachable_negative_cycle C 0" and point: "\<And>i. i < N \<Longrightarrow>
      case ds ! i of None \<Rightarrow> \<not> reachable C 0 i | Some d \<Rightarrow> is_distance C 0 i d \<and> in_int64 d"
    using correct Distances unfolding sssp_correct_def by auto
  have names_set: "set names = {v. reachable A source v}"
    using live reach_name by (auto simp: in_set_conv_nth; blast)
  have keys: "map fst (sparse_labels names ds) = sort names" by (simp add: sparse_labels_def comp_def)
  have point': "v < n \<and> is_distance A source v (the (ds ! compact_id names v)) \<and> in_int64 (the (ds ! compact_id names v))"
    if v: "v \<in> set names" for v
  proof -
    let ?i = "compact_id names v"
    note id = compact_id_member[OF names(1) v]
    obtain d where d: "ds ! ?i = Some d" "is_distance C 0 ?i d" "in_int64 d"
      using point[OF id(1)] all_compact_reachable[OF id(1)] by (cases "ds ! ?i") auto
    have bound: "v < n" using v names_set walk_ends_in_graph[OF original source] unfolding reachable_def by blast
    show ?thesis using bound distance_lift[OF id(1) d(2)] id(2) d by simp
  qed
  show ?thesis using nc cycle_iff point' names(1) names_set
    by (auto simp: Distances sparse_correct_def keys sparse_labels_def comp_def)
qed

end

context input_graph
begin

definition sparse_solve where
  "sparse_solve = map_option (\<lambda>(ns,r). sparse_restore ns r) solve_compacted"

theorem sparse_solve_correct:
  assumes compact_fits
  shows "\<exists>r. sparse_solve = Some r \<and> sparse_correct n es source r"
proof -
  obtain ns A r where run: "solve_compacted = Some (ns,r)" and rep: "compact_graph n es source ns A"
    and correct: "sssp_correct (length ns) A 0 r" using solve_compacted_correct[OF assms] by blast
  interpret G: compact_graph n es source ns A by (rule rep)
  show ?thesis using G.sparse_restore_correct[OF correct] by (simp add: sparse_solve_def run)
qed

end

end
