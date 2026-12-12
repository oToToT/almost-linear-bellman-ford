section \<open>Sorted sparse output in original vertex IDs\<close>
theory Sparse_Solver
  imports Solver
begin

definition sparse_labels where
  "sparse_labels ns ds = map (\<lambda>v. (v,the (ds ! compact_id ns v))) (sort ns)"

fun sparse_restore where
  "sparse_restore ns Negative_Cycle = Sparse_Negative_Cycle"
| "sparse_restore ns Overflow = Sparse_Overflow"
| "sparse_restore ns (Distances ds) = Sparse_Distances (sparse_labels ns ds)"

context compact_graph
begin

lemma sparse_restore_correct:
  assumes correct: "correct_shortest_paths fits_signed_64_bits N C 0 r"
  shows "correct_sparse_encoding n A source (sparse_restore names r)"
proof (cases r)
  case Negative_Cycle then show ?thesis using restore_correct[OF correct] by (simp add: correct_sparse_encoding_def restore_def)
next
  case Overflow then show ?thesis using restore_correct[OF correct] by (simp add: correct_sparse_encoding_def restore_def)
next
  case (Distances ds)
  let ?index = "map_of (zip names [0..<N])"
  let ?entries = "sparse_labels names ds"
  have keys: "map fst ?entries = sort names" by (simp add: sparse_labels_def comp_def)
  have bounds: "\<forall>v\<in>set names. v < n"
    using live walk_ends_in_graph[OF original source]
    by (auto simp: in_set_conv_nth reachable_def; blast)
  have lookup: "map_of ?entries v = Option.bind (?index v) ((!) ds)" for v
  proof (cases "v \<in> set names")
    case False
    then have absent: "?index v = None" "map_of ?entries v = None"
      by (simp_all add: sparse_labels_def map_of_map_restrict restrict_map_def)
    show ?thesis unfolding absent by simp
  next
    case True
    then obtain i where i: "i < N" "names ! i = v" by (auto simp: in_set_conv_nth)
    have index: "?index v = Some i" using map_of_zip_nth[of names "[0..<N]" i] names(1) i by simp
    have "correct_distance_label fits_signed_64_bits C 0 i (ds ! i)"
      using correct Distances i(1) by (simp add: correct_shortest_paths_def)
    then obtain distance where "ds ! i = Some distance" using all_compact_reachable[OF i(1)]
      by (cases "ds ! i") (auto simp: correct_distance_label_def)
    then show ?thesis using True
      by (simp add: sparse_labels_def map_of_map_restrict restrict_map_def compact_id_def index)
  qed
  have decode: "map_of ?entries = (\<lambda>v. Option.bind (?index v) ((!) ds))"
    by (rule ext, rule lookup)
  show ?thesis using restore_correct[OF correct] bounds names(1)
    by (simp add: Distances correct_sparse_encoding_def keys decode restore_def)
qed

end

context input_graph
begin

definition sparse_solve where
  "sparse_solve = map_option (\<lambda>(ns,r). sparse_restore ns r) solve_compacted"

theorem sparse_solve_correct:
  assumes compact_fits
  shows "\<exists>r. sparse_solve = Some r \<and> correct_sparse_encoding n es source r"
proof -
  obtain ns A r where run: "solve_compacted = Some (ns,r)" and rep: "compact_graph n es source ns A"
    and correct: "correct_shortest_paths fits_signed_64_bits (length ns) A 0 r" using solve_compacted_correct[OF assms] by blast
  interpret G: compact_graph n es source ns A by (rule rep)
  show ?thesis using G.sparse_restore_correct[OF correct] by (simp add: sparse_solve_def run)
qed

end

end
