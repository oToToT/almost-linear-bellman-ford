section \<open>Reachable-vertex traversal from the original edge list\<close>
theory DFS_Prepare
  imports DFS_Execute
begin

definition dfs_from_count where
  "dfs_from_count es keys m dir src = doN {
     ASSERT (Suc m < max_snat 64);
     cap \<leftarrow> SPECc2 ''add'' (+) m 1;
     dfs_traverse es keys m dir cap src
   }"

sepref_register dfs_traverse
abbreviation "dfs_result_assn \<equiv> vid_assn \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a array_assn vid_assn"

sepref_def dfs_from_count_impl is "uncurry4 dfs_from_count"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a (array_assn index_key_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
     *\<^sub>a (array_assn index_vertex_assn)\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k \<rightarrow>\<^sub>a dfs_result_assn"
  unfolding dfs_from_count_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

definition [llvm_code]: "prepare_dfs ep m src \<equiv> doM {
    keys \<leftarrow> make_sparse_index ep m;
    dir \<leftarrow> make_vertices ep m src;
    r \<leftarrow> dfs_from_count_impl ep keys m dir src;
    return (keys,dir,r)
  }"

definition [llvm_code]: "prepare_dfs_into ep m src out \<equiv> doM {
    r \<leftarrow> prepare_dfs ep m src;
    ll_store r out
  }"

context dfs_workspace
begin

abbreviation "counted_cost \<equiv> Abstract_Cost.cost ''add'' (1::nat) + traversal_cost"

lemma counted_correct:
  assumes run: "dfs=Some ([],seen,ord)"
  shows "dfs_from_count es keys (length es) directory source \<le> SPECT (emb
    (traversal_result seen ord) (lift_acost counted_cost))"
  unfolding dfs_from_count_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (simp only: Suc_eq_plus1[symmetric])
  apply (rule gwp_use_spec[OF traverse_correct[OF run]])
  using workspace_size by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)

lemmas counted_llvm = llvm_costed_refinement[OF dfs_from_count_impl.refine[to_hnr, unfolded APP_def] counted_correct]

definition prepared where
  "prepared seen ord = (\<lambda>(kp,dp,r).
     array_assn index_key_assn keys kp \<and>* array_assn index_vertex_assn directory dp \<and>*
     (EXS z. \<up>(traversal_result seen ord z) \<and>* dfs_result_assn z r))"

theorem prepare_correct:
  assumes run: "dfs=Some ([],seen,ord)"
  shows "llvm_htriple
    ($lift_acost (fill_index_cost (length es)) \<and>* $unat_sort.introsort_impl_cost (length es) \<and>*
     $lift_acost (fill_vertices_cost (length es)) \<and>* $unat_sort.introsort_impl_cost capacity \<and>*
     $lift_acost counted_cost \<and>* array_assn index_arc_assn es ep \<and>*
     vid_assn (length es) m \<and>* index_vertex_assn source src)
    (prepare_dfs ep m src)
    (\<lambda>r. prepared seen ord r \<and>* array_assn index_arc_assn es ep \<and>* vid_assn (length es) m \<and>* index_vertex_assn source src)"
proof -
  have ids: "n\<le>2^64" using vertex_size by simp
  note build = make_input_index_correct[OF index_size ids]
  note dir = make_vertices_correct[OF refl workspace_size]
  note run = counted_llvm[OF run, unfolded hn_ctxt_def]
  show ?thesis unfolding prepare_dfs_def prepared_def
    supply [vcg_rules] = build dir run
    by vcg
qed

text \<open>The two sort budgets, the traversal, and the final result store are
  all included. No number of reachable vertices or DFS iterations is needed
  to evaluate the bound.\<close>
theorem preparation_input_credits:
  fixes m
  defines "m \<equiv> length es" and "k \<equiv> Suc (length es)"
  shows "Sum_any (the_acost (fill_index_cost m)) + project_all (unat_sort.introsort_impl_cost m) +
    (Sum_any (the_acost (fill_vertices_cost m)) + project_all (unat_sort.introsort_impl_cost k)) +
    Sum_any (the_acost (counted_cost + Abstract_Cost.cost ''store'' 1)) \<le>
    (4701 + 5 * Discrete.log m + 244 * m + 455 * (m * Discrete.log m)) +
    (4696 + 240 * k + (5 + 455 * k) * Discrete.log k) +
    (4 * k + 46 + 11 * bit_length k + 22 * bit_length m +
     (2 * m + 1) * (41 + 11 * bit_length k + 22 * bit_length m))"
proof -
  have wf: "wfR2 traversal_cost"
    by (simp add: dfs_push_cost_def sparse_row_cost_def index_bound_cost_def index_body_charge_def wfR2_costmult)
  have add: "Sum_any (the_acost (counted_cost + Abstract_Cost.cost ''store'' 1)) =
      1 + Sum_any (the_acost (traversal_cost + Abstract_Cost.cost ''store'' 1))"
    by (subst add.assoc[of "Abstract_Cost.cost ''add'' 1" traversal_cost "Abstract_Cost.cost ''store'' 1"];
        simp only: sum_credits_add[OF wfR2_cost wfR2_add[OF wf wfR2_cost]] sum_credits_single)
  show ?thesis unfolding m_def k_def sparse_index_credit_total vertex_directory_credit_total add
    using traversal_input_credits by linarith
qed

lemmas prepare_into_correct = store_refined_result[OF prepare_correct, folded prepare_dfs_into_def]

end

declare make_sparse_index_def[llvm_inline] make_vertices_def[llvm_inline] dfs_from_count_impl_def[llvm_inline]
  prepare_dfs_def[llvm_inline]

end
