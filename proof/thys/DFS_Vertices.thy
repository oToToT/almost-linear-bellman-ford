section \<open>Compact workspace addresses for DFS on original vertex IDs\<close>
theory DFS_Vertices
  imports Sparse_Row_Search "Mikan_Math.DFS_Frames"
begin

abbreviation "arc_head e \<equiv> fst (snd e)"
definition vertex_directory where "vertex_directory es s = sort (s # map arc_head es)"

lemma directory_simps[simp]:
  "set (vertex_directory es s) = insert s (arc_head ` set es)"
  "length (vertex_directory es s) = Suc (length es)"
  "linorder_class.sorted (vertex_directory es s)"
  unfolding vertex_directory_def by (simp_all del: sort_key_simps)

text \<open>Every discovery after the source comes from an edge. Duplicate heads
  occupy adjacent positions. Only the first position of each group is used as
  an address, so a visited array needs at most one entry per edge plus the source.\<close>

lemma directory_lookup:
  fixes xs :: "nat list"
  assumes "linorder_class.sorted xs" "v\<in>set xs"
  shows "cut_at xs v < length xs \<and> xs!cut_at xs v=v"
  using assms
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have ord: "linorder_class.sorted xs" "\<forall>y\<in>set xs. x\<le>y" using Cons.prems by simp_all
  show ?case
  proof (cases "x=v")
    case True
    have "filter (\<lambda>y. y<v) xs=[]" using ord True by (auto simp: filter_empty_conv)
    with True show ?thesis by (simp add: cut_at_def)
  next
    case False
    hence mem: "v\<in>set xs" using Cons.prems by simp
    have lt: "x<v" using ord(2) mem False by fastforce
    show ?thesis using Cons.IH[OF ord(1) mem] lt by (simp add: cut_at_def)
  qed
qed

lemma (in input_graph) directory_contains:
  assumes "reachable es source v"
  shows "v \<in> set (vertex_directory es source)"
proof -
  obtain p where path: "SSSP_Spec.walk es source p v" using assms unfolding reachable_def by blast
  show ?thesis
  proof (cases p rule: rev_cases)
    case Nil with path show ?thesis by (simp)
  next
    case (snoc xs e) obtain a b w where e: "e=(a,b,w)" by (cases e)
    have "(a,v,w) \<in> set es" using path by (auto simp: snoc e walk_snoc_iff)
    then show ?thesis by (auto simp: image_iff intro!: bexI[of _ "(a,v,w)"])
  qed
qed

lemma (in input_graph) directory_slot:
  assumes r: "reachable es source v"
  defines "vs \<equiv> vertex_directory es source"
  shows "cut_at vs v \<le> length es" "vs!cut_at vs v = v"
  using directory_lookup[OF _ directory_contains[OF r]] by (simp_all add: vs_def)

lemma (in input_graph) directory_slot_injective:
  assumes "reachable es source u" "reachable es source v"
  defines "vs \<equiv> vertex_directory es source"
  shows "(cut_at vs u=cut_at vs v) = (u=v)"
  using directory_slot(2)[OF assms(1)] directory_slot(2)[OF assms(2)] unfolding vs_def by metis

text \<open>The cursor stack reads destinations from the sorted sparse index.\<close>

locale indexed_dfs = input_graph +
  assumes index_size: "length es < max_snat 64"
begin

abbreviation "keys \<equiv> sparse_index es"
abbreviation "first_pos v \<equiv> cut_at keys (v * key_base)"
abbreviation "end_pos v \<equiv> cut_at keys (v * key_base+length es)"
abbreviation "head_at j \<equiv> arc_head (es!key_edge (keys!j))"

sublocale cursors: dfs_rows n es source head_at first_pos end_pos
proof
  fix v :: nat
  note bounds = sparse_row_interval[OF refl index_size, of v]
  show "first_pos v \<le> end_pos v" by (rule bounds(1))
  show "end_pos v \<le> length es" by (rule bounds(2))
  have len: "length keys=length es" by (simp add: sparse_index_def raw_index_def)
  have room: "length es<key_base" using index_size by (simp add: max_snat_def)
  have slice: "map ((!) keys) [first_pos v..<end_pos v] =
    take (end_pos v-first_pos v) (drop (first_pos v) keys)"
    using bounds(1,2) len by (intro nth_equalityI) auto
  have same: "map ((!) keys) [first_pos v..<end_pos v] = filter (\<lambda>k. key_tail k=v) keys"
    by (simp only: slice bounds(3))
  show "map head_at [first_pos v..<end_pos v] = heads v"
    using arg_cong[OF same, of "map (\<lambda>k. arc_head (es!key_edge k))"] sparse_index_heads[OF room, of v]
    by (simp add: comp_def)
qed

lemma open_row_correct:
  assumes "v<key_base"
  shows "sparse_row keys (length es) v \<le> SPECT (emb
    (\<lambda>row. row=(first_pos v,end_pos v)) (lift_acost (sparse_row_cost (length es))))"
  apply (rule order.trans[OF sparse_row_correct[OF refl index_size assms] SPECT_emb_mono])
  by (auto split: prod.splits)

lemma dfs_storage_bound:
  assumes "cursors.well_stacked (stk,ns,fs)"
  shows "length stk + length fs = length ns" "length ns \<le> Suc (length es)"
proof -
  show "length stk + length fs = length ns" using cursors.stack_depth[OF assms] by simp
  have d: "distinct ns" and live: "\<forall>v\<in>set ns. reachable es source v"
    using assms by (auto simp: cursors.well_stacked_def dfs_inv_def)
  have "set ns \<subseteq> set (vertex_directory es source)" using live directory_contains by blast
  from card_mono[OF _ this] distinct_card[OF d] card_length[of "vertex_directory es source"]
  show "length ns \<le> Suc (length es)" by simp
qed

end

definition fill_heads_body where
  "fill_heads_body es i vs = doN {
     (_,v,_) \<leftarrow> mop_array_nth es i;
     mop_array_upd vs i v
   }"

definition fill_vertices where
  "fill_vertices es m s = doN {
     ASSERT (m+1 < max_snat 64);
     len \<leftarrow> SPECc2 ''add'' (+) m 1;
     vs \<leftarrow> mop_array_new index_vertex_assn (unat_const TYPE(64) 0) len;
     vs \<leftarrow> for_loop 0 m (fill_heads_body es) vs;
     vs \<leftarrow> mop_array_upd vs m s;
     RETURN (vs,len)
   }"

abbreviation "fill_heads_charge \<equiv> mop_array_nth_cost + mop_array_upd_cost"
definition fill_vertices_cost where
  "fill_vertices_cost m = Abstract_Cost.cost ''add'' 1 + cost'_narray_new (m+1)
      + row_loop_cost m fill_heads_charge + mop_array_upd_cost"

lemma fill_heads_loop:
  fixes es :: "arc list"
  assumes m: "m=length es" "Suc m < max_snat 64"
  shows "for_loop 0 m (fill_heads_body es) (replicate (Suc m) 0)
     \<le> SPECT (emb (\<lambda>r. length r=Suc m \<and> (\<forall>j<m. r!j=arc_head(es!j)))
        (lift_acost (row_loop_cost m fill_heads_charge)))"
proof (rule row_loop_rule[where I="\<lambda>i r. length r=Suc m \<and> (\<forall>j<i. r!j=arc_head(es!j))"])
  fix i xs assume i: "i<m" and I: "length xs=Suc m \<and> (\<forall>j<i. xs!j=arc_head(es!j))"
  show "fill_heads_body es i xs \<le> SPECT (emb (\<lambda>r. length r=Suc m \<and> (\<forall>j<Suc i. r!j=arc_head(es!j)))
     (lift_acost fill_heads_charge))"
    unfolding fill_heads_body_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using m i I by (auto simp: split_def nth_list_update less_Suc_eq emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
qed (use m in auto)

lemma fill_vertices_correct:
  fixes es :: "arc list"
  assumes m: "m=length es" "Suc m < max_snat 64"
  shows "fill_vertices es m s \<le> SPECT (emb (\<lambda>r. r=(map arc_head es @ [s], Suc m))
    (lift_acost (fill_vertices_cost m)))"
proof -
  have finish: "vs[m:=s] = map arc_head es @ [s]" if "length vs=Suc m" "\<forall>j<m. vs!j=arc_head(es!j)" for vs
    using that m(1) by (intro nth_equalityI) (auto simp: nth_append nth_list_update)
  show ?thesis unfolding fill_vertices_def mop_array_new_def mop_list_init_def mop_array_upd_def mop_list_set_def SPECc2_def unat_const_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (simp only: Suc_eq_plus1[symmetric])
    apply (rule gwp_use_spec[OF fill_heads_loop[OF m]])
    subgoal for vs
      apply (refine_vcg \<open>-\<close>)
      using finish by (auto simp: fill_vertices_cost_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
    using m by simp_all
qed

sepref_def fill_vertices_impl is "uncurry2 fill_vertices"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k \<rightarrow>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a vid_assn"
  unfolding fill_vertices_def for_loop_def fill_heads_body_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

lemmas fill_vertices_llvm = llvm_costed_refinement[OF fill_vertices_impl.refine[to_hnr, unfolded APP_def] fill_vertices_correct]

definition [llvm_code]: "make_vertices ep mi src \<equiv> doM {
    (vs,len) \<leftarrow> fill_vertices_impl ep mi src;
    unat_sort_introsort_impl vs (0::64 word) len
  }"

lemma sorted_directory:
  assumes slice: "unat_sort.slice_sort_aux (map arc_head es @ [s]) xs 0 (Suc (length es))"
  shows "xs=vertex_directory es s"
proof -
  have sz: "length xs=Suc (length es)" using slice by simp
  have all: "take (Suc (length es)) xs=xs" using sz by simp
  have eq: "mset xs=mset (s # map arc_head es)" and sorted: "linorder_class.sorted xs"
    using slice by (simp_all add: all sort_spec_def Misc.slice_def le_by_lt_def not_less)
  show ?thesis using arg_cong[OF eq, of sorted_list_of_multiset] sorted_sort_id[OF sorted]
    by (simp only: sorted_list_of_multiset_mset vertex_directory_def)
qed

declare fill_vertices_impl_def[llvm_inline]

theorem make_vertices_correct:
  fixes es :: "arc list"
  assumes size: "m=length es" "Suc m < max_snat 64"
  shows "llvm_htriple
    ($lift_acost (fill_vertices_cost m) \<and>* $unat_sort.introsort_impl_cost (Suc m) \<and>*
       array_assn index_arc_assn es ep \<and>* vid_assn m mi \<and>* index_vertex_assn s src)
    (make_vertices ep mi src)
    (\<lambda>p. array_assn index_vertex_assn (vertex_directory es s) p \<and>* array_assn index_arc_assn es ep
         \<and>* vid_assn m mi \<and>* index_vertex_assn s src)"
proof -
  note fill = fill_vertices_llvm[OF size, unfolded hn_ctxt_def]
  have bounds: "0 \<le> Suc m \<and> Suc m \<le> length (map arc_head es @ [s])" using size by simp
  have zero: "vid_assn 0 (0::64 word) = \<box>"
    by (simp add: pure_def snat_rel_def snat.rel_def in_br_conv snat_invar_0 snat_eq_unat(2) pure_true_conv)
  have post: "P \<and> (A \<and>* B \<and>* C) h" if "(A \<and>* B \<and>* C \<and>* \<up>P) h" for A B C P h
  proof -
    have "(\<up>P \<and>* A \<and>* B \<and>* C) h" using that by (simp only: sep_conj_ac)
    thus ?thesis by (simp only: pred_lift_extract_simps)
  qed
  have sort: "llvm_htriple ($unat_sort.introsort_impl_cost (Suc m) \<and>* array_assn index_vertex_assn (map arc_head es @ [s]) p \<and>* vid_assn (Suc m) len)
         (unat_sort_introsort_impl p 0 len)
         (\<lambda>r. array_assn index_vertex_assn (vertex_directory es s) r \<and>* vid_assn (Suc m) len)" for p len
    apply (rule cons_post_rule[OF unat_sort.introsort_final_hoare_triple[OF bounds, where l'="0::64 word", unfolded Nat.diff_0 zero sep_conj_empty sep_conj_empty']])
    using sorted_directory[where es=es and s=s] size(1)
    apply (auto simp: entails_lift_extract_simps pred_lift_extract_simps sep_conj_exists sep_conj_ac)
    apply (drule post)
    subgoal for r a b xs
      apply (subgoal_tac "xs=vertex_directory es s")
      by (auto simp: sep_conj_ac)
    done
  show ?thesis unfolding make_vertices_def
    supply [vcg_rules] = fill sort
    apply vcg
    subgoal for F len r a b
    proof (cases "(len,Suc m)\<in>snat_rel")
      case True
      have eq: "vid_assn (Suc m) len = \<box>" using True by (simp add: pure_def pure_true_conv)
      show ?thesis unfolding eq sep_conj_empty sep_conj_empty' by fri
    next
      case False
      have eq: "vid_assn (Suc m) len = sep_false" using False by (simp add: pure_def)
      show ?thesis by (simp add: eq ENTAILS_def entails_def sep_algebra_simps)
    qed
    done
qed

sepref_def vertex_slot_impl is "uncurry2 index_bound"
  :: "(array_assn index_vertex_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding index_bound_def index_search_body_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

lemma (in input_graph) reachable_slot_correct:
  assumes size: "Suc (length es) < max_snat 64" and live: "reachable es source v"
  defines "vs \<equiv> vertex_directory es source"
  shows "index_bound vs (Suc (length es)) v \<le> SPECT (emb
    (\<lambda>i. i=cut_at vs v \<and> i<length vs \<and> vs!i=v) (lift_acost (index_bound_cost (Suc (length es)))))"
  apply (rule order.trans[OF index_bound_correct[OF _ size] SPECT_emb_mono])
  using directory_slot[OF live] by (auto simp: vs_def)

lemmas (in input_graph) vertex_slot_llvm = llvm_costed_refinement[OF vertex_slot_impl.refine[to_hnr, unfolded APP_def] reachable_slot_correct]

lemma fill_vertex_credit_total:
  "Sum_any (the_acost (fill_vertices_cost m)) = 9 * m + 12"
  unfolding fill_vertices_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

lemma vertex_directory_credit_total:
  fixes m :: nat
  defines "k \<equiv> Suc m"
  shows "Sum_any (the_acost (fill_vertices_cost m)) + project_all (unat_sort.introsort_impl_cost k)
    = 4696 + 240 * k + (5 + 455 * k) * Discrete.log k"
  unfolding fill_vertex_credit_total unat_sort_allcost_simp k_def by (simp add: algebra_simps)

lemma vertex_slot_credit_total:
  "Sum_any (the_acost (index_bound_cost k)) = 11 * bit_length k + 3"
  unfolding index_bound_cost_def index_body_charge_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

end
