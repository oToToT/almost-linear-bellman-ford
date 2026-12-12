section \<open>Indexing original edges by unsigned vertex ID and insertion order\<close>
theory Sparse_Index
  imports Public_Dense_Probe Isabelle_LLVM_Time.Sorting_Results
begin

abbreviation "index_vertex_assn \<equiv> unat_assn' TYPE(64)"
abbreviation "index_key_assn \<equiv> unat_assn' TYPE(128)"
abbreviation "index_arc_assn \<equiv> index_vertex_assn \<times>\<^sub>a index_vertex_assn \<times>\<^sub>a probe_key_assn"

lemma unsigned_widen[sepref_fr_rules]:
  "(\<lambda>x. ll_zext x TYPE(128 word), PR_CONST (SPECc1 ''zext'' (id :: nat \<Rightarrow> nat)))
     \<in> index_vertex_assn\<^sup>k \<rightarrow>\<^sub>a index_key_assn"
proof -
  have up: "is_up' UCAST(64 \<rightarrow> 128)" by (simp add: is_up')
  show ?thesis unfolding SPECc1_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
    supply [simp] = in_br_conv unat_rel_def unat.rel_def
    apply sepref_to_hoare
    apply (subst llvm_prim_arith_setup.ll_zext_simp[OF up])
    apply vcg
    apply (simp add: unat_ucast_upcast is_up sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

lemma index_widen[sepref_fr_rules]:
  "(\<lambda>x. ll_zext x TYPE(128 word), PR_CONST (SPECc1 ''zext'' (id :: nat \<Rightarrow> nat)))
     \<in> vid_assn\<^sup>k \<rightarrow>\<^sub>a index_key_assn"
proof -
  have up: "is_up' UCAST(64 \<rightarrow> 128)" by (simp add: is_up')
  show ?thesis unfolding SPECc1_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
    supply [simp] = in_br_conv unat_rel_def unat.rel_def snat_rel_def snat.rel_def
    apply sepref_to_hoare
    apply (subst llvm_prim_arith_setup.ll_zext_simp[OF up])
    apply vcg
    apply (simp add: unat_ucast_upcast is_up snat_eq_unat sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

abbreviation "key_base \<equiv> 18446744073709551616 :: nat"
definition edge_index_key where "edge_index_key es i = fst (es!i) * key_base + i"
definition raw_index where "raw_index es = map (edge_index_key es) [0..<length es]"

definition fill_index_body where
  "fill_index_body es i keys = doN {
     (u,_,_) \<leftarrow> mop_array_nth es i;
     u \<leftarrow> SPECc1 ''zext'' id u;
     j \<leftarrow> SPECc1 ''zext'' id i;
     ASSERT (u * key_base < max_unat 128);
     hi \<leftarrow> SPECc2 ''mul'' (*) u (unat_const TYPE(128) key_base);
     ASSERT (hi+j < max_unat 128);
     k \<leftarrow> SPECc2 ''add'' (+) hi j;
     mop_array_upd keys i k
   }"

definition fill_index where
  "fill_index es m = doN {
     keys \<leftarrow> mop_array_new index_key_assn (unat_const TYPE(128) 0) m;
     for_loop 0 m (fill_index_body es) keys
   }"

abbreviation "fill_charge \<equiv> mop_array_nth_cost + Abstract_Cost.cost ''zext'' (2::nat)
    + Abstract_Cost.cost ''mul'' 1 + Abstract_Cost.cost ''add'' 1 + mop_array_upd_cost"
definition fill_index_cost where "fill_index_cost m = cost'_narray_new m + row_loop_cost m fill_charge"

lemma fill_loop_correct:
  fixes es :: "arc list"
  assumes m: "m=length es" "m < max_snat 64" and tails: "\<And>i. i<m \<Longrightarrow> fst (es!i) < 2^64"
  shows "for_loop 0 m (fill_index_body es) (replicate m 0)
     \<le> SPECT (emb (\<lambda>r. r=raw_index es) (lift_acost (row_loop_cost m fill_charge)))"
proof -
  let ?I = "\<lambda>i xs. length xs=m \<and> (\<forall>j<i. xs!j=edge_index_key es j)"
  have loop: "for_loop 0 m (fill_index_body es) (replicate m 0)
      \<le> SPECT (emb (?I m) (lift_acost (row_loop_cost m fill_charge)))"
  proof (rule row_loop_rule[where I="?I"])
    fix i xs assume i: "i<m" and I: "?I i xs"
    obtain u v w where e: "es!i=(u,v,w)" by (cases "es!i")
    have u: "u<key_base" using tails[OF i] unfolding e by simp
    have bound: "u*key_base < max_unat 128" "u*key_base+i < max_unat 128"
      using u i m(2) unfolding max_snat_def max_unat_def by simp_all
    have updated: "?I (Suc i) (xs[i:=u*key_base+i])" using I i e
      by (auto simp: nth_list_update less_Suc_eq edge_index_key_def)
    show "fill_index_body es i xs \<le> SPECT (emb (?I (Suc i)) (lift_acost fill_charge))"
      unfolding fill_index_body_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def SPECc1_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using i m I bound updated e by (auto simp: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed (use m in auto)
  show ?thesis
    apply (rule order.trans[OF loop SPECT_emb_mono])
    using m by (intro nth_equalityI) (auto simp: raw_index_def)
qed

lemma fill_index_correct:
  fixes es :: "arc list"
  assumes "m=length es" "m < max_snat 64" "\<And>i. i<m \<Longrightarrow> fst (es!i)<2^64"
  shows "fill_index es m \<le> SPECT (emb (\<lambda>r. r=raw_index es) (lift_acost (fill_index_cost m)))"
  unfolding fill_index_def mop_array_new_def mop_list_init_def unat_const_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF fill_loop_correct[OF assms]])
  by (simp_all add: fill_index_cost_def emb'_def lift_acost_propagate)

sepref_def fill_index_impl is "uncurry fill_index"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a array_assn index_key_assn"
  unfolding fill_index_def for_loop_def fill_index_body_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

lemmas fill_index_llvm = llvm_costed_refinement[OF fill_index_impl.refine[to_hnr, unfolded APP_def] fill_index_correct]

definition sparse_index where "sparse_index es = sort (raw_index es)"
abbreviation "key_tail k \<equiv> k div key_base"
abbreviation "key_edge k \<equiv> k mod key_base"

lemma sparse_index_stable:
  assumes room: "length es < key_base"
  shows "map (\<lambda>k. key_edge k) (filter (\<lambda>k. key_tail k=u) (sparse_index es)) =
    filter (\<lambda>i. fst (es!i)=u) [0..<length es]"
proof -
  let ?row = "filter (\<lambda>i. fst (es!i)=u) [0..<length es]"
  have same: "filter (\<lambda>k. key_tail k=u) (raw_index es) = map (\<lambda>i. u*key_base+i) ?row"
    unfolding raw_index_def filter_map comp_def
    apply (rule map_cong)
    subgoal using room by (intro filter_cong) (auto simp: edge_index_key_def)
    by (auto simp: edge_index_key_def)
  have ordered: "linorder_class.sorted (map (\<lambda>i. u*key_base+i) ?row)"
    using sorted_wrt_filter[OF List.sorted_upt, of "\<lambda>i. fst (es!i)=u"]
    by (simp add: List.sorted_map)
  show ?thesis unfolding sparse_index_def filter_sort same sorted_sort_id[OF ordered] map_map
    using room by (intro map_idI) (auto simp: comp_def)
qed

lemma (in input_graph) sparse_index_heads:
  assumes "length es < key_base"
  shows "map (\<lambda>k. fst (snd (es!key_edge k))) (filter (\<lambda>k. key_tail k=u) (sparse_index es)) = heads u"
proof -
  note row = arg_cong[OF sparse_index_stable[OF assms, of u], of "map (\<lambda>i. fst (snd (es!i)))"]
  have ids: "map ((!) es) (filter (\<lambda>i. fst (es!i)=u) [0..<length es]) = filter (\<lambda>e. fst e=u) es"
    using filter_map[of "\<lambda>e. fst e=u" "(!) es" "[0..<length es]"] by (simp add: comp_def map_nth)
  have dest: "(\<lambda>(_,v,_). v) = (\<lambda>e::arc. fst (snd e))"
    and src: "(\<lambda>(x,_,_). x=u) = (\<lambda>e::arc. fst e=u)"
    by (rule ext; rename_tac e; case_tac e; rename_tac a bc; case_tac bc; simp)+
  show ?thesis using row arg_cong[OF ids, of "map (fst \<circ> snd)"]
    by (simp add: map_map comp_def heads_def dest src)
qed

definition [llvm_code]: "make_sparse_index es m \<equiv> doM {
    p \<leftarrow> fill_index_impl es m;
    unat_sort_introsort_impl p (0::64 word) m
  }"

lemma sorted_whole_index:
  assumes slice: "unat_sort.slice_sort_aux (raw_index es) xs 0 (length es)"
  shows "xs = sparse_index es"
proof -
  have sz: "length xs=length es" using slice by (simp add: raw_index_def)
  have all: "take (length es) xs=xs" using sz by simp
  have eq: "mset xs=mset (raw_index es)" and sorted: "linorder_class.sorted xs"
    using slice by (simp_all add: all sort_spec_def Misc.slice_def raw_index_def le_by_lt_def not_less)
  show ?thesis using arg_cong[OF eq, of sorted_list_of_multiset] sorted_sort_id[OF sorted]
    by (simp add: sparse_index_def)
qed

declare fill_index_impl_def[llvm_inline] unat_sort.introsort_impl_def[llvm_inline]

theorem make_sparse_index_correct:
  fixes es :: "arc list"
  assumes size: "m=length es" "m < max_snat 64"
    and tails: "\<And>i. i<m \<Longrightarrow> fst (es!i)<2^64"
  shows "llvm_htriple
    ($lift_acost (fill_index_cost m) \<and>* $unat_sort.introsort_impl_cost m **
       array_assn index_arc_assn es ep \<and>* vid_assn m mi)
    (make_sparse_index ep mi)
    (\<lambda>p. array_assn index_key_assn (sparse_index es) p \<and>* array_assn index_arc_assn es ep \<and>* vid_assn m mi)"
proof -
  note fill = fill_index_llvm[OF size tails, unfolded hn_ctxt_def]
  have bounds: "0 \<le> m \<and> m \<le> length (raw_index es)" using size by (simp add: raw_index_def)
  note sorting = unat_sort.introsort_final_hoare_triple[OF bounds,
    where l'="0::64 word" and h'=mi and 'a=128, unfolded Nat.diff_0]
  have zero: "vid_assn 0 (0::64 word) = \<box>"
    by (simp add: pure_def snat_rel_def snat.rel_def in_br_conv snat_invar_0 snat_eq_unat(2) pure_true_conv)
  note raw_sort = sorting[unfolded zero sep_conj_empty sep_conj_empty']
  have sort: "llvm_htriple ($unat_sort.introsort_impl_cost m \<and>* array_assn index_key_assn (raw_index es) p \<and>* vid_assn m mi)
         (unat_sort_introsort_impl p 0 mi)
         (\<lambda>r. array_assn index_key_assn (sparse_index es) r \<and>* vid_assn m mi)" for p
    apply (rule cons_post_rule[OF raw_sort])
    using sorted_whole_index[where es=es] size(1)
    apply (auto simp: entails_lift_extract_simps pred_lift_extract_simps sep_conj_exists sep_conj_ac)
    by (auto simp: pred_lift_move_front_simps pred_lift_extract_simps; simp add: sep_conj_ac)
  show ?thesis unfolding make_sparse_index_def
    supply [vcg_rules] = fill sort
    by vcg
qed

lemma sparse_index_credit_total:
  "Sum_any (the_acost (fill_index_cost m)) + project_all (unat_sort.introsort_impl_cost m)
   = 4701 + 5 * Discrete.log m + 244 * m + 455 * (m * Discrete.log m)"
  unfolding fill_index_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def unat_sort_allcost_simp
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)


lemma (in input_graph) index_tail_fits:
  assumes "n \<le> 2^64" "i<length es" shows "fst (es!i)<2^64"
proof -
  obtain u v w where e: "es!i=(u,v,w)" by (cases "es!i")
  with nth_mem[OF assms(2)] have "(u,v,w)\<in>set es" by simp
  with wf have "u<n" by (auto simp: valid_input_graph_def)
  with assms(1) show ?thesis by (simp add: e)
qed

lemmas (in input_graph) make_input_index_correct =
  make_sparse_index_correct[OF refl _ index_tail_fits]

end
