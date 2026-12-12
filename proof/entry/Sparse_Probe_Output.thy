section \<open>Packing certified probe distances in vertex order\<close>
theory Sparse_Probe_Output
  imports "Mikan_Verified.Build_Rows" "Mikan_Verified.Credits" "Mikan_Verified.Sparse_Index" "Mikan_Math.Sparse_Solver"
begin

definition live_prefix where
  "live_prefix fin i = filter ((!) fin) [0..<i]"

lemma live_prefix_Suc: "live_prefix fin (Suc i) = live_prefix fin i @ (if fin!i then [i] else [])"
  by (simp add: live_prefix_def)

lemma live_prefix_bound: "length (live_prefix fin i) \<le> i"
  using length_filter_le[of "(!) fin" "[0..<i]"] by (simp add: live_prefix_def)

lemma live_prefix_room:
  assumes "i<n" "fin!i"
  shows "length (live_prefix fin i) < length (live_prefix fin n)"
proof -
  have eq: "[0..<n] = [0..<i] @ i # [Suc i..<n]"
    using upt_add_eq_append[of 0 i "n-i"] assms(1) upt_conv_Cons[OF assms(1)] by simp
  show ?thesis using assms by (simp add: live_prefix_def eq)
qed

lemma (in input_graph) packed_probe_correct:
  assumes valid_result: "sssp_correct n es source (Distances (map (\<lambda>v. if fin!v then Some (lab!v) else None) [0..<n]))"
  shows "sparse_correct n es source (Sparse_Distances (zip (live_prefix fin n) (map ((!) lab) (live_prefix fin n))))"
proof -
  let ?vs = "live_prefix fin n"
  have nc: "\<not> reachable_negative_cycle es source" and point:
    "\<And>v. v<n \<Longrightarrow> (if fin!v then is_distance es source v (lab!v) \<and> in_int64 (lab!v)
        else \<not> reachable es source v)" using valid_result by (auto simp: sssp_correct_def split: if_splits)
  have in_graph: "v<n" if "reachable es source v" for v
    using that walk_ends_in_graph[OF wf valid] by (auto simp: reachable_def)
  have live: "set ?vs = {v. reachable es source v}"
    using point in_graph is_distance_reachable by (auto simp: live_prefix_def split: if_splits; metis)
  have labels: "zip vs (map ((!) lab) vs) = map (\<lambda>v. (v,lab!v)) vs" for vs
    by (induction vs) simp_all
  have ord: "linorder_class.sorted ?vs" using sorted_filter[where f=id and xs="[0..<n]" and P="(!) fin"] by (simp add: live_prefix_def)
  have distinct: "distinct ?vs" by (simp add: live_prefix_def)
  have vals: "v<n \<and> is_distance es source v (lab!v) \<and> in_int64 (lab!v)" if "v\<in>set ?vs" for v
    using that point[of v] by (simp add: live_prefix_def)
  show ?thesis unfolding sparse_correct_def labels using nc live ord distinct vals
    by (simp add: comp_def; blast)
qed

definition count_live where
  "count_live fin n = for_loop 0 n (\<lambda>i k. doN {
    b \<leftarrow> mop_array_nth fin i;
    MIf b (doN { ASSERT (k+1 < max_snat 64); SPECc2 ''add'' (+) k 1 }) (RETURN k)
  }) 0"

definition probe_vertex :: "nat \<Rightarrow> (nat, ecost) nrest" where
  "probe_vertex x = RETURN x"

lemma probe_vertex_rule[sepref_fr_rules]:
  "(\<lambda>x. return x, probe_vertex) \<in> vid_assn\<^sup>k \<rightarrow>\<^sub>a index_vertex_assn"
  unfolding probe_vertex_def
  supply [simp] = in_br_conv unat_rel_def unat.rel_def snat_rel_def snat.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_eq_unat sep_algebra_simps)
  unfolding ENTAILS_def by (metis entails_intro_GC sep_conj_commute)

sepref_register probe_vertex

definition pack_live_step where
  "pack_live_step lab fin i st = (case st of (j,vs,ds) \<Rightarrow> doN {
    b \<leftarrow> mop_array_nth fin i;
    MIf b (doN {
      d \<leftarrow> mop_array_nth lab i;
      v \<leftarrow> probe_vertex i;
      vs \<leftarrow> mop_array_upd vs j v;
      ds \<leftarrow> mop_array_upd ds j d;
      ASSERT (j+1 < max_snat 64);
      j \<leftarrow> SPECc2 ''add'' (+) j 1;
      RETURN (j,vs,ds)
    }) (RETURN (j,vs,ds))
  })"

definition pack_probe where
  "pack_probe n lab fin = doN {
    k \<leftarrow> count_live fin n;
    vs \<leftarrow> mop_array_new index_vertex_assn (unat_const TYPE(64) 0) k;
    ds \<leftarrow> mop_array_new probe_key_assn 0 k;
    for_loop 0 n (pack_live_step lab fin) (0,vs,ds)
  }"

abbreviation "probe_count_charge \<equiv> mop_array_nth_cost + Abstract_Cost.cost ''if'' (1::nat) + Abstract_Cost.cost ''add'' 1"
abbreviation "probe_pack_charge \<equiv> probe_count_charge + mop_array_nth_cost + mop_array_upd_cost + mop_array_upd_cost"

lemma count_live_correct:
  assumes n: "length fin=n" "n<max_snat 64"
  shows "count_live fin n \<le> SPECT (emb (\<lambda>k. k=length (live_prefix fin n)) (lift_acost (row_loop_cost n probe_count_charge)))"
  unfolding count_live_def
proof (rule row_loop_rule[where I="\<lambda>i k. k=length (live_prefix fin i)"])
  show "n<max_snat 64" by fact
  show "0=length (live_prefix fin 0)" by (simp add: live_prefix_def)
  show "wfR2 probe_count_charge" by (simp add: wfR2_add)
next
  fix i k assume ix: "i<n" and k: "k=length (live_prefix fin i)"
  have fit: "k+1<max_snat 64" using live_prefix_bound[of fin i] k ix n(2) by arith
  show "(doN { b \<leftarrow> mop_array_nth fin i;
      MIf b (doN { ASSERT (k+1<max_snat 64); SPECc2 ''add'' (+) k 1 }) (RETURN k) })
      \<le> SPECT (emb (\<lambda>k. k=length (live_prefix fin (Suc i))) (lift_acost probe_count_charge))"
    unfolding mop_array_nth_def mop_list_get_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply ((rule emb_leI, (use k in \<open>simp add: live_prefix_Suc\<close>; fail),
        (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
      | (use ix n fit in simp; fail))+
    done
qed

lemma fill_live_correct:
  assumes n: "length fin=n" "length lab=n" "n<max_snat 64"
  defines "k \<equiv> length (live_prefix fin n)"
  shows "for_loop 0 n (pack_live_step lab fin) (0,replicate k 0,replicate k 0)
    \<le> SPECT (emb (\<lambda>s. s=(k,live_prefix fin n,map ((!) lab) (live_prefix fin n)))
      (lift_acost (row_loop_cost n probe_pack_charge)))"
proof -
  let ?I = "\<lambda>i (j,vs,ds). j=length (live_prefix fin i) \<and> length vs=k \<and> length ds=k
    \<and> take j vs=live_prefix fin i \<and> take j ds=map ((!) lab) (live_prefix fin i)"
  have loop: "for_loop 0 n (pack_live_step lab fin) (0,replicate k 0,replicate k 0)
    \<le> SPECT (emb (?I n) (lift_acost (row_loop_cost n probe_pack_charge)))"
  proof (rule row_loop_rule[OF n(3), where I="?I"])
    show "?I 0 (0,replicate k 0,replicate k 0)" by (simp add: live_prefix_def)
    show "wfR2 probe_pack_charge" by (simp add: wfR2_add)
  next
    fix i st assume ix: "i<n" and inv: "?I i st"
    obtain j vs ds where st: "st=(j,vs,ds)" by (cases st)
    have I: "j=length (live_prefix fin i)" "length vs=k" "length ds=k"
      "take j vs=live_prefix fin i" "take j ds=map ((!) lab) (live_prefix fin i)"
      using inv unfolding st prod.case by blast+
    have fit: "j+1<max_snat 64" using live_prefix_bound[of fin i] I(1) ix n(3) by arith
    have room: "j<k" if "fin!i" using live_prefix_room[OF ix that] I(1) by (simp add: k_def)
    have fill: "?I (Suc i) (j+1,vs[j:=i],ds[j:=lab!i])" if "fin!i"
      using I room[OF that] by (simp add: live_prefix_Suc that take_Suc_conv_app_nth list_update_append)
    have skip: "?I (Suc i) (j,vs,ds)" if "\<not>fin!i" using I by (simp add: live_prefix_Suc that)
    show "pack_live_step lab fin i st \<le> SPECT (emb (?I (Suc i)) (lift_acost probe_pack_charge))"
      unfolding pack_live_step_def probe_vertex_def st prod.case SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      subgoal apply (rule emb_leI)
        subgoal by (rule fill) assumption
        by (simp add: lift_acost_propagate lift_acost_cost sym_cost_simps)
      subgoal using fit by simp
      subgoal using room I(3) by simp
      subgoal using room I(2) by simp
      subgoal using ix n(2) by simp
      subgoal apply (rule emb_leI)
        subgoal by (rule skip) assumption
        by (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def)
      using ix n(1) by simp
  qed
  have final: "s=(k,live_prefix fin n,map ((!) lab) (live_prefix fin n))" if "?I n s" for s
    using that by (cases s) (auto simp: k_def)
  show ?thesis by (rule order.trans[OF loop SPECT_emb_mono[OF final]])
qed

definition pack_probe_cost where
  "pack_probe_cost n k = row_loop_cost n probe_count_charge + cost'_narray_new k + cost'_narray_new k +
    row_loop_cost n probe_pack_charge"

lemma pack_probe_correct:
  assumes n: "length fin=n" "length lab=n" "n<max_snat 64"
  shows "pack_probe n lab fin \<le> SPECT (emb (\<lambda>s. s=(length (live_prefix fin n),live_prefix fin n,map ((!) lab) (live_prefix fin n)))
    (lift_acost (pack_probe_cost n (length (live_prefix fin n)))))"
proof -
  have k: "length (live_prefix fin n) \<le> n" by (rule live_prefix_bound)
  show ?thesis unfolding pack_probe_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF count_live_correct[OF n(1,3)]] gwp_use_spec[OF fill_live_correct[OF n]])
    apply (all \<open>(use k n in \<open>simp add: Autoref_Tagging.PROTECT_def\<close>; fail)?\<close>)
    apply simp
    apply (rule gwp_use_spec[OF fill_live_correct[OF n]])
    apply (rule emb_leI)
    subgoal by simp
    by (simp add: pack_probe_cost_def lift_acost_propagate lift_acost_cost add_ac one_enat_def)
qed

sepref_register count_live pack_probe
sepref_def count_live_impl is "uncurry count_live"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding count_live_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_def pack_probe_impl is "uncurry2 pack_probe"
  :: "vid_assn\<^sup>k *\<^sub>a (array_assn probe_key_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
    \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a array_assn probe_key_assn"
  unfolding pack_probe_def pack_live_step_def for_loop_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

end
