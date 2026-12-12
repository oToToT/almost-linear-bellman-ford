section \<open>Bucket closure on the child copies of a merge\<close>
theory Merge_Buckets
  imports Dial_Buckets "Mikan_Math.Merge_Closure_Work"
begin

context dial
begin

abbreviation "flat_links \<equiv> map (\<lambda>(v,w). (v,nat w)) (concat down)"

lemma packed_workspace:
  assumes cap: "K+length flat_links < max_snat 64" "nb<max_snat 64"
  shows "dial_workspace K down key0 low nb (offsets down) flat_links"
proof (intro dial_workspace.intro dial_axioms dial_workspace_axioms.intro)
  show "length (offsets down)=Suc K" using offsets_properties(1)[of down] down_len by simp
  show "offsets down ! v \<le> offsets down ! Suc v" if v: "v<K" for v
    using offsets_properties(1)[of down] down_len v by (intro sorted_nth_mono[OF offsets_properties(3)]) auto
  show "offsets down ! Suc v \<le> length flat_links" if v: "v<K" for v
    using sorted_nth_mono[OF offsets_properties(3)[of down], of "Suc v" K]
      offsets_properties(1,4)[of down] v down_len by simp
  fix v assume v: "v<K"
  let ?r = "out_edges (offsets down) v"
  have row: "map ((!) (concat down)) ?r=down!v" using row_positions[of v down] down_len v by simp
  have idx: "j<length (concat down)" if "j\<in>set ?r" for j
    using sorted_nth_mono[OF offsets_properties(3)[of down], of "Suc v" K]
      offsets_properties(1,4)[of down] v down_len that by (simp add: out_edges_def)
  have flat: "map abs_link (map ((!) flat_links) ?r) = map ((!) (concat down)) ?r"
  proof (unfold map_map, rule map_cong[OF refl])
    fix j assume j: "j\<in>set ?r"
    have mem: "concat down!j\<in>set (down!v)" using imageI[OF j, of "(!) (concat down)"] row by (metis set_map)
    obtain q w where e: "concat down!j=(q,w)" by (cases "concat down!j")
    have nonneg: "0\<le>w" using arcs_ok[OF v] mem by (simp add: e)
    show "(abs_link \<circ> (!) flat_links) j=concat down!j" by (simp add: comp_def idx[OF j] e nonneg)
  qed
  show "map abs_link (map ((!) flat_links) [offsets down!v..<offsets down!Suc v])=down!v"
    using flat row unfolding out_edges_def by simp
qed (use cap in \<open>simp_all add: length_concat\<close>)

end

definition seed_copy where
  "seed_copy orig offs lab i lv = doN {
    u \<leftarrow> mop_array_nth orig i;
    d \<leftarrow> mop_array_nth lab u;
    w \<leftarrow> mop_array_nth offs i;
    ASSERT (w\<le>d);
    x \<leftarrow> SPECc2 ''sub'' (-) d w;
    mop_array_upd lv i x
  }"

definition project_copy where
  "project_copy orig offs lv i lab = doN {
    u \<leftarrow> mop_array_nth orig i;
    w \<leftarrow> mop_array_nth offs i;
    x \<leftarrow> mop_array_nth lv i;
    ASSERT (x+w<max_snat 64);
    d \<leftarrow> SPECc2 ''add'' (+) x w;
    old \<leftarrow> mop_array_nth lab u;
    better \<leftarrow> SPECc2 ''icmp_slt'' (<) d old;
    MIf better (mop_array_upd lab u d) (RETURN lab)
  }"

abbreviation "copy_inputs_assn \<equiv> array_assn vid_assn \<times>\<^sub>a array_assn vid_assn"
abbreviation "copy_rows_assn \<equiv> array_assn vid_assn \<times>\<^sub>a array_assn (vid_assn \<times>\<^sub>a vid_assn)"

definition close_copies where
  "close_copies = (\<lambda>(starts,links) (orig,offs) k m nb lab. doN {
     lv \<leftarrow> mop_array_new vid_assn 0 k;
     lv \<leftarrow> for_loop 0 k (seed_copy orig offs lab) lv;
     lv \<leftarrow> dial_pass starts links k m nb lv;
     for_loop 0 k (project_copy orig offs lv) lab
   })"

sepref_register dial_pass
sepref_def close_copies_impl is "uncurry5 close_copies"
  :: "copy_rows_assn\<^sup>k *\<^sub>a copy_inputs_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>d
      \<rightarrow>\<^sub>a array_assn vid_assn"
  unfolding close_copies_def seed_copy_def project_copy_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

definition copy_seed_charge where
  "copy_seed_charge = mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost +
      Abstract_Cost.cost ''sub'' (1::nat) + mop_array_upd_cost"
definition copy_project_charge where
  "copy_project_charge = mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost +
     Abstract_Cost.cost ''add'' (1::nat) + Abstract_Cost.cost ''icmp_slt'' 1 + Abstract_Cost.cost ''if'' 1 + mop_array_upd_cost"
definition close_budget where
  "close_budget k m nb = cost'_narray_new k + row_loop_cost k copy_seed_charge +
      dial_pass_budget k m nb + row_loop_cost k copy_project_charge"

context merge_graph
begin

abbreviation "merge_links \<equiv> map (\<lambda>(v,w). (v,nat w)) (concat down)"
abbreviation "label_levels ls \<equiv> map (\<lambda>x. nat (x-low)) ls"

lemma seed_copies_correct:
  assumes ls: "length ls=n" "\<And>u. u<n \<Longrightarrow> floor \<le> ls!u \<and> ls!u \<le> 0" and size: "K<max_snat 64"
  shows "for_loop 0 K (seed_copy orig (map nat off) (label_levels ls)) (replicate K 0)
    \<le> SPECT (emb (\<lambda>r. r=label_levels (key0_of ls)) (lift_acost (row_loop_cost K copy_seed_charge)))"
proof -
  interpret D: dial K down "key0_of ls" low nbk using dial_ok[OF ls] by (simp add: key0_of_def)
  let ?out="label_levels (key0_of ls)"
  let ?I = "\<lambda>i lv. length lv=K \<and> (\<forall>j<i. lv!j=?out!j)"
  have step: "seed_copy orig (map nat off) (label_levels ls) i lv \<le>
    SPECT (emb (?I (Suc i)) (lift_acost copy_seed_charge))" if i: "i<K" and I: "?I i lv" for i lv
  proof -
    have u: "orig!i<n" using copy_vertex[OF i] by simp
    have off: "0\<le>off!i" using off_range[OF i] by arith
    have low: "low\<le>ls!(orig!i)-off!i" using D.key0_rng[OF i] i by (simp add: key0_of_def)
    have diff: "nat (off!i) \<le> nat (ls!(orig!i)-low)"
        "nat (ls!(orig!i)-low)-nat(off!i)=?out!i"
      subgoal using low off by linarith
      using i low off by (simp add: key0_of_def; linarith)
    have rep: "?I (Suc i) (lv[i:=?out!i])" using i I by (auto simp: nth_list_update less_Suc_eq)
    show ?thesis unfolding seed_copy_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using i I u len_off ls(1) diff rep by (simp_all add: K_def emb'_def copy_seed_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed
  have run: "for_loop 0 K (seed_copy orig (map nat off) (label_levels ls)) (replicate K 0)
      \<le> SPECT (emb (?I K) (lift_acost (row_loop_cost K copy_seed_charge)))"
    apply (rule row_loop_rule[where I="?I", OF size _ _ step])
    by (simp_all add: copy_seed_charge_def)
  show ?thesis apply (rule order.trans[OF run SPECT_emb_mono])
    using D.key0_len by (intro nth_equalityI) auto
qed

lemma project_copies_correct:
  assumes ls: "length ls=n" "\<And>u. u<n \<Longrightarrow> floor \<le> ls!u \<and> ls!u \<le> 0"
    and pass: "dial.drun K down (key0_of ls) low nbk = Some (map (\<lambda>x. low+int x) lv,bk,j)"
    and size: "K<max_snat 64" "nbk<max_snat 64"
  shows "for_loop 0 K (project_copy orig (map nat off) lv) (label_levels ls)
     \<le> SPECT (emb (\<lambda>r. r=label_levels (closure ls)) (lift_acost (row_loop_cost K copy_project_charge)))"
proof -
  interpret D: dial K down "key0_of ls" low nbk using dial_ok[OF ls] by (simp add: key0_of_def)
  let ?key = "D.abs_keys lv"
  let ?weight = "\<lambda>i. ?key!i+off!i"
  let ?f = "\<lambda>i u. fold (\<lambda>j acc. min acc (?weight j)) (filter (\<lambda>j. orig!j=u) [0..<i]) (ls!u)"
  let ?I = "\<lambda>i lab. length lab=n \<and> (\<forall>u<n. low+int(lab!u)=?f i u)"
  obtain ks bs t where done_run: "D.drun=Some (ks,bs,t)" and len: "length ks=K"
    and optimal: "\<forall>v<K. D.achieved ks v \<and> (\<forall>s p. s<K \<longrightarrow> is_arc_walk D.carcs s p v \<longrightarrow> ks!v\<le>key0_of ls!s+walk_weight p)"
    using D.drun_result by blast
  have ks: "ks=?key" using done_run pass by simp
  have key: "length lv=K" using len by (simp add: ks)
  have best: "?key!v \<le> key0_of ls!v" if "v<K" for v
    using optimal[rule_format, OF that, THEN conjunct2, rule_format, of v "[]"] that
    by (simp add: ks walk_weight_def)
  have low: "low\<le>floor" unfolding low_def total_shift_def by (simp; rule sum_list_nonneg; auto)
  have lower: "low\<le>ls!u" if "u<n" for u using ls(2)[OF that] low by linarith
  have I0: "?I 0 (label_levels ls)" using ls(1) lower by auto
  have step: "project_copy orig (map nat off) lv i lab \<le> SPECT (emb (?I (Suc i)) (lift_acost copy_project_charge))"
    if i: "i<K" and I: "?I i lab" for i lab
  proof -
    let ?u = "orig!i" and ?d = "lv!i+nat(off!i)"
    have u: "?u<n" using copy_vertex[OF i] by simp
    have off: "0\<le>off!i" using off_range[OF i] by arith
    have upper: "?key!i \<le> key0_of ls!i" using best[OF i] .
    have d: "low+int ?d=?weight i" using key i off by simp
    have below: "low+int ?d \<le> ls!?u" using upper d i by (simp add: key0_of_def)
    have fit: "?d<max_snat 64" using below ls(2)[OF u] size(2) unfolding nbk_def by linarith
    have range: "i<length orig" "i<length off" "i<length lv" "?u<length lab"
      using i key len_off u I by (simp_all add: K_def)
    let ?out = "if ?d<lab!?u then lab[?u:=?d] else lab"
    have before: "low+int(lab!v)=?f i v" if "v<n" for v using I that by blast
    have snoc: "?f (Suc i) v=(if ?u=v then min (?f i v) (?weight i) else ?f i v)" for v by simp
    have at_v: "low+int(?out!v)=?f (Suc i) v" if "v<n" for v
    proof (cases "?u=v")
      case True
      have pos: "v<length lab" using that I by simp
      have eq: "?out!v=min (lab!v) ?d" using True pos by (cases "?d<lab!v") (simp_all add: min_def)
      have shift_min: "low+int(min a b)=min (low+int a) (low+int b)" for a b::nat by (simp add: min_def)
      show ?thesis unfolding snoc eq if_P[OF True] before[OF that,symmetric] d[symmetric]
        by (rule shift_min)
    next
      case False
      have eq: "?out!v=lab!v" using False by (cases "?d<lab!?u") simp_all
      show ?thesis unfolding snoc eq if_not_P[OF False] by (rule before[OF that])
    qed
    have projected: "?I (Suc i) ?out"
      using I at_v by (cases "?d<lab!?u") auto
    show ?thesis unfolding project_copy_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using range projected fit
      apply (simp_all add: emb'_def copy_project_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
      by (sc_solve; simp add: sym_cost_simps)+
  qed
  have run: "for_loop 0 K (project_copy orig (map nat off) lv) (label_levels ls)
      \<le> SPECT (emb (?I K) (lift_acost (row_loop_cost K copy_project_charge)))"
    apply (rule row_loop_rule[OF size(1) I0 _ step]) by (simp add: copy_project_charge_def)
  have closure: "closure ls=map (?f K) [0..<n]"
    using pass unfolding closure_def key0_of_def[symmetric] by (simp add: copies_def comp_def Let_def)
  show ?thesis apply (rule order.trans[OF run SPECT_emb_mono])
    unfolding closure by (intro nth_equalityI) auto
qed

theorem close_copies_correct:
  assumes ls: "length ls=n" "\<And>u. u<n \<Longrightarrow> floor \<le> ls!u \<and> ls!u \<le> 0"
    and size: "K+length merge_links<max_snat 64" "nbk<max_snat 64"
  shows "close_copies (offsets down,merge_links) (orig,map nat off) K (length merge_links) nbk (label_levels ls)
    \<le> SPECT (emb (\<lambda>r. r=label_levels (closure ls)) (lift_acost (close_budget K (length merge_links) nbk)))"
proof -
  interpret D: dial K down "key0_of ls" low nbk using dial_ok[OF ls] by (simp add: key0_of_def)
  interpret W: dial_workspace K down "key0_of ls" low nbk "offsets down" merge_links by (rule D.packed_workspace[OF size])
  have k: "K<max_snat 64" using size by arith
  have proj: "for_loop 0 K (project_copy orig (map nat off) lv) (label_levels ls)
     \<le> SPECT (emb (\<lambda>r. r=label_levels (closure ls)) (lift_acost (row_loop_cost K copy_project_charge)))"
    if W: "W.pass_result lv" for lv
    using W project_copies_correct[OF ls _ k size(2)] by blast
  note seed = seed_copies_correct[OF ls k]
  note pass = W.dial_pass_correct[OF refl, unfolded D.bucket_of_def]
  show ?thesis unfolding close_copies_def prod.case mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF seed])
    apply assumption+
    subgoal premises seeded for keys
      unfolding seeded
      apply (rule gwp_bindT_I, rule gwp_use_spec[OF pass])
      subgoal premises done_pass for lv
        apply (rule gwp_use_spec[OF proj[OF done_pass]])
        by (simp add: emb'_def close_budget_def lift_acost_propagate add_ac)
      done
    by (simp add: Autoref_Tagging.PROTECT_def)
qed

lemmas close_copies_llvm = llvm_costed_refinement[OF close_copies_impl.refine[to_hnr, unfolded APP_def] close_copies_correct]

lemma close_merge_credits:
  "Sum_any (the_acost (close_budget K (length merge_links) nbk))
      \<le> 48 * (1+2*n+4*K) + 92 * K + 95 * (\<Sum>j\<leftarrow>[0..<m]. \<Sum>v\<leftarrow>cvs j. deg st v) + 28"
proof -
  have total: "Sum_any (the_acost (close_budget k a b)) = 48*b + 92*k + 95*a + 28" for k a b
    unfolding close_budget_def seed_budget_def dial_pass_budget_def bucket_unit_def bucket_fixed_def pop_charge_def improve_charge_def
      copy_seed_charge_def copy_project_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
        simp add: algebra_simps)
  show ?thesis unfolding total using bucket_count copy_arc_count by (simp add: length_concat; arith)
qed

end

definition [llvm_code]: "merge_closure_call stp arcptr optr fp k m nb lp \<equiv>
  close_copies_impl (stp,arcptr) (optr,fp) k m nb lp"

lemmas (in merge_graph) merge_closure_call_correct = close_copies_llvm[
  where ai="(stp,arcptr)" and bid="(optr,fp)" for stp arcptr optr fp, folded merge_closure_call_def]

declare close_copies_impl_def[llvm_inline] dial_pass_impl_def[llvm_inline]

end
