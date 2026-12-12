section \<open>Checked signed edge sweeps on the public edge list\<close>
theory Probe_Sweep
  imports Build_Rows "Mikan_Math.Probe_Sweep_Model"
begin

abbreviation "probe_key_assn \<equiv> sint_assn' TYPE(64)"
abbreviation "probe_arc_assn \<equiv> vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a probe_key_assn"
type_synonym probe_state = "int list \<times> bool list \<times> bool \<times> bool"

definition probe_decode where
  "probe_decode lab fin = map (\<lambda>v. if fin!v then Some (lab!v) else None) [0..<length lab]"

definition probe_valid where
  "probe_valid n lab fin \<longleftrightarrow> length lab=n \<and> length fin=n \<and> (\<forall>x\<in>set lab. fits_signed_64_bits x)"

lemma probe_nth:
  "v < length lab \<Longrightarrow> probe_decode lab fin ! v = (if fin!v then Some (lab!v) else None)"
  by (simp add: probe_decode_def)

lemma probe_update:
  assumes "v < length lab" "length fin = length lab"
  shows "probe_decode (lab[v:=x]) (fin[v:=True]) = (probe_decode lab fin)[v:=Some x]"
  by (rule nth_equalityI) (use assms in \<open>simp_all add: probe_decode_def nth_list_update\<close>)

lemma probe_range: "fits_signed_64_bits x \<longleftrightarrow> x \<in> sints 64"
  by (simp add: fits_signed_64_bits_def max_sint_def min_sint_def; arith)

definition probe_fits where
  "probe_fits d w = doN {
     neg \<leftarrow> SPECc2 ''icmp_slt'' (<) w (0::int);
     MIf neg (doN {
       ASSERT (-9223372036854775808 - w \<in> sints 64);
       lo \<leftarrow> SPECc2 ''sub'' (-) (-9223372036854775808) w;
       SPECc2 ''icmp_sle'' (\<le>) lo d
     }) (doN {
       ASSERT (9223372036854775807 - w \<in> sints 64);
       hi \<leftarrow> SPECc2 ''sub'' (-) 9223372036854775807 w;
       SPECc2 ''icmp_sle'' (\<le>) d hi
     })
   }"

abbreviation "probe_fit_charge \<equiv> cost ''icmp_slt'' (1::nat) + cost ''if'' 1 + cost ''sub'' 1 + cost ''icmp_sle'' 1"

lemma probe_fits_correct:
  assumes "fits_signed_64_bits d" "fits_signed_64_bits w"
  shows "probe_fits d w \<le> SPECT (emb (\<lambda>b. b = fits_signed_64_bits (d+w)) (lift_acost probe_fit_charge))"
  unfolding probe_fits_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms by (auto simp: probe_range[symmetric] fits_signed_64_bits_def
    emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)

definition probe_edge where
  "probe_edge es j = (\<lambda>(lab,fin,ch,ok). doN {
     (u,v,w) \<leftarrow> mop_array_nth es j;
     live \<leftarrow> mop_array_nth fin u;
     MIf live (doN {
       d \<leftarrow> mop_array_nth lab u;
       fits \<leftarrow> probe_fits d w;
       MIf fits (doN {
         ASSERT (d+w \<in> sints 64);
         z \<leftarrow> SPECc2 ''add'' (+) d w;
         old \<leftarrow> mop_array_nth lab v;
         reach \<leftarrow> mop_array_nth fin v;
         less \<leftarrow> SPECc2 ''icmp_slt'' (<) z old;
         fresh \<leftarrow> SPECc1 ''add'' Not reach;
         better \<leftarrow> SPECc2 ''or'' (\<or>) fresh less;
         MIf better (doN {
           lab \<leftarrow> mop_array_upd lab v z;
           fin \<leftarrow> mop_array_upd fin v True;
           RETURN (lab,fin,True,True)
         }) (RETURN (lab,fin,ch,True))
       }) (RETURN (lab,fin,ch,False))
     }) (RETURN (lab,fin,ch,True))
   })"

definition probe_edge_charge :: "(string,nat) acost" where
  "probe_edge_charge = cost ''load'' 5 + cost ''store'' 2 + cost ''ofs_ptr'' 7 + cost ''if'' 3
     + probe_fit_charge + cost ''add'' 2 + cost ''icmp_slt'' 1 + cost ''or'' 1"

definition observed :: "probe_state \<Rightarrow> (probe_labels \<times> bool) option" where
  "observed = (\<lambda>(lab,fin,ch,ok). if ok then Some (probe_decode lab fin,ch) else None)"

definition probe_state_ok :: "nat \<Rightarrow> probe_state \<Rightarrow> bool" where
  "probe_state_ok n = (\<lambda>(lab,fin,ch,ok). probe_valid n lab fin)"

definition record_edge where
  "record_edge e ds ch = map_option (\<lambda>(out,changed). (out,ch \<or> changed)) (probe_relax e ds)"

lemma probe_edge_correct:
  assumes I: "probe_valid n lab fin" and j: "j < length es" and arc: "es!j=(u,v,w)"
    and ends: "u<n" "v<n" and w: "fits_signed_64_bits w"
  shows "probe_edge es j (lab,fin,ch,True) \<le> SPECT (emb (\<lambda>s.
     probe_state_ok n s \<and> observed s = record_edge (u,v,w) (probe_decode lab fin) ch)
     (lift_acost probe_edge_charge))"
proof -
  let ?z = "lab!u+w"
  have bounds: "length lab=n" "length fin=n" "fits_signed_64_bits (lab!u)"
    using I ends(1) nth_mem[of u lab] by (auto simp: probe_valid_def)
  have valid: "probe_valid n (lab[v:=?z]) (fin[v:=True])" if "fits_signed_64_bits ?z"
    using that I set_update_subset_insert[of lab v ?z] by (auto simp: probe_valid_def)
  have update: "probe_decode (lab[v:=?z]) (fin[v:=True]) = (probe_decode lab fin)[v:=Some ?z]"
    by (rule probe_update) (use bounds ends in auto)
  show ?thesis
    unfolding probe_edge_def prod.case mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def SPECc1_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (simp_all only: arc prod.inject simp_thms)
    apply (elim conjE, hypsubst_thin)+
    subgoal
      apply (rule gwp_use_spec[OF probe_fits_correct[OF bounds(3) w]])
      apply (refine_vcg \<open>-\<close>)
      using j ends I bounds(1,2) valid update
      apply (simp_all add: probe_state_ok_def observed_def record_edge_def probe_relax_def probe_nth
        Let_def emb'_def probe_range[symmetric] probe_edge_charge_def lift_acost_propagate lift_acost_cost)
      apply (sc_solve; simp add: one_enat_def numeral_eq_enat)+
      done
    using j ends I bounds(1,2)
    apply (simp_all add: probe_state_ok_def observed_def record_edge_def probe_relax_def probe_nth
      emb'_def probe_edge_charge_def lift_acost_propagate lift_acost_cost)
    apply (sc_solve; simp add: one_enat_def numeral_eq_enat)+
    done
qed

definition follow_sweep where
  "follow_sweep xs r = (case r of None \<Rightarrow> None | Some (ds,ch) \<Rightarrow>
     map_option (\<lambda>(out,c). (out,ch \<or> c)) (probe_sweep xs ds))"

lemma follow_Nil [simp]: "follow_sweep [] r = r"
  by (cases r) (auto simp: follow_sweep_def split: prod.splits)
lemma follow_Cons: "follow_sweep (e#xs) (Some (ds,ch)) = follow_sweep xs (record_edge e ds ch)"
  by (auto simp: follow_sweep_def record_edge_def map_option_case split: option.splits prod.splits)

definition probe_index where
  "probe_index m backwards i = MIf backwards (doN {
      ASSERT (i \<le> m); r \<leftarrow> SPECc2 ''sub'' (-) m i;
      ASSERT (1 \<le> r); SPECc2 ''sub'' (-) r 1
    }) (RETURN i)"

abbreviation "probe_index_charge \<equiv> cost ''if'' (1::nat) + cost ''sub'' 2"
lemma probe_index_correct:
  fixes i m :: nat assumes "i<m"
  shows "probe_index m backwards i \<le> SPECT (emb (\<lambda>j. j=(if backwards then m-i-1 else i)) (lift_acost probe_index_charge))"
  unfolding probe_index_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms apply (simp_all add: emb'_def lift_acost_propagate lift_acost_cost)
  by (sc_solve; simp add: numeral_eq_enat one_enat_def)+

definition probe_body where
  "probe_body es m backwards = (\<lambda>(i,s). doN {
     j \<leftarrow> probe_index m backwards i;
     s \<leftarrow> probe_edge es j s;
     ASSERT (i+1 < max_snat 64);
     k \<leftarrow> SPECc2 ''add'' (+) i 1;
     RETURN (k,s)
   })"

definition probe_guard where
  "probe_guard m = (\<lambda>(i,lab,fin,ch,ok). doN {
     active \<leftarrow> SPECc2 ''icmp_slt'' (<) i m;
     SPECc2 ''and'' (\<and>) active ok
   })"
definition probe_sweep_prog where
  "probe_sweep_prog es m backwards lab fin = doN {
     (_,s) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (probe_guard m) (probe_body es m backwards)
       (0,lab,fin,False,True);
     RETURN s
   }"

abbreviation "probe_guard_charge \<equiv> cost ''icmp_slt'' (1::nat) + cost ''and'' 1"
definition probe_body_charge where
  "probe_body_charge = probe_index_charge + probe_edge_charge + cost ''add'' 1"
definition probe_iteration where
  "probe_iteration = probe_guard_charge + probe_body_charge + cost ''if'' 1 + cost ''call'' 1"
definition probe_sweep_cost where
  "probe_sweep_cost m = m *m probe_iteration + (probe_guard_charge + cost ''if'' 1 + cost ''call'' 1)"

locale probe_arrays =
  fixes n :: nat and es :: "arc list"
  assumes well_formed: "valid_input_graph n es" and size: "length es < max_snat 64"
begin

abbreviation "m \<equiv> length es"
definition invariant where
  "invariant xs initial = (\<lambda>(i,s). i \<le> m \<and> probe_state_ok n s \<and>
    follow_sweep (drop i xs) (observed s) = probe_sweep xs initial)"

lemma probe_step:
  assumes I: "invariant xs ds0 (i,lab,fin,ch,True)" and live: "i<m"
    and xs: "xs = (if backwards then rev es else es)"
  shows "probe_body es m backwards (i,lab,fin,ch,True) \<le> SPECT (emb (\<lambda>s'.
     invariant xs ds0 s' \<and> fst s' = Suc i) (lift_acost probe_body_charge))"
proof -
  let ?j = "if backwards then m-i-1 else i"
  have j: "?j<m" using live by auto
  have entry: "xs!i=es!?j" using live by (simp add: xs rev_nth split: if_splits)
  obtain u v w where arc: "es!?j=(u,v,w)" by (cases "es!?j")
  have bounds: "u<n" "v<n" "fits_signed_64_bits w" using well_formed nth_mem[OF j] by (auto simp: valid_input_graph_def arc)
  have valid: "probe_valid n lab fin" and old:
    "follow_sweep (drop i xs) (Some (probe_decode lab fin,ch)) = probe_sweep xs ds0"
    using I unfolding invariant_def by (simp_all add: probe_state_ok_def observed_def)
  have suf: "drop i xs = (u,v,w) # drop (Suc i) xs"
    using Cons_nth_drop_Suc[of i xs] live xs entry arc by (simp split: if_splits)
  have pos: "Suc i < max_snat 64" using live size by simp
  note step = probe_edge_correct[OF valid j arc bounds]
  show ?thesis unfolding probe_body_def prod.case
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF probe_index_correct[OF live]])
    subgoal premises eq for k
      unfolding eq
      apply (rule gwp_bindT_I, rule gwp_use_spec[OF step])
      subgoal premises R for s
        unfolding SPECc2_def
        apply (refine_vcg \<open>-\<close>)
        apply (rule emb_leI)
        subgoal using R old[unfolded suf follow_Cons] live by (auto simp: invariant_def)
        using pos by (simp_all add: probe_body_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      done
    done
qed

theorem sweep_correct:
  fixes backwards :: bool
  assumes init: "probe_valid n lab fin"
  defines "xs \<equiv> if backwards then rev es else es"
  shows "probe_sweep_prog es m backwards lab fin \<le> SPECT (emb (\<lambda>s.
      probe_state_ok n s \<and> observed s = probe_sweep xs (probe_decode lab fin))
      (lift_acost (probe_sweep_cost m)))"
proof -
  let ?I = "invariant xs (probe_decode lab fin)"
  let ?g = "\<lambda>(i,la,fi,ch,ok). i<m \<and> ok"
  let ?E = "\<lambda>s::nat \<times> probe_state. (m-fst s) *m probe_iteration"
  let ?start = "(0,lab,fin,False,True)"
  have W: "monadic_WHILEIT (\<lambda>_. True) (probe_guard m) (probe_body es m backwards) ?start
    \<le> SPECT (emb (\<lambda>s. ?I s \<and> \<not> ?g s) (lift_acost (?E ?start + (probe_guard_charge + cost ''if'' 1 + cost ''call'' 1))))"
  proof (rule NREST_Loops.while_rule[where B="\<lambda>_. probe_body_charge"])
    show "?I ?start" using init
      by (auto simp: invariant_def probe_state_ok_def observed_def follow_sweep_def map_option_case split: option.splits prod.splits)
    show "wfR2 (?E s)" for s by (simp add: wfR2_costmult probe_iteration_def probe_body_charge_def probe_edge_charge_def)
    show "probe_guard m s \<le> SPECT [?g s \<mapsto> lift_acost probe_guard_charge]" for s :: "nat \<times> probe_state"
      apply (cases s, simp only: probe_guard_def prod.case SPECc2_def)
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)
    fix s :: "nat \<times> probe_state" assume I: "?I s" and g: "?g s"
    obtain i la fi ch ok where s: "s=(i,la,fi,ch,ok)" by (cases s)
    have live: "i<m" "ok" using g by (simp_all add: s)
    have step: "probe_body es m backwards s \<le> SPECT (emb (\<lambda>z. ?I z \<and> fst z=Suc i) (lift_acost probe_body_charge))"
      using probe_step[OF _ live(1) xs_def[THEN meta_eq_to_obj_eq], of _ la fi ch] I by (simp add: s live(2))
    have credits: "(m-Suc i) *m probe_iteration + probe_iteration = (m-i) *m probe_iteration"
      using live by (simp add: costmult_Suc)
    show "probe_body es m backwards s \<le> SPECT (emb (\<lambda>z. ?I z \<and>
       ?E z + (probe_guard_charge + probe_body_charge + cost ''if'' 1 + cost ''call'' 1) \<le> ?E s)
       (lift_acost probe_body_charge))"
      apply (rule order.trans[OF step SPECT_emb_mono])
      unfolding probe_iteration_def[symmetric] by (auto simp only: s credits fst_conv acost_le_refl)
  qed
  show ?thesis unfolding probe_sweep_prog_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF W])
    subgoal for s
    proof -
      obtain i la fi ch ok where s: "s=(i,la,fi,ch,ok)" by (cases s)
      assume post: "?I s \<and> \<not> ?g s"
      have final: "probe_state_ok n (la,fi,ch,ok) \<and> observed (la,fi,ch,ok) = probe_sweep xs (probe_decode lab fin)"
        using post by (cases "i=m"; cases ok)
          (auto simp: s invariant_def observed_def follow_sweep_def xs_def split: if_splits)
      show ?thesis unfolding s prod.case
        apply (refine_vcg \<open>-\<close>)
        using final by (simp add: emb'_def probe_sweep_cost_def)
    qed
    done
qed

end

sepref_def probe_sweep_impl is "uncurry4 probe_sweep_prog"
  :: "(array_assn probe_arc_assn)\<^sup>k
   *\<^sub>a vid_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (array_assn probe_key_assn)\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>d
   \<rightarrow>\<^sub>a array_assn probe_key_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding probe_sweep_prog_def probe_guard_def probe_body_def probe_index_def probe_edge_def probe_fits_def
  apply (annot_snat_const "TYPE(64)")
  apply (annot_sint_const "TYPE(64)")
  by sepref

end
