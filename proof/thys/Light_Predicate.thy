section \<open>Computing the light-shell growth threshold\<close>
theory Light_Predicate imports Shell_Cursor Bit_Length begin

interpretation W64: size_t_context "TYPE(64)" by unfold_locales simp

lemma bits_is_bit_length: "bits x = bit_length x"
  by (induction x rule: bits.induct) (rename_tac x, case_tac "x=0", simp_all add: bits_pos bit_length_step)

lemma bits_predecessor_log: "bits x - 1 = Discrete.log x"
  by (simp add: bits_is_bit_length bit_length_def)

abbreviation "log_body \<equiv> Abstract_Cost.cost ''icmp_slt'' (1::nat) + Abstract_Cost.cost ''call'' 1 +
     Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''udiv'' 1 + Abstract_Cost.cost ''add'' 1"
lemma log_budget: "log2_iter x \<le> SPECT (emb (\<lambda>r. r=Discrete.log x)
    (lift_acost (Suc(Discrete.log x) *m log_body)))"
proof -
  have cost: "lift_acost (n *m log_body) = log2_iter_body_cost (enat n)" for n
    by (simp add: lift_acost_def costmult_def cost_def plus_acost_alt zero_acost_def zero_enat_def[symmetric] fun_eq_iff split: if_splits)
  show ?thesis unfolding cost using log2_iter_refine[of x, unfolded SPECT_single_emb' log2_iter_cost_def] by simp
qed

definition light_growth where
  "light_growth (old::nat) added T den = doN {
    empty \<leftarrow> SPECc2 ''icmp_eq'' (=) old 0;
    MIf empty (SPECc2 ''icmp_eq'' (=) added 0) (doN {
      ASSERT (old\<noteq>0);
      ratio \<leftarrow> SPECc2 ''udiv'' (div) T old;
      lg \<leftarrow> log2_iter ratio;
      allowed \<leftarrow> shell_fraction old lg den;
      SPECc2 ''icmp_sle'' (\<le>) added allowed
    })
  }"
sepref_register shell_fraction
sepref_def light_growth_impl is "uncurry3 light_growth"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding light_growth_def apply (annot_snat_const "TYPE(64)") by sepref


abbreviation "growth_fixed \<equiv> Abstract_Cost.cost ''icmp_eq'' (2::nat) + Abstract_Cost.cost ''if'' 1 +
  Abstract_Cost.cost ''udiv'' 1 + fraction_charge + Abstract_Cost.cost ''icmp_sle'' 1"
definition growth_budget where "growth_budget t = growth_fixed + Suc(Discrete.log t) *m log_body"

lemma light_growth_correct:
  assumes fit: "old<max_snat 64" "T\<le>2^L" "1\<le>L" "L\<le>64"
  shows "light_growth old added T (24*L) \<le> SPECT (emb
    (\<lambda>r. r = (added \<le> fraction old (bits (T div old)-1) (24*L))) (lift_acost (growth_budget T)))"
proof -
  let ?x="T div old"
  have log: "Discrete.log ?x \<le> Discrete.log T" by (rule Discrete.log_le_iff) simp
  have L: "Discrete.log ?x \<le> L" using log Discrete.log_le_iff[OF fit(2)] by simp
  have sq: "(24*L)*(24*L) \<le> (24*64::nat)*(24*64)" by (intro mult_mono fit order_refl) simp_all
  have fraction: "shell_fraction old (Discrete.log ?x) (24*L) \<le> SPECT
    (emb (\<lambda>s. s=fraction old (Discrete.log ?x) (24*L)) (lift_acost fraction_charge))"
    by (rule shell_fraction_correct) (use fit L sq in \<open>auto simp: max_snat_def\<close>)
  have budget: "log2_iter ?x \<le> SPECT (emb (\<lambda>r. r=Discrete.log ?x) (lift_acost (Suc(Discrete.log T) *m log_body)))"
    apply (rule order.trans[OF log_budget])
    using costmult_mono_nat[where c=log_body, OF Suc_le_mono[THEN iffD2, OF log]] by (auto simp: le_fun_def emb'_def intro: lift_acost_mono)
  show ?thesis unfolding light_growth_def SPECc2_def growth_budget_def bits_predecessor_log
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close> rules: gwp_use_spec[OF budget] gwp_use_spec[OF fraction])
    apply (simp_all add: fraction_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
    apply (rule gwp_use_spec[OF fraction]; refine_vcg \<open>-\<close>; simp add: fraction_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)?
    apply ((sc_solve; simp add: sym_cost_simps)+)?
    apply (rule gwp_use_spec[OF fraction]; refine_vcg \<open>-\<close>)
    by (auto simp: fraction_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps; sc_solve; simp add: sym_cost_simps; (intro acost_le_refl acost_add_le_add; simp add: less_eq_acost_def cost_def zero_acost_def))
qed

end
