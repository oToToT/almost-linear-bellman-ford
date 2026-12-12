section \<open>Bit length of an unsigned 64-bit word\<close>
theory Bit_Length
  imports Isabelle_LLVM_Time.Sorting_Log2
begin

text \<open>
  The solver's \<open>bits\<close> helper (\<open>src/almost_linear.cpp\<close>) returns the number of
  significant bits of a 64-bit word:

  \<^verbatim>\<open>unsigned bits(std::uint64_t x) {
    unsigned n = 0;
    while (x) { ++n; x >>= 1; }
    return n;
  }\<close>

  It sizes \<open>log_mass\<close> and \<open>shell_count\<close>, so the ball-growing bounds depend on it.
  This theory is the first end-to-end check of the toolchain: an abstract loop with
  explicit costs, refined to LLVM by Sepref, exported, and linked into the C++ build.
\<close>

subsection \<open>Specification\<close>

definition bit_length :: "nat \<Rightarrow> nat" where
  "bit_length x = (if x = 0 then 0 else Suc (Discrete.log x))"

lemma bit_length_0 [simp]: "bit_length 0 = 0"
  by (simp add: bit_length_def)

lemma bit_length_step:
  assumes "0 < x"
  shows "bit_length x = Suc (bit_length (x div 2))"
proof (cases "x = 1")
  case True
  then show ?thesis by (simp add: bit_length_def)
next
  case False
  with assms have two: "2 \<le> x" by simp
  \<comment> \<open>\<open>log_rec\<close> and the simp rule \<open>log_half\<close> undo each other, so keep them apart.\<close>
  from log_rec[OF two] have pos: "0 < Discrete.log x" by (simp del: log_half)
  from assms two pos show ?thesis by (simp add: bit_length_def)
qed

lemma bit_length_bound:
  assumes "x < 2 ^ k"
  shows "bit_length x \<le> k"
proof (cases "x = 0")
  case False
  have "Discrete.log x < k"
  proof (rule ccontr)
    assume "\<not> Discrete.log x < k"
    then have "(2::nat) ^ k \<le> 2 ^ Discrete.log x"
      by (simp add: power_increasing)
    also have "\<dots> \<le> x"
      using False log_exp2_le by blast
    finally show False
      using assms by simp
  qed
  with False show ?thesis
    by (simp add: bit_length_def)
qed simp

subsection \<open>Abstract algorithm with costs\<close>

text \<open>
  Each primitive names the LLVM instruction that implements it, and its currency is
  what the instruction costs. \<open>udiv\<close> by 2 stands in for the shift; LLVM's optimizer
  turns it into one.
\<close>

definition bits_loop :: "nat \<Rightarrow> (nat, _) nrest" where
  "bits_loop x\<^sub>0 \<equiv> doN {
     (n, _) \<leftarrow> monadic_WHILEIT (\<lambda>(n, x). bit_length x\<^sub>0 = n + bit_length x)
       (\<lambda>(n, x). SPECc2 ''icmp_ult'' (<) 0 x)
       (\<lambda>(n, x). doN {
          ASSERT (n + 1 < max_unat 64);
          n' \<leftarrow> SPECc2 ''add'' (+) n 1;
          x' \<leftarrow> SPECc2 ''udiv'' (div) x 2;
          RETURN (n', x')
       }) (0, x\<^sub>0);
     RETURN n
   }"

abbreviation "bits_body_cost \<equiv>
  cost ''icmp_ult'' 1 + cost ''add'' 1 + cost ''udiv'' 1 + cost ''call'' 1 + cost ''if'' 1"

text \<open>One body per significant bit, plus the final failed test.\<close>

abbreviation "bits_cost k \<equiv> enat (1 + k) *m bits_body_cost"

lemma bits_loop_exact:
  assumes "x\<^sub>0 < max_unat 64"
  shows "bits_loop x\<^sub>0 \<le> SPECT [bit_length x\<^sub>0 \<mapsto> bits_cost (bit_length x\<^sub>0)]"
proof -
  have len: "bit_length x\<^sub>0 \<le> 64"
    using assms bit_length_bound by (simp add: max_unat_def)
  show ?thesis
    unfolding bits_loop_def
    apply (subst monadic_WHILEIET_def[symmetric,
                 where E = "\<lambda>(n, x). bit_length x *m bits_body_cost"])
    apply (rule gwp_specifies_I)
    unfolding SPECc2_def
    apply (refine_vcg \<open>-\<close> rules: gwp_monadic_WHILEIET)
    apply (rule gwp_monadic_WHILEIET)
    subgoal
      by (auto simp: wfR2_def the_acost_zero_app norm_cost intro!: finite_sum_gtzero_nat_cost)
    subgoal for s
      apply clarsimp
      apply (refine_vcg \<open>-\<close> rules: if_rule)
      subgoal
        apply (rule loop_body_conditionI)
        subgoal
          apply (auto simp: norm_cost)
          apply sc_solve
          by (auto simp: bit_length_step)
        subgoal
          apply (auto simp: norm_cost)
          apply sc_solve
          by (auto simp: one_enat_def bit_length_step)
        subgoal
          by (simp add: bit_length_step)
        done
      subgoal
        using len by (auto simp: bit_length_step max_unat_def)
      subgoal
        apply (rule loop_exit_conditionI)
        apply (refine_vcg \<open>-\<close>)
        apply auto
        apply (simp add: costmult_0_nat)
        apply (auto simp: norm_cost)
        apply sc_solve
        by (auto simp: one_enat_def)
      done
    subgoal
      by simp
    done
qed

text \<open>A 64-bit input has at most 64 significant bits, so the cost is a constant.\<close>

lemma bits_loop_correct:
  assumes "x < max_unat 64"
  shows "bits_loop x \<le> SPECT [bit_length x \<mapsto> bits_cost 64]"
proof -
  have "bit_length x \<le> 64"
    using assms bit_length_bound by (simp add: max_unat_def)
  then have "bits_cost (bit_length x) \<le> bits_cost 64"
    by (intro costmult_right_mono) simp
  then have "SPECT [bit_length x \<mapsto> bits_cost (bit_length x)]
               \<le> SPECT [bit_length x \<mapsto> bits_cost 64]"
    by (simp add: le_fun_def)
  with bits_loop_exact[OF assms] show ?thesis
    by (rule order_trans)
qed

subsection \<open>Refinement to LLVM\<close>

sepref_def bits_impl is bits_loop
  :: "(unat_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a unat_assn' TYPE(64)"
  unfolding bits_loop_def
  apply (annot_unat_const "TYPE(64)")
  by sepref

export_llvm bits_impl is \<open>uint64_t mikan_bits(uint64_t)\<close>
  file "../generated/mikan_bits.ll"

subsection \<open>Correctness and cost of the generated LLVM\<close>

lemma SPECT_single_emb: "SPECT [v \<mapsto> t] = SPECT (emb (\<lambda>n. n = v) t)"
  by (auto simp: emb'_def fun_eq_iff)

lemma bits_impl_hnr:
  "hn_refine (hn_ctxt (unat_assn' TYPE(64)) x xi) (bits_impl xi)
     (hn_ctxt (unat_assn' TYPE(64)) x xi) (hr_comp (unat_assn' TYPE(64)) Id)
     (timerefine TId (do {
        _ \<leftarrow> ASSERT (x < max_unat 64);
        SPECT (emb (\<lambda>n. n = bit_length x) (bits_cost 64)) }))"
  apply (rule hn_refine_result[OF bits_impl.refine[to_hnr], unfolded APP_def])
  subgoal
    unfolding timerefine_id conc_Id id_def
    apply (cases "x < max_unat 64")
    subgoal premises p
      using bits_loop_correct[OF p] p
      by (simp add: SPECT_single_emb)
    subgoal by simp
    done
  subgoal
    by (rule attains_sup_sv) simp
  done

text \<open>
  The headline result: on the LLVM semantics, given 65 iterations' worth of time
  credits, \<open>bits_impl\<close> returns \<open>bit_length x\<close> and leaves its argument unchanged.
\<close>

theorem bits_impl_correct:
  assumes "x < max_unat 64"
  shows "llvm_htriple ($bits_cost 64 ** unat_assn' TYPE(64) x xi)
           (bits_impl xi)
           (\<lambda>r. (EXS n. \<up>(n = bit_length x) ** unat_assn' TYPE(64) n r)
                ** unat_assn' TYPE(64) x xi)"
  using ht_from_hnr[OF bits_impl_hnr[unfolded hr_comp_Id2] assms]
  by (simp add: hn_ctxt_def)

text \<open>Spelled out: 65 of each of five instructions, 325 in total.\<close>

lemma bits_cost_64:
  "the_acost (bits_cost 64) c =
     (if c \<in> {''icmp_ult'', ''add'', ''udiv'', ''call'', ''if''} then 65 else 0)"
  by (auto simp: costmult_def cost_def the_acost_propagate zero_acost_def numeral_eq_enat)

end
