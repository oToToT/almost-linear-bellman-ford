section \<open>Counted loops with costs\<close>
theory NREST_Loops
  imports Isabelle_LLVM_Time.Sorting_Setup
begin

text \<open>
  \<open>for_loop a b body s\<close> runs \<open>body i\<close> for \<open>i = a, \<dots>, b - 1\<close>. Its rule turns a per-index
  specification of the body into one for the loop: the invariant moves from \<open>I a\<close> to
  \<open>I b\<close>, and the cost is the sum of the body costs plus a fixed overhead per index.
\<close>

definition for_loop :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 's \<Rightarrow> ('s, ecost) nrest) \<Rightarrow> 's \<Rightarrow> ('s, ecost) nrest" where
  "for_loop a b body s\<^sub>0 \<equiv> doN {
     (_, s) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN {
         s \<leftarrow> body i s;
         ASSERT (i + 1 < max_snat 64);
         i \<leftarrow> SPECc2 ''add'' (+) i 1;
         RETURN (i, s)
       }) (a, s\<^sub>0);
     RETURN s
   }"

definition for_it_cost :: "(char list, nat) acost" where
  "for_it_cost = cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''add'' 1 + cost ''call'' 1"

definition for_exit_cost :: "(char list, nat) acost" where
  "for_exit_cost = cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1"

lemma acost_le_add_left: "(x :: ('c, nat) acost) \<le> y + x"
  by (cases x; cases y) (auto simp: less_eq_acost_def plus_acost_alt)

lemma wfR2_add [simp]: "wfR2 (x :: ('c, nat) acost) \<Longrightarrow> wfR2 y \<Longrightarrow> wfR2 (x + y)"
  unfolding wfR2_def
  by (cases x; cases y) (auto simp: plus_acost_alt elim!: finite_subset[rotated] intro: finite_UnI)

lemma wfR2_zero [simp]: "wfR2 (0 :: ('c, nat) acost)"
  by (simp add: wfR2_def zero_acost_def)

lemma wfR2_cost [simp]: "wfR2 (cost n (k :: nat))"
  by (simp add: wfR2_def cost_def zero_acost_def)

lemma wfR2_sum_list: "(\<And>x. x \<in> set xs \<Longrightarrow> wfR2 (x :: ('c, nat) acost)) \<Longrightarrow> wfR2 (sum_list xs)"
  by (induction xs) auto

text \<open>Compare a fixed part with \<open>sc_solve\<close> and keep symbolic summands such as \<open>k *m c\<close> intact.\<close>

lemma acost_add_le_add: "(A :: ecost) \<le> B \<Longrightarrow> C \<le> D \<Longrightarrow> A + C \<le> B + D"
  by (cases A; cases B; cases C; cases D) (auto simp: less_eq_acost_def plus_acost_alt intro: add_mono)

lemma acost_le_add_right: "(A :: ecost) \<le> B \<Longrightarrow> A \<le> B + C"
  by (cases A; cases B; cases C) (auto simp: less_eq_acost_def plus_acost_alt intro: add_increasing2)

lemma gwp_use_spec:
  fixes m :: "('x, ecost) nrest" and t :: ecost
  assumes "m \<le> SPECT (emb' X T)" "\<And>x. X x \<Longrightarrow> Some (t + T x) \<le> Q x"
  shows "Some t \<le> gwp m Q"
  using gwp_SPECT_emb_I[of X t T Q, OF assms(2)] gwp_antimono[OF assms(1), of Q]
  by (rule order_trans)

lemma for_loop_rule:
  fixes C :: "nat \<Rightarrow> (char list, nat) acost"
  assumes ab: "a \<le> b" "b < max_snat 64" and I0: "I a s\<^sub>0" and wfC: "\<And>i. wfR2 (C i)"
    and step: "\<And>i s. a \<le> i \<Longrightarrow> i < b \<Longrightarrow> I i s
                 \<Longrightarrow> body i s \<le> SPECT (emb (I (Suc i)) (lift_acost (C i)))"
  shows "for_loop a b body s\<^sub>0
           \<le> SPECT (emb (I b) (lift_acost (sum_list (map (\<lambda>i. C i + for_it_cost) [a..<b]) + for_exit_cost)))"
proof -
  define I' where "I' = (\<lambda>(i, s). a \<le> i \<and> i \<le> b \<and> I i s)"
  define E where "E = (\<lambda>(i::nat, s::'a). sum_list (map (\<lambda>j. C j + for_it_cost) [i..<b]))"
  have W: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN { s \<leftarrow> body i s; ASSERT (i + 1 < max_snat 64); i \<leftarrow> SPECc2 ''add'' (+) i 1; RETURN (i, s) })
       (a, s\<^sub>0)
    \<le> monadic_WHILEIET I' E (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN { s \<leftarrow> body i s; ASSERT (i + 1 < max_snat 64); i \<leftarrow> SPECc2 ''add'' (+) i 1; RETURN (i, s) })
       (a, s\<^sub>0)"
    unfolding monadic_WHILEIET_def by (rule WHILEIT_weaken) simp
  have L: "monadic_WHILEIET I' E (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN { s \<leftarrow> body i s; ASSERT (i + 1 < max_snat 64); i \<leftarrow> SPECc2 ''add'' (+) i 1; RETURN (i, s) })
       (a, s\<^sub>0)
    \<le> SPECT (emb (\<lambda>(i, s). I b s) (lift_acost (E (a, s\<^sub>0) + for_exit_cost)))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_monadic_WHILEIET)
    subgoal for s
      apply (rule wfR2_If_if_wfR2)
      apply (cases s)
      by (auto simp: E_def for_it_cost_def wfC intro!: wfR2_sum_list)
    subgoal for s
      apply (cases s)
      apply (simp only: I'_def E_def case_prod_beta)
      unfolding SPECc2_def
      apply (refine_vcg \<open>-\<close>)
      apply (simp only: fst_conv snd_conv)
      subgoal for i t
        apply (cases "i < b")
        subgoal
          apply (simp only: if_True)
          apply (rule gwp_consume)
          apply (rule gwp_bindT_I)
          apply (rule gwp_use_spec[where X = "I (Suc i)" and T = "\<lambda>_. lift_acost (C i)"])
          subgoal using step[of i t] by (simp add: emb'_def)
          subgoal for x
            apply (refine_vcg \<open>-\<close>)
            subgoal
              apply (simp only: fst_conv snd_conv)
              apply (rule loop_body_conditionI)
              subgoal
                apply (rule lift_acost_mono)
                by (simp add: upt_conv_Cons acost_le_add_left)
              subgoal
                by (simp add: upt_conv_Cons lift_acost_propagate for_it_cost_def lift_acost_cost
                    one_enat_def add_ac)
              subgoal by simp
              done
            subgoal using ab by simp
            done
          done
        subgoal
          apply (simp only: if_False)
          apply (rule loop_exit_conditionI)
          apply (subgoal_tac "i = b")
           prefer 2 apply simp
          by (simp add: lift_acost_propagate for_exit_cost_def lift_acost_cost one_enat_def add_ac emb'_def)
        done
      done
    subgoal using ab I0 by (simp add: I'_def)
    done
  show ?thesis
    unfolding for_loop_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF order_trans[OF W L]])
    by (auto simp: emb'_def E_def intro!: gwp_RETURNT_I)
qed

end
