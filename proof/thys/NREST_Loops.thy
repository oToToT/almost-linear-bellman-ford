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

lemma ecost_le_replace_last: "L \<le> Y + P \<Longrightarrow> P \<le> Q \<Longrightarrow> (L :: ecost) \<le> Y + Q"
  by (cases L; cases Y; cases P; cases Q) (auto simp: less_eq_acost_def plus_acost_alt intro: order_trans add_left_mono)

lemma acost_le_refl: "(a :: ('c, 'd :: order) acost) \<le> a"
  by (cases a) (simp add: less_eq_acost_def)

text \<open>\<open>sc_solve\<close> only matches \<open>cost n x\<close> atoms. When both sides also carry the same
  symbolic summand, finish by AC-normalising and merging atoms of one currency.\<close>
lemma enat_Suc0: "enat (Suc 0) = 1" by (simp add: one_enat_def)

lemma enat_Suc_plus: "enat (Suc n) = enat n + 1" by (simp add: one_enat_def)

lemmas sym_cost_simps = leq_sidecon_def add_ac cost_same_curr_add cost_same_curr_left_add
  enat_Suc0 enat_Suc_plus enat_0 enat_numeral acost_le_refl

lemma emb_leI: "P x \<Longrightarrow> t \<le> T \<Longrightarrow> Some t \<le> emb P T x"
  by (simp add: emb'_def)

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

text \<open>
  A general loop: each iteration pays for its condition, its body and the loop overhead out
  of a potential \<open>E\<close> that the body decreases accordingly.
\<close>

lemma SPECT_single_emb': "SPECT [x \<mapsto> t] = SPECT (emb' (\<lambda>y. y = x) (\<lambda>_. t))"
  by (auto simp: emb'_def fun_eq_iff)

lemma acost_minus_le: "(a :: ('c, nat) acost) - b \<le> a"
  by (cases a; cases b) (auto simp: less_eq_acost_def minus_acost_alt)

lemma acost_le_add_nat: "(x :: ('c, nat) acost) \<le> x + y"
  by (cases x; cases y) (auto simp: less_eq_acost_def plus_acost_alt)

lemma acost_le_trans: "(a :: ('c, nat) acost) \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> a \<le> c"
  by (cases a; cases b; cases c) (auto simp: less_eq_acost_def intro: order_trans)

lemma while_rule:
  fixes E B :: "'s \<Rightarrow> (char list, nat) acost" and Cc :: "(char list, nat) acost"
  assumes I0: "I s\<^sub>0" and wfE: "\<And>s. wfR2 (E s)"
    and cond: "\<And>s. I s \<Longrightarrow> c s \<le> SPECT [g s \<mapsto> lift_acost Cc]"
    and body: "\<And>s. I s \<Longrightarrow> g s \<Longrightarrow> f s \<le> SPECT (emb (\<lambda>s'. I s'
                 \<and> E s' + (Cc + B s + cost ''if'' 1 + cost ''call'' 1) \<le> E s) (lift_acost (B s)))"
  shows "monadic_WHILEIT (\<lambda>_. True) c f s\<^sub>0
           \<le> SPECT (emb (\<lambda>s. I s \<and> \<not> g s) (lift_acost (E s\<^sub>0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
proof -
  have W: "monadic_WHILEIT (\<lambda>_. True) c f s\<^sub>0 \<le> monadic_WHILEIET I E c f s\<^sub>0"
    unfolding monadic_WHILEIET_def by (rule WHILEIT_weaken) simp
  have L: "monadic_WHILEIET I E c f s\<^sub>0
      \<le> SPECT (emb (\<lambda>s. I s \<and> \<not> g s) (lift_acost (E s\<^sub>0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_monadic_WHILEIET)
    subgoal for s by (rule wfR2_If_if_wfR2) (rule wfE)
    subgoal for s
      apply (rule gwp_use_spec[OF cond[of s, unfolded SPECT_single_emb']], assumption)
      subgoal premises p for x
        apply (rule gwp_SPECT_I)
        apply (cases "g s")
        subgoal
          apply (simp only: p(2) if_True)
          apply (rule gwp_consume)
          apply (rule gwp_use_spec[OF body[OF p(1)]], assumption)
          subgoal premises q for s'
          proof (rule loop_body_conditionI)
            have h: "E s' + (Cc + B s + cost ''if'' 1 + cost ''call'' 1) \<le> E s"
              using q(2) by blast
            show "lift_acost (E s') \<le> lift_acost (E s)"
              using acost_le_trans[OF acost_le_add_nat h] by (rule lift_acost_mono)
            have "lift_acost (E s' + (Cc + B s + cost ''if'' 1 + cost ''call'' 1)) \<le> lift_acost (E s)"
              by (rule lift_acost_mono[OF h])
            then show "cost ''call'' 1 + (0 + lift_acost Cc + cost ''if'' 1) + lift_acost (B s)
                + lift_acost (E s') \<le> lift_acost (E s)"
              by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)
            show "I s'" using q(2) by blast
          qed
          done
        subgoal
          apply (simp only: p(2) if_False)
          apply (rule loop_exit_conditionI)
        proof -
          assume ng: "\<not> g s"
          have m: "lift_acost (E s\<^sub>0 - E s) \<le> lift_acost (E s\<^sub>0)"
            by (rule lift_acost_mono[OF acost_minus_le])
          have eq: "0 + lift_acost Cc + cost ''if'' 1 + (0 + cost ''call'' 1)
                      = lift_acost (Cc + cost ''if'' 1 + cost ''call'' 1)"
            by (simp add: lift_acost_propagate lift_acost_cost one_enat_def)
          have "lift_acost (E s\<^sub>0 - E s) + (0 + lift_acost Cc + cost ''if'' 1 + (0 + cost ''call'' 1))
              \<le> lift_acost (E s\<^sub>0) + lift_acost (Cc + cost ''if'' 1 + cost ''call'' 1)"
            unfolding eq by (rule acost_add_le_add[OF m]) (simp add: less_eq_acost_def)
          then show "Some (lift_acost (E s\<^sub>0 - E s) + (0 + lift_acost Cc + cost ''if'' 1 + (0 + cost ''call'' 1)))
              \<le> emb (\<lambda>s. I s \<and> \<not> g s) (lift_acost (E s\<^sub>0 + (Cc + cost ''if'' 1 + cost ''call'' 1))) s"
            using p(1) ng by (simp add: emb'_def lift_acost_propagate)
        qed
        done
      done
    subgoal by (rule I0)
    done
  show ?thesis
    by (rule order_trans[OF W L])
qed

lemma sum_credits_add:
  fixes x y :: "(string,nat) acost"
  assumes "wfR2 x" "wfR2 y"
  shows "Sum_any (the_acost (x + y)) = Sum_any (the_acost x) + Sum_any (the_acost y)"
  using assms unfolding the_acost_propagate wfR2_def by (rule Sum_any.distrib)

lemma sum_credits_single: "Sum_any (the_acost (cost op (n::nat))) = n"
  by (simp add: cost_def zero_acost_def)

lemma sum_credits_mult:
  fixes c :: "(string,nat) acost"
  shows "Sum_any (the_acost (n *m c)) = n * Sum_any (the_acost c)"
  unfolding costmult_def by (cases "finite {x. the_acost c x \<noteq> 0}"; cases "n=0")
    (simp_all add: Sum_any_right_distrib)

lemma llvm_costed_refinement:
  assumes impl: "hn_refine A f B R m"
    and spec: "m \<le> SPECT (emb P (lift_acost T))"
  shows "llvm_htriple ($lift_acost T ** A) f (\<lambda>r. (EXS x. \<up>(P x) ** R x r) ** B)"
proof -
  have H: "hn_refine A f B (hr_comp R Id) (SPECT (emb P (lift_acost T)))"
    apply (rule hn_refine_result[OF impl])
    subgoal using spec by simp
    subgoal by (rule attains_sup_sv) simp
    done
  show ?thesis
    apply (rule ht_from_hnr[where \<Phi>=True and E=TId, simplified timerefineA_TId_eq])
    using H by (simp_all add: timerefine_id)
qed

lemma store_refined_result:
  assumes run: "llvm_htriple P f Q"
  shows "llvm_htriple (P ** ($$ ''store'' 1 ** \<upharpoonleft>ll_pto old out))
    (doM { r \<leftarrow> f; ll_store r out })
    (\<lambda>_. EXS r. Q r ** \<upharpoonleft>ll_pto r out)"
proof -
  have store: "llvm_htriple (($$ ''store'' 1 ** \<upharpoonleft>ll_pto old out) ** Q r)
    (ll_store r out) (\<lambda>_. EXS x. Q x ** \<upharpoonleft>ll_pto x out)" for r
    apply (rule cons_post_rule[OF frame_rule[OF llvm_prim_mem_setup.ll_store_rule]])
    by (auto simp: sep_conj_exists sep_conj_ac)
  show ?thesis
    supply [vcg_rules] = run store
    by vcg
qed

end
