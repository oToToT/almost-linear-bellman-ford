section \<open>Loops of counted programs in NREST\<close>
theory Sim_Loops
  imports Sim
begin

lemma sum_list_const_acost: "sum_list (map (\<lambda>_. c) xs) = length xs *m (c :: ('x, nat) acost)"
  by (induction xs) (simp_all add: costmult_add_left[of 1, simplified] add.commute)

lemma costmult_assoc: "(a::nat) *m (b *m (c :: ('x, nat) acost)) = (a * b) *m c"
  by (cases c) (simp add: costmult_def mult.assoc)

lemma linear_cost:
  assumes "(X :: ('x, nat) acost) \<le> a *m K" "E \<le> b *m K"
  shows "n *m X + E \<le> (a * n + b) *m K"
proof -
  have "n *m X \<le> (a * n) *m K" using costmult_mono_right[OF assms(1), of n] by (simp add: costmult_assoc mult.commute)
  then show ?thesis using assms(2) unfolding costmult_add_left
    by (cases X; cases E; cases K) (auto simp: less_eq_acost_def plus_acost_alt costmult_def intro: add_mono)
qed

lemma acost_add_mono_nat: "(A :: ('x, nat) acost) \<le> B \<Longrightarrow> C \<le> D \<Longrightarrow> A + C \<le> B + D"
  by (cases A; cases B; cases C; cases D) (auto simp: less_eq_acost_def plus_acost_alt intro: add_mono)

text \<open>\<open>for_loop\<close> with indices of any width \<open>'l\<close>, so that a program can be refined for every
  word size.\<close>

definition wfor :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 's \<Rightarrow> ('s, ecost) nrest) \<Rightarrow> 's \<Rightarrow> ('s, ecost) nrest" where
  "wfor T a b body s\<^sub>0 \<equiv> doN {
     (_, s) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN {
         s \<leftarrow> body i s;
         ASSERT (i + 1 < max_snat LENGTH('l));
         i \<leftarrow> SPECc2 ''add'' (+) i 1;
         RETURN (i, s)
       }) (a, s\<^sub>0);
     RETURN s
   }"

lemma wfor_rule:
  fixes C :: "nat \<Rightarrow> (char list, nat) acost"
  assumes ab: "a \<le> b" "b < max_snat LENGTH('l::len2)" and I0: "I a s\<^sub>0" and wfC: "\<And>i. wfR2 (C i)"
    and step: "\<And>i s. a \<le> i \<Longrightarrow> i < b \<Longrightarrow> I i s
                 \<Longrightarrow> body i s \<le> SPECT (emb (I (Suc i)) (lift_acost (C i)))"
  shows "wfor TYPE('l::len2) a b body s\<^sub>0
           \<le> SPECT (emb (I b) (lift_acost (sum_list (map (\<lambda>i. C i + for_it_cost) [a..<b]) + for_exit_cost)))"
proof -
  define I' where "I' = (\<lambda>(i, s). a \<le> i \<and> i \<le> b \<and> I i s)"
  define E where "E = (\<lambda>(i::nat, s::'a). sum_list (map (\<lambda>j. C j + for_it_cost) [i..<b]))"
  have W: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN { s \<leftarrow> body i s; ASSERT (i + 1 < max_snat LENGTH('l::len2)); i \<leftarrow> SPECc2 ''add'' (+) i 1; RETURN (i, s) })
       (a, s\<^sub>0)
    \<le> monadic_WHILEIET I' E (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN { s \<leftarrow> body i s; ASSERT (i + 1 < max_snat LENGTH('l::len2)); i \<leftarrow> SPECc2 ''add'' (+) i 1; RETURN (i, s) })
       (a, s\<^sub>0)"
    unfolding monadic_WHILEIET_def by (rule WHILEIT_weaken) simp
  have L: "monadic_WHILEIET I' E (\<lambda>(i, s). SPECc2 ''icmp_slt'' (<) i b)
       (\<lambda>(i, s). doN { s \<leftarrow> body i s; ASSERT (i + 1 < max_snat LENGTH('l::len2)); i \<leftarrow> SPECc2 ''add'' (+) i 1; RETURN (i, s) })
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
    unfolding wfor_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF order_trans[OF W L]])
    by (auto simp: emb'_def E_def intro!: gwp_RETURNT_I)
qed


lemma acost_le_trans_nat [trans]: "(A :: ('x, nat) acost) \<le> B \<Longrightarrow> B \<le> C \<Longrightarrow> A \<le> C"
  by (cases A; cases B; cases C) (auto simp: less_eq_acost_def intro: order_trans)

lemma acost_eq_le_trans [trans]: "(A :: ('x, nat) acost) = B \<Longrightarrow> B \<le> C \<Longrightarrow> A \<le> C"
  and acost_le_eq_trans [trans]: "(A :: ('x, nat) acost) \<le> B \<Longrightarrow> B = C \<Longrightarrow> A \<le> C"
  by simp_all

subsection \<open>Folds\<close>

text \<open>A fold over a list that the body reads by index: \<open>g i\<close> computes \<open>f (xs ! i)\<close> on a state
  related by \<open>R\<close>; \<open>P\<close> is an invariant of the machine state.\<close>

lemma tfoldl_simr:
  assumes len: "length xs < max_snat LENGTH('l::len2)"
    and init: "R t0 s0" "P 0 t0" and wf: "wfR2 B"
    and body: "\<And>i t. i < length xs \<Longrightarrow> R t (fold f (take i xs) s0) \<Longrightarrow> P i t \<Longrightarrow>
       g i t \<le> SPECT (emb (\<lambda>t'. R t' (f (xs ! i) (fold f (take i xs) s0)) \<and> P (Suc i) t') (lift_acost B))"
    and cost: "B + for_it_cost \<le> c *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (\<lambda>t s. R t s \<and> P (length xs) t) K (tfoldl c f xs s0) (wfor TYPE('l) 0 (length xs) g t0)"
proof (rule simrI)
  define I where "I = (\<lambda>i t. R t (fold f (take i xs) s0) \<and> P i t)"
  have L: "wfor TYPE('l) 0 (length xs) g t0
      \<le> SPECT (emb (I (length xs)) (lift_acost (sum_list (map (\<lambda>i. B + for_it_cost) [0..<length xs]) + for_exit_cost)))"
  proof (rule wfor_rule)
    show "0 \<le> length xs" "length xs < max_snat LENGTH('l)" using len by simp_all
    show "I 0 t0" using init by (simp add: I_def)
    show "wfR2 B" by (rule wf)
  next
    fix i t assume i: "0 \<le> i" "i < length xs" and inv: "I i t"
    show "g i t \<le> SPECT (emb (I (Suc i)) (lift_acost B))"
      using body[OF i(2)] inv i(2) by (simp add: I_def take_Suc_conv_app_nth)
  qed
  show "wfor TYPE('l) 0 (length xs) g t0 \<le> SPECT (emb (\<lambda>t. R t (tval (tfoldl c f xs s0)) \<and> P (length xs) t)
      (lift_acost (sum_list (map (\<lambda>i. B + for_it_cost) [0..<length xs]) + for_exit_cost)))"
    using L by (rule order_trans) (auto simp: I_def le_fun_def emb'_def tfoldl_parts)
  show "sum_list (map (\<lambda>i. B + for_it_cost) [0..<length xs]) + for_exit_cost \<le> ttime (tfoldl c f xs s0) *m K"
    using linear_cost[OF cost, of "length xs"] unfolding sum_list_const_acost tfoldl_parts by (simp add: mult.commute)
qed

subsection \<open>While loops\<close>

context
  fixes c :: nat and b :: "'a \<Rightarrow> bool" and f :: "'a \<Rightarrow> 'a tick"
begin

private definition "gw = (\<lambda>p. (tval (f (fst p)), fst (snd p) + c + ttime (f (fst p)), max (snd (snd p)) (tmag (f (fst p)))))"
private definition "shift t m = (\<lambda>(s', t', m'). (s', t + t', max m m'))"

private lemma run_shift:
  "map_option (shift t m) (while_option (\<lambda>p. b (fst p)) gw (s, 0, 0)) = while_option (\<lambda>p. b (fst p)) gw (s, t, m)"
proof -
  have "map_option (shift t m) (while_option (\<lambda>p. b (fst p)) gw (s, 0, 0))
      = while_option (\<lambda>p. b (fst p)) gw (shift t m (s, 0, 0))"
    by (rule while_option_commute_invariant[where P = "\<lambda>_. True"])
       (auto simp: gw_def shift_def split: prod.splits)
  then show ?thesis by (simp add: shift_def)
qed

lemma twhile_unfold:
  assumes run: "while_option b (\<lambda>s. tval (f s)) s \<noteq> None"
  shows "b s \<Longrightarrow> tval (twhile c b f s) = tval (twhile c b f (tval (f s)))"
    "b s \<Longrightarrow> ttime (twhile c b f s) = c + ttime (f s) + ttime (twhile c b f (tval (f s)))"
    "\<not> b s \<Longrightarrow> tval (twhile c b f s) = s" "\<not> b s \<Longrightarrow> ttime (twhile c b f s) = c"
proof -
  have proj: "map_option fst (while_option (\<lambda>p. b (fst p)) gw (s0, 0, 0)) = while_option b (\<lambda>s. tval (f s)) s0" for s0
  proof -
    have "map_option fst (while_option (\<lambda>p. b (fst p)) gw (s0, 0::nat, 0::nat))
        = while_option b (\<lambda>s. tval (f s)) (fst (s0, 0::nat, 0::nat))"
      by (rule while_option_commute_invariant[where P = "\<lambda>_. True"]) (simp_all add: gw_def)
    then show ?thesis by simp
  qed
  obtain p where p: "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0) = Some p"
    using run proj[of s] by (cases "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0)") auto
  have tw: "twhile c b f s0 = (case while_option (\<lambda>p. b (fst p)) gw (s0, 0, 0) of
      Some p \<Rightarrow> Tick (fst p) (fst (snd p) + c) (snd (snd p)) | None \<Rightarrow> Tick s0 0 0)" for s0
    by (simp add: twhile_def gw_def)
  {
    assume bs: "b s"
    have "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0) = while_option (\<lambda>p. b (fst p)) gw (gw (s, 0, 0))"
      using bs by (subst while_option_unfold) simp
    also have "gw (s, 0, 0) = (tval (f s), c + ttime (f s), tmag (f s))" by (simp add: gw_def)
    also have "while_option (\<lambda>p. b (fst p)) gw (tval (f s), c + ttime (f s), tmag (f s))
        = map_option (shift (c + ttime (f s)) (tmag (f s))) (while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0))"
      by (rule run_shift[symmetric])
    finally have u: "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0)
        = map_option (shift (c + ttime (f s)) (tmag (f s))) (while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0))" .
    have "while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0) \<noteq> None"
    proof
      assume "while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0) = None"
      then show False using u p by simp
    qed
    then obtain q where q: "while_option (\<lambda>p. b (fst p)) gw (tval (f s), 0, 0) = Some q" by blast
    show "tval (twhile c b f s) = tval (twhile c b f (tval (f s)))"
      "ttime (twhile c b f s) = c + ttime (f s) + ttime (twhile c b f (tval (f s)))"
      using u q by (simp_all add: tw shift_def split: prod.splits)
  }
  {
    assume nb: "\<not> b s"
    have "while_option (\<lambda>p. b (fst p)) gw (s, 0, 0) = Some (s, 0, 0)" using nb by (subst while_option_unfold) simp
    then show "tval (twhile c b f s) = s" "ttime (twhile c b f s) = c" by (simp_all add: tw)
  }
qed

lemma twhile_run_next: "while_option b (\<lambda>s. tval (f s)) s \<noteq> None \<Longrightarrow> b s \<Longrightarrow> while_option b (\<lambda>s. tval (f s)) (tval (f s)) \<noteq> None"
  by (subst (asm) while_option_unfold) simp

end

text \<open>A while loop: the machine state \<open>t\<close> stands for \<open>\<alpha> t\<close>; \<open>W\<close> is an invariant of the machine
  state. The counted loop must terminate from \<open>\<alpha> t0\<close>.\<close>

lemma twhile_simr:
  fixes \<alpha> :: "'t \<Rightarrow> 'a"
  assumes run: "while_option b (\<lambda>s. tval (f s)) (\<alpha> t0) \<noteq> None" and W0: "W t0" and wfK: "wfR2 K"
    and cond: "\<And>t. W t \<Longrightarrow> cq t \<le> SPECT [b (\<alpha> t) \<mapsto> lift_acost Cc]"
    and body: "\<And>t. W t \<Longrightarrow> b (\<alpha> t) \<Longrightarrow> simr (\<lambda>t' s'. s' = \<alpha> t' \<and> W t') K (f (\<alpha> t)) (fq t)"
    and cost: "Cc + cost ''if'' 1 + cost ''call'' 1 \<le> c *m K"
  shows "simr (\<lambda>t s. s = \<alpha> t \<and> W t) K (twhile c b f (\<alpha> t0)) (monadic_WHILEIT (\<lambda>_. True) cq fq t0)"
proof (rule simrI)
  define rem where "rem = (\<lambda>s. ttime (twhile c b f s) - c)"
  define I where "I = (\<lambda>t. W t \<and> while_option b (\<lambda>s. tval (f s)) (\<alpha> t) \<noteq> None
      \<and> tval (twhile c b f (\<alpha> t)) = tval (twhile c b f (\<alpha> t0)))"
  define E where "E = (\<lambda>t. rem (\<alpha> t) *m K)"
  have ge: "c \<le> ttime (twhile c b f s)" if "while_option b (\<lambda>s. tval (f s)) s \<noteq> None" for s
    using twhile_unfold(2,4)[OF that] by (cases "b s") simp_all
  have L: "monadic_WHILEIT (\<lambda>_. True) cq fq t0
      \<le> SPECT (emb (\<lambda>t. I t \<and> \<not> b (\<alpha> t)) (lift_acost (E t0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
  proof (rule while_rule)
    show "I t0" using W0 run by (simp add: I_def)
    show "wfR2 (E t)" for t using wfK unfolding E_def wfR2_def costmult_def
      by (auto elim: finite_subset[rotated])
    show "cq t \<le> SPECT [b (\<alpha> t) \<mapsto> lift_acost Cc]" if "I t" for t using cond that by (simp add: I_def)
  next
    fix t assume It: "I t" and bt: "b (\<alpha> t)"
    have Wt: "W t" and rt: "while_option b (\<lambda>s. tval (f s)) (\<alpha> t) \<noteq> None"
      and vt: "tval (twhile c b f (\<alpha> t)) = tval (twhile c b f (\<alpha> t0))" using It by (simp_all add: I_def)
    note U = twhile_unfold[OF rt]
    have rn: "while_option b (\<lambda>s. tval (f s)) (tval (f (\<alpha> t))) \<noteq> None" by (rule twhile_run_next[OF rt bt])
    have remt: "rem (\<alpha> t) = c + ttime (f (\<alpha> t)) + rem (tval (f (\<alpha> t)))"
      using U(2)[OF bt] ge[OF rn] by (simp add: rem_def)
    have B: "fq t \<le> SPECT (emb (\<lambda>t'. tval (f (\<alpha> t)) = \<alpha> t' \<and> W t') (lift_acost (ttime (f (\<alpha> t)) *m K)))"
      using body[OF Wt bt] by (simp add: simr_def)
    show "fq t \<le> SPECT (emb (\<lambda>t'. I t' \<and> E t' + (Cc + ttime (f (\<alpha> t)) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> E t)
        (lift_acost (ttime (f (\<alpha> t)) *m K)))"
      using B
    proof (rule order_trans)
      have "E t' + (Cc + ttime (f (\<alpha> t)) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> E t"
        if "tval (f (\<alpha> t)) = \<alpha> t'" for t'
      proof -
        have "E t = c *m K + (ttime (f (\<alpha> t)) *m K + E t')" using that by (simp add: E_def remt costmult_add_left add_ac)
        moreover have "E t' + (Cc + ttime (f (\<alpha> t)) *m K + cost ''if'' 1 + cost ''call'' 1)
            = (Cc + cost ''if'' 1 + cost ''call'' 1) + (ttime (f (\<alpha> t)) *m K + E t')" by (simp add: add_ac)
        ultimately show ?thesis using acost_add_mono_nat[OF cost acost_le_refl] by simp
      qed
      moreover have "I t'" if "tval (f (\<alpha> t)) = \<alpha> t'" "W t'" for t'
        using that rn U(1)[OF bt] vt by (simp add: I_def)
      ultimately show "SPECT (emb (\<lambda>t'. tval (f (\<alpha> t)) = \<alpha> t' \<and> W t') (lift_acost (ttime (f (\<alpha> t)) *m K)))
          \<le> SPECT (emb (\<lambda>t'. I t' \<and> E t' + (Cc + ttime (f (\<alpha> t)) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> E t)
            (lift_acost (ttime (f (\<alpha> t)) *m K)))"
        by (auto simp: le_fun_def emb'_def)
    qed
  qed
  show "monadic_WHILEIT (\<lambda>_. True) cq fq t0 \<le> SPECT (emb (\<lambda>t. tval (twhile c b f (\<alpha> t0)) = \<alpha> t \<and> W t)
      (lift_acost (E t0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
    using L by (rule order_trans) (auto simp: I_def le_fun_def emb'_def twhile_unfold(3))
  have "ttime (twhile c b f (\<alpha> t0)) = rem (\<alpha> t0) + c" using ge[OF run] by (simp add: rem_def)
  then have "ttime (twhile c b f (\<alpha> t0)) *m K = E t0 + c *m K" by (simp add: E_def costmult_add_left)
  then show "E t0 + (Cc + cost ''if'' 1 + cost ''call'' 1) \<le> ttime (twhile c b f (\<alpha> t0)) *m K"
    using acost_add_mono_nat[OF acost_le_refl cost, of "E t0"] by simp
qed

text \<open>A while loop paid from a potential \<open>\<Phi>\<close> on the counted states, as in \<open>twhile_rule\<close>: a
  round with budget \<open>Bf s\<close> lowers \<open>\<Phi>\<close> by at least \<open>Bf s + c\<close>.\<close>

lemma twhile_simb:
  fixes \<alpha> :: "'t \<Rightarrow> 'a" and \<Phi> Bf :: "'a \<Rightarrow> nat"
  assumes run: "while_option b (\<lambda>s. tval (f s)) (\<alpha> t0) \<noteq> None" and W0: "W t0" and wfK: "wfR2 K"
    and cond: "\<And>t. W t \<Longrightarrow> cq t \<le> SPECT [b (\<alpha> t) \<mapsto> lift_acost Cc]"
    and body: "\<And>t. W t \<Longrightarrow> b (\<alpha> t) \<Longrightarrow> simb (\<lambda>t' s'. s' = \<alpha> t' \<and> W t') K (Bf (\<alpha> t)) (f (\<alpha> t)) (fq t)"
    and pot: "\<And>t. W t \<Longrightarrow> b (\<alpha> t) \<Longrightarrow> Bf (\<alpha> t) + c + \<Phi> (tval (f (\<alpha> t))) \<le> \<Phi> (\<alpha> t)"
    and cost: "Cc + cost ''if'' 1 + cost ''call'' 1 \<le> c *m K"
  shows "simb (\<lambda>t s. s = \<alpha> t \<and> W t) K (\<Phi> (\<alpha> t0) + c) (twhile c b f (\<alpha> t0)) (monadic_WHILEIT (\<lambda>_. True) cq fq t0)"
proof (rule simbI)
  define I where "I = (\<lambda>t. W t \<and> while_option b (\<lambda>s. tval (f s)) (\<alpha> t) \<noteq> None
      \<and> tval (twhile c b f (\<alpha> t)) = tval (twhile c b f (\<alpha> t0)))"
  define E where "E = (\<lambda>t. \<Phi> (\<alpha> t) *m K)"
  have L: "monadic_WHILEIT (\<lambda>_. True) cq fq t0
      \<le> SPECT (emb (\<lambda>t. I t \<and> \<not> b (\<alpha> t)) (lift_acost (E t0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
  proof (rule while_rule)
    show "I t0" using W0 run by (simp add: I_def)
    show "wfR2 (E t)" for t using wfK unfolding E_def wfR2_def costmult_def
      by (auto elim: finite_subset[rotated])
    show "cq t \<le> SPECT [b (\<alpha> t) \<mapsto> lift_acost Cc]" if "I t" for t using cond that by (simp add: I_def)
  next
    fix t assume It: "I t" and bt: "b (\<alpha> t)"
    have Wt: "W t" and rt: "while_option b (\<lambda>s. tval (f s)) (\<alpha> t) \<noteq> None"
      and vt: "tval (twhile c b f (\<alpha> t)) = tval (twhile c b f (\<alpha> t0))" using It by (simp_all add: I_def)
    note U = twhile_unfold[OF rt]
    have rn: "while_option b (\<lambda>s. tval (f s)) (tval (f (\<alpha> t))) \<noteq> None" by (rule twhile_run_next[OF rt bt])
    have B: "fq t \<le> SPECT (emb (\<lambda>t'. tval (f (\<alpha> t)) = \<alpha> t' \<and> W t') (lift_acost (Bf (\<alpha> t) *m K)))"
      using body[OF Wt bt] by (simp add: simb_def)
    show "fq t \<le> SPECT (emb (\<lambda>t'. I t' \<and> E t' + (Cc + Bf (\<alpha> t) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> E t)
        (lift_acost (Bf (\<alpha> t) *m K)))"
      using B
    proof (rule order_trans)
      have "E t' + (Cc + Bf (\<alpha> t) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> E t"
        if "tval (f (\<alpha> t)) = \<alpha> t'" for t'
      proof -
        have "E t' + (Cc + Bf (\<alpha> t) *m K + cost ''if'' 1 + cost ''call'' 1)
            = (Cc + cost ''if'' 1 + cost ''call'' 1) + (Bf (\<alpha> t) *m K + E t')" by (simp add: add_ac)
        also have "\<dots> \<le> c *m K + (Bf (\<alpha> t) *m K + E t')" by (rule acost_add_mono_nat[OF cost acost_le_refl])
        also have "\<dots> = (Bf (\<alpha> t) + c + \<Phi> (\<alpha> t')) *m K" by (simp add: E_def costmult_add_left add_ac)
        also have "\<dots> \<le> E t" unfolding E_def using pot[OF Wt bt] that by (intro costmult_mono_left) simp
        finally show ?thesis .
      qed
      moreover have "I t'" if "tval (f (\<alpha> t)) = \<alpha> t'" "W t'" for t'
        using that rn U(1)[OF bt] vt by (simp add: I_def)
      ultimately show "SPECT (emb (\<lambda>t'. tval (f (\<alpha> t)) = \<alpha> t' \<and> W t') (lift_acost (Bf (\<alpha> t) *m K)))
          \<le> SPECT (emb (\<lambda>t'. I t' \<and> E t' + (Cc + Bf (\<alpha> t) *m K + cost ''if'' 1 + cost ''call'' 1) \<le> E t)
            (lift_acost (Bf (\<alpha> t) *m K)))"
        by (auto simp: le_fun_def emb'_def)
    qed
  qed
  show "monadic_WHILEIT (\<lambda>_. True) cq fq t0 \<le> SPECT (emb (\<lambda>t. tval (twhile c b f (\<alpha> t0)) = \<alpha> t \<and> W t)
      (lift_acost (E t0 + (Cc + cost ''if'' 1 + cost ''call'' 1))))"
    using L by (rule order_trans) (auto simp: I_def le_fun_def emb'_def twhile_unfold(3))
  show "E t0 + (Cc + cost ''if'' 1 + cost ''call'' 1) \<le> (\<Phi> (\<alpha> t0) + c) *m K"
    using acost_add_mono_nat[OF acost_le_refl cost, of "E t0"] by (simp add: E_def costmult_add_left)
qed

end
