section \<open>From counted programs to NREST\<close>
theory Sim
  imports Mikan_RAM.Exec_RAM Mikan_Verified.NREST_Loops
begin

text \<open>\<open>sim K p q\<close>: the NREST program \<open>q\<close> returns the value of the counted program \<open>p\<close> and
  costs at most \<open>ttime p\<close> times the cost vector \<open>K\<close>. A step of \<open>p\<close> stands for a constant
  number of machine operations; \<open>K\<close> bounds them, so a refinement of \<open>q\<close> to LLVM runs in
  \<open>O(ttime p)\<close> LLVM operations.\<close>

definition sim :: "(char list, nat) acost \<Rightarrow> 'a tick \<Rightarrow> ('a, ecost) nrest \<Rightarrow> bool" where
  "sim K p q \<longleftrightarrow> q \<le> SPECT (emb (\<lambda>r. r = tval p) (lift_acost (ttime p *m K)))"

lemma costmult_add_left: "((a::nat) + b) *m (c :: ('x, nat) acost) = a *m c + b *m c"
  by (cases c) (simp add: costmult_def plus_acost_alt ring_distribs)

lemma costmult_mono_left: "(a::nat) \<le> b \<Longrightarrow> a *m (c :: ('x, nat) acost) \<le> b *m c"
  by (cases c) (simp add: costmult_def less_eq_acost_def mult_right_mono)

lemma costmult_mono_right: "(c :: ('x, nat) acost) \<le> d \<Longrightarrow> a *m c \<le> a *m d"
  by (cases c; cases d) (simp add: costmult_def less_eq_acost_def mult_left_mono)

lemma costmult_zero_left [simp]: "(0::nat) *m (c :: ('x, nat) acost) = 0"
  by (cases c) (simp add: costmult_def zero_acost_def)

lemma spec_weaken:
  assumes "q \<le> SPECT (emb P (lift_acost C))" "C \<le> D"
  shows "q \<le> SPECT (emb P (lift_acost D))"
  using assms(1) by (rule order_trans) (auto simp: le_fun_def emb'_def intro: lift_acost_mono[OF assms(2)])

lemma simI:
  assumes "q \<le> SPECT (emb (\<lambda>r. r = tval p) (lift_acost C))" "C \<le> ttime p *m K"
  shows "sim K p q"
  unfolding sim_def by (rule spec_weaken[OF assms])

lemma sim_mono: "sim K p q \<Longrightarrow> K \<le> K' \<Longrightarrow> sim K' p q"
  unfolding sim_def by (erule spec_weaken) (rule costmult_mono_right)

lemma sim_ret: "sim K (tret x) (RETURNT x)"
  unfolding sim_def RETURNT_alt by (auto simp: le_fun_def emb'_def lift_acost_zero)

lemma sim_step:
  assumes "q \<le> SPECT (emb (\<lambda>r. r = x) (lift_acost C))" "C \<le> n *m K"
  shows "sim K (step n x) q"
  by (rule simI) (use assms in simp_all)

lemma sim_bind:
  assumes m: "sim K p q" and f: "\<And>x. x = tval p \<Longrightarrow> sim K (f x) (g x)"
  shows "sim K (tbind p f) (bindT q g)"
proof -
  have m': "q \<le> SPECT (emb' (\<lambda>r. r = tval p) (\<lambda>_. lift_acost (ttime p *m K)))" using m by (simp add: sim_def)
  have f': "g (tval p) \<le> SPECT (emb' (\<lambda>r. r = tval (f (tval p))) (\<lambda>_. lift_acost (ttime (f (tval p)) *m K)))"
    using f[OF refl] by (simp add: sim_def)
  have "bindT q g \<le> SPECT (emb (\<lambda>r. r = tval (f (tval p)))
      (lift_acost (ttime p *m K) + lift_acost (ttime (f (tval p)) *m K)))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF m'])
    subgoal for x
      apply hypsubst
      apply (rule gwp_use_spec[OF f'])
      by (auto simp: emb'_def)
    done
  then show ?thesis
    unfolding sim_def by (simp add: costmult_add_left lift_acost_propagate)
qed

text \<open>The same with a relation \<open>R\<close> between the value of \<open>q\<close> and that of \<open>p\<close>, for values
  that the machine keeps differently: a list as an array and a count, a heap as two arrays.\<close>

definition simr :: "('b \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> (char list, nat) acost \<Rightarrow> 'a tick \<Rightarrow> ('b, ecost) nrest \<Rightarrow> bool" where
  "simr R K p q \<longleftrightarrow> q \<le> SPECT (emb (\<lambda>r. R r (tval p)) (lift_acost (ttime p *m K)))"

lemma sim_simr: "sim K p q \<longleftrightarrow> simr (=) K p q"
  by (simp add: sim_def simr_def)

lemma simrI:
  assumes "q \<le> SPECT (emb (\<lambda>r. R r (tval p)) (lift_acost C))" "C \<le> ttime p *m K"
  shows "simr R K p q"
  unfolding simr_def by (rule spec_weaken[OF assms])

lemma simr_mono: "simr R K p q \<Longrightarrow> K \<le> K' \<Longrightarrow> simr R K' p q"
  unfolding simr_def by (erule spec_weaken) (rule costmult_mono_right)

lemma simr_rel: "simr R K p q \<Longrightarrow> (\<And>r. R r (tval p) \<Longrightarrow> R' r (tval p)) \<Longrightarrow> simr R' K p q"
  unfolding simr_def by (erule order_trans) (auto simp: le_fun_def emb'_def)

lemma simr_bind:
  assumes m: "simr R K p q" and f: "\<And>y. R y (tval p) \<Longrightarrow> simr S K (f (tval p)) (g y)"
  shows "simr S K (tbind p f) (bindT q g)"
proof -
  have m': "q \<le> SPECT (emb' (\<lambda>r. R r (tval p)) (\<lambda>_. lift_acost (ttime p *m K)))" using m by (simp add: simr_def)
  have "bindT q g \<le> SPECT (emb (\<lambda>r. S r (tval (f (tval p))))
      (lift_acost (ttime p *m K) + lift_acost (ttime (f (tval p)) *m K)))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF m'])
    subgoal for y
      apply (rule gwp_use_spec[OF f[of y, unfolded simr_def]])
      by (auto simp: emb'_def)
    done
  then show ?thesis
    unfolding simr_def by (simp add: costmult_add_left lift_acost_propagate)
qed

lemma simr_step:
  assumes "q \<le> SPECT (emb (\<lambda>r. R r x) (lift_acost C))" "C \<le> n *m K"
  shows "simr R K (step n x) q"
  by (rule simrI) (use assms in simp_all)

lemma simr_ret: "R y x \<Longrightarrow> simr R K (tret x) (RETURNT y)"
  unfolding simr_def RETURNT_alt by (auto simp: le_fun_def emb'_def lift_acost_zero)

text \<open>With a budget: \<open>q\<close> costs at most \<open>B\<close> times \<open>K\<close>, for an upper bound \<open>B\<close> on the steps of
  \<open>p\<close> that the counted proofs establish. A component refined at its worst case (a heap
  operation charged by its capacity) is related to its counted program this way.\<close>

definition simb :: "('b \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> (char list, nat) acost \<Rightarrow> nat \<Rightarrow> 'a tick \<Rightarrow> ('b, ecost) nrest \<Rightarrow> bool" where
  "simb R K B p q \<longleftrightarrow> q \<le> SPECT (emb (\<lambda>r. R r (tval p)) (lift_acost (B *m K)))"

lemma simr_simb: "simr R K p q \<longleftrightarrow> simb R K (ttime p) p q"
  by (simp add: simr_def simb_def)

lemma simbI:
  assumes "q \<le> SPECT (emb (\<lambda>r. R r (tval p)) (lift_acost C))" "C \<le> B *m K"
  shows "simb R K B p q"
  unfolding simb_def by (rule spec_weaken[OF assms])

lemma simb_budget: "simb R K B p q \<Longrightarrow> B \<le> B' \<Longrightarrow> simb R K B' p q"
  unfolding simb_def by (erule spec_weaken) (rule costmult_mono_left)

lemma simb_rel: "simb R K B p q \<Longrightarrow> (\<And>r. R r (tval p) \<Longrightarrow> R' r (tval p)) \<Longrightarrow> simb R' K B p q"
  unfolding simb_def by (erule order_trans) (auto simp: le_fun_def emb'_def)

lemma simb_bind:
  assumes m: "simb R K B1 p q" and f: "\<And>y. R y (tval p) \<Longrightarrow> simb S K B2 (f (tval p)) (g y)"
  shows "simb S K (B1 + B2) (tbind p f) (bindT q g)"
proof -
  have m': "q \<le> SPECT (emb' (\<lambda>r. R r (tval p)) (\<lambda>_. lift_acost (B1 *m K)))" using m by (simp add: simb_def)
  have "bindT q g \<le> SPECT (emb (\<lambda>r. S r (tval (f (tval p)))) (lift_acost (B1 *m K) + lift_acost (B2 *m K)))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF m'])
    subgoal for y
      apply (rule gwp_use_spec[OF f[of y, unfolded simb_def]])
      by (auto simp: emb'_def)
    done
  then show ?thesis
    unfolding simb_def by (simp add: costmult_add_left lift_acost_propagate)
qed

lemma sim_if: "(b \<Longrightarrow> sim K p1 q1) \<Longrightarrow> (\<not> b \<Longrightarrow> sim K p2 q2) \<Longrightarrow> sim K (if b then p1 else p2) (if b then q1 else q2)"
  by simp

text \<open>Control that a counted program does not charge (a test, a call) is paid by its steps:
  a program whose every path pays a step may spend a fixed extra \<open>A\<close> per run.\<close>

definition simc :: "(char list, nat) acost \<Rightarrow> (char list, nat) acost \<Rightarrow> 'a tick \<Rightarrow> ('a, ecost) nrest \<Rightarrow> bool" where
  "simc K A p q \<longleftrightarrow> q \<le> SPECT (emb (\<lambda>r. r = tval p) (lift_acost (A + ttime p *m K)))"

lemma simc_sim:
  assumes "simc K A p q" "1 \<le> ttime p"
  shows "sim (K + A) p q"
proof -
  have "A \<le> ttime p *m A" using assms(2) costmult_mono_left[of 1 "ttime p" A] by simp
  then have "A + ttime p *m K \<le> ttime p *m (K + A)"
    by (cases A; cases K) (auto simp: costmult_def less_eq_acost_def plus_acost_alt ring_distribs)
  then show ?thesis using assms(1) unfolding simc_def sim_def by (rule spec_weaken[rotated])
qed

end
