section \<open>The final Dijkstra pass, counted and in LLVM\<close>
theory Finish_W
  imports Dijkstra_W
begin

text \<open>\<open>tdrun\<close> is padded to \<open>tdrun_bound\<close>, which covers \<open>dijkstra_cost\<close> up to one fixed cost
  vector \<open>Kd\<close>: the four arrays are paid by the \<open>2 n + 2 (m + 1)\<close> in the bound, and every heap
  operation, at \<open>log (m + 1) + 1\<close> sift rounds, by the \<open>(2 m + 1) (14 log (m + 2) + 32)\<close>.\<close>

lemma acost_le_scale: "1 \<le> k \<Longrightarrow> (X :: ('x, nat) acost) \<le> k *m X"
  by (cases X) (auto simp: costmult_def less_eq_acost_def)

lemma cost_le_scale: "a \<le> k * b \<Longrightarrow> cost x a \<le> k *m cost x (b :: nat)"
  by (auto simp: costmult_def cost_def less_eq_acost_def zero_acost_def)

lemma costmult_assoc_nat: "(a::nat) *m (b *m (c :: ('x, nat) acost)) = (a * b) *m c"
  by (cases c) (simp add: costmult_def mult.assoc)

lemma push_cost_scale: "push_cost c \<le> (Discrete.log c + 1) *m push_cost 0"
  unfolding push_cost_def costmult_add_distrib
  by (intro acost_add_mono_nat acost_le_scale) (simp_all add: acost_le_refl)

lemma pop_cost_scale: "pop_cost c \<le> (Discrete.log c + 1) *m pop_cost 0"
  unfolding pop_cost_def costmult_add_distrib
  by (intro acost_add_mono_nat acost_le_scale) (simp_all add: acost_le_refl)

lemma dloop_P_scale: "dloop_P c \<le> (Discrete.log c + 1) *m dloop_P 0"
  unfolding dloop_P_def costmult_add_distrib
  by (intro acost_add_mono_nat acost_le_scale pop_cost_scale) simp_all

lemma dloop_R_scale: "dloop_R c \<le> (Discrete.log c + 1) *m dloop_R 0"
  unfolding dloop_R_def relax_cost_def costmult_add_distrib
  by (intro acost_add_mono_nat acost_le_scale push_cost_scale) simp_all

definition Kd :: "(char list, nat) acost" where
  "Kd = cost'_narray_new 1 + cost'_narray_new 1 + cost'_narray_new 1 + cost'_narray_new 1
     + cost ''load'' 1 + cost ''ofs_ptr'' 2 + cost ''add'' 1 + cost ''store'' 1
     + cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1
     + push_cost 0 + dloop_P 0 + (dloop_R 0 + dloop_P 0)"

lemma dijkstra_cost_bound: "dijkstra_cost n m \<le> tdrun_bound n m *m Kd"
proof -
  define T where "T = tdrun_bound n m"
  define L where "L = Discrete.log (Suc m)"
  define L' where "L' = Discrete.log (m + 2)"
  have LL: "L \<le> L'" unfolding L_def L'_def by (rule log_le_iff) simp
  have a: "(2 * m + 1) * 32 \<le> (2 * m + 1) * (14 * L' + 32)" by (rule mult_le_mono2) simp
  have T1: "2 * n + 6 + (2 * m + 1) * 32 \<le> T" unfolding T_def tdrun_bound_def L'_def[symmetric] using a by linarith
  then have Tn: "n \<le> T" "Suc m \<le> T" "1 \<le> T" by simp_all
  have b: "m * (L + 1) \<le> (2 * m + 1) * (14 * L' + 32)" by (rule mult_le_mono) (use LL in simp_all)
  have T2: "m * (L + 1) \<le> T" unfolding T_def tdrun_bound_def L'_def[symmetric] using b by linarith
  have c: "L + 1 \<le> (2 * m + 1) * (14 * L' + 32)"
    using mult_le_mono[of 1 "2 * m + 1" "L + 1" "14 * L' + 32"] LL by simp
  have T3: "L + 1 \<le> T" unfolding T_def tdrun_bound_def L'_def[symmetric] using c by linarith
  have P: "push_cost (Suc m) \<le> T *m push_cost 0"
    using push_cost_scale[of "Suc m"] costmult_mono_left[OF T3, of "push_cost 0"] unfolding L_def
    by (rule acost_le_trans_nat)
  have D: "dloop_P (Suc m) \<le> T *m dloop_P 0"
    using dloop_P_scale[of "Suc m"] costmult_mono_left[OF T3, of "dloop_P 0"] unfolding L_def
    by (rule acost_le_trans_nat)
  have R: "m *m dloop_R (Suc m) \<le> T *m dloop_R 0"
  proof -
    have "m *m dloop_R (Suc m) \<le> m *m ((L + 1) *m dloop_R 0)"
      unfolding L_def by (rule costmult_mono_right[OF dloop_R_scale])
    also have "\<dots> = (m * (L + 1)) *m dloop_R 0" by (rule costmult_assoc_nat)
    also have "\<dots> \<le> T *m dloop_R 0" by (rule costmult_mono_left[OF T2])
    finally show ?thesis .
  qed
  have D': "m *m dloop_P (Suc m) \<le> T *m dloop_P 0"
  proof -
    have "m *m dloop_P (Suc m) \<le> m *m ((L + 1) *m dloop_P 0)"
      unfolding L_def by (rule costmult_mono_right[OF dloop_P_scale])
    also have "\<dots> = (m * (L + 1)) *m dloop_P 0" by (rule costmult_assoc_nat)
    also have "\<dots> \<le> T *m dloop_P 0" by (rule costmult_mono_left[OF T2])
    finally show ?thesis .
  qed
  show ?thesis
    unfolding T_def[symmetric] dijkstra_cost_def Kd_def costmult_add_distrib
    by (intro acost_add_mono_nat cost_le_scale P D R D') (use Tn in simp_all)
qed

subsection \<open>The pass in LLVM\<close>

theorem tdrun_simr:
  assumes pre: "wdpre TYPE('l::len2) M n st to sc pr"
  shows "simr (\<lambda>r s. r = (fst s, fst (snd s))) Kd (tdrun n st to sc pr) (wdijkstra_prog TYPE('l) n st to sc pr)"
proof (rule simrI)
  note S = tdrun_spec[OF wdpre_facts(1)[OF pre]]
  show "wdijkstra_prog TYPE('l) n st to sc pr
      \<le> SPECT (emb (\<lambda>r. r = (fst (tval (tdrun n st to sc pr)), fst (snd (tval (tdrun n st to sc pr)))))
          (lift_acost (dijkstra_cost n (length to))))"
    using wdijkstra_val[OF pre] by (rule order_trans) (auto simp: le_fun_def emb'_def S(1))
  show "dijkstra_cost n (length to) \<le> ttime (tdrun n st to sc pr) *m Kd"
    unfolding S(3) by (rule dijkstra_cost_bound)
qed

text \<open>At every word size \<open>'l\<close> for which \<open>wdpre\<close> holds, the LLVM pass returns the labels and
  flags of \<open>tdrun\<close> and costs at most \<open>ttime tdrun\<close> times \<open>Kd\<close>.\<close>

lemmas tdrun_llvm = llvm_costed_refinement[OF wdijkstra_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF tdrun_simr[unfolded simr_def]]


ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms tdrun_llvm tdrun_simr dijkstra_cost_bound}) then ()
  else error "The LLVM Dijkstra theorems depend on an oracle"
\<close>

end
