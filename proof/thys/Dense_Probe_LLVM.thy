section \<open>The alternating probe from the edge arrays to a dense answer\<close>
theory Dense_Probe_LLVM
  imports Probe_Sweep
begin

type_synonym probe_result = "int list \<times> bool list \<times> bool"
definition probe_return :: "probe_result \<Rightarrow> result option" where
  "probe_return = (\<lambda>(lab,fin,solved). if solved then Some (Distances (probe_decode lab fin)) else None)"

fun run_probe_passes where
  "run_probe_passes [] es m lab fin = RETURN (lab,fin,False)"
| "run_probe_passes (dir#dirs) es m lab fin = doN {
    (lab,fin,ch,ok) \<leftarrow> probe_sweep_prog es m dir lab fin;
    again \<leftarrow> SPECc2 ''and'' (\<and>) ch ok;
    MIf again (run_probe_passes dirs es m lab fin) (RETURN (lab,fin,ok))
  }"

fun passes_cost where
  "passes_cost m [] = (0::(string,nat) acost)"
| "passes_cost m (_#ds) = (probe_sweep_cost m + cost ''and'' 1 + cost ''if'' 1) + passes_cost m ds"

context probe_arrays
begin

abbreviation "pass_order dirs \<equiv> map (\<lambda>backwards. if backwards then rev es else es) dirs"

lemma passes_correct:
  assumes init: "probe_valid n lab fin"
  shows "run_probe_passes dirs es m lab fin \<le> SPECT (emb (\<lambda>r.
     probe_return r = probe_passes (pass_order dirs) (probe_decode lab fin))
     (lift_acost (passes_cost m dirs)))"
using init
proof (induction dirs arbitrary: lab fin)
  case Nil show ?case
    apply (rule gwp_specifies_I)
    apply (simp only: run_probe_passes.simps passes_cost.simps list.map probe_passes.simps)
    apply (refine_vcg \<open>-\<close>)
    by (simp add: probe_return_def emb'_def lift_acost_def less_eq_acost_def zero_acost_def)
next
  case (Cons dir dirs)
  let ?xs = "if dir then rev es else es"
  note sw = sweep_correct[OF Cons.prems, of dir]
  show ?case
    unfolding run_probe_passes.simps
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF sw])
    subgoal for s
    proof -
      obtain la fi ch ok where s: "s=(la,fi,ch,ok)" by (cases s)
      assume post: "probe_state_ok n s \<and> observed s = probe_sweep ?xs (probe_decode lab fin)"
      have I: "probe_valid n la fi" and sweep: "probe_sweep ?xs (probe_decode lab fin) =
        (if ok then Some (probe_decode la fi,ch) else None)" using post by (simp_all add: s observed_def probe_state_ok_def)
      show ?thesis unfolding s prod.case SPECc2_def
        apply (refine_vcg \<open>-\<close>)
        subgoal premises go
          apply (rule gwp_use_spec[OF Cons.IH[OF I]])
          using go by (simp add: sweep emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
        subgoal premises stop
          apply (rule emb_leI)
          subgoal using stop by (cases ok; cases ch) (simp_all add: probe_return_def sweep)
          apply (simp only: passes_cost.simps lift_acost_propagate lift_acost_cost)
          apply (rule acost_le_add_right)
          by (simp add: sym_cost_simps)
        done
    qed
    done
qed
end

definition dense_probe_prog where
  "dense_probe_prog n m source es = doN {
     ASSERT (1 \<le> n);
     threshold \<leftarrow> SPECc2 ''sub'' (-) n 1;
     eligible \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) threshold m;
     MIf eligible (doN {
       lab \<leftarrow> mop_array_new probe_key_assn 0 n;
       fin \<leftarrow> mop_array_new bool1_assn False n;
       fin \<leftarrow> mop_array_upd fin source True;
       run_probe_passes [False,True,False] es m lab fin
     }) (doN {
       lab \<leftarrow> mop_array_new probe_key_assn 0 0;
       fin \<leftarrow> mop_array_new bool1_assn False 0;
       RETURN (lab,fin,False)
     })
   }"

definition dense_probe_cost where
  "dense_probe_cost n m = cost ''sub'' 1 + cost ''icmp_sle'' 1 + cost ''if'' 1
     + (if n-1 \<le> m then cost'_narray_new n + cost'_narray_new n + mop_array_upd_cost
          + passes_cost m [False,True,False] else cost'_narray_new 0 + cost'_narray_new 0)"

lemma probe_init:
  assumes s: "source<n"
  shows "probe_decode (replicate n (0::int)) ((replicate n False)[source:=True]) =
     (replicate n None)[source:=Some 0]"
  by (rule nth_equalityI) (use s in \<open>simp_all add: probe_decode_def nth_list_update\<close>)

theorem (in probe_arrays) dense_probe_correct:
  assumes valid: "source<n"
  shows "dense_probe_prog n m source es \<le> SPECT (emb (\<lambda>r. probe_return r = dense_attempt n es source)
    (lift_acost (dense_probe_cost n m)))"
proof -
  have init: "probe_valid n (replicate n 0) ((replicate n False)[source:=True])"
    by (simp add: probe_valid_def in_int64_def int64_min_def int64_max_def)
  note run = passes_correct[OF init, of "[False,True,False]"]
  show ?thesis unfolding dense_probe_prog_def SPECc2_def mop_array_new_def mop_list_init_def mop_array_upd_def mop_list_set_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises elig
      apply (rule gwp_use_spec[OF run])
      using elig probe_init[OF valid]
      by (simp add: dense_attempt_def dense_probe_cost_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
    using valid by (simp_all add: dense_attempt_def dense_probe_cost_def probe_return_def emb'_def
      lift_acost_propagate lift_acost_cost sym_cost_simps)
qed

lemma probe_sweep_credit_total: "Sum_any (the_acost (probe_sweep_cost m)) = 33 * m + 4"
  unfolding probe_sweep_cost_def probe_iteration_def probe_body_charge_def probe_edge_charge_def
  by (simp only: sum_credits_add sum_credits_single sum_credits_mult wfR2_costmult wfR2_add wfR2_cost; simp add: algebra_simps)

lemma probe_credit_total: "Sum_any (the_acost (dense_probe_cost n m + cost ''store'' 1)) =
  (if n-1 \<le> m then 2 * n + 99 * m + 34 else 14)"
  unfolding dense_probe_cost_def passes_cost.simps probe_sweep_cost_def probe_iteration_def probe_body_charge_def probe_edge_charge_def
  by (cases "n-1 \<le> m"; simp only: if_True if_False passes_cost.simps sum_credits_add sum_credits_single
      sum_credits_mult wfR2_costmult wfR2_add wfR2_cost wfR2_zero; simp add: algebra_simps zero_acost_def)

lemma probe_linear_credits: "Sum_any (the_acost (dense_probe_cost n m + cost ''store'' 1)) \<le> 101 * m + 36"
  unfolding probe_credit_total by (auto; arith)

sepref_register probe_sweep_prog

sepref_def dense_probe_impl is "uncurry3 dense_probe_prog"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn probe_arc_assn)\<^sup>k
      \<rightarrow>\<^sub>a array_assn probe_key_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding dense_probe_prog_def run_probe_passes.simps
  apply (annot_snat_const "TYPE(64)")
  apply (annot_sint_const "TYPE(64)")
  by sepref

definition [llvm_code]: "dense_probe_into n m s es out \<equiv> doM {
    r \<leftarrow> dense_probe_impl n m s es;
    ll_store r out
  }"

lemmas (in probe_arrays) dense_probe_impl_exact =
  llvm_costed_refinement[OF dense_probe_impl.refine[to_hnr, unfolded APP_def] dense_probe_correct]
lemmas (in probe_arrays) dense_probe_into_exact =
  store_refined_result[OF dense_probe_impl_exact, folded dense_probe_into_def]

declare probe_sweep_impl_def [llvm_inline] dense_probe_impl_def [llvm_inline]
export_llvm dense_probe_into is "mikan_dense_probe" file "../generated/mikan_dense_probe.ll"

end
