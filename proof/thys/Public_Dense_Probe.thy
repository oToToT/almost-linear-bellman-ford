section \<open>Dense probe at the public input contract\<close>
theory Public_Dense_Probe
  imports Dense_Probe_LLVM "Mikan_Math.Dense_Probe"
begin

context input_graph
begin

theorem dense_probe_public:
  assumes size: "length es < max_snat 64"
  shows "dense_probe_prog n (length es) source es
    \<le> SPECT (emb (\<lambda>r. probe_return r = dense_attempt n es source \<and>
       (case probe_return r of None \<Rightarrow> dense_solve = solve
        | Some ans \<Rightarrow> dense_solve = Some ans \<and> correct_shortest_paths fits_signed_64_bits n es source ans))
       (lift_acost (dense_probe_cost n (length es))))"
proof -
  interpret P: probe_arrays n es by unfold_locales (use wf size in auto)
  show ?thesis
    apply (rule order.trans[OF P.dense_probe_correct[OF valid] SPECT_emb_mono])
    using dense_attempt_sound by (auto simp: dense_solve_def split: option.splits)
qed

lemmas dense_probe_impl_public =
  llvm_costed_refinement[OF dense_probe_impl.refine[to_hnr, unfolded APP_def] dense_probe_public]

lemmas dense_probe_into_public =
  store_refined_result[OF dense_probe_impl_public, folded dense_probe_into_def]

end
end
