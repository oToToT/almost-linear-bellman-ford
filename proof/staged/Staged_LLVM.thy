section \<open>The generated ordered merge at a reconstruction stage\<close>
theory Staged_LLVM
  imports Completed_Work Radix_Work "Mikan_Verified.Merge_Region_Work"
begin

context merge_graph
begin

text \<open>The cap is an argument of the existing LLVM entry. A certificate for
  the padded cover lets the caller decode its result as a bounded feasible
  potential and pass it directly as a solved child to the next stage. The
  instruction budget is the one bounded by region_merge_volume_credits.\<close>

theorem padded_region_correct:
  assumes R: "restricted E cw" and parent: "finite X" "call_inv E cw X d" "P \<subseteq> X"
    and size: "1 \<le> n" "1 \<le> d" and t: "1 \<le> t" "2*d \<le> Suc bound*t"
    and ref: "padded_refinement E cw t P cs'"
    and Z: "child_zeros zs" and ix: "length old=N" "index=local_index vs old"
    and fit: "N<max_snat 64" "length to<max_snat 64" "\<And>q. q<length cst \<Longrightarrow> cst!q+2\<in>sints 64"
      "K+length merge_links<max_snat 64" "nbk<max_snat 64" "length edges<max_snat 64"
      "nat(2-low)<max_snat 64" "\<And>j. j<length merge_links \<Longrightarrow> snd(merge_links!j)<max_snat 64"
  shows "merge_region vs n old st to eid cst (child_directory zs) m bound \<le>
    SPECT (emb (\<lambda>(idx,dir,z,lv,status). idx=index \<and> dir=child_directory zs \<and> z=nbk-1 \<and> status=1
      \<and> (\<exists>lab. lv=label_levels lab \<and> length lab=n \<and> (\<forall>u<n. -2*int n \<le> lab!u \<and> lab!u \<le> 0)
                   \<and> feasible E cw P (lf lab))) (lift_acost region_merge_budget))"
proof -
  obtain lab where lab: "merge = Return lab" "length lab = n"
    "\<forall>u<n. -2*int n \<le> lab!u \<and> lab!u \<le> 0" "feasible E cw P (lf lab)"
    by (rule padded_stage_potential[OF R parent size t ref])
  show ?thesis
    apply (rule order.trans[OF merge_region_correct[OF Z ix fit] SPECT_emb_mono])
    using lab by (auto simp: merge_result_def split: prod.splits)
qed

lemmas padded_region_llvm = llvm_costed_refinement[OF
  merge_region_impl.refine[to_hnr, unfolded APP_def] padded_region_correct]

lemmas padded_region_into_correct =
  store_refined_result[OF padded_region_llvm, folded merge_region_into_def]

end
end
