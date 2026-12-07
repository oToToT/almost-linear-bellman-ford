section \<open>Cost of the correction trees actually visited\<close>
theory Residue_Cost imports Residue_Execution begin

context residue_execution
begin

theorem observed_recursion_cost:
  fixes work :: "nat call \<Rightarrow> real" and K :: real
  defines "V \<equiv> real (N + length to0 + length to1)"
  assumes K: "0 \<le> K"
    and local_work: "\<And>t s. t \<in> set (snd reduced_run) \<Longrightarrow> s \<in> subtrees t \<Longrightarrow>
      work s \<le> K * (real (call_volume (piece s)) * log 2 (real (call_volume (piece s)))
        + real (128 * S + 1) * (real (call_volume (piece s)) +
                                (\<Sum>c\<leftarrow>children s. real (call_volume (piece c)))))"
  shows "sum_list (map (tsum work) (snd reduced_run))
     \<le> real (if free_scale then 0 else scales-H.G.saved) * (K * (98307 * 9 * 429 / 384) * V * (log 2 V + 1)^2)"
proof -
  have mass_sum: "call_volume {..<N} = sum_list mass"
    by (simp add: mass_def sum_list_sum_nth atLeast0LessThan)
  interpret R: recursion "{..<N}" "\<lambda>v. mass ! v" L
    unfolding L_def mass_sum[symmetric] by (rule code_log_mass) (simp_all add: mass_def)
  let ?B = "K * (98307 * 9 * 429 / 384) * V * (log 2 V + 1)^2"
  have bound: "tsum work t \<le> ?B" if t: "t \<in> set (snd reduced_run)" for t
  proof -
    have tree: "R.wf t" "piece t = {..<N}" using kept_rounds(1) t by (auto simp: list_all_iff round_tree_def)
    have lc: "L = max 1 (bits (R.vol {..<N} - 1))" by (simp add: R.vol_def L_def mass_sum)
    show ?thesis using R.round_cost_code[OF lc tree K, of work] local_work[OF t]
      by (simp add: R.vol_def mass_sum vol V_def S_def)
  qed
  have V1: "1 \<le> V" using sizes(1) by (simp add: V_def)
  have log1: "0 \<le> log 2 V" using V1 by simp
  have B: "0 \<le> ?B" using K V1 log1 by (intro mult_nonneg_nonneg) simp_all
  have const_sum: "sum_list (map (\<lambda>_. b) xs) = real (length xs) * b" for b :: real and xs :: "nat call list"
    by (induction xs) (simp_all add: algebra_simps)
  have "sum_list (map (tsum work) (snd reduced_run)) \<le> sum_list (map (\<lambda>_. ?B) (snd reduced_run))"
    by (rule sum_list_mono) (rule bound)
  also have "\<dots> = real (length (snd reduced_run)) * ?B" by (rule const_sum)
  also have "\<dots> \<le> real (if free_scale then 0 else scales-H.G.saved) * ?B"
    using kept_rounds(1) B by (intro mult_right_mono) auto
  finally show ?thesis .
qed
end
end
