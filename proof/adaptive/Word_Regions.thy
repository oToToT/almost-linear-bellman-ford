section \<open>Instantiating the correction oracle on growing words\<close>
theory Word_Regions imports Computed_Solver Word_Row_Data begin

context word_rows
begin
abbreviation "shape c X d \<equiv> csr_regions.staged_layout masses levels N st to eid (costs c) edges c (d div 32) d (\<lambda>_ h. h) X (stage_index levels)"
abbreviation "plan c X d \<equiv> csr_regions.stage_plan masses levels N st to eid (costs c) edges c (d div 32) d (\<lambda>_ h. h) X (stage_index levels) (Discrete.sqrt levels)"
abbreviation "solve c \<equiv> solve_regions sorted_list_of_set (trial_region N (st True) (to True) (eid True) (costs c))
   (shape c) (signed_rows.combine N (st True) (to True) (eid True) (costs c)) (Suc(volume+4*N)) V (4*N)"
definition correct where "correct c=(if list_all (\<lambda>z. -2\<le>z) (costs c) then map_option (!) (done_labels(solve c)) else None)"

context fixes c :: "nat\<Rightarrow>nat\<Rightarrow>int" assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v"
begin
interpretation B: csr_regions V masses levels N st to eid "costs c" edges c 0 "4*N" "\<lambda>_ h. h" by (rule search_context[OF low])
lemma root_answer:
  "region_answer edges c V [0..<N] (solve c)"
  "\<exists>b. plan_cost (plan c) levels (sum ((!) masses)) (Suc(volume+4*N)) V (4*N)=Some b \<and>
      real b\<le>3*800544*real volume*(real levels)^2"
proof -
  have four: "1\<le>4*N" using npos by arith
  have idx: "256\<le>levels" by (simp add: levels_def)
  have q: "(Discrete.sqrt levels)^2\<le>levels" by (rule Discrete.sqrt_power2_le)
  have S: "pot_ctx N (st True) (to True) (eid True) (st False) (to False) (eid False) (costs c) masses 1 384 edges c"
    by (rule signed_context; rule low; assumption)
  note ex=B.computed_region_solver[OF stage_index_correct[OF idx] q S, where X=V and incoming="4*N"]
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have o: "sorted_list_of_set V=[0..<N]" by (simp add: lessThan_atLeast0)
  have ne: "V\<noteq>{}" using npos by auto
  have fit: "4*N\<le>4*card V" by simp
  note both=ex[OF subset_refl ne inv four fit]
  show "region_answer edges c V [0..<N] (solve c)" using both(1) by (simp only: o G.vol_def)
  show "\<exists>b. plan_cost (plan c) levels (sum ((!) masses)) (Suc(volume+4*N)) V (4*N)=Some b \<and>
      real b\<le>3*800544*real volume*(real levels)^2" using both(2) by (simp only: G.vol_def[abs_def])
qed
end

lemma oracle_sound: "correct c=Some p \<Longrightarrow> feasible edges c V p"
proof -
  assume got: "correct c=Some p"
  then have low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v" using checked_costs by (auto simp: correct_def split: if_splits)
  obtain ys where a: "solve c=Return ys" "p=(!) ys" using got by (cases "solve c"; auto simp: correct_def split: if_splits)
  have ans: "region_answer edges c V [0..<N] (solve c)" by (rule root_answer(1); rule low; assumption)
  have "valid_region edges c V [0..<N] ys" using ans by (simp only: region_answer_def a mresult.case)
  then show ?thesis by (auto simp: feasible_def valid_region_def a)
qed

lemma oracle_complete:
  assumes r: "restricted edges c" and low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v"
  shows "correct c\<noteq>None"
proof -
  have ok: "list_all (\<lambda>z. -2\<le>z) (costs c)" unfolding checked_costs by (auto intro: low)
  have ans: "region_answer edges c V [0..<N] (solve c)" by (rule root_answer(1); rule low; assumption)
  show ?thesis using ans r unfolding correct_def by (cases "solve c"; simp only: ok if_True region_answer_def mresult.case done_labels.simps option.map option.distinct; blast)
qed
end
end
