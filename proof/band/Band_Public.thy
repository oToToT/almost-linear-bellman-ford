section \<open>Band shortest paths from the original unbounded edge list\<close>
theory Band_Public
  imports Band_Rows "Mikan_Adaptive.Staged_Public"
begin

text \<open>The public band solver is the public staged solver with the band correction oracle in
  place of the staged one. Scaling, compaction, the residue scan and the final Dijkstra pass
  are shared; only the oracle and the definitions that name it are new.\<close>

context staged_sssp
begin

abbreviation "band_tagged c \<equiv> (band_correct c,Call V (4*N) [])"

lemma band_sound: "band_tagged c=(Some p,t) \<Longrightarrow> feasible H.G.E c V p"
  using band_oracle_sound by (simp add: E)
lemma band_complete: "restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v)\<in>H.G.E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(band_tagged c)\<noteq>None"
  using band_oracle_complete by (simp add: E)

definition band_answer where "band_answer = solve_with_correction band_tagged"

theorem band_sssp_correct:
  "\<exists>r. band_answer = Some r \<and> correct_unbounded_shortest_paths N H.input 0 r"
  unfolding band_answer_def by (rule solve_with_correction_correct[OF band_sound band_complete])

end

definition band_core_answer where "band_core_answer = solve_from_rows staged_sssp.band_answer"

definition band_public where
  "band_public = solve_reachable band_core_answer"

context unbounded_compaction
begin

theorem band_public_core:
  "\<exists>r. band_core_answer C (length ns) edgeweight = Some r \<and>
        correct_unbounded_shortest_paths (length ns) C 0 r"
  unfolding band_core_answer_def by (rule solve_from_rows_correct[where solver=staged_sssp.band_answer, OF staged_sssp.band_sssp_correct])

end

theorem band_public_correct:
  "(\<exists>r. band_public n A s=Some r) \<longleftrightarrow> valid_unbounded_input n A s"
  "band_public n A s=Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r"
  unfolding band_public_def
  by (rule solve_reachable_correct[OF unbounded_compaction.band_public_core] | assumption)+

text \<open>Keep executable regression evaluations outside the proof of the public result.\<close>
ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_public_correct}) then ()
  else error "The public band SSSP theorem depends on an oracle"
\<close>

end
