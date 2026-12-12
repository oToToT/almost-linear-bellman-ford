section \<open>Residue scaling from the input edge list\<close>
theory Residue_Public imports Residue_Cost Rooted_Rows "Mikan_Math.Public_Solver" begin

definition direct_residue where
  "direct_residue n st to raw =
    (let H=Suc(bits n); (h,T)=row_certificate H H (arcs n st to raw);
         a=(2::int)^(H-h)
     in if list_all (\<lambda>x. 0\<le>a*x+2) raw then decode_heap n st to raw T (\<lambda>_.0) h
        else None)"

context residue_csr
begin
theorem direct_residue_correct:
  assumes scan: "row_certificate G.H G.H input=(h,T)"
  shows "(\<exists>xs. direct_residue n st to raw=Some xs) \<longleftrightarrow> list_all (\<lambda>x. 0\<le>G.a*x+2) raw"
    "direct_residue n st to raw=Some xs \<Longrightarrow> length xs=n \<and> \<not>reachable_negative_cycle input 0 \<and>
       (\<forall>v<n. is_shortest_distance input 0 v (xs!v))"
proof -
  let ?ok="list_all (\<lambda>x. 0\<le>G.a*x+2) raw"
  have saved: "h=G.saved" using row_certificate_exact(2)[OF order_refl scan] by (simp only: G.saved_def)
  have eq: "direct_residue n st to raw=(if ?ok then finish_heap (\<lambda>_.0) else None)"
    by (simp only: direct_residue_def Let_def scan prod.case saved executable_heap)
  have good: "\<exists>xs. finish_heap (\<lambda>_.0)=Some xs \<and> length xs=n \<and> \<not>reachable_negative_cycle input 0 \<and>
     (\<forall>v<n. is_shortest_distance input 0 v (xs!v))" if ok: ?ok
  proof (rule finish_heap_exact[where p="\<lambda>_.0"])
    fix u v z assume edge: "(u,v,z)\<in>set(map (residue_graph.tilt (\<lambda>_.0) G.a) input)"
    show "0\<le>z"
    proof (rule G.tilted_nonnegative[OF _ edge])
      fix i j x assume a: "(i,j,x)\<in>set input"
      obtain e where e: "i<n" "e\<in>set(out_edges st i)" "x=raw!e" using a unfolding in_arcs by blast
      have el: "e<length raw" using out_edges_bound[OF rows e(1,2)] rows by (simp add: csr_def)
      show "0\<le>G.a*x+2+0-0" using ok el e(3) by (simp add: list_all_length)
    qed
  qed blast
  show "(\<exists>xs. direct_residue n st to raw=Some xs) \<longleftrightarrow> ?ok" using good by (auto simp: eq)
  show "direct_residue n st to raw=Some xs \<Longrightarrow> length xs=n \<and> \<not>reachable_negative_cycle input 0 \<and>
       (\<forall>v<n. is_shortest_distance input 0 v (xs!v))" using good by (auto simp: eq split: if_splits)
qed
end

definition residue_core where
  "residue_core N st to ids rst rto rids ef et w ord =
    (let H=Suc(bits N); (h,T)=row_certificate H H (arcs N st to (scaling_graph.w0 to ids w))
     in scaling_graph.solve_at N st to ids rst rto rids ef et w ord h T)"

context input_graph
begin

definition residue_solve where
  "residue_solve = map_option (\<lambda>(ns,r). compact_graph.restore n ns r)
     (solve_compacted_with residue_core)"

theorem residue_solve_correct:
  assumes fits: compact_fits
  shows "\<exists>r. residue_solve=Some r \<and> correct_shortest_paths fits_signed_64_bits n es source r"
proof -
  have correct: "\<exists>ns A r. solve_compacted_with residue_core=Some(ns,r) \<and>
    compact_graph n es source ns A \<and> correct_shortest_paths fits_signed_64_bits (length ns) A 0 r"
  proof (rule solve_compacted_with_correct[OF fits])
    fix N st to ids rst rto rids ef et w ord
    assume g: "scaling_graph N st to ids rst rto rids ef et w ord"
    interpret S: scaling_graph N st to ids rst rto rids ef et w ord by (rule g)
    assume reach: "\<And>v. v<N \<Longrightarrow> reachable S.W 0 v"
    obtain h T where scan: "row_certificate (Suc(bits N)) (Suc(bits N)) S.W=(h,T)"
      by (cases "row_certificate (Suc(bits N)) (Suc(bits N)) S.W")
    interpret R: residue_execution N st to ids rst rto rids ef et w ord T
      by (rule residue_execution.intro[OF g], rule residue_execution_axioms.intro, rule reach)
    have saved: "h=R.H.G.saved" using row_certificate_exact(2)[OF order_refl scan] by (simp only: R.H.G.saved_def)
    show "\<exists>r. residue_core N st to ids rst rto rids ef et w ord=Some r \<and>
       correct_shortest_paths fits_signed_64_bits N S.W 0 r"
      by (simp only: residue_core_def Let_def scan prod.case saved R.solve_at_saved R.solve_correct)
  qed
  then obtain ns A r where run: "solve_compacted_with residue_core=Some(ns,r)"
    and rep: "compact_graph n es source ns A" and ok: "correct_shortest_paths fits_signed_64_bits (length ns) A 0 r" by blast
  interpret G: compact_graph n es source ns A by (rule rep)
  show ?thesis using G.restore_correct[OF ok] by (simp add: residue_solve_def run)
qed
end

definition residue_sssp where
  "residue_sssp n es src = (if src<n \<and> Suc(length es)<2^62 \<and>
     list_all (\<lambda>(u,v,w). u<n \<and> v<n \<and> fits_signed_64_bits w) es
    then input_graph.residue_solve n es src else None)"

theorem residue_sssp_correct:
  "(\<exists>r. residue_sssp n es src=Some r) \<longleftrightarrow> valid_input_graph n es \<and> src<n \<and> Suc(length es)<2^62"
  "residue_sssp n es src=Some r \<Longrightarrow> correct_shortest_paths fits_signed_64_bits n es src r"
proof -
  have check: "list_all (\<lambda>(u,v,w). u<n \<and> v<n \<and> fits_signed_64_bits w) es = valid_input_graph n es"
    by (simp add: list_all_iff valid_input_graph_def)
  have valid: "\<exists>r. input_graph.residue_solve n es src=Some r \<and> correct_shortest_paths fits_signed_64_bits n es src r"
     if "valid_input_graph n es" "src<n" "Suc(length es)<2^62"
  proof -
    interpret G: input_graph n es src by unfold_locales (fact that)+
    show ?thesis by (rule G.residue_solve_correct[OF G.input_fits[OF that(3)]])
  qed
  have eq: "residue_sssp n es src = (if src<n \<and> Suc(length es)<2^62 \<and> valid_input_graph n es
      then input_graph.residue_solve n es src else None)"
    by (simp only: residue_sssp_def check)
  let ?ok = "src<n \<and> Suc(length es)<2^62 \<and> valid_input_graph n es"
  have answer: "\<exists>r. residue_sssp n es src=Some r \<and> correct_shortest_paths fits_signed_64_bits n es src r" if ok: ?ok
  proof -
    from ok have a: "valid_input_graph n es" "src<n" "Suc(length es)<2^62" by blast+
    show ?thesis using valid[OF a] by (simp only: eq if_P[OF ok])
  qed
  have fail: "residue_sssp n es src=None" if "\<not>?ok"
    by (simp only: eq if_not_P[OF that])
  show "(\<exists>r. residue_sssp n es src=Some r) \<longleftrightarrow> valid_input_graph n es \<and> src<n \<and> Suc(length es)<2^62"
    using answer fail by (cases ?ok; fastforce)
  show "residue_sssp n es src=Some r \<Longrightarrow> correct_shortest_paths fits_signed_64_bits n es src r"
    using answer fail by (cases ?ok; fastforce)
qed

text \<open>Emit the same function proved above. Compile it with arbitrary-precision
  integers and exercise termination, signed recovery beyond the API's output
  range, and transfer to the correction branch.\<close>
lemma direct_residue_examples:
  "direct_residue 3 [0,1,3,4] [1,0,2,1] [-1,1,-1,1]=Some [0,-1,-2]"
  "direct_residue 2 [0,1,1] [1] [2^90+1]=Some [0,2^90+1]"
  "direct_residue 1 [0,1] [0] [-1]=None"
  by eval+

end
