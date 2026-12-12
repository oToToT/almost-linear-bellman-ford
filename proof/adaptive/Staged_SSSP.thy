section \<open>Endpoint-residue distances with the staged correction solver\<close>
theory Staged_SSSP imports Word_Regions "Mikan_Residue.Residue_Scan" begin

text \<open>The scaling proof records one root per attempted correction. The executable
  result depends only on the price component. The recursive work is computed
  separately by the stage plans on the same pieces and scale costs.\<close>

context word_rows
begin

abbreviation "tagged c \<equiv> (correct c,Call V (4*N) [])"

lemma public_edges:
  assumes arcs: "\<And>x y z. (x,y,z)\<in>set(arcs N (st True) (to True) raw) \<Longrightarrow> z=w x y"
  shows "edges={(x,y). (x,y,w x y)\<in>set(arcs N (st True) (to True) raw)}"
proof (intro set_eqI, clarify)
  fix x y
  show "((x,y)\<in>edges)=((x,y)\<in>{(x,y). (x,y,w x y)\<in>set(arcs N (st True) (to True) raw)})"
  proof
    assume e: "(x,y)\<in>edges"
    obtain i where i: "i\<in>set(out_edges(st True) x)" "to True!i=y" using find_arc(3)[OF e, of True, simplified] by blast
    have a: "(x,y,raw!i)\<in>set(arcs N (st True) (to True) raw)" unfolding in_arcs using i find_arc(1)[OF e] by blast
    then show "(x,y)\<in>{(x,y). (x,y,w x y)\<in>set(arcs N (st True) (to True) raw)}" using arcs[OF a] by simp
  next
    assume "(x,y)\<in>{(x,y). (x,y,w x y)\<in>set(arcs N (st True) (to True) raw)}"
    then obtain e where m: "x<N" "e\<in>set(out_edges(st True) x)" "y=to True!e" unfolding in_arcs by blast
    show "(x,y)\<in>edges" using entry(2)[OF m(1,2)] by (simp add: m)
  qed
qed

end

locale staged_sssp = word_rows N st to eid ef et +
  H: residue_csr N W "st True" "to True" raw w T
  for N st to eid ef et W raw w T
begin

lemma E: "edges=H.G.E" by (rule public_edges) (use H.G.arcs in blast)

lemma sound: "tagged c=(Some p,t) \<Longrightarrow> feasible H.G.E c V p"
  using oracle_sound by (simp add: E)
lemma complete: "restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v)\<in>H.G.E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(tagged c)\<noteq>None"
  using oracle_complete by (simp add: E)

text \<open>The staged and band solvers provide different corrections. Once a
  correction is sound and complete, both use the same scaling loop and
  heap pass to return unbounded shortest distances.\<close>

definition solve_with_correction where
  "solve_with_correction correction =
     (case fst (H.G.result correction) of
        None \<Rightarrow> Some Negative_Cycle
      | Some prices \<Rightarrow> map_option (Distances o map Some) (H.finish_heap prices))"

lemma solve_with_correction_correct:
  assumes success: "\<And>c p t. correction c = (Some p,t) \<Longrightarrow> feasible H.G.E c V p"
      and progress: "\<And>c. restricted H.G.E c \<Longrightarrow>
        (\<And>u v. (u,v) \<in> H.G.E \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> fst (correction c) \<noteq> None"
  shows "\<exists>r. solve_with_correction correction = Some r \<and> correct_unbounded_shortest_paths N H.input 0 r"
proof (cases "fst (H.G.result correction)")
  case None
  have "reachable_negative_cycle H.input 0"
    by (rule H.G.original_distances(1)[OF success progress None])
  with None show ?thesis by (simp add: solve_with_correction_def correct_shortest_paths_def)
next
  case (Some prices)
  have nonnegative: "0 \<le> z"
    if edge: "(u,v,z) \<in> set (map (residue_graph.tilt prices H.G.a) H.input)" for u v z
    by (rule H.G.final_lengths[OF success progress Some edge])
  obtain distances where
    "H.finish_heap prices = Some distances" "length distances = N"
    "\<not> reachable_negative_cycle H.input 0"
    "\<And>v. v < N \<Longrightarrow> is_shortest_distance H.input 0 v (distances ! v)"
    by (rule H.finish_heap_exact[OF nonnegative]; blast)
  with Some show ?thesis
    by (simp add: solve_with_correction_def correct_shortest_paths_def correct_distance_label_def)
qed

definition answer where "answer = solve_with_correction tagged"

theorem staged_sssp_correct:
  "\<exists>r. answer = Some r \<and> correct_unbounded_shortest_paths N H.input 0 r"
  unfolding answer_def by (rule solve_with_correction_correct[OF sound complete])

end
end
