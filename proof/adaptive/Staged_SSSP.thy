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

definition answer where "answer=(case fst(compact_integer_graph.result H.input N W w T tagged) of
    None \<Rightarrow> Some Negative_Cycle | Some p \<Rightarrow> map_option (Distances o map Some) (H.finish_heap p))"

text \<open>Outputs here are mathematical integers of either sign. They can exceed
  every fixed machine range. The public fixed-width interface performs a
  separate narrowing check.\<close>
theorem staged_sssp_correct:
  obtains r where "answer=Some r"
    "(case r of Negative_Cycle \<Rightarrow> reachable_negative_cycle H.input 0 | Overflow \<Rightarrow> False
      | Distances ds \<Rightarrow> \<not>reachable_negative_cycle H.input 0 \<and> length ds=N \<and>
       (\<forall>v<N. \<exists>x. ds!v=Some x \<and> is_distance H.input 0 v x))"
proof -
  let ?run="compact_integer_graph.result H.input N W w T tagged"
  show thesis
  proof (cases "fst ?run")
    case None
    have "reachable_negative_cycle H.input 0"
      by (rule H.G.original_distances(1)[where correct=tagged]; (rule sound | rule complete | fact None | assumption)+)
    then show thesis using None by (intro that[of Negative_Cycle]) (simp_all add: answer_def)
  next
    case (Some p)
    have nz: "0\<le>z" if edge: "(u,v,z)\<in>set(map (residue_graph.tilt p H.G.a) H.input)" for u v z
      by (rule H.G.final_lengths[where correct=tagged]; (rule sound | rule complete | fact Some | fact edge | assumption)+)
    obtain xs where res: "H.finish_heap p=Some xs" "length xs=N" "\<not>reachable_negative_cycle H.input 0"
       "\<And>v. v<N \<Longrightarrow> is_distance H.input 0 v (xs!v)" by (rule H.finish_heap_exact[OF nz]; blast)
    show thesis by (rule that[of "Distances(map Some xs)"]) (use res in \<open>simp_all add: answer_def Some\<close>)
  qed
qed

end
end
