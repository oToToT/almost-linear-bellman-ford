section \<open>Linear time on arcs in topological order\<close>
theory Ordered_Probe imports "Mikan_Math.Dense_Probe" begin

text \<open>When a tail is visited, all arcs entering it have already
  appeared in the stream. A topological order grouped by tail has this
  property; parallel arcs and arbitrary vertex identifiers are allowed.\<close>

fun sweep_ordered :: "arc list \<Rightarrow> bool" where
  "sweep_ordered [] = True"
| "sweep_ordered ((u,v,w)#xs) = (v\<noteq>u \<and> (\<forall>(a,b,z)\<in>set xs. b\<noteq>u) \<and> sweep_ordered xs)"

lemma relax_establishes:
  assumes "probe_relax (u,v,w) ds=Some (ds',ch)" "u\<noteq>v" "v<length ds"
  shows "probe_feasible ds' (u,v,w)"
  using assms by (auto simp: probe_relax_def probe_feasible_def Let_def nth_list_update
       split: option.splits if_splits)

lemma relax_preserves_earlier:
  assumes "probe_relax (a,b,z) ds=Some (ds',ch)" "b\<noteq>u" "b<length ds" "probe_feasible ds (u,v,w)"
  shows "probe_feasible ds' (u,v,w)"
  using assms by (auto simp: probe_relax_def probe_feasible_def Let_def nth_list_update
       split: option.splits if_splits; fastforce)

locale ordered_scan_input = input_graph +
  assumes sums_fit: "\<And>p v. is_arc_walk es source p v \<Longrightarrow> fits_signed_64_bits (walk_weight p)"
begin

lemma safe_relax:
  assumes W: "witnessed ds" and edge: "(u,v,w)\<in>set es"
  shows "\<exists>ds' ch. probe_relax (u,v,w) ds=Some (ds',ch)"
proof -
  have u: "u<n" using edge wf unfolding valid_input_graph_def by fastforce
  have fit: "fits_signed_64_bits (a+w)" if tail: "ds!u=Some a" for a
  proof -
    obtain p where p: "is_arc_walk es source p u" "walk_weight p=a" using W u tail unfolding witnessed_def by blast
    have walk: "is_arc_walk es source (p@[(u,v,w)]) v" by (rule walk_snoc_arc[OF p(1) edge])
    show ?thesis using sums_fit[OF walk] p(2) by (simp add: walk_weight_def)
  qed
  show ?thesis by (cases "ds!u") (auto simp: probe_relax_def Let_def fit split: if_splits)
qed

lemma sweep_preserves_earlier:
  assumes W: "witnessed ds" and sub: "set xs\<subseteq>set es" and run: "probe_sweep xs ds=Some(out,ch)"
    and before: "\<forall>(a,b,z)\<in>set xs. b\<noteq>u" and fe: "probe_feasible ds (u,v,w)"
  shows "probe_feasible out (u,v,w)"
  using assms
proof (induction xs arbitrary: ds ch)
  case Nil then show ?case by simp
next
  case (Cons e xs)
  obtain a b z where e: "e=(a,b,z)" by (cases e)
  have edge: "e\<in>set es" using Cons.prems by simp
  have b: "b<length ds" using edge wf Cons.prems(1) by (auto simp: e valid_input_graph_def witnessed_def)
  obtain ds' f g where steps: "probe_relax e ds=Some(ds',f)" "probe_sweep xs ds'=Some(out,g)"
    using Cons.prems(3) by (auto split: option.splits prod.splits)
  have fe': "probe_feasible ds' (u,v,w)" by (rule relax_preserves_earlier[OF steps(1)[unfolded e] _ b Cons.prems(5)])
    (use Cons.prems(4) in \<open>simp add: e\<close>)
  have W': "witnessed ds'" by (rule probe_relax_witness[OF Cons.prems(1) edge steps(1)])
  show ?case by (rule Cons.IH[OF W' _ steps(2) _ fe']) (use Cons.prems in auto)
qed

lemma forward_feasible:
  assumes W: "witnessed ds" and sub: "set xs\<subseteq>set es" and order: "sweep_ordered xs"
  shows "\<exists>out ch. probe_sweep xs ds=Some(out,ch) \<and> (\<forall>e\<in>set xs. probe_feasible out e)"
  using assms
proof (induction xs arbitrary: ds)
  case Nil show ?case by (intro exI[of _ ds] exI[of _ False]) simp
next
  case (Cons e xs)
  obtain u v w where e: "e=(u,v,w)" by (cases e)
  have edge: "e\<in>set es" and sub: "set xs\<subseteq>set es" using Cons.prems(2) by auto
  have v: "v<length ds" using edge wf Cons.prems(1) by (auto simp: e valid_input_graph_def witnessed_def)
  have order: "u\<noteq>v" "\<forall>(a,b,z)\<in>set xs. b\<noteq>u" "sweep_ordered xs" using Cons.prems(3) by (auto simp: e)
  obtain ds' ch where step: "probe_relax e ds=Some(ds',ch)" using safe_relax[OF Cons.prems(1) edge[unfolded e]] unfolding e by blast
  have fe: "probe_feasible ds' (u,v,w)" by (rule relax_establishes[OF step[unfolded e] order(1) v])
  have W': "witnessed ds'" by (rule probe_relax_witness[OF Cons.prems(1) edge step])
  obtain out f where run: "probe_sweep xs ds'=Some(out,f)" and rest: "\<forall>a\<in>set xs. probe_feasible out a"
    using Cons.IH[OF W' sub order(3)] by blast
  have keep: "probe_feasible out (u,v,w)" by (rule sweep_preserves_earlier[OF W' sub run order(2) fe])
  show ?case using step run rest keep by (simp add: e)
qed

lemma feasible_sweep_stops:
  assumes W: "witnessed ds" and sub: "set xs\<subseteq>set es" and fe: "\<forall>e\<in>set xs. probe_feasible ds e"
  shows "probe_sweep xs ds=Some(ds,False)"
  using sub fe
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons e xs)
  obtain u v w where e: "e=(u,v,w)" by (cases e)
  have edge: "e\<in>set es" using Cons.prems by simp
  have step: "probe_relax e ds=Some(ds,False)" using safe_relax[OF W edge[unfolded e]] Cons.prems(2)
    by (auto simp: e probe_relax_def probe_feasible_def Let_def split: option.splits if_splits)
  show ?case using Cons.IH Cons.prems by (simp add: step)
qed

theorem ordered_probe_finishes:
  assumes order: "sweep_ordered es" and size: "n\<le>length es+1"
  shows "dense_attempt n es source \<noteq> None"
proof -
  let ?ds = "(replicate n None)[source:=Some (0::int)]"
  have W: "witnessed ?ds" using valid
    by (auto simp: witnessed_def nth_list_update fits_signed_64_bits_def
      intro!: exI[of _ "[]"] simp: walk_weight_def)
  obtain out ch where run: "probe_sweep es ?ds=Some(out,ch)" and fe: "\<forall>e\<in>set es. probe_feasible out e"
    using forward_feasible[OF W subset_refl order] by blast
  have W': "witnessed out" by (rule sweep_witness[OF W subset_refl run])
  have checked: "probe_sweep (rev es) out=Some(out,False)" by (rule feasible_sweep_stops[OF W']) (use fe in auto)
  show ?thesis using size by (simp add: dense_attempt_def run checked)
qed

end

end
