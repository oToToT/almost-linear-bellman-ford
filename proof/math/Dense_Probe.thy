section \<open>The dense alternating scan\<close>
theory Dense_Probe
  imports Solver Probe_Sweep_Model
begin

context input_graph
begin

definition witnessed where
  "witnessed ds \<longleftrightarrow> length ds = n \<and> (\<exists>d\<le>0. ds ! source = Some d) \<and>
      (\<forall>v<n. \<forall>d. ds ! v = Some d \<longrightarrow> fits_signed_64_bits d \<and> (\<exists>p. is_arc_walk es source p v \<and> walk_weight p = d))"

lemma probe_relax_witness:
  assumes I: "witnessed ds" and mem: "e \<in> set es" and out: "probe_relax e ds = Some (ds',ch)"
  shows "witnessed ds'"
proof -
  obtain u v w where e: "e = (u,v,w)" by (cases e)
  have uv: "u < n" "v < n" using mem wf unfolding e valid_input_graph_def by fastforce+
  have update: "witnessed (ds[v := Some (a+w)])" if
    tail: "ds ! u = Some a" and fits: "fits_signed_64_bits (a+w)"
    and better: "(case ds ! v of None \<Rightarrow> True | Some old \<Rightarrow> a+w < old)" for a
  proof -
    obtain p where p: "is_arc_walk es source p u" "walk_weight p = a" using I uv(1) tail unfolding witnessed_def by blast
    have walk: "is_arc_walk es source (p@[e]) v" using walk_snoc_arc[OF p(1)] mem by (simp add: e)
    have cost: "walk_weight (p@[e]) = a+w" using p by (simp add: e walk_weight_def)
    obtain old where old: "ds ! source = Some old" "old \<le> 0" using I unfolding witnessed_def by blast
    have src: "\<exists>d\<le>0. ds[v := Some (a+w)] ! source = Some d"
      using old better valid uv I by (cases "v=source") (auto simp: witnessed_def nth_list_update)
    show ?thesis using I uv fits src walk cost
      unfolding witnessed_def by (auto simp: nth_list_update split: if_splits)
  qed
  show ?thesis using out I update unfolding probe_relax_def e
    by (auto simp: Let_def split: option.splits if_splits)
qed

lemma sweep_witness:
  "witnessed ds \<Longrightarrow> set xs \<subseteq> set es \<Longrightarrow> probe_sweep xs ds = Some (out,ch) \<Longrightarrow> witnessed out"
proof (induction xs arbitrary: ds ch)
  case Nil then show ?case by simp
next
  case (Cons e xs)
  obtain a b f where ab: "probe_relax e ds = Some (a,b)" "probe_sweep xs a = Some (out,f)"
    using Cons.prems(3) by (auto split: option.splits prod.splits)
  have "witnessed a" using probe_relax_witness[OF Cons.prems(1) _ ab(1)] Cons.prems(2) by simp
  then show ?case using Cons.IH ab(2) Cons.prems(2) by auto
qed

lemma probe_certificate:
  assumes I: "witnessed ds" and feasible: "\<And>e. e \<in> set es \<Longrightarrow> probe_feasible ds e"
  shows "correct_shortest_paths fits_signed_64_bits n es source (Distances ds)"
proof -
  have bound: "\<exists>b. ds ! v = Some b \<and> b \<le> a + walk_weight p"
    if "is_arc_walk es u p v" "ds ! u = Some a" for u p v a
    using that
  proof (induction p arbitrary: u a)
    case Nil then show ?case by (simp add: walk_weight_def)
  next
    case (Cons e p)
    obtain x y w where e: "e = (x,y,w)" by (cases e)
    have h: "(u,y,w) \<in> set es" "is_arc_walk es y p v" using Cons.prems(1) by (auto simp: e)
    obtain b where b: "ds ! y = Some b" "b \<le> a+w"
      using feasible[OF h(1)] Cons.prems(2) unfolding probe_feasible_def by auto
    obtain c where c: "ds ! v = Some c" "c \<le> b + walk_weight p" using Cons.IH[OF h(2) b(1)] by blast
    have "c \<le> a + walk_weight (e#p)" using b(2) c(2) by (simp add: e weight_Cons)
    then show ?case using c(1) by blast
  qed
  obtain a where a: "ds ! source = Some a" "a \<le> 0" using I unfolding witnessed_def by blast
  have nc: "\<not> reachable_negative_cycle es source"
  proof
    assume "reachable_negative_cycle es source"
    then obtain v p c where w: "is_arc_walk es source p v" "is_arc_walk es v c v" "walk_weight c < 0"
      unfolding reachable_negative_cycle_def reachable_def by blast
    obtain b where b: "ds ! v = Some b" using bound[OF w(1) a(1)] by blast
    show False using bound[OF w(2) b] b w(3) by auto
  qed
  have vertex: "correct_distance_label fits_signed_64_bits es source v (ds ! v)"
    if v: "v < n" for v
  proof (cases "ds ! v")
    case None then show ?thesis using bound[OF _ a(1), of _ v] unfolding correct_distance_label_def reachable_def by auto
  next
    case (Some d)
    have witness: "fits_signed_64_bits d" "\<exists>p. is_arc_walk es source p v \<and> walk_weight p = d"
      using I v Some unfolding witnessed_def by blast+
    have "d \<le> walk_weight p" if "is_arc_walk es source p v" for p
      using bound[OF that a(1)] Some a(2) by auto
    then show ?thesis using Some witness unfolding correct_distance_label_def is_shortest_distance_def by simp
  qed
  show ?thesis using nc I vertex by (simp add: witnessed_def correct_shortest_paths_def)
qed

lemma probe_passes_correct:
  "witnessed ds \<Longrightarrow> (\<forall>xs\<in>set xss. set xs = set es) \<Longrightarrow>
    probe_passes xss ds = Some r \<Longrightarrow> correct_shortest_paths fits_signed_64_bits n es source r"
proof (induction xss arbitrary: ds)
  case Nil then show ?case by simp
next
  case (Cons xs xss)
  obtain out ch where sw: "probe_sweep xs ds = Some (out,ch)"
    using Cons.prems(3) by (auto split: option.splits prod.splits)
  have eq: "set xs = set es" using Cons.prems(2) by simp
  have W: "witnessed out" by (rule sweep_witness[OF Cons.prems(1) _ sw]) (simp add: eq)
  show ?case
  proof (cases ch)
    case True then show ?thesis using Cons.IH[OF W] Cons.prems sw by simp
  next
    case False
    have "out = ds \<and> (\<forall>e\<in>set es. probe_feasible ds e)" using probe_unchanged[of xs ds out] sw False eq by simp
    then show ?thesis using probe_certificate[OF Cons.prems(1)] Cons.prems(3) sw False by auto
  qed
qed

definition dense_solve where
  "dense_solve = (case dense_attempt n es source of None \<Rightarrow> solve | Some r \<Rightarrow> Some r)"

lemma dense_attempt_sound:
  assumes "dense_attempt n es source = Some r"
  shows "correct_shortest_paths fits_signed_64_bits n es source r"
proof -
  let ?ds = "(replicate n None)[source := Some (0::int)]"
  have W: "witnessed ?ds" using valid
    by (auto simp: witnessed_def nth_list_update fits_signed_64_bits_def
             intro!: exI[of _ "[]"] simp: walk_weight_def)
  have certified: "correct_shortest_paths fits_signed_64_bits n es source r" if "probe_passes [es,rev es,es] ?ds = Some r" for r
    by (rule probe_passes_correct[OF W _ that]) simp
  show ?thesis using assms certified unfolding dense_attempt_def by (auto split: if_splits)
qed

theorem dense_solve_correct:
  assumes compact_fits
  shows "\<exists>r. dense_solve = Some r \<and> correct_shortest_paths fits_signed_64_bits n es source r"
  using dense_attempt_sound solve_correct[OF assms] by (auto simp: dense_solve_def split: option.splits)

end
end
