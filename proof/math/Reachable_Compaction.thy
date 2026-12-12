section \<open>Returning distances in the original vertex numbering\<close>
theory Reachable_Compaction
  imports Compact_Solver
begin

text \<open>Vertex 0 in the compact graph names the source. DFS collects the reachable
  names, and edge construction retains the minimum weight for each ordered pair. The
  two edge conditions below suffice even with parallel edges and self-loops.\<close>

locale compact_graph =
  fixes n :: nat and A :: "arc list" and source :: nat and names :: "nat list" and C :: "arc list"
  assumes original: "valid_input_graph n A" and source: "source < n"
    and names: "distinct names" "names \<noteq> []" "names ! 0 = source"
    and live: "\<And>i. i < length names \<Longrightarrow> reachable A source (names ! i)"
    and lift_edge: "\<And>i j w. (i,j,w) \<in> set C \<Longrightarrow>
             i < length names \<and> j < length names \<and> (names ! i,names ! j,w) \<in> set A"
    and min_edge: "\<And>i v w. i < length names \<Longrightarrow> (names ! i,v,w) \<in> set A \<Longrightarrow>
             \<exists>j w'. (i,j,w') \<in> set C \<and> names ! j = v \<and> w' \<le> w"
begin

abbreviation "N \<equiv> length names"

lemma lift_walk:
  assumes "is_arc_walk C i p j"
  shows "\<exists>q. is_arc_walk A (names ! i) q (names ! j) \<and> walk_weight q = walk_weight p"
  using assms
proof (induction p arbitrary: i)
  case Nil then show ?case by (auto intro!: exI[of _ "[]"])
next
  case (Cons e p)
  obtain u v w where e: "e = (u,v,w)" by (cases e)
  have step: "(i,v,w) \<in> set C" "is_arc_walk C v p j" "u = i" using Cons.prems by (auto simp: e)
  obtain q where q: "is_arc_walk A (names ! v) q (names ! j)" "walk_weight q = walk_weight p"
    using Cons.IH[OF step(2)] by blast
  show ?case using q lift_edge[OF step(1)] step(3)
    by (intro exI[of _ "(names ! i,names ! v,w) # q"]) (simp add: e weight_Cons)
qed

lemma lower_walk:
  assumes "is_arc_walk A x p y" "x = names ! i" "i < N"
  shows "\<exists>j q. j < N \<and> names ! j = y \<and> is_arc_walk C i q j \<and> walk_weight q \<le> walk_weight p"
  using assms
proof (induction p arbitrary: i x)
  case Nil then show ?case by (intro exI[of _ i] exI[of _ "[]"]) simp
next
  case (Cons e p)
  obtain a v w where e: "e = (a,v,w)" by (cases e)
  have step: "(names ! i,v,w) \<in> set A" "is_arc_walk A v p y" using Cons.prems by (auto simp: e)
  obtain k w' where h: "(i,k,w') \<in> set C" "names ! k = v" "w' \<le> w"
    using min_edge[OF Cons.prems(3) step(1)] by blast
  have k: "k < N" using lift_edge[OF h(1)] by simp
  obtain j q where q: "j < N" "names ! j = y" "is_arc_walk C k q j" "walk_weight q \<le> walk_weight p"
    using Cons.IH[OF step(2) h(2)[symmetric] k] by blast
  show ?case using q h by (intro exI[of _ j] exI[of _ "(i,k,w') # q"]) (auto simp: e weight_Cons)
qed

lemma name_unique: "i < N \<Longrightarrow> j < N \<Longrightarrow> names ! i = names ! j \<Longrightarrow> i = j"
  using names(1) by (simp add: nth_eq_iff_index_eq)

lemma reach_name:
  assumes "reachable A source v"
  shows "\<exists>j<N. names ! j = v \<and> reachable C 0 j"
proof -
  obtain p where p: "is_arc_walk A source p v" using assms unfolding reachable_def by blast
  have z: "0 < N" using names(2) by simp
  show ?thesis using lower_walk[OF p names(3)[symmetric] z] unfolding reachable_def by blast
qed

lemma all_compact_reachable: "i < N \<Longrightarrow> reachable C 0 i"
  using reach_name live name_unique by metis

lemma cycle_iff: "reachable_negative_cycle C 0 \<longleftrightarrow> reachable_negative_cycle A source"
proof
  assume "reachable_negative_cycle C 0"
  then obtain i p q where pq: "is_arc_walk C 0 p i" "is_arc_walk C i q i" "walk_weight q < 0"
    unfolding reachable_negative_cycle_def reachable_def by blast
  show "reachable_negative_cycle A source" using lift_walk[OF pq(1)] lift_walk[OF pq(2)] pq(3)
    unfolding reachable_negative_cycle_def reachable_def names(3) by fastforce
next
  assume "reachable_negative_cycle A source"
  then obtain v q where r: "reachable A source v" "is_arc_walk A v q v" "walk_weight q < 0"
    unfolding reachable_negative_cycle_def by blast
  obtain i where i: "i < N" "names ! i = v" "reachable C 0 i" using reach_name[OF r(1)] by blast
  obtain j q' where j: "j < N" "names ! j = v" "is_arc_walk C i q' j" "walk_weight q' \<le> walk_weight q"
    using lower_walk[OF r(2) i(2)[symmetric] i(1)] by blast
  have "j = i" by (rule name_unique[OF j(1) i(1)]) (simp add: i(2) j(2))
  then show "reachable_negative_cycle C 0" using i(3) j(3,4) r(3)
    unfolding reachable_negative_cycle_def by (auto intro: le_less_trans)
qed

lemma distance_lift:
  assumes i: "i < N" and d: "is_shortest_distance C 0 i d"
  shows "is_shortest_distance A source (names ! i) d"
proof -
  obtain p where p: "is_arc_walk C 0 p i" "walk_weight p = d" using d unfolding is_shortest_distance_def by blast
  have witness: "\<exists>q. is_arc_walk A source q (names ! i) \<and> walk_weight q = d"
    using lift_walk[OF p(1)] p(2) by (simp add: names(3))
  have low: "d \<le> walk_weight q" if q: "is_arc_walk A source q (names ! i)" for q
  proof -
    have zero: "0 < N" using i by linarith
    obtain j p' where j: "j < N" "names ! j = names ! i" "is_arc_walk C 0 p' j" "walk_weight p' \<le> walk_weight q"
      using lower_walk[OF q names(3)[symmetric] zero] by blast
    have "j = i" by (rule name_unique[OF j(1) i j(2)])
    then have "d \<le> walk_weight p'" using d j(3) unfolding is_shortest_distance_def by blast
    then show ?thesis using j(4) by linarith
  qed
  show ?thesis using witness low unfolding is_shortest_distance_def by blast
qed

definition restore :: "shortest_path_result \<Rightarrow> shortest_path_result" where
  "restore r = (case r of Distances ds \<Rightarrow>
     Distances (map (\<lambda>v. Option.bind (map_of (zip names [0..<N]) v) ((!) ds)) [0..<n])
    | Negative_Cycle \<Rightarrow> Negative_Cycle | Overflow \<Rightarrow> Overflow)"

theorem restore_correct:
  assumes res: "correct_shortest_paths fits_signed_64_bits N C 0 r"
  shows "correct_shortest_paths fits_signed_64_bits n A source (restore r)"
proof (cases r)
  case Negative_Cycle then show ?thesis using res cycle_iff by (simp add: restore_def correct_shortest_paths_def)
next
  case Overflow
  obtain v d where nc: "\<not> reachable_negative_cycle C 0" and
    d: "is_shortest_distance C 0 v d" "\<not> fits_signed_64_bits d" using res Overflow unfolding correct_shortest_paths_def by auto
  have wf: "valid_input_graph N C" using original lift_edge unfolding valid_input_graph_def by fastforce
  have v: "v < N" using d(1) names(2) walk_ends_in_graph[OF wf, of 0 _ v] unfolding is_shortest_distance_def by auto
  show ?thesis using nc cycle_iff distance_lift[OF v d(1)] d(2) Overflow by (auto simp: restore_def correct_shortest_paths_def)
next
  case (Distances ds)
  have nc: "\<not> reachable_negative_cycle C 0" and len: "length ds = N"
    and exact: "\<And>i. i < N \<Longrightarrow> correct_distance_label fits_signed_64_bits C 0 i (ds ! i)"
    using res Distances by (simp_all add: correct_shortest_paths_def)
  let ?lookup = "map_of (zip names [0..<N])"
  have point: "correct_distance_label fits_signed_64_bits A source v (Option.bind (?lookup v) ((!) ds))" for v
  proof (cases "v \<in> set names")
    case False
    then have absent: "?lookup v = None" by (auto simp: map_of_eq_None_iff set_zip)
    have unreachable: "\<not> reachable A source v" using False reach_name nth_mem by blast
    show ?thesis unfolding absent using unreachable by (simp add: correct_distance_label_def)
  next
    case True
    then obtain i where i: "i < N" "names ! i = v" by (auto simp: in_set_conv_nth)
    have look: "?lookup v = Some i" using map_of_zip_nth[of names "[0..<N]" i] names(1) i by simp
    obtain d where d: "ds ! i = Some d" "is_shortest_distance C 0 i d" "fits_signed_64_bits d"
      using exact[OF i(1)] all_compact_reachable[OF i(1)] by (cases "ds ! i") (auto simp: correct_distance_label_def)
    show ?thesis using look d distance_lift[OF i(1) d(2)] i(2) by (simp add: correct_distance_label_def)
  qed
  show ?thesis using nc cycle_iff point by (simp add: restore_def correct_shortest_paths_def Distances)
qed

end

context scaling_graph
begin

theorem solve_original_correct:
  assumes representation: "compact_graph n A source names W" and size: "length names = N"
  shows "\<exists>r. map_option (compact_graph.restore n names) compact_solve = Some r
             \<and> correct_shortest_paths fits_signed_64_bits n A source r"
proof -
  interpret C: compact_graph n A source names W by (rule representation)
  have reach: "\<And>i. i < N \<Longrightarrow> reachable W 0 i" using C.all_compact_reachable size by simp
  obtain r where r: "compact_solve = Some r" "correct_shortest_paths fits_signed_64_bits N W 0 r"
    using compact_solve_correct[OF reach] by blast
  have "correct_shortest_paths fits_signed_64_bits n A source (C.restore r)" using C.restore_correct r(2) size by simp
  then show ?thesis using r(1) by simp
qed

end

end
