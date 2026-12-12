section \<open>From a computed modulus and restricted corrections to original distances\<close>
theory Adaptive_SSSP imports Dyadic_Certificate Word_Scaling Residue_Scaling begin

locale compact_integer_graph =
  fixes es :: "arc list" and n s W :: nat and w :: "nat \<Rightarrow> nat \<Rightarrow> int" and T :: "nat \<Rightarrow> int"
  assumes src: "s<n" and wpos: "0<W"
    and arcs: "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> u<n \<and> v<n \<and> z=w u v \<and> -int W\<le>z"
    and reach: "\<And>u. u<n \<Longrightarrow> reachable es s u"
begin

abbreviation "E \<equiv> {(u,v). (u,v,w u v)\<in>set es}"
abbreviation "H \<equiv> Suc(bits n)"
abbreviation "checks \<equiv> map (\<lambda>(u,v,z). z+T u-T v) es"
definition saved where "saved=fst(scan_bits H checks)"
abbreviation "g \<equiv> (2::int)^saved"
abbreviation "a \<equiv> (2::int)^(H-saved)"

lemma certified_bits: "saved\<le>H" "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> g dvd (z+T u-T v)"
proof -
  obtain h c where scan: "scan_bits H checks=(h,c)" by (cases "scan_bits H checks")
  have eq: "saved=h" by (simp add: saved_def scan)
  have all: "h\<le>H \<and> (\<forall>z\<in>set checks. (2::int)^h dvd z)" using scan_bits_spec[OF scan, THEN conjunct2, THEN spec, of h] by simp
  show "saved\<le>H" using all eq by simp
  fix u v z assume arc: "(u,v,z)\<in>set es"
  have "z+T u-T v \<in> set checks" using imageI[OF arc, of "\<lambda>(u,v,z). z+T u-T v"] by simp
  then show "g dvd (z+T u-T v)" using all eq by blast
qed

lemma residue_model: "residue_graph es n T a g"
proof
  show "\<forall>(u,v,z)\<in>set es. v<n" using arcs by force
  show "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> g dvd (z+T u-T v)" by (rule certified_bits)
  show "0 < a" "0 < g" by simp_all
  show "2*int n < a*g" by (rule retained_separation[OF certified_bits(1)])
qed

text \<open>Any choice of source walks suffices for the representatives.
  A directed spanning tree provides one such choice in linear time.\<close>
theorem maximal_walk_modulus:
  fixes j :: nat and tree :: "nat \<Rightarrow> arc list"
  assumes paths: "\<And>v. v<n \<Longrightarrow> is_arc_walk es s (tree v) v"
    and sums: "\<And>v. v<n \<Longrightarrow> T v=walk_weight(tree v)"
  shows "j \<le> saved \<longleftrightarrow> j\<le>H \<and> (\<forall>v xs ys. is_arc_walk es s xs v \<longrightarrow> is_arc_walk es s ys v
    \<longrightarrow> (2::int)^j dvd (walk_weight xs-walk_weight ys))"
proof
  assume j: "j \<le> saved"
  interpret R: residue_graph es n T "\<lambda>_.0" a g by (rule residue_model)
  have diff: "(2::int)^j dvd (walk_weight xs-walk_weight ys)" if x: "is_arc_walk es s xs v" and y: "is_arc_walk es s ys v" for xs ys v
  proof -
    have "g dvd (walk_weight xs-walk_weight ys)" using dvd_diff[OF R.walk_lattice[OF x] R.walk_lattice[OF y]] by simp
    then show ?thesis by (rule dvd_trans[OF le_imp_power_dvd[OF j]])
  qed
  show "j\<le>H \<and> (\<forall>v xs ys. is_arc_walk es s xs v \<longrightarrow> is_arc_walk es s ys v \<longrightarrow> (2::int)^j dvd (walk_weight xs-walk_weight ys))"
    using order_trans[OF j certified_bits(1)] diff by blast
next
  assume all: "j\<le>H \<and> (\<forall>v xs ys. is_arc_walk es s xs v \<longrightarrow> is_arc_walk es s ys v \<longrightarrow> (2::int)^j dvd (walk_weight xs-walk_weight ys))"
  have edge: "(2::int)^j dvd (z+T u-T v)" if e: "(u,v,z)\<in>set es" for u v z
  proof -
    have u: "u<n" and v: "v<n" using arcs[OF e] by blast+
    have snoc: "is_arc_walk es s (tree u@[(u,v,z)]) v" by (rule walk_snoc_arc[OF paths[OF u] e])
    have "(2::int)^j dvd (walk_weight(tree u@[(u,v,z)])-walk_weight(tree v))" using all snoc paths[OF v] by blast
    then show ?thesis by (simp only: weight_snoc sums[OF u] sums[OF v] add.commute)
  qed
  have valid: "\<forall>z\<in>set checks. (2::int)^j dvd z" using edge by (auto split: prod.splits)
  obtain h c where scan: "scan_bits H checks=(h,c)" by (cases "scan_bits H checks")
  show "j \<le> saved" using scan_bits_spec[OF scan, THEN conjunct2, THEN spec, of j] valid all by (simp add: saved_def scan)
qed

lemma tilted_nonnegative:
  assumes nz: "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> 0\<le>a*z+2+p u-p v"
    and mem_arc: "(u,v,z)\<in>set (map (residue_graph.tilt p a) es)"
  shows "0\<le>z"
proof -
  interpret R: residue_graph es n T p a g by (rule residue_model)
  from mem_arc[unfolded set_map] obtain e where eq: "(u,v,z)=R.tilt e" and mem: "e\<in>set es" by (rule imageE)
  obtain i j x where ex: "e=(i,j,x)" by (cases e)
  show ?thesis using nz[OF mem[unfolded ex]] eq by (simp add: ex R.tilt_def)
qed

theorem no_corrections:
  assumes small: "a * int W \<le> 2"
  shows "\<not>reachable_negative_cycle es s"
    "is_shortest_distance (map (residue_graph.tilt (\<lambda>_.0) a) es) s v D \<Longrightarrow>
     is_shortest_distance es s v (residue_graph.decode T (\<lambda>_.0) a g s v D)"
proof -
  interpret R: residue_graph es n T "\<lambda>_.0" a g by (rule residue_model)
  have nz: "0\<le>a*z+2+0-0" if "(u,v,z)\<in>set es" for u v z
  proof -
    have le: "-int W\<le>z" using arcs[OF that] by blast
    from mult_left_mono[OF le, of a] small show ?thesis by simp
  qed
  have f: "\<And>u v z. (u,v,z)\<in>set R.rs \<Longrightarrow> 0\<le>z" by (rule tilted_nonnegative[OF nz])
  show "\<not>reachable_negative_cycle es s" by (rule R.original_cycles[OF f src])
  show "is_shortest_distance R.rs s v D \<Longrightarrow> is_shortest_distance es s v (R.decode s v D)" by (rule R.residue_distance[OF f src])
qed

context fixes correct :: "(nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> int) option \<times> nat call"
  assumes success: "\<And>c p t. correct c=(Some p,t) \<Longrightarrow> feasible E c {..<n} p"
    and complete: "\<And>c. restricted E c \<Longrightarrow> (\<And>u v. (u,v)\<in>E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(correct c)\<noteq>None"
begin

interpretation S: word_scaling "{..<n}" E w W saved correct
proof
  show "finite {..<n}" by simp
  show "E\<subseteq>{..<n}\<times>{..<n}" using arcs by fastforce
  show "saved \<le> Suc(bits(card {..<n}))" using certified_bits(1) by simp
  show "0<card {..<n}" using src by simp
  show "0<W" by (rule wpos)
  show "-int W\<le>w u v" if "(u,v)\<in>E" for u v using arcs[of u v "w u v"] that by simp
  show "\<And>c p t. correct c=(Some p,t) \<Longrightarrow> feasible E c {..<n} p" by (rule success)
  show "\<And>c. restricted E c \<Longrightarrow> (\<And>u v. (u,v)\<in>E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(correct c)\<noteq>None" by (rule complete)
qed

abbreviation "scaled_answer \<equiv> S.run (bits W+(H-saved)) (\<lambda>_. 0)"
definition result where "result = (if \<forall>(u,v,z)\<in>set es. 0\<le>a*z+2 then (Some (\<lambda>_. 0),[]) else scaled_answer)"

lemma vertex_walk:
  assumes "Correctness.walk E C"
  shows "\<exists>xs. is_arc_walk es (hd C) xs (last C) \<and> Correctness.cost (\<lambda>u v. w u v*a) C = a*walk_weight xs"
using assms proof (induction C rule: induct_list012)
  case 1 then show ?case by (simp add: Correctness.walk_def)
next
  case (2 x) then show ?case by (intro exI[of _ "[]"]) (simp add: walk_weight_def)
next
  case (3 x y zs)
  have arc: "(x,y,w x y)\<in>set es" and tail: "Correctness.walk E (y#zs)" using "3.prems"
    by (auto simp: Correctness.walk_def)
  obtain xs where old: "is_arc_walk es y xs (last (y#zs))" "Correctness.cost (\<lambda>u v. w u v*a) (y#zs)=a*walk_weight xs"
    using "3.IH"(2)[OF tail] by auto
  show ?case using old arc by (intro exI[of _ "(x,y,w x y)#xs"]) (simp add: weight_Cons algebra_simps)
qed

lemma clean: "S.good_cycles" if "\<not>reachable_negative_cycle es s"
proof (unfold S.good_cycles_def, simp only: card_lessThan, intro allI impI)
  fix C assume walk: "Correctness.walk E C" and len: "2\<le>length C" and close: "hd C=last C"
  have inc: "E\<subseteq>{..<n}\<times>{..<n}" using arcs by auto
  have all: "set C\<subseteq>{..<n}" by (rule walk_set_E[OF walk len inc])
  have ne: "C\<noteq>[]" using len by auto
  have "hd C<n" using all hd_in_set[OF ne] by auto
  obtain xs where xs: "is_arc_walk es (hd C) xs (last C)" "Correctness.cost (\<lambda>u v. w u v*a) C=a*walk_weight xs"
    using vertex_walk[OF walk] by blast
  have "0\<le>walk_weight xs" using reach[OF \<open>hd C<n\<close>] xs(1) close that unfolding reachable_negative_cycle_def by force
  then show "0\<le>Correctness.cost (\<lambda>u v. w u v*a) C" using xs(2) by simp
qed

lemma result_spec: "case fst result of None \<Rightarrow> reachable_negative_cycle es s | Some p \<Rightarrow> S.red 0 p"
proof -
  have direct: "S.red 0 (\<lambda>_.0)" if "\<forall>(u,v,z)\<in>set es. 0\<le>a*z+2"
    using that by (auto simp: S.red_def mult.commute)
  note run=S.run_spec[OF S.first_scale, simplified card_lessThan]
  show ?thesis using run clean direct
    by (auto simp only: result_def fst_conv split: if_splits option.splits)
qed

lemma final_lengths:
  assumes got: "fst result=Some p"
    and arc: "(u,v,z)\<in>set (map (residue_graph.tilt p a) es)"
  shows "0\<le>z"
proof -
  interpret R: residue_graph es n T p a g by (rule residue_model)
  have red: "S.red 0 p" using result_spec got by simp
  have f: "0\<le>z" if "(u,v,z)\<in>set R.rs" for u v z
  proof (rule tilted_nonnegative[OF _ that])
    fix i j x assume arc: "(i,j,x)\<in>set es"
    have eq: "x=w i j" using arcs[OF arc] by blast
    have "(i,j)\<in>E" using arc eq by simp
    then show "0\<le>a*x+2+p i-p j" using red eq by (auto simp: S.red_def mult.commute)
  qed
  show ?thesis by (rule f[OF arc])
qed

text \<open>The final nonnegative SSSP may be any correct implementation. The
  first conclusion also covers an early failure of the correction loop.\<close>
theorem original_distances:
  "fst result=None \<Longrightarrow> reachable_negative_cycle es s"
  "fst result=Some p \<Longrightarrow> \<not>reachable_negative_cycle es s \<and>
    (\<forall>v. reachable (map (residue_graph.tilt p a) es) s v \<longleftrightarrow> reachable es s v) \<and>
    (\<forall>v D. is_shortest_distance (map (residue_graph.tilt p a) es) s v D \<longrightarrow>
       is_shortest_distance es s v (residue_graph.decode T p a g s v D))"
proof -
  show "fst result=None \<Longrightarrow> reachable_negative_cycle es s" using result_spec by auto
  assume got: "fst result=Some p"
  interpret R: residue_graph es n T p a g by (rule residue_model)
  have nonneg: "\<And>u v z. (u,v,z)\<in>set R.rs \<Longrightarrow> 0\<le>z" by (rule final_lengths[OF got])
  have reach_iff: "reachable R.rs s v \<longleftrightarrow> reachable es s v" for v
  proof
    assume "reachable R.rs s v"
    then obtain ys where ys: "is_arc_walk R.rs s ys v" unfolding reachable_def by blast
    obtain xs where "is_arc_walk es s xs v" by (rule R.lift_back[OF ys])
    then show "reachable es s v" unfolding reachable_def by blast
  next
    assume "reachable es s v"
    then obtain xs where xs: "is_arc_walk es s xs v" unfolding reachable_def by blast
    show "reachable R.rs s v" unfolding reachable_def by (rule exI, rule R.forward[OF xs, THEN conjunct1])
  qed
  have ok: "\<not>reachable_negative_cycle es s" by (rule R.original_cycles; (fact nonneg | fact src))
  have dist: "is_shortest_distance es s v (R.decode s v D)" if d: "is_shortest_distance R.rs s v D" for v D
    by (rule R.residue_distance; (fact nonneg | fact src | fact d))
  show "\<not>reachable_negative_cycle es s \<and> (\<forall>v. reachable R.rs s v \<longleftrightarrow> reachable es s v) \<and>
      (\<forall>v D. is_shortest_distance R.rs s v D \<longrightarrow> is_shortest_distance es s v (R.decode s v D))"
    using ok reach_iff dist by blast
qed
end
end
end
