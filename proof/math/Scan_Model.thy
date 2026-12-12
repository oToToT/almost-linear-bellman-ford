theory Scan_Model
  imports "Mikan_Spec.SSSP_Spec"
begin

text \<open>
  A graph in compressed sparse rows: the edges of vertex \<open>u\<close> are \<open>[st ! u, st ! (u + 1))\<close>,
  with heads \<open>to\<close> and weights \<open>w\<close>. This is the compacted graph of \<open>src/mikan.cpp\<close>, whose out-edges of a vertex are consecutive edge ids.
\<close>

definition csr :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool" where
  "csr n st to w \<longleftrightarrow> length st = Suc n \<and> st ! 0 = 0 \<and> sorted st \<and> st ! n = length to
     \<and> length w = length to \<and> (\<forall>e<length to. to ! e < n)"

definition out_edges :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "out_edges st u = [st ! u..<st ! Suc u]"

definition arcs :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> arc list" where
  "arcs n st to w = concat (map (\<lambda>u. map (\<lambda>e. (u, to ! e, w ! e)) (out_edges st u)) [0..<n])"

lemma in_arcs:
  "(a, b, c) \<in> set (arcs n st to w) \<longleftrightarrow> (\<exists>e. a < n \<and> e \<in> set (out_edges st a) \<and> b = to ! e \<and> c = w ! e)"
  unfolding arcs_def by auto

text \<open>
  The scan. Vertices are visited in \<open>ord\<close>; a reached vertex relaxes its
  out-edges, overwriting a head that is unreached or worse. Labels are exact integers here;
  the implementation bounds them to stay within 128 bits.
\<close>

type_synonym scan_state = "int list \<times> bool list"

definition relax_edge :: "nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> scan_state \<Rightarrow> scan_state" where
  "relax_edge to w u e = (\<lambda>(lab, fin).
     let v = to ! e; val = lab ! u + w ! e in
     if \<not> fin ! v \<or> val < lab ! v then (lab[v := val], fin[v := True]) else (lab, fin))"

definition relax_vertex :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> scan_state \<Rightarrow> scan_state" where
  "relax_vertex st to w u s = fold (relax_edge to w u) (out_edges st u) s"

definition visit :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> scan_state \<Rightarrow> scan_state" where
  "visit st to w u s = (if snd s ! u then relax_vertex st to w u s else s)"

definition scan_state0 :: "nat \<Rightarrow> scan_state" where
  "scan_state0 n = (replicate n 0, (replicate n False)[0 := True])"

definition scan_run :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> scan_state" where
  "scan_run n st to w ord = fold (visit st to w) ord (scan_state0 n)"

text \<open>The check after the scan: every head is reached and every edge is satisfied.\<close>

definition edge_ok :: "nat list \<Rightarrow> int list \<Rightarrow> scan_state \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "edge_ok to w s u e \<longleftrightarrow> snd s ! (to ! e) \<and> fst s ! (to ! e) \<le> fst s ! u + w ! e"

definition scan_ok :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> scan_state \<Rightarrow> bool" where
  "scan_ok n st to w s \<longleftrightarrow> (\<forall>u<n. \<forall>e\<in>set (out_edges st u). edge_ok to w s u e)"

section \<open>Correctness\<close>

text \<open>
  Every reached label is the weight of a walk from vertex 0, and vertex 0 never rises above 0.
  A passing check makes the labels feasible, so they are below every walk as well.
\<close>

definition scan_inv :: "nat \<Rightarrow> arc list \<Rightarrow> scan_state \<Rightarrow> bool" where
  "scan_inv n A s \<longleftrightarrow> length (fst s) = n \<and> length (snd s) = n \<and> snd s ! 0 \<and> fst s ! 0 \<le> 0
     \<and> (\<forall>v<n. snd s ! v \<longrightarrow> (\<exists>p. is_arc_walk A 0 p v \<and> walk_weight p = fst s ! v))"

lemma walk_snoc_arc: "is_arc_walk A u p v \<Longrightarrow> (v, x, c) \<in> set A \<Longrightarrow> is_arc_walk A u (p @ [(v, x, c)]) x"
  by (induction p arbitrary: u) auto

lemma weight_snoc: "walk_weight (p @ [(v, x, c)]) = walk_weight p + c"
  by (simp add: walk_weight_def)

lemma relax_edge_inv:
  assumes "scan_inv n A s" "csr n st to w" "u < n" "snd s ! u" "e \<in> set (out_edges st u)"
    and A: "A = arcs n st to w"
  shows "scan_inv n A (relax_edge to w u e s) \<and> snd (relax_edge to w u e s) ! u"
proof -
  obtain lab fin where s: "s = (lab, fin)" by (cases s)
  have csr: "length st = Suc n" "sorted st" "st ! n = length to" "length w = length to" "\<forall>e<length to. to ! e < n"
    using assms(2) unfolding csr_def by auto
  have "st ! Suc u \<le> st ! n"
    using csr(1,2) assms(3) by (simp add: sorted_iff_nth_mono)
  then have e: "e < length to"
    using assms(5) csr(3) unfolding out_edges_def by auto
  define v where "v = to ! e"
  have v: "v < n" using csr(5) e by (simp add: v_def)
  have arc: "(u, v, w ! e) \<in> set A"
    unfolding A in_arcs v_def using assms(3,5) by blast
  have I: "length lab = n" "length fin = n" "fin ! 0" "lab ! 0 \<le> 0"
    "\<And>x. x < n \<Longrightarrow> fin ! x \<Longrightarrow> \<exists>p. is_arc_walk A 0 p x \<and> walk_weight p = lab ! x"
    using assms(1) unfolding scan_inv_def s by auto
  obtain p where p: "is_arc_walk A 0 p u" "walk_weight p = lab ! u"
    using I(5) assms(3,4) s by auto
  show ?thesis
  proof (cases "\<not> fin ! v \<or> lab ! u + w ! e < lab ! v")
    case False
    then show ?thesis
      using assms(1,4) by (simp add: relax_edge_def s v_def[symmetric] Let_def)
  next
    case True
    have r: "relax_edge to w u e s = (lab[v := lab ! u + w ! e], fin[v := True])"
      using True by (simp add: relax_edge_def s v_def[symmetric] Let_def)
    have walk_v: "is_arc_walk A 0 (p @ [(u, v, w ! e)]) v" "walk_weight (p @ [(u, v, w ! e)]) = lab ! u + w ! e"
      using walk_snoc_arc[OF p(1) arc] p(2) weight_snoc by auto
    have zero: "lab[v := lab ! u + w ! e] ! 0 \<le> 0"
    proof (cases "v = 0")
      case True
      with \<open>\<not> fin ! v \<or> lab ! u + w ! e < lab ! v\<close> I(3,4) show ?thesis using I(1) v by auto
    next
      case False
      then show ?thesis using I(4) by simp
    qed
    have reach: "\<exists>q. is_arc_walk A 0 q x \<and> walk_weight q = lab[v := lab ! u + w ! e] ! x"
      if "x < n" "fin[v := True] ! x" for x
    proof (cases "x = v")
      case True
      then show ?thesis using walk_v I(1) v by auto
    next
      case False
      then show ?thesis using I(5) that by simp
    qed
    have fu: "fin[v := True] ! u"
      using assms(3,4) I(2) s by (cases "u = v") (simp_all add: nth_list_update)
    have f0: "fin[v := True] ! 0"
      using assms(3) I(2,3) by (cases "v = 0") (simp_all add: nth_list_update)
    show ?thesis
      unfolding r scan_inv_def using I(1,2) zero reach v fu f0 by auto
  qed
qed

lemma relax_vertex_inv:
  assumes "scan_inv n A s" "csr n st to w" "u < n" "snd s ! u" "A = arcs n st to w"
  shows "scan_inv n A (relax_vertex st to w u s)"
proof -
  have "scan_inv n A (fold (relax_edge to w u) es s) \<and> snd (fold (relax_edge to w u) es s) ! u"
    if "set es \<subseteq> set (out_edges st u)" for es
    using that assms(1,4)
  proof (induction es arbitrary: s)
    case (Cons e es)
    then show ?case
      using relax_edge_inv[OF _ assms(2,3) _ _ assms(5)] by simp
  qed simp
  then show ?thesis
    unfolding relax_vertex_def by blast
qed

lemma scan_run_inv:
  assumes "csr n st to w" "0 < n" "set ord \<subseteq> {0..<n}" "A = arcs n st to w"
  shows "scan_inv n A (scan_run n st to w ord)"
proof -
  have only0: "v = 0" if "v < n" "(replicate n False)[0 := True] ! v" for v
    using that by (cases "v = 0") (auto simp: nth_list_update)
  have reach0: "\<exists>p. is_arc_walk A 0 p v \<and> walk_weight p = replicate n 0 ! v"
    if "v < n" "(replicate n False)[0 := True] ! v" for v
  proof -
    have "v = 0" using only0 that by blast
    then show ?thesis
      using that(1) by (intro exI[of _ "[]"]) (simp add: walk_weight_def)
  qed
  have "scan_inv n A (scan_state0 n)"
    unfolding scan_inv_def scan_state0_def fst_conv snd_conv
    using assms(2) reach0 by simp
  moreover have "scan_inv n A (fold (visit st to w) us s)"
    if "scan_inv n A s" "set us \<subseteq> {0..<n}" for us s
    using that
  proof (induction us arbitrary: s)
    case (Cons u us)
    have "scan_inv n A (visit st to w u s)"
      using relax_vertex_inv[OF Cons.prems(1) assms(1) _ _ assms(4)] Cons.prems
      unfolding visit_def by auto
    then show ?case using Cons by simp
  qed simp
  ultimately show ?thesis
    unfolding scan_run_def using assms(3) by blast
qed

text \<open>Feasible labels lie below every walk: \<open>lab v \<le> lab u + walk_weight p\<close>.\<close>

lemma feasible_walk:
  assumes "\<And>a b c. (a, b, c) \<in> set A \<Longrightarrow> lab ! b \<le> lab ! a + c" "is_arc_walk A u p v"
  shows "lab ! v \<le> lab ! u + walk_weight p"
  using assms(2)
proof (induction p arbitrary: u)
  case Nil
  then show ?case by (simp add: walk_weight_def)
next
  case (Cons arc p)
  obtain a b c where [simp]: "arc = (a, b, c)" by (cases arc)
  from Cons.prems have "(a, b, c) \<in> set A" "a = u" "is_arc_walk A b p v" by auto
  then have "lab ! v \<le> lab ! b + walk_weight p" "lab ! b \<le> lab ! u + c"
    using Cons.IH assms(1) by auto
  then show ?case by (simp add: walk_weight_def)
qed

theorem scan_correct:
  assumes csr: "csr n st to w" and n: "0 < n" and ord: "set ord \<subseteq> {0..<n}"
    and into: "\<And>v. v < n \<Longrightarrow> v \<noteq> 0 \<Longrightarrow> \<exists>u<n. \<exists>e\<in>set (out_edges st u). to ! e = v"
    and ok: "scan_ok n st to w (scan_run n st to w ord)"
  defines "A \<equiv> arcs n st to w" and "s \<equiv> scan_run n st to w ord"
  shows "\<forall>v<n. is_shortest_distance A 0 v (fst s ! v)" "\<not> reachable_negative_cycle A 0"
proof -
  have I: "scan_inv n A s"
    unfolding s_def A_def by (rule scan_run_inv[OF csr n ord refl])
  have fin: "snd s ! v" if v: "v < n" for v
  proof (cases "v = 0")
    case True then show ?thesis using I unfolding scan_inv_def by simp
  next
    case False
    then obtain u e where "u < n" "e \<in> set (out_edges st u)" "to ! e = v"
      using into[OF v False] by blast
    then show ?thesis using ok unfolding scan_ok_def edge_ok_def s_def by blast
  qed
  have feas: "fst s ! b \<le> fst s ! a + c" if abc: "(a, b, c) \<in> set A" for a b c
  proof -
    obtain e where "a < n" "e \<in> set (out_edges st a)" "b = to ! e" "c = w ! e"
      using abc unfolding A_def in_arcs by blast
    then show ?thesis using ok unfolding scan_ok_def edge_ok_def s_def by blast
  qed
  show "\<forall>v<n. is_shortest_distance A 0 v (fst s ! v)"
  proof (intro allI impI)
    fix v assume v: "v < n"
    obtain p where p: "is_arc_walk A 0 p v" "walk_weight p = fst s ! v"
      using I fin[OF v] v unfolding scan_inv_def by blast
    have "fst s ! v \<le> walk_weight q" if "is_arc_walk A 0 q v" for q
      using feasible_walk[OF feas that] I unfolding scan_inv_def by auto
    then show "is_shortest_distance A 0 v (fst s ! v)"
      unfolding is_shortest_distance_def using p by auto
  qed
  show "\<not> reachable_negative_cycle A 0"
    unfolding reachable_negative_cycle_def
    using feasible_walk[OF feas] by fastforce
qed

section \<open>Label bounds\<close>

text \<open>
  Each relaxation adds one weight below \<open>2\<^sup>6\<^sup>3\<close> in magnitude to an existing label, so after
  \<open>k\<close> relaxations every label is at most \<open>k \<cdot> 2\<^sup>6\<^sup>3\<close> in magnitude. The scan relaxes each edge at
  most once, which keeps 128-bit labels exact while there are fewer than \<open>2\<^sup>6\<^sup>2\<close> edges.
\<close>

definition bounded :: "nat \<Rightarrow> scan_state \<Rightarrow> bool" where
  "bounded k s \<longleftrightarrow> (\<forall>x\<in>set (fst s). \<bar>x\<bar> \<le> int k * 2 ^ 63)"

definition wbounded :: "int list \<Rightarrow> bool" where
  "wbounded w \<longleftrightarrow> (\<forall>x\<in>set w. fits_signed_64_bits x)"

lemma wbounded_abs:
  assumes "wbounded w" "e < length w"
  shows "\<bar>w ! e\<bar> \<le> 2 ^ 63"
proof -
  have "fits_signed_64_bits (w ! e)" using assms unfolding wbounded_def by simp
  then show ?thesis by (simp add: fits_signed_64_bits_def abs_le_iff)
qed

lemma bounded_mono: "bounded k s \<Longrightarrow> k \<le> k' \<Longrightarrow> bounded k' s"
  unfolding bounded_def by (meson mult_right_mono of_nat_le_iff order_trans zero_le_power zero_le_numeral)

lemma relax_edge_bounded:
  assumes "bounded k s" "wbounded w" "u < length (fst s)" "e < length w"
  shows "bounded (Suc k) (relax_edge to w u e s)"
proof -
  obtain lab fin where s: "s = (lab, fin)" by (cases s)
  have "\<bar>lab ! u\<bar> \<le> int k * 2 ^ 63"
    using assms(1,3) s unfolding bounded_def by auto
  moreover have "\<bar>w ! e\<bar> \<le> 2 ^ 63"
    by (rule wbounded_abs[OF assms(2,4)])
  ultimately have new: "\<bar>lab ! u + w ! e\<bar> \<le> int (Suc k) * 2 ^ 63"
    by (simp add: algebra_simps)
  have old: "bounded (Suc k) s"
    using assms(1) by (rule bounded_mono) simp
  have "\<forall>x\<in>set (lab[to ! e := lab ! u + w ! e]). \<bar>x\<bar> \<le> int (Suc k) * 2 ^ 63"
    using old new s set_update_subset_insert[of lab "to ! e" "lab ! u + w ! e"] unfolding bounded_def
    by auto
  then show ?thesis
    using old unfolding relax_edge_def s bounded_def Let_def by auto
qed

lemma relax_edge_length [simp]:
  "length (fst (relax_edge to w u e s)) = length (fst s)"
  "length (snd (relax_edge to w u e s)) = length (snd s)"
  by (cases s; simp add: relax_edge_def Let_def)+

lemma fold_relax_bounded:
  assumes "bounded k s" "wbounded w" "u < length (fst s)" "\<forall>e\<in>set es. e < length w"
  shows "bounded (k + length es) (fold (relax_edge to w u) es s)"
  using assms
proof (induction es arbitrary: s k)
  case (Cons e es)
  have "bounded (Suc k) (relax_edge to w u e s)"
    using relax_edge_bounded Cons.prems by simp
  then show ?case
    using Cons.IH[of "Suc k" "relax_edge to w u e s"] Cons.prems by simp
qed simp

lemma fold_relax_length [simp]:
  "length (fst (fold (relax_edge to w u) es s)) = length (fst s)"
  "length (snd (fold (relax_edge to w u) es s)) = length (snd s)"
  by (induction es arbitrary: s) auto

definition deg :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "deg st u = length (out_edges st u)"

lemma out_edges_bound:
  assumes "csr n st to w" "u < n" "e \<in> set (out_edges st u)"
  shows "e < length to"
proof -
  have c: "sorted st" "length st = Suc n" "st ! n = length to"
    using assms(1) unfolding csr_def by auto
  have "st ! Suc u \<le> st ! n"
    using assms(2) c by (intro sorted_nth_mono) auto
  then show ?thesis
    using assms(3) c(3) unfolding out_edges_def by auto
qed

lemma visit_bounded:
  assumes "bounded k s" "csr n st to w" "wbounded w" "u < n" "length (fst s) = n"
  shows "bounded (k + deg st u) (visit st to w u s)"
proof (cases "snd s ! u")
  case True
  have "\<forall>e\<in>set (out_edges st u). e < length w"
    using out_edges_bound[OF assms(2,4)] assms(2) unfolding csr_def by auto
  then show ?thesis
    using fold_relax_bounded[OF assms(1,3)] assms(4,5) True
    unfolding visit_def relax_vertex_def deg_def by simp
next
  case False
  then show ?thesis
    using assms(1) bounded_mono unfolding visit_def by simp
qed

lemma visit_length [simp]:
  "length (fst (visit st to w u s)) = length (fst s)" "length (snd (visit st to w u s)) = length (snd s)"
  by (simp_all add: visit_def relax_vertex_def)

lemma fold_visit_length [simp]:
  "length (fst (fold (visit st to w) us s)) = length (fst s)"
  "length (snd (fold (visit st to w) us s)) = length (snd s)"
  by (induction us arbitrary: s) auto

lemma fold_visit_bounded:
  assumes "bounded k s" "csr n st to w" "wbounded w" "set us \<subseteq> {0..<n}" "length (fst s) = n"
  shows "bounded (k + sum_list (map (deg st) us)) (fold (visit st to w) us s)"
  using assms
proof (induction us arbitrary: s k)
  case (Cons u us)
  have "bounded (k + deg st u) (visit st to w u s)"
    using visit_bounded Cons.prems by simp
  then show ?case
    using Cons.IH[of "k + deg st u" "visit st to w u s"] Cons.prems by (simp add: add.assoc)
qed simp

text \<open>A distinct list of vertices has total degree at most the number of edges.\<close>

lemma deg_sum_all:
  assumes "csr n st to w"
  shows "sum_list (map (deg st) [0..<n]) = length to"
proof -
  have "sum_list (map (deg st) [0..<k]) = st ! k" if "k \<le> n" for k
    using that
  proof (induction k)
    case 0
    then show ?case using assms unfolding csr_def by simp
  next
    case (Suc k)
    have c: "sorted st" "length st = Suc n"
      using assms unfolding csr_def by auto
    have "st ! k \<le> st ! Suc k"
      using Suc.prems c by (intro sorted_nth_mono) auto
    then show ?case
      using Suc by (simp add: deg_def out_edges_def)
  qed
  then show ?thesis
    using assms unfolding csr_def by simp
qed

lemma deg_sum_distinct:
  assumes "csr n st to w" "distinct us" "set us \<subseteq> {0..<n}"
  shows "sum_list (map (deg st) us) \<le> length to"
proof -
  have "sum_list (map (deg st) us) = sum (deg st) (set us)"
    using assms(2) by (simp add: sum_list_distinct_conv_sum_set)
  also have "\<dots> \<le> sum (deg st) {0..<n}"
    using assms(3) by (intro sum_mono2) auto
  also have "\<dots> = sum_list (map (deg st) [0..<n])"
    by (simp add: sum_list_distinct_conv_sum_set)
  finally show ?thesis
    using deg_sum_all[OF assms(1)] by simp
qed

end
