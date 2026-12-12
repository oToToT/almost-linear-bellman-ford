theory Merge_Valid
  imports Merge_Model Correctness
begin

text \<open>
  Each round of \<open>merge\<close> is a round of \<open>Correctness.rounds\<close>. A copy walk projects to a walk of
  the piece whose cost is its weight minus the offset difference; conversely a walk that is a
  segment lifts to a copy walk by always taking the largest colour allowed, as \<open>gmax\<close> does.
\<close>

context merge_graph
begin

definition P :: "nat set" where "P = set vs"
definition cs' :: "nat set list" where "cs' = map (\<lambda>j. set (cvs j)) [0..<m]"
definition vx :: "nat \<Rightarrow> nat" where "vx i = vs ! (orig ! i)"
definition lf :: "int list \<Rightarrow> nat \<Rightarrow> int" where "lf ls v = ls ! (index ! v)"

lemma vx_P: "i < K \<Longrightarrow> vx i \<in> P \<and> index ! (vx i) = orig ! i"
proof -
  assume i: "i < K"
  have o: "orig ! i < n" using copy_vertex[OF i] by simp
  then have "vx i \<in> set vs" by (simp add: vx_def n_def)
  then show ?thesis using idx[OF o] by (simp add: P_def vx_def)
qed

lemma down_nth: "i < K \<Longrightarrow> down ! i = arcs_of i" by (simp add: down_def)

lemma arc_vertex:
  assumes i: "i < K" and a: "(t, l) \<in> set (down ! i)"
  shows "t < K" "(vx i, vx t) \<in> E" "l = cw (vx i) (vx t) + off ! i - off ! t"
proof -
  have a': "(t, l) \<in> set (arcs_of i)" using a down_nth[OF i] by simp
  note ap = arcs_of_props[OF i a']
  show "t < K" by (rule ap(1))
  obtain e where e: "e \<in> set (region_edges (orig ! i))" "target (index ! (to ! e)) (col ! i) = Some t"
    "l = cst ! (eid ! e) + off ! i - off ! t" using ap(3) by blast
  have o: "orig ! i < n" using copy_vertex[OF i] by simp
  have er: "e \<in> set (out_edges st (vx i))" "to ! e \<in> set vs" using region_edge[OF o e(1)] by (simp_all add: vx_def)
  have vt: "vx t = to ! e"
    using target_some(2)[OF e(2)] vs_index[OF er(2)] by (simp add: vx_def)
  have xN: "vx i < N" using vx_P[OF i] vsN by (auto simp: P_def)
  show "(vx i, vx t) \<in> E" "l = cw (vx i) (vx t) + off ! i - off ! t"
    using E0[OF xN er(1)] e(3) vt by simp_all
qed

lemma carcs_mem: "(u, v, l) \<in> set (dial.carcs K down) \<longleftrightarrow> u < K \<and> (v, l) \<in> set (down ! u)"
proof -
  have "length (replicate n (0::int)) = n" "\<And>u. u < n \<Longrightarrow> floor \<le> replicate n 0 ! u \<and> replicate n (0::int) ! u \<le> 0"
    by (simp_all add: floor_def)
  then interpret D: dial K down "key0_of (replicate n 0)" low nbk using dial_ok by (simp add: key0_of_def)
  show ?thesis by (rule D.in_carcs)
qed

text \<open>Projection of a copy walk.\<close>

lemma project:
  "is_arc_walk (dial.carcs K down) s p i \<Longrightarrow> s < K
   \<Longrightarrow> \<exists>X. Correctness.walk E X \<and> set X \<subseteq> P \<and> hd X = vx s \<and> last X = vx i
          \<and> cost cw X = walk_weight p - off ! s + off ! i"
proof (induction p arbitrary: i rule: rev_induct)
  case Nil
  then have "i = s" by simp
  then show ?case using vx_P[OF Nil.prems(2)] by (intro exI[of _ "[vx s]"]) (simp add: walk_weight_def)
next
  case (snoc q p)
  obtain a b l where q: "q = (a, b, l)" by (cases q)
  have w: "is_arc_walk (dial.carcs K down) s p a" "(a, b, l) \<in> set (dial.carcs K down)" "b = i"
    using snoc.prems(1) unfolding q walk_snoc_iff by auto
  have a: "a < K" "(b, l) \<in> set (down ! a)" using w(2) carcs_mem by auto
  note av = arc_vertex[OF a]
  obtain X where X: "Correctness.walk E X" "set X \<subseteq> P" "hd X = vx s" "last X = vx a"
    "cost cw X = walk_weight p - off ! s + off ! a" using snoc.IH[OF w(1) snoc.prems(2)] by blast
  have ne: "X \<noteq> []" using X(1) by (simp add: Correctness.walk_def)
  have "Correctness.walk E (X @ [vx b])" using X(1,4) av(2) ne by (simp add: walk_snoc)
  moreover have "set (X @ [vx b]) \<subseteq> P" using X(2) vx_P[OF av(1)] by simp
  moreover have "hd (X @ [vx b]) = vx s" "last (X @ [vx b]) = vx i" using X(3) ne w(3) by simp_all
  moreover have "cost cw (X @ [vx b]) = walk_weight (p @ [q]) - off ! s + off ! i"
    using cost_snoc[OF ne, of cw "vx b"] X(4,5) av(3) w(3) by (simp add: q walk_weight_def)
  ultimately show ?case by blast
qed

lemma copy_of: "j < m \<Longrightarrow> x \<in> set (cvs j) \<Longrightarrow> \<exists>t<K. orig ! t = index ! x \<and> col ! t = j"
proof -
  assume j: "j < m" and x: "x \<in> set (cvs j)"
  then obtain a where a: "a < length (cvs j)" "cvs j ! a = x" by (auto simp: in_set_conv_nth)
  show ?thesis using copy_at[OF j a(1)] a(2) by blast
qed

lemma len_cs': "length cs' = m" by (simp add: cs'_def)

lemma cs'_nth: "j < m \<Longrightarrow> cs' ! j = set (cvs j)" by (simp add: cs'_def)

lemma target_gmax:
  assumes x: "x \<in> P" and g: "gmax cs' c x = Some j"
  shows "\<exists>t. target (index ! x) c = Some t \<and> t < K \<and> col ! t = j \<and> vx t = x"
proof -
  note gd = gmax_SomeD[OF g]
  have jm: "j < m" using gd(2) len_cs' by simp
  have xj: "x \<in> set (cvs j)" using gd(3) cs'_nth[OF jm] by simp
  obtain t0 where t0: "t0 < K" "orig ! t0 = index ! x" "col ! t0 = j" using copy_of[OF jm xj] by blast
  define hs where "hs = filter (\<lambda>(c', i). c' \<le> c) (copies (index ! x))"
  have "(col ! t0, t0) \<in> set (copies (index ! x))" using t0 by (auto simp: copies_def image_iff)
  then have "(col ! t0, t0) \<in> set hs" using t0 gd(1) by (simp add: hs_def)
  then have "hs \<noteq> []" by auto
  then obtain t where tt: "target (index ! x) c = Some t" by (simp add: target_def hs_def Let_def)
  note ts = target_some[OF tt]
  have xP: "x \<in> set vs" using x by (simp add: P_def)
  have vt: "vx t = x" using ts(2) vs_index[OF xP] by (simp add: vx_def)
  have "j \<le> col ! t" using ts(4)[OF t0(1)] t0(2,3) gd(1) by simp
  moreover have "col ! t \<le> j"
  proof -
    have "x \<in> set (cvs (col ! t))" "col ! t < m" using copy_vertex[OF ts(1)] vt by (simp_all add: vx_def)
    then show ?thesis using gd(4)[of "col ! t"] ts(3) len_cs' cs'_nth by simp
  qed
  ultimately show ?thesis using tt ts(1) vt by auto
qed

text \<open>Lifting a segment walk, starting from the copy of the largest colour allowed.\<close>

lemma lift:
  "Correctness.walk E (x # rest) \<Longrightarrow> set (x # rest) \<subseteq> P \<Longrightarrow> seg_from cs' g (x # rest)
   \<Longrightarrow> gmax cs' g x = Some j \<Longrightarrow> t0 < K \<Longrightarrow> col ! t0 = j \<Longrightarrow> vx t0 = x
   \<Longrightarrow> \<exists>p t. is_arc_walk (dial.carcs K down) t0 p t \<and> t < K \<and> vx t = last (x # rest)
         \<and> walk_weight p = cost cw (x # rest) + off ! t0 - off ! t"
proof (induction rest arbitrary: x g j t0)
  case Nil then show ?case by (intro exI[of _ "[]"] exI[of _ t0]) (simp add: walk_weight_def)
next
  case (Cons y rest)
  have xy: "(x, y) \<in> E" "Correctness.walk E (y # rest)" using Cons.prems(1) by simp_all
  have P2: "set (y # rest) \<subseteq> P" "y \<in> P" using Cons.prems(2) by auto
  have sg: "seg_from cs' j (y # rest)"
    using Cons.prems(3) Cons.prems(4) seg_from_Cons_gmax[of cs' g x "y # rest"] by auto
  obtain j1 where j1: "gmax cs' j y = Some j1" "seg_from cs' j1 rest"
    using sg seg_from_Cons_gmax[of cs' j y rest] by auto
  obtain t1 where t1: "target (index ! y) j = Some t1" "t1 < K" "col ! t1 = j1" "vx t1 = y"
    using target_gmax[OF P2(2) j1(1)] by blast
  obtain e where e: "e \<in> set (out_edges st x)" "to ! e = y" using E0'[OF xy(1)] by blast
  have xN: "x < N" using E0'[OF xy(1)] by simp
  have cw: "cst ! (eid ! e) = cw x y" using E0[OF xN e(1)] e(2) by simp
  have ot: "vs ! (orig ! t0) = x" using Cons.prems(7) by (simp add: vx_def)
  have er: "e \<in> set (region_edges (orig ! t0))"
    using e P2(2) ot by (simp add: region_edges_def member_def P_def)
  have "(t1, cst ! (eid ! e) + off ! t0 - off ! t1) \<in> set (arcs_of t0)"
    using er t1(1) e(2) Cons.prems(6) by (force simp: arcs_of_def)
  then have arc: "(t0, t1, cw x y + off ! t0 - off ! t1) \<in> set (dial.carcs K down)"
    using carcs_mem down_nth[OF Cons.prems(5)] Cons.prems(5) cw by simp
  obtain p t where pt: "is_arc_walk (dial.carcs K down) t1 p t" "t < K" "vx t = last (y # rest)"
    "walk_weight p = cost cw (y # rest) + off ! t1 - off ! t"
    using Cons.IH[OF xy(2) P2(1) _ j1(1) t1(2) t1(3) t1(4)] sg by blast
  have "is_arc_walk (dial.carcs K down) t0 ((t0, t1, cw x y + off ! t0 - off ! t1) # p) t"
    using arc pt(1) by simp
  moreover have "walk_weight ((t0, t1, cw x y + off ! t0 - off ! t1) # p) = cost cw (x # y # rest) + off ! t0 - off ! t"
    using pt(4) by (simp add: weight_Cons)
  ultimately show ?case using pt(2,3) by (intro exI[of _ "(t0, t1, cw x y + off ! t0 - off ! t1) # p"] exI[of _ t]) simp
qed

theorem closure_valid:
  assumes ls: "length ls = n" "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0"
  shows "closure_ok E cw P cs' (lf ls) (lf (closure ls))"
proof -
  obtain key where c: "length key = K"
    "\<And>i. i < K \<Longrightarrow> \<exists>s p. s < K \<and> is_arc_walk (dial.carcs K down) s p i \<and> key ! i = key0_of ls ! s + walk_weight p"
    "\<And>i s p. i < K \<Longrightarrow> s < K \<Longrightarrow> is_arc_walk (dial.carcs K down) s p i \<Longrightarrow> key ! i \<le> key0_of ls ! s + walk_weight p"
    "length (closure ls) = n"
    "\<And>u. u < n \<Longrightarrow> closure ls ! u \<le> ls ! u"
    "\<And>u i. u < n \<Longrightarrow> i < K \<Longrightarrow> orig ! i = u \<Longrightarrow> closure ls ! u \<le> key ! i + off ! i"
    "\<And>u. u < n \<Longrightarrow> closure ls ! u = ls ! u \<or> (\<exists>i<K. orig ! i = u \<and> closure ls ! u = key ! i + off ! i)"
    using closure_props[OF ls] by blast
  have k0: "key0_of ls ! s = ls ! (orig ! s) - off ! s" if "s < K" for s using that by (simp add: key0_of_def)
  show ?thesis
    unfolding closure_ok_def
  proof (intro conjI allI impI ballI)
    fix X assume X: "Correctness.walk E X \<and> set X \<subseteq> P \<and> segment cs' X"
    then obtain x rest where xr: "X = x # rest" by (cases X) (auto simp: segment_def)
    have sg: "seg_from cs' (length cs' - 1) X" using X by (simp add: segment_def)
    obtain j where j: "gmax cs' (length cs' - 1) x = Some j"
      using sg seg_from_Cons_gmax[of cs' "length cs' - 1" x rest] xr by auto
    have xP: "x \<in> P" using X xr by simp
    obtain t0 where t0: "target (index ! x) (length cs' - 1) = Some t0" "t0 < K" "col ! t0 = j" "vx t0 = x"
      using target_gmax[OF xP j] by blast
    obtain p t where pt: "is_arc_walk (dial.carcs K down) t0 p t" "t < K" "vx t = last X"
      "walk_weight p = cost cw X + off ! t0 - off ! t"
      using lift[of x rest "length cs' - 1" j t0] X xr sg j t0(2-4) by auto
    have kt: "key ! t \<le> key0_of ls ! t0 + walk_weight p" by (rule c(3)[OF pt(2) t0(2) pt(1)])
    have ot: "orig ! t < n" "orig ! t = index ! (last X)" using copy_vertex[OF pt(2)] vx_P[OF pt(2)] pt(3) by auto
    have "closure ls ! (orig ! t) \<le> key ! t + off ! t" by (rule c(6)[OF ot(1) pt(2) refl])
    moreover have "orig ! t0 = index ! x" using vx_P[OF t0(2)] t0(4) by simp
    ultimately show "lf (closure ls) (last X) \<le> lf ls (hd X) + cost cw X"
      using kt k0[OF t0(2)] pt(4) ot(2) xr by (simp add: lf_def)
  next
    fix v assume v: "v \<in> P"
    have u: "index ! v < n" "vs ! (index ! v) = v" using vs_index v by (auto simp: P_def)
    show "\<exists>X. Correctness.walk E X \<and> set X \<subseteq> P \<and> last X = v \<and> lf ls (hd X) + cost cw X \<le> lf (closure ls) v"
    proof (cases "closure ls ! (index ! v) = ls ! (index ! v)")
      case True then show ?thesis using v by (intro exI[of _ "[v]"]) (simp add: lf_def)
    next
      case False
      then obtain i where i: "i < K" "orig ! i = index ! v" "closure ls ! (index ! v) = key ! i + off ! i"
        using c(7)[OF u(1)] by blast
      obtain s p where sp: "s < K" "is_arc_walk (dial.carcs K down) s p i" "key ! i = key0_of ls ! s + walk_weight p"
        using c(2)[OF i(1)] by blast
      obtain X where X: "Correctness.walk E X" "set X \<subseteq> P" "hd X = vx s" "last X = vx i"
        "cost cw X = walk_weight p - off ! s + off ! i" using project[OF sp(2,1)] by blast
      have vi: "vx i = v" using i(2) u(2) by (simp add: vx_def)
      have "lf ls (hd X) = ls ! (orig ! s)" using X(3) vx_P[OF sp(1)] by (simp add: lf_def)
      then have "lf ls (hd X) + cost cw X = lf (closure ls) v"
        using X(5) sp(3) k0[OF sp(1)] i(3) by (simp add: lf_def)
      then show ?thesis using X(1,2,4) vi by (intro exI[of _ X]) simp
    qed
  qed
qed

subsection \<open>The sweep\<close>

lemma edges_mem:
  "(u, v, w) \<in> set edges \<longleftrightarrow> u < n \<and> (\<exists>e \<in> set (region_edges u). v = index ! (to ! e) \<and> w = cst ! (eid ! e))"
  unfolding edges_def by auto

lemma edges_E:
  assumes "(u, v, w) \<in> set edges"
  shows "u < n" "v < n" "(vs ! u, vs ! v) \<in> E" "w = cw (vs ! u) (vs ! v)"
proof -
  obtain e where e: "u < n" "e \<in> set (region_edges u)" "v = index ! (to ! e)" "w = cst ! (eid ! e)"
    using assms edges_mem by blast
  have er: "e \<in> set (out_edges st (vs ! u))" "to ! e \<in> set vs" using region_edge[OF e(1,2)] by auto
  have "vs ! u \<in> set vs" using e(1) by (simp add: n_def)
  then have uN: "vs ! u < N" using vsN by auto
  have vv: "v < n" "vs ! v = to ! e" using vs_index[OF er(2)] e(3) by auto
  show "u < n" "v < n" by (rule e(1), rule vv(1))
  show "(vs ! u, vs ! v) \<in> E" "w = cw (vs ! u) (vs ! v)" using E0[OF uN er(1)] e(4) vv(2) by simp_all
qed

lemma E_edges:
  assumes "(x, y) \<in> E" "x \<in> P" "y \<in> P"
  shows "(index ! x, index ! y, cw x y) \<in> set edges"
proof -
  obtain e where e: "e \<in> set (out_edges st x)" "to ! e = y" using E0'[OF assms(1)] by blast
  have x: "index ! x < n" "vs ! (index ! x) = x" using vs_index assms(2) by (auto simp: P_def)
  have xN: "x < N" using E0'[OF assms(1)] by simp
  have er: "e \<in> set (region_edges (index ! x))" using e x assms(3) by (simp add: region_edges_def member_def P_def)
  have cc: "cst ! (eid ! e) = cw x y" using E0[OF xN e(1)] e(2) by simp
  have "index ! x < n \<and> (\<exists>e' \<in> set (region_edges (index ! x)). index ! y = index ! (to ! e') \<and> cw x y = cst ! (eid ! e'))"
    using x(1) er e(2) cc by auto
  then show ?thesis unfolding edges_mem .
qed

lemma fold_sweep:
  fixes nx l1 :: "int list" and es :: "(nat \<times> nat \<times> int) list"
  shows "length nx = n \<Longrightarrow> (\<forall>(u, v, w) \<in> set es. u < n \<and> v < n) \<Longrightarrow> v < n \<Longrightarrow>
   length (fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx) = n
   \<and> fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx ! v \<le> nx ! v
   \<and> (\<forall>(u, v', w) \<in> set es. v' = v \<longrightarrow> fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx ! v \<le> l1 ! u + w)
   \<and> (fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx ! v = nx ! v
      \<or> (\<exists>(u, v', w) \<in> set es. v' = v \<and> fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx ! v = l1 ! u + w))"
proof (induction es arbitrary: nx)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain a b w where e: "e = (a, b, w)" by (cases e)
  have ab: "a < n" "b < n" using Cons.prems(2) e by auto
  define nx1 where "nx1 = nx[b := min (nx ! b) (l1 ! a + w)]"
  have l1: "length nx1 = n" using Cons.prems(1) by (simp add: nx1_def)
  note IH = Cons.IH[OF l1 _ Cons.prems(3)]
  have IH': "length (fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx1) = n
   \<and> fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx1 ! v \<le> nx1 ! v
   \<and> (\<forall>(u, v', w) \<in> set es. v' = v \<longrightarrow> fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx1 ! v \<le> l1 ! u + w)
   \<and> (fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx1 ! v = nx1 ! v
      \<or> (\<exists>(u, v', w) \<in> set es. v' = v \<and> fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx1 ! v = l1 ! u + w))"
    using IH Cons.prems(2) by simp
  have n1: "nx1 ! v = (if v = b then min (nx ! v) (l1 ! a + w) else nx ! v)"
    using Cons.prems(1,3) ab by (simp add: nx1_def nth_list_update)
  show ?case using IH' n1 unfolding e by (auto simp: nx1_def min_def split: if_splits)
qed

theorem sweep_valid:
  assumes l1: "length l1 = n"
  shows "length (sweep l1) = n" "sweep_ok E cw P (lf l1) (lf (sweep l1))"
proof -
  have ok: "\<forall>(u, v, w) \<in> set edges. u < n \<and> v < n" using edges_E by auto
  note fs = fold_sweep[of l1 edges _ l1, OF l1 ok]
  have "length (fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) es nx) = length nx"
    for es :: "(nat \<times> nat \<times> int) list" and nx :: "int list"
    by (induction es arbitrary: nx) auto
  then show "length (sweep l1) = n" using l1 by (simp add: sweep_def)
  show "sweep_ok E cw P (lf l1) (lf (sweep l1))"
    unfolding sweep_ok_def
  proof (intro ballI)
    fix v assume v: "v \<in> P"
    have u: "index ! v < n" "vs ! (index ! v) = v" using vs_index v by (auto simp: P_def)
    note f = fs[OF u(1), folded sweep_def]
    have c1: "lf (sweep l1) v \<le> lf l1 v" using f by (simp add: lf_def)
    have c2: "\<forall>u\<in>P. (u, v) \<in> E \<longrightarrow> lf (sweep l1) v \<le> lf l1 u + cw u v"
    proof (intro ballI impI)
      fix u assume uv: "u \<in> P" "(u, v) \<in> E"
      have "(index ! u, index ! v, cw u v) \<in> set edges" by (rule E_edges[OF uv(2) uv(1) v])
      then show "lf (sweep l1) v \<le> lf l1 u + cw u v" using f by (fastforce simp: lf_def)
    qed
    have c3: "lf (sweep l1) v = lf l1 v \<or> (\<exists>u\<in>P. (u, v) \<in> E \<and> lf (sweep l1) v = lf l1 u + cw u v)"
    proof (cases "sweep l1 ! (index ! v) = l1 ! (index ! v)")
      case True then show ?thesis by (simp add: lf_def)
    next
      case False
      then obtain a b w where abw: "(a, b, w) \<in> set edges" "b = index ! v" "sweep l1 ! (index ! v) = l1 ! a + w"
        using f by auto
      note ee = edges_E[OF abw(1)]
      have "vs ! b = v" using abw(2) u(2) by simp
      moreover have "index ! (vs ! a) = a" using idx ee(1) by simp
      moreover have "vs ! a \<in> P" using ee(1) by (simp add: P_def n_def)
      ultimately show ?thesis using abw ee by (intro disjI2 bexI[of _ "vs ! a"]) (simp_all add: lf_def)
    qed
    show "lf (sweep l1) v \<le> lf l1 v \<and> (\<forall>u\<in>P. (u, v) \<in> E \<longrightarrow> lf (sweep l1) v \<le> lf l1 u + cw u v)
        \<and> (lf (sweep l1) v = lf l1 v \<or> (\<exists>u\<in>P. (u, v) \<in> E \<and> lf (sweep l1) v = lf l1 u + cw u v))"
      using c1 c2 c3 by blast
  qed
qed

subsection \<open>The rounds\<close>

text \<open>Every label is at least the cost of a walk of the piece ending at its vertex.\<close>

definition witnessed :: "int list \<Rightarrow> bool" where
  "witnessed ls \<longleftrightarrow> (\<forall>v\<in>P. \<exists>W. Correctness.walk E W \<and> set W \<subseteq> P \<and> last W = v \<and> cost cw W \<le> lf ls v)"

definition linv :: "int list \<Rightarrow> bool" where
  "linv ls \<longleftrightarrow> length ls = n \<and> (\<forall>u<n. floor \<le> ls ! u \<and> ls ! u \<le> 0) \<and> witnessed ls"

lemma witnessed_closure: "linv ls \<Longrightarrow> witnessed (closure ls)"
proof -
  assume I: "linv ls"
  have b: "length ls = n" "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0" using I by (auto simp: linv_def)
  have cl: "closure_ok E cw P cs' (lf ls) (lf (closure ls))" by (rule closure_valid[OF b])
  show ?thesis unfolding witnessed_def
  proof
    fix v assume v: "v \<in> P"
    obtain X where X: "Correctness.walk E X" "set X \<subseteq> P" "last X = v" "lf ls (hd X) + cost cw X \<le> lf (closure ls) v"
      using cl v unfolding closure_ok_def by blast
    have hX: "hd X \<in> P" using X(1,2) by (cases X) (auto simp: Correctness.walk_def)
    obtain W where W: "Correctness.walk E W" "set W \<subseteq> P" "last W = hd X" "cost cw W \<le> lf ls (hd X)"
      using I hX unfolding linv_def witnessed_def by blast
    note g = glue_walk[OF W(1) X(1) W(3)]
    show "\<exists>W. Correctness.walk E W \<and> set W \<subseteq> P \<and> last W = v \<and> cost cw W \<le> lf (closure ls) v"
      using g W(2,4) X(2,3,4) by (intro exI[of _ "W @ tl X"]) auto
  qed
qed

lemma witnessed_sweep: "length l1 = n \<Longrightarrow> witnessed l1 \<Longrightarrow> witnessed (sweep l1)"
proof -
  assume l: "length l1 = n" and w: "witnessed l1"
  note sw = sweep_valid(2)[OF l]
  show ?thesis unfolding witnessed_def
  proof
    fix v assume v: "v \<in> P"
    have c: "lf (sweep l1) v = lf l1 v \<or> (\<exists>u\<in>P. (u, v) \<in> E \<and> lf (sweep l1) v = lf l1 u + cw u v)"
      using sw v unfolding sweep_ok_def by blast
    then show "\<exists>W. Correctness.walk E W \<and> set W \<subseteq> P \<and> last W = v \<and> cost cw W \<le> lf (sweep l1) v"
    proof
      assume "lf (sweep l1) v = lf l1 v" then show ?thesis using w v unfolding witnessed_def by auto
    next
      assume "\<exists>u\<in>P. (u, v) \<in> E \<and> lf (sweep l1) v = lf l1 u + cw u v"
      then obtain u where u: "u \<in> P" "(u, v) \<in> E" "lf (sweep l1) v = lf l1 u + cw u v" by blast
      obtain W where W: "Correctness.walk E W" "set W \<subseteq> P" "last W = u" "cost cw W \<le> lf l1 u"
        using w u(1) unfolding witnessed_def by blast
      have ne: "W \<noteq> []" using W(1) by (simp add: Correctness.walk_def)
      have "Correctness.walk E (W @ [v])" using W(1,3) u(2) ne by (simp add: walk_snoc)
      moreover have "cost cw (W @ [v]) = cost cw W + cw u v" using cost_snoc[OF ne] W(3) by simp
      ultimately show ?thesis using W(2,4) u(3) v ne by (intro exI[of _ "W @ [v]"]) auto
    qed
  qed
qed

definition below_floor :: bool where
  "below_floor \<longleftrightarrow> (\<exists>W. Correctness.walk E W \<and> set W \<subseteq> P \<and> cost cw W < floor)"

lemma floor_witness: "witnessed ls \<Longrightarrow> u < n \<Longrightarrow> ls ! u < floor \<Longrightarrow> below_floor"
proof -
  assume w: "witnessed ls" and u: "u < n" and lt: "ls ! u < floor"
  have vP: "vs ! u \<in> P" "index ! (vs ! u) = u" using u idx by (simp_all add: P_def n_def)
  obtain W where "Correctness.walk E W" "set W \<subseteq> P" "cost cw W \<le> lf ls (vs ! u)"
    using w vP(1) unfolding witnessed_def by blast
  then show ?thesis using lt vP(2) unfolding below_floor_def lf_def by auto
qed

definition iter :: "nat \<Rightarrow> int list \<Rightarrow> int list" where
  "iter r ls = ((\<lambda>l. sweep (closure l)) ^^ r) ls"

lemma rounds_from_cases:
  "linv ls \<Longrightarrow>
   (rounds_from k ls = Return lab \<longrightarrow> length lab = n \<and> (\<forall>u<n. floor \<le> lab ! u \<and> lab ! u \<le> 0)
      \<and> (\<forall>x\<in>P. \<forall>y\<in>P. (x, y) \<in> E \<longrightarrow> lf lab y \<le> lf lab x + cw x y))
 \<and> (rounds_from k ls = NegCycle \<longrightarrow> below_floor \<or> (\<forall>r<k. linv (iter r ls)
      \<and> (\<exists>v\<in>P. lf (sweep (closure (iter r ls))) v \<noteq> lf (closure (iter r ls)) v)))"
proof (induction k arbitrary: ls)
  case 0 then show ?case by simp
next
  case (Suc k)
  have I: "length ls = n" "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0" "witnessed ls"
    using Suc.prems by (auto simp: linv_def)
  define l1 where "l1 = closure ls"
  obtain key where c: "length (closure ls) = n" "\<And>u. u < n \<Longrightarrow> closure ls ! u \<le> ls ! u"
    using closure_props[OF I(1,2)] by blast
  have w1: "witnessed l1" using witnessed_closure[OF Suc.prems] by (simp add: l1_def)
  show ?case
  proof (cases "\<exists>u<n. l1 ! u < floor")
    case True
    then have "below_floor" using floor_witness[OF w1] by blast
    then show ?thesis using True by (simp add: l1_def)
  next
    case nf1: False
    have L1: "length l1 = n" "\<And>u. u < n \<Longrightarrow> floor \<le> l1 ! u \<and> l1 ! u \<le> 0"
      using c(1) c(2) I(2) nf1 by (fastforce simp: l1_def)+
    define l2 where "l2 = sweep l1"
    have len2: "length l2 = n" using sweep_valid(1)[OF L1(1)] by (simp add: l2_def)
    have w2: "witnessed l2" using witnessed_sweep[OF L1(1) w1] by (simp add: l2_def)
    note sw = sweep_valid(2)[OF L1(1)]
    show ?thesis
    proof (cases "\<exists>u<n. l2 ! u < floor")
      case True
      then have "below_floor" using floor_witness[OF w2] by blast
      then show ?thesis using True nf1 by (simp add: l1_def l2_def Let_def)
    next
      case nf2: False
      have le2: "l2 ! u \<le> l1 ! u" if "u < n" for u
      proof -
        have "vs ! u \<in> P" "index ! (vs ! u) = u" using that idx by (simp_all add: P_def n_def)
        then show ?thesis using sw unfolding sweep_ok_def lf_def l2_def by fastforce
      qed
      show ?thesis
      proof (cases "l2 = l1")
        case True
        have feas: "\<forall>x\<in>P. \<forall>y\<in>P. (x, y) \<in> E \<longrightarrow> lf l1 y \<le> lf l1 x + cw x y"
          using sw True unfolding sweep_ok_def l2_def by auto
        show ?thesis using True nf1 nf2 L1 feas by (auto simp: l1_def l2_def Let_def)
      next
        case False
        have L2: "linv l2" using len2 nf2 le2 L1(2) w2 unfolding linv_def by (meson not_less order_trans)
        note IH = Suc.IH[OF L2]
        have rf: "rounds_from (Suc k) ls = rounds_from k l2" using nf1 nf2 False by (auto simp: l1_def l2_def Let_def)
        have ch: "\<exists>v\<in>P. lf (sweep (closure ls)) v \<noteq> lf (closure ls) v"
        proof -
          obtain u where u: "u < n" "l2 ! u \<noteq> l1 ! u" using False len2 L1(1) nth_equalityI by metis
          then show ?thesis using idx[OF u(1)] by (intro bexI[of _ "vs ! u"]) (simp_all add: lf_def l1_def l2_def P_def n_def)
        qed
        have it: "iter (Suc r) ls = iter r l2" for r
          unfolding iter_def funpow_Suc_right comp_def by (simp add: l1_def l2_def)
        have "rounds_from k l2 = NegCycle \<longrightarrow> below_floor \<or> (\<forall>r<Suc k. linv (iter r ls)
            \<and> (\<exists>v\<in>P. lf (sweep (closure (iter r ls))) v \<noteq> lf (closure (iter r ls)) v))"
        proof
          assume "rounds_from k l2 = NegCycle"
          then have "below_floor \<or> (\<forall>r<k. linv (iter r l2)
              \<and> (\<exists>v\<in>P. lf (sweep (closure (iter r l2))) v \<noteq> lf (closure (iter r l2)) v))" using IH by simp
          then show "below_floor \<or> (\<forall>r<Suc k. linv (iter r ls)
              \<and> (\<exists>v\<in>P. lf (sweep (closure (iter r ls))) v \<noteq> lf (closure (iter r ls)) v))"
          proof
            assume a: "\<forall>r<k. linv (iter r l2) \<and> (\<exists>v\<in>P. lf (sweep (closure (iter r l2))) v \<noteq> lf (closure (iter r l2)) v)"
            have "\<forall>r<Suc k. linv (iter r ls) \<and> (\<exists>v\<in>P. lf (sweep (closure (iter r ls))) v \<noteq> lf (closure (iter r ls)) v)"
            proof (intro allI impI)
              fix r assume "r < Suc k"
              then show "linv (iter r ls) \<and> (\<exists>v\<in>P. lf (sweep (closure (iter r ls))) v \<noteq> lf (closure (iter r ls)) v)"
                using a ch Suc.prems it by (cases r) (simp_all add: iter_def)
            qed
            then show ?thesis by blast
          qed blast
        qed
        then show ?thesis using IH rf by simp
      qed
    qed
  qed
qed

subsection \<open>The result of \<open>merge\<close>\<close>

lemma card_P: "card P = n" using vsd by (simp add: P_def n_def distinct_card)

lemma below_floor_iff: "below_floor \<longleftrightarrow> (\<exists>W. Correctness.walk E W \<and> set W \<subseteq> P \<and> cost cw W < -2 * int (card P))"
  by (simp add: below_floor_def floor_def card_P)

lemma linv_zero: "linv (replicate n 0)"
proof -
  have "lf (replicate n 0) v = 0" if "v \<in> P" for v using that vs_index by (simp add: lf_def P_def)
  then have "witnessed (replicate n 0)"
    unfolding witnessed_def by (auto intro!: exI[where x = "[_]"] simp: Correctness.walk_def)
  then show ?thesis by (simp add: linv_def floor_def)
qed

lemma len_closure: "linv ls \<Longrightarrow> length (closure ls) = n"
proof -
  assume "linv ls"
  then have "length ls = n" "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0" by (auto simp: linv_def)
  from closure_props[OF this] show ?thesis by blast
qed

text \<open>
  A returned labelling is feasible and within \<open>[-2|P|, 0]\<close>. Otherwise some walk of the piece
  costs less than \<open>-2|P|\<close>, or all \<open>min(bound + 1, |P|)\<close> rounds change a label; these are
  the cases \<open>merge_floor\<close> and \<open>merge_cap\<close> of \<open>Correctness.throws\<close>.
\<close>

theorem merge_valid:
  assumes n1: "1 \<le> n"
  shows "merge = Return lab \<Longrightarrow> length lab = n \<and> (\<forall>u<n. -2 * int n \<le> lab ! u \<and> lab ! u \<le> 0)
           \<and> feasible E cw P (lf lab)"
    and "merge = NegCycle \<Longrightarrow> below_floor \<or> (\<exists>L M. rounds E cw P cs' (min (Suc bound) n) L M
           \<and> (\<forall>r<min (Suc bound) n. \<exists>v\<in>P. L (Suc r) v \<noteq> M r v))"
proof -
  define ls0 where "ls0 = replicate n (0::int)"
  have k: "Suc (min bound (n - 1)) = min (Suc bound) n" using n1 by simp
  have mg: "merge = rounds_from (min (Suc bound) n) ls0" unfolding merge_def ls0_def k ..
  note rc = rounds_from_cases[OF linv_zero, of "min (Suc bound) n", folded ls0_def, folded mg]
  show "merge = Return lab \<Longrightarrow> length lab = n \<and> (\<forall>u<n. -2 * int n \<le> lab ! u \<and> lab ! u \<le> 0)
           \<and> feasible E cw P (lf lab)"
    using rc by (simp add: feasible_def floor_def)
  assume neg: "merge = NegCycle"
  show "below_floor \<or> (\<exists>L M. rounds E cw P cs' (min (Suc bound) n) L M
           \<and> (\<forall>r<min (Suc bound) n. \<exists>v\<in>P. L (Suc r) v \<noteq> M r v))"
  proof (cases below_floor)
    case False
    then have all: "\<forall>r<min (Suc bound) n. linv (iter r ls0)
        \<and> (\<exists>v\<in>P. lf (sweep (closure (iter r ls0))) v \<noteq> lf (closure (iter r ls0)) v)"
      using rc neg by blast
    define L where "L r = lf (iter r ls0)" for r
    define M where "M r = lf (closure (iter r ls0))" for r
    have Ls: "L (Suc r) = lf (sweep (closure (iter r ls0)))" for r by (simp add: L_def iter_def)
    have "rounds E cw P cs' (min (Suc bound) n) L M"
      unfolding rounds_def
    proof (intro conjI ballI allI impI)
      fix v assume "v \<in> P"
      then show "L 0 v = 0" using vs_index by (simp add: L_def iter_def ls0_def lf_def P_def)
    next
      fix r assume r: "r < min (Suc bound) n"
      have I: "linv (iter r ls0)" using all r by blast
      then have b: "length (iter r ls0) = n" "\<And>u. u < n \<Longrightarrow> floor \<le> iter r ls0 ! u \<and> iter r ls0 ! u \<le> 0"
        by (auto simp: linv_def)
      show "closure_ok E cw P cs' (L r) (M r)" unfolding L_def M_def by (rule closure_valid[OF b])
      show "sweep_ok E cw P (M r) (L (Suc r))" unfolding Ls M_def by (rule sweep_valid(2)[OF len_closure[OF I]])
    qed
    moreover have "\<forall>r<min (Suc bound) n. \<exists>v\<in>P. L (Suc r) v \<noteq> M r v" using all by (simp add: Ls M_def)
    ultimately show ?thesis by blast
  qed simp
qed

end

end
