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
  "SSSP_Spec.walk (dial.carcs K down) s p i \<Longrightarrow> s < K
   \<Longrightarrow> \<exists>X. Correctness.walk E X \<and> set X \<subseteq> P \<and> hd X = vx s \<and> last X = vx i
          \<and> cost cw X = weight p - off ! s + off ! i"
proof (induction p arbitrary: i rule: rev_induct)
  case Nil
  then have "i = s" by simp
  then show ?case using vx_P[OF Nil.prems(2)] by (intro exI[of _ "[vx s]"]) (simp add: weight_def)
next
  case (snoc q p)
  obtain a b l where q: "q = (a, b, l)" by (cases q)
  have w: "SSSP_Spec.walk (dial.carcs K down) s p a" "(a, b, l) \<in> set (dial.carcs K down)" "b = i"
    using snoc.prems(1) unfolding q walk_snoc_iff by auto
  have a: "a < K" "(b, l) \<in> set (down ! a)" using w(2) carcs_mem by auto
  note av = arc_vertex[OF a]
  obtain X where X: "Correctness.walk E X" "set X \<subseteq> P" "hd X = vx s" "last X = vx a"
    "cost cw X = weight p - off ! s + off ! a" using snoc.IH[OF w(1) snoc.prems(2)] by blast
  have ne: "X \<noteq> []" using X(1) by (simp add: Correctness.walk_def)
  have "Correctness.walk E (X @ [vx b])" using X(1,4) av(2) ne by (simp add: walk_snoc)
  moreover have "set (X @ [vx b]) \<subseteq> P" using X(2) vx_P[OF av(1)] by simp
  moreover have "hd (X @ [vx b]) = vx s" "last (X @ [vx b]) = vx i" using X(3) ne w(3) by simp_all
  moreover have "cost cw (X @ [vx b]) = weight (p @ [q]) - off ! s + off ! i"
    using cost_snoc[OF ne, of cw "vx b"] X(4,5) av(3) w(3) by (simp add: q weight_def)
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
   \<Longrightarrow> \<exists>p t. SSSP_Spec.walk (dial.carcs K down) t0 p t \<and> t < K \<and> vx t = last (x # rest)
         \<and> weight p = cost cw (x # rest) + off ! t0 - off ! t"
proof (induction rest arbitrary: x g j t0)
  case Nil then show ?case by (intro exI[of _ "[]"] exI[of _ t0]) (simp add: weight_def)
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
  obtain p t where pt: "SSSP_Spec.walk (dial.carcs K down) t1 p t" "t < K" "vx t = last (y # rest)"
    "weight p = cost cw (y # rest) + off ! t1 - off ! t"
    using Cons.IH[OF xy(2) P2(1) _ j1(1) t1(2) t1(3) t1(4)] sg by blast
  have "SSSP_Spec.walk (dial.carcs K down) t0 ((t0, t1, cw x y + off ! t0 - off ! t1) # p) t"
    using arc pt(1) by simp
  moreover have "weight ((t0, t1, cw x y + off ! t0 - off ! t1) # p) = cost cw (x # y # rest) + off ! t0 - off ! t"
    using pt(4) by (simp add: weight_Cons)
  ultimately show ?case using pt(2,3) by (intro exI[of _ "(t0, t1, cw x y + off ! t0 - off ! t1) # p"] exI[of _ t]) simp
qed

theorem closure_valid:
  assumes ls: "length ls = n" "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0"
  shows "closure_ok E cw P cs' (lf ls) (lf (closure ls))"
proof -
  obtain key where c: "length key = K"
    "\<And>i. i < K \<Longrightarrow> \<exists>s p. s < K \<and> SSSP_Spec.walk (dial.carcs K down) s p i \<and> key ! i = key0_of ls ! s + weight p"
    "\<And>i s p. i < K \<Longrightarrow> s < K \<Longrightarrow> SSSP_Spec.walk (dial.carcs K down) s p i \<Longrightarrow> key ! i \<le> key0_of ls ! s + weight p"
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
    obtain p t where pt: "SSSP_Spec.walk (dial.carcs K down) t0 p t" "t < K" "vx t = last X"
      "weight p = cost cw X + off ! t0 - off ! t"
      using lift[of x rest "length cs' - 1" j t0] X xr sg j t0(2-4) by auto
    have kt: "key ! t \<le> key0_of ls ! t0 + weight p" by (rule c(3)[OF pt(2) t0(2) pt(1)])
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
      obtain s p where sp: "s < K" "SSSP_Spec.walk (dial.carcs K down) s p i" "key ! i = key0_of ls ! s + weight p"
        using c(2)[OF i(1)] by blast
      obtain X where X: "Correctness.walk E X" "set X \<subseteq> P" "hd X = vx s" "last X = vx i"
        "cost cw X = weight p - off ! s + off ! i" using project[OF sp(2,1)] by blast
      have vi: "vx i = v" using i(2) u(2) by (simp add: vx_def)
      have "lf ls (hd X) = ls ! (orig ! s)" using X(3) vx_P[OF sp(1)] by (simp add: lf_def)
      then have "lf ls (hd X) + cost cw X = lf (closure ls) v"
        using X(5) sp(3) k0[OF sp(1)] i(3) by (simp add: lf_def)
      then show ?thesis using X(1,2,4) vi by (intro exI[of _ X]) simp
    qed
  qed
qed

end

end
