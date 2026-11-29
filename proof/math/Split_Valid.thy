theory Split_Valid
  imports Split_Model Correctness
begin

text \<open>
  The covers \<open>split\<close> returns satisfy both \<open>Correctness.calls.valid_cover\<close> and the volume
  conditions of \<open>Recursion_Cost\<close>. The graph \<open>(E, cw)\<close> is the one both CSRs describe: side 0
  lists out-edges, side 1 in-edges, with costs by edge id. A light core or pad is a ball of
  the search distance in the region left after the earlier cores of its side.
\<close>

locale split_graph = split_call N st0 to0 eid0 st1 to1 eid1 cst mass L S vs d
  for N st0 to0 eid0 st1 to1 eid1 cst mass L S vs d +
  fixes E :: "(nat \<times> nat) set" and cw :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes E0: "\<And>x e. x < N \<Longrightarrow> e \<in> set (out_edges st0 x) \<Longrightarrow> (x, to0 ! e) \<in> E \<and> cst ! (eid0 ! e) = cw x (to0 ! e)"
    and E1: "\<And>y e. y < N \<Longrightarrow> e \<in> set (out_edges st1 y) \<Longrightarrow> (to1 ! e, y) \<in> E \<and> cst ! (eid1 ! e) = cw (to1 ! e) y"
    and E0': "\<And>x y. (x, y) \<in> E \<Longrightarrow> x < N \<and> (\<exists>e \<in> set (out_edges st0 x). to0 ! e = y)"
    and E1': "\<And>x y. (x, y) \<in> E \<Longrightarrow> y < N \<and> (\<exists>e \<in> set (out_edges st1 y). to1 ! e = x)"
    and PN: "P \<subseteq> {..<N}" and dvs: "distinct vs" and Tl: "T \<le> 2 ^ L" and T1: "1 \<le> T"
begin

definition \<delta>s :: "nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> enat" where
  "\<delta>s s B c = bsearch.\<delta> N (sst s) (sto s) (seid s) cst (\<lambda>u. u \<in> P \<and> u \<notin> B) c"

lemma tri0:
  assumes c: "c < N" and xy: "(x, y) \<in> E" and y: "y \<in> P" "y \<notin> B"
  shows "\<delta>s 0 B c y \<le> \<delta>s 0 B c x + enat (nat (cw x y))"
proof -
  interpret Bs: bsearch N "sst 0" "sto 0" "seid 0" cst "\<lambda>u. u \<in> P \<and> u \<notin> B" mass c 0 0
    by unfold_locales (use side_csr c in auto)
  obtain e where e: "x < N" "e \<in> set (out_edges st0 x)" "to0 ! e = y" using E0'[OF xy] by blast
  have s0: "sst 0 = st0" "sto 0 = to0" "seid 0 = eid0" by (simp_all add: sst_def sto_def seid_def)
  have arc: "(x, y, Bs.blen e) \<in> set Bs.A" unfolding Bs.in_A using e y s0 by auto
  have bl: "Bs.blen e = max 0 (cw x y)"
  proof -
    have "Bs.blen e = max 0 (cst ! (seid 0 ! e))" by (rule Bs.blen_def)
    then show ?thesis using E0[OF e(1,2)] e(3) s0 by simp
  qed
  have "Bs.\<delta> y \<le> Bs.\<delta> x + enat (nat (Bs.blen e))" by (rule Bs.\<delta>_tri[OF arc])
  moreover have "nat (Bs.blen e) = nat (cw x y)" using bl by (simp add: max_def)
  ultimately show ?thesis unfolding \<delta>s_def by simp
qed

lemma tri1:
  assumes c: "c < N" and xy: "(x, y) \<in> E" and x: "x \<in> P" "x \<notin> B"
  shows "\<delta>s 1 B c x \<le> enat (nat (cw x y)) + \<delta>s 1 B c y"
proof -
  interpret Bs: bsearch N "sst 1" "sto 1" "seid 1" cst "\<lambda>u. u \<in> P \<and> u \<notin> B" mass c 0 0
    by unfold_locales (use side_csr c in auto)
  obtain e where e: "y < N" "e \<in> set (out_edges st1 y)" "to1 ! e = x" using E1'[OF xy] by blast
  have s1: "sst 1 = st1" "sto 1 = to1" "seid 1 = eid1" by (simp_all add: sst_def sto_def seid_def)
  have arc: "(y, x, Bs.blen e) \<in> set Bs.A" unfolding Bs.in_A using e x s1 by auto
  have bl: "Bs.blen e = max 0 (cw x y)"
  proof -
    have "Bs.blen e = max 0 (cst ! (seid 1 ! e))" by (rule Bs.blen_def)
    then show ?thesis using E1[OF e(1,2)] e(3) s1 by simp
  qed
  have "Bs.\<delta> x \<le> Bs.\<delta> y + enat (nat (Bs.blen e))" by (rule Bs.\<delta>_tri[OF arc])
  moreover have "nat (Bs.blen e) = nat (cw x y)" using bl by (simp add: max_def)
  ultimately show ?thesis unfolding \<delta>s_def by (simp add: add.commute)
qed

lemma upto_set: "sorted (map fst ps) \<Longrightarrow> set (upto r ps) = {p \<in> set ps. fst p \<le> r}"
proof (induction ps)
  case Nil then show ?case by (simp add: upto_def)
next
  case (Cons p ps)
  obtain k x where p: "p = (k, x)" by (cases p)
  show ?case
  proof (cases "k \<le> r")
    case True then show ?thesis using Cons by (auto simp: upto_def p)
  next
    case False
    have "\<forall>q \<in> set ps. r < fst q" using Cons.prems False p by auto
    then show ?thesis using False by (auto simp: upto_def p)
  qed
qed

lemma vol_map_snd: "vol (map snd ps) = vol_pts mass ps"
  by (induction ps) (auto simp: vol_def vol_pts_def)

lemma div_add_ge: "a div m + b div m \<le> (a + b) div (m :: nat)"
  by (subst div_add1_eq) simp

lemma rad_step: "0 < j \<Longrightarrow> fraction d (j - 1) M + d div M \<le> fraction d j M"
proof -
  assume j: "0 < j"
  have "d * j = d * (j - 1) + d" using j by (cases j) simp_all
  then show ?thesis unfolding fraction_eq using div_add_ge[of "d * (j - 1)" M d] by simp
qed

text \<open>A light result in set form: core and pad are distance balls of the region \<open>P - B\<close>.\<close>

lemma light_sets:
  assumes m: "marks_ok m" and c: "c \<in> P" "c \<notin> B" and r: "sh_light s B b c m = (Light cn pn, pts, m')"
  shows "\<exists>\<kappa> \<rho>. set (map snd (take cn pts)) = {v \<in> P - B. \<delta>s s B c v \<le> enat \<kappa>}
     \<and> set (map snd (take pn pts)) = {v \<in> P - B. \<delta>s s B c v \<le> enat \<rho>}
     \<and> \<kappa> + (d div (64 * S) + 1) \<le> \<rho> + 1 \<and> \<rho> \<le> d div 64
     \<and> vol (map snd (take cn pts)) < (T + 7) div 8
     \<and> vol (map snd (take pn pts)) - vol (map snd (take cn pts))
         \<le> fraction (vol (map snd (take cn pts))) (bits (T div vol (map snd (take cn pts))) - 1) (24 * L)
     \<and> distinct (map snd (take pn pts)) \<and> distinct (map snd (take cn pts))"
proof -
  have cN: "c < N" using c PN by auto
  obtain inc where bl: "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m = (m', pts, inc)"
    and res: "Light cn pn = shells.lsearch mass pts inc d S L T 0"
    using r by (cases "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m") (simp add: sh_light_def)
  have cap0: "0 \<le> int (d div 64)" by simp
  note bc = ball_call[OF m cN cap0 bl]
  interpret Bs: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>u. u \<in> P \<and> u \<notin> B" mass c "int (d div 64)" 0
    by unfold_locales (use side_csr cN in auto)
  note pp = bc(2)[unfolded Bs.ball_post_def]
  interpret Sh: shells mass pts inc d S L T .
  obtain j where j: "j \<le> S" "Sh.light_at j" "\<not> inc_le inc (Sh.rad j)" "cn = Sh.cnt (j - 1)" "pn = Sh.cnt j"
    "Sh.sz (j - 1) < (T + 7) div 8"
    using Sh.lsearch_light[OF res[symmetric]] by auto
  have j0: "0 < j" using j(2) by (simp add: Sh.light_at_def)
  have S0: "0 < S" using L by (simp add: S)
  have radS: "Sh.rad i \<le> int (d div 64)" if "i \<le> S" for i
  proof -
    have "d * i div (64 * S) \<le> d * S div (64 * S)" using that by (intro div_le_mono) simp
    then show ?thesis using S0 by (simp add: Sh.rad_def fraction_eq)
  qed
  have sorted: "sorted (map fst pts)" "distinct (map snd pts)" using pp by simp_all
  have compl: "\<forall>x<N. \<forall>d'. Bs.\<delta> x = enat d' \<longrightarrow> int d' \<le> int (d div 64) \<longrightarrow> (\<forall>K. inc = Some K \<longrightarrow> int d' < K)
      \<longrightarrow> x \<in> snd ` set pts" using pp by (elim conjE) assumption
  have exact: "\<forall>(k, x) \<in> set pts. x < N \<and> 0 \<le> k \<and> k \<le> int (d div 64) \<and> Bs.\<delta> x = enat (nat k)"
    using pp by (elim conjE) assumption
  have ballset: "set (map snd (upto r pts)) = {v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)}"
    if r: "0 \<le> r" "r \<le> Sh.rad j" for r
  proof
    show "set (map snd (upto r pts)) \<subseteq> {v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)}"
    proof
      fix x assume "x \<in> set (map snd (upto r pts))"
      then obtain k where kx: "(k, x) \<in> set pts" "k \<le> r" using upto_set[OF sorted(1)] by force
      have "x \<in> P - B" using ball_points_ok[OF bc(2) cN cap0 kx(1)] c by auto
      moreover have "Bs.\<delta> x = enat (nat k)" using exact kx(1) by auto
      ultimately show "x \<in> {v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)}"
        using kx(2) by (simp add: \<delta>s_def)
    qed
  next
    show "{v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)} \<subseteq> set (map snd (upto r pts))"
    proof
      fix v assume v: "v \<in> {v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)}"
      then obtain d' where d': "Bs.\<delta> v = enat d'" "d' \<le> nat r"
        by (cases "Bs.\<delta> v") (auto simp: \<delta>s_def)
      have vN: "v < N" using v PN by auto
      have "int d' \<le> int (d div 64)" using d'(2) r radS[OF j(1)] by linarith
      moreover have "\<forall>K. inc = Some K \<longrightarrow> int d' < K"
        using j(3) d'(2) r by (auto simp: inc_le_def)
      ultimately have "v \<in> snd ` set pts" using compl vN d'(1) by blast
      then obtain k where kv: "(k, v) \<in> set pts" by force
      have "0 \<le> k" "Bs.\<delta> v = enat (nat k)" using exact kv by auto
      then have "k = int d'" using d'(1) by simp
      then have "(k, v) \<in> set (upto r pts)" using upto_set[OF sorted(1)] kv d'(2) r by auto
      then show "v \<in> set (map snd (upto r pts))" by force
    qed
  qed
  define r1 where "r1 = Sh.rad (j - 1)"
  define r2 where "r2 = Sh.rad j"
  have r12: "0 \<le> r1" "r1 \<le> r2" "0 \<le> r2" using Sh.rad_mono[of "j - 1" j] by (auto simp: r1_def r2_def Sh.rad_def)
  have tc: "take cn pts = upto r1 pts" "take pn pts = upto r2 pts"
    using j(4,5) take_upto by (simp_all add: Sh.cnt_def r1_def r2_def)
  have "nat r1 + d div (64 * S) \<le> nat r2"
    using rad_step[OF j0, of "64 * S"] by (simp add: r1_def r2_def Sh.rad_def)
  moreover have "nat r2 \<le> d div 64" using radS[OF j(1)] by (simp add: r2_def)
  moreover have "vol (map snd (take cn pts)) = Sh.sz (j - 1)" "vol (map snd (take pn pts)) = Sh.sz j"
    using tc by (simp_all add: vol_map_snd Sh.sz_def r1_def r2_def)
  moreover have "distinct (map snd (take pn pts))" "distinct (map snd (take cn pts))"
    using sorted(2) by (simp_all add: take_map[symmetric])
  ultimately show ?thesis
    using ballset[of r1] ballset[of r2] r12 tc j(2,6) j0 unfolding Sh.light_at_def r2_def
    by (intro exI[of _ "nat r1"] exI[of _ "nat r2"]) (auto simp: r2_def)
qed

lemma ball_upto_set:
  assumes m: "marks_ok m" and c: "c \<in> P" "c \<notin> B" and cap: "0 \<le> cap"
    and bl: "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) cap b c m = (m', pts, inc)"
    and r: "0 \<le> r" "r \<le> cap" "\<not> inc_le inc r"
  shows "set (map snd (upto r pts)) = {v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)}"
    "sorted (map fst pts)" "distinct (map snd pts)"
    "vol_pts mass pts \<le> b"
proof -
  have cN: "c < N" using c PN by auto
  note bc = ball_call[OF m cN cap bl]
  interpret Bs: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>u. u \<in> P \<and> u \<notin> B" mass c cap 0
    by unfold_locales (use side_csr cN cap in auto)
  note pp = bc(2)[unfolded Bs.ball_post_def]
  show sorted: "sorted (map fst pts)" "distinct (map snd pts)" using pp by simp_all
  show "vol_pts mass pts \<le> b" using pp by (simp add: vol_pts_def)
  have compl: "\<forall>x<N. \<forall>d'. Bs.\<delta> x = enat d' \<longrightarrow> int d' \<le> cap \<longrightarrow> (\<forall>K. inc = Some K \<longrightarrow> int d' < K)
      \<longrightarrow> x \<in> snd ` set pts" using pp by (elim conjE) assumption
  have exact: "\<forall>(k, x) \<in> set pts. x < N \<and> 0 \<le> k \<and> k \<le> cap \<and> Bs.\<delta> x = enat (nat k)"
    using pp by (elim conjE) assumption
  show "set (map snd (upto r pts)) = {v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)}"
  proof
    show "set (map snd (upto r pts)) \<subseteq> {v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)}"
    proof
      fix x assume "x \<in> set (map snd (upto r pts))"
      then obtain k where kx: "(k, x) \<in> set pts" "k \<le> r" using upto_set[OF sorted(1)] by force
      have "x \<in> P - B" using ball_points_ok[OF bc(2) cN cap kx(1)] c by auto
      moreover have "Bs.\<delta> x = enat (nat k)" using exact kx(1) by auto
      ultimately show "x \<in> {v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)}"
        using kx(2) by (simp add: \<delta>s_def)
    qed
  next
    show "{v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)} \<subseteq> set (map snd (upto r pts))"
    proof
      fix v assume v: "v \<in> {v \<in> P - B. \<delta>s s B c v \<le> enat (nat r)}"
      then obtain d' where d': "Bs.\<delta> v = enat d'" "d' \<le> nat r"
        by (cases "Bs.\<delta> v") (auto simp: \<delta>s_def)
      have vN: "v < N" using v PN by auto
      have "int d' \<le> cap" using d'(2) r by linarith
      moreover have "\<forall>K. inc = Some K \<longrightarrow> int d' < K" using r(3) d'(2) r(1) by (auto simp: inc_le_def)
      ultimately have "v \<in> snd ` set pts" using compl vN d'(1) by blast
      then obtain k where kv: "(k, v) \<in> set pts" by force
      have "0 \<le> k" "Bs.\<delta> v = enat (nat k)" using exact kv by auto
      then have "k = int d'" using d'(1) by simp
      then have "(k, v) \<in> set (upto r pts)" using upto_set[OF sorted(1)] kv d'(2) r by auto
      then show "v \<in> set (map snd (upto r pts))" by force
    qed
  qed
qed

text \<open>Banning vertices only lengthens distances.\<close>

lemma \<delta>s_mono: "c < N \<Longrightarrow> \<delta>s s {} c v \<le> \<delta>s s B c v"
proof -
  assume cN: "c < N"
  interpret Bs: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>u. u \<in> P \<and> u \<notin> B" mass c 0 0
    by unfold_locales (use side_csr cN in auto)
  interpret B0: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>u. u \<in> P" mass c 0 0
    by unfold_locales (use side_csr cN in auto)
  have sub: "set Bs.A \<subseteq> set B0.A" unfolding Bs.A_def B0.A_def by auto
  have walks: "SSSP_Spec.walk Bs.A x p y \<Longrightarrow> SSSP_Spec.walk B0.A x p y" for x p y
  proof (induction p arbitrary: x)
    case Nil then show ?case by simp
  next
    case (Cons q p) then show ?case using sub by (cases q) auto
  qed
  have "B0.\<delta> v \<le> Bs.\<delta> v"
    unfolding Bs.\<delta>_def B0.\<delta>_def by (rule INF_superset_mono) (auto intro: walks)
  then show ?thesis by (simp add: \<delta>s_def)
qed

text \<open>A search walk of weight \<open>w\<close> is a walk of \<open>E\<close> of positive cost \<open>w\<close>, forward on side 0 and
  backward on side 1.\<close>

lemma walk_out:
  assumes cN: "c < N"
  shows "SSSP_Spec.walk (bsearch.A N st0 to0 eid0 cst ok) c p y
     \<Longrightarrow> \<exists>R. Correctness.walk E R \<and> hd R = c \<and> last R = y \<and> posc cw R = nat (weight p)"
proof (induction p arbitrary: y rule: rev_induct)
  case Nil then show ?case by (intro exI[of _ "[c]"]) (simp add: Correctness.walk_def posc_def weight_def)
next
  case (snoc q p)
  interpret Bs: bsearch N st0 to0 eid0 cst ok mass c 0 0 by unfold_locales (use csr0 cN in auto)
  obtain a b l where q: "q = (a, b, l)" by (cases q)
  have w: "SSSP_Spec.walk Bs.A c p a" "(a, b, l) \<in> set Bs.A" "b = y"
    using snoc.prems unfolding q walk_snoc_iff by auto
  obtain e where e: "a < N" "e \<in> set (out_edges st0 a)" "b = to0 ! e" "l = Bs.blen e"
    using w(2) by (auto simp: Bs.in_A)
  have Ee: "(a, b) \<in> E" "cst ! (eid0 ! e) = cw a b" using E0[OF e(1,2)] e(3) by auto
  have l: "nat l = nat (cw a b)" using e(4) Ee(2) by (simp add: Bs.blen_def max_def)
  obtain R where R: "Correctness.walk E R" "hd R = c" "last R = a" "posc cw R = nat (weight p)"
    using snoc.IH[OF w(1)] by blast
  have "Correctness.walk E (R @ [b])" "hd (R @ [b]) = c" "last (R @ [b]) = y"
    using R Ee(1) w(3) by (auto simp: Correctness.walk_def edges_of_snoc)
  moreover have "posc cw (R @ [b]) = nat (weight (p @ [q]))"
  proof -
    have Rne: "R \<noteq> []" using R(1) by (simp add: Correctness.walk_def)
    have "posc cw (R @ [b]) = posc cw R + nat (cw a b)" using posc_snoc[OF Rne, of cw b] R(3) by simp
    moreover have "weight (p @ [q]) = weight p + l" by (simp add: q weight_def)
    moreover have "0 \<le> weight p" "0 \<le> l" using Bs.A_walk_nonneg[OF w(1)] e(4) Bs.blen_nonneg by auto
    ultimately show ?thesis using R(4) l by (simp add: nat_add_distrib)
  qed
  ultimately show ?case by blast
qed

lemma walk_in:
  assumes cN: "c < N"
  shows "SSSP_Spec.walk (bsearch.A N st1 to1 eid1 cst ok) c p y
     \<Longrightarrow> \<exists>R. Correctness.walk E R \<and> hd R = y \<and> last R = c \<and> posc cw R = nat (weight p)"
proof (induction p arbitrary: y rule: rev_induct)
  case Nil then show ?case by (intro exI[of _ "[c]"]) (simp add: Correctness.walk_def posc_def weight_def)
next
  case (snoc q p)
  interpret Bs: bsearch N st1 to1 eid1 cst ok mass c 0 0 by unfold_locales (use csr1 cN in auto)
  obtain a b l where q: "q = (a, b, l)" by (cases q)
  have w: "SSSP_Spec.walk Bs.A c p a" "(a, b, l) \<in> set Bs.A" "b = y"
    using snoc.prems unfolding q walk_snoc_iff by auto
  obtain e where e: "a < N" "e \<in> set (out_edges st1 a)" "b = to1 ! e" "l = Bs.blen e"
    using w(2) by (auto simp: Bs.in_A)
  have Ee: "(b, a) \<in> E" "cst ! (eid1 ! e) = cw b a" using E1[OF e(1,2)] e(3) by auto
  have l: "nat l = nat (cw b a)" using e(4) Ee(2) by (simp add: Bs.blen_def max_def)
  obtain R where R: "Correctness.walk E R" "hd R = a" "last R = c" "posc cw R = nat (weight p)"
    using snoc.IH[OF w(1)] by blast
  obtain R' where R': "R = a # R'" using R(1,2) by (cases R) (auto simp: Correctness.walk_def)
  have "Correctness.walk E (b # R)" using R(1) R' Ee(1) by simp
  moreover have "hd (b # R) = y" "last (b # R) = c" using w(3) R(3) R' by auto
  moreover have "posc cw (b # R) = nat (weight (p @ [q]))"
  proof -
    have "posc cw (b # R) = nat (cw b a) + posc cw R" using R' by simp
    moreover have "weight (p @ [q]) = weight p + l" by (simp add: q weight_def)
    moreover have "0 \<le> weight p" "0 \<le> l" using Bs.A_walk_nonneg[OF w(1)] e(4) Bs.blen_nonneg by auto
    ultimately show ?thesis using R(4) l by (simp add: nat_add_distrib)
  qed
  ultimately show ?case by blast
qed

subsection \<open>Heavy covers\<close>

definition heavy_fact :: "nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> bool" where
  "heavy_fact s B c \<longleftrightarrow> (T + 7) div 8 \<le> sum (\<lambda>v. mass ! v) {v \<in> P - B. \<delta>s s B c v \<le> enat (d div 64)}"

lemma S_pos: "0 < S" using L by (simp add: S)

lemma rad_le: "j \<le> S \<Longrightarrow> int (fraction d j (64 * S)) \<le> int (d div 64)"
proof -
  assume "j \<le> S"
  then have "d * j div (64 * S) \<le> d * S div (64 * S)" by (intro div_le_mono) simp
  then show ?thesis using S_pos by (simp add: fraction_eq)
qed

lemma vol_set_upto:
  assumes "distinct (map snd ps)" "set (map snd (upto r ps)) = X"
  shows "vol_pts mass (upto r ps) = sum (\<lambda>v. mass ! v) X"
proof -
  have "distinct (map snd (upto r ps))"
    using assms(1) take_upto[of r ps] by (metis distinct_take take_map)
  then show ?thesis using assms(2) vol_eq_sum vol_map_snd by metis
qed

lemma sh_heavy:
  assumes m: "marks_ok m" and c: "c \<in> P" "c \<notin> B" and r: "sh_light s B b c m = (Heavy, pts, m')"
  shows "heavy_fact s B c"
proof -
  have cN: "c < N" using c PN by auto
  obtain inc where bl: "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m = (m', pts, inc)"
    and res: "Heavy = shells.lsearch mass pts inc d S L T 0"
    using r by (cases "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m") (simp add: sh_light_def)
  interpret Sh: shells mass pts inc d S L T .
  obtain i where i: "i \<le> S" "\<not> inc_le inc (Sh.rad i)" "(T + 7) div 8 \<le> Sh.sz i"
    using Sh.lsearch_heavy[OF res[symmetric]] by auto
  have ri: "0 \<le> Sh.rad i" "Sh.rad i \<le> int (d div 64)" using rad_le[OF i(1)] by (simp_all add: Sh.rad_def)
  have cap0: "0 \<le> int (d div 64)" by simp
  note bu = ball_upto_set[OF m c cap0 bl ri(1) ri(2) i(2)]
  have "Sh.sz i = sum (\<lambda>v. mass ! v) {v \<in> P - B. \<delta>s s B c v \<le> enat (nat (Sh.rad i))}"
    unfolding Sh.sz_def by (rule vol_set_upto[OF bu(3) bu(1)])
  also have "\<dots> \<le> sum (\<lambda>v. mass ! v) {v \<in> P - B. \<delta>s s B c v \<le> enat (d div 64)}"
  proof (rule sum_mono2)
    show "finite {v \<in> P - B. \<delta>s s B c v \<le> enat (d div 64)}" by (simp add: P_def)
    show "{v \<in> P - B. \<delta>s s B c v \<le> enat (nat (Sh.rad i))} \<subseteq> {v \<in> P - B. \<delta>s s B c v \<le> enat (d div 64)}"
      using ri(2) order_trans[of _ "enat (nat (Sh.rad i))" "enat (d div 64)"] by fastforce
  qed simp
  finally show ?thesis using i(3) by (simp add: heavy_fact_def)
qed

lemma try_heavy:
  assumes c: "c < N" "c \<in> P" "c \<notin> B0" "c \<notin> B1"
  shows "marks_ok m \<Longrightarrow> (h0 \<Longrightarrow> heavy_fact 0 B0 c) \<Longrightarrow> (h1 \<Longrightarrow> heavy_fact 1 B1 c)
    \<Longrightarrow> try_center f h0 h1 b c B0 B1 m = (BothHeavy, m') \<Longrightarrow> heavy_fact 0 B0 c \<and> heavy_fact 1 B1 c"
proof (induction f arbitrary: h0 h1 b m)
  case 0 then show ?case by simp
next
  case (Suc f)
  note m = Suc.prems(1)
  obtain r0 p0 m1 where e0: "(if h0 then (Heavy, [], m) else sh_light 0 B0 b c m) = (r0, p0, m1)"
    by (cases "if h0 then (Heavy, [], m) else sh_light 0 B0 b c m")
  note s0 = side_step[OF m c(1,2) dvs PN Tl e0]
  have f0: "h0 \<or> r0 = Heavy \<Longrightarrow> heavy_fact 0 B0 c"
  proof -
    assume "h0 \<or> r0 = Heavy"
    then show ?thesis
    proof
      assume "h0" then show ?thesis by (rule Suc.prems(2))
    next
      assume r0: "r0 = Heavy"
      show ?thesis
      proof (cases h0)
        case True then show ?thesis by (rule Suc.prems(2))
      next
        case False then show ?thesis using sh_heavy[OF m c(2,3)] e0 r0 by simp
      qed
    qed
  qed
  have nl0: "\<not> (\<exists>cn pn. r0 = Light cn pn)"
  proof
    assume "\<exists>cn pn. r0 = Light cn pn"
    then obtain cn pn where r0: "r0 = Light cn pn" by blast
    show False using Suc.prems(4) e0 r0 by simp
  qed
  obtain r1 p1 m2 where e1: "(if h1 then (Heavy, [], m1) else sh_light 1 B1 b c m1) = (r1, p1, m2)"
    by (cases "if h1 then (Heavy, [], m1) else sh_light 1 B1 b c m1")
  note s1 = side_step[OF s0(1) c(1,2) dvs PN Tl e1]
  have f1: "h1 \<or> r1 = Heavy \<Longrightarrow> heavy_fact 1 B1 c"
  proof -
    assume "h1 \<or> r1 = Heavy"
    then show ?thesis
    proof
      assume "h1" then show ?thesis by (rule Suc.prems(3))
    next
      assume r1: "r1 = Heavy"
      show ?thesis
      proof (cases h1)
        case True then show ?thesis by (rule Suc.prems(3))
      next
        case False then show ?thesis using sh_heavy[OF s0(1) c(2,4)] e1 r1 by simp
      qed
    qed
  qed
  have X: "try_center (Suc f) h0 h1 b c B0 B1 m
      = (case r1 of Light cn pn \<Rightarrow> (Accept 1 (map snd (take cn p1)) (map snd (take pn p1)), m2)
         | Fail \<Rightarrow> (Stuck, m2)
         | _ \<Rightarrow> (if (h0 \<or> r0 = Heavy) \<and> (h1 \<or> r1 = Heavy) then (BothHeavy, m2)
                else try_center f (h0 \<or> r0 = Heavy) (h1 \<or> r1 = Heavy) (min (2 * b) T) c B0 B1 m2))"
  proof (cases r0)
    case Heavy then show ?thesis using e0 e1 unfolding Heavy by simp
  next
    case Unfinished
    then have h0F: "h0 = False" using s0(3) by auto
    show ?thesis using e0 e1 unfolding Unfinished h0F by simp
  qed (use nl0 s0(2) in auto)
  show ?case
  proof (cases "(h0 \<or> r0 = Heavy) \<and> (h1 \<or> r1 = Heavy)")
    case True then show ?thesis using f0 f1 by simp
  next
    case False
    have rec: "try_center f (h0 \<or> r0 = Heavy) (h1 \<or> r1 = Heavy) (min (2 * b) T) c B0 B1 m2 = (BothHeavy, m')"
      using Suc.prems(4) unfolding X using False s1(2) by (cases r1) auto
    show ?thesis by (rule Suc.IH[OF s1(1) f0 f1 rec])
  qed
qed

lemma heavy_ball_sets:
  assumes m: "marks_ok m" and c: "c \<in> P"
    and bl: "ball s (\<lambda>u. u \<in> P) (int (d div 32)) T c m = (m', pts, inc)"
    and hs: "hshells.hsearch mass pts d (384 * L) T 1 = Some (cn, pn)"
  shows "\<exists>\<kappa> \<rho>. set (map snd (take cn pts)) = {v \<in> P. \<delta>s s {} c v \<le> enat \<kappa>}
     \<and> set (map snd (take pn pts)) = {v \<in> P. \<delta>s s {} c v \<le> enat \<rho>}
     \<and> \<kappa> + (d div (64 * S) + 1) \<le> \<rho> + 1 \<and> d div 64 \<le> \<kappa> \<and> \<rho> \<le> d div 32
     \<and> sum (\<lambda>v. mass ! v) (set (map snd (take pn pts))) - sum (\<lambda>v. mass ! v) (set (map snd (take cn pts)))
         \<le> T div (384 * L)"
proof -
  have cN: "c < N" using c PN by auto
  define h where "h = 384 * L"
  have h0: "0 < h" using L by (simp add: h_def)
  have hS: "h \<le> S" using L by (simp add: h_def S)
  have bl': "ball s (\<lambda>u. u \<in> P \<and> u \<notin> {}) (int (d div 32)) T c m = (m', pts, inc)" using bl by simp
  have cap0: "0 \<le> int (d div 32)" by simp
  have "sum (\<lambda>v. mass ! v) P \<le> T" using vol_eq_sum[OF dvs] by (simp add: T_def P_def)
  then have inc: "inc = None"
    using ball_call_complete[OF m cN cap0 _ c _ _ bl] PN by (auto simp: P_def)
  interpret Hs: hshells mass pts d h T .
  obtain i where i: "1 \<le> i" "i \<le> h" "cn = Hs.hcnt (i - 1)" "pn = Hs.hcnt i" "Hs.hsz i - Hs.hsz (i - 1) \<le> T div h"
    using Hs.hsearch_some[of 1 cn pn] hs by (auto simp: h_def)
  have hr0: "Hs.hrad 0 = int (d div 64)" using Hs.hrad_0[OF h0] .
  have hrh: "Hs.hrad h = int (d div 32)"
  proof -
    have "d * (h + h) div (64 * h) = d div 32"
    proof -
      have e: "d * (h + h) = (2 * d) * h" by (simp add: algebra_simps)
      have "d * (h + h) div (64 * h) = (2 * d) * h div (64 * h)" by (simp only: e)
      also have "\<dots> = (2 * d) div 64" using h0 by (intro div_mult_mult2) simp
      also have "\<dots> = (2 * d) div (2 * 32)" by simp
      also have "\<dots> = d div 32" by (intro div_mult_mult1) simp
      finally show ?thesis .
    qed
    then show ?thesis by (simp add: Hs.hrad_def fraction_eq)
  qed
  define r1 where "r1 = Hs.hrad (i - 1)"
  define r2 where "r2 = Hs.hrad i"
  have r: "int (d div 64) \<le> r1" "r1 \<le> r2" "r2 \<le> int (d div 32)"
    using Hs.hrad_mono[of 0 "i - 1"] Hs.hrad_mono[of "i - 1" i] Hs.hrad_mono[of i h] i(2) hr0 hrh
    by (auto simp: r1_def r2_def)
  have nl: "\<not> inc_le inc r" for r using inc by (simp add: inc_le_def)
  have r0: "0 \<le> r1" using r by linarith
  have cne: "c \<notin> {}" by simp
  have r1c: "r1 \<le> int (d div 32)" using r by linarith
  have r20: "0 \<le> r2" using r r0 by linarith
  note bu1 = ball_upto_set[OF m c cne cap0 bl' r0 r1c nl] and bu2 = ball_upto_set[OF m c cne cap0 bl' r20 r(3) nl]
  have s1: "set (map snd (upto r1 pts)) = {v \<in> P. \<delta>s s {} c v \<le> enat (nat r1)}" using bu1 r by simp
  have s2: "set (map snd (upto r2 pts)) = {v \<in> P. \<delta>s s {} c v \<le> enat (nat r2)}" using bu2 r r0 by simp
  have tc: "take cn pts = upto r1 pts" "take pn pts = upto r2 pts"
    using i(3,4) take_upto by (simp_all add: Hs.hcnt_def r1_def r2_def)
  have step: "fraction d (h + (i - 1)) (64 * h) + d div (64 * h) \<le> fraction d (h + i) (64 * h)"
    using rad_step[of "h + i" "64 * h"] i(1) by simp
  have "d div (64 * S) \<le> d div (64 * h)" using hS h0 by (intro div_le_mono2) simp_all
  then have w: "nat r1 + (d div (64 * S) + 1) \<le> nat r2 + 1" using step by (simp add: r1_def r2_def Hs.hrad_def)
  have dist: "distinct (map snd pts)" using bu1(3) .
  have "Hs.hsz i = sum (\<lambda>v. mass ! v) (set (map snd (take pn pts)))"
    unfolding Hs.hsz_def using vol_set_upto[OF dist] tc r2_def by simp
  moreover have "Hs.hsz (i - 1) = sum (\<lambda>v. mass ! v) (set (map snd (take cn pts)))"
    unfolding Hs.hsz_def using vol_set_upto[OF dist] tc r1_def by simp
  ultimately have vols: "sum (\<lambda>v. mass ! v) (set (map snd (take pn pts))) - sum (\<lambda>v. mass ! v) (set (map snd (take cn pts)))
      \<le> T div (384 * L)" using i(5) by (simp add: h_def)
  show ?thesis
    using s1 s2 tc w r vols by (intro exI[of _ "nat r1"] exI[of _ "nat r2"]) auto
qed

lemma walk_join:
  assumes "Correctness.walk E R1" "last R1 = z" "Correctness.walk E R2" "hd R2 = z"
  shows "Correctness.walk E (butlast R1 @ R2) \<and> hd (butlast R1 @ R2) = hd R1 \<and> last (butlast R1 @ R2) = last R2
    \<and> posc cw (butlast R1 @ R2) = posc cw R1 + posc cw R2"
proof -
  have n1: "R1 \<noteq> []" "R2 \<noteq> []" using assms(1,3) by (auto simp: Correctness.walk_def)
  obtain R2' where r2: "R2 = z # R2'" using n1(2) assms(4) by (cases R2) auto
  have r1: "R1 = butlast R1 @ [z]" using append_butlast_last_id[OF n1(1)] assms(2) by simp
  have "Correctness.walk E (butlast R1 @ z # R2')"
    using assms(1,3) r1 r2 Correctness.walk_append[of E "butlast R1" z R2'] by simp
  moreover have "posc cw (butlast R1 @ z # R2') = posc cw R1 + posc cw R2"
    using posc_append[of cw "butlast R1" z R2'] r1 r2 by simp
  moreover have "hd (butlast R1 @ z # R2') = hd R1" using r1 by (cases "butlast R1") simp_all
  moreover have "last (butlast R1 @ z # R2') = last R2" using r2 by simp
  ultimately show ?thesis using r2 by simp
qed

lemma ball_walk:
  assumes cN: "c < N" and v: "\<delta>s s B c v \<le> enat r"
  shows "s = 0 \<Longrightarrow> \<exists>R. Correctness.walk E R \<and> hd R = c \<and> last R = v \<and> posc cw R \<le> r"
    "s = 1 \<Longrightarrow> \<exists>R. Correctness.walk E R \<and> hd R = v \<and> last R = c \<and> posc cw R \<le> r"
proof -
  interpret Bs: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>u. u \<in> P \<and> u \<notin> B" mass c 0 0
    by unfold_locales (use side_csr cN in auto)
  obtain k where k: "Bs.\<delta> v = enat k" "k \<le> r" using v by (cases "Bs.\<delta> v") (auto simp: \<delta>s_def)
  obtain p where p: "SSSP_Spec.walk Bs.A c p v" "nat (weight p) = k" using Bs.\<delta>_attained[OF k(1)] by blast
  show "s = 0 \<Longrightarrow> \<exists>R. Correctness.walk E R \<and> hd R = c \<and> last R = v \<and> posc cw R \<le> r"
    using walk_out[OF cN, of "\<lambda>u. u \<in> P \<and> u \<notin> B" p v] p k by (auto simp: sst_def sto_def seid_def Bs.A_def)
  show "s = 1 \<Longrightarrow> \<exists>R. Correctness.walk E R \<and> hd R = v \<and> last R = c \<and> posc cw R \<le> r"
    using walk_in[OF cN, of "\<lambda>u. u \<in> P \<and> u \<notin> B" p v] p k by (auto simp: sst_def sto_def seid_def Bs.A_def)
qed

theorem heavy_valid:
  assumes m: "marks_ok m" and c: "c \<in> P" and hf: "heavy_fact 0 B0 c" "heavy_fact 1 B1 c"
    and hc: "heavy_cover c m = (Some cover, m')"
    and dd: "d = min d0 (4 * card P)" and S1: "1 \<le> S"
  shows "calls.valid_cover E cw S P d0 (map (set \<circ> fst) cover) (map (\<lambda>(_, half). if half then d div 2 else d) cover)"
    "recursion U (\<lambda>v. mass ! v) L \<Longrightarrow> map piece cs = map (set \<circ> fst) cover
       \<Longrightarrow> (\<forall>i<length cover. dpar (cs ! i) \<le> (if snd (cover ! i) then d div 2 else d))
       \<Longrightarrow> recursion.heavy_split (\<lambda>v. mass ! v) L P d cs"
proof -
  have cN: "c < N" using c PN by auto
  obtain m1 pso inco where b0: "ball 0 (\<lambda>u. u \<in> P) (int (d div 32)) T c m = (m1, pso, inco)"
    by (cases "ball 0 (\<lambda>u. u \<in> P) (int (d div 32)) T c m")
  obtain ocn opn where h0: "hshells.hsearch mass pso d (384 * L) T 1 = Some (ocn, opn)"
    using hc b0 by (cases "hshells.hsearch mass pso d (384 * L) T 1") (auto simp: heavy_cover_def)
  have cap0: "0 \<le> int (d div 32)" by simp
  have m1: "marks_ok m1" using ball_call[OF m cN cap0 b0] by simp
  obtain m2 psi inci where b1: "ball 1 (\<lambda>u. u \<in> P) (int (d div 32)) T c m1 = (m2, psi, inci)"
    by (cases "ball 1 (\<lambda>u. u \<in> P) (int (d div 32)) T c m1")
  obtain icn ipn where h1: "hshells.hsearch mass psi d (384 * L) T 1 = Some (icn, ipn)"
    using hc b0 h0 b1 by (cases "hshells.hsearch mass psi d (384 * L) T 1") (auto simp: heavy_cover_def)
  define ocv where "ocv = map snd (take ocn pso)"
  define opv where "opv = map snd (take opn pso)"
  define icv where "icv = map snd (take icn psi)"
  define ipv where "ipv = map snd (take ipn psi)"
  have cov: "cover = [(filter (\<lambda>v. v \<notin> set icv) opv, False), (filter (\<lambda>v. v \<in> set ipv) opv, True),
                      (filter (\<lambda>v. v \<notin> set ocv) vs, False)]"
    using hc b0 h0 b1 h1 by (simp add: heavy_cover_def Let_def ocv_def opv_def icv_def ipv_def)
  obtain \<kappa>o \<rho>o where so: "set ocv = {v \<in> P. \<delta>s 0 {} c v \<le> enat \<kappa>o}" "set opv = {v \<in> P. \<delta>s 0 {} c v \<le> enat \<rho>o}"
    "\<kappa>o + (d div (64 * S) + 1) \<le> \<rho>o + 1" "d div 64 \<le> \<kappa>o" "\<rho>o \<le> d div 32"
    "sum (\<lambda>v. mass ! v) (set opv) - sum (\<lambda>v. mass ! v) (set ocv) \<le> T div (384 * L)"
    using heavy_ball_sets[OF m c b0 h0] unfolding ocv_def opv_def by blast
  obtain \<kappa>i \<rho>i where si: "set icv = {v \<in> P. \<delta>s 1 {} c v \<le> enat \<kappa>i}" "set ipv = {v \<in> P. \<delta>s 1 {} c v \<le> enat \<rho>i}"
    "\<kappa>i + (d div (64 * S) + 1) \<le> \<rho>i + 1" "d div 64 \<le> \<kappa>i" "\<rho>i \<le> d div 32"
    "sum (\<lambda>v. mass ! v) (set ipv) - sum (\<lambda>v. mass ! v) (set icv) \<le> T div (384 * L)"
    using heavy_ball_sets[OF m1 c b1 h1] unfolding icv_def ipv_def by blast
  define t where "t = d div (64 * S) + 1"
  interpret HB: heavy_balls E cw P "\<delta>s 0 {} c" "\<delta>s 1 {} c" \<kappa>o \<rho>o \<kappa>i \<rho>i t
  proof
    show "\<kappa>o + t \<le> \<rho>o + 1" "\<kappa>i + t \<le> \<rho>i + 1" "1 \<le> t" using so(3) si(3) by (simp_all add: t_def)
    show "\<delta>s 0 {} c y \<le> \<delta>s 0 {} c x + enat (nat (cw x y))" if "x \<in> P" "y \<in> P" "(x, y) \<in> E" for x y
      using tri0[OF cN that(3) that(2)] by simp
    show "\<delta>s 1 {} c x \<le> enat (nat (cw x y)) + \<delta>s 1 {} c y" if "x \<in> P" "y \<in> P" "(x, y) \<in> E" for x y
      using tri1[OF cN that(3) that(1)] by simp
  qed
  have sets: "map (set \<circ> fst) cover = HB.cs"
    unfolding cov HB.cs_def HB.oc_def HB.op_def HB.ic_def HB.ip_def using so(1,2) si(1,2)
    by (auto simp: P_def)
  interpret Cl: calls E cw S using S1 by unfold_locales
  have dP: "Cl.dP P d0 = d" by (simp add: Cl.dP_def dd)
  have wd: "wd_le E cw (HB.op \<inter> HB.ip) (d div 2)"
    unfolding wd_le_def
  proof (intro ballI)
    fix x y assume x: "x \<in> HB.op \<inter> HB.ip" and y: "y \<in> HB.op \<inter> HB.ip"
    have xi: "\<delta>s 1 {} c x \<le> enat \<rho>i" using x unfolding HB.ip_def by blast
    have yo: "\<delta>s 0 {} c y \<le> enat \<rho>o" using y unfolding HB.op_def by blast
    obtain R1 where R1: "Correctness.walk E R1" "hd R1 = x" "last R1 = c" "posc cw R1 \<le> \<rho>i"
      using ball_walk(2)[OF cN xi refl] by blast
    obtain R2 where R2: "Correctness.walk E R2" "hd R2 = c" "last R2 = y" "posc cw R2 \<le> \<rho>o"
      using ball_walk(1)[OF cN yo refl] by blast
    note j = walk_join[OF R1(1,3) R2(1,2)]
    have "\<rho>i + \<rho>o \<le> d div 2" using so(5) si(5) by linarith
    then show "\<exists>R. Correctness.walk E R \<and> hd R = x \<and> last R = y \<and> posc cw R \<le> d div 2"
      using j R1(2,4) R2(3,4) by (intro exI[of _ "butlast R1 @ R2"]) auto
  qed
  show "Cl.valid_cover P d0 (map (set \<circ> fst) cover) (map (\<lambda>(_, half). if half then d div 2 else d) cover)"
    unfolding Cl.valid_cover_def dP sets[symmetric]
  proof (intro conjI)
    show "\<forall>X\<in>set (map (set \<circ> fst) cover). X \<subseteq> P"
      unfolding sets HB.cs_def HB.op_def HB.oc_def by auto
    show "length (map (\<lambda>(_, half). if half then d div 2 else d) cover) = length (map (set \<circ> fst) cover)" by simp
    show "covers P (map (set \<circ> fst) cover)" using HB.covers_cs sets by simp
    show "breaks_cost E cw P (map (set \<circ> fst) cover) (d div (64 * S) + 1)" using HB.breaks sets by (simp add: t_def)
    show "\<forall>i<length (map (set \<circ> fst) cover). map (\<lambda>(_, half). if half then d div 2 else d) cover ! i = d
        \<or> map (\<lambda>(_, half). if half then d div 2 else d) cover ! i = d div 2
          \<and> wd_le E cw (map (set \<circ> fst) cover ! i) (d div 2)"
    proof (intro allI impI)
      fix i assume i: "i < length (map (set \<circ> fst) cover)"
      then have "i = 0 \<or> i = 1 \<or> i = 2" by (auto simp: cov)
      moreover have w1: "wd_le E cw (map (set \<circ> fst) cover ! 1) (d div 2)"
        using wd unfolding sets HB.cs_simps(4) .
      ultimately show "map (\<lambda>(_, half). if half then d div 2 else d) cover ! i = d
        \<or> map (\<lambda>(_, half). if half then d div 2 else d) cover ! i = d div 2
          \<and> wd_le E cw (map (set \<circ> fst) cover ! i) (d div 2)"
        using w1 by (auto simp: cov)
    qed
  qed
  assume rec: "recursion U (\<lambda>v. mass ! v) L" and pc: "map piece cs = map (set \<circ> fst) cover"
    and dps: "\<forall>i<length cover. dpar (cs ! i) \<le> (if snd (cover ! i) then d div 2 else d)"
  have l3: "length cs = 3" using arg_cong[OF pc, of length] by (simp add: cov)
  then obtain c0 c1 c2 where cs: "cs = [c0, c1, c2]"
    by (metis One_nat_def length_0_conv length_Suc_conv numeral_3_eq_3)
  have e: "[piece c0, piece c1, piece c2] = HB.cs" using pc sets cs by simp
  have pcs: "piece c0 = HB.op - HB.ic" "piece c1 = HB.op \<inter> HB.ip" "piece c2 = P - HB.oc"
    using arg_cong[OF e, of "\<lambda>l. l ! 0"] arg_cong[OF e, of "\<lambda>l. l ! 1"] arg_cong[OF e, of "\<lambda>l. l ! 2"]
    unfolding HB.cs_simps by simp_all
  have dpc: "dpar c0 \<le> d" "dpar c1 \<le> d div 2" "dpar c2 \<le> d"
    using dps[rule_format, of 0] dps[rule_format, of 1] dps[rule_format, of 2] by (simp_all add: cs cov)
  have volP: "recursion.vol (\<lambda>v. mass ! v) P = T"
    using vol_eq_sum[OF dvs] by (simp add: recursion.vol_def[OF rec] T_def P_def)
  have big: "(T + 7) div 8 \<le> recursion.vol (\<lambda>v. mass ! v) {v \<in> P. \<delta>s s {} c v \<le> enat \<kappa>}"
    if hfs: "heavy_fact s B c" and k: "d div 64 \<le> \<kappa>" for s B \<kappa>
  proof -
    have "{v \<in> P - B. \<delta>s s B c v \<le> enat (d div 64)} \<subseteq> {v \<in> P. \<delta>s s {} c v \<le> enat \<kappa>}"
    proof
      fix v assume "v \<in> {v \<in> P - B. \<delta>s s B c v \<le> enat (d div 64)}"
      then have v: "v \<in> P" "\<delta>s s B c v \<le> enat (d div 64)" by auto
      have "\<delta>s s {} c v \<le> \<delta>s s B c v" by (rule \<delta>s_mono[OF cN])
      also have "\<dots> \<le> enat (d div 64)" by (rule v(2))
      also have "\<dots> \<le> enat \<kappa>" using k by simp
      finally show "v \<in> {v \<in> P. \<delta>s s {} c v \<le> enat \<kappa>}" using v(1) by simp
    qed
    then have "sum (\<lambda>v. mass ! v) {v \<in> P - B. \<delta>s s B c v \<le> enat (d div 64)}
        \<le> sum (\<lambda>v. mass ! v) {v \<in> P. \<delta>s s {} c v \<le> enat \<kappa>}" by (intro sum_mono2) (simp_all add: P_def)
    then show ?thesis using hfs by (simp add: heavy_fact_def recursion.vol_def[OF rec])
  qed
  have a1: "HB.oc \<subseteq> HB.op" "HB.ic \<subseteq> HB.ip" using HB.sub by simp_all
  have a2: "HB.op \<subseteq> P" unfolding HB.op_def by auto
  have a3: "HB.ip \<subseteq> P" unfolding HB.ip_def by auto
  have a4: "(recursion.vol (\<lambda>v. mass ! v) P + 7) div 8 \<le> recursion.vol (\<lambda>v. mass ! v) HB.oc"
    using big[OF hf(1) so(4)] volP unfolding HB.oc_def by simp
  have a5: "(recursion.vol (\<lambda>v. mass ! v) P + 7) div 8 \<le> recursion.vol (\<lambda>v. mass ! v) HB.ic"
    using big[OF hf(2) si(4)] volP unfolding HB.ic_def by simp
  have a6: "recursion.vol (\<lambda>v. mass ! v) HB.op - recursion.vol (\<lambda>v. mass ! v) HB.oc
      \<le> recursion.vol (\<lambda>v. mass ! v) P div recursion.h L"
    using so(1,2,6) volP unfolding HB.oc_def HB.op_def by (simp add: recursion.vol_def[OF rec] recursion.h_def[OF rec])
  have a7: "recursion.vol (\<lambda>v. mass ! v) HB.ip - recursion.vol (\<lambda>v. mass ! v) HB.ic
      \<le> recursion.vol (\<lambda>v. mass ! v) P div recursion.h L"
    using si(1,2,6) volP unfolding HB.ic_def HB.ip_def by (simp add: recursion.vol_def[OF rec] recursion.h_def[OF rec])
  show "recursion.heavy_split (\<lambda>v. mass ! v) L P d cs"
    unfolding recursion.heavy_split_def[OF rec]
    using a1 a2 a3 a4 a5 a6 a7 cs pcs dpc by blast
qed

subsection \<open>Light covers\<close>

definition vm :: "nat set \<Rightarrow> nat" where "vm X = sum (\<lambda>v. mass ! v) X"

text \<open>The accepted shells of one side, as distance balls of successive regions.\<close>

definition side_inv :: "nat \<Rightarrow> nat set \<Rightarrow> nat list list \<Rightarrow> bool" where
  "side_inv s B pads \<longleftrightarrow> (\<exists>cores \<delta>l \<kappa>l \<rho>l. length cores = length pads \<and> B = \<Union> (set cores)
     \<and> (\<forall>i < length pads.
          cores ! i = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<kappa>l i)}
        \<and> set (pads ! i) = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<rho>l i)}
        \<and> \<kappa>l i + (d div (64 * S) + 1) \<le> \<rho>l i + 1
        \<and> (\<exists>c. c < N \<and> \<delta>l i = \<delta>s s (\<Union> (set (take i cores))) c)
        \<and> vm (cores ! i) < (T + 7) div 8
        \<and> vm (set (pads ! i)) - vm (cores ! i)
            \<le> fraction (vm (cores ! i)) (bits (T div vm (cores ! i)) - 1) (24 * L)
        \<and> distinct (pads ! i)))"

lemma side_inv_empty: "side_inv s {} []"
  unfolding side_inv_def by (intro exI[of _ "[]"]) auto

lemma side_inv_extend:
  assumes I: "side_inv s B pads" and m: "marks_ok m" and c: "c \<in> P" "c \<notin> B"
    and r: "sh_light s B b c m = (Light cn pn, pts, m')"
  shows "side_inv s (B \<union> set (map snd (take cn pts))) (pads @ [map snd (take pn pts)])"
proof -
  have cN: "c < N" using c PN by auto
  obtain cores \<delta>l \<kappa>l \<rho>l where I': "length cores = length pads" "B = \<Union> (set cores)"
    "\<forall>i < length pads.
          cores ! i = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<kappa>l i)}
        \<and> set (pads ! i) = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<rho>l i)}
        \<and> \<kappa>l i + (d div (64 * S) + 1) \<le> \<rho>l i + 1
        \<and> (\<exists>c. c < N \<and> \<delta>l i = \<delta>s s (\<Union> (set (take i cores))) c)
        \<and> vm (cores ! i) < (T + 7) div 8
        \<and> vm (set (pads ! i)) - vm (cores ! i)
            \<le> fraction (vm (cores ! i)) (bits (T div vm (cores ! i)) - 1) (24 * L)
        \<and> distinct (pads ! i)"
    using I unfolding side_inv_def by blast
  obtain \<kappa> \<rho> where l: "set (map snd (take cn pts)) = {v \<in> P - B. \<delta>s s B c v \<le> enat \<kappa>}"
    "set (map snd (take pn pts)) = {v \<in> P - B. \<delta>s s B c v \<le> enat \<rho>}"
    "\<kappa> + (d div (64 * S) + 1) \<le> \<rho> + 1"
    "vol (map snd (take cn pts)) < (T + 7) div 8"
    "vol (map snd (take pn pts)) - vol (map snd (take cn pts))
       \<le> fraction (vol (map snd (take cn pts))) (bits (T div vol (map snd (take cn pts))) - 1) (24 * L)"
    "distinct (map snd (take pn pts))" "distinct (map snd (take cn pts))"
    using light_sets[OF m c r] by blast
  define k where "k = length pads"
  define cores' where "cores' = cores @ [set (map snd (take cn pts))]"
  define \<delta>l' where "\<delta>l' = (\<lambda>i. if i < k then \<delta>l i else \<delta>s s B c)"
  define \<kappa>l' where "\<kappa>l' = (\<lambda>i. if i < k then \<kappa>l i else \<kappa>)"
  define \<rho>l' where "\<rho>l' = (\<lambda>i. if i < k then \<rho>l i else \<rho>)"
  have vc: "vm (set (map snd (take cn pts))) = vol (map snd (take cn pts))"
    "vm (set (map snd (take pn pts))) = vol (map snd (take pn pts))"
    using vol_eq_sum[OF l(7)] vol_eq_sum[OF l(6)] by (simp_all add: vm_def)
  have tk: "take i cores' = take i cores" if "i < k" for i
    using that I'(1) by (simp add: cores'_def k_def)
  have tkk: "take k cores' = cores" using I'(1) by (simp add: cores'_def k_def)
  have nth: "cores' ! i = cores ! i" "(pads @ [map snd (take pn pts)]) ! i = pads ! i" if "i < k" for i
    using that I'(1) by (simp_all add: cores'_def k_def nth_append)
  have nthk: "cores' ! k = set (map snd (take cn pts))" "(pads @ [map snd (take pn pts)]) ! k = map snd (take pn pts)"
    using I'(1) by (simp_all add: cores'_def k_def nth_append)
  have len: "length cores' = length (pads @ [map snd (take pn pts)])" using I'(1) by (simp add: cores'_def)
  have Beq: "B \<union> set (map snd (take cn pts)) = \<Union> (set cores')" using I'(2) by (auto simp: cores'_def)
  have all: "\<forall>i<length (pads @ [map snd (take pn pts)]).
        cores' ! i = {v \<in> P - \<Union> (set (take i cores')). \<delta>l' i v \<le> enat (\<kappa>l' i)}
      \<and> set ((pads @ [map snd (take pn pts)]) ! i) = {v \<in> P - \<Union> (set (take i cores')). \<delta>l' i v \<le> enat (\<rho>l' i)}
      \<and> \<kappa>l' i + (d div (64 * S) + 1) \<le> \<rho>l' i + 1
      \<and> (\<exists>c. c < N \<and> \<delta>l' i = \<delta>s s (\<Union> (set (take i cores'))) c)
      \<and> vm (cores' ! i) < (T + 7) div 8
      \<and> vm (set ((pads @ [map snd (take pn pts)]) ! i)) - vm (cores' ! i)
          \<le> fraction (vm (cores' ! i)) (bits (T div vm (cores' ! i)) - 1) (24 * L)
      \<and> distinct ((pads @ [map snd (take pn pts)]) ! i)"
    proof (intro allI impI)
      fix i assume "i < length (pads @ [map snd (take pn pts)])"
      then consider "i < k" | "i = k" by (fastforce simp: k_def less_Suc_eq)
      then show "cores' ! i = {v \<in> P - \<Union> (set (take i cores')). \<delta>l' i v \<le> enat (\<kappa>l' i)}
      \<and> set ((pads @ [map snd (take pn pts)]) ! i) = {v \<in> P - \<Union> (set (take i cores')). \<delta>l' i v \<le> enat (\<rho>l' i)}
      \<and> \<kappa>l' i + (d div (64 * S) + 1) \<le> \<rho>l' i + 1
      \<and> (\<exists>c. c < N \<and> \<delta>l' i = \<delta>s s (\<Union> (set (take i cores'))) c)
      \<and> vm (cores' ! i) < (T + 7) div 8
      \<and> vm (set ((pads @ [map snd (take pn pts)]) ! i)) - vm (cores' ! i)
          \<le> fraction (vm (cores' ! i)) (bits (T div vm (cores' ! i)) - 1) (24 * L)
      \<and> distinct ((pads @ [map snd (take pn pts)]) ! i)"
      proof cases
        case 1
        have e: "\<delta>l' i = \<delta>l i" "\<kappa>l' i = \<kappa>l i" "\<rho>l' i = \<rho>l i"
          using 1 by (simp_all add: \<delta>l'_def \<kappa>l'_def \<rho>l'_def)
        have il: "i < length pads" using 1 by (simp add: k_def)
        show ?thesis unfolding nth[OF 1] tk[OF 1] e by (rule I'(3)[rule_format, OF il])
      next
        case 2
        have e: "\<delta>l' k = \<delta>s s B c" "\<kappa>l' k = \<kappa>" "\<rho>l' k = \<rho>"
          by (simp_all add: \<delta>l'_def \<kappa>l'_def \<rho>l'_def)
        have u: "\<Union> (set (take k cores')) = B" using tkk I'(2) by simp
        show ?thesis unfolding 2 nthk e u
          apply (intro conjI)
          subgoal by (rule l(1))
          subgoal by (rule l(2))
          subgoal by (rule l(3))
          subgoal using cN by blast
          subgoal using l(4) vc(1) by simp
          subgoal using l(5) vc by simp
          subgoal by (rule l(6))
          done
      qed
    qed
  show ?thesis
    unfolding side_inv_def
    by (intro exI[of _ cores'] exI[of _ \<delta>l'] exI[of _ \<kappa>l'] exI[of _ \<rho>l'] conjI) (rule len, rule Beq, rule all)
qed

theorem light_valid:
  assumes I: "side_inv s B pads" and s01: "s = 0 \<or> s = 1" and q: "(T + 3) div 4 \<le> vm B"
    and dd: "d = min d0 (4 * card P)" and S1: "1 \<le> S"
  shows "calls.valid_cover E cw S P d0 (map (set \<circ> fst) (light_cover s B pads))
           (map (\<lambda>(_, half). if half then d div 2 else d) (light_cover s B pads))"
    "recursion U (\<lambda>v. mass ! v) L \<Longrightarrow> map piece cs = map (set \<circ> fst) (light_cover s B pads)
       \<Longrightarrow> (\<forall>c\<in>set cs. dpar c \<le> d) \<Longrightarrow> recursion.light_split (\<lambda>v. mass ! v) L P d cs"
proof -
  obtain cores \<delta>l \<kappa>l \<rho>l where I': "length cores = length pads" "B = \<Union> (set cores)"
    "\<forall>i < length pads.
          cores ! i = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<kappa>l i)}
        \<and> set (pads ! i) = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<rho>l i)}
        \<and> \<kappa>l i + (d div (64 * S) + 1) \<le> \<rho>l i + 1
        \<and> (\<exists>c. c < N \<and> \<delta>l i = \<delta>s s (\<Union> (set (take i cores))) c)
        \<and> vm (cores ! i) < (T + 7) div 8
        \<and> vm (set (pads ! i)) - vm (cores ! i)
            \<le> fraction (vm (cores ! i)) (bits (T div vm (cores ! i)) - 1) (24 * L)
        \<and> distinct (pads ! i)"
    using I unfolding side_inv_def by blast
  define k where "k = length pads"
  define t where "t = d div (64 * S) + 1"
  interpret LB: light_balls E cw P cores "map set pads" \<delta>l \<kappa>l \<rho>l t
  proof
    show "length (map set pads) = length cores" using I'(1) by simp
    show "cores ! i = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<kappa>l i)}" if "i < length cores" for i
      using I'(3) that I'(1) by simp
    show "map set pads ! i = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<rho>l i)}" if "i < length cores" for i
      using I'(3) that I'(1) by simp
    show "\<kappa>l i + t \<le> \<rho>l i + 1" if "i < length cores" for i using I'(3) that I'(1) by (simp add: t_def)
    show "1 \<le> t" by (simp add: t_def)
  qed
  have tri: "\<exists>c. c < N \<and> \<delta>l i = \<delta>s s (\<Union> (set (take i cores))) c" if "i < k" for i
    using I'(3) that by (simp add: k_def)
  have rest: "set (filter (\<lambda>v. v \<notin> B) vs) = LB.rest" unfolding LB.rest_def I'(2) by (auto simp: P_def)
  have m0: "map (set \<circ> fst) (map (\<lambda>p. (p, False)) (pads @ [filter (\<lambda>v. v \<notin> B) vs])) = map set pads @ [LB.rest]"
    using rest by simp
  have cov: "map (set \<circ> fst) (light_cover s B pads) = (if s = 1 then rev (map set pads @ [LB.rest]) else map set pads @ [LB.rest])"
    using m0 by (simp add: light_cover_def Let_def rev_map)
  have nohalf: "\<forall>p \<in> set (light_cover s B pads). snd p = False" by (auto simp: light_cover_def Let_def)
  have ds: "map (\<lambda>(_, half). if half then d div 2 else d) (light_cover s B pads) ! i = d"
    if "i < length (light_cover s B pads)" for i
  proof -
    have "snd (light_cover s B pads ! i) = False" using nohalf that nth_mem by blast
    then show ?thesis using that by (cases "light_cover s B pads ! i") simp
  qed
  have breaks: "breaks_cost E cw P (map (set \<circ> fst) (light_cover s B pads)) t \<and> covers P (map (set \<circ> fst) (light_cover s B pads))"
  proof (cases "s = 1")
    case False
    then have s0: "s = 0" using s01 by simp
    interpret LO: light_out E cw P cores "map set pads" \<delta>l \<kappa>l \<rho>l t
    proof
      fix i x y assume i: "i < length cores" and x: "x \<in> LB.region i" and y: "y \<in> LB.region i" and xy: "(x, y) \<in> E"
      obtain c where c: "c < N" "\<delta>l i = \<delta>s s (\<Union> (set (take i cores))) c" using tri[of i] i I'(1) by (auto simp: k_def)
      have "y \<in> P" "y \<notin> \<Union> (set (take i cores))" using y by (auto simp: LB.region_def)
      then show "\<delta>l i y \<le> \<delta>l i x + enat (nat (cw x y))" using tri0[OF c(1) xy] c(2) s0 by simp
    qed
    have "map (set \<circ> fst) (light_cover s B pads) = LO.cs" using cov False by (simp add: LO.cs_def)
    then show ?thesis using LO.breaks LO.covers_cs by simp
  next
    case True
    interpret LI: light_in E cw P cores "map set pads" \<delta>l \<kappa>l \<rho>l t
    proof
      fix i x y assume i: "i < length cores" and x: "x \<in> LB.region i" and y: "y \<in> LB.region i" and xy: "(x, y) \<in> E"
      obtain c where c: "c < N" "\<delta>l i = \<delta>s s (\<Union> (set (take i cores))) c" using tri[of i] i I'(1) by (auto simp: k_def)
      have "x \<in> P" "x \<notin> \<Union> (set (take i cores))" using x by (auto simp: LB.region_def)
      then show "\<delta>l i x \<le> enat (nat (cw x y)) + \<delta>l i y" using tri1[OF c(1) xy] c(2) True by simp
    qed
    have "map (set \<circ> fst) (light_cover s B pads) = LI.cs" using cov True by (simp add: LI.cs_def rev_map)
    then show ?thesis using LI.breaks LI.covers_cs by simp
  qed
  interpret Cl: calls E cw S using S1 by unfold_locales
  have dP: "Cl.dP P d0 = d" by (simp add: Cl.dP_def dd)
  have sub: "\<forall>X\<in>set (map (set \<circ> fst) (light_cover s B pads)). X \<subseteq> P"
  proof -
    have "set (map set pads @ [LB.rest]) \<subseteq> Pow P"
    proof
      fix X assume "X \<in> set (map set pads @ [LB.rest])"
      then consider "X = LB.rest" | i where "i < length pads" "X = set (pads ! i)" by (auto simp: in_set_conv_nth)
      then show "X \<in> Pow P"
      proof cases
        case 1 then show ?thesis by (auto simp: LB.rest_def)
      next
        case 2 then show ?thesis using I'(3) by auto
      qed
    qed
    then show ?thesis using cov by (auto split: if_splits)
  qed
  show "Cl.valid_cover P d0 (map (set \<circ> fst) (light_cover s B pads)) (map (\<lambda>(_, half). if half then d div 2 else d) (light_cover s B pads))"
    unfolding Cl.valid_cover_def dP
  proof (intro conjI)
    show "\<forall>X\<in>set (map (set \<circ> fst) (light_cover s B pads)). X \<subseteq> P" by (rule sub)
    show "length (map (\<lambda>(_, half). if half then d div 2 else d) (light_cover s B pads)) = length (map (set \<circ> fst) (light_cover s B pads))"
      by simp
    show "covers P (map (set \<circ> fst) (light_cover s B pads))" using breaks by simp
    show "breaks_cost E cw P (map (set \<circ> fst) (light_cover s B pads)) (d div (64 * S) + 1)" using breaks by (simp add: t_def)
    show "\<forall>i<length (map (set \<circ> fst) (light_cover s B pads)).
        map (\<lambda>(_, half). if half then d div 2 else d) (light_cover s B pads) ! i = d
        \<or> map (\<lambda>(_, half). if half then d div 2 else d) (light_cover s B pads) ! i = d div 2
          \<and> wd_le E cw (map (set \<circ> fst) (light_cover s B pads) ! i) (d div 2)"
      using ds by simp
  qed
  assume rec: "recursion U (\<lambda>v. mass ! v) L" and pc: "map piece cs = map (set \<circ> fst) (light_cover s B pads)"
    and dps: "\<forall>c\<in>set cs. dpar c \<le> d"
  have volP: "recursion.vol (\<lambda>v. mass ! v) P = T"
    using vol_eq_sum[OF dvs] by (simp add: recursion.vol_def[OF rec] T_def P_def)
  have vm: "recursion.vol (\<lambda>v. mass ! v) X = vm X" for X by (simp add: recursion.vol_def[OF rec] vm_def)
  have vmP: "vm P = T" using volP vm by simp
  have disj: "\<forall>i<k. \<forall>j<k. i \<noteq> j \<longrightarrow> cores ! i \<inter> cores ! j = {}"
  proof (intro allI impI)
    fix i j assume ij: "i < k" "j < k" "i \<noteq> j"
    have no: "x \<notin> cores ! b" if "a < b" "b < k" "x \<in> cores ! a" for a b x
      using LB.core_later[of a x b] LB.core_region[of b x] that I'(1) by (auto simp: k_def)
    show "cores ! i \<inter> cores ! j = {}"
    proof (cases "i < j")
      case True then show ?thesis using no[of i j] ij by blast
    next
      case False
      then have "j < i" using ij(3) by simp
      then show ?thesis using no[of j i] ij by blast
    qed
  qed
  have Bu: "B = (\<Union>i\<in>{..<k}. cores ! i)"
  proof -
    have "set cores = (\<lambda>i. cores ! i) ` {..<k}" using I'(1) by (auto simp: k_def set_conv_nth image_def)
    then show ?thesis using I'(2) by simp
  qed
  have Bsum: "vm B = (\<Sum>i<k. vm (cores ! i))"
  proof -
    have "B = (\<Union>i\<in>{..<k}. cores ! i)" by (rule Bu)
    moreover have fin: "\<forall>i\<in>{..<k}. finite (cores ! i)"
    proof
      fix i assume "i \<in> {..<k}"
      then have "cores ! i \<subseteq> P" using LB.core_region I'(1) by (auto simp: k_def LB.region_def)
      then show "finite (cores ! i)" using finite_subset by (auto simp: P_def)
    qed
    moreover have "\<forall>i\<in>{..<k}. \<forall>j\<in>{..<k}. i \<noteq> j \<longrightarrow> cores ! i \<inter> cores ! j = {}" using disj by blast
    ultimately show ?thesis unfolding vm_def by (simp add: sum.UNION_disjoint)
  qed
  have A1: "\<forall>i<k. cores ! i \<subseteq> set (pads ! i) \<and> set (pads ! i) \<subseteq> P
        \<and> recursion.vol (\<lambda>v. mass ! v) (cores ! i) < (recursion.vol (\<lambda>v. mass ! v) P + 7) div 8
        \<and> recursion.vol (\<lambda>v. mass ! v) (set (pads ! i)) - recursion.vol (\<lambda>v. mass ! v) (cores ! i)
          \<le> fraction (recursion.vol (\<lambda>v. mass ! v) (cores ! i))
               (bits (recursion.vol (\<lambda>v. mass ! v) P div recursion.vol (\<lambda>v. mass ! v) (cores ! i)) - 1) (24 * L)"
    proof (intro allI impI)
      fix i assume i: "i < k"
      have il: "i < length pads" using i by (simp add: k_def)
      obtain Fc Fp Fw Fd Fv Fg Fdi where F: "cores ! i = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<kappa>l i)}"
        "set (pads ! i) = {v \<in> P - \<Union> (set (take i cores)). \<delta>l i v \<le> enat (\<rho>l i)}"
        "vm (cores ! i) < (T + 7) div 8"
        "vm (set (pads ! i)) - vm (cores ! i) \<le> fraction (vm (cores ! i)) (bits (T div vm (cores ! i)) - 1) (24 * L)"
        using I'(3)[rule_format, OF il] by blast
      have "cores ! i \<subseteq> set (pads ! i)" using LB.core_pad[of i] i I'(1) by (auto simp: k_def)
      moreover have "set (pads ! i) \<subseteq> P" unfolding F(2) by blast
      ultimately show "cores ! i \<subseteq> set (pads ! i) \<and> set (pads ! i) \<subseteq> P
        \<and> recursion.vol (\<lambda>v. mass ! v) (cores ! i) < (recursion.vol (\<lambda>v. mass ! v) P + 7) div 8
        \<and> recursion.vol (\<lambda>v. mass ! v) (set (pads ! i)) - recursion.vol (\<lambda>v. mass ! v) (cores ! i)
          \<le> fraction (recursion.vol (\<lambda>v. mass ! v) (cores ! i))
               (bits (recursion.vol (\<lambda>v. mass ! v) P div recursion.vol (\<lambda>v. mass ! v) (cores ! i)) - 1) (24 * L)"
        unfolding vm vmP using F(3,4) by blast
    qed
  have A3: "(recursion.vol (\<lambda>v. mass ! v) P + 3) div 4 \<le> (\<Sum>i<k. recursion.vol (\<lambda>v. mass ! v) (cores ! i))"
      using q Bsum unfolding vm vmP by simp
  have A4: "map piece cs = map (\<lambda>i. set (pads ! i)) [0..<k] @ [P - (\<Union>i<k. cores ! i)]
        \<or> map piece cs = rev (map (\<lambda>i. set (pads ! i)) [0..<k] @ [P - (\<Union>i<k. cores ! i)])"
  proof -
    have up: "(\<Union>i<k. cores ! i) = B" using Bu by simp
    have mp: "map (\<lambda>i. set (pads ! i)) [0..<k] = map set pads" by (rule nth_equalityI) (simp_all add: k_def)
    have "P - (\<Union>i<k. cores ! i) = LB.rest" using up I'(2) by (simp add: LB.rest_def)
    then show ?thesis using pc cov mp by (auto split: if_splits)
  qed
  show "recursion.light_split (\<lambda>v. mass ! v) L P d cs"
    unfolding recursion.light_split_def[OF rec]
    apply (rule exI[of _ k], rule exI[of _ "\<lambda>i. cores ! i"], rule exI[of _ "\<lambda>i. set (pads ! i)"])
    using A1 disj A3 A4 dps by simp
qed

subsection \<open>The covers of \<open>split\<close>\<close>

definition cover_ok :: "nat \<Rightarrow> nat set \<Rightarrow> (nat list \<times> bool) list \<Rightarrow> bool" where
  "cover_ok d0 U cover \<longleftrightarrow>
     calls.valid_cover E cw S P d0 (map (set \<circ> fst) cover) (map (\<lambda>(_, half). if half then d div 2 else d) cover)
   \<and> (\<forall>cs. recursion U (\<lambda>v. mass ! v) L \<longrightarrow> map piece cs = map (set \<circ> fst) cover
        \<longrightarrow> (\<forall>i<length cover. dpar (cs ! i) \<le> (if snd (cover ! i) then d div 2 else d))
        \<longrightarrow> recursion.light_split (\<lambda>v. mass ! v) L P d cs \<or> recursion.heavy_split (\<lambda>v. mass ! v) L P d cs)"

lemma light_cover_ok:
  assumes "side_inv s B pads" "s = 0 \<or> s = 1" "(T + 3) div 4 \<le> vm B"
    and dd: "d = min d0 (4 * card P)" and S1: "1 \<le> S"
  shows "cover_ok d0 U (light_cover s B pads)"
proof -
  note lv = light_valid[OF assms]
  have nohalf: "\<forall>p \<in> set (light_cover s B pads). snd p = False" by (auto simp: light_cover_def Let_def)
  have "recursion.light_split (\<lambda>v. mass ! v) L P d cs"
    if "recursion U (\<lambda>v. mass ! v) L" "map piece cs = map (set \<circ> fst) (light_cover s B pads)"
      "\<forall>i<length (light_cover s B pads). dpar (cs ! i) \<le> (if snd (light_cover s B pads ! i) then d div 2 else d)"
    for cs
  proof -
    have l: "length cs = length (light_cover s B pads)" using arg_cong[OF that(2), of length] by simp
    have "\<forall>c\<in>set cs. dpar c \<le> d"
    proof
      fix c assume "c \<in> set cs"
      then obtain i where i: "i < length cs" "c = cs ! i" by (auto simp: in_set_conv_nth)
      have "snd (light_cover s B pads ! i) = False" using nohalf i(1) l nth_mem by fastforce
      then show "dpar c \<le> d" using that(3) i l by auto
    qed
    then show ?thesis using lv(2)[OF that(1,2)] by simp
  qed
  then show ?thesis using lv(1) by (simp add: cover_ok_def)
qed

lemma split_loop_ok:
  assumes dd: "d = min d0 (4 * card P)" and S1: "1 \<le> S"
  shows "marks_ok m \<Longrightarrow> set cs \<subseteq> P \<Longrightarrow> side_inv 0 B0 p0 \<Longrightarrow> side_inv 1 B1 p1 \<Longrightarrow> B0 \<subseteq> P \<Longrightarrow> B1 \<subseteq> P
    \<Longrightarrow> r0 = vm B0 \<Longrightarrow> r1 = vm B1
    \<Longrightarrow> split_loop cs (B0, B1, r0, r1, p0, p1) m = (Some cover, m') \<Longrightarrow> cover_ok d0 U cover"
proof (induction cs arbitrary: B0 B1 r0 r1 p0 p1 m)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  have cP: "c \<in> P" "c < N" using Cons.prems(2) PN by auto
  show ?case
  proof (cases "c \<in> B0 \<or> c \<in> B1")
    case True
    then show ?thesis using Cons.IH[OF Cons.prems(1) _ Cons.prems(3-8)] Cons.prems(2,9) by simp
  next
    case nb: False
    have fuel: "T \<le> 1 * 2 ^ (bits T + 1)" using less_two_power_bits[of T] by simp
    obtain res m1 where e: "try_center (bits T + 2) False False 1 c B0 B1 m = (res, m1)"
      by (cases "try_center (bits T + 2) False False 1 c B0 B1 m")
    have m1: "marks_ok m1"
      using try_center_ok[OF cP(2,1) dvs PN Tl _ _ fuel Cons.prems(1), of False False B0 B1] e T1
      by (simp add: numeral_2_eq_2)
    have fin: "finite B0" "finite B1" using Cons.prems(5,6) finite_subset by (auto simp: P_def)
    show ?thesis
    proof (cases res)
      case (Accept s core pad)
      obtain b' cn pn pts m0 where a: "marks_ok m0" "s = 0 \<or> s = 1"
        "sh_light s (if s = 0 then B0 else B1) b' c m0 = (Light cn pn, pts, m1)"
        "core = map snd (take cn pts)" "pad = map snd (take pn pts)"
        using try_accept[OF cP(2,1) dvs PN Tl Cons.prems(1)] e Accept by blast
      have cB: "c \<notin> (if s = 0 then B0 else B1)" using nb by auto
      note ll = sh_light_light[OF a(1) cP(2,1) cB PN a(3)]
      have core: "set core \<subseteq> P - (if s = 0 then B0 else B1)" "distinct core" using ll a(4) by auto
      have vc: "vol core = vm (set core)" using vol_eq_sum[OF core(2)] by (simp add: vm_def)
      show ?thesis
      proof (cases "s = 0")
        case s0: True
        have si: "side_inv 0 (B0 \<union> set core) (p0 @ [pad])"
          using side_inv_extend[OF Cons.prems(3) a(1) cP(1)] a(3,4,5) cB s0 by simp
        have disj: "B0 \<inter> set core = {}" using core(1) s0 by auto
        have vmB: "vm (B0 \<union> set core) = r0 + vol core"
          using sum.union_disjoint[OF fin(1) _ disj] Cons.prems(7) vc by (simp add: vm_def)
        show ?thesis
        proof (cases "(T + 3) div 4 \<le> r0 + vol core")
          case True
          then have "cover = light_cover 0 (B0 \<union> set core) (p0 @ [pad])"
            using Cons.prems(9) e Accept s0 nb by simp
          then show ?thesis using light_cover_ok[OF si _ _ dd S1] vmB True by simp
        next
          case False
          have rec: "split_loop cs (B0 \<union> set core, B1, r0 + vol core, r1, p0 @ [pad], p1) m1 = (Some cover, m')"
            using Cons.prems(9) e Accept s0 nb False by simp
          have sub: "B0 \<union> set core \<subseteq> P" using Cons.prems(5) core(1) by auto
          show ?thesis
            using Cons.IH[OF m1 _ si Cons.prems(4) sub Cons.prems(6) vmB[symmetric] Cons.prems(8) rec] Cons.prems(2)
            by simp
        qed
      next
        case s1: False
        then have s1': "s = 1" using a(2) by simp
        have si: "side_inv 1 (B1 \<union> set core) (p1 @ [pad])"
          using side_inv_extend[OF Cons.prems(4) a(1) cP(1)] a(3,4,5) cB s1 s1' by simp
        have disj: "B1 \<inter> set core = {}" using core(1) s1 by auto
        have vmB: "vm (B1 \<union> set core) = r1 + vol core"
          using sum.union_disjoint[OF fin(2) _ disj] Cons.prems(8) vc by (simp add: vm_def)
        show ?thesis
        proof (cases "(T + 3) div 4 \<le> r1 + vol core")
          case True
          then have "cover = light_cover 1 (B1 \<union> set core) (p1 @ [pad])"
            using Cons.prems(9) e Accept s1' nb by simp
          then show ?thesis using light_cover_ok[OF si _ _ dd S1] vmB True by simp
        next
          case False
          have rec: "split_loop cs (B0, B1 \<union> set core, r0, r1 + vol core, p0, p1 @ [pad]) m1 = (Some cover, m')"
            using Cons.prems(9) e Accept s1' nb False by simp
          have sub: "B1 \<union> set core \<subseteq> P" using Cons.prems(6) core(1) by auto
          show ?thesis
            using Cons.IH[OF m1 _ Cons.prems(3) si Cons.prems(5) sub Cons.prems(7) vmB[symmetric] rec] Cons.prems(2)
            by simp
        qed
      qed
    next
      case BothHeavy
      have cB: "c \<notin> B0" "c \<notin> B1" using nb by auto
      have e': "try_center (bits T + 2) False False 1 c B0 B1 m = (BothHeavy, m1)" using e BothHeavy by simp
      have hf: "heavy_fact 0 B0 c \<and> heavy_fact 1 B1 c"
        by (rule try_heavy[OF cP(2,1) cB Cons.prems(1) _ _ e']) simp_all
      have hc: "heavy_cover c m1 = (Some cover, m')" using Cons.prems(9) e BothHeavy nb by simp
      note hv = heavy_valid[OF m1 cP(1) hf[THEN conjunct1] hf[THEN conjunct2] hc dd S1]
      show ?thesis using hv by (auto simp: cover_ok_def)
    next
      case Stuck then show ?thesis using Cons.prems(9) e nb by simp
    qed
  qed
qed

theorem split_ok:
  assumes m: "marks_ok m" and r: "split m = (Some cover, m')"
    and dd: "d = min d0 (4 * card P)" and S1: "1 \<le> S"
  shows "cover_ok d0 U cover"
proof -
  have eq: "split_loop vs ({}, {}, 0, 0, [], []) m = (Some cover, m')" using r by (simp add: split_def)
  show ?thesis
    by (rule split_loop_ok[OF dd S1 m _ side_inv_empty side_inv_empty _ _ _ _ eq]) (simp_all add: P_def vm_def)
qed

end

end
