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

end

end
