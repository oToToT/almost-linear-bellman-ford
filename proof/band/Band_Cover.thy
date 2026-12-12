section \<open>Covers with bands around a tree of cuts\<close>
theory Band_Cover
  imports "Mikan_Math.Merge_Valid"
begin

text \<open>
  A padded cover pays for its rounds with overlap: a pad of width \<open>t\<close> is solved twice, and
  the merge needs about \<open>2d / t\<close> rounds on the whole piece. Here the pieces of a split do
  not overlap at all. A cut is a height \<open>h\<close> and a level \<open>r\<close> on a piece \<open>V\<close>, where \<open>h\<close> rises
  along an edge by at most the positive part of its cost. The low side is \<open>{h \<le> r}\<close>, the
  high side \<open>{h > r}\<close>, and both may be cut again, which gives a tree. An out-ball is a low
  side under the distance from its center, an in-ball a high side under the negated
  distance to its center, and balls carved one after another form a path-shaped tree.

  The cover has the leaves and, for every cut, the band \<open>{r - w < h \<le> r + w}\<close> of its piece.
  Colors follow the tree from left to right: the low side, the band, the high side. The
  band is the only piece that occurs twice, so a merge that needs many rounds can run on
  the bands alone, and the full piece is merged with a wide band and few rounds.

  The theorem is that every break of the greedy run costs more than \<open>w\<close>. The invariant
  \<open>paid\<close> records, for each cut whose low side holds the current color, that the run has
  paid for its height above \<open>r - w\<close>, and at a band color that it has paid for its height
  above \<open>r\<close>. A run enters the low side of a cut from above only below \<open>r - w\<close>, because the
  band has the larger color there. It takes a band color above \<open>r\<close> only where the colors of
  the high side were not allowed, and then the high side itself had a break, which by
  induction has already cost more than \<open>w\<close>.
\<close>

datatype 'v cuts = Leaf "'v set" | Cut "'v \<Rightarrow> int" int "'v cuts" "'v cuts"

fun verts :: "'v cuts \<Rightarrow> 'v set" where
  "verts (Leaf S) = S"
| "verts (Cut h r lo hi) = verts lo \<union> verts hi"

definition band :: "nat \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> int \<Rightarrow> 'v set \<Rightarrow> 'v set" where
  "band w h r V = {v \<in> V. r - int w < h v \<and> h v \<le> r + int w}"

fun pieces :: "nat \<Rightarrow> 'v cuts \<Rightarrow> 'v set list" where
  "pieces w (Leaf S) = [S]"
| "pieces w (Cut h r lo hi) =
     pieces w lo @ band w h r (verts lo \<union> verts hi) # pieces w hi"

text \<open>A height rises along an edge of the piece by at most the positive part of its cost.\<close>

definition rises :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> bool" where
  "rises E c V h \<longleftrightarrow> (\<forall>u v. (u, v) \<in> E \<longrightarrow> u \<in> V \<longrightarrow> v \<in> V \<longrightarrow> h v \<le> h u + int (nat (c u v)))"

lemma risesD:
  "rises E c V h \<Longrightarrow> (u, v) \<in> E \<Longrightarrow> u \<in> V \<Longrightarrow> v \<in> V \<Longrightarrow> h v \<le> h u + int (nat (c u v))"
  unfolding rises_def by blast

fun cut_ok :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v cuts \<Rightarrow> bool" where
  "cut_ok E c (Leaf S) \<longleftrightarrow> True"
| "cut_ok E c (Cut h r lo hi) \<longleftrightarrow>
     (\<forall>v\<in>verts lo. h v \<le> r) \<and> (\<forall>v\<in>verts hi. r < h v) \<and>
     rises E c (verts lo \<union> verts hi) h \<and>
     cut_ok E c lo \<and> cut_ok E c hi"

fun paid :: "nat \<Rightarrow> 'v cuts \<Rightarrow> int \<Rightarrow> 'v \<Rightarrow> nat \<Rightarrow> bool" where
  "paid w (Leaf S) p x j \<longleftrightarrow> True"
| "paid w (Cut h r lo hi) p x j \<longleftrightarrow>
     (if j < length (pieces w lo) then h x - r + int w \<le> p \<and> paid w lo p x j
      else if j = length (pieces w lo) then h x - r \<le> p
      else paid w hi p x (j - Suc (length (pieces w lo))))"

subsection \<open>Colors of a list with a middle piece\<close>

lemma gmax_Some_iff:
  "gmax cs k x = Some j \<longleftrightarrow>
     j \<le> k \<and> j < length cs \<and> x \<in> cs ! j \<and> (\<forall>i\<le>k. i < length cs \<longrightarrow> x \<in> cs ! i \<longrightarrow> i \<le> j)"
  (is "?L \<longleftrightarrow> ?R")
proof
  assume ?L
  then show ?R
    using gmax_SomeD[of cs k x j] by blast
next
  assume r: ?R
  then have "gmax cs k x \<noteq> None"
    unfolding gmax_None by blast
  then obtain j' where j': "gmax cs k x = Some j'"
    by blast
  have "j \<le> j'"
    using gmax_SomeD(4)[OF j'] r by blast
  moreover have "j' \<le> j"
    using gmax_SomeD(1,2,3)[OF j'] r by blast
  ultimately show ?L
    using j' by simp
qed

lemma mid_nth:
  "(A @ N # B) ! i =
     (if i < length A then A ! i else if i = length A then N else B ! (i - Suc (length A)))"
  by (auto simp: nth_append nth_Cons')

lemma gmax_lo_same:
  assumes "gmax (A @ N # B) k x = Some j" "k < length A"
  shows "gmax A k x = Some j"
proof -
  note g = gmax_SomeD[OF assms(1)]
  show ?thesis
    unfolding gmax_Some_iff
  proof (intro conjI allI impI)
    show "j \<le> k" by (rule g(1))
    show "j < length A" using g(1) assms(2) by simp
    show "x \<in> A ! j" using g(3) g(1) assms(2) by (simp add: mid_nth)
    fix i assume "i \<le> k" "i < length A" "x \<in> A ! i"
    then show "i \<le> j" using g(4)[of i] by (simp add: mid_nth)
  qed
qed

lemma gmax_lo_top:
  assumes "gmax (A @ N # B) k x = Some j" "j < length A" "length A \<le> k"
  shows "gmax A (gtop A) x = Some j \<and> x \<notin> N"
proof -
  note g = gmax_SomeD[OF assms(1)]
  have "x \<notin> N"
  proof
    assume "x \<in> N"
    then have "length A \<le> j"
      using g(4)[of "length A"] assms(3) by (simp add: mid_nth)
    then show False using assms(2) by simp
  qed
  moreover have "gmax A (gtop A) x = Some j"
    unfolding gmax_Some_iff
  proof (intro conjI allI impI)
    show "j \<le> gtop A" using assms(2) by simp
    show "j < length A" by (rule assms(2))
    show "x \<in> A ! j" using g(3) assms(2) by (simp add: mid_nth)
    fix i assume "i \<le> gtop A" "i < length A" "x \<in> A ! i"
    then show "i \<le> j" using g(4)[of i] assms(3) by (simp add: mid_nth)
  qed
  ultimately show ?thesis by simp
qed

lemma gmax_mid:
  assumes "gmax (A @ N # B) k x = Some (length A)"
  shows "x \<in> N" "\<And>i. i < length B \<Longrightarrow> Suc (length A + i) \<le> k \<Longrightarrow> x \<notin> B ! i"
proof -
  note g = gmax_SomeD[OF assms(1)]
  show "x \<in> N" using g(3) by (simp add: mid_nth)
  show "x \<notin> B ! i" if "i < length B" "Suc (length A + i) \<le> k" for i
  proof
    assume "x \<in> B ! i"
    then have "Suc (length A + i) \<le> length A"
      using g(4)[of "Suc (length A + i)"] that by (simp add: mid_nth)
    then show False by simp
  qed
qed

lemma gmax_hi:
  assumes "gmax (A @ N # B) k x = Some j" "length A < j"
  shows "gmax B (k - Suc (length A)) x = Some (j - Suc (length A))"
proof -
  note g = gmax_SomeD[OF assms(1)]
  show ?thesis
    unfolding gmax_Some_iff
  proof (intro conjI allI impI)
    show "j - Suc (length A) \<le> k - Suc (length A)" using g(1) by simp
    show "j - Suc (length A) < length B" using g(2) assms(2) by simp
    show "x \<in> B ! (j - Suc (length A))" using g(3) assms(2) by (simp add: mid_nth)
    fix i assume i: "i \<le> k - Suc (length A)" "i < length B" "x \<in> B ! i"
    have "Suc (length A + i) \<le> k" using i(1) g(1) assms(2) by simp
    then have "Suc (length A + i) \<le> j"
      using g(4)[of "Suc (length A + i)"] i by (simp add: mid_nth)
    then show "i \<le> j - Suc (length A)" by simp
  qed
qed

lemma gmax_none_lo:
  assumes "gmax (A @ N # B) k x = None" "k < length A"
  shows "gmax A k x = None"
  using assms unfolding gmax_None by (auto simp: mid_nth)

lemma gmax_none_ge:
  assumes "gmax (A @ N # B) k x = None" "length A \<le> k"
  shows "(\<forall>i<length A. x \<notin> A ! i) \<and> x \<notin> N"
proof -
  have n: "\<And>i. i \<le> k \<Longrightarrow> i < length (A @ N # B) \<Longrightarrow> x \<notin> (A @ N # B) ! i"
    using assms(1) unfolding gmax_None by blast
  have "x \<notin> A ! i" if "i < length A" for i
    using n[of i] that assms(2) by (simp add: mid_nth)
  moreover have "x \<notin> N"
    using n[of "length A"] assms(2) by (simp add: mid_nth)
  ultimately show ?thesis by blast
qed

lemma gmax_none_hi:
  assumes "gmax (A @ N # B) k x = None" "length A < k"
  shows "gmax B (k - Suc (length A)) x = None"
proof -
  have n: "\<And>i. i \<le> k \<Longrightarrow> i < length (A @ N # B) \<Longrightarrow> x \<notin> (A @ N # B) ! i"
    using assms(1) unfolding gmax_None by blast
  show ?thesis
    unfolding gmax_None
  proof (intro allI impI)
    fix i assume "i \<le> k - Suc (length A)" "i < length B"
    then show "x \<notin> B ! i"
      using n[of "Suc (length A + i)"] assms(2) by (simp add: mid_nth)
  qed
qed

subsection \<open>The pieces cover the tree\<close>

lemma pieces_sub: "j < length (pieces w t) \<Longrightarrow> pieces w t ! j \<subseteq> verts t"
proof (induction t arbitrary: j)
  case (Leaf S)
  then show ?case by simp
next
  case (Cut h r lo hi)
  consider "j < length (pieces w lo)" | "j = length (pieces w lo)" | "length (pieces w lo) < j"
    by linarith
  then show ?case
  proof cases
    case 1
    then show ?thesis using Cut.IH(1)[of j] by (auto simp: mid_nth)
  next
    case 2
    then show ?thesis by (auto simp: mid_nth band_def)
  next
    case 3
    then have "j - Suc (length (pieces w lo)) < length (pieces w hi)"
      using Cut.prems by simp
    then show ?thesis using Cut.IH(2)[of "j - Suc (length (pieces w lo))"] 3 by (auto simp: mid_nth)
  qed
qed

lemma pieces_cover: "x \<in> verts t \<Longrightarrow> \<exists>j<length (pieces w t). x \<in> pieces w t ! j"
proof (induction t)
  case (Leaf S)
  then show ?case by simp
next
  case (Cut h r lo hi)
  show ?case
  proof (cases "x \<in> verts lo")
    case True
    then obtain j where "j < length (pieces w lo)" "x \<in> pieces w lo ! j"
      using Cut.IH(1) by blast
    then show ?thesis by (intro exI[of _ j]) (simp add: mid_nth)
  next
    case False
    then have "x \<in> verts hi" using Cut.prems by simp
    then obtain i where "i < length (pieces w hi)" "x \<in> pieces w hi ! i"
      using Cut.IH(2) by blast
    then show ?thesis
      by (intro exI[of _ "Suc (length (pieces w lo) + i)"]) (simp add: mid_nth)
  qed
qed

subsection \<open>The invariant of the greedy run\<close>

lemma paid_mono: "paid w t p x j \<Longrightarrow> p \<le> q \<Longrightarrow> paid w t q x j"
  by (induction t arbitrary: j) auto

lemma paid_start:
  assumes "cut_ok E c t" "x \<in> verts t" "gmax (pieces w t) (gtop (pieces w t)) x = Some j"
  shows "paid w t 0 x j"
  using assms
proof (induction t arbitrary: j)
  case (Leaf S)
  show ?case by simp
next
  case (Cut h r lo hi)
  let ?A = "pieces w lo" and ?B = "pieces w hi"
  let ?N = "band w h r (verts lo \<union> verts hi)"
  let ?n = "length ?A"
  have g: "gmax (?A @ ?N # ?B) (?n + length ?B) x = Some j"
    using Cut.prems(3) by simp
  have ok: "\<forall>v\<in>verts lo. h v \<le> r" "\<forall>v\<in>verts hi. r < h v" "cut_ok E c lo" "cut_ok E c hi"
    using Cut.prems(1) by auto
  consider "j < ?n" | "j = ?n" | "?n < j" by linarith
  then show ?case
  proof cases
    case 1
    have t: "gmax ?A (gtop ?A) x = Some j \<and> x \<notin> ?N"
      by (rule gmax_lo_top[OF g 1]) simp
    have xl: "x \<in> verts lo"
      using pieces_sub[of j w lo] gmax_SomeD(3)[of ?A "gtop ?A" x j] t 1 by blast
    have "h x \<le> r" using ok(1) xl by blast
    then have "h x - r + int w \<le> 0" using t xl by (auto simp: band_def)
    moreover have "paid w lo 0 x j" using Cut.IH(1)[OF ok(3) xl] t by blast
    ultimately show ?thesis using 1 by simp
  next
    case 2
    have m: "gmax (?A @ ?N # ?B) (?n + length ?B) x = Some ?n" using g 2 by simp
    have xN: "x \<in> ?N" by (rule gmax_mid(1)[OF m])
    have "x \<notin> verts hi"
    proof
      assume "x \<in> verts hi"
      then obtain i where i: "i < length ?B" "x \<in> ?B ! i"
        using pieces_cover[of x hi w] by blast
      have "x \<notin> ?B ! i"
        by (rule gmax_mid(2)[OF m i(1)]) (use i(1) in simp)
      then show False using i(2) by simp
    qed
    then have "x \<in> verts lo" using xN by (auto simp: band_def)
    then have "h x - r \<le> 0" using ok(1) by auto
    then show ?thesis using 2 by simp
  next
    case 3
    have "gmax ?B (?n + length ?B - Suc ?n) x = Some (j - Suc ?n)"
      by (rule gmax_hi[OF g 3])
    then have top: "gmax ?B (gtop ?B) x = Some (j - Suc ?n)" by simp
    have xh: "x \<in> verts hi"
      using pieces_sub[of "j - Suc ?n" w hi] gmax_SomeD(2,3)[OF top] by blast
    show ?thesis using Cut.IH(2)[OF ok(4) xh top] 3 by simp
  qed
qed

lemma paid_stop:
  assumes "cut_ok E c t" "(u, v) \<in> E" "u \<in> verts t" "v \<in> verts t"
    "j < length (pieces w t)" "u \<in> pieces w t ! j" "paid w t p u j"
    "gmax (pieces w t) j v = None"
  shows "int w + 1 \<le> p + int (nat (c u v))"
  using assms
proof (induction t arbitrary: j)
  case (Leaf S)
  then show ?case by (auto simp: gmax_None)
next
  case (Cut h r lo hi)
  let ?A = "pieces w lo" and ?B = "pieces w hi"
  let ?N = "band w h r (verts lo \<union> verts hi)"
  let ?n = "length ?A"
  have g: "gmax (?A @ ?N # ?B) j v = None" using Cut.prems(8) by simp
  have ok: "\<forall>v\<in>verts lo. h v \<le> r" "\<forall>v\<in>verts hi. r < h v" "cut_ok E c lo" "cut_ok E c hi"
    using Cut.prems(1) by auto
  have rs: "rises E c (verts lo \<union> verts hi) h"
    using Cut.prems(1) by simp
  have lip: "h v \<le> h u + int (nat (c u v))"
    by (rule risesD[OF rs Cut.prems(2)]) (use Cut.prems(3,4) in simp_all)
  have jl: "j < ?n + Suc (length ?B)" using Cut.prems(5) by simp
  have uj: "u \<in> (?A @ ?N # ?B) ! j" using Cut.prems(6) by simp
  consider "j < ?n" | "j = ?n" | "?n < j" by linarith
  then show ?case
  proof cases
    case 1
    have uA: "u \<in> ?A ! j" using uj 1 by (simp add: mid_nth)
    have ul: "u \<in> verts lo" using pieces_sub[of j w lo] uA 1 by blast
    have p1: "h u - r + int w \<le> p" and p2: "paid w lo p u j"
      using Cut.prems(7) 1 by simp_all
    show ?thesis
    proof (cases "v \<in> verts lo")
      case True
      have "gmax ?A j v = None" by (rule gmax_none_lo[OF g 1])
      then show ?thesis using Cut.IH(1)[OF ok(3) Cut.prems(2) ul True 1 uA p2] by simp
    next
      case False
      then have "v \<in> verts hi" using Cut.prems(4) by simp
      then have "r < h v" using ok(2) by blast
      then show ?thesis using lip p1 by linarith
    qed
  next
    case 2
    have p1: "h u - r \<le> p" using Cut.prems(7) 2 by simp
    have nn: "(\<forall>i<?n. v \<notin> ?A ! i) \<and> v \<notin> ?N"
      by (rule gmax_none_ge[OF g]) (use 2 in simp)
    have "v \<notin> verts lo" using pieces_cover[of v lo w] nn by blast
    then have vh: "v \<in> verts hi" using Cut.prems(4) by simp
    then have "r < h v" using ok(2) by blast
    then have "r + int w < h v" using nn vh by (auto simp: band_def)
    then show ?thesis using lip p1 by linarith
  next
    case 3
    have uB: "u \<in> ?B ! (j - Suc ?n)" using uj 3 by (simp add: mid_nth)
    have jb: "j - Suc ?n < length ?B" using jl 3 by simp
    have uh: "u \<in> verts hi" using pieces_sub[OF jb] uB by blast
    have p2: "paid w hi p u (j - Suc ?n)" using Cut.prems(7) 3 by simp
    have nn: "(\<forall>i<?n. v \<notin> ?A ! i) \<and> v \<notin> ?N"
      by (rule gmax_none_ge[OF g]) (use 3 in simp)
    have "v \<notin> verts lo" using pieces_cover[of v lo w] nn by blast
    then have vh: "v \<in> verts hi" using Cut.prems(4) by simp
    have none: "gmax ?B (j - Suc ?n) v = None" by (rule gmax_none_hi[OF g 3])
    show ?thesis by (rule Cut.IH(2)[OF ok(4) Cut.prems(2) uh vh jb uB p2 none])
  qed
qed

lemma paid_step:
  assumes "cut_ok E c t" "(u, v) \<in> E" "u \<in> verts t" "v \<in> verts t"
    "j < length (pieces w t)" "u \<in> pieces w t ! j" "paid w t p u j" "0 \<le> p"
    "gmax (pieces w t) j v = Some j'"
  shows "paid w t (p + int (nat (c u v))) v j'"
  using assms
proof (induction t arbitrary: j j')
  case (Leaf S)
  show ?case by simp
next
  case (Cut h r lo hi)
  let ?A = "pieces w lo" and ?B = "pieces w hi"
  let ?N = "band w h r (verts lo \<union> verts hi)"
  let ?n = "length ?A"
  let ?q = "p + int (nat (c u v))"
  have q0: "0 \<le> ?q" "p \<le> ?q" using Cut.prems(8) by simp_all
  have g: "gmax (?A @ ?N # ?B) j v = Some j'" using Cut.prems(9) by simp
  have j'j: "j' \<le> j" by (rule gmax_SomeD(1)[OF g])
  have ok: "\<forall>v\<in>verts lo. h v \<le> r" "\<forall>v\<in>verts hi. r < h v" "cut_ok E c lo" "cut_ok E c hi"
    using Cut.prems(1) by auto
  have rs: "rises E c (verts lo \<union> verts hi) h"
    using Cut.prems(1) by simp
  have lip: "h v \<le> h u + int (nat (c u v))"
    by (rule risesD[OF rs Cut.prems(2)]) (use Cut.prems(3,4) in simp_all)
  have jl: "j < ?n + Suc (length ?B)" using Cut.prems(5) by simp
  have uj: "u \<in> (?A @ ?N # ?B) ! j" using Cut.prems(6) by simp
  consider "j' < ?n" | "j' = ?n" | "?n < j'" by linarith
  then show ?case
  proof cases
    case 1
    show ?thesis
    proof (cases "j < ?n")
      case True
      have uA: "u \<in> ?A ! j" using uj True by (simp add: mid_nth)
      have ul: "u \<in> verts lo" using pieces_sub[of j w lo] uA True by blast
      have p1: "h u - r + int w \<le> p" and p2: "paid w lo p u j"
        using Cut.prems(7) True by simp_all
      have gA: "gmax ?A j v = Some j'" by (rule gmax_lo_same[OF g True])
      have vl: "v \<in> verts lo"
        using pieces_sub[of j' w lo] gmax_SomeD(2,3)[OF gA] by blast
      have "paid w lo ?q v j'"
        by (rule Cut.IH(1)[OF ok(3) Cut.prems(2) ul vl True uA p2 Cut.prems(8) gA])
      moreover have "h v - r + int w \<le> ?q" using lip p1 by linarith
      ultimately show ?thesis using 1 by simp
    next
      case False
      have t: "gmax ?A (gtop ?A) v = Some j' \<and> v \<notin> ?N"
        by (rule gmax_lo_top[OF g 1]) (use False in simp)
      have vl: "v \<in> verts lo"
        using pieces_sub[of j' w lo] gmax_SomeD(3)[of ?A "gtop ?A" v j'] t 1 by blast
      have "h v \<le> r" using ok(1) vl by blast
      then have "h v - r + int w \<le> 0" using t vl by (auto simp: band_def)
      then have "h v - r + int w \<le> ?q" using q0(1) by linarith
      moreover have p0: "paid w lo 0 v j'" using paid_start[OF ok(3) vl] t by blast
      have "paid w lo ?q v j'" by (rule paid_mono[OF p0 q0(1)])
      ultimately show ?thesis using 1 by simp
    qed
  next
    case 2
    have m: "gmax (?A @ ?N # ?B) j v = Some ?n" using g 2 by simp
    have vN: "v \<in> ?N" by (rule gmax_mid(1)[OF m])
    have nj: "?n \<le> j" using j'j 2 by simp
    have "h v - r \<le> ?q"
    proof (cases "j = ?n")
      case True
      have "h u - r \<le> p" using Cut.prems(7) True by simp
      then show ?thesis using lip by linarith
    next
      case False
      then have 3: "?n < j" using nj by simp
      show ?thesis
      proof (cases "v \<in> verts lo")
        case True
        then have "h v \<le> r" using ok(1) by blast
        then show ?thesis using q0(1) by linarith
      next
        case False
        then have vh: "v \<in> verts hi" using Cut.prems(4) by simp
        have uB: "u \<in> ?B ! (j - Suc ?n)" using uj 3 by (simp add: mid_nth)
        have jb: "j - Suc ?n < length ?B" using jl 3 by simp
        have uh: "u \<in> verts hi" using pieces_sub[OF jb] uB by blast
        have p2: "paid w hi p u (j - Suc ?n)" using Cut.prems(7) 3 by simp
        have none: "gmax ?B (j - Suc ?n) v = None"
          unfolding gmax_None
        proof (intro allI impI)
          fix i assume "i \<le> j - Suc ?n" "i < length ?B"
          then show "v \<notin> ?B ! i" using gmax_mid(2)[OF m, of i] 3 by simp
        qed
        have "int w + 1 \<le> ?q"
          by (rule paid_stop[OF ok(4) Cut.prems(2) uh vh jb uB p2 none])
        moreover have "h v \<le> r + int w" using vN by (simp add: band_def)
        ultimately show ?thesis by linarith
      qed
    qed
    then show ?thesis using 2 by simp
  next
    case 3
    have nj: "?n < j" using j'j 3 by simp
    have gB: "gmax ?B (j - Suc ?n) v = Some (j' - Suc ?n)" by (rule gmax_hi[OF g 3])
    have uB: "u \<in> ?B ! (j - Suc ?n)" using uj nj by (simp add: mid_nth)
    have jb: "j - Suc ?n < length ?B" using jl nj by simp
    have uh: "u \<in> verts hi" using pieces_sub[OF jb] uB by blast
    have p2: "paid w hi p u (j - Suc ?n)" using Cut.prems(7) nj by simp
    have vh: "v \<in> verts hi"
      using pieces_sub[of "j' - Suc ?n" w hi] gmax_SomeD(2,3)[OF gB] by blast
    have "paid w hi ?q v (j' - Suc ?n)"
      by (rule Cut.IH(2)[OF ok(4) Cut.prems(2) uh vh jb uB p2 Cut.prems(8) gB])
    then show ?thesis using 3 by simp
  qed
qed

subsection \<open>Every break costs more than the band width\<close>

theorem band_breaks:
  assumes "cut_ok E c t"
  shows "breaks_cost E c (verts t) (pieces w t) (Suc w)"
proof (rule breaks_costI[where I = "\<lambda>ys j. paid w t (int (posc c ys)) (last ys) j"])
  fix x j
  assume "x \<in> verts t" "gmax (pieces w t) (gtop (pieces w t)) x = Some j"
  then show "paid w t (int (posc c [x])) (last [x]) j"
    using paid_start[OF assms] by simp
next
  fix ys x j j'
  assume I: "paid w t (int (posc c ys)) (last ys) j" and ne: "ys \<noteq> []"
    and wk: "walk E (ys @ [x])" and sub: "set (ys @ [x]) \<subseteq> verts t"
    and lj: "last ys \<in> pieces w t ! j" and jl: "j < length (pieces w t)"
    and g: "gmax (pieces w t) j x = Some j'"
  have e: "(last ys, x) \<in> E" using wk ne by (simp add: walk_snoc)
  have lv: "last ys \<in> verts t" using sub ne by auto
  have xv: "x \<in> verts t" using sub by simp
  have "paid w t (int (posc c ys) + int (nat (c (last ys) x))) x j'"
    by (rule paid_step[OF assms e lv xv jl lj I _ g]) simp
  then show "paid w t (int (posc c (ys @ [x]))) (last (ys @ [x])) j'"
    using ne by (simp add: posc_snoc)
next
  fix ys x j
  assume I: "paid w t (int (posc c ys)) (last ys) j" and ne: "ys \<noteq> []"
    and wk: "walk E (ys @ [x])" and sub: "set (ys @ [x]) \<subseteq> verts t"
    and lj: "last ys \<in> pieces w t ! j" and jl: "j < length (pieces w t)"
    and g: "gmax (pieces w t) j x = None"
  have e: "(last ys, x) \<in> E" using wk ne by (simp add: walk_snoc)
  have lv: "last ys \<in> verts t" using sub ne by auto
  have xv: "x \<in> verts t" using sub by simp
  have "int w + 1 \<le> int (posc c ys) + int (nat (c (last ys) x))"
    by (rule paid_stop[OF assms e lv xv jl lj I g])
  then show "Suc w \<le> posc c (ys @ [x])"
    unfolding posc_snoc[OF ne] by linarith
qed

lemma band_covers: "covers (verts t) (pieces w t)"
proof (unfold covers_def, intro ballI)
  fix x assume "x \<in> verts t"
  then show "\<exists>j<length (pieces w t). x \<in> pieces w t ! j" by (rule pieces_cover)
qed

subsection \<open>Restriction to a region\<close>

text \<open>
  The bands of one width are computed from the bands of the next smaller width by a merge
  on their union. The same tree, cut down to that union, describes its cover.
\<close>

fun inside :: "'v set \<Rightarrow> 'v cuts \<Rightarrow> 'v cuts" where
  "inside U (Leaf S) = Leaf (S \<inter> U)"
| "inside U (Cut h r lo hi) = Cut h r (inside U lo) (inside U hi)"

lemma verts_inside: "verts (inside U t) = verts t \<inter> U"
  by (induction t) auto

lemma rises_mono: "rises E c V h \<Longrightarrow> W \<subseteq> V \<Longrightarrow> rises E c W h"
  unfolding rises_def by blast

lemma cut_ok_inside: "cut_ok E c t \<Longrightarrow> cut_ok E c (inside U t)"
proof (induction t)
  case (Leaf S)
  show ?case by simp
next
  case (Cut h r lo hi)
  have "rises E c (verts lo \<union> verts hi) h" using Cut.prems by simp
  then have "rises E c (verts (inside U lo) \<union> verts (inside U hi)) h"
    by (rule rises_mono) (auto simp: verts_inside)
  then show ?case using Cut by (simp add: verts_inside)
qed

lemma band_Int: "band w h r (V \<inter> U) = band w h r V \<inter> U"
  by (auto simp: band_def)

lemma pieces_inside: "pieces w (inside U t) = map (\<lambda>S. S \<inter> U) (pieces w t)"
proof (induction t)
  case (Leaf S)
  show ?case by simp
next
  case (Cut h r lo hi)
  have "verts (inside U lo) \<union> verts (inside U hi) = (verts lo \<union> verts hi) \<inter> U"
    by (auto simp: verts_inside)
  then show ?case using Cut by (simp add: band_Int)
qed

subsection \<open>Balls carved one after another\<close>

text \<open>
  Each cut takes the low side of its height from what the earlier cuts left. A height that
  rises on the whole piece rises on every remainder, so the heights may be computed once.
\<close>

fun carve :: "(('v \<Rightarrow> int) \<times> int) list \<Rightarrow> 'v set \<Rightarrow> 'v cuts" where
  "carve [] P = Leaf P"
| "carve ((h, r) # cs) P = Cut h r (Leaf {v \<in> P. h v \<le> r}) (carve cs {v \<in> P. r < h v})"

lemma verts_carve: "verts (carve cs P) = P"
  by (induction cs P rule: carve.induct) auto

lemma cut_ok_carve:
  "(\<And>h r. (h, r) \<in> set cs \<Longrightarrow> rises E c P h) \<Longrightarrow> cut_ok E c (carve cs P)"
proof (induction cs P rule: carve.induct)
  case (1 P)
  show ?case by simp
next
  case (2 h r cs P)
  have eq: "{v \<in> P. h v \<le> r} \<union> {v \<in> P. r < h v} = P" by auto
  have "rises E c P h" by (rule "2.prems"[of h r]) simp
  moreover have "cut_ok E c (carve cs {v \<in> P. r < h v})"
  proof (rule "2.IH")
    fix h' r' assume in_cs: "(h', r') \<in> set cs"
    have "rises E c P h'" by (rule "2.prems"[of h' r']) (use in_cs in simp)
    then show "rises E c {v \<in> P. r < h v} h'" by (rule rises_mono) auto
  qed
  ultimately show ?case by (simp add: verts_carve eq)
qed

subsection \<open>The merge on a band cover\<close>

text \<open>
  With bands of width \<open>w\<close> the merge returns within \<open>B\<close> rounds as soon as \<open>2d \<le> B (w + 1)\<close>.
  The piece only has to lie inside a set that satisfies the call invariant, so the bound
  holds for every region of the parent.
\<close>

theorem stage_band_returns:
  assumes R: "restricted E c" and lower: "\<forall>(u,v)\<in>E. -2 \<le> c u v"
    and P: "finite P" "call_inv E c P d" and A: "verts t \<subseteq> P" "verts t \<noteq> {}"
    and d: "1 \<le> d" and ok: "cut_ok E c t" and cap: "2*d \<le> B * Suc w"
    and run: "rounds E c (verts t) (nonempty (pieces w t)) (min B (card (verts t))) labels after"
  shows "\<forall>v\<in>verts t. labels (min B (card (verts t))) v = after (min B (card (verts t)) - 1) v"
proof -
  have bc: "breaks_cost E c (verts t) (nonempty (pieces w t)) (Suc w)"
    by (rule breaks_cost_nonempty[OF band_breaks[OF ok]])
  have cov: "covers (verts t) (nonempty (pieces w t))"
    by (rule covers_nonempty[OF band_covers])
  have fin: "finite (verts t)" using P(1) A(1) by (rule finite_subset[rotated])
  have inv: "call_inv E c (verts t) d" by (rule call_inv_mono[OF P(2) A(1) P(1) order_refl])
  have B: "1 \<le> B" using cap d by (cases B) auto
  show ?thesis by (rule merge_returns[OF R lower fin A(2) inv d cov bc _ cap B run]) simp
qed

context merge_graph
begin

theorem band_potential:
  assumes R: "restricted E cw" and parent: "finite X" "call_inv E cw X d" "P \<subseteq> X"
    and size: "1 \<le> n" "1 \<le> d" and cap: "2*d \<le> Suc bound * Suc w"
    and tree: "cut_ok E cw t" "verts t = P" "cs' = nonempty (pieces w t)"
  obtains lab where "merge = Return lab" "length lab = n"
    "\<forall>u<n. -2 * int n \<le> lab!u \<and> lab!u \<le> 0" "feasible E cw P (lf lab)"
proof -
  have lower: "\<forall>(u,v)\<in>E. -2 \<le> cw u v" using lowc by auto
  have fin: "finite P" by (simp add: P_def)
  have ne: "P \<noteq> {}" using card_P size by auto
  show thesis
  proof (cases merge)
    case (Return lab) then show thesis using merge_valid(1)[OF size(1) Return] that by blast
  next
    case NegCycle
    have nf: "\<not> below_floor"
      using walk_floor[OF R lower fin] unfolding below_floor_iff by fastforce
    let ?k = "min (Suc bound) n"
    obtain l f where run: "rounds E cw P cs' ?k l f"
      and changing: "\<forall>r<?k. \<exists>v\<in>P. l (Suc r) v \<noteq> f r v"
      using merge_valid(2)[OF size(1) NegCycle] nf by blast
    have run': "rounds E cw (verts t) (nonempty (pieces w t))
        (min (Suc bound) (card (verts t))) l f"
      using run tree(2,3) card_P by simp
    have "\<forall>v\<in>verts t. l (min (Suc bound) (card (verts t))) v
        = f (min (Suc bound) (card (verts t)) - 1) v"
      by (rule stage_band_returns[OF R lower parent(1,2) _ _ size(2) tree(1) cap run'])
        (use tree(2) parent(3) ne in simp_all)
    then have settled: "\<forall>v\<in>P. l ?k v = f (?k-1) v" using tree(2) card_P by simp
    have k: "Suc (?k-1) = ?k" using size(1) by simp
    have "?k-1 < ?k" using k by (metis lessI)
    with changing settled k show thesis by metis
  qed
qed

end

end
