theory Scaling_Model
  imports Potential_Model
begin

text \<open>
  The scaling loop of \<open>Scaling::solve\<close> (\<open>src/almost_linear.cpp\<close>, lines 491--516). Weights are
  multiplied by \<open>2^shift\<close>, \<open>shift = bits n + 1\<close>. From the scale \<open>bits(negative) + shift\<close> down
  to 0, prices double, the capped costs \<open>min limit (\<lfloor>W / 2^j\<rfloor> + 2 + p u - p v)\<close> are formed,
  and \<open>potential\<close> on all vertices corrects the prices. Edges are indexed by id: \<open>ef\<close>, \<open>et\<close>
  and \<open>w\<close> hold tail, head and weight, and parallel edges have been merged.
\<close>

datatype sres = SNeg | SPrice "int list" | SBug

locale scaling_data =
  fixes N :: nat and st0 to0 eid0 st1 to1 eid1 :: "nat list" and ef et :: "nat list" and w :: "int list"
    and order :: "nat list"
begin

definition M :: nat where "M = length w"
definition mass :: "nat list" where "mass = map (\<lambda>v. Suc (deg st0 v + deg st1 v)) [0..<N]"
definition L :: nat where "L = max 1 (bits (sum_list mass - 1))"
definition S :: nat where "S = 384 * L"

definition shift :: nat where "shift = bits N + 1"
definition sw :: "int list" where "sw = map (\<lambda>x. x * 2 ^ shift) w"
definition negative :: nat where "negative = fold (\<lambda>x a. max a (nat (- x))) w 0"
definition scales :: nat where "scales = (if negative = 0 then 0 else bits negative + shift)"
definition limit :: int where "limit = 4 * int N + 4"

definition costs :: "nat \<Rightarrow> int list \<Rightarrow> int list" where
  "costs j pr = map (\<lambda>i. min limit (sw ! i div 2 ^ j + 2 + pr ! (ef ! i) - pr ! (et ! i))) [0..<M]"

text \<open>\<open>price[order[i]] += correction[i]\<close> (line 512).\<close>

definition add_corr :: "int list \<Rightarrow> int list \<Rightarrow> int list" where
  "add_corr pr corr = fold (\<lambda>i p. p[order ! i := p ! (order ! i) + corr ! i]) [0..<N] pr"

text \<open>One scale per element of the list; the trees of the calls are returned for their cost.\<close>

fun sloop :: "nat list \<Rightarrow> int list \<Rightarrow> pst \<Rightarrow> sres \<times> nat call list" where
  "sloop [] pr s = (SPrice pr, [])"
| "sloop (j # js) pr s = (let pr2 = map (\<lambda>p. 2 * p) pr; c = costs j pr2 in
     if \<exists>i<M. c ! i < -2 then (SBug, []) else
     case potential_ops.potential N st0 to0 eid0 st1 to1 eid1 c mass L S order (4 * N) s of
       None \<Rightarrow> (SBug, [])
     | Some (NegCycle, t, s') \<Rightarrow> (SNeg, [t])
     | Some (Return corr, t, s') \<Rightarrow> (case sloop js (add_corr pr2 corr) s' of (r, ts) \<Rightarrow> (r, t # ts)))"

definition state0 :: pst where "state0 = (replicate N 0, replicate N 0, replicate N 0, 0)"

definition scaling :: "sres \<times> nat call list" where
  "scaling = sloop (rev [0..<scales]) (replicate N 0) state0"

end

locale scaling_graph = scaling_data +
  assumes csr0: "length st0 = Suc N" "st0 ! 0 = 0" "sorted st0" "st0 ! N = length to0" "length eid0 = length to0"
    and h0: "\<And>e. e < length to0 \<Longrightarrow> to0 ! e < N \<and> eid0 ! e < length w"
    and csr1: "length st1 = Suc N" "st1 ! 0 = 0" "sorted st1" "st1 ! N = length to1" "length eid1 = length to1"
    and h1: "\<And>e. e < length to1 \<Longrightarrow> to1 ! e < N \<and> eid1 ! e < length w"
    and lens: "length ef = length w" "length et = length w"
    and ends: "\<And>i. i < length w \<Longrightarrow> ef ! i < N \<and> et ! i < N"
    and out0: "\<And>x e. x < N \<Longrightarrow> e \<in> set (out_edges st0 x) \<Longrightarrow> ef ! (eid0 ! e) = x \<and> et ! (eid0 ! e) = to0 ! e"
    and in1: "\<And>y e. y < N \<Longrightarrow> e \<in> set (out_edges st1 y) \<Longrightarrow> et ! (eid1 ! e) = y \<and> ef ! (eid1 ! e) = to1 ! e"
    and all0: "\<And>i. i < length w \<Longrightarrow> \<exists>e \<in> set (out_edges st0 (ef ! i)). eid0 ! e = i"
    and all1: "\<And>i. i < length w \<Longrightarrow> \<exists>e \<in> set (out_edges st1 (et ! i)). eid1 ! e = i"
    and uniq: "\<And>i i'. i < length w \<Longrightarrow> i' < length w \<Longrightarrow> ef ! i = ef ! i' \<Longrightarrow> et ! i = et ! i' \<Longrightarrow> i = i'"
    and order: "distinct order" "set order = {..<N}"
    and sizes: "0 < N" "N < 2 ^ 62" "Suc (length to0) < 2 ^ 62" "length to1 < 2 ^ 62"
    and w64: "\<And>i. i < length w \<Longrightarrow> - (2 ^ 63) \<le> w ! i \<and> w ! i < 2 ^ 63"
begin

subsection \<open>The graph of one scale\<close>

definition Eg :: "(nat \<times> nat) set" where "Eg = {(ef ! i, et ! i) | i. i < M}"
definition eix :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "eix u v = (THE i. i < M \<and> ef ! i = u \<and> et ! i = v)"
definition Wf :: "nat \<Rightarrow> nat \<Rightarrow> int" where "Wf u v = sw ! eix u v"
definition cwj :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "cwj j pr u v = min limit (Wf u v div 2 ^ j + 2 + pr ! u - pr ! v)"

lemma eix: "i < M \<Longrightarrow> eix (ef ! i) (et ! i) = i"
  unfolding eix_def using uniq by (intro the_equality) (auto simp: M_def)

lemma cwj_edge: "i < M \<Longrightarrow> cwj j pr (ef ! i) (et ! i) = costs j pr ! i"
  by (simp add: cwj_def costs_def Wf_def eix)

lemma Eg_iff: "(x, y) \<in> Eg \<longleftrightarrow> (\<exists>i<M. ef ! i = x \<and> et ! i = y)"
  by (auto simp: Eg_def)

lemma sum_deg: "sorted st \<Longrightarrow> n < length st \<Longrightarrow> sum_list (map (deg st) [0..<n]) = st ! n - st ! 0"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have "st ! 0 \<le> st ! n" "st ! n \<le> st ! Suc n" using Suc.prems by (simp_all add: sorted_nth_mono)
  then show ?case using Suc by (simp add: deg_def out_edges_def)
qed

lemma vol: "sum_list mass = N + length to0 + length to1"
proof -
  have "sum_list mass = (\<Sum>v\<leftarrow>[0..<N]. Suc (deg st0 v + deg st1 v))" by (simp add: mass_def)
  also have "\<dots> = N + sum_list (map (deg st0) [0..<N]) + sum_list (map (deg st1) [0..<N])"
    by (induction N) auto
  finally show ?thesis using sum_deg[of st0 N] sum_deg[of st1 N] csr0 csr1 by simp
qed

lemma bits_below: "x < 2 ^ k \<Longrightarrow> bits x \<le> k"
proof (rule ccontr)
  assume x: "x < 2 ^ k" and "\<not> bits x \<le> k"
  then have k: "k \<le> bits x - 1" by simp
  have "0 < x" using \<open>\<not> bits x \<le> k\<close> by (cases x) auto
  then have "2 ^ (bits x - 1) \<le> x" by (rule two_power_bits_le)
  moreover have "(2::nat) ^ k \<le> 2 ^ (bits x - 1)" using k by (intro power_increasing) auto
  ultimately show False using x by linarith
qed

lemma L_bounds: "1 \<le> L" "L \<le> 64" "sum_list mass \<le> 2 ^ L"
proof -
  show "1 \<le> L" by (simp add: L_def)
  have "sum_list mass - 1 < 2 ^ 64" using vol sizes by simp
  then have "bits (sum_list mass - 1) \<le> 64" by (rule bits_below)
  then show "L \<le> 64" by (simp add: L_def)
  have "sum_list mass - 1 < 2 ^ bits (sum_list mass - 1)" by (rule less_two_power_bits)
  also have "\<dots> \<le> 2 ^ L" by (intro power_increasing) (auto simp: L_def)
  finally show "sum_list mass \<le> 2 ^ L" by linarith
qed

lemma out_lt: "sorted st \<Longrightarrow> length st = Suc N \<Longrightarrow> x < N \<Longrightarrow> e \<in> set (out_edges st x) \<Longrightarrow> e < st ! N"
proof -
  assume a: "sorted st" "length st = Suc N" "x < N" "e \<in> set (out_edges st x)"
  have "st ! Suc x \<le> st ! N" using a by (intro sorted_nth_mono) auto
  then show ?thesis using a(4) by (simp add: out_edges_def)
qed

lemma e0: "x < N \<Longrightarrow> e \<in> set (out_edges st0 x) \<Longrightarrow> eid0 ! e < M \<and> ef ! (eid0 ! e) = x \<and> et ! (eid0 ! e) = to0 ! e"
  using out_lt[of st0 x e] csr0 h0 out0 by (auto simp: M_def)

lemma e1: "y < N \<Longrightarrow> e \<in> set (out_edges st1 y) \<Longrightarrow> eid1 ! e < M \<and> et ! (eid1 ! e) = y \<and> ef ! (eid1 ! e) = to1 ! e"
  using out_lt[of st1 y e] csr1 h1 in1 by (auto simp: M_def)

lemma mass_nth: "v < N \<Longrightarrow> mass ! v = Suc (deg st0 v + deg st1 v)" by (simp add: mass_def)

lemma len_costs: "length (costs j pr) = length w" by (simp add: costs_def M_def)

lemma scale_root:
  assumes c: "\<forall>i<M. - 2 \<le> costs j pr ! i"
  shows "pot_root N st0 to0 eid0 st1 to1 eid1 (costs j pr) mass L S Eg (cwj j pr) {..<N}"
proof unfold_locales
  show "length st0 = Suc N" "sorted st0" "st0 ! N = length to0" "length eid0 = length to0"
    "length st1 = Suc N" "sorted st1" "st1 ! N = length to1" "length eid1 = length to1"
    using csr0 csr1 by simp_all
  show "\<And>e. e < length to0 \<Longrightarrow> to0 ! e < N \<and> eid0 ! e < length (costs j pr)"
    "\<And>e. e < length to1 \<Longrightarrow> to1 ! e < N \<and> eid1 ! e < length (costs j pr)"
    using h0 h1 by (simp_all add: len_costs)
  show "\<And>v. v < N \<Longrightarrow> deg st0 v + deg st1 v < mass ! v" by (simp add: mass_nth)
  show "length mass = N" by (simp add: mass_def)
  show "S = 384 * L" by (simp add: S_def)
  show "1 \<le> L" "L \<le> 64" by (rule L_bounds(1), rule L_bounds(2))
  show "\<And>x e. x < N \<Longrightarrow> e \<in> set (out_edges st0 x) \<Longrightarrow> (x, to0 ! e) \<in> Eg \<and> costs j pr ! (eid0 ! e) = cwj j pr x (to0 ! e)"
  proof -
    fix x e assume "x < N" "e \<in> set (out_edges st0 x)"
    note E = e0[OF this]
    show "(x, to0 ! e) \<in> Eg \<and> costs j pr ! (eid0 ! e) = cwj j pr x (to0 ! e)"
      using E cwj_edge[of "eid0 ! e" j pr] by (auto simp: Eg_iff)
  qed
  show "\<And>y e. y < N \<Longrightarrow> e \<in> set (out_edges st1 y) \<Longrightarrow> (to1 ! e, y) \<in> Eg \<and> costs j pr ! (eid1 ! e) = cwj j pr (to1 ! e) y"
  proof -
    fix y e assume "y < N" "e \<in> set (out_edges st1 y)"
    note E = e1[OF this]
    show "(to1 ! e, y) \<in> Eg \<and> costs j pr ! (eid1 ! e) = cwj j pr (to1 ! e) y"
      using E cwj_edge[of "eid1 ! e" j pr] by (auto simp: Eg_iff)
  qed
  show "\<And>x y. (x, y) \<in> Eg \<Longrightarrow> x < N \<and> (\<exists>e\<in>set (out_edges st0 x). to0 ! e = y)"
  proof -
    fix x y assume "(x, y) \<in> Eg"
    then obtain i where i: "i < M" "ef ! i = x" "et ! i = y" by (auto simp: Eg_iff)
    obtain e where e: "e \<in> set (out_edges st0 (ef ! i))" "eid0 ! e = i" using all0 i(1) by (auto simp: M_def)
    have "ef ! i < N" using ends i(1) by (simp add: M_def)
    then show "x < N \<and> (\<exists>e\<in>set (out_edges st0 x). to0 ! e = y)" using e0[OF _ e(1)] e i by metis
  qed
  show "\<And>x y. (x, y) \<in> Eg \<Longrightarrow> y < N \<and> (\<exists>e\<in>set (out_edges st1 y). to1 ! e = x)"
  proof -
    fix x y assume "(x, y) \<in> Eg"
    then obtain i where i: "i < M" "ef ! i = x" "et ! i = y" by (auto simp: Eg_iff)
    obtain e where e: "e \<in> set (out_edges st1 (et ! i))" "eid1 ! e = i" using all1 i(1) by (auto simp: M_def)
    have "et ! i < N" using ends i(1) by (simp add: M_def)
    then show "y < N \<and> (\<exists>e\<in>set (out_edges st1 y). to1 ! e = x)" using e1[OF _ e(1)] e i by metis
  qed
  show "\<And>x y. (x, y) \<in> Eg \<Longrightarrow> - 2 \<le> cwj j pr x y"
    using c cwj_edge by (auto simp: Eg_iff)
  show "finite {..<N}" "{..<N} \<subseteq> {..<N}" by simp_all
  have "sum (\<lambda>v. mass ! v) {..<N} = sum_list mass"
    by (simp add: mass_def sum_list_sum_nth atLeast0LessThan)
  then show "sum (\<lambda>v. mass ! v) {..<N} \<le> 2 ^ L" using L_bounds(3) by simp
qed

subsection \<open>The loop\<close>

text \<open>
  Entering the scale \<open>k - 1\<close>, the reduced costs of scale \<open>k\<close> are non-negative (\<open>red_ok k\<close>).
  Doubling the prices then gives costs of at least \<open>-2\<close> at scale \<open>k - 1\<close>, so the check of
  line 509 passes, and the correction makes the reduced costs of scale \<open>k - 1\<close> non-negative.
  After \<open>t\<close> scales the prices lie in \<open>[-2n(2^t - 1), 0]\<close>.
\<close>

definition red_ok :: "nat \<Rightarrow> int list \<Rightarrow> bool" where
  "red_ok k pr \<longleftrightarrow> (\<forall>i<M. 0 \<le> sw ! i div 2 ^ k + 2 + pr ! (ef ! i) - pr ! (et ! i))"

definition pbound :: "nat \<Rightarrow> int list \<Rightarrow> bool" where
  "pbound t pr \<longleftrightarrow> length pr = N \<and> (\<forall>v<N. - (2 * int N * (2 ^ t - 1)) \<le> pr ! v \<and> pr ! v \<le> 0)"

definition sok :: "pst \<Rightarrow> bool" where
  "sok s \<longleftrightarrow> split_ctx.marks_ok N (snd s) \<and> length (fst s) = N"

definition nonneg :: bool where
  "nonneg \<longleftrightarrow> (\<forall>C. Correctness.walk Eg C \<and> 2 \<le> length C \<and> hd C = last C \<longrightarrow> 0 \<le> cost Wf C)"

lemma len_order: "length order = N"
  using distinct_card[OF order(1)] order(2) by simp

lemma order_onto: "v < N \<Longrightarrow> \<exists>a<N. order ! a = v"
  using order(2) len_order by (metis in_set_conv_nth lessThan_iff)

lemma add_corr_nth:
  assumes "length pr = N"
  shows "length (add_corr pr corr) = N" "\<And>a. a < N \<Longrightarrow> add_corr pr corr ! (order ! a) = pr ! (order ! a) + corr ! a"
proof -
  have "length (fold (\<lambda>i p. p[order ! i := p ! (order ! i) + corr ! i]) [0..<k] pr) = N
    \<and> (\<forall>a<k. fold (\<lambda>i p. p[order ! i := p ! (order ! i) + corr ! i]) [0..<k] pr ! (order ! a) = pr ! (order ! a) + corr ! a)
    \<and> (\<forall>b. k \<le> b \<longrightarrow> b < N \<longrightarrow> fold (\<lambda>i p. p[order ! i := p ! (order ! i) + corr ! i]) [0..<k] pr ! (order ! b) = pr ! (order ! b))"
    if "k \<le> N" for k
    using that
  proof (induction k)
    case 0 then show ?case using assms by simp
  next
    case (Suc k)
    have ok: "order ! k < N" using order(2) len_order Suc.prems by (metis lessThan_iff nth_mem Suc_le_lessD)
    have ne: "order ! b \<noteq> order ! k" if "b < N" "b \<noteq> k" for b
      using order(1) len_order that Suc.prems by (simp add: nth_eq_iff_index_eq)
    define F where "F = fold (\<lambda>i p. p[order ! i := p ! (order ! i) + corr ! i]) [0..<k] pr"
    have IH: "length F = N" "\<forall>a<k. F ! (order ! a) = pr ! (order ! a) + corr ! a"
      "\<forall>b. k \<le> b \<longrightarrow> b < N \<longrightarrow> F ! (order ! b) = pr ! (order ! b)"
      using Suc.IH Suc.prems by (simp_all add: F_def)
    have F': "fold (\<lambda>i p. p[order ! i := p ! (order ! i) + corr ! i]) [0..<Suc k] pr
      = F[order ! k := F ! (order ! k) + corr ! k]" by (simp add: F_def)
    have A: "F[order ! k := F ! (order ! k) + corr ! k] ! (order ! a) = pr ! (order ! a) + corr ! a"
      if "a < Suc k" for a
    proof (cases "a = k")
      case True then show ?thesis using IH ok Suc.prems by simp
    next
      case False
      then have "a < k" "order ! a \<noteq> order ! k" using that ne[of a] Suc.prems by auto
      then show ?thesis using IH by simp
    qed
    have B: "F[order ! k := F ! (order ! k) + corr ! k] ! (order ! b) = pr ! (order ! b)"
      if "Suc k \<le> b" "b < N" for b
      using that ne[of b] IH by simp
    show ?case unfolding F' using IH(1) A B by simp
  qed
  from this[OF order_refl] show "length (add_corr pr corr) = N"
    "\<And>a. a < N \<Longrightarrow> add_corr pr corr ! (order ! a) = pr ! (order ! a) + corr ! a"
    by (simp_all add: add_corr_def)
qed

lemma div_double: "2 * ((x::int) div 2 ^ Suc j) \<le> x div 2 ^ j"
proof -
  have "x div 2 ^ Suc j = x div (2 ^ j * 2)" by (simp add: mult.commute)
  also have "\<dots> = (x div 2 ^ j) div 2" by (rule zdiv_zmult2_eq) simp
  finally have "x div 2 ^ Suc j = (x div 2 ^ j) div 2" .
  then show ?thesis by simp
qed

lemma limit_pos: "0 \<le> limit" by (simp add: limit_def)

lemma costs_low:
  assumes "red_ok (Suc j) pr" "length pr = N"
  shows "\<forall>i<M. - 2 \<le> costs j (map (\<lambda>p. 2 * p) pr) ! i"
proof (intro allI impI)
  fix i assume i: "i < M"
  have u: "ef ! i < N" "et ! i < N" using ends i by (simp_all add: M_def)
  have "0 \<le> sw ! i div 2 ^ Suc j + 2 + pr ! (ef ! i) - pr ! (et ! i)" using assms(1) i by (simp add: red_ok_def)
  then have "- 2 \<le> sw ! i div 2 ^ j + 2 + 2 * pr ! (ef ! i) - 2 * pr ! (et ! i)"
    using div_double[of "sw ! i" j] by linarith
  then show "- 2 \<le> costs j (map (\<lambda>p. 2 * p) pr) ! i"
    using i u assms(2) limit_pos by (simp add: costs_def)
qed

lemma step_ok:
  assumes b: "pbound t pr"
    and lc: "length corr = N" "\<forall>a<N. - 2 * int N \<le> corr ! a \<and> corr ! a \<le> 0"
    and fe: "\<forall>a<N. \<forall>b<N. (order ! a, order ! b) \<in> Eg
               \<longrightarrow> corr ! b \<le> corr ! a + cwj j (map (\<lambda>p. 2 * p) pr) (order ! a) (order ! b)"
  shows "red_ok j (add_corr (map (\<lambda>p. 2 * p) pr) corr)" "pbound (Suc t) (add_corr (map (\<lambda>p. 2 * p) pr) corr)"
proof -
  define pr2 where "pr2 = map (\<lambda>p. 2 * p) pr"
  have lp: "length pr = N" using b by (simp add: pbound_def)
  have l2: "length pr2 = N" using lp by (simp add: pr2_def)
  note ac = add_corr_nth[OF l2, where corr = corr]
  show "red_ok j (add_corr (map (\<lambda>p. 2 * p) pr) corr)"
    unfolding red_ok_def pr2_def[symmetric]
  proof (intro allI impI)
    fix i assume i: "i < M"
    have u: "ef ! i < N" "et ! i < N" using ends i by (simp_all add: M_def)
    obtain a where a: "a < N" "order ! a = ef ! i" using order_onto[OF u(1)] by blast
    obtain c where c: "c < N" "order ! c = et ! i" using order_onto[OF u(2)] by blast
    have "(ef ! i, et ! i) \<in> Eg" using i by (auto simp: Eg_iff)
    then have "corr ! c \<le> corr ! a + cwj j pr2 (ef ! i) (et ! i)" using fe a c by (metis pr2_def)
    moreover have "cwj j pr2 (ef ! i) (et ! i) \<le> sw ! i div 2 ^ j + 2 + pr2 ! (ef ! i) - pr2 ! (et ! i)"
      using i by (simp add: cwj_def Wf_def eix)
    moreover have "add_corr pr2 corr ! (ef ! i) = pr2 ! (ef ! i) + corr ! a"
      "add_corr pr2 corr ! (et ! i) = pr2 ! (et ! i) + corr ! c" using ac(2) a c by metis+
    ultimately show "0 \<le> sw ! i div 2 ^ j + 2 + add_corr pr2 corr ! (ef ! i) - add_corr pr2 corr ! (et ! i)"
      by linarith
  qed
  show "pbound (Suc t) (add_corr (map (\<lambda>p. 2 * p) pr) corr)"
    unfolding pbound_def pr2_def[symmetric]
  proof (intro conjI allI impI)
    show "length (add_corr pr2 corr) = N" by (rule ac(1))
    fix v assume v: "v < N"
    obtain a where a: "a < N" "order ! a = v" using order_onto[OF v] by blast
    have e: "add_corr pr2 corr ! v = 2 * pr ! v + corr ! a" using ac(2)[OF a(1)] a(2) v lp by (simp add: pr2_def)
    have pv: "- (2 * int N * (2 ^ t - 1)) \<le> pr ! v" "pr ! v \<le> 0" using b v by (simp_all add: pbound_def)
    have eq: "2 * int N * (2 ^ Suc t - 1) = 2 * (2 * int N * (2 ^ t - 1)) + 2 * int N" by (simp add: algebra_simps)
    have ca: "- 2 * int N \<le> corr ! a" "corr ! a \<le> 0" using lc(2) a(1) by auto
    show "- (2 * int N * (2 ^ Suc t - 1)) \<le> add_corr pr2 corr ! v" using e pv(1) ca eq by linarith
    show "add_corr pr2 corr ! v \<le> 0" using e pv(2) ca by linarith
  qed
qed

lemma restricted_scale:
  assumes nn: nonneg and cl: "\<forall>i<M. - 2 \<le> costs k pr2 ! i"
  shows "restricted Eg (cwj k pr2)"
proof (rule scaled_restricted[where V = "{..<N}" and W = Wf and j = k and pr = "\<lambda>v. pr2 ! v" and limit = limit])
  show "finite {..<N}" by simp
  show "Eg \<subseteq> {..<N} \<times> {..<N}" using ends by (auto simp: Eg_iff M_def)
  show "\<And>C. Correctness.walk Eg C \<Longrightarrow> 2 \<le> length C \<Longrightarrow> hd C = last C \<Longrightarrow> 0 \<le> cost Wf C"
    using nn unfolding nonneg_def by blast
  show "\<And>u v. cwj k pr2 u v = min limit (Wf u v div 2 ^ k + 2 + pr2 ! u - pr2 ! v)" by (simp add: cwj_def)
  show "\<And>u v. (u, v) \<in> Eg \<Longrightarrow> - 2 \<le> cwj k pr2 u v" using cl cwj_edge by (auto simp: Eg_iff)
  show "3 * int (card {..<N}) \<le> limit + 2" by (simp add: limit_def)
qed

definition round_tree :: "nat call \<Rightarrow> bool" where
  "round_tree t \<longleftrightarrow> recursion.wf {..<N} (\<lambda>v. mass ! v) L t \<and> piece t = {..<N}"

lemma sloop_interval:
  "red_ok (h+k) pr \<Longrightarrow> pbound t pr \<Longrightarrow> sok s \<Longrightarrow>
   fst (sloop (rev [h..<h+k]) pr s) \<noteq> SBug
   \<and> (\<forall>pr'. fst (sloop (rev [h..<h+k]) pr s) = SPrice pr' \<longrightarrow> red_ok h pr' \<and> pbound (t + k) pr')
   \<and> (nonneg \<longrightarrow> fst (sloop (rev [h..<h+k]) pr s) \<noteq> SNeg)
   \<and> length (snd (sloop (rev [h..<h+k]) pr s)) \<le> k
   \<and> list_all round_tree (snd (sloop (rev [h..<h+k]) pr s))"
proof (induction k arbitrary: pr t s)
  case 0 then show ?case by simp
next
  case (Suc k)
  define pr2 where "pr2 = map (\<lambda>p. 2 * p) pr"
  have lp: "length pr = N" using Suc.prems(2) by (simp add: pbound_def)
  have cl: "\<forall>i<M. - 2 \<le> costs (h+k) pr2 ! i" using costs_low[OF Suc.prems(1)[simplified add_Suc_right] lp] by (simp add: pr2_def)
  interpret P: pot_root N st0 to0 eid0 st1 to1 eid1 "costs (h+k) pr2" mass L S Eg "cwj (h+k) pr2" "{..<N}"
    by (rule scale_root[OF cl])
  obtain ix m where s: "s = (ix, m)" by (cases s)
  have ne: "order \<noteq> []" using len_order sizes(1) by auto
  have sk: "P.marks_ok m" "length ix = N" using Suc.prems(3) s by (simp_all add: sok_def)
  have pre: "P.pre order (4 * N) s" using sk ne order s sizes(1) by (simp add: P.pre_def)
  obtain r t' s' where r: "P.potential order (4 * N) s = Some (r, t', s')" "P.post order (4 * N) r t' s'"
    using P.potential_correct[OF pre] by blast
  have nb: "\<not> (\<exists>i<M. costs (h+k) pr2 ! i < - 2)" using cl by force
  have sl: "sloop (rev [h..<h+Suc k]) pr s = (case r of NegCycle \<Rightarrow> (SNeg, [t'])
      | Return corr \<Rightarrow> (case sloop (rev [h..<h+k]) (add_corr pr2 corr) s' of (x, ts) \<Rightarrow> (x, t' # ts)))"
  proof -
    have c: "(\<exists>i<M. costs (h+k) pr2 ! i < - 2) = False" using cl by force
    have ru: "rev [h..<h+Suc k] = (h+k) # rev [h..<h+k]" by simp
    show ?thesis using r(1) by (cases r) (simp_all only: sloop.simps ru pr2_def[symmetric] Let_def c if_False,
      simp_all)
  qed
  have tree: "round_tree t'" using r(2) unfolding P.post_def round_tree_def order(2) by blast
  show ?case
  proof (cases r)
    case NegCycle
    have "\<not> nonneg"
    proof
      assume nn: nonneg
      obtain lab t2 s2 where "P.potential order (4 * length order) (ix, m) = Some (Return lab, t2, s2)"
        using P.potential_root[OF restricted_scale[OF nn cl] order(1) order(2) ne sk] by blast
      then show False using r(1) NegCycle s len_order by simp
    qed
    then show ?thesis using sl NegCycle tree by simp
  next
    case (Return corr)
    have po: "P.labels_ok order corr" "P.marks_ok (snd s')" "length (fst s') = N"
      using r(2) Return by (simp_all add: P.post_def)
    have lo: "length corr = N" "\<forall>a<N. - 2 * int N \<le> corr ! a \<and> corr ! a \<le> 0"
      "\<forall>a<N. \<forall>b<N. (order ! a, order ! b) \<in> Eg \<longrightarrow> corr ! b \<le> corr ! a + cwj (h+k) pr2 (order ! a) (order ! b)"
      using po(1) len_order by (simp_all add: P.labels_ok_def)
    note so = step_ok[OF Suc.prems(2) lo[unfolded pr2_def]]
    have sk': "sok s'" using po(2,3) by (simp add: sok_def)
    note IH = Suc.IH[OF so[folded pr2_def] sk']
    obtain res ts where tail: "sloop (rev [h..<h+k]) (add_corr pr2 corr) s' = (res, ts)" by (cases "sloop (rev [h..<h+k]) (add_corr pr2 corr) s'")
    have whole: "sloop (rev [h..<h+Suc k]) pr s = (res, t' # ts)" using sl Return tail by simp
    show ?thesis using IH tree by (simp only: whole tail fst_conv snd_conv list_all_simps length_Cons) simp
  qed
qed

lemma sloop_ok:
  "red_ok k pr \<Longrightarrow> pbound t pr \<Longrightarrow> sok s \<Longrightarrow>
   fst (sloop (rev [0..<k]) pr s) \<noteq> SBug
   \<and> (\<forall>pr'. fst (sloop (rev [0..<k]) pr s) = SPrice pr' \<longrightarrow> red_ok 0 pr' \<and> pbound (t + k) pr')
   \<and> (nonneg \<longrightarrow> fst (sloop (rev [0..<k]) pr s) \<noteq> SNeg)
   \<and> length (snd (sloop (rev [0..<k]) pr s)) \<le> k
   \<and> list_all round_tree (snd (sloop (rev [0..<k]) pr s))"
  using sloop_interval[where h=0 and k=k and pr=pr and t=t and s=s] by simp

subsection \<open>The start and the end\<close>

lemma fold_negative:
  "a0 \<le> fold (\<lambda>x a. max a (nat (- x))) xs a0 \<and> (\<forall>x \<in> set xs. nat (- x) \<le> fold (\<lambda>x a. max a (nat (- x))) xs a0)
   \<and> (\<forall>b. a0 \<le> b \<longrightarrow> (\<forall>x \<in> set xs. nat (- x) \<le> b) \<longrightarrow> fold (\<lambda>x a. max a (nat (- x))) xs a0 \<le> b)"
proof (induction xs arbitrary: a0)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  from Cons[of "max a0 (nat (- x))"] show ?case by (auto simp: max_def split: if_splits)
qed

lemma negative_ge: "i < M \<Longrightarrow> - int negative \<le> w ! i"
proof -
  assume "i < M"
  then have "w ! i \<in> set w" by (simp add: M_def)
  then have "nat (- (w ! i)) \<le> negative" using fold_negative[of 0 w] by (simp add: negative_def)
  then show ?thesis by linarith
qed

lemma negative_le: "negative \<le> 2 ^ 63"
proof -
  have "\<forall>x \<in> set w. nat (- x) \<le> 2 ^ 63"
  proof
    fix x assume "x \<in> set w"
    then obtain i where "i < length w" "w ! i = x" by (auto simp: in_set_conv_nth)
    then show "nat (- x) \<le> 2 ^ 63" using w64[of i] by (simp add: nat_le_iff)
  qed
  then show ?thesis using fold_negative[of 0 w] by (simp add: negative_def)
qed

lemma shift_le: "shift \<le> 63"
proof -
  have "bits N \<le> 62" using sizes(2) by (rule bits_below)
  then show ?thesis by (simp add: shift_def)
qed

lemma scales_le: "scales \<le> 127"
proof -
  have "negative < 2 ^ 64" using negative_le by simp
  then have "bits negative \<le> 64" by (rule bits_below)
  then show ?thesis using shift_le by (simp add: scales_def)
qed

lemma red0: "red_ok scales (replicate N 0)"
  unfolding red_ok_def
proof (intro allI impI)
  fix i assume i: "i < M"
  have u: "ef ! i < N" "et ! i < N" using ends i by (simp_all add: M_def)
  have sw: "sw ! i = w ! i * 2 ^ shift" using i by (simp add: sw_def M_def)
  have "- 1 \<le> sw ! i div 2 ^ scales"
  proof (cases "negative = 0")
    case True
    then have "0 \<le> w ! i" using negative_ge[OF i] by simp
    then have "0 \<le> w ! i * 2 ^ shift" by simp
    then show ?thesis using True sw by (simp add: scales_def)
  next
    case False
    have "int negative < int (2 ^ bits negative)" using less_two_power_bits[of negative] by (simp only: of_nat_less_iff)
    then have ib: "int negative < 2 ^ bits negative" by simp
    have a: "- (2 ^ bits negative) \<le> w ! i" using ib negative_ge[OF i] by linarith
    then have "- (2 ^ bits negative) * 2 ^ shift \<le> w ! i * 2 ^ shift" by (intro mult_right_mono) simp_all
    then have lo: "- (2 ^ scales) \<le> sw ! i" using False sw by (simp add: scales_def power_add)
    have "(- (2 ^ scales)) div 2 ^ scales \<le> sw ! i div (2 ^ scales :: int)" by (rule zdiv_mono1[OF lo]) simp
    moreover have "(- (2 ^ scales)) div (2 ^ scales :: int) = - 1" by (simp add: zdiv_zminus1_eq_if)
    ultimately show ?thesis by simp
  qed
  then show "0 \<le> sw ! i div 2 ^ scales + 2 + replicate N 0 ! (ef ! i) - replicate N 0 ! (et ! i)"
    using u by simp
qed

lemma split_ctx_any: "split_ctx N st0 to0 eid0 st1 to1 eid1 (costs j pr) mass L S"
  by unfold_locales (use csr0 csr1 h0 h1 L_bounds in \<open>auto simp: len_costs mass_nth S_def mass_def\<close>)

lemma sok0: "sok state0"
  using split_ctx.marks_ok_def[OF split_ctx_any[of 0 "[]"]] by (simp add: sok_def state0_def)

theorem scaling_ok:
  "fst scaling \<noteq> SBug \<and> (\<forall>pr. fst scaling = SPrice pr \<longrightarrow> red_ok 0 pr \<and> pbound scales pr)
   \<and> (nonneg \<longrightarrow> fst scaling \<noteq> SNeg)"
proof -
  have "pbound 0 (replicate N 0)" by (simp add: pbound_def)
  then show ?thesis using sloop_ok[OF red0 _ sok0, of 0] by (simp add: scaling_def)
qed

lemma scaling_trees: "length (snd scaling) \<le> scales" "list_all round_tree (snd scaling)"
proof -
  have "pbound 0 (replicate N 0)" by (simp add: pbound_def)
  then show "length (snd scaling) \<le> scales" "list_all round_tree (snd scaling)"
    using sloop_ok[OF red0 _ sok0, of 0] by (simp_all add: scaling_def)
qed

text \<open>Sum the local work over all calls in all scales, including an interrupted last
  scale. The volume is the number of compact vertices plus the sizes of both adjacency
  arrays. The local cost premise is where the component implementation bounds enter.\<close>

abbreviation "call_volume P \<equiv> sum (\<lambda>v. mass ! v) P"

theorem scaling_recursion_cost:
  fixes work :: "nat call \<Rightarrow> real" and K :: real
  defines "V \<equiv> real (N + length to0 + length to1)"
  assumes K: "0 \<le> K"
    and local_work: "\<And>t s. t \<in> set (snd scaling) \<Longrightarrow> s \<in> subtrees t \<Longrightarrow>
      work s \<le> K * (real (call_volume (piece s)) * log 2 (real (call_volume (piece s)))
        + real (128 * S + 1) * (real (call_volume (piece s)) +
                                (\<Sum>c\<leftarrow>children s. real (call_volume (piece c)))))"
  shows "sum_list (map (tsum work) (snd scaling))
     \<le> 127 * (K * (98307 * 9 * 429 / 384) * V * (log 2 V + 1)^2)"
proof -
  have mass_sum: "call_volume {..<N} = sum_list mass"
    by (simp add: mass_def sum_list_sum_nth atLeast0LessThan)
  interpret R: recursion "{..<N}" "\<lambda>v. mass ! v" L
    unfolding L_def mass_sum[symmetric] by (rule code_log_mass) (simp_all add: mass_def)
  let ?B = "K * (98307 * 9 * 429 / 384) * V * (log 2 V + 1)^2"
  have bound: "tsum work t \<le> ?B" if t: "t \<in> set (snd scaling)" for t
  proof -
    have tree: "R.wf t" "piece t = {..<N}" using scaling_trees(2) t by (auto simp: list_all_iff round_tree_def)
    have lc: "L = max 1 (bits (R.vol {..<N} - 1))" by (simp add: R.vol_def L_def mass_sum)
    show ?thesis using R.round_cost_code[OF lc tree K, of work] local_work[OF t]
      by (simp add: R.vol_def mass_sum vol V_def S_def)
  qed
  have V1: "1 \<le> V" using sizes(1) by (simp add: V_def)
  have log1: "0 \<le> log 2 V" using V1 by simp
  have B: "0 \<le> ?B" using K V1 log1 by (intro mult_nonneg_nonneg) simp_all
  have const_sum: "sum_list (map (\<lambda>_. b) xs) = real (length xs) * b" for b :: real and xs :: "nat call list"
    by (induction xs) (simp_all add: algebra_simps)
  have "sum_list (map (tsum work) (snd scaling)) \<le> sum_list (map (\<lambda>_. ?B) (snd scaling))"
    by (rule sum_list_mono) (rule bound)
  also have "\<dots> = real (length (snd scaling)) * ?B" by (rule const_sum)
  also have "\<dots> \<le> 127 * ?B" using order_trans[OF scaling_trees(1) scales_le] B by (intro mult_right_mono) simp_all
  finally show ?thesis .
qed

text \<open>The final Dijkstra (lines 518--536) runs on the out-CSR with weights and prices.\<close>

definition sc :: "int list" where "sc = map (\<lambda>e. sw ! (eid0 ! e)) [0..<length to0]"
definition w0 :: "int list" where "w0 = map (\<lambda>e. w ! (eid0 ! e)) [0..<length to0]"
abbreviation "W \<equiv> arcs N st0 to0 w0"

theorem scaling_dpre:
  assumes "fst scaling = SPrice pr"
  shows "dpre N st0 to0 sc pr" "shifted N st0 to0 sc pr w0 shift"
proof -
  have r: "red_ok 0 pr" "pbound scales pr" using scaling_ok assms by simp_all
  have lp: "length pr = N" using r(2) by (simp add: pbound_def)
  have e0l: "e < length to0 \<Longrightarrow> eid0 ! e < M" for e using h0 by (simp add: M_def)
  have scb: "\<bar>sc ! e\<bar> \<le> 2 ^ 128" if "e < length to0" for e
  proof -
    have i: "eid0 ! e < length w" using h0 that by simp
    have "\<bar>w ! (eid0 ! e)\<bar> \<le> 2 ^ 63" using w64[OF i] by (simp add: abs_le_iff)
    moreover have "(2::int) ^ shift \<le> 2 ^ 65" using shift_le by (intro power_increasing) simp_all
    ultimately have "\<bar>w ! (eid0 ! e)\<bar> * 2 ^ shift \<le> 2 ^ 63 * 2 ^ 65" by (intro mult_mono) simp_all
    then show ?thesis using that i by (simp add: sc_def sw_def abs_mult power_add[symmetric])
  qed
  have prb: "\<bar>pr ! v\<bar> \<le> 2 ^ 250" if "v < N" for v
  proof -
    have b: "- (2 * int N * (2 ^ scales - 1)) \<le> pr ! v" "pr ! v \<le> 0" using r(2) that by (simp_all add: pbound_def)
    have "2 * int N \<le> 2 ^ 63" using sizes(2) by simp
    moreover have "(2::int) ^ scales - 1 \<le> 2 ^ 127"
    proof -
      have "(2::int) ^ scales \<le> 2 ^ 127" using scales_le by (intro power_increasing) simp_all
      then show ?thesis by linarith
    qed
    ultimately have "2 * int N * (2 ^ scales - 1) \<le> 2 ^ 63 * 2 ^ 127" by (intro mult_mono) simp_all
    then have "2 * int N * (2 ^ scales - 1) \<le> 2 ^ 250" by simp
    then show ?thesis using b by linarith
  qed
  have red: "0 \<le> red to0 sc pr u e" if "u < N" "e \<in> set (out_edges st0 u)" for u e
  proof -
    note E = e0[OF that]
    have el: "e < length to0" using out_lt[of st0 u e] csr0 that by simp
    have "0 \<le> sw ! (eid0 ! e) div 2 ^ 0 + 2 + pr ! (ef ! (eid0 ! e)) - pr ! (et ! (eid0 ! e))"
      using r(1) E unfolding red_ok_def by blast
    then show ?thesis using E el by (simp add: red_def sc_def)
  qed
  show dp: "dpre N st0 to0 sc pr"
    unfolding dpre_def csr_def using csr0 h0 sizes lp scb prb red by (simp add: sc_def)
  show "shifted N st0 to0 sc pr w0 shift"
  proof unfold_locales
    show "dpre N st0 to0 sc pr" by (rule dp)
    show "\<And>e. e < length to0 \<Longrightarrow> sc ! e = w0 ! e * 2 ^ shift" using h0 by (simp add: sc_def w0_def sw_def)
    have "N < 2 ^ bits N" by (rule less_two_power_bits)
    then show "2 * N < 2 ^ shift" by (simp add: shift_def)
  qed
qed

text \<open>A walk of the relation is a walk of the arcs, its cost the weight times \<open>2^shift\<close>.\<close>

lemma walk_conv:
  "Correctness.walk Eg C \<Longrightarrow> \<exists>p. SSSP_Spec.walk W (hd C) p (last C) \<and> cost Wf C = 2 ^ shift * weight p"
proof (induction C rule: rev_induct)
  case Nil then show ?case by (simp add: Correctness.walk_def)
next
  case (snoc y C)
  show ?case
  proof (cases "C = []")
    case True then show ?thesis by (intro exI[of _ "[]"]) (simp add: weight_def)
  next
    case ne: False
    have wC: "Correctness.walk Eg C" "(last C, y) \<in> Eg" using snoc.prems walk_snoc[OF ne] by auto
    obtain p where p: "SSSP_Spec.walk W (hd C) p (last C)" "cost Wf C = 2 ^ shift * weight p"
      using snoc.IH[OF wC(1)] by blast
    obtain i where i: "i < M" "ef ! i = last C" "et ! i = y" using wC(2) by (auto simp: Eg_iff)
    obtain e where e: "e \<in> set (out_edges st0 (ef ! i))" "eid0 ! e = i" using all0 i(1) by (auto simp: M_def)
    have fN: "ef ! i < N" using ends i(1) by (simp add: M_def)
    note E = e0[OF fN e(1)]
    have el: "e < length to0" using out_lt[of st0 "ef ! i" e] csr0 fN e(1) by simp
    have arc: "(last C, y, w0 ! e) \<in> set W" using fN e(1) E e(2) i el by (auto simp: in_arcs w0_def)
    have "SSSP_Spec.walk W (hd C) (p @ [(last C, y, w0 ! e)]) y" using p(1) arc by (simp add: walk_snoc_iff)
    moreover have "cost Wf (C @ [y]) = 2 ^ shift * weight (p @ [(last C, y, w0 ! e)])"
    proof -
      have "Wf (last C) y = w ! i * 2 ^ shift" using i eix[OF i(1)] by (simp add: Wf_def sw_def M_def)
      moreover have "w0 ! e = w ! i" using el e(2) by (simp add: w0_def)
      ultimately show ?thesis using cost_snoc[OF ne, of Wf y] p(2) by (simp add: weight_snoc weight_def algebra_simps)
    qed
    ultimately show ?thesis using ne by (intro exI[of _ "p @ [(last C, y, w0 ! e)]"]) simp
  qed
qed

lemma nonneg_of:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v" and nc: "\<not> reachable_negative_cycle W 0"
  shows nonneg
  unfolding nonneg_def
proof (intro allI impI, elim conjE)
  fix C assume C: "Correctness.walk Eg C" "2 \<le> length C" "hd C = last C"
  obtain p where p: "SSSP_Spec.walk W (hd C) p (last C)" "cost Wf C = 2 ^ shift * weight p"
    using walk_conv[OF C(1)] by blast
  obtain x y rest where xy: "C = x # y # rest" using C(2) by (cases C; cases "tl C") auto
  have "(x, y) \<in> Eg" using C(1) xy by (simp add: Correctness.walk_def)
  then have "x < N" using ends by (auto simp: Eg_iff M_def)
  then have "reachable W 0 (hd C)" using reach xy by simp
  then have "0 \<le> weight p" using nc p(1) C(3) unfolding reachable_negative_cycle_def by force
  then show "0 \<le> cost Wf C" using p(2) by simp
qed

theorem scaling_result:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v"
  shows "case fst scaling of SBug \<Rightarrow> False
     | SNeg \<Rightarrow> reachable_negative_cycle W 0
     | SPrice pr \<Rightarrow> dpre N st0 to0 sc pr \<and> shifted N st0 to0 sc pr w0 shift \<and> \<not> reachable_negative_cycle W 0"
proof (cases "fst scaling")
  case SNeg
  have "reachable_negative_cycle W 0" using scaling_ok SNeg nonneg_of[OF reach] by blast
  then show ?thesis using SNeg by simp
next
  case (SPrice pr)
  note d = scaling_dpre[OF SPrice]
  then show ?thesis using SPrice shifted.no_negative_cycle[OF d(2)] by simp
next
  case SBug then show ?thesis using scaling_ok by simp
qed

end

end
