theory Recursion_Cost
  imports Complex_Main
begin

text \<open>
  The volume and depth of the recursion in \<open>potential\<close> (\<open>src/almost_linear.cpp\<close>), and the
  total cost of one scaling round. Line numbers refer to that file.

  The recursion is modelled as a tree of calls. A call that splits must satisfy the
  conditions that the C++ code checks before it returns a cover, stated with the same
  integer arithmetic as the code. Children carry no more of the potential
  \<open>\<Phi> = x (1 + lg x / 12L) (1 + lg d / 96L)\<close> than their parent (\<open>children_phi\<close>), and
  \<open>log\<^bsub>8/7\<^esub> x + lg d\<close> drops by one per level (\<open>height_le_mu\<close>).

  The cost of one call is a hypothesis of \<open>round_cost\<close>: a call on volume \<open>x\<close> whose children
  have total volume \<open>\<Sigma>\<close> costs \<open>O(x lg x + R (x + \<Sigma>))\<close>, with \<open>R\<close> one more than the round cap.
  The ball searches of \<open>split\<close> cost \<open>O(x lg x)\<close>: each accepted pad has more than half its
  last budget and at most \<open>25/24\<close> of its core, and the cores of one side are disjoint.
  One round of \<open>merge\<close> costs \<open>O(x + \<Sigma>)\<close>. The hypothesis becomes a theorem once the code is
  refined in Isabelle-LLVM with Time.
\<close>

section \<open>Integer functions used by the code\<close>

text \<open>\<open>bits\<close> at line 26 of \<open>src/almost_linear.cpp\<close>.\<close>

fun bits :: "nat \<Rightarrow> nat" where
  "bits x = (if x = 0 then 0 else Suc (bits (x div 2)))"

declare bits.simps [simp del]

lemma bits_0 [simp]: "bits 0 = 0"
  by (simp add: bits.simps)

lemma bits_pos: "0 < x \<Longrightarrow> bits x = Suc (bits (x div 2))"
  by (simp add: bits.simps)

lemma less_two_power_bits: "x < 2 ^ bits x"
proof (induction x rule: bits.induct)
  case (1 x)
  show ?case
  proof (cases "x = 0")
    case False
    then have "x div 2 < 2 ^ bits (x div 2)"
      using 1 by simp
    moreover have "x = 2 * (x div 2) + x mod 2" and "x mod 2 < 2"
      by simp_all
    ultimately have "x < 2 * 2 ^ bits (x div 2)"
      by linarith
    with False show ?thesis
      by (simp add: bits_pos)
  qed simp
qed

lemma two_power_bits_le: "0 < x \<Longrightarrow> 2 ^ (bits x - 1) \<le> x"
proof (induction x rule: bits.induct)
  case (1 x)
  show ?case
  proof (cases "x div 2 = 0")
    case True
    with 1 show ?thesis
      by (simp add: bits_pos)
  next
    case False
    then have half: "2 ^ (bits (x div 2) - 1) \<le> x div 2"
      using 1 by simp
    obtain b where b: "bits (x div 2) = Suc b"
      using False bits_pos by blast
    have "2 ^ (bits x - 1) = 2 * 2 ^ b"
      using 1(2) b by (simp add: bits_pos)
    also have "\<dots> \<le> 2 * (x div 2)"
      using half b by simp
    also have "\<dots> \<le> x"
      by simp
    finally show ?thesis .
  qed
qed

lemma bits_minus_one_le_log:
  assumes "0 < x"
  shows "real (bits x - 1) \<le> log 2 (real x)"
proof -
  have "(2::real) ^ (bits x - 1) \<le> real x"
    using two_power_bits_le[OF assms] by (metis of_nat_le_iff of_nat_numeral of_nat_power)
  then show ?thesis
    using assms by (simp add: le_log_iff powr_realpow)
qed

lemma bits_le_log_plus_one:
  assumes "0 < x"
  shows "real (bits x) \<le> log 2 (real x) + 1"
  using bits_minus_one_le_log[OF assms] bits_pos[OF assms] by simp

text \<open>\<open>fraction\<close> at line 172: \<open>\<lfloor>value \<cdot> numerator / denominator\<rfloor>\<close> without overflow.\<close>

definition fraction :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fraction v a b = v div b * a + v mod b * a div b"

lemma fraction_eq: "fraction v a b = v * a div b"
proof (cases "b = 0")
  case False
  have "v * a = v mod b * a + (v div b * a) * b"
    by (metis div_mult_mod_eq add.commute add_mult_distrib mult.commute mult.left_commute)
  then have "v * a div b = (v mod b * a + (v div b * a) * b) div b"
    by simp
  also have "\<dots> = v div b * a + v mod b * a div b"
    using False by simp
  finally have "v * a div b = v div b * a + v mod b * a div b" .
  then show ?thesis
    by (simp add: fraction_def)
qed (simp add: fraction_def)

section \<open>Real-number facts\<close>

lemma ln2_ge_half: "1 / 2 \<le> ln (2::real)"
proof -
  have "ln (1 / 2::real) \<le> 1 / 2 - 1"
    by (rule ln_le_minus_one) simp
  then show ?thesis
    by (simp add: ln_div)
qed

lemma log2_one_plus_le:
  fixes y :: real
  assumes "0 \<le> y"
  shows "log 2 (1 + y) \<le> 2 * y"
proof -
  have ln2: "0 < ln (2::real)"
    by simp
  have "y * 1 \<le> y * (2 * ln 2)"
    using assms ln2_ge_half by (intro mult_left_mono) auto
  moreover have "ln (1 + y) \<le> y"
    using assms by (rule ln_add_one_self_le_self)
  ultimately have "ln (1 + y) \<le> 2 * y * ln 2"
    by (simp add: algebra_simps)
  then show ?thesis
    using ln2 by (simp add: log_def pos_divide_le_eq)
qed

lemma log2_8_7: "1 / 8 \<le> log 2 (8 / 7::real)"
proof -
  have "log 2 2 \<le> log 2 ((8 / 7::real) ^ 8)"
    by (subst log_le_cancel_iff) (simp_all add: power_divide)
  then show ?thesis
    by (simp add: log_nat_power)
qed

text \<open>The potential of a call: volume \<open>g\<close> and diameter parameter \<open>e\<close>.\<close>

definition Phi :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
  "Phi L g e = g * (1 + log 2 g / (12 * L)) * (1 + log 2 e / (96 * L))"

lemma Phi_le:
  assumes L: "0 < L" and g: "g = 0 \<or> 1 \<le> g" "g \<le> y" and e: "1 \<le> e" "e \<le> e'"
  shows "Phi L g e \<le> g * (1 + log 2 y / (12 * L)) * (1 + log 2 e' / (96 * L))"
proof (cases "g = 0")
  case False
  with g have g1: "1 \<le> g"
    by simp
  have X: "0 \<le> 1 + log 2 g / (12 * L)" "1 + log 2 g / (12 * L) \<le> 1 + log 2 y / (12 * L)"
    using g1 g(2) L by (simp_all add: divide_right_mono)
  have Y: "0 \<le> 1 + log 2 e / (96 * L)" "1 + log 2 e / (96 * L) \<le> 1 + log 2 e' / (96 * L)"
    using e L by (simp_all add: divide_right_mono)
  have "g * (1 + log 2 g / (12 * L)) \<le> g * (1 + log 2 y / (12 * L))"
    using X g1 by (intro mult_left_mono) auto
  moreover have "0 \<le> g * (1 + log 2 y / (12 * L))"
    using X g1 by simp
  ultimately show ?thesis
    unfolding Phi_def using X Y g1 by (intro mult_mono) auto
qed (simp add: Phi_def)

lemma Phi_nonneg: "0 < L \<Longrightarrow> g = 0 \<or> 1 \<le> g \<Longrightarrow> 1 \<le> e \<Longrightarrow> 0 \<le> Phi L g e"
  unfolding Phi_def by (cases "g = 0") (auto intro!: mult_nonneg_nonneg)

lemma Phi_ge: "0 < L \<Longrightarrow> g = 0 \<or> 1 \<le> g \<Longrightarrow> 1 \<le> e \<Longrightarrow> g \<le> Phi L g e"
proof (cases "g = 0")
  case False
  assume L: "0 < L" and g: "g = 0 \<or> 1 \<le> g" and e: "1 \<le> e"
  with False have g1: "1 \<le> g"
    by simp
  have "g * 1 * 1 \<le> g * (1 + log 2 g / (12 * L)) * (1 + log 2 e / (96 * L))"
    using L g1 e by (intro mult_mono) auto
  then show ?thesis
    by (simp add: Phi_def)
qed (simp add: Phi_def)

text \<open>
  Section 3, light cover, for one pad with core volume \<open>c\<close> and pad volume \<open>p\<close> inside a
  call of volume \<open>x\<close>.
\<close>

lemma light_pad_arith:
  fixes x c p L :: real
  assumes L: "1 \<le> L" and c: "1 \<le> c" "c \<le> x" and xL: "log 2 x \<le> L"
    and p: "c \<le> p" "p - c \<le> c * log 2 (x / c) / (24 * L)"
  shows "p * (1 + log 2 p / (12 * L)) \<le> c * (1 + log 2 x / (12 * L))"
    and "p \<le> 25 / 24 * c"
proof -
  define t where "t = log 2 (x / c)"
  define u where "u = t / L"
  define A where "A = log 2 x / (12 * L)"
  have x0: "0 < x"
    using c by simp
  have t0: "0 \<le> t"
    using c by (simp add: t_def)
  have tx: "t = log 2 x - log 2 c"
    using c by (simp add: t_def log_divide)
  have "0 \<le> log 2 c"
    using c by simp
  then have tL: "t \<le> L"
    using tx xL by simp
  have u0: "0 \<le> u"
    using t0 L by (simp add: u_def)
  have u1: "u \<le> 1"
    using tL L by (simp add: u_def)
  have A0: "0 \<le> A"
    using c L by (simp add: A_def)
  have A1: "A \<le> 1 / 12"
    using xL L by (simp add: A_def divide_le_eq)
  have pu: "p \<le> c * (1 + u / 24)"
  proof -
    have "c * log 2 (x / c) / (24 * L) = c * u / 24"
      using L by (simp add: u_def t_def field_simps)
    then have "p \<le> c + c * u / 24"
      using p(2) by linarith
    then show ?thesis
      by (simp add: distrib_left)
  qed
  show "p \<le> 25 / 24 * c"
  proof -
    have "c * (1 + u / 24) \<le> c * (25 / 24)"
      using u1 c by (intro mult_left_mono) auto
    then show ?thesis
      using pu by simp
  qed
  have p1: "1 \<le> p"
    using c p by simp
  have "log 2 p \<le> log 2 (c * (1 + u / 24))"
    using pu p1 u0 by (subst log_le_cancel_iff) auto
  also have "\<dots> = log 2 c + log 2 (1 + u / 24)"
    using c u0 by (subst log_mult) auto
  also have "log 2 (1 + u / 24) \<le> 2 * (u / 24)"
    using u0 by (intro log2_one_plus_le) simp
  finally have "log 2 p \<le> log 2 x - t + u / 12"
    using tx by simp
  then have "log 2 p / (12 * L) \<le> (log 2 x - t + u / 12) / (12 * L)"
    using L by (intro divide_right_mono) auto
  also have "\<dots> = A - u / 12 + u / (144 * L)"
    using L by (simp add: A_def u_def field_simps)
  also have "u / (144 * L) \<le> u / 144"
    using u0 L by (intro divide_left_mono) auto
  finally have lp: "1 + log 2 p / (12 * L) \<le> 1 + A - 11 * u / 144"
    by simp
  have lp0: "0 \<le> 1 + log 2 p / (12 * L)"
    using p1 L by simp
  have "p * (1 + log 2 p / (12 * L)) \<le> c * (1 + u / 24) * (1 + log 2 p / (12 * L))"
    using pu lp0 by (rule mult_right_mono)
  also have "\<dots> \<le> c * (1 + u / 24) * (1 + A - 11 * u / 144)"
    using lp c u0 by (intro mult_left_mono) auto
  also have "\<dots> \<le> c * (1 + A)"
  proof -
    have "(1 + u / 24) * (1 + A - 11 * u / 144) = 1 + A + u * (A / 24 - 5 / 144) - 11 / 3456 * (u * u)"
      by (simp add: field_simps)
    moreover have "u * (A / 24 - 5 / 144) \<le> 0"
      using u0 A1 by (intro mult_nonneg_nonpos) auto
    moreover have "0 \<le> u * u"
      by simp
    ultimately have "(1 + u / 24) * (1 + A - 11 * u / 144) \<le> 1 + A"
      by linarith
    then have "c * ((1 + u / 24) * (1 + A - 11 * u / 144)) \<le> c * (1 + A)"
      using c by (intro mult_left_mono) auto
    then show ?thesis
      by (simp add: mult.assoc)
  qed
  finally show "p * (1 + log 2 p / (12 * L)) \<le> c * (1 + log 2 x / (12 * L))"
    by (simp add: A_def)
qed

text \<open>Section 3, heavy cover: the three pieces \<open>G\<^sub>0\<close>, \<open>G\<^sub>1\<close> and \<open>G\<^sub>2\<close>.\<close>

lemma heavy_arith:
  fixes L x d g0 g1 g2 e0 e1 e2 :: real
  assumes L: "1 \<le> L" and x: "1 \<le> x" "log 2 x \<le> L" and d: "1 \<le> d" "log 2 d \<le> 3 * L"
    and g: "g0 = 0 \<or> 1 \<le> g0" "g1 = 0 \<or> 1 \<le> g1" "g2 = 0 \<or> 1 \<le> g2"
    and small: "8 * g0 \<le> 7 * x" "g1 \<le> x" "8 * g2 \<le> 7 * x"
    and total: "g0 + g1 + g2 \<le> x + 2 * x / (384 * L)"
    and e: "1 \<le> e0" "e0 \<le> d" "1 \<le> e1" "2 * e1 \<le> d" "1 \<le> e2" "e2 \<le> d"
  shows "Phi L g0 e0 + Phi L g1 e1 + Phi L g2 e2 \<le> Phi L x d"
proof -
  define A where "A = log 2 x / (12 * L)"
  define F where "F = 1 + log 2 d / (96 * L)"
  define a where "a = 1 / (96 * L)"
  have L0: "0 < L"
    using L by simp
  have A0: "0 \<le> A" and A1: "A \<le> 1 / 12"
    using x L by (simp_all add: A_def divide_le_eq)
  have F1: "1 \<le> F"
    using d L by (simp add: F_def)
  have F2: "F \<le> 33 / 32"
    using d L by (simp add: F_def divide_le_eq)
  have a0: "0 \<le> a"
    using L by (simp add: a_def)
  have shrunk: "1 + log 2 (7 / 8 * x) / (12 * L) \<le> 1 + A - a"
  proof -
    have "log 2 (7 / 8 * x) = log 2 (x / (8 / 7))"
      by (simp add: field_simps)
    also have "\<dots> = log 2 x - log 2 (8 / 7)"
      using x by (subst log_divide) auto
    finally have "log 2 (7 / 8 * x) \<le> log 2 x - 1 / 8"
      using log2_8_7 by simp
    then have "log 2 (7 / 8 * x) / (12 * L) \<le> (log 2 x - 1 / 8) / (12 * L)"
      using L by (intro divide_right_mono) auto
    then show ?thesis
      by (simp add: A_def a_def diff_divide_distrib)
  qed
  have halved: "1 + log 2 (d / 2) / (96 * L) = F - a"
    using d by (simp add: F_def a_def log_divide diff_divide_distrib)
  have T0: "Phi L g0 e0 \<le> g0 * (1 + A - a) * F"
  proof -
    have "Phi L g0 e0 \<le> g0 * (1 + log 2 (7 / 8 * x) / (12 * L)) * F"
      unfolding F_def using L0 g(1) small(1) e(1,2) by (intro Phi_le) auto
    also have "\<dots> \<le> g0 * (1 + A - a) * F"
      using shrunk g(1) F1 by (intro mult_right_mono mult_left_mono) auto
    finally show ?thesis .
  qed
  have T2: "Phi L g2 e2 \<le> g2 * (1 + A - a) * F"
  proof -
    have "Phi L g2 e2 \<le> g2 * (1 + log 2 (7 / 8 * x) / (12 * L)) * F"
      unfolding F_def using L0 g(3) small(3) e(5,6) by (intro Phi_le) auto
    also have "\<dots> \<le> g2 * (1 + A - a) * F"
      using shrunk g(3) F1 by (intro mult_right_mono mult_left_mono) auto
    finally show ?thesis .
  qed
  have T1: "Phi L g1 e1 \<le> g1 * (1 + A) * (F - a)"
  proof -
    have "Phi L g1 e1 \<le> g1 * (1 + log 2 x / (12 * L)) * (1 + log 2 (d / 2) / (96 * L))"
      using L0 g(2) small(2) e(3,4) by (intro Phi_le) auto
    then show ?thesis
      by (simp add: halved A_def)
  qed
  define P where "P = (1 + A) * F"
  have P2: "P \<le> 2"
  proof -
    have "(1 + A) * F \<le> 13 / 12 * (33 / 32)"
      using A0 A1 F1 F2 by (intro mult_mono) auto
    then show ?thesis
      by (simp add: P_def)
  qed
  have g0': "0 \<le> g0" "0 \<le> g1" "0 \<le> g2"
    using g by auto
  have "g0 * (1 + A - a) * F = g0 * P - g0 * (a * F)"
    by (simp add: P_def algebra_simps)
  moreover have "g2 * (1 + A - a) * F = g2 * P - g2 * (a * F)"
    by (simp add: P_def algebra_simps)
  moreover have "g1 * (1 + A) * (F - a) = g1 * P - g1 * (a * (1 + A))"
    by (simp add: P_def algebra_simps)
  moreover have "g0 * a \<le> g0 * (a * F)" "g2 * a \<le> g2 * (a * F)" "g1 * a \<le> g1 * (a * (1 + A))"
  proof -
    have aF: "a * 1 \<le> a * F" and aA: "a * 1 \<le> a * (1 + A)"
      using a0 F1 A0 by (intro mult_left_mono; simp)+
    show "g0 * a \<le> g0 * (a * F)" "g2 * a \<le> g2 * (a * F)" "g1 * a \<le> g1 * (a * (1 + A))"
      using aF aA g0' by (intro mult_left_mono; simp)+
  qed
  ultimately have "Phi L g0 e0 + Phi L g1 e1 + Phi L g2 e2 \<le> (g0 + g1 + g2) * (P - a)"
    using T0 T1 T2 by (simp add: algebra_simps)
  also have "\<dots> \<le> (x + 2 * x / (384 * L)) * (P - a)"
  proof -
    have "1 * 1 \<le> (1 + A) * F"
      using A0 F1 by (intro mult_mono) auto
    moreover have "a \<le> 1"
      using L by (simp add: a_def)
    ultimately have "a \<le> P"
      by (simp add: P_def)
    then show ?thesis
      using total by (intro mult_right_mono) auto
  qed
  also have "\<dots> \<le> x * P"
  proof -
    define y where "y = 2 * x / (384 * L)"
    have "y * P \<le> y * 2"
      using P2 x L by (intro mult_left_mono) (auto simp: y_def)
    also have "\<dots> = x * a"
      using L by (simp add: a_def y_def)
    finally have "y * P \<le> x * a" .
    moreover have "0 \<le> y * a"
      using x L a0 by (simp add: y_def)
    moreover have "(x + y) * (P - a) = x * P - x * a + y * P - y * a"
      by (simp add: algebra_simps)
    ultimately show ?thesis
      unfolding y_def by linarith
  qed
  also have "\<dots> = Phi L x d"
    by (simp add: Phi_def P_def A_def F_def)
  finally show ?thesis .
qed

section \<open>Recursion trees\<close>

text \<open>
  One call \<open>potential(P, d)\<close>: its vertex set, its parameter \<open>d\<^sub>P\<close> (after \<open>d = min(d, 4n)\<close>,
  line 438), and the calls it makes on the pieces of its cover. Empty pieces, which the
  code skips, may appear as leaves.
\<close>

datatype 'v call = Call (piece: "'v set") (dpar: nat) (children: "'v call list")

fun height :: "'v call \<Rightarrow> nat" where
  "height (Call P d cs) = (if cs = [] then 0 else Suc (Max (set (map height cs))))"

fun subtrees :: "'v call \<Rightarrow> 'v call set" where
  "subtrees (Call P d cs) = insert (Call P d cs) (\<Union> (set (map subtrees cs)))"

text \<open>The sum of \<open>f\<close> over every call in the tree.\<close>

fun tsum :: "('v call \<Rightarrow> real) \<Rightarrow> 'v call \<Rightarrow> real" where
  "tsum f (Call P d cs) = f (Call P d cs) + sum_list (map (tsum f) cs)"

declare height.simps [simp del] tsum.simps [simp del] subtrees.simps [simp del]

lemma subtrees_self: "t \<in> subtrees t"
  by (cases t) (simp add: subtrees.simps)

lemma subtrees_child: "c \<in> set (children t) \<Longrightarrow> subtrees c \<subseteq> subtrees t"
  by (cases t) (auto simp add: subtrees.simps)

lemma tsum_mono:
  "(\<And>s. s \<in> subtrees t \<Longrightarrow> f s \<le> g s) \<Longrightarrow> tsum f t \<le> tsum g t"
proof (induction t)
  case (Call P d cs)
  have "sum_list (map (tsum f) cs) \<le> sum_list (map (tsum g) cs)"
  proof (rule sum_list_mono)
    fix c assume c: "c \<in> set cs"
    have "subtrees c \<subseteq> subtrees (Call P d cs)"
      using c by (intro subtrees_child) simp
    then show "tsum f c \<le> tsum g c"
      using Call c by blast
  qed
  moreover have "f (Call P d cs) \<le> g (Call P d cs)"
    using Call.prems subtrees_self by blast
  ultimately show ?case
    by (simp add: tsum.simps)
qed

lemma tsum_add: "tsum (\<lambda>s. f s + g s) t = tsum f t + tsum g t"
proof (induction t)
  case (Call P d cs)
  have "sum_list (map (tsum (\<lambda>s. f s + g s)) cs) = sum_list (map (tsum f) cs) + sum_list (map (tsum g) cs)"
  proof -
    have "map (tsum (\<lambda>s. f s + g s)) cs = map (\<lambda>c. tsum f c + tsum g c) cs"
      using Call by (intro map_cong) auto
    then show ?thesis
      by (simp only: sum_list_addf)
  qed
  then show ?case
    by (simp add: tsum.simps)
qed

lemma tsum_cmult: "tsum (\<lambda>s. k * f s) t = k * tsum f t"
proof (induction t)
  case (Call P d cs)
  have "sum_list (map (tsum (\<lambda>s. k * f s)) cs) = k * sum_list (map (tsum f) cs)"
  proof -
    have "map (tsum (\<lambda>s. k * f s)) cs = map (\<lambda>c. k * tsum f c) cs"
      using Call by (intro map_cong) auto
    then show ?thesis
      by (simp only: sum_list_const_mult)
  qed
  then show ?case
    by (simp add: tsum.simps distrib_left)
qed

text \<open>Each non-root call is counted once among its parent's children.\<close>

lemma tsum_children:
  assumes "\<And>s. 0 \<le> f s"
  shows "tsum (\<lambda>s. \<Sum>c\<leftarrow>children s. f c) t + f t \<le> tsum f t"
proof (induction t)
  case (Call P d cs)
  have "(\<Sum>c\<leftarrow>cs. f c) + sum_list (map (tsum (\<lambda>s. \<Sum>c\<leftarrow>children s. f c)) cs)
      = (\<Sum>c\<leftarrow>cs. tsum (\<lambda>s. \<Sum>c\<leftarrow>children s. f c) c + f c)"
    by (simp add: sum_list_addf)
  also have "\<dots> \<le> (\<Sum>c\<leftarrow>cs. tsum f c)"
    using Call by (intro sum_list_mono) auto
  finally show ?case
    by (simp add: tsum.simps)
qed

section \<open>The cover conditions\<close>

text \<open>
  The universe \<open>U\<close> is the set of reachable vertices, \<open>mass v = 1 + deg\<^sup>+ v + deg\<^sup>- v\<close>
  (line 478), and \<open>L\<close> is the code's \<open>log_mass\<close> (line 479), of which we only need
  \<open>vol U \<le> 2 ^ L\<close>.
\<close>

locale recursion =
  fixes U :: "'v set" and mass :: "'v \<Rightarrow> nat" and L :: nat
  assumes finite_U: "finite U"
    and mass_pos: "\<And>v. v \<in> U \<Longrightarrow> 1 \<le> mass v"
    and L_pos: "1 \<le> L"
    and mass_U: "sum mass U \<le> 2 ^ L"
begin

definition vol :: "'v set \<Rightarrow> nat" where
  "vol S = sum mass S"

definition h :: nat where
  "h = 384 * L"

text \<open>
  A light cover on one side (lines 296 to 318). Piece \<open>i < k\<close> is the pad of the \<open>i\<close>-th
  accepted ball, whose core is \<open>core i\<close>, and the last piece is the rest. The checks are:
  \<^item> \<open>vol (core i) < (vol P + 7) div 8\<close>: the shell before the light one was not heavy (266);
  \<^item> the light test itself (262);
  \<^item> \<open>(vol P + 3) div 4 \<le> \<Sum> vol (core i)\<close>: the loop stops once a quarter is removed (311).
  Disjointness holds because each ball skips the vertices already banned on its side (234).
  An in-cover is returned reversed (line 314), which changes neither sums nor membership.
\<close>

definition light_split :: "'v set \<Rightarrow> nat \<Rightarrow> 'v call list \<Rightarrow> bool" where
  "light_split P d cs \<longleftrightarrow> (\<exists>k core pad.
     (\<forall>i<k. core i \<subseteq> pad i \<and> pad i \<subseteq> P
        \<and> vol (core i) < (vol P + 7) div 8
        \<and> vol (pad i) - vol (core i)
            \<le> fraction (vol (core i)) (bits (vol P div vol (core i)) - 1) (24 * L))
     \<and> (\<forall>i<k. \<forall>j<k. i \<noteq> j \<longrightarrow> core i \<inter> core j = {})
     \<and> (vol P + 3) div 4 \<le> (\<Sum>i<k. vol (core i))
     \<and> (map piece cs = map pad [0..<k] @ [P - (\<Union>i<k. core i)]
        \<or> map piece cs = rev (map pad [0..<k] @ [P - (\<Union>i<k. core i)]))
     \<and> (\<forall>c\<in>set cs. dpar c \<le> d))"

text \<open>
  A heavy cover (lines 322 to 337), from the out- and in-shells \<open>oc \<subseteq> op\<close> and \<open>ic \<subseteq> ip\<close>
  returned by \<open>heavy_shell\<close>. The shell bounds are the check at line 282. The core bounds
  hold because both sides were heavy within radius \<open>d/64\<close> (266) and \<open>heavy_shell\<close>'s core
  contains that ball, computed without exclusions (275); this is the one condition here
  that the refinement has to derive rather than read off a check.
\<close>

definition heavy_split :: "'v set \<Rightarrow> nat \<Rightarrow> 'v call list \<Rightarrow> bool" where
  "heavy_split P d cs \<longleftrightarrow> (\<exists>oc op ic ip c0 c1 c2.
     oc \<subseteq> op \<and> op \<subseteq> P \<and> ic \<subseteq> ip \<and> ip \<subseteq> P
     \<and> (vol P + 7) div 8 \<le> vol oc \<and> (vol P + 7) div 8 \<le> vol ic
     \<and> vol op - vol oc \<le> vol P div h \<and> vol ip - vol ic \<le> vol P div h
     \<and> cs = [c0, c1, c2]
     \<and> piece c0 = op - ic \<and> piece c1 = op \<inter> ip \<and> piece c2 = P - oc
     \<and> dpar c0 \<le> d \<and> dpar c1 \<le> d div 2 \<and> dpar c2 \<le> d)"

text \<open>
  A well-formed recursion. A call recurses only if \<open>2 \<le> d\<close> and \<open>P\<close> is non-empty
  (line 458), and the root has \<open>d = 4n\<close> (line 514), so every \<open>d\<close> is at most \<open>4 \<cdot> card U\<close>.
\<close>

inductive wf :: "'v call \<Rightarrow> bool" where
  "\<lbrakk>P \<subseteq> U; 1 \<le> d; d \<le> 4 * card U;
    cs = [] \<or> (2 \<le> d \<and> P \<noteq> {} \<and> (light_split P d cs \<or> heavy_split P d cs));
    \<forall>c\<in>set cs. wf c\<rbrakk> \<Longrightarrow> wf (Call P d cs)"

inductive_cases wf_Call: "wf (Call P d cs)"

lemma wf_children: "wf t \<Longrightarrow> c \<in> set (children t) \<Longrightarrow> wf c"
  by (cases t) (auto elim: wf_Call)

lemma wf_subtrees: "wf t \<Longrightarrow> s \<in> subtrees t \<Longrightarrow> wf s"
proof (induction t)
  case (Call P d cs)
  then show ?case
    by (auto simp: subtrees.simps elim: wf_Call)
qed

lemma wf_piece: "wf t \<Longrightarrow> piece t \<subseteq> U"
  by (cases t) (auto elim: wf_Call)

lemma wf_dpar: "wf t \<Longrightarrow> 1 \<le> dpar t \<and> dpar t \<le> 4 * card U"
  by (cases t) (auto elim: wf_Call)

subsection \<open>Volumes\<close>

lemma finite_sub: "S \<subseteq> U \<Longrightarrow> finite S"
  using finite_U by (rule finite_subset[rotated])

lemma vol_mono: "S \<subseteq> T \<Longrightarrow> T \<subseteq> U \<Longrightarrow> vol S \<le> vol T"
  unfolding vol_def using finite_sub by (intro sum_mono2) auto

lemma vol_U: "vol U \<le> 2 ^ L"
  using mass_U by (simp add: vol_def)

lemma vol_le: "S \<subseteq> U \<Longrightarrow> vol S \<le> 2 ^ L"
  using vol_mono[of S U] vol_U by simp

lemma card_le_vol: "S \<subseteq> U \<Longrightarrow> card S \<le> vol S"
proof -
  assume S: "S \<subseteq> U"
  have "card S = (\<Sum>v\<in>S. 1)"
    by simp
  also have "\<dots> \<le> vol S"
    unfolding vol_def using S mass_pos by (intro sum_mono) auto
  finally show ?thesis .
qed

lemma vol_pos:
  assumes "S \<subseteq> U" "S \<noteq> {}"
  shows "1 \<le> vol S"
proof -
  have "card S \<noteq> 0"
    using assms finite_sub by auto
  then show ?thesis
    using card_le_vol[OF assms(1)] by linarith
qed

lemma vol_diff: "S \<subseteq> T \<Longrightarrow> T \<subseteq> U \<Longrightarrow> vol (T - S) = vol T - vol S"
  unfolding vol_def using finite_sub by (intro sum_diff_nat) (auto dest: finite_subset)

lemma log_vol_le: "S \<subseteq> U \<Longrightarrow> S \<noteq> {} \<Longrightarrow> log 2 (real (vol S)) \<le> real L"
proof -
  assume S: "S \<subseteq> U" "S \<noteq> {}"
  have "real (vol S) \<le> 2 ^ L"
    using vol_le[OF S(1)] by (metis of_nat_le_iff of_nat_numeral of_nat_power)
  then show ?thesis
    using vol_pos[OF S] by (simp add: log_le_iff powr_realpow)
qed

lemma log_d_le:
  assumes d: "1 \<le> d" "d \<le> 4 * card U"
  shows "log 2 (real d) \<le> 3 * real L"
proof -
  have "d \<le> 2 ^ (L + 2)"
    using d(2) card_le_vol[of U] vol_U by (simp add: power_add)
  then have "real d \<le> 2 ^ (L + 2)"
    by (metis of_nat_le_iff of_nat_numeral of_nat_power)
  then have "log 2 (real d) \<le> log 2 (2 ^ (L + 2))"
    using d(1) by (subst log_le_cancel_iff) auto
  also have "\<dots> = real (L + 2)"
    by (subst log_nat_power) auto
  finally show ?thesis
    using L_pos by simp
qed

subsection \<open>Lemma 2: the potential does not grow\<close>

definition phi :: "'v call \<Rightarrow> real" where
  "phi c = Phi (real L) (real (vol (piece c))) (real (dpar c))"

lemma nat_real_cases: "real (n::nat) = 0 \<or> 1 \<le> real n"
  by auto

lemma phi_nonneg:
  assumes "wf c"
  shows "0 \<le> phi c"
proof -
  have "1 \<le> real (dpar c)"
    using wf_dpar[OF assms] by simp
  then show ?thesis
    unfolding phi_def using L_pos by (intro Phi_nonneg) auto
qed

lemma vol_le_phi:
  assumes "wf c"
  shows "real (vol (piece c)) \<le> phi c"
proof -
  have "1 \<le> real (dpar c)"
    using wf_dpar[OF assms] by simp
  then show ?thesis
    unfolding phi_def using L_pos by (intro Phi_ge) auto
qed

text \<open>Facts about one pad of a light cover.\<close>

lemma pad_facts:
  assumes sub: "core \<subseteq> pad" "pad \<subseteq> P" "P \<subseteq> U"
    and heavy_check: "vol core < (vol P + 7) div 8"
    and light_check: "vol pad - vol core \<le> fraction (vol core) (bits (vol P div vol core) - 1) (24 * L)"
  shows "real (vol pad) * (1 + log 2 (vol pad) / (12 * real L))
           \<le> real (vol core) * (1 + log 2 (vol P) / (12 * real L))"
    and "8 * vol pad \<le> 7 * vol P"
proof -
  have cp: "vol core \<le> vol pad" and pP: "vol pad \<le> vol P"
    using sub vol_mono by auto
  have 8: "8 * vol core < vol P"
    using heavy_check by linarith
  have "real (vol pad) * (1 + log 2 (vol pad) / (12 * real L))
           \<le> real (vol core) * (1 + log 2 (vol P) / (12 * real L)) \<and> 8 * vol pad \<le> 7 * vol P"
  proof (cases "vol core = 0")
    case True
    then have "vol pad = 0"
      using light_check by (simp add: fraction_eq)
    with True show ?thesis
      by simp
  next
    case False
    then have c1: "1 \<le> vol core"
      by simp
    have P_ne: "P \<noteq> {}"
    proof
      assume "P = {}"
      then have "core = {}"
        using sub by auto
      then show False
        using c1 by (simp add: vol_def)
    qed
    have q: "0 < vol P div vol core"
      using cp pP c1 by (simp add: div_greater_zero_iff)
    have "real (vol pad - vol core)
          \<le> real (vol core * (bits (vol P div vol core) - 1) div (24 * L))"
      using light_check by (simp add: fraction_eq)
    also have "\<dots> \<le> real (vol core * (bits (vol P div vol core) - 1)) / real (24 * L)"
      by (rule real_of_nat_div4)
    also have "\<dots> \<le> real (vol core) * log 2 (real (vol P) / real (vol core)) / (24 * real L)"
    proof -
      have "real (bits (vol P div vol core) - 1) \<le> log 2 (real (vol P div vol core))"
        using q by (rule bits_minus_one_le_log)
      also have "\<dots> \<le> log 2 (real (vol P) / real (vol core))"
        using q c1 real_of_nat_div4[of "vol P" "vol core"] by (subst log_le_cancel_iff) auto
      finally show ?thesis
        using L_pos by (simp add: divide_right_mono mult_left_mono)
    qed
    finally have growth: "real (vol pad) - vol core
                            \<le> real (vol core) * log 2 (real (vol P) / real (vol core)) / (24 * real L)"
      using cp by (simp add: of_nat_diff)
    have arith: "real (vol pad) * (1 + log 2 (vol pad) / (12 * real L))
                   \<le> real (vol core) * (1 + log 2 (vol P) / (12 * real L))"
           "real (vol pad) \<le> 25 / 24 * real (vol core)"
      using L_pos c1 cp pP growth log_vol_le[OF sub(3) P_ne]
      by (intro light_pad_arith; simp)+
    have "8 * real (vol pad) \<le> 7 * real (vol P)"
      using arith(2) 8 by linarith
    then have "8 * vol pad \<le> 7 * vol P"
      by linarith
    with arith(1) show ?thesis
      by simp
  qed
  then show "real (vol pad) * (1 + log 2 (vol pad) / (12 * real L))
           \<le> real (vol core) * (1 + log 2 (vol P) / (12 * real L))" and "8 * vol pad \<le> 7 * vol P"
    by auto
qed

text \<open>The pieces of a light cover add up to the parent's volume, minus the shells.\<close>

lemma light_volume:
  fixes k :: nat
  assumes "\<forall>i<k. core i \<subseteq> pad i \<and> pad i \<subseteq> P" "P \<subseteq> U"
    and "\<forall>i<k. \<forall>j<k. i \<noteq> j \<longrightarrow> core i \<inter> core j = {}"
  shows "(\<Sum>i<k. vol (core i)) + vol (P - (\<Union>i<k. core i)) = vol P"
proof -
  have sub: "(\<Union>i<k. core i) \<subseteq> P"
    using assms(1) by blast
  have "vol (\<Union>i<k. core i) = (\<Sum>i<k. vol (core i))"
    unfolding vol_def
  proof (rule sum.UNION_disjoint)
    show "finite {..<k}"
      by simp
    show "\<forall>i\<in>{..<k}. finite (core i)"
    proof
      fix i assume "i \<in> {..<k}"
      then have "core i \<subseteq> U"
        using assms(1,2) by blast
      then show "finite (core i)"
        by (rule finite_sub)
    qed
    show "\<forall>i\<in>{..<k}. \<forall>j\<in>{..<k}. i \<noteq> j \<longrightarrow> core i \<inter> core j = {}"
      using assms(3) by blast
  qed
  moreover have "vol (\<Union>i<k. core i) \<le> vol P"
    using sub assms(2) by (rule vol_mono)
  ultimately show ?thesis
    using vol_diff[OF sub assms(2)] by simp
qed

lemma children_phi:
  assumes "wf (Call P d cs)" "cs \<noteq> []"
  shows "(\<Sum>c\<leftarrow>cs. phi c) \<le> phi (Call P d cs)"
proof -
  from assms have P: "P \<subseteq> U" "P \<noteq> {}" and d: "2 \<le> d" "d \<le> 4 * card U"
    and split: "light_split P d cs \<or> heavy_split P d cs" and wf_cs: "\<forall>c\<in>set cs. wf c"
    by (auto elim: wf_Call)
  define x where "x = real (vol P)"
  define A where "A = log 2 x / (12 * real L)"
  define F where "F = 1 + log 2 (real d) / (96 * real L)"
  have x1: "1 \<le> x"
    using vol_pos[OF P] by (simp add: x_def)
  have xL: "log 2 x \<le> L"
    using log_vol_le[OF P] by (simp add: x_def)
  have dL: "log 2 (real d) \<le> 3 * real L"
    using d by (intro log_d_le) auto
  have parent: "phi (Call P d cs) = x * (1 + A) * F"
    by (simp add: phi_def Phi_def x_def A_def F_def)
  define Psi where "Psi S = real (vol S) * (1 + log 2 (vol S) / (12 * real L)) * F" for S
  have phi_Psi: "phi c \<le> Psi (piece c)" if "c \<in> set cs" "dpar c \<le> d" for c
    unfolding phi_def Psi_def F_def using L_pos wf_dpar[of c] wf_cs that d
    by (intro Phi_le) auto
  from split show ?thesis
  proof
    assume "light_split P d cs"
    then obtain k core pad where pads: "\<forall>i<k. core i \<subseteq> pad i \<and> pad i \<subseteq> P
        \<and> vol (core i) < (vol P + 7) div 8
        \<and> vol (pad i) - vol (core i)
            \<le> fraction (vol (core i)) (bits (vol P div vol (core i)) - 1) (24 * L)"
      and disj: "\<forall>i<k. \<forall>j<k. i \<noteq> j \<longrightarrow> core i \<inter> core j = {}"
      and pieces0: "map piece cs = map pad [0..<k] @ [P - (\<Union>i<k. core i)]
          \<or> map piece cs = rev (map pad [0..<k] @ [P - (\<Union>i<k. core i)])"
      and ds: "\<forall>c\<in>set cs. dpar c \<le> d"
      unfolding light_split_def by blast
    define rest where "rest = P - (\<Union>i<k. core i)"
    have pieces: "sum_list (map Psi (map piece cs)) = sum_list (map Psi (map pad [0..<k] @ [rest]))"
    proof (cases "map piece cs = map pad [0..<k] @ [rest]")
      case True then show ?thesis by (simp only:)
    next
      case False
      then have "map piece cs = rev (map pad [0..<k] @ [rest])" using pieces0 by (simp add: rest_def)
      then have "map Psi (map piece cs) = rev (map Psi (map pad [0..<k] @ [rest]))" by (simp only: rev_map)
      then show ?thesis by (simp only: sum_list_rev)
    qed
    have F0: "0 \<le> F"
      using d by (simp add: F_def)
    have "(\<Sum>c\<leftarrow>cs. phi c) \<le> (\<Sum>c\<leftarrow>cs. Psi (piece c))"
      using ds phi_Psi by (intro sum_list_mono) auto
    also have "\<dots> = sum_list (map Psi (map piece cs))"
      by (simp add: comp_def)
    also have "\<dots> = (\<Sum>i<k. Psi (pad i)) + Psi rest"
      unfolding pieces by (simp add: sum_set_upt_conv_sum_list_nat[symmetric] atLeast0LessThan comp_def)
    also have "\<dots> \<le> (\<Sum>i<k. real (vol (core i)) * (1 + A) * F) + real (vol rest) * (1 + A) * F"
    proof (rule add_mono)
      show "(\<Sum>i<k. Psi (pad i)) \<le> (\<Sum>i<k. real (vol (core i)) * (1 + A) * F)"
      proof (rule sum_mono)
        fix i assume "i \<in> {..<k}"
        then have "real (vol (pad i)) * (1 + log 2 (vol (pad i)) / (12 * real L))
                     \<le> real (vol (core i)) * (1 + A)"
          using pads P pad_facts(1)[of "core i" "pad i" P] by (simp add: A_def x_def)
        then show "Psi (pad i) \<le> real (vol (core i)) * (1 + A) * F"
          unfolding Psi_def using F0 by (intro mult_right_mono)
      qed
    next
      have "rest \<subseteq> P"
        by (simp add: rest_def)
      then have "Psi rest \<le> real (vol rest) * (1 + log 2 x / (12 * real L)) * (1 + log 2 (real d) / (96 * real L))"
        unfolding Psi_def F_def x_def using L_pos vol_mono P d
        by (intro Phi_le[unfolded Phi_def, of _ _ _ "real d" "real d", simplified]) auto
      then show "Psi rest \<le> real (vol rest) * (1 + A) * F"
        by (simp add: A_def F_def)
    qed
    also have "\<dots> = ((\<Sum>i<k. real (vol (core i))) + real (vol rest)) * (1 + A) * F"
      by (simp only: sum_distrib_right distrib_right)
    also have "(\<Sum>i<k. real (vol (core i))) + real (vol rest) = x"
    proof -
      have "(\<Sum>i<k. vol (core i)) + vol rest = vol P"
        unfolding rest_def using pads disj P by (intro light_volume) auto
      then have "real ((\<Sum>i<k. vol (core i)) + vol rest) = real (vol P)"
        by (rule arg_cong)
      then show ?thesis
        by (simp add: x_def)
    qed
    finally show ?thesis
      using parent by simp
  next
    assume "heavy_split P d cs"
    then obtain oc op ic ip c0 c1 c2 where
      sets: "oc \<subseteq> op" "op \<subseteq> P" "ic \<subseteq> ip" "ip \<subseteq> P"
      and cores: "(vol P + 7) div 8 \<le> vol oc" "(vol P + 7) div 8 \<le> vol ic"
      and shells: "vol op - vol oc \<le> vol P div h" "vol ip - vol ic \<le> vol P div h"
      and cs: "cs = [c0, c1, c2]"
      and pieces: "piece c0 = op - ic" "piece c1 = op \<inter> ip" "piece c2 = P - oc"
      and ds: "dpar c0 \<le> d" "dpar c1 \<le> d div 2" "dpar c2 \<le> d"
      unfolding heavy_split_def by blast
    have U: "op \<subseteq> U" "ip \<subseteq> U" "oc \<subseteq> U" "ic \<subseteq> U"
      using sets P by auto
    have big: "vol P \<le> 8 * vol oc" "vol P \<le> 8 * vol ic"
      using cores by linarith+
    have g0: "8 * vol (op - ic) \<le> 7 * vol P"
    proof -
      have "vol (op - ic) \<le> vol (P - ic)"
        using sets P by (intro vol_mono) auto
      also have "\<dots> = vol P - vol ic"
        using sets P by (intro vol_diff) auto
      finally show ?thesis
        using big by linarith
    qed
    have g2: "8 * vol (P - oc) \<le> 7 * vol P"
      using vol_diff[of oc P] sets P big by auto
    have g1: "vol (op \<inter> ip) \<le> vol P"
      using sets P by (intro vol_mono) auto
    have total: "vol (op - ic) + vol (op \<inter> ip) + vol (P - oc) \<le> vol P + 2 * (vol P div h)"
    proof -
      have "vol (op - ic) + vol (op \<inter> ip) = vol op + vol (op \<inter> ip - ic)"
      proof -
        have "(op - ic) \<union> (op \<inter> ip) = op" "(op - ic) \<inter> (op \<inter> ip) = op \<inter> ip - ic"
          using sets by auto
        moreover have "finite (op - ic)" "finite (op \<inter> ip)"
          using U finite_sub by auto
        ultimately show ?thesis
          unfolding vol_def by (metis sum.union_inter)
      qed
      also have "vol (op \<inter> ip - ic) \<le> vol (ip - ic)"
        using U by (intro vol_mono) auto
      also have "vol (ip - ic) = vol ip - vol ic"
        using sets U by (intro vol_diff) auto
      finally have "vol (op - ic) + vol (op \<inter> ip) \<le> vol op + (vol ip - vol ic)"
        by simp
      moreover have "vol (P - oc) = vol P - vol oc"
        using sets P by (intro vol_diff) auto
      moreover have "vol oc \<le> vol op" "vol oc \<le> vol P"
        using sets P vol_mono by auto
      ultimately show ?thesis
        using shells by linarith
    qed
    have total': "real (vol (op - ic)) + real (vol (op \<inter> ip)) + real (vol (P - oc))
                    \<le> x + 2 * x / (384 * real L)"
    proof -
      have "real (vol (op - ic) + vol (op \<inter> ip) + vol (P - oc)) \<le> real (vol P + 2 * (vol P div h))"
        using total by (simp only: of_nat_le_iff)
      then have "real (vol (op - ic)) + real (vol (op \<inter> ip)) + real (vol (P - oc))
                   \<le> real (vol P) + 2 * real (vol P div h)"
        by (simp only: of_nat_add of_nat_mult of_nat_numeral)
      moreover have "real (vol P div h) \<le> x / (384 * real L)"
        using real_of_nat_div4[of "vol P" h] by (simp add: x_def h_def)
      ultimately show ?thesis
        unfolding x_def by linarith
    qed
    have dpar_ge: "1 \<le> dpar c0" "1 \<le> dpar c1" "1 \<le> dpar c2"
      using wf_cs wf_dpar cs by auto
    have "Phi L (vol (piece c0)) (dpar c0) + Phi L (vol (piece c1)) (dpar c1)
            + Phi L (vol (piece c2)) (dpar c2) \<le> Phi L x d"
      unfolding pieces
    proof (rule heavy_arith)
      show "1 \<le> real L" using L_pos by simp
      show "1 \<le> x" by (rule x1)
      show "log 2 x \<le> real L" by (rule xL)
      show "1 \<le> real d" using d by simp
      show "log 2 (real d) \<le> 3 * real L" by (rule dL)
      show "8 * real (vol (op - ic)) \<le> 7 * x" using g0 unfolding x_def by linarith
      show "real (vol (op \<inter> ip)) \<le> x" using g1 unfolding x_def by simp
      show "8 * real (vol (P - oc)) \<le> 7 * x" using g2 unfolding x_def by linarith
      show "real (vol (op - ic)) + real (vol (op \<inter> ip)) + real (vol (P - oc)) \<le> x + 2 * x / (384 * real L)"
        by (rule total')
      show "1 \<le> real (dpar c0)" "real (dpar c0) \<le> real d" "1 \<le> real (dpar c1)"
          "2 * real (dpar c1) \<le> real d" "1 \<le> real (dpar c2)" "real (dpar c2) \<le> real d"
        using dpar_ge ds by linarith+
    qed auto
    then show ?thesis
      using cs by (simp add: phi_def x_def)
  qed
qed

subsection \<open>Lemma 3: the depth\<close>

lemma child_shrinks:
  assumes "wf (Call P d cs)" "cs \<noteq> []" "c \<in> set cs"
  shows "(8 * vol (piece c) \<le> 7 * vol P \<and> dpar c \<le> d) \<or> (vol (piece c) \<le> vol P \<and> 2 * dpar c \<le> d)"
proof -
  from assms have P: "P \<subseteq> U" and split: "light_split P d cs \<or> heavy_split P d cs"
    by (auto elim: wf_Call)
  from split show ?thesis
  proof
    assume "light_split P d cs"
    then obtain k core pad where pads: "\<forall>i<k. core i \<subseteq> pad i \<and> pad i \<subseteq> P
        \<and> vol (core i) < (vol P + 7) div 8
        \<and> vol (pad i) - vol (core i)
            \<le> fraction (vol (core i)) (bits (vol P div vol (core i)) - 1) (24 * L)"
      and pieces0: "map piece cs = map pad [0..<k] @ [P - (\<Union>i<k. core i)]
          \<or> map piece cs = rev (map pad [0..<k] @ [P - (\<Union>i<k. core i)])"
      and ds: "\<forall>c\<in>set cs. dpar c \<le> d"
      and quarter: "(vol P + 3) div 4 \<le> (\<Sum>i<k. vol (core i))"
      and disj: "\<forall>i<k. \<forall>j<k. i \<noteq> j \<longrightarrow> core i \<inter> core j = {}"
      unfolding light_split_def by blast
    have sets: "set (map piece cs) = set (map pad [0..<k] @ [P - (\<Union>i<k. core i)])"
    proof (cases "map piece cs = map pad [0..<k] @ [P - (\<Union>i<k. core i)]")
      case True then show ?thesis by (simp only:)
    next
      case False
      then have "map piece cs = rev (map pad [0..<k] @ [P - (\<Union>i<k. core i)])" using pieces0 by simp
      then show ?thesis by (simp only: set_rev)
    qed
    have "piece c \<in> set (map piece cs)"
      using assms(3) by simp
    then have "piece c \<in> set (map pad [0..<k] @ [P - (\<Union>i<k. core i)])" unfolding sets .
    then have "(\<exists>i<k. piece c = pad i) \<or> piece c = P - (\<Union>i<k. core i)"
      by auto
    then have "8 * vol (piece c) \<le> 7 * vol P"
    proof
      assume "\<exists>i<k. piece c = pad i"
      then obtain i where "i < k" "piece c = pad i"
        by blast
      then show ?thesis
        using pads P pad_facts(2)[of "core i" "pad i" P] by auto
    next
      assume rest: "piece c = P - (\<Union>i<k. core i)"
      have "(\<Sum>i<k. vol (core i)) + vol (piece c) = vol P"
        unfolding rest using pads P disj by (intro light_volume) auto
      then show ?thesis
        using quarter by linarith
    qed
    then show ?thesis
      using ds assms(3) by auto
  next
    assume "heavy_split P d cs"
    then obtain oc op ic ip c0 c1 c2 where
      sets: "oc \<subseteq> op" "op \<subseteq> P" "ic \<subseteq> ip" "ip \<subseteq> P"
      and cores: "(vol P + 7) div 8 \<le> vol oc" "(vol P + 7) div 8 \<le> vol ic"
      and cs: "cs = [c0, c1, c2]"
      and pieces: "piece c0 = op - ic" "piece c1 = op \<inter> ip" "piece c2 = P - oc"
      and ds: "dpar c0 \<le> d" "dpar c1 \<le> d div 2" "dpar c2 \<le> d"
      unfolding heavy_split_def by blast
    have big: "vol P \<le> 8 * vol oc" "vol P \<le> 8 * vol ic"
      using cores by linarith+
    have "8 * vol (op - ic) \<le> 7 * vol P"
    proof -
      have "vol (op - ic) \<le> vol (P - ic)"
        using sets P by (intro vol_mono) auto
      also have "\<dots> = vol P - vol ic"
        using sets P by (intro vol_diff) auto
      finally show ?thesis
        using big by linarith
    qed
    moreover have "8 * vol (P - oc) \<le> 7 * vol P"
      using vol_diff[of oc P] sets P big by auto
    moreover have "vol (op \<inter> ip) \<le> vol P"
      using sets P by (intro vol_mono) auto
    ultimately show ?thesis
      using assms(3) cs pieces ds by auto
  qed
qed

definition mu :: "'v call \<Rightarrow> real" where
  "mu c = log (8 / 7) (max 1 (real (vol (piece c)))) + log 2 (real (dpar c))"

lemma mu_nonneg: "wf c \<Longrightarrow> 0 \<le> mu c"
  unfolding mu_def using wf_dpar[of c] by simp

lemma mu_shrinks:
  assumes "wf (Call P d cs)" "cs \<noteq> []" "c \<in> set cs" "children c \<noteq> []"
  shows "mu c + 1 \<le> mu (Call P d cs)"
proof -
  have wfc: "wf c"
    using assms wf_children[of "Call P d cs" c] by simp
  have P: "P \<subseteq> U"
    using assms(1) by (auto elim: wf_Call)
  have c: "piece c \<subseteq> U" "piece c \<noteq> {}"
    using wfc assms(4) by (cases c; auto elim: wf_Call)+
  define g where "g = real (vol (piece c))"
  define x where "x = real (vol P)"
  have g1: "1 \<le> g"
    using vol_pos[OF c] by (simp add: g_def)
  have e1: "1 \<le> real (dpar c)"
    using wf_dpar[OF wfc] by simp
  have b: "1 < (8 / 7::real)"
    by simp
  have gP: "vol (piece c) \<le> vol P"
    using child_shrinks[OF assms(1-3)] by linarith
  then have x1: "1 \<le> x" "g \<le> x"
    using g1 unfolding g_def x_def by auto
  have mu_c: "mu c = log (8 / 7) g + log 2 (real (dpar c))"
    using g1 by (simp add: mu_def g_def)
  have mu_P: "mu (Call P d cs) = log (8 / 7) x + log 2 (real d)"
    using x1 by (simp add: mu_def x_def)
  from child_shrinks[OF assms(1-3)] show ?thesis
  proof
    assume s: "8 * vol (piece c) \<le> 7 * vol P \<and> dpar c \<le> d"
    then have gx: "g \<le> x / (8 / 7)"
      unfolding g_def x_def by (simp add: field_simps)
    have "log (8 / 7) g \<le> log (8 / 7) (x / (8 / 7))"
      using gx g1 by (subst log_le_cancel_iff) auto
    also have "\<dots> = log (8 / 7) x - 1"
      using x1 by (subst log_divide) auto
    finally have "log (8 / 7) g + 1 \<le> log (8 / 7) x"
      by simp
    moreover have "log 2 (real (dpar c)) \<le> log 2 (real d)"
      using s e1 by (subst log_le_cancel_iff) auto
    ultimately show ?thesis
      unfolding mu_c mu_P by linarith
  next
    assume s: "vol (piece c) \<le> vol P \<and> 2 * dpar c \<le> d"
    have "log (8 / 7) g \<le> log (8 / 7) x"
      using x1 g1 by (subst log_le_cancel_iff) auto
    moreover have "log 2 (real (dpar c)) \<le> log 2 (real d / 2)"
      using s e1 by (subst log_le_cancel_iff) auto
    moreover have "log 2 (real d / 2) = log 2 (real d) - 1"
      using s e1 by (subst log_divide) auto
    ultimately show ?thesis
      unfolding mu_c mu_P by linarith
  qed
qed

lemma height_le_mu: "wf t \<Longrightarrow> real (height t) \<le> mu t"
proof (induction rule: wf.induct)
  case (1 P d cs)
  have wfP: "wf (Call P d cs)"
    using 1 by (intro wf.intros) auto
  show ?case
  proof (cases "cs = []")
    case True
    then show ?thesis
      using mu_nonneg[OF wfP] by (simp add: height.simps)
  next
    case False
    then have d2: "2 \<le> d"
      using 1 by auto
    have one: "1 \<le> mu (Call P d cs)"
    proof -
      have "1 \<le> log 2 (real d)"
        using d2 by simp
      moreover have "0 \<le> log (8 / 7) (max 1 (real (vol P)))"
        by simp
      moreover have "mu (Call P d cs) = log (8 / 7) (max 1 (real (vol P))) + log 2 (real d)"
        by (simp add: mu_def)
      ultimately show ?thesis
        by linarith
    qed
    have step: "real (height c) + 1 \<le> mu (Call P d cs)" if c: "c \<in> set cs" for c
    proof (cases "children c = []")
      case True
      then have "height c = 0"
        by (cases c) (simp add: height.simps)
      with one show ?thesis
        by simp
    next
      case False
      have "real (height c) \<le> mu c"
        using 1 c by auto
      moreover have "mu c + 1 \<le> mu (Call P d cs)"
        using wfP \<open>cs \<noteq> []\<close> c False by (rule mu_shrinks)
      ultimately show ?thesis
        by simp
    qed
    have "Max (set (map height cs)) \<in> set (map height cs)"
      using False by (intro Max_in) auto
    then obtain c where c: "c \<in> set cs" "height c = Max (set (map height cs))"
      by (metis imageE set_map)
    have "real (height (Call P d cs)) = real (height c) + 1"
      using False c by (simp add: height.simps)
    with step[OF c(1)] show ?thesis
      by simp
  qed
qed

subsection \<open>Section 5: one scaling round\<close>

lemma tsum_vol:
  "wf t \<Longrightarrow> tsum (\<lambda>s. real (vol (piece s))) t \<le> (real (height t) + 1) * phi t"
proof (induction rule: wf.induct)
  case (1 P d cs)
  have wfP: "wf (Call P d cs)"
    using 1 by (intro wf.intros) auto
  have top: "tsum (\<lambda>s. real (vol (piece s))) (Call P d cs)
               = real (vol P) + sum_list (map (tsum (\<lambda>s. real (vol (piece s)))) cs)"
    by (simp add: tsum.simps)
  show ?case
  proof (cases "cs = []")
    case True
    then show ?thesis
      using vol_le_phi[OF wfP] top by (simp add: height.simps)
  next
    case False
    have wf_cs: "\<forall>c\<in>set cs. wf c"
      using 1 by auto
    have hc: "real (height c) + 1 \<le> real (height (Call P d cs))" if "c \<in> set cs" for c
    proof -
      have "height c \<le> Max (set (map height cs))"
        using that by (intro Max_ge) auto
      then show ?thesis
        using False by (simp add: height.simps)
    qed
    have "sum_list (map (tsum (\<lambda>s. real (vol (piece s)))) cs) \<le> (\<Sum>c\<leftarrow>cs. (real (height c) + 1) * phi c)"
      using 1 by (intro sum_list_mono) auto
    also have "\<dots> \<le> (\<Sum>c\<leftarrow>cs. real (height (Call P d cs)) * phi c)"
      using hc wf_cs phi_nonneg by (intro sum_list_mono mult_right_mono) auto
    also have "\<dots> = real (height (Call P d cs)) * (\<Sum>c\<leftarrow>cs. phi c)"
      by (simp add: sum_list_const_mult)
    also have "\<dots> \<le> real (height (Call P d cs)) * phi (Call P d cs)"
      using children_phi[OF wfP False] by (intro mult_left_mono) auto
    finally have "sum_list (map (tsum (\<lambda>s. real (vol (piece s)))) cs)
                    \<le> real (height (Call P d cs)) * phi (Call P d cs)" .
    moreover have "real (vol P) \<le> phi (Call P d cs)"
      using vol_le_phi[OF wfP] by simp
    moreover have "(real (height (Call P d cs)) + 1) * phi (Call P d cs)
                     = real (height (Call P d cs)) * phi (Call P d cs) + phi (Call P d cs)"
      by (simp add: algebra_simps)
    ultimately show ?thesis
      using top by linarith
  qed
qed

lemma root_facts:
  assumes "wf t" "piece t = U"
  shows "1 \<le> vol U"
    and "phi t \<le> 429 / 384 * real (vol U)"
    and "mu t \<le> log (8 / 7) (real (vol U)) + log 2 (real (4 * card U))"
    and "0 \<le> log (8 / 7) (real (vol U)) + log 2 (real (4 * card U))"
proof -
  have d: "1 \<le> dpar t" "dpar t \<le> 4 * card U"
    using wf_dpar[OF assms(1)] by auto
  then have U: "U \<noteq> {}"
    by auto
  then show V1: "1 \<le> vol U"
    by (intro vol_pos) auto
  define V where "V = real (vol U)"
  have V1': "1 \<le> V"
    using V1 by (simp add: V_def)
  have card1: "1 \<le> card U"
    using d by linarith
  have logV: "0 \<le> log 2 V" "log 2 V \<le> real L"
    using V1' log_vol_le[OF _ U] by (simp_all add: V_def)
  have A: "0 \<le> 1 + log 2 V / (12 * real L)" "1 + log 2 V / (12 * real L) \<le> 13 / 12"
  proof -
    show "0 \<le> 1 + log 2 V / (12 * real L)"
      using logV L_pos by simp
    have "log 2 V / (12 * real L) \<le> real L / (12 * real L)"
      using logV L_pos by (intro divide_right_mono) auto
    also have "\<dots> = 1 / 12"
      using L_pos by simp
    finally show "1 + log 2 V / (12 * real L) \<le> 13 / 12"
      by simp
  qed
  have F: "0 \<le> 1 + log 2 (real (dpar t)) / (96 * real L)"
      "1 + log 2 (real (dpar t)) / (96 * real L) \<le> 33 / 32"
  proof -
    show "0 \<le> 1 + log 2 (real (dpar t)) / (96 * real L)"
      using d L_pos by simp
    have "log 2 (real (dpar t)) / (96 * real L) \<le> 3 * real L / (96 * real L)"
      using log_d_le[OF d] L_pos by (intro divide_right_mono) auto
    also have "\<dots> = 1 / 32"
      using L_pos by simp
    finally show "1 + log 2 (real (dpar t)) / (96 * real L) \<le> 33 / 32"
      by simp
  qed
  have "phi t = V * (1 + log 2 V / (12 * real L)) * (1 + log 2 (real (dpar t)) / (96 * real L))"
    using assms(2) by (simp add: phi_def Phi_def V_def)
  also have "\<dots> \<le> V * (13 / 12) * (33 / 32)"
    using A F V1' by (intro mult_mono mult_left_mono) auto
  finally show "phi t \<le> 429 / 384 * real (vol U)"
    by (simp add: V_def)
  have "log 2 (real (dpar t)) \<le> log 2 (real (4 * card U))"
    using d by (subst log_le_cancel_iff) auto
  moreover have "mu t = log (8 / 7) V + log 2 (real (dpar t))"
    using assms(2) V1' by (simp add: mu_def V_def)
  ultimately show "mu t \<le> log (8 / 7) (real (vol U)) + log 2 (real (4 * card U))"
    by (simp add: V_def)
  have "0 \<le> log (8 / 7) V" "0 \<le> log 2 (real (4 * card U))"
    using V1' card1 by simp_all
  then show "0 \<le> log (8 / 7) (real (vol U)) + log 2 (real (4 * card U))"
    by (simp add: V_def)
qed

text \<open>
  One scaling round, given Lemma 1 as a hypothesis on every call \<open>s\<close>: a call costs at most
  \<open>K (x lg x + R (x + \<Sigma>))\<close>, where \<open>x\<close> is its volume and \<open>\<Sigma>\<close> its children's.
\<close>

theorem round_cost:
  fixes K R :: real and cost :: "'v call \<Rightarrow> real"
  assumes t: "wf t" "piece t = U" and K: "0 \<le> K" and R: "0 \<le> R"
    and cost: "\<And>s. s \<in> subtrees t \<Longrightarrow> cost s \<le> K * (real (vol (piece s)) * log 2 (real (vol (piece s)))
                   + R * (real (vol (piece s)) + (\<Sum>c\<leftarrow>children s. real (vol (piece c)))))"
  shows "tsum cost t \<le> K * (real L + 2 * R) * (log (8 / 7) (real (vol U)) + log 2 (real (4 * card U)) + 1)
                         * (429 / 384 * real (vol U))"
proof -
  define v where "v = (\<lambda>s::'v call. real (vol (piece s)))"
  define w where "w = (\<lambda>s::'v call. \<Sum>c\<leftarrow>children s. v c)"
  have v0: "0 \<le> v s" for s
    by (simp add: v_def)
  have KL: "0 \<le> K * (real L + 2 * R)"
    using K R by simp
  have step: "cost s \<le> K * real L * v s + K * R * v s + K * R * w s" if s: "s \<in> subtrees t" for s
  proof -
    have ws: "wf s"
      using wf_subtrees[OF t(1) s] .
    have "v s * log 2 (v s) \<le> v s * real L"
    proof (cases "piece s = {}")
      case True
      then show ?thesis
        by (simp add: v_def vol_def)
    next
      case False
      then show ?thesis
        using log_vol_le[OF wf_piece[OF ws] False] by (simp add: v_def mult_left_mono)
    qed
    then have "K * (v s * log 2 (v s) + R * (v s + w s)) \<le> K * (v s * real L + R * (v s + w s))"
      using K by (intro mult_left_mono) auto
    also have "\<dots> = K * real L * v s + K * R * v s + K * R * w s"
      by (simp add: algebra_simps)
    finally show ?thesis
      using cost[OF s] unfolding v_def w_def by simp
  qed
  have "tsum cost t \<le> tsum (\<lambda>s. K * real L * v s + K * R * v s + K * R * w s) t"
    using step by (rule tsum_mono)
  also have "\<dots> = K * real L * tsum v t + K * R * tsum v t + K * R * tsum w t"
    by (simp only: tsum_add tsum_cmult)
  also have "\<dots> \<le> K * (real L + 2 * R) * tsum v t"
  proof -
    have "tsum w t + v t \<le> tsum v t"
      unfolding w_def using v0 by (rule tsum_children)
    then have "tsum w t \<le> tsum v t"
      using v0[of t] by linarith
    then have "K * R * tsum w t \<le> K * R * tsum v t"
      using K R by (intro mult_left_mono) auto
    then show ?thesis
      by (simp add: algebra_simps)
  qed
  also have "\<dots> \<le> K * (real L + 2 * R) * ((real (height t) + 1) * phi t)"
    using tsum_vol[OF t(1)] KL unfolding v_def by (intro mult_left_mono) auto
  also have "\<dots> \<le> K * (real L + 2 * R) * ((log (8 / 7) (real (vol U)) + log 2 (real (4 * card U)) + 1)
                    * (429 / 384 * real (vol U)))"
  proof -
    have "real (height t) + 1 \<le> log (8 / 7) (real (vol U)) + log 2 (real (4 * card U)) + 1"
      using height_le_mu[OF t(1)] root_facts(3)[OF t] by linarith
    moreover have "phi t \<le> 429 / 384 * real (vol U)"
      by (rule root_facts(2)[OF t])
    moreover have "0 \<le> phi t"
      by (rule phi_nonneg[OF t(1)])
    moreover have "0 \<le> log (8 / 7) (real (vol U)) + log 2 (real (4 * card U)) + 1"
      using root_facts(4)[OF t] by linarith
    ultimately have "(real (height t) + 1) * phi t
                       \<le> (log (8 / 7) (real (vol U)) + log 2 (real (4 * card U)) + 1) * (429 / 384 * real (vol U))"
      by (intro mult_mono) auto
    then show ?thesis
      using KL by (intro mult_left_mono) auto
  qed
  finally show ?thesis
    by (simp add: mult.assoc)
qed

text \<open>
  The same bound with the code's own \<open>L\<close> (line 479) and round cap
  \<open>B = 128 \<cdot> shell_count\<close> (lines 469 and 477), so \<open>R = B + 1\<close>. Writing
  \<open>V = vol U = n + 2m\<close>, one round costs \<open>O(V \<cdot> lg\<^sup>2 V \<cdot> lg lg V)\<close>.
\<close>

theorem round_cost_code:
  fixes K :: real and cost :: "'v call \<Rightarrow> real"
  assumes L_code: "L = max 1 (bits (vol U - 1))"
    and t: "wf t" "piece t = U" and K: "0 \<le> K"
    and cost: "\<And>s. s \<in> subtrees t \<Longrightarrow> cost s \<le> K * (real (vol (piece s)) * log 2 (real (vol (piece s)))
                   + real (128 * (384 * L * max 1 (bits (L - 1))) + 1)
                     * (real (vol (piece s)) + (\<Sum>c\<leftarrow>children s. real (vol (piece c)))))"
  shows "tsum cost t \<le> K * (98307 * 9 * 429 / 384) * real (vol U) * (log 2 (real (vol U)) + 1) ^ 2
                         * (log 2 (log 2 (real (vol U)) + 1) + 1)"
proof -
  define V where "V = real (vol U)"
  define lam where "lam = log 2 V + 1"
  define ell where "ell = log 2 lam + 1"
  define S where "S = max 1 (bits (L - 1))"
  define R where "R = real (128 * (384 * L * S) + 1)"
  have V1: "1 \<le> vol U"
    by (rule root_facts(1)[OF t])
  then have V1': "1 \<le> V"
    by (simp add: V_def)
  have lam1: "1 \<le> lam"
    using V1' by (simp add: lam_def)
  have ell1: "1 \<le> ell"
    using lam1 by (simp add: ell_def)
  have L_le: "real L \<le> lam"
  proof (cases "vol U = 1")
    case True
    then show ?thesis
      using L_code by (simp add: lam_def V_def)
  next
    case False
    then have pos: "0 < vol U - 1"
      using V1 by simp
    have "real (bits (vol U - 1)) \<le> log 2 (real (vol U - 1)) + 1"
      using pos by (rule bits_le_log_plus_one)
    also have "log 2 (real (vol U - 1)) \<le> log 2 V"
      using pos by (subst log_le_cancel_iff) (auto simp: V_def)
    finally have "real (bits (vol U - 1)) \<le> lam"
      by (simp add: lam_def)
    then show ?thesis
      using L_code lam1 by (simp add: max_def)
  qed
  have S_le: "real S \<le> ell"
  proof (cases "L = 1")
    case True
    then show ?thesis
      using ell1 by (simp add: S_def)
  next
    case False
    then have pos: "0 < L - 1"
      using L_pos by simp
    have "real (bits (L - 1)) \<le> log 2 (real (L - 1)) + 1"
      using pos by (rule bits_le_log_plus_one)
    also have "log 2 (real (L - 1)) \<le> log 2 lam"
      using pos L_le lam1 by (subst log_le_cancel_iff) auto
    finally have "real (bits (L - 1)) \<le> ell"
      by (simp add: ell_def)
    then show ?thesis
      using ell1 by (simp add: S_def max_def)
  qed
  have LR: "real L + 2 * R \<le> 98307 * lam * ell"
  proof -
    have "real L * real S \<le> lam * ell"
      using L_le S_le by (intro mult_mono) auto
    moreover have "lam \<le> lam * ell"
      using lam1 ell1 by (simp add: mult_le_cancel_left1)
    moreover have "1 * 1 \<le> lam * ell"
      using lam1 ell1 by (intro mult_mono) auto
    ultimately show ?thesis
      using L_le by (simp add: R_def S_def algebra_simps)
  qed
  have M_le: "log (8 / 7) V + log 2 (real (4 * card U)) + 1 \<le> 9 * lam"
  proof -
    have l0: "0 \<le> log 2 V"
      using V1' by simp
    have "log (8 / 7) V = log 2 V / log 2 (8 / 7)"
      by (simp add: log_base_change)
    also have "\<dots> \<le> log 2 V / (1 / 8)"
      using log2_8_7 l0 by (intro divide_left_mono) auto
    finally have a: "log (8 / 7) V \<le> 8 * log 2 V"
      by simp
    have "card U \<le> vol U"
      by (rule card_le_vol) simp
    then have "real (4 * card U) \<le> 4 * V"
      by (simp add: V_def)
    moreover have "0 < real (4 * card U)"
      using root_facts(1)[OF t] card_le_vol[of U] wf_dpar[OF t(1)] by simp
    ultimately have "log 2 (real (4 * card U)) \<le> log 2 (4 * V)"
      by (subst log_le_cancel_iff) auto
    also have "\<dots> = 2 + log 2 V"
    proof -
      have "log 2 ((2::real) ^ 2) = 2"
        by (subst log_nat_power) auto
      then show ?thesis
        using V1' by (simp add: log_mult)
    qed
    finally show ?thesis
      using a by (simp add: lam_def)
  qed
  have "tsum cost t \<le> K * (real L + 2 * R) * (log (8 / 7) V + log 2 (real (4 * card U)) + 1)
                        * (429 / 384 * V)"
    unfolding V_def R_def S_def using t K cost by (intro round_cost) auto
  also have "\<dots> \<le> K * (98307 * lam * ell) * (9 * lam) * (429 / 384 * V)"
  proof -
    have "0 \<le> log (8 / 7) V + log 2 (real (4 * card U)) + 1"
      using root_facts(4)[OF t] by (simp add: V_def)
    then have "(real L + 2 * R) * (log (8 / 7) V + log 2 (real (4 * card U)) + 1)
                 \<le> (98307 * lam * ell) * (9 * lam)"
      using LR M_le lam1 ell1 by (intro mult_mono) auto
    then have "K * ((real L + 2 * R) * (log (8 / 7) V + log 2 (real (4 * card U)) + 1))
                 \<le> K * ((98307 * lam * ell) * (9 * lam))"
      using K by (intro mult_left_mono) auto
    then have "K * ((real L + 2 * R) * (log (8 / 7) V + log 2 (real (4 * card U)) + 1)) * (429 / 384 * V)
                 \<le> K * ((98307 * lam * ell) * (9 * lam)) * (429 / 384 * V)"
      using V1' by (intro mult_right_mono) auto
    then show ?thesis
      by (simp only: mult.assoc)
  qed
  also have "\<dots> = K * (98307 * 9 * 429 / 384) * V * lam ^ 2 * ell"
    by (simp add: power2_eq_square algebra_simps)
  finally show ?thesis
    by (simp add: V_def lam_def ell_def)
qed

end

text \<open>The code's \<open>log_mass\<close> satisfies the locale's assumption on \<open>L\<close>.\<close>

lemma code_log_mass:
  assumes "finite U" "\<And>v. v \<in> U \<Longrightarrow> 1 \<le> mass v"
  shows "recursion U mass (max 1 (bits (sum mass U - 1)))"
proof unfold_locales
  show "finite U"
    by (rule assms(1))
  show "1 \<le> mass v" if "v \<in> U" for v
    using assms(2) that .
  show "1 \<le> max 1 (bits (sum mass U - 1))"
    by simp
  have "sum mass U - 1 < 2 ^ bits (sum mass U - 1)"
    by (rule less_two_power_bits)
  then have "sum mass U \<le> 2 ^ bits (sum mass U - 1)"
    by linarith
  also have "\<dots> \<le> 2 ^ max 1 (bits (sum mass U - 1))"
    by (intro power_increasing) auto
  finally show "sum mass U \<le> 2 ^ max 1 (bits (sum mass U - 1))" .
qed

end
