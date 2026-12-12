section \<open>The verified bound against Duong's bound\<close>
theory Public_Rate
  imports Public_Mag
begin

text \<open>Duong's deterministic algorithm (arXiv:2609.05590) takes
  \<open>O((m + n log log n) log\<^sup>2 n log (nW))\<close> time; \<open>duong_bound\<close> is that expression without its
  constant. The step bound \<open>public_bound\<close> of \<open>rpublic\<close>, multiplied by \<open>log log n\<close>, stays below a
  fixed multiple of it for all \<open>n \<ge> 16\<close>, all \<open>m\<close> and all \<open>W \<ge> 1\<close>. So for every \<open>\<epsilon> > 0\<close> the verified
  bound is at most \<open>\<epsilon>\<close> times Duong's once \<open>n\<close> is large enough, whatever \<open>m\<close> and \<open>W\<close> are.\<close>

definition duong_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "duong_bound n m W = (real m + real n * log 2 (log 2 (real n))) * (log 2 (real n))\<^sup>2 * log 2 (real n * real W)"

lemma mono3: "0 \<le> a \<Longrightarrow> 0 \<le> b \<Longrightarrow> 0 \<le> c \<Longrightarrow> a \<le> a' \<Longrightarrow> b \<le> b' \<Longrightarrow> c \<le> c' \<Longrightarrow> a * b * c \<le> a' * b' * (c' :: real)"
  by (intro mult_mono) (auto intro: mult_nonneg_nonneg order_trans)

lemma mono4: "0 \<le> a \<Longrightarrow> 0 \<le> b \<Longrightarrow> 0 \<le> c \<Longrightarrow> 0 \<le> d \<Longrightarrow> a \<le> a' \<Longrightarrow> b \<le> b' \<Longrightarrow> c \<le> c' \<Longrightarrow> d \<le> d' \<Longrightarrow>
    a * b * c * d \<le> a' * b' * c' * (d' :: real)"
  by (intro mult_mono) (auto intro: mult_nonneg_nonneg order_trans)

lemma duong_facts:
  assumes n16: "16 \<le> n" and W1: "1 \<le> W"
  shows "2 \<le> log 2 (log 2 (real n))" "0 \<le> duong_bound n m W"
proof -
  have l4: "4 \<le> log 2 (real n)"
  proof -
    have "(2::nat) ^ 4 \<le> n" using n16 by simp
    then have "real 4 \<le> log 2 (real n)" by (rule le_log2_of_power)
    then show ?thesis by simp
  qed
  show ll2: "2 \<le> log 2 (log 2 (real n))" using le_log_iff[of 2 "log 2 (real n)" 2] l4 by simp
  have nW: "1 * 1 \<le> real n * real W" by (rule mult_mono) (use n16 W1 in simp_all)
  have X0: "0 \<le> log 2 (real n * real W)" using nW by simp
  show "0 \<le> duong_bound n m W" unfolding duong_bound_def using ll2 X0 by simp
qed

lemma explicit_below_duong:
  fixes n m W :: nat
  assumes n16: "16 \<le> n" and W1: "1 \<le> W"
  shows "((log 2 (real n * real W) + 3) *
      (2740 * (3 * 2^44 * real (3 * min m (n * n) + 1) * real (2 * bits n + 4)^2 / real (max 1 (bits (bits n - 1))))
       + real (47 * min m (n * n) + 61))
    + real (32 * n + 40 * m + 138 * min m (n * n) + bits W + 170) + real ((2 * min m (n * n) + 1) * (14 * Discrete.log (min m (n * n) + 2) + 32)))
    * log 2 (log 2 (real n)) \<le> 2^66 * duong_bound n m W"
proof -
  define l where "l = log 2 (real n)"
  define ll where "ll = log 2 l"
  define X where "X = log 2 (real n * real W)"
  define mu where "mu = min m (n * n)"
  define k where "k = max 1 (bits (bits n - 1))"
  define M where "M = real m + real n * ll"
  have np: "0 < n" using n16 by simp
  have Wp: "0 < W" using W1 by simp
  have l4: "4 \<le> l"
  proof -
    have "(2::nat) ^ 4 \<le> n" using n16 by simp
    then have "real 4 \<le> log 2 (real n)" by (rule le_log2_of_power)
    then show ?thesis unfolding l_def by simp
  qed
  have ll2: "2 \<le> ll" unfolding ll_def using le_log_iff[of 2 l 2] l4 by simp
  have nW: "real n \<le> real n * real W"
  proof -
    have "real n * 1 \<le> real n * real W" by (rule mult_left_mono) (use W1 in simp_all)
    then show ?thesis by simp
  qed
  have X4: "4 \<le> X"
  proof -
    have "log 2 (real n) \<le> log 2 (real n * real W)" using nW np by simp
    then show ?thesis using l4 unfolding X_def l_def by linarith
  qed
  have b1: "1 \<le> bits n" using bits_pos[OF np] by simp
  have bn: "real (bits n) \<le> l + 1"
  proof -
    have "real (bits n - 1) \<le> l" unfolding l_def by (rule le_log2_of_power[OF two_power_bits_le[OF np]])
    then show ?thesis using b1 by (simp add: of_nat_diff)
  qed
  have lb: "l < real (bits n)" unfolding l_def by (rule log2_of_power_less[OF less_two_power_bits np])
  have y_gt: "l - 1 < real (bits n - 1)" using lb b1 by (simp add: of_nat_diff)
  have yr: "0 < real (bits n - 1)" using y_gt l4 by linarith
  then have yp: "0 < bits n - 1" by simp
  have lyk: "log 2 (real (bits n - 1)) < real (bits (bits n - 1))" by (rule log2_of_power_less[OF less_two_power_bits yp])
  have half: "log 2 (l / 2) \<le> log 2 (real (bits n - 1))"
  proof -
    have "l / 2 \<le> real (bits n - 1)" using y_gt l4 by linarith
    then show ?thesis using l4 yr by simp
  qed
  have lh: "log 2 (l / 2) = ll - 1" unfolding ll_def using l4 by (simp add: log_divide)
  have kb: "real (bits (bits n - 1)) \<le> real k" by (simp add: k_def)
  have k1: "1 \<le> real k" by (simp add: k_def)
  have kk: "ll \<le> 2 * real k" using lyk half lh kb k1 by linarith
  have kl: "real k \<le> l + 1"
  proof -
    have "bits (bits n - 1) \<le> bits n - 1" by (rule bits_le)
    then have "k \<le> bits n" unfolding k_def using b1 by simp
    then have "real k \<le> real (bits n)" by simp
    then show ?thesis using bn by linarith
  qed
  have lll: "ll \<le> 3 * l" using kk kl l4 by linarith
  have ll0: "0 \<le> ll" using ll2 by linarith
  have Dl: "real (Discrete.log (mu + 2)) \<le> 2 * l + 1"
  proof -
    have "1 * 2 \<le> n * n" by (rule mult_le_mono) (use n16 in simp_all)
    then have nn: "2 \<le> n * n" by simp
    have mu2: "mu + 2 \<le> 2 * (n * n)" unfolding mu_def using nn by simp
    have a: "Discrete.log (mu + 2) \<le> Discrete.log (2 * (n * n))" by (rule Discrete.log_le_iff[OF mu2])
    have "2 ^ Discrete.log (2 * (n * n)) \<le> 2 * (n * n)" by (rule Discrete.log_exp2_le) (use np in simp)
    then have b: "real (Discrete.log (2 * (n * n))) \<le> log 2 (real (2 * (n * n)))" by (rule le_log2_of_power)
    have c: "log 2 (real (2 * (n * n))) = 1 + 2 * l" unfolding l_def using np by (simp add: log_mult)
    have "real (Discrete.log (mu + 2)) \<le> real (Discrete.log (2 * (n * n)))" using a by simp
    then show ?thesis using b c by linarith
  qed
  have bW: "real (bits W) \<le> X + 1"
  proof -
    have bw1: "1 \<le> bits W" using bits_pos[OF Wp] by simp
    have a: "real (bits W - 1) \<le> log 2 (real W)" by (rule le_log2_of_power[OF two_power_bits_le[OF Wp]])
    have "1 * real W \<le> real n * real W" by (rule mult_right_mono) (use np in simp_all)
    then have "real W \<le> real n * real W" by simp
    then have "log 2 (real W) \<le> X" unfolding X_def using Wp by simp
    then show ?thesis using a bw1 by (simp add: of_nat_diff)
  qed
  have nll: "32 \<le> real n * ll"
  proof -
    have "16 * 2 \<le> real n * ll" by (rule mult_mono) (use n16 ll2 in simp_all)
    then show ?thesis by simp
  qed
  have M32: "32 \<le> M" unfolding M_def using nll by simp
  have mM: "real m \<le> M" unfolding M_def using nll by simp
  have mM2: "real m + 32 \<le> M" unfolding M_def using nll by simp
  have l2: "16 \<le> l\<^sup>2"
  proof -
    have "4 * 4 \<le> l * l" by (rule mult_mono) (use l4 in simp_all)
    then show ?thesis by (simp add: power2_eq_square)
  qed
  have lX: "64 \<le> l\<^sup>2 * X"
  proof -
    have "16 * 4 \<le> l\<^sup>2 * X" by (rule mult_mono) (use l2 X4 in simp_all)
    then show ?thesis by simp
  qed
  define D where "D = M * l\<^sup>2 * X"
  have DD: "duong_bound n m W = D" unfolding duong_bound_def D_def M_def ll_def l_def X_def by simp
  have MD: "M \<le> D"
  proof -
    have "M * 1 \<le> M * (l\<^sup>2 * X)" by (rule mult_left_mono) (use lX M32 in simp_all)
    then show ?thesis unfolding D_def by (simp add: mult.assoc)
  qed
  have D0: "0 \<le> D" using MD M32 by linarith
  have ll_l2: "ll \<le> 3 * l\<^sup>2"
  proof -
    have "l * 1 \<le> l * l" by (rule mult_left_mono) (use l4 in simp_all)
    then have "l \<le> l\<^sup>2" by (simp add: power2_eq_square)
    then show ?thesis using lll by linarith
  qed
  text \<open>The scale term.\<close>
  define V where "V = real (3 * mu + 1)"
  define Q where "Q = real (2 * bits n + 4)^2"
  define K where "K = real k"
  define F where "F = 3 * 2^44 * V * Q / K"
  have K0: "0 < K" using k1 unfolding K_def by simp
  have Fe: "(X + 3) * F * ll = 3 * 2^44 * ((X + 3) * V * Q * (ll / K))" unfolding F_def using K0 by (simp add: field_simps)
  have mum: "real mu \<le> real m" unfolding mu_def by simp
  have VM: "V \<le> 3 * M"
  proof -
    have "V = 3 * real mu + 1" unfolding V_def by simp
    then show ?thesis using mum mM2 by linarith
  qed
  have QL: "Q \<le> 49 / 4 * l\<^sup>2"
  proof -
    have a: "real (2 * bits n + 4) \<le> 7 / 2 * l" using bn l4 by simp
    have "Q \<le> (7 / 2 * l)\<^sup>2" unfolding Q_def by (rule power_mono[OF a]) simp
    also have "(7 / 2 * l)\<^sup>2 = 49 / 4 * l\<^sup>2" by (simp add: power2_eq_square)
    finally show ?thesis .
  qed
  have LK: "ll / K \<le> 2" using kk K0 unfolding K_def by (simp add: divide_le_eq)
  have A1: "(X + 3) * V * Q * (ll / K) \<le> (2 * X) * (3 * M) * (49 / 4 * l\<^sup>2) * 2"
    by (rule mono4) (use X4 VM QL LK ll0 K0 in \<open>simp_all add: V_def Q_def\<close>)
  have A2: "(2 * X) * (3 * M) * (49 / 4 * l\<^sup>2) * 2 = 147 * D" unfolding D_def by simp
  have A: "2740 * ((X + 3) * F * ll) \<le> 1208340 * 17592186044416 * D" using A1 A2 Fe by simp
  text \<open>The other terms.\<close>
  define R where "R = real (47 * mu + 61)"
  have RM: "R \<le> 61 * M"
  proof -
    have "R = 47 * real mu + 61" unfolding R_def by simp
    then show ?thesis using mum mM M32 by linarith
  qed
  have B: "(X + 3) * R * ll \<le> 366 * D"
  proof -
    have "(X + 3) * R * ll \<le> (2 * X) * (61 * M) * (3 * l\<^sup>2)" by (rule mono3) (use X4 RM ll_l2 ll0 in \<open>simp_all add: R_def\<close>)
    also have "\<dots> = 366 * D" unfolding D_def by simp
    finally show ?thesis .
  qed
  define S where "S = real (32 * n + 40 * m + 138 * mu + bits W + 170)"
  have S1: "S \<le> 32 * real n + 178 * real m + X + 171"
  proof -
    have "S = 32 * real n + 40 * real m + 138 * real mu + real (bits W) + 170" unfolding S_def by simp
    then show ?thesis using bW mum by linarith
  qed
  have S2: "S * ll \<le> 32 * (real n * ll) + 178 * (real m * ll) + X * ll + 171 * ll"
  proof -
    have "S * ll \<le> (32 * real n + 178 * real m + X + 171) * ll" by (rule mult_right_mono[OF S1 ll0])
    then show ?thesis by (simp add: algebra_simps)
  qed
  have nM: "real n * ll \<le> M" unfolding M_def by simp
  have llM: "ll \<le> M"
  proof -
    have "1 * ll \<le> real n * ll" by (rule mult_right_mono) (use np ll0 in simp_all)
    then show ?thesis using nM by simp
  qed
  have s1: "real n * ll \<le> D" using nM MD by linarith
  have s2: "real m * ll \<le> 3 * D"
  proof -
    have a: "real m * ll \<le> M * (3 * l\<^sup>2)" by (rule mult_mono) (use mM ll_l2 M32 ll0 in simp_all)
    have b: "M * (3 * l\<^sup>2) * 1 \<le> M * (3 * l\<^sup>2) * X" by (rule mult_left_mono) (use X4 M32 l2 in simp_all)
    have c: "M * (3 * l\<^sup>2) * X = 3 * D" unfolding D_def by simp
    show ?thesis using a b c by linarith
  qed
  have s3: "X * ll \<le> D"
  proof -
    have a: "X * ll \<le> X * M" by (rule mult_left_mono[OF llM]) (use X4 in simp)
    have b: "X * M * 1 \<le> X * M * l\<^sup>2" by (rule mult_left_mono) (use X4 M32 l2 in simp_all)
    have c: "X * M * l\<^sup>2 = D" unfolding D_def by simp
    show ?thesis using a b c by linarith
  qed
  have s4: "ll \<le> D" using llM MD by linarith
  have C: "S * ll \<le> 738 * D" using S2 s1 s2 s3 s4 by linarith
  define T where "T = real ((2 * mu + 1) * (14 * Discrete.log (mu + 2) + 32))"
  have T1: "T \<le> (2 * M) * (40 * l)"
  proof -
    have e: "T = real (2 * mu + 1) * (14 * real (Discrete.log (mu + 2)) + 32)" unfolding T_def by (simp only: of_nat_mult of_nat_add of_nat_numeral)
    have "real (2 * mu + 1) = 2 * real mu + 1" by simp
    then have a: "real (2 * mu + 1) \<le> 2 * M" using mum mM2 by linarith
    have b: "14 * real (Discrete.log (mu + 2)) + 32 \<le> 40 * l" using Dl l4 by linarith
    show ?thesis unfolding e by (rule mult_mono[OF a b]) (use M32 in simp_all)
  qed
  have E: "T * ll \<le> 240 * D"
  proof -
    have "T * ll \<le> ((2 * M) * (40 * l)) * (3 * l)" by (rule mult_mono[OF T1 lll]) (use M32 l4 ll0 in simp_all)
    also have "\<dots> = 240 * (M * l\<^sup>2)" by (simp add: power2_eq_square)
    also have "\<dots> \<le> 240 * D"
    proof -
      have "M * l\<^sup>2 * 1 \<le> M * l\<^sup>2 * X" by (rule mult_left_mono) (use X4 M32 l2 in simp_all)
      then show ?thesis unfolding D_def by simp
    qed
    finally show ?thesis .
  qed
  have split: "((X + 3) * (2740 * F + R) + S + T) * ll = 2740 * ((X + 3) * F * ll) + (X + 3) * R * ll + S * ll + T * ll"
    by (simp add: algebra_simps)
  have c66: "(2::real)^66 = 73786976294838206464" by simp
  have "((X + 3) * (2740 * F + R) + S + T) * ll \<le> 2^66 * D" unfolding split c66 using A B C E D0 by linarith
  then show ?thesis unfolding DD by (simp add: F_def V_def Q_def K_def k_def R_def S_def T_def mu_def X_def ll_def l_def)
qed


theorem public_below_duong:
  assumes n16: "16 \<le> n" and W1: "1 \<le> W"
  shows "public_bound n m W * log 2 (log 2 (real n)) \<le> 2^66 * duong_bound n m W"
proof -
  have ll0: "0 \<le> log 2 (log 2 (real n))" using duong_facts(1)[OF n16 W1] by linarith
  have n1: "1 \<le> n" using n16 by simp
  note E = public_bound_explicit[OF n1 W1, of m]
  show ?thesis using mult_right_mono[OF E ll0] explicit_below_duong[OF n16 W1, of m] by linarith
qed

text \<open>For every \<open>\<epsilon> > 0\<close>, beyond some \<open>n\<^sub>0\<close> the verified bound is at most \<open>\<epsilon>\<close> times Duong's bound,
  uniformly in \<open>m\<close> and \<open>W\<close>.\<close>

corollary public_little_o_duong:
  assumes e: "0 < \<epsilon>"
  shows "\<exists>n\<^sub>0. \<forall>n \<ge> n\<^sub>0. \<forall>m W. 1 \<le> W \<longrightarrow> public_bound n m W \<le> \<epsilon> * duong_bound n m W"
proof -
  obtain K :: nat where K: "2^66 / \<epsilon> \<le> real K" using real_arch_simple by blast
  show ?thesis
  proof (intro exI allI impI)
    fix n m W :: nat
    assume n0: "max 16 (2 ^ 2 ^ K) \<le> n" and W1: "1 \<le> W"
    have n16: "16 \<le> n" using n0 by simp
    have "(2::nat) ^ 2 ^ K \<le> n" using n0 by simp
    then have "real (2 ^ K) \<le> log 2 (real n)" by (rule le_log2_of_power)
    then have pk: "2 powr real K \<le> log 2 (real n)" by (simp add: powr_realpow)
    have "(2::nat) ^ 4 \<le> n" using n16 by simp
    then have "real 4 \<le> log 2 (real n)" by (rule le_log2_of_power)
    then have lp: "0 < log 2 (real n)" by simp
    have llK: "real K \<le> log 2 (log 2 (real n))" using le_log_iff[of 2 "log 2 (real n)" "real K"] pk lp by simp
    let ?P = "public_bound n m W" and ?D = "duong_bound n m W" and ?l = "log 2 (log 2 (real n))"
    have D0: "0 \<le> ?D" by (rule duong_facts(2)[OF n16 W1])
    have main: "?P * ?l \<le> 2^66 * ?D" by (rule public_below_duong[OF n16 W1])
    show "?P \<le> \<epsilon> * ?D"
    proof (cases "?P \<le> 0")
      case True
      have "0 \<le> \<epsilon> * ?D" using e D0 by simp
      then show ?thesis using True by linarith
    next
      case False
      have Kl: "2^66 / \<epsilon> \<le> ?l" using K llK by linarith
      have "?P * (2^66 / \<epsilon>) \<le> ?P * ?l" by (rule mult_left_mono[OF Kl]) (use False in simp)
      then have a: "?P * (2^66 / \<epsilon>) \<le> 2^66 * ?D" using main by linarith
      have b: "?P * (2^66 / \<epsilon>) = (?P / \<epsilon>) * 2^66" by simp
      have "(?P / \<epsilon>) * 2^66 \<le> ?D * 2^66" using a unfolding b by (simp only: mult.commute)
      then have "?P / \<epsilon> \<le> ?D" unfolding mult_le_cancel_right by simp
      then show ?thesis using e by (simp add: pos_divide_le_eq mult.commute)
    qed
  qed
qed

text \<open>The same comparison for the steps of \<open>rpublic\<close> on a valid input with \<open>m = |A|\<close> edges and
  weights at least \<open>-W\<close>, \<open>W = weight_bound A\<close>.\<close>

corollary rpublic_below_duong:
  assumes valid: "valid_unbounded_input n A s" and n16: "16 \<le> n"
  shows "real (ttime (rpublic n A s)) * log 2 (log 2 (real n)) \<le> 2^66 * duong_bound n (length A) (weight_bound A)"
proof -
  have W1: "1 \<le> weight_bound A" using weight_extent(1)[of A] by simp
  have ll0: "0 \<le> log 2 (log 2 (real n))" using duong_facts(1)[OF n16 W1] by linarith
  have "real (ttime (rpublic n A s)) * log 2 (log 2 (real n)) \<le> public_bound n (length A) (weight_bound A) * log 2 (log 2 (real n))"
    by (rule mult_right_mono[OF rpublic_correct(3)[OF valid] ll0])
  then show ?thesis using public_below_duong[OF n16 W1, of "length A"] by linarith
qed

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms public_below_duong public_little_o_duong rpublic_below_duong}) then ()
  else error "The comparison depends on an oracle"
\<close>

end
