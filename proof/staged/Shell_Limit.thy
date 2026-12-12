section \<open>How long the integer shell test can fail\<close>
theory Shell_Limit imports "Mikan_Math.Shell_Model" begin

text \<open>A phase starts at mass A, with parent mass T = A times 2^(2h).
  It doubles h times. Each doubling from a to 2a takes r = L/h equal
  integer steps. The next lemma checks both stopping tests at every step.\<close>

lemma slow_shell_step:
  fixes h r d i j A T L gain s :: nat
  assumes h: "4 \<le> h" and r: "0 < r" and d: "0 < d" and i: "i < h" and j: "j < r"
  defines "A \<equiv> r*d" and "T \<equiv> A*2^(2*h)" and "L \<equiv> r*h"
    and "gain \<equiv> 2^i*d" and "s \<equiv> (r+j)*gain"
  shows "fraction s (bits (T div s)-1) (24*L) < gain" "s+gain < (T+7) div 8"
proof -
  have g: "0 < gain" using d by (simp add: gain_def)
  have A: "0 < A" using r d by (simp add: A_def)
  have s: "0 < s" using r g by (simp add: s_def)
  have d_le: "d \<le> gain" by (simp add: gain_def)
  have "A \<le> s" unfolding A_def s_def by (rule mult_mono) (use d_le in auto)
  then have "T \<le> s*2^(2*h)" unfolding T_def by (rule mult_le_mono1)
  then have "T div s \<le> (s*2^(2*h)) div s" by (rule div_le_mono)
  then have quotient: "T div s \<le> 2^(2*h)" using s by simp
  have b: "bits (T div s)-1 \<le> 2*h"
  proof (cases "T div s = 0")
    case False
    then have "(2::nat)^(bits (T div s)-1) \<le> 2^(2*h)"
      using two_power_bits_le[of "T div s"] quotient by linarith
    then show ?thesis by simp
  qed simp
  have "Suc (r+j) \<le> 2*r" using j by arith
  then have "Suc (r+j)*gain \<le> (2*r)*gain" by (rule mult_le_mono1)
  then have top: "s+gain \<le> (2*r)*gain" by (simp add: s_def add.commute)
  have "s*(bits (T div s)-1) \<le> ((2*r)*gain)*(2*h)" by (rule mult_mono) (use top b in auto)
  also have "\<dots> < gain*(24*L)" using r h g by (simp add: L_def algebra_simps)
  finally show "fraction s (bits (T div s)-1) (24*L) < gain"
    using h r by (simp add: fraction_eq div_less_iff_less_mult L_def mult.commute)
  have p: "(2::nat)^(Suc i) \<le> 2^h" by (rule power_increasing) (use i in auto)
  have "(2*r)*gain = A*2^(Suc i)" by (simp add: A_def gain_def algebra_simps)
  then have small: "s+gain \<le> A*2^h" using top mult_le_mono2[OF p, of A] by linarith
  have p3: "(2::nat)^3 < 2^h" by (rule power_strict_increasing) (use h in auto)
  have "8*(s+gain) \<le> 8*(A*2^h)" by (rule mult_le_mono2[OF small])
  also have "\<dots> < (A*2^h)*2^h" using A p3 by simp
  also have "\<dots> = T" by (simp add: T_def mult_2 power_add mult.assoc)
  finally have "8*(s+gain) < T" .
  then show "s+gain < (T+7) div 8" by presburger
qed

text \<open>A run records consecutive unsuccessful shell tests, including
  the strict inequality for staying below the heavy threshold.\<close>

inductive shell_run :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
  for L T where
  empty: "shell_run L T a 0 a"
| snoc: "shell_run L T a k s \<Longrightarrow> fraction s (bits (T div s)-1) (24*L) < g
    \<Longrightarrow> s+g < (T+7) div 8 \<Longrightarrow> shell_run L T a (Suc k) (s+g)"

lemma shell_run_append:
  assumes first: "shell_run L T a k b" and second: "shell_run L T b t c"
  shows "shell_run L T a (k+t) c"
  using second first by (induction rule: shell_run.induct) (auto intro: shell_run.snoc)

lemma slow_shell_phase:
  fixes h r d :: nat
  assumes h: "4 \<le> h" and r: "0 < r" and d: "0 < d"
  shows "shell_run (r*h) (r*d*2^(2*h)) (r*d) (r*h) (r*d*2^h)"
proof -
  let ?T = "r*d*2^(2*h)"
  have block: "shell_run (r*h) ?T (r*(2^i*d)) j ((r+j)*(2^i*d))" if i: "i<h" and j: "j\<le>r" for i j
    using j
  proof (induction j)
    case 0 show ?case by (simp add: shell_run.empty)
  next
    case (Suc j)
    have prev: "shell_run (r*h) ?T (r*(2^i*d)) j ((r+j)*(2^i*d))" using Suc by simp
    note step = slow_shell_step[OF h r d i, of j]
    have "shell_run (r*h) ?T (r*(2^i*d)) (Suc j) ((r+j)*(2^i*d) + (2^i*d))"
      by (rule shell_run.snoc[OF prev]) (use Suc.prems step in auto)
    then show ?case by (simp add: add.commute)
  qed
  have phases: "shell_run (r*h) ?T (r*d) (i*r) (r*d*2^i)" if "i\<le>h" for i
    using that
  proof (induction i)
    case 0 show ?case by (simp add: shell_run.empty)
  next
    case (Suc i)
    have old: "shell_run (r*h) ?T (r*d) (i*r) (r*(2^i*d))"
      using Suc by (simp add: algebra_simps)
    have new: "shell_run (r*h) ?T (r*(2^i*d)) r ((r+r)*(2^i*d))"
      by (rule block) (use Suc.prems in auto)
    show ?case using shell_run_append[OF old new] by (simp add: mult_2 algebra_simps)
  qed
  show ?thesis using phases[of h] by (simp add: mult.commute)
qed

lemma slow_shell_phases:
  fixes q L A :: nat
  assumes L: "2^(q+2) dvd L" "0<L" and A: "L dvd A" "0<A"
  shows "shell_run L (A*2^(2^(q+2))) A (q*L) (A*2^(2^(q+2)-4))"
  using L A
proof (induction q arbitrary: L A)
  case 0 show ?case by (simp add: shell_run.empty)
next
  case (Suc q)
  let ?h = "(2::nat)^(q+2)"
  have h: "4 \<le> ?h" by (simp add: power_add)
  have dv: "?h dvd L" using Suc.prems(1) by (simp add: dvd_trans[of _ "2*?h" L])
  obtain r where l: "L = ?h*r" using dv by (elim dvdE)
  have r: "0<r" using l Suc.prems(2) by auto
  have "r dvd A" using l Suc.prems(3) by (meson dvd_triv_right dvd_trans)
  then obtain d where a: "A=r*d" by (elim dvdE)
  have d: "0<d" using a Suc.prems(4) by auto
  have first: "shell_run L (A*2^(2*?h)) A L (A*2^?h)"
    using slow_shell_phase[OF h r d] by (simp only: a l mult.commute)
  have suffix: "shell_run L ((A*2^?h)*2^?h) (A*2^?h) (q*L) ((A*2^?h)*2^(?h-4))"
    by (rule Suc.IH[OF dv Suc.prems(2)]) (use Suc.prems in auto)
  have total: "(A*2^?h)*2^?h=A*2^(2*?h)" by (simp add: mult_2 power_add mult.assoc)
  have ex: "?h+(?h-4) = 2*?h-4" using h by arith
  have finish: "(A*2^?h)*2^(?h-4)= A*2^(2*?h-4)" by (simp only: mult.assoc power_add[symmetric] ex)
  show ?case using shell_run_append[OF first suffix[unfolded total], unfolded finish]
    by (simp add: finish add.commute)
qed

text \<open>Writing L = 2^(q+3), the number of consecutive failed tests
  is qL = L (log2 L - 3), with T = 2^L exactly as in the upper bound.\<close>

theorem shell_mass_lower_bound:
  fixes q L :: nat
  assumes L: "L = 2^(q+3)"
  shows "\<exists>a z. 0<a \<and> a < (2^L+7) div 8 \<and> shell_run L (2^L) a (q*L) z"
proof -
  let ?h = "(2::nat)^(q+2)"
  let ?a = "(2::nat)^?h"
  have H: "L=2*?h" using L by (simp add: power_add)
  have e: "q+3 \<le> ?h" using less_exp[of "q+2"] by arith
  have dv: "L dvd ?a" unfolding L by (rule le_imp_power_dvd[OF e])
  have T: "?a*2^?h = 2^L" by (simp add: H mult_2 power_add)
  have run: "shell_run L (2^L) ?a (q*L) (?a*2^(?h-4))"
    using slow_shell_phases[of q L ?a] dv H T by auto
  have "?a*8 < ?a*?a"
  proof (rule mult_strict_left_mono)
    have "4 \<le> ?h" by (simp add: power_add)
    then have "3 < ?h" by arith
    then have "(2::nat)^3 < 2^?h" by (rule power_strict_increasing) simp
    then show "8 < ?a" by simp
  qed simp
  then have "?a < (2^L+7) div 8" unfolding T[symmetric] by presburger
  then show ?thesis using run by (intro exI[of _ ?a] exI[of _ "?a*2^(?h-4)"]) simp
qed

end
