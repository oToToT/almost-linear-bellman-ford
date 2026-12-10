section \<open>A sublinear number of wide blocks\<close>
theory Band_Block_Bound
  imports Band_Search
begin

text \<open>At high deficit a failed block multiplies the ball mass by a power of
  two. Counting each such failure as a single doubling loses a logarithm.
  The tail uses the original dyadic argument, starting at its actual deficit.\<close>

lemma band_tail:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and mono: "\<And>i. s i \<le> s (Suc i)"
    and pos: "0 < s (4*G*j)" and start: "T \<le> s (4*G*j) * 2^(2^e)"
    and fail: "\<And>k. j \<le> k \<Longrightarrow> k < j + (2^e - 1 + e*(12*L div G)) \<Longrightarrow> \<not> dy_block L T G s k"
  shows "T \<le> 2 * s (4*G*(j + (2^e - 1 + e*(12*L div G))))"
  using pos start fail
proof (induction e arbitrary: j)
  case 0 then show ?case by simp
next
  case (Suc e)
  let ?h = "(2::nat)^e"
  let ?u = "12*L div G"
  let ?j = "j + (?h + ?u)"
  have hp: "0 < ?h" by simp
  have eq: "j + (2^(Suc e) - 1 + Suc e * ?u) = ?j + (?h - 1 + e * ?u)"
    using hp by (simp add: algebra_simps; arith)
  have mid: "T \<le> s (4*G*?j) * 2^?h"
  proof (rule block_phase[where s=s, OF _ G _ mono _ _ order_refl])
    show "1 \<le> L" using L by simp
    show "1 \<le> ?h" by simp
    show "1 \<le> s (4*G*j)" using Suc.prems(1) by simp
    show "T \<le> s (4*G*j) * 2^(2*?h)" using Suc.prems(2) by simp
    fix k assume bounds: "j \<le> k" "k < ?j"
    show "\<not> dy_block L T G s k" by (rule Suc.prems(3)) (use eq bounds in linarith)+
  qed
  have "s (4*G*j) \<le> s (4*G*?j)" by (intro seq_mono[where s=s, OF mono] mult_le_mono2) simp
  then have p: "0 < s (4*G*?j)" using Suc.prems(1) by simp
  show ?case unfolding eq
  proof (rule Suc.IH[OF p mid])
    fix k assume bounds: "?j \<le> k" "k < ?j + (?h - 1 + e * ?u)"
    show "\<not> dy_block L T G s k" by (rule Suc.prems(3)) (use eq bounds in linarith)+
  qed
qed

lemma band_high_deficit:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and mono: "\<And>i. s i \<le> s (Suc i)"
    and pos: "0 < s 0" and T: "T \<le> 2^L"
    and jump: "2^b * (12*L) \<le> (2^e)*G" and steps: "L \<le> b*q"
    and fail: "\<And>k. k < q \<Longrightarrow> \<not> dy_block L T G s k"
  shows "T \<le> s (4*G*q) * 2^(2^e)"
proof (rule ccontr)
  assume bad: "\<not> T \<le> s (4*G*q) * 2^(2^e)"
  let ?c = "\<lambda>k. s (4*G*k)"
  have cm: "?c i \<le> ?c j" if "i \<le> j" for i j
    by (intro seq_mono[where s=s, OF mono] mult_le_mono2 that)
  have step: "?c k * 2^b \<le> ?c (Suc k)" if k: "k < q" for k
  proof -
    have ep: "0 < ?c (Suc k)" using cm[of 0 "Suc k"] pos by simp
    have last: "?c (Suc k) * 2^(2^e) \<le> ?c q * 2^(2^e)"
      by (intro mult_le_mono1 cm) (use k in simp)
    have d: "2^e \<le> deficit T (?c (Suc k))" by (rule deficit_ge[OF ep]) (use last bad in linarith)
    have "?c k * 2^b * (12*L) \<le> ?c k * (deficit T (?c (Suc k)) * G)"
      using mult_le_mono2[OF order_trans[OF jump mult_le_mono1[OF d]], of "?c k"] by (simp only: mult.assoc)
    also have "\<dots> < (?c (Suc k) - ?c k) * (12*L)"
      using fail[OF k] L by (simp add: dy_block_def not_le div_less_iff_less_mult)
    finally have "?c k * 2^b < ?c (Suc k) - ?c k" using L by simp
    then show ?thesis by arith
  qed
  have grow: "(2::nat)^(b*i) \<le> ?c i" if "i \<le> q" for i
    using that
  proof (induction i)
    case 0 then show ?case using pos by simp
  next
    case (Suc i)
    have "(2::nat)^(b*i) * 2^b \<le> ?c i * 2^b"
      by (intro mult_le_mono1 Suc.IH) (use Suc.prems in simp)
    also have "\<dots> \<le> ?c (Suc i)" by (rule step) (use Suc.prems in simp)
    finally show ?case by (simp add: power_add mult.commute)
  qed
  have "(2::nat)^L \<le> 2^(b*q)" by (rule power_increasing[OF steps]) simp
  then have "T \<le> ?c q" using T grow[of q] by arith
  moreover have "?c q * 1 \<le> ?c q * 2^(2^e)" by (rule mult_le_mono2) simp
  ultimately show False using bad by linarith
qed

definition band_blocks :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "band_blocks L G b e = Suc (L div b) + 2^e + e*(12*L div G)"

theorem band_block_found:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and b: "0 < b" and T: "T \<le> 2^L"
    and pos: "0 < s 0" and mono: "\<And>i. s i \<le> s (Suc i)"
    and jump: "2^b * (12*L) \<le> (2^e)*G"
  shows "\<exists>k<band_blocks L G b e. dy_block L T G s k \<or> (T+7) div 8 \<le> s (4*G*Suc k)"
proof (rule ccontr)
  let ?q = "Suc (L div b)"
  let ?p = "?q + (2^e - 1 + e*(12*L div G))"
  assume no: "\<not> (\<exists>k<band_blocks L G b e. dy_block L T G s k \<or> (T+7) div 8 \<le> s (4*G*Suc k))"
  have p: "?p < band_blocks L G b e" unfolding band_blocks_def using zero_less_power[of "2::nat" e] by arith
  have steps: "L \<le> b*?q" using dividend_less_times_div[OF b, of L] by simp
  have mid: "T \<le> s (4*G*?q) * 2^(2^e)"
    by (rule band_high_deficit[OF L G mono pos T jump steps]) (use no p in auto)
  have "s 0 \<le> s (4*G*?q)" by (rule seq_mono[where s=s, OF mono]) simp
  then have positive: "0 < s (4*G*?q)" using pos by simp
  have "T \<le> 2*s (4*G*?p)" by (rule band_tail[OF L G mono positive mid]) (use no p in auto)
  moreover have "s (4*G*?p) \<le> s (4*G*Suc ?p)" by (rule seq_mono[where s=s, OF mono]) simp
  moreover have "\<not> (T+7) div 8 \<le> s (4*G*Suc ?p)" using no p by blast
  ultimately show False by presburger
qed

subsection \<open>Deterministic selection\<close>

datatype band_choice = Heavy_Block nat | Light_Cut nat nat

definition band_cut_test where
  "band_cut_test L T G s i \<longleftrightarrow> dy_shell L T s i \<and>
    s (i+G) - s (i-G) \<le> s i * (deficit T (s i) * G) div (12*L)"

definition choose_band where
  "choose_band L T G s n = Option.bind
     (List.find (\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k) [0..<n])
     (\<lambda>k. if (T+7) div 8 \<le> s (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k)
         (List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G]))"

theorem choose_band_total:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "0 < L" and G: "0 < G" and b: "0 < b" and T: "T \<le> 2^L"
    and pos: "0 < s 0" and mono: "\<And>i. s i \<le> s (Suc i)"
    and jump: "2^b * (12*L) \<le> (2^e)*G"
  defines "n \<equiv> band_blocks L G b e"
  shows "\<exists>z. choose_band L T G s n = Some z \<and> (case z of
      Heavy_Block k \<Rightarrow> k<n \<and> (T+7) div 8 \<le> s (4*G*Suc k)
    | Light_Cut k i \<Rightarrow> k<n \<and> s (4*G*Suc k) < (T+7) div 8 \<and>
        4*G*k+G \<le> i \<and> i < 4*G*k+3*G \<and> band_cut_test L T G s i)"
proof -
  let ?heavy = "\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k)"
  let ?test = "\<lambda>k. ?heavy k \<or> dy_block L T G s k"
  have "\<exists>k<n. ?test k" unfolding n_def
    using band_block_found[OF L G b T pos mono jump] by blast
  then obtain k where found: "List.find ?test [0..<n] = Some k"
    by (cases "List.find ?test [0..<n]") (auto simp: find_None_iff)
  have ok: "k<n" "?test k" using found by (auto dest: find_Some_iff[THEN iffD1])
  show ?thesis
  proof (cases "?heavy k")
    case True
    then show ?thesis using found ok(1) by (simp add: choose_band_def)
  next
    case False
    then have light: "dy_block L T G s k" using ok by simp
    let ?xs = "[4*G*k+G..<4*G*k+3*G]"
    have "\<exists>i\<in>set ?xs. band_cut_test L T G s i"
      using dy_block_shell[OF G L pos mono light] unfolding band_cut_test_def by auto
    then obtain i where cut: "List.find (band_cut_test L T G s) ?xs = Some i"
      by (cases "List.find (band_cut_test L T G s) ?xs") (auto simp: find_None_iff)
    have "i \<in> set ?xs" "band_cut_test L T G s i"
      using cut by (auto dest: find_Some_iff[THEN iffD1])
    then show ?thesis using found ok(1) cut False by (simp add: choose_band_def)
  qed
qed

subsection \<open>Choosing the block size\<close>

lemma band_count_price:
  fixes L G b e :: nat
  assumes "b \<le> L" "b * 2^e \<le> L" "b * e \<le> 7*G"
  shows "b * band_blocks L G b e \<le> 87*L"
proof -
  let ?u = "12*L div G"
  have "b*e*?u \<le> 7*G*?u" by (rule mult_le_mono1[OF assms(3)])
  also have "\<dots> \<le> 7*(12*L)"
  proof -
    have "G*?u \<le> 12*L" by simp
    then show ?thesis by (simp only: mult.assoc; rule mult_le_mono2)
  qed
  finally have tail: "b*e*?u \<le> 84*L" by simp
  have head: "b*(L div b) \<le> L" by simp
  show ?thesis unfolding band_blocks_def using assms(1,2) tail head
    by (simp only: distrib_left mult_Suc_right mult.assoc[symmetric]; linarith)
qed

lemma band_parameter_bounds:
  fixes b :: nat
  assumes x_def: "x = (2::nat)^b" and L_def: "L = x^8" and G_def: "G = 16*x^2" and e_def: "e = 7*b"
  shows "2^b * (12*L) \<le> 2^e * G"
    "b * band_blocks L G b e \<le> 87*L"
    "G^2 \<le> 256*L" "b*G*x^4 \<le> 16*L"
proof -
  have bx: "b \<le> x" unfolding x_def by (rule less_imp_le[OF less_exp])
  have xp: "1 \<le> x" by (simp add: x_def)
  have seven: "(2::nat)^e = x^7"
    unfolding e_def x_def by (simp add: power_mult mult.commute)
  have inc: "x^i \<le> x^j" if "i \<le> j" for i j
    by (rule power_increasing[OF that xp])
  have prod: "x*x^7 = L" unfolding L_def by (simp add: power_eq_if)
  have small: "x \<le> L" using inc[of 1 8] by (simp add: L_def)
  show "2^b * (12*L) \<le> 2^e * G" unfolding seven G_def L_def x_def[symmetric]
    by (simp add: power_eq_if algebra_simps)
  show "b * band_blocks L G b e \<le> 87*L"
  proof (rule band_count_price)
    show "b \<le> L" by (rule order_trans[OF bx small])
    show "b*2^e \<le> L" unfolding seven prod[symmetric] by (rule mult_le_mono1[OF bx])
    have "b*b \<le> x*x" by (rule mult_le_mono[OF bx bx])
    then show "b*e \<le> 7*G" by (simp add: e_def G_def power2_eq_square algebra_simps)
  qed
  show "G^2 \<le> 256*L" using inc[of 4 8] unfolding G_def L_def by (simp add: power_mult_distrib power_mult[symmetric])
  have "b*G*x^4 \<le> x*G*x^4" by (intro mult_le_mono1 bx)
  also have "\<dots> = 16*x^7" unfolding G_def by (simp add: power_eq_if algebra_simps)
  also have "\<dots> \<le> 16*L" unfolding L_def by (rule mult_le_mono2[OF inc]) simp
  finally show "b*G*x^4 \<le> 16*L" .
qed

subsection \<open>A matching obstruction for the wide-band test\<close>

definition staircase_mass :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "staircase_mass L G p i = 2 ^ min L (p * (i div G))"

lemma staircase_mono:
  "i \<le> j \<Longrightarrow> staircase_mass L G p i \<le> staircase_mass L G p j"
  unfolding staircase_mass_def by (intro power_increasing min.mono mult_le_mono2 div_le_mono) simp_all

lemma staircase_range: "0 < staircase_mass L G p i \<and> staircase_mass L G p i \<le> 2^L"
  unfolding staircase_mass_def by (simp add: power_increasing)

theorem band_window_obstruction:
  fixes L G p i :: nat
  assumes L: "0 < L" and G: "0 < G" and jump: "Suc G \<le> 2^p"
    and room: "p * Suc (i div G) + 4 \<le> L"
  defines "s \<equiv> staircase_mass L G p"
  shows "8 * s (i+G) < 2^L"
    "s i * (deficit (2^L) (s i) * G) div (12*L) < s (i+G) - s (i-G)"
proof -
  let ?a = "p * (i div G)"
  have le: "?a \<le> L" "?a+p \<le> L" "?a+p+4 \<le> L" using room by simp_all
  have u: "s i = 2^?a" by (simp add: s_def staircase_mass_def le)
  have v: "s (i+G) = 2^(?a+p)" using G le by (simp add: s_def staircase_mass_def add_ac)
  have "8 * s (i+G) < 16 * s (i+G)" by (simp add: v)
  also have "\<dots> = 2^(?a+p+4)" unfolding v by (simp only: power_add[of _ _ 4]) simp
  also have "\<dots> \<le> 2^L" by (rule power_increasing[OF le(3)]) simp
  finally show "8 * s (i+G) < 2^L" .
  have pos: "0 < s i" by (simp add: u)
  have "deficit (2^L) (s i) \<le> deficit (2^L) 1"
    by (rule deficit_antimono) (use pos in simp_all)
  also have "\<dots> \<le> L"
  proof -
    have "(2::nat)^(bits (2^L)-1) \<le> 2^L" by (rule two_power_bits_le) simp
    then show ?thesis by (simp add: deficit_def power_le_imp_le_exp)
  qed
  finally have de: "deficit (2^L) (s i) \<le> L" .
  have "s i * (deficit (2^L) (s i) * G) \<le> s i * (L*G)"
    by (intro mult_le_mono2 mult_le_mono1 de)
  also have "\<dots> < (s i * G) * (12*L)" using L G pos by (simp add: mult_ac)
  finally have small: "s i * (deficit (2^L) (s i) * G) div (12*L) < s i*G"
    using L by (simp add: div_less_iff_less_mult)
  have "s i * Suc G \<le> s i * 2^p" by (rule mult_le_mono2[OF jump])
  then have grow: "s i * G + s i \<le> s (i+G)" unfolding v u by (simp add: power_add add_ac mult.commute)
  have "s (i-G) \<le> s i" unfolding s_def by (rule staircase_mono) simp
  then show "s i * (deficit (2^L) (s i) * G) div (12*L) < s (i+G) - s (i-G)"
    using small grow by arith
qed

corollary choose_band_exhausts:
  fixes L G p n :: nat
  assumes L: "0 < L" and G: "0 < G" and jump: "Suc G \<le> 2^p"
    and room: "p * (4*n) + 4 \<le> L"
  shows "choose_band L (2^L) G (staircase_mass L G p) n = None"
proof -
  let ?s = "staircase_mass L G p"
  let ?test = "\<lambda>k. (2^L+7) div 8 \<le> ?s (4*G*Suc k) \<or> dy_block L (2^L) G ?s k"
  have fits: "p * Suc (i div G) + 4 \<le> L" if "i < 4*G*n" for i
  proof -
    have "i div G < 4*n" using that G by (simp add: div_less_iff_less_mult mult_ac)
    then have "p * Suc (i div G) \<le> p*(4*n)" by (intro mult_le_mono2) simp
    then show ?thesis using room by arith
  qed
  have bad: "\<not> ?test k" if k: "k<n" for k
  proof -
    let ?i = "(4*k+3)*G"
    have cmp: "4*k+3 < 4*n" using k by arith
    have ilt: "?i < 4*G*n" using mult_strict_right_mono[OF cmp G] by (simp add: mult_ac)
    have end_eq: "?i+G = 4*G*Suc k" by (simp add: algebra_simps)
    have "8 * ?s (4*G*Suc k) < 2^L"
      using band_window_obstruction(1)[OF L G jump fits[OF ilt]] by (simp only: end_eq)
    then have small: "\<not> (2^L+7) div 8 \<le> ?s (4*G*Suc k)" by presburger
    have "\<not> dy_block L (2^L) G ?s k"
    proof
      assume blk: "dy_block L (2^L) G ?s k"
      have mono: "\<And>i. ?s i \<le> ?s (Suc i)" by (rule staircase_mono[where L=L and G=G and p=p]) simp
      have start: "0 < ?s 0" by (simp add: staircase_mass_def)
      obtain i where i: "i < 4*G*k+3*G"
        "?s (i+G)-?s (i-G) \<le> ?s i * (deficit (2^L) (?s i)*G) div (12*L)"
        using dy_block_shell[where s="?s" and T="2^L" and k=k, OF G L start mono blk]
        by (elim exE conjE) (rule that; assumption)
      have "i < 4*G*n" using i(1) ilt by (simp add: algebra_simps)
      then show False using band_window_obstruction(2)[OF L G jump fits, of i] i(2) by simp
    qed
    then show ?thesis using small by blast
  qed
  have "List.find ?test [0..<n] = None" using bad by (simp add: find_None_iff)
  then show ?thesis unfolding choose_band_def by simp
qed

end
