section \<open>Shell tests on blocks\<close>
theory Band_Search
  imports "Mikan_Math.Shell_Model"
begin

text \<open>
  A band reaches \<open>G\<close> shells to either side of a cut. Its mass has to be small too, not only
  the mass of the one shell that becomes the pad. The search therefore tests blocks of \<open>4G\<close>
  consecutive shells first. A block is light when it adds at most \<open>2G\<close> times what a single
  shell may add. Then one of its \<open>2G\<close> middle shells is light by counting, and the band of
  that shell lies inside the block. A block that fails multiplies the mass by more than a
  failed shell does, so the number of shells searched grows only by a constant factor.

  All lemmas are about a monotone sequence \<open>s\<close>. Index \<open>i\<close> is the ball of radius number \<open>i\<close>.
\<close>

lemma seq_mono:
  fixes s :: "nat \<Rightarrow> nat"
  assumes "\<And>i. s i \<le> s (Suc i)" "i \<le> j"
  shows "s i \<le> s j"
  using assms by (rule lift_Suc_mono_le)

lemma bits_mono: "x \<le> y \<Longrightarrow> bits x \<le> bits y"
proof (rule ccontr)
  assume le: "x \<le> y" and "\<not> bits x \<le> bits y"
  then have step: "bits y \<le> bits x - 1" by arith
  have pos: "0 < x" using \<open>\<not> bits x \<le> bits y\<close> by (cases "x = 0") auto
  have "(2::nat) ^ bits y \<le> 2 ^ (bits x - 1)" by (intro power_increasing step) simp
  also have "\<dots> \<le> x" by (rule two_power_bits_le[OF pos])
  finally show False using less_two_power_bits[of y] le by arith
qed

subsection \<open>A light block has a light shell in its middle\<close>

lemma middle_shell:
  fixes s :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>i. s i \<le> s (Suc i)"
    and block: "s (a + 4*G) - s a < 2*G*Suc q"
  shows "\<exists>i. a + G \<le> i \<and> i < a + 3*G \<and> s (Suc i) - s i \<le> q"
proof (rule ccontr)
  assume no: "\<not> (\<exists>i. a + G \<le> i \<and> i < a + 3*G \<and> s (Suc i) - s i \<le> q)"
  have grow: "s (a + G) + l * Suc q \<le> s (a + G + l)" if "l \<le> 2*G" for l
    using that
  proof (induction l)
    case 0 then show ?case by simp
  next
    case (Suc l)
    have "\<not> s (Suc (a + G + l)) - s (a + G + l) \<le> q" using no Suc.prems by auto
    then have "s (a + G + l) + Suc q \<le> s (Suc (a + G + l))" by arith
    moreover have "s (a + G) + l * Suc q \<le> s (a + G + l)" using Suc by simp
    ultimately show ?case by simp
  qed
  have "s (a + G) + 2*G*Suc q \<le> s (a + G + 2*G)" using grow[of "2*G"] by simp
  moreover have "s (a + G + 2*G) \<le> s (a + 4*G)" by (rule seq_mono[where s = s, OF mono]) simp
  moreover have "s a \<le> s (a + G)" by (rule seq_mono[where s = s, OF mono]) simp
  ultimately show False using block by linarith
qed

lemma band_in_block:
  fixes s :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>i. s i \<le> s (Suc i)" and i: "a + G \<le> i" "i < a + 3*G"
  shows "s (i + G) - s (i - G) \<le> s (a + 4*G) - s a"
proof -
  have "s (i + G) \<le> s (a + 4*G)" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
  moreover have "s a \<le> s (i - G)" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
  ultimately show ?thesis by arith
qed

text \<open>The allowance of a block of \<open>4G\<close> shells is below \<open>2G\<close> allowances of one shell plus \<open>2G\<close>.\<close>

lemma block_allowance:
  fixes x :: nat
  assumes D: "0 < D" and G: "0 < G"
  shows "x * G div D < 2*G*Suc (x div (2*D))"
proof -
  let ?S = "Suc (x div (2*D))"
  have a: "x < (2*D) * ?S" using D by (simp add: dividend_less_times_div)
  have "x*G < ((2*D) * ?S)*G" by (rule mult_less_mono1[OF a G])
  also have "\<dots> = (2*G*?S)*D" by (simp only: mult_ac)
  finally show ?thesis by (subst div_less_iff_less_mult[OF D])
qed

subsection \<open>A peeling stage\<close>

text \<open>
  The pad of a stage with deficit \<open>t\<close> may add \<open>s t / (48 L)\<close>. A block may add
  \<open>s t G / (24 L)\<close>. As long as \<open>G (t + 1) \<le> 2 L\<close>, a light block occurs within \<open>200 L\<close>
  shells.
\<close>

definition stage_shell :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool" where
  "stage_shell L t s i \<longleftrightarrow> s (Suc i) - s i \<le> s i * t div (48*L)"

definition stage_block :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool" where
  "stage_block L t G s k \<longleftrightarrow> s (4*G*Suc k) - s (4*G*k) \<le> s (4*G*k) * (t*G) div (24*L)"

definition stage_blocks :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "stage_blocks L t G = Suc t * Suc (24*L div (t*G))"

definition stage_pick :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat option" where
  "stage_pick L t G s = (case List.find (stage_block L t G s) [0..<stage_blocks L t G] of
     None \<Rightarrow> None
   | Some k \<Rightarrow> List.find (stage_shell L t s) [4*G*k + G..<4*G*k + 3*G])"

lemma stage_block_found:
  fixes M L t G :: nat and s :: "nat \<Rightarrow> nat"
  assumes t: "0 < t" and G: "0 < G" and L: "0 < L" and start: "0 < s 0" "M \<le> 2^t * s 0"
    and mono: "\<And>i. s i \<le> s (Suc i)" and bound: "\<And>i. s i \<le> M"
  shows "\<exists>k<stage_blocks L t G. stage_block L t G s k"
proof (rule ccontr)
  assume no: "\<not> (\<exists>k<stage_blocks L t G. stage_block L t G s k)"
  let ?m = "Suc (24*L div (t*G))"
  let ?c = "\<lambda>k. s (4*G*k)"
  define K where "K = Suc t * ?m"
  have tG: "0 < t*G" using t G by simp
  have den: "24*L < ?m*(t*G)" using div_less_iff_less_mult[of "t*G" "24*L" ?m] tG by simp
  have step: "?c k + (?c k + ?m - 1) div ?m \<le> ?c (Suc k)" if k: "k < K" for k
  proof -
    let ?g = "?c (Suc k) - ?c k"
    have "\<not> stage_block L t G s k" using no k by (simp add: stage_blocks_def K_def)
    then have "?c k * (t*G) div (24*L) < ?g" by (simp add: stage_block_def)
    then have "?c k * (t*G) < ?g * (24*L)" using L by (simp add: div_less_iff_less_mult)
    also have "\<dots> \<le> ?g * (?m*(t*G))" by (rule mult_le_mono2[OF less_imp_le[OF den]])
    finally have "?c k * (t*G) < (?g * ?m) * (t*G)" by (simp only: mult.assoc)
    then have "?c k < ?g * ?m" by (rule mult_less_cancel2[THEN iffD1, THEN conjunct2])
    then have "?c k + ?m - 1 < Suc ?g * ?m" by simp
    then have "(?c k + ?m - 1) div ?m \<le> ?g" by (simp flip: less_Suc_eq_le add: div_less_iff_less_mult)
    moreover have "?c k \<le> ?c (Suc k)" by (rule seq_mono[where s = s, OF mono]) simp
    ultimately show ?thesis by linarith
  qed
  have exact: "K div ?m = Suc t" unfolding K_def by (rule nonzero_mult_div_cancel_right) simp
  have "2^(K div ?m) * ?c 0 \<le> ?c K"
    by (rule shells.doubling[where k = K and m = "?m" and s = ?c, OF _ step]) simp_all
  then have "2 * (2^t * s 0) \<le> s (4*G*K)" unfolding exact by simp
  moreover have "s (4*G*K) \<le> M" by (rule bound)
  ultimately have "2 * (2^t * s 0) \<le> 2^t * s 0" using start(2) by linarith
  then show False using start(1) by simp
qed

text \<open>The pick returns a core whose pad is light and whose band holds at most the block.\<close>

theorem stage_pick_spec:
  fixes M L t G :: nat and s :: "nat \<Rightarrow> nat"
  assumes t: "0 < t" and G: "0 < G" and L: "0 < L" and start: "0 < s 0" "M \<le> 2^t * s 0"
    and mono: "\<And>i. s i \<le> s (Suc i)" and bound: "\<And>i. s i \<le> M"
  shows "\<exists>i. stage_pick L t G s = Some i \<and> G \<le> i \<and> i + G < 4*G*stage_blocks L t G
     \<and> s (Suc i) - s i \<le> s i * t div (48*L)
     \<and> s (i + G) - s (i - G) \<le> s i * (t*G) div (24*L)"
proof -
  obtain k where k: "List.find (stage_block L t G s) [0..<stage_blocks L t G] = Some k"
    using stage_block_found[where s = s, OF t G L start mono bound]
    by (cases "List.find (stage_block L t G s) [0..<stage_blocks L t G]") (auto simp: find_None_iff)
  have kb: "k < stage_blocks L t G" and light: "stage_block L t G s k"
    using k by (auto dest: find_Some_iff[THEN iffD1])
  let ?a = "4*G*k"
  let ?q = "s ?a * t div (48*L)"
  have eq: "4*G*Suc k = ?a + 4*G" by simp
  have blk: "s (?a + 4*G) - s ?a \<le> s ?a * (t*G) div (24*L)"
    using light unfolding stage_block_def eq .
  have "s ?a * t * G div (24*L) < 2*G*Suc (s ?a * t div (2*(24*L)))"
    by (rule block_allowance) (use L G in simp_all)
  then have small: "s (?a + 4*G) - s ?a < 2*G*Suc ?q" using blk by (simp add: mult.assoc)
  have ex: "\<exists>i. ?a + G \<le> i \<and> i < ?a + 3*G \<and> stage_shell L t s i"
  proof -
    obtain i where i: "?a + G \<le> i" "i < ?a + 3*G" "s (Suc i) - s i \<le> ?q"
      using middle_shell[where s = s, OF mono small] by blast
    have "s ?a \<le> s i" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
    then have "?q \<le> s i * t div (48*L)" by (intro div_le_mono mult_le_mono1)
    then show ?thesis using i unfolding stage_shell_def by (intro exI[of _ i]) simp
  qed
  then obtain i where pick: "List.find (stage_shell L t s) [?a + G..<?a + 3*G] = Some i"
    by (cases "List.find (stage_shell L t s) [?a + G..<?a + 3*G]") (auto simp: find_None_iff)
  have i: "?a + G \<le> i" "i < ?a + 3*G" and shell: "stage_shell L t s i"
    using pick by (auto dest: find_Some_iff[THEN iffD1])
  have res: "stage_pick L t G s = Some i" unfolding stage_pick_def k using pick by simp
  have si: "s ?a \<le> s i" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
  have "s (i + G) - s (i - G) \<le> s (?a + 4*G) - s ?a" by (rule band_in_block[where s = s, OF mono i])
  also have "\<dots> \<le> s ?a * (t*G) div (24*L)" by (rule blk)
  also have "\<dots> \<le> s i * (t*G) div (24*L)" by (intro div_le_mono mult_le_mono1 si)
  finally have band: "s (i + G) - s (i - G) \<le> s i * (t*G) div (24*L)" .
  have "Suc k \<le> stage_blocks L t G" using kb by simp
  then have "4*G*Suc k \<le> 4*G*stage_blocks L t G" by (rule mult_le_mono2)
  then have room: "i + G < 4*G*stage_blocks L t G" using i by simp
  show ?thesis using res i room shell band unfolding stage_shell_def by (intro exI[of _ i]) simp
qed

text \<open>For \<open>G (t + 1) \<le> 2 L\<close> the blocks fit into \<open>200 L\<close> shells.\<close>

lemma stage_blocks_room:
  assumes t: "0 < t" and G: "0 < G" and fit: "G * Suc t \<le> 2*L"
  shows "4*G*stage_blocks L t G \<le> 200*L"
proof -
  let ?e = "24*L div (t*G)"
  have "?e * (t*G) \<le> 24*L" by simp
  then have a: "G * (t * ?e) \<le> 24*L" by (simp add: mult_ac)
  have "Suc t \<le> 2*t" using t by simp
  then have "G * (Suc t * ?e) \<le> G * ((2*t) * ?e)" by (intro mult_le_mono2 mult_le_mono1)
  also have "\<dots> = 2 * (G * (t * ?e))" by (simp add: mult_ac)
  also have "\<dots> \<le> 48*L" using a by simp
  finally have b: "G * (Suc t * ?e) \<le> 48*L" .
  have "4*G*stage_blocks L t G = 4*(G*Suc t) + 4*(G*(Suc t * ?e))"
    by (simp add: stage_blocks_def algebra_simps)
  also have "\<dots> \<le> 4*(2*L) + 4*(48*L)" by (intro add_mono mult_le_mono2 fit b)
  finally show ?thesis by simp
qed

subsection \<open>The search with dyadic deficits\<close>

text \<open>
  In the residual the allowance of a shell at mass \<open>s\<close> is \<open>s \<delta> / (24 L)\<close> with the deficit
  \<open>\<delta> = bits (T div s) - 1\<close>. A block uses the deficit at its end, the smallest in the block,
  and may add \<open>s \<delta> G / (12 L)\<close>. The search stops at the first block that is light or
  whose end is heavy.
\<close>

definition deficit :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "deficit T x = bits (T div x) - 1"

definition dy_shell :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool" where
  "dy_shell L T s i \<longleftrightarrow> s (Suc i) - s i \<le> s i * deficit T (s i) div (24*L)"

definition dy_block :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool" where
  "dy_block L T G s k \<longleftrightarrow>
     s (4*G*Suc k) - s (4*G*k) \<le> s (4*G*k) * (deficit T (s (4*G*Suc k)) * G) div (12*L)"

lemma deficit_antimono: "0 < x \<Longrightarrow> x \<le> y \<Longrightarrow> deficit T y \<le> deficit T x"
  unfolding deficit_def by (intro diff_le_mono bits_mono div_le_mono2) simp_all

lemma deficit_ge:
  assumes "0 < x" "x * 2^h \<le> T"
  shows "h \<le> deficit T x"
proof -
  have "2^h \<le> T div x" using assms by (simp add: less_eq_div_iff_mult_less_eq mult.commute)
  then have "(2::nat)^h < 2^bits (T div x)" using less_two_power_bits[of "T div x"] by arith
  then show ?thesis unfolding deficit_def by (simp add: power_strict_increasing_iff)
qed

text \<open>A light block: a light shell in the middle, with a light band.\<close>

lemma dy_block_shell:
  fixes s :: "nat \<Rightarrow> nat"
  assumes G: "0 < G" and L: "0 < L" and pos: "0 < s 0" and mono: "\<And>i. s i \<le> s (Suc i)"
    and light: "dy_block L T G s k"
  shows "\<exists>i. 4*G*k + G \<le> i \<and> i < 4*G*k + 3*G \<and> dy_shell L T s i
     \<and> s (i + G) - s (i - G) \<le> s i * (deficit T (s i) * G) div (12*L)"
proof -
  let ?a = "4*G*k"
  let ?e = "deficit T (s (?a + 4*G))"
  let ?q = "s ?a * ?e div (24*L)"
  have eq: "4*G*Suc k = ?a + 4*G" by simp
  have blk: "s (?a + 4*G) - s ?a \<le> s ?a * (?e*G) div (12*L)"
    using light unfolding dy_block_def eq .
  have "s ?a * ?e * G div (12*L) < 2*G*Suc (s ?a * ?e div (2*(12*L)))"
    by (rule block_allowance) (use L G in simp_all)
  then have small: "s (?a + 4*G) - s ?a < 2*G*Suc ?q" using blk by (simp add: mult.assoc)
  obtain i where i: "?a + G \<le> i" "i < ?a + 3*G" "s (Suc i) - s i \<le> ?q"
    using middle_shell[where s = s, OF mono small] by blast
  have si: "s ?a \<le> s i" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
  have ie: "s i \<le> s (?a + 4*G)" by (rule seq_mono[where s = s, OF mono]) (use i in simp)
  have ipos: "0 < s i" using pos seq_mono[where s = s and i = 0 and j = i, OF mono] by simp
  have de: "?e \<le> deficit T (s i)" by (rule deficit_antimono[OF ipos ie])
  have "?q \<le> s i * deficit T (s i) div (24*L)" by (intro div_le_mono mult_le_mono si de)
  then have shell: "dy_shell L T s i" using i(3) unfolding dy_shell_def by simp
  have "s (i + G) - s (i - G) \<le> s (?a + 4*G) - s ?a" by (rule band_in_block[where s = s, OF mono i(1,2)])
  also have "\<dots> \<le> s ?a * (?e*G) div (12*L)" by (rule blk)
  also have "\<dots> \<le> s i * (deficit T (s i) * G) div (12*L)"
    by (intro div_le_mono mult_le_mono si de) simp
  finally show ?thesis using i(1,2) shell by (intro exI[of _ i]) simp
qed

text \<open>
  One phase. At a deficit of at least \<open>h\<close> bits a failed block adds more than
  \<open>s h G / (12 L)\<close>. Within \<open>h + 12 L / G\<close> failed blocks the deficit falls from at most
  \<open>2h\<close> bits to at most \<open>h\<close> bits.
\<close>

lemma block_phase:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "1 \<le> L" and G: "0 < G" and h: "1 \<le> h" and mono: "\<And>i. s i \<le> s (Suc i)"
    and start: "1 \<le> s (4*G*j)" and initial: "T \<le> s (4*G*j) * 2^(2*h)"
    and n: "h + 12*L div G \<le> n"
    and fail: "\<And>k. j \<le> k \<Longrightarrow> k < j + n \<Longrightarrow> \<not> dy_block L T G s k"
  shows "T \<le> s (4*G*(j + n)) * 2^h"
proof (rule ccontr)
  assume bad: "\<not> T \<le> s (4*G*(j + n)) * 2^h"
  let ?c = "\<lambda>k. s (4*G*k)"
  let ?D = "12*L"
  let ?m = "Suc (?D div (h*G))"
  have hG: "0 < h*G" using h G by simp
  have den: "?D < ?m*(h*G)" using div_less_iff_less_mult[of "h*G" ?D ?m] hG by simp
  have cmono: "?c a \<le> ?c b" if "a \<le> b" for a b by (rule seq_mono[where s = s, OF mono]) (use that in simp)
  have "(?D div (h*G)) * (h*G) \<le> ?D" by simp
  then have "(h * (?D div (h*G))) * G \<le> ?D" by (simp add: mult_ac)
  then have "h * (?D div (h*G)) \<le> ?D div G" using G by (simp add: less_eq_div_iff_mult_less_eq)
  then have length: "h*?m \<le> n" using n by simp
  have step: "?c (j + i) + (?c (j + i) + ?m - 1) div ?m \<le> ?c (j + Suc i)" if i: "i < h*?m" for i
  proof -
    let ?s = "?c (j + i)"
    let ?e = "?c (Suc (j + i))"
    let ?gain = "?e - ?s"
    have inrange: "i < n" using i length by arith
    have spos: "0 < ?s" using cmono[of j "j + i"] start by simp
    have epos: "0 < ?e" using cmono[of "j + i" "Suc (j + i)"] spos by simp
    have "?e * 2^h \<le> ?c (j + n) * 2^h" by (intro mult_le_mono1 cmono) (use inrange in simp)
    then have "?e * 2^h \<le> T" using bad by linarith
    then have bits: "h \<le> deficit T ?e" by (rule deficit_ge[OF epos])
    have "?s * (h*G) div ?D \<le> ?s * (deficit T ?e * G) div ?D"
      by (intro div_le_mono mult_le_mono2 mult_le_mono1 bits)
    also have "\<dots> < ?gain" using fail[of "j + i"] inrange by (simp add: dy_block_def)
    finally have prod: "?s * (h*G) < ?gain * ?D" using L by (simp add: div_less_iff_less_mult)
    have "?gain * ?D \<le> ?gain * (?m*(h*G))" by (rule mult_le_mono2[OF less_imp_le[OF den]])
    with prod have "?s * (h*G) < ?gain * (?m*(h*G))" by (rule less_le_trans)
    then have "?s * (h*G) < (?gain * ?m) * (h*G)" by (simp only: mult.assoc)
    then have "?s < ?gain * ?m" by (rule mult_less_cancel2[THEN iffD1, THEN conjunct2])
    then have "?s + ?m - 1 < Suc ?gain * ?m" by simp
    then have "(?s + ?m - 1) div ?m \<le> ?gain" by (simp flip: less_Suc_eq_le add: div_less_iff_less_mult)
    then show ?thesis using cmono[of "j + i" "Suc (j + i)"] by simp
  qed
  have exact: "(h*?m) div ?m = h" by (rule nonzero_mult_div_cancel_right) simp
  have grow: "2^h * ?c j \<le> ?c (j + h*?m)"
    using shells.doubling[where m = "?m" and k = "h*?m" and s = "\<lambda>i. ?c (j + i)", OF _ step]
    by (simp only: exact add_0_right; simp)
  have "?c (j + h*?m) \<le> ?c (j + n)" by (rule cmono) (use length in simp)
  then have "?c j * 2^h \<le> ?c (j + n)" using grow by (simp add: mult.commute)
  then have "(?c j * 2^h) * 2^h \<le> ?c (j + n) * 2^h" by (rule mult_le_mono1)
  moreover have "T \<le> (?c j * 2^h) * 2^h" using initial by (simp only: mult_2 power_add mult.assoc)
  ultimately show False using bad by linarith
qed

text \<open>
  All phases. With \<open>b = bits (L - 1)\<close> the phases use \<open>h = 2^(b-1), \<dots>, 1\<close>, in total fewer
  than \<open>2^b + b (12 L / G)\<close> blocks. So \<open>8 L G + 48 L b\<close> shells are enough.
\<close>

definition dy_blocks :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "dy_blocks L G = 2^bits (L - 1) + bits (L - 1) * (12*L div G)"

theorem dy_block_found:
  fixes s :: "nat \<Rightarrow> nat"
  assumes L: "1 \<le> L" and G: "0 < G" and T: "T \<le> 2^L" and s0: "1 \<le> s 0"
    and mono: "\<And>i. s i \<le> s (Suc i)"
  shows "\<exists>k<dy_blocks L G. dy_block L T G s k \<or> (T + 7) div 8 \<le> s (4*G*Suc k)"
proof (rule ccontr)
  assume no: "\<not> (\<exists>k<dy_blocks L G. dy_block L T G s k \<or> (T + 7) div 8 \<le> s (4*G*Suc k))"
  let ?b = "bits (L - 1)"
  let ?u = "12*L div G"
  let ?pos = "\<lambda>i. (2^?b - 2^(?b - i)) + i * ?u"
  let ?c = "\<lambda>k. s (4*G*k)"
  have cmono: "?c a \<le> ?c b" if "a \<le> b" for a b by (rule seq_mono[where s = s, OF mono]) (use that in simp)
  have start: "L \<le> 2^?b" using less_two_power_bits[of "L - 1"] L by arith
  have phase: "?pos i < dy_blocks L G \<and> T \<le> ?c (?pos i) * 2^(2^(?b - i))" if "i \<le> ?b" for i
    using that
  proof (induction i)
    case 0
    have "(2::nat)^L \<le> 2^(2^?b)" by (intro power_increasing start) simp
    also have "\<dots> \<le> s 0 * 2^(2^?b)" using s0 by simp
    finally show ?case using T by (simp add: dy_blocks_def)
  next
    case (Suc i)
    let ?h = "(2::nat)^(?b - Suc i)"
    have b: "?b - i = Suc (?b - Suc i)" using Suc.prems by arith
    have two: "(2::nat)^(?b - i) = 2 * ?h" unfolding b by simp
    have big: "(2::nat)^(?b - i) \<le> 2^?b" by (intro power_increasing) simp_all
    have next_pos: "?pos (Suc i) = ?pos i + (?h + ?u)"
    proof -
      have a: "Suc i * ?u = i * ?u + ?u" by simp
      have c: "(2::nat)^?b - ?h = (2^?b - 2 * ?h) + ?h" using two big by linarith
      show ?thesis unfolding two using a c by linarith
    qed
    have ih0: "?pos i < dy_blocks L G \<and> T \<le> ?c (?pos i) * 2^(2^(?b - i))"
      by (rule Suc.IH) (use Suc.prems in simp)
    have ih: "T \<le> ?c (?pos i) * 2^(2*?h)" using ih0 unfolding two by (rule conjunct2)
    have pos: "1 \<le> ?c (?pos i)" using s0 cmono[of 0 "?pos i"] by simp
    have lt: "?pos (Suc i) < dy_blocks L G"
    proof -
      have "Suc i * ?u \<le> ?b * ?u" by (rule mult_le_mono1[OF Suc.prems])
      moreover have "(2::nat)^?b - 2^(?b - Suc i) < 2^?b" by simp
      ultimately show ?thesis unfolding dy_blocks_def by linarith
    qed
    have lt': "?pos i + (?h + ?u) < dy_blocks L G" using lt unfolding next_pos .
    have fin: "T \<le> ?c (?pos i + (?h + ?u)) * 2^?h"
    proof (rule block_phase[where s = s, OF L G _ mono pos ih order_refl])
      show "1 \<le> ?h" by simp
      fix k assume "?pos i \<le> k" "k < ?pos i + (?h + ?u)"
      then have "k < dy_blocks L G" using lt' by simp
      then show "\<not> dy_block L T G s k" using no by blast
    qed
    show ?case unfolding next_pos by (rule conjI[OF lt' fin])
  qed
  define p where "p = ?pos ?b"
  have last: "p < dy_blocks L G" and big: "T \<le> 2 * s (4*G*p)"
    using phase[of ?b] unfolding p_def by simp_all
  have "\<not> (T + 7) div 8 \<le> s (4*G*Suc p)" using no last by blast
  moreover have "s (4*G*p) \<le> s (4*G*Suc p)" by (rule cmono) simp
  ultimately show False using big by presburger
qed

lemma dy_blocks_room: "1 \<le> L \<Longrightarrow> 0 < G \<Longrightarrow> 4*G*dy_blocks L G \<le> 8*L*G + 48*L*bits (L - 1)"
proof -
  assume L: "1 \<le> L" and G: "0 < G"
  let ?b = "bits (L - 1)"
  have pow: "(2::nat)^?b \<le> 2*L"
  proof (cases "L - 1 = 0")
    case True then show ?thesis using L by simp
  next
    case False
    then have "(2::nat)^(?b - 1) \<le> L - 1" by (intro two_power_bits_le) simp
    moreover have "0 < ?b" using False by (cases "L - 1") (simp_all add: bits_pos)
    then have "(2::nat)^?b = 2 * 2^(?b - 1)" by (cases ?b) simp_all
    ultimately show ?thesis by simp
  qed
  have "(12*L div G) * G \<le> 12*L" by simp
  then have u: "G * (?b * (12*L div G)) \<le> ?b * (12*L)" by (simp add: mult_ac)
  have "4*G*dy_blocks L G = 4*(G * 2^?b) + 4*(G * (?b * (12*L div G)))"
    by (simp add: dy_blocks_def algebra_simps)
  also have "\<dots> \<le> 4*(G * (2*L)) + 4*(?b * (12*L))" by (intro add_mono mult_le_mono2 pow u)
  finally show ?thesis by (simp add: mult_ac)
qed

subsection \<open>A thin block for the heavy outcome\<close>

text \<open>
  Among \<open>n\<close> disjoint blocks of total mass at most \<open>T\<close>, one holds at most \<open>T div n\<close>. Its
  middle has a shell of at most \<open>T div (2 G n)\<close>.
\<close>

lemma thin_block:
  fixes s :: "nat \<Rightarrow> nat"
  assumes n: "0 < n" and mono: "\<And>i. s i \<le> s (Suc i)" and total: "s (4*G*n) - s 0 \<le> T"
  shows "\<exists>k<n. s (4*G*Suc k) - s (4*G*k) \<le> T div n"
proof (rule ccontr)
  assume no: "\<not> (\<exists>k<n. s (4*G*Suc k) - s (4*G*k) \<le> T div n)"
  let ?c = "\<lambda>k. s (4*G*k)"
  have grow: "?c 0 + l * Suc (T div n) \<le> ?c l" if "l \<le> n" for l
    using that
  proof (induction l)
    case 0 then show ?case by simp
  next
    case (Suc l)
    have "\<not> ?c (Suc l) - ?c l \<le> T div n" using no Suc.prems by auto
    then have "?c l + Suc (T div n) \<le> ?c (Suc l)" by arith
    moreover have "?c 0 + l * Suc (T div n) \<le> ?c l" using Suc by simp
    ultimately show ?case by simp
  qed
  have "T < n * Suc (T div n)" using n by (simp add: dividend_less_times_div)
  moreover have "?c 0 + n * Suc (T div n) \<le> ?c n" using grow[of n] by simp
  ultimately show False using total by simp
qed

theorem thin_block_shell:
  fixes s :: "nat \<Rightarrow> nat"
  assumes n: "0 < n" and G: "0 < G" and mono: "\<And>i. s i \<le> s (Suc i)"
    and total: "s (4*G*n) - s 0 \<le> T"
  shows "\<exists>i. G \<le> i \<and> i + G \<le> 4*G*n \<and> s (Suc i) - s i \<le> T div (2*G*n)
     \<and> s (i + G) - s (i - G) \<le> T div n"
proof -
  obtain k where k: "k < n" "s (4*G*Suc k) - s (4*G*k) \<le> T div n"
    using thin_block[where s = s, OF n mono total] by blast
  let ?a = "4*G*k"
  have eq: "4*G*Suc k = ?a + 4*G" by simp
  have blk: "s (?a + 4*G) - s ?a \<le> T div n" using k(2) unfolding eq .
  have "0 < 2*G*n" using n G by simp
  then have "T div (2*G*n) < Suc (T div (2*G*n)) \<longleftrightarrow> T < Suc (T div (2*G*n)) * (2*G*n)"
    by (rule div_less_iff_less_mult)
  then have "T < Suc (T div (2*G*n)) * (2*G*n)" by simp
  also have "\<dots> = (2*G*Suc (T div (2*G*n))) * n" by (simp only: mult_ac)
  finally have "T div n < 2*G*Suc (T div (2*G*n))" by (subst div_less_iff_less_mult[OF n])
  then have small: "s (?a + 4*G) - s ?a < 2*G*Suc (T div (2*G*n))" using blk by simp
  obtain i where i: "?a + G \<le> i" "i < ?a + 3*G" "s (Suc i) - s i \<le> T div (2*G*n)"
    using middle_shell[where s = s, OF mono small] by blast
  have "s (i + G) - s (i - G) \<le> s (?a + 4*G) - s ?a" by (rule band_in_block[where s = s, OF mono i(1,2)])
  then have band: "s (i + G) - s (i - G) \<le> T div n" using blk by simp
  have "Suc k \<le> n" using k(1) by simp
  then have "4*G*Suc k \<le> 4*G*n" by (rule mult_le_mono2)
  then have "i + G \<le> 4*G*n" using i(2) by simp
  then show ?thesis using i band by (intro exI[of _ i]) simp
qed

end
