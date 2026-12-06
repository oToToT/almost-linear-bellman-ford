theory Shell_Model
  imports Ball_Model Recursion_Cost
begin

text \<open>
  The shell searches of \<open>src/almost_linear.cpp\<close> (lines 253--285) on the sorted points of a ball.
  \<open>light_shell\<close> tries the radii \<open>r j = \<lfloor>d j / 64S\<rfloor>\<close> for \<open>j = 0..S\<close>; it stops when the ball is
  incomplete at \<open>r j\<close>, when the shell \<open>(r (j-1), r j]\<close> adds little mass (light), or when the
  ball holds an eighth of the total (heavy). The growth bound says that one of these happens:
  without a light shell, the mass grows by \<open>\<lceil>s / 24L\<rceil>\<close> per radius and doubles every \<open>24L\<close> radii.
  \<open>heavy_shell\<close> finds a shell of mass at most \<open>T / h\<close> among \<open>h\<close> consecutive ones by pigeonhole.
\<close>

definition vol_pts :: "nat list \<Rightarrow> helem list \<Rightarrow> nat" where
  "vol_pts mass ps = sum_list (map (\<lambda>(k, x). mass ! x) ps)"

definition upto :: "int \<Rightarrow> helem list \<Rightarrow> helem list" where
  "upto r ps = takeWhile (\<lambda>(k, x). k \<le> r) ps"

lemma sorted_upto:
  "sorted (map fst ps) \<Longrightarrow> set (upto r ps) = {p \<in> set ps. fst p \<le> r}"
proof (induction ps)
  case Nil then show ?case by (simp add: upto_def)
next
  case (Cons p ps)
  obtain k v where p: "p = (k,v)" by (cases p)
  show ?case using Cons by (cases "k \<le> r") (auto simp: upto_def p)
qed

definition inc_le :: "int option \<Rightarrow> int \<Rightarrow> bool" where
  "inc_le inc r \<longleftrightarrow> (\<exists>K. inc = Some K \<and> K \<le> r)"

datatype lresult = Light nat nat | Heavy | Unfinished | Fail

lemma upto_mono: "r \<le> r' \<Longrightarrow> \<exists>zs. upto r' ps = upto r ps @ zs"
proof (induction ps)
  case Nil then show ?case by (simp add: upto_def)
next
  case (Cons p ps) then show ?case by (cases p) (auto simp: upto_def)
qed

lemma vol_pts_append [simp]: "vol_pts mass (xs @ ys) = vol_pts mass xs + vol_pts mass ys"
  by (simp add: vol_pts_def)

lemma vol_upto_mono: "r \<le> r' \<Longrightarrow> vol_pts mass (upto r ps) \<le> vol_pts mass (upto r' ps)"
  using upto_mono[of r r' ps] by auto

lemma vol_upto_le: "vol_pts mass (upto r ps) \<le> vol_pts mass ps"
proof -
  have "ps = upto r ps @ dropWhile (\<lambda>(k, x). k \<le> r) ps" by (simp add: upto_def)
  then have "vol_pts mass ps = vol_pts mass (upto r ps) + vol_pts mass (dropWhile (\<lambda>(k, x). k \<le> r) ps)"
    by (metis vol_pts_append)
  then show ?thesis by simp
qed

locale shells =
  fixes mass :: "nat list" and pts :: "helem list" and inc :: "int option" and d S L T :: nat
begin

definition rad :: "nat \<Rightarrow> int" where "rad j = int (fraction d j (64 * S))"
definition sz :: "nat \<Rightarrow> nat" where "sz j = vol_pts mass (upto (rad j) pts)"
definition cnt :: "nat \<Rightarrow> nat" where "cnt j = length (upto (rad j) pts)"

definition light_at :: "nat \<Rightarrow> bool" where
  "light_at j \<longleftrightarrow> 0 < j \<and> sz j - sz (j - 1) \<le> fraction (sz (j - 1)) (bits (T div sz (j - 1)) - 1) (24 * L)"

function lsearch :: "nat \<Rightarrow> lresult" where
  "lsearch j = (if S < j then Fail else if inc_le inc (rad j) then Unfinished
     else if light_at j then Light (cnt (j - 1)) (cnt j)
     else if (T + 7) div 8 \<le> sz j then Heavy else lsearch (Suc j))"
  by auto
termination by (relation "measure (\<lambda>j. Suc S - j)") auto

declare lsearch.simps [simp del]

lemma rad_mono: "j \<le> j' \<Longrightarrow> rad j \<le> rad j'"
  unfolding rad_def fraction_eq by (simp add: div_le_mono)

lemma sz_mono: "j \<le> j' \<Longrightarrow> sz j \<le> sz j'"
  unfolding sz_def by (rule vol_upto_mono[OF rad_mono])

lemma lsearch_light:
  "lsearch j = Light cn pn \<Longrightarrow> (0 < j \<longrightarrow> sz (j - 1) < (T + 7) div 8)
     \<Longrightarrow> \<exists>i. j \<le> i \<and> i \<le> S \<and> light_at i \<and> \<not> inc_le inc (rad i)
          \<and> cn = cnt (i - 1) \<and> pn = cnt i \<and> sz (i - 1) < (T + 7) div 8"
proof (induction j rule: lsearch.induct)
  case (1 j)
  note eq = lsearch.simps[of j]
  show ?case
  proof (cases "S < j \<or> inc_le inc (rad j)")
    case True then show ?thesis using "1.prems"(1) eq by (auto split: if_splits)
  next
    case F1: False
    show ?thesis
    proof (cases "light_at j")
      case True
      then have "cn = cnt (j - 1)" "pn = cnt j" using "1.prems"(1) eq F1 by auto
      moreover have "0 < j" using True by (simp add: light_at_def)
      ultimately show ?thesis using True F1 "1.prems"(2) by (intro exI[of _ j]) auto
    next
      case nl: False
      show ?thesis
      proof (cases "(T + 7) div 8 \<le> sz j")
        case True then show ?thesis using "1.prems"(1) F1 nl eq by simp
      next
        case False
        have rec: "lsearch (Suc j) = Light cn pn" using "1.prems"(1) F1 nl False eq by simp
        obtain i where "Suc j \<le> i" "i \<le> S" "light_at i" "\<not> inc_le inc (rad i)"
          "cn = cnt (i - 1)" "pn = cnt i" "sz (i - 1) < (T + 7) div 8"
          using "1.IH"[OF _ _ nl False rec] F1 False by auto
        then show ?thesis by (intro exI[of _ i]) auto
      qed
    qed
  qed
qed

lemma lsearch_heavy:
  "lsearch j = Heavy \<Longrightarrow> \<exists>i. j \<le> i \<and> i \<le> S \<and> \<not> inc_le inc (rad i) \<and> (T + 7) div 8 \<le> sz i"
proof (induction j rule: lsearch.induct)
  case (1 j)
  note eq = lsearch.simps[of j]
  show ?case
  proof (cases "S < j \<or> inc_le inc (rad j) \<or> light_at j")
    case True then show ?thesis using "1.prems" eq by (auto split: if_splits)
  next
    case F1: False
    show ?thesis
    proof (cases "(T + 7) div 8 \<le> sz j")
      case True then show ?thesis using F1 by (intro exI[of _ j]) auto
    next
      case False
      have rec: "lsearch (Suc j) = Heavy" using "1.prems" F1 False eq by simp
      obtain i where "Suc j \<le> i" "i \<le> S" "\<not> inc_le inc (rad i)" "(T + 7) div 8 \<le> sz i"
        using "1.IH"[OF _ _ _ False rec] F1 by auto
      then show ?thesis by (intro exI[of _ i]) auto
    qed
  qed
qed

lemma lsearch_fail:
  "lsearch j = Fail \<Longrightarrow> j \<le> i \<Longrightarrow> i \<le> S
     \<Longrightarrow> \<not> inc_le inc (rad i) \<and> \<not> light_at i \<and> sz i < (T + 7) div 8"
proof (induction j rule: lsearch.induct)
  case (1 j)
  note eq = lsearch.simps[of j]
  have nS: "\<not> S < j" using "1.prems"(2,3) by simp
  have F1: "\<not> inc_le inc (rad j)" "\<not> light_at j" "\<not> (T + 7) div 8 \<le> sz j"
    using "1.prems"(1) nS eq by (auto split: if_splits)
  show ?case
  proof (cases "i = j")
    case True then show ?thesis using F1 by simp
  next
    case False
    have rec: "lsearch (Suc j) = Fail" using "1.prems"(1) nS F1 eq by simp
    show ?thesis using "1.IH"[OF nS F1 rec] "1.prems"(2,3) False by simp
  qed
qed

text \<open>The growth bound. It needs \<open>L \<le> 16 max 1 (bits (L - 1)) + 3\<close>, true for every \<open>L \<le> 64\<close>.\<close>

lemma doubling:
  fixes s :: "nat \<Rightarrow> nat" and m :: nat
  assumes m: "0 < m" and step: "\<And>i. i < k \<Longrightarrow> s i + (s i + m - 1) div m \<le> s (Suc i)"
  shows "2 ^ (k div m) * s 0 \<le> s k"
proof -
  have mono: "s i \<le> s j" if "i \<le> j" "j \<le> k" for i j
    using that
  proof (induction j)
    case 0 then show ?case by simp
  next
    case (Suc j)
    then show ?case
    proof (cases "i = Suc j")
      case False
      then have "s i \<le> s j" using Suc by simp
      moreover have "s j \<le> s (Suc j)" using step[of j] Suc.prems by simp
      ultimately show ?thesis by simp
    qed simp
  qed
  have dbl: "2 * s a \<le> s (a + m)" if "a + m \<le> k" for a
  proof -
    have "s a + l * ((s a + m - 1) div m) \<le> s (a + l)" if "l \<le> m" for l
      using that
    proof (induction l)
      case 0 then show ?case by simp
    next
      case (Suc l)
      have "s a \<le> s (a + l)" using mono[of a "a + l"] Suc.prems \<open>a + m \<le> k\<close> by simp
      then have "(s a + m - 1) div m \<le> (s (a + l) + m - 1) div m" by (intro div_le_mono) simp
      moreover have "s (a + l) + (s (a + l) + m - 1) div m \<le> s (Suc (a + l))"
        using step[of "a + l"] Suc.prems \<open>a + m \<le> k\<close> by simp
      ultimately show ?case using Suc by simp
    qed
    then have "s a + m * ((s a + m - 1) div m) \<le> s (a + m)" by simp
    moreover have "s a \<le> m * ((s a + m - 1) div m)"
    proof -
      have "s a + m - 1 < m * ((s a + m - 1) div m) + m"
        using m by (metis add.commute div_mult_mod_eq mod_less_divisor mult.commute nat_add_left_cancel_less)
      then show ?thesis using m by linarith
    qed
    ultimately show ?thesis by simp
  qed
  have "2 ^ q * s 0 \<le> s (q * m)" if "q * m \<le> k" for q
    using that
  proof (induction q)
    case 0 then show ?case by simp
  next
    case (Suc q)
    have "2 ^ q * s 0 \<le> s (q * m)" using Suc by simp
    moreover have "2 * s (q * m) \<le> s (q * m + m)" using dbl[of "q * m"] Suc.prems by (simp add: add.commute)
    ultimately show ?case by (simp add: add.commute)
  qed
  moreover have "k div m * m \<le> k" by simp
  ultimately have "2 ^ (k div m) * s 0 \<le> s (k div m * m)" by blast
  also have "\<dots> \<le> s k" using mono[of "k div m * m" k] by simp
  finally show ?thesis .
qed

text \<open>At a mass deficit of at least h bits, a failed shell grows the
  current mass by more than h/(24 L) of itself. In 25 L steps the deficit
  falls from at most 2h bits to at most h bits. All divisions below are
  integer divisions, including the allowance in the executable light test.\<close>

lemma shell_phase:
  assumes L: "1 \<le> L" and h: "1 \<le> h" "h \<le> L" and start: "1 \<le> sz j"
    and initial: "T \<le> sz j * 2^(2*h)"
    and fail: "\<And>i. j \<le> i \<Longrightarrow> i < j+25*L \<Longrightarrow> \<not>light_at (Suc i)"
  shows "T \<le> sz (j+25*L) * 2^h"
proof (rule ccontr)
  assume bad: "\<not> T \<le> sz (j+25*L)*2^h"
  let ?D = "24*L"
  let ?m = "Suc (?D div h)"
  have mul: "?D div h*h \<le> ?D" by simp
  have "h*?m = h + (?D div h)*h" by (simp add: mult.commute)
  then have length: "h*?m \<le> 25*L" using mul h(2) by linarith
  have den: "?D \<le> ?m*h"
    using div_less_iff_less_mult[of h ?D ?m] h(1) by simp
  have step: "sz (j+i) + (sz (j+i)+?m-1) div ?m \<le> sz (j+Suc i)" if i: "i < h*?m" for i
  proof -
    let ?s = "sz (j+i)"
    let ?gain = "sz (Suc (j+i)) - ?s"
    have inrange: "i < 25*L" using i length by arith
    have pos: "0 < ?s" using sz_mono[of j "j+i"] start by simp
    have mono: "?s*2^h \<le> sz (j+25*L)*2^h" by (intro mult_le_mono1 sz_mono) (use inrange in simp)
    have "?s * 2^h \<le> T" using mono bad by linarith
    then have "2^h \<le> T div ?s" using pos by (simp add: less_eq_div_iff_mult_less_eq mult.commute)
    then have "(2::nat)^h < 2^bits (T div ?s)" using less_two_power_bits[of "T div ?s"] by arith
    then have bits: "h \<le> bits (T div ?s)-1" by (simp add: power_strict_increasing_iff)
    have "?s*h div ?D \<le> ?s*(bits (T div ?s)-1) div ?D" by (intro div_le_mono mult_le_mono2 bits)
    also have "\<dots> < ?gain" using fail[of "j+i"] inrange by (simp add: light_at_def fraction_eq)
    finally have prod: "?s*h < ?gain*?D" using L by (simp add: div_less_iff_less_mult)
    have "?gain*?D \<le> (?gain*?m)*h" unfolding mult.assoc by (rule mult_le_mono2[OF den])
    then have mass: "?s \<le> ?gain*?m" using prod h(1) by (meson less_imp_le mult_less_cancel2 order.strict_trans2)
    have "?s+?m-1 < Suc ?gain*?m" using mass by simp
    then have "(?s+?m-1) div ?m \<le> ?gain" by (simp flip: less_Suc_eq_le add: div_less_iff_less_mult)
    then show ?thesis using sz_mono[of "j+i" "Suc (j+i)"] by simp
  qed
  have exact: "(h*?m) div ?m = h" by (rule nonzero_mult_div_cancel_right) simp
  have grow: "2^h*sz j \<le> sz (j+h*?m)"
    using doubling[where m="?m" and k="h*?m" and s="\<lambda>i. sz (j+i)", OF _ step] by (simp only: exact add_0_right; simp)
  have "sz (j+h*?m) \<le> sz (j+25*L)" using length by (intro sz_mono) simp
  then have "sz j*2^h \<le> sz (j+25*L)" using grow by (simp add: mult.commute)
  then have "(sz j*2^h)*2^h \<le> sz (j+25*L)*2^h" by (rule mult_le_mono1)
  moreover have "T \<le> (sz j*2^h)*2^h" using initial by (simp only: mult_2 power_add mult.assoc)
  ultimately show False using bad by linarith
qed

theorem lsearch_size_sensitive:
  assumes c0: "\<not> inc_le inc (rad 0) \<Longrightarrow> 1 \<le> sz 0"
    and T: "T \<le> 2^L" and L: "1 \<le> L"
    and enough: "25*L*bits (L-1) \<le> S"
  shows "lsearch 0 \<noteq> Fail"
proof
  assume F: "lsearch 0 = Fail"
  let ?b = "bits (L-1)"
  let ?k = "25*L"
  note fl = lsearch_fail[OF F, of 0]
  have s0: "1 \<le> sz 0" using c0 fl by simp
  have start: "L \<le> 2^?b" using less_two_power_bits[of "L-1"] L by arith
  have phase: "T \<le> sz (?k*i) * 2^(2^(?b-i))" if "i \<le> ?b" for i
    using that
  proof (induction i)
    case 0
    have "(2::nat)^L \<le> 2^(2^?b)" by (intro power_increasing start) simp
    also have "\<dots> \<le> sz 0 * 2^(2^?b)" using s0 by simp
    finally show ?case using T by simp
  next
    case (Suc i)
    let ?h = "(2::nat)^(?b - Suc i)"
    have b: "?b-i = Suc (?b-Suc i)" using Suc.prems by arith
    have hL: "?h \<le> L"
    proof -
      have "0 < L-1" using Suc.prems by (cases "L-1=0") auto
      have "?h \<le> 2^(?b-1)" by (intro power_increasing) auto
      also have "\<dots> \<le> L-1" by (rule two_power_bits_le[OF \<open>0<L-1\<close>])
      finally show ?thesis by arith
    qed
    have room: "?k*i + ?k \<le> S" using mult_le_mono2[OF Suc.prems, of ?k] enough by (simp add: algebra_simps)
    have pos: "1 \<le> sz (?k*i)" using s0 sz_mono[of 0 "?k*i"] by simp
    have init: "T \<le> sz (?k*i)*2^(2*?h)" using Suc.IH Suc.prems b by simp
    have "T \<le> sz (?k*i+?k)*2^?h"
      by (rule shell_phase[OF L _ hL pos init]) (use lsearch_fail[OF F] room in auto)
    then show ?case by (simp add: add.commute)
  qed
  have big: "T \<le> 2*sz (?k*?b)" using phase[of ?b] by simp
  have small: "sz (?k*?b) < (T+7) div 8" using lsearch_fail[OF F, of "?k*?b"] enough by simp
  show False using big small by presburger
qed

theorem lsearch_not_fail:
  assumes c0: "\<not> inc_le inc (rad 0) \<Longrightarrow> 1 \<le> sz 0" and T: "T \<le> 2^L"
    and L: "1 \<le> L" "L \<le> 64" and S: "S = 384 * L"
  shows "lsearch 0 \<noteq> Fail"
proof (rule lsearch_size_sensitive[OF c0 T L(1)])
  have b: "bits (L-1) \<le> 6"
  proof (rule ccontr)
    assume "\<not> bits (L-1) \<le> 6"
    then have e: "6 \<le> bits (L-1)-1" by arith
    have pos: "0 < L-1" using e by (cases "L-1 = 0") auto
    have "(2::nat)^6 \<le> 2^(bits (L-1)-1)" by (intro power_increasing e) simp
    also have "\<dots> \<le> L-1" by (rule two_power_bits_le[OF pos])
    finally show False using L by simp
  qed
  have "25*L*bits (L-1) \<le> 25*L*6" by (rule mult_le_mono2[OF b])
  also have "\<dots> \<le> 384*L" by simp
  finally show "25*L*bits (L-1) \<le> S" by (simp only: S)
qed

end

text \<open>\<open>heavy_shell\<close> on the points of the unrestricted ball of radius \<open>d / 32\<close>, with \<open>h = 384 L\<close>.\<close>

locale hshells =
  fixes mass :: "nat list" and pts :: "helem list" and d h T :: nat
begin

definition hrad :: "nat \<Rightarrow> int" where "hrad j = int (fraction d (h + j) (64 * h))"
definition hsz :: "nat \<Rightarrow> nat" where "hsz j = vol_pts mass (upto (hrad j) pts)"
definition hcnt :: "nat \<Rightarrow> nat" where "hcnt j = length (upto (hrad j) pts)"

function hsearch :: "nat \<Rightarrow> (nat \<times> nat) option" where
  "hsearch j = (if h < j then None else if hsz j - hsz (j - 1) \<le> T div h then Some (hcnt (j - 1), hcnt j)
     else hsearch (Suc j))"
  by auto
termination by (relation "measure (\<lambda>j. Suc h - j)") auto

declare hsearch.simps [simp del]

lemma hrad_mono: "j \<le> j' \<Longrightarrow> hrad j \<le> hrad j'"
  unfolding hrad_def fraction_eq by (simp add: div_le_mono)

lemma hsz_mono: "j \<le> j' \<Longrightarrow> hsz j \<le> hsz j'"
  unfolding hsz_def by (rule vol_upto_mono[OF hrad_mono])

lemma hrad_0: "0 < h \<Longrightarrow> hrad 0 = int (d div 64)"
  by (simp add: hrad_def fraction_eq)

lemma hsearch_some:
  "hsearch j = Some (cn, pn) \<Longrightarrow> \<exists>i. j \<le> i \<and> i \<le> h \<and> cn = hcnt (i - 1) \<and> pn = hcnt i
     \<and> hsz i - hsz (i - 1) \<le> T div h"
proof (induction j rule: hsearch.induct)
  case (1 j)
  note eq = hsearch.simps[of j]
  show ?case
  proof (cases "h < j")
    case True then show ?thesis using "1.prems" eq by simp
  next
    case F: False
    show ?thesis
    proof (cases "hsz j - hsz (j - 1) \<le> T div h")
      case True then show ?thesis using "1.prems" eq F by (intro exI[of _ j]) auto
    next
      case False
      have "hsearch (Suc j) = Some (cn, pn)" using "1.prems" eq F False by simp
      then obtain i where "Suc j \<le> i" "i \<le> h" "cn = hcnt (i - 1)" "pn = hcnt i" "hsz i - hsz (i - 1) \<le> T div h"
        using "1.IH"[OF F False] by blast
      then show ?thesis by (intro exI[of _ i]) auto
    qed
  qed
qed

lemma hsearch_none: "hsearch j = None \<Longrightarrow> j \<le> i \<Longrightarrow> i \<le> h \<Longrightarrow> T div h < hsz i - hsz (i - 1)"
proof (induction j rule: hsearch.induct)
  case (1 j)
  note eq = hsearch.simps[of j]
  have F: "\<not> h < j" using "1.prems" by simp
  have G: "\<not> hsz j - hsz (j - 1) \<le> T div h" using "1.prems"(1) eq F by (auto split: if_splits)
  show ?case
  proof (cases "i = j")
    case True then show ?thesis using G by simp
  next
    case False
    have "hsearch (Suc j) = None" using "1.prems"(1) eq F G by simp
    then show ?thesis using "1.IH"[OF F G] "1.prems"(2,3) False by simp
  qed
qed

theorem hsearch_found:
  assumes h: "0 < h" and T: "vol_pts mass pts \<le> T"
  shows "hsearch 1 \<noteq> None"
proof
  assume N: "hsearch 1 = None"
  have grow: "j * (T div h + 1) \<le> hsz j" if "j \<le> h" for j
    using that
  proof (induction j)
    case 0 then show ?case by simp
  next
    case (Suc j)
    have "T div h < hsz (Suc j) - hsz j" using hsearch_none[OF N, of "Suc j"] Suc.prems by simp
    then show ?case using Suc by simp
  qed
  have "h * (T div h + 1) \<le> hsz h" by (rule grow) simp
  moreover have "hsz h \<le> T" using vol_upto_le[of mass "hrad h" pts] T by (simp add: hsz_def)
  moreover have "T < h * (T div h + 1)"
  proof -
    have e: "T = h * (T div h) + T mod h" by simp
    have "T mod h < h" using h by simp
    then have "T < h * (T div h) + h" using e by linarith
    then show ?thesis by (simp add: algebra_simps)
  qed
  ultimately show False by simp
qed

end

end
