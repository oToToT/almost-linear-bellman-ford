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

lemma bits_ge_2: "2 \<le> x \<Longrightarrow> 2 \<le> bits x"
proof -
  assume x: "2 \<le> x"
  have "0 < x div 2" using x by simp
  then have "1 \<le> bits (x div 2)" using bits_pos[of "x div 2"] by simp
  then show ?thesis using bits_pos[of x] x by simp
qed

lemma L_small: "L \<le> 64 \<Longrightarrow> L \<le> 16 * max 1 (bits (L - 1)) + 3"
proof -
  assume L: "L \<le> 64"
  show ?thesis
  proof (cases "L \<le> 19")
    case True then show ?thesis by simp
  next
    case False
    have "\<not> bits (L - 1) \<le> 4"
    proof
      assume "bits (L - 1) \<le> 4"
      then have "(2::nat) ^ bits (L - 1) \<le> 2 ^ 4" by (intro power_increasing) simp_all
      then show False using less_two_power_bits[of "L - 1"] False by simp
    qed
    then show ?thesis using L by simp
  qed
qed

theorem lsearch_not_fail:
  assumes c0: "\<not> inc_le inc (rad 0) \<Longrightarrow> 1 \<le> sz 0" and T: "T \<le> 2 ^ L" and L: "1 \<le> L" "L \<le> 64"
    and S: "S = 384 * L * max 1 (bits (L - 1))"
  shows "lsearch 0 \<noteq> Fail"
proof
  assume F: "lsearch 0 = Fail"
  define m where "m = 24 * L"
  define B where "B = max 1 (bits (L - 1))"
  have m: "0 < m" using L by (simp add: m_def)
  note fl = lsearch_fail[OF F]
  have s0: "1 \<le> sz 0" using c0 fl[of 0] by simp
  have pos: "1 \<le> sz i" for i using s0 sz_mono[of 0 i] by simp
  have step: "sz i + (sz i + m - 1) div m \<le> sz (Suc i)" if i: "i < S" for i
  proof -
    have nl: "\<not> light_at (Suc i)" and small: "sz i < (T + 7) div 8"
      using fl[of "Suc i"] fl[of i] i by simp_all
    have "2 * sz i \<le> T" using small by linarith
    then have "(2 * sz i) div sz i \<le> T div sz i" by (rule div_le_mono)
    then have "2 \<le> T div sz i" using pos[of i] by simp
    then have g: "1 \<le> bits (T div sz i) - 1" using bits_ge_2 by fastforce
    have "sz i div m \<le> sz i * (bits (T div sz i) - 1) div m"
      using g by (intro div_le_mono) simp
    then have "sz i div m < sz (Suc i) - sz i"
      using nl by (simp add: light_at_def fraction_eq m_def)
    moreover have "(sz i + m - 1) div m \<le> sz i div m + 1"
    proof -
      have "sz i + m - 1 \<le> sz i + 1 * m" by simp
      then have "(sz i + m - 1) div m \<le> (sz i + 1 * m) div m" by (rule div_le_mono)
      also have "\<dots> = sz i div m + 1" using m by simp
      finally show ?thesis .
    qed
    ultimately show ?thesis by linarith
  qed
  have "2 ^ (S div m) * sz 0 \<le> sz S" by (rule doubling[of m S sz, OF m step])
  moreover have "S div m = 16 * B" using L by (simp add: S m_def B_def)
  ultimately have big: "2 ^ (16 * B) \<le> sz S" using s0 by (metis le_trans mult_le_mono2 nat_mult_1_right)
  have "(T + 7) div 8 \<le> 2 ^ (16 * B)"
  proof (cases "3 \<le> L")
    case True
    have "(2::nat) ^ L = 2 ^ ((L - 3) + 3)" using True by simp
    then have "(2::nat) ^ L = 2 ^ (L - 3) * 2 ^ 3" by (simp only: power_add)
    then have "T + 7 \<le> 2 ^ (L - 3) * 8 + 7" using T by simp
    then have "(T + 7) div 8 \<le> (2 ^ (L - 3) * 8 + 7) div 8" by (rule div_le_mono)
    also have "\<dots> = 2 ^ (L - 3)" by simp
    also have "\<dots> \<le> 2 ^ (16 * B)" using L_small[OF L(2)] by (intro power_increasing) (simp_all add: B_def)
    finally show ?thesis .
  next
    case False
    then have "T \<le> 4" using T power_increasing[of L 2 "2::nat"] by fastforce
    then have "(T + 7) div 8 \<le> 1" by simp
    then show ?thesis by (meson le_trans one_le_power one_le_numeral)
  qed
  then show False using big fl[of S] by simp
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
