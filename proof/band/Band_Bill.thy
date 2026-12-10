section \<open>The bill of one band correction\<close>
theory Band_Bill
  imports Band_Rows Band_Merge_Work "HOL-Library.Discrete"
begin

text \<open>
  Every merge round scans its pieces once, so a merge costs its round limit plus one times
  the mass of its pieces (a vertex's mass exceeds its degree). A search pays \<open>\<surd>L+1\<close> per
  unit of mass it settles: the digit levels of the radix queue, as in the staged bill, and
  one read of its trace for the block tests. Each center pays one more unit, and a trial at
  most seventeen scans of its region. This theory bounds that bill for each node of the
  budgeted band shape and then for all calls of one correction. The thin bands of the block
  test pay for the inner merge. Every child is an eighth lighter or halves the diameter, so
  the credit of the children pays for the mass of the parent. Word costs stay outside.
\<close>

text \<open>A merge with round limit \<open>k\<close> runs at most \<open>k+1\<close> rounds, and each round scans every piece.\<close>

definition merge_bill :: "(nat set \<Rightarrow> nat) \<Rightarrow> band_node \<Rightarrow> nat" where
  "merge_bill vol nd = (case nd of Band_Node P ks t bi outs w bo \<Rightarrow>
     Suc bi * (vol (band_union outs) + sum_list (map (\<lambda>(K,e). vol (K \<inter> band_union outs)) ks)) +
     Suc bo * (vol P + sum_list (map (vol \<circ> snd) outs)))"

abbreviation node_credit :: "nat \<Rightarrow> nat \<Rightarrow> (nat set \<Rightarrow> nat) \<Rightarrow> (nat set \<times> nat) list \<Rightarrow> real" where
  "node_credit M d vol ks \<equiv> (\<Sum>(B,e)\<leftarrow>ks. size_diameter_credit (real M) (real d) (real (vol B)) (real e))"

lemma real_sum_list: "real (sum_list (map f xs)) = sum_list (map (\<lambda>x. real (f x)) xs)"
  by (induction xs) simp_all

lemma side_outs_sum:
  "sum_list (map (f \<circ> snd) (side_outs out xs R)) = sum_list (map (\<lambda>x. f (fst x) + f (snd (snd x))) xs) + (f R :: nat)"
  by (induction out xs R rule: side_outs.induct) (auto simp: comp_def case_prod_unfold)

lemma band_union_simps:
  "band_union [] = {}" "band_union ((None, X) # zs) = X \<union> band_union zs"
  "band_union ((Some i, X) # zs) = band_union zs" "band_union (zs @ ys) = band_union zs \<union> band_union ys"
  "band_union (map (\<lambda>(q,X). (map_option Suc q, X)) zs) = band_union zs"
proof -
  show "band_union (map (\<lambda>(q,X). (map_option Suc q, X)) zs) = band_union zs"
  proof (induction zs)
    case (Cons z zs) then show ?case by (cases z; cases "fst z") (auto simp: band_union_def)
  qed (simp add: band_union_def)
qed (auto simp: band_union_def)

lemma side_outs_union: "band_union (side_outs out xs R) = \<Union> (set (map (snd \<circ> snd) xs))"
  by (induction out xs R rule: side_outs.induct) (auto simp: band_union_simps)

lemma side_kids_sum: "sum_list (map f (side_kids out xs R)) = sum_list (map (\<lambda>x. f (fst (snd x))) xs) + (f R :: 'a::comm_monoid_add)"
  by (cases out) (simp_all add: comp_def rev_map[symmetric] sum_list_rev add.commute)

subsection \<open>Credits\<close>

lemma log_ratio_ge:
  fixes M y :: real
  assumes "0 < y" "y \<le> M"
  shows "1 - y/M \<le> log 2 M - log 2 y"
proof -
  have M: "0 < M" using assms by simp
  have "ln (y/M) \<le> y/M - 1" by (rule ln_le_minus_one) (use assms M in simp)
  then have a: "1 - y/M \<le> ln M - ln y" using assms M by (simp add: ln_div)
  have b: "0 \<le> ln M - ln y" using assms by simp
  have "(ln M - ln y) * ln 2 \<le> (ln M - ln y) * 1"
    by (rule mult_left_mono) (use b ln_2_less_1 in simp_all)
  then have "ln M - ln y \<le> (ln M - ln y) / ln 2" by (simp add: le_divide_eq)
  also have "\<dots> = log 2 M - log 2 y" by (simp add: log_def diff_divide_distrib)
  finally show ?thesis using a by linarith
qed

text \<open>A child that is an eighth lighter or has half the diameter earns an eighth of its mass.\<close>
lemma kid_credit_eighth:
  fixes M d y e :: real
  assumes y: "0 \<le> y" "y \<le> M" and e: "1 \<le> e" "e \<le> d" and small: "8*y \<le> 7*M \<or> 2*e \<le> d"
  shows "y/8 \<le> size_diameter_credit M d y e"
proof (cases "y = 0")
  case True then show ?thesis by (simp add: size_diameter_credit_def)
next
  case False
  then have yp: "0 < y" using y by simp
  have de: "0 \<le> (log 2 d - log 2 e)/8" using e by simp
  have ym: "0 \<le> log 2 M - log 2 y" using y yp by simp
  show ?thesis
  proof (cases "8*y \<le> 7*M")
    case True
    have "1/8 \<le> 1 - y/M" using True yp y by (simp add: field_simps)
    then have "1/8 \<le> log 2 M - log 2 y" using log_ratio_ge[OF yp y(2)] by linarith
    then have h: "1/8 \<le> (log 2 M - log 2 y) + (log 2 d - log 2 e)/8" using de by linarith
    have "y*(1/8) \<le> y*((log 2 M - log 2 y) + (log 2 d - log 2 e)/8)"
      by (rule mult_left_mono[OF h]) (use yp in simp)
    then show ?thesis by (simp add: size_diameter_credit_def)
  next
    case False
    then have half: "2*e \<le> d" using small by simp
    have "log 2 (2*e) \<le> log 2 d" using half e by simp
    then have "1 \<le> log 2 d - log 2 e" using e by (simp add: log_mult)
    then have "1/8 \<le> (log 2 d - log 2 e)/8" by simp
    then have h: "1/8 \<le> (log 2 M - log 2 y) + (log 2 d - log 2 e)/8" using ym by linarith
    have "y*(1/8) \<le> y*((log 2 M - log 2 y) + (log 2 d - log 2 e)/8)"
      by (rule mult_left_mono[OF h]) (use yp in simp)
    then show ?thesis by (simp add: size_diameter_credit_def)
  qed
qed

text \<open>A pad \<open>B\<close> of a light core \<open>A\<close> earns about \<open>vol A\<close> times the logarithm of \<open>T/vol A\<close>,
  which pays for a band that the block test kept thin.\<close>
lemma band_credit:
  fixes T a p z G L f :: real
  assumes a: "0 < a" "a \<le> p" "24*p \<le> 25*a" "8*a < T"
    and f: "f \<le> log 2 (T/a)" and fz: "0 \<le> f"
    and GL: "G^2 \<le> 256*L" "0 < L" "0 \<le> G"
  shows "z \<le> a*f*G/(12*L) \<Longrightarrow> G*z \<le> 32*(p*(log 2 T - log 2 p))"
    "p - a \<le> a*f/(24*L) \<Longrightarrow> G \<le> L \<Longrightarrow> G*(p - a) \<le> p*(log 2 T - log 2 p)"
proof -
  have T: "0 < T" using a by simp
  let ?l = "log 2 (T/a)"
  have l: "?l = log 2 T - log 2 a" using a T by (simp add: log_divide)
  have three: "3 \<le> ?l"
  proof -
    have "log 2 8 \<le> log 2 (T/a)" using a by (simp add: field_simps)
    moreover have "log 2 (8::real) = 3" by (simp add: log_nat_power[of 2 2 3, simplified] numeral_eq_Suc)
    ultimately show ?thesis by simp
  qed
  have pa: "log 2 p \<le> log 2 a + 1"
  proof -
    have "log 2 p \<le> log 2 (2*a)" using a by simp
    then show ?thesis using a by (simp add: log_mult)
  qed
  have gap: "?l - 1 \<le> log 2 T - log 2 p" using l pa by linarith
  have l1: "0 \<le> ?l - 1" using three by linarith
  have cred: "a*(?l - 1) \<le> p*(log 2 T - log 2 p)"
    by (rule mult_mono[OF a(2) gap _ l1]) (use a in simp)
  have l23: "a*?l \<le> (3/2)*(a*(?l - 1))" using three a by (simp add: algebra_simps)
  have af: "a*f \<le> a*?l" using f a by simp
  show "z \<le> a*f*G/(12*L) \<Longrightarrow> G*z \<le> 32*(p*(log 2 T - log 2 p))"
  proof -
    assume z: "z \<le> a*f*G/(12*L)"
    have "G*z \<le> G*(a*f*G/(12*L))" by (rule mult_left_mono[OF z GL(3)])
    also have "\<dots> = G^2*(a*f)/(12*L)" by (simp add: power2_eq_square)
    also have "\<dots> \<le> (256*L)*(a*f)/(12*L)"
      by (rule divide_right_mono[OF mult_right_mono[OF GL(1)]]) (use a fz GL in simp_all)
    also have "\<dots> = (64/3)*(a*f)" using GL(2) by simp
    also have "\<dots> \<le> (64/3)*((3/2)*(a*(?l - 1)))" using af l23 by simp
    also have "\<dots> \<le> 32*(p*(log 2 T - log 2 p))" using cred by simp
    finally show ?thesis .
  qed
  show "p - a \<le> a*f/(24*L) \<Longrightarrow> G \<le> L \<Longrightarrow> G*(p - a) \<le> p*(log 2 T - log 2 p)"
  proof -
    assume e: "p - a \<le> a*f/(24*L)" and g: "G \<le> L"
    have "G*(p - a) \<le> G*(a*f/(24*L))" by (rule mult_left_mono[OF e GL(3)])
    also have "\<dots> \<le> L*(a*f/(24*L))" by (rule mult_right_mono[OF g]) (use a fz GL in simp)
    also have "\<dots> = (a*f)/24" using GL(2) by simp
    also have "\<dots> \<le> a*(?l - 1)"
    proof -
      have n: "0 \<le> a*(?l - 1)" using a l1 by simp
      show ?thesis using af l23 n by linarith
    qed
    also have "\<dots> \<le> p*(log 2 T - log 2 p)" by (rule cred)
    finally show ?thesis .
  qed
qed

subsection \<open>Thin bands\<close>

context settled_balls
begin

lemma prefix_band_vol:
  assumes "lo + w \<le> r" "r + w \<le> hi" "hi \<le> 2*D"
  shows "vol (prefix_band pts r w) \<le> vol (ball hi) - vol (ball lo)"
proof -
  have w: "w \<le> r" using assms(1) by simp
  have eq: "prefix_band pts r w = ball (r+w) - ball (r-w)"
    using prefix_facts(1)[of "r+w"] prefix_facts(1)[of "r-w"] assms w by (simp add: prefix_band_def)
  have lo: "lo \<le> r - w" using assms(1) by simp
  have sub: "ball (r+w) - ball (r-w) \<subseteq> ball hi - ball lo"
    using ball_mono[of "r+w" hi] ball_mono[OF lo] assms(2) by auto
  have fin: "finite (ball hi)" using finite_subset[OF ball_sub finite] .
  have "vol (ball (r+w) - ball (r-w)) \<le> vol (ball hi - ball lo)"
    by (rule sum_mono2[OF finite_Diff[OF fin] sub]) simp
  also have "\<dots> = vol (ball hi) - vol (ball lo)"
  proof -
    have lohi: "lo \<le> hi" using assms by linarith
    show ?thesis by (rule sum_diff_nat[OF finite_subset[OF ball_mono[OF lohi] fin] ball_mono[OF lohi]])
  qed
  finally show ?thesis unfolding eq .
qed

end

context band_divider
begin

lemma lrad_band_low:
  assumes "bG \<le> i" shows "lrad (i - bG) + lw \<le> lrad i"
proof -
  have "D*(i-bG) + D*bG = D*i" using assms by (simp add: diff_mult_distrib2)
  then show ?thesis using div_sum_le[of "D*(i-bG)" bS "D*bG"] by (simp add: lrad_def lw_eq)
qed

lemma hvrad_band_low:
  assumes "bG \<le> i" shows "hvrad (i - bG) + hw \<le> hvrad i"
proof -
  have e: "hS+(i-bG)+bG = hS+i" using assms by simp
  have "D*(hS+(i-bG)) + D*bG = D*(hS+i)" unfolding e[symmetric] by (simp only: add_mult_distrib2)
  then show ?thesis using div_sum_le[of "D*(hS+(i-bG))" hS "D*bG"] by (simp add: hvrad_def hw_eq)
qed

text \<open>An accepted light cut: its band costs at most a \<open>G/(12L)\<close> fraction of the core times the
  deficit, and the core is less than an eighth of the piece.\<close>
lemma side_trial_thin:
  assumes U: "U\<subseteq>P" "P\<subseteq>V" and s: "s\<in>U"
    and t: "side_trial (G.vol P) (pts out U s) = Some (A,B,Z)"
  shows "G.vol Z \<le> G.vol A * (deficit (G.vol P) (G.vol A) * bG) div (12*L)" "8 * G.vol A < G.vol P"
proof -
  have UV: "U\<subseteq>V" using U by blast
  interpret S: settled_balls E c U s out D mass "pts out U s" by (rule traces[OF UV s])
  let ?T = "G.vol P" and ?ps = "pts out U s"
  let ?s = "\<lambda>i. prefix_weight mass ?ps (lrad i)"
  have vol_eq: "S.vol X = G.vol X" for X by (simp add: G.vol_def)
  have sv: "?s i = G.vol (S.ball (lrad i))" if "i \<le> bS" for i
    using S.prefix_facts(2)[of "lrad i"] lrad_le[OF that] by (simp add: vol_eq)
  have mono: "?s i \<le> ?s (Suc i)" for i by (rule prefix_weight_mono[OF lrad_mono]) simp
  have mono': "?s i \<le> ?s j" if "i \<le> j" for i j using lift_Suc_mono_le[of ?s, OF mono that] .
  have pos: "0 < ?s 0" using sv[of 0] S.center_mass[of "lrad 0"] by (simp add: vol_eq)
  have T: "?T \<le> 2^L" using G.vol_mono[OF U(2) subset_refl] G.mass_U by (simp add: G.vol_def)
  have b: "0 < b" using b_pos by simp
  obtain z where ch: "choose_band L ?T bG ?s bN = Some z" and zc: "case z of
      Heavy_Block k \<Rightarrow> k<bN \<and> (?T+7) div 8 \<le> ?s (4*bG*Suc k)
    | Light_Cut k i \<Rightarrow> k<bN \<and> ?s (4*bG*Suc k) < (?T+7) div 8 \<and>
        4*bG*k+bG \<le> i \<and> i < 4*bG*k+3*bG \<and> band_cut_test L ?T bG ?s i"
    using choose_band_total[OF params_pos(6) params_pos(1) b T pos mono jump] unfolding bN_def[symmetric]
    by blast
  obtain k i where z: "z = Light_Cut k i" and A: "A = prefix_ball ?ps (lrad i)"
      and Z: "Z = prefix_band ?ps (lrad i) lw"
    using t ch by (cases z) (auto simp: side_trial_def light_pick_def)
  have k: "k<bN" "?s (4*bG*Suc k) < (?T+7) div 8" "4*bG*k+bG \<le> i" "i < 4*bG*k+3*bG"
    "band_cut_test L ?T bG ?s i" using zc by (simp_all add: z)
  have end_le: "4*bG*Suc k \<le> bS" unfolding bS_def by (rule mult_le_mono2) (use k(1) in simp)
  have ib: "i + bG \<le> bS" "i \<le> 4*bG*Suc k" "bG \<le> i" using k(3,4) end_le by simp_all
  have va: "G.vol A = ?s i"
    using sv[of i] S.prefix_facts(1)[of "lrad i"] lrad_le[of i] ib by (simp add: A)
  have band: "G.vol Z \<le> ?s (i + bG) - ?s (i - bG)"
  proof -
    have "S.vol (prefix_band ?ps (lrad i) lw) \<le> S.vol (S.ball (lrad (i+bG))) - S.vol (S.ball (lrad (i-bG)))"
      by (rule S.prefix_band_vol) (use lrad_band_low[OF ib(3)] lrad_band[of i] lrad_le[OF ib(1)] in simp_all)
    then show ?thesis using sv[OF ib(1)] sv[of "i-bG"] ib by (simp add: Z vol_eq)
  qed
  show "G.vol Z \<le> G.vol A * (deficit ?T (G.vol A) * bG) div (12*L)"
    unfolding va using band k(5) unfolding band_cut_test_def by linarith
  have "G.vol A \<le> ?s (4*bG*Suc k)" unfolding va by (rule mono'[OF ib(2)])
  then show "8 * G.vol A < ?T" using k(2) by linarith
qed

text \<open>A heavy band lies inside one block, which grows by at most \<open>T/H\<close>.\<close>
lemma heavy_band_vol:
  assumes UV: "U\<subseteq>V" and s: "s\<in>U" and top: "prefix_weight mass (pts out U s) (hvrad hS) \<le> T"
  shows "G.vol (prefix_band (pts out U s) (hvrad (heavy_pick T (pts out U s))) hw) \<le> T div bH"
proof -
  interpret S: settled_balls E c U s out D mass "pts out U s" by (rule traces[OF UV s])
  let ?ps = "pts out U s" and ?i = "heavy_pick T (pts out U s)"
  let ?s = "\<lambda>j. prefix_weight mass ?ps (hvrad j)"
  have vol_eq: "S.vol X = G.vol X" for X by (simp add: G.vol_def)
  obtain k where k: "k<bH" "4*bG*k+bG \<le> ?i" "?i < 4*bG*k+3*bG" "?s (4*bG*Suc k) - ?s (4*bG*k) \<le> T div bH"
    using heavy_pick_found[OF top] by blast
  have end_le: "4*bG*Suc k \<le> hS" unfolding hS_def by (rule mult_le_mono2) (use k(1) in simp)
  have sv: "?s j = G.vol (S.ball (hvrad j))" if "j \<le> hS" for j
    using S.prefix_facts(2)[of "hvrad j"] hvrad_le[OF that] by (simp add: vol_eq)
  have i1: "4*bG*k \<le> ?i - bG" "bG \<le> ?i" "?i + bG \<le> 4*bG*Suc k" using k(2,3) by simp_all
  have lo: "hvrad (4*bG*k) + hw \<le> hvrad ?i"
    using hvrad_band_low[OF i1(2)] hvrad_mono[OF i1(1)] by linarith
  have hi: "hvrad ?i + hw \<le> hvrad (4*bG*Suc k)"
    using hvrad_band[of ?i] hvrad_mono[OF i1(3)] by linarith
  have "S.vol (prefix_band ?ps (hvrad ?i) hw) \<le> S.vol (S.ball (hvrad (4*bG*Suc k))) - S.vol (S.ball (hvrad (4*bG*k)))"
    by (rule S.prefix_band_vol[OF lo hi hvrad_le[OF end_le]])
  then show ?thesis using sv[OF end_le] sv[of "4*bG*k"] end_le k(4) by (simp add: vol_eq)
qed

subsection \<open>The ledger of the collector\<close>

definition trial_thin :: "nat set \<Rightarrow> (nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial) \<Rightarrow> bool" where
  "trial_thin P tr \<longleftrightarrow> (\<forall>U W s out A B Z. U\<subseteq>P \<longrightarrow> W\<subseteq>P \<longrightarrow> s\<in>U\<inter>W \<longrightarrow> tr U W s = Band_Cut out A B Z \<longrightarrow>
     G.vol Z \<le> G.vol A * (deficit (G.vol P) (G.vol A) * bG) div (12*L) \<and> 8 * G.vol A < G.vol P)"

definition cut_bill_ok :: "nat set \<Rightarrow> nat set \<times> nat set \<times> nat set \<Rightarrow> bool" where
  "cut_bill_ok P x \<longleftrightarrow> (case x of (A,B,Z) \<Rightarrow> A \<subseteq> B \<and> B \<subseteq> P \<and> Z \<subseteq> P \<and> 0 < G.vol A \<and> 24*G.vol B \<le> 25*G.vol A \<and>
     8 * G.vol A < G.vol P \<and> G.vol Z \<le> G.vol A * (deficit (G.vol P) (G.vol A) * bG) div (12*L) \<and>
     G.vol B - G.vol A \<le> fraction (G.vol A) (bits (G.vol P div G.vol A) - 1) (24*L))"

text \<open>The cores of the winning side are disjoint and leave the remainder, so their masses and
  the remainder add up to the piece.\<close>
lemma collect_ledger:
  assumes run: "band_collect G.vol P btr cs U W = Some (Band_Side side xs R)"
    and sub: "U \<subseteq> P" "W \<subseteq> P" and P: "P \<subseteq> V" and ok: "trial_ok P btr" and thin: "trial_thin P btr"
  shows "R \<subseteq> (if side then U else W) \<and>
    G.vol (if side then U else W) = G.vol R + sum_list (map (G.vol \<circ> fst) xs) \<and>
    (\<forall>x\<in>set xs. cut_bill_ok P x)"
using run sub proof (induction cs arbitrary: U W xs)
  case Nil
  then have "xs = [] \<and> R = (if side then U else W)" by (auto split: if_splits)
  then show ?case by simp
next
  case (Cons s ss)
  note run = Cons.prems(1)
  show ?case
  proof (cases "4*G.vol U\<le>3*G.vol P \<or> 4*G.vol W\<le>3*G.vol P")
    case True
    then have "xs = [] \<and> R = (if side then U else W)" using run by (auto split: if_splits)
    then show ?thesis by simp
  next
    case big: False
    show ?thesis
    proof (cases "s\<in>U\<inter>W")
      case False
      then have "band_collect G.vol P btr ss U W = Some (Band_Side side xs R)" using run big by simp
      then show ?thesis by (rule Cons.IH[OF _ Cons.prems(2,3)])
    next
      case su: True
      show ?thesis
      proof (cases "btr U W s")
        case Band_Heavy then show ?thesis using run big su by simp
      next
        case (Band_Cut out A B Z)
        note cs = trial_ok_cases(2)[OF ok Cons.prems(2,3) su Band_Cut]
        have th: "G.vol Z \<le> G.vol A * (deficit (G.vol P) (G.vol A) * bG) div (12*L)" "8 * G.vol A < G.vol P"
          using thin Cons.prems(2,3) su Band_Cut unfolding trial_thin_def by blast+
        let ?S = "if out then U else W"
        have AS: "A \<subseteq> B" "B \<subseteq> ?S" "?S \<subseteq> P" using cs Cons.prems(2,3) by auto
        have gain: "G.vol B - G.vol A \<le> fraction (G.vol A) (bits (G.vol P div G.vol A) - 1) (24*L)"
          using cs by blast
        have pad: "24*G.vol B \<le> 25*G.vol A" by (rule integer_light_pad[OF G.vol_le[OF P] G.L_pos gain])
        have ZS: "Z \<subseteq> P" using cs AS(3) unfolding band_def by auto
        have "1 \<le> G.vol A" by (rule G.vol_pos) (use cs AS P in blast)+
        then have Apos: "0 < G.vol A" by simp
        have cut_ok: "cut_bill_ok P (A,B,Z)" unfolding cut_bill_ok_def using AS gain pad th ZS Apos by auto
        have split: "G.vol ?S = G.vol A + G.vol (?S - A)"
        proof -
          have "G.vol (?S - A) = G.vol ?S - G.vol A" by (rule G.vol_diff) (use AS P in blast)+
          moreover have "G.vol A \<le> G.vol ?S" by (rule G.vol_mono) (use AS P in blast)+
          ultimately show ?thesis by simp
        qed
        let ?rec = "if out then band_collect G.vol P btr ss (U-A) W else band_collect G.vol P btr ss U (W-A)"
        obtain r' where rec: "?rec = Some r'" and j: "join_cut out (A,B,Z) r' = Band_Side side xs R"
          using run big su Band_Cut by (auto split: if_splits)
        obtain xs' where r': "r' = Band_Side side xs' R" and xs: "xs = (if out = side then (A,B,Z)#xs' else xs')"
          using j by (cases r') auto
        show ?thesis
        proof (cases out)
          case True
          have rec1: "band_collect G.vol P btr ss (U-A) W = Some (Band_Side side xs' R)" using rec r' True by simp
          have ih: "R \<subseteq> (if side then U-A else W) \<and>
              G.vol (if side then U-A else W) = G.vol R + sum_list (map (G.vol \<circ> fst) xs') \<and>
              (\<forall>x\<in>set xs'. cut_bill_ok P x)"
            by (rule Cons.IH[OF rec1 _ Cons.prems(3)]) (use Cons.prems(2) in blast)
          show ?thesis using ih xs True split cut_ok by (cases side) (auto simp: comp_def)
        next
          case False
          have rec1: "band_collect G.vol P btr ss U (W-A) = Some (Band_Side side xs' R)" using rec r' False by simp
          have ih: "R \<subseteq> (if side then U else W-A) \<and>
              G.vol (if side then U else W-A) = G.vol R + sum_list (map (G.vol \<circ> fst) xs') \<and>
              (\<forall>x\<in>set xs'. cut_bill_ok P x)"
            by (rule Cons.IH[OF rec1 Cons.prems(2)]) (use Cons.prems(3) in blast)
          show ?thesis using ih xs False split cut_ok by (cases side) (auto simp: comp_def)
        qed
      qed
    qed
  qed
qed

subsection \<open>The merge bill of a node\<close>

lemma bill_params: "b * bN \<le> 87*L" "bG^2 \<le> 256*L" "b * bG \<le> 16*L" "bG \<le> L" "b \<le> bG" "b \<le> L"
  "b * bH \<le> 385*L" "b * bG * Discrete.sqrt L \<le> 16*L" "b * Discrete.sqrt L \<le> 16*L"
proof -
  let ?x = "(2::nat)^b"
  note pb = band_parameter_bounds[OF refl L_band bG_def refl]
  show "b * bN \<le> 87*L" using pb(2) by (simp add: bN_def)
  show "bG^2 \<le> 256*L" by (rule pb(3))
  have x4: "16 \<le> ?x^4"
  proof -
    have "(2::nat)^4 \<le> (2^b)^4" by (rule power_mono) (use b_pos in \<open>simp_all add: self_le_power\<close>)
    then show ?thesis by simp
  qed
  have "b*bG*1 \<le> b*bG*?x^4" by (rule mult_le_mono2) (use x4 in simp)
  then have "b*bG \<le> b*bG*?x^4" by (simp only: mult_1_right)
  then show bg: "b * bG \<le> 16*L" using pb(4) by (rule le_trans)
  have "16*bG \<le> ?x^4 * bG" using x4 by simp
  also have "\<dots> \<le> b*bG*?x^4" using mult_le_mono1[OF b_pos, of "bG*?x^4"] by (simp add: mult_ac)
  finally have "16*bG \<le> b*bG*?x^4" .
  then have "16*bG \<le> 16*L" using pb(4) by (rule le_trans)
  then show gl: "bG \<le> L" by simp
  have "b < 2^b" by (rule less_exp)
  also have "\<dots> \<le> bG" unfolding bG_def by (simp add: power2_eq_square)
  finally show bb: "b \<le> bG" by simp
  show bl: "b \<le> L" using bb gl by simp
  have "bH * bG \<le> 384*L + bG - 1" unfolding bH_def by (rule div_times_less_eq_dividend)
  then have div: "bH * bG \<le> 384*L + bG" by simp
  have "bG * (b * bH) = b * (bH * bG)" by (simp add: mult_ac)
  also have "\<dots> \<le> b * (384*L + bG)" by (rule mult_le_mono2[OF div])
  also have "\<dots> = (b*384)*L + b*bG" by (simp add: algebra_simps)
  also have "\<dots> \<le> (bG*384)*L + bG*L" by (intro add_le_mono mult_le_mono1) (use bb bl in simp_all)
  also have "\<dots> = bG * (385*L)" by (simp add: algebra_simps)
  finally show "b * bH \<le> 385*L" using params_pos(1) by simp
  have l2: "L = (?x^4)^2" unfolding L_band by (simp flip: power_mult)
  have sq: "Discrete.sqrt L = ?x^4" unfolding l2 by (rule Discrete.sqrt_inverse_power2)
  show q: "b * bG * Discrete.sqrt L \<le> 16*L" using pb(4) unfolding sq .
  have "b * Discrete.sqrt L * 1 \<le> b * Discrete.sqrt L * bG" by (rule mult_le_mono2) (use params_pos(1) in simp)
  then have "b * Discrete.sqrt L \<le> b * bG * Discrete.sqrt L" by (simp add: mult_ac)
  then show "b * Discrete.sqrt L \<le> 16*L" using q by (rule le_trans)
qed

text \<open>The children of a node cover it and each earns an eighth of its mass.\<close>
lemma kids_credit:
  assumes P: "P\<subseteq>V" and "kids_ok P ks"
  shows "real (G.vol P) \<le> 8 * node_credit (G.vol P) d G.vol ks"
proof -
  have each: "real (G.vol B) / 8 \<le> size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real e)"
    if "(B,e)\<in>set ks" for B e
  proof (rule kid_credit_eighth)
    have k: "B \<subseteq> P" "1 \<le> e" "e \<le> d" "8*G.vol B \<le> 7*G.vol P \<or> 2*e \<le> d" using assms that by blast+
    show "0 \<le> real (G.vol B)" by simp
    show "real (G.vol B) \<le> real (G.vol P)" using G.vol_mono[OF k(1) P] by simp
    show "1 \<le> real e" "real e \<le> real d" using k by simp_all
    show "8 * real (G.vol B) \<le> 7 * real (G.vol P) \<or> 2 * real e \<le> real d" using k(4) by linarith
  qed
  have cov: "G.vol P \<le> (\<Sum>(B,e)\<leftarrow>ks. G.vol B)" using assms by blast
  have "real (G.vol P) \<le> real (\<Sum>(B,e)\<leftarrow>ks. G.vol B)" using cov by (simp only: of_nat_le_iff)
  also have "\<dots> = (\<Sum>(B,e)\<leftarrow>ks. real (G.vol B))" unfolding case_prod_unfold by (rule real_sum_list)
  finally have "real (G.vol P) \<le> (\<Sum>(B,e)\<leftarrow>ks. real (G.vol B))" .
  also have "\<dots> = 8 * (\<Sum>(B,e)\<leftarrow>ks. real (G.vol B) / 8)" by (simp add: sum_list_const_mult[symmetric] case_prod_unfold)
  also have "\<dots> \<le> 8 * node_credit (G.vol P) d G.vol ks"
    by (intro mult_left_mono sum_list_mono) (use each in auto)
  finally show ?thesis .
qed

lemma vol_Un_le: "finite X \<Longrightarrow> finite Y \<Longrightarrow> G.vol (X \<union> Y) \<le> G.vol X + G.vol Y"
  using sum.union_inter[of X Y "(!) mass"] unfolding G.vol_def by linarith

lemma vol_Int_le: "finite Y \<Longrightarrow> G.vol (X \<inter> Y) \<le> G.vol Y"
  unfolding G.vol_def by (rule sum_mono2) auto

lemma vol_Union_le:
  "\<forall>x\<in>set xs. finite (f x) \<Longrightarrow> G.vol (\<Union>(set (map f xs))) \<le> sum_list (map (G.vol \<circ> f) xs)"
proof (induction xs)
  case Nil then show ?case by (simp add: G.vol_def)
next
  case (Cons x xs)
  have "finite (\<Union>(set (map f xs)))" using Cons.prems by auto
  then show ?case using vol_Un_le[of "f x" "\<Union>(set (map f xs))"] Cons by auto
qed

lemma credit_nonneg:
  assumes "B \<subseteq> P" "P \<subseteq> V"
  shows "0 \<le> size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real d)"
proof (cases "G.vol B = 0")
  case False
  have "G.vol B \<le> G.vol P" by (rule G.vol_mono[OF assms])
  then have "log 2 (real (G.vol B)) \<le> log 2 (real (G.vol P))" using False by simp
  then show ?thesis by (simp add: size_diameter_credit_def)
qed (simp add: size_diameter_credit_def)

text \<open>A cut pays for its band and its pad from the credit of the pad.\<close>
lemma cut_credit:
  assumes P: "P\<subseteq>V" and x: "cut_bill_ok P (A,B,Z)"
  shows "real bG * real (G.vol Z) \<le> 32 * size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real d)"
    "real bG * (real (G.vol B) - real (G.vol A)) \<le> size_diameter_credit (real (G.vol P)) (real d) (real (G.vol B)) (real d)"
proof -
  let ?T = "G.vol P" and ?a = "G.vol A" and ?p = "G.vol B" and ?z = "G.vol Z"
  have c: "A \<subseteq> B" "B \<subseteq> P" "0 < ?a" "24*?p \<le> 25*?a" "8*?a < ?T"
    "?z \<le> ?a * (deficit ?T ?a * bG) div (12*L)"
    "?p - ?a \<le> fraction ?a (bits (?T div ?a) - 1) (24*L)"
    using x unfolding cut_bill_ok_def prod.case by blast+
  have cr: "size_diameter_credit (real ?T) (real d) (real ?p) (real d) = real ?p * (log 2 (real ?T) - log 2 (real ?p))"
    unfolding size_diameter_credit_def by simp
  have ap: "?a \<le> ?p" by (rule G.vol_mono[OF c(1)]) (use c(2) P in blast)
  have Lp: "0 < L" by (rule params_pos(6))
  let ?f = "real (deficit ?T ?a)"
  have q: "0 < ?T div ?a" using c(3,5) by (simp add: div_greater_zero_iff)
  have f: "?f \<le> log 2 (real ?T / real ?a)"
  proof -
    have "?f \<le> log 2 (real (?T div ?a))" unfolding deficit_def by (rule bits_minus_one_le_log[OF q])
    also have "\<dots> \<le> log 2 (real ?T / real ?a)"
      using q c(3) real_of_nat_div4[of ?T ?a] by (subst log_le_cancel_iff) auto
    finally show ?thesis .
  qed
  have GL: "real bG^2 \<le> 256*real L" "0 < real L" "0 \<le> real bG"
  proof -
    have "real (bG^2) \<le> real (256*L)" using bill_params(2) by (simp only: of_nat_le_iff)
    then show "real bG^2 \<le> 256*real L" by simp
  qed (use Lp in simp_all)
  have ar: "0 < real ?a" "real ?a \<le> real ?p" "24*real ?p \<le> 25*real ?a" "8*real ?a < real ?T"
    using c(3,4,5) ap by simp_all
  note bc = band_credit[OF ar f _ GL]
  have z: "real ?z \<le> real ?a * ?f * real bG / (12*real L)"
  proof -
    have "real ?z \<le> real (?a * (deficit ?T ?a * bG) div (12*L))" using c(6) by simp
    also have "\<dots> \<le> real (?a * (deficit ?T ?a * bG)) / real (12*L)" by (rule real_of_nat_div4)
    finally show ?thesis by (simp add: mult.assoc)
  qed
  show "real bG * real ?z \<le> 32 * size_diameter_credit (real ?T) (real d) (real ?p) (real d)"
    unfolding cr by (rule bc(1)[OF _ z]) simp
  have e: "real ?p - real ?a \<le> real ?a * ?f / (24*real L)"
  proof -
    have "real ?p - real ?a = real (?p - ?a)" using ap by simp
    also have "\<dots> \<le> real (?a * deficit ?T ?a div (24*L))" using c(7) by (simp add: fraction_eq deficit_def)
    also have "\<dots> \<le> real (?a * deficit ?T ?a) / real (24*L)" by (rule real_of_nat_div4)
    finally show ?thesis by simp
  qed
  have gl: "real bG \<le> real L" using bill_params(4) by simp
  show "real bG * (real ?p - real ?a) \<le> size_diameter_credit (real ?T) (real d) (real ?p) (real d)"
    unfolding cr by (rule bc(2)[OF _ e gl]) simp
qed

lemma sum_list_real_mono:
  "(\<And>x. x \<in> set xs \<Longrightarrow> f x \<le> g x) \<Longrightarrow> sum_list (map f xs) \<le> (sum_list (map g xs) :: real)"
  by (rule sum_list_mono) blast

lemma cast_bill:
  assumes "(x::nat) \<le> 513*g*n*(u+i) + 513*n*(2*t+z)"
  shows "real x \<le> 513*real n*(real g*(real u + real i) + 2*real t + real z)"
proof -
  have "real x \<le> real (513*g*n*(u+i) + 513*n*(2*t+z))" using assms by (simp only: of_nat_le_iff)
  then show ?thesis by (simp add: algebra_simps)
qed

text \<open>The merges of a light node: the bands and pads of its cuts are paid by the credit of
  the pads, and the parent mass by the credit of all children.\<close>
lemma light_bill:
  assumes P: "P\<subseteq>V" and run: "band_collect G.vol P btr (sorted_list_of_set P) P P = Some (Band_Side side xs R)"
    and ok: "trial_ok P btr" and thin: "trial_thin P btr"
    and law: "band_lawful E c d (Band_Node P (map (\<lambda>B. (B, d)) (side_kids side xs R)) lt (128*bS) (side_outs side xs R) lw (512*bN))"
    and kids: "kids_ok P (map (\<lambda>B. (B, d)) (side_kids side xs R))"
  shows "real (merge_bill G.vol (Band_Node P (map (\<lambda>B. (B, d)) (side_kids side xs R)) lt (128*bS) (side_outs side xs R) lw (512*bN)))
    \<le> 73872 * real bN * node_credit (G.vol P) d G.vol (map (\<lambda>B. (B, d)) (side_kids side xs R))"
proof -
  let ?ks = "side_kids side xs R" and ?outs = "side_outs side xs R" and ?T = "G.vol P"
  let ?U = "band_union ?outs"
  let ?cr = "\<lambda>B. size_diameter_credit (real ?T) (real d) (real (G.vol B)) (real d)"
  let ?C = "node_credit ?T d G.vol (map (\<lambda>B. (B, d)) ?ks)"
  let ?Zs = "sum_list (map (\<lambda>x. G.vol (snd (snd x))) xs)"
  let ?X = "sum_list (map (\<lambda>x. real (G.vol (fst (snd x))) - real (G.vol (fst x))) xs)"
  let ?I = "sum_list (map (\<lambda>K. G.vol (K \<inter> ?U)) ?ks)"
  have fin: "finite P" using G.finite_sub[OF P] .
  have led: "R \<subseteq> P" "?T = G.vol R + sum_list (map (G.vol \<circ> fst) xs)" "\<forall>x\<in>set xs. cut_bill_ok P x"
    using collect_ledger[OF run subset_refl subset_refl P ok thin] by simp_all
  have xok: "cut_bill_ok P (fst x, fst (snd x), snd (snd x))" if "x\<in>set xs" for x
    using led(3) that by simp
  have xsub: "fst (snd x) \<subseteq> P" "snd (snd x) \<subseteq> P" if "x\<in>set xs" for x
    using xok[OF that] unfolding cut_bill_ok_def by auto
  note cc = cut_credit[OF P xok]
  have crx: "0 \<le> ?cr (fst (snd x))" if "x\<in>set xs" for x by (rule credit_nonneg[OF xsub(1)[OF that] P])
  have crR: "0 \<le> ?cr R" by (rule credit_nonneg[OF led(1) P])
  \<comment> \<open>The credit of the node.\<close>
  have C: "?C = sum_list (map (\<lambda>x. ?cr (fst (snd x))) xs) + ?cr R"
    by (simp add: comp_def side_kids_sum)
  have Cx: "sum_list (map (\<lambda>x. ?cr (fst (snd x))) xs) \<le> ?C" using C crR by simp
  have C0: "0 \<le> ?C" using C crR sum_list_nonneg[of "map (\<lambda>x. ?cr (fst (snd x))) xs"] crx by fastforce
  \<comment> \<open>The bands.\<close>
  have U: "?U = \<Union>(set (map (snd \<circ> snd) xs))" by (rule side_outs_union)
  have UP: "?U \<subseteq> P" unfolding U using xsub(2) by auto
  have Uz: "G.vol ?U \<le> ?Zs"
    unfolding U using vol_Union_le[of xs "snd \<circ> snd"] xsub(2) G.finite_sub[OF order_trans[OF _ P]]
    by (simp add: comp_def)
  have outs: "sum_list (map (G.vol \<circ> snd) ?outs) = ?T + ?Zs"
    unfolding side_outs_sum led(2) by (simp add: sum_list_addf comp_def)
  \<comment> \<open>The inner merge scans the bands in every child.\<close>
  have ref: "padded_refinement E c lt P ?ks" using law by (simp add: band_lawful_def comp_def)
  have inc: "?I + ?T \<le> G.vol ?U + (sum_list (map (\<lambda>x. G.vol (fst (snd x))) xs) + G.vol R)"
  proof -
    have "sum_list (map (\<lambda>K. sum ((!) mass) (K \<inter> ?U)) ?ks) + sum ((!) mass) P
        \<le> sum ((!) mass) (P \<inter> ?U) + sum_list (map (sum ((!) mass)) ?ks)"
      by (rule inner_cover_incidence[OF ref fin])
    moreover have "P \<inter> ?U = ?U" using UP by blast
    ultimately show ?thesis by (simp add: G.vol_def[abs_def] side_kids_sum)
  qed
  have inner: "real ?I \<le> real (G.vol ?U) + ?X"
  proof -
    have "real ?I + real ?T \<le> real (G.vol ?U) + (sum_list (map (\<lambda>x. real (G.vol (fst (snd x)))) xs) + real (G.vol R))"
      using inc by (simp only: of_nat_add[symmetric] of_nat_le_iff real_sum_list[symmetric])
    moreover have "real ?T = real (G.vol R) + sum_list (map (\<lambda>x. real (G.vol (fst x))) xs)"
      using led(2) by (simp add: real_sum_list comp_def)
    ultimately show ?thesis by (simp add: sum_list_subtractf)
  qed
  \<comment> \<open>The charges.\<close>
  have band: "real bG * real ?Zs \<le> 32 * ?C"
  proof -
    have "real bG * real ?Zs = sum_list (map (\<lambda>x. real bG * real (G.vol (snd (snd x)))) xs)"
      by (simp add: real_sum_list sum_list_const_mult)
    also have "\<dots> \<le> sum_list (map (\<lambda>x. 32 * ?cr (fst (snd x))) xs)"
      by (rule sum_list_real_mono) (rule cc(1))
    also have "\<dots> \<le> 32 * ?C" using Cx by (simp add: sum_list_const_mult)
    finally show ?thesis .
  qed
  have extra: "real bG * ?X \<le> 32 * ?C"
  proof -
    have "real bG * ?X = sum_list (map (\<lambda>x. real bG * (real (G.vol (fst (snd x))) - real (G.vol (fst x)))) xs)"
      by (simp add: sum_list_const_mult)
    also have "\<dots> \<le> sum_list (map (\<lambda>x. ?cr (fst (snd x))) xs)"
      by (rule sum_list_real_mono) (rule cc(2))
    also have "\<dots> \<le> 32 * ?C" using Cx C0 by linarith
    finally show ?thesis .
  qed
  have parent: "real ?T \<le> 8 * ?C" by (rule kids_credit[OF P kids])
  have G1: "1 \<le> real bG" using params_pos(1) by simp
  have charge: "real bG * (real (G.vol ?U) + real ?I) + 2 * real ?T + real ?Zs \<le> (16 + 4*32) * ?C"
    by (rule two_merge_charge[OF _ _ G1 band extra parent _ inner]) (use Uz in simp_all)
  \<comment> \<open>The bill.\<close>
  have kI: "sum_list (map (\<lambda>(K,e). G.vol (K \<inter> ?U)) (map (\<lambda>B. (B, d)) ?ks)) = ?I" by (simp add: comp_def)
  have bill: "merge_bill G.vol (Band_Node P (map (\<lambda>B. (B, d)) ?ks) lt (128*bS) ?outs lw (512*bN))
      = Suc (128*bS) * (G.vol ?U + ?I) + Suc (512*bN) * (2 * ?T + ?Zs)"
    unfolding merge_bill_def band_node.case kI outs by simp
  have r1: "Suc (128*bS) \<le> 513*bG*bN" using params_pos(1,2) by (simp add: bS_def)
  have r2: "Suc (512*bN) \<le> 513*bN" using params_pos(2) by simp
  have "merge_bill G.vol (Band_Node P (map (\<lambda>B. (B, d)) ?ks) lt (128*bS) ?outs lw (512*bN))
      \<le> 513*bG*bN * (G.vol ?U + ?I) + 513*bN * (2 * ?T + ?Zs)"
    unfolding bill by (intro add_mono mult_le_mono1 r1 r2)
  then have "real (merge_bill G.vol (Band_Node P (map (\<lambda>B. (B, d)) ?ks) lt (128*bS) ?outs lw (512*bN)))
      \<le> 513*real bN * (real bG * (real (G.vol ?U) + real ?I) + 2 * real ?T + real ?Zs)"
    by (rule cast_bill)
  also have "\<dots> \<le> 513*real bN * ((16 + 4*32) * ?C)" by (rule mult_left_mono[OF charge]) simp
  finally show ?thesis by simp
qed

lemma sum_list_le_length: "(\<And>x. x \<in> set xs \<Longrightarrow> f x \<le> m) \<Longrightarrow> sum_list (map f xs) \<le> length xs * (m::nat)"
  by (induction xs) (auto intro: add_mono)

text \<open>Every piece of a lawful node lies in the node, so each scan is at most the parent mass.\<close>
lemma lawful_bill:
  assumes P: "P\<subseteq>V" and law: "band_lawful E c d (Band_Node P ks t bi outs w bo)"
  shows "merge_bill G.vol (Band_Node P ks t bi outs w bo) \<le>
    Suc bi * (Suc (length ks) * G.vol (band_union outs)) + Suc bo * (Suc (length outs) * G.vol P)"
proof -
  obtain tr where tr: "verts tr = P" "map snd outs = pieces w tr" using law unfolding band_lawful_def by auto
  have sub: "A \<subseteq> P" if "A \<in> snd ` set outs" for A
  proof -
    have "A \<in> set (pieces w tr)" using that tr(2) by (metis list.set_map)
    then obtain k where "k < length (pieces w tr)" "A = pieces w tr ! k" by (metis in_set_conv_nth)
    then show ?thesis using pieces_sub tr(1) by blast
  qed
  let ?U = "band_union outs"
  have UP: "?U \<subseteq> P" unfolding band_union_def using sub by auto
  have finU: "finite ?U" using G.finite_sub[OF order_trans[OF UP P]] .
  have inner: "sum_list (map (\<lambda>(K,e). G.vol (K \<inter> ?U)) ks) \<le> length ks * G.vol ?U"
    by (rule sum_list_le_length) (auto intro: vol_Int_le[OF finU])
  have outer: "sum_list (map (G.vol \<circ> snd) outs) \<le> length outs * G.vol P"
    by (rule sum_list_le_length) (use sub P in \<open>auto intro: G.vol_mono\<close>)
  show ?thesis unfolding merge_bill_def band_node.case
    by (intro add_mono mult_le_mono2) (use inner outer in simp_all)
qed

lemma heavy_top:
  assumes P: "P\<subseteq>V" and s: "s\<in>P"
  shows "prefix_weight mass (pts out P s) (hvrad hS) \<le> G.vol P"
proof -
  interpret S: settled_balls E c P s out D mass "pts out P s" by (rule traces[OF P s])
  have "prefix_weight mass (pts out P s) (hvrad hS) = G.vol (S.ball (2*D))"
    using S.prefix_facts(2)[of "2*D"] hvrad_top by (simp add: G.vol_def)
  also have "\<dots> \<le> G.vol P" by (rule G.vol_mono[OF S.ball_sub P])
  finally show ?thesis .
qed

text \<open>The merges of a heavy node: its two bands are thin, and the parent mass pays the rest.\<close>
lemma heavy_bill:
  assumes P: "P\<subseteq>V" and s: "s\<in>P"
    and law: "band_lawful E c d (band_heavy_node P s)"
    and kids: "kids_ok P (node_kids (band_heavy_node P s))"
  shows "real b * real (merge_bill G.vol (band_heavy_node P s))
    \<le> 10005552 * real L * node_credit (G.vol P) d G.vol (node_kids (band_heavy_node P s))"
proof -
  let ?ps = "pts True P s" and ?qs = "pts False P s" and ?T = "G.vol P"
  define i where "i = heavy_pick ?T ?ps"
  define j where "j = heavy_pick ?T ?qs"
  define oc where "oc = prefix_ball ?ps (hvrad i)"
  define op where "op = prefix_ball ?ps (hvrad (Suc i))"
  define ic where "ic = prefix_ball ?qs (hvrad j)"
  define ip where "ip = prefix_ball ?qs (hvrad (Suc j))"
  define Bp where "Bp = prefix_band ?ps (hvrad i) hw"
  define Bq where "Bq = prefix_band ?qs (hvrad j) hw"
  let ?ks = "[(op - ic, d), (op \<inter> ip, d div 2), (P - oc, d)]"
  let ?outs = "[(Some 0, oc - ic), (None, oc \<inter> Bq), (Some 1, oc \<inter> ic), (None, Bp), (Some (2::nat), P - oc)]"
  have node: "band_heavy_node P s = Band_Node P ?ks ht (128*hS) ?outs hw (512*bH)"
    unfolding band_heavy_node_def Let_def i_def j_def oc_def op_def ic_def ip_def Bp_def Bq_def ..
  have U: "band_union ?outs = (oc \<inter> Bq) \<union> Bp" by (auto simp: band_union_def)
  have fin: "finite Bq" "finite Bp" unfolding Bq_def Bp_def prefix_band_def prefix_ball_def by simp_all
  let ?h = "?T div bH"
  have vq: "G.vol Bq \<le> ?h" unfolding Bq_def j_def by (rule heavy_band_vol[OF P s heavy_top[OF P s]])
  have vp: "G.vol Bp \<le> ?h" unfolding Bp_def i_def by (rule heavy_band_vol[OF P s heavy_top[OF P s]])
  have vU: "G.vol (band_union ?outs) \<le> 2 * ?h"
  proof -
    have "G.vol (band_union ?outs) \<le> G.vol (oc \<inter> Bq) + G.vol Bp"
      unfolding U by (rule vol_Un_le) (use fin in simp_all)
    also have "\<dots> \<le> G.vol Bq + G.vol Bp" using vol_Int_le[OF fin(1), of oc] by simp
    finally show ?thesis using vq vp by simp
  qed
  have lb: "merge_bill G.vol (band_heavy_node P s) \<le> Suc (128*hS) * (4 * G.vol (band_union ?outs)) + Suc (512*bH) * (6 * ?T)"
  proof -
    have l: "Suc (length ?ks) = 4" "Suc (length ?outs) = 6" by simp_all
    show ?thesis unfolding node using lawful_bill[OF P law[unfolded node]] unfolding l .
  qed
  have hh: "bH * ?h \<le> ?T" by (rule times_div_less_eq_dividend)
  have r1: "Suc (128*hS) \<le> 513*(bG*bH)" using params_pos(1,4) by (simp add: hS_def)
  have r2: "Suc (512*bH) \<le> 513*bH" using params_pos(4) by simp
  have i1: "Suc (128*hS) * (4 * G.vol (band_union ?outs)) \<le> 4104 * bG * ?T"
  proof -
    have "Suc (128*hS) * (4 * G.vol (band_union ?outs)) \<le> (513*(bG*bH)) * (8 * ?h)"
      by (rule mult_le_mono[OF r1]) (use vU in simp)
    also have "\<dots> = 4104 * bG * (bH * ?h)" by (simp add: mult_ac)
    also have "\<dots> \<le> 4104 * bG * ?T" by (rule mult_le_mono2[OF hh])
    finally show ?thesis .
  qed
  have i2: "Suc (512*bH) * (6 * ?T) \<le> 3078 * bH * ?T"
  proof -
    have "Suc (512*bH) * (6 * ?T) \<le> (513*bH) * (6 * ?T)" by (rule mult_le_mono1[OF r2])
    then show ?thesis by (simp add: mult_ac)
  qed
  have "b * merge_bill G.vol (band_heavy_node P s) \<le> b * (4104 * bG * ?T + 3078 * bH * ?T)"
    by (rule mult_le_mono2) (use lb i1 i2 in linarith)
  also have "\<dots> = 4104 * (b * bG) * ?T + 3078 * (b * bH) * ?T" by (simp add: algebra_simps)
  also have "\<dots> \<le> 4104 * (16*L) * ?T + 3078 * (385*L) * ?T"
    by (intro add_mono mult_le_mono1 mult_le_mono2 bill_params(3,7))
  also have "\<dots> = 1250694 * L * ?T" by simp
  finally have nat: "b * merge_bill G.vol (band_heavy_node P s) \<le> 1250694 * L * ?T" .
  have par: "real ?T \<le> 8 * node_credit ?T d G.vol (node_kids (band_heavy_node P s))"
    by (rule kids_credit[OF P kids])
  have "real (b * merge_bill G.vol (band_heavy_node P s)) \<le> real (1250694 * L * ?T)"
    using nat by (simp only: of_nat_le_iff)
  then have "real b * real (merge_bill G.vol (band_heavy_node P s)) \<le> 1250694 * real L * real ?T"
    by simp
  also have "\<dots> \<le> 1250694 * real L * (8 * node_credit ?T d G.vol (node_kids (band_heavy_node P s)))"
    by (rule mult_left_mono[OF par]) simp
  finally show ?thesis by simp
qed

theorem band_shape_bill:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d" and ok: "trial_ok P (btr P)" and thin: "trial_thin P (btr P)"
  shows "real b * real (merge_bill G.vol (band_shape btr P))
    \<le> 2^24 * real L * node_credit (G.vol P) d G.vol (node_kids (band_shape btr P))"
proof -
  have corr: "band_lawful E c d (band_shape btr P)" "kids_ok P (node_kids (band_shape btr P))"
    using band_shape_correct[where btr=btr, OF P inv ok] by blast+
  let ?C = "node_credit (G.vol P) d G.vol (node_kids (band_shape btr P))"
  have C0: "0 \<le> ?C" using kids_credit[OF P corr(2)] of_nat_0_le_iff[of "G.vol P"] by linarith
  interpret C: local_division V "(!) mass" L P E c d lt "\<lambda>U W s. local_of (btr P U W s)" "large_balls P"
    by (rule band_collector[OF P ok])
  have fin: "finite P" using G.finite_sub[OF P] .
  have inc: "P\<inter>P\<subseteq>set(sorted_list_of_set P)" using fin by simp
  obtain r where r: "C.collect (sorted_list_of_set P) P P = Some r" and post: "C.cover_post P P r"
    using C.collect_correct[OF subset_refl subset_refl inc] by blast
  let ?run = "band_collect G.vol P (btr P) (sorted_list_of_set P) P P"
  have proj: "map_option project_cover ?run = Some r"
    using band_collect_project[of G.vol P "btr P" "sorted_list_of_set P" P P] r
    by (simp add: C.collect_def)
  then obtain r0 where r0: "?run = Some r0" "project_cover r0 = r" by auto
  show ?thesis
  proof (cases r0)
    case (Band_Center s)
    have re: "r = Heavy_Center s" using r0(2) Band_Center by simp
    have h: "s\<in>P" using post unfolding re by simp
    have shape: "band_shape btr P = band_heavy_node P s" by (simp add: band_shape_def r0(1) Band_Center)
    have "real b * real (merge_bill G.vol (band_shape btr P)) \<le> 10005552 * real L * ?C"
      unfolding shape by (rule heavy_bill[OF P h corr[unfolded shape]])
    also have "\<dots> \<le> 2^24 * real L * ?C" by (intro mult_right_mono) (simp_all add: C0)
    finally show ?thesis .
  next
    case (Band_Side side xs R)
    have shape: "band_shape btr P = Band_Node P (map (\<lambda>B. (B, d)) (side_kids side xs R)) lt (128*bS) (side_outs side xs R) lw (512*bN)"
      by (simp add: band_shape_def r0(1) Band_Side)
    have lb: "real (merge_bill G.vol (band_shape btr P)) \<le> 73872 * real bN * ?C"
      unfolding shape band_node.sel by (rule light_bill[OF P r0(1)[unfolded Band_Side] ok thin corr[unfolded shape band_node.sel]])
    have "real b * real (merge_bill G.vol (band_shape btr P)) \<le> real b * (73872 * real bN * ?C)"
      by (rule mult_left_mono[OF lb]) simp
    also have "\<dots> = 73872 * real (b*bN) * ?C" by (simp add: mult_ac)
    also have "\<dots> \<le> 73872 * real (87*L) * ?C"
    proof -
      have "real (b*bN) \<le> real (87*L)" using bill_params(1) by (simp only: of_nat_le_iff)
      then show ?thesis by (intro mult_right_mono mult_left_mono) (simp_all add: C0)
    qed
    also have "\<dots> \<le> 2^24 * real L * ?C" by (intro mult_right_mono) (simp_all add: C0)
    finally show ?thesis .
  qed
qed

end

context band_csr
begin

lemma budget_trial_thin:
  assumes P: "P\<subseteq>V" shows "B.trial_thin P (budget_trial P)"
  unfolding B.trial_thin_def
proof (intro allI impI)
  fix U W s out A Bc Z assume U: "U\<subseteq>P" and W: "W\<subseteq>P" and s: "s\<in>U\<inter>W"
    and cut: "budget_trial P U W s = Band_Cut out A Bc Z"
  let ?side = "if out then U else W"
  have sub: "?side\<subseteq>P" and elt: "s\<in>?side" using U W s by auto
  have full: "full_side P out ?side s = Side_Light A Bc Z" by (rule band_measured(3)[OF P U W s cut])
  have tr: "B.side_trial (G.vol P) (points out ?side s) = Some (A,Bc,Z)" by (rule side_facts(5)[OF P sub elt full])
  show "G.vol Z \<le> G.vol A * (deficit (G.vol P) (G.vol A) * B.bG) div (12*L) \<and> 8 * G.vol A < G.vol P"
    using B.side_trial_thin[OF sub P elt tr] by blast
qed

text \<open>The bill of a constructed node: its two merges, its budgeted searches (\<open>band_allowance\<close>)
  at \<open>\<surd>L+1\<close> per unit, one unit per vertex for the centers, and the at most seventeen scans of
  the trial that preceded it.\<close>
theorem budget_node_bill:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d"
  shows "real b * (real (merge_bill G.vol (budget_shape P)) +
      real (band_allowance P (sorted_list_of_set P) P P) * real (Suc (Discrete.sqrt L)) + 18 * real (G.vol P))
    \<le> 2^25 * real L * node_credit (G.vol P) d G.vol (node_kids (budget_shape P))"
proof -
  let ?C = "node_credit (G.vol P) d G.vol (node_kids (budget_shape P))" and ?T = "G.vol P"
  let ?a = "band_allowance P (sorted_list_of_set P) P P" and ?Q = "Discrete.sqrt L"
  have kids: "B.kids_ok P (node_kids (budget_shape P))" using budget_shape_correct[OF P inv] by blast
  have par: "real ?T \<le> 8 * ?C" by (rule B.kids_credit[OF P kids])
  have C0: "0 \<le> ?C" using par of_nat_0_le_iff[of ?T] by linarith
  have m: "real b * real (merge_bill G.vol (budget_shape P)) \<le> 2^24 * real L * ?C"
    by (rule B.band_shape_bill[where btr=budget_trial, OF P inv budget_trial_ok[OF P] budget_trial_thin[OF P]])
  have a: "?a \<le> (26*Suc B.bG+8)*?T" by (rule constructor_allowance[OF P])
  have an: "b * (?a * Suc ?Q + 18*?T) \<le> 1428*L*?T"
  proof -
    have "b * (?a * Suc ?Q + 18*?T) \<le> b * ((26*Suc B.bG+8)*?T * Suc ?Q + 18*?T)"
      by (intro mult_le_mono2 add_mono mult_le_mono1 a) simp
    also have "\<dots> = (26*(b*B.bG*?Q) + 26*(b*B.bG) + 34*(b*?Q) + 52*b) * ?T" by (simp add: algebra_simps)
    also have "\<dots> \<le> (26*(16*L) + 26*(16*L) + 34*(16*L) + 52*L) * ?T"
      by (intro mult_le_mono1 add_mono mult_le_mono2 B.bill_params(3,6,8,9))
    also have "\<dots> = 1428*L*?T" by simp
    finally show ?thesis .
  qed
  have "real (b * (?a * Suc ?Q + 18*?T)) \<le> real (1428*L*?T)" using an by (simp only: of_nat_le_iff)
  then have an': "real b * (real ?a * real (Suc ?Q) + 18 * real ?T) \<le> 1428 * real L * real ?T"
    by (simp only: of_nat_mult of_nat_add of_nat_numeral)
  also have "\<dots> \<le> 1428 * real L * (8 * ?C)" by (rule mult_left_mono[OF par]) simp
  finally have a': "real b * (real ?a * real (Suc ?Q) + 18 * real ?T) \<le> 11424 * (real L * ?C)" by simp
  have m': "real b * real (merge_bill G.vol (budget_shape P)) \<le> 2^24 * (real L * ?C)" using m by (simp add: mult.assoc)
  have LC: "0 \<le> real L * ?C" using C0 by simp
  have "real b * (real (merge_bill G.vol (budget_shape P)) + real ?a * real (Suc ?Q) + 18 * real ?T)
      = real b * real (merge_bill G.vol (budget_shape P)) + real b * (real ?a * real (Suc ?Q) + 18 * real ?T)"
    by (simp only: distrib_left add.assoc)
  also have "\<dots> \<le> 2^24 * (real L * ?C) + 11424 * (real L * ?C)" using m' a' by (rule add_mono)
  also have "\<dots> \<le> 2^25 * (real L * ?C)" using LC by simp
  finally show ?thesis by (simp add: mult.assoc)
qed

end

subsection \<open>The bill of one scale\<close>

lemma credit_anti:
  "0 \<le> y \<Longrightarrow> 1 \<le> e' \<Longrightarrow> e' \<le> e \<Longrightarrow> size_diameter_credit M d y e \<le> size_diameter_credit M d y e'"
  unfolding size_diameter_credit_def by (intro mult_left_mono) simp_all

lemma call_inv_clip: "call_inv E c P d \<Longrightarrow> call_inv E c P (min d (4 * card P))"
  unfolding call_inv_def min_def by auto

lemma sum_list_filter_zero:
  "(\<And>x. x \<in> set xs \<Longrightarrow> \<not> p x \<Longrightarrow> f x = 0) \<Longrightarrow> sum_list (map f (filter p xs)) = (sum_list (map f xs) :: 'a::comm_monoid_add)"
  by (induction xs) auto

lemma refinement_union: "padded_refinement E c t P ls \<Longrightarrow> \<Union>(set ls) = P"
  by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)

text \<open>The calls that the solver makes. \<open>band_traced\<close> evaluates \<open>band_regions\<close> and records
  each call with its region, its clipped diameter and the calls that it makes in turn. Its
  answer is the solver's answer, so the recorded tree is the solver's own.\<close>

primrec band_traced where
  "band_traced order trial shape join 0 = (\<lambda>X inc. (NegCycle, Call X (min inc (4*length (order X))) []))"
| "band_traced order trial shape join (Suc k) = (\<lambda>X incoming.
    let vs=order X; d=min incoming (4*length vs) in
    if vs=[] then (Return [], Call X d []) else case trial vs of potential_ops.GNeg \<Rightarrow> (NegCycle, Call X d [])
      | potential_ops.GDone ys \<Rightarrow> (Return ys, Call X d []) | potential_ops.GMore \<Rightarrow>
        (if length vs\<le>16 \<or> d<2 then (NegCycle, Call X d [])
         else (execute_band order join (\<lambda>K e. fst (band_traced order trial shape join k K e)) (shape X d),
           Call X d (map (\<lambda>(K,e). snd (band_traced order trial shape join k K e)) (node_kids (shape X d))))))"

lemma band_traced_answer: "fst (band_traced order trial shape join k X inc) = band_regions order trial shape join k X inc"
proof (induction k arbitrary: X inc)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case by (cases "trial (order X)" rule: potential_ops.gres.exhaust) (simp_all add: Let_def Suc.IH potential_ops.gres.case)
qed

context word_rows
begin

text \<open>The calls of \<open>band_solve c\<close>, by the recursion of \<open>band_regions\<close>: a call builds a node only
  when its trial asks for more, it has more than sixteen vertices and \<open>d \<ge> 2\<close>, and then it calls
  every child. Empty children return at once and are left out.\<close>

fun band_calls :: "(nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat call" where
  "band_calls c 0 X inc = Call X (min inc (4*card X)) []"
| "band_calls c (Suc k) X inc = (let d = min inc (4*card X) in
     if X = {} \<or> trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) \<noteq> potential_ops.GMore
       \<or> card X \<le> 16 \<or> d < 2 then Call X d []
     else Call X d (map (\<lambda>(K,e). band_calls c k K e) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (band_shape_at c X d)))))"

text \<open>A call scans its region at most seventeen times in its trial. A call that builds a node
  also pays the two merges, the budgeted searches at \<open>\<surd>L+1\<close> per unit, and one unit per vertex
  for its centers.\<close>

definition band_bill_at :: "(nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat" where
  "band_bill_at c X d = merge_bill (sum ((!) masses)) (band_shape_at c X d) +
     band_csr.band_allowance masses bandL N st to eid (costs c) (d div 64) (\<lambda>_ h. h) bandb X (sorted_list_of_set X) X X
       * Suc (Discrete.sqrt bandL) + sum ((!) masses) X"

definition call_work :: "(nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat call \<Rightarrow> real" where
  "call_work c s = 17 * real (sum ((!) masses) (piece s)) +
     (if children s = [] then 0 else real (band_bill_at c (piece s) (dpar s)))"

lemma band_calls_top: "piece (band_calls c k X inc) = X" "dpar (band_calls c k X inc) = min inc (4*card X)"
  by (cases k; simp add: Let_def)+

abbreviation "band_trace c k \<equiv> band_traced sorted_list_of_set (trial_region N (st True) (to True) (eid True) (costs c))
   (band_shape_at c) (signed_rows.combine N (st True) (to True) (eid True) (costs c)) k"

lemma empty_call: "tsum (call_work c) (band_calls c k {} e) = 0"
  by (cases k) (simp_all add: tsum.simps call_work_def Let_def)

context fixes c :: "nat\<Rightarrow>nat\<Rightarrow>int" assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v"
begin

lemma node_facts:
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and inv: "call_inv edges c X d" and d: "2\<le>d" "d\<le>4*card X"
  shows "real bandb * (real (band_bill_at c X d) + 17 * real (sum ((!) masses) X))
      \<le> 2^25 * real bandL * node_credit (sum ((!) masses) X) d (sum ((!) masses)) (node_kids (band_shape_at c X d))"
    "(\<forall>(B,e)\<in>set (node_kids (band_shape_at c X d)). B \<subseteq> X \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv edges c B e) \<and>
      sum ((!) masses) X \<le> (\<Sum>(B,e)\<leftarrow>node_kids (band_shape_at c X d). sum ((!) masses) B) \<and>
      (\<Sum>(B,e)\<leftarrow>node_kids (band_shape_at c X d). Phi (real bandL) (real (sum ((!) masses) B)) (real e))
        \<le> Phi (real bandL) (real (sum ((!) masses) X)) (real d)"
proof -
  have "card X\<le>N" using card_mono[OF _ X(1)] by simp
  then have dn: "d\<le>4*N" using d(2) by linarith
  have cr: "csr_regions V masses bandL N st to eid (costs c) edges c d (\<lambda>_ h. h)"
    by (rule band_search_context[OF low d(1) dn])
  have ax: "band_csr_axioms bandL (d div 64) d bandb" by (rule band_csr_axioms.intro) (simp_all add: band_levels_def band_bits_def)
  interpret Bb: band_csr V masses bandL N st to eid "costs c" edges c "d div 64" d "\<lambda>_ h. h" bandb
    using band_csr.intro[OF cr ax] .
  have shape: "band_shape_at c X d = Bb.budget_shape X" by (simp add: band_shape_at_def)
  have vol: "Bb.G.vol = sum ((!) masses)" by (simp add: Bb.G.vol_def[abs_def])
  have eq: "real (band_bill_at c X d) + 17 * real (sum ((!) masses) X) = real (merge_bill (sum ((!) masses)) (Bb.budget_shape X)) +
      real (Bb.band_allowance X (sorted_list_of_set X) X X) * real (Suc (Discrete.sqrt bandL)) + 18 * real (sum ((!) masses) X)"
    by (simp add: band_bill_at_def band_shape_at_def vol algebra_simps del: of_nat_sum)
  show "real bandb * (real (band_bill_at c X d) + 17 * real (sum ((!) masses) X))
      \<le> 2^25 * real bandL * node_credit (sum ((!) masses) X) d (sum ((!) masses)) (node_kids (band_shape_at c X d))"
    unfolding eq shape using Bb.budget_node_bill[OF X(1) inv] unfolding vol .
  show "(\<forall>(B,e)\<in>set (node_kids (band_shape_at c X d)). B \<subseteq> X \<and> 1 \<le> e \<and> e \<le> d \<and> call_inv edges c B e) \<and>
      sum ((!) masses) X \<le> (\<Sum>(B,e)\<leftarrow>node_kids (band_shape_at c X d). sum ((!) masses) B) \<and>
      (\<Sum>(B,e)\<leftarrow>node_kids (band_shape_at c X d). Phi (real bandL) (real (sum ((!) masses) B)) (real e))
        \<le> Phi (real bandL) (real (sum ((!) masses) X)) (real d)"
    using Bb.budget_shape_correct[OF X(1) inv] unfolding shape vol by blast
qed

lemma band_calls_ok:
  assumes "X \<subseteq> V" "1 \<le> inc" "call_inv edges c X inc" "X \<noteq> {}" "s \<in> subtrees (band_calls c k X inc)"
  shows "piece s \<subseteq> V \<and> piece s \<noteq> {} \<and> 1 \<le> dpar s \<and> dpar s \<le> 4*card (piece s) \<and> call_inv edges c (piece s) (dpar s) \<and>
    (children s \<noteq> [] \<longrightarrow> 2 \<le> dpar s \<and>
      map (\<lambda>i. (piece i, dpar i)) (children s) =
        map (\<lambda>(K,e). (K, min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (band_shape_at c (piece s) (dpar s)))))"
using assms proof (induction k arbitrary: X inc s)
  case 0
  have f: "finite X" using 0(1) by (rule finite_subset) simp
  have "1 \<le> card X" using f 0(4) by (simp add: Suc_le_eq card_gt_0_iff)
  then show ?case using 0 call_inv_clip[OF 0(3)] by (simp add: subtrees.simps)
next
  case (Suc k)
  let ?d = "min inc (4*card X)"
  let ?ks = "filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (band_shape_at c X ?d))"
  have f: "finite X" using Suc.prems(1) by (rule finite_subset) simp
  have c1: "1 \<le> card X" using f Suc.prems(4) by (simp add: Suc_le_eq card_gt_0_iff)
  have inv: "call_inv edges c X ?d" by (rule call_inv_clip[OF Suc.prems(3)])
  have top: "1 \<le> ?d" "?d \<le> 4*card X" using c1 Suc.prems(2) by simp_all
  show ?case
  proof (cases "X = {} \<or> trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) \<noteq> potential_ops.GMore
       \<or> card X \<le> 16 \<or> ?d < 2")
    case True
    then have t: "band_calls c (Suc k) X inc = Call X ?d []" by (simp add: Let_def)
    show ?thesis using Suc.prems(5) Suc.prems(1,4) top inv unfolding t by (simp add: subtrees.simps)
  next
    case False
    have "\<not> ?d < 2" using False by blast
    then have two: "2 \<le> ?d" by linarith
    have t: "band_calls c (Suc k) X inc = Call X ?d (map (\<lambda>(K,e). band_calls c k K e) ?ks)"
      using False by (simp add: Let_def)
    note nf = node_facts(2)[OF Suc.prems(1,4) inv two top(2)]
    have kid: "K \<subseteq> V \<and> 1 \<le> e \<and> call_inv edges c K e \<and> K \<noteq> {}" if m: "(K,e) \<in> set ?ks" for K e
    proof -
      have m': "(K,e) \<in> set (node_kids (band_shape_at c X ?d))" "K \<noteq> {}" using m by auto
      have "K \<subseteq> X \<and> 1 \<le> e \<and> call_inv edges c K e" using nf m'(1) by blast
      then show ?thesis using Suc.prems(1) m'(2) by blast
    qed
    have mp: "map (\<lambda>i. (piece i, dpar i)) (map (\<lambda>(K,e). band_calls c k K e) ?ks) = map (\<lambda>(K,e). (K, min e (4*card K))) ?ks"
      by (simp add: band_calls_top case_prod_unfold)
    from Suc.prems(5) consider "s = Call X ?d (map (\<lambda>(K,e). band_calls c k K e) ?ks)"
      | K e where "(K,e) \<in> set ?ks" "s \<in> subtrees (band_calls c k K e)"
      unfolding t by (auto simp: subtrees.simps)
    then show ?thesis
    proof cases
      case 1
      have ch: "children s \<noteq> [] \<longrightarrow> 2 \<le> dpar s \<and> map (\<lambda>i. (piece i, dpar i)) (children s) =
          map (\<lambda>(K,e). (K, min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (band_shape_at c (piece s) (dpar s))))"
        unfolding 1 call.sel using two mp by simp
      show ?thesis using ch Suc.prems(1,4) top inv unfolding 1 call.sel by simp
    next
      case 2
      show ?thesis using Suc.IH[of K e s] kid[OF 2(1)] 2(2) by blast
    qed
  qed
qed

text \<open>The recorded calls have the bill of \<open>band_calls\<close>. They add only the calls on empty
  children, which cost nothing; a node always has a nonempty child, because its children
  cover its region.\<close>

lemma band_trace_bill:
  assumes "X \<subseteq> V" "1 \<le> inc" "call_inv edges c X inc"
  shows "tsum (call_work c) (snd (band_trace c k X inc)) = tsum (call_work c) (band_calls c k X inc)"
using assms proof (induction k arbitrary: X inc)
  case 0 then show ?case by (simp add: tsum.simps call_work_def)
next
  case (Suc k)
  let ?d = "min inc (4*card X)"
  let ?ks = "node_kids (band_shape_at c X ?d)"
  let ?ne = "filter (\<lambda>(K,e). K \<noteq> {}) ?ks"
  have f: "finite X" using Suc.prems(1) by (rule finite_subset) simp
  show ?case
  proof (cases "X = {} \<or> trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) \<noteq> potential_ops.GMore
       \<or> card X \<le> 16 \<or> ?d < 2")
    case True
    have tr: "snd (band_trace c (Suc k) X inc) = Call X ?d []"
      using True f by (cases "trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X)" rule: potential_ops.gres.exhaust)
        (auto simp: Let_def potential_ops.gres.case)
    have bc: "band_calls c (Suc k) X inc = Call X ?d []" using True by (simp add: Let_def)
    show ?thesis unfolding tr bc ..
  next
    case False
    have ne: "X \<noteq> {}" and gm: "trial_region N (st True) (to True) (eid True) (costs c) (sorted_list_of_set X) = potential_ops.GMore"
      and big: "\<not> card X \<le> 16" using False by blast+
    have "\<not> ?d < 2" using False by blast
    then have two: "2 \<le> ?d" by linarith
    have vs: "sorted_list_of_set X \<noteq> []" using f ne by simp
    let ?A = "map (\<lambda>(K,e). snd (band_trace c k K e)) ?ks"
    let ?B = "map (\<lambda>(K,e). band_calls c k K e) ?ne"
    have tr: "snd (band_trace c (Suc k) X inc) = Call X ?d ?A"
      using vs gm big two by (simp add: Let_def potential_ops.gres.case)
    have bc: "band_calls c (Suc k) X inc = Call X ?d ?B" using False by (simp add: Let_def)
    have inv: "call_inv edges c X ?d" by (rule call_inv_clip[OF Suc.prems(3)])
    note lay = band_layout[OF low Suc.prems(1) ne inv two min.cobounded2]
    have kid: "K \<subseteq> V \<and> 1 \<le> e \<and> call_inv edges c K e" if m: "(K,e) \<in> set ?ks" for K e
    proof -
      have "K \<subseteq> X \<and> 1 \<le> e \<and> call_inv edges c K e" using lay m by blast
      then show ?thesis using Suc.prems(1) by blast
    qed
    have cover: "\<Union>(set (map fst ?ks)) = X"
    proof -
      obtain P ks t bi outs w bo where nd: "band_shape_at c X ?d = Band_Node P ks t bi outs w bo"
        by (cases "band_shape_at c X ?d")
      have r: "padded_refinement edges c t P (map fst ks)" and p: "P = X" using lay unfolding nd band_lawful_def by auto
      have "\<Union>(set (map fst ks)) = P" by (rule refinement_union[OF r])
      then show ?thesis using p nd by simp
    qed
    have some: "?ne \<noteq> []"
    proof
      assume "?ne = []"
      then have "\<forall>z\<in>set ?ks. fst z = {}" by (auto simp: filter_empty_conv)
      then have "\<Union>(set (map fst ?ks)) = {}" by auto
      then show False using cover ne by simp
    qed
    then have ks: "?ks \<noteq> []" by auto
    have w: "call_work c (Call X ?d ?A) = call_work c (Call X ?d ?B)"
      using some ks by (simp add: call_work_def)
    have each: "tsum (call_work c) (snd (band_trace c k K e)) = tsum (call_work c) (band_calls c k K e)"
      if "(K,e) \<in> set ?ks" for K e
      using kid[OF that] Suc.IH by blast
    have "sum_list (map (tsum (call_work c)) ?A) = sum_list (map (\<lambda>(K,e). tsum (call_work c) (band_calls c k K e)) ?ks)"
      by (simp only: map_map comp_def case_prod_unfold) (rule arg_cong[where f=sum_list], rule map_cong, rule refl, use each in auto)
    also have "\<dots> = sum_list (map (\<lambda>(K,e). tsum (call_work c) (band_calls c k K e)) ?ne)"
      by (rule sum_list_filter_zero[symmetric]) (auto simp: empty_call)
    also have "\<dots> = sum_list (map (tsum (call_work c)) ?B)"
      by (simp only: map_map comp_def case_prod_unfold)
    finally have kids_eq: "sum_list (map (tsum (call_work c)) ?A) = sum_list (map (tsum (call_work c)) ?B)" .
    show ?thesis unfolding tr bc tsum.simps w kids_eq ..
  qed
qed

text \<open>The calls of one scale cost \<open>O(vol(V) L\<^sup>2/b)\<close>: the trials, the merges and the budgeted
  searches, by the credit of \<open>Band_Merge_Work\<close>.\<close>
theorem band_scale_bill:
  "tsum (call_work c) (band_calls c (Suc(volume+4*N)) V (4*N)) \<le> 3 * 2^25 * real volume * real bandL^2 / real bandb"
proof -
  interpret R: recursion V "(!) masses" bandL by (rule band_recursion)
  let ?tree = "band_calls c (Suc(volume+4*N)) V (4*N)"
  let ?mass = "\<lambda>s. real (sum ((!) masses) (piece s))" and ?diam = "\<lambda>s. real (dpar s)"
  let ?L = "real bandL" and ?b = "real bandb"
  have vol: "R.vol = sum ((!) masses)" by (simp add: R.vol_def[abs_def])
  have Vn: "V \<noteq> {}" using npos by auto
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have four: "1 \<le> 4*N" using npos by arith
  note ok = band_calls_ok[OF subset_refl four inv Vn]
  have hyp: "piece s \<subseteq> V" "piece s \<noteq> {}" "call_inv edges c (piece s) (dpar s)" "2 \<le> dpar s" "dpar s \<le> 4*card (piece s)"
    if "s \<in> subtrees (band_calls c (Suc(volume+4*N)) V (4*N))" "children s \<noteq> []" for s
    using ok[OF that(1)] that(2) by blast+
  have L1: "1 \<le> ?L" by (simp add: band_levels_def)
  have "1 \<le> bandb" by (rule band_levels_bound(2))
  then have b1: "1 \<le> ?b" by simp
  have bL: "?b \<le> ?L"
  proof -
    have "bandb < 2^bandb" by (rule less_exp)
    also have "(2::nat)^bandb \<le> (2^bandb)^8" by (rule self_le_power) simp_all
    finally have "bandb \<le> bandL" by (simp add: band_levels_def)
    then show ?thesis by (simp only: of_nat_le_iff)
  qed
  have AN: "2^25/87 * (87*?L/?b) = 2^25 * ?L / ?b" by simp
  \<comment> \<open>Sums over the children are sums over the nonempty kids.\<close>
  have kidsum: "sum_list (map f (children s)) = sum_list (map (\<lambda>(K,e). g K (min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (band_shape_at c (piece s) (dpar s)))))"
    if s: "s \<in> subtrees ?tree" "children s \<noteq> []" and fg: "\<And>i. f i = g (piece i) (dpar i)" for s and f :: "nat call \<Rightarrow> real" and g
  proof -
    have "map f (children s) = map (\<lambda>(K,e). g K e) (map (\<lambda>i. (piece i, dpar i)) (children s))"
      by (simp add: fg comp_def)
    also have "\<dots> = map (\<lambda>(K,e). g K e) (map (\<lambda>(K,e). (K, min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) (node_kids (band_shape_at c (piece s) (dpar s)))))"
      using ok[OF s(1)] s(2) by simp
    finally show ?thesis by (simp add: comp_def case_prod_unfold)
  qed
  have tw: "tsum (call_work c) ?tree \<le> 261*(2^25/87) * ?mass ?tree * ?L^2/?b"
  proof (rule band_tree_work[where L="?L" and N="87*?L/?b" and b="?b" and A="2^25/87" and mass="?mass" and diam="?diam"])
    show "1 \<le> ?L" by (rule L1)
    show "0 \<le> 87*?L/?b" "0 < ?b" "0 \<le> (2::real)^25/87" using L1 b1 by simp_all
    show "?b * (87*?L/?b) \<le> 87*?L" using b1 by simp
  next
    fix s assume s: "s \<in> subtrees ?tree"
    note o = ok[OF s]
    have pos: "1 \<le> R.vol (piece s)" by (rule R.vol_pos) (use o in blast)+
    have lv: "log 2 (real (R.vol (piece s))) \<le> ?L" by (rule R.log_vol_le) (use o in blast)+
    have cv: "card (piece s) \<le> R.vol (piece s)" by (rule R.card_le_vol) (use o in blast)
    have ld: "log 2 (?diam s) \<le> 3*?L"
    proof -
      have "?diam s \<le> 4 * real (R.vol (piece s))" using o cv by simp
      then have "log 2 (?diam s) \<le> log 2 (4 * real (R.vol (piece s)))" using o by simp
      also have "\<dots> = 2 + log 2 (real (R.vol (piece s)))"
      proof -
        have l4: "log 2 (4::real) = 2" using log_pow_cancel[of "2::real" 2] by simp
        show ?thesis using pos by (simp add: log_mult l4)
      qed
      finally show ?thesis using lv L1 by linarith
    qed
    show "1 \<le> ?mass s \<and> log 2 (?mass s) \<le> ?L \<and> 1 \<le> ?diam s \<and> log 2 (?diam s) \<le> 3*?L"
    proof (intro conjI)
      show "1 \<le> ?mass s" using pos unfolding vol by (simp del: of_nat_sum)
      show "log 2 (?mass s) \<le> ?L" using lv unfolding vol .
      show "1 \<le> ?diam s" using o by simp
    qed (rule ld)
  next
    fix s i assume s: "s \<in> subtrees ?tree" and i: "i \<in> set (children s)"
    note o = ok[OF s]
    have ne: "children s \<noteq> []" using i by auto
    have "(piece i, dpar i) \<in> set (map (\<lambda>i. (piece i, dpar i)) (children s))" using i by simp
    then obtain K e where k: "(K,e) \<in> set (node_kids (band_shape_at c (piece s) (dpar s)))" "piece i = K" "dpar i = min e (4*card K)"
      using o ne by auto
    have kf: "K \<subseteq> piece s" "e \<le> dpar s"
      using node_facts(2)[OF hyp[OF s ne]] k(1) by blast+
    have "R.vol K \<le> R.vol (piece s)" by (rule R.vol_mono[OF kf(1)]) (use o in blast)
    then show "?mass i \<le> ?mass s \<and> ?diam i \<le> ?diam s" using k kf unfolding vol by (simp del: of_nat_sum)
  next
    fix s assume s: "s \<in> subtrees ?tree" and ne: "children s \<noteq> []"
    note o = ok[OF s]
    note nf = node_facts(2)[OF hyp[OF s ne]]
    let ?ks = "node_kids (band_shape_at c (piece s) (dpar s))"
    have zero: "\<And>x. x \<in> set ?ks \<Longrightarrow> \<not> (\<lambda>(K,e). K \<noteq> {}) x \<Longrightarrow> (\<lambda>(K,e). real (sum ((!) masses) K)) x = 0" by auto
    have "?mass s \<le> (\<Sum>(B,e)\<leftarrow>?ks. real (sum ((!) masses) B))"
    proof -
      have "sum ((!) masses) (piece s) \<le> (\<Sum>(B,e)\<leftarrow>?ks. sum ((!) masses) B)" using nf o ne by blast
      then have "real (sum ((!) masses) (piece s)) \<le> real (\<Sum>(B,e)\<leftarrow>?ks. sum ((!) masses) B)"
        by (simp only: of_nat_le_iff)
      also have "\<dots> = (\<Sum>(B,e)\<leftarrow>?ks. real (sum ((!) masses) B))"
        unfolding case_prod_unfold by (rule real_sum_list)
      finally show ?thesis .
    qed
    also have "\<dots> = sum_list (map (\<lambda>(K,e). real (sum ((!) masses) K)) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
      by (rule sum_list_filter_zero[symmetric]) (rule zero)
    also have "\<dots> = sum_list (map ?mass (children s))"
      by (rule kidsum[OF s ne, symmetric]) simp
    finally show "?mass s \<le> sum_list (map ?mass (children s))" .
  next
    fix s assume s: "s \<in> subtrees ?tree" and ne: "children s \<noteq> []"
    note o = ok[OF s]
    note nf = node_facts(2)[OF hyp[OF s ne]]
    let ?ks = "node_kids (band_shape_at c (piece s) (dpar s))"
    let ?ph = "\<lambda>K e. Phi ?L (real (sum ((!) masses) K)) (real e)"
    have kk: "K \<subseteq> piece s \<and> 1 \<le> e" if "(K,e) \<in> set ?ks" for K e using nf o ne that by blast
    have "sum_list (map (\<lambda>i. Phi ?L (?mass i) (?diam i)) (children s)) = sum_list (map (\<lambda>(K,e). ?ph K (min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
      by (rule kidsum[OF s ne]) simp
    also have "\<dots> \<le> sum_list (map (\<lambda>(K,e). ?ph K e) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
    proof (rule sum_list_mono, clarify)
      fix K e assume m: "(K,e) \<in> set (filter (\<lambda>(K,e). K \<noteq> {}) ?ks)"
      have k: "K \<subseteq> piece s" "1 \<le> e" "K \<noteq> {}" using kk m by auto
      have fK: "finite K" using finite_subset[OF k(1)] o by (meson finite_lessThan finite_subset)
      have "1 \<le> card K" using fK k(3) by (simp add: Suc_le_eq card_gt_0_iff)
      then have m1: "1 \<le> real (min e (4*card K))" using k(2) by simp
      have v1: "1 \<le> R.vol K" by (rule R.vol_pos) (use k o in blast)+
      have g: "real (sum ((!) masses) K) = 0 \<or> 1 \<le> real (sum ((!) masses) K)"
        using v1 unfolding vol by (simp del: of_nat_sum)
      show "?ph K (min e (4*card K)) \<le> ?ph K e"
        using Phi_le[OF _ g order_refl m1, of ?L "real e"] L1 by (simp add: Phi_def)
    qed
    also have "\<dots> = sum_list (map (\<lambda>(K,e). ?ph K e) ?ks)"
      by (rule sum_list_filter_zero) (auto simp: Phi_def)
    also have "\<dots> \<le> Phi ?L (?mass s) (?diam s)" using nf o ne by blast
    finally show "(\<Sum>i\<leftarrow>children s. Phi ?L (?mass i) (?diam i)) \<le> Phi ?L (?mass s) (?diam s)" .
  next
    fix s assume s: "s \<in> subtrees ?tree" and leaf: "children s = []"
    have "17 \<le> 2^25/87 * (87*?L/?b)" unfolding AN using b1 bL by (simp add: le_divide_eq)
    then have "17 * ?mass s \<le> 2^25/87 * (87*?L/?b) * ?mass s" by (rule mult_right_mono) (simp del: of_nat_sum)
    then show "call_work c s \<le> 2^25/87 * (87*?L/?b) * ?mass s" using leaf by (simp add: call_work_def del: of_nat_sum)
  next
    fix s assume s: "s \<in> subtrees ?tree" and ne: "children s \<noteq> []"
    note o = ok[OF s]
    let ?ks = "node_kids (band_shape_at c (piece s) (dpar s))"
    let ?cr = "\<lambda>K e. size_diameter_credit (?mass s) (?diam s) (real (sum ((!) masses) K)) (real e)"
    have nb: "?b * (real (band_bill_at c (piece s) (dpar s)) + 17 * ?mass s)
        \<le> 2^25 * ?L * node_credit (sum ((!) masses) (piece s)) (dpar s) (sum ((!) masses)) ?ks"
      by (rule node_facts(1)[OF hyp[OF s ne]])
    have kk: "1 \<le> e" if "(K,e) \<in> set ?ks" for K e using node_facts(2)[OF hyp[OF s ne]] that by blast
    have "node_credit (sum ((!) masses) (piece s)) (dpar s) (sum ((!) masses)) ?ks
        = sum_list (map (\<lambda>(K,e). ?cr K e) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
      by (rule sum_list_filter_zero[symmetric]) (auto simp: size_diameter_credit_def)
    also have "\<dots> \<le> sum_list (map (\<lambda>(K,e). ?cr K (min e (4*card K))) (filter (\<lambda>(K,e). K \<noteq> {}) ?ks))"
    proof (rule sum_list_mono, clarify)
      fix K e assume m: "(K,e) \<in> set (filter (\<lambda>(K,e). K \<noteq> {}) ?ks)"
      have m': "(K,e) \<in> set ?ks" "K \<noteq> {}" using m by auto
      have "K \<subseteq> piece s \<and> 1 \<le> e" using node_facts(2)[OF hyp[OF s ne]] m'(1) by blast
      then have k: "1 \<le> e" "K \<noteq> {}" "K \<subseteq> V" using m'(2) hyp(1)[OF s ne] by auto
      have fK: "finite K" using k(3) by (meson finite_lessThan finite_subset)
      have "1 \<le> card K" using fK k(2) by (simp add: Suc_le_eq card_gt_0_iff)
      then show "?cr K e \<le> ?cr K (min e (4*card K))" by (intro credit_anti) (use k in \<open>simp_all del: of_nat_sum\<close>)
    qed
    also have "\<dots> = sum_list (map (\<lambda>i. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i)) (children s))"
      by (rule kidsum[OF s ne, symmetric]) simp
    finally have cr: "node_credit (sum ((!) masses) (piece s)) (dpar s) (sum ((!) masses)) ?ks
        \<le> sum_list (map (\<lambda>i. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i)) (children s))" .
    let ?S = "sum_list (map (\<lambda>i. size_diameter_credit (?mass s) (?diam s) (?mass i) (?diam i)) (children s))"
    have step: "2^25 * ?L * node_credit (sum ((!) masses) (piece s)) (dpar s) (sum ((!) masses)) ?ks \<le> 2^25 * ?L * ?S"
      by (rule mult_left_mono[OF cr]) (use L1 in simp)
    have cw: "call_work c s = real (band_bill_at c (piece s) (dpar s)) + 17 * ?mass s"
      using ne by (simp add: call_work_def del: of_nat_sum)
    have "?b * call_work c s \<le> 2^25 * ?L * ?S" unfolding cw by (rule order_trans[OF nb step])
    then have "call_work c s \<le> 2^25 * ?L * ?S / ?b" using b1 by (simp add: le_divide_eq mult.commute del: of_nat_sum)
    also have "\<dots> = 2^25/87 * (87*?L/?b) * ?S" by (simp del: of_nat_sum)
    finally show "call_work c s \<le> 2^25/87 * (87*?L/?b) * ?S" .
  qed
  have root: "?mass ?tree = real volume" by (simp only: band_calls_top(1))
  show ?thesis using tw unfolding root by simp
qed

text \<open>The bound holds for the calls that \<open>band_solve c\<close> makes.\<close>

theorem band_trace_scale_bill:
  "fst (band_trace c (Suc(volume+4*N)) V (4*N)) = band_solve c"
  "tsum (call_work c) (snd (band_trace c (Suc(volume+4*N)) V (4*N))) \<le> 3 * 2^25 * real volume * real bandL^2 / real bandb"
proof -
  show "fst (band_trace c (Suc(volume+4*N)) V (4*N)) = band_solve c" by (rule band_traced_answer)
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have four: "1 \<le> 4*N" using npos by arith
  show "tsum (call_work c) (snd (band_trace c (Suc(volume+4*N)) V (4*N))) \<le> 3 * 2^25 * real volume * real bandL^2 / real bandb"
    unfolding band_trace_bill[OF subset_refl four inv] by (rule band_scale_bill)
qed

end

end

end
