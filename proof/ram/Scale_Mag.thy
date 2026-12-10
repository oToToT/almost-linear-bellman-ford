section \<open>Magnitudes: the scaling loop\<close>
theory Scale_Mag
  imports Scale_RAM Band_Mag
begin

text \<open>Each round of the scaling loop stores \<open>2\<^sup>s\<^sup>h\<close> and \<open>2\<^sup>j\<close>, the capped costs, and the doubled
  potential. The band answer lies in \<open>[-2N, 0]\<close>, so a potential \<open>q\<close> after \<open>t\<close> rounds satisfies
  \<open>|q| + 2N \<le> 2N 2\<^sup>t\<close>; the capped costs lie below \<open>4N + 4\<close> and above
  \<open>-(|w| 2\<^sup>s\<^sup>h + 2 + 4 |q|)\<close>. One band call stays below \<open>Bc\<close>, which bounds the constants
  of every band node, and below sixteen times its running time, which bounds its epochs.\<close>

lemma mag_pow2_int: "mag ((2::int) ^ n) = 2 ^ n"
  by (simp add: nat_power_eq)

lemma mag_mult_int: "mag ((x::int) * y) = mag x * mag y"
  by (simp add: abs_mult nat_mult_distrib)

lemma mag_div_int: "0 < (a::int) \<Longrightarrow> mag (x div a) \<le> mag x"
proof -
  assume a: "0 < a"
  show ?thesis
  proof (cases "0 \<le> x")
    case True
    have "0 \<le> x div a" using True a by (simp add: pos_imp_zdiv_nonneg_iff)
    moreover have "x div a \<le> x" using zdiv_mono2[of x 1 a] True a by simp
    ultimately show ?thesis using True by simp
  next
    case False
    have "x div a < 0" using False a by (simp add: div_neg_pos_less0)
    moreover have "x \<le> x div a" using zdiv_mono2_neg[of x 1 a] False a by simp
    ultimately show ?thesis using False by simp
  qed
qed

lemma mag_rep_int0: "mag (replicate n (0::int)) = 0"
  by (induction n) simp_all

lemma cs_entry:
  assumes a: "0 < (dv::int)"
  shows "mag (min (4 * int N + 4) (x * pm div dv + 2 + 2 * u - 2 * v)) \<le> 4 * N + 4 + mag x * mag pm + 2 + 2 * mag u + 2 * mag v"
proof -
  let ?y = "x * pm div dv"
  have m1: "mag ?y \<le> mag x * mag pm" using mag_div_int[OF a, of "x * pm"] mag_mult_int[of x pm] by simp
  have two: "mag (2::int) = 2" by simp
  have m2: "mag (?y + 2 + 2 * u - 2 * v) \<le> mag ?y + 2 + 2 * mag u + 2 * mag v"
    using mag_diff_le[of "?y + 2 + 2 * u" "2 * v"] mag_add_le[of "?y + 2" "2 * u"] mag_add_le[of ?y 2]
      mag_mult_int[of 2 u, unfolded two] mag_mult_int[of 2 v, unfolded two] two by linarith
  have c: "mag (4 * int N + 4) = 4 * N + 4" by simp
  have "mag (min (4 * int N + 4) (?y + 2 + 2 * u - 2 * v)) \<le> max (mag (4 * int N + 4)) (mag (?y + 2 + 2 * u - 2 * v))"
    by (rule mag_min_le)
  also have "\<dots> \<le> mag (4 * int N + 4) + mag (?y + 2 + 2 * u - 2 * v)" by simp
  finally show ?thesis using m1 m2 c by linarith
qed

context band_scaling_ram
begin

abbreviation "bGs \<equiv> band_divider.bG bandb"
abbreviation "bNs \<equiv> band_divider.bN bandL bandb"

definition Bc :: nat where
  "Bc = Suc (k * 2^r) + 2^kw + length (to True) + length (to False) + 4 * (Tm + 1) * (Tm + 1) +
     Suc N * (4 * bGs * Suc bNs) + 128 * band_divider.hS bandL bandb + 512 * band_divider.bH bandL bandb +
     128 * band_divider.bS bandL bandb + 512 * bNs + 16 * N + 8"

definition Ab :: nat where "Ab = 2740 * (3 * 2^25 * volume * bandL^2)"

definition Tb :: nat where "Tb = 16 * (Ab + (13 * N + 8 * 2^kw + 14)) + 9 * N + 9"

lemma bLe: "bandL = bL" using ms vo bL by simp
lemma bbe: "bandb = bb" using ms vo bb by simp

lemma bconst_at:
  assumes R: "band_ram V ms bL N st to eid cs edges c (d div 64) d (\<lambda>_ h. h) bb r k kw lt btab Tm"
    and d: "d \<le> 4 * N" and mc: "mag cs \<le> 4 * N + 4" and B: "Bc \<le> B"
  shows "band_ram.bconst bL N to cs (d div 64) d bb r k kw Tm B"
proof -
  interpret R: band_ram V ms bL N st to eid cs edges c "d div 64" d "\<lambda>_ h. h" bb r k kw lt btab Tm by (rule R)
  let ?D = "d div 64"
  let ?X = "4 * bGs * Suc bNs"
  have D: "?D \<le> N" using div_times_less_eq_dividend[of d 64] d by linarith
  have DX: "?D * ?X \<le> N * ?X" by (rule mult_le_mono1[OF D])
  have sx: "Suc N * ?X = ?X + N * ?X" by simp
  have lw: "band_divider.lw bandL ?D bandb \<le> N" unfolding bLe bbe R.B.lw_def by (rule le_trans[OF div_le_dividend D])
  have tt: "length (to True) \<le> B" "length (to False) \<le> B" using B unfolding Bc_def by linarith+
  have to: "length (to out) \<le> B" for out using tt by (cases out) simp_all
  have F: "Suc (k * 2^r) \<le> B" "2^kw \<le> B" "N \<le> B" "2 * ?D + mag cs \<le> B" "?X \<le> B"
    "?D * ?X + band_divider.lw bandL ?D bandb \<le> B" "4 * (Tm + 1) * (Tm + 1) \<le> B"
    "d + 128 * band_divider.hS bandL bandb + 512 * band_divider.bH bandL bandb + 128 * band_divider.bS bandL bandb + 512 * bNs + Suc (2 * ?D) \<le> B"
    using B D DX lw mc d sx unfolding Bc_def by linarith+
  show ?thesis unfolding R.bconst_def using F to unfolding bLe bbe by blast
qed

lemma bill_le: "bill \<le> real (3 * 2^25 * volume * bandL^2)"
proof -
  have b: "1 \<le> real bandb" using band_levels_bound(2)[of volume] by simp
  have x0: "0 \<le> 3 * 2^25 * real volume * real bandL^2" by (simp del: of_nat_sum)
  have "bill \<le> 3 * 2^25 * real volume * real bandL^2 / 1" by (rule divide_left_mono[OF b x0]) (use b in simp)
  then show ?thesis by (simp del: of_nat_sum)
qed

lemma band_call_mag:
  assumes low: "\<forall>u v. (u, v) \<in> edges \<longrightarrow> -2 \<le> c u v" and mc: "mag (costs c) \<le> 4 * N + 4"
    and B: "Bc \<le> B" "Tb \<le> B"
  shows "tmag (band_call (costs c)) \<le> B" "fst (tval (band_call (costs c))) = Return ys \<Longrightarrow> length ys = N \<and> mag ys \<le> 2 * N"
proof -
  have low': "\<And>u v. (u, v) \<in> edges \<Longrightarrow> -2 \<le> c u v" using low by blast
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm by (rule word_at[OF low'])
  have SQ: "Bw.SHw \<le> 1270 * Suc (Discrete.sqrt bandL)" by (rule Bw.SHw_bound[OF rk kwL])
  have C: "Bw.BC B" unfolding Bw.BC_def
  proof (intro conjI allI impI)
    show "4 * N \<le> B" using B(1) unfolding Bc_def by linarith
    have tt: "length (to True) \<le> B" "length (to False) \<le> B" using B(1) unfolding Bc_def by linarith+
    show "length (to out) \<le> B" for out using tt by (cases out) simp_all
    show "band_ram.bconst bL N to (costs c) (d div 64) d bb r k kw Tm B" if "2 \<le> d" "d \<le> 4 * N" for d
      by (rule bconst_at[OF Bw.ram_at[OF that] that(2) mc B(1)])
  qed
  let ?x = "Bw.bscale"
  note S = Bw.band_scale_ram_sqrt[OF rk kwL]
  have r1: "real (ttime ?x) \<le> 2740 * bill + real (13 * N + 8 * 2^kw + 14)" by (rule S(2))
  have r2: "2740 * bill \<le> 2740 * real (3 * 2^25 * volume * bandL^2)" using bill_le by (simp del: of_nat_sum)
  have "real (ttime ?x) \<le> real (Ab + (13 * N + 8 * 2^kw + 14))"
    using r1 r2 unfolding Ab_def by (simp only: of_nat_add of_nat_mult)
  then have tx: "ttime ?x \<le> Ab + (13 * N + 8 * 2^kw + 14)" by (simp only: of_nat_le_iff)
  have T1: "16 * ttime ?x \<le> 16 * (Ab + (13 * N + 8 * 2^kw + 14))" using tx by (rule mult_le_mono2)
  have T2: "16 * (Ab + (13 * N + 8 * 2^kw + 14)) + mag (costs c) + 5 * N + 5 \<le> B" using mc B(2) unfolding Tb_def by linarith
  have T: "16 * ttime ?x + mag (costs c) + 5 * N + 5 \<le> B" using T1 T2 by linarith
  note M = Bw.band_scale_mag[OF SQ C T]
  have e: "band_call (costs c) = ?x" unfolding band_call_def ..
  show "tmag (band_call (costs c)) \<le> B" unfolding e by (rule M(1))
  show "fst (tval (band_call (costs c))) = Return ys \<Longrightarrow> length ys = N \<and> mag ys \<le> 2 * N" unfolding e by (rule M(2))
qed

theorem rrun_mag:
  assumes B: "Bc \<le> B" "Tb \<le> B" "2^jm \<le> B" "4 * N + 6 + mag wid * 2^sh + 4 * (2 * N * 2^jm) \<le> B"
    and sj: "sh \<le> jm"
  shows "length q = N \<Longrightarrow> j \<le> jm \<Longrightarrow> mag q + 2 * N \<le> 2 * N * 2^(jm - j) \<Longrightarrow>
    tmag (rrun j q) \<le> B \<and> (\<forall>q''. tval (rrun j q) = Some q'' \<longrightarrow> mag q'' + 2 * N \<le> 2 * N * 2^jm)"
proof (induction j arbitrary: q)
  case 0
  have a: "mag q + 2 * N \<le> 2 * N * 2^jm" using 0 by simp
  have "mag q \<le> B" using a B(4) by linarith
  then show ?case using a by simp
next
  case (Suc j)
  note P = Suc.prems
  let ?cs = "map (\<lambda>i. min (4 * int N + 4) (wid ! i * 2 ^ sh div 2 ^ j + 2 + 2 * q ! (ef ! i) - 2 * q ! (et ! i))) [0..<length ef]"
  let ?ok = "list_all (\<lambda>z. -2 \<le> z) ?cs"
  let ?c = "Sb.capped j ((!) q)"
  let ?q' = "\<lambda>ys. map (\<lambda>v. 2 * q ! v + ys ! v) [0..<N]"
  let ?k = "\<lambda>b. case fst b of NegCycle \<Rightarrow> tret None
        | Return ys \<Rightarrow> do { q' \<leftarrow> step (3 * N + 1) (map (\<lambda>v. 2 * q ! v + ys ! v) [0..<N]); rrun j q' }"
  let ?rest = "if \<not> ?ok then tret None else tbind (band_call (costs ?c)) ?k"
  have tm: "tmag (rrun (Suc j) q) = max (mag ((2::int)^sh)) (max (mag ((2::int)^j)) (max (mag ?cs) (max (mag ?ok) (tmag ?rest))))"
    unfolding rrun_Suc tmag_simps tick_simps capped_costs by (rule refl)
  have tv: "tval (rrun (Suc j) q) = tval ?rest" unfolding rrun_Suc tick_simps capped_costs by (rule refl)
  have pw: "2 * N * 2^(jm - Suc j) \<le> 2 * N * 2^jm" by (intro mult_le_mono2 power_increasing) simp_all
  have mq: "mag q + 2 * N \<le> 2 * N * 2^jm" using P(3) pw by linarith
  have e1: "(2::nat)^sh \<le> 2^jm" by (rule power_increasing[OF sj]) simp
  have p1: "mag ((2::int)^sh) \<le> B" unfolding mag_pow2_int using e1 B(3) by linarith
  have e2: "(2::nat)^j \<le> 2^jm" by (rule power_increasing) (use P(2) in simp_all)
  have p2: "mag ((2::int)^j) \<le> B" unfolding mag_pow2_int using e2 B(3) by linarith
  have p3: "mag ?cs \<le> B"
  proof (rule mag_map_le)
    fix i assume "i \<in> set [0..<length ef]"
    then have i: "i < length ef" by simp
    have a2: "0 < (2::int) ^ j" by simp
    note e = cs_entry[OF a2, where N = N and x = "wid ! i" and pm = "2 ^ sh" and u = "q ! (ef ! i)" and v = "q ! (et ! i)"]
    have w1: "mag (wid ! i) \<le> mag wid" by (rule mag_list_elem) (use i wid(1) in simp)
    have w2: "mag (wid ! i) * 2^sh \<le> mag wid * 2^sh" by (rule mult_le_mono1[OF w1])
    have u1: "mag (q ! (ef ! i)) \<le> mag q" "mag (q ! (et ! i)) \<le> mag q"
      by (rule mag_list_elem, use ends_lt[OF i] P(1) in simp)+
    show "mag (min (4 * int N + 4) (wid ! i * 2 ^ sh div 2 ^ j + 2 + 2 * q ! (ef ! i) - 2 * q ! (et ! i))) \<le> B"
      using e w2 u1 mq B(4) unfolding mag_pow2_int by linarith
  qed
  have rest: "tmag ?rest \<le> B \<and> (\<forall>q''. tval ?rest = Some q'' \<longrightarrow> mag q'' + 2 * N \<le> 2 * N * 2^jm)"
  proof (cases ?ok)
    case False then show ?thesis by simp
  next
    case True
    have ok': "list_all (\<lambda>z. -2 \<le> z) (costs ?c)" using True unfolding capped_costs .
    have low: "\<forall>u v. (u, v) \<in> edges \<longrightarrow> -2 \<le> ?c u v" using ok' unfolding checked_costs by blast
    have mc: "mag (costs ?c) \<le> 4 * N + 4"
    proof -
      have lo: "\<forall>z\<in>set ?cs. -2 \<le> z" using True by (simp add: list_all_iff)
      have hi: "\<forall>z\<in>set ?cs. z \<le> 4 * int N + 4" by auto
      have "mag ?cs \<le> 4 * N + 4" unfolding mag_list_le[of ?cs]
      proof
        fix z assume z: "z \<in> set ?cs"
        show "mag z \<le> 4 * N + 4" using lo z hi by fastforce
      qed
      then show ?thesis unfolding capped_costs .
    qed
    note BCm = band_call_mag[OF low mc B(1) B(2)]
    show ?thesis
    proof (cases "fst (tval (band_call (costs ?c)))")
      case NegCycle
      show ?thesis using True NegCycle BCm(1) by simp
    next
      case (Return ys)
      have ys: "length ys = N" "mag ys \<le> 2 * N" using BCm(2)[OF Return] by simp_all
      have lq: "length (?q' ys) = N" by simp
      have two: "mag (2::int) = 2" by simp
      have mq': "mag (?q' ys) \<le> 2 * mag q + 2 * N"
      proof (rule mag_map_le)
        fix v assume "v \<in> set [0..<N]"
        then have v: "v < N" by simp
        have a0: "mag (q ! v) \<le> mag q" by (rule mag_list_elem) (use v P(1) in simp)
        have a2: "mag (ys ! v) \<le> mag ys" by (rule mag_list_elem) (use v ys in simp)
        have a1: "mag (q ! v) \<le> mag q" "mag (ys ! v) \<le> 2 * N" using a0 a2 ys(2) by linarith+
        show "mag (2 * q ! v + ys ! v) \<le> 2 * mag q + 2 * N"
          using mag_add_le[of "2 * q ! v" "ys ! v"] mag_mult_int[of 2 "q ! v", unfolded two] a1 by linarith
      qed
      have jj: "jm - j = Suc (jm - Suc j)" using P(2) by simp
      have e2: "2 * N * 2^(jm - j) = 2 * (2 * N * 2^(jm - Suc j))" unfolding jj by simp
      have I3: "mag (?q' ys) + 2 * N \<le> 2 * N * 2^(jm - j)" using mq' P(3) e2 by linarith
      have jl: "j \<le> jm" using P(2) by simp
      have ih: "tmag (rrun j (?q' ys)) \<le> B \<and> (\<forall>q''. tval (rrun j (?q' ys)) = Some q'' \<longrightarrow> mag q'' + 2 * N \<le> 2 * N * 2^jm)"
        by (rule Suc.IH[OF lq jl I3])
      have pw2: "2 * N * 2^(jm - j) \<le> 2 * N * 2^jm" by (intro mult_le_mono2 power_increasing) simp_all
      have pq: "mag (?q' ys) \<le> B" using I3 pw2 B(4) by linarith
      have t1: "tmag ?rest = max (tmag (band_call (costs ?c))) (max (mag (?q' ys)) (tmag (rrun j (?q' ys))))"
        using True Return by simp
      have t2: "tval ?rest = tval (rrun j (?q' ys))" using True Return by simp
      show ?thesis unfolding t1 t2 using BCm(1) pq ih by simp
    qed
  qed
  show ?case unfolding tm tv using p1 p2 p3 rest by simp
qed

definition Bsc :: nat where "Bsc = Bc + Tb + 2^Sb.J + (4 * N + 6 + mag wid * 2^sh + 4 * (2 * N * 2^Sb.J))"

theorem rresult_mag:
  assumes B: "Bsc \<le> B"
  shows "tmag rresult \<le> B" "tval rresult = Some q \<Longrightarrow> mag q + 2 * N \<le> 2 * N * 2^Sb.J"
proof -
  have B1: "Bc \<le> B" "Tb \<le> B" "2^Sb.J \<le> B" "4 * N + 6 + mag wid * 2^sh + 4 * (2 * N * 2^Sb.J) \<le> B"
    using B unfolding Bsc_def by linarith+
  have sJ: "sh \<le> Sb.J" using shE by simp
  have shH: "H.G.H - H.G.saved = sh" by (rule sbH)
  have q0: "mag (replicate N (0::int)) + 2 * N \<le> 2 * N * 2^(Sb.J - Sb.J)" by (simp add: mag_rep_int0)
  have R: "tmag (rrun Jv (replicate N 0)) \<le> B \<and>
      (\<forall>q''. tval (rrun Jv (replicate N 0)) = Some q'' \<longrightarrow> mag q'' + 2 * N \<le> 2 * N * 2^Sb.J)"
    by (rule rrun_mag[OF B1 sJ]) (use q0 JE in simp_all)
  have a1: "mag ((2::int) ^ sb) \<le> B"
  proof -
    have e1: "(2::nat)^sh \<le> 2^Sb.J" by (rule power_increasing[OF sJ]) simp
    show ?thesis unfolding mag_pow2_int using e1 B1(3) by linarith
  qed
  have jB: "Jv \<le> B" using less_exp[of Sb.J] B1(3) JE by linarith
  show "tmag rresult \<le> B"
    unfolding rresult_def
    apply (intro tbind_magI step_magI)
      subgoal using a1 by simp
     subgoal by simp
    apply (simp only: tick_simps split: if_split)
    apply (intro conjI impI)
     subgoal by (simp add: mag_rep_int0)
    apply (intro tbind_magI step_magI)
      subgoal using jB by simp
     subgoal by (simp add: mag_rep_int0)
    apply (simp only: tick_simps)
    using R by blast
  show "tval rresult = Some q \<Longrightarrow> mag q + 2 * N \<le> 2 * N * 2^Sb.J"
  proof -
    assume a: "tval rresult = Some q"
    have c: "tval rresult = Some (replicate N 0) \<or> tval rresult = tval (rrun Jv (replicate N 0))"
      unfolding rresult_def tick_simps by simp
    then show ?thesis
    proof
      assume "tval rresult = Some (replicate N 0)"
      then have qe: "q = replicate N 0" using a by simp
      have "2 * N * 1 \<le> 2 * N * 2^Sb.J" by (rule mult_le_mono2) simp
      then show ?thesis unfolding qe by (simp add: mag_rep_int0)
    next
      assume "tval rresult = tval (rrun Jv (replicate N 0))"
      then have "tval (rrun Jv (replicate N 0)) = Some q" using a by simp
      then show ?thesis using R by blast
    qed
  qed
qed

end

end
