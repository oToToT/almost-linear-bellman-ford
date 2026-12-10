section \<open>Magnitudes: Trial RAM\<close>
theory Trial_Mag
  imports Trial_RAM Search_Mag Reader_Mag
begin

context band_ram
begin

subsection \<open>Magnitudes\<close>

text \<open>The trials store what their searches and reads store, budgets of at most \<open>T\<close>, spent
  amounts of at most \<open>2 (bits T + 1) T\<close> and the epoch. The epoch grows by two per attempt, so
  it stays below its start plus the steps taken; a caller bounds it by its running time.\<close>

definition bconst :: "nat \<Rightarrow> bool" where
  "bconst B \<longleftrightarrow> Suc RK.K \<le> B \<and> 2^w \<le> B \<and> N \<le> B \<and> (\<forall>out. length (to out) \<le> B) \<and> 2*D + mag cst \<le> B \<and>
     4*B.bG*Suc B.bN \<le> B \<and> D * (4*B.bG*Suc B.bN) + B.lw \<le> B \<and> 4 * (Tm + 1) * (Tm + 1) \<le> B \<and>
     d + 128 * B.hS + 512 * B.bH + 128 * B.bS + 512 * B.bN + Suc (2 * D) \<le> B"

definition wmag :: "nat \<Rightarrow> wstate \<Rightarrow> bool" where
  "wmag B ws \<longleftrightarrow> (case ws of (lab, seen, q, t) \<Rightarrow> mag lab \<le> B \<and> mag seen \<le> B \<and> mag q \<le> B)"

abbreviation ep :: "wstate \<Rightarrow> nat" where "ep ws \<equiv> snd (snd (snd ws))"

lemma bconst_T: "bconst B \<Longrightarrow> T \<le> Tm \<Longrightarrow> 4 * (T + 1) * (T + 1) \<le> B"
proof -
  assume C: "bconst B" and T: "T \<le> Tm"
  have "4 * (T + 1) * (T + 1) \<le> 4 * (Tm + 1) * (Tm + 1)" using T by (intro mult_le_mono) simp_all
  then show ?thesis using C unfolding bconst_def by linarith
qed

lemma Suc_le_sq: "Suc T \<le> 4 * (T + 1) * (T + 1)"
proof -
  have "4 * (T + 1) * 1 \<le> 4 * (T + 1) * (T + 1)" by (rule mult_le_mono2) simp
  then show ?thesis by simp
qed

lemma bconst_TB: "bconst B \<Longrightarrow> T \<le> Tm \<Longrightarrow> Suc T \<le> B"
  by (rule le_trans[OF Suc_le_sq bconst_T])

lemma bconst_T1: "bconst B \<Longrightarrow> T \<le> Tm \<Longrightarrow> T \<le> B"
  using bconst_TB[of B T] by simp

lemma wmag_mag: "wmag B ws \<Longrightarrow> ep ws \<le> B \<Longrightarrow> mag ws \<le> B"
  by (cases ws) (simp add: wmag_def)

lemma rearly_mag: "mag ps1 \<le> B \<Longrightarrow> mag z1 \<le> B \<Longrightarrow> mag ps2 \<le> B \<Longrightarrow> mag z2 \<le> B \<Longrightarrow>
    mag (rearly ps1 z1 ps2 z2) \<le> B"
  by (cases z1; cases z2) (simp_all add: rearly_def)

lemma side_mag:
  fixes out :: bool and bud :: nat
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" and s: "s \<in> U" and ua: "marked ua = U"
    and T: "T = G.vol P" and lab: "length lab = N" and seen: "length seen = N" "\<forall>v<N. seen ! v < t"
    and Q: "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
    and M: "mag lab \<le> B" "mag seen \<le> B" "mag q \<le> B" and C: "bconst B" and tB: "t \<le> B" and bud: "bud \<le> T"
  defines "res \<equiv> tval (search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       bud lab seen q)"
  shows "tmag (search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       bud lab seen q) \<le> B" "mag res \<le> B"
    "tmag (rreader.rread mass (fst (snd (snd (snd res)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd res))))) \<le> B"
    "mag (tval (rreader.rread mass (fst (snd (snd (snd res)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd res)))))) \<le> B"
proof -
  have UV: "U \<subseteq> V" using U P by blast
  have okU: "(\<lambda>v. v < N \<and> ua ! v) = (\<lambda>v. v \<in> U)" using ua by (auto simp: marked_def)
  interpret S: search_ram N "st out" "to out" "eid out" cst "\<lambda>v. v \<in> U" mass s "int (2*D)" t r k w ltb
    by (rule ram_search[OF UV s])
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have TB: "T \<le> B" using bconst_TB[OF C TV] by simp
  have SC: "S.sconst B" using C tB unfolding S.sconst_def bconst_def nat_int by simp
  have bB: "bud \<le> B" using bud TB by linarith
  note SM = S.rsearch_mag[OF lab seen Q M SC bB]
  have rs: "res = tval (S.rsearch bud lab seen q)" unfolding res_def okU ..
  show "tmag (search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       bud lab seen q) \<le> B" "mag res \<le> B" using SM unfolding rs okU by simp_all
  note SS = side_search[OF P U s ua T lab seen Q, of out bud]
  let ?ps = "fst (snd (snd (snd res)))"
  interpret R: rreader mass ?ps btab L T B.bG B.bN D B.bS B.lw
    by unfold_locales (use btab TV in simp)
  have nB: "B.bN \<le> B" "4*B.bG*Suc B.bN \<le> B" "D * (4*B.bG*Suc B.bN) + B.lw \<le> B" using C unfolding bconst_def by linarith+
  have RC: "R.rconst B" unfolding R.rconst_def using SS(10,13) bud TB nB unfolding res_def by simp
  show "tmag (R.rread (snd (snd (snd (snd res))))) \<le> B" "mag (tval (R.rread (snd (snd (snd (snd res)))))) \<le> B"
    using R.rread_mag[OF RC] by simp_all
qed

text \<open>The light constants a program computes for the reader.\<close>

lemma bconst_band:
  assumes C: "bconst B"
  shows "mag B.bG \<le> B" "mag ((2::nat)^(7*b)) \<le> B" "mag B.bN \<le> B" "mag B.bS \<le> B" "mag B.lw \<le> B"
proof -
  have a: "4*B.bG*Suc B.bN \<le> B" "D * (4*B.bG*Suc B.bN) + B.lw \<le> B" using C unfolding bconst_def by linarith+
  have g1: "1 \<le> B.bG" by (simp add: B.bG_def)
  have "1 * B.bN \<le> (4*B.bG) * Suc B.bN" by (rule mult_le_mono) (use g1 in simp_all)
  then have "B.bG \<le> 4*B.bG*Suc B.bN" "B.bN \<le> 4*B.bG*Suc B.bN" "B.bS \<le> 4*B.bG*Suc B.bN"
    by (simp_all add: B.bS_def)
  moreover have "(2::nat)^(7*b) \<le> B.bN" by (simp add: B.bN_def band_blocks_def)
  ultimately show "mag B.bG \<le> B" "mag ((2::nat)^(7*b)) \<le> B" "mag B.bN \<le> B" "mag B.bS \<le> B" "mag B.lw \<le> B"
    using a by (simp_all add: mag_nat_def)
qed

lemma rattempt_mag:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" and wa: "marked wa = W" and T: "T = G.vol P" and ws: "ws_ok ws"
    and M: "wmag B ws" and C: "bconst B" and tB: "ep ws + ttime (rattempt T ua wa s bud ws) \<le> B" and bud: "bud \<le> T"
  shows "tmag (rattempt T ua wa s bud ws) \<le> B" "wmag B (snd (tval (rattempt T ua wa s bud ws)))"
    "mag (fst (tval (rattempt T ua wa s bud ws))) \<le> B"
    "ep (snd (tval (rattempt T ua wa s bud ws))) \<le> ep ws + ttime (rattempt T ua wa s bud ws)"
proof -
  obtain lab seen q t where e: "ws = (lab, seen, q, t)" by (cases ws)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t" "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}"
    "fst q = 0" using ws e by (simp_all add: ws_ok_def)
  have m0: "mag lab \<le> B" "mag seen \<le> B" "mag q \<le> B" using M e by (simp_all add: wmag_def)
  have t2: "2 \<le> ttime (rattempt T ua wa s bud ws)" by (simp add: rattempt_def e)
  have tB2: "Suc (Suc t) \<le> B" using tB t2 e by simp
  note A = side_search[OF P U(1) s(1) ua T w0, of True bud]
  have t1: "t \<le> B" "Suc t \<le> B" using tB2 by simp_all
  note AM = side_mag[OF P U(1) s(1) ua T w0 m0 C t1(1) bud, of True]
  let ?r1 = "tval (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       bud lab seen q)"
  have m1: "\<forall>v<N. fst (snd ?r1) ! v < Suc t" using A(4) by (simp add: le_imp_less_Suc)
  have r1B: "mag ?r1 \<le> B" using AM(2) by simp
  have r1m: "mag (fst ?r1) \<le> B" "mag (fst (snd ?r1)) \<le> B" "mag (fst (snd (snd ?r1))) \<le> B"
    using r1B by (simp_all add: mag_fst_le mag_snd_le)
  note B2 = side_search[OF P U(2) s(2) wa T A(2,3) m1 A(5,6,7), of False bud]
  note BM = side_mag[OF P U(2) s(2) wa T A(2,3) m1 A(5,6,7) r1m C t1(2) bud, of False]
  let ?r2 = "tval (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> wa ! v) mass s (int (2*D)) (Suc t)
       r ltb bud (fst ?r1) (fst (snd ?r1)) (fst (snd (snd ?r1))))"
  let ?z1 = "tval (rreader.rread mass (fst (snd (snd (snd ?r1)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd ?r1)))))"
  let ?z2 = "tval (rreader.rread mass (fst (snd (snd (snd ?r2)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd ?r2)))))"
  have r2B: "mag ?r2 \<le> B" using BM(2) by simp
  have zB: "mag ?z1 \<le> B" "mag ?z2 \<le> B" using AM(4) BM(4) by simp_all
  have r2m: "mag (fst (snd (snd (snd ?r2)))) \<le> B" "mag (fst (snd (snd (snd ?r1)))) \<le> B"
    using r1B r2B by (simp_all add: mag_fst_le mag_snd_le)
  have early: "mag (rearly (fst (snd (snd (snd ?r1)))) ?z1 (fst (snd (snd (snd ?r2)))) ?z2) \<le> B"
    by (rule rearly_mag[OF r2m(2) zB(1) r2m(1) zB(2)])
  let ?o = "(fst ?r2, fst (snd ?r2), fst (snd (snd ?r2)), Suc (Suc t))"
  have v: "tval (rattempt T ua wa s bud ws) = (rearly (fst (snd (snd (snd ?r1)))) ?z1 (fst (snd (snd (snd ?r2)))) ?z2, ?o)"
    unfolding rattempt_def e prod.case tick_simps band_flat by (rule refl)
  have om: "mag ?o \<le> B" using r2B tB2 by (simp add: mag_fst_le mag_snd_le)
  show "wmag B (snd (tval (rattempt T ua wa s bud ws)))" unfolding v using r2B by (simp add: wmag_def mag_fst_le mag_snd_le)
  show "mag (fst (tval (rattempt T ua wa s bud ws))) \<le> B" unfolding v using early by simp
  show "ep (snd (tval (rattempt T ua wa s bud ws))) \<le> ep ws + ttime (rattempt T ua wa s bud ws)"
    unfolding v using t2 e by simp
  have tm: "tmag (rattempt T ua wa s bud ws) = max (mag (int (2*D))) (max (mag B.bG) (max (mag ((2::nat)^(7*b)))
      (max (mag B.bN) (max (mag B.bS) (max (mag B.lw) (max (tmag (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       bud lab seen q)) (max (tmag (rreader.rread mass (fst (snd (snd (snd ?r1)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd ?r1))))))
      (max (mag (Suc t)) (max (tmag (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> wa ! v) mass s (int (2*D)) (Suc t)
       r ltb bud (fst ?r1) (fst (snd ?r1)) (fst (snd (snd ?r1)))))
      (max (tmag (rreader.rread mass (fst (snd (snd (snd ?r2)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd ?r2))))))
      (max (mag (Suc (Suc t))) (max (mag (rearly (fst (snd (snd (snd ?r1)))) ?z1 (fst (snd (snd (snd ?r2)))) ?z2))
       (mag (rearly (fst (snd (snd (snd ?r1)))) ?z1 (fst (snd (snd (snd ?r2)))) ?z2, ?o))))))))))))))"
    unfolding rattempt_def e prod.case tmag_simps tick_simps band_flat by (rule refl)
  note bc = bconst_band[OF C]
  have cD: "mag (int (2*D)) \<le> B"
  proof -
    have "2*D \<le> B" using C unfolding bconst_def by linarith
    moreover have "mag (int (2*D)) = 2*D" by (simp only: mag_int_def abs_of_nat nat_int)
    ultimately show ?thesis by simp
  qed
  have pm: "mag (rearly (fst (snd (snd (snd ?r1)))) ?z1 (fst (snd (snd (snd ?r2)))) ?z2, ?o) \<le> B"
    using early om by simp
  show "tmag (rattempt T ua wa s bud ws) \<le> B"
    unfolding tm max.bounded_iff using AM(1) AM(3) BM(1) BM(3) early pm cD bc t1 tB2 by simp
qed

lemma rdouble_bud: "bd \<le> T \<Longrightarrow> fst (snd (fst (tval (rdouble T ua wa s j bd ws)))) \<le> T"
proof (induction j arbitrary: bd ws)
  case 0 then show ?case by simp
next
  case (Suc j)
  show ?case
  proof (cases "fst (tval (rattempt T ua wa s bd ws))")
    case None
    have v: "tval (rdouble T ua wa s (Suc j) bd ws) = ((fst (fst (tval (rdouble T ua wa s j (min (2*bd) T) (snd (tval (rattempt T ua wa s bd ws)))))),
        fst (snd (fst (tval (rdouble T ua wa s j (min (2*bd) T) (snd (tval (rattempt T ua wa s bd ws))))))),
        2*bd + snd (snd (fst (tval (rdouble T ua wa s j (min (2*bd) T) (snd (tval (rattempt T ua wa s bd ws)))))))),
        snd (tval (rdouble T ua wa s j (min (2*bd) T) (snd (tval (rattempt T ua wa s bd ws))))))"
      unfolding rdouble.simps tick_simps None option.case by (rule refl)
    show ?thesis unfolding v using Suc.IH[of "min (2*bd) T"] by simp
  next
    case (Some z)
    have v: "tval (rdouble T ua wa s (Suc j) bd ws) = ((Some z, bd, 2*bd), snd (tval (rattempt T ua wa s bd ws)))"
      unfolding rdouble.simps tick_simps Some option.case by (rule refl)
    show ?thesis unfolding v using Suc.prems by simp
  qed
qed

lemma two_le: "x \<le> T \<Longrightarrow> 2 * x \<le> 2 * Suc j * T"
proof -
  assume "x \<le> T"
  then have "2 * x * 1 \<le> 2 * T * Suc j" by (intro mult_le_mono) simp_all
  then show ?thesis by (simp add: algebra_simps)
qed

lemma rdouble_mag:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" and wa: "marked wa = W" and T: "T = G.vol P" and C: "bconst B"
  shows "ws_ok ws \<Longrightarrow> wmag B ws \<Longrightarrow> bud \<le> T \<Longrightarrow> j \<le> Suc T \<Longrightarrow> ep ws + ttime (rdouble T ua wa s j bud ws) \<le> B \<Longrightarrow>
    tmag (rdouble T ua wa s j bud ws) \<le> B \<and> wmag B (snd (tval (rdouble T ua wa s j bud ws))) \<and>
    mag (fst (fst (tval (rdouble T ua wa s j bud ws)))) \<le> B \<and>
    snd (snd (fst (tval (rdouble T ua wa s j bud ws)))) \<le> 2 * j * T \<and>
    ep (snd (tval (rdouble T ua wa s j bud ws))) \<le> ep ws + ttime (rdouble T ua wa s j bud ws)"
proof (induction j arbitrary: bud ws)
  case 0
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have "Suc T \<le> B" by (rule bconst_TB[OF C TV])
  then have bB: "bud \<le> B" using 0 by linarith
  obtain l1 l2 l3 l4 where e: "ws = (l1, l2, l3, l4)" by (cases ws)
  have "mag ws \<le> B" using 0 e by (simp add: wmag_def)
  then show ?case using bB 0 by simp
next
  case (Suc j)
  let ?a = "rattempt T ua wa s bud ws"
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have TB: "4 * (T + 1) * (T + 1) \<le> B" by (rule bconst_T[OF C TV])
  have T1: "Suc T \<le> B" by (rule bconst_TB[OF C TV])
  have jB: "2 * Suc j * T \<le> B"
  proof -
    have "2 * Suc j * T \<le> 2 * Suc T * T" using Suc.prems(4) by (intro mult_le_mono) simp_all
    also have "\<dots> \<le> 4 * (T + 1) * (T + 1)" by (intro mult_le_mono) simp_all
    finally show ?thesis using TB by linarith
  qed
  have b2: "2 * bud \<le> 2 * Suc j * T" by (rule two_le[OF Suc.prems(3)])
  have bB: "bud \<le> B" "2 * bud \<le> B" using b2 jB by linarith+
  have ta: "ep ws + ttime ?a \<le> B" using Suc.prems(5) by simp
  note AM = rattempt_mag[OF P U s ua wa T Suc.prems(1,2) C ta Suc.prems(3)]
  note A = rattempt_spec[OF P U s ua wa T Suc.prems(1), of bud]
  have wsa: "mag (snd (tval ?a)) \<le> B" by (rule wmag_mag[OF AM(2)]) (use AM(4) ta in linarith)
  show ?case
  proof (cases "fst (tval ?a)")
    case (Some z)
    have v: "tval (rdouble T ua wa s (Suc j) bud ws) = ((Some z, bud, 2*bud), snd (tval ?a))"
      unfolding rdouble.simps tick_simps Some option.case by (rule refl)
    have m: "tmag (rdouble T ua wa s (Suc j) bud ws) = max (tmag ?a) (max (mag (2*bud)) (mag ((Some z, bud, 2*bud), snd (tval ?a))))"
      unfolding rdouble.simps tmag_simps tick_simps Some option.case by (rule refl)
    have t: "ttime (rdouble T ua wa s (Suc j) bud ws) = ttime ?a + (1 + 0)"
      unfolding rdouble.simps tick_simps Some option.case by (rule refl)
    have zB: "mag (Some z) \<le> B" using AM(3) Some by simp
    have pm: "mag ((Some z, bud, 2*bud), snd (tval ?a)) \<le> B" using zB bB wsa by simp
    show ?thesis unfolding m v t using AM(1,2,4) pm zB b2 bB Suc.prems(5) by simp
  next
    case None
    let ?nb = "min (2*bud) T"
    let ?rr = "rdouble T ua wa s j ?nb (snd (tval ?a))"
    let ?o = "((fst (fst (tval ?rr)), fst (snd (fst (tval ?rr))), 2*bud + snd (snd (fst (tval ?rr)))), snd (tval ?rr))"
    have ok1: "ws_ok (snd (tval ?a))" by (rule A(2))
    have tt: "ttime (rdouble T ua wa s (Suc j) bud ws) = ttime ?a + (3 + (ttime ?rr + 2))"
      unfolding rdouble.simps tick_simps None option.case by (rule refl)
    have v: "tval (rdouble T ua wa s (Suc j) bud ws) = ?o"
      unfolding rdouble.simps tick_simps None option.case by (rule refl)
    have m: "tmag (rdouble T ua wa s (Suc j) bud ws) = max (tmag ?a) (max (mag ?nb) (max (tmag ?rr) (mag ?o)))"
      unfolding rdouble.simps tmag_simps tick_simps None option.case by (rule refl)
    have tr: "ep (snd (tval ?a)) + ttime ?rr \<le> B" using AM(4) Suc.prems(5) tt by linarith
    have nb: "?nb \<le> T" by simp
    have jT: "j \<le> Suc T" using Suc.prems(4) by simp
    note ih = Suc.IH[OF ok1 AM(2) nb jT tr]
    have e2: "2 * Suc j * T = 2 * T + 2 * j * T" by (simp add: algebra_simps)
    have sp: "2*bud + snd (snd (fst (tval ?rr))) \<le> 2 * Suc j * T" using ih Suc.prems(3) e2 by linarith
    have budr: "fst (snd (fst (tval ?rr))) \<le> T" by (rule rdouble_bud[OF nb])
    have wsr: "mag (snd (tval ?rr)) \<le> B" by (rule wmag_mag) (use ih tr in linarith)+
    have om: "mag ?o \<le> B" using ih sp jB budr T1 wsr by simp
    have nm: "mag ?nb \<le> B" using T1 by simp
    have tm: "tmag (rdouble T ua wa s (Suc j) bud ws) \<le> B" unfolding m max.bounded_iff using AM(1) nm ih om by blast
    have ep: "ep (snd (tval (rdouble T ua wa s (Suc j) bud ws))) \<le> ep ws + ttime (rdouble T ua wa s (Suc j) bud ws)"
      unfolding v tt using ih AM(4) by simp
    show ?thesis using tm ep ih sp unfolding v by simp
  qed
qed

theorem rtrial_mag:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" and wa: "marked wa = W" and T: "T = G.vol P" and ws: "ws_ok ws"
    and M: "wmag B ws" and C: "bconst B" and tB: "ep ws + ttime (rtrial T ua wa s ws) \<le> B"
  shows "tmag (rtrial T ua wa s ws) \<le> B" "wmag B (snd (tval (rtrial T ua wa s ws)))"
    "mag (fst (tval (rtrial T ua wa s ws))) \<le> B"
    "ep (snd (tval (rtrial T ua wa s ws))) \<le> ep ws + ttime (rtrial T ua wa s ws)"
proof -
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have j: "btab ! T = bits T" by (rule btab[OF TV])
  have T1: "Suc T \<le> B" by (rule bconst_TB[OF C TV])
  let ?d = "rdouble T ua wa s (Suc (bits T)) 1 ws"
  have tm: "ttime (rtrial T ua wa s ws) = 2 + (ttime ?d + 0)" unfolding rtrial_def tick_simps j by (rule refl)
  have T0: "1 \<le> T"
  proof -
    have "s \<in> P" using s U by blast
    then show ?thesis using T G.vol_pos[OF P] by force
  qed
  have jT: "Suc (bits T) \<le> Suc T" using bits_le_self[of T] by simp
  have td: "ep ws + ttime ?d \<le> B" using tB tm by linarith
  note D = rdouble_mag[OF P U s ua wa T C ws M T0 jT td]
  have v: "tval (rtrial T ua wa s ws) = (fst (fst (tval ?d)), snd (tval ?d))" unfolding rtrial_def tick_simps j by (rule refl)
  have jm: "mag (Suc (bits T)) \<le> B" using jT T1 by simp
  have tq: "tmag (rtrial T ua wa s ws) = max (mag (Suc (bits T))) (max (tmag ?d) (mag (fst (fst (tval ?d)), snd (tval ?d))))"
    unfolding rtrial_def tmag_simps tick_simps j by (rule refl)
  have wd: "mag (snd (tval ?d)) \<le> B" by (rule wmag_mag) (use D td in linarith)+
  have vm: "mag (fst (fst (tval ?d)), snd (tval ?d)) \<le> B" using D wd by simp
  show "tmag (rtrial T ua wa s ws) \<le> B" unfolding tq max.bounded_iff using jm D vm by blast
  show "wmag B (snd (tval (rtrial T ua wa s ws)))" "mag (fst (tval (rtrial T ua wa s ws))) \<le> B"
    "ep (snd (tval (rtrial T ua wa s ws))) \<le> ep ws + ttime (rtrial T ua wa s ws)" unfolding v tm using D by simp_all
qed

end

end
