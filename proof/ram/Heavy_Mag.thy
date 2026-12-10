section \<open>Magnitudes: Heavy RAM\<close>
theory Heavy_Mag
  imports Heavy_RAM Collect_Mag
begin

lemma gpass_mag:
  fixes mass :: "nat list" and ps :: "helem list"
  assumes mono: "\<And>i. \<rho> i \<le> \<rho> (Suc i)" and p0: "p0 = cnt ps (\<rho> a)" and s0: "s0 = prefix_weight mass ps (\<rho> a)"
    and ae: "a \<le> e" and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "e \<le> B" "\<And>i. i < e \<Longrightarrow> \<rho> (Suc i) \<le> B"
  shows "tmag (gpass mass ps \<rho> \<theta> e (a, p0, s0, None)) \<le> B"
proof -
  define P where "P = (\<lambda>x::nat \<times> nat \<times> nat \<times> nat option. case x of (i, p, s, res) \<Rightarrow>
    res = None \<longrightarrow> i \<le> e \<and> p = cnt ps (\<rho> i) \<and> s = prefix_weight mass ps (\<rho> i))"
  define \<mu> where "\<mu> = (\<lambda>x::nat \<times> nat \<times> nat \<times> nat option. case x of (i, p, s, res) \<Rightarrow> (e - i) + (if res = None then 1 else 0))"
  have body: "P (tval (gbody mass ps \<rho> \<theta> x)) \<and> \<mu> (tval (gbody mass ps \<rho> \<theta> x)) < \<mu> x \<and> tmag (gbody mass ps \<rho> \<theta> x) \<le> B"
    if I: "P x" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) x" for x
  proof -
    obtain i p s res where x: "x = (i, p, s, res)" by (cases x)
    have r: "res = None" "i < e" using live by (simp_all add: x)
    have pk: "p = cnt ps (\<rho> i)" "s = prefix_weight mass ps (\<rho> i)" using I r by (simp_all add: x P_def)
    have pc: "p \<le> cnt ps (\<rho> (Suc i))" using pk(1) cnt_mono[OF mono] by simp
    have sc: "s = vol_pts mass (take p ps)" using pk prefix_weight_cnt by simp
    have A: "tmag (adv mass ps (\<rho> (Suc i)) (p, s)) \<le> B" by (rule adv_mag[OF pc sc B(1,2)])
    have c: "tval (adv mass ps (\<rho> (Suc i)) (p, s)) = (cnt ps (\<rho> (Suc i)), prefix_weight mass ps (\<rho> (Suc i)))"
      using adv_spec(1)[OF pc sc] .
    have cq: "cnt ps (\<rho> (Suc i)) \<le> B" "prefix_weight mass ps (\<rho> (Suc i)) \<le> B"
      by (rule le_trans[OF cnt_le B(1)], rule le_trans[OF pw_le B(2)])
    have iB: "Suc i \<le> B" "\<rho> (Suc i) \<le> B" using r(2) B(3,4) by simp_all
    show ?thesis using A cq iB r by (simp add: gbody_def x c P_def \<mu>_def Suc_diff_le)
  qed
  show ?thesis unfolding gpass_def
    by (rule twhile_mag(2)[where P = P and \<mu> = \<mu>, OF _ body]) (use ae p0 s0 in \<open>simp_all add: P_def\<close>)
qed

lemma rnode_magI: "mag P \<le> B \<Longrightarrow> mag ks \<le> B \<Longrightarrow> t \<le> B \<Longrightarrow> bi \<le> B \<Longrightarrow> mag outs \<le> B \<Longrightarrow>
    w \<le> B \<Longrightarrow> bo \<le> B \<Longrightarrow> mag (RNode P ks t bi outs w bo) \<le> B"
  by simp

lemma posw_mag: "mag (posw ps n pa) \<le> max (mag pa) n"
proof (induction n)
  case 0 then show ?case by (simp add: posw_def)
next
  case (Suc n)
  have "posw ps (Suc n) pa = (posw ps n pa)[snd (ps ! n) := Suc n]" by (simp add: posw_def)
  then show ?case using Suc mag_update_le[of "posw ps n pa" "max (mag pa) (Suc n)" "Suc n" "snd (ps ! n)"] by simp
qed

lemma posc_mag: "mag (posc ps n pa) \<le> mag pa"
proof (induction n)
  case 0 then show ?case by (simp add: posc_def)
next
  case (Suc n)
  have "posc ps (Suc n) pa = (posc ps n pa)[snd (ps ! n) := 0]" by (simp add: posc_def)
  then show ?case using Suc mag_update_le[of "posc ps n pa" "mag pa" 0 "snd (ps ! n)"] by simp
qed

context band_ram
begin

subsection \<open>Magnitudes\<close>

text \<open>The heavy node stores picks below \<open>hS\<close>, radii below \<open>2 D\<close>, positions below the length of
  a search, vertices, and the node's constants.\<close>

lemma bconst_facts:
  assumes "bconst B"
  shows "2 * D \<le> B" "B.hS \<le> B" "N \<le> B" "d \<le> B" "Suc (D div B.hS) \<le> B" "128 * B.hS \<le> B" "B.hw \<le> B"
    "512 * B.bH \<le> B" "Suc (D div B.bS) \<le> B" "128 * B.bS \<le> B" "B.lw \<le> B" "512 * B.bN \<le> B" "Tm \<le> B" "4 \<le> B"
proof -
  have a: "d + 128 * B.hS + 512 * B.bH + 128 * B.bS + 512 * B.bN + Suc (2 * D) \<le> B" "N \<le> B"
    "4 * (Tm + 1) * (Tm + 1) \<le> B" using assms by (simp_all add: bconst_def)
  have hw: "B.hw \<le> D" "B.lw \<le> D" by (simp_all add: B.hw_def B.lw_def)
  have dd: "D div B.hS \<le> D" "D div B.bS \<le> D" by simp_all
  have q: "Suc Tm \<le> 4 * (Tm + 1) * (Tm + 1)" by (rule Suc_le_sq)
  have q4: "4 * 1 * 1 \<le> 4 * (Tm + 1) * (Tm + 1)" by (intro mult_le_mono) simp_all
  show "2 * D \<le> B" "B.hS \<le> B" "N \<le> B" "d \<le> B" "Suc (D div B.hS) \<le> B" "128 * B.hS \<le> B" "B.hw \<le> B"
    "512 * B.bH \<le> B" "Suc (D div B.bS) \<le> B" "128 * B.bS \<le> B" "B.lw \<le> B" "512 * B.bN \<le> B" "Tm \<le> B" "4 \<le> B"
    using a hw dd q q4 by linarith+
qed

lemma band_mags:
  assumes C: "bconst B"
  shows "B.bG \<le> B" "B.bH \<le> B" "B.hS \<le> B" "B.hw \<le> B"
proof -
  note F = bconst_facts[OF C]
  have p: "0 < B.bG" "0 < B.bH" using B.params_pos by simp_all
  have "B.bG \<le> B.hS" "B.bH \<le> B.hS" using p by (simp_all add: B.hS_def)
  then show "B.bG \<le> B" "B.bH \<le> B" "B.hS \<le> B" "B.hw \<le> B" using F(2,7) by linarith+
qed

lemma rpick_mag:
  assumes C: "bconst B" and ps: "length ps \<le> B" "vol_pts mass ps \<le> B" and TB: "T \<le> B"
  shows "tmag (rpick T ps) \<le> B" "tval (rpick T ps) \<le> B"
proof -
  note F = bconst_facts[OF C]
  show "tval (rpick T ps) \<le> B" using rpick_spec(1) B.heavy_pick_range[of T ps] F(2) by simp
  let ?r1 = "\<lambda>i. B.hvrad (4*B.bG*i)"
  have m1: "?r1 i \<le> ?r1 (Suc i)" for i by (rule B.hvrad_mono) simp
  have m2: "B.hvrad i \<le> B.hvrad (Suc i)" for i by (rule B.hvrad_mono) simp
  have hv: "B.hvrad i \<le> B" if "i \<le> B.hS" for i using B.hvrad_le[OF that] F(1) by linarith
  obtain p0 s0 where c0: "tval (adv mass ps (B.hvrad 0) (0, 0)) = (p0, s0)" by (metis prod.exhaust)
  have ps0: "p0 = cnt ps (?r1 0)" "s0 = prefix_weight mass ps (?r1 0)" using adv0(1)[of mass ps "B.hvrad 0"] c0 by simp_all
  have a0: "tmag (adv mass ps (B.hvrad 0) (0, 0)) \<le> B" by (rule adv0_mag[OF ps])
  have bH: "B.bH \<le> B" using F(8) by linarith
  have r1: "?r1 (Suc i) \<le> B" if "i < B.bH" for i
  proof -
    have "4*B.bG*Suc i \<le> 4*B.bG*B.bH" using that by (intro mult_le_mono2) simp
    then have "4*B.bG*Suc i \<le> B.hS" by (simp add: B.hS_def)
    then show ?thesis by (rule hv)
  qed
  have g1: "tmag (gpass mass ps ?r1 (T div B.bH) B.bH (0, p0, s0, None)) \<le> B"
    by (rule gpass_mag[OF m1 ps0 le0 ps bH r1])
  note G1 = gpass_spec[where \<rho> = ?r1 and a = 0 and e = B.bH and \<theta> = "T div B.bH", OF m1 le0 ps0]
  let ?f1 = "List.find (\<lambda>i. prefix_weight mass ps (?r1 (Suc i)) - prefix_weight mass ps (?r1 i) \<le> T div B.bH) [0..<B.bH]"
  note BM = band_mags[OF C]
  have hv0: "B.hvrad 0 \<le> B" by (rule hv) simp
  have tq: "T div B.bH \<le> B" using TB div_le_dividend[of T B.bH] by linarith
  show "tmag (rpick T ps) \<le> B"
  proof (cases ?f1)
    case None
    have cs: "snd (snd (snd (tval (gpass mass ps ?r1 (T div B.bH) B.bH (0, p0, s0, None))))) = None"
      unfolding G1(1) by (rule None)
    show ?thesis unfolding rpick_band
      by (simp only: tmag_simps tick_simps c0 fst_conv snd_conv cs option.case max.bounded_iff mag_simps)
        (use BM a0 g1 hv0 tq le0 in blast)
  next
    case (Some k0)
    have k0: "k0 < B.bH" using Some by (auto simp: find_Some_iff)
    have kh: "4*B.bG*k0 + 3*B.bG \<le> B.hS"
    proof -
      have "4*B.bG*Suc k0 \<le> 4*B.bG*B.bH" using k0 by (intro mult_le_mono2) simp
      then have "4*B.bG*k0 + 4*B.bG \<le> 4*B.bG*B.bH" by (simp add: algebra_simps)
      then show ?thesis by (simp add: B.hS_def)
    qed
    obtain p1 s1 where c1: "tval (adv mass ps (B.hvrad (4*B.bG*k0+B.bG)) (0, 0)) = (p1, s1)" by (metis prod.exhaust)
    have ps1: "p1 = cnt ps (B.hvrad (4*B.bG*k0+B.bG))" "s1 = prefix_weight mass ps (B.hvrad (4*B.bG*k0+B.bG))"
      using adv0(1)[of mass ps "B.hvrad (4*B.bG*k0+B.bG)"] c1 by simp_all
    have a1: "tmag (adv mass ps (B.hvrad (4*B.bG*k0+B.bG)) (0, 0)) \<le> B" by (rule adv0_mag[OF ps])
    have ae: "4*B.bG*k0+B.bG \<le> 4*B.bG*k0+3*B.bG" by simp
    have eB: "4*B.bG*k0+3*B.bG \<le> B" using kh F(2) by linarith
    have r2: "B.hvrad (Suc i) \<le> B" if "i < 4*B.bG*k0+3*B.bG" for i using that kh by (intro hv) simp
    have g2: "tmag (gpass mass ps B.hvrad (T div B.bH div (2*B.bG)) (4*B.bG*k0+3*B.bG) (4*B.bG*k0+B.bG, p1, s1, None)) \<le> B"
      by (rule gpass_mag[OF m2 ps1 ae ps eB r2])
    note G2 = gpass_spec[where \<rho> = B.hvrad and \<theta> = "T div B.bH div (2*B.bG)", OF m2 ae ps1]
    let ?f2 = "List.find (\<lambda>i. prefix_weight mass ps (B.hvrad (Suc i)) - prefix_weight mass ps (B.hvrad i)
        \<le> T div B.bH div (2*B.bG)) [4*B.bG*k0+B.bG..<4*B.bG*k0+3*B.bG]"
    have j: "(case ?f2 of None \<Rightarrow> 0 | Some j \<Rightarrow> j) \<le> B" using eB by (auto split: option.splits simp: find_Some_iff)
    have aB: "4*B.bG*k0+B.bG \<le> B" "B.hvrad (4*B.bG*k0+B.bG) \<le> B" using kh eB by (auto intro: hv)
    have tq2: "T div B.bH div (2*B.bG) \<le> B" using tq div_le_dividend[of "T div B.bH" "2*B.bG"] by linarith
    have cs: "snd (snd (snd (tval (gpass mass ps ?r1 (T div B.bH) B.bH (0, p0, s0, None))))) = Some k0"
      unfolding G1(1) by (rule Some)
    show ?thesis unfolding rpick_band
      by (simp only: tmag_simps tick_simps c0 c1 fst_conv snd_conv cs option.case G2(1) max.bounded_iff mag_simps)
        (use BM a0 g1 hv0 tq aB a1 tq2 eB g2 j le0 in blast)
  qed
qed

lemma rhsets_mag:
  assumes C: "bconst B" and ps: "length ps \<le> B" "vol_pts mass ps \<le> B" and qs: "length qs \<le> B" "vol_pts mass qs \<le> B"
    and Ps: "\<forall>v\<in>set Ps. v < N" and pa: "mag pa \<le> B" and qa: "mag qa \<le> B" and TB: "T \<le> B"
  shows "tmag (rhsets Ps T ps qs pa qa) \<le> B" "mag (tval (rhsets Ps T ps qs pa qa)) \<le> B"
proof -
  note F = bconst_facts[OF C]
  note P1 = rpick_mag[OF C ps TB] and P2 = rpick_mag[OF C qs TB]
  note BM = band_mags[OF C]
  have hr: "B.hvrad (tval (rpick T qq)) \<le> B" "B.hvrad (Suc (tval (rpick T qq))) \<le> B"
    "B.hvrad (tval (rpick T qq)) + B.hw \<le> B" "B.hvrad (tval (rpick T qq)) - B.hw \<le> B" for qq
  proof -
    have ir: "tval (rpick T qq) + B.bG \<le> B.hS" unfolding rpick_spec(1) by (rule B.heavy_pick_range)
    have g1: "1 \<le> B.bG" using B.params_pos(1) by simp
    have a: "B.hvrad (tval (rpick T qq)) \<le> 2*D" "B.hvrad (Suc (tval (rpick T qq))) \<le> 2*D"
      "B.hvrad (tval (rpick T qq) + B.bG) \<le> 2*D" using ir g1 by (intro B.hvrad_le; simp)+
    show "B.hvrad (tval (rpick T qq)) \<le> B" "B.hvrad (Suc (tval (rpick T qq))) \<le> B"
      "B.hvrad (tval (rpick T qq)) - B.hw \<le> B" using a F(1) by linarith+
    show "B.hvrad (tval (rpick T qq)) + B.hw \<le> B" using a(3) B.hvrad_band[of "tval (rpick T qq)"] F(1) by linarith
  qed
  have advp: "tmag (adv mass ps rr (0, 0)) \<le> B" "fst (tval (adv mass ps rr (0, 0))) \<le> B" for rr
    using adv0_mag[OF ps] adv_out(1)[of mass ps rr] ps(1) by simp_all
  have advq: "tmag (adv mass qs rr (0, 0)) \<le> B" "fst (tval (adv mass qs rr (0, 0))) \<le> B" for rr
    using adv0_mag[OF qs] adv_out(1)[of mass qs rr] qs(1) by simp_all
  have pw: "mag (posw ps (length ps) pa) \<le> B" "mag (posw qs (length qs) qa) \<le> B"
    using posw_mag[of ps "length ps" pa] posw_mag[of qs "length qs" qa] pa qa ps(1) qs(1) by simp_all
  have pc: "mag (posc ps (length ps) (posw ps (length ps) pa)) \<le> B" "mag (posc qs (length qs) (posw qs (length qs) qa)) \<le> B"
    using posc_mag[of ps "length ps" "posw ps (length ps) pa"] posc_mag[of qs "length qs" "posw qs (length qs) qa"] pw by simp_all
  have PsB: "mag Ps \<le> B" using Ps F(3) by (auto simp: mag_list_le)
  have fl: "mag (filter f Ps) \<le> B" for f using PsB by simp
  have cs: "d \<le> B" "d div 2 \<le> B" "Suc (D div B.hS) \<le> B" "128 * B.hS \<le> B" "B.hw \<le> B" "512 * B.bH \<le> B" "2 \<le> B"
    "1 \<le> B" using F(4,5,6,7,8,14) div_le_dividend[of d 2] by linarith+
  have ifB: "\<And>c x. x \<le> B \<Longrightarrow> (if c then x else 0) \<le> B" by simp
  show "mag (tval (rhsets Ps T ps qs pa qa)) \<le> B"
    unfolding rhsets_def
    apply (intro tval_bind_magI tval_tret_magI tval_step_magI pair_magI rnode_magI cons_magI nil_magI some_magI none_magI)
    apply (unfold tick_simps mag_simps)
    by (fact pc PsB cs fl le0)+
  show "tmag (rhsets Ps T ps qs pa qa) \<le> B"
    unfolding rhsets_def
    apply (intro tbind_magI step_magI tret_magI tval_bind_magI tval_step_magI pair_magI rnode_magI cons_magI nil_magI
        some_magI none_magI)
    apply (unfold tick_simps mag_simps)
    by ((rule ifB)?, fact P1 P2 advp advq pw pc fl PsB cs pa qa ps(1) qs(1) BM hr le0)+
qed

theorem rheavy_mag:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ua: "cleared ua" and pa: "zeroed pa" and qa: "zeroed qa" and ws: "ws_ok ws"
    and M: "wmag B ws" and C: "bconst B" and tB: "ep ws + ttime (rheavy Ps s ua pa qa ws) \<le> B"
  shows "tmag (rheavy Ps s ua pa qa ws) \<le> B" "mag (tval (rheavy Ps s ua pa qa ws)) \<le> B"
    "wmag B (snd (snd (snd (snd (tval (rheavy Ps s ua pa qa ws))))))"
    "ep (snd (snd (snd (snd (tval (rheavy Ps s ua pa qa ws)))))) \<le> ep ws + ttime (rheavy Ps s ua pa qa ws)"
proof -
  obtain lab seen q t where e: "ws = (lab, seen, q, t)" by (cases ws)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t" "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}"
    "fst q = 0" using ws e by (simp_all add: ws_ok_def)
  have m0: "mag lab \<le> B" "mag seen \<le> B" "mag q \<le> B" using M e by (simp_all add: wmag_def)
  note F = bconst_facts[OF C]
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have TT: "sum_list (map ((!) mass) Ps) = G.vol P" using sum_list_distinct_conv_sum_set[OF dis] Ps(2) by (simp add: G.vol_def)
  let ?T = "G.vol P"
  have TV: "?T \<le> Tm" using G.vol_mono[OF P subset_refl] Tm by linarith
  have TB: "?T \<le> B" using TV F(13) by linarith
  let ?ua1 = "fold (\<lambda>v a. a[v := True]) Ps ua"
  have u0: "length ua = N" "\<forall>v<N. \<not> ua ! v" using ua by (simp_all add: cleared_def)
  have PsN: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  note M1 = fold_mark[OF u0(1) PsN, of True]
  have m1: "marked ?ua1 = P" using M1 u0(2) PN Ps(2) by (auto simp: marked_def)
  have t2: "2 \<le> ttime (rheavy Ps s ua pa qa ws)" unfolding rheavy_def e prod.case tick_simps by linarith
  have tB2: "Suc (Suc t) \<le> B" using tB t2 e by simp
  note A = full_search[where out = True, OF P s m1 refl w0]
  note AS = side_search[OF P subset_refl s m1 refl w0, of True ?T]
  have t1: "t \<le> B" "Suc t \<le> B" using tB2 by simp_all
  note AM = side_mag[OF P subset_refl s m1 refl w0 m0 C t1(1) order_refl, of True]
  let ?r1 = "tval (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D)) t r ltb
       ?T lab seen q)"
  have mk: "\<forall>v<N. fst (snd ?r1) ! v < Suc t" using A(7) by (simp add: le_imp_less_Suc)
  have r1B: "mag ?r1 \<le> B" using AM(2) by simp
  have r1m: "mag (fst ?r1) \<le> B" "mag (fst (snd ?r1)) \<le> B" "mag (fst (snd (snd ?r1))) \<le> B"
    using r1B by (simp_all add: mag_fst_le mag_snd_le)
  note B2 = full_search[where out = False, OF P s m1 refl A(5,6) mk A(8,9,10)]
  note BS = side_search[OF P subset_refl s m1 refl A(5,6) mk A(8,9,10), of False ?T]
  note BM = side_mag[OF P subset_refl s m1 refl A(5,6) mk A(8,9,10) r1m C t1(2) order_refl, of False]
  let ?r2 = "tval (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D))
       (Suc t) r ltb ?T (fst ?r1) (fst (snd ?r1)) (fst (snd (snd ?r1))))"
  have r2B: "mag ?r2 \<le> B" using BM(2) by simp
  let ?ps = "fst (snd (snd (snd ?r1)))" and ?qs = "fst (snd (snd (snd ?r2)))"
  have psB: "length ?ps \<le> B" "vol_pts mass ?ps \<le> B" using A(4) AS(13) TB by linarith+
  have qsB: "length ?qs \<le> B" "vol_pts mass ?qs \<le> B" using B2(4) BS(13) TB by linarith+
  have PsN': "\<forall>v\<in>set Ps. v < N" using PsN by auto
  have paB: "mag pa \<le> B" "mag qa \<le> B" using pa qa by (auto simp: zeroed_def mag_list_le in_set_conv_nth)
  note H = rhsets_mag[OF C psB qsB PsN' paB TB]
  let ?h = "tval (rhsets Ps ?T ?ps ?qs pa qa)"
  let ?ua2 = "fold (\<lambda>v a. a[v := False]) Ps ?ua1"
  have v: "tval (rheavy Ps s ua pa qa ws) = (fst ?h, ?ua2, fst (snd ?h), snd (snd ?h), (fst ?r2, fst (snd ?r2), fst (snd (snd ?r2)), Suc (Suc t)))"
    unfolding rheavy_def e prod.case tick_simps TT by (rule refl)
  have hm: "mag (fst ?h) \<le> B" "mag (fst (snd ?h)) \<le> B" "mag (snd (snd ?h)) \<le> B"
    using H(2) by (blast intro: mag_fst_le mag_snd_le)+
  have rm: "mag (fst ?r2) \<le> B" "mag (fst (snd ?r2)) \<le> B" "mag (fst (snd (snd ?r2))) \<le> B"
    using r2B by (blast intro: mag_fst_le mag_snd_le)+
  have um: "mag ?ua2 \<le> B" "mag ?ua1 \<le> B" by simp_all
  have tm: "mag (Suc (Suc t)) \<le> B" "mag ?T \<le> B" "mag (Suc t) \<le> B" using tB2 TB by simp_all
  have cdm: "mag (int (2*D)) \<le> B"
  proof -
    have "2*D \<le> B" using F(1) .
    moreover have "mag (int (2*D)) = 2*D" by (simp only: mag_int_def abs_of_nat nat_int)
    ultimately show ?thesis by simp
  qed
  have vm: "mag (fst ?h, ?ua2, fst (snd ?h), snd (snd ?h), (fst ?r2, fst (snd ?r2), fst (snd (snd ?r2)), Suc (Suc t))) \<le> B"
    by (intro pair_magI hm rm um tm)
  show "mag (tval (rheavy Ps s ua pa qa ws)) \<le> B" unfolding v by (rule vm)
  show "wmag B (snd (snd (snd (snd (tval (rheavy Ps s ua pa qa ws))))))"
    unfolding v wmag_def prod.case snd_conv using rm by blast
  show "ep (snd (snd (snd (snd (tval (rheavy Ps s ua pa qa ws)))))) \<le> ep ws + ttime (rheavy Ps s ua pa qa ws)"
    unfolding v using t2 e by simp
  show "tmag (rheavy Ps s ua pa qa ws) \<le> B"
    unfolding rheavy_def e prod.case
    apply (intro tbind_magI step_magI tret_magI)
    apply (unfold tick_simps TT)
    by (fact um tm cdm AM(1) BM(1) H(1) vm)+
qed

end

end
