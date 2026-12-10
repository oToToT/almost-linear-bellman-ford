section \<open>Magnitudes: Collect RAM\<close>
theory Collect_Mag
  imports Collect_RAM Trial_Mag
begin

context band_ram
begin

subsection \<open>Magnitudes\<close>

lemma unmark_mag: "tmag (unmark ua v a ps) \<le> v"
  by (induction ua v a ps rule: unmark.induct) auto

lemma unmark_vol: "snd (tval (unmark ua v a ps)) \<le> v"
  by (induction ua v a ps rule: unmark.induct) (auto intro: le_trans[OF _ diff_le_self])

lemma rc_mag: "wmag B (snd (snd (snd x))) \<Longrightarrow> ep (snd (snd (snd x))) \<le> B \<Longrightarrow>
    mag (snd (x :: rcover option \<times> bool list \<times> bool list \<times> wstate)) \<le> B"
  using wmag_mag[of B "snd (snd (snd x))"] by (cases x) simp

theorem rcollect_mag:
  assumes P: "P \<subseteq> V" and T: "T = G.vol P" and C: "bconst B"
  shows "U \<subseteq> P \<Longrightarrow> W \<subseteq> P \<Longrightarrow> length ua = N \<Longrightarrow> length wa = N \<Longrightarrow> marked ua = U \<Longrightarrow> marked wa = W \<Longrightarrow>
    vU = G.vol U \<Longrightarrow> vW = G.vol W \<Longrightarrow> ws_ok ws \<Longrightarrow> wmag B ws \<Longrightarrow> ep ws + ttime (rcollect T cs ua wa vU vW ws) \<le> B \<Longrightarrow>
    tmag (rcollect T cs ua wa vU vW ws) \<le> B \<and> wmag B (snd (snd (snd (tval (rcollect T cs ua wa vU vW ws))))) \<and>
    mag (fst (tval (rcollect T cs ua wa vU vW ws))) \<le> B \<and>
    ep (snd (snd (snd (tval (rcollect T cs ua wa vU vW ws))))) \<le> ep ws + ttime (rcollect T cs ua wa vU vW ws)"
proof (induction cs arbitrary: U W ua wa vU vW ws)
  case Nil
  have "mag ws \<le> B" using wmag_mag[OF Nil.prems(10)] Nil.prems(11) by simp
  then show ?case using Nil.prems(10) by simp
next
  case (Cons s ss)
  note pre = Cons.prems
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have TB: "T \<le> B" by (rule bconst_T1[OF C TV])
  have vU1: "G.vol U \<le> G.vol P" by (rule G.vol_mono) (use P pre(1) in blast)+
  have vW1: "G.vol W \<le> G.vol P" by (rule G.vol_mono) (use P pre(2) in blast)+
  have vU: "vU \<le> T" "vW \<le> T" using vU1 vW1 pre(7,8) T by simp_all
  have vUB: "vU \<le> B" "vW \<le> B" using vU TB by linarith+
  have wsB: "mag ws \<le> B" using wmag_mag[OF pre(10)] pre(11) by simp
  have NB: "N \<le> B" using C by (simp add: bconst_def)
  show ?case
  proof (cases "4*vU \<le> 3*T \<or> 4*vW \<le> 3*T")
    case True
    then show ?thesis using wsB pre(10) by auto
  next
    case go: False
    show ?thesis
    proof (cases "s < N \<and> ua ! s \<and> wa ! s")
      case False
      have h: "(s < N \<and> ua ! s \<and> wa ! s) = False" using False by blast
      have v: "tval (rcollect T (s # ss) ua wa vU vW ws) = tval (rcollect T ss ua wa vU vW ws)"
        and t: "ttime (rcollect T (s # ss) ua wa vU vW ws) = 8 + ttime (rcollect T ss ua wa vU vW ws)"
        and m: "tmag (rcollect T (s # ss) ua wa vU vW ws) = tmag (rcollect T ss ua wa vU vW ws)"
        using go by (simp_all only: rcollect.simps h) simp_all
      have tr: "ep ws + ttime (rcollect T ss ua wa vU vW ws) \<le> B" using pre(11) t by linarith
      note IH = Cons.IH[OF pre(1-10) tr]
      show ?thesis unfolding v t m using IH by linarith
    next
      case mem: True
      have sUW: "s \<in> U" "s \<in> W" using mem pre(5,6) by (auto simp: marked_def)
      note R = rtrial_spec[OF P pre(1,2) sUW pre(5,6) T pre(9)]
      let ?tr = "rtrial T ua wa s ws"
      have ttr: "ttime ?tr \<le> ttime (rcollect T (s # ss) ua wa vU vW ws)"
        using go mem by (auto split: option.splits rtrial.splits)
      have trB: "ep ws + ttime ?tr \<le> B" using pre(11) ttr by linarith
      note RM = rtrial_mag[OF P pre(1,2) sUW pre(5,6) T pre(9,10) C trB]
      show ?thesis
      proof (cases "\<exists>out ps a0 b0 c1 c2. fst (tval ?tr) = Some (RTCut out ps a0 b0 c1 c2)")
        case False
        have hv: "(case fst (tval ?tr) of Some (RTCut out ps a0 b0 c1 c2) \<Rightarrow> X out ps a0 b0 c1 c2 | _ \<Rightarrow> Y) = Y" for X Y
          using False by (cases "fst (tval ?tr)") (auto split: rtrial.splits)
        have v: "tval (rcollect T (s # ss) ua wa vU vW ws) = (Some (RCenter s), ua, wa, snd (tval ?tr))"
          and t: "ttime (rcollect T (s # ss) ua wa vU vW ws) = 9 + ttime ?tr"
          and m: "tmag (rcollect T (s # ss) ua wa vU vW ws) = max (tmag ?tr) (mag (Some (RCenter s), ua, wa, snd (tval ?tr)))"
          using go mem by (simp_all add: hv)
        have ws': "mag (snd (tval ?tr)) \<le> B" using wmag_mag[OF RM(2)] RM(4) trB by linarith
        show ?thesis unfolding v t m using RM ws' mem NB by simp
      next
        case True
        then obtain out ps a0 b0 c1 c2 where z: "fst (tval ?tr) = Some (RTCut out ps a0 b0 c1 c2)" by blast
        have zB: "mag (RTCut out ps a0 b0 c1 c2) \<le> B" using RM(3) z by simp
        have joinB: "mag (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) y) \<le> B" if "mag y \<le> B" for y
        proof (cases y)
          case (Some a)
          have "mag (rjoin out (RTCut out ps a0 b0 c1 c2) a) \<le> B"
            using that zB Some by (cases a) simp_all
          then show ?thesis using Some by simp
        qed simp
        show ?thesis
        proof (cases out)
          case o: True
          let ?u = "tval (unmark ua vU a0 ps)"
          note M = unmark_spec[OF pre(3), of vU a0 ps]
          have tA: "set (map snd (take a0 ps)) = rslice ps a0" by (simp add: rslice_def)
          have cut: "budget_trial P U W s = Band_Cut out (rslice ps a0) (rslice ps b0) (rslice ps c2 - rslice ps c1)"
            using R(1) z by (simp add: rtabs_def)
          have mu: "marked (fst ?u) = U - rslice ps a0" "length (fst ?u) = N" "snd ?u = G.vol (U - rslice ps a0)"
            using M pre(5,7) tA by simp_all
          have UA: "U - rslice ps a0 \<subseteq> P" using pre(1) by blast
          let ?rc = "rcollect T ss (fst ?u) wa (snd ?u) vW (snd (tval ?tr))"
          have v: "tval (rcollect T (s # ss) ua wa vU vW ws) = (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst (tval ?rc)), snd (tval ?rc))"
            and t: "ttime (rcollect T (s # ss) ua wa vU vW ws) = 8 + ttime ?tr + ttime (unmark ua vU a0 ps) + ttime ?rc + 2"
            and m: "tmag (rcollect T (s # ss) ua wa vU vW ws) = max (tmag ?tr) (max (tmag (unmark ua vU a0 ps)) (max (tmag ?rc)
                (mag (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst (tval ?rc)), snd (tval ?rc)))))"
            using go mem z o by simp_all
          have rcB: "ep (snd (tval ?tr)) + ttime ?rc \<le> B" using RM(4) pre(11) t by linarith
          note IH = Cons.IH[OF UA pre(2) mu(2) pre(4) mu(1) pre(6) mu(3) pre(8) R(2) RM(2) rcB]
          have um: "tmag (unmark ua vU a0 ps) \<le> B" using unmark_mag[of ua vU a0 ps] vUB by linarith
          have ws': "mag (snd (tval ?rc)) \<le> B" by (rule rc_mag) (use IH rcB in linarith)+
          show ?thesis unfolding v t m using RM(1) um IH joinB ws' RM(4) by (simp; linarith?)
        next
          case o: False
          let ?u = "tval (unmark wa vW a0 ps)"
          note M = unmark_spec[OF pre(4), of vW a0 ps]
          have tA: "set (map snd (take a0 ps)) = rslice ps a0" by (simp add: rslice_def)
          have mu: "marked (fst ?u) = W - rslice ps a0" "length (fst ?u) = N" "snd ?u = G.vol (W - rslice ps a0)"
            using M pre(6,8) tA by simp_all
          have WA: "W - rslice ps a0 \<subseteq> P" using pre(2) by blast
          let ?rc = "rcollect T ss ua (fst ?u) vU (snd ?u) (snd (tval ?tr))"
          have v: "tval (rcollect T (s # ss) ua wa vU vW ws) = (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst (tval ?rc)), snd (tval ?rc))"
            and t: "ttime (rcollect T (s # ss) ua wa vU vW ws) = 8 + ttime ?tr + ttime (unmark wa vW a0 ps) + ttime ?rc + 2"
            and m: "tmag (rcollect T (s # ss) ua wa vU vW ws) = max (tmag ?tr) (max (tmag (unmark wa vW a0 ps)) (max (tmag ?rc)
                (mag (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst (tval ?rc)), snd (tval ?rc)))))"
            using go mem z o by simp_all
          have rcB: "ep (snd (tval ?tr)) + ttime ?rc \<le> B" using RM(4) pre(11) t by linarith
          note IH = Cons.IH[OF pre(1) WA pre(3) mu(2) pre(5) mu(1) pre(7) mu(3) R(2) RM(2) rcB]
          have um: "tmag (unmark wa vW a0 ps) \<le> B" using unmark_mag[of wa vW a0 ps] vUB by linarith
          have ws': "mag (snd (tval ?rc)) \<le> B" by (rule rc_mag) (use IH rcB in linarith)+
          show ?thesis unfolding v t m using RM(1) um IH joinB ws' RM(4) by (simp; linarith?)
        qed
      qed
    qed
  qed
qed

end

end
