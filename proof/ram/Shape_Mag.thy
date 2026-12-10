section \<open>Magnitudes: Shape RAM\<close>
theory Shape_Mag
  imports Shape_RAM Heavy_Mag
begin

subsection \<open>Magnitudes of the sorting\<close>

lemma push_mag: "mag ((a :: 'a::mag list list)[v := x # a ! v]) \<le> max (mag a) (mag x)"
proof (cases "v < length a")
  case True
  have "mag (a ! v) \<le> mag a" using True by (simp add: mag_list_elem)
  then show ?thesis using mag_update_le[of a "max (mag a) (mag x)" "x # a ! v" v] by simp
qed simp

lemma fold_push_mag: "mag (fold (\<lambda>v a. a[v := x # a ! v]) l (a :: 'a::mag list list)) \<le> max (mag a) (mag x)"
proof (induction l arbitrary: a)
  case (Cons v l)
  have "mag (fold (\<lambda>v a. a[v := x # a ! v]) l (a[v := x # a ! v])) \<le> max (mag (a[v := x # a ! v])) (mag x)"
    by (rule Cons.IH)
  then show ?case using push_mag[of a v x] by simp
qed simp

lemma dist_mk_mag: "mag (dist_mk j Ls bk) \<le> max (mag bk) (j + length Ls)"
proof (induction Ls arbitrary: j)
  case (Cons l Ls)
  have "mag (dist_mk j (l # Ls) bk) \<le> max (mag (dist_mk (Suc j) Ls bk)) j" using fold_push_mag[of j l] by simp
  then show ?case using Cons.IH[of "Suc j"] by simp
qed simp

lemma dist_out_mag: "mag (fold (\<lambda>v a. fold (\<lambda>j a. a[j := v # a ! j]) (bk ! v) a) vs out) \<le> max (mag out) (mag vs)"
proof (induction vs arbitrary: out)
  case (Cons v vs)
  let ?o = "fold (\<lambda>j a. a[j := v # a ! j]) (bk ! v) out"
  have "mag ?o \<le> max (mag out) v" using fold_push_mag[of v "bk ! v" out] by simp
  then show ?case using Cons.IH[of ?o] by simp
qed simp

lemma fold_clear_mag: "mag (fold (\<lambda>v a. a[v := []]) l (a :: 'a::mag list list)) \<le> mag a"
proof (induction l arbitrary: a)
  case (Cons v l)
  have "mag (a[v := []]) \<le> mag a" by (rule mag_update_le) simp_all
  then show ?case using le_trans[OF Cons.IH[of "a[v := []]"]] by simp
qed simp

lemma distribute_mag:
  assumes "mag Ps \<le> B" "mag bk \<le> B" "length Ls \<le> B"
  shows "tmag (distribute Ps Ls bk) \<le> B" "mag (tval (distribute Ps Ls bk)) \<le> B"
proof -
  have m1: "mag (dist_mk 0 Ls bk) \<le> B" using dist_mk_mag[of 0 Ls bk] assms by simp
  have a: "mag (dist_out (dist_mk 0 Ls bk) Ps (replicate (length Ls) [])) \<le> max (mag (replicate (length Ls) ([] :: nat list))) (mag Ps)"
    using dist_out_mag[of "dist_mk 0 Ls bk" "rev Ps" "replicate (length Ls) []"] unfolding dist_out_def by simp
  have b: "mag (replicate (length Ls) ([] :: nat list)) \<le> B" by (rule mag_replicate_le) simp
  have m2: "mag (dist_out (dist_mk 0 Ls bk) Ps (replicate (length Ls) [])) \<le> B" using a b assms(1) by simp
  have m3: "mag (fold (\<lambda>v a. a[v := []]) Ps (dist_mk 0 Ls bk)) \<le> B" using fold_clear_mag m1 le_trans by blast
  show "mag (tval (distribute Ps Ls bk)) \<le> B" using m2 m3 by (simp add: distribute_def)
  then show "tmag (distribute Ps Ls bk) \<le> B" using m1 m2 m3 by (simp add: distribute_def mag_list_le)
qed

lemma trip_mag: "mag (trip xs) \<le> mag xs"
  by (induction xs rule: trip.induct) auto

lemma map_snd_mag: "mag (map snd (l :: helem list)) \<le> mag l"
  by (induction l) auto

lemma cut3_mag: "mag (concat (map cut3 zs)) \<le> mag zs"
proof (induction zs)
  case (Cons z zs)
  have c3: "mag (cut3 z) \<le> mag z"
  proof (cases z)
    case (RTCut out ps a b c1 c2)
    have h: "mag (map snd (take n ps)) \<le> mag ps" "mag (map snd (drop c1 (take c2 ps))) \<le> mag ps" for n
      by (rule le_trans[OF map_snd_mag], simp)+
    show ?thesis unfolding RTCut cut3_def using h by (simp add: le_max_iff_disj)
  qed (simp add: cut3_def)
  have e: "mag (concat (map cut3 (z # zs))) = max (mag (cut3 z)) (mag (concat (map cut3 zs)))" by simp
  have f: "mag (z # zs) = max (mag z) (mag zs)" by simp
  show ?case unfolding e f using c3 Cons.IH by (rule max.mono)
qed simp

lemma trip_len: "length (trip xs) \<le> length xs"
  by (induction xs rule: trip.induct) auto

lemma dist_out_len: "length (dist_out bk Ps out) = length out"
proof -
  have "length (fold (\<lambda>v a. fold (\<lambda>j a. a[j := v # a ! j]) (bk ! v) a) vs out) = length out" for vs
    by (induction vs arbitrary: out) (simp_all add: fold_upd_length)
  then show ?thesis by (simp add: dist_out_def)
qed

lemma map_pair_mag: "mag L \<le> B \<Longrightarrow> mag x \<le> B \<Longrightarrow> mag (map (\<lambda>l. (l, x)) L) \<le> B"
  by (induction L) auto

lemma map_fs_mag: "mag xs \<le> B \<Longrightarrow> mag (map (fst \<circ> snd) xs) \<le> B"
  by (induction xs) (auto intro: mag_fst_le mag_snd_le)

lemma rkids_mag: "mag xs \<le> B \<Longrightarrow> mag R \<le> B \<Longrightarrow> mag (rkids sd xs R) \<le> B"
  using map_fs_mag[of xs B] by (cases sd) simp_all

lemma outsT_mag: "mag (outsT i xs R) \<le> max (max (mag xs) (mag R)) (i + length xs)"
  by (induction i xs R rule: outsT.induct) auto

lemma outsF_mag: "mag (outsF i xs) \<le> max (mag xs) (i + length xs)"
  by (induction i xs rule: outsF.induct) auto

lemma routs_mag: "mag (routs sd xs R) \<le> max (max (mag xs) (mag R)) (Suc (length xs))"
  using outsT_mag[of 0 xs R] outsF_mag[of 1 "rev xs"] by (auto simp: routs_def)

context band_ram
begin

subsection \<open>Magnitudes\<close>

text \<open>A node stores vertices, indices of its sets (fewer than three per cut) and its constants.\<close>

lemma zeroed_mag: "zeroed a \<Longrightarrow> mag a = 0"
proof -
  assume "zeroed a"
  then have "\<forall>x\<in>set a. x \<le> 0" unfolding zeroed_def by (auto simp: in_set_conv_nth)
  then have "mag a \<le> 0" unfolding mag_nat_list_le .
  then show ?thesis by simp
qed

lemma emptied_mag: "emptied n bk \<Longrightarrow> mag bk = 0"
proof -
  assume "emptied n bk"
  then have "\<forall>x\<in>set bk. mag x \<le> 0" unfolding emptied_def by (auto simp: in_set_conv_nth)
  then have "mag bk \<le> 0" unfolding mag_list_le .
  then show ?thesis by simp
qed

lemma rside_mag:
  assumes C: "bconst B" and Ps: "mag Ps \<le> B" and zs: "mag zs \<le> B" "Suc (3 * length zs) \<le> B" and R: "mag R \<le> B"
    and xw: "mag xw \<le> B"
  shows "tmag (rside Ps sd zs R xw) \<le> B" "mag (tval (rside Ps sd zs R xw)) \<le> B"
    "snd (snd (snd (snd (snd (snd (tval (rside Ps sd zs R xw))))))) = snd (snd (snd (snd (snd xw))))"
proof -
  obtain ua wa pa qa bk ws where e: "xw = (ua, wa, pa, qa, bk, ws)" by (cases xw) auto
  note F = bconst_facts[OF C]
  have x: "mag pa \<le> B" "mag qa \<le> B" "mag bk \<le> B" "mag ws \<le> B" using xw e by simp_all
  have ub: "mag ua \<le> B" "mag wa \<le> B" by simp_all
  let ?Ls = "concat (map cut3 zs)"
  have nL: "length ?Ls = 3 * length zs" by (simp add: length_concat cut3_def comp_def sum_list_triv)
  have Lm: "mag ?Ls \<le> B" using cut3_mag[of zs] zs(1) by linarith
  have lB: "length ?Ls \<le> B" using nL zs(2) by linarith
  note DM = distribute_mag[OF Ps x(3) lB]
  let ?dd = "tval (distribute Ps ?Ls bk)"
  have d1: "mag (fst ?dd) \<le> B" "mag (snd ?dd) \<le> B" using DM(2) by (blast intro: mag_fst_le mag_snd_le)+
  have dl: "length (fst ?dd) = length ?Ls" by (simp add: distribute_def dist_out_len)
  let ?xr = "trip (fst ?dd)"
  have xrm: "mag ?xr \<le> B" using trip_mag[of "fst ?dd"] d1(1) by linarith
  have xrl: "Suc (length ?xr) \<le> B" using trip_len[of "fst ?dd"] dl nL zs(2) by linarith
  have dB: "mag d \<le> B" using F(4) by simp
  have km: "mag (map (\<lambda>l. (l, d)) (rkids sd ?xr R)) \<le> B" by (rule map_pair_mag[OF rkids_mag[OF xrm R] dB])
  have om: "mag (routs sd ?xr R) \<le> B" using routs_mag[of sd ?xr R] xrm R xrl by simp
  let ?nd = "RNode Ps (map (\<lambda>l. (l, d)) (rkids sd ?xr R)) (Suc (D div B.bS)) (128 * B.bS) (routs sd ?xr R) B.lw (512 * B.bN)"
  have nm: "mag ?nd \<le> B" by (rule rnode_magI[OF Ps km _ _ om]) (fact F(9-12))+
  have vm: "mag (?nd, (ua, wa, pa, qa, snd ?dd, ws)) \<le> B" by (intro pair_magI nm x ub d1(2))
  have v: "tval (rside Ps sd zs R xw) = (?nd, (ua, wa, pa, qa, snd ?dd, ws))"
    unfolding rside_def e prod.case tick_simps band_flat by (rule refl)
  show "mag (tval (rside Ps sd zs R xw)) \<le> B" unfolding v by (rule vm)
  show "snd (snd (snd (snd (snd (snd (tval (rside Ps sd zs R xw))))))) = snd (snd (snd (snd (snd xw))))"
  proof -
    have "snd (snd (snd (snd (snd (snd (tval (rside Ps sd zs R xw))))))) = ws" unfolding v snd_conv ..
    then show ?thesis using e by simp
  qed
  show "tmag (rside Ps sd zs R xw) \<le> B"
    unfolding rside_def e prod.case
    apply (intro tbind_magI step_magI tret_magI)
    apply (unfold tick_simps band_flat)
    by (fact Lm DM(1) xrm km om vm nm bconst_band[OF C])+
qed

abbreviation xws :: "rws \<Rightarrow> wstate" where "xws xw \<equiv> snd (snd (snd (snd (snd xw))))"

theorem rshape_mag:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and xw: "rws_ok xw"
    and M: "wmag B (xws xw)" and C: "bconst B" and tB: "ep (xws xw) + ttime (rshape Ps xw) \<le> B"
  defines "x \<equiv> rshape Ps xw"
  shows "tmag x \<le> B" "mag (fst (tval x)) \<le> B" "wmag B (xws (snd (tval x)))"
    "ep (xws (snd (tval x))) \<le> ep (xws xw) + ttime x"
proof -
  obtain ua wa pa qa bk ws where e: "xw = (ua, wa, pa, qa, bk, ws)" by (cases xw) auto
  have w0: "cleared ua" "cleared wa" "zeroed pa" "zeroed qa" "emptied N bk" "ws_ok ws"
    using xw e by (simp_all add: rws_ok_def)
  have z: "mag pa = 0" "mag qa = 0" "mag bk = 0" using w0 zeroed_mag emptied_mag by blast+
  note F = bconst_facts[OF C]
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have PsN: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  have PsB: "mag Ps \<le> B" using PsN F(3) by (auto simp: mag_nat_list_le)
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have TT: "sum_list (map ((!) mass) Ps) = G.vol P" using sum_list_distinct_conv_sum_set[OF dis] Ps(2) by (simp add: G.vol_def)
  have lP: "length Ps \<le> G.vol P" using card_le_vol[OF PN] distinct_card[OF dis] Ps(2) by simp
  let ?T = "G.vol P"
  have TV: "?T \<le> Tm" using G.vol_mono[OF P subset_refl] Tm by linarith
  have TB: "?T \<le> B" using TV F(13) by linarith
  have T3: "Suc (3 * ?T) \<le> B"
  proof -
    have a: "Suc (3 * ?T) \<le> 4 * (?T + 1) * 1" by simp
    have b: "4 * (?T + 1) * 1 \<le> 4 * (Tm + 1) * (Tm + 1)" using TV by (intro mult_le_mono) simp_all
    show ?thesis using a b C unfolding bconst_def by linarith
  qed
  let ?ua1 = "fold (\<lambda>v a. a[v := True]) Ps ua" and ?wa1 = "fold (\<lambda>v a. a[v := True]) Ps wa"
  have u0: "length ua = N" "\<forall>v<N. \<not> ua ! v" "length wa = N" "\<forall>v<N. \<not> wa ! v"
    using w0(1,2) by (simp_all add: cleared_def)
  note MU = fold_mark[OF u0(1) PsN, of True] and MW = fold_mark[OF u0(3) PsN, of True]
  have mu: "marked ?ua1 = P" "marked ?wa1 = P" using MU MW u0 PN Ps(2) by (auto simp: marked_def)
  note CO = rcollect_spec[OF P refl subset_refl subset_refl conjunct1[OF MU] conjunct1[OF MW] mu refl refl w0(6), of Ps,
      unfolded collect_ok_def]
  let ?c = "rcollect ?T Ps ?ua1 ?wa1 ?T ?T ws"
  let ?y = "tval ?c"
  let ?ua3 = "fold (\<lambda>v a. a[v := False]) Ps (fst (snd ?y))" and ?wa3 = "fold (\<lambda>v a. a[v := False]) Ps (fst (snd (snd ?y)))"
  have ws: "ws = xws xw" using e by simp
  have ttc: "ttime ?c \<le> ttime x"
    unfolding x_def rshape_def e prod.case tick_simps TT by linarith
  have tc: "ep ws + ttime ?c \<le> B" using tB ttc ws x_def by simp
  note CM = rcollect_mag[OF P refl C subset_refl subset_refl conjunct1[OF MU] conjunct1[OF MW] mu refl refl w0(6) _ tc]
  have CM': "tmag ?c \<le> B" "wmag B (snd (snd (snd ?y)))" "mag (fst ?y) \<le> B" "ep (snd (snd (snd ?y))) \<le> ep ws + ttime ?c"
    using CM M ws by simp_all
  have ws2: "ws_ok (snd (snd (snd ?y)))" and mo: "collect_more P (band_allowance P Ps P P) (length Ps) P P (fst ?y)"
    and l2: "length (fst (snd ?y)) = N" "length (fst (snd (snd ?y))) = N"
    and m2: "marked (fst (snd ?y)) \<subseteq> P" "marked (fst (snd (snd ?y))) \<subseteq> P"
    using CO by blast+
  have wsB: "mag (snd (snd (snd ?y))) \<le> B" by (rule wmag_mag) (use CM' tc in linarith)+
  have cm: "mag ?T \<le> B" "mag ?ua1 \<le> B" "mag ?wa1 \<le> B" "mag ?ua3 \<le> B" "mag ?wa3 \<le> B" "mag ([] :: nat list) \<le> B"
    using TB by simp_all
  have all: "tmag x \<le> B \<and> mag (fst (tval x)) \<le> B \<and> wmag B (xws (snd (tval x))) \<and> ep (xws (snd (tval x))) \<le> ep (xws xw) + ttime x"
  proof (cases "fst ?y")
    case None
    let ?o = "(RNode Ps [] 1 0 [] 0 0, (?ua3, ?wa3, pa, qa, bk, snd (snd (snd ?y))))"
    have tm: "tmag x = max (mag ?T) (max (mag ?ua1) (max (mag ?wa1) (max (tmag ?c) (max (mag ([] :: nat list))
        (max (mag ?ua3) (max (mag ?wa3) (mag ?o)))))))"
      unfolding x_def rshape_def e prod.case tmag_simps tick_simps TT None option.case by (rule refl)
    have tv: "tval x = ?o" unfolding x_def rshape_def e prod.case tick_simps TT None option.case by (rule refl)
    have nm: "mag (RNode Ps [] 1 0 [] 0 0) \<le> B" using PsB F(14) by simp
    have om: "mag ?o \<le> B" by (intro pair_magI nm cm) (simp_all add: z wsB)
    have "tmag x \<le> B" unfolding tm max.bounded_iff using cm CM'(1) om by blast
    then show ?thesis unfolding tv using nm CM'(2,4) ttc ws by simp
  next
    case (Some cv)
    show ?thesis
    proof (cases cv)
      case (RCenter s)
      have yc: "fst ?y = Some (RCenter s)" using Some RCenter by simp
      have sP: "s \<in> P" using mo yc by (simp add: collect_more_def)
      have c3: "cleared ?ua3"
      proof -
        note MM = fold_mark[OF l2(1) PsN, of False]
        have "\<not> ?ua3 ! u" if "u < N" for u using MM that m2(1) Ps(2) by (auto simp: marked_def)
        then show ?thesis using MM by (simp add: cleared_def)
      qed
      let ?h = "rheavy Ps s ?ua3 pa qa (snd (snd (snd ?y)))"
      let ?o = "(fst (tval ?h), (fst (snd (tval ?h)), ?wa3, fst (snd (snd (tval ?h))), fst (snd (snd (snd (tval ?h)))), bk,
          snd (snd (snd (snd (tval ?h))))))"
      have tt: "ttime x = (2 * length Ps + 1) + ((3 * length Ps + 1) + ((3 * length Ps + 1) + (ttime ?c +
          ((3 * length Ps + 1) + ((3 * length Ps + 1) + ((3 * length Ps + 1) + (ttime ?h + 0)))))))"
        unfolding x_def rshape_def e prod.case tick_simps TT yc option.case rcover.case by (rule refl)
      have th: "ep (snd (snd (snd ?y))) + ttime ?h \<le> B" using CM'(4) tt tB ws x_def by simp
      note HM = rheavy_mag[OF P sP Ps c3 w0(3,4) ws2 CM'(2) C th]
      have tv: "tval x = ?o" unfolding x_def rshape_def e prod.case tick_simps TT yc option.case rcover.case by (rule refl)
      have tm: "tmag x = max (mag ?T) (max (mag ?ua1) (max (mag ?wa1) (max (tmag ?c) (max (mag ([] :: nat list))
          (max (mag ?ua3) (max (mag ?wa3) (max (tmag ?h) (mag ?o))))))))"
        unfolding x_def rshape_def e prod.case tmag_simps tick_simps TT yc option.case rcover.case by (rule refl)
      have hm: "mag (fst (tval ?h)) \<le> B" "mag (fst (snd (tval ?h))) \<le> B" "mag (fst (snd (snd (tval ?h)))) \<le> B"
        "mag (fst (snd (snd (snd (tval ?h))))) \<le> B" "mag (snd (snd (snd (snd (tval ?h))))) \<le> B"
        using HM(2) by (blast intro: mag_fst_le mag_snd_le)+
      have om: "mag ?o \<le> B" by (intro pair_magI hm cm) (simp add: z)
      have "tmag x \<le> B" unfolding tm max.bounded_iff using cm CM'(1) HM(1) om by blast
      then show ?thesis unfolding tv using hm HM(3,4) CM'(4) tt ws by simp
    next
      case (RSide sd zs)
      have yc: "fst ?y = Some (RSide sd zs)" using Some RSide by simp
      let ?R = "filter (\<lambda>v. (if sd then fst (snd ?y) else fst (snd (snd ?y))) ! v) Ps"
      have zl: "length zs \<le> length Ps" using mo yc by (simp add: collect_more_def)
      have zm: "mag zs \<le> B" using CM'(3) yc by simp
      have z3: "Suc (3 * length zs) \<le> B" using zl lP T3 by linarith
      have RB: "mag ?R \<le> B" using PsB by simp
      let ?xw = "(?ua3, ?wa3, pa, qa, bk, snd (snd (snd ?y)))"
      have xB: "mag ?xw \<le> B" by (intro pair_magI cm) (simp_all add: z wsB)
      note SM = rside_mag[OF C PsB zm z3 RB xB, of sd]
      have tt: "ttime x = (2 * length Ps + 1) + ((3 * length Ps + 1) + ((3 * length Ps + 1) + (ttime ?c +
          ((3 * length Ps + 1) + ((3 * length Ps + 1) + ((3 * length Ps + 1) + ttime (rside Ps sd zs ?R ?xw)))))))"
        unfolding x_def rshape_def e prod.case tick_simps TT yc option.case rcover.case by (rule refl)
      have tv: "tval x = tval (rside Ps sd zs ?R ?xw)"
        unfolding x_def rshape_def e prod.case tick_simps TT yc option.case rcover.case by (rule refl)
      have tm: "tmag x = max (mag ?T) (max (mag ?ua1) (max (mag ?wa1) (max (tmag ?c) (max (mag ?R)
          (max (mag ?ua3) (max (mag ?wa3) (tmag (rside Ps sd zs ?R ?xw))))))))"
        unfolding x_def rshape_def e prod.case tmag_simps tick_simps TT yc option.case rcover.case by (rule refl)
      have "tmag x \<le> B" unfolding tm max.bounded_iff using cm CM'(1) RB SM(1) by blast
      moreover have "mag (fst (tval (rside Ps sd zs ?R ?xw))) \<le> B" using SM(2) by (rule mag_fst_le)
      ultimately show ?thesis unfolding tv using SM(3) CM'(2,4) tt ws by simp
    qed
  qed
  then show "tmag x \<le> B" "mag (fst (tval x)) \<le> B" "wmag B (xws (snd (tval x)))"
    "ep (xws (snd (tval x))) \<le> ep (xws xw) + ttime x" by blast+
qed

end

end
