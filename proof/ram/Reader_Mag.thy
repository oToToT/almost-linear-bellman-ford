section \<open>Magnitudes: Reader RAM\<close>
theory Reader_Mag
  imports Reader_RAM
begin

context rreader
begin

subsection \<open>Magnitudes\<close>

text \<open>The reader stores cursor positions and prefix masses, block and shell indices below
  \<open>4 G (n + 1)\<close>, radii below \<open>D\<close> times that, plus the band width \<open>w\<close>, and table values
  below \<open>T\<close>.\<close>

definition rconst :: "nat \<Rightarrow> bool" where
  "rconst B \<longleftrightarrow> q \<le> B \<and> vol_pts mass ps \<le> B \<and> 4*G*Suc n \<le> B \<and> D * (4*G*Suc n) + w \<le> B \<and> T \<le> B \<and> n \<le> B"

lemma rad_mag: "x \<le> 4*G*Suc n \<Longrightarrow> D * x div S \<le> D * (4*G*Suc n)"
  by (meson div_le_dividend le_trans mult_le_mono2)

lemma wt_le: "wt i \<le> vol_pts mass ps"
  using at_ct[of i] vol_take_le[of mass "ct i" ps] by simp

lemma dtab_le: "dtab btab T x \<le> T"
proof -
  have "dtab btab T x = bits (T div x) - 1" using deficit_tab[of x] by (simp add: deficit_def)
  also have "\<dots> \<le> T div x" using bits_le_self[of "T div x"] by simp
  also have "\<dots> \<le> T" by (rule div_le_dividend)
  finally show ?thesis .
qed

lemma bbody_mag:
  assumes I: "BI x" and live: "(\<lambda>(k, p, s, res). res = None \<and> k < n) x" and C: "rconst B"
  shows "tmag (bbody x) \<le> B"
proof -
  obtain k p s res where x: "x = (k, p, s, res)" by (cases x)
  have r: "res = None" "k < n" using live by (simp_all add: x)
  have pk: "p = ct (4*G*k)" "s = wt (4*G*k)" using I r by (simp_all add: x BI_def)
  let ?r = "D * (4*G*Suc k) div S"
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B"
    using C by (simp_all add: rconst_def)
  have kX: "4*G*Suc k \<le> 4*G*Suc n" using r(2) by simp
  have rB: "?r \<le> B" using rad_mag[OF kX] cB(4) by linarith
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of "4*G*k" "4*G*Suc k"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) at_ct by simp
  have A: "tmag (adv mass ps ?r (p, s)) \<le> B" by (rule adv_mag[OF pc sc cB(1,2)])
  have c: "tval (adv mass ps ?r (p, s)) = (ct (4*G*Suc k), wt (4*G*Suc k))" using adv_spec(1)[OF pc sc] by simp
  have cq: "ct (4*G*Suc k) \<le> B" "wt (4*G*Suc k) \<le> B"
    by (rule le_trans[OF cnt_le cB(1)], rule le_trans[OF wt_le cB(2)])
  have dB: "dtab btab T (wt (4*G*Suc k)) \<le> B" using dtab_le cB(5) le_trans by blast
  have kB: "Suc k \<le> B" using r(2) C by (simp add: rconst_def)
  let ?c = "adv mass ps ?r (p, s)"
  let ?h = "(T+7) div 8 \<le> snd (tval ?c) \<or> snd (tval ?c) - s \<le> s * (dtab btab T (snd (tval ?c)) * G) div (12*L)"
  let ?l = "if ?h then step 1 (k, fst (tval ?c), snd (tval ?c), Some (k, snd (tval ?c)))
    else step 1 (Suc k, fst (tval ?c), snd (tval ?c), None)"
  have tm: "tmag (bbody x) = max (mag ?r) (max (tmag ?c) (max (mag (dtab btab T (snd (tval ?c)))) (max (mag ?h) (tmag ?l))))"
    unfolding bbody_def x prod.case tmag_simps tick_simps by (rule refl)
  have cv: "fst (tval ?c) \<le> B" "snd (tval ?c) \<le> B" unfolding c using cq by simp_all
  have dv: "mag (dtab btab T (snd (tval ?c))) \<le> B" unfolding c using dB by simp
  have st: "mag (k, fst (tval ?c), snd (tval ?c), Some (k, snd (tval ?c))) \<le> B"
    "mag (Suc k, fst (tval ?c), snd (tval ?c), None :: (nat \<times> nat) option) \<le> B"
    using cv kB by simp_all
  have last: "tmag ?l \<le> B" using st by (cases ?h) simp_all
  have mb: "mag ?h \<le> B" by simp
  have rm: "mag ?r \<le> B" using rB by simp
  show ?thesis unfolding tm max.bounded_iff using rm A dv mb last by blast
qed

lemma bpass_mag:
  assumes C: "rconst B"
  shows "tmag (bpass (0, ct 0, wt 0, None)) \<le> B"
proof -
  have body: "BI (tval (bbody x)) \<and> (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody x))
      < (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x \<and> tmag (bbody x) \<le> B"
    if "BI x" "(\<lambda>(k, p, s, res). res = None \<and> k < n) x" for x
  proof -
    have "BI (tval (bbody x)) \<and> (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody x))
      < (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x"
      using bpass_body[OF that] by blast
    then show ?thesis using bbody_mag[OF that C] by blast
  qed
  show ?thesis unfolding bpass_def
    by (rule twhile_mag(2)[where P = BI, OF _ body]) (simp_all add: BI_def cnt_le)
qed

lemma sbody_mag:
  assumes I: "SI a e x" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) x" and C: "rconst B" and eX: "e \<le> 4*G*Suc n"
  shows "tmag (sbody x) \<le> B"
proof -
  obtain i p s res where x: "x = (i, p, s, res)" by (cases x)
  have r: "res = None" "i < e" using live by (simp_all add: x)
  have pk: "p = ct i" "s = wt i" using I r by (simp_all add: x SI_def)
  let ?r = "D * Suc i div S"
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B"
    using C by (simp_all add: rconst_def)
  have iX: "Suc i \<le> 4*G*Suc n" using r(2) eX by simp
  have rB: "?r \<le> B" using rad_mag[OF iX] cB(4) by linarith
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of i "Suc i"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk at_ct by simp
  have A: "tmag (adv mass ps ?r (p, s)) \<le> B" by (rule adv_mag[OF pc sc cB(1,2)])
  have c: "tval (adv mass ps ?r (p, s)) = (ct (Suc i), wt (Suc i))" using adv_spec(1)[OF pc sc] by simp
  have cq: "ct (Suc i) \<le> B" "wt (Suc i) \<le> B"
    by (rule le_trans[OF cnt_le cB(1)], rule le_trans[OF wt_le cB(2)])
  have dB: "dtab btab T s \<le> B" using dtab_le cB(5) le_trans by blast
  have iB: "Suc i \<le> B" using iX cB(3) by linarith
  let ?c = "adv mass ps ?r (p, s)"
  let ?h = "snd (tval ?c) - s \<le> s * dtab btab T s div (24*L)"
  let ?l = "if ?h then step 1 (i, fst (tval ?c), snd (tval ?c), Some i) else step 1 (Suc i, fst (tval ?c), snd (tval ?c), None)"
  have tm: "tmag (sbody x) = max (mag ?r) (max (tmag ?c) (max (mag (dtab btab T s)) (max (mag ?h) (tmag ?l))))"
    unfolding sbody_def x prod.case tmag_simps tick_simps by (rule refl)
  have cv: "fst (tval ?c) \<le> B" "snd (tval ?c) \<le> B" unfolding c using cq by simp_all
  have st: "mag (i, fst (tval ?c), snd (tval ?c), Some i) \<le> B"
    "mag (Suc i, fst (tval ?c), snd (tval ?c), None :: nat option) \<le> B"
    using cv iB by simp_all
  have last: "tmag ?l \<le> B" using st by (cases ?h) simp_all
  have mb: "mag ?h \<le> B" by simp
  have rm: "mag ?r \<le> B" "mag (dtab btab T s) \<le> B" using rB dB by simp_all
  show ?thesis unfolding tm max.bounded_iff using rm A mb last by blast
qed

lemma spass_mag:
  assumes ae: "a \<le> e" and eX: "e \<le> 4*G*Suc n" and C: "rconst B"
  shows "tmag (spass e (a, ct a, wt a, None)) \<le> B"
proof -
  have body: "SI a e (tval (sbody x)) \<and> smu e (tval (sbody x)) < smu e x \<and> tmag (sbody x) \<le> B"
    if "SI a e x" "(\<lambda>(i, p, s, res). res = None \<and> i < e) x" for x
    using spass_body[OF that] sbody_mag[OF that C eX] by blast
  show ?thesis unfolding spass_def
    by (rule twhile_mag(2)[where P = "SI a e", OF _ body]) (use ae in \<open>simp_all add: SI_def cnt_le\<close>)
qed

lemma find_upt_range: "List.find P [a..<b] = Some k \<Longrightarrow> a \<le> k \<and> k < b"
  by (auto simp: find_Some_iff)

theorem rchoose_mag:
  assumes C: "rconst B"
  shows "tmag rchoose \<le> B" "\<forall>z. tval rchoose = Some z \<longrightarrow> block_of z < n \<and>
    (\<forall>k i. z = Light_Cut k i \<longrightarrow> i < 4*G*k + 3*G)"
proof -
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B" "n \<le> B"
    using C by (simp_all add: rconst_def)
  have ch: "choose_band L T G (\<lambda>i. wt i) n = Option.bind (List.find (\<lambda>k. bf k) [0..<n])
     (\<lambda>k. if (T+7) div 8 \<le> wt (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G]))"
    unfolding choose_band_def ..
  show "\<forall>z. tval rchoose = Some z \<longrightarrow> block_of z < n \<and> (\<forall>k i. z = Light_Cut k i \<longrightarrow> i < 4*G*k + 3*G)"
  proof (intro allI impI)
    fix z assume "tval rchoose = Some z"
    then have b: "Option.bind (List.find (\<lambda>k. bf k) [0..<n])
     (\<lambda>k. if (T+7) div 8 \<le> wt (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G])) = Some z"
      unfolding rchoose_spec(1) ch .
    then obtain k where k: "List.find (\<lambda>k. bf k) [0..<n] = Some k"
      and z: "(if (T+7) div 8 \<le> wt (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G])) = Some z"
      unfolding bind_eq_Some_conv by blast
    have kn: "k < n" using find_upt_range[OF k] by simp
    show "block_of z < n \<and> (\<forall>k i. z = Light_Cut k i \<longrightarrow> i < 4*G*k + 3*G)"
    proof (cases "(T+7) div 8 \<le> wt (4*G*Suc k)")
      case True
      have "z = Heavy_Block k" using z unfolding if_P[OF True] by simp
      then show ?thesis using kn by (simp add: block_of_def)
    next
      case False
      have "map_option (Light_Cut k) (List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G]) = Some z"
        using z unfolding if_not_P[OF False] .
      then obtain i where i: "List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G] = Some i" "Light_Cut k i = z"
        unfolding map_option_eq_Some by blast
      have "i < 4*G*k+3*G" using find_upt_range[OF i(1)] by simp
      then show ?thesis using i(2) kn by (auto simp: block_of_def)
    qed
  qed
  have c0: "tval (adv mass ps 0 (0, 0)) = (ct 0, wt 0)" using adv0(1)[of mass ps 0] by simp
  have a0: "tmag (adv mass ps 0 (0, 0)) \<le> B" by (rule adv0_mag[OF cB(1,2)])
  let ?x0 = "(0::nat, ct 0, wt 0, None :: (nat \<times> nat) option)"
  have bp: "tmag (bpass ?x0) \<le> B" by (rule bpass_mag[OF C])
  have mb: "\<And>x::bool. mag x \<le> B" by simp
  note BS = bpass_spec(1)
  show "tmag rchoose \<le> B"
  proof (cases "snd (snd (snd (tval (bpass ?x0))))")
    case None
    have tm: "tmag rchoose = max (tmag (adv mass ps 0 (0, 0))) (max (tmag (bpass ?x0)) (mag (None :: band_choice option)))"
      unfolding rchoose_def tmag_simps tick_simps c0 fst_conv snd_conv None option.case by (rule refl)
    show ?thesis unfolding tm max.bounded_iff using a0 bp by simp
  next
    case (Some ks)
    obtain k s1 where ks: "ks = (k, s1)" by (cases ks)
    have f: "List.find (\<lambda>k. bf k) [0..<n] = Some k" using BS Some ks by simp
    have kn: "k < n" using find_upt_range[OF f] by simp
    have gk: "4*G*k \<le> 4*G*n" using kn by simp
    have kX: "4*G*k + 3*G \<le> 4*G*Suc n" "4*G*k + G \<le> 4*G*Suc n" using gk unfolding mult_Suc_right by linarith+
    have kB: "4*G*k + 3*G \<le> B" "4*G*k + G \<le> B" "k \<le> B" using kX cB(3,6) kn by linarith+
    let ?a = "4*G*k + G" and ?e = "4*G*k + 3*G"
    have ra: "mag (D * ?a div S) \<le> B" using rad_mag[OF kX(2)] cB(4) by simp
    have ka: "mag ?a \<le> B" "mag ?e \<le> B" using kB by simp_all
    have ca: "tval (adv mass ps (D * ?a div S) (0, 0)) = (ct ?a, wt ?a)" using adv0(1)[of mass ps] by simp
    have aM: "tmag (adv mass ps (D * ?a div S) (0, 0)) \<le> B" by (rule adv0_mag[OF cB(1,2)])
    have ae: "?a \<le> ?e" by simp
    have sp: "tmag (spass ?e (?a, ct ?a, wt ?a, None)) \<le> B" by (rule spass_mag[OF ae kX(1) C])
    have sv: "snd (snd (snd (tval (spass ?e (?a, ct ?a, wt ?a, None))))) = List.find (dy_shell L T wt) [?a..<?e]"
      by (rule spass_spec(1)[OF ae])
    have out0: "mag (map_option (Light_Cut k) (List.find (dy_shell L T wt) [?a..<?e])) \<le> B"
    proof (cases "List.find (dy_shell L T wt) [?a..<?e]")
      case None then show ?thesis by simp
    next
      case (Some i)
      have "i < ?e" using find_upt_range[OF Some] by simp
      then show ?thesis using Some kB by simp
    qed
    have out: "mag (map_option (Light_Cut k) (snd (snd (snd (tval (spass ?e (?a, ct ?a, wt ?a, None))))))) \<le> B"
      unfolding sv by (rule out0)
    show ?thesis
    proof (cases "(T+7) div 8 \<le> s1")
      case True
      have tm: "tmag rchoose = max (tmag (adv mass ps 0 (0, 0))) (max (tmag (bpass ?x0))
          (max (mag ((T+7) div 8 \<le> s1)) (mag (Some (Heavy_Block k)))))"
        unfolding rchoose_def tmag_simps tick_simps c0 fst_conv snd_conv Some ks option.case prod.case if_P[OF True]
        by (rule refl)
      have hk: "mag (Some (Heavy_Block k)) \<le> B" using kB by simp
      show ?thesis unfolding tm max.bounded_iff using a0 bp mb hk by blast
    next
      case False
      have tm: "tmag rchoose = max (tmag (adv mass ps 0 (0, 0))) (max (tmag (bpass ?x0)) (max (mag ((T+7) div 8 \<le> s1))
         (max (mag ?a) (max (mag (D * ?a div S)) (max (tmag (adv mass ps (D * ?a div S) (0, 0))) (max (mag ?e)
         (max (tmag (spass ?e (?a, ct ?a, wt ?a, None)))
         (mag (map_option (Light_Cut k) (snd (snd (snd (tval (spass ?e (?a, ct ?a, wt ?a, None)))))))))))))))"
        unfolding rchoose_def tmag_simps tick_simps c0 ca fst_conv snd_conv Some ks option.case prod.case if_not_P[OF False]
        by (rule refl)
      show ?thesis unfolding tm max.bounded_iff using a0 bp mb ka ra aM sp out by blast
    qed
  qed
qed

theorem rread_mag:
  assumes C: "rconst B"
  shows "tmag (rread inc) \<le> B \<and> mag (tval (rread inc)) \<le> B"
proof -
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B"
    using C by (simp_all add: rconst_def)
  note RC = rchoose_mag[OF C]
  have advB: "tmag (adv mass ps r (0, 0)) \<le> B" for r by (rule adv0_mag[OF cB(1,2)])
  have advO: "fst (tval (adv mass ps r (0, 0))) \<le> B" for r using adv_out(1)[of mass ps r] cB(1) by simp
  have mb: "\<And>x::bool. mag x \<le> B" by simp
  have m0: "mag RMore \<le> B" "mag RHeavy \<le> B" by simp_all
  show ?thesis
  proof (cases "tval rchoose")
    case None
    have tm: "tmag (rread inc) = max (tmag rchoose) (mag RMore)" and tv: "tval (rread inc) = RMore"
      unfolding rread_def tmag_simps tick_simps None option.case by (rule refl)+
    show ?thesis unfolding tm tv max.bounded_iff using RC(1) m0 by blast
  next
    case (Some z)
    have bz: "block_of z < n" and lc: "\<forall>k i. z = Light_Cut k i \<longrightarrow> i < 4*G*k + 3*G" using RC(2) Some by simp_all
    have eX: "4*G*Suc (block_of z) \<le> 4*G*Suc n" using bz by simp
    have eB: "D * (4*G*Suc (block_of z)) div S \<le> B" using rad_mag[OF eX] cB(4) by linarith
    show ?thesis
    proof (cases "inc_le inc (int (D * (4*G*Suc (block_of z)) div S))")
      case True
      have tm: "tmag (rread inc) = max (tmag rchoose) (max (mag (D * (4*G*Suc (block_of z)) div S))
          (max (mag (inc_le inc (int (D * (4*G*Suc (block_of z)) div S)))) (mag RMore)))"
        and tv: "tval (rread inc) = RMore"
        unfolding rread_def tmag_simps tick_simps Some option.case if_P[OF True] by (rule refl)+
      have eM: "mag (D * (4*G*Suc (block_of z)) div S) \<le> B" using eB by simp
      show ?thesis unfolding tm tv max.bounded_iff using RC(1) eM mb m0 by blast
    next
      case cut: False
      show ?thesis
      proof (cases z)
        case (Heavy_Block k)
        let ?e = "D * (4*G*Suc (block_of (Heavy_Block k))) div S"
        have cut': "\<not> inc_le inc (int ?e)" using cut Heavy_Block by simp
        have eM: "mag ?e \<le> B" using eB Heavy_Block by simp
        have tm: "tmag (rread inc) = max (tmag rchoose) (max (mag ?e) (max (mag (inc_le inc (int ?e))) (mag RHeavy)))"
          and tv: "tval (rread inc) = RHeavy"
          unfolding rread_def tmag_simps tick_simps Some Heavy_Block option.case band_choice.case if_not_P[OF cut']
          by (rule refl)+
        show ?thesis unfolding tm tv max.bounded_iff using RC(1) eM mb m0 by blast
      next
        case (Light_Cut k i)
        let ?e = "D * (4*G*Suc (block_of (Light_Cut k i))) div S"
        have cut': "\<not> inc_le inc (int ?e)" using cut Light_Cut by simp
        have eM: "mag ?e \<le> B" using eB Light_Cut by simp
        have kn: "k < n" using bz Light_Cut by (simp add: block_of_def)
        have gk: "4*G*k \<le> 4*G*n" using kn by simp
        have il: "i < 4*G*k + 3*G" using lc Light_Cut by simp
        have iX: "Suc i \<le> 4*G*Suc n" "i \<le> 4*G*Suc n" using il gk unfolding mult_Suc_right by linarith+
        have r1: "D * i div S \<le> D * (4*G*Suc n)" "D * Suc i div S \<le> D * (4*G*Suc n)" using rad_mag iX by blast+
        have r2: "mag (D * i div S) \<le> B" "mag (D * Suc i div S) \<le> B" using r1 cB(4) by simp_all
        let ?lo = "if w \<le> D * i div S then do { rl \<leftarrow> step 1 (D * i div S - w); adv mass ps rl (0, 0) } else tret (0::nat, 0::nat)"
        let ?a = "adv mass ps (D * i div S) (0, 0)" and ?b = "adv mass ps (D * Suc i div S) (0, 0)"
        let ?h = "adv mass ps (D * i div S + w) (0, 0)"
        have tm: "tmag (rread inc) = max (tmag rchoose) (max (mag ?e) (max (mag (inc_le inc (int ?e)))
            (max (mag (D * i div S)) (max (tmag ?a) (max (mag (D * Suc i div S)) (max (tmag ?b) (max (tmag ?lo) (max (mag (D * i div S + w)) (max (tmag ?h)
            (mag (RLight (fst (tval ?a)) (fst (tval ?b)) (fst (tval ?lo)) (fst (tval ?h)))))))))))))"
          and tv: "tval (rread inc) = RLight (fst (tval ?a)) (fst (tval ?b)) (fst (tval ?lo)) (fst (tval ?h))"
          unfolding rread_def tmag_simps tick_simps Some Light_Cut option.case band_choice.case if_not_P[OF cut']
          by (rule refl)+
        have lo: "tmag ?lo \<le> B \<and> fst (tval ?lo) \<le> B" using advB advO r2(1) by (cases "w \<le> D * i div S") simp_all
        have r3: "mag (D * i div S + w) \<le> B" using r1(1) cB(4) by simp
        have rl: "mag (RLight (fst (tval ?a)) (fst (tval ?b)) (fst (tval ?lo)) (fst (tval ?h))) \<le> B"
          using advO lo by simp
        show ?thesis unfolding tm tv max.bounded_iff using RC(1) eM mb r2 r3 advB lo rl by blast
      qed
    qed
  qed
qed

end

end
