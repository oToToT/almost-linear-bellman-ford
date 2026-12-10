section \<open>Collecting the cuts of one call, step by step\<close>
theory Collect_RAM
  imports Trial_RAM
begin

text \<open>The loop of \<open>band_collect\<close>: centers in increasing order, each tried only while it lies in
  both remaining regions \<open>U\<close> and \<open>W\<close>, until one of them has lost a quarter of the volume.
  \<open>U\<close> and \<open>W\<close> are mark arrays with their volumes kept alongside, so the stopping test and
  the membership test are a few steps each. A cut removes its core from one side: every
  record before the cut position is unmarked, at most the number of records of the
  successful search, which the trial has already paid for.

  The result keeps each cut as the trial returned it (records and positions). The side that
  ends the loop is read off its mark array afterwards.

  Cost: \<open>16\<close> per center plus \<open>RC + 10\<close> per unit of \<open>band_allowance\<close>, the measure of
  \<open>Band_Budget\<close> that counts every attempted trial and the heavy node.\<close>

datatype rcover = RCenter nat | RSide bool "rtrial list"

instantiation rcover :: mag begin
fun mag_rcover :: "rcover \<Rightarrow> nat" where
  "mag_rcover (RCenter s) = s"
| "mag_rcover (RSide sd zs) = mag zs"
instance ..
end

fun rjoin :: "bool \<Rightarrow> rtrial \<Rightarrow> rcover \<Rightarrow> rcover" where
  "rjoin out x (RSide side xs) = RSide side (if out = side then x # xs else xs)"
| "rjoin out x (RCenter s) = RCenter s"

fun rcut :: "rtrial \<Rightarrow> nat set \<times> nat set \<times> nat set" where
  "rcut RTHeavy = ({}, {}, {})"
| "rcut (RTCut out ps a b c1 c2) = (rslice ps a, rslice ps b, rslice ps c2 - rslice ps c1)"

lemma rtabs_cut: "rtabs (RTCut out ps a b c1 c2) = Band_Cut out (fst (rcut (RTCut out ps a b c1 c2)))
    (fst (snd (rcut (RTCut out ps a b c1 c2)))) (snd (snd (rcut (RTCut out ps a b c1 c2))))"
  by (simp add: rtabs_def)

context band_ram
begin

definition rcabs :: "bool list \<Rightarrow> bool list \<Rightarrow> rcover \<Rightarrow> nat band_cover" where
  "rcabs ua wa x = (case x of RCenter s \<Rightarrow> Band_Center s
     | RSide sd xs \<Rightarrow> Band_Side sd (map rcut xs) (marked (if sd then ua else wa)))"

lemma rcabs_join: "rcabs ua wa (rjoin out x y) = join_cut out (rcut x) (rcabs ua wa y)"
  by (cases y) (simp_all add: rcabs_def)

lemma rcabs_join_opt:
  "map_option (rcabs ua wa) (map_option (rjoin out x) y) = map_option (join_cut out (rcut x)) (map_option (rcabs ua wa) y)"
  by (cases y) (simp_all add: rcabs_join)

lemma marked_upd: "length ua = N \<Longrightarrow> marked (ua[x := False]) = marked ua - {x}"
proof -
  assume "length ua = N"
  then have "\<And>y. y < N \<Longrightarrow> ua[x := False] ! y = (ua ! y \<and> y \<noteq> x)"
    by (case_tac "x < N") (auto simp: nth_list_update list_update_beyond)
  then show ?thesis unfolding marked_def by blast
qed

lemma marked_fin: "finite (marked ua)" by (simp add: marked_def)

text \<open>Unmark the vertices of the first \<open>a\<close> records and take their mass off the volume.\<close>

fun unmark :: "bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> helem list \<Rightarrow> (bool list \<times> nat) tick" where
  "unmark ua v 0 ps = step 1 (ua, v)"
| "unmark ua v (Suc a) [] = step 1 (ua, v)"
| "unmark ua v (Suc a) (p # ps) = do {
     g \<leftarrow> step 4 (snd p < N \<and> ua ! snd p);
     if g then do { ub \<leftarrow> step 3 (ua[snd p := False]); u \<leftarrow> step 3 (v - mass ! snd p); unmark ub u a ps }
     else unmark ua v a ps }"

lemma unmark_spec:
  "length ua = N \<Longrightarrow> v = G.vol (marked ua) \<Longrightarrow>
    length (fst (tval (unmark ua v a ps))) = N \<and>
    marked (fst (tval (unmark ua v a ps))) = marked ua - set (map snd (take a ps)) \<and>
    snd (tval (unmark ua v a ps)) = G.vol (marked (fst (tval (unmark ua v a ps)))) \<and>
    ttime (unmark ua v a ps) \<le> 10 * length ps + 1"
proof (induction ps arbitrary: ua v a)
  case Nil then show ?case by (cases a) simp_all
next
  case (Cons p ps)
  show ?case
  proof (cases a)
    case 0 then show ?thesis using Cons.prems by simp
  next
    case (Suc a')
    show ?thesis
    proof (cases "snd p < N \<and> ua ! snd p")
      case True
      let ?ub = "ua[snd p := False]"
      have m: "marked ?ub = marked ua - {snd p}" by (rule marked_upd[OF Cons.prems(1)])
      have x: "snd p \<in> marked ua" using True by (simp add: marked_def)
      have vol: "v - mass ! snd p = G.vol (marked ?ub)"
        unfolding m Cons.prems(2) G.vol_def using sum_diff1_nat[of "(!) mass" "marked ua" "snd p"] x by simp
      have l: "length ?ub = N" using Cons.prems(1) by simp
      note I = Cons.IH[OF l vol, of a']
      have v: "tval (unmark ua v a (p # ps)) = tval (unmark ?ub (v - mass ! snd p) a' ps)"
        and t: "ttime (unmark ua v a (p # ps)) = 10 + ttime (unmark ?ub (v - mass ! snd p) a' ps)"
        using True by (simp_all add: Suc)
      have "marked ?ub - set (map snd (take a' ps)) = marked ua - set (map snd (take a (p # ps)))"
        unfolding m Suc by auto
      then show ?thesis unfolding v t using I by simp
    next
      case False
      have x: "snd p \<notin> marked ua" using False by (auto simp: marked_def)
      note I = Cons.IH[OF Cons.prems, of a']
      have v: "tval (unmark ua v a (p # ps)) = tval (unmark ua v a' ps)"
        and t: "ttime (unmark ua v a (p # ps)) = 4 + ttime (unmark ua v a' ps)"
        using False by (simp_all add: Suc del: de_Morgan_conj)
      have "marked ua - set (map snd (take a' ps)) = marked ua - set (map snd (take a (p # ps)))"
        using x unfolding Suc by auto
      then show ?thesis unfolding v t using I by simp
    qed
  qed
qed

text \<open>The loop over the centers.\<close>

fun rcollect :: "nat \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wstate \<Rightarrow>
    (rcover option \<times> bool list \<times> bool list \<times> wstate) tick" where
  "rcollect T [] ua wa vU vW ws =
     step 4 (if 4*vU \<le> 3*T then Some (RSide True []) else if 4*vW \<le> 3*T then Some (RSide False []) else None,
       ua, wa, ws)"
| "rcollect T (s # ss) ua wa vU vW ws = do {
     g \<leftarrow> step 4 (4*vU \<le> 3*T \<or> 4*vW \<le> 3*T);
     if g then step 2 (if 4*vU \<le> 3*T then Some (RSide True []) else Some (RSide False []), ua, wa, ws)
     else do {
       h \<leftarrow> step 4 (s < N \<and> ua ! s \<and> wa ! s);
       if \<not> h then rcollect T ss ua wa vU vW ws
       else do {
         tr \<leftarrow> rtrial T ua wa s ws;
         (case fst tr of
           Some (RTCut out ps a0 b0 c1 c2) \<Rightarrow>
             if out then do {
               u \<leftarrow> unmark ua vU a0 ps;
               rr \<leftarrow> rcollect T ss (fst u) wa (snd u) vW (snd tr);
               step 2 (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst rr), snd rr) }
             else do {
               u \<leftarrow> unmark wa vW a0 ps;
               rr \<leftarrow> rcollect T ss ua (fst u) vU (snd u) (snd tr);
               step 2 (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst rr), snd rr) }
         | _ \<Rightarrow> step 1 (Some (RCenter s), ua, wa, snd tr)) } } }"

abbreviation "CC \<equiv> RC + 10"


text \<open>What the later stages need from the result: the kept cuts come from good searches and
  their records, two per unit, fit in the allowance; a heavy center lies in both regions and
  the allowance covers twice the volume, which pays for the heavy node.\<close>

definition collect_more :: "nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> rcover option \<Rightarrow> bool" where
  "collect_more P al nc U W y \<longleftrightarrow>
     (\<forall>sd zs. y = Some (RSide sd zs) \<longrightarrow> (\<forall>z \<in> set zs. rgood P z) \<and> 2 * sum_list (map rsize zs) \<le> al \<and>
        length zs \<le> nc) \<and>
     (\<forall>s'. y = Some (RCenter s') \<longrightarrow> s' \<in> U \<inter> W \<and> 2 * G.vol P \<le> al)"

lemma more_join:
  assumes "collect_more P al nc U' W' y" "rgood P z" "2 * rsize z \<le> sp" "U' \<subseteq> U" "W' \<subseteq> W"
  shows "collect_more P (sp + al) (Suc nc) U W (map_option (rjoin out z) y)"
proof (cases y)
  case None then show ?thesis by (simp add: collect_more_def)
next
  case (Some yy)
  show ?thesis
  proof (cases yy)
    case (RCenter s') then show ?thesis using assms Some by (auto simp: collect_more_def)
  next
    case (RSide sd zs)
    have h: "\<forall>z \<in> set zs. rgood P z" "2 * sum_list (map rsize zs) \<le> al" "length zs \<le> nc"
      using assms(1) Some RSide by (simp_all add: collect_more_def)
    show ?thesis using h assms(2,3) Some RSide by (auto simp: collect_more_def)
  qed
qed

definition collect_ok :: "nat set \<Rightarrow> nat list \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow>
    (rcover option \<times> bool list \<times> bool list \<times> wstate) tick \<Rightarrow> bool" where
  "collect_ok P cs U W x \<longleftrightarrow>
     map_option (rcabs (fst (snd (tval x))) (fst (snd (snd (tval x))))) (fst (tval x)) =
       band_collect G.vol P (budget_trial P) cs U W \<and>
     length (fst (snd (tval x))) = N \<and> length (fst (snd (snd (tval x)))) = N \<and>
     marked (fst (snd (tval x))) \<subseteq> U \<and> marked (fst (snd (snd (tval x)))) \<subseteq> W \<and>
     ws_ok (snd (snd (snd (tval x)))) \<and>
     ttime x \<le> 16 * length cs + 4 + CC * band_allowance P cs U W \<and>
     collect_more P (band_allowance P cs U W) (length cs) U W (fst (tval x))"

lemma trial_core:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U \<inter> W"
    and cut: "budget_trial P U W s = Band_Cut out A B Z"
  shows "A \<subseteq> (if out then U else W)"
proof -
  note tk = conjunct2[OF budget_trial_ok[OF P, unfolded B.trial_ok_def, rule_format, OF U s]]
  have "A \<subseteq> B \<and> B \<subseteq> (if out then U else W)" using tk[rule_format, OF cut] by (elim conjE) (rule conjI)
  then show ?thesis by blast
qed

theorem rcollect_spec:
  assumes P: "P \<subseteq> V" and T: "T = G.vol P"
  shows "U \<subseteq> P \<Longrightarrow> W \<subseteq> P \<Longrightarrow> length ua = N \<Longrightarrow> length wa = N \<Longrightarrow> marked ua = U \<Longrightarrow> marked wa = W \<Longrightarrow>
    vU = G.vol U \<Longrightarrow> vW = G.vol W \<Longrightarrow> ws_ok ws \<Longrightarrow> collect_ok P cs U W (rcollect T cs ua wa vU vW ws)"
proof (induction cs arbitrary: U W ua wa vU vW ws)
  case Nil
  show ?case using Nil.prems unfolding collect_ok_def
    by (simp add: rcabs_def T band_allowance.simps collect_more_def)
next
  case (Cons s ss)
  note pre = Cons.prems
  have UV: "U \<subseteq> V" "W \<subseteq> V" using pre(1,2) P by blast+
  show ?case
  proof (cases "4*vU \<le> 3*T \<or> 4*vW \<le> 3*T")
    case True
    have al: "band_allowance P (s # ss) U W = 0"
      using True by (subst band_allowance.simps) (simp add: pre(7,8) T)
    show ?thesis using True pre unfolding collect_ok_def al
      by (auto simp: rcabs_def T collect_more_def)
  next
    case go: False
    have go': "\<not> 4 * G.vol U \<le> 3 * G.vol P" "\<not> 4 * G.vol W \<le> 3 * G.vol P" using go pre(7,8) T by simp_all
    show ?thesis
    proof (cases "s < N \<and> ua ! s \<and> wa ! s")
      case False
      have sn: "s \<notin> U \<inter> W" using False pre(5,6) by (auto simp: marked_def)
      have al: "band_allowance P (s # ss) U W = band_allowance P ss U W"
        using go' sn by (subst band_allowance.simps) simp
      have bc: "band_collect G.vol P (budget_trial P) (s # ss) U W = band_collect G.vol P (budget_trial P) ss U W"
        using go' sn by simp
      have v: "tval (rcollect T (s # ss) ua wa vU vW ws) = tval (rcollect T ss ua wa vU vW ws)"
        and t: "ttime (rcollect T (s # ss) ua wa vU vW ws) = 8 + ttime (rcollect T ss ua wa vU vW ws)"
      proof -
        have h: "(s < N \<and> ua ! s \<and> wa ! s) = False" using False by blast
        show "tval (rcollect T (s # ss) ua wa vU vW ws) = tval (rcollect T ss ua wa vU vW ws)"
          "ttime (rcollect T (s # ss) ua wa vU vW ws) = 8 + ttime (rcollect T ss ua wa vU vW ws)"
          using go by (simp_all only: rcollect.simps h) simp_all
      qed
      note IH = Cons.IH[OF pre, unfolded collect_ok_def]
      have mo: "collect_more P (band_allowance P ss U W) (length (s # ss)) U W (fst (tval (rcollect T ss ua wa vU vW ws)))"
        using conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF conjunct2[OF IH]]]]]]]
        by (auto simp: collect_more_def)
      show ?thesis unfolding collect_ok_def v t al bc using IH mo by simp
    next
      case mem: True
      have sUW: "s \<in> U" "s \<in> W" using mem pre(5,6) by (auto simp: marked_def)
      note R = rtrial_spec[OF P pre(1,2) sUW pre(5,6) T pre(9)]
      let ?tr = "tval (rtrial T ua wa s ws)"
      have al0: "band_allowance P (s # ss) U W = band_spent P U W s + (case budget_trial P U W s of
          Band_Heavy \<Rightarrow> 2*G.vol P
        | Band_Cut out A B Z \<Rightarrow> (if out then band_allowance P ss (U-A) W else band_allowance P ss U (W-A)))"
        using go' sUW by (subst band_allowance.simps) simp
      have bc0: "band_collect G.vol P (budget_trial P) (s # ss) U W = (case budget_trial P U W s of
          Band_Heavy \<Rightarrow> Some (Band_Center s)
        | Band_Cut out A B Z \<Rightarrow> map_option (join_cut out (A,B,Z))
           (if out then band_collect G.vol P (budget_trial P) ss (U-A) W
            else band_collect G.vol P (budget_trial P) ss U (W-A)))"
        using go' sUW by simp
      show ?thesis
      proof (cases "\<exists>out ps a0 b0 c1 c2. fst ?tr = Some (RTCut out ps a0 b0 c1 c2)")
        case False
        have heavy: "budget_trial P U W s = Band_Heavy"
          using R(1) False by (cases "fst ?tr") (auto simp: rtabs_def split: rtrial.splits)
        have hv: "(case fst ?tr of Some (RTCut out ps a0 b0 c1 c2) \<Rightarrow> X out ps a0 b0 c1 c2 | _ \<Rightarrow> Y) = Y" for X Y
          using False by (cases "fst ?tr") (auto split: rtrial.splits)
        have v: "tval (rcollect T (s # ss) ua wa vU vW ws) = (Some (RCenter s), ua, wa, snd ?tr)"
          and t: "ttime (rcollect T (s # ss) ua wa vU vW ws) = 9 + ttime (rtrial T ua wa s ws)"
          using go mem by (simp_all add: hv)
        have m: "(RC + 5) * band_spent P U W s \<le> CC * (band_spent P U W s + 2 * G.vol P)"
          by (rule mult_le_mono) simp_all
        have tt: "9 + ttime (rtrial T ua wa s ws) \<le> 16 * length (s # ss) + 4 + CC * (band_spent P U W s + 2 * G.vol P)"
          using R(3) m length_Cons[of s ss] by linarith
        have mo: "collect_more P (band_spent P U W s + 2 * G.vol P) (length (s # ss)) U W (Some (RCenter s))"
          using sUW by (simp add: collect_more_def)
        show ?thesis unfolding collect_ok_def v t al0 bc0 heavy using R(2) pre(3-6) tt mo
          by (simp add: rcabs_def)
      next
        case True
        then obtain out ps a0 b0 c1 c2 where z: "fst ?tr = Some (RTCut out ps a0 b0 c1 c2)" by blast
        define A where "A = rslice ps a0"
        define Bs where "Bs = rslice ps b0"
        define Z where "Z = rslice ps c2 - rslice ps c1"
        have cut: "budget_trial P U W s = Band_Cut out A Bs Z" using R(1) z by (simp add: rtabs_def A_def Bs_def Z_def)
        have rc: "rcut (RTCut out ps a0 b0 c1 c2) = (A, Bs, Z)" by (simp add: A_def Bs_def Z_def)
        have sz: "2 * length ps \<le> band_spent P U W s" using R(4) z by fastforce
        have core: "A \<subseteq> (if out then U else W)" by (rule trial_core[OF P pre(1,2) _ cut]) (use sUW in blast)
        have tA: "set (map snd (take a0 ps)) = A" by (simp add: A_def rslice_def)
        have gz: "rgood P (RTCut out ps a0 b0 c1 c2)" using R(5) z by blast
        have sz': "2 * rsize (RTCut out ps a0 b0 c1 c2) \<le> band_spent P U W s" using sz by simp
        show ?thesis
        proof (cases out)
          case o: True
          let ?u = "tval (unmark ua vU a0 ps)"
          note M = unmark_spec[OF pre(3), of vU a0 ps, unfolded pre(5) tA]
          have mu: "marked (fst ?u) = U - A" "length (fst ?u) = N" "snd ?u = G.vol (U - A)"
            using M pre(7) by simp_all
          have UA: "U - A \<subseteq> P" using pre(1) by blast
          note IH = Cons.IH[OF UA pre(2) mu(2) pre(4) mu(1) pre(6) mu(3) pre(8) R(2), unfolded collect_ok_def]
          let ?rr = "tval (rcollect T ss (fst ?u) wa (snd ?u) vW (snd ?tr))"
          have v: "tval (rcollect T (s # ss) ua wa vU vW ws) =
              (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst ?rr), snd ?rr)"
            and t: "ttime (rcollect T (s # ss) ua wa vU vW ws) = 8 + ttime (rtrial T ua wa s ws) +
              ttime (unmark ua vU a0 ps) + ttime (rcollect T ss (fst ?u) wa (snd ?u) vW (snd ?tr)) + 2"
            using go mem z o by simp_all
          have al: "band_allowance P (s # ss) U W = band_spent P U W s + band_allowance P ss (U - A) W"
            using al0 cut o by simp
          have bc: "band_collect G.vol P (budget_trial P) (s # ss) U W =
              map_option (join_cut out (A, Bs, Z)) (band_collect G.vol P (budget_trial P) ss (U-A) W)"
            using bc0 cut o by simp
          have tu: "ttime (unmark ua vU a0 ps) \<le> 10 * length ps + 1" using M pre(7) by simp
          have eq: "map_option (rcabs (fst (snd ?rr)) (fst (snd (snd ?rr)))) (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst ?rr))
              = map_option (join_cut out (A, Bs, Z)) (band_collect G.vol P (budget_trial P) ss (U-A) W)"
            unfolding rcabs_join_opt rc using conjunct1[OF IH] by simp
          have tt: "ttime (rcollect T (s # ss) ua wa vU vW ws) \<le> 16 * length (s # ss) + 4 + CC * band_allowance P (s # ss) U W"
            using t R(3) tu sz IH unfolding al by (simp add: algebra_simps)
          have mo: "collect_more P (band_allowance P (s # ss) U W) (length (s # ss)) U W (fst (tval (rcollect T (s # ss) ua wa vU vW ws)))"
            unfolding al v fst_conv length_Cons by (rule more_join[OF _ gz sz']) (use IH in blast)+
          show ?thesis unfolding collect_ok_def v bc using eq tt IH mo[unfolded v fst_conv] by auto
        next
          case o: False
          let ?u = "tval (unmark wa vW a0 ps)"
          note M = unmark_spec[OF pre(4), of vW a0 ps, unfolded pre(6) tA]
          have mu: "marked (fst ?u) = W - A" "length (fst ?u) = N" "snd ?u = G.vol (W - A)"
            using M pre(8) by simp_all
          have WA: "W - A \<subseteq> P" using pre(2) by blast
          note IH = Cons.IH[OF pre(1) WA pre(3) mu(2) pre(5) mu(1) pre(7) mu(3) R(2), unfolded collect_ok_def]
          let ?rr = "tval (rcollect T ss ua (fst ?u) vU (snd ?u) (snd ?tr))"
          have v: "tval (rcollect T (s # ss) ua wa vU vW ws) =
              (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst ?rr), snd ?rr)"
            and t: "ttime (rcollect T (s # ss) ua wa vU vW ws) = 8 + ttime (rtrial T ua wa s ws) +
              ttime (unmark wa vW a0 ps) + ttime (rcollect T ss ua (fst ?u) vU (snd ?u) (snd ?tr)) + 2"
            using go mem z o by simp_all
          have al: "band_allowance P (s # ss) U W = band_spent P U W s + band_allowance P ss U (W - A)"
            using al0 cut o by simp
          have bc: "band_collect G.vol P (budget_trial P) (s # ss) U W =
              map_option (join_cut out (A, Bs, Z)) (band_collect G.vol P (budget_trial P) ss U (W-A))"
            using bc0 cut o by simp
          have tu: "ttime (unmark wa vW a0 ps) \<le> 10 * length ps + 1" using M pre(8) by simp
          have eq: "map_option (rcabs (fst (snd ?rr)) (fst (snd (snd ?rr)))) (map_option (rjoin out (RTCut out ps a0 b0 c1 c2)) (fst ?rr))
              = map_option (join_cut out (A, Bs, Z)) (band_collect G.vol P (budget_trial P) ss U (W-A))"
            unfolding rcabs_join_opt rc using conjunct1[OF IH] by simp
          have tt: "ttime (rcollect T (s # ss) ua wa vU vW ws) \<le> 16 * length (s # ss) + 4 + CC * band_allowance P (s # ss) U W"
            using t R(3) tu sz IH unfolding al by (simp add: algebra_simps)
          have mo: "collect_more P (band_allowance P (s # ss) U W) (length (s # ss)) U W (fst (tval (rcollect T (s # ss) ua wa vU vW ws)))"
            unfolding al v fst_conv length_Cons by (rule more_join[OF _ gz sz']) (use IH in blast)+
          show ?thesis unfolding collect_ok_def v bc using eq tt IH mo[unfolded v fst_conv] by auto
        qed
      qed
    qed
  qed
qed

end

end
