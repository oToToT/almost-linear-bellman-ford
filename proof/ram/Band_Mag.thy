section \<open>Magnitudes: the band recursion\<close>
theory Band_Mag
  imports Band_RAM Exec_Mag
begin

context band_word_ram
begin

text \<open>
  A workspace is bounded by \<open>B\<close> when the search state in it is (\<open>wmag\<close>) and the squeeze array
  stays in \<open>[-2N, 0]\<close>; the other arrays of a good workspace are all zero, all false or all
  empty. The epoch counter of the search state grows by at most one per step, so a call that
  starts at epoch \<open>e\<close> and runs \<open>t\<close> steps meets \<open>tok\<close> if \<open>e + 16 t\<close> plus the merge constants
  stays below \<open>B\<close>; \<open>16 t\<close> covers the merge, whose words are bounded by sixteen times its time.
\<close>

abbreviation wsof :: "bws \<Rightarrow> wstate" where "wsof W \<equiv> snd (snd (snd (snd (snd (fst W)))))"
abbreviation bep :: "bws \<Rightarrow> nat" where "bep W \<equiv> snd (snd (snd (wsof W)))"

definition bm :: "nat \<Rightarrow> bws \<Rightarrow> bool" where
  "bm B W \<longleftrightarrow> band_ram.wmag B (wsof W) \<and> mag (snd (snd (snd (snd W)))) \<le> 2 * N"

abbreviation tok :: "nat \<Rightarrow> bws \<Rightarrow> nat \<Rightarrow> bool" where
  "tok B W t \<equiv> bep W + 16 * t + mag cst + 5 * N + 4 \<le> B"

lemma bws_mag:
  assumes W: "bws_ok W" and M: "bm B W" and e: "bep W \<le> B" and B: "2 * N \<le> B"
  shows "mag W \<le> B"
proof -
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  obtain xw mb ix mm sq where Wd: "W = (xw, mb, ix, mm, sq)" by (cases W) auto
  obtain ua wa pa qa bk ws where e2: "xw = (ua, wa, pa, qa, bk, ws)" by (cases xw) auto
  have w: "R0.rws_ok xw" "mb = replicate N False" "ix = replicate N 0" "mm = replicate N []"
    using W Wd by (simp_all add: bws_ok_def)
  have x: "R0.zeroed pa" "R0.zeroed qa" "emptied N bk" using w(1) e2 by (simp_all add: R0.rws_ok_def)
  have z: "mag pa = 0" "mag qa = 0" "mag bk = 0" using x R0.zeroed_mag R0.emptied_mag by blast+
  have wsm: "mag ws \<le> B" by (rule R0.wmag_mag) (use M e Wd e2 in \<open>simp_all add: bm_def\<close>)
  have sqm: "mag sq \<le> B" using M B Wd by (simp add: bm_def)
  have r0: "mag (replicate N (0::nat)) \<le> B" by (rule mag_replicate_le) simp
  have r1: "mag (replicate N ([] :: nat list)) \<le> B" by (rule mag_replicate_le) simp
  show ?thesis unfolding Wd e2 w(2-4) using z wsm sqm r0 r1 by simp
qed

lemma src_mag: "src_ok N z \<Longrightarrow> mag z \<le> 2 * N"
proof -
  assume z: "src_ok N z"
  have a: "mag (fst z) \<le> 2 * N" using z unfolding src_ok_def mag_nat_list_le by auto
  have l: "length (fst z) \<le> N" by (rule src_len[OF z])
  have b: "mag (snd z) \<le> 2 * N" unfolding mag_list_le
  proof
    fix y assume "y \<in> set (snd z)"
    then have "- 2 * int (length (fst z)) \<le> y \<and> y \<le> 0" using z by (simp add: src_ok_def)
    then show "mag y \<le> 2 * N" unfolding mag_int_le using l by simp
  qed
  show ?thesis using a b by (cases z) simp
qed

lemma combine_mag:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. valid_region edges c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
  shows "mag (Bs.rows.combine vs ks b) \<le> 2 * N"
proof (cases "Bs.rows.combine vs ks b")
  case (Return ys)
  have "valid_region edges c (set vs) vs ys" by (rule Bs.rows.combine_valid[OF vs(1) _ ks Return]) (use vs(2) in simp)
  then have "mag (vs, ys) \<le> 2 * N" using Bs.rows.kid_mag[of "(vs, ys)"] vs(2) by simp
  then show ?thesis using Return by simp
qed simp

subsection \<open>The outer merge\<close>

lemma router_mag:
  fixes bo :: nat
  assumes srcs: "\<forall>z\<in>set srcs. good_src z" and U: "good_src (Us, yu)"
    and Ps: "distinct Ps" "set Ps \<subseteq> {..<N}" and outs: "\<forall>z\<in>set outs. out_ok Ps srcs Us z" and W: "bws_ok W"
    and M: "bm B W" and B: "2 * N \<le> B"
  defines "x \<equiv> router Ps (length srcs) outs bo srcs Us yu W"
  assumes T: "tok B W (ttime x)"
  shows "tmag x \<le> B" "mag (fst (tval x)) \<le> 2 * N" "bm B (snd (tval x))" "wsof (snd (tval x)) = wsof W"
proof -
  obtain xw mb ix mm sq where Wd: "W = (xw, mb, ix, mm, sq)" by (cases W) auto
  have w: "band_ram.rws_ok N r k w xw" "mb = replicate N False" "ix = replicate N 0" "mm = replicate N []" "length sq = N"
    using W Wd by (simp_all add: bws_ok_def)
  have sqm: "mag sq \<le> 2 * N" using M Wd by (simp add: bm_def)
  have WB: "mag W \<le> B" by (rule bws_mag[OF W M _ B]) (use T in linarith)
  have xwm: "mag xw \<le> B" using WB Wd by simp
  let ?tg = "map (\<lambda>z. (case fst z of None \<Rightarrow> length srcs | Some i \<Rightarrow> i, snd z)) outs"
  let ?S = "srcs @ [(Us, yu)]"
  have S: "\<forall>z\<in>set ?S. src_ok N z" using srcs U by (auto simp: good_src_def)
  have Tg: "\<forall>t\<in>set ?tg. fst t < length ?S \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (?S ! fst t))"
  proof
    fix t assume "t \<in> set ?tg"
    then obtain z where z: "z \<in> set outs" "t = (case fst z of None \<Rightarrow> length srcs | Some i \<Rightarrow> i, snd z)" by auto
    have o: "out_ok Ps srcs Us z" using outs z(1) by blast
    show "fst t < length ?S \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (?S ! fst t))"
      using o z(2) by (cases "fst z") (auto simp: out_ok_def nth_append)
  qed
  note MS = rmany_spec[OF S Tg w(5)]
  let ?ro = "tval (rmany ?S ?tg (replicate N []) sq)"
  let ?src = "\<lambda>z. case fst z of None \<Rightarrow> (Us, yu) | Some i \<Rightarrow> srcs ! i"
  have ro: "fst ?ro = map (\<lambda>z. restrict_to (?src z) (snd z)) outs"
  proof -
    have "fst ?ro = map (\<lambda>t. restrict_to (?S ! fst t) (snd t)) ?tg" by (rule MS(1))
    also have "\<dots> = map (\<lambda>z. restrict_to (?src z) (snd z)) outs" unfolding map_map comp_def
      by (rule map_cong[OF refl]) (use outs in \<open>auto simp: out_ok_def nth_append split: option.splits\<close>)
    finally show ?thesis .
  qed
  have srcv: "valid_region edges c (set (fst (?src z))) (fst (?src z)) (snd (?src z))" "set (snd z) \<subseteq> set (fst (?src z))"
    if z: "z \<in> set outs" for z
  proof -
    have o: "out_ok Ps srcs Us z" using outs z by blast
    show "valid_region edges c (set (fst (?src z))) (fst (?src z)) (snd (?src z))"
      using o U srcs by (cases "fst z") (auto simp: out_ok_def good_src_def)
    show "set (snd z) \<subseteq> set (fst (?src z))" using o by (cases "fst z") (auto simp: out_ok_def)
  qed
  have kv: "\<forall>y\<in>set (fst ?ro). valid_region edges c (set (fst y)) (fst y) (snd y) \<and> set (fst y) \<subseteq> set Ps"
  proof
    fix y assume "y \<in> set (fst ?ro)"
    then obtain z where z: "z \<in> set outs" "y = restrict_to (?src z) (snd z)" using ro by auto
    have o: "out_ok Ps srcs Us z" using outs z(1) by blast
    have v: "valid_region edges c (set (fst (?src z))) (fst (?src z)) (snd (?src z))" by (rule srcv(1)[OF z(1)])
    have "valid_region edges c (set (snd z)) (snd z) (snd (restrict_to (fst (?src z), snd (?src z)) (snd z)))"
      by (rule restrict_valid[OF v _ srcv(2)[OF z(1)] low]) (use o in \<open>simp add: out_ok_def\<close>)
    then show "valid_region edges c (set (fst y)) (fst y) (snd y) \<and> set (fst y) \<subseteq> set Ps"
      using z(2) o by (simp add: restrict_to_def out_ok_def)
  qed
  let ?rc = "rcomb Ps (fst ?ro) bo (replicate N False) (replicate N 0)"
  have tx: "ttime x = (2 * length outs + 1) + 1 + ttime (rmany ?S ?tg (replicate N []) sq) + ttime ?rc"
    by (simp add: x_def router_def Wd w(2,3,4))
  have tmr: "length ?S \<le> ttime (rmany ?S ?tg (replicate N []) sq)" by (simp add: rmany_def)
  have lB: "length ?tg \<le> B" using tx T by simp
  note RM = rmany_mag[OF S Tg w(5) sqm B lB]
  have rcT: "mag cst + 5 * N + 16 * ttime ?rc + 4 \<le> B" using T tx by linarith
  have PsV: "set Ps \<subseteq> V" using Ps(2) by simp
  note RC = Bs.rows.rcombine_mag[OF Ps(1) PsV kv rcT B]
  have C1: "tval ?rc = (Bs.rows.combine Ps (fst ?ro) bo, replicate N False, replicate N 0)"
    by (rule Bs.rows.rcombine_spec(1)[OF Ps kv])
  have fm: "mag (fst (tval ?rc)) \<le> 2 * N" unfolding C1 fst_conv by (rule combine_mag[OF Ps kv])
  have xv: "tval x = (fst (tval ?rc), (xw, fst (snd (tval ?rc)), snd (snd (tval ?rc)), fst (snd ?ro), snd (snd ?ro)))"
    by (simp add: x_def router_def Wd w(2,3,4))
  have r0: "mag (replicate N (0::nat)) \<le> B" by (rule mag_replicate_le) simp
  have r1: "mag (replicate N ([] :: nat list)) \<le> B" by (rule mag_replicate_le) simp
  have om: "mag (fst (tval ?rc), (xw, fst (snd (tval ?rc)), snd (snd (tval ?rc)), fst (snd ?ro), snd (snd ?ro))) \<le> B"
    using fm B xwm RM(3,4) r0 r1 unfolding C1 by simp
  have tgm: "mag ?tg \<le> B" unfolding mag_list_le[of ?tg]
  proof
    fix t assume "t \<in> set ?tg"
    then obtain z where z: "z \<in> set outs" "t = (case fst z of None \<Rightarrow> length srcs | Some i \<Rightarrow> i, snd z)" by auto
    have o: "out_ok Ps srcs Us z" using outs z(1) by blast
    have a: "fst t \<le> length srcs" using o z(2) by (cases "fst z") (auto simp: out_ok_def)
    have b: "mag (snd t) \<le> N" using o z(2) Ps(2) unfolding mag_nat_list_le by (auto simp: out_ok_def)
    have c: "length srcs \<le> B" using tmr tx T by simp
    have mt: "mag t = max (fst t) (mag (snd t))" by (cases t) simp
    show "mag t \<le> B" unfolding mt using a b c B by simp
  qed
  have Sm: "mag ?S \<le> B" unfolding mag_list_le[of ?S] using S src_mag B le_trans by blast
  show "tmag x \<le> B"
    unfolding x_def router_def Wd w(2,3,4) prod.case
    apply (intro tbind_magI step_magI tret_magI)
    apply (unfold tick_simps)
    by (fact tgm Sm RM(1) RC(1) om)+
  show "mag (fst (tval x)) \<le> 2 * N" unfolding xv fst_conv by (rule fm)
  show "bm B (snd (tval x))" using M RM(3) unfolding xv Wd by (simp add: bm_def)
  show "wsof (snd (tval x)) = wsof W" unfolding xv Wd by simp
qed

subsection \<open>The inner merge\<close>

lemma rinner_mag:
  fixes bi bo :: nat
  assumes Ps: "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
    and outs: "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
        (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    and rs: "length rs = length ks" "\<forall>i<length ks. \<exists>ys. rs ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    and W: "bws_ok W" and M: "bm B W" and B: "2 * N \<le> B"
  defines "x \<equiv> rinner Ps ks bi outs bo rs W" and "srcs \<equiv> zip (map fst ks) (map ret_of rs)" and "U \<equiv> none_union outs"
  assumes T: "tok B W (ttime x)"
  shows "tmag x \<le> B" "mag (fst (tval x)) \<le> 2 * N" "bm B (snd (tval x))" "wsof (snd (tval x)) = wsof W"
proof -
  obtain xw mb ix mm sq where Wd: "W = (xw, mb, ix, mm, sq)" by (cases W) auto
  have w: "band_ram.rws_ok N r k w xw" "mb = replicate N False" "ix = replicate N 0" "mm = replicate N []" "length sq = N"
    using W Wd by (simp_all add: bws_ok_def)
  have sqm: "mag sq \<le> 2 * N" using M Wd by (simp add: bm_def)
  have WB: "mag W \<le> B" by (rule bws_mag[OF W M _ B]) (use T in linarith)
  have xwm: "mag xw \<le> B" using WB Wd by simp
  have dPs: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have oN: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}" using outs Ps(2) by blast
  have UP: "U \<subseteq> set Ps" using outs unfolding U_def none_union_def by auto
  have ls: "length srcs = length ks" using rs(1) by (simp add: srcs_def)
  have sn: "srcs ! i = (fst (ks ! i), ret_of (rs ! i))" if "i < length ks" for i using that rs(1) by (simp add: srcs_def)
  have kN: "set (fst (ks ! i)) \<subseteq> {..<N}" "distinct (fst (ks ! i))" if "i < length ks" for i
  proof -
    have "sorted_wrt (<) (fst (ks ! i)) \<and> set (fst (ks ! i)) \<subseteq> set Ps" using ks nth_mem[OF that] by blast
    then show "set (fst (ks ! i)) \<subseteq> {..<N}" "distinct (fst (ks ! i))" using Ps(2) by (blast, simp add: strict_sorted_iff)
  qed
  have sv: "valid_region edges c (set (fst (srcs ! i))) (fst (srcs ! i)) (snd (srcs ! i))" if "i < length ks" for i
    using rs(2) that sn[OF that] by auto
  have good: "\<forall>z\<in>set srcs. good_src z"
  proof
    fix z assume "z \<in> set srcs"
    then obtain i where i: "i < length ks" "z = srcs ! i" using ls by (auto simp: in_set_conv_nth)
    show "good_src z" using valid_src[OF sv[OF i(1)]] kN(1)[OF i(1)] sn[OF i(1)] i(2) by (cases z) simp
  qed
  let ?mb1 = "mark_none True outs (replicate N False)"
  have nf: "\<forall>v<N. \<not> replicate N False ! v" by simp
  note M1 = mark_none_true[OF length_replicate nf oN]
  have m1: "?mb1 ! v = (v \<in> U)" if "v < N" for v using M1(2)[OF that] by (simp add: U_def)
  have Us: "filter (\<lambda>v. ?mb1 ! v) Ps = filter (\<lambda>v. v \<in> U) Ps"
    by (rule filter_cong[OF refl]) (use m1 Ps(2) in auto)
  have Fi: "filter (\<lambda>v. ?mb1 ! v) (fst (srcs ! i)) = filter (\<lambda>v. v \<in> U) (fst (srcs ! i))" if "i < length srcs" for i
    by (rule filter_cong[OF refl]) (use m1 kN(1) that ls sn in auto)
  let ?tg = "map (\<lambda>i. (i, filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))) [0..<length srcs]"
  have tg: "map (\<lambda>i. (i, filter (\<lambda>v. ?mb1 ! v) (fst (srcs ! i)))) [0..<length srcs] = ?tg"
    by (rule map_cong[OF refl]) (use Fi in auto)
  have mb2: "mark_none False outs ?mb1 = replicate N False"
    by (rule mark_none_false[OF M1(1) _ oN]) (use m1 in \<open>simp add: U_def\<close>)
  have S: "\<forall>z\<in>set srcs. src_ok N z" using good by (simp add: good_src_def)
  have Tg: "\<forall>t\<in>set ?tg. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    using kN(2) ls sn by auto
  note RS = rmany_spec[OF S Tg w(5)]
  let ?ri = "tval (rmany srcs ?tg (replicate N []) sq)"
  have ri: "fst ?ri = map (\<lambda>z. restrict_to z (filter (\<lambda>v. v \<in> U) (fst z))) srcs"
    using RS(1) map_upt_nth[of "\<lambda>z. restrict_to z (filter (\<lambda>v. v \<in> U) (fst z))" srcs] by (simp add: comp_def)
  let ?Us = "filter (\<lambda>v. v \<in> U) Ps"
  have dUs: "distinct ?Us" "set ?Us \<subseteq> {..<N}" using dPs Ps(2) by auto
  have sUs: "set ?Us = U" using UP by auto
  have kv: "\<forall>y\<in>set (fst ?ri). valid_region edges c (set (fst y)) (fst y) (snd y) \<and> set (fst y) \<subseteq> set ?Us"
  proof
    fix y assume "y \<in> set (fst ?ri)"
    then obtain i where i: "i < length ks" "y = restrict_to (srcs ! i) (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))"
      using ri ls by (auto simp: in_set_conv_nth)
    have d: "distinct (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))" using kN(2)[OF i(1)] sn[OF i(1)] by simp
    have "valid_region edges c (set (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))) (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))
        (snd (restrict_to (fst (srcs ! i), snd (srcs ! i)) (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))))"
      by (rule restrict_valid[OF sv[OF i(1)] d _ low]) auto
    moreover have "set (filter (\<lambda>v. v \<in> U) (fst (srcs ! i))) \<subseteq> set ?Us" using sUs by auto
    ultimately show "valid_region edges c (set (fst y)) (fst y) (snd y) \<and> set (fst y) \<subseteq> set ?Us"
      using i(2) by (simp add: restrict_to_def)
  qed
  let ?rc = "rcomb ?Us (fst ?ri) bi (replicate N False) (replicate N 0)"
  have C1: "tval ?rc = (Bs.rows.combine ?Us (fst ?ri) bi, replicate N False, replicate N 0)"
    by (rule Bs.rows.rcombine_spec(1)[OF dUs kv])
  let ?ru = "tval ?rc"
  let ?W1 = "(xw, fst (snd ?ru), snd (snd ?ru), fst (snd ?ri), snd (snd ?ri))"
  have W1: "bws_ok ?W1" using C1 RS(2,3) w(1) by (simp add: bws_ok_def)
  let ?rt = "\<lambda>yu. router Ps (length srcs) outs bo srcs ?Us yu ?W1"
  let ?cs = "case fst ?ru of NegCycle \<Rightarrow> tret (NegCycle, ?W1) | Return yu \<Rightarrow> ?rt yu"
  have tv: "tval x = tval ?cs"
    unfolding x_def rinner_def[OF rs(1)] Wd w(2,3,4) prod.case tick_simps srcs_def[symmetric] Us tg mb2 by (rule refl)
  have tt: "ttime x = (2 * length ks + 1) + ((sum_list (map (length \<circ> snd) outs) + length outs + 1) + ((length Ps + 1) +
      ((2 * sum_list (map (length \<circ> fst) ks) + 4 * length ks + 1) + ((sum_list (map (length \<circ> snd) outs) + length outs + 1) +
      (ttime (rmany srcs ?tg (replicate N []) sq) + (ttime ?rc + ttime ?cs))))))"
    unfolding x_def rinner_def[OF rs(1)] Wd w(2,3,4) prod.case tick_simps srcs_def[symmetric] Us tg mb2 by (rule refl)
  have lk: "length srcs \<le> B" using tt T ls by linarith
  have lB: "length ?tg \<le> B" using lk by simp
  note RM = rmany_mag[OF S Tg w(5) sqm B lB]
  have rcT: "mag cst + 5 * N + 16 * ttime ?rc + 4 \<le> B" using T tt by linarith
  have UsV: "set ?Us \<subseteq> V" using dUs(2) by simp
  note RC = Bs.rows.rcombine_mag[OF dUs(1) UsV kv rcT B]
  have srcsm: "mag srcs \<le> B" unfolding mag_list_le[of srcs] using S src_mag B le_trans by blast
  have Usm: "mag ?Us \<le> B" using dUs(2) B unfolding mag_nat_list_le by auto
  have tgm: "mag ?tg \<le> B" unfolding mag_list_le[of ?tg]
  proof
    fix t assume "t \<in> set ?tg"
    then obtain i where i: "i < length srcs" "t = (i, filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))" by auto
    have a: "mag (filter (\<lambda>v. v \<in> U) (fst (srcs ! i))) \<le> N"
      using kN(1) sn i(1) ls unfolding mag_nat_list_le by fastforce
    show "mag t \<le> B" using i a lk B by simp
  qed
  have mb1m: "mag ?mb1 \<le> B" by simp
  have mbm: "mag (replicate N False) \<le> B" by simp
  have W1m: "bm B ?W1" using M RM(3) unfolding Wd by (simp add: bm_def)
  have W1B: "mag ?W1 \<le> B" by (rule bws_mag[OF W1 W1m _ B]) (use T Wd in simp)
  have all: "tmag ?cs \<le> B \<and> mag (fst (tval ?cs)) \<le> 2 * N \<and> bm B (snd (tval ?cs)) \<and> wsof (snd (tval ?cs)) = wsof W"
  proof (cases "fst ?ru")
    case NegCycle
    then show ?thesis using W1B W1m B Wd by simp
  next
    case (Return yu)
    have "valid_region edges c (set ?Us) ?Us yu" by (rule Bs.rows.combine_valid[OF dUs(1) UsV kv]) (use Return C1 in simp)
    then have gu: "good_src (?Us, yu)" using valid_src dUs(2) by blast
    have outok: "\<forall>z\<in>set outs. out_ok Ps srcs ?Us z"
    proof
      fix z assume z: "z \<in> set outs"
      have o: "sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
          (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))" using outs z by blast
      have nu: "fst z = None \<Longrightarrow> set (snd z) \<subseteq> U" using z unfolding U_def none_union_def by auto
      show "out_ok Ps srcs ?Us z"
      proof (cases "fst z")
        case None then show ?thesis using o nu sUs by (simp add: out_ok_def strict_sorted_iff)
      next
        case (Some i) then show ?thesis using o ls sn by (simp add: out_ok_def strict_sorted_iff)
      qed
    qed
    have cs: "?cs = ?rt yu" using Return by simp
    have Tr: "tok B ?W1 (ttime (?rt yu))" using T tt cs Wd by simp
    note RT = router_mag[OF good gu dPs Ps(2) outok W1 W1m B Tr]
    show ?thesis unfolding cs using RT Wd by simp
  qed
  show "tmag x \<le> B"
    unfolding x_def rinner_def[OF rs(1)] Wd w(2,3,4) prod.case
    apply (intro tbind_magI step_magI tret_magI)
    apply (unfold tick_simps srcs_def[symmetric] Us tg mb2)
    by (fact srcsm mb1m Usm tgm mbm RM(1) RC(1) conjunct1[OF all])+
  show "mag (fst (tval x)) \<le> 2 * N" "bm B (snd (tval x))" "wsof (snd (tval x)) = wsof W" unfolding tv using all by blast+
qed

subsection \<open>One node\<close>

lemma rsolve_kids_mag:
  assumes B: "2 * N \<le> B"
  shows "(\<forall>Ks e W. (Ks, e) \<in> set ks \<longrightarrow> bws_ok W \<longrightarrow> bws_ok (snd (tval (solve Ks e W))) \<and> mag (fst (tval (solve Ks e W))) \<le> 2 * N) \<Longrightarrow>
    (\<forall>Ks e W. (Ks, e) \<in> set ks \<longrightarrow> bws_ok W \<longrightarrow> bm B W \<longrightarrow> tok B W (ttime (solve Ks e W)) \<longrightarrow>
       tmag (solve Ks e W) \<le> B \<and> bm B (snd (tval (solve Ks e W))) \<and> bep (snd (tval (solve Ks e W))) \<le> bep W + ttime (solve Ks e W)) \<Longrightarrow>
    bws_ok W \<Longrightarrow> bm B W \<Longrightarrow> tok B W (ttime (rsolve_kids solve ks W)) \<Longrightarrow>
    tmag (rsolve_kids solve ks W) \<le> B \<and> mag (fst (tval (rsolve_kids solve ks W))) \<le> 2 * N \<and>
    bm B (snd (tval (rsolve_kids solve ks W))) \<and> bep (snd (tval (rsolve_kids solve ks W))) \<le> bep W + ttime (rsolve_kids solve ks W) \<and>
    bws_ok (snd (tval (rsolve_kids solve ks W)))"
proof (induction ks arbitrary: W)
  case Nil
  have m: "mag W \<le> B" by (rule bws_mag[OF Nil.prems(3,4) _ B]) (use Nil.prems(5) in linarith)
  have e: "tmag (rsolve_kids solve [] W) = max 0 (mag W)" "tval (rsolve_kids solve [] W) = ([], W)"
    "ttime (rsolve_kids solve [] W) = 0" by simp_all
  show ?case unfolding e using m Nil.prems(3,4) by simp
next
  case (Cons z zs)
  obtain Ks e where z: "z = (Ks, e)" by (cases z)
  note kv = Cons.prems(1) and km = Cons.prems(2) and W = Cons.prems(3) and M = Cons.prems(4) and T = Cons.prems(5)
  let ?a = "solve Ks e W"
  let ?rs = "rsolve_kids solve zs (snd (tval ?a))"
  have tt: "ttime (rsolve_kids solve (z # zs) W) = ttime ?a + (ttime ?rs + 1)"
    unfolding z rsolve_kids.simps tick_simps fst_conv snd_conv by (rule refl)
  have tv: "tval (rsolve_kids solve (z # zs) W) = (fst (tval ?a) # fst (tval ?rs), snd (tval ?rs))"
    unfolding z rsolve_kids.simps tick_simps fst_conv snd_conv by (rule refl)
  have tm: "tmag (rsolve_kids solve (z # zs) W) = max (tmag ?a) (max (tmag ?rs) (mag (fst (tval ?a) # fst (tval ?rs), snd (tval ?rs))))"
    unfolding z rsolve_kids.simps tmag_simps tick_simps fst_conv snd_conv by (rule refl)
  have m: "(Ks, e) \<in> set (z # zs)" using z by simp
  have A: "bws_ok (snd (tval ?a))" "mag (fst (tval ?a)) \<le> 2 * N" using kv[rule_format, OF m W] by blast+
  have Ta: "tok B W (ttime ?a)" using T tt by simp
  have AM: "tmag ?a \<le> B" "bm B (snd (tval ?a))" "bep (snd (tval ?a)) \<le> bep W + ttime ?a" using km[rule_format, OF m W M Ta] by blast+
  have Tr: "tok B (snd (tval ?a)) (ttime ?rs)" using T tt AM(3) by linarith
  have kv': "\<forall>Ks e W. (Ks, e) \<in> set zs \<longrightarrow> bws_ok W \<longrightarrow> bws_ok (snd (tval (solve Ks e W))) \<and> mag (fst (tval (solve Ks e W))) \<le> 2 * N"
    using kv by simp
  have km': "\<forall>Ks e W. (Ks, e) \<in> set zs \<longrightarrow> bws_ok W \<longrightarrow> bm B W \<longrightarrow> tok B W (ttime (solve Ks e W)) \<longrightarrow>
       tmag (solve Ks e W) \<le> B \<and> bm B (snd (tval (solve Ks e W))) \<and> bep (snd (tval (solve Ks e W))) \<le> bep W + ttime (solve Ks e W)"
    using km by simp
  note IH = Cons.IH[OF kv' km' A(1) AM(2) Tr]
  have ep: "bep (snd (tval ?rs)) \<le> bep W + ttime (rsolve_kids solve (z # zs) W)" using IH AM(3) tt by linarith
  have i1: "bws_ok (snd (tval ?rs))" "bm B (snd (tval ?rs))" using IH by blast+
  have i2: "bep (snd (tval ?rs)) \<le> B" using ep T by linarith
  have sm: "mag (snd (tval ?rs)) \<le> B" by (rule bws_mag[OF i1 i2 B])
  have c1: "tmag ?rs \<le> B" "mag (fst (tval ?rs)) \<le> 2 * N" using IH by blast+
  have f1: "mag (fst (tval ?a) # fst (tval ?rs)) \<le> 2 * N" using c1(2) A(2) by simp
  have f2: "mag (fst (tval ?a) # fst (tval ?rs), snd (tval ?rs)) \<le> B" using f1 sm B by simp
  have t1: "tmag (rsolve_kids solve (z # zs) W) \<le> B" unfolding tm using AM(1) c1(1) f2 by simp
  show ?case unfolding tv fst_conv snd_conv using t1 f1 i1 ep by (intro conjI)
qed

lemma ans_mag: "region_answer edges c (set Ks) Ks q \<Longrightarrow> set Ks \<subseteq> {..<N} \<Longrightarrow> mag q \<le> 2 * N"
proof (cases q)
  case (Return ys)
  assume a: "region_answer edges c (set Ks) Ks q" and K: "set Ks \<subseteq> {..<N}"
  have "valid_region edges c (set Ks) Ks ys" using a Return by (simp add: region_answer_def)
  then have "mag (Ks, ys) \<le> 2 * N" using Bs.rows.kid_mag[of "(Ks, ys)"] K by simp
  then show ?thesis using Return by simp
qed simp

lemma rexec_mag:
  fixes S :: "nat set \<Rightarrow> nat \<Rightarrow> mresult" and F :: "nat list \<Rightarrow> nat \<Rightarrow> nat"
  assumes nd: "nsorted (RNode Ps ks t bi outs wd bo)" and law: "band_lawful edges c d (nabs (RNode Ps ks t bi outs wd bo))"
    and dom: "set Ps \<subseteq> V"
    and kids: "\<And>Ks e W. (Ks, e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow> fst (tval (solve Ks e W)) = S (set Ks) e \<and>
      bws_ok (snd (tval (solve Ks e W))) \<and> ttime (solve Ks e W) \<le> F Ks e"
    and ans: "\<And>Ks e. (Ks, e) \<in> set ks \<Longrightarrow> region_answer edges c (set Ks) Ks (S (set Ks) e)"
    and km: "\<And>Ks e W. (Ks, e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow> bm B W \<Longrightarrow> tok B W (ttime (solve Ks e W)) \<Longrightarrow>
       tmag (solve Ks e W) \<le> B \<and> bm B (snd (tval (solve Ks e W))) \<and> bep (snd (tval (solve Ks e W))) \<le> bep W + ttime (solve Ks e W)"
    and W: "bws_ok W" and M: "bm B W" and B: "2 * N \<le> B"
  defines "x \<equiv> rexec solve (RNode Ps ks t bi outs wd bo) W"
  assumes T: "tok B W (ttime x)"
  shows "tmag x \<le> B" "mag (fst (tval x)) \<le> 2 * N" "bm B (snd (tval x))" "bep (snd (tval x)) \<le> bep W + ttime x"
proof -
  let ?ksA = "map (\<lambda>(l, e). (set l, e)) ks" and ?outsA = "map (\<lambda>(q, l). (q, set l)) outs"
  have nab: "nabs (RNode Ps ks t bi outs wd bo) = Band_Node (set Ps) ?ksA t bi ?outsA wd bo" by (simp add: nabs_def)
  have so: "sorted_wrt (<) Ps" "\<forall>z\<in>set ks. sorted_wrt (<) (fst z)" "\<forall>z\<in>set outs. sorted_wrt (<) (snd z)"
    using nd by (simp_all add: nsorted_def)
  have PsN: "set Ps \<subseteq> {..<N}" using dom by simp
  have lw: "padded_refinement edges c t (set Ps) (map fst ?ksA)" "\<forall>i A. (Some i, A) \<in> set ?outsA \<longrightarrow> i < length ?ksA \<and> A \<subseteq> fst (?ksA ! i)"
  proof -
    have L: "padded_refinement edges c t (set Ps) (map fst ?ksA) \<and> 1 \<le> t \<and> 2*d \<le> Suc bi * t \<and> 2*d \<le> Suc bo * Suc wd \<and>
        (\<exists>tr. cut_ok edges c tr \<and> verts tr = set Ps \<and> map snd ?outsA = pieces wd tr) \<and>
        (\<forall>i A. (Some i, A) \<in> set ?outsA \<longrightarrow> i < length ?ksA \<and> A \<subseteq> fst (?ksA ! i))"
      using law unfolding nab band_lawful_def band_node.case .
    then show "padded_refinement edges c t (set Ps) (map fst ?ksA)"
      "\<forall>i A. (Some i, A) \<in> set ?outsA \<longrightarrow> i < length ?ksA \<and> A \<subseteq> fst (?ksA ! i)" by blast+
  qed
  have ku: "\<Union>(set (map fst ?ksA)) = set Ps" by (rule refinement_union[OF lw(1)])
  have ksub: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
  proof
    fix z assume z: "z \<in> set ks"
    have "set (fst z) \<in> set (map fst ?ksA)" using z by (auto simp: case_prod_unfold)
    then show "sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps" using ku so(2) z by blast
  qed
  have osub: "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
  proof
    fix z assume z: "z \<in> set outs"
    have m: "(fst z, set (snd z)) \<in> set ?outsA" using z by (auto simp: case_prod_unfold)
    have a: "set (snd z) \<subseteq> set Ps" by (rule lawful_outs[OF law[unfolded nab] m])
    have b: "case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i))"
    proof (cases "fst z")
      case (Some i)
      have m': "(Some i, set (snd z)) \<in> set ?outsA" using m Some by simp
      have h: "i < length ?ksA \<and> set (snd z) \<subseteq> fst (?ksA ! i)" by (rule lw(2)[rule_format, OF m'])
      then have il: "i < length ks" by simp
      have "fst (?ksA ! i) = set (fst (ks ! i))" using il by (simp add: case_prod_unfold)
      then show ?thesis using Some h il by simp
    qed simp
    show "sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))" using so(3) z a b by blast
  qed
  have kN: "set Ks \<subseteq> {..<N}" if "(Ks, e) \<in> set ks" for Ks e
  proof -
    have "set (fst (Ks, e)) \<subseteq> set Ps" using ksub that by blast
    then show ?thesis using PsN by auto
  qed
  have kvm: "\<And>Ks e W. (Ks, e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow> bws_ok (snd (tval (solve Ks e W))) \<and> mag (fst (tval (solve Ks e W))) \<le> 2 * N"
  proof -
    fix Ks e W assume m: "(Ks, e) \<in> set ks" and w: "bws_ok W"
    have "mag (S (set Ks) e) \<le> 2 * N" by (rule ans_mag[OF ans[OF m] kN[OF m]])
    then show "bws_ok (snd (tval (solve Ks e W))) \<and> mag (fst (tval (solve Ks e W))) \<le> 2 * N" using kids[OF m w] by simp
  qed
  have pk: "\<And>Ks e W. (Ks, e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow> fst (tval (solve Ks e W)) = S (set Ks) e \<and>
      bws_ok (snd (tval (solve Ks e W))) \<and> ttime (solve Ks e W) \<le> F Ks e" by (rule kids)
  note K = rsolve_kids_spec[where solve=solve and ks=ks and S=S and F=F, OF pk W]
  let ?k = "rsolve_kids solve ks W"
  let ?a = "tval ?k"
  let ?rl = "map (\<lambda>(Ks, e). S (set Ks) e) ks"
  have fa: "fst ?a = ?rl" using K by blast
  have Wa: "bws_ok (snd ?a)" using K by blast
  let ?if = "if NegCycle \<in> set (fst ?a) then tret (NegCycle, snd ?a) else rinner Ps ks bi outs bo (fst ?a) (snd ?a)"
  have tt: "ttime x = ttime ?k + ((length ks + 1) + ttime ?if)"
    unfolding x_def rexec_def rnode.case tick_simps by (rule refl)
  have tv: "tval x = tval ?if" unfolding x_def rexec_def rnode.case tick_simps by (rule refl)
  have tm: "tmag x = max (tmag ?k) (max (mag (NegCycle \<in> set (fst ?a))) (tmag ?if))"
    unfolding x_def rexec_def rnode.case tmag_simps tick_simps by (rule refl)
  have Tk: "tok B W (ttime ?k)" using T tt by simp
  have kvo: "\<forall>Ks e W. (Ks, e) \<in> set ks \<longrightarrow> bws_ok W \<longrightarrow> bws_ok (snd (tval (solve Ks e W))) \<and> mag (fst (tval (solve Ks e W))) \<le> 2 * N"
    using kvm by blast
  have kmo: "\<forall>Ks e W. (Ks, e) \<in> set ks \<longrightarrow> bws_ok W \<longrightarrow> bm B W \<longrightarrow> tok B W (ttime (solve Ks e W)) \<longrightarrow>
       tmag (solve Ks e W) \<le> B \<and> bm B (snd (tval (solve Ks e W))) \<and> bep (snd (tval (solve Ks e W))) \<le> bep W + ttime (solve Ks e W)"
    using km by blast
  note KM = rsolve_kids_mag[OF B kvo kmo W M Tk]
  have all: "tmag ?if \<le> B \<and> mag (fst (tval ?if)) \<le> 2 * N \<and> bm B (snd (tval ?if)) \<and> bep (snd (tval ?if)) \<le> bep W + ttime x"
  proof (cases "NegCycle \<in> set (fst ?a)")
    case True
    have ep: "bep (snd ?a) \<le> bep W + ttime x" using KM tt by linarith
    have i1: "bm B (snd ?a)" using KM by blast
    have i2: "bep (snd ?a) \<le> B" using ep T by linarith
    have "mag (snd ?a) \<le> B" by (rule bws_mag[OF Wa i1 i2 B])
    moreover have ifr: "?if = tret (NegCycle, snd ?a)" using True by simp
    moreover have "bm B (snd ?a)" using KM by blast
    ultimately show ?thesis using ep B by simp
  next
    case neg: False
    have rl1: "length (fst ?a) = length ks" using fa by simp
    have rl2: "\<forall>i<length ks. \<exists>ys. fst ?a ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    proof (intro allI impI)
      fix i assume i: "i < length ks"
      have m: "(fst (ks ! i), snd (ks ! i)) \<in> set ks" using i by simp
      have e: "fst ?a ! i = S (set (fst (ks ! i))) (snd (ks ! i))" using i fa by (simp add: case_prod_unfold)
      have "fst ?a ! i \<in> set (fst ?a)" using i rl1 by simp
      then have "fst ?a ! i \<noteq> NegCycle" using neg by auto
      then obtain ys where ys: "fst ?a ! i = Return ys" by (cases "fst ?a ! i") auto
      have "region_answer edges c (set (fst (ks ! i))) (fst (ks ! i)) (S (set (fst (ks ! i))) (snd (ks ! i)))" by (rule ans[OF m])
      then show "\<exists>ys. fst ?a ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
        using ys e by (simp add: region_answer_def)
    qed
    have ifr: "?if = rinner Ps ks bi outs bo (fst ?a) (snd ?a)" using neg by simp
    have ti: "ttime ?if = ttime (rinner Ps ks bi outs bo (fst ?a) (snd ?a))" using ifr by simp
    have kep: "bep (snd ?a) \<le> bep W + ttime ?k" using KM by blast
    have Ti: "tok B (snd ?a) (ttime (rinner Ps ks bi outs bo (fst ?a) (snd ?a)))" using T tt ti kep by linarith
    note RI = rinner_mag[OF so(1) PsN ksub osub rl1 rl2 Wa conjunct1[OF conjunct2[OF conjunct2[OF KM]]] B Ti]
    have "bep (snd (tval ?if)) \<le> bep W + ttime x" unfolding ifr using RI(4) kep tt by simp
    then show ?thesis unfolding ifr using RI by simp
  qed
  show "tmag x \<le> B" unfolding tm using KM all by simp
  show "mag (fst (tval x)) \<le> 2 * N" "bm B (snd (tval x))" "bep (snd (tval x)) \<le> bep W + ttime x" unfolding tv using all by blast+
qed

subsection \<open>The recursion\<close>

text \<open>\<open>BC B\<close> collects the word bounds the pieces need, for every distance \<open>d \<le> 4N\<close> a call can
  pass to the shape step.\<close>

definition BC :: "nat \<Rightarrow> bool" where
  "BC B \<longleftrightarrow> 4 * N \<le> B \<and> (\<forall>out. length (to out) \<le> B) \<and>
     (\<forall>d. 2 \<le> d \<longrightarrow> d \<le> 4 * N \<longrightarrow> band_ram.bconst bL N to cl (d div 64) d bb r k w Tm B)"

theorem rband_mag:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and C: "BC B"
  shows "sorted_wrt (<) vs \<Longrightarrow> set vs \<subseteq> V \<Longrightarrow> 1 \<le> inc \<Longrightarrow> call_inv edges c (set vs) inc \<Longrightarrow>
    sum ((!) masses) (set vs) + inc < f \<Longrightarrow> bws_ok W \<Longrightarrow> bm B W \<Longrightarrow> tok B W (ttime (rband f vs inc W)) \<Longrightarrow>
    tmag (rband f vs inc W) \<le> B \<and> bm B (snd (tval (rband f vs inc W))) \<and>
    bep (snd (tval (rband f vs inc W))) \<le> bep W + ttime (rband f vs inc W)"
proof (induction f arbitrary: vs inc W)
  case 0
  then show ?case by simp
next
  case (Suc f)
  note so = Suc.prems(1) and XV = Suc.prems(2) and inc1 = Suc.prems(3) and inv0 = Suc.prems(4) and fuel = Suc.prems(5)
    and W = Suc.prems(6) and M = Suc.prems(7) and T = Suc.prems(8)
  have B4: "4 * N \<le> B" and Bt: "length (to True) \<le> B" and B2: "2 * N \<le> B" using C by (simp_all add: BC_def)
  obtain xw mb ix mm sq where Wd: "W = (xw, mb, ix, mm, sq)" by (cases W) auto
  have w: "band_ram.rws_ok N r k w xw" "mb = replicate N False" "ix = replicate N 0" "mm = replicate N []" "length sq = N"
    using W Wd by (simp_all add: bws_ok_def)
  have WB: "mag W \<le> B" by (rule bws_mag[OF W M _ B2]) (use T in linarith)
  let ?X = "set vs" and ?n = "length vs" and ?d = "min inc (4 * length vs)"
  let ?v = "sum ((!) masses) (set vs)"
  have dis: "distinct vs" using so by (simp add: strict_sorted_iff)
  have vN: "set vs \<subseteq> {..<N}" using XV by simp
  have cX: "card ?X = ?n" by (rule distinct_card[OF dis])
  have nN: "?n \<le> N" using card_mono[OF _ vN] cX by simp
  have hd: "mag ?n \<le> B" "mag ?d \<le> B" using nN B4 by simp_all
  show ?case
  proof (cases "vs = []")
    case True
    have e: "tmag (rband (Suc f) vs inc W) = max (mag ?n) (max (mag ?d) (mag (Return [] :: mresult, W)))"
      "tval (rband (Suc f) vs inc W) = (Return [], W)" "ttime (rband (Suc f) vs inc W) = 4"
      unfolding rband.simps(2) Wd prod.case using True by simp_all
    show ?thesis unfolding e using hd WB M by simp
  next
    case ne: False
    let ?g = "trial_region N (st True) (to True) (eid True) cst vs"
    let ?tr = "rtrial (st True) (to True) (eid True) cst vs (replicate N False) (replicate N 0)"
    have TR1: "tval ?tr = (?g, replicate N False, replicate N 0)"
      by (rule rtrial_spec(1)[OF csr(1)[of True] csr(2)[of True] csr(3)[of True] _ dis vN]) (use csr(5) in blast)
    note TRM = rtrial_mag[OF csr(1)[of True] csr(2)[of True] csr(3)[of True] dis vN B2 Bt, of "eid True" cst]
    let ?W1 = "(xw, replicate N False, replicate N 0, mm, sq) :: bws"
    have W1e: "?W1 = W" using Wd w by simp
    let ?sh = "band_ram.rshape ms bL N st to eid cl (?d div 64) ?d bb r lt btab vs xw"
    let ?bd = "case ?g of potential_ops.GNeg \<Rightarrow> tret (NegCycle, ?W1) | potential_ops.GDone ys \<Rightarrow> tret (Return ys, ?W1)
      | potential_ops.GMore \<Rightarrow> (if ?n \<le> 16 \<or> ?d < 2 then tret (NegCycle, ?W1) else
          tbind (step 1 (?d div 64)) (\<lambda>dd. tbind (band_ram.rshape ms bL N st to eid cl dd ?d bb r lt btab vs xw)
            (\<lambda>sh. rexec (rband f) (fst sh) (snd sh, replicate N False, replicate N 0, mm, sq))))"
    have n0: "(length vs = 0) = False" using ne by simp
    have tm0: "tmag (rband (Suc f) vs inc W) = max (mag ?n) (max (mag ?d) (max (tmag ?tr) (tmag ?bd)))"
      unfolding rband.simps(2) tlen_eq Wd prod.case w(2,3) tmag_simps tick_simps n0 if_False TR1 fst_conv snd_conv by (rule refl)
    have tv0: "tval (rband (Suc f) vs inc W) = tval ?bd"
      unfolding rband.simps(2) tlen_eq Wd prod.case w(2,3) tick_simps n0 if_False TR1 fst_conv snd_conv by (rule refl)
    have tt0: "ttime (rband (Suc f) vs inc W) = (?n + 1) + (3 + (ttime ?tr + ttime ?bd))"
      unfolding rband.simps(2) tlen_eq Wd prod.case w(2,3) tick_simps n0 if_False TR1 fst_conv snd_conv by (rule refl)
    have tr: "tmag ?tr \<le> B" using TRM(1) by simp
    have big: "tmag ?bd \<le> B \<and> bm B (snd (tval ?bd)) \<and> bep (snd (tval ?bd)) \<le> bep W + ttime (rband (Suc f) vs inc W)"
    proof (cases "?g = potential_ops.GMore \<and> \<not> (?n \<le> 16 \<or> ?d < 2)")
      case False
      have gv: "mag ?g \<le> B" using TRM(2) TR1 by simp
      have "\<exists>q. ?bd = tret (q, ?W1) \<and> mag q \<le> B"
      proof (cases ?g rule: potential_ops.gres.exhaust)
        case 1 then show ?thesis by (intro exI[of _ NegCycle]) simp
      next
        case (2 ys) then show ?thesis using gv by (intro exI[of _ "Return ys"]) simp
      next
        case 3 then show ?thesis using False by (intro exI[of _ NegCycle]) simp
      qed
      then obtain q where q: "?bd = tret (q, ?W1)" "mag q \<le> B" by blast
      show ?thesis unfolding q(1) unfolding W1e using q(2) WB M by simp
    next
      case True
      then have gm: "?g = potential_ops.GMore" and big: "16 < ?n" and two: "2 \<le> ?d" by auto
      have dN: "?d \<le> 4 * N" using nN by linarith
      have dX: "?d \<le> 4 * card ?X" using cX by simp
      have Xne: "?X \<noteq> {}" using ne by simp
      have inv: "call_inv edges c ?X ?d" using call_inv_clip[OF inv0] cX by simp
      note lay = band_layout[OF low XV Xne inv two dX]
      note RS = rshape_at[OF two dN XV so w(1)]
      interpret Rd: band_ram V ms bL N st to eid cl edges c "?d div 64" ?d "\<lambda>_ h. h" bb r k w lt btab Tm
        by (rule ram_at[OF two dN])
      have Cd: "Rd.bconst B" using C two dN by (simp add: BC_def)
      have wm0: "band_ram.wmag B (snd (snd (snd (snd (snd xw)))))" using M Wd by (simp add: bm_def)
      have cb: "\<not> (?n \<le> 16 \<or> ?d < 2)" using big two by linarith
      have bd: "?bd = tbind (step 1 (?d div 64)) (\<lambda>dd. tbind (band_ram.rshape ms bL N st to eid cl dd ?d bb r lt btab vs xw)
            (\<lambda>sh. rexec (rband f) (fst sh) (snd sh, replicate N False, replicate N 0, mm, sq)))"
        unfolding gm potential_ops.gres.case by (rule if_not_P[OF cb])
      let ?ex = "rexec (rband f) (fst (tval ?sh)) (snd (tval ?sh), replicate N False, replicate N 0, mm, sq)"
      have tt: "ttime (rband (Suc f) vs inc W) = (?n + 1) + (3 + (ttime ?tr + (1 + (ttime ?sh + ttime ?ex))))"
        unfolding tt0 bd tick_simps by (rule refl)
      have epW: "snd (snd (snd (snd (snd (snd (snd (snd xw))))))) = bep W" using Wd by simp
      have shT: "snd (snd (snd (snd (snd (snd (snd (snd xw))))))) + ttime ?sh \<le> B" using T tt epW by linarith
      note SM = Rd.rshape_mag[OF XV so refl w(1) wm0 Cd shT]
      obtain Ps ks t bi outs wd bo where nd: "fst (tval ?sh) = RNode Ps ks t bi outs wd bo" by (cases "fst (tval ?sh)")
      have nab: "nabs (RNode Ps ks t bi outs wd bo) = band_shape_at c ?X ?d" using RS(1) nd by simp
      have nsr: "nsorted (RNode Ps ks t bi outs wd bo)" using RS(2) nd by simp
      have dom: "set Ps = ?X"
      proof -
        have a: "node_domain (nabs (RNode Ps ks t bi outs wd bo)) = set Ps" by (simp add: nabs_def)
        have b: "node_domain (band_shape_at c ?X ?d) = ?X" using lay by blast
        show ?thesis using a b nab by simp
      qed
      have kidsA: "node_kids (band_shape_at c ?X ?d) = map (\<lambda>(l, e). (set l, e)) ks" using nab[symmetric] by (simp add: nabs_def)
      have law: "band_lawful edges c ?d (nabs (RNode Ps ks t bi outs wd bo))" using lay nab by simp
      have Lk: "\<forall>(B, e)\<in>set (node_kids (band_shape_at c ?X ?d)). call_inv edges c B e \<and> B \<subseteq> ?X \<and> 1 \<le> e \<and>
          sum ((!) masses) B + e < ?v + ?d" using lay by blast
      have kid: "sorted_wrt (<) Ks \<and> set Ks \<subseteq> V \<and> 1 \<le> e \<and> call_inv edges c (set Ks) e \<and> sum ((!) masses) (set Ks) + e < f"
        if m: "(Ks, e) \<in> set ks" for Ks e
      proof -
        have m': "(set Ks, e) \<in> set (node_kids (band_shape_at c ?X ?d))" using m unfolding kidsA by force
        have l: "call_inv edges c (set Ks) e \<and> set Ks \<subseteq> ?X \<and> 1 \<le> e \<and> sum ((!) masses) (set Ks) + e < ?v + ?d"
          using bspec[OF Lk m'] by simp
        have sK: "sorted_wrt (<) Ks" using nsr m by (auto simp: nsorted_def)
        have "?d \<le> inc" by simp
        then show ?thesis using l sK XV fuel by auto
      qed
      note SP = rband_spec[OF SQ]
      have IHk: "fst (tval (rband f Ks e W')) = bsolve f (set Ks) e \<and> bws_ok (snd (tval (rband f Ks e W'))) \<and>
          ttime (rband f Ks e W') + 50 * sum ((!) masses) (set Ks) \<le> (2 * Q + 200) * ntsum nwork (band_calls c f (set Ks) e) + 4"
        if m: "(Ks, e) \<in> set ks" and w': "bws_ok W'" for Ks e W'
      proof -
        note k = kid[OF m]
        show ?thesis by (rule SP) (use k w' in auto)
      qed
      define F where "F = (\<lambda>Ks e. (2 * Q + 200) * ntsum nwork (band_calls c f (set Ks) e) + 4 - 50 * sum ((!) masses) (set Ks))"
      have kids: "fst (tval (rband f Ks e W')) = bsolve f (set Ks) e \<and> bws_ok (snd (tval (rband f Ks e W'))) \<and> ttime (rband f Ks e W') \<le> F Ks e"
        if m: "(Ks, e) \<in> set ks" and w': "bws_ok W'" for Ks e W'
        using IHk[OF m w'] le_sub_nat unfolding F_def by blast
      have ans: "region_answer edges c (set Ks) Ks (bsolve f (set Ks) e)" if m: "(Ks, e) \<in> set ks" for Ks e
      proof -
        note k = kid[OF m]
        have "region_answer edges c (set Ks) (sorted_list_of_set (set Ks)) (Bs.run_bands f (set Ks) e)"
          by (rule Bs.band_region_answer) (use k in \<open>auto simp: recursion.vol_def[OF band_recursion]\<close>)
        moreover have "sorted_list_of_set (set Ks) = Ks" by (rule sorted_set_eq) (use k in blast)
        ultimately show ?thesis by simp
      qed
      have km: "tmag (rband f Ks e W') \<le> B \<and> bm B (snd (tval (rband f Ks e W'))) \<and>
          bep (snd (tval (rband f Ks e W'))) \<le> bep W' + ttime (rband f Ks e W')"
        if m: "(Ks, e) \<in> set ks" and w': "bws_ok W'" and m': "bm B W'" and t': "tok B W' (ttime (rband f Ks e W'))" for Ks e W'
      proof -
        note k = kid[OF m]
        show ?thesis by (rule Suc.IH) (use k w' m' t' in auto)
      qed
      let ?W2 = "(snd (tval ?sh), replicate N False, replicate N 0, mm, sq) :: bws"
      have W2: "bws_ok ?W2" using RS(3) w by (simp add: bws_ok_def)
      have M2: "bm B ?W2" using SM(3) M Wd by (simp add: bm_def)
      have PsV: "set Ps \<subseteq> V" using dom XV by simp
      have exe: "?ex = rexec (rband f) (RNode Ps ks t bi outs wd bo) ?W2" using nd by simp
      have ep2: "bep ?W2 \<le> bep W + ttime ?sh" using SM(4) epW by simp
      have T2: "tok B ?W2 (ttime (rexec (rband f) (RNode Ps ks t bi outs wd bo) ?W2))" using T tt ep2 exe by simp
      have EM: "tmag (rexec (rband f) (RNode Ps ks t bi outs wd bo) ?W2) \<le> B \<and>
          bm B (snd (tval (rexec (rband f) (RNode Ps ks t bi outs wd bo) ?W2))) \<and>
          bep (snd (tval (rexec (rband f) (RNode Ps ks t bi outs wd bo) ?W2))) \<le> bep ?W2 + ttime (rexec (rband f) (RNode Ps ks t bi outs wd bo) ?W2)"
        using rexec_mag[where S = "bsolve f" and F = F, OF nsr law PsV kids ans km W2 M2 B2 T2] by blast
      have tmb: "tmag ?bd = max (mag (?d div 64)) (max (tmag ?sh) (tmag ?ex))" unfolding bd tmag_simps tick_simps by (rule refl)
      have tvb: "tval ?bd = tval ?ex" unfolding bd tick_simps by (rule refl)
      have ddm: "mag (?d div 64) \<le> B" using hd(2) div_le_dividend[of ?d 64] by simp
      have "tmag ?bd \<le> B" unfolding tmb exe using SM(1) EM ddm by simp
      moreover have "bm B (snd (tval ?bd))" unfolding tvb exe using EM by blast
      moreover have "bep (snd (tval ?bd)) \<le> bep W + ttime (rband (Suc f) vs inc W)" unfolding tvb exe using EM ep2 tt exe by simp
      ultimately show ?thesis by blast
    qed
    have "tmag (rband (Suc f) vs inc W) \<le> B" unfolding tm0 using hd tr big by simp
    then show ?thesis unfolding tv0 using big by blast
  qed
qed

subsection \<open>One scale\<close>

lemma mag_rep_nil: "mag (replicate n ([] :: 'a::mag list)) = 0"
  by (induction n) simp_all

lemma rq_empty_mag: "mag (RK.rq_empty (0::nat) :: (nat, 'b::mag) rq) = 0"
  by (simp add: RK.rq_empty_def mag_rep_nil)

theorem band_scale_mag:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and C: "BC B"
  defines "x \<equiv> bscale"
  assumes T: "16 * ttime x + mag cst + 5 * N + 5 \<le> B"
  shows "tmag x \<le> B" "fst (tval x) = Return ys \<Longrightarrow> length ys = N \<and> mag ys \<le> 2 * N"
proof -
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  have B2: "2 * N \<le> B" using C by (simp add: BC_def)
  have so: "sorted_wrt (<) [0..<N]" by (simp add: sorted_wrt_upt)
  have sv: "set [0..<N] = V" by auto
  have inc: "1 \<le> 4 * N" using npos by simp
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have fuel: "sum ((!) masses) V + 4 * N < Suc (volume + 4 * N)"
    using mass_sum sum_list_distinct_conv_sum_set[of "[0..<N]" "(!) masses"] by (simp add: masses_def atLeast0LessThan)
  have XV: "set [0..<N] \<subseteq> V" by auto
  have inv': "call_inv edges c (set [0..<N]) (4*N)" using inv sv by simp
  have fuel': "sum ((!) masses) (set [0..<N]) + 4 * N < Suc (volume + 4 * N)" using fuel sv by simp
  let ?W0 = "tval bws_init"
  have vv: "volume = vo" unfolding ms by (rule vo)
  let ?r = "rband (Suc (vo + 4 * N)) [0..<N] (4 * N) ?W0"
  have W0: "bws_ok ?W0" by (rule bws_init(1))
  have M0: "bm B ?W0" unfolding bws_init_val bm_def by (simp add: R0.wmag_def rq_empty_mag)
  have e0: "bep ?W0 = 1" by (simp add: bws_init_val)
  have tx: "ttime x = (13 * N + k * 2^r + 12) + (N + 3) + ttime ?r" unfolding x_def bscale_def tick_simps using bws_init(2) by (simp del: rband.simps)
  have T0: "tok B ?W0 (ttime ?r)" using T tx e0 by simp
  note RM = rband_mag[OF SQ C so XV inc inv' fuel'[unfolded vv] W0 M0 T0]
  have i0: "tmag bws_init \<le> B" using bws_init(2,3) tx T by linarith
  have tm: "tmag x = max (tmag bws_init) (max (mag (4 * N)) (max (mag (Suc (vo + 4 * N))) (max (mag [0..<N]) (tmag ?r))))"
    unfolding x_def bscale_def tmag_simps tick_simps by (rule refl)
  have C0: "R0.bconst B"
  proof -
    have "2 \<le> 4 * N" using npos by simp
    then show ?thesis using C unfolding BC_def by (blast intro: le_refl)
  qed
  have Tq: "4 * (Tm + 1) * (Tm + 1) \<le> B" using C0 unfolding R0.bconst_def by simp
  have nV: "N \<le> volume" using card_vol_masses[of V] by simp
  have vT: "vo \<le> Tm" using Tm vv by simp
  have t1: "2 \<le> Tm + 1" using nV vT npos vv by linarith
  have e8: "8 * (Tm + 1) = 4 * (2 * (Tm + 1))" by simp
  have "4 * (2 * (Tm + 1)) \<le> 4 * ((Tm + 1) * (Tm + 1))" by (rule mult_le_mono2) (rule mult_le_mono1[OF t1])
  then have "8 * (Tm + 1) \<le> 4 * (Tm + 1) * (Tm + 1)" unfolding e8 mult.assoc .
  then have fm: "mag (Suc (vo + 4 * N)) \<le> B" using Tq vT nV vv by simp
  have um: "mag [0..<N] \<le> B" by (rule mag_upt_le) (use B2 in simp)
  show "tmag x \<le> B" unfolding tm using i0 RM B2 fm um by simp
  note R = rband_spec[OF SQ so XV inc inv' fuel' W0]
  have ra: "region_answer edges c (set [0..<N]) [0..<N] (bsolve (Suc (volume + 4 * N)) (set [0..<N]) (4 * N))"
  proof -
    have "region_answer edges c (set [0..<N]) (sorted_list_of_set (set [0..<N]))
        (Bs.run_bands (Suc (volume + 4 * N)) (set [0..<N]) (4 * N))"
      by (rule Bs.band_region_answer) (use XV inc inv' fuel' in \<open>auto simp: recursion.vol_def[OF band_recursion]\<close>)
    moreover have "sorted_list_of_set (set [0..<N]) = [0..<N]" by (rule sorted_set_eq[OF so])
    ultimately show ?thesis by simp
  qed
  have fx: "fst (tval x) = bsolve (Suc (volume + 4 * N)) (set [0..<N]) (4 * N)"
    using conjunct1[OF R] unfolding x_def bscale_def tick_simps vv .
  assume ys: "fst (tval x) = Return ys"
  have vr: "valid_region edges c (set [0..<N]) [0..<N] ys" using ra ys fx by (simp add: region_answer_def)
  have l: "length ys = N" using vr by (simp add: valid_region_def)
  have km: "mag ([0..<N], ys) \<le> 2 * N" by (rule Bs.rows.kid_mag) (use vr in auto)
  show "length ys = N \<and> mag ys \<le> 2 * N" using l km by simp
qed

end

end
