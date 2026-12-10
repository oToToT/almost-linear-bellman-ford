section \<open>The trial of one center, step by step\<close>
theory Trial_RAM
  imports Reader_RAM
begin

text \<open>The budgeted trial of a center (\<open>band_run\<close> of \<open>Band_Budget\<close>): budgets \<open>1, 2, 4, \<dots>\<close> up
  to the volume \<open>T\<close> of the piece; under each budget one search leaves the center inside \<open>U\<close>
  and one enters it inside \<open>W\<close>, each is read, and the first decisive pair of answers ends the
  trial. The searches share their label and mark arrays (a fresh epoch for each) and the
  queue workspace. The regions are mark arrays, so membership is one read.

  An attempt with budget \<open>b\<close> takes \<open>O((b + 1)(k + log K))\<close> steps: two searches and two reads
  of at most \<open>b\<close> records. Budgets double, so the whole trial takes \<open>O((k + log K)\<close> times what
  \<open>band_spent\<close> charges, the sum of twice the budgets tried.\<close>

datatype rtrial = RTHeavy | RTCut bool "helem list" nat nat nat nat

instantiation rtrial :: mag begin
fun mag_rtrial :: "rtrial \<Rightarrow> nat" where
  "mag_rtrial RTHeavy = 0"
| "mag_rtrial (RTCut out ps a b c1 c2) = max (mag ps) (max (max a b) (max c1 c2))"
instance ..
end

definition rslice :: "helem list \<Rightarrow> nat \<Rightarrow> nat set" where "rslice ps a = set (map snd (take a ps))"

definition rtabs :: "rtrial \<Rightarrow> nat band_trial" where
  "rtabs z = (case z of RTHeavy \<Rightarrow> Band_Heavy
     | RTCut out ps a b c1 c2 \<Rightarrow> Band_Cut out (rslice ps a) (rslice ps b) (rslice ps c2 - rslice ps c1))"

definition rearly :: "helem list \<Rightarrow> rside \<Rightarrow> helem list \<Rightarrow> rside \<Rightarrow> rtrial option" where
  "rearly ps1 z1 ps2 z2 = (case z1 of RLight a b c1 c2 \<Rightarrow> Some (RTCut True ps1 a b c1 c2)
     | RHeavy \<Rightarrow> (case z2 of RHeavy \<Rightarrow> Some RTHeavy | RLight a b c1 c2 \<Rightarrow> Some (RTCut False ps2 a b c1 c2)
         | RMore \<Rightarrow> None)
     | RMore \<Rightarrow> (case z2 of RLight a b c1 c2 \<Rightarrow> Some (RTCut False ps2 a b c1 c2) | _ \<Rightarrow> None))"

fun rsize :: "rtrial \<Rightarrow> nat" where
  "rsize RTHeavy = 0"
| "rsize (RTCut out ps a b c1 c2) = length ps"

lemma rearly_size:
  "rearly ps1 z1 ps2 z2 = Some z \<Longrightarrow> length ps1 \<le> bud \<Longrightarrow> length ps2 \<le> bud \<Longrightarrow> rsize z \<le> bud"
  by (cases z1; cases z2) (auto simp: rearly_def)

definition rgood :: "nat set \<Rightarrow> rtrial \<Rightarrow> bool" where
  "rgood P z = (case z of RTCut out ps a b c1 c2 \<Rightarrow> distinct (map snd ps) \<and> set (map snd ps) \<subseteq> P
     | RTHeavy \<Rightarrow> False)"

lemma rearly_good:
  "rearly ps1 z1 ps2 z2 = Some z \<Longrightarrow> z \<noteq> RTHeavy \<Longrightarrow> distinct (map snd ps1) \<Longrightarrow> set (map snd ps1) \<subseteq> P \<Longrightarrow>
    distinct (map snd ps2) \<Longrightarrow> set (map snd ps2) \<subseteq> P \<Longrightarrow> rgood P z"
  by (cases z1; cases z2) (auto simp: rearly_def rgood_def)

lemma rearly_abs: "map_option rtabs (rearly ps1 z1 ps2 z2) = band_early (rabs ps1 z1) (rabs ps2 z2)"
  by (cases z1; cases z2) (simp_all add: rearly_def rtabs_def rabs_def rslice_def)

context bsearch
begin

lemma post_ok:
  assumes p: "ball_post b ps inc" and c: "ok c"
  shows "set (map snd ps) \<subseteq> {x. ok x}"
proof
  fix x assume "x \<in> set (map snd ps)"
  then obtain kk where kx: "(kk, x) \<in> set ps" by auto
  have all: "\<forall>(k, x) \<in> set ps. x < N \<and> 0 \<le> k \<and> k \<le> cap \<and> \<delta> x = enat (nat k)"
    by (rule conjunct1[OF conjunct2[OF conjunct2[OF p[unfolded ball_post_def]]]])
  have "\<delta> x = enat (nat kk)" using bspec[OF all kx] by simp
  then have "\<exists>q. SSSP_Spec.walk A c q x \<and> nat (weight q) = nat kk" by (rule \<delta>_attained)
  then obtain q where q: "SSSP_Spec.walk A c q x" by (elim exE conjE)
  show "x \<in> {x. ok x}"
  proof (cases q)
    case Nil then show ?thesis using q c by simp
  next
    case (Cons _ _) then show ?thesis using A_walk_ok[OF q] by simp
  qed
qed

lemma ball_post_length:
  assumes p: "ball_post b ps inc" and m: "\<And>x. x < N \<Longrightarrow> 1 \<le> mass ! x"
  shows "length ps \<le> b"
proof -
  have dis: "distinct (map snd ps)" and tot: "sum_list (map (\<lambda>(k, x). mass ! x) ps) \<le> b"
    and inN: "\<forall>(k, x) \<in> set ps. x < N" using p unfolding ball_post_def by auto
  have "length ps = sum_list (map (\<lambda>_. 1::nat) ps)" by (induction ps) simp_all
  also have "\<dots> \<le> sum_list (map (\<lambda>(k, x). mass ! x) ps)"
    by (rule sum_list_mono) (use inN m in auto)
  finally show ?thesis using tot by linarith
qed

end

lemma search_bound:
  fixes x y m h :: nat
  assumes "x \<le> 21 + 15 * m + 2 * h + (25 + 5 * h) + (53 + 15 * m + 7 * h) * y"
  shows "x \<le> (53 + 15 * m + 7 * h) * (y + 1)"
proof -
  have "(53 + 15 * m + 7 * h) * (y + 1) = (21 + 15 * m + 2 * h + (25 + 5 * h) + (53 + 15 * m + 7 * h) * y) + 7"
    by (simp add: algebra_simps)
  then show ?thesis using assms by linarith
qed

lemma double_step:
  fixes x y0 R y sp :: nat
  assumes "x \<le> R * (y + 1)" "y0 \<le> (R + 5) * sp" "1 \<le> y"
  shows "x + 3 + y0 + 2 \<le> (R + 5) * (2 * y + sp)" "x + 1 \<le> (R + 5) * (2 * y)"
proof -
  have "R * 1 \<le> R * y" using assms(3) by (rule mult_le_mono2)
  then have "R * (y + 1) \<le> R * y + R * y" by (simp add: algebra_simps)
  moreover have "(R + 5) * (2 * y + sp) = R * y + R * y + 10 * y + (R + 5) * sp" by (simp add: algebra_simps)
  moreover have "(R + 5) * (2 * y) = R * y + R * y + 10 * y" by (simp add: algebra_simps)
  ultimately show "x + 3 + y0 + 2 \<le> (R + 5) * (2 * y + sp)" "x + 1 \<le> (R + 5) * (2 * y)" using assms by linarith+
qed

text \<open>The shared workspace: labels, marks, the queue and the next epoch.\<close>

type_synonym wstate = "int list \<times> nat list \<times> (nat, nat) rq \<times> nat"

text \<open>The band constants are not flat: \<open>bG = 2^(2b+4)\<close> and \<open>bN\<close> holds \<open>2^(7b)\<close>. A program
  computes the two powers in their own steps and the rest with these flat expressions
  (\<open>band_flat\<close> below).\<close>

definition bnk :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "bnk L b g p = Suc (L div b) + p + 7*b*(12*L div g)"
definition bhf :: "nat \<Rightarrow> nat \<Rightarrow> nat" where "bhf L g = (384*L + g - 1) div g"
definition hvr :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "hvr D h i = D * (h + i) div h"

locale band_ram = band_csr V mass L N st to eid cst E c D d arrange b + RK: nat_keys r k w ltb
  for V mass L N st to eid cst E c D d arrange b r k w ltb +
  fixes btab :: "nat list" and Tm :: nat
  assumes cap_w: "2 * D < 2^w" and btab: "\<And>x. x \<le> Tm \<Longrightarrow> btab ! x = bits x" and Tm: "G.vol V \<le> Tm"
begin

lemma bG_pow: "2^(2*b+4) = B.bG"
proof -
  have "(2::nat)^(2*b+4) = 16 * (2^b)^2" by (simp add: power_add power_mult[symmetric] mult.commute)
  then show ?thesis by (simp add: B.bG_def)
qed

lemma bN_flat: "bnk L b B.bG (2^(7*b)) = B.bN" by (simp add: bnk_def B.bN_def band_blocks_def)
lemma bH_flat: "bhf L B.bG = B.bH" by (simp add: bhf_def B.bH_def)
lemma hv_flat: "hvr D B.hS = B.hvrad" by (rule ext) (simp add: hvr_def B.hvrad_def)

lemmas band_flat = bG_pow bN_flat bH_flat hv_flat B.bS_def[symmetric] B.lw_def[symmetric] B.hS_def[symmetric]
  B.hw_def[symmetric]

definition marked :: "bool list \<Rightarrow> nat set" where "marked ua = {v. v < N \<and> ua ! v}"

definition ws_ok :: "wstate \<Rightarrow> bool" where
  "ws_ok ws = (case ws of (lab, seen, q, t) \<Rightarrow> length lab = N \<and> length seen = N \<and> (\<forall>v<N. seen ! v < t) \<and>
     RK.rq_inv q \<and> RK.recs (fst (snd q)) = {#} \<and> fst q = 0)"

abbreviation "SC \<equiv> 53 + 15 * k + 7 * RK.hc"
abbreviation "RC \<equiv> 2 * SC + 300"

lemma ram_search:
  assumes U: "U \<subseteq> V" and s: "s \<in> U"
  shows "search_ram N (st out) (to out) (eid out) cst mass s (int (2*D)) r k w ltb"
proof -
  have sN: "s < N" using U s region by blast
  have B: "bsearch N (st out) (to out) (eid out) cst s (int (2*D))"
    by (rule bsearch.intro) (use csr sN in auto)
  show ?thesis
  proof (rule search_ram.intro[OF B RK.nat_keys_axioms])
    show "search_ram_axioms N (st out) mass (int (2*D)) w"
    proof (rule search_ram_axioms.intro)
      have "int (2 * D) < int (2 ^ w)" using cap_w by (simp only: of_nat_less_iff)
      then show "nat (int (2 * D)) < 2 ^ w" by simp
    qed (rule degree)
  qed
qed


lemma mass_pos: "x < N \<Longrightarrow> 1 \<le> mass ! x" using degree[of x True] by simp

text \<open>One attempt: the two searches with budget \<open>bud\<close> and their reads.\<close>

definition rattempt :: "nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wstate \<Rightarrow> (rtrial option \<times> wstate) tick" where
  "rattempt T ua wa s bud ws = (case ws of (lab, seen, q, t) \<Rightarrow> do {
     cd \<leftarrow> step 1 (int (2*D));
     g \<leftarrow> step 1 (2^(2*b+4));
     p \<leftarrow> step 1 (2^(7*b));
     n \<leftarrow> step 1 (bnk L b g p);
     sS \<leftarrow> step 1 (4*g*n);
     lw \<leftarrow> step 1 (D div (4*n));
     r1 \<leftarrow> search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ua ! v) mass s cd t r ltb
       bud lab seen q;
     z1 \<leftarrow> rreader.rread mass (fst (snd (snd (snd r1)))) btab L T g n D sS lw (snd (snd (snd (snd r1))));
     t1 \<leftarrow> step 1 (Suc t);
     r2 \<leftarrow> search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> wa ! v) mass s cd t1
       r ltb bud (fst r1) (fst (snd r1)) (fst (snd (snd r1)));
     z2 \<leftarrow> rreader.rread mass (fst (snd (snd (snd r2)))) btab L T g n D sS lw (snd (snd (snd (snd r2))));
     t2 \<leftarrow> step 1 (Suc t1);
     res \<leftarrow> step 1 (rearly (fst (snd (snd (snd r1)))) z1 (fst (snd (snd (snd r2)))) z2);
     tret (res, (fst r2, fst (snd r2), fst (snd (snd r2)), t2)) })"

text \<open>One direction: a search whose arrays and queue satisfy \<open>ws_ok\<close> reads as \<open>side_at\<close>.\<close>

lemma side_search:
  fixes out :: bool and bud :: nat
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" and s: "s \<in> U" and ua: "marked ua = U"
    and T: "T = G.vol P" and lab: "length lab = N" and seen: "length seen = N" "\<forall>v<N. seen ! v < t"
    and Q: "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
  defines "res \<equiv> tval (search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       bud lab seen q)"
  shows "rabs (fst (snd (snd (snd res))))
      (tval (rreader.rread mass (fst (snd (snd (snd res)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd res))))))
      = side_at P out U s bud"
    "length (fst res) = N" "length (fst (snd res)) = N" "\<forall>v<N. fst (snd res) ! v \<le> t"
    "RK.rq_inv (fst (snd (snd res)))" "RK.recs (fst (snd (fst (snd (snd res))))) = {#}" "fst (fst (snd (snd res))) = 0"
    "ttime (search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       bud lab seen q) \<le> SC * (bud + 1)"
    "ttime (rreader.rread mass (fst (snd (snd (snd res)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd res)))))
       \<le> 116 * bud + 143"
    "length (fst (snd (snd (snd res)))) \<le> bud"
    "distinct (map snd (fst (snd (snd (snd res)))))" "set (map snd (fst (snd (snd (snd res))))) \<subseteq> U"
    "vol_pts mass (fst (snd (snd (snd res)))) \<le> bud"
proof -
  have UV: "U \<subseteq> V" using U P by blast
  have okU: "(\<lambda>v. v < N \<and> ua ! v) = (\<lambda>v. v \<in> U)" using ua by (auto simp: marked_def)
  interpret S: search_ram N "st out" "to out" "eid out" cst "\<lambda>v. v \<in> U" mass s "int (2*D)" t r k w ltb
    by (rule ram_search[OF UV s])
  note F = S.rsearch_spec[OF lab seen Q, of bud]
  let ?R = "tval (S.rsearch bud lab seen q)"
  have rs: "res = ?R" unfolding res_def okU ..
  let ?ps = "fst (snd (snd (snd ?R)))" and ?inc = "snd (snd (snd (snd ?R)))"
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  interpret R: rreader mass ?ps btab L T B.bG B.bN D B.bS B.lw
    by unfold_locales (use btab TV in simp)
  have lr: "(\<lambda>i. D * i div B.bS) = B.lrad" by (rule ext) (simp add: B.lrad_def)
  have "rabs ?ps (tval (R.rread ?inc)) = read_at T ?ps ?inc" using R.rread_spec(1)[of ?inc] unfolding lr .
  also have "\<dots> = read_at T (qrec out U s bud) (qcut out U s bud)" by (rule read_any[OF UV s F(1,2)])
  finally show "rabs (fst (snd (snd (snd res))))
      (tval (rreader.rread mass (fst (snd (snd (snd res)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd res))))))
      = side_at P out U s bud" unfolding rs side_at_def T .
  show "length (fst res) = N" "length (fst (snd res)) = N" "\<forall>v<N. fst (snd res) ! v \<le> t"
    "RK.rq_inv (fst (snd (snd res)))" "RK.recs (fst (snd (fst (snd (snd res))))) = {#}" "fst (fst (snd (snd res))) = 0"
    using F(3-8) unfolding rs by simp_all
  have ca: "S.CA = 25 + 5 * RK.hc" and cd: "S.CD = 53 + 15 * k + 7 * RK.hc"
    by (simp_all add: S.CA_def S.CD_def S.CB_def)
  have "ttime (S.rsearch bud lab seen q) \<le> 21 + 15 * k + 2 * RK.hc + (25 + 5 * RK.hc) + (53 + 15 * k + 7 * RK.hc) * bud"
    using F(9) unfolding ca cd .
  then show "ttime (search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       bud lab seen q) \<le> SC * (bud + 1)" unfolding okU by (rule search_bound)
  have "length ?ps \<le> bud" by (rule S.ball_post_length[OF F(1) mass_pos])
  then show "length (fst (snd (snd (snd res)))) \<le> bud" unfolding rs .
  show "distinct (map snd (fst (snd (snd (snd res)))))" using F(1) unfolding rs S.ball_post_def by blast
  show "set (map snd (fst (snd (snd (snd res))))) \<subseteq> U" using S.post_ok[OF F(1)] s unfolding rs by auto
  show "vol_pts mass (fst (snd (snd (snd res)))) \<le> bud" using F(1) unfolding rs S.ball_post_def vol_pts_def by blast
  from \<open>length ?ps \<le> bud\<close> show "ttime (rreader.rread mass (fst (snd (snd (snd res)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd res)))))
       \<le> 116 * bud + 143" using R.rread_spec(2)[of ?inc] unfolding rs by linarith
qed


lemma rattempt_spec:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" and wa: "marked wa = W" and T: "T = G.vol P" and ws: "ws_ok ws"
  shows "map_option rtabs (fst (tval (rattempt T ua wa s bud ws))) =
      band_early (side_at P True U s bud) (side_at P False W s bud)"
    "ws_ok (snd (tval (rattempt T ua wa s bud ws)))"
    "ttime (rattempt T ua wa s bud ws) \<le> RC * (bud + 1)"
    "\<forall>z. fst (tval (rattempt T ua wa s bud ws)) = Some z \<longrightarrow> rsize z \<le> bud"
    "\<forall>z. fst (tval (rattempt T ua wa s bud ws)) = Some z \<longrightarrow> z \<noteq> RTHeavy \<longrightarrow> rgood P z"
proof -
  obtain lab seen q t where e: "ws = (lab, seen, q, t)" by (cases ws)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t" "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}"
    "fst q = 0" using ws e by (simp_all add: ws_ok_def)
  note A = side_search[OF P U(1) s(1) ua T w0, of True bud]
  let ?r1 = "tval (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       bud lab seen q)"
  have m1: "\<forall>v<N. fst (snd ?r1) ! v < Suc t" using A(4) by (simp add: le_imp_less_Suc)
  note B = side_search[OF P U(2) s(2) wa T A(2,3) m1 A(5,6,7), of False bud]
  let ?r2 = "tval (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> wa ! v) mass s (int (2*D)) (Suc t)
       r ltb bud (fst ?r1) (fst (snd ?r1)) (fst (snd (snd ?r1))))"
  let ?z1 = "tval (rreader.rread mass (fst (snd (snd (snd ?r1)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd ?r1)))))"
  let ?z2 = "tval (rreader.rread mass (fst (snd (snd (snd ?r2)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd ?r2)))))"
  have v: "tval (rattempt T ua wa s bud ws) = (rearly (fst (snd (snd (snd ?r1)))) ?z1 (fst (snd (snd (snd ?r2)))) ?z2,
      (fst ?r2, fst (snd ?r2), fst (snd (snd ?r2)), Suc (Suc t)))" by (simp add: rattempt_def e band_flat)
  show "map_option rtabs (fst (tval (rattempt T ua wa s bud ws))) =
      band_early (side_at P True U s bud) (side_at P False W s bud)"
    unfolding v fst_conv rearly_abs A(1) B(1) ..
  have m2: "\<forall>v<N. fst (snd ?r2) ! v < Suc (Suc t)" using B(4) by (simp add: le_imp_less_Suc)
  show "ws_ok (snd (tval (rattempt T ua wa s bud ws)))" unfolding v using B(2,3,5,6,7) m2 by (simp add: ws_ok_def)
  have tm: "ttime (rattempt T ua wa s bud ws) =
      ttime (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb bud lab seen q)
    + ttime (rreader.rread mass (fst (snd (snd (snd ?r1)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd ?r1)))))
    + ttime (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> wa ! v) mass s (int (2*D)) (Suc t)
       r ltb bud (fst ?r1) (fst (snd ?r1)) (fst (snd (snd ?r1))))
    + ttime (rreader.rread mass (fst (snd (snd (snd ?r2)))) btab L T B.bG B.bN D B.bS B.lw (snd (snd (snd (snd ?r2)))))
    + 9" by (simp add: rattempt_def e band_flat)
  show "\<forall>z. fst (tval (rattempt T ua wa s bud ws)) = Some z \<longrightarrow> rsize z \<le> bud"
    unfolding v fst_conv using rearly_size A(10) B(10) by blast
  have sub: "set (map snd (fst (snd (snd (snd ?r1))))) \<subseteq> P" "set (map snd (fst (snd (snd (snd ?r2))))) \<subseteq> P"
    using A(12) B(12) U by blast+
  show "\<forall>z. fst (tval (rattempt T ua wa s bud ws)) = Some z \<longrightarrow> z \<noteq> RTHeavy \<longrightarrow> rgood P z"
    unfolding v fst_conv using rearly_good A(11) B(11) sub by blast
  have ex: "RC * (bud + 1) = 2 * (SC * (bud + 1)) + 300 * bud + 300" by (simp add: algebra_simps)
  show "ttime (rattempt T ua wa s bud ws) \<le> RC * (bud + 1)" using tm A(8,9) B(8,9) ex by linarith
qed

text \<open>The doubling loop of \<open>double_until\<close>, with at most \<open>j\<close> attempts.\<close>

fun rdouble :: "nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wstate \<Rightarrow>
    ((rtrial option \<times> nat \<times> nat) \<times> wstate) tick" where
  "rdouble T ua wa s 0 bud ws = tret ((None, bud, 0), ws)"
| "rdouble T ua wa s (Suc j) bud ws = do {
     a \<leftarrow> rattempt T ua wa s bud ws;
     (case fst a of Some z \<Rightarrow> do { db \<leftarrow> step 1 (2*bud); tret ((Some z, bud, db), snd a) }
      | None \<Rightarrow> do {
          nb \<leftarrow> step 3 (min (2*bud) T);
          rr \<leftarrow> rdouble T ua wa s j nb (snd a);
          step 2 ((fst (fst rr), fst (snd (fst rr)), 2*bud + snd (snd (fst rr))), snd rr) }) }"

definition absd :: "rtrial option \<times> nat \<times> nat \<Rightarrow> nat band_trial option \<times> nat \<times> nat" where
  "absd x = (map_option rtabs (fst x), fst (snd x), snd (snd x))"

lemma rdouble_spec:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" and wa: "marked wa = W" and T: "T = G.vol P"
  defines "att \<equiv> \<lambda>bud. band_early (side_at P True U s bud) (side_at P False W s bud)"
  shows "ws_ok ws \<Longrightarrow> 1 \<le> bud \<Longrightarrow> absd (fst (tval (rdouble T ua wa s j bud ws))) = double_until T att j bud \<and>
    ws_ok (snd (tval (rdouble T ua wa s j bud ws))) \<and>
    ttime (rdouble T ua wa s j bud ws) \<le> (RC + 5) * snd (snd (double_until T att j bud)) \<and>
    (\<forall>z. fst (fst (tval (rdouble T ua wa s j bud ws))) = Some z \<longrightarrow> 2 * rsize z \<le> snd (snd (double_until T att j bud))) \<and>
    (\<forall>z. fst (fst (tval (rdouble T ua wa s j bud ws))) = Some z \<longrightarrow> z \<noteq> RTHeavy \<longrightarrow> rgood P z)"
proof (induction j arbitrary: bud ws)
  case 0 then show ?case by (simp add: absd_def)
next
  case (Suc j)
  note A = rattempt_spec[OF P U s ua wa T Suc.prems(1), of bud]
  let ?a = "tval (rattempt T ua wa s bud ws)"
  have T1: "1 \<le> T"
  proof -
    have "s \<in> P" using s U by blast
    then show ?thesis using T G.vol_pos[OF P] by force
  qed
  show ?case
  proof (cases "fst ?a")
    case (Some z)
    have att: "att bud = Some (rtabs z)" using A(1) Some by (simp add: att_def)
    have v: "tval (rdouble T ua wa s (Suc j) bud ws) = ((Some z, bud, 2*bud), snd ?a)" using Some by simp
    have tm: "ttime (rdouble T ua wa s (Suc j) bud ws) = ttime (rattempt T ua wa s bud ws) + 1" using Some by simp
    have sz: "rsize z \<le> bud" using A(4) Some by blast
    have gd: "z \<noteq> RTHeavy \<longrightarrow> rgood P z" using A(5) Some by blast
    show ?thesis unfolding v tm using A(2,3) double_step(2)[OF A(3) _ Suc.prems(2), of 0] att sz gd
      by (simp add: absd_def)
  next
    case None
    have att: "att bud = None" using A(1) None by (simp add: att_def)
    let ?nb = "min (2*bud) T"
    have nb: "1 \<le> ?nb" using Suc.prems(2) T1 by simp
    note IH = Suc.IH[OF A(2) nb]
    let ?rr = "tval (rdouble T ua wa s j ?nb (snd ?a))"
    have v: "tval (rdouble T ua wa s (Suc j) bud ws) =
        ((fst (fst ?rr), fst (snd (fst ?rr)), 2*bud + snd (snd (fst ?rr))), snd ?rr)" using None by simp
    have tm: "ttime (rdouble T ua wa s (Suc j) bud ws) =
        ttime (rattempt T ua wa s bud ws) + 3 + ttime (rdouble T ua wa s j ?nb (snd ?a)) + 2" using None by simp
    have du: "double_until T att (Suc j) bud = (case double_until T att j ?nb of (a, lb, sp) \<Rightarrow> (a, lb, 2*bud + sp))"
      using att by simp
    obtain a0 lb sp where d0: "double_until T att j ?nb = (a0, lb, sp)" by (cases "double_until T att j ?nb")
    have e1: "absd (fst ?rr) = (a0, lb, sp)" and t1: "ttime (rdouble T ua wa s j ?nb (snd ?a)) \<le> (RC + 5) * sp"
      using IH d0 by simp_all
    have "absd (fst (tval (rdouble T ua wa s (Suc j) bud ws))) = double_until T att (Suc j) bud"
      unfolding v du d0 using e1 by (simp add: absd_def)
    moreover have "ttime (rdouble T ua wa s (Suc j) bud ws) \<le> (RC + 5) * snd (snd (double_until T att (Suc j) bud))"
      unfolding tm du d0 using double_step(1)[OF A(3) t1 Suc.prems(2)] by simp
    moreover have "ws_ok (snd (tval (rdouble T ua wa s (Suc j) bud ws)))" unfolding v using IH by simp
    moreover have "\<forall>z. fst (fst (tval (rdouble T ua wa s (Suc j) bud ws))) = Some z \<longrightarrow>
        2 * rsize z \<le> snd (snd (double_until T att (Suc j) bud))"
    proof (intro allI impI)
      fix z assume "fst (fst (tval (rdouble T ua wa s (Suc j) bud ws))) = Some z"
      then have "fst (fst ?rr) = Some z" unfolding v by simp
      then have "2 * rsize z \<le> sp" using IH d0 by simp
      then show "2 * rsize z \<le> snd (snd (double_until T att (Suc j) bud))" unfolding du d0 by simp
    qed
    moreover have "\<forall>z. fst (fst (tval (rdouble T ua wa s (Suc j) bud ws))) = Some z \<longrightarrow> z \<noteq> RTHeavy \<longrightarrow> rgood P z"
      unfolding v using IH by simp
    ultimately show ?thesis by blast
  qed
qed

text \<open>The trial of a center: at most \<open>bits T + 1\<close> attempts from budget 1.\<close>

definition rtrial :: "nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> wstate \<Rightarrow> (rtrial option \<times> wstate) tick" where
  "rtrial T ua wa s ws = do {
     j \<leftarrow> step 2 (Suc (btab ! T));
     rr \<leftarrow> rdouble T ua wa s j 1 ws;
     tret (fst (fst rr), snd rr) }"

theorem rtrial_spec:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" and wa: "marked wa = W" and T: "T = G.vol P" and ws: "ws_ok ws"
  shows "(case fst (tval (rtrial T ua wa s ws)) of Some z \<Rightarrow> rtabs z | None \<Rightarrow> Band_Heavy) = budget_trial P U W s"
    "ws_ok (snd (tval (rtrial T ua wa s ws)))"
    "ttime (rtrial T ua wa s ws) \<le> 2 + (RC + 5) * band_spent P U W s"
    "\<forall>z. fst (tval (rtrial T ua wa s ws)) = Some z \<longrightarrow> 2 * rsize z \<le> band_spent P U W s"
    "\<forall>z. fst (tval (rtrial T ua wa s ws)) = Some z \<longrightarrow> z \<noteq> RTHeavy \<longrightarrow> rgood P z"
proof -
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have j: "btab ! T = bits T" by (rule btab[OF TV])
  have br: "band_run P U W s = double_until T (\<lambda>bud. band_early (side_at P True U s bud) (side_at P False W s bud))
      (Suc (bits T)) 1" by (simp add: band_run_def T)
  let ?d = "rdouble T ua wa s (Suc (bits T)) 1 ws"
  have R: "absd (fst (tval ?d)) = band_run P U W s \<and> ws_ok (snd (tval ?d)) \<and>
      ttime ?d \<le> (RC + 5) * band_spent P U W s \<and>
      (\<forall>z. fst (fst (tval ?d)) = Some z \<longrightarrow> 2 * rsize z \<le> band_spent P U W s) \<and>
      (\<forall>z. fst (fst (tval ?d)) = Some z \<longrightarrow> z \<noteq> RTHeavy \<longrightarrow> rgood P z)"
    unfolding br by (rule rdouble_spec[OF P U s ua wa T ws order_refl])
  have v: "tval (rtrial T ua wa s ws) = (fst (fst (tval ?d)), snd (tval ?d))" by (simp add: rtrial_def j)
  have f: "map_option rtabs (fst (tval (rtrial T ua wa s ws))) = fst (band_run P U W s)"
    unfolding v fst_conv using arg_cong[OF conjunct1[OF R], of fst] by (simp only: absd_def fst_conv)
  show "(case fst (tval (rtrial T ua wa s ws)) of Some z \<Rightarrow> rtabs z | None \<Rightarrow> Band_Heavy) = budget_trial P U W s"
    using f unfolding budget_trial_def by (cases "fst (tval (rtrial T ua wa s ws))") (simp_all, metis option.simps(5))
  show "ws_ok (snd (tval (rtrial T ua wa s ws)))" unfolding v snd_conv using R by blast
  show "\<forall>z. fst (tval (rtrial T ua wa s ws)) = Some z \<longrightarrow> 2 * rsize z \<le> band_spent P U W s"
    unfolding v fst_conv using R by blast
  show "\<forall>z. fst (tval (rtrial T ua wa s ws)) = Some z \<longrightarrow> z \<noteq> RTHeavy \<longrightarrow> rgood P z"
    unfolding v fst_conv using R by blast
  have "ttime (rtrial T ua wa s ws) = 2 + ttime ?d" by (simp add: rtrial_def j)
  then show "ttime (rtrial T ua wa s ws) \<le> 2 + (RC + 5) * band_spent P U W s" using R by linarith
qed

end

end
