section \<open>Reading a search for the block test, step by step\<close>
theory Reader_RAM
  imports Read_RAM "Mikan_Band.Band_Cursor"
begin

instantiation band_choice :: mag begin
fun mag_band_choice :: "band_choice \<Rightarrow> nat" where
  "mag_band_choice (Heavy_Block k) = k"
| "mag_band_choice (Light_Cut k i) = max k i"
instance ..
end

text \<open>The reader \<open>read_band\<close> evaluated on the records of a search. A cursor walks the records,
  which are sorted by distance, and keeps the number and the mass of those within the current
  radius. A first pass reads block ends until a block is heavy or light, a second pass reads
  the shells of a light block until one is thin, and four more walks find where the three
  sets of a light answer end. A test that fails shows growth, so it passes a new record:
  each pass makes at most one test more than there are records, whatever the number of
  blocks and shells. The reader takes \<open>O(q + 1)\<close> steps on \<open>q\<close> records.

  The deficit \<open>bits (T div x) - 1\<close> is read from a table of bit lengths up to \<open>T\<close>, built once
  per correction. The answer of a light side names its three sets by positions in the
  records: \<open>A\<close> and \<open>B\<close> are prefixes and the band is a slice (\<open>rabs\<close>).\<close>

definition cnt :: "helem list \<Rightarrow> nat \<Rightarrow> nat" where "cnt ps r = length (upto (int r) ps)"

lemma upto_cnt: "upto (int r) ps = take (cnt ps r) ps"
  unfolding cnt_def upto_def by (rule takeWhile_eq_take)

lemma prefix_weight_cnt: "prefix_weight mass ps r = vol_pts mass (take (cnt ps r) ps)"
  by (simp add: prefix_weight_def upto_cnt)

lemma prefix_ball_cnt: "prefix_ball ps r = set (map snd (take (cnt ps r) ps))"
  by (simp add: prefix_ball_def upto_cnt)

lemma cnt_le: "cnt ps r \<le> length ps"
  unfolding cnt_def upto_def by (rule length_takeWhile_le)

lemma cnt_below:
  assumes "i < cnt ps r" shows "fst (ps ! i) \<le> int r"
proof -
  have l: "i < length (take (cnt ps r) ps)" using assms cnt_le[of ps r] by simp
  have "take (cnt ps r) ps ! i \<in> set (upto (int r) ps)" unfolding upto_cnt by (rule nth_mem[OF l])
  then have "ps ! i \<in> set (takeWhile (\<lambda>(k, x). k \<le> int r) ps)" using assms by (simp add: upto_def)
  then show ?thesis by (auto dest: set_takeWhileD simp: case_prod_unfold)
qed

lemma cnt_mono:
  assumes "r \<le> r'" shows "cnt ps r \<le> cnt ps r'"
proof -
  have all: "(\<lambda>(k, x). k \<le> int r') (ps ! i)" if "i < cnt ps r" for i
    using cnt_below[OF that] assms by (simp add: case_prod_unfold)
  show ?thesis using length_takeWhile_less_P_nth[where P = "\<lambda>(k, x). k \<le> int r'" and xs = ps and j = "cnt ps r", OF all cnt_le]
    by (simp add: cnt_def upto_def)
qed

lemma cnt_stop:
  assumes "\<forall>i<p. fst (ps ! i) \<le> int r" "p \<le> length ps" "p < length ps \<longrightarrow> \<not> fst (ps ! p) \<le> int r"
  shows "cnt ps r = p"
proof -
  have "takeWhile (\<lambda>(k, x). k \<le> int r) ps = take p ps"
    by (rule takeWhile_eq_take_P_nth) (use assms in \<open>auto simp: case_prod_unfold\<close>)
  then show ?thesis using assms(2) by (simp add: cnt_def upto_def)
qed

lemma vol_take_Suc:
  "p < length ps \<Longrightarrow> vol_pts mass (take (Suc p) ps) = vol_pts mass (take p ps) + mass ! snd (ps ! p)"
  by (simp add: vol_pts_def take_Suc_conv_app_nth case_prod_unfold)

lemma weight_grows_count:
  assumes "cnt ps r = cnt ps r'" shows "prefix_weight mass ps r = prefix_weight mass ps r'"
  using assms by (simp add: prefix_weight_cnt)

subsection \<open>The cursor\<close>

text \<open>Advance a cursor \<open>(p, s)\<close>, at position \<open>p\<close> with the mass \<open>s\<close> of the records before it,
  past every record within radius \<open>r\<close>: three steps per record and three per test.\<close>

definition adv :: "nat list \<Rightarrow> helem list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat) tick" where
  "adv mass ps r = twhile 3 (\<lambda>(p, s). p < length ps \<and> fst (ps ! p) \<le> int r)
     (\<lambda>(p, s). step 3 (Suc p, s + mass ! snd (ps ! p)))"

lemma adv_spec:
  assumes p0: "p0 \<le> cnt ps r" and s0: "s0 = vol_pts mass (take p0 ps)"
  shows "tval (adv mass ps r (p0, s0)) = (cnt ps r, prefix_weight mass ps r)"
    "ttime (adv mass ps r (p0, s0)) \<le> 6 * (cnt ps r - p0) + 3"
proof -
  let ?b = "\<lambda>(p, s). p < length ps \<and> fst (ps ! p) \<le> int r"
  let ?f = "\<lambda>(p, s). step 3 (Suc p, s + mass ! snd (ps ! p))"
  define P where "P = (\<lambda>(p, s). p \<le> cnt ps r \<and> s = vol_pts mass (take p ps))"
  define \<Phi> where "\<Phi> = (\<lambda>(p::nat, s::nat). 6 * (int (cnt ps r) - int p))"
  have body: "P (tval (?f x)) \<and> (\<lambda>(p, s). length ps - p) (tval (?f x)) < (\<lambda>(p, s). length ps - p) x \<and>
      int (ttime (?f x)) + int 3 + \<Phi> (tval (?f x)) \<le> \<Phi> x" if "P x" "?b x" for x
  proof -
    obtain p s where x: "x = (p, s)" by (cases x)
    have p: "p < length ps" "fst (ps ! p) \<le> int r" "p \<le> cnt ps r" "s = vol_pts mass (take p ps)"
      using that by (simp_all add: x P_def)
    have all: "(\<lambda>(k, x). k \<le> int r) (ps ! i)" if "i < Suc p" for i
    proof (cases "i < p")
      case True then show ?thesis using cnt_below[of i ps r] p(3) by (simp add: case_prod_unfold)
    next
      case False then have "i = p" using that by simp
      then show ?thesis using p(2) by (simp add: case_prod_unfold)
    qed
    have lt: "Suc p \<le> cnt ps r"
      using length_takeWhile_less_P_nth[where P = "\<lambda>(k, x). k \<le> int r" and xs = ps and j = "Suc p", OF all Suc_leI[OF p(1)]]
      by (simp add: cnt_def upto_def)
    show ?thesis using p lt by (simp add: x P_def \<Phi>_def vol_take_Suc)
  qed
  note W = twhile_rule[where P = P and b = ?b and f = ?f and \<mu> = "\<lambda>(p, s). length ps - p" and c = 3
      and \<Phi> = \<Phi>, OF _ body]
  have P0: "P (p0, s0)" using p0 s0 by (simp add: P_def)
  obtain p s where e: "tval (adv mass ps r (p0, s0)) = (p, s)" by (metis prod.exhaust)
  have Pe: "P (p, s)" and stop: "\<not> ?b (p, s)" using W(1,2)[OF P0] e by (simp_all add: adv_def)
  have below: "\<forall>i<p. fst (ps ! i) \<le> int r" using Pe cnt_below by (auto simp: P_def)
  have pl: "p \<le> length ps" using Pe cnt_le[of ps r] by (simp add: P_def)
  have cp: "cnt ps r = p" by (rule cnt_stop[OF below pl]) (use stop in simp)
  show "tval (adv mass ps r (p0, s0)) = (cnt ps r, prefix_weight mass ps r)"
    using e Pe cp by (simp add: P_def prefix_weight_cnt)
  have "int (ttime (adv mass ps r (p0, s0))) + \<Phi> (p, s) \<le> \<Phi> (p0, s0) + 3"
    using W(3)[OF P0] e by (simp add: adv_def)
  then show "ttime (adv mass ps r (p0, s0)) \<le> 6 * (cnt ps r - p0) + 3" using cp p0 by (simp add: \<Phi>_def)
qed

lemma adv0:
  "tval (adv mass ps r (0, 0)) = (cnt ps r, prefix_weight mass ps r)" "ttime (adv mass ps r (0, 0)) \<le> 6 * cnt ps r + 3"
  using adv_spec[of 0 ps r 0 mass] by (simp_all add: vol_pts_def)

lemma vol_take_le: "vol_pts mass (take p ps) \<le> vol_pts mass ps"
proof -
  have "vol_pts mass ps = vol_pts mass (take p ps) + vol_pts mass (drop p ps)"
    unfolding vol_pts_def by (metis append_take_drop_id map_append sum_list_append)
  then show ?thesis by simp
qed

lemma pw_le: "prefix_weight mass ps r \<le> vol_pts mass ps"
  using prefix_weight_cnt[of mass ps r] vol_take_le[of mass _ ps] by simp

text \<open>A cursor stores positions in the list and masses of its prefixes.\<close>

lemma adv_mag:
  assumes p0: "p0 \<le> cnt ps r" and s0: "s0 = vol_pts mass (take p0 ps)" and B: "length ps \<le> B" "vol_pts mass ps \<le> B"
  shows "tmag (adv mass ps r (p0, s0)) \<le> B"
proof -
  let ?b = "\<lambda>(p, s). p < length ps \<and> fst (ps ! p) \<le> int r"
  let ?f = "\<lambda>(p, s). step 3 (Suc p, s + mass ! snd (ps ! p))"
  define P where "P = (\<lambda>(p, s). s = vol_pts mass (take p ps))"
  have body: "P (tval (?f x)) \<and> (\<lambda>(p, s). length ps - p) (tval (?f x)) < (\<lambda>(p, s). length ps - p) x \<and> tmag (?f x) \<le> B"
    if "P x" "?b x" for x
  proof -
    obtain p s where x: "x = (p, s)" by (cases x)
    have p: "p < length ps" "s = vol_pts mass (take p ps)" using that by (simp_all add: x P_def)
    have v: "s + mass ! snd (ps ! p) = vol_pts mass (take (Suc p) ps)" using p by (simp add: vol_take_Suc)
    show ?thesis using p v vol_take_le[of mass "Suc p" ps] B by (simp add: x P_def)
  qed
  have "tmag (twhile 3 ?b ?f (p0, s0)) \<le> B"
    by (rule twhile_mag(2)[where P = P and \<mu> = "\<lambda>(p, s). length ps - p", OF _ body]) (simp_all add: P_def s0)
  then show ?thesis by (simp add: adv_def)
qed

lemma adv_out:
  "fst (tval (adv mass ps r (0, 0))) \<le> length ps" "snd (tval (adv mass ps r (0, 0))) \<le> vol_pts mass ps"
  using adv0(1)[of mass ps r] cnt_le[of ps r] prefix_weight_cnt[of mass ps r] vol_take_le[of mass _ ps] by simp_all

lemma adv0_mag: "length ps \<le> B \<Longrightarrow> vol_pts mass ps \<le> B \<Longrightarrow> tmag (adv mass ps r (0, 0)) \<le> B"
  by (rule adv_mag) (simp_all add: vol_pts_def)

lemma bits_le_self: "bits x \<le> x"
proof (induction x rule: less_induct)
  case (less x)
  show ?case
  proof (cases "x = 0")
    case False
    then have "bits (x div 2) \<le> x div 2" using less by simp
    then show ?thesis using False bits_pos[of x] by simp
  qed simp
qed

lemma find_upt_first:
  assumes "a \<le> k" "k < b" "P k" "\<forall>j. a \<le> j \<longrightarrow> j < k \<longrightarrow> \<not> P j"
  shows "List.find P [a..<b] = Some k"
  unfolding find_Some_iff using assms by (intro exI[of _ "k - a"]) (auto simp: nth_upt less_diff_conv2)

lemma find_upt_none:
  assumes "\<forall>j. a \<le> j \<longrightarrow> j < b \<longrightarrow> \<not> P j" shows "List.find P [a..<b] = None"
  unfolding find_None_iff using assms by auto

subsection \<open>The two passes\<close>

definition dtab :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "dtab btab T x = btab ! (T div x) - 1"

datatype rside = RMore | RHeavy | RLight nat nat nat nat

instantiation rside :: mag begin
fun mag_rside :: "rside \<Rightarrow> nat" where
  "mag_rside RMore = 0"
| "mag_rside RHeavy = 0"
| "mag_rside (RLight a b c1 c2) = max (max a b) (max c1 c2)"
instance ..
end

definition rabs :: "helem list \<Rightarrow> rside \<Rightarrow> nat band_side" where
  "rabs ps z = (case z of RMore \<Rightarrow> Side_More | RHeavy \<Rightarrow> Side_Heavy
     | RLight a b c1 c2 \<Rightarrow> Side_Light (set (map snd (take a ps))) (set (map snd (take b ps)))
         (set (map snd (take c2 ps)) - set (map snd (take c1 ps))))"

locale rreader =
  fixes mass :: "nat list" and ps :: "helem list" and btab :: "nat list" and L T G n D S w :: nat
  assumes btab: "\<And>x. x \<le> T \<Longrightarrow> btab ! x = bits x"
begin

abbreviation "rad i \<equiv> D * i div S"
abbreviation "wt i \<equiv> prefix_weight mass ps (rad i)"
abbreviation "ct i \<equiv> cnt ps (rad i)"
abbreviation "q \<equiv> length ps"
abbreviation "bf k \<equiv> (T+7) div 8 \<le> wt (4*G*Suc k) \<or> dy_block L T G wt k"

lemma rad_mono: "i \<le> j \<Longrightarrow> rad i \<le> rad j" by (intro div_le_mono mult_le_mono2)
lemma ct_mono: "i \<le> j \<Longrightarrow> ct i \<le> ct j" by (rule cnt_mono[OF rad_mono])
lemma wt_mono: "i \<le> j \<Longrightarrow> wt i \<le> wt j" by (rule prefix_weight_mono[OF rad_mono])

lemma grow_ct:
  assumes "wt i < wt j" "i \<le> j" shows "ct i < ct j"
proof -
  have "ct i \<noteq> ct j" using weight_grows_count[of ps "rad i" "rad j" mass] assms(1) by auto
  then show ?thesis using ct_mono[OF assms(2)] by simp
qed

lemma deficit_tab: "dtab btab T x = deficit T x"
  using btab[of "T div x"] by (simp add: deficit_def dtab_def)

lemma at_ct: "wt i = vol_pts mass (take (ct i) ps)" by (rule prefix_weight_cnt)

text \<open>The block pass. A state is the next block, the cursor at its start, and the answer once
  found together with the cursor and the weight at the end of that block.\<close>

definition bbody :: "nat \<times> nat \<times> nat \<times> (nat \<times> nat) option \<Rightarrow> (nat \<times> nat \<times> nat \<times> (nat \<times> nat) option) tick" where
  "bbody x = (case x of (k, p, s, res) \<Rightarrow> do {
     rr \<leftarrow> step 6 (D * (4*G*Suc k) div S);
     c \<leftarrow> adv mass ps rr (p, s);
     df \<leftarrow> step 4 (dtab btab T (snd c));
     hit \<leftarrow> step 12 ((T+7) div 8 \<le> snd c \<or> snd c - s \<le> s * (df * G) div (12*L));
     if hit then step 1 (k, fst c, snd c, Some (k, snd c)) else step 1 (Suc k, fst c, snd c, None) })"

definition bpass :: "nat \<times> nat \<times> nat \<times> (nat \<times> nat) option \<Rightarrow> (nat \<times> nat \<times> nat \<times> (nat \<times> nat) option) tick" where
  "bpass = twhile 3 (\<lambda>(k, p, s, res). res = None \<and> k < n) bbody"

definition BI :: "nat \<times> nat \<times> nat \<times> (nat \<times> nat) option \<Rightarrow> bool" where
  "BI x = (case x of (k, p, s, res) \<Rightarrow> p \<le> q \<and> (\<forall>j<k. \<not> bf j) \<and>
     (res = None \<longrightarrow> k \<le> n \<and> p = ct (4*G*k) \<and> s = wt (4*G*k)) \<and>
     (\<forall>j s1. res = Some (j, s1) \<longrightarrow> j = k \<and> k < n \<and> bf k \<and> s1 = wt (4*G*Suc k)))"

definition bphi :: "nat \<times> nat \<times> nat \<times> (nat \<times> nat) option \<Rightarrow> int" where
  "bphi x = (case x of (k, p, s, res) \<Rightarrow>
    40 * (int q - int p) + (if res = None then 40 else 0))"

lemma bpass_body:
  assumes I: "BI x" and live: "(\<lambda>(k, p, s, res). res = None \<and> k < n) x"
  shows "BI (tval (bbody x)) \<and> (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody x))
      < (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x \<and>
      int (ttime (bbody x)) + int 3 + bphi (tval (bbody x)) \<le> bphi x"
proof -
  obtain k p s res where x: "x = (k, p, s, res)" by (cases x)
  have r: "res = None" "k < n" using live by (simp_all add: x)
  have pk: "p = ct (4*G*k)" "s = wt (4*G*k)" "\<forall>j<k. \<not> bf j" using I r by (simp_all add: x BI_def)
  let ?r = "D * (4*G*Suc k) div S"
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of "4*G*k" "4*G*Suc k"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) at_ct by simp
  note A = adv_spec[OF pc sc]
  have c: "tval (adv mass ps ?r (p, s)) = (ct (4*G*Suc k), wt (4*G*Suc k))" using A(1) by simp
  let ?hit = "(T+7) div 8 \<le> wt (4*G*Suc k) \<or> wt (4*G*Suc k) - s \<le> s * (deficit T (wt (4*G*Suc k)) * G) div (12*L)"
  have hit_bf: "?hit \<longleftrightarrow> bf k" using pk(2) by (simp add: dy_block_def)
  have tm: "ttime (bbody x) = 23 + ttime (adv mass ps ?r (p, s))"
    by (simp add: bbody_def x c deficit_tab del: mult_Suc_right)
  have tmb: "ttime (adv mass ps ?r (p, s)) \<le> 6 * (ct (4*G*Suc k) - p) + 3" using A(2) by simp
  have ql: "ct (4*G*Suc k) \<le> q" by (rule cnt_le)
  have t1: "int (ttime (bbody x)) = 23 + int (ttime (adv mass ps ?r (p, s)))" using tm by simp
  have t2: "int (ttime (adv mass ps ?r (p, s))) \<le> 6 * int (ct (4*G*Suc k)) - 6 * int p + 3"
    using tmb pc by (simp add: of_nat_diff)
  have P0: "bphi x = 40 * int q - 40 * int p + 40" by (simp add: x bphi_def r(1))
  have i3: "int (3::nat) = 3" by simp
  show ?thesis
  proof (cases "bf k")
    case True
    have v: "tval (bbody x) = (k, ct (4*G*Suc k), wt (4*G*Suc k), Some (k, wt (4*G*Suc k)))"
      using True hit_bf by (simp add: bbody_def x c deficit_tab del: mult_Suc_right)
    have "BI (tval (bbody x))" unfolding v BI_def using pk(3) r(2) True ql by simp
    moreover have "int (ttime (bbody x)) + int 3 + bphi (tval (bbody x)) \<le> bphi x"
    proof -
      have "bphi (tval (bbody x)) = 40 * int q - 40 * int (ct (4*G*Suc k))" by (simp add: v bphi_def)
      then show ?thesis using t1 t2 P0 pc i3 by linarith
    qed
    moreover have "(\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody x)) = n - k"
      by (simp add: v)
    moreover have "(\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x = n - k + 1"
      by (simp add: x r(1))
    ultimately show ?thesis by simp
  next
    case False
    have v: "tval (bbody x) = (Suc k, ct (4*G*Suc k), wt (4*G*Suc k), None)"
      using False hit_bf by (simp add: bbody_def x c deficit_tab del: mult_Suc_right)
    have grow: "wt (4*G*k) < wt (4*G*Suc k)" using False pk(2) by (simp add: dy_block_def) linarith
    have adv1: "p < ct (4*G*Suc k)" using grow_ct[OF grow] pk(1) by simp
    have "BI (tval (bbody x))" unfolding v BI_def using pk(3) r(2) False ql by (simp add: less_Suc_eq)
    moreover have "int (ttime (bbody x)) + int 3 + bphi (tval (bbody x)) \<le> bphi x"
    proof -
      have "bphi (tval (bbody x)) = 40 * int q - 40 * int (ct (4*G*Suc k)) + 40" by (simp add: v bphi_def)
      then show ?thesis using t1 t2 P0 adv1 i3 by linarith
    qed
    moreover have "(\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody x)) = n - Suc k + 1"
      by (simp add: v)
    moreover have "(\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x = n - k + 1"
      by (simp add: x r(1))
    ultimately show ?thesis using r(2) by simp
  qed
qed


lemma bpass_spec:
  defines "x0 \<equiv> (0, ct 0, wt 0, None)"
  shows "(case snd (snd (snd (tval (bpass x0)))) of None \<Rightarrow> List.find (\<lambda>k. bf k) [0..<n] = None
      | Some (k, s1) \<Rightarrow> List.find (\<lambda>k. bf k) [0..<n] = Some k \<and> s1 = wt (4*G*Suc k))"
    "ttime (bpass x0) \<le> 40 * q + 43"
proof -
  define \<Phi> where "\<Phi> = bphi"
  let ?b = "\<lambda>(k, p, s, res). res = None \<and> k < n"
  have body: "BI (tval (bbody x)) \<and> (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) (tval (bbody x))
      < (\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)) x \<and>
      int (ttime (bbody x)) + int 3 + \<Phi> (tval (bbody x)) \<le> \<Phi> x" if I: "BI x" and live: "?b x" for x
    unfolding \<Phi>_def by (rule bpass_body[OF that])
  have I0: "BI x0" by (simp add: x0_def BI_def cnt_le)
  note W = twhile_rule[where P = BI and b = ?b and f = bbody
      and \<mu> = "\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)" and c = 3 and \<Phi> = \<Phi>, OF I0 body]
  obtain k p s res where e: "tval (bpass x0) = (k, p, s, res)" by (metis prod.exhaust)
  have Ie: "BI (k, p, s, res)" and stop: "\<not> (res = None \<and> k < n)" using W(1,2) e by (simp_all add: bpass_def)
  show "(case snd (snd (snd (tval (bpass x0)))) of None \<Rightarrow> List.find (\<lambda>k. bf k) [0..<n] = None
      | Some (k, s1) \<Rightarrow> List.find (\<lambda>k. bf k) [0..<n] = Some k \<and> s1 = wt (4*G*Suc k))"
  proof (cases res)
    case None
    then have "k = n" "\<forall>j<k. \<not> bf j" using Ie stop by (simp_all add: BI_def)
    then show ?thesis using e None by (simp add: find_upt_none)
  next
    case (Some js)
    obtain j s1 where js: "js = (j, s1)" by (cases js)
    have "j = k" "k < n" "bf k" "s1 = wt (4*G*Suc k)" "\<forall>i<k. \<not> bf i" using Ie Some js by (simp_all add: BI_def)
    then show ?thesis using e Some js by (simp add: find_upt_first)
  qed
  have "int (ttime (bpass x0)) + \<Phi> (tval (bpass x0)) \<le> \<Phi> x0 + 3" using W(3) by (simp add: bpass_def)
  moreover have "0 \<le> \<Phi> (tval (bpass x0))" using Ie e by (simp add: \<Phi>_def bphi_def BI_def)
  moreover have "\<Phi> x0 \<le> 40 * int q + 40" by (simp add: \<Phi>_def bphi_def x0_def)
  ultimately show "ttime (bpass x0) \<le> 40 * q + 43" by linarith
qed


text \<open>The shell pass inside a light block: the next shell, the cursor at it, and the thin shell
  once found.\<close>

definition sbody :: "nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat option) tick" where
  "sbody x = (case x of (i, p, s, res) \<Rightarrow> do {
     rr \<leftarrow> step 6 (D * Suc i div S);
     c \<leftarrow> adv mass ps rr (p, s);
     df \<leftarrow> step 4 (dtab btab T s);
     hit \<leftarrow> step 8 (snd c - s \<le> s * df div (24*L));
     if hit then step 1 (i, fst c, snd c, Some i) else step 1 (Suc i, fst c, snd c, None) })"

definition spass :: "nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat option) tick" where
  "spass e = twhile 3 (\<lambda>(i, p, s, res). res = None \<and> i < e) sbody"

definition SI :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> bool" where
  "SI a e x = (case x of (i, p, s, res) \<Rightarrow> p \<le> q \<and> a \<le> i \<and> (\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> dy_shell L T wt j) \<and>
     (res = None \<longrightarrow> i \<le> e \<and> p = ct i \<and> s = wt i) \<and>
     (\<forall>j. res = Some j \<longrightarrow> j = i \<and> i < e \<and> dy_shell L T wt i))"

definition sphi :: "nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> int" where
  "sphi x = (case x of (i, p, s, res) \<Rightarrow> 40 * int q - 40 * int p + (if res = None then 40 else 0))"

definition smu :: "nat \<Rightarrow> nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> nat" where
  "smu e x = (case x of (i, p, s, res) \<Rightarrow> (e - i) + (if res = None then 1 else 0))"

lemma spass_body:
  assumes I: "SI a e x" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) x"
  shows "SI a e (tval (sbody x)) \<and> smu e (tval (sbody x)) < smu e x \<and>
      int (ttime (sbody x)) + int 3 + sphi (tval (sbody x)) \<le> sphi x"
proof -
  obtain i p s res where x: "x = (i, p, s, res)" by (cases x)
  have r: "res = None" "i < e" using live by (simp_all add: x)
  have pk: "p = ct i" "s = wt i" "a \<le> i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> dy_shell L T wt j"
    using I r by (simp_all add: x SI_def)
  let ?r = "D * Suc i div S"
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of i "Suc i"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) at_ct by simp
  note A = adv_spec[OF pc sc]
  have c: "tval (adv mass ps ?r (p, s)) = (ct (Suc i), wt (Suc i))" using A(1) by simp
  have hit_sh: "(wt (Suc i) - s \<le> s * deficit T s div (24*L)) \<longleftrightarrow> dy_shell L T wt i"
    using pk(2) by (simp add: dy_shell_def)
  have tm: "ttime (sbody x) = 19 + ttime (adv mass ps ?r (p, s))"
    by (simp add: sbody_def x c deficit_tab del: mult_Suc_right)
  have tmb: "ttime (adv mass ps ?r (p, s)) \<le> 6 * (ct (Suc i) - p) + 3" using A(2) by simp
  have ql: "ct (Suc i) \<le> q" by (rule cnt_le)
  have t1: "int (ttime (sbody x)) = 19 + int (ttime (adv mass ps ?r (p, s)))" using tm by simp
  have t2: "int (ttime (adv mass ps ?r (p, s))) \<le> 6 * int (ct (Suc i)) - 6 * int p + 3"
    using tmb pc by (simp add: of_nat_diff)
  have P0: "sphi x = 40 * int q - 40 * int p + 40" by (simp add: x sphi_def r(1))
  have M0: "smu e x = e - i + 1" by (simp add: x smu_def r(1))
  have i3: "int (3::nat) = 3" by simp
  show ?thesis
  proof (cases "dy_shell L T wt i")
    case True
    have v: "tval (sbody x) = (i, ct (Suc i), wt (Suc i), Some i)"
      using True hit_sh by (simp add: sbody_def x c deficit_tab del: mult_Suc_right)
    have "SI a e (tval (sbody x))" unfolding v SI_def using pk(3,4) r(2) True ql by simp
    moreover have "sphi (tval (sbody x)) = 40 * int q - 40 * int (ct (Suc i))" by (simp add: v sphi_def)
    then have "int (ttime (sbody x)) + int 3 + sphi (tval (sbody x)) \<le> sphi x" using t1 t2 P0 pc i3 by linarith
    moreover have "smu e (tval (sbody x)) = e - i" by (simp add: v smu_def)
    ultimately show ?thesis using M0 by simp
  next
    case False
    have v: "tval (sbody x) = (Suc i, ct (Suc i), wt (Suc i), None)"
      using False hit_sh by (simp add: sbody_def x c deficit_tab del: mult_Suc_right)
    have grow: "wt i < wt (Suc i)" using False pk(2) by (simp add: dy_shell_def)
    have adv1: "p < ct (Suc i)" using grow_ct[OF grow] pk(1) by simp
    have "SI a e (tval (sbody x))" unfolding v SI_def using pk(3,4) r(2) False ql
      by (simp add: less_Suc_eq)
    moreover have "sphi (tval (sbody x)) = 40 * int q - 40 * int (ct (Suc i)) + 40" by (simp add: v sphi_def)
    then have "int (ttime (sbody x)) + int 3 + sphi (tval (sbody x)) \<le> sphi x" using t1 t2 P0 adv1 i3 by linarith
    moreover have "smu e (tval (sbody x)) = e - Suc i + 1" by (simp add: v smu_def)
    ultimately show ?thesis using M0 r(2) by simp
  qed
qed


lemma spass_spec:
  assumes ae: "a \<le> e"
  defines "x0 \<equiv> (a, ct a, wt a, None)"
  shows "snd (snd (snd (tval (spass e x0)))) = List.find (dy_shell L T wt) [a..<e]"
    "ttime (spass e x0) \<le> 40 * q + 43"
proof -
  define \<Phi> where "\<Phi> = sphi"
  define \<mu> where "\<mu> = smu e"
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  have body: "SI a e (tval (sbody x)) \<and> \<mu> (tval (sbody x)) < \<mu> x \<and>
      int (ttime (sbody x)) + int 3 + \<Phi> (tval (sbody x)) \<le> \<Phi> x" if I: "SI a e x" and live: "?b x" for x
    unfolding \<Phi>_def \<mu>_def by (rule spass_body[OF that])
  have I0: "SI a e x0" using ae by (simp add: x0_def SI_def cnt_le)
  note W = twhile_rule[where P = "SI a e" and b = ?b and f = sbody and \<mu> = \<mu> and c = 3 and \<Phi> = \<Phi>, OF I0 body]
  obtain i p s res where ex: "tval (spass e x0) = (i, p, s, res)" by (metis prod.exhaust)
  have Ie: "SI a e (i, p, s, res)" and stop: "\<not> (res = None \<and> i < e)" using W(1,2) ex by (simp_all add: spass_def)
  show "snd (snd (snd (tval (spass e x0)))) = List.find (dy_shell L T wt) [a..<e]"
  proof (cases res)
    case None
    then have "i = e" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> dy_shell L T wt j" using Ie stop by (simp_all add: SI_def)
    then show ?thesis using ex None by (simp add: find_upt_none)
  next
    case (Some j)
    have "j = i" "a \<le> i" "i < e" "dy_shell L T wt i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> dy_shell L T wt j"
      using Ie Some by (simp_all add: SI_def)
    then show ?thesis using ex Some by (simp add: find_upt_first)
  qed
  have "int (ttime (spass e x0)) + \<Phi> (tval (spass e x0)) \<le> \<Phi> x0 + 3" using W(3) by (simp add: spass_def)
  moreover have "0 \<le> \<Phi> (tval (spass e x0))" using Ie ex by (simp add: \<Phi>_def sphi_def SI_def)
  moreover have "\<Phi> x0 \<le> 40 * int q + 40" by (simp add: \<Phi>_def sphi_def x0_def)
  ultimately show "ttime (spass e x0) \<le> 40 * q + 43" by linarith
qed

subsection \<open>The block choice and the answer\<close>

definition rchoose :: "band_choice option tick" where
  "rchoose = do {
     c0 \<leftarrow> adv mass ps 0 (0, 0);
     b \<leftarrow> bpass (0, fst c0, snd c0, None);
     (case snd (snd (snd b)) of None \<Rightarrow> tret None
      | Some (k, s1) \<Rightarrow> do {
          heavy \<leftarrow> step 4 ((T+7) div 8 \<le> s1);
          if heavy then tret (Some (Heavy_Block k)) else do {
            a \<leftarrow> step 4 (4*G*k + G);
            ra \<leftarrow> step 4 (D * a div S);
            ca \<leftarrow> adv mass ps ra (0, 0);
            e \<leftarrow> step 4 (4*G*k + 3*G);
            sp \<leftarrow> spass e (a, fst ca, snd ca, None);
            tret (map_option (Light_Cut k) (snd (snd (snd sp)))) } }) }"

theorem rchoose_spec:
  "tval rchoose = choose_band L T G (\<lambda>i. wt i) n" "ttime rchoose \<le> 92 * q + 108"
proof -
  have r0: "D * 0 div S = 0" by simp
  have c0: "tval (adv mass ps 0 (0, 0)) = (ct 0, wt 0)" using adv0(1)[of mass ps 0] by simp
  have t0: "ttime (adv mass ps 0 (0, 0)) \<le> 6 * q + 3" using adv0(2)[of mass ps 0] cnt_le[of ps 0] by linarith
  note B = bpass_spec
  let ?x0 = "(0::nat, ct 0, wt 0, None :: (nat \<times> nat) option)"
  have ch: "choose_band L T G (\<lambda>i. wt i) n = Option.bind (List.find (\<lambda>k. bf k) [0..<n])
     (\<lambda>k. if (T+7) div 8 \<le> wt (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (band_cut_test L T G (\<lambda>i. wt i)) [4*G*k+G..<4*G*k+3*G]))"
    unfolding choose_band_def ..
  have "tval rchoose = choose_band L T G (\<lambda>i. wt i) n \<and> ttime rchoose \<le> 92 * q + 108"
  proof (cases "snd (snd (snd (tval (bpass ?x0))))")
    case None
    have f: "List.find (\<lambda>k. bf k) [0..<n] = None" using B(1) None by simp
    have "tval rchoose = None" "ttime rchoose = ttime (adv mass ps 0 (0, 0)) + ttime (bpass ?x0)"
      using None by (simp_all add: rchoose_def c0)
    then show ?thesis using f ch t0 B(2) by simp
  next
    case (Some ks)
    obtain k s1 where ks: "ks = (k, s1)" by (cases ks)
    have f: "List.find (\<lambda>k. bf k) [0..<n] = Some k" and s1: "s1 = wt (4*G*Suc k)" using B(1) Some ks by simp_all
    have bk: "bf k" using f by (auto simp: find_Some_iff)
    show ?thesis
    proof (cases "(T+7) div 8 \<le> s1")
      case True
      have "tval rchoose = Some (Heavy_Block k)" "ttime rchoose = ttime (adv mass ps 0 (0, 0)) + ttime (bpass ?x0) + 4"
        using Some ks True by (simp_all add: rchoose_def c0)
      then show ?thesis using f ch t0 B(2) True s1 by simp
    next
      case False
      have light: "dy_block L T G (\<lambda>i. wt i) k" using bk False s1 by simp
      let ?a = "4*G*k + G" and ?e = "4*G*k + 3*G"
      have ca: "tval (adv mass ps (D * ?a div S) (0, 0)) = (ct ?a, wt ?a)" using adv0(1)[of mass ps "D * ?a div S"] by simp
      have ta: "ttime (adv mass ps (D * ?a div S) (0, 0)) \<le> 6 * q + 3"
        using adv0(2)[of mass ps "D * ?a div S"] cnt_le[of ps "D * ?a div S"] by linarith
      note SP = spass_spec[of ?a ?e]
      have ae: "?a \<le> ?e" by simp
      have same: "List.find (band_cut_test L T G (\<lambda>i. wt i)) [?a..<?e] = List.find (dy_shell L T (\<lambda>i. wt i)) [?a..<?e]"
      proof (rule find_cong)
        fix i assume "i \<in> set [?a..<?e]"
        then have i: "?a \<le> i" "i < ?e" by simp_all
        show "band_cut_test L T G (\<lambda>i. wt i) i = dy_shell L T (\<lambda>i. wt i) i"
          by (rule light_block_cut[OF _ light i]) (rule wt_mono)
      qed simp
      have v: "tval rchoose = map_option (Light_Cut k) (snd (snd (snd (tval (spass ?e (?a, ct ?a, wt ?a, None))))))"
        using Some ks False by (simp add: rchoose_def c0 ca)
      have tm: "ttime rchoose = ttime (adv mass ps 0 (0, 0)) + ttime (bpass ?x0) + 16
          + ttime (adv mass ps (D * ?a div S) (0, 0)) + ttime (spass ?e (?a, ct ?a, wt ?a, None))"
        using Some ks False by (simp add: rchoose_def c0 ca)
      have "tval rchoose = choose_band L T G (\<lambda>i. wt i) n" using v SP(1)[OF ae] same ch f False s1 by simp
      moreover have "ttime rchoose \<le> 92 * q + 108" using tm t0 B(2) ta SP(2)[OF ae] by linarith
      ultimately show ?thesis by blast
    qed
  qed
  then show "tval rchoose = choose_band L T G (\<lambda>i. wt i) n" "ttime rchoose \<le> 92 * q + 108" by blast+
qed

text \<open>The answer of a side, with its stopping key: a light answer's sets end at the cursor
  positions of their radii.\<close>

definition rread :: "int option \<Rightarrow> rside tick" where
  "rread inc = do {
     z \<leftarrow> rchoose;
     (case z of None \<Rightarrow> tret RMore
      | Some z \<Rightarrow> do {
          e \<leftarrow> step 6 (D * (4*G*Suc (block_of z)) div S);
          cut \<leftarrow> step 3 (inc_le inc (int e));
          if cut then tret RMore else
          (case z of Heavy_Block k \<Rightarrow> tret RHeavy
           | Light_Cut k i \<Rightarrow> do {
               ri \<leftarrow> step 4 (D * i div S);
               a \<leftarrow> adv mass ps ri (0, 0);
               ri1 \<leftarrow> step 4 (D * Suc i div S);
               b \<leftarrow> adv mass ps ri1 (0, 0);
               lo \<leftarrow> (if w \<le> ri then do { rl \<leftarrow> step 1 (ri - w); adv mass ps rl (0, 0) } else tret (0, 0));
               rh \<leftarrow> step 1 (ri + w);
               hi \<leftarrow> adv mass ps rh (0, 0);
               step 4 (RLight (fst a) (fst b) (fst lo) (fst hi)) }) }) }"

theorem rread_spec:
  "rabs ps (tval (rread inc)) = read_band mass L G n (\<lambda>i. D * i div S) w T ps inc"
  "ttime (rread inc) \<le> 116 * q + 143"
proof -
  have rb: "read_band mass L G n (\<lambda>i. D * i div S) w T ps inc = (case choose_band L T G (\<lambda>i. wt i) n of
      None \<Rightarrow> Side_More
    | Some z \<Rightarrow> if inc_le inc (int (D * block_end G z div S)) then Side_More else
        (case z of Heavy_Block k \<Rightarrow> Side_Heavy
         | Light_Cut k i \<Rightarrow> Side_Light (prefix_ball ps (D * i div S)) (prefix_ball ps (D * Suc i div S))
             (prefix_band ps (D * i div S) w)))"
    unfolding read_band_def ..
  have adv_t: "ttime (adv mass ps r (0, 0)) \<le> 6 * q + 3" for r
    using adv0(2)[of mass ps r] cnt_le[of ps r] by linarith
  note C = rchoose_spec
  have "rabs ps (tval (rread inc)) = read_band mass L G n (\<lambda>i. D * i div S) w T ps inc \<and>
      ttime (rread inc) \<le> 116 * q + 143"
  proof (cases "tval rchoose")
    case None
    have "tval (rread inc) = RMore" "ttime (rread inc) = ttime rchoose" using None by (simp_all add: rread_def)
    then show ?thesis using None C rb by (simp add: rabs_def)
  next
    case (Some z)
    have be: "block_end G z = 4*G*Suc (block_of z)" by (simp add: block_end_def)
    show ?thesis
    proof (cases "inc_le inc (int (D * (4*G*Suc (block_of z)) div S))")
      case True
      have "tval (rread inc) = RMore" "ttime (rread inc) = ttime rchoose + 9"
        using Some True by (simp_all add: rread_def del: mult_Suc_right)
      then show ?thesis using Some C rb True be by (simp add: rabs_def del: mult_Suc_right)
    next
      case cut: False
      show ?thesis
      proof (cases z)
        case (Heavy_Block k)
        have "tval (rread inc) = RHeavy" "ttime (rread inc) = ttime rchoose + 9"
          using Some cut Heavy_Block by (simp_all add: rread_def del: mult_Suc_right)
        then show ?thesis using Some C rb cut be Heavy_Block by (simp add: rabs_def del: mult_Suc_right)
      next
        case (Light_Cut k i)
        let ?ri = "D * i div S" and ?ri1 = "D * Suc i div S"
        let ?lo = "if w \<le> ?ri then do { rl \<leftarrow> step 1 (?ri - w); adv mass ps rl (0, 0) } else tret (0, 0)"
        have lo: "fst (tval ?lo) = (if w \<le> ?ri then cnt ps (?ri - w) else 0)" "ttime ?lo \<le> 6 * q + 4"
          using adv0(1)[of mass ps "?ri - w"] adv_t[of "?ri - w"] by simp_all
        have v: "tval (rread inc) = RLight (cnt ps ?ri) (cnt ps ?ri1) (fst (tval ?lo)) (cnt ps (?ri + w))"
          using Some cut Light_Cut by (simp add: rread_def adv0(1) del: mult_Suc_right)
        have tm: "ttime (rread inc) = ttime rchoose + 9 + 4 + ttime (adv mass ps ?ri (0, 0)) + 4
            + ttime (adv mass ps ?ri1 (0, 0)) + ttime ?lo + 1 + ttime (adv mass ps (?ri + w) (0, 0)) + 4"
          using Some cut Light_Cut by (simp add: rread_def adv0(1) del: mult_Suc_right)
        have band: "prefix_band ps ?ri w = set (map snd (take (cnt ps (?ri + w)) ps)) -
            set (map snd (take (fst (tval ?lo)) ps))"
          unfolding prefix_band_def prefix_ball_cnt lo(1) by simp
        have "rabs ps (tval (rread inc)) = read_band mass L G n (\<lambda>i. D * i div S) w T ps inc"
          using Some C(1) rb cut be Light_Cut band by (simp add: v rabs_def prefix_ball_cnt del: mult_Suc_right)
        moreover have "ttime (rread inc) \<le> 116 * q + 143"
          using tm C(2) adv_t[of ?ri] adv_t[of ?ri1] lo(2) adv_t[of "?ri + w"] by linarith
        ultimately show ?thesis by blast
      qed
    qed
  qed
  then show "rabs ps (tval (rread inc)) = read_band mass L G n (\<lambda>i. D * i div S) w T ps inc"
    "ttime (rread inc) \<le> 116 * q + 143" by blast+
qed

end

end
