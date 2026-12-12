section \<open>The band split on settled traces\<close>
theory Band_Split
  imports Band_Execution Band_Block_Bound "Mikan_Staged.Queue_Traces"
begin

text \<open>
  The split is the companion local split with one change: a cut must pass the block test of
  \<open>Band_Block_Bound\<close>. A search runs once per center and direction and returns the settled
  distance records up to radius \<open>2D\<close>. Every ball, its mass and the band around a cut are
  prefixes of that list.

  For the outer merge each cut needs a height that rises along every edge by at most its
  positive cost. The clipped search distance has this property. A core is the part of the
  remainder at or below its level, the rest lies above, and the band is a window of the
  height around the level. Inward searches use the negated distance, so their cores are on
  the high side.
\<close>

subsection \<open>Heights from settled traces\<close>

context settled_balls
begin

definition cdist :: "nat \<Rightarrow> nat" where
  "cdist v = (LEAST r. r = Suc (2*D) \<or> v \<in> ball r)"

lemma cdist_le: "cdist v \<le> Suc (2*D)"
  unfolding cdist_def by (rule Least_le) simp

lemma cdist_least: "v \<in> ball r \<Longrightarrow> cdist v \<le> r"
  unfolding cdist_def by (rule Least_le) simp

lemma cdist_member: "cdist v \<le> 2*D \<Longrightarrow> v \<in> ball (cdist v)"
proof -
  assume le: "cdist v \<le> 2*D"
  have "cdist v = Suc (2*D) \<or> v \<in> ball (cdist v)"
    unfolding cdist_def by (rule LeastI[of _ "Suc (2*D)"]) simp
  then show ?thesis using le by simp
qed

lemma cdist_ball: assumes r: "r \<le> 2*D" and v: "v \<in> U" shows "v \<in> ball r \<longleftrightarrow> cdist v \<le> r"
proof
  assume "v \<in> ball r" then show "cdist v \<le> r" by (rule cdist_least)
next
  assume le: "cdist v \<le> r"
  have "v \<in> ball (cdist v)" by (rule cdist_member) (use le r in linarith)
  then show "v \<in> ball r" using ball_mono[OF le] by blast
qed

lemma edge_radius:
  assumes e: "(u,v) \<in> E" "u \<in> U" "v \<in> U"
  shows "walk_radius E c U u (nat (c u v)) v"
  unfolding walk_radius_def using e by (intro exI[of _ "[u,v]"]) (simp add: walk_def)

lemma cdist_edge:
  assumes e: "(u,v) \<in> E" "u \<in> U" "v \<in> U"
  shows "if outward then cdist v \<le> cdist u + nat (c u v) else cdist u \<le> cdist v + nat (c u v)"
proof -
  interpret D: directed_balls "walk_radius E c U" by (rule walk_radius_directed)
  have step: "walk_radius E c U u (nat (c u v)) v" by (rule edge_radius[OF e])
  show ?thesis
  proof (cases outward)
    case True
    show ?thesis
    proof (cases "cdist u \<le> 2*D")
      case False then show ?thesis using cdist_le[of v] True by simp
    next
      case near: True
      have "walk_radius E c U s (cdist u) u" using cdist_member[OF near] True by (simp add: oriented_ball_def)
      then have "walk_radius E c U s (cdist u + nat (c u v)) v" by (rule D.compose[OF _ step])
      then have far: "v \<in> ball (cdist u + nat (c u v))" using True e(3) by (simp add: oriented_ball_def)
      show ?thesis using cdist_least[OF far] True by simp
    qed
  next
    case False
    show ?thesis
    proof (cases "cdist v \<le> 2*D")
      case far: False then show ?thesis using cdist_le[of u] False by simp
    next
      case near: True
      have "walk_radius E c U v (cdist v) s" using cdist_member[OF near] False by (simp add: oriented_ball_def)
      then have "walk_radius E c U u (nat (c u v) + cdist v) s" by (rule D.compose[OF step])
      then have "u \<in> ball (cdist v + nat (c u v))" using False e(2) by (simp add: oriented_ball_def add.commute)
      then show ?thesis using cdist_least False by simp
    qed
  qed
qed

definition height :: "nat \<Rightarrow> int" where
  "height v = (if outward then int (cdist v) else - int (cdist v))"

definition level :: "nat \<Rightarrow> int" where
  "level r = (if outward then int r else - int r - 1)"

lemma height_rises: "rises E c U height"
  unfolding rises_def height_def using cdist_edge by fastforce

lemma ball_sub: "ball r \<subseteq> U" by (auto simp: oriented_ball_def)

lemma core_level:
  assumes r: "r \<le> 2*D"
  shows "ball r = (if outward then {v\<in>U. height v \<le> level r} else {v\<in>U. level r < height v})"
    "U - ball r = (if outward then {v\<in>U. level r < height v} else {v\<in>U. height v \<le> level r})"
  unfolding height_def level_def using cdist_ball[OF r] ball_sub[of r] by (cases outward; auto)+

lemma band_level:
  assumes r: "r + w \<le> 2*D"
  shows "ball (r+w) - (if w \<le> r then ball (r-w) else {}) = band w height (level r) U"
proof -
  have a: "v \<in> ball (r+w) \<longleftrightarrow> cdist v \<le> r+w" if "v \<in> U" for v using cdist_ball[OF r that] .
  have b: "v \<in> ball (r-w) \<longleftrightarrow> cdist v \<le> r-w" if "v \<in> U" for v using cdist_ball[of "r-w" v] r that by simp
  show ?thesis unfolding band_def height_def level_def using a b ball_sub[of "r+w"] ball_sub[of "r-w"]
    by (cases outward; cases "w \<le> r"; auto)
qed

end

subsection \<open>Prefixes of a trace\<close>

definition prefix_ball :: "helem list \<Rightarrow> nat \<Rightarrow> nat set" where
  "prefix_ball ps r = set (map snd (upto (int r) ps))"

definition prefix_weight :: "nat list \<Rightarrow> helem list \<Rightarrow> nat \<Rightarrow> nat" where
  "prefix_weight mass ps r = vol_pts mass (upto (int r) ps)"

definition prefix_band :: "helem list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "prefix_band ps r w = prefix_ball ps (r+w) - (if w \<le> r then prefix_ball ps (r-w) else {})"

lemma prefix_weight_mono: "r \<le> r' \<Longrightarrow> prefix_weight mass ps r \<le> prefix_weight mass ps r'"
  unfolding prefix_weight_def by (rule vol_upto_mono) simp

context settled_balls
begin

lemma prefix_facts:
  assumes "r \<le> 2*D"
  shows "prefix_ball pts r = ball r" "prefix_weight mass pts r = vol (ball r)"
  using prefix[OF assms] prefix_mass[OF assms] by (simp_all add: prefix_ball_def prefix_weight_def)

lemma prefix_band_level:
  assumes "r + w \<le> 2*D"
  shows "prefix_band pts r w = band w height (level r) U"
proof -
  have "prefix_ball pts (r-w) = ball (r-w)" by (rule prefix_facts(1)) (use assms in linarith)
  then show ?thesis using band_level[OF assms] prefix_facts(1)[OF assms]
    by (cases "w \<le> r") (simp_all add: prefix_band_def)
qed

end

subsection \<open>Parameters\<close>

lemma div_sum_le: "(a::nat) div k + b div k \<le> (a + b) div k"
proof (cases "k = 0")
  case False
  have x: "a div k * k \<le> a" "b div k * k \<le> b"
    using div_mult_mod_eq[of a k] div_mult_mod_eq[of b k] by linarith+
  have "(a div k + b div k) * k \<le> a + b" unfolding add_mult_distrib by (rule add_mono[OF x])
  then show ?thesis using False by (simp add: less_eq_div_iff_mult_less_eq)
qed simp

lemma round_cap:
  assumes k: "0 < k" and D: "D = d div 64"
  shows "2*d \<le> Suc (128*k) * Suc (D div k)"
proof -
  define q where "q = k * Suc (D div k)"
  have e: "D div k * k + D mod k = D" by (rule div_mult_mod_eq)
  have m: "D mod k < k" using k by simp
  have qe: "q = D div k * k + k" by (simp add: q_def algebra_simps)
  have dq: "D < q" using e m qe by linarith
  have e2: "d div 64 * 64 + d mod 64 = d" by (rule div_mult_mod_eq)
  have m2: "d mod 64 < 64" by simp
  have dd: "d < 64*D + 64" using e2 m2 D by linarith
  have big: "Suc (128*k) * Suc (D div k) = 128 * q + Suc (D div k)" by (simp add: q_def algebra_simps)
  show ?thesis unfolding big using dq dd by linarith
qed

datatype 'v band_trial = Band_Heavy | Band_Cut bool "'v set" "'v set" "'v set"

fun local_of :: "'v band_trial \<Rightarrow> 'v local_trial" where
  "local_of Band_Heavy = Heavy_Directions"
| "local_of (Band_Cut out A B N) = Light_Direction out A B"

locale band_divider = trace_divider V mass L E c D d pts
  for V :: "nat set" and mass L E c D d pts +
  fixes b :: nat
  assumes b_pos: "1 \<le> b" and L_band: "L = (2^b)^8" and D_scale: "D = d div 64"
begin

definition bG :: nat where "bG = 16*(2^b)^2"
definition bN :: nat where "bN = band_blocks L bG b (7*b)"
definition bS :: nat where "bS = 4*bG*bN"
definition bH :: nat where "bH = (384*L + bG - 1) div bG"
definition hS :: nat where "hS = 4*bG*bH"
definition lrad :: "nat \<Rightarrow> nat" where "lrad i = D*i div bS"
definition hvrad :: "nat \<Rightarrow> nat" where "hvrad i = D*(hS+i) div hS"
definition lw :: nat where "lw = D div (4*bN)"
definition hw :: nat where "hw = D div (4*bH)"
abbreviation "lt \<equiv> Suc (D div bS)"
abbreviation "ht \<equiv> Suc (D div hS)"

lemma params_pos: "0 < bG" "0 < bN" "0 < bS" "0 < bH" "0 < hS" "0 < L"
proof -
  show g: "0 < bG" by (simp add: bG_def)
  show n: "0 < bN" by (simp add: bN_def band_blocks_def)
  show "0 < bS" using g n by (simp add: bS_def)
  show l: "0 < L" using G.L_pos by simp
  have "bG \<le> 384*L + bG - 1" using l by simp
  then show h: "0 < bH" using g unfolding bH_def by (simp add: div_greater_zero_iff)
  show "0 < hS" using g h by (simp add: hS_def)
qed

lemma heavy_blocks: "384*L \<le> bG*bH"
proof -
  let ?a = "384*L + bG - 1"
  have e: "?a div bG * bG + ?a mod bG = ?a" by (rule div_mult_mod_eq)
  have m: "?a mod bG < bG" using params_pos(1) by simp
  have g: "1 \<le> bG" using params_pos(1) by simp
  have "384*L \<le> ?a div bG * bG" using e m g by linarith
  then show ?thesis by (simp only: bH_def mult.commute)
qed

lemma jump: "2^b * (12*L) \<le> 2^(7*b) * bG"
  by (rule band_parameter_bounds(1)[OF refl L_band bG_def refl])

lemma lrad_mono: "i \<le> j \<Longrightarrow> lrad i \<le> lrad j"
  unfolding lrad_def by (intro div_le_mono mult_le_mono2)

lemma lrad_top: "lrad bS = D" using params_pos(3) by (simp add: lrad_def)

lemma lrad_le: "i \<le> bS \<Longrightarrow> lrad i \<le> D" using lrad_mono[of i bS] lrad_top by simp

lemma lrad_step: "lrad i + D div bS \<le> lrad (Suc i)"
  using div_sum_le[of "D*i" bS D] by (simp add: lrad_def algebra_simps)

lemma lw_eq: "lw = D*bG div bS"
  using params_pos(1) by (simp add: lw_def bS_def mult.assoc)

lemma lrad_band: "lrad i + lw \<le> lrad (i + bG)"
  using div_sum_le[of "D*i" bS "D*bG"] by (simp add: lrad_def lw_eq algebra_simps)

lemma hvrad_mono: "i \<le> j \<Longrightarrow> hvrad i \<le> hvrad j"
  unfolding hvrad_def by (intro div_le_mono mult_le_mono2) simp

lemma hvrad_low: "D \<le> hvrad i"
proof -
  have "D*hS div hS \<le> D*(hS+i) div hS" by (intro div_le_mono mult_le_mono2) simp
  then show ?thesis using params_pos(5) by (simp add: hvrad_def)
qed

lemma hvrad_top: "hvrad hS = 2*D"
proof -
  have "D*(hS+hS) = (2*D)*hS" by (simp add: algebra_simps)
  then show ?thesis using params_pos(5) by (simp only: hvrad_def) simp
qed

lemma hvrad_le: "i \<le> hS \<Longrightarrow> hvrad i \<le> 2*D" using hvrad_mono[of i hS] hvrad_top by simp

lemma hvrad_step: "hvrad i + D div hS \<le> hvrad (Suc i)"
  using div_sum_le[of "D*(hS+i)" hS D] by (simp add: hvrad_def algebra_simps)

lemma hw_eq: "hw = D*bG div hS"
  using params_pos(1) by (simp add: hw_def hS_def mult.assoc)

lemma hvrad_band: "hvrad i + hw \<le> hvrad (i + bG)"
  using div_sum_le[of "D*(hS+i)" hS "D*bG"] by (simp add: hvrad_def hw_eq algebra_simps)

lemma caps:
  "2*d \<le> Suc (128*bS) * lt" "2*d \<le> Suc (512*bN) * Suc lw"
  "2*d \<le> Suc (128*hS) * ht" "2*d \<le> Suc (512*bH) * Suc hw"
proof -
  show "2*d \<le> Suc (128*bS) * lt" by (rule round_cap[OF params_pos(3) D_scale])
  show "2*d \<le> Suc (128*hS) * ht" by (rule round_cap[OF params_pos(5) D_scale])
  have "0 < 4*bN" "0 < 4*bH" using params_pos by simp_all
  from round_cap[OF this(1) D_scale] round_cap[OF this(2) D_scale]
  show "2*d \<le> Suc (512*bN) * Suc lw" "2*d \<le> Suc (512*bH) * Suc hw" by (simp_all add: lw_def hw_def)
qed

subsection \<open>The light trial\<close>

definition light_pick :: "nat \<Rightarrow> helem list \<Rightarrow> nat option" where
  "light_pick T ps = (case choose_band L T bG (\<lambda>i. prefix_weight mass ps (lrad i)) bN of
     Some (Light_Cut k i) \<Rightarrow> Some i | _ \<Rightarrow> None)"

definition side_trial :: "nat \<Rightarrow> helem list \<Rightarrow> (nat set \<times> nat set \<times> nat set) option" where
  "side_trial T ps = map_option (\<lambda>i. (prefix_ball ps (lrad i), prefix_ball ps (lrad (Suc i)),
     prefix_band ps (lrad i) lw)) (light_pick T ps)"

lemma band_direction:
  assumes U: "U\<subseteq>P" "P\<subseteq>V" and s: "s\<in>U"
  shows "case side_trial (G.vol P) (pts out U s) of None \<Rightarrow> G.vol P\<le>8*G.vol (ball P s out)
    | Some (A,B,N) \<Rightarrow> s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>U \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c lt U B (U-A) else padded_split E c lt U (U-A) B) \<and>
      (\<exists>h r. rises E c U h \<and> (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>U. r < h v} \<and> U - A = {v\<in>U. h v \<le> r}) \<and> N = band lw h r U)"
proof -
  have UV: "U\<subseteq>V" using U by blast
  interpret S: settled_balls E c U s out D mass "pts out U s" by (rule traces[OF UV s])
  let ?T = "G.vol P"
  let ?s = "\<lambda>i. prefix_weight mass (pts out U s) (lrad i)"
  have vol_eq: "S.vol A = G.vol A" for A by (simp add: G.vol_def)
  have sv: "?s i = G.vol (S.ball (lrad i))" if "i \<le> bS" for i
    using S.prefix_facts(2)[of "lrad i"] lrad_le[OF that] by (simp add: vol_eq)
  have mono: "?s i \<le> ?s (Suc i)" for i by (rule prefix_weight_mono[OF lrad_mono]) simp
  have mono': "?s i \<le> ?s j" if "i \<le> j" for i j using lift_Suc_mono_le[of ?s, OF mono that] .
  have pos: "0 < ?s 0" using sv[of 0] S.center_mass[of "lrad 0"] by (simp add: vol_eq)
  have T: "?T \<le> 2^L" using G.vol_mono[OF U(2) subset_refl] G.mass_U by (simp add: G.vol_def)
  have b: "0 < b" using b_pos by simp
  obtain z where ch: "choose_band L ?T bG ?s bN = Some z" and zc: "case z of
      Heavy_Block k \<Rightarrow> k<bN \<and> (?T+7) div 8 \<le> ?s (4*bG*Suc k)
    | Light_Cut k i \<Rightarrow> k<bN \<and> ?s (4*bG*Suc k) < (?T+7) div 8 \<and>
        4*bG*k+bG \<le> i \<and> i < 4*bG*k+3*bG \<and> band_cut_test L ?T bG ?s i"
    using choose_band_total[OF params_pos(6) params_pos(1) b T pos mono jump] unfolding bN_def[symmetric]
    by blast
  have end_le: "4*bG*Suc k \<le> bS" if "k < bN" for k unfolding bS_def by (rule mult_le_mono2) (use that in simp)
  show ?thesis
  proof (cases z)
    case (Heavy_Block k)
    have k: "k < bN" "(?T+7) div 8 \<le> ?s (4*bG*Suc k)" using zc by (simp_all add: Heavy_Block)
    have none: "side_trial ?T (pts out U s) = None" using ch by (simp add: side_trial_def light_pick_def Heavy_Block)
    have "?s (4*bG*Suc k) = G.vol (S.ball (lrad (4*bG*Suc k)))" by (rule sv[OF end_le[OF k(1)]])
    also have "\<dots> \<le> G.vol (S.ball D)"
      by (rule G.vol_mono[OF S.ball_mono[OF lrad_le[OF end_le[OF k(1)]]]]) (use S.ball_sub UV in blast)
    also have "\<dots> \<le> G.vol (ball P s out)"
      by (rule G.vol_mono[OF oriented_ball_subgraph[OF U(1)]]) (use U in \<open>auto simp: oriented_ball_def\<close>)
    finally have "(?T+7) div 8 \<le> G.vol (ball P s out)" using k(2) by linarith
    then show ?thesis unfolding none by simp
  next
    case (Light_Cut k i)
    have k: "k<bN" "?s (4*bG*Suc k) < (?T+7) div 8" "4*bG*k+bG \<le> i" "i < 4*bG*k+3*bG"
      "band_cut_test L ?T bG ?s i" using zc by (simp_all add: Light_Cut)
    have some: "side_trial ?T (pts out U s) = Some (prefix_ball (pts out U s) (lrad i),
        prefix_ball (pts out U s) (lrad (Suc i)), prefix_band (pts out U s) (lrad i) lw)"
      using ch by (simp add: side_trial_def light_pick_def Light_Cut)
    have ib: "Suc i \<le> bS" "i + bG \<le> bS" "i \<le> 4*bG*Suc k" using k(1,4) end_le[OF k(1)] by simp_all
    have ri: "lrad i \<le> 2*D" "lrad (Suc i) \<le> 2*D" using lrad_le ib by (simp_all add: le_trans[OF lrad_le])
    have rw: "lrad i + lw \<le> 2*D" using lrad_band[of i] lrad_le[OF ib(2)] by linarith
    let ?A = "S.ball (lrad i)" and ?B = "S.ball (lrad (Suc i))"
    have AB: "prefix_ball (pts out U s) (lrad i) = ?A" "prefix_ball (pts out U s) (lrad (Suc i)) = ?B"
      using S.prefix_facts(1) ri by simp_all
    have center: "s\<in>?A" by (rule ball_contains_center[OF S.point(1)])
    have nest: "?A\<subseteq>?B" by (rule S.ball_mono[OF lrad_mono]) simp
    have small: "G.vol ?A < (?T+7) div 8"
      using sv[of i] mono'[OF ib(3)] k(2) ib(1) by simp
    have thin: "G.vol ?B-G.vol ?A\<le>fraction (G.vol ?A) (bits(?T div G.vol ?A)-1) (24*L)"
      using k(5) sv[OF ib(1)] sv[of i] ib(1) unfolding band_cut_test_def dy_shell_def deficit_def fraction_eq
      by simp
    have split: "if out then padded_split E c lt U ?B (U-?A) else padded_split E c lt U (U-?A) ?B"
    proof -
      have r: "lrad i \<le> lrad (Suc i)" "lrad i + lt \<le> Suc (lrad (Suc i))" using lrad_step[of i] by simp_all
      have eqs: "U \<inter> S.ball (lrad i) = ?A" "U \<inter> S.ball (lrad (Suc i)) = ?B" using S.ball_sub by blast+
      show ?thesis using oriented_split[OF subset_refl[of U] r, where E=E and c=c and s=s and outward=out]
        by (simp only: eqs)
    qed
    have cut: "\<exists>h r. rises E c U h \<and> (if out then ?A = {v\<in>U. h v \<le> r} \<and> U - ?A = {v\<in>U. r < h v}
          else ?A = {v\<in>U. r < h v} \<and> U - ?A = {v\<in>U. h v \<le> r}) \<and>
          prefix_band (pts out U s) (lrad i) lw = band lw h r U"
      by (rule exI[of _ S.height], rule exI[of _ "S.level (lrad i)"])
        (use S.height_rises S.core_level[OF ri(1)] S.prefix_band_level[OF rw] in \<open>cases out; simp\<close>)
    show ?thesis unfolding some prod.case option.case AB
      using center nest S.ball_sub small thin split cut by blast
  qed
qed

text \<open>A trial at a center \<open>s\<close> of the two remaining sets returns a heavy verdict or an
  accepted cut of one side. The collector and the shape below accept every trial that keeps
  the promises of \<open>trial_ok\<close>. The executable trial (\<open>Band_Budget\<close>) reads both directions
  under doubling budgets; \<open>band_direction\<close> supplies its promises.\<close>

definition trial_ok :: "nat set \<Rightarrow> (nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial) \<Rightarrow> bool" where
  "trial_ok P tr \<longleftrightarrow> (\<forall>U W s. U\<subseteq>P \<longrightarrow> W\<subseteq>P \<longrightarrow> s\<in>U\<inter>W \<longrightarrow>
     (tr U W s = Band_Heavy \<longrightarrow> large_balls P s) \<and>
     (\<forall>out A B N. tr U W s = Band_Cut out A B N \<longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c lt U B (U-A) else padded_split E c lt W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> N = band lw h r (if out then U else W))))"

lemma trial_ok_cases:
  assumes ok: "trial_ok P tr" and U: "U\<subseteq>P" "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  shows "tr U W s = Band_Heavy \<Longrightarrow> large_balls P s"
    "tr U W s = Band_Cut out A B N \<Longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c lt U B (U-A) else padded_split E c lt W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> N = band lw h r (if out then U else W))"
proof -
  note all = ok[unfolded trial_ok_def, rule_format, OF U s]
  show "tr U W s = Band_Heavy \<Longrightarrow> large_balls P s" by (rule mp[OF conjunct1[OF all]])
  show "tr U W s = Band_Cut out A B N \<Longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c lt U B (U-A) else padded_split E c lt W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> N = band lw h r (if out then U else W))"
    by (rule conjunct2[OF all, rule_format])
qed

lemma band_collector:
  assumes P: "P\<subseteq>V" and ok: "trial_ok P tr"
  shows "local_division V ((!) mass) L P E c d lt (\<lambda>U W s. local_of (tr U W s)) (large_balls P)"
proof
  show "P\<subseteq>V" using P .
  show "1\<le>d" using diam by arith
  fix U W s assume U: "U\<subseteq>P" and W: "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  note cases = trial_ok_cases[OF ok U W s]
  show "local_of (tr U W s)=Heavy_Directions \<Longrightarrow> large_balls P s"
    using cases(1) by (cases "tr U W s") auto
  fix out A B
  assume "local_of (tr U W s)=Light_Direction out A B"
  then obtain N where t: "tr U W s = Band_Cut out A B N" by (cases "tr U W s") auto
  show "s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
    G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
    (if out then padded_split E c lt U B (U-A) else padded_split E c lt W (W-A) B)"
    using cases(2)[OF t] by blast
qed

end

subsection \<open>Collecting cores and bands\<close>

text \<open>The collector of the companion split keeps only the pads. This one keeps every core
  and band as well. Its pads agree with the companion collector, so the padded refinement and
  the potential bound carry over. Its cores and bands form a tree of cuts in the order the
  outer merge uses: on the outward side core, band, core, band, \<dots>, remainder; on the inward
  side the same in reverse.\<close>

datatype 'v band_cover = Band_Center 'v | Band_Side bool "('v set \<times> 'v set \<times> 'v set) list" "'v set"

fun join_cut :: "bool \<Rightarrow> 'v set \<times> 'v set \<times> 'v set \<Rightarrow> 'v band_cover \<Rightarrow> 'v band_cover" where
  "join_cut out x (Band_Side side xs R) = Band_Side side (if out = side then x#xs else xs) R"
| "join_cut out x (Band_Center s) = Band_Center s"

fun band_collect :: "('v set \<Rightarrow> nat) \<Rightarrow> 'v set \<Rightarrow> ('v set \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> 'v band_trial) \<Rightarrow>
    'v list \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> 'v band_cover option" where
  "band_collect volume P trial [] U W =
     (if 4*volume U\<le>3*volume P then Some (Band_Side True [] U)
      else if 4*volume W\<le>3*volume P then Some (Band_Side False [] W) else None)"
| "band_collect volume P trial (s#ss) U W =
     (if 4*volume U\<le>3*volume P then Some (Band_Side True [] U)
      else if 4*volume W\<le>3*volume P then Some (Band_Side False [] W)
      else if s\<notin>U\<inter>W then band_collect volume P trial ss U W else
      case trial U W s of Band_Heavy \<Rightarrow> Some (Band_Center s)
       | Band_Cut out A B N \<Rightarrow> map_option (join_cut out (A,B,N))
           (if out then band_collect volume P trial ss (U-A) W else band_collect volume P trial ss U (W-A)))"

fun side_kids :: "bool \<Rightarrow> ('v set \<times> 'v set \<times> 'v set) list \<Rightarrow> 'v set \<Rightarrow> 'v set list" where
  "side_kids True xs R = map (fst \<circ> snd) xs @ [R]"
| "side_kids False xs R = R # rev (map (fst \<circ> snd) xs)"

fun project_cover :: "'v band_cover \<Rightarrow> 'v local_cover" where
  "project_cover (Band_Center s) = Heavy_Center s"
| "project_cover (Band_Side side xs R) = Light_Cover side (side_kids side xs R)"

lemma project_join:
  "map_option project_cover (map_option (join_cut out (A,B,N)) r) = map_option (join_pad out B) (map_option project_cover r)"
proof (cases r)
  case (Some z) then show ?thesis by (cases z) (auto simp: comp_def)
qed simp

lemma band_collect_project:
  "map_option project_cover (band_collect volume P trial cs U W) =
     collect_pads volume P (\<lambda>U W s. local_of (trial U W s)) cs U W"
proof (induction cs arbitrary: U W)
  case Nil
  show ?case by simp
next
  case (Cons s ss)
  note e = collect_pads.simps[of volume P "\<lambda>U W s. local_of (trial U W s)" "s#ss" U W, unfolded list.case]
  show ?case
  proof (cases "trial U W s")
    case Band_Heavy
    show ?thesis unfolding e using Band_Heavy by (simp del: collect_pads.simps add: Cons.IH)
  next
    case (Band_Cut out A B N)
    have j: "map_option project_cover (map_option (join_cut out (A,B,N)) (band_collect volume P trial ss U' W')) =
        map_option (join_pad out B) (collect_pads volume P (\<lambda>U W s. local_of (trial U W s)) ss U' W')" for U' W'
      unfolding project_join Cons.IH ..
    show ?thesis unfolding e using Band_Cut j[of "U-A" W] j[of U "W-A"]
      by (cases out) (simp_all del: collect_pads.simps add: Cons.IH)
  qed
qed

fun side_pieces :: "bool \<Rightarrow> ('v set \<times> 'v set \<times> 'v set) list \<Rightarrow> 'v set \<Rightarrow> 'v set list" where
  "side_pieces out [] R = [R]"
| "side_pieces True (x#xs) R = fst x # snd (snd x) # side_pieces True xs R"
| "side_pieces False (x#xs) R = side_pieces False xs R @ [snd (snd x), fst x]"

fun side_outs :: "bool \<Rightarrow> ('v set \<times> 'v set \<times> 'v set) list \<Rightarrow> 'v set \<Rightarrow> (nat option \<times> 'v set) list" where
  "side_outs out [] R = [(Some 0, R)]"
| "side_outs True (x#xs) R = (Some 0, fst x) # (None, snd (snd x)) #
     map (\<lambda>(q,X). (map_option Suc q, X)) (side_outs True xs R)"
| "side_outs False (x#xs) R = side_outs False xs R @ [(None, snd (snd x)), (Some (Suc (length xs)), fst x)]"

lemma side_outs_pieces: "map snd (side_outs out xs R) = side_pieces out xs R"
  by (induction out xs R rule: side_outs.induct) (auto simp: comp_def case_prod_unfold)

lemma side_kids_length: "length (side_kids out xs R) = Suc (length xs)"
  by (cases out) auto

lemma side_outs_src:
  assumes "\<forall>x\<in>set xs. fst x \<subseteq> fst (snd x)" "(Some i, X) \<in> set (side_outs out xs R)"
  shows "i < length (side_kids out xs R) \<and> X \<subseteq> side_kids out xs R ! i"
using assms proof (induction out xs R arbitrary: i X rule: side_outs.induct)
  case (1 out R) then show ?case by (cases out) auto
next
  case (2 x xs R)
  have kids: "side_kids True (x#xs) R = fst (snd x) # side_kids True xs R" by simp
  show ?case
  proof (cases "(Some i, X) = (Some 0, fst x)")
    case True then show ?thesis using "2.prems"(1) by (simp add: kids)
  next
    case False
    have m: "(Some i, X) \<in> set (map (\<lambda>(q,X). (map_option Suc q, X)) (side_outs True xs R))"
      using "2.prems"(2) False by (simp only: side_outs.simps list.set insert_iff) (auto simp del: set_map)
    then obtain p where p: "p \<in> set (side_outs True xs R)" "(Some i, X) = (map_option Suc (fst p), snd p)"
      unfolding set_map image_iff split_def by blast
    obtain i' where i: "fst p = Some i'" "i = Suc i'" using p(2) by (cases "fst p") auto
    have pe: "p = (Some i', X)" using p(2) i(1) by (cases p) simp
    have "i' < length (side_kids True xs R) \<and> X \<subseteq> side_kids True xs R ! i'"
      by (rule "2.IH") (use "2.prems"(1) p(1) pe in auto)
    then show ?thesis by (simp add: kids i(2))
  qed
next
  case (3 x xs R)
  have kids: "side_kids False (x#xs) R = side_kids False xs R @ [fst (snd x)]" by simp
  have len: "length (side_kids False xs R) = Suc (length xs)" by (rule side_kids_length)
  show ?case
  proof (cases "(Some i, X) \<in> set (side_outs False xs R)")
    case True
    have "i < length (side_kids False xs R) \<and> X \<subseteq> side_kids False xs R ! i"
      by (rule "3.IH") (use "3.prems"(1) True in auto)
    then show ?thesis using len by (simp only: kids nth_append) simp
  next
    case False
    then have "i = Suc (length xs)" "X = fst x" using "3.prems"(2) by auto
    then show ?thesis using "3.prems"(1) len by (simp only: kids nth_append) simp
  qed
qed

lemma band_collect_tree:
  assumes run: "band_collect volume P trial cs U W = Some (Band_Side side xs R)"
    and sub: "U \<subseteq> P" "W \<subseteq> P"
    and cut: "\<And>U W s out A B N. U \<subseteq> P \<Longrightarrow> W \<subseteq> P \<Longrightarrow> s \<in> U \<inter> W \<Longrightarrow> trial U W s = Band_Cut out A B N \<Longrightarrow>
       A \<subseteq> B \<and> (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> N = band w h r (if out then U else W))"
  shows "(\<exists>tr. cut_ok E c tr \<and> verts tr = (if side then U else W) \<and> pieces w tr = side_pieces side xs R) \<and>
    (\<forall>x\<in>set xs. fst x \<subseteq> fst (snd x))"
using run sub proof (induction cs arbitrary: U W xs)
  case Nil
  then have "xs = [] \<and> R = (if side then U else W)" by (auto split: if_splits)
  then show ?case by (intro conjI exI[of _ "Leaf R"]) auto
next
  case (Cons s ss)
  note run = Cons.prems(1)
  show ?case
  proof (cases "4*volume U\<le>3*volume P \<or> 4*volume W\<le>3*volume P")
    case True
    then have "xs = [] \<and> R = (if side then U else W)" using run by (auto split: if_splits)
    then show ?thesis by (intro conjI exI[of _ "Leaf R"]) auto
  next
    case big: False
    show ?thesis
    proof (cases "s\<in>U\<inter>W")
      case False
      then have "band_collect volume P trial ss U W = Some (Band_Side side xs R)" using run big by simp
      then show ?thesis by (rule Cons.IH[OF _ Cons.prems(2,3)])
    next
      case su: True
      show ?thesis
      proof (cases "trial U W s")
        case Band_Heavy then show ?thesis using run big su by simp
      next
        case (Band_Cut out A B N)
        note cs = cut[OF Cons.prems(2,3) su Band_Cut]
        obtain h r where hr: "rises E c (if out then U else W) h"
          "if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
           else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}"
          "N = band w h r (if out then U else W)" using cs by blast
        have AB: "A \<subseteq> B" using cs by blast
        let ?rec = "if out then band_collect volume P trial ss (U-A) W else band_collect volume P trial ss U (W-A)"
        obtain r' where rec: "?rec = Some r'" and j: "join_cut out (A,B,N) r' = Band_Side side xs R"
          using run big su Band_Cut by (auto split: if_splits)
        obtain xs' where r': "r' = Band_Side side xs' R" and xs: "xs = (if out = side then (A,B,N)#xs' else xs')"
          using j by (cases r') auto
        show ?thesis
        proof (cases out)
          case True
          have rec1: "band_collect volume P trial ss (U-A) W = Some (Band_Side side xs' R)"
            using rec r' True by simp
          note ih = Cons.IH[OF rec1 _ Cons.prems(3)]
          have ihs: "(\<exists>tr. cut_ok E c tr \<and> verts tr = (if side then U-A else W) \<and> pieces w tr = side_pieces side xs' R)
              \<and> (\<forall>x\<in>set xs'. fst x \<subseteq> fst (snd x))" by (rule ih) (use Cons.prems(2) in blast)
          show ?thesis
          proof (cases side)
            case False then show ?thesis using ihs xs True by simp
          next
            case sd: True
            obtain tr' where tr': "cut_ok E c tr'" "verts tr' = U-A" "pieces w tr' = side_pieces True xs' R"
              using ihs sd by auto
            have parts: "A = {v\<in>U. h v \<le> r}" "U - A = {v\<in>U. r < h v}" "N = band w h r U" "rises E c U h"
              using hr True by auto
            have un: "A \<union> (U - A) = U" using parts(1) by blast
            have "cut_ok E c (Cut h r (Leaf A) tr')"
              using tr'(1,2) parts un by auto
            moreover have "verts (Cut h r (Leaf A) tr') = U" using tr'(2) un by simp
            moreover have "pieces w (Cut h r (Leaf A) tr') = side_pieces True xs R"
              using tr'(2,3) parts(3) un xs True sd by simp
            ultimately have ex: "\<exists>tr. cut_ok E c tr \<and> verts tr = U \<and> pieces w tr = side_pieces True xs R"
              by blast
            have nest: "\<forall>x\<in>set xs. fst x \<subseteq> fst (snd x)" using ihs AB xs True sd by auto
            show ?thesis using ex nest sd by simp
          qed
        next
          case False
          have rec1: "band_collect volume P trial ss U (W-A) = Some (Band_Side side xs' R)"
            using rec r' False by simp
          note ih = Cons.IH[OF rec1 Cons.prems(2)]
          have ihs: "(\<exists>tr. cut_ok E c tr \<and> verts tr = (if side then U else W-A) \<and> pieces w tr = side_pieces side xs' R)
              \<and> (\<forall>x\<in>set xs'. fst x \<subseteq> fst (snd x))" by (rule ih) (use Cons.prems(3) in blast)
          show ?thesis
          proof (cases side)
            case True then show ?thesis using ihs xs False by simp
          next
            case sd: False
            obtain tr' where tr': "cut_ok E c tr'" "verts tr' = W-A" "pieces w tr' = side_pieces False xs' R"
              using ihs sd by auto
            have parts: "A = {v\<in>W. r < h v}" "W - A = {v\<in>W. h v \<le> r}" "N = band w h r W" "rises E c W h"
              using hr False by auto
            have un: "(W - A) \<union> A = W" using parts(1) by blast
            have "cut_ok E c (Cut h r tr' (Leaf A))"
              using tr'(1,2) parts un by auto
            moreover have "verts (Cut h r tr' (Leaf A)) = W" using tr'(2) un by simp
            moreover have "pieces w (Cut h r tr' (Leaf A)) = side_pieces False xs R"
              using tr'(2,3) parts(3) un xs False sd by simp
            ultimately have ex: "\<exists>tr. cut_ok E c tr \<and> verts tr = W \<and> pieces w tr = side_pieces False xs R"
              by blast
            have nest: "\<forall>x\<in>set xs. fst x \<subseteq> fst (snd x)" using ihs AB xs False sd by auto
            show ?thesis using ex nest sd by simp
          qed
        qed
      qed
    qed
  qed
qed

lemma lt_mult_suc_div:
  assumes k: "0 < k" shows "(a::nat) < k * Suc (a div k)"
proof -
  have e: "a div k * k + a mod k = a" by (rule div_mult_mod_eq)
  have m: "a mod k < k" using k by simp
  have q: "k * Suc (a div k) = a div k * k + k" by (simp add: algebra_simps)
  show ?thesis unfolding q using e m by linarith
qed

lemma small_step:
  fixes f :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>j. f j \<le> f (Suc j)" and few: "f n - f 0 < n * Suc q"
  shows "\<exists>j<n. f (Suc j) - f j \<le> q"
proof (rule ccontr)
  assume "\<not> (\<exists>j<n. f (Suc j) - f j \<le> q)"
  then have big: "Suc q \<le> f (Suc j) - f j" if "j < n" for j using that by force
  have up: "f a \<le> f b" if "a \<le> b" for a b using lift_Suc_mono_le[of f, OF mono that] .
  have "m * Suc q \<le> f m - f 0" if "m \<le> n" for m using that
  proof (induction m)
    case (Suc m)
    have a: "m * Suc q \<le> f m - f 0" using Suc by simp
    have b: "Suc q \<le> f (Suc m) - f m" using big Suc.prems by simp
    have c: "f 0 \<le> f m" "f m \<le> f (Suc m)" using up[of 0 m] mono[of m] by simp_all
    show ?case using a b c by simp
  qed simp
  from this[of n] few show False by simp
qed

context band_divider
begin

subsection \<open>The heavy outcome\<close>

definition heavy_pick :: "nat \<Rightarrow> helem list \<Rightarrow> nat" where
  "heavy_pick T ps = (let s = (\<lambda>j. prefix_weight mass ps (hvrad j)) in
     case List.find (\<lambda>k. s (4*bG*Suc k) - s (4*bG*k) \<le> T div bH) [0..<bH] of None \<Rightarrow> 0
     | Some k \<Rightarrow> (case List.find (\<lambda>j. s (Suc j) - s j \<le> T div bH div (2*bG)) [4*bG*k+bG..<4*bG*k+3*bG] of
         None \<Rightarrow> 0 | Some j \<Rightarrow> j))"

lemma heavy_pick_found:
  assumes top: "prefix_weight mass ps (hvrad hS) \<le> T"
  shows "\<exists>k<bH. 4*bG*k+bG \<le> heavy_pick T ps \<and> heavy_pick T ps < 4*bG*k+3*bG \<and>
    prefix_weight mass ps (hvrad (Suc (heavy_pick T ps))) - prefix_weight mass ps (hvrad (heavy_pick T ps))
      \<le> T div bH div (2*bG) \<and>
    prefix_weight mass ps (hvrad (4*bG*Suc k)) - prefix_weight mass ps (hvrad (4*bG*k)) \<le> T div bH"
proof -
  let ?s = "\<lambda>j. prefix_weight mass ps (hvrad j)"
  have mono: "?s j \<le> ?s (Suc j)" for j by (rule prefix_weight_mono[OF hvrad_mono]) simp
  have up: "?s a \<le> ?s b" if "a \<le> b" for a b using lift_Suc_mono_le[of ?s, OF mono that] .
  have bh: "T < bH * Suc (T div bH)" by (rule lt_mult_suc_div[OF params_pos(4)])
  let ?f = "\<lambda>k. ?s (4*bG*k)"
  have fmono: "?f k \<le> ?f (Suc k)" for k by (rule up) simp
  have "?f bH - ?f 0 \<le> T" using top by (simp add: hS_def mult.assoc)
  then have "\<exists>k<bH. ?f (Suc k) - ?f k \<le> T div bH" using small_step[of ?f bH "T div bH", OF fmono] bh by simp
  then obtain k where fk: "List.find (\<lambda>k. ?s (4*bG*Suc k) - ?s (4*bG*k) \<le> T div bH) [0..<bH] = Some k"
    by (cases "List.find (\<lambda>k. ?s (4*bG*Suc k) - ?s (4*bG*k) \<le> T div bH) [0..<bH]") (auto simp: find_None_iff)
  have k: "k < bH" "?s (4*bG*Suc k) - ?s (4*bG*k) \<le> T div bH" using fk by (auto dest: find_Some_iff[THEN iffD1])
  let ?g = "\<lambda>j. ?s (4*bG*k+bG+j)"
  have gmono: "?g j \<le> ?g (Suc j)" for j by (rule up) simp
  have "?g (2*bG) - ?g 0 \<le> ?s (4*bG*Suc k) - ?s (4*bG*k)"
  proof -
    have "?s (4*bG*k) \<le> ?g 0" "?g (2*bG) \<le> ?s (4*bG*Suc k)" by (rule up; simp)+
    then show ?thesis by simp
  qed
  moreover have "T div bH < 2*bG * Suc (T div bH div (2*bG))" by (rule lt_mult_suc_div) (use params_pos(1) in simp)
  ultimately have "\<exists>j<2*bG. ?g (Suc j) - ?g j \<le> T div bH div (2*bG)"
    using small_step[of ?g "2*bG" "T div bH div (2*bG)", OF gmono] k(2) by simp
  then obtain j where j: "j < 2*bG" "?s (Suc (4*bG*k+bG+j)) - ?s (4*bG*k+bG+j) \<le> T div bH div (2*bG)" by auto
  have "\<exists>i\<in>set [4*bG*k+bG..<4*bG*k+3*bG]. ?s (Suc i) - ?s i \<le> T div bH div (2*bG)"
    using j by (intro bexI[of _ "4*bG*k+bG+j"]) auto
  then obtain i where fi: "List.find (\<lambda>i. ?s (Suc i) - ?s i \<le> T div bH div (2*bG)) [4*bG*k+bG..<4*bG*k+3*bG] = Some i"
    by (cases "List.find (\<lambda>i. ?s (Suc i) - ?s i \<le> T div bH div (2*bG)) [4*bG*k+bG..<4*bG*k+3*bG]")
      (auto simp: find_None_iff)
  have i: "i \<in> set [4*bG*k+bG..<4*bG*k+3*bG]" "?s (Suc i) - ?s i \<le> T div bH div (2*bG)"
    using fi by (auto dest: find_Some_iff[THEN iffD1])
  have pick: "heavy_pick T ps = i" by (simp only: heavy_pick_def Let_def fk fi option.case)
  show ?thesis using k i unfolding pick by auto
qed

definition band_heavy_node :: "nat set \<Rightarrow> nat \<Rightarrow> band_node" where
  "band_heavy_node P s = (let ps = pts True P s; qs = pts False P s; T = G.vol P;
     i = heavy_pick T ps; j = heavy_pick T qs;
     oc = prefix_ball ps (hvrad i); op = prefix_ball ps (hvrad (Suc i));
     ic = prefix_ball qs (hvrad j); ip = prefix_ball qs (hvrad (Suc j)) in
     Band_Node P [(op - ic, d), (op \<inter> ip, d div 2), (P - oc, d)] ht (128*hS)
       [(Some 0, oc - ic), (None, oc \<inter> prefix_band qs (hvrad j) hw), (Some 1, oc \<inter> ic),
        (None, prefix_band ps (hvrad i) hw), (Some 2, P - oc)] hw (512*bH))"

abbreviation kids_ok :: "nat set \<Rightarrow> (nat set \<times> nat) list \<Rightarrow> bool" where
  "kids_ok P ks \<equiv> (\<forall>(B,e)\<in>set ks. B \<subseteq> P \<and> 1 \<le> e \<and> e \<le> d \<and> (8*G.vol B \<le> 7*G.vol P \<or> 2*e \<le> d) \<and>
      call_inv E c B e) \<and> G.vol P \<le> (\<Sum>(B,e)\<leftarrow>ks. G.vol B) \<and>
    (\<Sum>(B,e)\<leftarrow>ks. Phi (real L) (real (G.vol B)) (real e)) \<le> Phi (real L) (real (G.vol P)) (real d)"

lemma band_heavy_post:
  assumes P: "P\<subseteq>V" and s: "s\<in>P" and big: "large_balls P s" and inv: "call_inv E c P d"
  shows "node_domain (band_heavy_node P s) = P \<and> band_lawful E c d (band_heavy_node P s) \<and>
    kids_ok P (node_kids (band_heavy_node P s))"
proof -
  interpret Out: settled_balls E c P s True D mass "pts True P s" by (rule traces[OF P s])
  interpret In: settled_balls E c P s False D mass "pts False P s" by (rule traces[OF P s])
  let ?ps = "pts True P s" and ?qs = "pts False P s" and ?T = "G.vol P"
  have vol_eq: "Out.vol A = G.vol A" for A by (simp add: G.vol_def)
  have fin: "finite P" using G.finite_sub[OF P] .
  have topw: "prefix_weight mass ps (hvrad hS) \<le> ?T" if "settled_balls E c P s out D mass ps" for out ps
  proof -
    interpret S: settled_balls E c P s out D mass ps by (rule that)
    have "prefix_weight mass ps (hvrad hS) = G.vol (S.ball (2*D))"
      using S.prefix_facts(2)[of "2*D"] hvrad_top by (simp add: G.vol_def)
    also have "\<dots> \<le> ?T" by (rule G.vol_mono[OF S.ball_sub P])
    finally show ?thesis .
  qed
  obtain k where ko: "k<bH" "4*bG*k+bG \<le> heavy_pick ?T ?ps" "heavy_pick ?T ?ps < 4*bG*k+3*bG"
    "prefix_weight mass ?ps (hvrad (Suc (heavy_pick ?T ?ps))) - prefix_weight mass ?ps (hvrad (heavy_pick ?T ?ps))
      \<le> ?T div bH div (2*bG)"
    using heavy_pick_found[OF topw[OF Out.settled_balls_axioms]] by blast
  obtain k' where ki: "k'<bH" "4*bG*k'+bG \<le> heavy_pick ?T ?qs" "heavy_pick ?T ?qs < 4*bG*k'+3*bG"
    "prefix_weight mass ?qs (hvrad (Suc (heavy_pick ?T ?qs))) - prefix_weight mass ?qs (hvrad (heavy_pick ?T ?qs))
      \<le> ?T div bH div (2*bG)"
    using heavy_pick_found[OF topw[OF In.settled_balls_axioms]] by blast
  define i where "i = heavy_pick ?T ?ps"
  define j where "j = heavy_pick ?T ?qs"
  have blk: "4*bG*Suc k \<le> hS" "4*bG*Suc k' \<le> hS" unfolding hS_def by (rule mult_le_mono2; use ko(1) ki(1) in simp)+
  have ij: "Suc i \<le> hS" "Suc j \<le> hS" "i + bG \<le> hS" "j + bG \<le> hS"
    using ko(3) ki(3) blk unfolding i_def j_def by simp_all
  let ?ro = "hvrad i" and ?qo = "hvrad (Suc i)" and ?ri = "hvrad j" and ?qi = "hvrad (Suc j)"
  have radii: "?qo \<le> 2*D" "?qi \<le> 2*D" "?ro \<le> 2*D" "?ri \<le> 2*D" using hvrad_le ij by simp_all
  have wide: "?ro + hw \<le> 2*D" "?ri + hw \<le> 2*D"
    using hvrad_band[of i] hvrad_band[of j] hvrad_le[OF ij(3)] hvrad_le[OF ij(4)] by linarith+
  have steps: "?ro \<le> ?qo" "?ro + ht \<le> Suc ?qo" "?ri \<le> ?qi" "?ri + ht \<le> Suc ?qi"
    using hvrad_step[of i] hvrad_step[of j] by simp_all
  let ?O = "Out.ball ?ro" and ?Op = "Out.ball ?qo" and ?I = "In.ball ?ri" and ?Ip = "In.ball ?qi"
  have sets: "prefix_ball ?ps ?ro = ?O" "prefix_ball ?ps ?qo = ?Op" "prefix_ball ?qs ?ri = ?I" "prefix_ball ?qs ?qi = ?Ip"
    using Out.prefix_facts(1) In.prefix_facts(1) radii by simp_all
  have bands: "prefix_band ?ps ?ro hw = band hw Out.height (Out.level ?ro) P"
    "prefix_band ?qs ?ri hw = band hw In.height (In.level ?ri) P"
    using Out.prefix_band_level[OF wide(1)] In.prefix_band_level[OF wide(2)] by simp_all
  have node: "band_heavy_node P s = Band_Node P [(?Op - ?I, d), (?Op \<inter> ?Ip, d div 2), (P - ?O, d)] ht (128*hS)
       [(Some 0, ?O - ?I), (None, ?O \<inter> band hw In.height (In.level ?ri) P), (Some 1, ?O \<inter> ?I),
        (None, band hw Out.height (Out.level ?ro) P), (Some 2, P - ?O)] hw (512*bH)"
    unfolding band_heavy_node_def Let_def i_def[symmetric] j_def[symmetric] sets bands by simp
  note div = heavy_padded_division[OF steps radii(1,2), where E=E and c=c and s=s and X=P]
  have subs: "?Op \<subseteq> P" "?Ip \<subseteq> P" "?O \<subseteq> P" "?I \<subseteq> P" using Out.ball_sub In.ball_sub by blast+
  have nests: "?O \<subseteq> ?Op" "?I \<subseteq> ?Ip" by (rule Out.ball_mono[OF steps(1)], rule In.ball_mono[OF steps(3)])
  \<comment> \<open>The tree of exact cuts.\<close>
  have oc: "?O = {v\<in>P. Out.height v \<le> Out.level ?ro}" "P - ?O = {v\<in>P. Out.level ?ro < Out.height v}"
    using Out.core_level[OF radii(3)] by simp_all
  have ic: "?I = {v\<in>P. In.level ?ri < In.height v}" "P - ?I = {v\<in>P. In.height v \<le> In.level ?ri}"
    using In.core_level[OF radii(4)] by simp_all
  let ?tr = "Cut Out.height (Out.level ?ro) (Cut In.height (In.level ?ri) (Leaf (?O - ?I)) (Leaf (?O \<inter> ?I))) (Leaf (P - ?O))"
  have u1: "(?O - ?I) \<union> (?O \<inter> ?I) = ?O" by blast
  have u2: "?O \<union> (P - ?O) = P" using subs by blast
  have tree_ok: "cut_ok E c ?tr"
  proof -
    have "rises E c ?O In.height" by (rule rises_mono[OF In.height_rises subs(3)])
    then show ?thesis using oc ic Out.height_rises u1 u2 by auto
  qed
  have tree_verts: "verts ?tr = P" using u1 u2 by simp
  have tree_pieces: "pieces hw ?tr = [?O - ?I, ?O \<inter> band hw In.height (In.level ?ri) P, ?O \<inter> ?I,
      band hw Out.height (Out.level ?ro) P, P - ?O]"
  proof -
    have "band hw In.height (In.level ?ri) ?O = ?O \<inter> band hw In.height (In.level ?ri) P"
      using band_Int[of hw In.height "In.level ?ri" P ?O] subs(3) by (simp add: Int_absorb1 Int_commute)
    then show ?thesis using u1 u2 by simp
  qed
  \<comment> \<open>The potential.\<close>
  have big_o: "(?T+7) div 8 \<le> G.vol ?O" and big_i: "(?T+7) div 8 \<le> G.vol ?I"
  proof -
    have "G.vol (Out.ball D) \<le> G.vol ?O" "G.vol (In.ball D) \<le> G.vol ?I"
      by (rule G.vol_mono[OF Out.ball_mono[OF hvrad_low]], use subs P in blast,
          rule G.vol_mono[OF In.ball_mono[OF hvrad_low]], use subs P in blast)
    then show "(?T+7) div 8 \<le> G.vol ?O" "(?T+7) div 8 \<le> G.vol ?I"
      using big[rule_format, of True] big[rule_format, of False] by presburger+
  qed
  have thin: "G.vol ?Op - G.vol ?O \<le> ?T div (384*L)" "G.vol ?Ip - G.vol ?I \<le> ?T div (384*L)"
  proof -
    have q: "?T div bH div (2*bG) \<le> ?T div (384*L)"
    proof -
      have "?T div bH div (2*bG) = ?T div (bH*(2*bG))" by (simp add: div_mult2_eq)
      also have "\<dots> \<le> ?T div (384*L)" by (rule div_le_mono2) (use params_pos heavy_blocks in simp_all)
      finally show ?thesis .
    qed
    have w: "prefix_weight mass ?ps r = G.vol (Out.ball r)" "prefix_weight mass ?qs r = G.vol (In.ball r)"
      if "r \<le> 2*D" for r using Out.prefix_facts(2)[OF that] In.prefix_facts(2)[OF that] by (simp_all add: G.vol_def)
    show "G.vol ?Op - G.vol ?O \<le> ?T div (384*L)" using ko(4) q w radii unfolding i_def by simp
    show "G.vol ?Ip - G.vol ?I \<le> ?T div (384*L)" using ki(4) q w radii unfolding j_def by simp
  qed
  let ?A = "?Op - ?I" and ?B = "?Op \<inter> ?Ip" and ?C = "P - ?O"
  have diffs: "G.vol (P-?O)=G.vol P-G.vol ?O" "G.vol (P-?I)=G.vol P-G.vol ?I"
    by (rule G.vol_diff, use subs in blast, rule P, rule G.vol_diff, use subs in blast, rule P)
  have side1: "G.vol ?A\<le>G.vol (P-?I)" by (rule G.vol_mono) (use P subs in auto)
  have compl: "8*(x-z)\<le>7*x" if "x\<le>8*z" for x z :: nat using that by arith
  have bo: "?T\<le>8*G.vol ?O" "?T\<le>8*G.vol ?I" using big_o big_i by presburger+
  have small_o: "8*(?T-G.vol ?O)\<le>7*?T" by (rule compl[OF bo(1)])
  have small_i: "8*(?T-G.vol ?I)\<le>7*?T" by (rule compl[OF bo(2)])
  have side: "8*G.vol ?A\<le>7*?T" "8*G.vol ?C\<le>7*?T"
    using side1[unfolded diffs(2)] small_i small_o by (simp only: diffs; linarith)+
  let ?kids = "[Call ?A d [], Call ?B (d div 2) [], Call ?C d []]"
  have hv: "G.heavy_split P d ?kids"
    unfolding G.heavy_split_def
    apply (rule exI[of _ ?O], rule exI[of _ ?Op], rule exI[of _ ?I], rule exI[of _ ?Ip],
      rule exI[of _ "Call ?A d []"], rule exI[of _ "Call ?B (d div 2) []"], rule exI[of _ "Call ?C d []"])
    using nests subs big_o big_i thin by (simp add: G.h_def)
  have subpieces: "?A\<subseteq>V" "?B\<subseteq>V" "?C\<subseteq>V" using P subs by blast+
  have dv: "2 \<le> d" "d \<le> 4*card V" using diam by simp_all
  have leaf: "G.wf (Call X j [])" if "X\<subseteq>V" "1\<le>j" "j\<le>4*card V" for X j
    by (rule G.wf.intros) (use that in auto)
  have child: "\<forall>k\<in>set ?kids. G.wf k" using subpieces dv by (auto intro!: leaf)
  have wf: "G.wf (Call P d ?kids)" by (rule G.wf.intros) (use P dv hv child s in auto)
  have price: "Phi L (G.vol ?A) d + Phi L (G.vol ?B) (d div 2) + Phi L (G.vol ?C) d \<le> Phi L (G.vol P) d"
    using G.children_phi[OF wf] by (simp add: G.phi_def add.assoc)
  \<comment> \<open>Children.\<close>
  have ref: "padded_refinement E c ht P [?A, ?B, ?C]" using div(1) by simp
  have cover: "G.vol P \<le> G.vol ?A + G.vol ?B + G.vol ?C" using padded_mass[OF ref P] by simp
  have mid: "call_inv E c ?B (d div 2)"
  proof -
    interpret Balls: directed_balls "walk_radius E c P" by (rule walk_radius_directed)
    have compact: "Balls.compact_at D s ?B" using div(2) by simp
    have "wd_le E c ?B (d div 2)" unfolding wd_le_def
    proof (intro ballI)
      fix x y assume "x\<in>?B" "y\<in>?B"
      then have hops: "walk_radius E c P x (2*D) s" "walk_radius E c P s (2*D) y"
        using compact unfolding Balls.compact_at_def by blast+
      have len: "2*D+2*D\<le>d div 2" using D_scale by linarith
      show "\<exists>p. Correctness.walk E p \<and> hd p=x \<and> last p=y \<and> posc c p\<le>d div 2"
        using radius_mono[OF Balls.compose[OF hops] len] unfolding walk_radius_def by blast
    qed
    then show ?thesis by (simp add: call_inv_def)
  qed
  have ordinary: "call_inv E c X d" if "X \<subseteq> P" for X by (rule call_inv_mono[OF inv that fin order_refl])
  have kids: "kids_ok P [(?A, d), (?B, d div 2), (?C, d)]"
    using subs side mid ordinary[of ?A] ordinary[of ?C] dv cover price by (auto simp: Diff_subset_conv)
  have lawful: "band_lawful E c d (band_heavy_node P s)"
    unfolding node band_lawful_def band_node.case
  proof (intro conjI)
    show "padded_refinement E c ht P (map fst [(?A, d), (?B, d div 2), (?C, d)])" using ref by simp
    show "1 \<le> ht" by simp
    show "2*d \<le> Suc (128*hS) * ht" "2*d \<le> Suc (512*bH) * Suc hw" using caps by simp_all
    show "\<exists>tr. cut_ok E c tr \<and> verts tr = P \<and> map snd [(Some 0, ?O - ?I), (None, ?O \<inter> band hw In.height (In.level ?ri) P),
        (Some 1, ?O \<inter> ?I), (None, band hw Out.height (Out.level ?ro) P), (Some 2, P - ?O)] = pieces hw tr"
      using tree_ok tree_verts tree_pieces by (intro exI[of _ ?tr]) simp
    show "\<forall>i A. (Some i, A) \<in> set [(Some 0, ?O - ?I), (None, ?O \<inter> band hw In.height (In.level ?ri) P),
        (Some 1, ?O \<inter> ?I), (None, band hw Out.height (Out.level ?ro) P), (Some 2, P - ?O)] \<longrightarrow>
        i < length [(?A, d), (?B, d div 2), (?C, d)] \<and> A \<subseteq> fst ([(?A, d), (?B, d div 2), (?C, d)] ! i)"
      using nests by auto
  qed
  show ?thesis using lawful kids side by (simp add: node)
qed

subsection \<open>The layout of one call\<close>

definition band_shape :: "(nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial) \<Rightarrow> nat set \<Rightarrow> band_node" where
  "band_shape tr P = (case band_collect G.vol P (tr P) (sorted_list_of_set P) P P of
      Some (Band_Center s) \<Rightarrow> band_heavy_node P s
    | Some (Band_Side side xs R) \<Rightarrow>
        Band_Node P (map (\<lambda>B. (B, d)) (side_kids side xs R)) lt (128*bS) (side_outs side xs R) lw (512*bN)
    | None \<Rightarrow> Band_Node P [] 1 0 [] 0 0)"

theorem band_shape_correct:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d" and ok: "trial_ok P (btr P)"
  shows "node_domain (band_shape btr P) = P \<and> band_lawful E c d (band_shape btr P) \<and>
    kids_ok P (node_kids (band_shape btr P))"
proof -
  interpret C: local_division V "(!) mass" L P E c d lt "\<lambda>U W s. local_of (btr P U W s)" "large_balls P"
    by (rule band_collector[OF P ok])
  have fin: "finite P" using G.finite_sub[OF P] .
  have inc: "P\<inter>P\<subseteq>set(sorted_list_of_set P)" using fin by simp
  obtain r where r: "C.collect (sorted_list_of_set P) P P = Some r" and post: "C.cover_post P P r"
    using C.collect_correct[OF subset_refl subset_refl inc] by blast
  let ?run = "band_collect G.vol P (btr P) (sorted_list_of_set P) P P"
  have proj: "map_option project_cover ?run = Some r"
    using band_collect_project[of G.vol P "btr P" "sorted_list_of_set P" P P] r
    by (simp add: C.collect_def)
  then obtain r0 where r0: "?run = Some r0" "project_cover r0 = r" by auto
  show ?thesis
  proof (cases r0)
    case (Band_Center s)
    have re: "r = Heavy_Center s" using r0(2) Band_Center by simp
    have h: "s\<in>P" "large_balls P s" using post unfolding re by simp_all
    have shape: "band_shape btr P = band_heavy_node P s" by (simp add: band_shape_def r0(1) Band_Center)
    show ?thesis unfolding shape by (rule band_heavy_post[OF P h inv])
  next
    case (Band_Side side xs R)
    let ?ks = "side_kids side xs R"
    have re: "r = Light_Cover side ?ks" using r0(2) Band_Side by simp
    have side: "C.side_post P ?ks" using post unfolding re by simp
    have shape: "band_shape btr P = Band_Node P (map (\<lambda>B. (B, d)) ?ks) lt (128*bS) (side_outs side xs R) lw (512*bN)"
      by (simp add: band_shape_def r0(1) Band_Side)
    have cut: "A \<subseteq> B \<and> (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> N = band lw h r (if out then U else W))"
      if "U \<subseteq> P" "W \<subseteq> P" "s \<in> U \<inter> W" "btr P U W s = Band_Cut out A B N" for U W s out A B N
      using trial_ok_cases(2)[OF ok that(1,2) that(3,4)] by blast
    have tree: "(\<exists>tr. cut_ok E c tr \<and> verts tr = (if side then P else P) \<and> pieces lw tr = side_pieces side xs R) \<and>
        (\<forall>x\<in>set xs. fst x \<subseteq> fst (snd x))"
      by (rule band_collect_tree[OF r0(1)[unfolded Band_Side] subset_refl subset_refl]) (rule cut; assumption)
    obtain tr where tr: "cut_ok E c tr" "verts tr = P" "pieces lw tr = side_pieces side xs R"
      and nest: "\<forall>x\<in>set xs. fst x \<subseteq> fst (snd x)"
      using tree by auto
    have ref: "padded_refinement E c lt P ?ks" and pieces: "\<forall>B\<in>set ?ks. B\<subseteq>P \<and> 8*G.vol B\<le>7*G.vol P"
      and phi: "sum_list (map C.child_price ?ks) \<le> real (G.vol P)*C.density_at_root"
      using side unfolding C.side_post_def by blast+
    have lawful: "band_lawful E c d (band_shape btr P)"
      unfolding shape band_lawful_def band_node.case
    proof (intro conjI)
      show "padded_refinement E c lt P (map fst (map (\<lambda>B. (B, d)) ?ks))" using ref by (simp add: comp_def)
      show "1 \<le> lt" by simp
      show "2*d \<le> Suc (128*bS) * lt" "2*d \<le> Suc (512*bN) * Suc lw" using caps by simp_all
      show "\<exists>tr. cut_ok E c tr \<and> verts tr = P \<and> map snd (side_outs side xs R) = pieces lw tr"
        using tr side_outs_pieces by metis
      show "\<forall>i A. (Some i, A) \<in> set (side_outs side xs R) \<longrightarrow>
          i < length (map (\<lambda>B. (B, d)) ?ks) \<and> A \<subseteq> fst (map (\<lambda>B. (B, d)) ?ks ! i)"
        using side_outs_src[OF nest] by auto
    qed
    have dv: "1 \<le> d" using diam by simp
    have ordinary: "call_inv E c X d" if "X \<subseteq> P" for X by (rule call_inv_mono[OF inv that fin order_refl])
    have cover: "G.vol P \<le> sum_list (map G.vol ?ks)" by (rule padded_mass[OF ref P])
    have price: "(\<Sum>B\<leftarrow>?ks. Phi (real L) (real (G.vol B)) (real d)) \<le> Phi (real L) (real (G.vol P)) (real d)"
      using phi by (simp add: Phi_def mult.assoc)
    have kids: "kids_ok P (map (\<lambda>B. (B, d)) ?ks)"
      using pieces ordinary dv cover price by (auto simp: comp_def)
    show ?thesis using lawful kids by (simp add: shape)
  qed
qed

end

end
