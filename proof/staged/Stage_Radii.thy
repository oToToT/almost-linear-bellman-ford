section \<open>The integer radii across all peeling stages\<close>
theory Stage_Radii imports Peel_Padding begin

text \<open>Use D = floor(d/32) on the entire parent, including the residual
  construction. Each stage divides the gap between successive test radii
  into N shells. A gap below one still gives an integer padding width of one.\<close>

definition stage_radius :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "stage_radius D N j i = 6*D + D*(N+i) div (2^j*N)"

definition stage_width :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "stage_width D N j = Suc (D div (2^j*N))"

lemma stage_radius_mono: "i\<le>l \<Longrightarrow> stage_radius D N j i \<le> stage_radius D N j l"
  unfolding stage_radius_def by (intro add_left_mono div_le_mono mult_le_mono2) simp

lemma stage_adjacent_width: "stage_radius D N j i + stage_width D N j \<le> Suc (stage_radius D N j (Suc i))"
proof -
  let ?m = "(2::nat)^j*N"
  have "D*(N+i) div ?m + D div ?m \<le> (D*(N+i)+D) div ?m"
    by (subst div_add1_eq) simp
  then show ?thesis by (simp add: stage_radius_def stage_width_def add.commute add.left_commute)
qed

lemma stages_meet: "stage_radius D N (Suc j) N = stage_radius D N j 0"
proof -
  have num: "D*(N+N) = D*N*2" by (simp add: mult_2 algebra_simps)
  have den: "(2::nat)^(Suc j)*N = (2^j*N)*2" by (simp add: algebra_simps)
  show ?thesis by (simp add: stage_radius_def num den)
qed

lemma stage_cap:
  assumes N: "0<N"
  shows "2*d \<le> (64*(2^j*N)) * stage_width (d div 32) N j"
proof -
  let ?m = "(2::nat)^j*N"
  let ?w = "stage_width (d div 32) N j"
  have m: "0<?m" using N by simp
  have "d div 32 < ?w*?m" unfolding stage_width_def using div_less_iff_less_mult[OF m, of "d div 32" ?w]
    by (simp add: stage_width_def)
  then have "d < (?w*?m)*32" by (simp add: div_less_iff_less_mult)
  then show ?thesis by (simp add: algebra_simps)
qed

fun active_after where
  "active_after X pass 0 = X"
| "active_after X pass (Suc j) = fst (pass (Suc j) (active_after X pass j))"

locale staged_peeling =
  fixes X :: "'v set" and mass :: "'v \<Rightarrow> nat" and E :: "('v \<times> 'v) set"
    and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and L D :: nat and centers :: "'k list"
    and src :: "'k \<Rightarrow> 'v" and out :: "'k \<Rightarrow> bool"
  assumes finite: "finite X" and positive: "0<sum mass X"
    and light: "\<And>p. p\<in>set centers \<Longrightarrow>
      4*sum mass (oriented_ball E c X (src p) (out p) (7*D)) \<le> sum mass X"
begin

abbreviation "trials \<equiv> 100*L"
abbreviation "deficit j \<equiv> (2::nat)^(Suc j)"
abbreviation "balls j p i \<equiv> oriented_ball E c X (src p) (out p) (stage_radius D trials j i)"
abbreviation "pass j U \<equiv> peel_stage.peel X mass (balls j) L (deficit j) U centers"

definition active_set where "active_set = active_after X pass"

lemma active_set_eqs[simp]:
  "active_set 0 = X"
  "active_set (Suc j) = fst (pass (Suc j) (active_set j))"
  by (simp_all only: active_set_def active_after.simps)

lemma stage_context:
  assumes t: "deficit j\<le>L"
  shows "peel_stage X mass (balls j) L (deficit j)"
proof
  show "finite X" using finite .
  show "0<sum mass X" by (rule positive)
  show "0<deficit j" by simp
  show "deficit j\<le>L" by (rule t)
  fix p :: "'k" and i l :: nat assume il: "i\<le>l"
  show "balls j p i \<subseteq> balls j p l" unfolding oriented_ball_def
    using radius_mono[OF _ stage_radius_mono[OF il]] by auto
qed

lemma active_bounds:
  assumes size: "deficit j\<le>L"
  shows "active_set j\<subseteq>X \<and> (\<forall>p\<in>set centers.
    2^(deficit j)*sum mass (active_set j \<inter> balls j p 0) \<le> sum mass X)"
  using size
proof (induction j)
  case 0
  have n: "0<trials" using "0.prems" by simp
  have base: "stage_radius D trials 0 0=7*D" using n by (simp add: stage_radius_def)
  have subset: "oriented_ball E c X (src p) (out p) (7*D) \<subseteq> X" for p by (auto simp: oriented_ball_def)
  have eq: "X \<inter> oriented_ball E c X (src p) (out p) (7*D) = oriented_ball E c X (src p) (out p) (7*D)" for p
    using subset[of p] by blast
  show ?case by (simp only: active_set_eqs base eq; simp add: light)
next
  case (Suc j)
  interpret P: peel_stage X mass "balls (Suc j)" L "deficit (Suc j)" by (rule stage_context[OF Suc.prems])
  have prev: "deficit j\<le>L" using Suc.prems by simp
  have U: "active_set j\<subseteq>X" using Suc.IH[OF prev] by simp
  obtain R ps where run: "pass (Suc j) (active_set j)=(R,ps)" by (cases "pass (Suc j) (active_set j)")
  have r: "R\<subseteq>active_set j" and mass: "\<forall>p\<in>set centers. 2^(deficit (Suc j))*sum mass (R\<inter>balls (Suc j) p 0) \<le> sum mass X"
    using P.peel_properties[OF U run] by simp_all
  have sub: "R\<subseteq>X" using r U by blast
  show ?case using sub mass by (simp only: active_set_eqs run fst_conv)
qed

theorem computed_stage:
  assumes size: "deficit (Suc j)\<le>L" and run: "pass (Suc j) (active_set j)=(R,ps)"
  shows "padded_refinement E c (stage_width D trials (Suc j)) (active_set j) (peel_order out R ps)"
    "\<And>p A B. (p,A,B)\<in>set ps \<Longrightarrow> (sum mass B-sum mass A)*(24*L) \<le>
      sum mass A*(bits (sum mass X div sum mass A)-1)"
proof -
  interpret P: peel_stage X mass "balls (Suc j)" L "deficit (Suc j)" by (rule stage_context[OF size])
  have t: "deficit j\<le>L" using size by simp
  have U: "active_set j\<subseteq>X" using active_bounds[OF t] by simp
  show "padded_refinement E c (stage_width D trials (Suc j)) (active_set j) (peel_order out R ps)"
    by (rule P.peel_padded[OF U run, where src=src and rad="\<lambda>p. stage_radius D trials (Suc j)"])
       (auto intro: stage_radius_mono stage_adjacent_width)
  show "\<And>p A B. (p,A,B)\<in>set ps \<Longrightarrow> (sum mass B-sum mass A)*(24*L) \<le>
      sum mass A*(bits (sum mass X div sum mass A)-1)"
    by (rule P.peel_entropy[OF U run, where h="deficit j"])
       (use active_bounds[OF t] in \<open>simp_all add: stages_meet\<close>)
qed

end

end
