section \<open>Endpoint residues reduce the required separation in bit scaling\<close>
theory Residue_Scaling imports "Mikan_Math.Dijkstra_Model" begin

locale residue_graph =
  fixes es :: "arc list" and n :: nat and r p :: "nat \<Rightarrow> int" and a g :: int
  assumes heads: "\<forall>(u,v,z)\<in>set es. v<n"
    and residue: "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> g dvd (z+r u-r v)"
    and apos: "0<a" and gpos: "0<g" and gap: "2*int n < a*g"
begin

definition tilt :: "arc \<Rightarrow> arc" where "tilt e = (case e of (u,v,z) \<Rightarrow> (u,v,a*z+2+p u-p v))"
abbreviation "rs \<equiv> map tilt es"

lemma walk_lattice:
  assumes "SSSP_Spec.walk es x xs y"
  shows "g dvd (weight xs + r x - r y)"
using assms proof (induction xs arbitrary: x)
  case Nil then show ?case by (simp add: weight_def)
next
  case (Cons e xs)
  obtain u v z where e: "e=(u,v,z)" by (cases e)
  have f: "(u,v,z)\<in>set es" "u=x" "SSSP_Spec.walk es v xs y" using Cons.prems by (auto simp: e)
  show ?case using dvd_add[OF residue[OF f(1)] Cons.IH[OF f(3)]]
    by (simp add: e f weight_Cons algebra_simps)
qed

lemma forward:
  assumes "SSSP_Spec.walk es x xs y"
  shows "SSSP_Spec.walk rs x (map tilt xs) y \<and>
    weight (map tilt xs) = a*weight xs + 2*int(length xs) + p x-p y"
using assms proof (induction xs arbitrary: x)
  case Nil then show ?case by (simp add: weight_def)
next
  case (Cons e xs)
  obtain u v z where e: "e=(u,v,z)" by (cases e)
  have f: "(u,v,z)\<in>set es" "u=x" "SSSP_Spec.walk es v xs y" using Cons.prems by (auto simp: e)
  have "tilt e\<in>set rs" using f e by simp
  then show ?case using f Cons.IH[OF f(3)] by (simp add: e tilt_def weight_Cons algebra_simps)
qed

lemma lift_back:
  assumes "SSSP_Spec.walk rs x ys y"
  obtains xs where "SSSP_Spec.walk es x xs y" "ys=map tilt xs"
proof -
  have "\<exists>xs. SSSP_Spec.walk es x xs y \<and> ys=map tilt xs" using assms
  proof (induction ys arbitrary: x)
    case Nil then show ?case by auto
  next
    case (Cons e ys)
    obtain u v z where e: "e=(u,v,z)" by (cases e)
    have f: "e\<in>set rs" "u=x" "SSSP_Spec.walk rs v ys y" using Cons.prems by (auto simp: e)
    obtain i j w where old: "(i,j,w)\<in>set es" "tilt(i,j,w)=e" using f(1) by auto
    obtain xs where xs: "SSSP_Spec.walk es v xs y" "ys=map tilt xs" using Cons.IH[OF f(3)] by blast
    show ?case using xs old e f(2) by (intro exI[of _ "(i,j,w)#xs"]) (auto simp: tilt_def)
  qed
  then show thesis using that by blast
qed

lemma tilted_heads: "\<forall>(u,v,z)\<in>set rs. v<n" using heads by (auto simp: tilt_def)

lemma negative_short_cycle:
  assumes w: "SSSP_Spec.walk es x xs x" and neg: "weight xs < 0" and len: "length xs \<le> n"
  shows "weight (map tilt xs)<0"
proof -
  have div: "g dvd weight xs" using walk_lattice[OF w] by simp
  obtain k where k: "weight xs=g*k" using div by (auto simp: dvd_def)
  have "k<0" using neg[unfolded k] gpos by (simp add: mult_less_0_iff)
  then have "k \<le> -1" by simp
  from mult_left_mono[OF this, of g] k gpos have le: "weight xs \<le> -g" by simp
  have "a*weight xs \<le> a*(-g)" by (rule mult_left_mono[OF le]) (use apos in simp)
  then show ?thesis using forward[OF w] len gap by (simp only: mult_minus_right; linarith)
qed

text \<open>The two integer divisions agree with arithmetic right shifts in
  the dyadic implementation. The representative may have either sign.\<close>
definition decode where "decode s v D = r v-r s + g * (((D+p v-p s) div a - (r v-r s)) div g)"

lemma decode_remainder:
  "decode s v D = (D+p v-p s) div a -
    (((D+p v-p s) div a - (r v-r s)) mod g)"
  unfolding decode_def by (simp only: minus_mod_eq_mult_div[symmetric]; simp)

context assumes feasible: "\<And>u v z. (u,v,z)\<in>set rs \<Longrightarrow> 0\<le>z"
begin

lemma nonnegative_walk: "SSSP_Spec.walk rs u xs v \<Longrightarrow> 0\<le>weight xs"
proof (induction xs arbitrary: u)
  case Nil then show ?case by (simp add: weight_def)
next
  case (Cons e xs) obtain i j z where e: "e=(i,j,z)" by (cases e)
  have f: "(i,j,z)\<in>set rs \<and> SSSP_Spec.walk rs j xs v" using Cons.prems unfolding e by (simp only: SSSP_Spec.walk.simps; blast)
  have "0\<le>z" by (rule feasible[OF f[THEN conjunct1]])
  then show ?case using Cons.IH[OF f[THEN conjunct2]] by (simp add: e weight_Cons)
qed

lemma original_cycles: "\<not>reachable_negative_cycle es s" if "s<n"
proof
  assume "reachable_negative_cycle es s"
  then obtain x xs where reach: "reachable es s x" and w: "SSSP_Spec.walk es x xs x" and neg: "weight xs<0"
    unfolding reachable_negative_cycle_def by blast
  obtain q where q: "SSSP_Spec.walk es s q x" using reach unfolding reachable_def by blast
  have endpoint: "z<n" if "SSSP_Spec.walk es u path z" "u<n" for path u z
    using that proof (induction path arbitrary: u)
      case Nil then show ?case by simp
    next
      case (Cons e path) obtain i j w where e: "e=(i,j,w)" by (cases e)
      have "j<n" using heads Cons.prems e by auto
      then show ?case using Cons e by auto
    qed
  have "x<n" by (rule endpoint[OF q that])
  then obtain y ys where ys: "SSSP_Spec.walk es y ys y" "length ys\<le>n" "weight ys<0"
    using short_negative_cycle[OF w _ heads neg] by blast
  have "0\<le>weight(map tilt ys)" using forward[OF ys(1)] nonnegative_walk by blast
  then show False using negative_short_cycle[OF ys(1,3,2)] by simp
qed

theorem residue_distance:
  assumes s: "s<n" and best: "is_distance rs s v D"
  shows "is_distance es s v (decode s v D)"
proof -
  obtain q0 where q0: "SSSP_Spec.walk rs s q0 v" "weight q0=D" using best unfolding is_distance_def by blast
  obtain q where q: "SSSP_Spec.walk rs s q v" "length q<n" "weight q\<le>weight q0"
    using short_walk_le[OF q0(1) s tilted_heads] nonnegative_walk by blast
  have qD: "weight q=D" using q q0 best unfolding is_distance_def by force
  obtain xs where xs: "SSSP_Spec.walk es s xs v" "q=map tilt xs" by (rule lift_back[OF q(1)])
  have d: "D+p v-p s=a*weight xs+2*int(length xs)" using qD[unfolded xs(2)] forward[OF xs(1), THEN conjunct2] by linarith
  have len: "2*int(length xs)<a*g" using q(2)[unfolded xs(2), simplified length_map] gap by linarith
  let ?r="r v-r s"
  obtain k where k: "weight xs-?r=g*k" using walk_lattice[OF xs(1)] by (auto simp: dvd_def algebra_simps)
  have rem: "(2*int(length xs) div a) div g = 0"
  proof -
    have "2*int(length xs) div (a*g) = (2*int(length xs) div a) div g"
      by (rule zdiv_zmult2_eq) (use gpos in simp)
    then show ?thesis using div_pos_pos_trivial[OF _ len] by simp
  qed
  have div: "(D+p v-p s) div a=weight xs+(2*int(length xs)) div a"
    using apos d by (simp add: mult.commute)
  have val: "decode s v D=weight xs"
  proof -
    have "((D+p v-p s) div a-?r) div g = (k*g + (2*int(length xs)) div a) div g"
    proof -
      have "(D+p v-p s) div a-?r = g*k+(2*int(length xs)) div a" using div k by linarith
      then show ?thesis by (simp only: mult.commute[of g k])
    qed
    also have "\<dots> = k" using rem gpos by simp
    finally have eq: "((D+p v-p s) div a-?r) div g=k" .
    show ?thesis unfolding decode_def eq using k by linarith
  qed
  have nn: "\<forall>z c. reachable es s z \<longrightarrow> SSSP_Spec.walk es z c z \<longrightarrow> 0\<le>weight c"
    using original_cycles[OF s] unfolding reachable_negative_cycle_def by force
  have opt: "weight xs\<le>weight ys" if ys: "SSSP_Spec.walk es s ys v" for ys
  proof (rule ccontr)
    assume worse: "\<not>weight xs\<le>weight ys"
    obtain zs where zs: "SSSP_Spec.walk es s zs v" "length zs<n" "weight zs\<le>weight ys"
      using short_walk_le[OF ys s heads nn] by blast
    have diff: "g dvd (weight xs-weight zs)" using dvd_diff[OF walk_lattice[OF xs(1)] walk_lattice[OF zs(1)]] by simp
    have gt: "0<weight xs-weight zs" using zs(3) worse by linarith
    have lo: "g\<le>weight xs-weight zs" by (rule zdvd_imp_le[OF diff gt])
    have "a*g \<le> a*(weight xs-weight zs)" by (rule mult_left_mono[OF lo]) (use apos in simp)
    moreover have "D\<le>weight(map tilt zs)" using best forward[OF zs(1)] unfolding is_distance_def by blast
    ultimately show False using d forward[OF zs(1)] zs(2) gap by (simp only: right_diff_distrib; linarith)
  qed
  from xs(1) val opt show ?thesis unfolding is_distance_def by force
qed
end
end
end
