section \<open>Scaling with an input-dependent number of rounds\<close>
theory Word_Scaling imports "Mikan_Math.Correctness" "Mikan_Math.Recursion_Cost" begin

fun run_corrections where
  "run_corrections correct capped 0 p = (Some p, [])"
| "run_corrections correct capped (Suc j) p = (case correct (capped j p) of (None,t) \<Rightarrow> (None,[t])
     | (Some h,t) \<Rightarrow> (case run_corrections correct capped j (\<lambda>u. 2*p u + h u) of (r,ts) \<Rightarrow> (r,t#ts)))"

locale word_scaling =
  fixes V :: "'v set" and E :: "('v \<times> 'v) set" and w :: "'v \<Rightarrow> 'v \<Rightarrow> int" and W saved_bits :: nat
    and correct :: "('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> ('v \<Rightarrow> int) option \<times> 'v call"
  assumes finite: "finite V" and ends: "E \<subseteq> V \<times> V"
    and saved: "saved_bits \<le> Suc (bits (card V))"
    and npos: "0 < card V" and wpos: "0 < W" and lower: "\<And>u v. (u,v)\<in>E \<Longrightarrow> -int W \<le> w u v"
    and sound: "\<And>c h t. correct c = (Some h,t) \<Longrightarrow> feasible E c V h"
    and returns: "\<And>c. restricted E c \<Longrightarrow> (\<And>u v. (u,v)\<in>E \<Longrightarrow> -2 \<le> c u v) \<Longrightarrow> fst (correct c) \<noteq> None"
begin

abbreviation "shift_bits \<equiv> Suc (bits (card V)) - saved_bits"
abbreviation "J \<equiv> bits W + shift_bits"
abbreviation "sw u v \<equiv> w u v * 2^shift_bits"
abbreviation "cap \<equiv> 4 * int (card V) + 4"
definition red where "red k p \<longleftrightarrow> (\<forall>(u,v)\<in>E. 0 \<le> sw u v div 2^k + 2 + p u - p v)"
definition capped where "capped j p u v = min cap (sw u v div 2^j + 2 + 2*p u - 2*p v)"
definition good_cycles where "good_cycles \<longleftrightarrow>
    (\<forall>C. Correctness.walk E C \<longrightarrow> 2 \<le> length C \<longrightarrow> hd C = last C \<longrightarrow> 0 \<le> Correctness.cost sw C)"

definition run where "run = run_corrections correct capped"

lemma run_eqs[simp]:
  "run 0 p = (Some p, [])"
  "run (Suc j) p = (case correct (capped j p) of (None,t) \<Rightarrow> (None,[t])
     | (Some h,t) \<Rightarrow> (case run j (\<lambda>u. 2*p u + h u) of (r,ts) \<Rightarrow> (r,t#ts)))"
  by (simp_all only: run_def run_corrections.simps)

lemma first_scale: "red J (\<lambda>_. 0)"
proof (unfold red_def, intro ballI, clarify)
  fix u v assume edge: "(u,v)\<in>E"
  have w: "int W < int (2 ^ bits W)" by (simp only: of_nat_less_iff less_two_power_bits)
  have ib: "int W < (2::int)^bits W" using w by simp
  have z: "-(2 ^ bits W) \<le> w u v" using ib lower[OF edge] by linarith
  have "-(2 ^ bits W) * 2^shift_bits \<le> sw u v" by (rule mult_right_mono[OF z]) simp
  then have "-(2^J) \<le> sw u v" by (simp only: power_add mult_minus_left)
  from zdiv_mono1[OF this, of "2^J"]
  show "0 \<le> sw u v div 2^J + 2 + 0 - 0" by (simp add: zdiv_zminus1_eq_if)
qed

lemma step_floor: "2*((x::int) div 2^Suc j) \<le> x div 2^j"
proof -
  have "x div 2^Suc j = x div (2^j * 2)" by (simp add: mult.commute)
  also have "\<dots> = (x div 2^j) div 2" by (rule zdiv_zmult2_eq) simp
  finally show ?thesis by simp
qed

lemma low:
  assumes "red (Suc j) p" "(u,v)\<in>E"
  shows "-2 \<le> capped j p u v"
proof -
  have "0 \<le> sw u v div 2^Suc j + 2 + p u - p v" using assms by (auto simp: red_def)
  then show ?thesis using step_floor[of "sw u v" j] unfolding capped_def by linarith
qed

lemma next_scale:
  assumes "feasible E (capped j p) V h"
  shows "red j (\<lambda>u. 2*p u + h u)"
proof (unfold red_def, intro ballI, clarify)
  fix u v assume e: "(u,v)\<in>E"
  have "u\<in>V" "v\<in>V" using e ends by auto
  then have "h v \<le> h u + capped j p u v" using assms e by (simp add: feasible_def)
  then show "0 \<le> sw u v div 2^j + 2 + (2*p u + h u) - (2*p v + h v)"
    unfolding capped_def by linarith
qed

lemma clean_scale:
  assumes r: "red (Suc j) p" and good: good_cycles
  shows "restricted E (capped j p)"
proof (rule scaled_restricted[OF finite ends, where W=sw and j=j and pr="\<lambda>u. 2*p u" and limit=cap])
  show "0 \<le> Correctness.cost sw C" if "Correctness.walk E C" "2 \<le> length C" "hd C=last C" for C
    using good that unfolding good_cycles_def by blast
  show "capped j p u v = min cap (sw u v div 2^j + 2 + 2*p u - 2*p v)" for u v by (rule capped_def)
  show "-2 \<le> capped j p u v" if "(u,v)\<in>E" for u v by (rule low[OF r that])
  show "3 * int(card V) \<le> cap + 2" by simp
qed

lemma run_spec:
  assumes "red k p"
  shows "length (snd (run k p)) \<le> k \<and>
    (case fst (run k p) of None \<Rightarrow> \<not>good_cycles | Some q \<Rightarrow> red 0 q)"
using assms proof (induction k arbitrary: p)
  case 0 then show ?case by simp
next
  case (Suc j)
  obtain h t where call: "correct (capped j p)=(h,t)" by (cases "correct (capped j p)") auto
  show ?case
  proof (cases h)
    case None
    have "\<not>good_cycles" using returns[OF clean_scale[OF Suc.prems] low[OF Suc.prems]] call None by auto
    then show ?thesis by (simp add: call None)
  next
    case (Some a)
    have step: "red j (\<lambda>u. 2*p u+a u)" by (rule next_scale[OF sound[OF call[unfolded Some]]])
    obtain q ts where rest: "run j (\<lambda>u. 2*p u+a u)=(q,ts)" by (cases "run j (\<lambda>u. 2*p u+a u)") auto
    show ?thesis using Suc.IH[OF step] by (simp add: call Some rest)
  qed
qed

lemma rounds_log: "real J \<le> log 2 (real (card V)*real W) + 3 - real saved_bits"
  using bits_le_log_plus_one[OF npos] bits_le_log_plus_one[OF wpos] npos wpos
  by (simp only: of_nat_add of_nat_diff[OF saved] of_nat_Suc; simp add: log_mult; linarith)

text \<open>Count exactly the trees visited, including the last attempted correction
  when it returns a negative-cycle status. The per-tree rule applies only to
  those trees. Both the scale indices and the arithmetic above are unbounded.\<close>
theorem scaled_tree_bill:
  defines "ts \<equiv> snd (run J (\<lambda>_. 0))"
  assumes rate: "0 \<le> K" and priced: "\<And>t. t\<in>set ts \<Longrightarrow> tsum work t \<le> K"
  shows "sum_list (map (tsum work) ts) \<le> (log 2 (real (card V)*real W)+3-real saved_bits)*K"
proof -
  have len: "length ts \<le> J" using run_spec[OF first_scale] unfolding ts_def by blast
  have "sum_list (map (tsum work) ts) \<le> sum_list (map (\<lambda>_. K) ts)" by (rule sum_list_mono[OF priced])
  also have "\<dots> = real(length ts)*K" by (induction ts) (simp_all add: algebra_simps)
  also have "\<dots> \<le> real J*K" by (rule mult_right_mono) (use len rate in simp_all)
  also have "\<dots> \<le> (log 2 (real (card V)*real W)+3-real saved_bits)*K" by (rule mult_right_mono[OF rounds_log rate])
  finally show ?thesis .
qed

end
end
