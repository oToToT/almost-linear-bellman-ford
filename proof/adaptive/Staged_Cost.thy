section \<open>Summing computed stage bills through the shortened scaling loop\<close>
theory Staged_Cost imports Staged_SSSP begin

context word_scaling
begin

fun visited_costs where
  "visited_costs 0 p=[]"
| "visited_costs (Suc j) p=(let c=capped j p in c # (case fst(correct c) of None \<Rightarrow> []
      | Some h \<Rightarrow> visited_costs j (\<lambda>v. 2*p v+h v)))"

lemma visited_scales:
  assumes "red k p"
  shows "length(visited_costs k p)=length(snd(run k p)) \<and> length(visited_costs k p)\<le>k \<and>
      (\<forall>c\<in>set(visited_costs k p). \<forall>(u,v)\<in>E. -2\<le>c u v)"
using assms proof (induction k arbitrary: p)
  case 0 then show ?case by simp
next
  case (Suc j)
  let ?c="capped j p"
  obtain h t where h: "correct ?c=(h,t)" by (cases "correct ?c")
  have low: "\<forall>(u,v)\<in>E. -2\<le>?c u v" by (auto intro: low[OF Suc.prems])
  show ?case
  proof (cases h)
    case None then show ?thesis using low by (simp add: h Let_def)
  next
    case (Some g)
    let ?p="\<lambda>v. 2*p v+g v"
    have z: "red j ?p" by (rule next_scale[OF sound[OF h[unfolded Some]]])
    obtain q ts where r: "run j ?p=(q,ts)" by (cases "run j ?p")
    show ?thesis using Suc.IH[OF z] low by (simp add: h Some Let_def r)
  qed
qed
end

context staged_sssp
begin

interpretation S: word_scaling V H.G.E w W H.G.saved tagged
proof
  show "finite V" by simp
  show "H.G.E\<subseteq>V\<times>V" using H.G.arcs by fastforce
  show "H.G.saved\<le>Suc(bits(card V))" using H.G.certified_bits(1) by simp
  show "0<card V" using npos by simp
  show "0<W" by (rule H.G.wpos)
  show "-int W\<le>w u v" if "(u,v)\<in>H.G.E" for u v using H.G.arcs[of u v "w u v"] that by simp
  show "\<And>c h t. tagged c=(Some h,t) \<Longrightarrow> feasible H.G.E c V h" by (rule sound)
  show "\<And>c. restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v)\<in>H.G.E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(tagged c)\<noteq>None" by (rule complete)
qed

abbreviation "active_scales \<equiv> if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then []
    else S.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0)"
abbreviation "stage_bill c \<equiv> plan_cost (plan c) levels (sum ((!) masses)) (Suc(volume+4*N)) V (4*N)"

theorem all_scale_bills:
  defines "attempted\<equiv>active_scales"
  shows "\<exists>b. sum_bills(map stage_bill attempted)=Some b \<and>
    real b\<le>(if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved)*(3*800544*real volume*(real levels)^2))"
proof -
  let ?bound="3*800544*real volume*(real levels)^2"
  let ?j="bits W+(H.G.H-H.G.saved)"
  note vis=S.visited_scales[OF S.first_scale, simplified card_lessThan]
  have each: "\<exists>b. stage_bill c=Some b \<and> real b\<le>?bound" if mem: "c\<in>set attempted" for c
  proof -
    have low: "-2\<le>c u v" if "(u,v)\<in>edges" for u v
      using vis mem that unfolding attempted_def E by (auto split: if_splits)
    show ?thesis by (rule root_answer(2); rule low; assumption)
  qed
  have repeated: "sum_list(map (\<lambda>_. ?bound) cs)=real(length cs)*?bound" for cs :: "(nat\<Rightarrow>nat\<Rightarrow>int) list"
    by (induction cs) (simp_all add: algebra_simps)
  obtain b where b: "sum_bills(map stage_bill attempted)=Some b" "real b\<le>real(length attempted)*?bound"
    using sum_bills_bound[where xs=attempted and f=stage_bill and p="\<lambda>_. ?bound", OF each]
    by (simp only: repeated; blast)
  show ?thesis
  proof (cases "\<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2")
    case True then show ?thesis by (simp add: attempted_def)
  next
    case False
    have l: "length attempted\<le>?j" using vis False by (simp add: attempted_def)
    have lr: "real(length attempted)\<le>real ?j" using l by simp
    have t: "real(length attempted)\<le>log 2 (real N*real W)+3-real H.G.saved"
      by (rule order_trans[OF lr]) (use S.rounds_log in simp)
    have pos: "0\<le>?bound" by (intro mult_nonneg_nonneg; simp add: sum_nonneg)
    have paid: "real b\<le>(log 2 (real N*real W)+3-real H.G.saved)*?bound"
      by (rule order_trans[OF b(2) mult_right_mono[OF t pos]])
    show ?thesis unfolding if_not_P[OF False] by (rule exI[of _ b], rule conjI[OF b(1) paid])
  qed
qed
end
end
