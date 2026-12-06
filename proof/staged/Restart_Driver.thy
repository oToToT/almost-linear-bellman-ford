section \<open>Driving residual searches from the computed peeling stages\<close>
theory Restart_Driver imports Budgeted_Divider Stage_Conservation Ambient_Heavy begin

type_synonym stored_center = "nat set \<times> nat \<times> bool"
datatype stage_answer = Add_Center "nat set" nat bool | Ambient_Heavy nat
  | Small_Frontier "nat set" "(nat set \<times> nat option) list"

fun run_stages where
  "run_stages 0 step cs=None"
| "run_stages (Suc k) step cs=(case step cs of Add_Center B u out \<Rightarrow> run_stages k step ((B,u,out)#cs)
   | terminal \<Rightarrow> Some(cs,terminal))"

fun restart_allowance :: "(stored_center list\<Rightarrow>nat)\<Rightarrow>nat\<Rightarrow>(stored_center list\<Rightarrow>stage_answer)\<Rightarrow>stored_center list\<Rightarrow>nat" where
  "restart_allowance charge 0 step cs=0"
| "restart_allowance charge (Suc k) step cs=charge cs+(case step cs of
    Add_Center B u out \<Rightarrow> restart_allowance charge k step ((B,u,out)#cs) | other \<Rightarrow> 0)"

context csr_regions
begin

context
  fixes X :: "nat set" and j :: nat
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and stages: "(2::nat)^(Suc j)\<le>L"
begin

abbreviation "tau \<equiv> (2::nat)^(Suc j)"
abbreviation "center_vertex \<equiv> \<lambda>p::stored_center. fst(snd p)"
abbreviation "direction_of \<equiv> \<lambda>p::stored_center. snd(snd p)"
abbreviation "remaining cs \<equiv> staged_peeling.active_set X ((!) mass) E c L D cs center_vertex direction_of j"
abbreviation "ambient u out \<equiv> oriented_ball E c X u out (7*D)"
abbreviation "light u out \<equiv> 4*G.vol(ambient u out)\<le>G.vol X"
abbreviation "compact_piece \<equiv> directed_balls.compact_at (walk_radius E c X) D"
abbreviation "stage_result cs \<equiv> residual_division.residual_result X G.vol tau budgeted_parts (remaining cs)"

definition history where
  "history cs \<longleftrightarrow> disjoint_cores(map fst cs) \<and> (\<forall>(A,s,out)\<in>set cs.
    A\<subseteq>X \<and> G.vol X<2^tau*G.vol A \<and> compact_piece s A \<and> light s out)"

definition next_stage where
  "next_stage cs=(case stage_result cs of Inr leaves \<Rightarrow> Small_Frontier (remaining cs) leaves
     | Inl (B,u) \<Rightarrow> (if light u True then Add_Center B u True
        else if light u False then Add_Center B u False else Ambient_Heavy u))"

text \<open>Retain the producing center list so reconstruction can replay the peeling passes.\<close>

definition final_stage where
  "final_stage cs a \<longleftrightarrow> (case a of Add_Center B u b \<Rightarrow> False
    | Ambient_Heavy u \<Rightarrow> u\<in>X \<and> (\<forall>b. G.vol X<4*G.vol(ambient u b))
    | Small_Frontier R ls \<Rightarrow> stage_result cs=Inr ls \<and> R=remaining cs \<and> R\<subseteq>X \<and> padded_refinement E c divider.width R (map fst ls)
         \<and> (\<forall>(B,q)\<in>set ls. B\<subseteq>R \<and> 2^tau*G.vol B\<le>G.vol X))"

lemma history_short:
  "history cs \<Longrightarrow> length cs<2^tau"
proof -
  assume ok: "history cs"
  have sub: "\<Union>(set(map fst cs))\<subseteq>X" and disj: "disjoint_cores(map fst cs)"
    using ok unfolding history_def by (force split: prod.splits)+
  have big: "G.vol X<2^tau*G.vol A" if "A\<in>set(map fst cs)" for A
    using ok that unfolding history_def by (force split: prod.splits)
  have pos: "0<G.vol X" using G.vol_pos[OF X] by arith
  have len: "length(map fst cs)<2^tau" by (rule restart_count[where mass="(!) mass" and M="G.vol X",
      OF G.finite_sub[OF X(1)] G.vol_def pos sub disj]) (use big in \<open>simp add: G.vol_def\<close>)
  then show ?thesis by simp
qed

lemma history_peeling:
  assumes v: "history cs"
  shows "staged_peeling X ((!) mass) E c D cs center_vertex direction_of"
proof -
  have pos: "0<G.vol X" using G.vol_pos[OF X] by arith
  show ?thesis by unfold_locales (use G.finite_sub[OF X(1)] pos v in \<open>auto simp: history_def G.vol_def split: prod.splits\<close>)
qed

lemma next_stage_correct:
  assumes valid: "history cs"
  shows "case next_stage cs of Add_Center B u out \<Rightarrow> history ((B,u,out)#cs)
       | other \<Rightarrow> final_stage cs other"
proof -
  interpret P: staged_peeling X "(!) mass" E c L D cs center_vertex direction_of by (rule history_peeling[OF valid])
  interpret C: residual_division X G.vol tau divider.width E c compact_piece budgeted_parts by (rule budgeted_residual[OF X(1)])
  interpret B: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  let ?R="remaining cs"
  have R: "?R\<subseteq>X" using P.active_bounds[OF stages] by blast
  have vol: "G.vol ?R\<le>G.vol X" by (rule G.vol_mono[OF R X(1)])
  note post=C.residual_result_correct[OF R vol]
  show ?thesis
  proof (cases "stage_result cs")
    case (Inr ls) then show ?thesis using post R by (simp add: next_stage_def final_stage_def)
  next
    case (Inl p)
    obtain B u where p: "p=(B,u)" by (cases p)
    have a: "B\<subseteq>?R" "G.vol X<2^tau*G.vol B" "u\<in>B" "compact_piece u B"
      using post by (simp_all only: Inl p sum.case prod.case; blast)+
    have fresh: "A\<inter>B={}" if old: "(A,s,out)\<in>set cs" for A s out
    proof -
      have prior: "compact_piece s A" using valid old by (auto simp: history_def)
      let ?z="stage_radius D (100*L) j 0"
      have r: "6*D\<le>?z" by (simp add: stage_radius_def)
      let ?six="{v. if out then walk_radius E c X s (6*D) v else walk_radius E c X v (6*D) s}"
      have sub: "?R\<inter>?six \<subseteq> ?R\<inter>oriented_ball E c X s out ?z" using R radius_mono[OF _ r] unfolding oriented_ball_def by auto
      have mass: "G.vol (?R\<inter>?six)\<le>G.vol (?R\<inter>oriented_ball E c X s out ?z)" by (rule G.vol_mono[OF sub]) (use R X in blast)
      have bound: "2^tau*G.vol (?R\<inter>oriented_ball E c X s out ?z)\<le>G.vol X"
        using P.active_bounds[OF stages, THEN conjunct2, rule_format, OF old] by (simp only: G.vol_def fst_conv snd_conv)
      have cap: "2^tau*G.vol (?R\<inter>?six)\<le>G.vol X" by (rule order_trans[OF mult_le_mono2[OF mass] bound])
      show ?thesis by (rule B.residual_disjoint[where mass="(!) mass" and M="sum ((!) mass) X" and outward=out, OF prior a(4) a(1) G.finite_sub[OF subset_trans[OF R X(1)]] a(2)[unfolded G.vol_def] cap[unfolded G.vol_def]])
    qed
    have new: "history ((B,u,out)#cs)" if "light u out" for out
      proof -
      have disj: "B\<inter>\<Union>(fst ` set cs)={}" using fresh by (auto; metis IntI empty_iff)
      show ?thesis using valid a R that disj unfolding history_def by (auto split: prod.splits)
    qed
    have heavy: "\<forall>b. G.vol X<4*G.vol(ambient u b)" if "\<not>light u True" "\<not>light u False"
      using that by (intro allI, rename_tac b, case_tac b) simp_all
    have member: "u\<in>X" using a R by blast
    show ?thesis by (simp only: next_stage_def Inl p sum.case prod.case;
      cases "light u True"; cases "light u False"; simp add: new final_stage_def member heavy)

  qed
qed

theorem run_stages_complete:
  assumes old: "history cs" and fuel: "2^tau\<le>k+length cs"
  shows "\<exists>stored a. run_stages k next_stage cs=Some(stored,a) \<and> history stored \<and> final_stage stored a"
  using old fuel
proof (induction k arbitrary: cs)
  case 0 then show ?case using history_short[OF "0.prems"(1)] by simp
next
  case (Suc k)
  note post=next_stage_correct[OF Suc.prems(1)]
  show ?case
  proof (cases "next_stage cs")
    case (Add_Center B u b)
    have hist: "history ((B,u,b)#cs)" using post by (simp only: Add_Center stage_answer.case)
    have fuel: "2^tau\<le>k+length((B,u,b)#cs)" using Suc.prems(2) by simp
    show ?thesis using Suc.IH[OF hist fuel] by (simp only: run_stages.simps Add_Center stage_answer.case)
  next
    case (Ambient_Heavy u)
    have final: "final_stage cs (Ambient_Heavy u)" using post by (simp only: Ambient_Heavy stage_answer.case)
    show ?thesis by (intro exI[of _ cs] exI[of _ "Ambient_Heavy u"]) (simp only: run_stages.simps Ambient_Heavy stage_answer.case Suc.prems final; simp)
  next
    case (Small_Frontier R ls)
    have final: "final_stage cs (Small_Frontier R ls)" using post by (simp only: Small_Frontier stage_answer.case)
    show ?thesis by (intro exI[of _ cs] exI[of _ "Small_Frontier R ls"]) (simp only: run_stages.simps Small_Frontier stage_answer.case Suc.prems final; simp)
  qed
qed

corollary initial_run:
  "\<exists>cs a. run_stages (2^tau) next_stage []=Some(cs,a) \<and> history cs \<and> final_stage cs a"
  by (rule run_stages_complete) (simp_all add: history_def)

corollary completed_heavy:
  assumes scale: "32*D\<le>d" and final: "final_stage cs (Ambient_Heavy u)"
  defines "xs\<equiv>outer_pieces X u"
  shows "padded_refinement E c outer_width X xs" "wd_le E c (xs!1) (d div 2)"
    "8*G.vol(xs!0)\<le>7*G.vol X" "8*G.vol(xs!2)\<le>7*G.vol X"
    "Phi L (G.vol(xs!0)) d+Phi L (G.vol(xs!1)) (d div 2)+Phi L (G.vol(xs!2)) d\<le>Phi L (G.vol X) d"
proof -
  have u: "u\<in>X" and h: "G.vol X<4*G.vol(ambient u b)" for b
    using final by (simp_all add: final_stage_def)
  show "padded_refinement E c outer_width X xs" "wd_le E c (xs!1) (d div 2)"
    "8*G.vol(xs!0)\<le>7*G.vol X" "8*G.vol(xs!2)\<le>7*G.vol X"
    "Phi L (G.vol(xs!0)) d+Phi L (G.vol(xs!1)) (d div 2)+Phi L (G.vol(xs!2)) d\<le>Phi L (G.vol X) d"
    unfolding xs_def by (rule ambient_heavy_cover[OF X(1) u scale h])+
qed

abbreviation "attempt_tree cs \<equiv> residual_division.divide_residual X G.vol tau budgeted_parts (8*tau) (remaining cs) None"
abbreviation "attempt_cost cs \<equiv> expanded_work local_allowance (attempt_tree cs)"

theorem completed_small:
  assumes valid: "history cs" and final: "final_stage cs (Small_Frontier R ls)"
  defines "pads\<equiv>staged_peeling.stage_pads X ((!) mass) E c L D cs center_vertex direction_of 0 j"
  shows "(\<Sum>B\<leftarrow>pads. Phi L (G.vol B) d)+(\<Sum>(B,q)\<leftarrow>ls. Phi L (G.vol B) (divider.param q))\<le>Phi L (G.vol X) d"
proof -
  interpret P: staged_peeling X "(!) mass" E c L D cs center_vertex direction_of by (rule history_peeling[OF valid])
  interpret C: residual_division X G.vol tau divider.width E c compact_piece budgeted_parts by (rule budgeted_residual[OF X(1)])
  have R: "R=remaining cs" "R\<subseteq>X" and result: "stage_result cs=Inr ls" using final by (simp_all only: final_stage_def stage_answer.case; blast)+
  have ls: "frontier(attempt_tree cs)=ls" using result unfolding C.residual_result_def
    by (auto simp: Let_def split: option.splits prod.splits)
  have dv: "1\<le>d" using diam by arith
  have m: "log 2 (real(G.vol X))\<le>real L" by (rule G.log_vol_le[OF X])
  let ?rho="density L (G.vol X) d"
  have paid: "(\<Sum>B\<leftarrow>pads. Phi L (G.vol B) d)+real(G.vol R)*?rho\<le>real(G.vol X)*?rho"
    using P.peeling_cascade_potential[where j=0 and h=j and d="real d", folded G.vol_def]
      stages dv m by (simp only: add_0_left P.active_set.simps(1) R(1) pads_def; simp)
  have p: "(\<Sum>(B,q)\<leftarrow>ls. Phi L (G.vol B) (divider.param q))\<le>Phi L (G.vol R) d"
    using divider.computed_frontier_price(1)[where test=chosen and tau=tau, OF X(1) R(2) budgeted_collector]
    by (simp only: R(1) ls)
  have sub: "G.vol R\<le>G.vol X" by (rule G.vol_mono[OF R(2) X(1)])
  have one: "0<real L" using G.L_pos by simp
  have e: "1\<le>real d" using dv by simp
  have have_res: "Phi L (G.vol R) d\<le>real(G.vol R)*?rho"
    using Phi_le[OF one G.nat_real_cases _ e order_refl] sub by (simp only: density_def mult.assoc of_nat_le_iff)
  have root: "Phi L (G.vol X) d=real(G.vol X)*?rho" by (simp only: Phi_def density_def mult.assoc)
  show ?thesis using paid p have_res by (simp only: root; linarith)
qed

lemma attempt_allowance:
  assumes valid: "history cs"
  shows "attempt_cost cs\<le>304*tau*G.vol X"
proof -
  interpret P: staged_peeling X "(!) mass" E c L D cs center_vertex direction_of by (rule history_peeling[OF valid])
  have sub: "remaining cs\<subseteq>X" using P.active_bounds[OF stages] by blast
  have est: "real(attempt_cost cs)\<le>34*real(8*tau)*(143/128)*real(G.vol(remaining cs))"
    by (rule residual_search_allowance[OF X(1) sub])
  have round: "34*real(8*tau)*(143/128)\<le>304*real tau" by simp
  have "real(attempt_cost cs)\<le>(304*real tau)*real(G.vol X)"
    by (rule order_trans[OF est mult_mono[OF round _ _ _]]) (use G.vol_mono[OF sub X(1)] in simp_all)
  then have "real(attempt_cost cs)\<le>real(304*tau*G.vol X)" by (simp only: of_nat_mult of_nat_numeral)
  then show ?thesis by (simp only: of_nat_le_iff)
qed

theorem restart_search_allowance:
  assumes valid: "history cs"
  shows "restart_allowance attempt_cost k next_stage cs\<le>k*(304*tau*G.vol X)"
  using valid
proof (induction k arbitrary: cs)
  case 0 then show ?case by simp
next
  case (Suc k)
  note here=attempt_allowance[OF Suc.prems] and step=next_stage_correct[OF Suc.prems]
  show ?case
  proof (cases "next_stage cs")
    case (Add_Center A u out)
    have "history((A,u,out)#cs)" using step by (simp only: Add_Center stage_answer.case)
    from add_mono[OF here Suc.IH[OF this]] show ?thesis by (simp only: restart_allowance.simps Add_Center stage_answer.case mult_Suc add_ac)
  qed (use here in auto)
qed

corollary all_residual_searches:
  assumes large: "16\<le>L" and cut: "tau=stage_cutoff L" and q: "Q^2\<le>L"
  shows "restart_allowance attempt_cost (2^tau) next_stage [] * Q\<le>608*G.vol X*L"
proof -
  have init: "history []" by (simp add: history_def)
  have raw: "restart_allowance attempt_cost (2^tau) next_stage []*Q\<le>((2^tau)*(304*tau*G.vol X))*Q"
    by (rule mult_le_mono1[OF restart_search_allowance[OF init]])
  have base: "G.vol X*2^(stage_cutoff L)*stage_cutoff L*Q+0*(2^(stage_cutoff L))^2*stage_cutoff L\<le>2*G.vol X*L"
    by (rule radix_construction_budget[OF large _ q]) simp
  have fits: "G.vol X*2^tau*tau*Q\<le>2*G.vol X*L" using base by (simp only: cut; simp)
  have scaled: "304*(G.vol X*2^tau*tau*Q)\<le>304*(2*G.vol X*L)" by (rule mult_le_mono2[OF fits])
  have eq: "((2^tau)*(304*tau*G.vol X))*Q=304*(G.vol X*2^tau*tau*Q)" by (simp only: mult_ac)
  show ?thesis using order_trans[OF raw[unfolded eq] scaled] by (simp add: algebra_simps)

qed

end
end
end
