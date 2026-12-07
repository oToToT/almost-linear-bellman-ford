section \<open>Recursive requests and reconstruction from the same restart outcome\<close>
theory Computed_Layout imports Peeling_Layout Computed_Recursion begin

context residual_division
begin
lemma terminal_frontier:
  assumes got: "residual_result R=Inr ls"
  shows "frontier(divide_residual (8*tau) R None)=ls"
proof -
  let ?fs="frontier(divide_residual (8*tau) R None)"
  let ?hit="List.find (\<lambda>p. vol X<2^tau*vol(fst p)) ?fs"
  show ?thesis
  proof (cases ?hit)
    case None then show ?thesis using got unfolding residual_result_def by (simp only: Let_def None option.case sum.inject)
  next
    case (Some p) then show ?thesis using got unfolding residual_result_def by (cases p; simp only: Let_def Some option.case prod.case sum.distinct)
  qed
qed
lemma centers_in_frontier:
  assumes A: "A\<subseteq>X" and old: "\<And>u. s=Some u \<Longrightarrow> compact u A"
    and leaf: "(B,Some u)\<in>set(frontier(divide_residual k A s))"
  shows "compact u B"
using A old leaf proof (induction k arbitrary: A s)
  case 0 then show ?case by auto
next
  case (Suc k)
  show ?case
  proof (cases "s\<noteq>None \<or> 2^tau*vol A\<le>vol X")
    case True with Suc.prems show ?thesis by auto
  next
    case False
    have big: "vol X<2^tau*vol A" using False by simp
    have ex: "divide_residual (Suc k) A s = Residual_Split A (map (\<lambda>(P,q). divide_residual k P q) (divide A))"
      by (simp only: divide_residual.simps if_not_P[OF False])
    have part: "(B,Some u)\<in>set(concat(map frontier (map (\<lambda>(P,q). divide_residual k P q) (divide A))))"
      using Suc.prems(3) by (simp only: ex frontier.simps)
    obtain x where x: "x\<in>set(divide A)" "(B,Some u)\<in>set(frontier(case x of (P,q) \<Rightarrow> divide_residual k P q))"
      using part by (auto simp only: set_concat set_map Union_iff image_iff; blast)
    obtain P q where pair: "x=(P,q)" by (cases x)
    have mem: "(P,q)\<in>set(divide A)" "(B,Some u)\<in>set(frontier(divide_residual k P q))" using x by (simp_all only: pair prod.case)
    have sub: "P\<subseteq>X" using sub[OF Suc.prems(1) big mem(1)] Suc.prems(1) by blast
    show ?thesis by (rule Suc.IH[OF sub _ mem(2)]) (use center[OF Suc.prems(1) big] mem(1) in auto)
  qed
qed
end

context csr_regions
begin

definition staged_layout where
  "staged_layout X j=(case run_stages (2^(2^Suc j)) (next_stage X j) [] of None \<Rightarrow> Region X d
    | Some(cs,ans) \<Rightarrow> (case ans of Add_Center B u out \<Rightarrow> Region X d
       | Ambient_Heavy u \<Rightarrow> (let bs=outer_pieces X u in Reconstruct X outer_width (64*384*L)
           (map (\<lambda>i. Region (bs!i) (if i=1 then d div 2 else d)) [0..<3]))
       | Small_Frontier R ls \<Rightarrow>
         layout_peeling.reconstruct_from X ((!) mass) E c L D cs (\<lambda>p. fst(snd p)) (\<lambda>p. snd(snd p)) d 0 j
            (Reconstruct R divider.width (64*divider.shells_limit) (map (\<lambda>(B,q). Region B (divider.param q)) ls))))"

theorem produced_layout:
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and inv: "call_inv E c X d"
    and idx: "(2::nat)^Suc j\<le>L" "16\<le>L" "(2::nat)^Suc j=stage_cutoff L" "Q^2\<le>L"
    and scale: "D=d div 32"
  defines "tr\<equiv>staged_layout X j"
  shows "domain tr=X \<and> lawful E c d tr \<and> mset(requests tr)=mset(fst(stage_plan X j Q)) \<and>
    (\<forall>(B,e)\<in>set(requests tr). call_inv E c B e)"
proof -
  obtain cs ans where run: "run_stages (2^(2^Suc j)) (next_stage X j) []=Some(cs,ans)"
    and hist: "history X j cs" and final: "final_stage X j cs ans" and "plan_priced X j Q cs ans"
    by (rule priced_driver[OF X idx scale])
  have fin: "finite X" by (rule G.finite_sub[OF X(1)])
  have ordinary: "call_inv E c B d" if "B\<subseteq>X" for B by (rule call_inv_mono[OF inv that fin order_refl])
  have L: "0<L" using G.L_pos by arith
  show ?thesis
  proof (cases ans)
    case (Add_Center B u side) then show ?thesis using final by (simp add: final_stage_def[OF X idx(1)])
  next
    case (Ambient_Heavy u)
    let ?bs="outer_pieces X u"
    let ?e="\<lambda>i::nat. if i=1 then d div 2 else d"
    let ?cs="map (\<lambda>i. Region (?bs!i) (?e i)) [0..<3]"
    have len: "length ?bs=3" by (simp add: outer_pieces_def Let_def split: prod.splits)
    have dom: "map domain ?cs=?bs" using map_nth[of ?bs] by (simp add: comp_def len)
    have geo: "32*D\<le>d" by (simp add: scale)
    note outer=completed_heavy[OF X idx(1) geo final[unfolded Ambient_Heavy]]
    have cap: "2*d\<le>Suc(64*384*L)*outer_width"
      using stage_cap[of "384*L" d 0] L unfolding scale stage_width_def by simp
    have padded: "padded_refinement E c outer_width X (map domain ?cs)" using outer(1) by (simp only: dom)
    have law: "lawful E c d (Reconstruct X outer_width (64*384*L) ?cs)"
      by (rule lawful.node[OF padded _ cap]) (auto intro: lawful.child)
    have un: "\<Union>(set ?bs)=X" by (rule adaptive_padded_union[OF outer(1)])
    have sub: "?bs!i\<subseteq>X" if "i<3" for i
    proof -
      have "?bs!i\<in>set ?bs" by (rule nth_mem) (simp only: len; fact that)
      then show ?thesis using un by blast
    qed
    have cinv: "call_inv E c (?bs!i) (?e i)" if "i<3" for i
      using outer(2) ordinary[OF sub[OF that]] by (auto simp: call_inv_def)
    have mid: "call_inv E c (?bs!1) (d div 2)" using cinv[of 1] by simp
    have side: "call_inv E c (?bs!i) d" if "i<3" "i\<noteq>1" for i using cinv[OF that(1)] that(2) by simp
    show ?thesis unfolding tr_def staged_layout_def stage_plan_def
      apply (simp only: Let_def run option.case prod.case Ambient_Heavy stage_answer.case fst_conv)
      using law mid side by (auto simp: comp_def)
  next
    case (Small_Frontier R ls)
    interpret P: layout_peeling X "(!) mass" E c L D cs center_vertex direction_of
      unfolding layout_peeling_def by (rule history_peeling[OF X idx(1) hist])
    interpret C: residual_division X G.vol "2^Suc j" divider.width E c
        "directed_balls.compact_at (walk_radius E c X) D" budgeted_parts by (rule budgeted_residual[OF X(1)])
    interpret Balls: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
    have R: "R=P.active_set j" "R\<subseteq>X" and ref: "padded_refinement E c divider.width R (map fst ls)"
      and res: "C.residual_result R=Inr ls"
      using final[unfolded Small_Frontier] by (auto simp: final_stage_def[OF X idx(1)] comp_def)
    have geom: "wd_le E c B (d div 2)" if mem: "(B,Some u)\<in>set ls" for B u
    proof -
      have ls: "frontier(C.divide_residual (8*2^Suc j) R None)=ls"
        by (rule C.terminal_frontier[OF res])
      have m: "(B,Some u)\<in>set(frontier(C.divide_residual (8*2^Suc j) R None))" by (simp only: ls mem)
      have compact: "Balls.compact_at D u B" by (rule C.centers_in_frontier[OF R(2) _ m]) simp
      show ?thesis unfolding wd_le_def
      proof (intro ballI)
        fix x y assume "x\<in>B" "y\<in>B"
        then have hops: "walk_radius E c X x (2*D) u" "walk_radius E c X u (2*D) y"
          using compact unfolding Balls.compact_at_def by blast+
        have room: "32*D\<le>d" by (simp add: scale)
        have "(2*D+2*D)*2\<le>d" using room by (simp add: algebra_simps; presburger)
        hence len: "2*D+2*D\<le>d div 2" using div_le_mono[of "(2*D+2*D)*2" d 2] by simp
        show "\<exists>p. Correctness.walk E p \<and> hd p=x \<and> last p=y \<and> posc c p\<le>d div 2"
          using radius_mono[OF Balls.compose[OF hops] len] unfolding walk_radius_def by blast
      qed
    qed
    let ?rs="map (\<lambda>(B,q). Region B (divider.param q)) ls"
    let ?inner="Reconstruct R divider.width (64*divider.shells_limit) ?rs"
    have cap: "2*d\<le>Suc(64*divider.shells_limit)*divider.width"
    proof -
      have pos: "0<divider.shells_limit" using L by simp
      have first: "2*d\<le>(64*divider.shells_limit)*divider.width"
        using stage_cap[OF pos, where d=d and j=0] by (simp only: scale stage_width_def power_0 mult_1_left)
      show ?thesis by (rule order_trans[OF first], rule mult_right_mono) simp_all
    qed
    have dom: "map domain ?rs=map fst ls" by (simp add: comp_def case_prod_unfold)
    have padded: "padded_refinement E c divider.width R (map domain ?rs)" using ref by (simp only: dom)
    have inner: "lawful E c d ?inner" by (rule lawful.node[OF padded _ cap]; auto intro: lawful.child split: prod.splits)
    have limit: "P.deficit(0+j)\<le>L" using idx(1) by simp
    have base: "domain ?inner=P.active_set(0+j)" using R(1) by simp
    note replay=P.reconstruction_layout[OF limit scale base inner]
    have x: "tr=P.reconstruct_from d 0 j ?inner" by (simp only: tr_def staged_layout_def run option.case prod.case Small_Frontier stage_answer.case)
    have plan: "fst(stage_plan X j Q)=frontier_args X j cs ls"
      by (simp only: stage_plan_def Let_def run option.case prod.case Small_Frontier stage_answer.case fst_conv)
    have all: "domain tr=X \<and> lawful E c d tr \<and> mset(requests tr)=mset(fst(stage_plan X j Q))"
      using replay by (simp add: x plan frontier_args_def[OF X idx(1)] comp_def case_prod_unfold ac_simps)
    have sub: "B\<subseteq>X" if "(B,e)\<in>set(requests tr)" for B e
    proof -
      have eq: "set(requests tr)=set(fst(stage_plan X j Q))" using all by (metis set_mset_mset)
      note valid=computed_plan_ok[OF X idx scale]
      show ?thesis using valid that unfolding eq plan_ok_def by force
    qed
    have req: "set(requests tr)=set(frontier_args X j cs ls)" using all plan by (metis set_mset_mset)
    have inherited: "call_inv E c B e" if mem: "(B,e)\<in>set(requests tr)" for B e
      using mem[unfolded req] geom ordinary[OF sub[OF mem]]
      by (auto simp: frontier_args_def[OF X idx(1)] call_inv_def split: prod.splits if_splits; force)
    show ?thesis using all inherited by blast
  qed
qed
end
end
