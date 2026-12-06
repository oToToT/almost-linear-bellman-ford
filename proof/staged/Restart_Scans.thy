section \<open>Aggregate visits to stored center records\<close>
theory Restart_Scans imports Peel_Cursor begin

context queue_view
begin

lemma point_count: "length points\<le>card U"
proof -
  have eq: "points=records ovol" by (simp only: points_def settled_def)
  have post: "Q.ball_post ovol points (cutoff ovol)" using budget_post(2)[of ovol] by (simp only: eq)
  have distinct: "distinct(map snd points)" using post unfolding Q.ball_post_def by blast
  have key: "Q.\<delta> x=enat(nat k)" if "(k,x)\<in>set points" for k x using post[unfolded Q.ball_post_def] that by auto
  have vertex: "x\<in>U" if "(k,x)\<in>set points" for k x
    using Q.\<delta>_attained[OF key[OF that]] arc_walk_in_ball[OF _ source] unfolding oriented_ball_def by blast
  have sub: "set(map snd points)\<subseteq>U" using vertex by force
  have finite: "finite U" using finite_subset[OF region] by simp
  show ?thesis using card_mono[OF finite sub] distinct_card[OF distinct] by simp
qed

end

context csr_regions
begin

context fixes X :: "nat set" and j :: nat
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and stages: "(2::nat)^(Suc j)\<le>L"
begin

text \<open>A pass filters each stored center list once. Count one unit for
  starting a list as well as one unit for each record. There are j peeling
  passes, at indices 1 through j, before the residual division.\<close>

abbreviation "record_span (p::stored_center) \<equiv> Suc(length(outer_points X (fst(snd p)) (snd(snd p))))"
abbreviation "visits cs \<equiv> j*sum_list(map (\<lambda>p. record_span p) cs)"

lemma attempt_visits:
  assumes hist: "history X j cs"
  shows "visits cs\<le>j * (2^((2::nat)^Suc j) * Suc(card X))"
proof -
  let ?t="(2::nat)^Suc j"
  have bound: "record_span p\<le>Suc(card X)" if "p\<in>set cs" for p
  proof -
    obtain B u out where p: "p=(B,u,out)" by (cases p) auto
    have data: "G.vol X<2^?t*G.vol B" "directed_balls.compact_at (walk_radius E c X) D u B"
      using hist[unfolded history_def[OF X stages]] that[unfolded p] by auto
    obtain v where v: "v\<in>B" using data(1) by (cases "B={}") (auto simp: G.vol_def)
    obtain path where path: "Correctness.walk E path" "set path\<subseteq>X" "hd path=u"
      using data(2) v unfolding directed_balls.compact_at_def[OF walk_radius_directed] walk_radius_def by blast
    have "path\<noteq>[]" using path(1) by (simp add: Correctness.walk_def)
    then have u: "u\<in>X" using hd_in_set[of path] path by blast
    interpret Wide: csr_regions V mass L N st to eid cst E c "4*D" d arrange by (rule csr_regions_axioms)
    interpret Q: queue_view N "st out" "to out" "eid out" cst X mass u "4*D" arrange E c out by (rule Wide.view[OF X(1) u])
    show ?thesis using Q.point_count by (simp only: p fst_conv snd_conv Suc_le_mono)
  qed
  have const: "(\<Sum>p\<leftarrow>as. Suc(card X))=length as*Suc(card X)" for as :: "stored_center list" by (induction as) simp_all
  have "sum_list(map (\<lambda>p. record_span p) cs)\<le>(\<Sum>p\<leftarrow>cs. Suc(card X))" by (rule sum_list_mono) (rule bound)
  then have a: "sum_list(map (\<lambda>p. record_span p) cs)\<le>length cs*Suc(card X)" by (simp only: const)
  have b: "length cs\<le>2^?t" by (rule less_imp_le[OF history_short[OF X stages hist]])
  show ?thesis by (rule mult_le_mono2[OF order_trans[OF a mult_le_mono1[OF b]]])
qed

lemma restart_visits:
  assumes hist: "history X j cs"
  shows "restart_allowance visits k (next_stage X j) cs\<le>k*(j*(2^((2::nat)^Suc j)*Suc(card X)))"
  using hist
proof (induction k arbitrary: cs)
  case 0 then show ?case by simp
next
  case (Suc k)
  note here=attempt_visits[OF Suc.prems] and step=next_stage_correct[OF X stages Suc.prems]
  let ?per="j*(2^((2::nat)^Suc j)*Suc(card X))"
  have cap: "?per\<le>Suc k*?per" by (simp only: mult_Suc le_add1)
  note terminal_bound=order_trans[OF here cap]
  show ?case
  proof (cases "next_stage X j cs")
    case (Add_Center A u out)
    have "history X j ((A,u,out)#cs)" using step by (simp only: Add_Center stage_answer.case)
    from add_mono[OF here Suc.IH[OF this]] show ?thesis by (simp only: restart_allowance.simps Add_Center stage_answer.case mult_Suc add_ac)
  qed (simp_all only: restart_allowance.simps stage_answer.case add_0_right terminal_bound)
qed

theorem all_center_visits:
  assumes large: "16\<le>L" and cut: "(2::nat)^Suc j=stage_cutoff L"
  shows "restart_allowance visits (2^((2::nat)^Suc j)) (next_stage X j) [] \<le>4*G.vol X*L"
proof -
  let ?t="(2::nat)^Suc j"
  let ?a="(2::nat)^?t"
  have init: "history X j []" by (simp add: history_def[OF X stages])
  have pos: "0<G.vol X" using G.vol_pos[OF X] by arith
  have size: "Suc(card X)\<le>2*G.vol X" using G.card_le_vol[OF X(1)] pos by arith
  have stages: "j\<le>?t" using less_exp[of "Suc j"] by arith
  have base: "G.vol X*2^(stage_cutoff L)*stage_cutoff L*0 + G.vol X*(2^(stage_cutoff L))^2*stage_cutoff L \<le>2*G.vol X*L"
    by (rule radix_construction_budget[OF large]) simp_all
  have budget: "G.vol X*?a^2*?t\<le>2*G.vol X*L" using base by (simp only: cut; simp)
  have est: "restart_allowance visits ?a (next_stage X j) []\<le>?a*(j*(?a*Suc(card X)))"
    by (rule restart_visits[OF init])
  also have "\<dots>\<le>?a*(?t*(?a*(2*G.vol X)))" by (intro mult_le_mono stages size order_refl)
  also have "\<dots>=2*(G.vol X*?a^2*?t)" by (simp only: power2_eq_square mult_ac)
  also have "\<dots>\<le>2*(2*G.vol X*L)" by (rule mult_le_mono2[OF budget])
  finally show ?thesis by simp
qed

end
end
end
