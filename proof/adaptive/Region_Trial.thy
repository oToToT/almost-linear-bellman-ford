section \<open>Preliminary Gauss--Seidel passes on unrestricted graph sizes\<close>
theory Region_Trial imports Assembly begin

definition trial_region where
  "trial_region N st to eid cst vs=potential_ops.gs_loop st to eid cst vs
    (potential_ops.region vs (replicate N 0)) (if length vs\<le>16 then length vs else 2)
      (replicate (length vs) 0)"

context pot_ctx
begin

theorem trial_region_correct:
  assumes vs: "distinct vs" "set vs\<subseteq>{..<N}" "vs\<noteq>[]"
    and bound: "1\<le>d" "call_inv E cw (set vs) d"
  defines "r\<equiv>trial_region N st0 to0 eid0 cst vs"
  shows "(case r of GDone ys \<Rightarrow> valid_region E cw (set vs) vs ys
    | GNeg \<Rightarrow> \<not>restricted E cw
    | GMore \<Rightarrow> restricted E cw \<longrightarrow> 16<length vs \<and> 2\<le>min d (4*length vs))"
proof -
  let ?n="length vs"
  let ?k="if ?n\<le>16 then ?n else 2"
  let ?ix="region vs (replicate N 0)"
  have idx: "\<And>i. i<?n \<Longrightarrow> ?ix!(vs!i)=i" by (rule region_props[OF vs(1,2)]) simp_all
  interpret P: pot_piece N st0 to0 eid0 st1 to1 eid1 cst mass L S E cw vs ?ix
    by unfold_locales (use vs idx in auto)
  interpret C: calls E cw 1 by unfold_locales simp
  have card: "card(set vs)=?n" using vs(1) by (simp add: distinct_card)
  have defs: "P.P=set vs" "P.n=?n" by (simp_all add: P.P_def P.n_def)
  have init: "passes E cw (set vs) 0 (\<lambda>_. P.lf (replicate ?n 0)) (\<lambda>_. False)"
    unfolding passes_def using P.ixP by (simp add: P.lf_def P.P_def P.n_def)
  note run=P.gs_loop_cases[of 0 "\<lambda>_. P.lf (replicate ?n 0)" "\<lambda>_. False" "replicate ?n 0" ?k]
  have result: "(r=GNeg \<longrightarrow> (\<exists>r'<C.np(set vs). \<exists>Ls ch. passes E cw (set vs) r' Ls ch \<and> C.floor_hit (set vs))) \<and>
    (r=GMore \<longrightarrow> (\<exists>Ls ch. passes E cw (set vs) (C.np(set vs)) Ls ch \<and> (\<forall>i<C.np(set vs). ch i))) \<and>
    (\<forall>ys. r=GDone ys \<longrightarrow> length ys=?n \<and> (\<forall>i<?n. -2*int ?n\<le>ys!i \<and> ys!i\<le>0) \<and> feasible E cw (set vs) (P.lf ys))"
    using run init by (cases "length vs\<le>16"; simp_all add: r_def trial_region_def defs C.np_def card P.floor_hit_def C.floor_hit_def P.P_def; simp only: numeral_2_eq_2; blast)
  have impossible: "\<not>restricted E cw" if "C.throws (set vs) d"
  proof
    assume R: "restricted E cw"
    have low: "\<forall>(u,v)\<in>E. -2\<le>cw u v" using lowc by auto
    show False by (rule C.never_throws[OF that R low _ _ bound(1)])
        (use vs(3) C.call_inv_min[OF bound(2)] in \<open>simp_all add: C.dP_def\<close>)
  qed
  show ?thesis
  proof (cases r)
    case GNeg
    then obtain k ls changed where "passes E cw (set vs) k ls changed" "k<C.np(set vs)" "C.floor_hit(set vs)"
      using result by blast
    from C.in_pass[OF this] impossible GNeg show ?thesis by simp
  next
    case GMore
    have neg: "\<not>restricted E cw" if "length vs\<le>16 \<or> min d (4*length vs)<2"
    proof -
      obtain ls ch where pass: "passes E cw (set vs) (C.np(set vs)) ls ch" "\<forall>i<C.np(set vs). ch i" using result GMore by blast
      have guard: "card(set vs)\<le>16 \<or> C.dP (set vs) d<2" using that by (simp add: card C.dP_def)
      show ?thesis by (rule impossible[OF C.exit[OF pass guard]])
    qed
    have ok: "restricted E cw \<longrightarrow> 16<length vs \<and> 2\<le>min d (4*length vs)"
      using neg by (cases "length vs\<le>16"; cases "min d (4*length vs)<2"; auto)
    show ?thesis using ok by (simp only: GMore gres.case)
  next
    case (GDone ys)
    have ok: "feasible E cw (set vs) (P.lf ys)" using result GDone by blast
    have edges: "ys!j\<le>ys!i+cw (vs!i) (vs!j)" if i: "i<?n" and j: "j<?n" and a: "(vs!i,vs!j)\<in>E" for i j
    proof -
      have "P.lf ys (vs!j)\<le>P.lf ys (vs!i)+cw (vs!i) (vs!j)"
        using ok nth_mem[OF i] nth_mem[OF j] a unfolding feasible_def by blast
      then show ?thesis by (simp only: P.lf_def idx[OF i] idx[OF j])
    qed
    show ?thesis using result GDone vs edges by (auto simp: valid_region_def)
  qed
qed
end
end
