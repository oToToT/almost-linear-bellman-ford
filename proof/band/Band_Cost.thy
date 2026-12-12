section \<open>The bill of the band solver over its scaling loop\<close>
theory Band_Cost
  imports Band_Bill Band_Public "Mikan_Adaptive.Staged_Cost"
begin

text \<open>The public band solver runs the shared scaling loop with the band oracle. Each correction
  that the loop attempts has costs at least \<open>-2\<close>, so \<open>band_scale_bill\<close> bounds its bill, and the
  loop attempts at most \<open>lg(nW)+3\<close> corrections.\<close>

lemma sum_list_const_real: "sum_list (map (\<lambda>_. r) xs) = real (length xs) * (r::real)"
  by (induction xs) (simp_all add: algebra_simps)

context staged_sssp
begin

interpretation Sb: word_scaling V H.G.E w W H.G.saved band_tagged
proof
  show "finite V" by simp
  show "H.G.E\<subseteq>V\<times>V" using H.G.arcs by fastforce
  show "H.G.saved\<le>Suc(bits(card V))" using H.G.certified_bits(1) by simp
  show "0<card V" using npos by simp
  show "0<W" by (rule H.G.wpos)
  show "-int W\<le>w u v" if "(u,v)\<in>H.G.E" for u v using H.G.arcs[of u v "w u v"] that by simp
  show "\<And>c h t. band_tagged c=(Some h,t) \<Longrightarrow> feasible H.G.E c V h" by (rule band_sound)
  show "\<And>c. restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v)\<in>H.G.E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(band_tagged c)\<noteq>None"
    by (rule band_complete)
qed

abbreviation "band_scales \<equiv> if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then []
    else Sb.visited_costs (bits W+(H.G.H-H.G.saved)) (\<lambda>_.0)"

abbreviation "band_correction_bill c \<equiv> tsum (call_work c) (snd (band_trace c (Suc(volume+4*N)) V (4*N)))"

theorem band_all_scale_bills:
  "sum_list (map band_correction_bill band_scales) \<le> (if \<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2 then 0 else
      (log 2 (real N*real W)+3-real H.G.saved)*(3*2^25*real volume*real bandL^2/real bandb))"
proof (cases "\<forall>(u,v,z)\<in>set H.input. 0\<le>H.G.a*z+2")
  case True then show ?thesis by simp
next
  case False
  let ?bound = "3*2^25*real volume*real bandL^2/real bandb"
  let ?j = "bits W+(H.G.H-H.G.saved)"
  let ?cs = "Sb.visited_costs ?j (\<lambda>_.0)"
  note vis = Sb.visited_scales[OF Sb.first_scale, simplified card_lessThan]
  have each: "band_correction_bill c \<le> ?bound" if mem: "c\<in>set ?cs" for c
  proof -
    have low: "-2\<le>c u v" if "(u,v)\<in>edges" for u v using vis mem that unfolding E by auto
    show ?thesis by (rule band_trace_scale_bill(2)) (rule low)
  qed
  have sum: "sum_list (map band_correction_bill ?cs) \<le> real (length ?cs)*?bound"
    unfolding sum_list_const_real[symmetric] by (rule sum_list_mono) (rule each)
  have l: "length ?cs\<le>?j" using vis by simp
  have t: "real (length ?cs)\<le>log 2 (real N*real W)+3-real H.G.saved"
    by (rule order_trans[of _ "real ?j"]) (use l Sb.rounds_log in simp_all)
  have pos: "0\<le>?bound" by (simp del: of_nat_sum)
  have "sum_list (map band_correction_bill ?cs) \<le> (log 2 (real N*real W)+3-real H.G.saved)*?bound"
    by (rule order_trans[OF sum mult_right_mono[OF t pos]])
  then show ?thesis by (simp only: if_not_P[OF False])
qed

end

text \<open>The bills, like the public theorem, use no oracle.\<close>
ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms staged_sssp.band_all_scale_bills word_rows.band_trace_scale_bill}) then ()
  else error "The band bills depend on an oracle"
\<close>

end
