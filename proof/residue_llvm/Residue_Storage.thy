section \<open>Finite machine premises for the saved-scale final heap\<close>
theory Residue_Storage imports Residue_Finish begin

context residue_execution
begin

lemma retained_price_bound:
  assumes price: "fst reduced_run=SPrice pr"
  shows "length pr=N" "\<And>v. v<N \<Longrightarrow> \<bar>pr!v\<bar>\<le>2^250"
proof -
  have bounded: "pbound (if free_scale then 0 else scales-H.G.saved) pr"
  proof (cases free_scale)
    case True
    have pr: "pr=replicate N 0" using True price by (simp add: reduced_run_def)
    show ?thesis using True by (simp add: pr pbound_def)
  next
    case False
    have neg: "negative\<noteq>0" using False by (cases negative) simp_all
    have room: "H.G.saved\<le> scales" using neg saved_shift by (simp add: scales_def)
    have eq: "H.G.saved+(scales-H.G.saved)=scales" using room by simp
    have pb: "pbound 0 (replicate N 0)" by (simp add: pbound_def)
    note run=sloop_interval[where h=H.G.saved and k="scales-H.G.saved", unfolded eq, OF red0 pb sok0]
    have picked: "fst (sloop (rev [H.G.saved..<scales]) (replicate N 0) state0)=SPrice pr"
      using price False by (simp add: reduced_run_def)
    have "pbound (0+(scales-H.G.saved)) pr" using run picked by blast
    then show ?thesis using False by simp
  qed
  show "length pr=N" using bounded by (simp add: pbound_def)
  fix v assume v: "v<N"
  let ?j="if free_scale then 0 else scales-H.G.saved"
  have j: "?j\<le>127" using scales_le by auto
  have b: "-(2*int N*(2^?j-1))\<le>pr!v" "pr!v\<le>0" using bounded v by (simp_all add: pbound_def)
  have factor: "(2::int)^?j\<le>2^127" by (rule power_increasing[OF j]) simp
  have vertex: "2*int N\<le>2^63" using sizes(2) by simp
  have bill: "2*int N*(2^?j-1)\<le>2^63*(2^127::int)"
    by (rule mult_mono[OF vertex]) (use factor in auto)
  show "\<bar>pr!v\<bar>\<le>2^250" using b bill by (simp add: abs_le_iff; linarith)
qed

theorem retained_dpre:
  assumes got: "fst reduced_run=SPrice pr"
  shows "dpre N st0 to0 H.scaled (H.price ((!) pr))"
proof -
  have pr: "H.price ((!) pr)=pr" using map_nth[of pr] retained_price_bound(1)[OF got] by simp
  have csr: "csr N st0 to0 H.scaled" using compact_csr by (simp add: csr_def)
  have sc: "\<bar>H.scaled!e\<bar>\<le>2^128" if e: "e<length to0" for e
  proof -
    have i: "eid0!e<length w" using h0 e by simp
    have abs: "\<bar>w!(eid0!e)\<bar>\<le>2^63" using w64[OF i] by (simp add: abs_le_iff)
    have shift: "H.G.H-H.G.saved\<le>65" using shift_le unfolding shift_def by arith
    have a: "H.G.a\<le>2^65" by (rule power_increasing[OF shift]) simp
    have "H.G.a*\<bar>w!(eid0!e)\<bar>\<le>2^65*(2^63::int)" by (rule mult_mono[OF a abs]) simp_all
    then show ?thesis using e by (simp add: w0_def abs_mult)
  qed
  have nz: "0\<le>red to0 H.scaled (H.price ((!) pr)) u e" if u: "u<N" and e: "e\<in>set(out_edges st0 u)" for u e
  proof -
    have "(u,to0!e,red to0 H.scaled (H.price ((!) pr)) u e)\<in>set(rarcs N st0 to0 H.scaled (H.price ((!) pr)))"
      unfolding in_rarcs using u e by blast
    then show ?thesis unfolding H.heap_lengths by (rule price_feasible[OF got])
  qed
  show ?thesis unfolding dpre_def using csr sizes sc retained_price_bound[OF got] nz pr by simp
qed

lemmas retained_dijkstra_llvm = H.residue_heap_llvm[OF retained_dpre]
end
end
