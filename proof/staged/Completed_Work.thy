section \<open>Work of the computed small-frontier outcome\<close>
theory Completed_Work imports Restart_Scans begin

context csr_regions
begin

context fixes X :: "nat set" and j :: nat
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and stages: "(2::nat)^Suc j\<le>L"
begin

abbreviation "stored_inputs \<equiv> \<lambda>cs. staged_peeling.reconstruction_units X ((!) mass) E c L D cs center_vertex direction_of 0 j"
abbreviation "peeled_credit cs \<equiv> staged_peeling.peeled_price X ((!) mass) E c L D cs center_vertex direction_of (real d) 0 j"
abbreviation "leaf_credit ls \<equiv> (\<Sum>B\<leftarrow>map fst ls. size_diameter_credit (G.vol X) d (G.vol B) d)"

text \<open>Count the budgeted queue work across all attempts, one scan of
  the stored center records at every peeling pass, and every allowed merge
  round on its incident vertices and arcs. The returned small frontier
  supplies both cover and mass cutoff. The right side uses only the size
  credits of the pads and final leaves.\<close>

theorem computed_small_work:
  assumes large: "16\<le>L" and cut: "tau j=stage_cutoff L" and q: "Q^2\<le>L"
    and valid: "history X j cs" and final: "final_stage X j cs (Small_Frontier R ls)"
  defines "a\<equiv>2^tau j" and "S\<equiv>max(384*L)(25*L*bits(L-1))"
  shows "real(restart_allowance (attempt_cost X j) a (next_stage X j) []*Q
      + restart_allowance (visits X j) a (next_stage X j) []
      + 6400*L*stored_inputs cs + 64*S*(G.vol R+sum_list(map G.vol (map fst ls))))
    \<le>real L*(26212*peeled_credit cs + 62258*leaf_credit ls)"
proof -
  interpret P: staged_peeling X "(!) mass" E c L D cs center_vertex direction_of
    by (rule history_peeling[OF X stages valid])
  have facts: "R=P.active_set j" "R\<subseteq>X" "padded_refinement E c divider.width R (map fst ls)"
    "\<forall>(B,q)\<in>set ls. B\<subseteq>R \<and> 2^(tau j)*G.vol B\<le>G.vol X"
    using final[unfolded final_stage_def[OF X stages], simplified stage_answer.case] by blast+
  have vol: "sum ((!) mass)=G.vol" by (rule ext) (simp only: G.vol_def)
  have cover: "G.vol R\<le> sum_list(map G.vol (map fst ls))"
    by (rule padded_covers_mass[OF facts(3), where mass="(!) mass", unfolded vol])
       (rule G.finite_sub[OF subset_trans[OF facts(2) X(1)]])
  have lim: "P.deficit(0+j)\<le>L" using stages by simp
  have small: "2^(tau j)*G.vol B\<le>G.vol X" if "B\<in>set(map fst ls)" for B using facts(4) that by force
  have d: "1\<le>real d" using diam by simp
  note bound=P.reconstruction_round_volume[where j=0 and h=j and children="map fst ls", unfolded vol, unfolded add_0_left]
  have r: "real(6400*L*stored_inputs cs+64*S*(G.vol R+sum_list(map G.vol (map fst ls))))\<le>real L*(25600*peeled_credit cs+61952*leaf_credit ls)"
    unfolding S_def facts(1) by (rule bound[OF large stages d cut cover[unfolded facts(1)] small])
  have mass0: "P.active_mass 0=G.vol X" by (simp add: G.vol_def)
  note carry=P.all_stages_paid[OF lim d, unfolded add_0_left]
  note residual=P.finished_reconstruction(2)[where j=0 and h=j and children="map fst ls", unfolded vol, unfolded add_0_left, OF stages d cover[unfolded facts(1)] small]
  have rv: "real(tau j*P.active_mass j)\<le>leaf_credit ls"
    unfolding vol by (rule residual)
  have base: "tau 0=2" by simp
  have cv: "real(stored_inputs cs)+4*real(G.vol X)\<le>4*peeled_credit cs+2*real(tau j*P.active_mass j)"
    using carry by (simp only: base mass0 of_nat_add of_nat_mult of_nat_numeral; simp add: mult.assoc)
  have parent: "4*real(G.vol X)\<le>4*peeled_credit cs+2*leaf_credit ls"
    using cv rv by linarith
  have allowance: "restart_allowance (attempt_cost X j) a (next_stage X j) []*Q + restart_allowance (visits X j) a (next_stage X j) []\<le>612*G.vol X*L"
    using add_mono[OF all_residual_searches[OF X stages large cut q] all_center_visits[OF X stages large cut]] unfolding a_def by (simp add: algebra_simps)
  have local: "612*real(G.vol X)*real L\<le>real L*(612*peeled_credit cs+306*leaf_credit ls)"
    using mult_right_mono[OF parent, of "real L"] by (simp add: algebra_simps; linarith)
  show ?thesis using of_nat_mono[OF allowance, where 'a=real] r local by (simp only: of_nat_add of_nat_mult of_nat_numeral; simp add: algebra_simps; linarith)
qed

end
end
end
