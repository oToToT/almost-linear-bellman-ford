section \<open>Mass and work of the residual divider's returned pieces\<close>
theory Residual_Price imports Trace_Divider Reconstruction_Potential begin

context trace_divider
begin

theorem computed_frontier_price:
  fixes tau :: nat
  assumes X: "X\<subseteq>V" and R: "R\<subseteq>X"
    and test: "\<And>P. P\<subseteq>V \<Longrightarrow> local_division V ((!) mass) L P E c d width (test P) (large_balls P)"
  defines "tr\<equiv>residual_division.divide_residual X G.vol tau (from_trials test) (8*tau) R None"
  shows "(\<Sum>(B,q)\<leftarrow>frontier tr. Phi L (G.vol B) (param q)) \<le> Phi L (G.vol R) d"
    "real(frontier_mass G.vol tr)\<le>(143/128)*real(G.vol R)"
    "real(expanded_work G.vol tr)\<le>real(8*tau)*(143/128)*real(G.vol R)"
proof -
  interpret C: residual_division X G.vol tau width E c "directed_balls.compact_at (walk_radius E c X) D" "from_trials test"
    by (rule residual_contract_by[OF X test])
  let ?f="\<lambda>(B,q). Phi L (G.vol B) (param q)"
  have local: "sum_list (map ?f (from_trials test A))\<le> ?f (A,None)" if "A\<subseteq>X" for A
    using from_trials_correct[where test=test, OF subset_trans[OF that X] test[OF subset_trans[OF that X]]] by simp
  show paid: "sum_list (map ?f (frontier tr))\<le>Phi L (G.vol R) d"
    using C.frontier_charge[where charge="?f" and k="8*tau" and s=None, OF _ R] local unfolding tr_def by simp
  have L: "0<real L" and d: "1\<le>d" using G.L_pos diam by simp_all
  have half: "1\<le>d div 2" using diam by presburger
  have half_real: "(1::real)\<le>real(d div 2)" using of_nat_mono[OF half, where 'a=real] by simp
  have cheap: "real(G.vol B)\<le>Phi L (G.vol B) (param q)" for B and q :: "nat option"
    by (rule Phi_ge[OF L G.nat_real_cases]) (use d half_real in auto)
  have first: "real(frontier_mass G.vol tr)\<le>sum_list(map ?f (frontier tr))"
  proof -
    have le: "sum_list(map (\<lambda>p. real(G.vol(fst p))) (frontier tr))\<le>sum_list(map ?f (frontier tr))"
      by (rule sum_list_mono) (use cheap in \<open>auto split: prod.splits\<close>)
    have eq: "real(sum_list(map (G.vol \<circ> fst) ps)) = sum_list(map (\<lambda>p. real(G.vol(fst p))) ps)" for ps
      by (induction ps) simp_all
    show ?thesis by (simp only: frontier_mass_def eq; rule le)
  qed
  have Rv: "R\<subseteq>V" using R X by blast
  have upper: "Phi L (G.vol R) d\<le>(143/128)*real(G.vol R)"
  proof (cases "R={}")
    case True then show ?thesis by (simp add: G.vol_def Phi_def)
  next
    case False
    have m: "1\<le>real(G.vol R)" using G.vol_pos[OF Rv False] by simp
    have cap: "density L (G.vol R) d\<le>143/128" by (rule density_bounds(2)[OF L m G.log_vol_le[OF Rv False] _ G.log_d_le[OF d diam(2)]]) (use d in simp)
    show ?thesis using mult_right_mono[OF cap, of "real(G.vol R)"] by (simp only: density_def Phi_def mult_ac; simp)
  qed
  show mass: "real(frontier_mass G.vol tr)\<le>(143/128)*real(G.vol R)" using first paid upper by linarith
  have work: "expanded_work G.vol tr\<le>(8*tau)*frontier_mass G.vol tr" using C.residual_work[OF R, of "8*tau" None] by (simp only: tr_def; blast)
  have "real(expanded_work G.vol tr)\<le>real(8*tau)*real(frontier_mass G.vol tr)"
    using of_nat_mono[OF work, where 'a=real] by (simp only: of_nat_mult)
  also have "\<dots>\<le>real(8*tau)*((143/128)*real(G.vol R))" by (rule mult_left_mono[OF mass]) simp
  finally show "real(expanded_work G.vol tr)\<le>real(8*tau)*(143/128)*real(G.vol R)" by (simp only: mult.assoc)
qed

end

end
