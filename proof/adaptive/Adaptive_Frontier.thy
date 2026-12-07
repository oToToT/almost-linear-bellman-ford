section \<open>Incidence and credit of the children actually recursed on\<close>
theory Adaptive_Frontier imports Adaptive_Driver begin

context staged_peeling
begin

lemma flat_credit: "peeled_price d j h =
    (\<Sum>B\<leftarrow>stage_pads j h. size_diameter_credit (sum mass X) d (sum mass B) d)"
  by (induction h arbitrary: j) (simp_all add: comp_def case_prod_unfold)

lemma flat_incidence:
  assumes lim: "deficit(j+h)\<le>L"
  shows "active_mass j \<le> sum_list(map (sum mass) (stage_pads j h)) + active_mass(j+h)"
    and "\<forall>B\<in>set(stage_pads j h). B\<subseteq>X \<and> 4*sum mass B\<le> sum mass X"
proof -
  have both: "active_mass j \<le> sum_list(map (sum mass) (stage_pads j h)) + active_mass(j+h) \<and>
       (\<forall>B\<in>set(stage_pads j h). B\<subseteq>X \<and> 4*sum mass B\<le> sum mass X)" using lim
  proof (induction h arbitrary: j)
    case 0 then show ?case by simp
  next
    case (Suc h)
    have fit: "deficit(Suc j)\<le>L" using Suc.prems power_increasing[of "Suc(Suc j)" "Suc(j+Suc h)" "2::nat"] by arith
    have ih: "active_mass (Suc j) \<le> sum_list(map (sum mass) (stage_pads (Suc j) h)) + active_mass(j+Suc h)"
      "\<forall>B\<in>set(stage_pads (Suc j) h). B\<subseteq>X \<and> 4*sum mass B\<le> sum mass X"
      using Suc.IH[of "Suc j"] Suc.prems by simp_all
    have run: "pass (Suc j) (active_set j)=(active_set (Suc j),peeled j)" by simp
    have two: "(2::nat)^1 \<le> 2^Suc j" by (rule power_increasing) simp_all
    have four: "(2::nat)^2 \<le> 2^deficit j" by (rule power_increasing) (use two in simp_all)
    have one: "B\<subseteq>X \<and> 4*sum mass B\<le> sum mass X" if "(p,A,B)\<in>set(peeled j)" for p A B
      using computed_pad_bounds(1)[OF fit run that] order_trans[OF mult_le_mono1[OF four] computed_pad_bounds(2)[OF fit run that]] by simp
    have head: "sum_list (map (sum mass) (map (snd o snd) (peeled j))) = pad_mass j"
      by (simp add: comp_def case_prod_unfold)
    have inc: "active_mass j \<le> sum_list(map (sum mass) (stage_pads j (Suc h))) + active_mass(j+Suc h)"
      using stage_mass_covered[OF fit] ih(1) by (simp only: stage_pads.simps map_append sum_list_append head; linarith)
    have ps: "\<forall>B\<in>set(map (snd o snd) (peeled j)). B\<subseteq>X \<and> 4*sum mass B\<le> sum mass X"
      using one by force
    have geo: "\<forall>B\<in>set(stage_pads j (Suc h)). B\<subseteq>X \<and> 4*sum mass B\<le> sum mass X"
      using ps ih(2) by (simp only: stage_pads.simps set_append ball_Un)
    from inc geo show ?case by blast
  qed
  from both show "active_mass j \<le> sum_list(map (sum mass) (stage_pads j h)) + active_mass(j+h)"
    "\<forall>B\<in>set(stage_pads j h). B\<subseteq>X \<and> 4*sum mass B\<le> sum mass X" by blast+
qed
end

context csr_regions
begin
context fixes X :: "nat set" and j :: nat
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and stages: "(2::nat)^Suc j \<le> L"
begin

abbreviation "pads cs \<equiv> staged_peeling.stage_pads X ((!) mass) E c L D cs center_vertex direction_of 0 j"
definition frontier_args where "frontier_args cs ls =
  map (\<lambda>B. (B,d)) (pads cs) @ map (\<lambda>(B,q). (B,divider.param q)) ls"

text \<open>Flatten the stored pads and residual frontier without charging the
  intermediate remainders as recursive calls. Those remainders are replayed
  by the merges already in the driver's bill.\<close>
theorem small_frontier_children:
  assumes valid: "history X j cs" and final: "final_stage X j cs (Small_Frontier R ls)"
  defines "xs \<equiv> frontier_args cs ls"
  shows "G.vol X \<le> sum_list(map (\<lambda>(B,e). G.vol B) xs)"
    "\<forall>(B,e)\<in>set xs. B\<subseteq>X \<and> 4*G.vol B \<le> G.vol X \<and> 1\<le>e \<and> e\<le>d"
    "(\<Sum>(B,e)\<leftarrow>xs. Phi L (G.vol B) e) \<le> Phi L (G.vol X) d"
    "peeled_credit X j cs + leaf_credit X ls \<le> (\<Sum>(B,e)\<leftarrow>xs. size_diameter_credit (G.vol X) d (G.vol B) e)"
proof -
  interpret P: staged_peeling X "(!) mass" E c L D cs center_vertex direction_of
    by (rule history_peeling[OF X stages valid])
  have vol: "sum ((!) mass) = G.vol" by (rule ext) (simp only: G.vol_def)
  have facts: "R=P.active_set j" "R\<subseteq>X" "padded_refinement E c divider.width R (map fst ls)"
    "\<forall>(B,q)\<in>set ls. B\<subseteq>R \<and> 2^(2^Suc j)*G.vol B\<le>G.vol X"
    using final[unfolded final_stage_def[OF X stages], simplified stage_answer.case] by blast+
  have fit: "P.deficit(0+j)\<le>L" using stages by simp
  note flat=P.flat_incidence[OF fit, unfolded vol add_0_left P.active_set.simps(1)]
  have rc: "G.vol R \<le> sum_list(map G.vol (map fst ls))"
    by (rule padded_covers_mass[OF facts(3), where mass="(!) mass", unfolded vol])
       (rule G.finite_sub[OF subset_trans[OF facts(2) X(1)]])
  show "G.vol X \<le> sum_list(map (\<lambda>(B,e). G.vol B) xs)" using flat(1) rc
    by (simp add: xs_def frontier_args_def comp_def case_prod_unfold facts(1); linarith)
  have two: "(2::nat)^1 \<le> 2^Suc j" by (rule power_increasing) simp_all
  have four: "(2::nat)^2 \<le> 2^(2^Suc j)" by (rule power_increasing) (use two in simp_all)
  have least: "1 \<le> d div 2" using diam by presburger
  have part: "B\<subseteq>X \<and> 4*G.vol B\<le>G.vol X" if "(B,q)\<in>set ls" for B q
  proof -
    have f: "B\<subseteq>R \<and> 2^(2^Suc j)*G.vol B\<le>G.vol X"
      using bspec[OF facts(4) that] by (simp only: case_prod_conv)
    have sm: "(2::nat)^2 * G.vol B \<le> G.vol X"
      by (rule order_trans[OF mult_le_mono1[OF four]]) (use f in blast)
    show ?thesis using f sm facts(2) by auto
  qed
  show "\<forall>(B,e)\<in>set xs. B\<subseteq>X \<and> 4*G.vol B \<le> G.vol X \<and> 1\<le>e \<and> e\<le>d"
    using part flat(2) least diam by (auto simp: xs_def frontier_args_def split: if_splits)
  show "(\<Sum>(B,e)\<leftarrow>xs. Phi L (G.vol B) e) \<le> Phi L (G.vol X) d"
    using completed_small[OF X stages valid final] by (simp add: xs_def frontier_args_def comp_def case_prod_unfold)
  let ?C="\<lambda>B e. size_diameter_credit (G.vol X) d (G.vol B) e"
  have per: "?C B d \<le> ?C B (divider.param q)" for B q
  proof -
    have "0 < divider.param q" "divider.param q \<le> d" using least diam by auto
    then have "log 2 (real (divider.param q)) \<le> log 2 (real d)" by simp
    then show ?thesis unfolding size_diameter_credit_def by (intro mult_left_mono) simp_all
  qed
  have res: "leaf_credit X ls \<le> (\<Sum>(B,q)\<leftarrow>ls. ?C B (divider.param q))"
    by (simp only: map_map comp_def case_prod_unfold; rule sum_list_mono; rule per)
  show "peeled_credit X j cs + leaf_credit X ls \<le> (\<Sum>(B,e)\<leftarrow>xs. ?C B e)" using res
    by (simp add: P.flat_credit vol xs_def frontier_args_def comp_def case_prod_unfold)
qed
end
end
end
