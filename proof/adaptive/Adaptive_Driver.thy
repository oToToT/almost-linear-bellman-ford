section \<open>Work certificate for either outcome of the deterministic restart driver\<close>
theory Adaptive_Driver imports Adaptive_Work begin


text \<open>A short probe can need the fallback only when the general shell
  guarantee is strictly larger. This supplies the power-of-two stage index
  used by the driver, even though the implementation clamps its cutoff at two.\<close>
lemma fallback_parameters:
  assumes needed: "384*L < max (384*L) (25*L*bits(L-1))"
  obtains j where "16 \<le> L" "2^Suc j = stage_cutoff L" "2^Suc j \<le> L" "max 2 (stage_cutoff L) = stage_cutoff L"
proof -
  have big: "15 < bits (L-1)"
  proof (rule ccontr)
    assume "\<not> 15 < bits(L-1)"
    then have "25*L*bits(L-1) \<le> 25*L*15" by (intro mult_left_mono) simp_all
    then show False using needed by arith
  qed
  have pos: "0 < L-1" using big by (cases "L-1") auto
  have ex: "(2::nat)^8 \<le> 2^(bits(L-1)-1)" by (rule power_increasing) (use big in auto)
  have large: "256 \<le> L" using order_trans[OF ex two_power_bits_le[OF pos]] by simp
  have large16: "16 \<le> L" using large by arith
  have bl: "8 < bits L"
  proof (rule ccontr)
    assume "\<not> 8 < bits L"
    then have "(2::nat)^bits L \<le> 2^8" by (intro power_increasing) auto
    then show False using large less_two_power_bits[of L] by simp
  qed
  have k: "1 < stage_cutoff L" using cutoff_bounds(3)[OF large16] bl by arith
  obtain j where j: "bits ((bits L-1) div 4)-1 = Suc j"
    using k by (cases "bits ((bits L-1) div 4)-1") (auto simp: stage_cutoff_def)
  have eq: "(2::nat)^Suc j = stage_cutoff L" by (simp only: stage_cutoff_def j)
  have "stage_cutoff L \<le> (2::nat)^(4*stage_cutoff L)"
    by (rule order_trans[of _ "4*stage_cutoff L"]) (simp_all add: less_imp_le)
  then have "2^Suc j \<le> L" using cutoff_bounds(2)[OF large16] eq by linarith
  then show thesis using that[of j] eq large16 k by simp
qed
lemma adaptive_padded_union:
  "padded_refinement E c t P cs \<Longrightarrow> \<Union>(set cs)=P"
  by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)

context csr_regions
begin

context fixes X :: "nat set" and j Q :: nat
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and stages: "(2::nat)^Suc j \<le> L"
    and large: "16 \<le> L" and cut: "(2::nat)^Suc j = stage_cutoff L" and q: "Q^2 \<le> L"
    and scale: "D = d div 32"
begin

abbreviation "tries \<equiv> (2::nat)^(2^Suc j)"
abbreviation "search_units \<equiv> restart_allowance (attempt_cost X j) tries (next_stage X j) [] * Q +
    restart_allowance (visits X j) tries (next_stage X j) [] + 2 * tries * G.vol X * Q"
abbreviation "heavy_credit u i \<equiv> size_diameter_credit (G.vol X) d (G.vol (outer_pieces X u ! i))
    (if i=1 then real (d div 2) else real d)"

lemma heavy_work_certificate:
  assumes final: "final_stage X j cs (Ambient_Heavy u)"
  defines "ys \<equiv> map G.vol (outer_pieces X u)"
  shows "real (search_units + 24576 * L * (G.vol X + sum_list ys))
    \<le> real L * (800000 * (\<Sum>i\<leftarrow>[0..<3]. heavy_credit u i))"
proof -
  let ?xs="outer_pieces X u"
  have geo: "32*D \<le> d" by (simp add: scale)
  note h=completed_heavy[OF X stages geo final]
  have len: "length ?xs=3" by (simp add: outer_pieces_def Let_def split: prod.splits)
  have vol: "sum ((!) mass) = G.vol" by (rule ext) (simp only: G.vol_def)
  have cover: "G.vol X \<le> sum_list ys"
    using padded_covers_mass[OF h(1) G.finite_sub[OF X(1)], where mass="(!) mass"]
    by (simp only: ys_def vol)
  have sub: "B \<subseteq> X" if "B \<in> set ?xs" for B
    using adaptive_padded_union[OF h(1)] that by blast
  have le: "G.vol (?xs!i) \<le> G.vol X" if "i<3" for i
    by (rule G.vol_mono[OF sub X(1)]) (use that len in simp)
  let ?C="(\<Sum>i\<leftarrow>[0..<3]. heavy_credit u i)"
  have masses: "sum_list ys = (\<Sum>i\<leftarrow>[0..<3]. G.vol (?xs!i))"
  proof -
    have idx: "map ((!) ?xs) [0..<3] = ?xs" using map_nth[of ?xs] by (simp only: len)
    show ?thesis using arg_cong[OF idx, of "\<lambda>ws. sum_list (map G.vol ws)"]
      by (simp only: ys_def map_map comp_def)
  qed
  have indices: "[0..<3::nat] = [0,1,2]" by (simp add: numeral_eq_Suc)
  have ys: "sum_list ys \<le> 3 * G.vol X"
    unfolding masses using le[of 0] le[of 1] le[of 2] by (simp add: indices; linarith)
  have prices: "G.vol (?xs!i) / 8 \<le> heavy_credit u i" if "i<3" for i
  proof -
    have fit: "i=0 \<or> i=1 \<or> i=2" using that by arith
    have pos: "1 \<le> d div 2" using diam by presburger
    have out: "8 * G.vol (?xs ! 0) \<le> 7 * G.vol X" "8 * G.vol (?xs ! 2) \<le> 7 * G.vol X"
      using h(3,4) by simp_all
    have half: "2 * (d div 2) \<le> d" by presburger
    have hreal: "2 * real (d div 2) \<le> real d"
      using of_nat_mono[OF half, where 'a=real] by simp
    have ore: "8*real(G.vol(?xs!0)) \<le> 7*real(G.vol X)" "8*real(G.vol(?xs!2)) \<le> 7*real(G.vol X)"
      using of_nat_mono[OF out(1), where 'a=real] of_nat_mono[OF out(2), where 'a=real] by simp_all
    show ?thesis
      by (rule child_pays_mass) (use le[OF that] pos diam hreal ore fit in \<open>auto split: if_splits\<close>)
  qed
  have pay: "real (G.vol X) \<le> 8 * ?C"
    using prices[of 0] prices[of 1] prices[of 2] cover[unfolded masses]
    by (simp add: indices; linarith)
  have cap: "search_units \<le> 616 * G.vol X * L"
    by (rule construction_with_ambient_searches[OF X stages large cut q])
  have bill: "search_units + 24576 * L * (G.vol X + sum_list ys) \<le> 100000 * L * G.vol X"
    using cap mult_left_mono[OF ys, of "24576 * L"] by (simp add: algebra_simps; linarith)
  have cast: "real (search_units + 24576 * L * (G.vol X + sum_list ys)) \<le> 100000 * real L * real (G.vol X)"
    using of_nat_mono[OF bill, where 'a=real] by simp
  from cast mult_left_mono[OF pay, of "100000 * real L"]
  show ?thesis by (simp add: algebra_simps)
qed

definition plan_priced where
  "plan_priced cs ans = (case ans of Add_Center B u out \<Rightarrow> False
     | Ambient_Heavy u \<Rightarrow> real (search_units + 24576 * L * (G.vol X + sum_list(map G.vol (outer_pieces X u))))
        \<le> real L * (800000 * (\<Sum>i\<leftarrow>[0..<3]. heavy_credit u i))
     | Small_Frontier R ls \<Rightarrow> real (search_units + 6400 * L * stored_inputs X j cs +
          64 * max (384*L) (25*L*bits(L-1)) * (G.vol R + sum_list(map G.vol (map fst ls))))
        \<le> real L * (26212 * peeled_credit X j cs + 62258 * leaf_credit X ls) + 4 * real L * real (G.vol X))"

text \<open>Obtain the plan and its bound from the run starting with no centers.
  The small outcome uses each computed stage's incidence, while the heavy
  outcome is billed for its actual three children.\<close>
theorem priced_driver:
  obtains cs ans where
    "run_stages tries (next_stage X j) [] = Some (cs,ans)" "history X j cs" "final_stage X j cs ans"
    "plan_priced cs ans"
proof -
  obtain cs ans where run: "run_stages tries (next_stage X j) [] = Some(cs,ans)"
    and valid: "history X j cs" and final: "final_stage X j cs ans"
    using initial_run[OF X stages] by blast
  have "plan_priced cs ans"
  proof (cases ans)
    case (Add_Center B u out) then show ?thesis using final by (simp add: plan_priced_def final_stage_def[OF X stages])
  next
    case (Ambient_Heavy u) then show ?thesis using heavy_work_certificate[OF final[unfolded Ambient_Heavy]] by (simp add: plan_priced_def)
  next
    case (Small_Frontier R ls)
    note small= computed_small_work[OF X stages large cut q valid final[unfolded Small_Frontier]]
    have bound: "G.vol X * tries * (2^Suc j) * Q \<le> 2 * G.vol X * L"
      unfolding cut using radix_construction_budget[OF large, of 0 "G.vol X" Q] q by simp
    have base: "G.vol X * tries * 1 * Q \<le> G.vol X * tries * (2^Suc j) * Q"
      by (intro mult_le_mono1 mult_le_mono2) simp
    have extra: "2 * tries * G.vol X * Q \<le> 4 * G.vol X * L"
      using mult_le_mono2[OF order_trans[OF base bound], of 2] by (simp add: algebra_simps)
    show ?thesis using add_mono[OF small of_nat_mono[OF extra, where 'a=real]]
      by (simp add: plan_priced_def Small_Frontier algebra_simps)
  qed
  then show thesis using that run valid final by blast
qed

end
end
end
