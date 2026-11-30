section \<open>Charging a generated merge to its parent and child volumes\<close>
theory Merge_Region_Work
  imports Merge_Region
begin

context merge_graph
begin

abbreviation "piece_volume rst xs \<equiv> (\<Sum>v\<leftarrow>xs. Suc (deg st v + deg rst v))"

lemma region_budget_parts:
  "Sum_any(the_acost (region_merge_budget + Abstract_Cost.cost ''store'' 1)) =
   Sum_any(the_acost region_setup_budget) + Sum_any(the_acost (child_merge_budget + Abstract_Cost.cost ''store'' 1))"
proof -
  have wf_setup: "wfR2 region_setup_budget"
    unfolding region_index_cost_def gather_cost_def region_pass_cost_def region_row_charge_def region_arc_charge_def
      member_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (auto simp: wfR2_costmult intro!: wfR2_sum_list wfR2_add)
  show ?thesis unfolding add.assoc[of region_setup_budget] using wf_setup child_merge_components_finite
    by (simp only: sum_credits_add wfR2_add child_merge_budget_def wfR2_cost)
qed

theorem region_merge_volume_credits:
  assumes len: "length ef=length et" and ef: "\<And>i. i<length ef \<Longrightarrow> ef!i<N"
    and et: "\<And>i. i<length et \<Longrightarrow> et!i<N"
    and fwd: "packed_adjacency N ef et = (st,eid,to)"
    and revrows: "packed_adjacency N et ef = (rst,rid,rto)"
  defines "x \<equiv> piece_volume rst vs" and "y \<equiv> (\<Sum>child\<leftarrow>children. piece_volume rst (fst child))"
  shows "Sum_any(the_acost (region_merge_budget + Abstract_Cost.cost ''store'' 1)) \<le>
         200*(1+x+y) + round_limit*(400*(1+x+y))"
proof -
  let ?out="\<lambda>xs. sum_list (map (deg st) xs)"
  let ?inc="\<lambda>xs. (\<Sum>v\<leftarrow>xs. deg st v+deg rst v)"
  have vols: "length xs \<le> piece_volume rst xs" "?out xs \<le> piece_volume rst xs"
      "?inc xs \<le> piece_volume rst xs" for xs
    by (induction xs) auto
  have child_sum: "(\<Sum>j\<leftarrow>[0..<m]. f (cvs j)) = (\<Sum>c\<leftarrow>children. f (fst c))" for f :: "nat list \<Rightarrow> nat"
  proof -
    have "map (\<lambda>j. f (cvs j)) [0..<m] = map (f \<circ> fst) children"
      by (rule nth_equalityI) (simp_all add: m_def cvs_def)
    then show ?thesis by (simp add: comp_def)
  qed
  have labels: "n\<le>x" using vols(1)[of vs] by (simp add: n_def x_def)
  have H: "length edges\<le>x" using region_edge_count vols(2)[of vs] unfolding x_def by arith
  have rows: "map (\<lambda>u. deg st (vs!u)) [0..<n]=map (deg st) vs"
    by (rule nth_equalityI) (simp_all add: n_def)
  have copies: "K\<le>y" unfolding len_orig base_def child_sum y_def by (intro sum_list_mono vols)
  have m: "m\<le>y" using child_bucket_formula bucket_count copies by arith
  have arcs: "length merge_links\<le>y"
  proof -
    have ca: "length merge_links \<le> (\<Sum>j\<leftarrow>[0..<m]. ?out (cvs j))"
      by (simp only: length_map length_concat copy_arc_count)
    also have "\<dots> = (\<Sum>c\<leftarrow>children. ?out(fst c))" by (rule child_sum)
    also have "\<dots> \<le> y" unfolding y_def by (intro sum_list_mono vols)
    finally show ?thesis .
  qed
  have inc: "(\<Sum>child\<leftarrow>children. \<Sum>v\<leftarrow>fst child. incident_count(index!v))\<le>y"
  proof -
    have "(\<Sum>child\<leftarrow>children. \<Sum>v\<leftarrow>fst child. incident_count(index!v)) \<le> (\<Sum>c\<leftarrow>children. ?inc(fst c))"
      unfolding cursor_advances_by_child[symmetric] by (rule cursor_advances_compact_degrees; fact)
    also have "\<dots>\<le>y" unfolding y_def by (intro sum_list_mono vols)
    finally show ?thesis .
  qed
  have per: "48*nbk + 92*K + 95*length merge_links + 25*n + 18*length edges + 48 \<le> 400*(1+x+y)"
      proof -
    have B: "nbk\<le>1+2*x+4*y"
      by (rule order.trans[OF bucket_count]) (intro add_mono mult_le_mono2 order_refl labels copies)
    have "48*nbk+92*K+95*length merge_links+25*n+18*length edges+48 \<le>
      48*(1+2*x+4*y)+92*y+95*y+25*x+18*x+48"
      by (intro add_mono mult_le_mono2 order_refl B copies arcs labels H)
    also have "\<dots> \<le> 400*(1+x+y)" by (simp add: algebra_simps; linarith)
    finally show ?thesis .
  qed
  have fixed: "Sum_any(the_acost region_setup_budget) + 23*n + 69*K + 24 * m + length merge_links + 44*length edges +
       90*(\<Sum>child\<leftarrow>children. \<Sum>v\<leftarrow>fst child. incident_count(index!v)) + 120 \<le> 200*(1+x+y)"
    unfolding region_setup_credits rows
    apply (rule order.trans[where b="36*x+46*x+x+19+23*x+69*y+24*y+y+44*x+90*y+120"])
     apply (intro add_mono mult_le_mono2 order_refl labels copies m H arcs inc vols(2)[of vs, folded x_def])
    by (simp add: algebra_simps; linarith)
  show ?thesis unfolding region_budget_parts
    using child_merge_credits fixed mult_le_mono2[OF per, of round_limit] by linarith
qed

end
end
