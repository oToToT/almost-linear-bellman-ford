section \<open>Stable counting and scattering into compact rows\<close>
theory Stable_Rows
  imports Adjacency_Rows
begin

locale row_layout =
  fixes n :: nat and keys :: "nat list"
  assumes key_range: "\<And>i. i < length keys \<Longrightarrow> keys!i < n"
begin

abbreviation "rows \<equiv> edge_rows n keys"
abbreviation "starts \<equiv> offsets rows"
abbreviation "flat \<equiv> concat rows"
abbreviation "m \<equiv> length keys"

definition prefix where "prefix i u = filter (\<lambda>j. keys!j=u) [0..<i]"
definition slot where "slot i = starts!(keys!i) + length (prefix i (keys!i))"

lemma prefix_Suc: "prefix (Suc i) u = prefix i u @ (if keys!i=u then [i] else [])"
  by (simp add: prefix_def)
lemma prefix_full: "u<n \<Longrightarrow> prefix m u = rows!u"
  by (simp add: prefix_def edge_rows_def edge_row_def)
lemma prefix_len: "length (prefix i u) \<le> i" using length_filter_le[of "(\<lambda>j. keys!j=u)" "[0..<i]"] by (simp add: prefix_def)
lemma flat_len: "length flat = m" by (rule edge_ids(2)[OF key_range])
lemma starts_len: "length starts = Suc n" using offsets_properties(1)[of rows] by (simp add: edge_rows_def)
lemma starts_zero: "starts!0 = 0" by (rule offsets_properties)
lemma starts_end: "starts!n = m" using offsets_properties(4)[of rows] flat_len by (simp add: edge_rows_def)
lemma starts_Suc: "u<n \<Longrightarrow> starts!Suc u = starts!u + length (prefix m u)"
  using offset_nth[of "Suc u" rows] offset_nth[of u rows] prefix_full[of u]
  by (simp add: edge_rows_def take_Suc_conv_app_nth)
lemma starts_bound: "u\<le>n \<Longrightarrow> starts!u \<le> m"
  using sorted_nth_mono[OF offsets_properties(3)[of rows], of u n] starts_len starts_end by simp

lemma slot_spec:
  assumes i: "i<m"
  shows "slot i < m" "flat!(slot i) = i"
proof -
  let ?u = "keys!i"
  let ?h = "length (prefix i ?u)"
  have split: "[0..<m] = [0..<Suc i] @ [Suc i..<m]"
    using upt_add_eq_append[of 0 "Suc i" "m - Suc i"] i by (simp del: upt_Suc add: Suc_le_eq[symmetric])
  have row: "rows!?u = prefix i ?u @ i # filter (\<lambda>j. keys!j=?u) [Suc i..<m]"
    unfolding prefix_full[OF key_range[OF i], symmetric] prefix_def
    by (subst split) simp
  have u: "?u<n" using key_range[OF i] .
  have ix: "?h < length (rows!?u)" and elem_at: "rows!?u!?h=i" by (simp_all add: row)
  have hi: "starts!Suc ?u = starts!?u + length (rows!?u)" using starts_Suc[OF u] prefix_full[OF u] by simp
  have "slot i < starts!Suc ?u" using ix unfolding slot_def hi by simp
  then show "slot i < m" using starts_bound[of "Suc ?u"] u by simp
  have sz: "?u < length rows" using u by (simp add: edge_rows_def)
  note elem = arg_cong[OF row_positions[OF sz], of "\<lambda>xs. xs!?h"]
  show "flat!(slot i) = i" using elem ix elem_at by (simp add: slot_def out_edges_def hi)
qed

lemma slot_inverse:
  assumes p: "p<m" shows "flat!p<m" "slot (flat!p) = p"
proof -
  show i: "flat!p<m" using nth_mem[of p flat] p flat_len edge_ids(1)[OF key_range] by auto
  show "slot (flat!p) = p" using slot_spec[OF i] p flat_len distinct_edge_ids[of n keys]
    by (metis nth_eq_iff_index_eq)
qed

end
end
