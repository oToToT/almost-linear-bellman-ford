section \<open>Charging merge edges to the compact adjacency rows\<close>
theory Merge_Incidence
  imports Merge_Copy_Work Stable_Rows
begin

lemma occurrences_as_filter:
  "count_list (map f xs) x = length (filter (\<lambda>i. f i=x) xs)"
  by (induction xs) simp_all

context merge_graph
begin

lemma region_indices_distinct: "distinct (concat (map region_edges [0..<n]))"
proof (rule distinct_flat_rows)
  show "distinct [0..<n]" by simp
  show "distinct (region_edges i)" for i by (simp add: region_edges_def out_edges_def)
  fix i j assume ij: "i\<in>set [0..<n]" "j\<in>set [0..<n]" "i\<noteq>j"
  have sizes: "i<length vs" "j<length vs" using ij by (simp_all add: n_def)
  have inside: "vs!i<N" "vs!j<N" using vsN nth_mem[OF sizes(1)] nth_mem[OF sizes(2)] by auto
  have different: "vs!i \<noteq> vs!j" using vsd sizes ij(3) nth_eq_iff_index_eq by metis
  have disjoint: "set (out_edges st x) \<inter> set (out_edges st y) = {}" if "x<y" "y<N" for x y
  proof -
    have "st!Suc x \<le> st!y" using that csr by (intro sorted_nth_mono) auto
    then show ?thesis by (auto simp: out_edges_def)
  qed
  show "set (region_edges i) \<inter> set (region_edges j) = {}"
    using inside different disjoint[of "vs!i" "vs!j"] disjoint[of "vs!j" "vs!i"]
    unfolding region_edges_def by (cases "vs!i<vs!j") auto
qed

lemma incident_degree:
  assumes u: "u<n"
  shows "incident_count u \<le> deg st (vs!u) + count_list to (vs!u)"
proof -
  let ?idxs = "concat (map region_edges [0..<n])"
  let ?tag = "\<lambda>u e. (u,index!(to!e),cst!(eid!e))"
  have tail: "count_list (map fst (concat (map (\<lambda>v. map (?tag v) (region_edges v)) xs))) u =
    count_list xs u * length (region_edges u)" for xs
    by (induction xs) (simp_all add: comp_def occurrences_as_filter algebra_simps)
  have one: "u<h \<Longrightarrow> count_list [0..<h] u = 1" for h by (induction h) (auto simp: less_Suc_eq)
  have out: "count_list (map fst edges) u \<le> deg st (vs!u)"
    using u length_filter_le[of "\<lambda>e. member (to!e)" "out_edges st (vs!u)"]
    unfolding edges_def tail one[OF u] by (simp add: region_edges_def deg_def)
  have heads: "map (fst \<circ> snd) edges = map (\<lambda>e. index!(to!e)) ?idxs"
    by (simp add: edges_def map_concat comp_def)
  have members: "e<length to \<and> to!e\<in>set vs" if mem: "e\<in>set ?idxs" for e
  proof -
    obtain v where v: "v<n" "e\<in>set (region_edges v)" using mem by auto
    have x: "vs!v<N" using vsN nth_mem[OF v(1)[unfolded n_def]] by auto
    have "st!Suc (vs!v) \<le> st!N" using x csr by (intro sorted_nth_mono) auto
    then show ?thesis using region_edge[OF v] csr by (auto simp: out_edges_def)
  qed
  let ?chosen = "filter (\<lambda>e. index!(to!e)=u) ?idxs"
  let ?all = "filter (\<lambda>e. to!e=vs!u) [0..<length to]"
  have "set ?chosen \<subseteq> set ?all" using members vs_index by (auto; metis atLeastLessThan_iff le0)
  then have "card (set ?chosen) \<le> card (set ?all)" by (rule card_mono[rotated]) simp
  note card_le = this
  have ds: "distinct ?chosen" "distinct ?all" using region_indices_distinct by simp_all
  have le: "length ?chosen \<le> length ?all" using card_le by (simp only: distinct_card[OF ds(1)] distinct_card[OF ds(2)])
  have "count_list to (vs!u) = length ?all"
    using occurrences_as_filter[of "(!) to" "[0..<length to]" "vs!u"] by (simp add: map_nth)
  then show ?thesis using le out unfolding incident_count_def heads occurrences_as_filter by simp
qed

text \<open>The two calls of the compact row builder share the same edge IDs.
  Thus the number of occurrences of an endpoint in the forward neighbor array
  equals its reverse row length, including multiplicities.\<close>

lemma forward_count_reverse_degree:
  assumes len: "length ef=length et" and ef: "\<And>i. i<length ef \<Longrightarrow> ef!i<N"
    and et: "\<And>i. i<length et \<Longrightarrow> et!i<N"
    and fwd: "packed_adjacency N ef et = (st,eid,to)"
    and revrows: "packed_adjacency N et ef = (rst,rid,rto)" and v: "v<N"
  shows "count_list to v = deg rst v"
proof -
  interpret F: row_layout N ef by unfold_locales (rule ef)
  interpret B: row_layout N et by unfold_locales (rule et)
  have ids: "mset F.flat = mset [0..<length et]"
    using edge_ids(1)[OF ef] len distinct_edge_ids[of N ef]
    by (intro iffD1[OF set_eq_iff_mset_eq_distinct]) auto
  have vals: "mset to = mset et"
  proof -
    have "to = map ((!) et) F.flat" using fwd by (auto simp: packed_adjacency_def Let_def)
    then have "mset to = mset (map ((!) et) [0..<length et])" by (simp add: ids)
    then show ?thesis by (simp add: map_nth)
  qed
  have count: "count_list (xs::nat list) v = count (mset xs) v" for xs by (induction xs) simp_all
  have c: "count_list to v = length (B.prefix (length et) v)"
    using occurrences_as_filter[of "(!) et" "[0..<length et]" v] by (simp add: count vals B.prefix_def map_nth)
  show ?thesis using c revrows B.starts_Suc[OF v]
    by (simp add: packed_adjacency_def Let_def deg_def out_edges_def)
qed

theorem cursor_advances_compact_degrees:
  assumes len: "length ef=length et" and ef: "\<And>i. i<length ef \<Longrightarrow> ef!i<N"
    and et: "\<And>i. i<length et \<Longrightarrow> et!i<N"
    and fwd: "packed_adjacency N ef et = (st,eid,to)"
    and revrows: "packed_adjacency N et ef = (rst,rid,rto)"
  shows "(\<Sum>(u,v,w)\<leftarrow>edges. length (copies u) + length (copies v)) \<le>
    (\<Sum>child\<leftarrow>children. \<Sum>x\<leftarrow>fst child. deg st x + deg rst x)"
proof -
  have contained: "set (fst child) \<subseteq> set vs" if mem: "child\<in>set children" for child
  proof -
    obtain j where j: "j<length children" "child=children!j" using mem by (auto simp: in_set_conv_nth)
    show ?thesis using ch[of j] j by (simp add: cvs_def m_def)
  qed
  have local: "incident_count (index!x) \<le> deg st x + deg rst x" if x: "x\<in>set vs" for x
    using incident_degree[OF conjunct1[OF vs_index[OF x]]] vs_index[OF x] vsN x
      forward_count_reverse_degree[OF len ef et fwd revrows, of x] by auto
  show ?thesis unfolding cursor_advances_by_child
    by (intro sum_list_mono) (use local contained in blast)
qed

lemma region_edge_count:
  "length edges \<le> (\<Sum>x\<leftarrow>vs. deg st x)"
proof -
  have row: "length (region_edges u) \<le> deg st (vs!u)" for u
    unfolding region_edges_def deg_def by (rule length_filter_le)
  have gather: "map (\<lambda>u. deg st (vs!u)) [0..<n] = map (deg st) vs"
    by (rule nth_equalityI) (simp_all add: n_def)
  show ?thesis using sum_list_mono[of "[0..<n]" "\<lambda>u. length (region_edges u)" "\<lambda>u. deg st (vs!u)", OF row]
    by (simp add: edges_def length_concat comp_def gather)
qed

end
end
