section \<open>Compacting parallel edges\<close>
theory Input_Graph
  imports DFS_Model Adjacency_Rows
begin

definition compact_id where "compact_id ns v = the (map_of (zip ns [0..<length ns]) v)"

lemma compact_id_nth:
  assumes "distinct ns" "i < length ns"
  shows "compact_id ns (ns ! i) = i"
  using map_of_zip_nth[of ns "[0..<length ns]" i] assms by (simp add: compact_id_def)

lemma compact_id_member:
  assumes "distinct ns" "v \<in> set ns"
  shows "compact_id ns v < length ns" "ns ! compact_id ns v = v"
proof -
  obtain i where i: "i < length ns" "ns ! i = v" using assms(2) by (auto simp: in_set_conv_nth)
  show "compact_id ns v < length ns" "ns ! compact_id ns v = v"
    using compact_id_nth[OF assms(1) i(1)] i by simp_all
qed

context input_graph
begin

definition weights_between where
  "weights_between u v = image (\<lambda>(_,_,w). w) {e \<in> set es. fst e = u \<and> fst (snd e) = v}"

lemma weights_between_iff: "w \<in> weights_between u v \<longleftrightarrow> (u,v,w) \<in> set es"
  by (auto simp: weights_between_def image_iff)

definition records :: "nat list \<Rightarrow> arc list" where
  "records ns = concat (map (\<lambda>i. map (\<lambda>v. (i, compact_id ns v, Min (weights_between (ns ! i) v)))
                      (rev (remdups (rev (heads (ns ! i)))))) [0..<length ns])"

lemma record_iff: "(i,j,w) \<in> set (records ns) \<longleftrightarrow>
    i < length ns \<and> (\<exists>v\<in>set (heads (ns ! i)). j = compact_id ns v \<and> w = Min (weights_between (ns ! i) v))"
  by (auto simp: records_def)

lemma least_edge:
  assumes "v \<in> set (heads u)"
  shows "(u,v,Min (weights_between u v)) \<in> set es"
    "(u,v,w) \<in> set es \<Longrightarrow> Min (weights_between u v) \<le> w"
proof -
  have f: "finite (weights_between u v)" by (simp add: weights_between_def)
  have ne: "weights_between u v \<noteq> {}" using assms unfolding head_iff by (metis weights_between_iff empty_iff)
  show "(u,v,Min (weights_between u v)) \<in> set es" using Min_in[OF f ne] unfolding weights_between_iff .
  show "(u,v,w) \<in> set es \<Longrightarrow> Min (weights_between u v) \<le> w" by (rule Min_le[OF f]) (simp add: weights_between_iff)
qed

lemma records_rep:
  assumes distinct: "distinct ns" and nz: "ns \<noteq> []" "ns ! 0 = source"
    and live: "set ns = {v. reachable es source v}"
  shows "compact_graph n es source ns (records ns)"
proof -
  have closed: "v \<in> set ns" if "i < length ns" "v \<in> set (heads (ns ! i))" for v i
    using live_head[of source "ns ! i" v] nth_mem[OF that(1)] live that(2) by blast
  show ?thesis
  proof unfold_locales
    show "valid_input_graph n es" "source < n" by (rule wf, rule valid)
    show "distinct ns" "ns \<noteq> []" "ns ! 0 = source" by (rule distinct, rule nz(1), rule nz(2))
    show "\<And>i. i < length ns \<Longrightarrow> reachable es source (ns ! i)" using live nth_mem by blast
    show "i < length ns \<and> j < length ns \<and> (ns ! i, ns ! j,w) \<in> set es"
      if rec: "(i,j,w) \<in> set (records ns)" for i j w
    proof -
      obtain v where h: "i < length ns" "v \<in> set (heads (ns ! i))" "j = compact_id ns v" "w = Min (weights_between (ns ! i) v)"
        using rec by (auto simp: record_iff)
      show ?thesis using compact_id_member[OF distinct closed[OF h(1,2)]] h least_edge(1)[OF h(2)] by simp
    qed
    show "\<exists>j w'. (i,j,w') \<in> set (records ns) \<and> ns ! j = v \<and> w' \<le> w"
      if i: "i < length ns" and e: "(ns ! i,v,w) \<in> set es" for i v w
    proof -
      have h: "v \<in> set (heads (ns ! i))" using e by (auto simp: head_iff)
      have rec: "(i,compact_id ns v,Min (weights_between (ns ! i) v)) \<in> set (records ns)"
        using i h by (auto simp: record_iff)
      show ?thesis using rec compact_id_member(2)[OF distinct closed[OF i h]] least_edge(2)[OF h e] by blast
    qed
  qed
qed

lemma record_keys:
  assumes "distinct ns" "set ns = {v. reachable es source v}"
  shows "distinct (map (\<lambda>(u,v,w). (u,v)) (records ns))"
proof -
  have closed: "v \<in> set ns" if "i < length ns" "v \<in> set (heads (ns ! i))" for v i
    using live_head[of source "ns ! i" v] nth_mem[OF that(1)] assms(2) that(2) by blast
  have inj: "inj_on (compact_id ns) (set (heads (ns ! i)))" if i: "i < length ns" for i
    by (rule inj_onI) (metis compact_id_member(2)[OF assms(1)] closed[OF i])
  let ?vs = "\<lambda>i. rev (remdups (rev (heads (ns ! i))))"
  let ?row = "\<lambda>i. map (\<lambda>v. (i, compact_id ns v)) (?vs i)"
  have eq: "map (\<lambda>(u,v,w). (u,v)) (records ns) = concat (map ?row [0..<length ns])"
    by (simp add: records_def map_concat comp_def)
  show ?thesis unfolding eq
  proof (rule distinct_flat_rows)
    show "distinct [0..<length ns]" by simp
    fix i assume "i \<in> set [0..<length ns]"
    then have I: "inj_on (compact_id ns) (set (?vs i))" using inj[of i] by simp
    show "distinct (?row i)" using I by (simp add: distinct_map inj_on_def)
  next
    fix i j :: nat assume "i \<noteq> j"
    then show "set (?row i) \<inter> set (?row j) = {}" by auto
  qed
qed

end

end
