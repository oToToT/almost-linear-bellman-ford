section \<open>Counting the events and outgoing row lookups in DFS\<close>
theory DFS_Work
  imports Public_Solver
begin

context input_graph
begin

abbreviation "dfs_at i \<equiv> (dfs_step ^^ i) dfs_start"
definition dfs_iterations where "dfs_iterations = (LEAST i. fst (dfs_at i) = [])"

fun dfs_opens_row :: "dfs_state \<Rightarrow> nat" where
  "dfs_opens_row (Discover v # xs,seen,ord) = (if v \<in> set seen then 0 else 1)"
| "dfs_opens_row (Finish v # xs,seen,ord) = 0"
| "dfs_opens_row ([],seen,ord) = 0"

abbreviation "opened i \<equiv> Suc (sum_list (map (\<lambda>j. dfs_opens_row (dfs_at j)) [0..<i]))"
abbreviation "event_count vs \<equiv> sum_list (map (\<lambda>v. Suc (length (heads v))) vs)"

lemma dfs_account:
  assumes "i \<le> dfs_iterations" and state: "dfs_at i = (xs,seen,ord)"
  shows "i + length xs = event_count seen \<and> opened i = length seen"
  using assms
proof (induction i arbitrary: xs seen ord)
  case 0 then show ?case by (auto simp: dfs_start_def)
next
  case (Suc i)
  obtain pending seen0 ord0 where prev: "dfs_at i = (pending,seen0,ord0)" by (cases "dfs_at i")
  have live: "i < dfs_iterations" using Suc.prems(1) by simp
  have "fst (dfs_at i) \<noteq> []" using not_less_Least[OF live[unfolded dfs_iterations_def]] .
  then obtain e qs where pending: "pending=e#qs" by (cases pending) (auto simp: prev)
  have old: "i + length pending = event_count seen0" "opened i = length seen0"
    using Suc.IH[OF less_imp_le[OF live] prev] by auto
  have step: "dfs_step (e#qs,seen0,ord0) = (xs,seen,ord)"
    using Suc.prems(2) by (simp add: prev pending)
  show ?case using old step by (cases e) (auto simp: prev pending split: if_splits)
qed

lemma dfs_stops_at_count: "dfs = Some (dfs_at dfs_iterations)" "fst (dfs_at dfs_iterations) = []"
proof -
  obtain seen ord where run: "dfs=Some ([],seen,ord)" by (rule dfs_final)
  have ex: "\<exists>i. fst (dfs_at i)=[]" using run by (auto simp: dfs_def while_option_def split: if_splits)
  show "fst (dfs_at dfs_iterations)=[]" unfolding dfs_iterations_def by (rule LeastI_ex[OF ex])
  show "dfs=Some (dfs_at dfs_iterations)" using ex by (simp add: dfs_def while_option_def dfs_iterations_def)
qed

lemma head_volume:
  assumes "distinct vs"
  shows "sum_list (map (\<lambda>v. length (heads v)) vs) = length (filter (\<lambda>e. fst e \<in> set vs) es)"
proof -
  have step: "length (filter P (e#edges)) = (if P e then 1 else 0) + length (filter P edges)" for P and e::arc and edges
    by simp
  have count: "(\<Sum>v\<in>set vs. length (filter (\<lambda>e. fst e=v) edges)) = length (filter (\<lambda>e. fst e \<in> set vs) edges)"
    for edges :: "arc list"
  proof (induction edges)
    case Nil then show ?case by simp
  next
    case (Cons e edges) show ?case by (simp only: step sum.distrib Cons.IH; simp)
  qed
  have eq: "length (heads v) = length (filter (\<lambda>e. fst e=v) es)" for v
    unfolding heads_def by (simp add: split_def)
  show ?thesis unfolding eq by (rule count[of es, unfolded sum.distinct_set_conv_list[OF assms]])
qed

lemma dfs_final_invariant:
  assumes "dfs=Some ([],seen,ord)" shows "dfs_inv ([],seen,ord)"
proof -
  obtain vs os where "dfs=Some ([],vs,os)" "dfs_inv ([],vs,os)" by (rule dfs_final)
  with assms show ?thesis by simp
qed

theorem dfs_actual_work:
  assumes run: "dfs=Some ([],seen,ord)"
  shows "dfs_iterations = length seen + length (filter (\<lambda>e. fst e \<in> set seen) es)"
    and "opened dfs_iterations = length seen"
proof -
  have fin: "dfs_at dfs_iterations=([],seen,ord)" using dfs_stops_at_count(1) run by simp
  note acc = dfs_account[OF order_refl fin]
  have distinct: "distinct seen" by (rule dfs_reachable(1)[OF dfs_final_invariant[OF run]])
  have split: "event_count seen=length seen + sum_list (map (\<lambda>v. length (heads v)) seen)"
    by (induction seen) simp_all
  show "dfs_iterations = length seen + length (filter (\<lambda>e. fst e \<in> set seen) es)"
    using acc split head_volume[OF distinct] by simp
  show "opened dfs_iterations=length seen" by (rule conjunct2[OF acc])
qed

corollary dfs_input_work:
  assumes run: "dfs=Some ([],seen,ord)"
  shows "dfs_iterations \<le> 2*length es+1" "opened dfs_iterations \<le> Suc (length es)"
proof -
  have I: "dfs_inv ([],seen,ord)" by (rule dfs_final_invariant[OF run])
  have k: "length seen \<le> Suc (length es)" using compact_counts(1)[OF I] by simp
  show "opened dfs_iterations \<le> Suc (length es)" using dfs_actual_work(2)[OF run] k by simp
  show "dfs_iterations \<le> 2*length es+1" using dfs_actual_work(1)[OF run] k
    length_filter_le[of "\<lambda>e. fst e \<in> set seen" es] by arith
qed


end
end
