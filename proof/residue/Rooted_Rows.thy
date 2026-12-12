section \<open>Discovery order in the compact input\<close>
theory Rooted_Rows imports Residue_Scan "Mikan_Math.Solver" begin

definition after_rows where
  "after_rows seen es = (\<lambda>x. seen x \<or> (\<exists>u z. (u,x,z)\<in>set es))"

lemma rooted_append:
  "rooted_order seen (es@fs) = (rooted_order seen es \<and> rooted_order (after_rows seen es) fs)"
proof (induction es arbitrary: seen)
  case Nil show ?case by (simp add: after_rows_def)
next
  case (Cons a es)
  obtain u v z where a: "a=(u,v,z)" by (cases a)
  have eq: "after_rows seen ((u,v,z)#es)=after_rows (seen(v:=True)) es"
    by (rule ext; auto simp: a after_rows_def fun_upd_apply)
  show ?case by (simp only: a append_Cons rooted_order.simps Cons.IH eq conj_assoc)
qed

lemma rooted_row: "seen u \<Longrightarrow> rooted_order seen (map (\<lambda>i. (u,to!i,w!i)) indices)"
  by (induction indices arbitrary: seen) (auto simp: fun_upd_apply)

lemma rooted_arcs:
  assumes tree: "\<And>v. 0<v \<Longrightarrow> v<n \<Longrightarrow> \<exists>u<v. \<exists>z. (u,v,z)\<in>set(arcs n st to w)"
  shows "rooted_order (\<lambda>v. v=0) (arcs n st to w)"
proof -
  have "rooted_order (\<lambda>v. v=0) (arcs k st to w)" if "k\<le>n" for k
  using that proof (induction k)
    case 0 show ?case by (simp add: arcs_def)
  next
    case (Suc k)
    have k: "k<n" using Suc.prems by simp
    have seen: "after_rows (\<lambda>v. v=0) (arcs k st to w) k"
    proof (cases "k=0")
      case True then show ?thesis by (simp add: after_rows_def)
    next
      case False
      then obtain u z where "u<k" "(u,k,z)\<in>set(arcs n st to w)" using tree[OF _ k] by blast
      then show ?thesis by (auto simp: after_rows_def in_arcs)
    qed
    show ?case using Suc.IH[OF less_imp_le[OF k]] rooted_row[where seen="after_rows (\<lambda>v. v=0) (arcs k st to w)" and u=k and to=to and w=w and indices="out_edges st k", OF seen]
      by (simp add: arcs_def rooted_append)
  qed
  then show ?thesis by simp
qed

fun discovery_chain :: "arc list \<Rightarrow> nat list \<Rightarrow> bool" where
  "discovery_chain es [] = True"
| "discovery_chain es (v#xs) = (discovery_chain es xs \<and> (xs=[] \<or> (\<exists>u\<in>set xs. \<exists>z. (u,v,z)\<in>set es)))"

lemma discovery_parent:
  assumes "discovery_chain es xs" "0<i" "i<length xs"
  shows "\<exists>j<i. \<exists>z. (rev xs!j,rev xs!i,z)\<in>set es"
using assms proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "i<length xs")
    case True
    have chain: "discovery_chain es xs" using Cons.prems(1) by simp
    obtain j z where j: "j<i" "(rev xs!j,rev xs!i,z)\<in>set es"
      using Cons.IH[OF chain Cons.prems(2) True] by blast
    have "j<length xs" using j(1) True by simp
    then show ?thesis using j True
      by (intro exI[of _ j] conjI exI[of _ z]; simp add: nth_append)
  next
    case False
    have i: "i=length xs" and ne: "xs\<noteq>[]" using Cons.prems(2,3) False by auto
    obtain u z where u: "u\<in>set(rev xs)" "(u,x,z)\<in>set es" using Cons.prems(1) ne by auto
    obtain j where j: "j<length xs" "rev xs!j=u" using u(1)[unfolded in_set_conv_nth] by (metis length_rev)
    then show ?thesis using u(2) by (intro exI[of _ j] conjI exI[of _ z]; simp add: i nth_append)
  qed
qed

context input_graph
begin
definition pending_parents where
  "pending_parents s = (case s of (evs,seen,ord) \<Rightarrow> discovery_chain es seen \<and>
     (\<forall>v\<in>discoveries evs. \<exists>u\<in>set seen. \<exists>z. (u,v,z)\<in>set es))"

lemma dfs_chain:
  assumes run: "dfs=Some (evs,seen,ord)"
  shows "discovery_chain es seen"
proof -
  have init: "pending_parents dfs_start" by (auto simp: pending_parents_def dfs_start_def head_iff)
  have step: "pending_parents (dfs_step s)" if "pending_parents s" for s
  proof -
    obtain xs vs os where s: "s=(xs,vs,os)" by (cases s)
    show ?thesis
    proof (cases xs)
      case Nil then show ?thesis using that by (simp add: s)
    next
      case (Cons e tl)
      then show ?thesis using that unfolding s by (cases e; auto simp: pending_parents_def Cons head_iff split: if_splits)
    qed
  qed
  have "pending_parents (evs,seen,ord)" by (rule while_option_rule[where P=pending_parents and c=dfs_step and b="\<lambda>s. fst s\<noteq>[]", OF _ run[unfolded dfs_def] init]) (auto intro: step)
  then show ?thesis by (simp add: pending_parents_def)
qed

text \<open>Removing a parallel arc preserves its ordered pair of endpoints.
  The first retained arc to a vertex may therefore have a different weight
  from the original DFS edge. Its tail still has a smaller compact ID.\<close>
lemma compact_parent:
  assumes run: "dfs=Some ([],seen,ord)" and v: "0<v" "v<length seen"
  defines "ns \<equiv> rev seen"
  shows "\<exists>u<v. \<exists>z. (u,v,z)\<in>set (records ns)"
proof -
  obtain u z where u: "u<v" "(ns!u,ns!v,z)\<in>set es"
    using discovery_parent[OF dfs_chain[OF run] v] by (auto simp: ns_def)
  obtain ds os where f: "dfs=Some ([],ds,os)" "dfs_inv ([],ds,os)" by (rule dfs_final)
  have dist: "distinct ns" using dfs_reachable(1)[OF f(2)] f(1) run by (simp add: ns_def)
  have uv: "u<length ns" "v<length ns" using u(1) v by (simp_all add: ns_def)
  have id: "compact_id ns (ns!v)=v" by (rule compact_id_nth[OF dist uv(2)])
  have "(u,v,Min(weights_between (ns!u) (ns!v)))\<in>set(records ns)"
    unfolding record_iff by (intro conjI uv(1) bexI[of _ "ns!v"]; use u(2) id in \<open>auto simp: head_iff\<close>)
  then show ?thesis using u(1) by blast
qed

theorem compact_rows_rooted:
  assumes run: "dfs=Some ([],seen,ord)"
    and cs_def: "cs=records (rev seen)" and N_def: "N=length seen"
    and rows_def: "rows=edge_rows N (tails cs)" and ids_def: "ids=concat rows"
    and raw_def: "raw=map ((!) (weights cs)) ids"
  shows "rooted_order (\<lambda>v. v=0) (arcs N (offsets rows) (map ((!) (targets cs)) ids) raw)"
proof (rule rooted_arcs)
  fix v assume v: "0<v" "v<N"
  obtain u z where u: "u<v" "(u,v,z)\<in>set cs" using compact_parent[OF run v(1) v(2)[unfolded N_def]] by (auto simp: cs_def)
  obtain i where i: "i<length cs" "cs!i=(u,v,z)" using u(2) by (auto simp: in_set_conv_nth)
  have key: "tails cs!i=u" "targets cs!i=v" by (simp_all add: i)
  have ub: "u<N" using u v by arith
  have "i\<in> image ((!) ids) (set(out_edges (offsets rows) u))"
    using row_member[OF ub, of "tails cs"] i(1) key(1) by (simp add: ids_def rows_def)
  then obtain e where e: "e\<in>set(out_edges (offsets rows) u)" "ids!e=i" by auto
  have len: "length rows=N" by (simp add: rows_def edge_rows_def)
  have k: "Suc u\<le>length rows" using len ub by arith
  have t: "offsets rows!Suc u \<le> offsets rows!length rows"
    by (rule sorted_nth_mono[OF offsets_properties(3) k]) (simp add: offsets_properties(1))
  have ee: "e<offsets rows!Suc u" using e(1) by (simp add: out_edges_def)
  have "e<length ids" using less_le_trans[OF ee t] by (simp add: ids_def offsets_properties(4))
  then have dest: "(map ((!) (targets cs)) ids)!e=v" by (simp add: e key)
  show "\<exists>u<v. \<exists>z. (u,v,z)\<in>set(arcs N (offsets rows) (map ((!) (targets cs)) ids) raw)"
    unfolding in_arcs by (intro exI[of _ u] conjI u(1) exI[of _ "raw!e"] exI[of _ e];
      use e ub dest in auto)
qed
end
end
