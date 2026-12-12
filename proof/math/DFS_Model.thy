section \<open>Depth-first discovery of the reachable component\<close>
theory DFS_Model
  imports Reachable_Compaction
begin

datatype dfs_event = Discover nat | Finish nat
type_synonym dfs_state = "dfs_event list \<times> nat list \<times> nat list"

fun discoveries where
  "discoveries [] = {}"
| "discoveries (Discover v # xs) = insert v (discoveries xs)"
| "discoveries (Finish v # xs) = discoveries xs"

fun finishes where
  "finishes [] = []"
| "finishes (Discover v # xs) = finishes xs"
| "finishes (Finish v # xs) = v # finishes xs"

lemma dfs_events [simp]:
  "discoveries (map Discover vs @ xs) = set vs \<union> discoveries xs"
  "finishes (map Discover vs @ xs) = finishes xs"
  by (induction vs) auto

locale dfs_data =
  fixes n :: nat and es :: "arc list" and source :: nat
begin

definition heads :: "nat \<Rightarrow> nat list" where
  "heads u = map (\<lambda>(_,v,_). v) (filter (\<lambda>(x,_,_). x = u) es)"

definition dfs_start :: dfs_state where
  "dfs_start = (map Discover (heads source) @ [Finish source], [source], [])"

fun dfs_step :: "dfs_state \<Rightarrow> dfs_state" where
  "dfs_step (Discover v # xs, seen, ord) =
     (if v \<in> set seen then (xs,seen,ord)
      else (map Discover (heads v) @ Finish v # xs, v # seen, ord))"
| "dfs_step (Finish v # xs, seen, ord) = (xs,seen,v # ord)"
| "dfs_step ([],seen,ord) = ([],seen,ord)"

definition dfs where "dfs = while_option (\<lambda>s. fst s \<noteq> []) dfs_step dfs_start"

end

locale input_graph = dfs_data +
  assumes wf: "valid_input_graph n es" and valid: "source < n"
begin

lemma head_iff: "v \<in> set (heads u) \<longleftrightarrow> (\<exists>w. (u,v,w) \<in> set es)"
  by (auto simp: heads_def image_iff split: prod.splits)

lemma head_valid: "v \<in> set (heads u) \<Longrightarrow> v < n"
  using wf unfolding head_iff valid_input_graph_def by fastforce

lemma live_head: "reachable es x u \<Longrightarrow> v \<in> set (heads u) \<Longrightarrow> reachable es x v"
  unfolding reachable_def head_iff using walk_snoc_arc by blast

definition dfs_inv :: "dfs_state \<Rightarrow> bool" where
  "dfs_inv s \<longleftrightarrow> (case s of (xs,seen,ord) \<Rightarrow>
     distinct seen \<and> seen \<noteq> [] \<and> last seen = source \<and> source \<in> set seen
     \<and> (\<forall>v \<in> set seen \<union> discoveries xs. reachable es source v \<and> v < n)
     \<and> (\<forall>u\<in>set seen. set (heads u) \<subseteq> set seen \<union> discoveries xs)
     \<and> distinct (ord @ finishes xs) \<and> set (ord @ finishes xs) = set seen)"

lemma dfs_initial: "dfs_inv dfs_start"
proof -
  have r: "reachable es source source" unfolding reachable_def by (intro exI[of _ "[]"]) simp
  show ?thesis using r valid live_head[OF r] head_valid by (auto simp: dfs_inv_def dfs_start_def)
qed

lemma dfs_step_inv:
  assumes I: "dfs_inv s"
  shows "dfs_inv (dfs_step s)"
proof -
  obtain xs seen ord where s: "s = (xs,seen,ord)" by (cases s)
  show ?thesis
  proof (cases xs)
    case Nil then show ?thesis using I by (simp add: s)
  next
    case (Cons ev tl)
    show ?thesis using I unfolding s Cons by (cases ev)
      (auto simp: dfs_inv_def subset_iff split: if_splits intro: live_head head_valid)
  qed
qed

text \<open>Each as-yet undiscovered vertex pays for its outgoing discovery events and
  its finish event. Each event processed decreases the remaining work by at least one.\<close>

definition dfs_fuel :: "dfs_state \<Rightarrow> nat" where
  "dfs_fuel s = (case s of (xs, seen, ord) \<Rightarrow>
     length xs + (\<Sum>v\<in>{..<n} - set seen. Suc (length (heads v))))"

lemma dfs_progress:
  assumes "dfs_inv s" "fst s \<noteq> []"
  shows "dfs_fuel (dfs_step s) < dfs_fuel s"
proof -
  obtain ev xs seen ord where s: "s = (ev # xs,seen,ord)"
    using assms(2) by (cases s; cases "fst s") auto
  show ?thesis
  proof (cases ev)
    case (Finish v) then show ?thesis by (simp add: s dfs_fuel_def)
  next
    case (Discover v)
    show ?thesis
    proof (cases "v \<in> set seen")
      case True then show ?thesis by (simp add: s Discover dfs_fuel_def)
    next
      case False
      have v: "v \<in> {..<n} - set seen" using False assms(1) by (simp add: dfs_inv_def s Discover)
      have eq: "{..<n} - insert v (set seen) = ({..<n} - set seen) - {v}" by blast
      have sum: "(\<Sum>u\<in>{..<n} - set seen. Suc (length (heads u))) =
        Suc (length (heads v)) + (\<Sum>u\<in>({..<n} - set seen) - {v}. Suc (length (heads u)))"
        by (rule sum.remove) (use v in auto)
      show ?thesis using False sum by (simp add: s Discover dfs_fuel_def eq)
    qed
  qed
qed

lemma dfs_final:
  obtains seen ord where "dfs = Some ([],seen,ord)" "dfs_inv ([],seen,ord)"
proof -
  let ?g = "\<lambda>s::dfs_state. fst s \<noteq> []"
  have wf: "wf {(t,s). (dfs_inv s \<and> ?g s) \<and> t = dfs_step s}"
    by (rule wf_subset[OF wf_measure[of dfs_fuel]]) (auto intro!: dfs_progress)
  obtain s where run: "while_option ?g dfs_step dfs_start = Some s"
    using wf_while_option_Some[OF wf _ dfs_initial] dfs_step_inv by blast
  have I: "dfs_inv s" using while_option_rule[of dfs_inv ?g dfs_step] run dfs_initial dfs_step_inv by blast
  have "fst s = []" using while_option_stop[OF run] by simp
  then show thesis using I run that by (cases s) (auto simp: dfs_def)
qed

lemma dfs_reachable:
  assumes I: "dfs_inv ([],seen,ord)"
  shows "distinct seen" "distinct ord" "set ord = set seen" "seen \<noteq> []" "last seen = source"
    "set seen = {v. reachable es source v}"
proof -
  show "distinct seen" "distinct ord" "set ord = set seen" "seen \<noteq> []" "last seen = source"
    using I by (simp_all add: dfs_inv_def)
  have live: "\<And>v. v \<in> set seen \<Longrightarrow> reachable es source v" and src: "source \<in> set seen"
    and closed: "\<And>u v w. u \<in> set seen \<Longrightarrow> (u,v,w) \<in> set es \<Longrightarrow> v \<in> set seen"
    using I by (auto simp: dfs_inv_def subset_iff head_iff)
  have ends: "v \<in> set seen" if "is_arc_walk es u p v" "u \<in> set seen" for u p v
    using that
  proof (induction p arbitrary: u)
    case Nil then show ?case by simp
  next
    case (Cons e p)
    obtain a b w where e: "e = (a,b,w)" by (cases e)
    have step: "(u,b,w) \<in> set es" "is_arc_walk es b p v" using Cons.prems(1) by (auto simp: e)
    show ?case by (rule Cons.IH[OF step(2) closed[OF Cons.prems(2) step(1)]])
  qed
  show "set seen = {v. reachable es source v}" using live src ends unfolding reachable_def by blast
qed

end

end
