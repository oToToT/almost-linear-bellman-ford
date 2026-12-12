section \<open>Specification: single-source shortest paths with 64-bit weights\<close>
theory SSSP_Spec
  imports Main
begin

text \<open>
  This theory is the contract. It imports only \<open>Main\<close>, and every other theory in
  this session is checked by Isabelle against the definitions below. To trust the
  verified solver, a reader must check that these definitions say what the C++ API
  promises, and nothing else. They mirror \<open>include/mikan/almost_linear.hpp\<close>:

  \<^item> The solver reports a reachable negative cycle exactly when one exists.
  \<^item> Otherwise it throws \<open>std::overflow_error\<close> exactly when some finite shortest
    distance lies outside the signed 64-bit range.
  \<^item> Otherwise every vertex gets its exact shortest distance from the source, or is
    marked unreachable.
\<close>

subsection \<open>Signed 64-bit range\<close>

definition int64_min :: int where "int64_min = - (2 ^ 63)"
definition int64_max :: int where "int64_max = 2 ^ 63 - 1"

definition in_int64 :: "int \<Rightarrow> bool" where
  "in_int64 x \<longleftrightarrow> int64_min \<le> x \<and> x \<le> int64_max"

subsection \<open>Graphs, walks and weights\<close>

text \<open>
  Vertices are \<open>{0..<n}\<close>. An arc is a triple \<open>(tail, head, weight)\<close>. Parallel arcs and
  self-loops are allowed. A walk may repeat vertices and arcs.
\<close>

type_synonym arc = "nat \<times> nat \<times> int"

definition wf_graph :: "nat \<Rightarrow> arc list \<Rightarrow> bool" where
  "wf_graph n es \<longleftrightarrow> (\<forall>(u, v, w) \<in> set es. u < n \<and> v < n \<and> in_int64 w)"

fun walk :: "arc list \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "walk es u [] v \<longleftrightarrow> u = v"
| "walk es u ((a, b, w) # p) v \<longleftrightarrow> (a, b, w) \<in> set es \<and> a = u \<and> walk es b p v"

definition weight :: "arc list \<Rightarrow> int" where
  "weight p = sum_list (map (\<lambda>(_, _, w). w) p)"

definition reachable :: "arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "reachable es s v \<longleftrightarrow> (\<exists>p. walk es s p v)"

definition reachable_negative_cycle :: "arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "reachable_negative_cycle es s \<longleftrightarrow>
     (\<exists>v c. reachable es s v \<and> walk es v c v \<and> weight c < 0)"

text \<open>\<open>d\<close> is the shortest distance to \<open>v\<close>: some walk has weight \<open>d\<close> and none is lighter.\<close>

definition is_distance :: "arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> bool" where
  "is_distance es s v d \<longleftrightarrow>
     (\<exists>p. walk es s p v \<and> weight p = d) \<and> (\<forall>p. walk es s p v \<longrightarrow> d \<le> weight p)"

subsection \<open>Results\<close>

datatype result =
  Negative_Cycle
| Overflow
| Distances "int option list"  \<comment> \<open>\<open>None\<close> marks an unreachable vertex\<close>

definition sssp_correct :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> result \<Rightarrow> bool" where
  "sssp_correct n es s r \<longleftrightarrow> (case r of
     Negative_Cycle \<Rightarrow> reachable_negative_cycle es s
   | Overflow \<Rightarrow> \<not> reachable_negative_cycle es s
       \<and> (\<exists>v d. is_distance es s v d \<and> \<not> in_int64 d)
   | Distances ds \<Rightarrow> \<not> reachable_negative_cycle es s \<and> length ds = n
       \<and> (\<forall>v < n. case ds ! v of
            None \<Rightarrow> \<not> reachable es s v
          | Some d \<Rightarrow> is_distance es s v d \<and> in_int64 d))"

subsection \<open>Sanity checks on the specification\<close>

text \<open>These lemmas do not constrain the solver. They show the contract is not vacuous.\<close>

lemma is_distance_unique:
  assumes "is_distance es s v d" "is_distance es s v d'"
  shows "d = d'"
  using assms unfolding is_distance_def by (meson order_antisym)

lemma walk_ends_in_graph:
  assumes "wf_graph n es" "s < n" "walk es s p v"
  shows "v < n"
  using assms(3,2)
proof (induction p arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons e p)
  obtain a b w where [simp]: "e = (a, b, w)" by (cases e)
  from Cons.prems have "(a, b, w) \<in> set es" "walk es b p v" by auto
  with assms(1) have "b < n" unfolding wf_graph_def by auto
  with Cons.IH \<open>walk es b p v\<close> show ?case by blast
qed

lemma is_distance_reachable: "is_distance es s v d \<Longrightarrow> reachable es s v"
  unfolding is_distance_def reachable_def by blast

text \<open>At most one result is correct, so the contract determines the answer.\<close>

theorem sssp_correct_unique:
  assumes "wf_graph n es" "s < n"
    and "sssp_correct n es s r" "sssp_correct n es s r'"
  shows "r = r'"
proof -
  have no_overflow_with_distances: False
    if "sssp_correct n es s Overflow" "sssp_correct n es s (Distances ds)" for ds
  proof -
    from that(1) obtain v d where D: "is_distance es s v d" "\<not> in_int64 d"
      unfolding sssp_correct_def by auto
    then have "v < n"
      using walk_ends_in_graph[OF assms(1,2)] unfolding is_distance_def by blast
    with that(2) have
      "case ds ! v of None \<Rightarrow> \<not> reachable es s v | Some d \<Rightarrow> is_distance es s v d \<and> in_int64 d"
      unfolding sssp_correct_def by auto
    moreover have "reachable es s v"
      using D(1) by (rule is_distance_reachable)
    ultimately obtain d' where "is_distance es s v d'" "in_int64 d'"
      by (auto split: option.splits)
    with D show False using is_distance_unique by blast
  qed
  have same_distances: "ds = ds'"
    if "sssp_correct n es s (Distances ds)" "sssp_correct n es s (Distances ds')" for ds ds'
  proof (rule nth_equalityI)
    show "length ds = length ds'" using that unfolding sssp_correct_def by simp
  next
    fix v assume "v < length ds"
    with that have "v < n" unfolding sssp_correct_def by simp
    with that have
      A: "case ds ! v of None \<Rightarrow> \<not> reachable es s v | Some d \<Rightarrow> is_distance es s v d" and
      B: "case ds' ! v of None \<Rightarrow> \<not> reachable es s v | Some d \<Rightarrow> is_distance es s v d"
      unfolding sssp_correct_def by (auto split: option.splits)
    show "ds ! v = ds' ! v"
      using A B is_distance_unique is_distance_reachable
      by (cases "ds ! v"; cases "ds' ! v") auto
  qed
  show ?thesis
    using assms(3,4) no_overflow_with_distances same_distances
    by (cases r; cases r') (auto simp: sssp_correct_def)
qed

end
