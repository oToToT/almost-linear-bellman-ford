section \<open>Mikan's single-source shortest path contract\<close>
theory SSSP_Spec
  imports Main
begin

text \<open>
  The dense and sparse interfaces in \<open>include/mikan/mikan.hpp\<close> accept signed
  64-bit weights. For a valid graph and source, a reachable negative cycle takes
  precedence over distance overflow. Only the final shortest distances must fit
  in a signed 64-bit integer. Walk weights use unbounded integers.
\<close>

subsection \<open>Input graph\<close>

text \<open>Vertices are numbered from zero. Each arc records its tail, head and signed
  weight. Parallel arcs and self-loops are allowed.\<close>

type_synonym arc = "nat \<times> nat \<times> int"

definition fits_signed_64_bits :: "int \<Rightarrow> bool" where
  "fits_signed_64_bits value \<longleftrightarrow> - (2 ^ 63) \<le> value \<and> value \<le> 2 ^ 63 - 1"

definition valid_input_graph :: "nat \<Rightarrow> arc list \<Rightarrow> bool" where
  "valid_input_graph vertex_count arcs \<longleftrightarrow>
     (\<forall>(tail, head, weight) \<in> set arcs.
        tail < vertex_count \<and> head < vertex_count \<and> fits_signed_64_bits weight)"

text \<open>For unbounded weights only the source and the arc endpoints need checking.\<close>

definition valid_unbounded_input :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "valid_unbounded_input vertex_count arcs source \<longleftrightarrow>
     source < vertex_count \<and>
     list_all (\<lambda>(tail, head, _). tail < vertex_count \<and> head < vertex_count) arcs"

subsection \<open>Walks and shortest distances\<close>

fun is_arc_walk :: "arc list \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "is_arc_walk arcs start [] destination \<longleftrightarrow> start = destination"
| "is_arc_walk arcs start ((tail, head, weight) # remaining) destination \<longleftrightarrow>
     (tail, head, weight) \<in> set arcs \<and> tail = start \<and>
     is_arc_walk arcs head remaining destination"

definition walk_weight :: "arc list \<Rightarrow> int" where
  "walk_weight walk = sum_list (map (\<lambda>(_, _, weight). weight) walk)"

definition reachable :: "arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "reachable arcs source vertex \<longleftrightarrow> (\<exists>walk. is_arc_walk arcs source walk vertex)"

definition reachable_negative_cycle :: "arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "reachable_negative_cycle arcs source \<longleftrightarrow>
     (\<exists>vertex cycle. reachable arcs source vertex \<and>
        is_arc_walk arcs vertex cycle vertex \<and> walk_weight cycle < 0)"

definition is_shortest_distance :: "arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> bool" where
  "is_shortest_distance arcs source vertex distance \<longleftrightarrow>
     (\<exists>walk. is_arc_walk arcs source walk vertex \<and> walk_weight walk = distance) \<and>
     (\<forall>walk. is_arc_walk arcs source walk vertex \<longrightarrow> distance \<le> walk_weight walk)"

subsection \<open>One contract for shortest paths\<close>

text \<open>The result has one optional distance per vertex. The predicate
  \<open>distance_fits\<close> specifies which distances the caller can represent.
  The C++ interface uses \<open>fits_signed_64_bits\<close>. The mathematical solver
  accepts every integer.\<close>

datatype shortest_path_result = Negative_Cycle | Overflow | Distances "int option list"

definition correct_distance_label ::
  "(int \<Rightarrow> bool) \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int option \<Rightarrow> bool" where
  "correct_distance_label distance_fits arcs source vertex label \<longleftrightarrow>
     (case label of
        None \<Rightarrow> \<not> reachable arcs source vertex
      | Some distance \<Rightarrow> is_shortest_distance arcs source vertex distance \<and>
          distance_fits distance)"

definition correct_shortest_paths ::
  "(int \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> shortest_path_result \<Rightarrow> bool" where
  "correct_shortest_paths distance_fits vertex_count arcs source answer \<longleftrightarrow>
     (case answer of
        Negative_Cycle \<Rightarrow> reachable_negative_cycle arcs source
      | Overflow \<Rightarrow> \<not> reachable_negative_cycle arcs source \<and>
          (\<exists>vertex distance. is_shortest_distance arcs source vertex distance \<and>
             \<not> distance_fits distance)
      | Distances labels \<Rightarrow> \<not> reachable_negative_cycle arcs source \<and>
          length labels = vertex_count \<and>
          (\<forall>vertex < vertex_count. correct_distance_label distance_fits arcs source vertex (labels ! vertex)))"

abbreviation correct_unbounded_shortest_paths where
  "correct_unbounded_shortest_paths \<equiv> correct_shortest_paths (\<lambda>_. True)"

subsection \<open>Sparse output encoding\<close>

text \<open>Entries are sorted by vertex ID, with no duplicates or out-of-range IDs.
  Looking up each vertex gives the ordinary result. Missing entries become
  \<open>None\<close>, so the same contract checks both reachability and distances.\<close>

datatype sparse_result =
  Sparse_Negative_Cycle | Sparse_Overflow | Sparse_Distances "(nat \<times> int) list"

definition correct_sparse_encoding ::
  "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> sparse_result \<Rightarrow> bool" where
  "correct_sparse_encoding vertex_count arcs source answer \<longleftrightarrow>
     (case answer of
        Sparse_Negative_Cycle \<Rightarrow>
          correct_shortest_paths fits_signed_64_bits vertex_count arcs source Negative_Cycle
      | Sparse_Overflow \<Rightarrow>
          correct_shortest_paths fits_signed_64_bits vertex_count arcs source Overflow
      | Sparse_Distances entries \<Rightarrow>
          sorted (map fst entries) \<and> distinct (map fst entries) \<and>
          (\<forall>vertex \<in> set (map fst entries). vertex < vertex_count) \<and>
          correct_shortest_paths fits_signed_64_bits vertex_count arcs source
            (Distances (map (map_of entries) [0..<vertex_count])))"

subsection \<open>Uniqueness of the answer\<close>

lemma shortest_distance_unique:
  assumes "is_shortest_distance arcs source vertex first"
      and "is_shortest_distance arcs source vertex second"
  shows "first = second"
  using assms unfolding is_shortest_distance_def by (meson order_antisym)

lemma shortest_distance_implies_reachable:
  "is_shortest_distance arcs source vertex distance \<Longrightarrow> reachable arcs source vertex"
  unfolding is_shortest_distance_def reachable_def by blast

lemma walk_ends_in_graph:
  assumes "valid_input_graph vertex_count arcs" "source < vertex_count"
      and "is_arc_walk arcs source walk destination"
  shows "destination < vertex_count"
  using assms by (induction arcs source walk destination rule: is_arc_walk.induct)
    (auto simp: valid_input_graph_def)

lemma correct_distance_label_unique:
  assumes "correct_distance_label distance_fits arcs source vertex first"
      and "correct_distance_label distance_fits arcs source vertex second"
  shows "first = second"
  using assms shortest_distance_unique shortest_distance_implies_reachable
  by (cases first; cases second) (auto simp: correct_distance_label_def)

theorem correct_shortest_paths_unique:
  assumes graph: "valid_input_graph vertex_count arcs" and source: "source < vertex_count"
      and first: "correct_shortest_paths distance_fits vertex_count arcs source first_answer"
      and second: "correct_shortest_paths distance_fits vertex_count arcs source second_answer"
  shows "first_answer = second_answer"
proof -
  have no_overflow: False
    if "correct_shortest_paths distance_fits vertex_count arcs source Overflow"
       "correct_shortest_paths distance_fits vertex_count arcs source (Distances labels)" for labels
  proof -
    from that(1) obtain vertex distance where
      shortest: "is_shortest_distance arcs source vertex distance" and
      overflow: "\<not> distance_fits distance"
      unfolding correct_shortest_paths_def by auto
    have "vertex < vertex_count"
      using shortest walk_ends_in_graph[OF graph source] unfolding is_shortest_distance_def by blast
    with that(2) have "correct_distance_label distance_fits arcs source vertex (labels ! vertex)"
      unfolding correct_shortest_paths_def by auto
    then obtain reported where
      "is_shortest_distance arcs source vertex reported" "distance_fits reported"
      using shortest_distance_implies_reachable[OF shortest]
      by (auto simp: correct_distance_label_def split: option.splits)
    with shortest overflow show False using shortest_distance_unique by blast
  qed
  have same_labels: "left = right"
    if "correct_shortest_paths distance_fits vertex_count arcs source (Distances left)"
       "correct_shortest_paths distance_fits vertex_count arcs source (Distances right)" for left right
    using that by (intro nth_equalityI) (auto simp: correct_shortest_paths_def
      intro: correct_distance_label_unique)
  from first second no_overflow same_labels show ?thesis
    by (cases first_answer; cases second_answer) (auto simp: correct_shortest_paths_def)
qed

end
