section \<open>Charging merge cursor advances to vertex copies\<close>
theory Merge_Copy_Work
  imports Merge_Model
begin

lemma sum_copy_counts_swap:
  "sum_list (map (count_list xs) ys) = sum_list (map (count_list ys) xs)"
proof (induction xs)
  case Nil then show ?case by (induction ys) auto
next
  case (Cons x xs)
  have "sum_list (map (count_list (x#xs)) ys) = count_list ys x + sum_list (map (count_list xs) ys)"
    by (induction ys) (auto simp: add_ac)
  then show ?case by (simp only: Cons.IH list.map sum_list.Cons)
qed

context merge_ctx
begin

lemma copies_count: "length (copies u) = count_list orig u"
proof -
  have count: "length (filter (\<lambda>i. orig!i=u) ix) = count_list (map ((!) orig) ix) u" for ix
    by (induction ix) auto
  show ?thesis by (simp add: copies_def K_def count map_nth)
qed

definition incident_count where
  "incident_count u = count_list (map fst edges) u + count_list (map (fst \<circ> snd) edges) u"

text \<open>Both sides count multiplicities. Each physical edge charges the copies of both
  endpoints, including both charges for a self-loop. The same sum can be taken over the
  actual children and their vertices, with no bound on the number of overlapping children.\<close>

theorem cursor_advances_by_child:
  "(\<Sum>(u,v,w)\<leftarrow>edges. length (copies u) + length (copies v)) =
    (\<Sum>child\<leftarrow>children. \<Sum>x\<leftarrow>fst child. incident_count (index!x))"
proof -
  have edge_sum: "(\<Sum>(u,v,w)\<leftarrow>es. length (copies u) + length (copies v)) =
      sum_list (map (count_list orig) (map fst es)) +
      sum_list (map (count_list orig) (map (fst \<circ> snd) es))" for es :: "arc list"
    by (induction es) (auto simp: copies_count add_ac)
  have groups: "sum_list (map (count_list (map fst edges)) xs) +
      sum_list (map (count_list (map (fst \<circ> snd) edges)) xs) = sum_list (map incident_count xs)" for xs
    by (induction xs) (auto simp: incident_count_def comp_def add_ac)
  have original: "orig = concat (map (\<lambda>child. map ((!) index) (fst child)) children)"
    unfolding orig_def cvs_def m_def by (rule arg_cong[of _ _ concat], rule nth_equalityI) simp_all
  have expand: "sum_list (map incident_count (concat (map (\<lambda>child. map ((!) index) (fst child)) ch))) =
      (\<Sum>child\<leftarrow>ch. \<Sum>x\<leftarrow>fst child. incident_count (index!x))" for ch :: "(nat list \<times> int list) list"
    by (induction ch) (simp_all add: comp_def)
  show ?thesis
    apply (subst edge_sum)
    apply (subst sum_copy_counts_swap[of orig "map fst edges"])
    apply (subst sum_copy_counts_swap[of orig "map (fst \<circ> snd) edges"])
    apply (subst groups)
    apply (subst original)
    by (rule expand)
qed

end
end
