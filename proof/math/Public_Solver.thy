section \<open>The solver contract on the input edge list\<close>
theory Public_Solver
  imports Dense_Probe Sparse_Solver
begin

context input_graph
begin

lemma compact_counts:
  assumes I: "dfs_inv ([],seen,ord)"
  defines "ns \<equiv> rev seen"
  shows "length ns \<le> Suc (length es)" "length (records ns) \<le> length es"
proof -
  note d = dfs_reachable[OF I]
  have distinct: "distinct ns" and live: "set ns = {v. reachable es source v}"
    using d(1,6) by (simp_all add: ns_def)
  let ?heads = "map (fst \<circ> snd) es"
  have ends: "set ns \<subseteq> insert source (set ?heads)"
  proof
    fix v assume "v \<in> set ns"
    then obtain p where p: "is_arc_walk es source p v" using live unfolding reachable_def by blast
    show "v \<in> insert source (set ?heads)"
    proof (cases p rule: rev_cases)
      case Nil then show ?thesis using p by simp
    next
      case (snoc xs e)
      obtain u y w where e: "e = (u,y,w)" by (cases e)
      have mem: "(u,v,w) \<in> set es" using p by (auto simp: snoc e walk_snoc_iff)
      then show ?thesis by (force simp: image_iff)
    qed
  qed
  have "length ns = card (set ns)" using distinct_card[OF distinct] by simp
  also have "\<dots> \<le> card (insert source (set ?heads))" by (rule card_mono[OF _ ends]) simp
  also have "\<dots> \<le> Suc (card (set ?heads))" by (simp add: card_insert_if)
  also have "\<dots> \<le> Suc (length es)" using card_length[of ?heads] by simp
  finally show "length ns \<le> Suc (length es)" .
  let ?keys = "map (\<lambda>(u,v,w). (u,v)) (records ns)"
  let ?input = "map (\<lambda>(u,v,w). (compact_id ns u,compact_id ns v)) es"
  have subset: "set ?keys \<subseteq> set ?input"
  proof
    fix uv assume "uv \<in> set ?keys"
    then obtain i j w where rec: "(i,j,w) \<in> set (records ns)" "uv = (i,j)" by auto
    then obtain v where h: "i < length ns" "v \<in> set (heads (ns ! i))" "j = compact_id ns v"
      by (auto simp: record_iff)
    obtain a where "(ns ! i,v,a) \<in> set es" using h(2) by (auto simp: head_iff)
    then show "uv \<in> set ?input" using compact_id_nth[OF distinct h(1)] rec(2) h(3)
      by (auto simp: image_iff intro!: bexI[of _ "(ns ! i,v,a)"])
  qed
  have "length (records ns) = card (set ?keys)"
    using distinct_card[OF record_keys[OF distinct live]] by simp
  also have "\<dots> \<le> card (set ?input)" by (rule card_mono[OF _ subset]) simp
  also have "\<dots> \<le> length es" using card_length[of ?input] by simp
  finally show "length (records ns) \<le> length es" .
qed

lemma input_fits:
  assumes "Suc (length es) < 2^62"
  shows compact_fits
proof -
  obtain seen ord where run: "dfs = Some ([],seen,ord)" and I: "dfs_inv ([],seen,ord)" by (rule dfs_final)
  show ?thesis using compact_counts[OF I] assms by (simp add: compact_fits_def run)
qed

theorem public_solver_correct:
  assumes "Suc (length es) < 2^62"
  shows "\<exists>r. dense_solve = Some r \<and> correct_shortest_paths fits_signed_64_bits n es source r"
    and "\<exists>r. sparse_solve = Some r \<and> correct_sparse_encoding n es source r"
  using dense_solve_correct[OF input_fits[OF assms]] sparse_solve_correct[OF input_fits[OF assms]] by simp_all

end

end
