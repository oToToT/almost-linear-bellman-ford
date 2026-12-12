section \<open>From the public edge list to shortest-path labels\<close>
theory Solver
  imports Input_Graph
begin

locale adjacency =
  fixes N :: nat and key other :: "nat list"
  assumes lens: "length other = length key"
    and kr: "\<And>i. i < length key \<Longrightarrow> key ! i < N"
    and vr: "\<And>i. i < length key \<Longrightarrow> other ! i < N"
begin
abbreviation "rows \<equiv> edge_rows N key"
abbreviation "ids \<equiv> concat rows"
abbreviation "st \<equiv> offsets rows"
abbreviation "dest \<equiv> map ((!) other) ids"

lemma id_len: "length ids = length key" by (rule edge_ids(2)[OF kr])
lemma id_range: "e < length ids \<Longrightarrow> ids ! e < length key"
  using nth_mem[of _ ids] edge_ids(1)[OF kr] by auto
lemma layout: "length st = Suc N" "st ! 0 = 0" "sorted st" "st ! N = length dest" "length ids = length dest"
  using offsets_properties[of rows] by (simp_all add: edge_rows_def)
lemma heads: "e < length dest \<Longrightarrow> dest ! e < N \<and> ids ! e < length key"
  using id_range vr by simp
lemma member: "u < N \<Longrightarrow> e \<in> set (out_edges st u) \<Longrightarrow> key ! (ids ! e) = u \<and> other ! (ids ! e) = dest ! e"
proof -
  assume u: "u < N" and e: "e \<in> set (out_edges st u)"
  have v: "ids ! e \<in> image ((!) ids) (set (out_edges st u))" using e by blast
  have key: "key ! (ids ! e) = u" using v row_member[OF u, of key] by simp
  have csr: "csr N st dest (replicate (length ids) 0)" unfolding csr_def using layout(1-4) heads by (simp only: length_replicate length_map) blast
  have idx: "e < length dest" by (rule out_edges_bound[OF csr u e])
  show ?thesis using idx key by simp
qed
lemma covers: "i < length key \<Longrightarrow> \<exists>e\<in>set (out_edges st (key ! i)). ids ! e = i"
proof -
  assume i: "i < length key"
  have "i \<in> image ((!) ids) (set (out_edges st (key ! i)))"
    unfolding row_member[OF kr[OF i], of key] using i by simp
  then show ?thesis by blast
qed
end

abbreviation tails :: "arc list \<Rightarrow> nat list" where "tails cs \<equiv> map fst cs"
abbreviation targets :: "arc list \<Rightarrow> nat list" where "targets cs \<equiv> map (fst \<circ> snd) cs"
abbreviation weights :: "arc list \<Rightarrow> int list" where "weights cs \<equiv> map (snd \<circ> snd) cs"

definition compact_run where
  "compact_run N cs ord =
    (let ef = tails cs; et = targets cs;
         (st0,oi,to0) = packed_adjacency N ef et;
         (st1,ii,to1) = packed_adjacency N et ef
     in scaling_graph.compact_solve N st0 to0 oi st1 to1 ii ef et (weights cs) ord)"

definition compact_run_with where
  "compact_run_with core N cs ord =
    (let ef = tails cs; et = targets cs;
         (st0,oi,to0) = packed_adjacency N ef et;
         (st1,ii,to1) = packed_adjacency N et ef
     in core N st0 to0 oi st1 to1 ii ef et (weights cs) ord)"

context input_graph
begin

definition solve_compacted_with where
  "solve_compacted_with core = (case dfs of None \<Rightarrow> None | Some (_,seen,ord) \<Rightarrow>
    let ns = rev seen; cs = records ns in
    map_option (Pair ns)
       (compact_run_with core (length ns) cs (map (compact_id ns) ord)))"

definition solve_compacted where
  "solve_compacted = (case dfs of None \<Rightarrow> None | Some (_,seen,ord) \<Rightarrow>
    let ns = rev seen; cs = records ns in
    map_option (Pair ns)
       (compact_run (length ns) cs (map (compact_id ns) ord)))"

definition solve where
  "solve = map_option (\<lambda>(ns,r). compact_graph.restore n ns r) solve_compacted"

text \<open>The size checks describe the compact data passed to the existing 64-bit
  array kernels. Public vertex IDs may range over a much larger declared universe.\<close>

definition compact_fits where
  "compact_fits \<longleftrightarrow> (case dfs of None \<Rightarrow> False | Some (_,seen,_) \<Rightarrow>
       length seen < 2^62 \<and> Suc (length (records (rev seen))) < 2^62)"

lemma solve_compacted_with_correct:
  assumes fits: compact_fits
    and core: "\<And>N st to ids rst rto rids ef et w ord.
      scaling_graph N st to ids rst rto rids ef et w ord \<Longrightarrow>
      (\<And>v. v<N \<Longrightarrow> reachable (arcs N st to (scaling_graph.w0 to ids w)) 0 v) \<Longrightarrow>
      \<exists>r. f N st to ids rst rto rids ef et w ord = Some r \<and>
        correct_shortest_paths fits_signed_64_bits N (arcs N st to (scaling_graph.w0 to ids w)) 0 r"
  shows "\<exists>ns A r. solve_compacted_with f = Some (ns,r) \<and> compact_graph n es source ns A
                  \<and> correct_shortest_paths fits_signed_64_bits (length ns) A 0 r"
proof -
  obtain seen ord where dfs: "dfs = Some ([],seen,ord)" and I: "dfs_inv ([],seen,ord)"
    by (rule dfs_final)
  let ?ns = "rev seen"
  let ?N = "length ?ns"
  let ?cs = "records ?ns"
  let ?ef = "tails ?cs" and ?et = "targets ?cs" and ?w = "weights ?cs"
  let ?ord = "map (compact_id ?ns) ord"
  note d = dfs_reachable[OF I]
  have distinct: "distinct ?ns" and ne: "?ns \<noteq> []" and first: "?ns ! 0 = source"
    using d(1,4,5) by (simp_all add: hd_conv_nth[symmetric] hd_rev)
  have live: "set ?ns = {v. reachable es source v}" using d(6) by simp
  interpret C: compact_graph n es source ?ns ?cs by (rule records_rep[OF distinct ne first live])
  have entry: "(?ef ! i, ?et ! i, ?w ! i) = ?cs ! i" if "i < length ?cs" for i
    using that by (simp add: case_prod_beta)
  have facts: "?ef ! i < ?N" "?et ! i < ?N" "fits_signed_64_bits (?w ! i)" if i: "i < length ?cs" for i
  proof -
    have mem: "(?ef ! i,?et ! i,?w ! i) \<in> set ?cs" using entry[OF i] nth_mem[OF i] by simp
    note l = C.lift_edge[OF mem]
    show "?ef ! i < ?N" "?et ! i < ?N" "fits_signed_64_bits (?w ! i)" using l wf unfolding valid_input_graph_def by fastforce+
  qed
  interpret F: adjacency ?N ?ef ?et by unfold_locales (simp_all only: length_map; assumption | rule facts)+
  interpret B: adjacency ?N ?et ?ef by unfold_locales (simp_all only: length_map; assumption | rule facts)+
  have order_set: "set ?ord = {..<?N}"
  proof (rule set_eqI)
    fix i
    have ord: "set ord = set ?ns" using d(3) by simp
    show "(i \<in> set ?ord) = (i \<in> {..<?N})"
    proof
      assume "i \<in> set ?ord"
      then show "i \<in> {..<?N}" using compact_id_member(1)[OF distinct] ord by auto
    next
      assume "i \<in> {..<?N}"
      then have "i < ?N" by simp
      then show "i \<in> set ?ord" using nth_mem[of i ?ns] compact_id_nth[OF distinct, of i] ord by force
    qed
  qed
  have ord_dist: "distinct ?ord" using compact_id_member(2)[OF distinct] d(2,3)
    unfolding distinct_map inj_on_def by (metis set_rev)
  have lens: "length ?ef = length ?w" "length ?et = length ?w" by simp_all
  have bounds: "0 < ?N" "?N < 2^62" "Suc (length ?cs) < 2^62"
    using ne fits dfs unfolding compact_fits_def by simp_all
  interpret S: scaling_graph ?N F.st F.dest F.ids B.st B.dest B.ids ?ef ?et ?w ?ord
  proof unfold_locales
    show "length F.st = Suc ?N" "F.st ! 0 = 0" "sorted F.st" "F.st ! ?N = length F.dest" "length F.ids = length F.dest"
      by (rule F.layout)+
    show "length B.st = Suc ?N" "B.st ! 0 = 0" "sorted B.st" "B.st ! ?N = length B.dest" "length B.ids = length B.dest"
      by (rule B.layout)+
    show "\<And>e. e < length F.dest \<Longrightarrow> F.dest ! e < ?N \<and> F.ids ! e < length ?w"
      "\<And>e. e < length B.dest \<Longrightarrow> B.dest ! e < ?N \<and> B.ids ! e < length ?w" using F.heads B.heads by (simp_all only: length_map)
    show "length ?ef = length ?w" "length ?et = length ?w" by (rule lens)+
    show "\<And>i. i < length ?w \<Longrightarrow> ?ef ! i < ?N \<and> ?et ! i < ?N" using facts(1,2) by (simp only: length_map)
    show "\<And>x e. x < ?N \<Longrightarrow> e \<in> set (out_edges F.st x) \<Longrightarrow> ?ef ! (F.ids ! e) = x \<and> ?et ! (F.ids ! e) = F.dest ! e" by (rule F.member)
    show "\<And>y e. y < ?N \<Longrightarrow> e \<in> set (out_edges B.st y) \<Longrightarrow> ?et ! (B.ids ! e) = y \<and> ?ef ! (B.ids ! e) = B.dest ! e" by (rule B.member)
    show "\<And>i. i < length ?w \<Longrightarrow> \<exists>e\<in>set (out_edges F.st (?ef ! i)). F.ids ! e = i"
      "\<And>i. i < length ?w \<Longrightarrow> \<exists>e\<in>set (out_edges B.st (?et ! i)). B.ids ! e = i"
      using F.covers B.covers by (simp_all only: length_map)
    fix i j assume ij: "i < length ?w" "j < length ?w" "?ef ! i = ?ef ! j" "?et ! i = ?et ! j"
    let ?keys = "map (\<lambda>(u,v,w). (u,v)) ?cs"
    have k: "?keys ! i = ?keys ! j" using ij by (simp add: case_prod_beta)
    have kd: "distinct ?keys" by (rule record_keys[OF distinct live])
    have ix: "i < length ?keys" "j < length ?keys" using ij by simp_all
    show "i = j" using nth_eq_iff_index_eq[OF kd ix] k by blast
  next
    show "distinct ?ord" "set ?ord = {..<?N}" by (rule ord_dist, rule order_set)
    show "0 < ?N" "?N < 2^62" "Suc (length F.dest) < 2^62" "length B.dest < 2^62"
      using bounds F.id_len B.id_len by simp_all
    show "\<And>i. i < length ?w \<Longrightarrow> - (2^63) \<le> ?w ! i \<and> ?w ! i < 2^63"
      using facts(3) by (simp only: length_map fits_signed_64_bits_def; fastforce)
  qed
  have W: "set S.W = set ?cs"
  proof (rule set_eqI)
    fix e :: arc obtain u v w where e: "e = (u,v,w)" by (cases e)
    show "(e \<in> set S.W) = (e \<in> set ?cs)"
    proof
      assume "e \<in> set S.W"
      then obtain j where j: "u < ?N" "j \<in> set (out_edges F.st u)" "v = F.dest ! j" "w = S.w0 ! j"
        unfolding e in_arcs by blast
      have jb: "j < length F.dest" by (rule out_edges_bound[OF S.compact_csr j(1,2)])
      have i: "F.ids ! j < length ?cs" using F.id_range[of j] jb by simp
      have cost: "S.w0 ! j = ?w ! (F.ids ! j)" unfolding S.w0_def using jb by simp
      have "e = ?cs ! (F.ids ! j)" using entry[OF i] F.member[OF j(1,2)] e j(3,4) cost by metis
      then show "e \<in> set ?cs" using nth_mem[OF i] by metis
    next
      assume mem: "e \<in> set ?cs"
      obtain i where i: "i < length ?cs" "?cs ! i = e" using mem by (auto simp: in_set_conv_nth)
      have uv: "?ef ! i = u" "?et ! i = v" "?w ! i = w" using i by (simp_all add: e)
      obtain j where j: "j \<in> set (out_edges F.st u)" "F.ids ! j = i" using F.covers[of i] i(1) uv(1) by auto
      have u: "u < ?N" using facts(1)[OF i(1)] uv(1) by simp
      have jb: "j < length F.dest" by (rule out_edges_bound[OF S.compact_csr u j(1)])
      show "e \<in> set S.W" unfolding e in_arcs
        using u j uv jb F.member[OF u j(1)] unfolding S.w0_def by (intro exI[of _ j]) auto
    qed
  qed
  have rep: "compact_graph n es source ?ns S.W"
    unfolding compact_graph_def W using C.compact_graph_axioms unfolding compact_graph_def .
  interpret G: compact_graph n es source ?ns S.W by (rule rep)
  obtain r where run: "f ?N F.st F.dest F.ids B.st B.dest B.ids ?ef ?et ?w ?ord = Some r"
    and correct: "correct_shortest_paths fits_signed_64_bits ?N S.W 0 r"
    using core[OF S.scaling_graph_axioms] G.all_compact_reachable by blast
  have "solve_compacted_with f = Some (?ns,r)"
    unfolding solve_compacted_with_def dfs compact_run_with_def packed_adjacency_def
    using run by (simp only: prod.case option.case Let_def option.map)
  then show ?thesis using rep correct by blast
qed

lemma solve_compacted_correct:
  assumes fits: compact_fits
  shows "\<exists>ns A r. solve_compacted = Some (ns,r) \<and> compact_graph n es source ns A
                  \<and> correct_shortest_paths fits_signed_64_bits (length ns) A 0 r"
proof -
  have eq: "solve_compacted = solve_compacted_with scaling_graph.compact_solve"
    by (simp only: solve_compacted_def solve_compacted_with_def compact_run_def compact_run_with_def)
  show ?thesis unfolding eq
  proof (rule solve_compacted_with_correct[OF fits])
    fix N st to ids rst rto rids ef et w ord
    assume graph: "scaling_graph N st to ids rst rto rids ef et w ord"
    interpret S: scaling_graph N st to ids rst rto rids ef et w ord by (rule graph)
    assume reach: "\<And>v. v<N \<Longrightarrow> reachable (arcs N st to (scaling_graph.w0 to ids w)) 0 v"
    show "\<exists>r. S.compact_solve=Some r \<and> correct_shortest_paths fits_signed_64_bits N (arcs N st to (scaling_graph.w0 to ids w)) 0 r"
      by (rule S.compact_solve_correct[OF reach])
  qed
qed

theorem solve_correct:
  assumes compact_fits
  shows "\<exists>r. solve = Some r \<and> correct_shortest_paths fits_signed_64_bits n es source r"
proof -
  obtain ns A r where run: "solve_compacted = Some (ns,r)" and rep: "compact_graph n es source ns A"
    and correct: "correct_shortest_paths fits_signed_64_bits (length ns) A 0 r" using solve_compacted_correct[OF assms] by blast
  interpret G: compact_graph n es source ns A by (rule rep)
  show ?thesis using G.restore_correct[OF correct] by (simp add: solve_def run)
qed

end

end
