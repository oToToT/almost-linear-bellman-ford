section \<open>The public entry: from the input edge list to sorted labels\<close>
theory Public_Prog
  imports Solver_Prog "ALBF_Math.Public_Solver" "ALBF_Math.Merge_Incidence" "ALBF_Math.DFS_Work"
    "ALBF_Verified.Compact_Edges" "ALBF_Verified.DFS_Execute" "ALBF_Verified.DFS_Vertices"
    "ALBF_Verified.Sparse_Row_Search" "ALBF_Verified.Build_Rows"
begin

subsection \<open>The compact graph of a DFS run\<close>

text \<open>The records of the reachable part, split into tails, heads and weights and packed into forward
  and reverse rows, satisfy the assumptions of the scaling loop for any order of the compact
  vertices.\<close>

lemma count_reverse_degree:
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

context input_graph
begin

lemma compact_instance:
  assumes run: "dfs = Some ([],seen,ord)"
    and fits: "length seen < 2^62" "Suc (length (records (rev seen))) < 2^62"
    and fwd: "packed_adjacency (length seen) (tails (records (rev seen))) (targets (records (rev seen))) = (st0,i0,to0)"
    and bwd: "packed_adjacency (length seen) (targets (records (rev seen))) (tails (records (rev seen))) = (st1,i1,to1)"
    and o: "distinct ord'" "set ord' = {..<length seen}"
  defines "cs \<equiv> records (rev seen)"
  shows "scaling_graph (length seen) st0 to0 i0 st1 to1 i1 (tails cs) (targets cs) (weights cs) ord'"
    "compact_graph n es source (rev seen) (arcs (length seen) st0 to0 (map (\<lambda>e. weights cs ! (i0 ! e)) [0..<length to0]))"
    "\<And>x. x < length seen \<Longrightarrow> count_list to0 x \<le> deg st1 x"
    "length to0 = length cs" "length to1 = length cs"
proof -
  have I: "dfs_inv ([],seen,ord)" by (rule dfs_final_invariant[OF run])
  let ?ns = "rev seen"
  let ?N = "length seen"
  let ?ef = "tails cs" and ?et = "targets cs" and ?w = "weights cs"
  note d = dfs_reachable[OF I]
  have distinct: "distinct ?ns" and ne: "?ns \<noteq> []" and first: "?ns ! 0 = source"
    using d(1,4,5) by (simp_all add: hd_conv_nth[symmetric] hd_rev)
  have live: "set ?ns = {v. reachable es source v}" using d(6) by simp
  interpret C: compact_graph n es source ?ns cs unfolding cs_def by (rule records_rep[OF distinct ne first live])
  have entry: "(?ef ! i, ?et ! i, ?w ! i) = cs ! i" if "i < length cs" for i
    using that by (simp add: case_prod_beta)
  have facts: "?ef ! i < ?N" "?et ! i < ?N" "in_int64 (?w ! i)" if i: "i < length cs" for i
  proof -
    have mem: "(?ef ! i,?et ! i,?w ! i) \<in> set cs" using entry[OF i] nth_mem[OF i] by simp
    note l = C.lift_edge[OF mem]
    show "?ef ! i < ?N" "?et ! i < ?N" "in_int64 (?w ! i)" using l wf unfolding wf_graph_def by fastforce+
  qed
  interpret F: adjacency ?N ?ef ?et by unfold_locales (simp_all only: length_map; assumption | rule facts)+
  interpret B: adjacency ?N ?et ?ef by unfold_locales (simp_all only: length_map; assumption | rule facts)+
  have fw: "st0 = F.st" "i0 = F.ids" "to0 = F.dest" using fwd unfolding cs_def[symmetric] packed_adjacency_def Let_def by auto
  have bw: "st1 = B.st" "i1 = B.ids" "to1 = B.dest" using bwd unfolding cs_def[symmetric] packed_adjacency_def Let_def by auto
  have lens: "length ?ef = length ?w" "length ?et = length ?w" by simp_all
  have bounds: "0 < ?N" "?N < 2^62" "Suc (length cs) < 2^62"
    using ne fits by (simp_all add: cs_def)
  show S: "scaling_graph ?N st0 to0 i0 st1 to1 i1 ?ef ?et ?w ord'"
    unfolding fw bw
  proof unfold_locales
    show "length F.st = Suc ?N" "F.st ! 0 = 0" "linorder_class.sorted F.st" "F.st ! ?N = length F.dest" "length F.ids = length F.dest"
      by (rule F.layout)+
    show "length B.st = Suc ?N" "B.st ! 0 = 0" "linorder_class.sorted B.st" "B.st ! ?N = length B.dest" "length B.ids = length B.dest"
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
    let ?keys = "map (\<lambda>(u,v,w). (u,v)) cs"
    have k: "?keys ! i = ?keys ! j" using ij by (simp add: case_prod_beta)
    have kd: "distinct ?keys" unfolding cs_def by (rule record_keys[OF distinct live])
    have ix: "i < length ?keys" "j < length ?keys" using ij by simp_all
    show "i = j" using nth_eq_iff_index_eq[OF kd ix] k by blast
  next
    show "distinct ord'" "set ord' = {..<?N}" by (rule o(1), rule o(2))
    show "0 < ?N" "?N < 2^62" "Suc (length F.dest) < 2^62" "length B.dest < 2^62"
      using bounds F.id_len B.id_len by simp_all
    show "\<And>i. i < length ?w \<Longrightarrow> - (2^63) \<le> ?w ! i \<and> ?w ! i < 2^63"
      using facts(3) by (simp only: length_map in_int64_def int64_min_def int64_max_def; fastforce)
  qed
  interpret S: scaling_graph ?N st0 to0 i0 st1 to1 i1 ?ef ?et ?w ord' by (rule S)
  have w0: "S.w0 = map (\<lambda>e. ?w ! (i0 ! e)) [0..<length to0]" by (simp add: S.w0_def)
  have w0': "S.w0 = map (\<lambda>e. ?w ! (F.ids ! e)) [0..<length F.dest]" using w0 fw by simp
  have W: "set S.W = set cs"
  proof (rule set_eqI)
    fix e :: arc obtain u v w where e: "e = (u,v,w)" by (cases e)
    show "(e \<in> set S.W) = (e \<in> set cs)"
    proof
      assume "e \<in> set S.W"
      then have "u < ?N \<and> (\<exists>j\<in>set (out_edges F.st u). v = F.dest ! j
          \<and> w = map (\<lambda>e. ?w ! (F.ids ! e)) [0..<length F.dest] ! j)"
        unfolding e in_arcs unfolding w0' unfolding fw by blast
      then obtain j where j: "u < ?N" "j \<in> set (out_edges F.st u)" "v = F.dest ! j"
          "w = map (\<lambda>e. ?w ! (F.ids ! e)) [0..<length F.dest] ! j" by blast
      have jb: "j < length F.dest" using out_edges_bound[OF S.compact_csr[unfolded fw] j(1,2)] .
      have i: "F.ids ! j < length cs" using F.id_range[of j] jb by simp
      have cost: "w = ?w ! (F.ids ! j)" using j(4) jb by simp
      have "e = cs ! (F.ids ! j)" using entry[OF i] F.member[OF j(1,2)] e j(3) cost by metis
      then show "e \<in> set cs" using nth_mem[OF i] by metis
    next
      assume mem: "e \<in> set cs"
      obtain i where i: "i < length cs" "cs ! i = e" using mem by (auto simp: in_set_conv_nth)
      have uv: "?ef ! i = u" "?et ! i = v" "?w ! i = w" using i by (simp_all add: e)
      obtain j where j: "j \<in> set (out_edges F.st u)" "F.ids ! j = i" using F.covers[of i] i(1) uv(1) by auto
      have u: "u < ?N" using facts(1)[OF i(1)] uv(1) by simp
      have jb: "j < length F.dest" using out_edges_bound[OF S.compact_csr[unfolded fw] u j(1)] .
      have "u < ?N \<and> (\<exists>j\<in>set (out_edges F.st u). v = F.dest ! j
          \<and> w = map (\<lambda>e. ?w ! (F.ids ! e)) [0..<length F.dest] ! j)"
        using u j uv jb F.member[OF u j(1)] by (intro conjI bexI[of _ j]) auto
      then show "e \<in> set S.W" unfolding e in_arcs unfolding w0' unfolding fw by blast
    qed
  qed
  show "compact_graph n es source (rev seen) (arcs (length seen) st0 to0 (map (\<lambda>e. weights cs ! (i0 ! e)) [0..<length to0]))"
    unfolding compact_graph_def w0[symmetric] W using C.compact_graph_axioms unfolding compact_graph_def .
  show "\<And>x. x < length seen \<Longrightarrow> count_list to0 x \<le> deg st1 x"
    using count_reverse_degree[OF _ _ _ fwd bwd] facts(1,2) by (simp add: cs_def)
  show "length to0 = length cs" "length to1 = length cs" using fw bw F.id_len B.id_len by simp_all
qed

end


subsection \<open>Directory slots\<close>


definition first_mark :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool" where
  "first_mark dir marks j \<longleftrightarrow> marks ! j \<noteq> 0 \<and> (j = 0 \<or> dir ! (j - 1) < dir ! j)"

lemma cut_at_first:
  fixes dir :: "nat list"
  assumes s: "linorder_class.sorted dir" and j: "j < length dir" and f: "j = 0 \<or> dir ! (j - 1) < dir ! j"
  shows "cut_at dir (dir ! j) = j"
proof (rule Sparse_Row_Search.cut_found)
  show "cut_invariant dir (dir ! j) j j"
    unfolding cut_invariant_def
  proof (intro conjI allI impI)
    show "j \<le> j" "j \<le> length dir" using j by simp_all
    fix i assume i: "i < j"
    then have "0 < j" by simp
    then have lt: "dir ! (j - 1) < dir ! j" using f by simp
    have "dir ! i \<le> dir ! (j - 1)" using s i j by (intro sorted_nth_mono) simp_all
    then show "dir ! i < dir ! j" using lt by simp
  next
    fix i assume "j \<le> i" "i < length dir"
    then show "dir ! j \<le> dir ! i" using s by (intro sorted_nth_mono) simp_all
  qed
qed

lemma cut_at_member:
  fixes dir :: "nat list"
  assumes s: "linorder_class.sorted dir" and v: "v \<in> set dir"
  shows "cut_at dir v < length dir" "dir ! cut_at dir v = v"
    "cut_at dir v = 0 \<or> dir ! (cut_at dir v - 1) < dir ! cut_at dir v"
proof -
  define i where "i = (LEAST i. i < length dir \<and> dir ! i = v)"
  have ex: "\<exists>i. i < length dir \<and> dir ! i = v" using v by (auto simp: in_set_conv_nth)
  have i: "i < length dir" "dir ! i = v" using LeastI_ex[OF ex] unfolding i_def[symmetric] by simp_all
  have lt: "dir ! k < v" if k: "k < i" for k
  proof -
    have ne: "\<not> (k < length dir \<and> dir ! k = v)" using not_less_Least[OF k[unfolded i_def]] by (simp add: i_def)
    have "dir ! k \<le> dir ! i" using s k i(1) by (intro sorted_nth_mono) simp_all
    then show ?thesis using ne i k by simp
  qed
  have ge: "v \<le> dir ! k" if k: "i \<le> k" "k < length dir" for k
  proof -
    have "dir ! i \<le> dir ! k" using s k by (intro sorted_nth_mono) simp_all
    then show ?thesis using i(2) by simp
  qed
  have c: "cut_at dir v = i"
    by (rule Sparse_Row_Search.cut_found) (use i(1) lt ge in \<open>simp add: cut_invariant_def\<close>)
  show "cut_at dir v < length dir" "dir ! cut_at dir v = v" using c i by simp_all
  show "cut_at dir v = 0 \<or> dir ! (cut_at dir v - 1) < dir ! cut_at dir v"
  proof (cases i)
    case 0 then show ?thesis using c by simp
  next
    case (Suc k) then show ?thesis using c i(2) lt[of k] by simp
  qed
qed

lemma first_marks_sorted:
  fixes dir :: "nat list"
  assumes s: "linorder_class.sorted dir" and ns: "distinct ns" and m: "dfs_marks dir ns marks"
  shows "map ((!) dir) (filter (first_mark dir marks) [0..<length dir]) = sort ns"
proof -
  let ?js = "filter (first_mark dir marks) [0..<length dir]"
  let ?xs = "map ((!) dir) ?js"
  have ml: "length marks = length dir" "set ns \<subseteq> set dir"
    "\<And>v. v \<in> set dir \<Longrightarrow> (marks ! cut_at dir v \<noteq> 0) = (v \<in> set ns)"
    using m by (auto simp: dfs_marks_def)
  have sw: "sorted_wrt (<) ?xs"
  proof -
    have "sorted_wrt (<) ?js" by (rule sorted_wrt_filter) simp
    then have "sorted_wrt (\<lambda>i j. dir ! i < dir ! j) ?js"
    proof (rule sorted_wrt_mono_rel[rotated])
      fix i j assume ij: "i \<in> set ?js" "j \<in> set ?js" "i < j"
      have j: "j < length dir" "j = 0 \<or> dir ! (j - 1) < dir ! j" using ij(2) by (auto simp: first_mark_def)
      then have lt: "dir ! (j - 1) < dir ! j" using ij(3) by auto
      have "dir ! i \<le> dir ! (j - 1)" using s ij(3) j(1) by (intro sorted_nth_mono) simp_all
      then show "dir ! i < dir ! j" using lt by simp
    qed
    then show ?thesis by (simp add: sorted_wrt_map)
  qed
  have set_eq: "set ?xs = set ns"
  proof
    show "set ?xs \<subseteq> set ns"
    proof
      fix v assume "v \<in> set ?xs"
      then obtain j where j: "j < length dir" "first_mark dir marks j" "v = dir ! j" by auto
      have c: "cut_at dir v = j" using cut_at_first[OF s j(1)] j(2,3) by (simp add: first_mark_def)
      have "v \<in> set dir" using j(1,3) by simp
      then show "v \<in> set ns" using ml(3)[of v] j(2) c by (simp add: first_mark_def)
    qed
  next
    show "set ns \<subseteq> set ?xs"
    proof
      fix v assume v: "v \<in> set ns"
      then have vd: "v \<in> set dir" using ml(2) by blast
      note c = cut_at_member[OF s vd]
      have "first_mark dir marks (cut_at dir v)" using c(3) ml(3)[OF vd] v by (simp add: first_mark_def)
      then show "v \<in> set ?xs" using c(1,2) by (auto intro!: image_eqI[of _ _ "cut_at dir v"])
    qed
  qed
  have "linorder_class.sorted ?xs" "distinct ?xs" using sw strict_sorted_iff by blast+
  then show ?thesis using set_eq ns by (intro sorted_distinct_set_unique) simp_all
qed


lemma first_mark_label:
  fixes dir :: "nat list"
  assumes s: "linorder_class.sorted dir" and ns: "distinct ns" and m: "dfs_marks dir ns marks"
    and j: "j < length dir" "first_mark dir marks j"
  shows "dir ! j \<in> set ns" "marks ! j = Suc (compact_id ns (dir ! j))"
proof -
  have ml: "\<And>v. v \<in> set dir \<Longrightarrow> (marks ! cut_at dir v \<noteq> 0) = (v \<in> set ns)"
    "\<And>i. i < length ns \<Longrightarrow> marks ! cut_at dir (ns ! i) = Suc i"
    using m by (auto simp: dfs_marks_def)
  have c: "cut_at dir (dir ! j) = j" using cut_at_first[OF s j(1)] j(2) by (simp add: first_mark_def)
  show v: "dir ! j \<in> set ns" using ml(1)[of "dir ! j"] j c by (simp add: first_mark_def)
  note id = compact_id_member[OF ns v]
  show "marks ! j = Suc (compact_id ns (dir ! j))" using ml(2)[OF id(1)] id(2) c by simp
qed

subsection \<open>Splitting the records\<close>

definition split_records :: "(nat \<times> nat \<times> int) list \<Rightarrow> nat \<Rightarrow> (nat list \<times> nat list \<times> int list, ecost) nrest" where
  "split_records bp q = doN {
     ef \<leftarrow> mop_array_new vid_assn 0 q;
     et \<leftarrow> mop_array_new vid_assn 0 q;
     w \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 q;
     for_loop 0 q (\<lambda>i (ef, et, w). doN {
       (u, v, c) \<leftarrow> mop_array_nth bp i;
       ef \<leftarrow> mop_array_upd ef i u;
       et \<leftarrow> mop_array_upd et i v;
       w \<leftarrow> mop_array_upd w i c;
       RETURN (ef, et, w)
     }) (ef, et, w)
   }"

lemma split_records_correct:
  assumes q: "q \<le> length bp" "q < max_snat 64"
  shows "split_records bp q \<le> SPECT (emb (\<lambda>r. r = (map fst (take q bp), map (fst \<circ> snd) (take q bp), map (snd \<circ> snd) (take q bp)))
    (ecredits (30 * q + 30)))"
proof -
  let ?I = "\<lambda>i (ef, et, w). length ef = q \<and> length et = q \<and> length w = q \<and> take i ef = map fst (take i bp)
    \<and> take i et = map (fst \<circ> snd) (take i bp) \<and> take i w = map (snd \<circ> snd) (take i bp)"
  let ?C = "mop_array_nth_cost + mop_array_upd_cost + mop_array_upd_cost + mop_array_upd_cost"
  have tk: "take (Suc i) (xs[i := f (bp ! i)]) = map f (take (Suc i) bp)"
    if "take i xs = map f (take i bp)" "i < length xs" "i < length bp" for xs :: "'x list" and f i
    using that by (simp add: take_Suc_conv_app_nth list_update_append)
  have loop: "for_loop 0 q (\<lambda>i (ef, et, w). doN {
       (u, v, c) \<leftarrow> mop_array_nth bp i;
       ef \<leftarrow> mop_array_upd ef i u;
       et \<leftarrow> mop_array_upd et i v;
       w \<leftarrow> mop_array_upd w i c;
       RETURN (ef, et, w)
     }) (replicate q 0, replicate q 0, replicate q 0) \<le> SPECT (emb (?I q) (lift_acost (row_loop_cost q ?C)))"
  proof (rule row_loop_rule[OF q(2), where I="?I"])
    show "?I 0 (replicate q 0, replicate q 0, replicate q 0)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i st assume i: "i < q" and I: "?I i st"
    obtain ef et w where st: "st = (ef, et, w)" by (cases st)
    obtain u v c where b: "bp ! i = (u, v, c)" by (cases "bp ! i")
    have Is: "length ef = q" "length et = q" "length w = q" "take i ef = map fst (take i bp)"
      "take i et = map (fst \<circ> snd) (take i bp)" "take i w = map (snd \<circ> snd) (take i bp)" using I st by simp_all
    have li: "i < length bp" using i q by simp
    have t: "take (Suc i) (ef[i := u]) = map fst (take (Suc i) bp)"
      "take (Suc i) (et[i := v]) = map (fst \<circ> snd) (take (Suc i) bp)"
      "take (Suc i) (w[i := c]) = map (snd \<circ> snd) (take (Suc i) bp)"
      using tk[OF Is(4)] tk[OF Is(5)] tk[OF Is(6)] Is(1-3) i li b by simp_all
    show "(case st of (ef, et, w) \<Rightarrow> doN {
       (u, v, c) \<leftarrow> mop_array_nth bp i;
       ef \<leftarrow> mop_array_upd ef i u;
       et \<leftarrow> mop_array_upd et i v;
       w \<leftarrow> mop_array_upd w i c;
       RETURN (ef, et, w)
     }) \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding st prod.case mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb_leI, (use Is t b in simp; fail),
          (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use li Is i b in simp; fail))+
      done
  qed
  have loop2: "for_loop 0 q (\<lambda>i (ef, et, w). doN {
       (u, v, c) \<leftarrow> mop_array_nth bp i;
       ef \<leftarrow> mop_array_upd ef i u;
       et \<leftarrow> mop_array_upd et i v;
       w \<leftarrow> mop_array_upd w i c;
       RETURN (ef, et, w)
     }) (replicate q 0, replicate q 0, replicate q 0) \<le> SPECT (emb (\<lambda>r. r = (map fst (take q bp), map (fst \<circ> snd) (take q bp), map (snd \<circ> snd) (take q bp)))
       (lift_acost (row_loop_cost q ?C)))"
    by (rule order.trans[OF loop]) (auto simp: le_fun_def emb'_def split: prod.splits)
  have loop3: "for_loop 0 q (\<lambda>i (ef, et, w). doN {
       (u, v, c) \<leftarrow> mop_array_nth bp i;
       ef \<leftarrow> mop_array_upd ef i u;
       et \<leftarrow> mop_array_upd et i v;
       w \<leftarrow> mop_array_upd w i c;
       RETURN (ef, et, w)
     }) (replicate q 0, replicate q 0, replicate q 0) \<le> SPECT (emb (\<lambda>r. r = (map fst (take q bp), map (fst \<circ> snd) (take q bp), map (snd \<circ> snd) (take q bp)))
       (ecredits (12 * q + 3)))"
    apply (rule spec_to_credits[OF loop2])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
  show ?thesis unfolding split_records_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop3])
    apply ((rule emb_leI, (simp; fail), (credits_sum, simp add: credit_sums)) | (simp add: Autoref_Tagging.PROTECT_def; fail))+
    done
qed


subsection \<open>The scan order in compact names\<close>

text \<open>The finish buffer holds the DFS finish order; read backwards and renamed through the
  directory slots, it is the order the model hands to the compact solver.\<close>

definition order_prog :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "order_prog fin dir cap marks n = doN {
     od \<leftarrow> mop_array_new vid_assn 0 n;
     for_loop 0 n (\<lambda>i od. doN {
       ASSERT (i < n);
       t \<leftarrow> SPECc2 ''sub'' (-) n i;
       k \<leftarrow> SPECc2 ''sub'' (-) t 1;
       v \<leftarrow> mop_array_nth fin k;
       s \<leftarrow> index_bound dir cap v;
       c \<leftarrow> mop_array_nth marks s;
       ASSERT (1 \<le> c);
       c1 \<leftarrow> SPECc2 ''sub'' (-) c 1;
       mop_array_upd od i c1
     }) od
   }"

context dfs_workspace
begin

lemma order_prog_correct:
  assumes run: "dfs = Some ([], seen, ord)" and R: "traversal_result seen ord (d, names, finish, marks)"
  shows "order_prog finish directory capacity marks d \<le> SPECT (emb (\<lambda>r. r = map (compact_id (rev seen)) ord)
    (ecredits (d * (11 * bit_length capacity + 30) + 20)))"
proof -
  note I = dfs_final_invariant[OF run]
  note D = dfs_reachable[OF I]
  let ?ns = "rev seen"
  have F: "length finish = capacity" "d = length ord" "d \<le> capacity" "take d finish = rev ord"
    and M: "dfs_marks directory ?ns marks"
    using R by (auto simp: traversal_result_def buffer_prefix_def)
  have nsd: "distinct ?ns" using D(1) by simp
  have dmax: "d < max_snat 64" using F(3) workspace_size by simp
  have fk: "finish ! (d - i - 1) = ord ! i" if "i < d" for i
  proof -
    have "finish ! (d - i - 1) = take d finish ! (d - i - 1)" using that by simp
    also have "\<dots> = rev ord ! (d - i - 1)" using F(4) by simp
    also have "\<dots> = ord ! i" using that F(2) by (simp add: rev_nth)
    finally show ?thesis .
  qed
  have fk': "finish ! (d - Suc i) = ord ! i" if "i < d" for i using fk[OF that] by simp
  have live: "reachable es source (ord ! i)" if "i < d" for i
    using that F(2) D(3,6) nth_mem[of i ord] by auto
  have mk: "marks ! cut_at directory (ord ! i) = Suc (compact_id ?ns (ord ! i))" if "i < d" for i
  proof -
    have v: "ord ! i \<in> set ?ns" using that F(2) D(3) nth_mem[of i ord] by auto
    note id = compact_id_member[OF nsd v]
    have "\<forall>k<length ?ns. marks ! cut_at directory (?ns ! k) = Suc k" using M by (simp add: dfs_marks_def)
    then show ?thesis using id by metis
  qed
  have IB: "index_bound directory capacity v \<le> SPECT (emb (\<lambda>i. i = cut_at directory v \<and> i < length directory \<and> directory ! i = v)
      (lift_acost (index_bound_cost capacity)))" if "reachable es source v" for v
    using reachable_slot_correct[OF workspace_size that] .
  let ?I = "\<lambda>i r. length r = d \<and> take i r = map (compact_id ?ns) (take i ord)"
  let ?C = "Abstract_Cost.cost ''sub'' (3::nat) + mop_array_nth_cost + index_bound_cost capacity + mop_array_nth_cost
    + mop_array_upd_cost"
  have loop: "for_loop 0 d (\<lambda>i od. doN {
       ASSERT (i < d);
       t \<leftarrow> SPECc2 ''sub'' (-) d i;
       k \<leftarrow> SPECc2 ''sub'' (-) t 1;
       v \<leftarrow> mop_array_nth finish k;
       s \<leftarrow> index_bound directory capacity v;
       c \<leftarrow> mop_array_nth marks s;
       ASSERT (1 \<le> c);
       c1 \<leftarrow> SPECc2 ''sub'' (-) c 1;
       mop_array_upd od i c1
     }) (replicate d 0) \<le> SPECT (emb (?I d) (lift_acost (row_loop_cost d ?C)))"
  proof (rule row_loop_rule[OF dmax, where I="?I"])
    show "?I 0 (replicate d 0)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add index_bound_cost_def index_body_charge_def wfR2_costmult)
  next
    fix i r assume i: "i < d" and I: "?I i r"
    have Is: "length r = d" "take i r = map (compact_id ?ns) (take i ord)" using I by simp_all
    have k: "d - i - 1 < length finish" using i F(1,3) by simp
    have ml: "cut_at directory (ord ! i) < length marks" using M directory_slot(1)[OF live[OF i]] by (simp add: dfs_marks_def)
    have tk: "take (Suc i) (r[i := compact_id ?ns (ord ! i)]) = map (compact_id ?ns) (take (Suc i) ord)"
      using Is i F(2) by (simp add: take_Suc_conv_app_nth list_update_append)
    show "doN {
       ASSERT (i < d);
       t \<leftarrow> SPECc2 ''sub'' (-) d i;
       k \<leftarrow> SPECc2 ''sub'' (-) t 1;
       v \<leftarrow> mop_array_nth finish k;
       s \<leftarrow> index_bound directory capacity v;
       c \<leftarrow> mop_array_nth marks s;
       ASSERT (1 \<le> c);
       c1 \<leftarrow> SPECc2 ''sub'' (-) c 1;
       mop_array_upd r i c1
     } \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF IB])
      apply ((rule emb_leI, (use Is i tk mk[OF i] fk[OF i] fk'[OF i] in simp; fail),
          (simp add: index_bound_cost_def index_body_charge_def costmult_add_distrib costmult_cost
             lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use i k ml mk[OF i] fk[OF i] fk'[OF i] live[OF i] Is in simp; fail))+
      done
  qed
  have loop2: "for_loop 0 d (\<lambda>i od. doN {
       ASSERT (i < d);
       t \<leftarrow> SPECc2 ''sub'' (-) d i;
       k \<leftarrow> SPECc2 ''sub'' (-) t 1;
       v \<leftarrow> mop_array_nth finish k;
       s \<leftarrow> index_bound directory capacity v;
       c \<leftarrow> mop_array_nth marks s;
       ASSERT (1 \<le> c);
       c1 \<leftarrow> SPECc2 ''sub'' (-) c 1;
       mop_array_upd od i c1
     }) (replicate d 0) \<le> SPECT (emb (\<lambda>r. r = map (compact_id ?ns) ord) (lift_acost (row_loop_cost d ?C)))"
    by (rule order.trans[OF loop]) (auto simp: le_fun_def emb'_def F(2))
  have in_llvm: "in_llvm (row_loop_cost d ?C)"
    unfolding row_loop_cost_def for_it_cost_def for_exit_cost_def index_bound_cost_def index_body_charge_def
    by (auto intro!: in_llvm_add simp: llvm_currencies_def)
  have loop3: "for_loop 0 d (\<lambda>i od. doN {
       ASSERT (i < d);
       t \<leftarrow> SPECc2 ''sub'' (-) d i;
       k \<leftarrow> SPECc2 ''sub'' (-) t 1;
       v \<leftarrow> mop_array_nth finish k;
       s \<leftarrow> index_bound directory capacity v;
       c \<leftarrow> mop_array_nth marks s;
       ASSERT (1 \<le> c);
       c1 \<leftarrow> SPECc2 ''sub'' (-) c 1;
       mop_array_upd od i c1
     }) (replicate d 0) \<le> SPECT (emb (\<lambda>r. r = map (compact_id ?ns) ord) (ecredits (d * (11 * bit_length capacity + 20) + 3)))"
    apply (rule spec_to_credits[OF loop2 in_llvm])
    by (simp only: credit_sums vertex_slot_credit_total wfR2_costmult index_bound_cost_def index_body_charge_def; simp)
  show ?thesis unfolding order_prog_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop3])
    apply ((rule emb_leI, (simp; fail), (credits_sum, simp add: credit_sums algebra_simps)) | (use dmax in \<open>simp add: Autoref_Tagging.PROTECT_def\<close>; fail))+
    done
qed

end


subsection \<open>Sorted labels in original vertex IDs\<close>

text \<open>The directory is sorted; its first occurrences that the DFS marked are the reachable vertices
  in increasing order, and each mark is one more than the vertex's compact name.\<close>

definition out_step :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat list \<times> int list
    \<Rightarrow> (nat \<times> nat list \<times> int list, ecost) nrest" where
  "out_step dir marks out n = (\<lambda>j (k, vs, ds). doN {
     c \<leftarrow> mop_array_nth marks j;
     z \<leftarrow> SPECc2 ''icmp_eq'' (=) c 0;
     MIf z (RETURN (k, vs, ds)) (doN {
       v \<leftarrow> mop_array_nth dir j;
       j0 \<leftarrow> SPECc2 ''icmp_eq'' (=) j 0;
       f \<leftarrow> MIf j0 (RETURN True) (doN {
           ASSERT (1 \<le> j);
           j1 \<leftarrow> SPECc2 ''sub'' (-) j 1;
           p \<leftarrow> mop_array_nth dir j1;
           SPECc2 ''icmp_ult'' (<) p v
         });
       MIf f (doN {
           ASSERT (k < n \<and> 1 \<le> c);
           c1 \<leftarrow> SPECc2 ''sub'' (-) c 1;
           x \<leftarrow> mop_array_nth out c1;
           vs \<leftarrow> mop_array_upd vs k v;
           ds \<leftarrow> mop_array_upd ds k x;
           ASSERT (k + 1 < max_snat 64);
           k \<leftarrow> SPECc2 ''add'' (+) k 1;
           RETURN (k, vs, ds)
         }) (RETURN (k, vs, ds))
     })
   })"

definition sparse_out :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list \<times> int list, ecost) nrest" where
  "sparse_out dir marks out cap n = doN {
     vs \<leftarrow> mop_array_new index_vertex_assn 0 n;
     ds \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 n;
     for_loop 0 cap (out_step dir marks out n) (0, vs, ds)
   }"

lemma filter_upt_less:
  assumes "P j" "j < c"
  shows "length (filter P [0..<j]) < length (filter P [0..<c])"
proof -
  have "[0..<c] = [0..<j] @ [j..<c]" using assms(2) by (simp add: upt_add_eq_append[symmetric])
  moreover have "[j..<c] = j # [Suc j..<c]" using assms(2) by (simp add: upt_conv_Cons)
  ultimately show ?thesis using assms(1) by simp
qed

lemma sparse_out_correct:
  fixes dir :: "nat list"
  assumes s: "linorder_class.sorted dir" and ns: "distinct ns" and m: "dfs_marks dir ns marks"
    and len: "cap = length dir" "n = length ns" "length out = n" "cap < max_snat 64"
  shows "sparse_out dir marks out cap n \<le> SPECT (emb (\<lambda>(k, vs, ds). k = n \<and> vs = sort ns
      \<and> ds = map (\<lambda>v. out ! compact_id ns v) (sort ns)) (ecredits (30 * cap + 20)))"
proof -
  let ?fm = "first_mark dir marks"
  let ?I = "\<lambda>j (k, vs, ds). k = length (filter ?fm [0..<j]) \<and> length vs = n \<and> length ds = n
    \<and> take k vs = map ((!) dir) (filter ?fm [0..<j])
    \<and> take k ds = map (\<lambda>jj. out ! compact_id ns (dir ! jj)) (filter ?fm [0..<j])"
  let ?C = "mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost
    + Abstract_Cost.cost ''icmp_eq'' (2::nat) + Abstract_Cost.cost ''if'' 3 + Abstract_Cost.cost ''sub'' 2
    + Abstract_Cost.cost ''icmp_ult'' 1 + mop_array_upd_cost + mop_array_upd_cost + Abstract_Cost.cost ''add'' 1"
  have all: "map ((!) dir) (filter ?fm [0..<cap]) = sort ns" using first_marks_sorted[OF s ns m] len(1) by simp
  have nall: "length (filter ?fm [0..<cap]) = n" using arg_cong[OF all, of length] len(2) by simp
  have ml: "length marks = cap" using m len(1) by (simp add: dfs_marks_def)
  have loop: "for_loop 0 cap (out_step dir marks out n) (0, replicate n 0, replicate n 0)
      \<le> SPECT (emb (?I cap) (lift_acost (row_loop_cost cap ?C)))"
  proof (rule row_loop_rule[OF len(4), where I="?I"])
    show "?I 0 (0, replicate n 0, replicate n 0)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix j st assume j: "j < cap" and I: "?I j st"
    obtain k vs ds where st: "st = (k, vs, ds)" by (cases st)
    have Is: "k = length (filter ?fm [0..<j])" "length vs = n" "length ds = n"
      "take k vs = map ((!) dir) (filter ?fm [0..<j])"
      "take k ds = map (\<lambda>jj. out ! compact_id ns (dir ! jj)) (filter ?fm [0..<j])"
      using I unfolding st prod.case by blast+
    have up: "[0..<Suc j] = [0..<j] @ [j]" by simp
    have same: "?I (Suc j) (k, vs, ds)" if "\<not> ?fm j" using Is that by (simp add: up)
    have jd: "j < length dir" "j < length marks" using j len(1) ml by simp_all
    have first_iff: "?fm j \<longleftrightarrow> marks ! j \<noteq> 0 \<and> (j = 0 \<or> dir ! (j - 1) < dir ! j)" by (simp add: first_mark_def)
    have step: "?I (Suc j) (Suc k, vs[k := dir ! j], ds[k := out ! (marks ! j - 1)])"
      and kn: "k < n" and lab: "marks ! j - 1 < length out" "1 \<le> marks ! j" and kmax: "k + 1 < max_snat 64"
      if f: "?fm j"
    proof -
      have kl: "k < n" using filter_upt_less[of ?fm j cap, OF f j] Is(1) nall by simp
      note lb = first_mark_label[OF s ns m jd(1) f]
      have id: "compact_id ns (dir ! j) < n" using compact_id_member(1)[OF ns lb(1)] len(2) by simp
      have mj: "marks ! j - 1 = compact_id ns (dir ! j)" using lb(2) by simp
      have "n \<le> cap"
      proof -
        have "set ns \<subseteq> set dir" using m by (simp add: dfs_marks_def)
        then have "card (set ns) \<le> card (set dir)" by (intro card_mono) simp_all
        also have "\<dots> \<le> length dir" by (rule card_length)
        finally show ?thesis using distinct_card[OF ns] len(1,2) by simp
      qed
      then show "k + 1 < max_snat 64" using kl len(4) by simp
      show "k < n" by (rule kl)
      show "marks ! j - 1 < length out" "1 \<le> marks ! j" using mj id len(3) lb(2) by simp_all
      show "?I (Suc j) (Suc k, vs[k := dir ! j], ds[k := out ! (marks ! j - 1)])"
        using Is kl f mj by (simp add: up take_Suc_conv_app_nth list_update_append)
    qed
    show "out_step dir marks out n j st \<le> SPECT (emb (?I (Suc j)) (lift_acost ?C))"
      unfolding out_step_def st prod.case SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb_leI, (use same step first_iff jd in \<open>auto simp: One_nat_def\<close>; fail),
          (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use jd kn lab kmax first_iff Is in \<open>auto simp: max_snat_def\<close>; fail))+
      done
  qed
  have loop2: "for_loop 0 cap (out_step dir marks out n) (0, replicate n 0, replicate n 0)
      \<le> SPECT (emb (\<lambda>(k, vs, ds). k = n \<and> vs = sort ns \<and> ds = map (\<lambda>v. out ! compact_id ns v) (sort ns))
          (lift_acost (row_loop_cost cap ?C)))"
  proof (rule order.trans[OF loop], rule SPECT_emb_mono)
    fix x assume Ix: "?I cap x"
    obtain k vs ds where x: "x = (k, vs, ds)" by (cases x)
    have Is: "k = length (filter ?fm [0..<cap])" "length vs = n" "length ds = n"
      "take k vs = map ((!) dir) (filter ?fm [0..<cap])"
      "take k ds = map (\<lambda>jj. out ! compact_id ns (dir ! jj)) (filter ?fm [0..<cap])"
      using Ix unfolding x prod.case by blast+
    have k: "k = n" using Is(1) nall by simp
    have v: "vs = sort ns" using Is(2,4) k all by simp
    have "ds = map (\<lambda>v. out ! compact_id ns v) (map ((!) dir) (filter ?fm [0..<cap]))"
      using Is(3,5) k by (simp add: comp_def)
    then show "case x of (k, vs, ds) \<Rightarrow> k = n \<and> vs = sort ns \<and> ds = map (\<lambda>v. out ! compact_id ns v) (sort ns)"
      using k v all unfolding x by simp
  qed
  have loop3: "for_loop 0 cap (out_step dir marks out n) (0, replicate n 0, replicate n 0)
      \<le> SPECT (emb (\<lambda>(k, vs, ds). k = n \<and> vs = sort ns \<and> ds = map (\<lambda>v. out ! compact_id ns v) (sort ns))
          (ecredits (25 * cap + 3)))"
    apply (rule spec_to_credits[OF loop2])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
  have nc: "n \<le> cap"
  proof -
    have "set ns \<subseteq> set dir" using m by (simp add: dfs_marks_def)
    then have "card (set ns) \<le> card (set dir)" by (intro card_mono) simp_all
    also have "\<dots> \<le> length dir" by (rule card_length)
    finally show ?thesis using distinct_card[OF ns] len(1,2) by simp
  qed
  show ?thesis unfolding sparse_out_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop3])
    apply ((rule emb_leI, (simp; fail), (credits_sum, use nc in \<open>simp add: credit_sums\<close>))
      | (simp add: Autoref_Tagging.PROTECT_def; fail))+
    done
qed



subsection \<open>A closed form for the solver's credits\<close>

definition almost_linear :: "nat \<Rightarrow> nat" where
  "almost_linear V = V * (Discrete.log V + 2)^2 * (Discrete.log (Discrete.log V + 2) + 2)"

lemma almost_linear_mono: "V \<le> W \<Longrightarrow> almost_linear V \<le> almost_linear W"
proof -
  assume vw: "V \<le> W"
  have l: "Discrete.log V \<le> Discrete.log W" using vw by (rule Discrete.log_le_iff)
  then have ll: "Discrete.log (Discrete.log V + 2) \<le> Discrete.log (Discrete.log W + 2)"
    by (intro Discrete.log_le_iff) simp
  show ?thesis unfolding almost_linear_def using vw l ll
    by (intro mult_le_mono power_mono) simp_all
qed

lemma almost_linear_ge: "8 * V \<le> almost_linear V"
proof -
  have "4 \<le> (Discrete.log V + 2)^2" by (simp add: power2_eq_square)
  moreover have "2 \<le> Discrete.log (Discrete.log V + 2) + 2" by simp
  ultimately have "4 * 2 \<le> (Discrete.log V + 2)^2 * (Discrete.log (Discrete.log V + 2) + 2)"
    by (intro mult_le_mono) simp_all
  then have "V * 8 \<le> V * ((Discrete.log V + 2)^2 * (Discrete.log (Discrete.log V + 2) + 2))"
    by (intro mult_le_mono2) simp
  then show ?thesis unfolding almost_linear_def by (simp only: mult.assoc mult.commute[of 8])
qed

lemma real_log_le_dlog: "0 < x \<Longrightarrow> log 2 (real x) \<le> real (Discrete.log x) + 1"
proof -
  assume x: "0 < x"
  have "x < 2 ^ Suc (Discrete.log x)" using Discrete.log_exp2_gt[of x] by simp
  then have "real x < real (2 ^ Suc (Discrete.log x))" by (simp only: of_nat_less_iff)
  also have "real (2 ^ Suc (Discrete.log x)) = (2::real) powr (real (Suc (Discrete.log x)))"
  proof -
    have "real (2 ^ Suc (Discrete.log x)) = (2::real) ^ Suc (Discrete.log x)" by simp
    also have "\<dots> = 2 powr (real (Suc (Discrete.log x)))" by (rule powr_realpow[symmetric]) simp
    finally show ?thesis .
  qed
  finally have "real x < 2 powr (real (Discrete.log x) + 1)" by (simp add: add.commute)
  then show ?thesis using x by (simp add: log_less_iff less_imp_le)
qed

lemma work_closed_form:
  fixes V :: nat
  assumes V: "0 < V"
  shows "127 * (2300000 * (98307 * 9 * 429 / 384) * real V * (log 2 (real V) + 1)^2 * (log 2 (log 2 (real V) + 1) + 1))
    \<le> real (288725124522657 * almost_linear V)"
proof -
  let ?d = "real (Discrete.log V)" and ?dd = "real (Discrete.log (Discrete.log V + 2))"
  have l0: "0 \<le> log 2 (real V)" using V by simp
  have l1: "log 2 (real V) + 1 \<le> ?d + 2" using real_log_le_dlog[OF V] by simp
  have l2: "log 2 (log 2 (real V) + 1) \<le> log 2 (?d + 2)" using l0 l1 by simp
  have l3: "log 2 (?d + 2) \<le> ?dd + 1"
    using real_log_le_dlog[of "Discrete.log V + 2"] by (simp add: add.commute)
  have l4: "0 \<le> log 2 (log 2 (real V) + 1)" using l0 by simp
  have sq: "(log 2 (real V) + 1)^2 \<le> (?d + 2)^2" using l0 l1 by (intro power_mono) simp_all
  have p: "real V * (log 2 (real V) + 1)^2 * (log 2 (log 2 (real V) + 1) + 1)
      \<le> real V * (?d + 2)^2 * (?dd + 2)"
    using sq l2 l3 l4 by (intro mult_mono) simp_all
  have k: "127 * (2300000 * (98307 * 9 * 429 / 384)) \<le> (288725124522657::real)" by simp
  have "127 * (2300000 * (98307 * 9 * 429 / 384) * real V * (log 2 (real V) + 1)^2 * (log 2 (log 2 (real V) + 1) + 1))
      = 127 * (2300000 * (98307 * 9 * 429 / 384)) * (real V * (log 2 (real V) + 1)^2 * (log 2 (log 2 (real V) + 1) + 1))"
    by (simp add: algebra_simps)
  also have "\<dots> \<le> 288725124522657 * (real V * (?d + 2)^2 * (?dd + 2))"
  proof (rule mult_mono[OF k p])
    show "0 \<le> real V * (log 2 (real V) + 1)^2 * (log 2 (log 2 (real V) + 1) + 1)" using l4 by simp
  qed simp
  also have "\<dots> = real (288725124522657 * almost_linear V)"
  proof -
    have "real (almost_linear V) = real V * (?d + 2)^2 * (?dd + 2)" by (simp add: almost_linear_def algebra_simps)
    then show ?thesis by simp
  qed
  finally show ?thesis .
qed

context scale_prog
begin

theorem compact_bound_closed:
  "compact_bound \<le> 288725124540000 * almost_linear (N + length to0 + length to1)"
proof -
  let ?V = "N + length to0 + length to1"
  let ?A = "almost_linear ?V"
  have V: "0 < ?V" using sizes(1) by simp
  have tw: "sum_list (map tw (snd scaling)) \<le> 288725124522657 * ?A"
  proof -
    have "real (sum_list (map tw (snd scaling))) \<le> real (288725124522657 * ?A)"
      using scaling_work work_closed_form[OF V] by (rule order.trans)
    then show ?thesis by (simp only: of_nat_le_iff)
  qed
  have M: "M \<le> length to0" by (rule M_le)
  have sc: "SC * scales \<le> (49 * ?V + 21) * 127"
  proof -
    have "SC \<le> 49 * ?V + 21" using M by (simp add: SC_def)
    then show ?thesis using scales_le by (rule mult_le_mono)
  qed
  have lg: "Discrete.log (Suc (length to0)) + 1 \<le> Discrete.log ?V + 2"
  proof -
    have "Suc (length to0) \<le> ?V" using sizes(1) by simp
    then have "Discrete.log (Suc (length to0)) \<le> Discrete.log ?V" by (rule Discrete.log_le_iff)
    then show ?thesis by simp
  qed
  have dj: "400 * (N + length to0 + 1) * (Discrete.log (Suc (length to0)) + 1) \<le> 800 * ?A"
  proof -
    have a: "N + length to0 + 1 \<le> 2 * ?V" using sizes(1) by simp
    have "(N + length to0 + 1) * (Discrete.log (Suc (length to0)) + 1) \<le> (2 * ?V) * (Discrete.log ?V + 2)"
      using a lg by (rule mult_le_mono)
    also have "\<dots> \<le> 2 * (?V * (Discrete.log ?V + 2)^2 * (Discrete.log (Discrete.log ?V + 2) + 2))"
    proof -
      define D where "D = Discrete.log ?V + 2"
      define E where "E = Discrete.log D + 2"
      have "1 \<le> D" "1 \<le> E" by (simp_all add: D_def E_def)
      then have "D * 1 * 1 \<le> D * D * E" by (intro mult_le_mono) simp_all
      then have "D \<le> D * D * E" by (simp only: mult_1_right)
      then have "?V * D \<le> ?V * (D * D * E)" by (rule mult_le_mono2)
      then have a: "2 * (?V * D) \<le> 2 * (?V * (D * D * E))" by (rule mult_le_mono2)
      have b: "2 * ?V * D = 2 * (?V * D)" "?V * D^2 * E = ?V * (D * D * E)"
        by (simp_all only: mult.assoc power2_eq_square)
      show ?thesis unfolding E_def[symmetric] D_def[symmetric] b by (rule a)
    qed
    finally have X: "(N + length to0 + 1) * (Discrete.log (Suc (length to0)) + 1) \<le> 2 * ?A"
      unfolding almost_linear_def .
    show ?thesis using mult_le_mono2[OF X, of 400] by (simp add: algebra_simps)
  qed
  have MV: "M \<le> ?V" using M by simp
  have ar: "200 * (x + y) + 2000 + (49 * x + 21) * 127 \<le> 7000 * a"
    if "8 * x \<le> a" "y \<le> x" "0 < x" for x y a :: nat
    using that by (simp add: algebra_simps; linarith)
  have lin: "200 * (?V + M) + 2000 + (49 * ?V + 21) * 127 \<le> 7000 * ?A"
    by (rule ar[OF almost_linear_ge MV V])
  have e: "compact_bound = 400 * (N + length to0 + 1) * (Discrete.log (Suc (length to0)) + 1)
      + 200 * (?V + M) + 2000 + (SC * scales + sum_list (map tw (snd scaling)))"
    by (simp add: compact_bound_def)
  have fin: "a + b + 2000 + (c + d) \<le> 288725124540000 * x"
    if "d \<le> 288725124522657 * x" "c \<le> e" "a \<le> 800 * x" "b + 2000 + e \<le> 7000 * x" for a b c d e x :: nat
    using that by linarith
  show ?thesis unfolding e by (rule fin[OF tw sc dj lin])
qed

end


subsection \<open>The solver after the DFS\<close>

text \<open>The public result: a status (0 distances, 1 negative cycle, 2 overflow), the number of
  reachable vertices, and their sorted IDs with their distances.\<close>

definition public_answer :: "nat \<times> nat \<times> nat list \<times> int list \<Rightarrow> sparse_result" where
  "public_answer r = (case r of (s, k, vs, ds) \<Rightarrow>
     if s = 0 then Sparse_Distances (zip vs ds) else if s = 1 then Sparse_Negative_Cycle else Sparse_Overflow)"

text \<open>On distances, the count equals the length of both arrays.\<close>

definition public_ok :: "nat \<times> nat \<times> nat list \<times> int list \<Rightarrow> bool" where
  "public_ok r = (case r of (s, k, vs, ds) \<Rightarrow> s = 0 \<longrightarrow> k = length vs \<and> length ds = length vs)"

lemma public_answer_dist:
  assumes "distinct ns" "length out = length ns" "vs = sort ns" "ds = map (\<lambda>v. out ! compact_id ns v) (sort ns)"
  shows "public_answer (0, k, vs, ds) = sparse_restore ns (answer (0, out))"
proof -
  have "the (map Some out ! compact_id ns v) = out ! compact_id ns v" if "v \<in> set ns" for v
    using compact_id_member(1)[OF assms(1) that] assms(2) by simp
  then show ?thesis using assms(3,4)
    by (auto simp: public_answer_def answer_def sparse_labels_def zip_map2 zip_same_conv_map)
qed

lemma public_answer_other: "s \<noteq> 0 \<Longrightarrow> public_answer (s, k, vs, ds) = sparse_restore ns (answer (s, out))"
  by (simp add: public_answer_def answer_def)

lemma public_other_intro:
  "s \<noteq> 0 \<Longrightarrow> sparse_correct n A src (sparse_restore ns (answer (s, out)))
    \<Longrightarrow> sparse_correct n A src (public_answer (s, k, vs, ds))"
  by (simp add: public_answer_other[of s k vs ds ns out])

lemma SPECT_emb_mono_cost: "(\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> T \<le> T' \<Longrightarrow> SPECT (emb P T) \<le> SPECT (emb Q T')"
  by (auto simp: le_fun_def emb'_def)

definition public_rest :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat \<times> int) list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat list \<times> int list, ecost) nrest" where
  "public_rest keys names d finish dir marks m bp q = doN {
     ASSERT (m + 1 < max_snat 64);
     cap \<leftarrow> SPECc2 ''add'' (+) m 1;
     (ef, et, w) \<leftarrow> split_records bp q;
     ((st0, i0, to0), (st1, i1, to1)) \<leftarrow> build_adjacency d q ef et;
     od \<leftarrow> order_prog finish dir cap marks d;
     (s, out) \<leftarrow> compact_prog d st0 to0 i0 st1 to1 i1 ef et w od q q q;
     z \<leftarrow> SPECc2 ''icmp_eq'' (=) s 0;
     MIf z (doN {
         (k, vs, ds) \<leftarrow> sparse_out dir marks out cap d;
         RETURN (s, k, vs, ds)
       }) (doN {
         vs \<leftarrow> mop_array_new index_vertex_assn 0 0;
         ds \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 0;
         RETURN (s, 0, vs, ds)
       })
   }"

definition public_bound :: "nat \<Rightarrow> nat" where
  "public_bound cap = 288725124540000 * almost_linear (3 * cap) + cap * (11 * bit_length cap + 200) + 200"

lemma build_adjacency_credits:
  assumes "Suc n < max_snat 64" "m < max_snat 64" "length ef = m" "length et = m"
    "\<And>i. i < m \<Longrightarrow> ef ! i < n" "\<And>i. i < m \<Longrightarrow> et ! i < n"
  shows "build_adjacency n m ef et \<le> SPECT (emb (\<lambda>r. r = (packed_adjacency n ef et, packed_adjacency n et ef))
    (ecredits (32 * n + 60 * m + 62)))"
proof (rule spec_to_credits[OF build_adjacency_correct[OF assms]])
  show "in_llvm (build_rows_cost n m + build_rows_cost n m)"
    unfolding build_rows_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (auto intro!: in_llvm_add simp: llvm_currencies_def)
  have w: "wfR2 (build_rows_cost n m + build_rows_cost n m)"
    unfolding build_rows_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (simp add: wfR2_add wfR2_costmult)
  have "Sum_any (the_acost (build_rows_cost n m + build_rows_cost n m + Abstract_Cost.cost ''store'' 1))
      = Sum_any (the_acost (build_rows_cost n m + build_rows_cost n m)) + 1"
    using w by (simp add: sum_credits_add sum_credits_single)
  then show "Sum_any (the_acost (build_rows_cost n m + build_rows_cost n m)) \<le> 32 * n + 60 * m + 62"
    using build_adjacency_credit_total[of n m] by simp
qed

context dfs_workspace
begin

lemma compact_step:
  assumes run: "dfs = Some ([], seen, ord)" and size: "length es < 2 ^ 50"
    and fwd: "packed_adjacency (length seen) (tails (records (rev seen))) (targets (records (rev seen))) = (st0, i0, to0)"
    and bwd: "packed_adjacency (length seen) (targets (records (rev seen))) (tails (records (rev seen))) = (st1, i1, to1)"
    and od: "od = map (compact_id (rev seen)) ord" and q: "q = length (records (rev seen))"
  defines "cs \<equiv> records (rev seen)"
  shows "compact_prog (length seen) st0 to0 i0 st1 to1 i1 (tails cs) (targets cs) (weights cs) od q q q
    \<le> SPECT (emb (\<lambda>r. sparse_correct n es source (sparse_restore (rev seen) (answer r))
          \<and> (fst r = 0 \<longrightarrow> length (snd r) = length seen))
        (ecredits (288725124540000 * almost_linear (3 * capacity))))"
proof -
  note I = dfs_final_invariant[OF run]
  note D = dfs_reachable[OF I]
  let ?ns = "rev seen" and ?N = "length seen"
  have cnt: "length ?ns \<le> Suc (length es)" "length cs \<le> length es"
    using compact_counts[OF I] by (simp_all add: cs_def)
  have fits: "length seen < 2^62" "Suc (length (records (rev seen))) < 2^62" using cnt size by (simp_all add: cs_def)
  have nsd: "distinct ?ns" using D(1) by simp
  have mem: "v \<in> set ?ns" if "v \<in> set ord" for v using that D(3) by simp
  have inj: "inj_on (compact_id ?ns) (set ord)"
  proof (rule inj_onI)
    fix x y assume xy: "x \<in> set ord" "y \<in> set ord" "compact_id ?ns x = compact_id ?ns y"
    have "?ns ! compact_id ?ns x = x" by (rule compact_id_member(2)[OF nsd mem[OF xy(1)]])
    moreover have "?ns ! compact_id ?ns y = y" by (rule compact_id_member(2)[OF nsd mem[OF xy(2)]])
    ultimately show "x = y" using xy(3) by metis
  qed
  have o1: "distinct od" unfolding od distinct_map using inj D(2) by blast
  have o2: "set od = {..<?N}"
  proof (rule set_eqI)
    fix i show "i \<in> set od \<longleftrightarrow> i \<in> {..<?N}"
    proof
      assume "i \<in> set od"
      then obtain v where v: "v \<in> set ord" "i = compact_id ?ns v" unfolding od by auto
      have "compact_id ?ns v < length ?ns" by (rule compact_id_member(1)[OF nsd mem[OF v(1)]])
      then show "i \<in> {..<?N}" using v(2) by simp
    next
      assume "i \<in> {..<?N}"
      then have i: "i < length ?ns" by simp
      have v: "?ns ! i \<in> set ord" using nth_mem[OF i] D(3) by simp
      have "compact_id ?ns (?ns ! i) = i" by (rule compact_id_nth[OF nsd i])
      then have "i \<in> compact_id ?ns ` set ord" using v by (metis imageI)
      then show "i \<in> set od" unfolding od by simp
    qed
  qed
  note o = o1 o2
  note CI = compact_instance[OF run fits fwd bwd o]
  interpret S: scaling_graph ?N st0 to0 i0 st1 to1 i1 "tails cs" "targets cs" "weights cs" od
    using CI(1) by (simp add: cs_def)
  have l: "length to0 = length cs" "length to1 = length cs" using CI(4,5) by (simp_all add: cs_def)
  interpret P: scale_prog ?N st0 to0 i0 st1 to1 i1 "tails cs" "targets cs" "weights cs" od
  proof unfold_locales
    show "\<And>x. x < ?N \<Longrightarrow> count_list to0 x \<le> deg st1 x" using CI(3) by simp
    show "?N + length to0 + length to1 < 2 ^ 53" using l cnt size by simp
  qed
  have w0: "S.w0 = map (\<lambda>e. weights cs ! (i0 ! e)) [0..<length to0]" by (simp add: S.w0_def)
  have CI2: "compact_graph n es source ?ns S.W" using CI(2) unfolding cs_def[symmetric] w0[symmetric] .
  interpret C: compact_graph n es source ?ns S.W by (rule CI2)
  have reach: "\<And>v. v < ?N \<Longrightarrow> reachable S.W 0 v" using C.all_compact_reachable by simp
  have m: "q = length to0" "q = length to1" "q = length (weights cs)" using l q by (simp_all add: cs_def)
  have Mq: "S.M = q" using m(3) by (simp add: S.M_def)
  note CP = P.compact_prog_correct[OF reach m(1,2) S.M_def, unfolded Mq]
  have bound: "P.compact_bound \<le> 288725124540000 * almost_linear (3 * capacity)"
  proof -
    have "?N + length to0 + length to1 \<le> 3 * capacity" using cnt l by simp
    then have "almost_linear (?N + length to0 + length to1) \<le> almost_linear (3 * capacity)" by (rule almost_linear_mono)
    then show ?thesis using P.compact_bound_closed by (meson mult_le_mono2 order_trans)
  qed
  have post: "sparse_correct n es source (sparse_restore ?ns (answer r)) \<and> (fst r = 0 \<longrightarrow> length (snd r) = ?N)"
    if r: "sssp_correct ?N S.W 0 (answer r)" for r
  proof
    show "sparse_correct n es source (sparse_restore ?ns (answer r))" using C.sparse_restore_correct r by simp
    show "fst r = 0 \<longrightarrow> length (snd r) = ?N" using r by (cases r) (auto simp: answer_def sssp_correct_def)
  qed
  have mono: "SPECT (emb (\<lambda>r. sssp_correct ?N S.W 0 (answer r)) (ecredits P.compact_bound))
    \<le> SPECT (emb (\<lambda>r. sparse_correct n es source (sparse_restore ?ns (answer r)) \<and> (fst r = 0 \<longrightarrow> length (snd r) = ?N))
        (ecredits (288725124540000 * almost_linear (3 * capacity))))"
    by (rule SPECT_emb_mono_cost[OF post ecredits_mono[OF bound]])
  show ?thesis by (rule order.trans[OF CP mono])
qed


theorem public_rest_correct:
  assumes run: "dfs = Some ([], seen, ord)" and R: "traversal_result seen ord (d, names, finish, marks)"
    and B: "buffer_prefix (length es) (records (rev seen)) q bp" and size: "length es < 2 ^ 50"
  shows "public_rest keys names d finish directory marks (length es) bp q
    \<le> SPECT (emb (\<lambda>r. sparse_correct n es source (public_answer r) \<and> public_ok r) (ecredits (public_bound capacity)))"
proof -
  note I = dfs_final_invariant[OF run]
  note D = dfs_reachable[OF I]
  let ?ns = "rev seen"
  define cs where "cs = records ?ns"
  have Bq: "q = length cs" "take q bp = cs" "q \<le> length bp" using B by (auto simp: buffer_prefix_def cs_def)
  have Rf: "d = length seen" "dfs_marks directory ?ns marks" using R by (auto simp: traversal_result_def buffer_prefix_def)
  have cnt: "length cs \<le> length es" "length seen \<le> Suc (length es)"
    using compact_counts[OF I] by (simp_all add: cs_def)
  have qc: "q \<le> capacity" "d \<le> capacity" using cnt Bq Rf by simp_all
  have qmax: "q < max_snat 64" "Suc d < max_snat 64" using qc size by (simp_all add: max_snat_def)
  have nsd: "distinct ?ns" using D(1) by simp
  have ne: "?ns \<noteq> []" "?ns ! 0 = source" using D(4,5) by (simp_all add: hd_conv_nth[symmetric] hd_rev)
  interpret G: compact_graph n es source ?ns cs
    unfolding cs_def by (rule records_rep[OF nsd ne]) (use D(6) in simp)
  have ends: "tails cs ! i < d" "targets cs ! i < d" if "i < q" for i
  proof -
    have i: "i < length cs" using that Bq by simp
    obtain u v w where e: "cs ! i = (u, v, w)" by (cases "cs ! i")
    have "(u, v, w) \<in> set cs" using nth_mem[OF i] e by simp
    then show "tails cs ! i < d" "targets cs ! i < d" using G.lift_edge[of u v w] e i Rf(1) by simp_all
  qed
  have SR: "split_records bp q \<le> SPECT (emb (\<lambda>r. r = (tails cs, targets cs, weights cs)) (ecredits (30 * q + 30)))"
    using split_records_correct[OF Bq(3) qmax(1)] Bq(2) by simp
  have BA: "build_adjacency d q (tails cs) (targets cs) \<le> SPECT (emb (\<lambda>r. r = (packed_adjacency d (tails cs) (targets cs),
      packed_adjacency d (targets cs) (tails cs))) (ecredits (32 * d + 60 * q + 62)))"
  proof (rule build_adjacency_credits[OF qmax(2) qmax(1)])
    show "length (tails cs) = q" "length (targets cs) = q" using Bq(1) by simp_all
    show "tails cs ! i < d" if "i < q" for i using ends(1)[OF that] .
    show "targets cs ! i < d" if "i < q" for i using ends(2)[OF that] .
  qed
  have OP: "order_prog finish directory cap marks d \<le> SPECT (emb (\<lambda>r. r = map (compact_id ?ns) ord)
      (ecredits (d * (11 * bit_length capacity + 30) + 20)))" if "cap = capacity" for cap
    using order_prog_correct[OF run R] that by simp
  have CS: "compact_prog d a0 c0 b0 a1 c1 b1 (tails cs) (targets cs) (weights cs) od' q q q
      \<le> SPECT (emb (\<lambda>r. sparse_correct n es source (sparse_restore ?ns (answer r)) \<and> (fst r = 0 \<longrightarrow> length (snd r) = d))
          (ecredits (288725124540000 * almost_linear (3 * capacity))))"
    if "packed_adjacency d (tails cs) (targets cs) = (a0, b0, c0)" "packed_adjacency d (targets cs) (tails cs) = (a1, b1, c1)"
      "od' = map (compact_id ?ns) ord"
    for a0 b0 c0 a1 b1 c1 od'
    using compact_step[OF run size that(1)[unfolded Rf(1) cs_def] that(2)[unfolded Rf(1) cs_def] that(3) Bq(1)[unfolded cs_def]]
    unfolding Rf(1) cs_def by simp
  have SO: "sparse_out directory marks out cap d \<le> SPECT (emb (\<lambda>(k, vs, ds). k = d \<and> vs = sort ?ns
      \<and> ds = map (\<lambda>v. out ! compact_id ?ns v) (sort ?ns)) (ecredits (30 * capacity + 20)))"
    if "length out = d" "cap = capacity" for out cap
    using sparse_out_correct[OF _ nsd Rf(2)] that Rf(1) workspace_size by simp
  have dc: "d * (11 * bit_length capacity + 30) \<le> capacity * (11 * bit_length capacity + 30)"
    using qc(2) by (rule mult_le_mono1)
  show ?thesis
    unfolding public_rest_def SPECc2_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF SR] gwp_use_spec[OF BA] gwp_use_spec[OF OP] gwp_use_spec[OF CS]
        gwp_use_spec[OF SO])
    apply (all \<open>(use workspace_size in \<open>simp add: Autoref_Tagging.PROTECT_def\<close>; fail)?\<close>)
     apply (rule emb_leI)
      apply (use Rf(1) in \<open>auto simp: public_answer_dist[OF nsd] public_ok_def\<close>)[1]
     apply (credits_sum3, use qc dc in \<open>simp add: credit_sums public_bound_def algebra_simps\<close>)
    apply (rule emb_leI)
     apply (auto intro: public_other_intro simp: public_ok_def)[1]
    apply (credits_sum3, use qc dc in \<open>simp add: credit_sums public_bound_def algebra_simps\<close>)
    done
qed
end


subsection \<open>Refinement to LLVM\<close>

lemma newu: "mop_array_new index_vertex_assn 0 n = mop_array_new index_vertex_assn (unat_const TYPE(64) 0) n"
  by simp

sepref_register split_records order_prog sparse_out compact_prog build_adjacency

sepref_def split_records_impl is "uncurry split_records"
  :: "(array_assn probe_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_kbuf"
  unfolding split_records_def for_loop_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

sepref_def order_impl is "uncurry4 order_prog"
  :: "(array_assn index_vertex_assn)\<^sup>k *\<^sub>a (array_assn index_vertex_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a light_vbuf"
  unfolding order_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_def sparse_out_impl is "uncurry4 sparse_out"
  :: "(array_assn index_vertex_assn)\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a light_kbuf"
  unfolding sparse_out_def out_step_def for_loop_def
  apply (annot_with rl: newu)
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

sepref_def public_rest_impl is "uncurry8 public_rest"
  :: "(array_assn index_key_assn)\<^sup>k *\<^sub>a (array_assn index_vertex_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a (array_assn index_vertex_assn)\<^sup>k *\<^sub>a (array_assn index_vertex_assn)\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn probe_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a light_kbuf"
  unfolding public_rest_def
  apply (annot_with rl: newu)
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

lemmas public_rest_impl_correct =
  llvm_costed_refinement[OF public_rest_impl.refine[to_hnr, unfolded APP_def hn_ctxt_def] dfs_workspace.public_rest_correct]

subsection \<open>The public entry\<close>

text \<open>The DFS preparation, the solver after it, and the release of the preparation's arrays. The
  answer is stored through \<open>out\<close>: status, number of reachable vertices, their sorted IDs and
  their distances.\<close>

definition [llvm_code]: "albf_solve_impl ep m src \<equiv> doM {
    g \<leftarrow> prepare_graph ep m src;
    p \<leftarrow> prod_extract_fst g; a \<leftarrow> prod_extract_snd g;
    kp \<leftarrow> prod_extract_fst p; p \<leftarrow> prod_extract_snd p;
    dp \<leftarrow> prod_extract_fst p; p \<leftarrow> prod_extract_snd p;
    d \<leftarrow> prod_extract_fst p; p \<leftarrow> prod_extract_snd p;
    np \<leftarrow> prod_extract_fst p; p \<leftarrow> prod_extract_snd p;
    fp \<leftarrow> prod_extract_fst p; mp \<leftarrow> prod_extract_snd p;
    q \<leftarrow> prod_extract_fst a; bp \<leftarrow> prod_extract_snd a;
    r \<leftarrow> ll_call (public_rest_impl kp np d fp dp mp m bp q);
    narray_free kp; narray_free np; narray_free fp; narray_free dp; narray_free mp; narray_free bp;
    return r
  }"

definition [llvm_code]: "albf_solve_into ep m src out \<equiv> doM {
    r \<leftarrow> albf_solve_impl ep m src;
    ll_store r out
  }"

lemma snat_fri_end: "P \<turnstile> GC \<Longrightarrow> snat_assn' TYPE(64) a c \<and>* P \<turnstile> GC"
  by (simp add: pure_def entails_lift_extract_simps)

lemma free_pure_array: "is_pure A \<Longrightarrow> llvm_htriple (array_assn A xs p) (narray_free p) (\<lambda>_. \<box>)"
  by (rule MK_FREED[OF FREE_array_assn])

abbreviation "public_result_assn \<equiv> vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a light_kbuf"

context dfs_workspace
begin

definition solved_assn where
  "solved_assn r = (EXS x. \<up>(sparse_correct n es source (public_answer x) \<and> public_ok x) \<and>* public_result_assn x r)"

theorem albf_solve_impl_correct:
  assumes run: "dfs = Some ([], seen, ord)" and size: "length es < 2 ^ 50"
  shows "llvm_htriple
    ($lift_acost (fill_index_cost (length es)) \<and>* $unat_sort.introsort_impl_cost (length es) \<and>*
     $lift_acost (fill_vertices_cost (length es)) \<and>* $unat_sort.introsort_impl_cost capacity \<and>*
     $lift_acost counted_cost \<and>* $lift_acost (compact_budget (length es) (length seen)) \<and>*
     $ecredits (public_bound capacity) \<and>* $$ ''call'' 1 \<and>*
     array_assn index_arc_assn es ep \<and>* vid_assn (length es) m \<and>* index_vertex_assn source src)
    (albf_solve_impl ep m src)
    (\<lambda>r. solved_assn r \<and>* array_assn index_arc_assn es ep \<and>* vid_assn (length es) m \<and>* index_vertex_assn source src)"
proof -
  have pure: "is_pure index_key_assn" "is_pure index_vertex_assn" "is_pure vid_assn" "is_pure probe_arc_assn"
    by solve_constraint+
  note PR = public_rest_impl_correct[OF dfs_workspace_axioms run _ _ size, folded solved_assn_def]
  show ?thesis
    unfolding albf_solve_impl_def ll_call_def prod_ops_simp
    supply [vcg_rules] = prepare_graph_correct[OF run, unfolded prepared_def graph_arcs_def] PR
      free_pure_array[OF pure(1)] free_pure_array[OF pure(2)] free_pure_array[OF pure(3)] free_pure_array[OF pure(4)]
    apply vcg
    apply (simp add: ENTAILS_def pure_def pred_lift_move_merge_simps entails_lift_extract_simps)
    apply (simp only: pure_true_conv sep_conj_empty sep_conj_empty')
    apply (simp only: sep_conj_ac)
    apply (simp only: GC_move_left(3,4) entails_refl simp_thms)
    done
qed

lemmas albf_solve_into_correct = store_refined_result[OF albf_solve_impl_correct, folded albf_solve_into_def]

end


subsection \<open>The total cost\<close>

text \<open>The credits of \<open>albf_solve_into\<close>, summed over all LLVM operations: the indexes, sorts, DFS
  and compact edges cost \<open>O(m log m)\<close>, and the rest at most a constant times
  \<open>almost_linear (3 (m + 1))\<close>, where \<open>almost_linear V = V (log V + 2)\<^sup>2 (log (log V + 2) + 2)\<close>.\<close>

definition prep_bound :: "nat \<Rightarrow> nat" where
  "prep_bound m = (4701 + 5 * Discrete.log m + 244 * m + 455 * (m * Discrete.log m))
    + (4696 + 240 * Suc m + (5 + 455 * Suc m) * Discrete.log (Suc m))
    + (4 * Suc m + 46 + 11 * bit_length (Suc m) + 22 * bit_length m
       + (2 * m + 1) * (41 + 11 * bit_length (Suc m) + 22 * bit_length m))
    + (m + Suc m + 15 + Suc m * (19 + 22 * bit_length m) + m * (29 + 11 * bit_length (Suc m)))"

context dfs_workspace
begin

theorem albf_solve_credits:
  assumes run: "dfs = Some ([], seen, ord)"
  shows "Sum_any (the_acost (fill_index_cost (length es))) + project_all (unat_sort.introsort_impl_cost (length es))
    + (Sum_any (the_acost (fill_vertices_cost (length es))) + project_all (unat_sort.introsort_impl_cost capacity))
    + Sum_any (the_acost (counted_cost + Abstract_Cost.cost ''store'' 1))
    + Sum_any (the_acost (compact_budget (length es) (length seen) + Abstract_Cost.cost ''store'' 1))
    + Sum_any (the_acost (credits (public_bound capacity))) + 1
    \<le> prep_bound (length es) + 37 * 288725124540000 * almost_linear (3 * capacity)
       + 37 * (capacity * (11 * bit_length capacity + 200) + 200) + 1"
proof -
  note I = dfs_final_invariant[OF run]
  have d: "length seen \<le> capacity" using compact_counts(1)[OF I] by simp
  note P = preparation_input_credits
  have C: "Sum_any (the_acost (compact_budget (length es) (length seen) + Abstract_Cost.cost ''store'' 1))
      \<le> length es + capacity + 15 + capacity * (19 + 22 * bit_length (length es))
         + length es * (29 + 11 * bit_length capacity)"
  proof -
    have "length seen * (19 + 22 * bit_length (length es)) \<le> capacity * (19 + 22 * bit_length (length es))"
      using d by (rule mult_le_mono1)
    then show ?thesis unfolding compact_input_credits using d by linarith
  qed
  have B: "Sum_any (the_acost (credits (public_bound capacity)))
      = 37 * 288725124540000 * almost_linear (3 * capacity) + 37 * (capacity * (11 * bit_length capacity + 200) + 200)"
    by (simp add: sum_credits_credits public_bound_def algebra_simps)
  show ?thesis using P C unfolding B prep_bound_def by linarith
qed

end

end
