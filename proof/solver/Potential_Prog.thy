section \<open>The recursive potential\<close>
theory Potential_Prog
  imports Split_Prog ALBF_Verified.Region_Scan ALBF_Verified.Merge_Region_Work
begin

text \<open>
  \<open>potential\<close> of \<open>Potential_Model\<close>. A call scans its piece with the preliminary passes. If they
  neither settle nor refute the piece, it splits the piece and calls itself on every non-empty
  piece of the cover in order. After the first child that finds a negative cycle, the remaining
  pieces are only released. Otherwise the call merges the children's labels.

  The piece is a vertex array of exactly its length. A recursive call takes the array and hands
  it back, so that the caller can keep it in the directory of solved children that the merge
  reads. A call returns a status (1 for labels, 0 for a negative cycle), the encoded zero level
  and the levels: the label of a vertex is its level minus the zero level. The index array, the
  zero mark arrays of the split and the ball marks are threaded through all calls.
\<close>

subsection \<open>Facts about the model\<close>

context split_call
begin

lemma heavy_cover_len: "fst (heavy_cover c m) = Some cl \<Longrightarrow> length cl = 3"
  by (auto simp: heavy_cover_def Let_def split: prod.splits option.splits)

lemma split_loop_len:
  "split_loop cs (B0, B1, r0, r1, p0, p1) m = (Some cl, m') \<Longrightarrow> length cl \<le> max (length p0) (length p1) + length cs + 3"
proof (induction cs arbitrary: B0 B1 r0 r1 p0 p1 m)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  have ll: "length (light_cover s B ps) = Suc (length ps)" for s B ps by (simp add: light_cover_def Let_def)
  show ?case
  proof (cases "c \<in> B0 \<or> c \<in> B1")
    case True
    then show ?thesis using Cons.IH[of B0 B1 r0 r1 p0 p1 m] Cons.prems by simp
  next
    case False
    obtain a m1 where tc: "try_center (bits T + 2) False False 1 c B0 B1 m = (a, m1)" by (metis prod.exhaust)
    show ?thesis
    proof (cases a)
      case (Accept s core pad)
      show ?thesis
      proof (cases "s = 0")
        case True
        then show ?thesis using Cons.prems False tc Accept Cons.IH[of "B0 \<union> set core" B1 "r0 + vol core" r1 "p0 @ [pad]" p1 m1]
          by (auto simp: ll split: if_splits)
      next
        case s: False
        then show ?thesis using Cons.prems False tc Accept Cons.IH[of B0 "B1 \<union> set core" r0 "r1 + vol core" p0 "p1 @ [pad]" m1]
          by (auto simp: ll split: if_splits)
      qed
    next
      case BothHeavy
      then show ?thesis using Cons.prems False tc heavy_cover_len[of c m1 cl] by simp
    next
      case Stuck
      then show ?thesis using Cons.prems False tc by simp
    qed
  qed
qed

text \<open>A cover has at most three pieces more than the piece has vertices.\<close>

lemma split_len: "fst (split m) = Some cl \<Longrightarrow> length cl \<le> length vs + 3"
  using split_loop_len[of vs "{}" "{}" 0 0 "[]" "[]" m cl "snd (split m)"]
  by (cases "split m") (simp add: split_def)

end

context merge_graph
begin

lemma cursor_advances_degrees:
  assumes heads: "\<And>x. x < N \<Longrightarrow> count_list to x \<le> deg rst x"
  shows "(\<Sum>(u,v,w)\<leftarrow>edges. length (copies u) + length (copies v)) \<le>
    (\<Sum>child\<leftarrow>children. \<Sum>x\<leftarrow>fst child. deg st x + deg rst x)"
proof -
  have contained: "set (fst child) \<subseteq> set vs" if mem: "child\<in>set children" for child
  proof -
    obtain j where j: "j<length children" "child=children!j" using mem by (auto simp: in_set_conv_nth)
    show ?thesis using ch[of j] j by (simp add: cvs_def m_def)
  qed
  have local: "incident_count (index!x) \<le> deg st x + deg rst x" if x: "x\<in>set vs" for x
    using incident_degree[OF conjunct1[OF vs_index[OF x]]] vs_index[OF x] vsN x heads[of x] by auto
  show ?thesis unfolding cursor_advances_by_child
    by (intro sum_list_mono) (use local contained in blast)
qed

text \<open>\<open>region_merge_volume_credits\<close>, with the number of heads of each vertex bounded by its
  reverse degree directly.\<close>

theorem region_merge_degree_credits:
  assumes heads: "\<And>x. x < N \<Longrightarrow> count_list to x \<le> deg rst x"
  defines "x \<equiv> piece_volume rst vs" and "y \<equiv> (\<Sum>child\<leftarrow>children. piece_volume rst (fst child))"
  shows "Sum_any(the_acost (region_merge_budget + Abstract_Cost.cost ''store'' 1)) \<le>
         200*(1+x+y) + round_limit*(400*(1+x+y))"
proof -
  let ?out="\<lambda>xs. sum_list (map (deg st) xs)"
  let ?inc="\<lambda>xs. (\<Sum>v\<leftarrow>xs. deg st v+deg rst v)"
  have vols: "length xs \<le> piece_volume rst xs" "?out xs \<le> piece_volume rst xs"
      "?inc xs \<le> piece_volume rst xs" for xs
    by (induction xs) auto
  have child_sum: "(\<Sum>j\<leftarrow>[0..<m]. f (cvs j)) = (\<Sum>c\<leftarrow>children. f (fst c))" for f :: "nat list \<Rightarrow> nat"
  proof -
    have "map (\<lambda>j. f (cvs j)) [0..<m] = map (f \<circ> fst) children"
      by (rule nth_equalityI) (simp_all add: m_def cvs_def)
    then show ?thesis by (simp add: comp_def)
  qed
  have labels: "n\<le>x" using vols(1)[of vs] by (simp add: n_def x_def)
  have H: "length edges\<le>x" using region_edge_count vols(2)[of vs] unfolding x_def by arith
  have rows: "map (\<lambda>u. deg st (vs!u)) [0..<n]=map (deg st) vs"
    by (rule nth_equalityI) (simp_all add: n_def)
  have copies: "K\<le>y" unfolding len_orig base_def child_sum y_def by (intro sum_list_mono vols)
  have m: "m\<le>y" using child_bucket_formula bucket_count copies by arith
  have arcs: "length merge_links\<le>y"
  proof -
    have ca: "length merge_links \<le> (\<Sum>j\<leftarrow>[0..<m]. ?out (cvs j))"
      by (simp only: length_map length_concat copy_arc_count)
    also have "\<dots> = (\<Sum>c\<leftarrow>children. ?out(fst c))" by (rule child_sum)
    also have "\<dots> \<le> y" unfolding y_def by (intro sum_list_mono vols)
    finally show ?thesis .
  qed
  have inc: "(\<Sum>child\<leftarrow>children. \<Sum>v\<leftarrow>fst child. incident_count(index!v))\<le>y"
  proof -
    have "(\<Sum>child\<leftarrow>children. \<Sum>v\<leftarrow>fst child. incident_count(index!v)) \<le> (\<Sum>c\<leftarrow>children. ?inc(fst c))"
      unfolding cursor_advances_by_child[symmetric] by (rule cursor_advances_degrees[OF heads])
    also have "\<dots>\<le>y" unfolding y_def by (intro sum_list_mono vols)
    finally show ?thesis .
  qed
  have per: "48*nbk + 92*K + 95*length merge_links + 25*n + 18*length edges + 48 \<le> 400*(1+x+y)"
  proof -
    have B: "nbk\<le>1+2*x+4*y"
      by (rule order.trans[OF bucket_count]) (intro add_mono mult_le_mono2 order_refl labels copies)
    have "48*nbk+92*K+95*length merge_links+25*n+18*length edges+48 \<le>
      48*(1+2*x+4*y)+92*y+95*y+25*x+18*x+48"
      by (intro add_mono mult_le_mono2 order_refl B copies arcs labels H)
    also have "\<dots> \<le> 400*(1+x+y)" by (simp add: algebra_simps; linarith)
    finally show ?thesis .
  qed
  have fixed: "Sum_any(the_acost region_setup_budget) + 23*n + 69*K + 24 * m + length merge_links + 44*length edges +
       90*(\<Sum>child\<leftarrow>children. \<Sum>v\<leftarrow>fst child. incident_count(index!v)) + 120 \<le> 200*(1+x+y)"
    unfolding region_setup_credits rows
    apply (rule order.trans[where b="36*x+46*x+x+19+23*x+69*y+24*y+y+44*x+90*y+120"])
     apply (intro add_mono mult_le_mono2 order_refl labels copies m H arcs inc vols(2)[of vs, folded x_def])
    by (simp add: algebra_simps; linarith)
  show ?thesis unfolding region_budget_parts
    using child_merge_credits fixed mult_le_mono2[OF per, of round_limit] by linarith
qed

lemma in_llvm_region_merge: "in_llvm region_merge_budget"
proof -
  have "in_llvm child_rows_budget"
    unfolding child_rows_budget_def build_rows_cost_def
    by (auto simp: row_loop_cost_def for_it_cost_def for_exit_cost_def emit_child_charge_def emit_copy_charge_def
        intro!: in_llvm_sum_list in_llvm_add)
  moreover have "in_llvm pack_budget"
    unfolding pack_budget_def
    by (auto simp: row_loop_cost_def for_it_cost_def for_exit_cost_def visit_edge_cost_def visit_charge_def
        arc_length_charge_def cursor_cost_def cursor_iteration_def cursor_guard_cost_def cursor_body_cost_def
        split: prod.splits intro!: in_llvm_sum_list in_llvm_add)
  moreover have "in_llvm rounds_work"
    unfolding merge_budget_def rounds_budget_def setup_charge_def round_budget_def close_budget_def physical_budget_def
      physical_charge_def finish_charge_def copy_seed_charge_def copy_project_charge_def dial_pass_budget_def seed_budget_def
      bucket_unit_def bucket_fixed_def pop_charge_def improve_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by simp
  moreover have "in_llvm region_setup_budget"
    unfolding region_index_cost_def gather_cost_def region_pass_cost_def region_row_charge_def region_arc_charge_def
      member_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (auto intro!: in_llvm_sum_list in_llvm_add)
  ultimately show ?thesis by (simp add: child_merge_budget_def)
qed

lemma in_llvm_scan: "in_llvm (region_setup_budget + preliminary_budget n h)"
  unfolding region_index_cost_def gather_cost_def region_pass_cost_def region_row_charge_def region_arc_charge_def
    member_charge_def preliminary_budget_def scan_round_charge_def scan_edge_charge_def row_loop_cost_def
    for_it_cost_def for_exit_cost_def
  by (auto intro!: in_llvm_sum_list in_llvm_add)

lemma merge_size_bounds:
  fixes rst :: "nat list"
  defines "x \<equiv> piece_volume rst vs" and "y \<equiv> (\<Sum>child\<leftarrow>children. piece_volume rst (fst child))"
  shows "n \<le> x" "length edges \<le> x" "K \<le> y" "m \<le> y" "length merge_links \<le> y" "nbk \<le> 1 + 2 * x + 4 * y"
proof -
  let ?out="\<lambda>xs. sum_list (map (deg st) xs)"
  have vols: "length xs \<le> piece_volume rst xs" "?out xs \<le> piece_volume rst xs" for xs
    by (induction xs) auto
  have child_sum: "(\<Sum>j\<leftarrow>[0..<m]. f (cvs j)) = (\<Sum>c\<leftarrow>children. f (fst c))" for f :: "nat list \<Rightarrow> nat"
  proof -
    have "map (\<lambda>j. f (cvs j)) [0..<m] = map (f \<circ> fst) children"
      by (rule nth_equalityI) (simp_all add: m_def cvs_def)
    then show ?thesis by (simp add: comp_def)
  qed
  show labels: "n \<le> x" using vols(1)[of vs] by (simp add: n_def x_def)
  show "length edges \<le> x" using region_edge_count vols(2)[of vs] unfolding x_def by arith
  show copies: "K \<le> y" unfolding len_orig base_def child_sum y_def by (intro sum_list_mono vols)
  show "m \<le> y" using child_bucket_formula bucket_count copies by arith
  have ca: "length merge_links \<le> (\<Sum>j\<leftarrow>[0..<m]. ?out (cvs j))"
    by (simp only: length_map length_concat copy_arc_count)
  also have "\<dots> = (\<Sum>c\<leftarrow>children. ?out(fst c))" by (rule child_sum)
  also have "\<dots> \<le> y" unfolding y_def by (intro sum_list_mono vols)
  finally show "length merge_links \<le> y" .
  show "nbk \<le> 1 + 2 * x + 4 * y"
    by (rule order.trans[OF bucket_count]) (intro add_mono mult_le_mono2 order_refl labels copies)
qed

lemma total_shift_eq: "total_shift = int (2 * (K + m))"
proof -
  have s: "(\<Sum>i\<leftarrow>[0..<j]. 2*int(length (cvs i))+2) = int (2*(base j+j))" for j
    unfolding base_def by (induction j) (simp_all add: algebra_simps)
  show ?thesis unfolding total_shift_def s len_orig by simp
qed

lemma low_le: "low \<le> - 2 * int n"
  unfolding low_def floor_def total_shift_eq by simp

text \<open>The answer of the merge, read as labels relative to the zero level \<open>nbk - 1\<close>.\<close>

lemma merge_answer_labels:
  assumes n1: "1 \<le> n" and r: "merge_result merge (levels, succ)"
  shows "(merge = NegCycle \<longrightarrow> succ = 0) \<and> (\<forall>lab. merge = Return lab \<longrightarrow> succ = 1
     \<and> 2 * n \<le> nbk - 1 \<and> map (\<lambda>x. int x - int (nbk - 1)) levels = lab)"
proof (cases merge)
  case NegCycle then show ?thesis using r by (simp add: merge_result_def)
next
  case (Return lab)
  have lv: "succ = 1" "levels = map (\<lambda>x. nat (x - low)) lab" using r Return by (simp_all add: merge_result_def)
  have v: "length lab = n" "\<forall>u<n. - 2 * int n \<le> lab ! u \<and> lab ! u \<le> 0" using merge_valid(1)[OF n1 Return] by simp_all
  have z: "int (nbk - 1) = - low" using low_le by (simp add: nbk_def)
  have "map (\<lambda>x. int x - int (nbk - 1)) levels = lab"
  proof (rule nth_equalityI)
    show "length (map (\<lambda>x. int x - int (nbk - 1)) levels) = length lab" using lv(2) by simp
    fix u assume "u < length (map (\<lambda>x. int x - int (nbk - 1)) levels)"
    then have u: "u < n" using lv(2) v(1) by simp
    have "- 2 * int n \<le> lab ! u" using v(2) u by simp
    then have "0 \<le> lab ! u - low" using low_le by simp
    then show "map (\<lambda>x. int x - int (nbk - 1)) levels ! u = lab ! u" using u v(1) z lv(2) by simp
  qed
  moreover have "2 * n \<le> nbk - 1" using z low_le by linarith
  ultimately show ?thesis using Return lv(1) by simp
qed

text \<open>The weight of a link is at most the largest cost plus the total shift.\<close>

lemma link_weight_le:
  assumes cb: "\<And>i. i < length cst \<Longrightarrow> cst ! i \<le> B" and B: "0 \<le> B"
    and j: "j < length merge_links"
  shows "snd (merge_links ! j) \<le> nat B + 2 * (K + m)"
proof -
  have "merge_links ! j \<in> set merge_links" using j by (rule nth_mem)
  then obtain v w where vw: "(v, w) \<in> set (concat down)" "merge_links ! j = (v, nat w)" by auto
  then obtain f where f: "f < K" "(v, w) \<in> set (arcs_of f)" by (auto simp: down_def)
  obtain e where e: "e \<in> set (region_edges (orig ! f))" "w = cst ! (eid ! e) + off ! f - off ! v"
    using arcs_of_props(3)[OF f] by blast
  have vK: "v < K" by (rule arcs_of_props(1)[OF f])
  obtain jj a where p: "jj < m" "a < length (cvs jj)" "orig ! f = index ! (cvs jj ! a)"
    using copy_pos[OF f(1)] by metis
  have cm: "cvs jj ! a \<in> set vs" using ch[OF p(1)] p(2) by auto
  have u: "orig ! f < n" using vs_index[OF cm] p(3) by simp
  have eo: "e \<in> set (out_edges st (vs ! (orig ! f)))" using region_edge[OF u e(1)] by simp
  have x: "vs ! (orig ! f) < N" using vsN nth_mem[of "orig ! f" vs] u unfolding n_def by blast
  have "st ! Suc (vs ! (orig ! f)) \<le> st ! N" using x csr by (intro sorted_nth_mono) auto
  then have "e < length to" using eo csr by (auto simp: out_edges_def)
  then have "eid ! e < length cst" using heads by blast
  then have c: "cst ! (eid ! e) \<le> B" by (rule cb)
  have o: "off ! f \<le> total_shift" "2 \<le> off ! v" using off_range[OF f(1)] off_range[OF vK] by simp_all
  have "w \<le> B + int (2 * (K + m))" using e(2) c o unfolding total_shift_eq by linarith
  then show ?thesis using vw(2) B by (simp add: nat_le_iff)
qed

end

context recursion
begin

text \<open>A pad has at most twice the volume of its core, so the pieces of a split have at most
  three times the volume of the parent.\<close>

lemma pad_double:
  assumes "core \<subseteq> pad" "pad \<subseteq> P" "P \<subseteq> U"
    and "vol pad - vol core \<le> fraction (vol core) (bits (vol P div vol core) - 1) (24 * L)"
  shows "vol pad \<le> 2 * vol core"
proof -
  have cp: "vol core \<le> vol pad" using assms(1,2,3) by (intro vol_mono) auto
  have b: "bits (vol P div vol core) - 1 \<le> 24 * L"
  proof (cases "vol P div vol core = 0")
    case True then show ?thesis by simp
  next
    case False
    have "2 ^ (bits (vol P div vol core) - 1) \<le> vol P div vol core" using False by (intro two_power_bits_le) simp
    also have "\<dots> \<le> vol P" by simp
    also have "\<dots> \<le> 2 ^ L" using vol_le[OF assms(3)] .
    finally have "bits (vol P div vol core) - 1 \<le> L" by simp
    then show ?thesis by simp
  qed
  have "fraction (vol core) (bits (vol P div vol core) - 1) (24 * L) \<le> vol core"
  proof -
    have "vol core * (bits (vol P div vol core) - 1) \<le> vol core * (24 * L)" using b by (rule mult_le_mono2)
    then have "vol core * (bits (vol P div vol core) - 1) div (24 * L) \<le> vol core * (24 * L) div (24 * L)"
      by (rule div_le_mono)
    then show ?thesis using L_pos by (simp add: fraction_eq)
  qed
  then show ?thesis using assms(4) cp by simp
qed

lemma children_vol_le:
  assumes w: "wf (Call P d cs)"
  shows "(\<Sum>c\<leftarrow>cs. vol (piece c)) \<le> 3 * vol P"
proof -
  from w have P: "P \<subseteq> U" and sp: "cs = [] \<or> light_split P d cs \<or> heavy_split P d cs"
    by (auto elim: wf_Call)
  from sp show ?thesis
  proof (elim disjE)
    assume "cs = []" then show ?thesis by simp
  next
    assume "light_split P d cs"
    then obtain k core pad where
      kp: "\<forall>i<k. core i \<subseteq> pad i \<and> pad i \<subseteq> P \<and> vol (core i) < (vol P + 7) div 8
        \<and> vol (pad i) - vol (core i) \<le> fraction (vol (core i)) (bits (vol P div vol (core i)) - 1) (24 * L)"
      and dj: "\<forall>i<k. \<forall>j<k. i \<noteq> j \<longrightarrow> core i \<inter> core j = {}"
      and cv: "map piece cs = map pad [0..<k] @ [P - (\<Union>i<k. core i)]
        \<or> map piece cs = rev (map pad [0..<k] @ [P - (\<Union>i<k. core i)])"
      unfolding light_split_def by blast
    have sum_cs: "(\<Sum>c\<leftarrow>cs. vol (piece c)) = (\<Sum>i<k. vol (pad i)) + vol (P - (\<Union>i<k. core i))"
    proof -
      have "(\<Sum>c\<leftarrow>cs. vol (piece c)) = sum_list (map vol (map piece cs))" by (simp add: comp_def)
      also have "\<dots> = sum_list (map vol (map pad [0..<k] @ [P - (\<Union>i<k. core i)]))"
      proof -
        let ?l = "map pad [0..<k] @ [P - (\<Union>i<k. core i)]"
        from cv show ?thesis
        proof
          assume a: "map piece cs = ?l" show ?thesis by (simp only: a)
        next
          assume a: "map piece cs = rev ?l" show ?thesis by (simp only: a rev_map[symmetric] sum_list_rev)
        qed
      qed
      also have "\<dots> = (\<Sum>i<k. vol (pad i)) + vol (P - (\<Union>i<k. core i))"
        by (simp add: comp_def sum_list_sum_nth[of "map (\<lambda>i. vol (pad i)) [0..<k]"] atLeast0LessThan)
      finally show ?thesis .
    qed
    have pads: "(\<Sum>i<k. vol (pad i)) \<le> 2 * (\<Sum>i<k. vol (core i))"
      unfolding sum_distrib_left by (intro sum_mono pad_double) (use kp P in auto)
    have "(\<Sum>i<k. vol (core i)) + vol (P - (\<Union>i<k. core i)) = vol P"
      by (rule light_volume) (use kp P dj in auto)
    then show ?thesis using sum_cs pads by linarith
  next
    assume "heavy_split P d cs"
    then obtain c0 c1 c2 where cs: "cs = [c0, c1, c2]" "piece c0 \<subseteq> P" "piece c1 \<subseteq> P" "piece c2 \<subseteq> P"
      unfolding heavy_split_def by blast
    have v: "vol (piece c) \<le> vol P" if "piece c \<subseteq> P" for c using that P by (rule vol_mono)
    show ?thesis using v[OF cs(2)] v[OF cs(3)] v[OF cs(4)] cs(1) by simp
  qed
qed

end

subsection \<open>The program\<close>

type_synonym pot_args = "nat list \<times> nat \<times> nat \<times> nat list \<times> nat list \<times> nat list \<times> nat list \<times> int list \<times> nat list \<times> nat"
type_synonym pot_res = "nat list \<times> nat \<times> nat \<times> nat list \<times> nat list \<times> nat list \<times> nat list \<times> nat list \<times> int list \<times> nat list \<times> nat"
type_synonym kstate = "nat \<times> nat \<times> bool \<times> cpiece option list \<times> solved_child option list \<times> nat list \<times> nat list
  \<times> nat list \<times> nat list \<times> int list \<times> nat list \<times> nat"

definition new_children :: "nat \<Rightarrow> (solved_child option list, ecost) nrest" where
  "new_children n = mop_oarray_new n"

definition drop_children :: "solved_child option list \<Rightarrow> nat \<Rightarrow> (unit, ecost) nrest" where
  "drop_children dir k = drop_pads dir k"

definition count_step :: "nat \<Rightarrow> cpiece option list \<times> nat \<Rightarrow> (cpiece option list \<times> nat, ecost) nrest" where
  "count_step i = (\<lambda>(cover, c). doN {
       (((len, h), buf), cover) \<leftarrow> mop_oarray_extract cover i;
       ne \<leftarrow> SPECc2 ''icmp_eq'' (=) len 0;
       cover \<leftarrow> mop_oarray_upd cover i ((len, h), buf);
       MIf ne (RETURN (cover, c)) (doN { ASSERT (c + 1 < max_snat 64); c \<leftarrow> SPECc2 ''add'' (+) c 1; RETURN (cover, c) })
     })"

definition count_nonempty :: "cpiece option list \<Rightarrow> nat \<Rightarrow> (cpiece option list \<times> nat, ecost) nrest" where
  "count_nonempty cover nc = for_loop 0 nc count_step (cover, 0::nat)"

definition piece_depth :: "nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "piece_depth n d0 = doN {
     ASSERT (4 * n < max_snat 64);
     n4 \<leftarrow> SPECc2 ''mul'' (*) 4 n;
     small \<leftarrow> SPECc2 ''icmp_slt'' (<) d0 n4;
     MIf small (RETURN d0) (RETURN n4)
   }"

definition kids_cond :: "nat \<Rightarrow> kstate \<Rightarrow> (bool, ecost) nrest" where
  "kids_cond nc = (\<lambda>(i, _). SPECc2 ''icmp_slt'' (<) i nc)"

definition kids_step :: "(pot_args \<Rightarrow> (pot_res, ecost) nrest) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> kstate \<Rightarrow> (kstate, ecost) nrest" where
  "kids_step D d dh = (\<lambda>(i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e). doN {
     (((len, h), buf), cover) \<leftarrow> mop_oarray_extract cover i;
     ASSERT (i + 1 < max_snat 64);
     i \<leftarrow> SPECc2 ''add'' (+) i 1;
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) len 0;
     skip \<leftarrow> SPECc2 ''or'' (\<or>) neg empty;
     MIf skip (RETURN (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e)) (doN {
       d' \<leftarrow> MIf h (RETURN dh) (RETURN d);
       (buf, stc, zc, lvc, ix, mem, ban0, ban1, lab, seen, e) \<leftarrow> D (buf, len, d', ix, mem, ban0, ban1, lab, seen, e);
       okc \<leftarrow> SPECc2 ''icmp_eq'' (=) stc 1;
       MIf okc (doN {
           dir \<leftarrow> mop_oarray_upd dir j ((len, zc), (buf, lvc));
           ASSERT (j + 1 < max_snat 64);
           j \<leftarrow> SPECc2 ''add'' (+) j 1;
           RETURN (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e)
         }) (RETURN (i, j, True, cover, dir, ix, mem, ban0, ban1, lab, seen, e))
     })
   })"

definition pot_fail where
  "pot_fail vs dir j ix mem ban0 ban1 lab seen e = doN {
     drop_children dir j;
     lv0 \<leftarrow> mop_array_new vid_assn 0 0;
     RETURN (vs, 0::nat, 0::nat, lv0, ix, mem, ban0, ban1, lab, seen, e)
   }"

text \<open>The scan, the split and the merge are called rather than inlined: each call costs one
  \<open>call\<close> credit and keeps the generated code of the recursion small.\<close>

definition region_scan_call where
  "region_scan_call vs n ix st0 to0 eid0 cst d = mop_call (region_scan vs n ix st0 to0 eid0 cst d)"

definition merge_region_call where
  "merge_region_call vs n ix st0 to0 eid0 cst dir m bound = mop_call (merge_region vs n ix st0 to0 eid0 cst dir m bound)"

definition split_prog_call where
  "split_prog_call N st0 to0 eid0 st1 to1 eid1 cst mass L S vs n d mem ban0 ban1 lab seen e
     = mop_call (split_prog N st0 to0 eid0 st1 to1 eid1 cst mass L S vs n d mem ban0 ban1 lab seen e)"

definition pot_merge where
  "pot_merge st0 to0 eid0 cst S vs n ix dir m mem ban0 ban1 lab seen e = doN {
     ASSERT (128 * S < max_snat 64);
     bound \<leftarrow> SPECc2 ''mul'' (*) 128 S;
     (ix, dir, zp, (levels, succ)) \<leftarrow> merge_region_call vs n ix st0 to0 eid0 cst dir m bound;
     drop_children dir m;
     RETURN (vs, succ, zp, levels, ix, mem, ban0, ban1, lab, seen, e)
   }"

definition pot_recurse where
  "pot_recurse N st0 to0 eid0 st1 to1 eid1 cst mass L S D vs n d ix mem ban0 ban1 lab seen e = doN {
     (ok, cover, nc, mem, ban0, ban1, lab, seen, e) \<leftarrow>
        split_prog_call N st0 to0 eid0 st1 to1 eid1 cst mass L S vs n d mem ban0 ban1 lab seen e;
     ASSERT ok;
     (cover, m) \<leftarrow> count_nonempty cover nc;
     dir \<leftarrow> new_children m;
     dh \<leftarrow> SPECc2 ''udiv'' (div) d 2;
     (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e) \<leftarrow> monadic_WHILEIT (\<lambda>_. True)
       (kids_cond nc) (kids_step D d dh) (0, 0, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e);
     mop_oarray_free cover;
     MIf neg (pot_fail vs dir j ix mem ban0 ban1 lab seen e)
       (pot_merge st0 to0 eid0 cst S vs n ix dir m mem ban0 ban1 lab seen e)
   }"

definition pot_body where
  "pot_body N st0 to0 eid0 st1 to1 eid1 cst mass L S = (\<lambda>D (vs, n, d0, ix, mem, ban0, ban1, lab, seen, e). doN {
     d \<leftarrow> piece_depth n d0;
     (ix, z, lv, st) \<leftarrow> region_scan_call vs n ix st0 to0 eid0 cst d;
     sp \<leftarrow> SPECc2 ''icmp_eq'' (=) st 2;
     MIf sp (pot_recurse N st0 to0 eid0 st1 to1 eid1 cst mass L S D vs n d ix mem ban0 ban1 lab seen e)
       (RETURN (vs, st, z, lv, ix, mem, ban0, ban1, lab, seen, e))
   })"

definition potential_prog where
  "potential_prog N st0 to0 eid0 st1 to1 eid1 cst mass L S vs n d0 ix mem ban0 ban1 lab seen e =
     RECT' (pot_body N st0 to0 eid0 st1 to1 eid1 cst mass L S) (vs, n, d0, ix, mem, ban0, ban1, lab, seen, e)"

subsection \<open>Correctness of the small steps\<close>

lemma bind_consume_return:
  fixes f :: "'a \<Rightarrow> ('b, (string, enat) acost) nrest"
  shows "bindT (NREST.consume (RETURNT x) T) f = NREST.consume (f x) T"
  by (simp add: consume_alt2 nres_acost_bind_assoc)

lemma consume_call_credits:
  assumes m: "M \<le> SPECT (emb' Q (\<lambda>r. ecredits (F r)))" and F: "\<And>r. Q r \<Longrightarrow> F r + 1 \<le> G r"
  shows "consume M (Abstract_Cost.cost ''call'' 1) \<le> SPECT (emb' Q (\<lambda>r. ecredits (G r)))"
proof -
  have "consume M (Abstract_Cost.cost ''call'' 1) \<le> consume (SPECT (emb' Q (\<lambda>r. ecredits (F r)))) (Abstract_Cost.cost ''call'' 1)"
    by (rule consume_mono_ecost[OF order_refl m])
  also have "\<dots> \<le> SPECT (emb' Q (\<lambda>r. ecredits (G r)))"
  proof -
    have "Abstract_Cost.cost ''call'' 1 + ecredits (F r) \<le> ecredits (G r)" if q: "Q r" for r
    proof -
      have "Abstract_Cost.cost ''call'' 1 + ecredits (F r) \<le> ecredits 1 + ecredits (F r)"
        by (rule add_right_mono, rule atom_le_ecredits(3))
      also have "\<dots> \<le> ecredits (G r)" unfolding ecredits_add using F[OF q] by (intro ecredits_mono) simp
      finally show ?thesis .
    qed
    then show ?thesis by (auto simp: consume_def emb'_def le_fun_def)
  qed
  finally show ?thesis .
qed

lemma call_credits:
  assumes m: "M \<le> SPECT (emb Q (lift_acost a))" and a: "in_llvm a" and k: "Sum_any (the_acost a) + 1 \<le> k"
  shows "mop_call M \<le> SPECT (emb Q (ecredits k))"
  unfolding mop_call_def by (rule consume_call_credits[OF spec_to_credits[OF m a order_refl]]) (rule k)

lemma call_add_cost:
  fixes M :: "('r, (string, enat) acost) nrest"
  assumes m: "M \<le> SPECT (emb' Q T)"
  shows "mop_call M \<le> SPECT (emb' Q (\<lambda>r. Abstract_Cost.cost ''call'' 1 + T r))"
proof -
  have "mop_call M \<le> consume (SPECT (emb' Q T)) (Abstract_Cost.cost ''call'' 1)"
    unfolding mop_call_def by (rule consume_mono_ecost[OF order_refl m])
  also have "\<dots> \<le> SPECT (emb' Q (\<lambda>r. Abstract_Cost.cost ''call'' 1 + T r))"
    by (auto simp: consume_def emb'_def le_fun_def)
  finally show ?thesis .
qed

lemma count_nonempty_correct:
  fixes cl :: "(nat list \<times> bool) list"
  assumes nc: "length cl < max_snat 64"
  shows "count_nonempty (map (\<lambda>x. Some (centry x)) cl) (length cl)
    \<le> SPECT (emb (\<lambda>(cover, c). cover = map (\<lambda>x. Some (centry x)) cl \<and> c = length (filter (\<lambda>x. fst x \<noteq> []) cl))
      (ecredits (12 * length cl + 3)))"
proof -
  let ?c0 = "map (\<lambda>x. Some (centry x)) cl"
  let ?I = "\<lambda>i (cover, c). cover = ?c0 \<and> c = length (filter (\<lambda>x. fst x \<noteq> []) (take i cl))"
  let ?C = "mop_array_nth_cost + Abstract_Cost.cost ''icmp_eq'' 1 + mop_array_upd_cost + Abstract_Cost.cost ''if'' 1
    + Abstract_Cost.cost ''add'' (1::nat)"
  have loop: "count_nonempty ?c0 (length cl) \<le> SPECT (emb (?I (length cl)) (lift_acost (row_loop_cost (length cl) ?C)))"
    unfolding count_nonempty_def
  proof (rule row_loop_rule[OF nc])
    show "?I 0 (?c0, 0)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i s assume i: "i < length cl" and I: "?I i s"
    obtain cover c where s: "s = (cover, c)" by (cases s)
    have cv: "cover = ?c0" "c = length (filter (\<lambda>x. fst x \<noteq> []) (take i cl))" using I s by simp_all
    have ci: "c \<le> i" using cv(2) i by (metis length_filter_le length_take min.absorb4 order.strict_implies_order)
    have c1: "c + 1 < max_snat 64" using ci i nc by simp
    have e: "cover ! i = Some (centry (cl ! i))" "i < length cover" using cv(1) i by simp_all
    have tk: "take (Suc i) cl = take i cl @ [cl ! i]" using i by (simp add: take_Suc_conv_app_nth)
    have rb: "cover[i := None, i := Some (centry (cl ! i))] = cover" using e by (metis list_update_id list_update_overwrite)
    show "count_step i s \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding count_step_def s prod.case mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def SPECc2_def
      apply (simp only: e(1) option.sel)
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using e c1 rb cv tk apply (auto simp: emb'_def centry_def lift_acost_propagate lift_acost_cost
          sym_cost_simps norm_cost intro!: le_funI split: prod.splits)
      by (sc_solve; simp)+
  qed
  have loop2: "count_nonempty ?c0 (length cl) \<le> SPECT (emb (\<lambda>(cover, c). cover = ?c0 \<and> c = length (filter (\<lambda>x. fst x \<noteq> []) cl))
      (lift_acost (row_loop_cost (length cl) ?C)))"
    using loop by simp
  show ?thesis
    apply (rule spec_to_credits[OF loop2])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
qed

lemma piece_depth_correct:
  assumes "4 * n < max_snat 64"
  shows "piece_depth n d0 \<le> SPECT (emb (\<lambda>d. d = min d0 (4 * n)) (ecredits 3))"
  unfolding piece_depth_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (simp add: min_def; fail), (credits_sum, simp)) | (use assms in simp; fail))+
  done

subsection \<open>The cost of a call tree\<close>

text \<open>
  The work charged to a call: zero for an empty piece, which is never visited, and otherwise a
  multiple of \<open>V log V\<close> for the scans and the split of a piece of volume \<open>V\<close>, plus the merge,
  which runs at most \<open>128 S + 1\<close> rounds over the piece and its children.
\<close>

lemma of_nat_sum_list_nat: "real (sum_list (xs::nat list)) = sum_list (map real xs)"
  by (induction xs) simp_all

context pot_ctx
begin

definition pvol :: "nat call \<Rightarrow> nat" where "pvol c = sum (\<lambda>v. mass ! v) (piece c)"

definition pwork :: "nat call \<Rightarrow> nat" where
  "pwork c = (if piece c = {} then 0 else 1100000 * (pvol c * cH (pvol c))
     + 600 * Suc (128 * S) * (Suc (pvol c) + sum_list (map pvol (children c))))"

primrec twork :: "nat call \<Rightarrow> nat" where
  "twork (Call P d cs) = pwork (Call P d cs) + sum_list (map twork cs)"

lemma twork_tsum: "real (twork t) = tsum (\<lambda>s. real (pwork s)) t"
proof (induction t)
  case (Call P d cs)
  have m: "map (\<lambda>c. real (twork c)) cs = map (tsum (\<lambda>s. real (pwork s))) cs" using Call.IH by (intro map_cong) auto
  have "sum_list (map (\<lambda>c. real (twork c)) cs) = sum_list (map (tsum (\<lambda>s. real (pwork s))) cs)" by (simp only: m)
  then show ?case by (simp add: tsum.simps of_nat_sum_list_nat comp_def)
qed

text \<open>The work of a call is within the local bound that \<open>scaling_recursion_cost\<close> sums over the
  call trees: \<open>V log V\<close> plus \<open>128 S + 1\<close> times the volumes of the piece and its children.\<close>

lemma pwork_local:
  assumes m: "\<And>v. v \<in> piece s \<Longrightarrow> 1 \<le> mass ! v" and fin: "finite (piece s)"
  shows "real (pwork s) \<le> 2300000 * (real (pvol s) * log 2 (real (pvol s))
    + real (128 * S + 1) * (real (pvol s) + (\<Sum>c\<leftarrow>children s. real (pvol c))))"
proof (cases "piece s = {}")
  case True
  have "0 \<le> (\<Sum>c\<leftarrow>children s. real (pvol c))" by (rule sum_list_nonneg) auto
  then show ?thesis using True by (simp add: pwork_def pvol_def)
next
  case False
  define V where "V = pvol s"
  define Z where "Z = sum_list (map pvol (children s))"
  define Q where "Q = Suc (128 * S)"
  have V1: "1 \<le> V"
  proof -
    obtain v where v: "v \<in> piece s" using False by blast
    have "mass ! v \<le> sum (\<lambda>v. mass ! v) (piece s)" using v fin by (intro member_le_sum) simp_all
    then show ?thesis using m[OF v] by (simp add: V_def pvol_def)
  qed
  have Zr: "real Z = (\<Sum>c\<leftarrow>children s. real (pvol c))" by (simp add: Z_def of_nat_sum_list_nat comp_def)
  have lg: "real (Discrete.log (Suc V)) \<le> 1 + log 2 (real V)"
  proof -
    have "real (Discrete.log (Suc V)) \<le> log 2 (real (Suc V))"
      unfolding Discrete.log_altdef by (simp add: of_nat_floor)
    also have "\<dots> \<le> log 2 (2 * real V)" using V1 by (intro log_le_cancel_iff[THEN iffD2]) simp_all
    also have "\<dots> = 1 + log 2 (real V)" using V1 by (simp add: log_mult)
    finally show ?thesis .
  qed
  have l0: "0 \<le> log 2 (real V)" using V1 by simp
  have w: "real (V * cH V) \<le> real V * log 2 (real V) + 2 * real V"
  proof -
    have "real (V * cH V) = real V * (1 + real (Discrete.log (Suc V)))" by (simp add: algebra_simps)
    also have "\<dots> \<le> real V * (2 + log 2 (real V))" using lg by (intro mult_left_mono) simp_all
    finally show ?thesis by (simp add: algebra_simps)
  qed
  have pw: "real (pwork s) = 1100000 * real (V * cH V) + 600 * real Q * (real V + 1 + real Z)"
    using False by (simp add: pwork_def V_def Z_def Q_def algebra_simps)
  have Q1: "1 \<le> real Q" by (simp add: Q_def)
  have vl: "0 \<le> real V * log 2 (real V)" using l0 by simp
  have "real (pwork s) \<le> 1100000 * (real V * log 2 (real V)) + 2200000 * real V + 600 * real Q * (real V + 1 + real Z)"
    unfolding pw using w by simp
  also have "\<dots> \<le> 2300000 * (real V * log 2 (real V)) + 2300000 * real Q * real V + 2300000 * real Q * real Z"
  proof -
    have b: "600 * real Q * (real V + 1 + real Z) = 600 * (real Q * real V) + 600 * real Q + 600 * (real Q * real Z)"
      by (simp add: algebra_simps)
    have r: "2300000 * real Q * real V = 2300000 * (real Q * real V)" "2300000 * real Q * real Z = 2300000 * (real Q * real Z)"
      by simp_all
    have a: "real V \<le> real Q * real V" using Q1 V1 by simp
    have d: "real Q \<le> real Q * real V" using Q1 V1 by simp
    have e: "0 \<le> real Q * real Z" by simp
    show ?thesis unfolding b r using a d e vl by linarith
  qed
  also have "\<dots> = 2300000 * (real V * log 2 (real V) + real (128 * S + 1) * (real V + real Z))"
    by (simp add: Q_def algebra_simps)
  finally show ?thesis unfolding Zr V_def .
qed

lemma pwork_empty[simp]: "pwork (Call {} d cs) = 0"
  by (simp add: pwork_def)

lemma twork_empty[simp]: "twork (Call {} d []) = 0"
  by simp

end

fun kapp :: "(nat list \<times> int list) list \<Rightarrow> nat call list \<Rightarrow> kres \<Rightarrow> kres" where
  "kapp chs ts (KOk chs' ts') = KOk (chs @ chs') (ts @ ts')"
| "kapp chs ts (KNeg ts') = KNeg (ts @ ts')"

fun ktrees :: "kres \<Rightarrow> nat call list" where
  "ktrees (KOk chs ts) = ts"
| "ktrees (KNeg ts) = ts"

lemma kapp_nil[simp]: "kapp [] [] kr = kr" by (cases kr) simp_all

lemma kapp_kcons: "kapp chs ts (kcons c t kr) = kapp (chs @ (case c of None \<Rightarrow> [] | Some x \<Rightarrow> [x])) (ts @ [t]) kr"
  by (cases kr; cases c) simp_all

lemma ktrees_kcons[simp]: "ktrees (kcons c t kr) = t # ktrees kr" by (cases kr) simp_all

definition dentry :: "nat list \<times> int list \<Rightarrow> nat \<Rightarrow> solved_child option" where
  "dentry ch z = Some ((length (fst ch), z), (fst ch, map (\<lambda>y. nat (int z + y)) (snd ch)))"

lemma replicate_upd_drop:
  "i < length xs \<Longrightarrow> (replicate i None @ drop i (map Some xs))[i := None] = replicate (Suc i) None @ drop (Suc i) (map Some xs)"
  by (simp add: Cons_nth_drop_Suc[symmetric] list_update_append replicate_append_same[symmetric])

lemma filter_take_Suc: "i < length xs \<Longrightarrow> filter P (take (Suc i) xs) = filter P (take i xs) @ (if P (xs ! i) then [xs ! i] else [])"
  by (simp add: take_Suc_conv_app_nth)

subsection \<open>The specification of a call\<close>

locale pot_prog = pot_root N st0 to0 eid0 st1 to1 eid1 cst mass L S E cw U
  for N st0 to0 eid0 st1 to1 eid1 cst mass L S E cw U +
  assumes heads0: "\<And>x. x < N \<Longrightarrow> count_list to0 x \<le> deg st1 x"
    and capN: "N < 2 ^ 56" and cap0: "length to0 < 2 ^ 56" and cap1: "length to1 < 2 ^ 56"
    and capL: "(2::nat) ^ L < 2 ^ 56" and capc: "\<And>i. i < length cst \<Longrightarrow> \<bar>cst ! i\<bar> < 2 ^ 56"
begin

definition pres :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> marks \<Rightarrow> mresult \<times> nat call \<times> pst" where
  "pres vs d0 ix m = the (potential vs d0 (ix, m))"

definition res_ok :: "nat list \<Rightarrow> mresult \<Rightarrow> nat \<times> nat \<times> nat list \<Rightarrow> bool" where
  "res_ok vs r = (\<lambda>(st, z, lv). (r = NegCycle \<longrightarrow> st = 0)
     \<and> (\<forall>lab. r = Return lab \<longrightarrow> st = 1 \<and> 2 * length vs \<le> z \<and> map (\<lambda>x. int x - int z) lv = lab))"

definition pot_post :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> marks \<Rightarrow> pot_res \<Rightarrow> bool" where
  "pot_post vs d0 ix m = (\<lambda>(vs', st, z, lv, ix', mem', ban0', ban1', lab', seen', e').
     vs' = vs \<and> mem' = replicate N 0 \<and> ban0' = replicate N 0 \<and> ban1' = replicate N 0
     \<and> snd (snd (pres vs d0 ix m)) = (ix', (lab', seen', e'))
     \<and> res_ok vs (fst (pres vs d0 ix m)) (st, z, lv)
     \<and> e' \<le> snd (snd m) + twork (fst (snd (pres vs d0 ix m))))"

definition pot_cost :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> marks \<Rightarrow> pot_res \<Rightarrow> ecost" where
  "pot_cost vs d0 ix m = (\<lambda>(_, _, _, _, _, _, _, _, _, _, e'). ecredits (snd (snd m) + twork (fst (snd (pres vs d0 ix m))) - e'))"

definition pot_spec :: "pot_args \<Rightarrow> (pot_res, ecost) nrest" where
  "pot_spec = (\<lambda>(vs, n, d0, ix, mem, ban0, ban1, lab, seen, e).
     SPECT (emb' (pot_post vs d0 ix (lab, seen, e)) (pot_cost vs d0 ix (lab, seen, e))))"

definition pot_pre :: "pot_args \<Rightarrow> bool" where
  "pot_pre = (\<lambda>(vs, n, d0, ix, mem, ban0, ban1, lab, seen, e). pre vs d0 (ix, (lab, seen, e)) \<and> n = length vs
     \<and> mem = replicate N 0 \<and> ban0 = replicate N 0 \<and> ban1 = replicate N 0)"

subsection \<open>The scan and the merge of one call\<close>

abbreviation "lvol xs \<equiv> sum_list (map (\<lambda>v. mass ! v) xs)"

lemma vol_fit: "distinct vs \<Longrightarrow> set vs \<subseteq> U \<Longrightarrow> lvol vs \<le> 2 ^ L"
  using vol_list vol_U_le by simp

lemma len_le_vol: "set vs \<subseteq> {..<N} \<Longrightarrow> length vs \<le> lvol vs"
  using mdeg by (induction vs) (auto, fastforce)

lemma pvol_le: "set xs \<subseteq> {..<N} \<Longrightarrow> (\<Sum>v\<leftarrow>xs. Suc (deg st0 v + deg st1 v)) \<le> lvol xs"
proof (induction xs)
  case (Cons a xs)
  have "deg st0 a + deg st1 a < mass ! a" using Cons.prems by (intro mdeg) simp
  then show ?case using Cons by simp
qed simp

lemma degs_le: "set xs \<subseteq> {..<N} \<Longrightarrow> length xs + (\<Sum>v\<leftarrow>xs. deg st0 v) \<le> lvol xs"
  using mdeg by (induction xs) (auto, fastforce)

lemma region_scan_credits:
  assumes vs: "distinct vs" "set vs \<subseteq> U" and len: "length old = N"
  shows "region_scan_call vs (length vs) old st0 to0 eid0 cst d \<le> SPECT (emb (\<lambda>(idx, r). idx = region vs old
      \<and> scan_decision (length vs) d (initial_scan vs idx) r) (ecredits (415 * lvol vs + 415)))"
proof -
  have vsN: "set vs \<subseteq> {..<N}" using vs(2) U(2) by blast
  have nl: "length vs \<le> N" using distinct_card[OF vs(1)] card_mono[of "{..<N}" "set vs"] vsN by simp
  have cap: "N < max_snat 64" "length to0 < max_snat 64" "2 * length vs + 2 < max_snat 64"
    "\<And>q. q < length cst \<Longrightarrow> cst ! q + 2 \<in> sints 64"
  proof -
    show "N < max_snat 64" "length to0 < max_snat 64" "2 * length vs + 2 < max_snat 64"
      using capN cap0 nl by (simp_all add: max_snat_def)
    show "cst ! q + 2 \<in> sints 64" if "q < length cst" for q
      using capc[OF that] by (intro sints_64) (simp_all add: abs_less_iff)
  qed
  note R = region_scan_correct[OF vs(1) vsN len cap]
  interpret M: merge_graph N st0 to0 eid0 cst vs "region vs old" "[]" 0 E cw by (rule region_without_children[OF vs(1) vsN len])
  have eq: "region_index_cost (length vs) + merge_graph.gather_cost st0 to0 eid0 cst vs (region vs old)
      + preliminary_budget (length vs) (length (scan_edges vs (region vs old)))
      = M.region_setup_budget + preliminary_budget M.n (length M.edges)"
    by (simp add: M.n_def)
  have il: "in_llvm (region_index_cost (length vs) + merge_graph.gather_cost st0 to0 eid0 cst vs (region vs old)
      + preliminary_budget (length vs) (length (scan_edges vs (region vs old))))"
    unfolding eq by (rule M.in_llvm_scan)
  have "Sum_any (the_acost (M.region_setup_budget + preliminary_budget M.n (length M.edges))) + 1
      = Sum_any (the_acost (M.region_setup_budget + preliminary_budget M.n (length M.edges) + Abstract_Cost.cost ''store'' 1))"
    using in_llvm_wfR2[OF M.in_llvm_scan] by (simp add: sum_credits_add sum_credits_single wfR2_cost)
  also have "\<dots> \<le> 415 * (1 + M.n + (\<Sum>v\<leftarrow>vs. deg st0 v))" by (rule M.region_scan_volume_credits)
  also have "\<dots> \<le> 415 * lvol vs + 415" using degs_le[OF vsN] by (simp add: M.n_def)
  finally have b: "Sum_any (the_acost (region_index_cost (length vs) + merge_graph.gather_cost st0 to0 eid0 cst vs (region vs old)
      + preliminary_budget (length vs) (length (scan_edges vs (region vs old))))) + 1 \<le> 415 * lvol vs + 415"
    unfolding eq by simp
  show ?thesis unfolding region_scan_call_def by (rule call_credits[OF R il b])
qed

lemma merge_graph_of:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}" and ix: "length ix = N" "\<And>i. i < length vs \<Longrightarrow> ix ! (vs ! i) = i"
    and chv: "\<And>x. x \<in> set chs \<Longrightarrow> distinct (fst x) \<and> set (fst x) \<subseteq> set vs \<and> fst x \<noteq> [] \<and> labels_ok (fst x) (snd x)"
  shows "merge_graph N st0 to0 eid0 cst vs ix chs E cw"
proof unfold_locales
  show "length st0 = Suc N" "sorted st0" "st0 ! N = length to0" "length eid0 = length to0"
    using csr0 by simp_all
  show "\<And>e. e < length to0 \<Longrightarrow> to0 ! e < N \<and> eid0 ! e < length cst" using csr0 by simp
  show "\<And>x e. x < N \<Longrightarrow> e \<in> set (out_edges st0 x) \<Longrightarrow> (x, to0 ! e) \<in> E \<and> cst ! (eid0 ! e) = cw x (to0 ! e)"
    by (rule E0)
  show "\<And>x y. (x, y) \<in> E \<Longrightarrow> x < N \<and> (\<exists>e\<in>set (out_edges st0 x). to0 ! e = y)" by (rule E0')
  show "\<And>x y. (x, y) \<in> E \<Longrightarrow> - 2 \<le> cw x y" by (rule lowc)
  show "distinct vs" "set vs \<subseteq> {..<N}" "length ix = N" by (rule vs(1), rule vs(2), rule ix(1))
  show "\<And>i. i < merge_ctx.n vs \<Longrightarrow> ix ! (vs ! i) = i" using ix(2) by (simp add: merge_ctx.n_def)
  show "\<And>j. j < merge_ctx.m chs \<Longrightarrow> length (merge_ctx.cys chs j) = length (merge_ctx.cvs chs j)
      \<and> distinct (merge_ctx.cvs chs j) \<and> set (merge_ctx.cvs chs j) \<subseteq> set vs \<and> merge_ctx.cvs chs j \<noteq> []"
    using chv by (auto simp: merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def labels_ok_def)
  show "\<And>j a. j < merge_ctx.m chs \<Longrightarrow> a < length (merge_ctx.cvs chs j)
      \<Longrightarrow> - 2 * int (length (merge_ctx.cvs chs j)) \<le> merge_ctx.cys chs j ! a \<and> merge_ctx.cys chs j ! a \<le> 0"
    using chv by (auto simp: merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def labels_ok_def)
  show "\<And>j a b. j < merge_ctx.m chs \<Longrightarrow> a < length (merge_ctx.cvs chs j) \<Longrightarrow> b < length (merge_ctx.cvs chs j)
      \<Longrightarrow> (merge_ctx.cvs chs j ! a, merge_ctx.cvs chs j ! b) \<in> E
      \<Longrightarrow> merge_ctx.cys chs j ! b \<le> merge_ctx.cys chs j ! a + cw (merge_ctx.cvs chs j ! a) (merge_ctx.cvs chs j ! b)"
    using chv by (auto simp: merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def labels_ok_def)
qed

lemma bits_le_self: "bits x \<le> x"
proof (induction x rule: less_induct)
  case (less x)
  show ?case
  proof (cases "x = 0")
    case False
    then have "bits x = Suc (bits (x div 2))" by (simp add: bits_pos)
    moreover have "bits (x div 2) \<le> x div 2" using False by (intro less.IH) simp
    ultimately show ?thesis using False by linarith
  qed simp
qed

lemma S_small: "128 * S < 2 ^ 30"
proof -
  have "max 1 (bits (L - 1)) \<le> 64" using bits_le_self[of "L - 1"] L by simp
  then have "S \<le> 384 * 64 * 64" unfolding S using L by (intro mult_mono) simp_all
  then show ?thesis by simp
qed

lemma pot_merge_correct:
  assumes vs: "distinct vs" "set vs \<subseteq> U" "vs \<noteq> []" and ix2: "length ix2 = N"
    and chv: "\<And>x. x \<in> set chs \<Longrightarrow> distinct (fst x) \<and> set (fst x) \<subseteq> set vs \<and> fst x \<noteq> [] \<and> labels_ok (fst x) (snd x)"
    and zs: "length zs = length chs" "\<forall>q<length chs. 2 * length (fst (chs ! q)) \<le> zs ! q"
    and dir: "dir = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<length chs]"
    and yv: "(\<Sum>x\<leftarrow>chs. lvol (fst x)) \<le> 3 * lvol vs"
  defines "R \<equiv> merge_ctx.merge st0 to0 eid0 cst vs (region vs ix2) chs (128 * S)"
    and "MW \<equiv> 600 * Suc (128 * S) * (1 + lvol vs + (\<Sum>x\<leftarrow>chs. lvol (fst x)))"
  shows "pot_merge st0 to0 eid0 cst S vs (length vs) ix2 dir (length chs) mem ban0 ban1 lab seen e
    \<le> SPECT (emb (\<lambda>(vs', st, z, lv, ix', mem', ban0', ban1', lab', seen', e'). vs' = vs \<and> ix' = region vs ix2
        \<and> mem' = mem \<and> ban0' = ban0 \<and> ban1' = ban1 \<and> lab' = lab \<and> seen' = seen \<and> e' = e \<and> res_ok vs R (st, z, lv))
      (ecredits (MW + 6 * length chs + 8)))"
proof -
  let ?ix = "region vs ix2"
  have vsN: "set vs \<subseteq> {..<N}" using vs(2) U(2) by blast
  have rp: "length ?ix = N" "\<And>i. i < length vs \<Longrightarrow> ?ix ! (vs ! i) = i" using region_props[OF vs(1) vsN ix2] by simp_all
  interpret M: merge_graph N st0 to0 eid0 cst vs ?ix chs "128 * S" E cw by (rule merge_graph_of[OF vs(1) vsN rp chv])
  have Mm: "M.m = length chs" and Mn: "M.n = length vs" by (simp_all add: M.m_def M.n_def)
  have n1: "1 \<le> M.n" using vs(3) Mn by (cases vs) simp_all
  have Z: "length zs = M.m \<and> (\<forall>j<M.m. 2 * length (M.cvs j) \<le> zs ! j)" using zs by (simp add: Mm M.cvs_def)
  have dirc: "map (\<lambda>j. Some (M.child_entry zs j)) [0..<length chs] = dir"
    unfolding dir by (simp add: M.child_entry_def dentry_def M.cvs_def M.cys_def)
  have idx: "?ix = local_index vs ix2" by (simp add: local_index_region)
  have Vl: "lvol vs \<le> 2 ^ L" by (rule vol_fit[OF vs(1,2)])
  let ?x = "\<Sum>v\<leftarrow>vs. Suc (deg st0 v + deg st1 v)" and ?y = "\<Sum>child\<leftarrow>chs. \<Sum>v\<leftarrow>fst child. Suc (deg st0 v + deg st1 v)"
  let ?Y = "\<Sum>x\<leftarrow>chs. lvol (fst x)"
  have xV: "?x \<le> lvol vs" by (rule pvol_le[OF vsN])
  have yY: "?y \<le> ?Y"
  proof (rule sum_list_mono)
    fix x assume x: "x \<in> set chs"
    have "set (fst x) \<subseteq> {..<N}" using chv[OF x] vsN by blast
    then show "(\<Sum>v\<leftarrow>fst x. Suc (deg st0 v + deg st1 v)) \<le> lvol (fst x)" by (rule pvol_le)
  qed
  note sb = M.merge_size_bounds[of st1]
  have big: "lvol vs < 2 ^ 56" using Vl capL by simp
  have tl: "M.total_shift = int (2 * (M.K + M.m))" by (rule M.total_shift_eq)
  have lowv: "M.low = - 2 * int M.n - int (2 * (M.K + M.m))" by (simp add: M.low_def M.floor_def tl)
  have size: "M.K + length M.merge_links < max_snat 64" "M.nbk < max_snat 64" "length M.edges < max_snat 64"
    "nat (2 - M.low) < max_snat 64" "\<And>j. j < length M.merge_links \<Longrightarrow> snd (M.merge_links ! j) < max_snat 64"
  proof -
    show "M.K + length M.merge_links < max_snat 64" using sb(3,5) yY yv big by (simp add: max_snat_def)
    show "M.nbk < max_snat 64" using sb(6) xV yY yv big by (simp add: max_snat_def)
    show "length M.edges < max_snat 64" using sb(2) xV big by (simp add: max_snat_def)
    show "nat (2 - M.low) < max_snat 64" using lowv sb(1,3,4) xV yY yv big by (simp add: max_snat_def)
    show "snd (M.merge_links ! j) < max_snat 64" if j: "j < length M.merge_links" for j
    proof -
      have cb: "\<And>i. i < length cst \<Longrightarrow> cst ! i \<le> (2::int) ^ 56" using capc by (simp add: abs_less_iff less_imp_le)
      have z: "(0::int) \<le> 2 ^ 56" by simp
      have "snd (M.merge_links ! j) \<le> nat (2 ^ 56) + 2 * (M.K + M.m)" by (rule M.link_weight_le[OF cb z j])
      then show ?thesis using sb(3,4) yY yv big by (simp add: max_snat_def)
    qed
  qed
  have cap: "N < max_snat 64" "length to0 < max_snat 64" "\<And>q. q < length cst \<Longrightarrow> cst ! q + 2 \<in> sints 64"
  proof -
    show "N < max_snat 64" "length to0 < max_snat 64" using capN cap0 by (simp_all add: max_snat_def)
    show "cst ! q + 2 \<in> sints 64" if "q < length cst" for q
      using capc[OF that] by (intro sints_64) (simp_all add: abs_less_iff)
  qed
  have MR: "merge_region vs (length vs) ix2 st0 to0 eid0 cst dir (length chs) (128 * S) \<le> SPECT (emb
      (\<lambda>(idx, r). idx = ?ix \<and> (case r of (dir', z, r') \<Rightarrow> dir' = dir \<and> z = M.nbk - 1 \<and> M.merge_result M.merge r'))
      (lift_acost M.region_merge_budget))"
    using M.merge_region_correct[OF Z ix2 idx cap size] unfolding Mn Mm dirc by simp
  have rl: "Suc (min (128 * S) (M.n - 1)) \<le> Suc (128 * S)" by simp
  have mb: "Sum_any (the_acost M.region_merge_budget) + 1 \<le> MW"
  proof -
    have "Sum_any (the_acost M.region_merge_budget) + 1 = Sum_any (the_acost (M.region_merge_budget + Abstract_Cost.cost ''store'' 1))"
      using in_llvm_wfR2[OF M.in_llvm_region_merge] by (simp add: sum_credits_add sum_credits_single wfR2_cost)
    also have "\<dots> \<le> 200 * (1 + ?x + ?y) + Suc (min (128 * S) (M.n - 1)) * (400 * (1 + ?x + ?y))"
      by (rule M.region_merge_degree_credits[OF heads0])
    also have "\<dots> \<le> 200 * (1 + ?x + ?y) + Suc (128 * S) * (400 * (1 + ?x + ?y))"
      by (intro add_mono mult_le_mono1 rl order_refl)
    also have "\<dots> \<le> 600 * Suc (128 * S) * (1 + ?x + ?y)" by (simp add: algebra_simps)
    also have "\<dots> \<le> MW" unfolding MW_def using xV yY by (intro mult_le_mono2) simp
    finally show ?thesis by simp
  qed
  have MRc: "merge_region_call vs (length vs) ix2 st0 to0 eid0 cst dir (length chs) (128 * S) \<le> SPECT (emb
      (\<lambda>(idx, r). idx = ?ix \<and> (case r of (dir', z, r') \<Rightarrow> dir' = dir \<and> z = M.nbk - 1 \<and> M.merge_result M.merge r'))
      (ecredits MW))"
    unfolding merge_region_call_def by (rule call_credits[OF MR M.in_llvm_region_merge mb])
  have DROP: "drop_children dd (length chs) \<le> SPECT (emb (\<lambda>_. True) (ecredits (6 * length chs + 3)))" if "dd = dir" for dd
    unfolding drop_children_def that dir
    by (rule drop_pads_correct) (use sb(4) yY yv big Mm in \<open>auto simp: dentry_def max_snat_def\<close>)
  have RR: "R = M.merge" by (simp add: R_def)
  have ro: "res_ok vs R (succ, M.nbk - 1, levels)" if "M.merge_result M.merge (levels, succ)" for levels succ
    using M.merge_answer_labels[OF n1 that] unfolding RR Mn by (simp add: res_ok_def)
  have s128: "128 * S < max_snat 64" using S_small by (simp add: max_snat_def)
  show ?thesis
    unfolding pot_merge_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF MRc] gwp_use_spec[OF DROP])
    apply ((rule emb_leI, (use ro in auto; fail), (credits_sum, simp)) | (use s128 in simp; fail))+
    done
qed

subsection \<open>The loop over the children\<close>

text \<open>
  After \<open>i\<close> pieces, the run of the model over the whole cover is the run over the rest from the
  current state, behind the solved children \<open>chs\<close> and the trees \<open>ts\<close> of the first \<open>i\<close> pieces;
  after a negative cycle the run is over and the remaining pieces are leaves. The potential
  holds the work of the remaining calls of the model and a constant per remaining piece.
\<close>

definition kids_inv :: "nat \<Rightarrow> (nat list \<times> bool) list \<Rightarrow> pst \<Rightarrow> nat \<Rightarrow> kstate \<Rightarrow> bool" where
  "kids_inv d cl s0 m = (\<lambda>(i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e).
     i \<le> length cl \<and> mem = replicate N 0 \<and> ban0 = replicate N 0 \<and> ban1 = replicate N 0
     \<and> cover = replicate i None @ drop i (map (\<lambda>x. Some (centry x)) cl) \<and> marks_ok (lab, seen, e) \<and> length ix = N
     \<and> j \<le> length (filter (\<lambda>x. fst x \<noteq> []) (take i cl))
     \<and> (\<exists>chs ts zs. length ts = i \<and> length chs = j \<and> length zs = j
         \<and> (\<forall>q<j. 2 * length (fst (chs ! q)) \<le> zs ! q)
         \<and> dir = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<j] @ replicate (m - j) None
         \<and> (\<not> neg \<longrightarrow> map fst chs = filter (\<lambda>p. p \<noteq> []) (map fst (take i cl))
              \<and> kids potential d cl s0 = map_option (\<lambda>(kr, s'). (kapp chs ts kr, s')) (kids potential d (drop i cl) (ix, (lab, seen, e))))
         \<and> (neg \<longrightarrow> kids potential d cl s0 = Some (KNeg (ts @ cover_leaves d (drop i cl)), (ix, (lab, seen, e))))))"

definition kids_pot :: "nat \<Rightarrow> (nat list \<times> bool) list \<Rightarrow> kstate \<Rightarrow> nat" where
  "kids_pot d cl = (\<lambda>(i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e).
     e + 32 * (length cl - i) + (if neg then 0
       else sum_list (map twork (ktrees (fst (the (kids potential d (drop i cl) (ix, (lab, seen, e)))))))))"

lemma kids_skip:
  assumes I: "kids_inv d cl s0 m (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e)"
    and i: "i < length cl" and x: "cl ! i = (p, h)" and sk: "neg \<or> p = []"
  shows "kids_inv d cl s0 m (Suc i, j, neg, cover[i := None], dir, ix, mem, ban0, ban1, lab, seen, e)
    \<and> kids_pot d cl (Suc i, j, neg, cover[i := None], dir, ix, mem, ban0, ban1, lab, seen, e) + 32
       = kids_pot d cl (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e)"
proof -
  obtain chs ts zs where I': "i \<le> length cl" "mem = replicate N 0" "ban0 = replicate N 0" "ban1 = replicate N 0"
    "cover = replicate i None @ drop i (map (\<lambda>x. Some (centry x)) cl)" "marks_ok (lab, seen, e)" "length ix = N"
    "j \<le> length (filter (\<lambda>x. fst x \<noteq> []) (take i cl))"
    "length ts = i" "length chs = j" "length zs = j" "\<forall>q<j. 2 * length (fst (chs ! q)) \<le> zs ! q"
    "dir = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<j] @ replicate (m - j) None"
    "\<not> neg \<longrightarrow> map fst chs = filter (\<lambda>p. p \<noteq> []) (map fst (take i cl))
       \<and> kids potential d cl s0 = map_option (\<lambda>(kr, s'). (kapp chs ts kr, s')) (kids potential d (drop i cl) (ix, (lab, seen, e)))"
    "neg \<longrightarrow> kids potential d cl s0 = Some (KNeg (ts @ cover_leaves d (drop i cl)), (ix, (lab, seen, e)))"
    using I unfolding kids_inv_def by auto
  have dr: "drop i cl = (p, h) # drop (Suc i) cl" using i x by (simp add: Cons_nth_drop_Suc[symmetric])
  have cv: "cover[i := None] = replicate (Suc i) None @ drop (Suc i) (map (\<lambda>x. Some (centry x)) cl)"
    using replicate_upd_drop[of i "map centry cl"] i I'(5) by (simp add: comp_def)
  have jj: "j \<le> length (filter (\<lambda>x. fst x \<noteq> []) (take (Suc i) cl))"
    using I'(8) filter_take_Suc[OF i] by simp
  let ?t = "Call (set p) (if h then d div 2 else d) []"
  let ?s = "(ix, (lab, seen, e))"
  show ?thesis
  proof (cases neg)
    case True
    have cl: "cover_leaves d (drop i cl) = ?t # cover_leaves d (drop (Suc i) cl)"
      unfolding dr by (simp add: cover_leaves_def)
    have inv: "kids_inv d cl s0 m (Suc i, j, neg, cover[i := None], dir, ix, mem, ban0, ban1, lab, seen, e)"
      unfolding kids_inv_def prod.case using I' i jj True cv cl
      by (intro conjI exI[of _ chs] exI[of _ "ts @ [?t]"] exI[of _ zs]) auto
    then show ?thesis using True i by (simp add: kids_pot_def)
  next
    case False
    then have p: "p = []" using sk by simp
    let ?t0 = "Call {} (if h then d div 2 else d) []"
    have k: "kids potential d (drop i cl) ?s
       = Option.bind (kids potential d (drop (Suc i) cl) ?s) (\<lambda>(kr, s'). Some (kcons None ?t0 kr, s'))"
      unfolding dr using p by (simp add: Let_def)
    have eq: "map_option (\<lambda>(kr, s'). (kapp chs ts kr, s')) (kids potential d (drop i cl) ?s)
      = map_option (\<lambda>(kr, s'). (kapp chs (ts @ [?t0]) kr, s')) (kids potential d (drop (Suc i) cl) ?s)"
      unfolding k by (cases "kids potential d (drop (Suc i) cl) ?s") (auto simp: kapp_kcons)
    have fc: "map fst chs = filter (\<lambda>p. p \<noteq> []) (map fst (take (Suc i) cl))"
      using I'(14) False i x p by (simp add: take_Suc_conv_app_nth)
    have inv: "kids_inv d cl s0 m (Suc i, j, neg, cover[i := None], dir, ix, mem, ban0, ban1, lab, seen, e)"
      unfolding kids_inv_def prod.case using I' i jj False cv eq fc
      by (intro conjI exI[of _ chs] exI[of _ "ts @ [?t0]"] exI[of _ zs]) auto
    have tr: "sum_list (map twork (ktrees (fst (the (kids potential d (drop i cl) ?s)))))
      = sum_list (map twork (ktrees (fst (the (kids potential d (drop (Suc i) cl) ?s)))))"
      unfolding k by (cases "kids potential d (drop (Suc i) cl) ?s") auto
    show ?thesis using inv False i tr by (simp add: kids_pot_def)
  qed
qed

lemma kids_child:
  assumes I: "kids_inv d cl s0 m (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e)"
    and i: "i < length cl" and x: "cl ! i = (p, h)" and p: "p \<noteq> []"
    and mdef: "m = length (filter (\<lambda>x. fst x \<noteq> []) cl)" and kf: "kids potential d cl s0 \<noteq> None"
    and pc: "potential p (if h then d div 2 else d) (ix, (lab, seen, e)) = Some (rc, tc, (ix1, (lab1, seen1, e1)))"
    and po: "marks_ok (lab1, seen1, e1)" "length ix1 = N"
  shows "\<And>lc. rc = Return lc \<Longrightarrow> 2 * length p \<le> zc \<Longrightarrow> map (\<lambda>x. int x - int zc) lvc = lc
      \<Longrightarrow> j < m \<and> j < length dir \<and> dir ! j = None
        \<and> kids_inv d cl s0 m (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)
        \<and> kids_pot d cl (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)
            + e + twork tc + 32 = kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
    and "rc = NegCycle
      \<Longrightarrow> kids_inv d cl s0 m (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)
        \<and> kids_pot d cl (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)
            + e + twork tc + 32 \<le> kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
proof -
  obtain chs ts zs where I': "i \<le> length cl" "mem = replicate N 0" "ban0 = replicate N 0" "ban1 = replicate N 0"
    "cover = replicate i None @ drop i (map (\<lambda>x. Some (centry x)) cl)" "marks_ok (lab, seen, e)" "length ix = N"
    "j \<le> length (filter (\<lambda>x. fst x \<noteq> []) (take i cl))"
    "length ts = i" "length chs = j" "length zs = j" "\<forall>q<j. 2 * length (fst (chs ! q)) \<le> zs ! q"
    "dir = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<j] @ replicate (m - j) None"
    "map fst chs = filter (\<lambda>p. p \<noteq> []) (map fst (take i cl))"
    "kids potential d cl s0 = map_option (\<lambda>(kr, s'). (kapp chs ts kr, s')) (kids potential d (drop i cl) (ix, (lab, seen, e)))"
    using I unfolding kids_inv_def by auto
  have dr: "drop i cl = (p, h) # drop (Suc i) cl" using i x by (simp add: Cons_nth_drop_Suc[symmetric])
  have cv: "cover[i := None] = replicate (Suc i) None @ drop (Suc i) (map (\<lambda>x. Some (centry x)) cl)"
    using replicate_upd_drop[of i "map centry cl"] i I'(5) by (simp add: comp_def)
  have ft: "filter (\<lambda>x. fst x \<noteq> []) (take (Suc i) cl) = filter (\<lambda>x. fst x \<noteq> []) (take i cl) @ [cl ! i]"
    using filter_take_Suc[OF i] x p by simp
  let ?s = "(ix, (lab, seen, e))" and ?s1 = "(ix1, (lab1, seen1, e1))"
  have k: "kids potential d (drop i cl) ?s = (case rc of NegCycle \<Rightarrow> Some (KNeg (tc # cover_leaves d (drop (Suc i) cl)), ?s1)
     | Return lab \<Rightarrow> Option.bind (kids potential d (drop (Suc i) cl) ?s1) (\<lambda>(kr, s2). Some (kcons (Some (p, lab)) tc kr, s2)))"
    unfolding dr using p pc by (simp add: Let_def cong: mresult.case_cong)
  {
    fix lc assume rc: "rc = Return lc" and z: "2 * length p \<le> zc" "map (\<lambda>x. int x - int zc) lvc = lc"
    have jm: "j < m"
    proof -
      have "length (filter (\<lambda>x. fst x \<noteq> []) (take (Suc i) cl)) \<le> m"
        unfolding mdef by (metis filter_take_Suc i le_add1 length_append append_take_drop_id filter_append)
      then show ?thesis using I'(8) ft by simp
    qed
    have dl: "length dir = m" "dir ! j = None" using I'(10,11,13) jm by (simp_all add: nth_append)
    have ent: "dentry (p, lc) zc = Some ((length p, zc), (p, lvc))"
    proof -
      have "map (\<lambda>y. nat (int zc + y)) lc = lvc" unfolding z(2)[symmetric] by (simp add: comp_def)
      then show ?thesis by (simp add: dentry_def)
    qed
    let ?chs = "chs @ [(p, lc)]" and ?zs = "zs @ [zc]"
    have dir': "dir[j := Some ((length p, zc), (p, lvc))] = map (\<lambda>q. dentry (?chs ! q) (?zs ! q)) [0..<Suc j] @ replicate (m - Suc j) None"
    proof -
      have "map (\<lambda>q. dentry (?chs ! q) (?zs ! q)) [0..<j] = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<j]"
        using I'(10,11) by (intro map_cong) (simp_all add: nth_append)
      moreover have "replicate (m - j) None = None # replicate (m - Suc j) (None :: solved_child option)"
      proof -
        have "m - j = Suc (m - Suc j)" using jm by arith
        then show ?thesis by (simp only: replicate_Suc)
      qed
      ultimately show ?thesis unfolding I'(13) using I'(10,11) ent
        by (simp add: list_update_append nth_append)
    qed
    have eq: "kids potential d cl s0 = map_option (\<lambda>(kr, s'). (kapp ?chs (ts @ [tc]) kr, s')) (kids potential d (drop (Suc i) cl) ?s1)"
      unfolding I'(15) k rc by (cases "kids potential d (drop (Suc i) cl) ?s1") (auto simp: kapp_kcons)
    have fc: "map fst ?chs = filter (\<lambda>p. p \<noteq> []) (map fst (take (Suc i) cl))"
      using I'(14) i x p by (simp add: take_Suc_conv_app_nth)
    have zz: "\<forall>q<Suc j. 2 * length (fst (?chs ! q)) \<le> ?zs ! q"
      using I'(10,11,12) z(1) by (auto simp: nth_append less_Suc_eq)
    have inv: "kids_inv d cl s0 m (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)"
      unfolding kids_inv_def prod.case
      apply (intro conjI exI[of _ ?chs] exI[of _ "ts @ [tc]"] exI[of _ ?zs])
      using I'(1-11) i ft fc zz po dir' cv apply simp_all
      using eq by simp
    obtain kr2 s2 where k2: "kids potential d (drop (Suc i) cl) ?s1 = Some (kr2, s2)"
      using kf unfolding I'(15) k rc by (cases "kids potential d (drop (Suc i) cl) ?s1") auto
    have pot: "kids_pot d cl (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)
            + e + twork tc + 32 = kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
      using i unfolding kids_pot_def prod.case k rc k2 by simp
    have "j < m \<and> j < length dir \<and> dir ! j = None" using jm dl by simp
    note this inv pot
  }
  then show "\<And>lc. rc = Return lc \<Longrightarrow> 2 * length p \<le> zc \<Longrightarrow> map (\<lambda>x. int x - int zc) lvc = lc
      \<Longrightarrow> j < m \<and> j < length dir \<and> dir ! j = None
        \<and> kids_inv d cl s0 m (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)
        \<and> kids_pot d cl (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)
            + e + twork tc + 32 = kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
    by blast
  assume rc: "rc = NegCycle"
  have eq: "kids potential d cl s0 = Some (KNeg ((ts @ [tc]) @ cover_leaves d (drop (Suc i) cl)), ?s1)"
    unfolding I'(15) k rc by simp
  have jj: "j \<le> length (filter (\<lambda>x. fst x \<noteq> []) (take (Suc i) cl))" using I'(8) ft by simp
  have inv: "kids_inv d cl s0 m (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)"
    unfolding kids_inv_def prod.case
    apply (intro conjI exI[of _ chs] exI[of _ "ts @ [tc]"] exI[of _ zs])
    using I'(1-13) i cv jj po apply simp_all
    using eq by simp
  have pot: "kids_pot d cl (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)
            + e + twork tc + 32 \<le> kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
    using i unfolding kids_pot_def prod.case k rc by simp
  show "kids_inv d cl s0 m (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)
        \<and> kids_pot d cl (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)
            + e + twork tc + 32 \<le> kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
    using inv pot by blast
qed

text \<open>What a call of a non-empty piece returns, in terms of the loop.\<close>

lemma kids_after:
  assumes I: "kids_inv d cl s0 m (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e)"
    and i: "i < length cl" and x: "cl ! i = (p, h)" and p: "p \<noteq> []"
    and mdef: "m = length (filter (\<lambda>x. fst x \<noteq> []) cl)" and kf: "kids potential d cl s0 \<noteq> None"
    and dd: "dd = (if h then d div 2 else d)" and pr: "pre p dd (ix, (lab, seen, e))"
    and post: "pot_post p dd ix (lab, seen, e) (buf, stc, zc, lvc, ix1, mem1, b01, b11, lab1, seen1, e1)"
  defines "W \<equiv> twork (fst (snd (pres p dd ix (lab, seen, e))))"
  shows "buf = p" "mem1 = replicate N 0" "b01 = replicate N 0" "b11 = replicate N 0" "e1 \<le> e + W"
    "stc = 1 \<Longrightarrow> j < m \<and> j < length dir \<and> dir ! j = None
       \<and> kids_inv d cl s0 m (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)
       \<and> kids_pot d cl (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)
           + e + W + 32 \<le> kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
    "stc \<noteq> 1 \<Longrightarrow> kids_inv d cl s0 m (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)
       \<and> kids_pot d cl (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)
           + e + W + 32 \<le> kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
proof -
  obtain rc tc sc where pc: "potential p dd (ix, (lab, seen, e)) = Some (rc, tc, sc)" "post p dd rc tc sc"
    using potential_correct[OF pr] by blast
  have pres: "pres p dd ix (lab, seen, e) = (rc, tc, sc)" using pc(1) by (simp add: pres_def)
  have po: "buf = p" "mem1 = replicate N 0" "b01 = replicate N 0" "b11 = replicate N 0"
    "sc = (ix1, (lab1, seen1, e1))" "res_ok p rc (stc, zc, lvc)" "e1 \<le> e + twork tc"
    using post unfolding pot_post_def pres by simp_all
  have W: "W = twork tc" by (simp add: W_def pres)
  have mo: "marks_ok (lab1, seen1, e1)" "length ix1 = N" using pc(2) po(5) by (simp_all add: post_def)
  have pc': "potential p (if h then d div 2 else d) (ix, (lab, seen, e)) = Some (rc, tc, (ix1, (lab1, seen1, e1)))"
    using pc(1) po(5) dd by simp
  note K = kids_child[OF I i x p mdef kf pc' mo]
  show "buf = p" "mem1 = replicate N 0" "b01 = replicate N 0" "b11 = replicate N 0" "e1 \<le> e + W"
    using po W by simp_all
  show "stc = 1 \<Longrightarrow> j < m \<and> j < length dir \<and> dir ! j = None
       \<and> kids_inv d cl s0 m (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)
       \<and> kids_pot d cl (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, zc), (p, lvc))], ix1, mem, ban0, ban1, lab1, seen1, e1)
           + e + W + 32 \<le> kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
  proof -
    assume st: "stc = 1"
    obtain lc where rc: "rc = Return lc" using po(6) st by (cases rc) (auto simp: res_ok_def)
    have z: "2 * length p \<le> zc" "map (\<lambda>x. int x - int zc) lvc = lc" using po(6) rc by (simp_all add: res_ok_def)
    show ?thesis using K(1)[OF rc z] W by simp
  qed
  show "stc \<noteq> 1 \<Longrightarrow> kids_inv d cl s0 m (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)
       \<and> kids_pot d cl (Suc i, j, True, cover[i := None], dir, ix1, mem, ban0, ban1, lab1, seen1, e1)
           + e + W + 32 \<le> kids_pot d cl (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e) + e1"
  proof -
    assume st: "stc \<noteq> 1"
    have rc: "rc = NegCycle" using po(6) st by (cases rc) (auto simp: res_ok_def)
    show ?thesis using K(2)[OF rc] W by simp
  qed
qed

lemma kids_cost_arith:
  fixes P P' x w y a :: nat
  shows "P' + x + w + 32 \<le> P + y \<Longrightarrow> y \<le> x + w \<Longrightarrow> a \<le> 29 \<Longrightarrow> a + (x + w - y) \<le> P - P' - (1 + 2)"
    "P' + x + w + 32 \<le> P + y \<Longrightarrow> y \<le> x + w \<Longrightarrow> P' + (1 + 2) \<le> P"
  by arith+

lemma kids_step_correct:
  fixes D :: "pot_args \<Rightarrow> (pot_res, ecost) nrest"
  assumes I: "kids_inv d cl s0 m s" and g: "fst s < length cl"
    and d2: "2 \<le> d" and dh: "dh = d div 2" and nc: "length cl < max_snat 64"
    and mdef: "m = length (filter (\<lambda>x. fst x \<noteq> []) cl)" and kf: "kids potential d cl s0 \<noteq> None"
    and pcs: "\<forall>x\<in>set cl. distinct (fst x) \<and> set (fst x) \<subseteq> U"
    and DC: "\<And>p h dd ix lab seen e. (p, h) \<in> set cl \<Longrightarrow> p \<noteq> [] \<Longrightarrow> dd = (if h then d div 2 else d)
       \<Longrightarrow> pre p dd (ix, (lab, seen, e))
       \<Longrightarrow> D (p, length p, dd, ix, replicate N 0, replicate N 0, replicate N 0, lab, seen, e)
          \<le> SPECT (emb' (pot_post p dd ix (lab, seen, e)) (pot_cost p dd ix (lab, seen, e)))"
  shows "kids_step D d dh s \<le> SPECT (emb' (\<lambda>s'. kids_inv d cl s0 m s' \<and> kids_pot d cl s' + (1 + 2) \<le> kids_pot d cl s)
     (\<lambda>s'. ecredits (kids_pot d cl s - kids_pot d cl s' - (1 + 2))))"
proof -
  obtain i j neg cover dir ix mem ban0 ban1 lab seen e where s: "s = (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e)"
    by (rule that[of "fst s" "fst (snd s)" "fst (snd (snd s))" "fst (snd (snd (snd s)))" "fst (snd (snd (snd (snd s))))" "fst (snd (snd (snd (snd (snd s)))))" "fst (snd (snd (snd (snd (snd (snd s))))))" "fst (snd (snd (snd (snd (snd (snd (snd s)))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd s))))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd (snd s)))))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd s))))))))))" "snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd s))))))))))"]) simp
  have i: "i < length cl" using g s by simp
  have Is: "kids_inv d cl s0 m (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e)" using I s by simp
  have I': "mem = replicate N 0" "ban0 = replicate N 0" "ban1 = replicate N 0"
    "cover = replicate i None @ drop i (map (\<lambda>x. Some (centry x)) cl)" "marks_ok (lab, seen, e)" "length ix = N"
    using Is unfolding kids_inv_def by auto
  obtain p h where x: "cl ! i = (p, h)" by (cases "cl ! i")
  have xin: "(p, h) \<in> set cl" using x i nth_mem by metis
  have cv: "cover ! i = Some ((length p, h), p)" "i < length cover" using I'(4) i x by (simp_all add: nth_append centry_def)
  have i1: "i + 1 < max_snat 64" using i nc by simp
  have px: "distinct p" "set p \<subseteq> U" using bspec[OF pcs xin] by simp_all
  have pre: "pre p dd (ix, (lab, seen, e))" if "dd = (if h then dh else d)" "p \<noteq> []" for dd
    using px I'(5,6) d2 dh that by (auto simp: pre_def)
  have DCs: "D (p, length p, dd, ix, mem, ban0, ban1, lab, seen, e)
      \<le> SPECT (emb' (pot_post p dd ix (lab, seen, e)) (pot_cost p dd ix (lab, seen, e)))"
    if "dd = (if h then dh else d)" "p \<noteq> []" for dd
    unfolding I'(1-3) by (rule DC[OF xin that(2) _ pre[OF that]]) (use that dh in simp)
  have ml: "m < max_snat 64" using nc mdef by (metis length_filter_le le_less_trans)
  let ?old = "kids_pot d cl (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e)"
  have LF: "eb \<le> e + twork (fst (snd (pres p dd ix (lab, seen, e))))
      \<and> pot_cost p dd ix (lab, seen, e) (a, b, c, da, ea, f, aa, ba, ca, db, eb)
          = ecredits (e + twork (fst (snd (pres p dd ix (lab, seen, e)))) - eb)
      \<and> (b = 1 \<longrightarrow> j < length dir \<and> dir ! j = None \<and> j + 1 < max_snat 64
          \<and> kids_inv d cl s0 m (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, c), a, da)], ea, f, aa, ba, ca, db, eb)
          \<and> kids_pot d cl (Suc i, Suc j, False, cover[i := None], dir[j := Some ((length p, c), a, da)], ea, f, aa, ba, ca, db, eb)
              + e + twork (fst (snd (pres p dd ix (lab, seen, e)))) + 32 \<le> ?old + eb)
      \<and> (b \<noteq> 1 \<longrightarrow> kids_inv d cl s0 m (Suc i, j, True, cover[i := None], dir, ea, f, aa, ba, ca, db, eb)
          \<and> kids_pot d cl (Suc i, j, True, cover[i := None], dir, ea, f, aa, ba, ca, db, eb)
              + e + twork (fst (snd (pres p dd ix (lab, seen, e)))) + 32 \<le> ?old + eb)"
    if po: "pot_post p dd ix (lab, seen, e) (a, b, c, da, ea, f, aa, ba, ca, db, eb)"
      and nn: "\<not> (neg \<or> length p = 0)" and ddq: "dd = (if h then dh else d)"
    for dd a b c da ea f aa ba ca db eb
  proof -
    have pp: "p \<noteq> []" and nf: "\<not> neg" using nn by auto
    have IsF: "kids_inv d cl s0 m (i, j, False, cover, dir, ix, mem, ban0, ban1, lab, seen, e)" using Is nf by simp
    have dd': "dd = (if h then d div 2 else d)" using ddq dh by simp
    note K = kids_after[OF IsF i x pp mdef kf dd' pre[OF ddq pp] po]
    have eqs: "a = p" "f = mem" "aa = ban0" "ba = ban1" using K(1-4) I'(1-3) by simp_all
    have pc: "pot_cost p dd ix (lab, seen, e) (a, b, c, da, ea, f, aa, ba, ca, db, eb)
          = ecredits (e + twork (fst (snd (pres p dd ix (lab, seen, e)))) - eb)"
      by (simp add: pot_cost_def)
    show ?thesis using K(5-7) pc ml nf unfolding eqs by auto
  qed
  have SK: "kids_inv d cl s0 m (Suc i, j, neg, cover[i := None], dir, ix, mem, ban0, ban1, lab, seen, e)
     \<and> kids_pot d cl (Suc i, j, neg, cover[i := None], dir, ix, mem, ban0, ban1, lab, seen, e) + (1 + 2) \<le> ?old
     \<and> ?old - kids_pot d cl (Suc i, j, neg, cover[i := None], dir, ix, mem, ban0, ban1, lab, seen, e) - (1 + 2) = 29"
    if "neg \<or> length p = 0"
    using kids_skip[OF Is i x] that by fastforce
  show ?thesis
    unfolding kids_step_def s prod.case mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def SPECc2_def
    apply (simp only: cv(1) option.sel nres_acost_bind_assoc bind_consume_return prod.case)
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF DCs])
    apply (all \<open>(use cv i1 in simp; fail)?\<close>)
    apply (all \<open>(frule LF, assumption, (simp; fail))?\<close>)
    apply (all \<open>(elim conjE)?\<close>)
    apply (all \<open>(simp; fail)?\<close>)
    apply (all \<open>(frule SK, rule emb'_leI, (simp; fail), (credits_sum, simp add: credit_sums))?\<close>)
    apply (all \<open>(rule emb'_leI)?\<close>)
    apply (all \<open>(simp only: pot_cost_def prod.case snd_conv, credits_sum, simp add: credit_sums)?\<close>)
    apply (all \<open>(arith | (simp; arith))\<close>)
    done
qed

lemma spec_weaken:
  "M \<le> SPECT (emb' Q T) \<Longrightarrow> (\<And>x. Q x \<Longrightarrow> Q' x \<and> T x \<le> T' x) \<Longrightarrow> M \<le> SPECT (emb' Q' T')"
  by (erule order.trans) (auto simp: emb'_def le_fun_def)

lemma kids_loop_correct:
  fixes D :: "pot_args \<Rightarrow> (pot_res, ecost) nrest" and cl :: "(nat list \<times> bool) list"
  assumes d2: "2 \<le> d" and dh: "dh = d div 2" and nc: "length cl < max_snat 64"
    and mdef: "m = length (filter (\<lambda>x. fst x \<noteq> []) cl)"
    and pcs: "\<forall>x\<in>set cl. distinct (fst x) \<and> set (fst x) \<subseteq> U"
    and s0: "marks_ok (lab0, seen0, e0)" "length ix0 = N"
    and full: "kids potential d cl (ix0, (lab0, seen0, e0)) = Some (krF, sF)"
    and DC: "\<And>p h dd ix lab seen e. (p, h) \<in> set cl \<Longrightarrow> p \<noteq> [] \<Longrightarrow> dd = (if h then d div 2 else d)
       \<Longrightarrow> pre p dd (ix, (lab, seen, e))
       \<Longrightarrow> D (p, length p, dd, ix, replicate N 0, replicate N 0, replicate N 0, lab, seen, e)
          \<le> SPECT (emb' (pot_post p dd ix (lab, seen, e)) (pot_cost p dd ix (lab, seen, e)))"
  defines "B \<equiv> e0 + 32 * length cl + sum_list (map twork (ktrees krF))"
  shows "monadic_WHILEIT (\<lambda>_. True) (kids_cond (length cl)) (kids_step D d dh)
      (0, 0, False, map (\<lambda>x. Some (centry x)) cl, replicate m None, ix0, replicate N 0, replicate N 0, replicate N 0, lab0, seen0, e0)
    \<le> SPECT (emb' (\<lambda>(i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e).
        cover = replicate (length cl) None \<and> mem = replicate N 0 \<and> ban0 = replicate N 0 \<and> ban1 = replicate N 0
        \<and> sF = (ix, (lab, seen, e)) \<and> j \<le> m \<and> length dir = m
        \<and> (\<forall>q<j. dir ! q \<noteq> None) \<and> (\<forall>q<length dir. j \<le> q \<longrightarrow> dir ! q = None)
        \<and> (\<forall>chs ts. krF = KOk chs ts \<longrightarrow> \<not> neg \<and> j = m \<and> (\<exists>zs. length zs = m
             \<and> (\<forall>q<m. 2 * length (fst (chs ! q)) \<le> zs ! q) \<and> dir = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<m]))
        \<and> (\<forall>ts. krF = KNeg ts \<longrightarrow> neg)
        \<and> e \<le> B)
      (\<lambda>(i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e). ecredits (B + (1 + 2) - e)))"
proof -
  let ?s0 = "(ix0, (lab0, seen0, e0))"
  let ?st = "(0::nat, 0::nat, False, map (\<lambda>x. Some (centry x)) cl, replicate m None, ix0, replicate N (0::nat),
    replicate N (0::nat), replicate N (0::nat), lab0, seen0, e0)"
  have kf: "kids potential d cl ?s0 \<noteq> None" using full by simp
  have I0: "kids_inv d cl ?s0 m ?st"
    unfolding kids_inv_def prod.case using s0
    by (intro conjI exI[of _ "[]"]) (auto simp: full)
  have P0: "kids_pot d cl ?st = B" using full by (simp add: kids_pot_def B_def)
  have cond: "kids_cond (length cl) s \<le> SPECT [fst s < length cl \<mapsto> lift_acost (Abstract_Cost.cost ''icmp_slt'' 1)]" for s
    by (cases s) (simp add: kids_cond_def SPECc2_def consume_RETURNT lift_acost_cost one_enat_def)
  have Cc: "Abstract_Cost.cost ''icmp_slt'' 1 \<le> credits 1" by (rule cost_le_credits) (simp_all add: llvm_currencies_def)
  note W = while_credits[where I="kids_inv d cl ?s0 m" and P="kids_pot d cl" and g="\<lambda>s. fst s < length cl", OF I0 cond Cc
      kids_step_correct[OF _ _ d2 dh nc mdef kf pcs DC]]
  show ?thesis
  proof (rule spec_weaken[OF W])
    fix st assume Q: "kids_inv d cl ?s0 m st \<and> \<not> fst st < length cl \<and> kids_pot d cl st \<le> kids_pot d cl ?st"
    obtain i j neg cover dir ix mem ban0 ban1 lab seen e where st: "st = (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e)"
      by (rule that[of "fst st" "fst (snd st)" "fst (snd (snd st))" "fst (snd (snd (snd st)))" "fst (snd (snd (snd (snd st))))"
         "fst (snd (snd (snd (snd (snd st)))))" "fst (snd (snd (snd (snd (snd (snd st))))))"
         "fst (snd (snd (snd (snd (snd (snd (snd st)))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd st))))))))"
         "fst (snd (snd (snd (snd (snd (snd (snd (snd (snd st)))))))))"
         "fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd st))))))))))"
         "snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd st))))))))))"]) simp
    obtain chs ts zs where I': "i \<le> length cl" "mem = replicate N 0" "ban0 = replicate N 0" "ban1 = replicate N 0"
      "cover = replicate i None @ drop i (map (\<lambda>x. Some (centry x)) cl)" "marks_ok (lab, seen, e)" "length ix = N"
      "j \<le> length (filter (\<lambda>x. fst x \<noteq> []) (take i cl))"
      "length ts = i" "length chs = j" "length zs = j" "\<forall>q<j. 2 * length (fst (chs ! q)) \<le> zs ! q"
      "dir = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<j] @ replicate (m - j) None"
      "\<not> neg \<longrightarrow> map fst chs = filter (\<lambda>p. p \<noteq> []) (map fst (take i cl))
         \<and> kids potential d cl ?s0 = map_option (\<lambda>(kr, s'). (kapp chs ts kr, s')) (kids potential d (drop i cl) (ix, (lab, seen, e)))"
      "neg \<longrightarrow> kids potential d cl ?s0 = Some (KNeg (ts @ cover_leaves d (drop i cl)), (ix, (lab, seen, e)))"
      using Q unfolding st kids_inv_def prod.case by (elim conjE exE) (rule that; assumption)
    have i: "i = length cl" using Q I'(1) st by simp
    have jm: "j \<le> m" using I'(8) i mdef by simp
    have ld: "length dir = m" using I'(13) jm by simp
    have dS: "\<forall>q<j. dir ! q \<noteq> None" using I'(13) by (simp add: nth_append dentry_def)
    have dN: "\<forall>q<length dir. j \<le> q \<longrightarrow> dir ! q = None" using I'(13) I'(11) by (auto simp: nth_append)
    have eB: "e \<le> B" using Q P0 st by (simp add: kids_pot_def)
    have res: "sF = (ix, (lab, seen, e))
        \<and> (\<forall>chs' ts'. krF = KOk chs' ts' \<longrightarrow> \<not> neg \<and> j = m \<and> (\<exists>zs. length zs = m
             \<and> (\<forall>q<m. 2 * length (fst (chs' ! q)) \<le> zs ! q) \<and> dir = map (\<lambda>q. dentry (chs' ! q) (zs ! q)) [0..<m]))
        \<and> (\<forall>ts'. krF = KNeg ts' \<longrightarrow> neg)"
    proof (cases neg)
      case True
      then show ?thesis using I'(15) full i by simp
    next
      case False
      have k: "krF = KOk chs ts" "sF = (ix, (lab, seen, e))" using I'(14) False full i by simp_all
      have "length (map fst chs) = length (filter (\<lambda>p. p \<noteq> []) (map fst (take i cl)))" using I'(14) False by simp
      then have jm': "j = m" using I'(10) i mdef by (simp add: filter_map comp_def)
      show ?thesis using k False jm' I'(11,12,13) by (auto intro!: exI[of _ zs])
    qed
    show "(case st of (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e) \<Rightarrow>
        cover = replicate (length cl) None \<and> mem = replicate N 0 \<and> ban0 = replicate N 0 \<and> ban1 = replicate N 0
        \<and> sF = (ix, (lab, seen, e)) \<and> j \<le> m \<and> length dir = m
        \<and> (\<forall>q<j. dir ! q \<noteq> None) \<and> (\<forall>q<length dir. j \<le> q \<longrightarrow> dir ! q = None)
        \<and> (\<forall>chs ts. krF = KOk chs ts \<longrightarrow> \<not> neg \<and> j = m \<and> (\<exists>zs. length zs = m
             \<and> (\<forall>q<m. 2 * length (fst (chs ! q)) \<le> zs ! q) \<and> dir = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<m]))
        \<and> (\<forall>ts. krF = KNeg ts \<longrightarrow> neg)
        \<and> e \<le> B)
      \<and> ecredits (kids_pot d cl ?st - kids_pot d cl st + (1 + 2))
        \<le> (case st of (i, j, neg, cover, dir, ix, mem, ban0, ban1, lab, seen, e) \<Rightarrow> ecredits (B + (1 + 2) - e))"
      using res I'(2-5) i jm ld dS dN eB P0 st
      by (auto intro!: ecredits_mono simp: kids_pot_def)
  qed
qed

subsection \<open>One call\<close>

lemma pot_fail_correct:
  assumes j: "j \<le> length dir" "j < max_snat 64" "\<forall>q<j. dir ! q \<noteq> None" "\<forall>q<length dir. j \<le> q \<longrightarrow> dir ! q = None"
  shows "pot_fail vs dir j ix mem ban0 ban1 lab seen e
    \<le> SPECT (emb (\<lambda>r. r = (vs, 0, 0, [], ix, mem, ban0, ban1, lab, seen, e)) (ecredits (6 * j + 10)))"
proof -
  have D: "drop_children dir j \<le> SPECT (emb (\<lambda>_. True) (ecredits (6 * j + 3)))"
    unfolding drop_children_def by (rule drop_pads_correct) (use j in auto)
  show ?thesis
    unfolding pot_fail_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF D])
    apply ((rule emb_leI, (simp; fail), (credits_sum, simp add: credit_sums)) | (simp add: Autoref_Tagging.PROTECT_def; fail))+
    done
qed

lemma recurse_arith:
  fixes V W nc m Y Z Q :: nat
  assumes "17 \<le> V" "V \<le> W" "nc \<le> 2 * V" "m \<le> nc" "Y \<le> Z"
  shows "23800 * W + 400 * V + 1034000 + 52 * nc + 7 * m + 31 + 600 * Q * (1 + V + Y) + (420 * V + 430)
    \<le> 1100000 * W + 600 * Q * (Suc V + Z)"
proof -
  have a: "600 * Q * (1 + V + Y) \<le> 600 * Q * (Suc V + Z)" using assms(5) by (intro mult_le_mono2) simp
  have b: "23800 * W + 400 * V + 1034000 + 52 * nc + 7 * m + 31 + (420 * V + 430) \<le> 1100000 * W"
    using assms(1-4) by linarith
  show ?thesis using a b by linarith
qed

lemma twork_ge: "piece t \<noteq> {} \<Longrightarrow> 1100000 * (pvol t * cH (pvol t)) \<le> twork t"
  by (cases t) (simp add: pwork_def)

text \<open>The work of a call after its scan: the split, the children and the merge.\<close>

lemma pot_recurse_correct:
  fixes D :: "pot_args \<Rightarrow> (pot_res, ecost) nrest"
  assumes P: "pre vs d0 (ix0, (lab, seen, e))"
    and dd: "d = min d0 (4 * length vs)" and big: "\<not> (length vs \<le> 16 \<or> d < 2)"
    and gm: "initial_scan vs (region vs ix0) = GMore"
    and IH: "\<And>p dp ix' lab' seen' e'. pre p dp (ix', (lab', seen', e')) \<Longrightarrow> meas p dp < meas vs d0
       \<Longrightarrow> D (p, length p, dp, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
          \<le> SPECT (emb' (pot_post p dp ix' (lab', seen', e')) (pot_cost p dp ix' (lab', seen', e')))"
  defines "t \<equiv> fst (snd (pres vs d0 ix0 (lab, seen, e)))" and "RC \<equiv> 420 * lvol vs + 430"
  shows "pot_recurse N st0 to0 eid0 st1 to1 eid1 cst mass L S D vs (length vs) d (region vs ix0)
      (replicate N 0) (replicate N 0) (replicate N 0) lab seen e
    \<le> SPECT (emb' (\<lambda>r. pot_post vs d0 ix0 (lab, seen, e) r
         \<and> (case r of (_, _, _, _, _, _, _, _, _, _, e') \<Rightarrow> e' + RC \<le> e + twork t))
       (\<lambda>(_, _, _, _, _, _, _, _, _, _, e'). ecredits (e + twork t - RC - e')))"
proof -
  have pr: "distinct vs" "set vs \<subseteq> U" "vs \<noteq> []" "1 \<le> d0" "marks_ok (lab, seen, e)" "length ix0 = N"
    using P by (simp_all add: pre_def)
  have vsN: "set vs \<subseteq> {..<N}" using pr(2) U(2) by blast
  define n where "n = length vs"
  define ix where "ix = region vs ix0"
  have d2: "2 \<le> d" "16 < n" using big by (auto simp: n_def)
  have cardP: "card (set vs) = n" using pr(1) by (simp add: n_def distinct_card)
  have cU: "n \<le> card U" using card_mono[OF U(1) pr(2)] cardP by simp
  have dU: "d \<le> 4 * card U" using cU dd by (simp add: n_def)
  have rp: "length ix = N" using region_props[OF pr(1) vsN pr(6)] by (simp add: ix_def)
  interpret C: calls E cw S by (rule calls_S)
  interpret R: recursion U "\<lambda>v. mass ! v" L by (rule rec_U)
  have Tl: "lvol vs \<le> 2 ^ L" by (rule vol_fit[OF pr(1,2)])
  have nV: "n \<le> lvol vs" using len_le_vol[OF vsN] by (simp add: n_def)
  have T1: "1 \<le> lvol vs" using nV d2 by simp
  have Vb: "lvol vs < 2 ^ 56" using Tl capL by simp
  have scl: "split_call N st0 to0 eid0 st1 to1 eid1 cst mass L S"
    by unfold_locales (use csr0 csr1 mdeg mlen S L in auto)
  interpret Sp: split_graph N st0 to0 eid0 st1 to1 eid1 cst mass L S vs d E cw
    by unfold_locales (use E0 E1 E0' E1' vsN pr(1) Tl T1 in
      \<open>auto simp: split_call.P_def[OF scl] split_call.T_def[OF scl] split_call.vol_def[OF scl]\<close>)
  have Sp_P: "Sp.P = set vs" by (simp add: Sp.P_def)
  have Sp_T: "Sp.T = lvol vs" by (simp add: Sp.T_def Sp.vol_def)
  obtain cover m1 where sp: "Sp.split (lab, seen, e) = (Some cover, m1)"
    using Sp.split_some[OF pr(5) Sp.dvs Sp.PN Sp.Tl Sp.T1] by (cases "Sp.split (lab, seen, e)") auto
  obtain lab1 seen1 e1 where m1: "m1 = (lab1, seen1, e1)" by (cases m1)
  have si: "marks_ok m1" "\<forall>x \<in> set cover. distinct (fst x)"
    using Sp.split_inv[OF Sp.dvs Sp.PN Sp.Tl Sp.T1 pr(5)] sp by simp_all
  have cok: "Sp.cover_ok d0 U cover"
    by (rule Sp.split_ok[OF pr(5) sp]) (use calls_S in \<open>simp_all add: dd cardP Sp_P calls_def n_def\<close>)
  have vc: "C.valid_cover (set vs) d0 (map (set \<circ> fst) cover) (map (\<lambda>(_, half). if half then d div 2 else d) cover)"
    using cok unfolding Sp.cover_ok_def Sp_P by simp
  have pcP: "\<forall>x \<in> set cover. set (fst x) \<subseteq> set vs" using vc unfolding C.valid_cover_def by auto
  have pcs: "\<forall>x \<in> set cover. distinct (fst x) \<and> set (fst x) \<subseteq> U" using si(2) pcP pr(2) by blast
  have spl: "R.light_split (set vs) d cs \<or> R.heavy_split (set vs) d cs"
    if "map piece cs = map (set \<circ> fst) cover"
      "\<forall>i<length cover. dpar (cs ! i) \<le> (if snd (cover ! i) then d div 2 else d)" for cs
    using cok that rec_U unfolding Sp.cover_ok_def Sp_P by blast
  define dm where "dm = map (\<lambda>x. Call (set (fst x)) (if snd x then d div 2 else d) []) cover"
  have wf_dm: "R.wf (Call (set vs) d dm)"
  proof (intro R.wf.intros)
    show "set vs \<subseteq> U" "1 \<le> d" "d \<le> 4 * card U" using pr(2) d2 dU by simp_all
    show "dm = [] \<or> 2 \<le> d \<and> set vs \<noteq> {} \<and> (R.light_split (set vs) d dm \<or> R.heavy_split (set vs) d dm)"
      using spl[of dm] d2 pr(3) by (simp add: dm_def comp_def)
    show "\<forall>c\<in>set dm. R.wf c"
      using pcs d2 dU by (auto simp: dm_def intro!: leaf_wf)
  qed
  have meas_ch: "meas p (if h then d div 2 else d) < meas vs d0" if x: "(p, h) \<in> set cover" "p \<noteq> []" for p h
  proof -
    have "Call (set p) (if h then d div 2 else d) [] \<in> set dm" using x(1) by (force simp: dm_def)
    then have sh: "(8 * R.vol (set p) \<le> 7 * R.vol (set vs) \<and> (if h then d div 2 else d) \<le> d)
        \<or> (R.vol (set p) \<le> R.vol (set vs) \<and> 2 * (if h then d div 2 else d) \<le> d)"
      using R.child_shrinks[OF wf_dm] by fastforce
    show ?thesis
      using meas_lt[OF pr(1-3), of p d0] pcs x(1) d2 sh by (fastforce simp: R.vol_def dd n_def)
  qed
  have IHk: "\<exists>r t s'. potential p (if h then d div 2 else d) s0 = Some (r, t, s') \<and> post p (if h then d div 2 else d) r t s'"
    if "(p, h) \<in> set cover" "p \<noteq> []" "pre p (if h then d div 2 else d) s0" for p h s0
    using potential_correct[OF that(3)] .
  obtain kr s2 where kk: "kids potential d cover (ix, m1) = Some (kr, s2)" "marks_ok (snd s2)"
    "length (fst s2) = N" "kids_post d cover kr"
  proof -
    have kp: "marks_ok (snd (ix, m1))" "length (fst (ix, m1)) = N" using si(1) rp by simp_all
    show ?thesis using kids_ok[OF d2(1) dU IHk pcs kp] that by blast
  qed
  obtain ix2 lab2 seen2 e2 where s2: "s2 = (ix2, (lab2, seen2, e2))" by (cases s2) auto
  have pot2: "potential vs d0 (ix0, (lab, seen, e)) = (case kr of
         KNeg ts \<Rightarrow> Some (NegCycle, Call (set vs) d ts, (ix2, (lab2, seen2, e2)))
       | KOk chs ts \<Rightarrow> Some (merge_ctx.merge st0 to0 eid0 cst vs (region vs ix2) chs (128 * S),
           Call (set vs) d ts, (region vs ix2, (lab2, seen2, e2))))"
    using potential.simps[of vs d0 "(ix0, (lab, seen, e))"] gm big sp kk(1) s2 dd
    by (cases kr) (simp_all add: Let_def ix_def n_def)
  have full: "R.wf (Call (set vs) d ts)"
    if shape: "list_all2 (\<lambda>t x. piece t = set (fst x) \<and> dpar t \<le> (if snd x then d div 2 else d)) ts cover"
      and sub: "\<forall>c\<in>set ts. R.wf c" for ts
  proof (intro R.wf.intros)
    show "set vs \<subseteq> U" "1 \<le> d" "d \<le> 4 * card U" using pr(2) d2 dU by simp_all
    have tl: "map piece ts = map (set \<circ> fst) cover"
      "\<forall>i<length cover. dpar (ts ! i) \<le> (if snd (cover ! i) then d div 2 else d)"
      using shape by (simp_all add: list_all2_conv_all_nth list_eq_iff_nth_eq)
    show "ts = [] \<or> 2 \<le> d \<and> set vs \<noteq> {} \<and> (R.light_split (set vs) d ts \<or> R.heavy_split (set vs) d ts)"
      using spl[OF tl] d2 pr(3) by simp
    show "\<forall>c\<in>set ts. R.wf c" by (rule sub)
  qed
  have ncl: "length cover \<le> n + 3" using Sp.split_len[of "(lab, seen, e)" cover] sp by (simp add: n_def)
  define m where "m = length (filter (\<lambda>x. fst x \<noteq> []) cover)"
  have mnc: "m \<le> length cover" by (simp add: m_def)
  have nc2: "length cover \<le> 2 * lvol vs" using ncl nV d2 by linarith
  have ncm: "length cover < max_snat 64" using nc2 Vb by (simp add: max_snat_def)
  have dV: "d \<le> 4 * lvol vs" using dd nV by (simp add: n_def)
  have fit: "Sp.split_fit"
  proof -
    have "N < 2 ^ 62" "length to0 < 2 ^ 62" "length to1 < 2 ^ 62" using capN cap0 cap1 by simp_all
    moreover have "\<forall>i<length cst. \<bar>cst ! i\<bar> < 2 ^ 62"
    proof (intro allI impI)
      fix i assume "i < length cst"
      then have "\<bar>cst ! i\<bar> < 2 ^ 56" by (rule capc)
      then show "\<bar>cst ! i\<bar> < 2 ^ 62" by simp
    qed
    moreover have "Suc (lvol vs) < 2 ^ 62" "d < max_snat 64" "lvol vs < max_snat 64" "lvol vs + lvol vs < max_snat 64"
      using Vb dV by (simp_all add: max_snat_def)
    ultimately show ?thesis using Tl by (simp add: Sp_T)
  qed
  note SPL = call_add_cost[OF Sp.split_prog_correct[OF pr(5) fit], folded split_prog_call_def]
  have SB: "Sp.split_bound = 23800 * (cH (lvol vs) * lvol vs) + 400 * lvol vs + 1034000" by (simp add: Sp.split_bound_def Sp_T)
  have si1: "marks_ok (lab1, seen1, e1)" using si(1) m1 by simp
  have kk1: "kids potential d cover (region vs ix0, (lab1, seen1, e1)) = Some (kr, s2)" using kk(1) m1 by (simp add: ix_def)
  have rp0: "length (region vs ix0) = N" using rp by (simp add: ix_def)
  have DC: "D (p, length p, dp, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
      \<le> SPECT (emb' (pot_post p dp ix' (lab', seen', e')) (pot_cost p dp ix' (lab', seen', e')))"
    if "(p, h) \<in> set cover" "p \<noteq> []" "dp = (if h then d div 2 else d)" "pre p dp (ix', (lab', seen', e'))"
    for p h dp ix' lab' seen' e'
    using IH[OF that(4)] meas_ch[OF that(1,2)] that(3) by simp
  note KL = kids_loop_correct[OF d2(1) refl ncm m_def pcs si1 rp0 kk1 DC]
  have COUNT: "count_nonempty (map (\<lambda>x. Some (centry x)) cover) (length cover)
    \<le> SPECT (emb (\<lambda>(cv, c). cv = map (\<lambda>x. Some (centry x)) cover \<and> c = m) (ecredits (12 * length cover + 3)))"
    using count_nonempty_correct[OF ncm] unfolding m_def .
  have KLg: "monadic_WHILEIT (\<lambda>_. True) (kids_cond (length cover)) (kids_step D d (d div 2))
      (0, 0, False, cv, replicate c None, region vs ix0, replicate N 0, replicate N 0, replicate N 0, lab1, seen1, e1)
    \<le> SPECT (emb' (\<lambda>(i, j, neg, cover', dir, ix, mem, ban0, ban1, lab, seen, e).
        cover' = replicate (length cover) None \<and> mem = replicate N 0 \<and> ban0 = replicate N 0 \<and> ban1 = replicate N 0
        \<and> s2 = (ix, (lab, seen, e)) \<and> j \<le> m \<and> length dir = m
        \<and> (\<forall>q<j. dir ! q \<noteq> None) \<and> (\<forall>q<length dir. j \<le> q \<longrightarrow> dir ! q = None)
        \<and> (\<forall>chs ts. kr = KOk chs ts \<longrightarrow> \<not> neg \<and> j = m \<and> (\<exists>zs. length zs = m
             \<and> (\<forall>q<m. 2 * length (fst (chs ! q)) \<le> zs ! q) \<and> dir = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<m]))
        \<and> (\<forall>ts. kr = KNeg ts \<longrightarrow> neg)
        \<and> e \<le> e1 + 32 * length cover + sum_list (map twork (ktrees kr)))
      (\<lambda>(i, j, neg, cover', dir, ix, mem, ban0, ban1, lab, seen, e).
        ecredits (e1 + 32 * length cover + sum_list (map twork (ktrees kr)) + (1 + 2) - e)))"
    if "cv = map (\<lambda>x. Some (centry x)) cover" "c = m" for cv c
    using KL unfolding that .
  have FAIL: "pot_fail vs dir j ix' mem' b0 b1 l' sn' e' \<le> SPECT (emb (\<lambda>r. r = (vs, 0, 0, [], ix', mem', b0, b1, l', sn', e'))
      (ecredits (6 * m + 10)))"
    if "j \<le> m" "length dir = m" "\<forall>q<j. dir ! q \<noteq> None" "\<forall>q<length dir. j \<le> q \<longrightarrow> dir ! q = None"
    for dir j ix' mem' b0 b1 l' sn' e'
  proof -
    have "pot_fail vs dir j ix' mem' b0 b1 l' sn' e' \<le> SPECT (emb (\<lambda>r. r = (vs, 0, 0, [], ix', mem', b0, b1, l', sn', e'))
      (ecredits (6 * j + 10)))" by (rule pot_fail_correct) (use that ncm mnc in auto)
    also have "\<dots> \<le> SPECT (emb (\<lambda>r. r = (vs, 0, 0, [], ix', mem', b0, b1, l', sn', e')) (ecredits (6 * m + 10)))"
      by (rule spec_weaken[OF order_refl]) (use that(1) in \<open>simp add: ecredits_le_iff\<close>)
    finally show ?thesis .
  qed
  have pv: "pvol (Call (set vs) d ts) = lvol vs" for ts by (simp add: pvol_def vol_list[OF pr(1)])
  have tw: "twork (Call (set vs) d ts) = 1100000 * (lvol vs * cH (lvol vs))
     + 600 * Suc (128 * S) * (Suc (lvol vs) + sum_list (map pvol ts)) + sum_list (map twork ts)" for ts
    using pr(3) by (simp add: pwork_def pv)
  have SB': "Sp.split_bound = 23800 * (lvol vs * cH (lvol vs)) + 400 * lvol vs + 1034000" by (simp add: SB mult.commute)
  have Vc: "17 \<le> lvol vs" "lvol vs \<le> lvol vs * cH (lvol vs)" using nV d2 by simp_all
  have AR0: "Sp.split_bound + 52 * length cover + 7 * m + 31 + 600 * Suc (128 * S) * (1 + lvol vs + Y) + RC + sum_list (map twork ts)
      \<le> twork (Call (set vs) d ts)" if "Y \<le> sum_list (map pvol ts)" for Y ts
    using recurse_arith[OF Vc nc2 mnc that, of "Suc (128 * S)"] unfolding tw SB' RC_def by linarith
  show ?thesis
  proof (cases kr)
    case (KNeg ts)
    have pres: "pres vs d0 ix0 (lab, seen, e) = (NegCycle, Call (set vs) d ts, (ix2, (lab2, seen2, e2)))"
      using pot2 KNeg by (simp add: pres_def)
    have tt: "t = Call (set vs) d ts" using pres by (simp add: t_def)
    note AR = AR0[of 0 ts, OF le0, folded tt]
    show ?thesis
      unfolding pot_recurse_def
      apply (rule gwp_specifies_I)
      apply (rule gwp_bindT_I, rule gwp_use_spec[OF SPL])
      subgoal premises A for r
      proof -
        obtain ok cv nc mm b0 b1 l1 sn1 ee1 where r: "r = (ok, cv, nc, mm, b0, b1, l1, sn1, ee1)"
          by (rule that[of "fst r" "fst (snd r)" "fst (snd (snd r))" "fst (snd (snd (snd r)))" "fst (snd (snd (snd (snd r))))"
             "fst (snd (snd (snd (snd (snd r)))))" "fst (snd (snd (snd (snd (snd (snd r))))))"
             "fst (snd (snd (snd (snd (snd (snd (snd r)))))))" "snd (snd (snd (snd (snd (snd (snd (snd r)))))))"]) simp
        have A': "mm = replicate N 0" "b0 = replicate N 0" "b1 = replicate N 0" "l1 = lab1" "sn1 = seen1" "ee1 = e1"
          "ok" "cv = map (\<lambda>x. Some (centry x)) cover" "nc = length cover" "e1 \<le> e + Sp.split_bound"
          using A unfolding r using sp m1 by auto
        show ?thesis
          unfolding r prod.case A'(1-6,8,9) new_children_def mop_oarray_new_def mop_olist_new_def mop_oarray_free_def SPECc2_def
          apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF COUNT] gwp_use_spec[OF KLg] gwp_use_spec[OF FAIL])
          apply (all \<open>(simp add: Autoref_Tagging.PROTECT_def A'(7) KNeg; fail)?\<close>)
          apply (all \<open>(auto; fail)?\<close>)
          apply (rule emb'_leI)
          subgoal using s2 pres AR A'(10) KNeg tt by (auto simp: pot_post_def res_ok_def; linarith)
          apply (simp only: prod.case)
          apply credits_sum
          using s2 AR A'(10) KNeg by (simp add: credit_sums; arith)
      qed
      done
  next
    case (KOk chs ts)
    have ko: "list_all2 (\<lambda>t x. piece t = set (fst x) \<and> dpar t \<le> (if snd x then d div 2 else d)) ts cover"
      "\<forall>t \<in> set ts. R.wf t" "map fst chs = filter (\<lambda>p. p \<noteq> []) (map fst cover)"
      "\<forall>x \<in> set chs. labels_ok (fst x) (snd x)"
      using kk(4) KOk by (simp_all add: kids_post_def)
    have pres: "pres vs d0 ix0 (lab, seen, e) = (merge_ctx.merge st0 to0 eid0 cst vs (region vs ix2) chs (128 * S),
        Call (set vs) d ts, (region vs ix2, (lab2, seen2, e2)))"
      using pot2 KOk by (simp add: pres_def)
    have tt: "t = Call (set vs) d ts" using pres by (simp add: t_def)
    have chv: "distinct (fst x) \<and> set (fst x) \<subseteq> set vs \<and> fst x \<noteq> [] \<and> labels_ok (fst x) (snd x)" if "x \<in> set chs" for x
    proof -
      have "fst x \<in> set (map fst chs)" using that by simp
      then have "fst x \<in> set (filter (\<lambda>p. p \<noteq> []) (map fst cover))" using ko(3) by simp
      then obtain y where y: "y \<in> set cover" "fst y = fst x" "fst x \<noteq> []" by auto
      show ?thesis using si(2) pcP y ko(4) that by metis
    qed
    have mc: "length chs = m" using arg_cong[OF ko(3), of length] by (simp add: m_def filter_map comp_def)
    have YZ: "(\<Sum>x\<leftarrow>chs. lvol (fst x)) \<le> sum_list (map pvol ts)"
    proof -
      have "(\<Sum>x\<leftarrow>chs. lvol (fst x)) = sum_list (map lvol (map fst chs))" by (simp add: comp_def)
      also have "\<dots> = sum_list (map lvol (filter (\<lambda>p. p \<noteq> []) (map fst cover)))" by (simp only: ko(3))
      also have "\<dots> \<le> sum_list (map lvol (map fst cover))" by (induction cover) auto
      also have "\<dots> = sum_list (map pvol ts)"
      proof -
        have "map lvol (map fst cover) = map pvol ts"
        proof (rule nth_equalityI)
          show "length (map lvol (map fst cover)) = length (map pvol ts)" using ko(1) by (simp add: list_all2_lengthD)
          fix i assume "i < length (map lvol (map fst cover))"
          then have i: "i < length cover" "i < length ts" using ko(1) by (simp_all add: list_all2_lengthD)
          have "piece (ts ! i) = set (fst (cover ! i))" using ko(1) i by (simp add: list_all2_conv_all_nth)
          moreover have "distinct (fst (cover ! i))" using si(2) i(1) by simp
          ultimately show "map lvol (map fst cover) ! i = map pvol ts ! i" using i by (simp add: pvol_def vol_list)
        qed
        then show ?thesis by simp
      qed
      finally show ?thesis .
    qed
    have wt: "R.wf (Call (set vs) d ts)" by (rule full[OF ko(1,2)])
    have Z3: "sum_list (map pvol ts) \<le> 3 * lvol vs"
    proof -
      have "(\<Sum>c\<leftarrow>ts. R.vol (piece c)) \<le> 3 * R.vol (set vs)" by (rule R.children_vol_le[OF wt])
      then show ?thesis by (simp add: pvol_def[abs_def] R.vol_def vol_list[OF pr(1)] comp_def)
    qed
    note AR = AR0[OF YZ, folded tt]
    have MERGE: "pot_merge st0 to0 eid0 cst S vs (length vs) ix' dir' m mem' b0 b1 l' sn' e'
      \<le> SPECT (emb (\<lambda>(vs', st, z, lv, ix'', mem'', b0', b1', l'', sn'', e''). vs' = vs \<and> ix'' = region vs ix'
        \<and> mem'' = mem' \<and> b0' = b0 \<and> b1' = b1 \<and> l'' = l' \<and> sn'' = sn' \<and> e'' = e'
        \<and> res_ok vs (merge_ctx.merge st0 to0 eid0 cst vs (region vs ix') chs (128 * S)) (st, z, lv))
      (ecredits (600 * Suc (128 * S) * (1 + lvol vs + (\<Sum>x\<leftarrow>chs. lvol (fst x))) + 6 * m + 8)))"
      if ex: "\<exists>zs. length zs = m \<and> (\<forall>q<m. 2 * length (fst (chs ! q)) \<le> zs ! q) \<and> dir' = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<m]"
        and ln: "length ix' = N" for ix' dir' mem' b0 b1 l' sn' e'
    proof -
      obtain zs where z: "length zs = m" "\<forall>q<m. 2 * length (fst (chs ! q)) \<le> zs ! q" "dir' = map (\<lambda>q. dentry (chs ! q) (zs ! q)) [0..<m]"
        using ex by blast
      show ?thesis
        using pot_merge_correct[OF pr(1-3) ln chv z(1,2,3)[folded mc] order.trans[OF YZ Z3]] unfolding mc .
    qed
    show ?thesis
      unfolding pot_recurse_def
      apply (rule gwp_specifies_I)
      apply (rule gwp_bindT_I, rule gwp_use_spec[OF SPL])
      subgoal premises A for r
      proof -
        obtain ok cv nc mm b0 b1 l1 sn1 ee1 where r: "r = (ok, cv, nc, mm, b0, b1, l1, sn1, ee1)"
          by (rule that[of "fst r" "fst (snd r)" "fst (snd (snd r))" "fst (snd (snd (snd r)))" "fst (snd (snd (snd (snd r))))"
             "fst (snd (snd (snd (snd (snd r)))))" "fst (snd (snd (snd (snd (snd (snd r))))))"
             "fst (snd (snd (snd (snd (snd (snd (snd r)))))))" "snd (snd (snd (snd (snd (snd (snd (snd r)))))))"]) simp
        have A': "mm = replicate N 0" "b0 = replicate N 0" "b1 = replicate N 0" "l1 = lab1" "sn1 = seen1" "ee1 = e1"
          "ok" "cv = map (\<lambda>x. Some (centry x)) cover" "nc = length cover" "e1 \<le> e + Sp.split_bound"
          using A unfolding r using sp m1 by auto
        show ?thesis
          unfolding r prod.case A'(1-6,8,9) new_children_def mop_oarray_new_def mop_olist_new_def mop_oarray_free_def SPECc2_def
          apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF COUNT] gwp_use_spec[OF KLg] gwp_use_spec[OF MERGE])
          apply (all \<open>(simp add: Autoref_Tagging.PROTECT_def A'(7) KOk; fail)?\<close>)
          apply (all \<open>(use kk(3) s2 in auto; fail)?\<close>)
          apply (clarsimp split: prod.split_asm)
          apply (rule emb'_leI)
          subgoal using s2 pres AR A'(10) KOk tt by (auto simp: pot_post_def; linarith)
          apply (simp only: prod.case)
          apply credits_sum
          using s2 AR A'(10) KOk by (simp add: credit_sums; arith)
      qed
      done
  qed
qed

text \<open>A call that the scan settles: its result is read off the scan.\<close>

lemma pot_leaf:
  assumes P: "pre vs d0 (ix0, m)" and dd: "d = min d0 (4 * length vs)"
    and sd: "scan_decision (length vs) d (initial_scan vs (region vs ix0)) (z, lv, st)"
  shows "st \<noteq> 2 \<Longrightarrow> res_ok vs (fst (pres vs d0 ix0 m)) (st, z, lv)
      \<and> snd (snd (pres vs d0 ix0 m)) = (region vs ix0, m) \<and> fst (snd (pres vs d0 ix0 m)) = Call (set vs) d []"
    "st = 2 \<Longrightarrow> initial_scan vs (region vs ix0) = GMore \<and> \<not> (length vs \<le> 16 \<or> d < 2)"
proof -
  have n1: "1 \<le> length vs" using P by (cases vs) (simp_all add: pre_def)
  have md: "min d (4 * length vs) = d" using dd by simp
  let ?ix = "region vs ix0"
  have p1: "potential vs d0 (ix0, m) = Some (NegCycle, Call (set vs) d [], (?ix, m))" if "initial_scan vs ?ix = GNeg"
    using potential.simps[of vs d0 "(ix0, m)"] that dd by (simp add: Let_def)
  have p2: "potential vs d0 (ix0, m) = Some (Return lab, Call (set vs) d [], (?ix, m))" if "initial_scan vs ?ix = GDone lab" for lab
    using potential.simps[of vs d0 "(ix0, m)"] that dd by (simp add: Let_def)
  have p3: "potential vs d0 (ix0, m) = Some (NegCycle, Call (set vs) d [], (?ix, m))"
    if "initial_scan vs ?ix = GMore" "length vs \<le> 16 \<or> d < 2"
    using potential.simps[of vs d0 "(ix0, m)"] that dd by (simp add: Let_def)
  have z: "z = 2 * length vs" using sd by (simp add: scan_decision_def)
  show "st \<noteq> 2 \<Longrightarrow> res_ok vs (fst (pres vs d0 ix0 m)) (st, z, lv)
      \<and> snd (snd (pres vs d0 ix0 m)) = (region vs ix0, m) \<and> fst (snd (pres vs d0 ix0 m)) = Call (set vs) d []"
  proof (cases "initial_scan vs ?ix")
    case GNeg then show ?thesis using sd p1 by (simp add: scan_decision_def res_ok_def pres_def)
  next
    case (GDone lab) then show ?thesis using sd p2 z by (simp add: scan_decision_def res_ok_def pres_def)
  next
    case GMore
    assume st: "st \<noteq> 2"
    then have "length vs \<le> 16 \<or> d < 2" using sd GMore md by (auto simp: scan_decision_def split: if_splits)
    then show ?thesis using sd p3[OF GMore] GMore md by (auto simp: scan_decision_def res_ok_def pres_def)
  qed
  show "st = 2 \<Longrightarrow> initial_scan vs (region vs ix0) = GMore \<and> \<not> (length vs \<le> 16 \<or> d < 2)"
    using sd md by (cases "initial_scan vs ?ix") (auto simp: scan_decision_def split: if_splits)
qed

abbreviation res_e :: "pot_res \<Rightarrow> nat" where
  "res_e r \<equiv> snd (snd (snd (snd (snd (snd (snd (snd (snd (snd r)))))))))"

subsection \<open>The recursion\<close>

theorem potential_prog_correct:
  assumes "pot_pre x"
  shows "RECT' (pot_body N st0 to0 eid0 st1 to1 eid1 cst mass L S) x \<le> pot_spec x"
proof (rule RECT'_rule_arb[where V="measure (\<lambda>(vs, n, d0, _). meas vs d0)" and pre="\<lambda>_. pot_pre"
      and M="\<lambda>_. pot_spec" and arb="()"])
  show "mono2 (pot_body N st0 to0 eid0 st1 to1 eid1 cst mass L S)"
    unfolding pot_body_def pot_recurse_def kids_step_def kids_cond_def by refine_mono
  show "wf (measure (\<lambda>(vs, n, d0, _). meas vs d0))" by simp
  show "pot_pre x" by (rule assms)
next
  fix f :: "pot_args \<Rightarrow> (pot_res, ecost) nrest" and arb :: unit and x :: pot_args
  assume IH0: "\<And>arb' x'. pot_pre x' \<Longrightarrow> (x', x) \<in> measure (\<lambda>(vs, n, d0, _). meas vs d0) \<Longrightarrow> f x' \<le> pot_spec x'"
    and Px: "pot_pre x"
  obtain vs n d0 ix0 mem ban0 ban1 lab seen e where x: "x = (vs, n, d0, ix0, mem, ban0, ban1, lab, seen, e)"
    by (rule that[of "fst x" "fst (snd x)" "fst (snd (snd x))" "fst (snd (snd (snd x)))" "fst (snd (snd (snd (snd x))))" "fst (snd (snd (snd (snd (snd x)))))" "fst (snd (snd (snd (snd (snd (snd x))))))" "fst (snd (snd (snd (snd (snd (snd (snd x)))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd x))))))))" "snd (snd (snd (snd (snd (snd (snd (snd (snd x))))))))"]) simp
  have px: "pre vs d0 (ix0, (lab, seen, e))" "n = length vs" "mem = replicate N 0" "ban0 = replicate N 0" "ban1 = replicate N 0"
    using Px by (simp_all add: x pot_pre_def)
  have pr: "distinct vs" "set vs \<subseteq> U" "vs \<noteq> []" "length ix0 = N" using px(1) by (simp_all add: pre_def)
  have IH: "f (p, length p, dp, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
      \<le> SPECT (emb' (pot_post p dp ix' (lab', seen', e')) (pot_cost p dp ix' (lab', seen', e')))"
    if "pre p dp (ix', (lab', seen', e'))" "meas p dp < meas vs d0" for p dp ix' lab' seen' e'
  proof -
    have "f (p, length p, dp, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
      \<le> pot_spec (p, length p, dp, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')"
      by (rule IH0) (use that in \<open>simp_all add: x pot_pre_def\<close>)
    then show ?thesis by (simp add: pot_spec_def)
  qed
  define t where "t = fst (snd (pres vs d0 ix0 (lab, seen, e)))"
  define RC where "RC = 420 * lvol vs + 430"
  have vsN: "set vs \<subseteq> {..<N}" using pr(2) U(2) by blast
  have nV: "length vs \<le> lvol vs" by (rule len_le_vol[OF vsN])
  have Vb: "lvol vs < 2 ^ 56" using vol_fit[OF pr(1,2)] capL by simp
  have n4: "4 * length vs < max_snat 64" using nV Vb by (simp add: max_snat_def)
  have V1: "1 \<le> lvol vs" using nV pr(3) by (cases vs) auto
  note PD = piece_depth_correct[OF n4, of d0]
  note SC = region_scan_credits[OF pr(1,2,4)]
  obtain r0 t0 s0 where pc: "potential vs d0 (ix0, (lab, seen, e)) = Some (r0, t0, s0)" "post vs d0 r0 t0 s0"
    using potential_correct[OF px(1)] by blast
  have tt: "t = t0" "piece t0 = set vs" using pc by (simp_all add: t_def pres_def post_def)
  have pv: "pvol t = lvol vs" using tt by (simp add: pvol_def vol_list[OF pr(1)])
  have tbig: "1100000 * lvol vs \<le> twork t"
  proof -
    have "1100000 * (pvol t * cH (pvol t)) \<le> twork t" using tt pr(3) by (intro twork_ge) simp
    moreover have "lvol vs \<le> lvol vs * cH (lvol vs)" by simp
    ultimately show ?thesis unfolding pv by linarith
  qed
  have REC: "pot_recurse N st0 to0 eid0 st1 to1 eid1 cst mass L S f vs (length vs) dd idx
      (replicate N 0) (replicate N 0) (replicate N 0) lab seen e
    \<le> SPECT (emb' (\<lambda>r. pot_post vs d0 ix0 (lab, seen, e) r
         \<and> (case r of (_, _, _, _, _, _, _, _, _, _, e') \<Rightarrow> e' + RC \<le> e + twork t))
       (\<lambda>(_, _, _, _, _, _, _, _, _, _, e'). ecredits (e + twork t - RC - e')))"
    if "dd = min d0 (4 * length vs)" "idx = region vs ix0" "initial_scan vs idx = GMore" "\<not> (length vs \<le> 16 \<or> dd < 2)"
    for dd idx
    using pot_recurse_correct[OF px(1) that(1) that(4) that(3)[unfolded that(2)] IH] unfolding that(2) t_def RC_def .
  have LF: "res_ok vs (fst (pres vs d0 ix0 (lab, seen, e))) (st, z, lv)
      \<and> snd (snd (pres vs d0 ix0 (lab, seen, e))) = (region vs ix0, (lab, seen, e))"
    if "scan_decision (length vs) dd (initial_scan vs (region vs ix0)) (z, lv, st)" "dd = min d0 (4 * length vs)" "st \<noteq> 2"
    for dd z lv st using pot_leaf(1)[OF px(1) that(2,1,3)] by simp
  have LR: "initial_scan vs (region vs ix0) = GMore \<and> \<not> (length vs \<le> 16 \<or> dd < 2)"
    if "scan_decision (length vs) dd (initial_scan vs (region vs ix0)) (z, lv, 2)" "dd = min d0 (4 * length vs)"
    for dd z lv by (rule pot_leaf(2)[OF px(1) that(2,1) refl])
  have BODY: "pot_body N st0 to0 eid0 st1 to1 eid1 cst mass L S f x \<le> SPECT (emb'
      (\<lambda>r. pot_post vs d0 ix0 (lab, seen, e) r \<and> res_e r + 1 \<le> e + twork t)
      (\<lambda>r. ecredits (e + twork t - 1 - res_e r)))"
    unfolding pot_body_def x prod.case px(2-5) SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF PD] gwp_use_spec[OF SC] gwp_use_spec[OF REC])
    apply (all \<open>(simp; fail)?\<close>)
    apply (all \<open>(use LR[of "min d0 (4 * length vs)"] in force; fail)?\<close>)
    subgoal
      apply (clarsimp split: prod.split_asm)
      apply (rule emb'_leI)
       apply (simp add: RC_def)
      apply credits_sum
      by (simp add: RC_def; arith)
    subgoal for _ _ idx z lv st
      apply (rule emb'_leI)
      subgoal using LF[of "min d0 (4 * length vs)" z lv st] tbig V1 by (auto simp: pot_post_def)
      apply credits_sum
      using tbig V1 by simp
    done
  have C: "consume (pot_body N st0 to0 eid0 st1 to1 eid1 cst mass L S f x) (Abstract_Cost.cost ''call'' 1)
      \<le> SPECT (emb' (\<lambda>r. pot_post vs d0 ix0 (lab, seen, e) r \<and> res_e r + 1 \<le> e + twork t)
        (\<lambda>r. ecredits (e + twork t - res_e r)))"
    by (rule consume_call_credits[OF BODY]) simp
  show "consume (pot_body N st0 to0 eid0 st1 to1 eid1 cst mass L S f x) (Abstract_Cost.cost ''call'' 1) \<le> pot_spec x"
    unfolding pot_spec_def x prod.case
    by (rule spec_weaken[OF C[unfolded x]]) (auto simp: pot_cost_def t_def split: prod.splits)
qed

end

subsection \<open>Refinement to LLVM\<close>

sepref_register new_children drop_children count_nonempty
sepref_def new_children_impl is "new_children" :: "vid_assn\<^sup>k \<rightarrow>\<^sub>a child_directory_assn"
  unfolding new_children_def by sepref
sepref_def drop_children_impl is "uncurry drop_children" :: "child_directory_assn\<^sup>d *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a unit_assn"
  unfolding drop_children_def drop_pads_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref
sepref_def count_nonempty_impl is "uncurry count_nonempty" :: "cover_assn\<^sup>d *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a cover_assn \<times>\<^sub>a vid_assn"
  unfolding count_nonempty_def count_step_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_register split_prog region_scan merge_region
sepref_def potential_impl is "uncurry20 potential_prog"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>d
    *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_kbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf
      \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn"
  unfolding potential_prog_def pot_body_def pot_recurse_def piece_depth_def kids_cond_def kids_step_def pot_fail_def
    pot_merge_def region_scan_call_def merge_region_call_def split_prog_call_def
  apply (annot_snat_const "TYPE(64)") by sepref

end
