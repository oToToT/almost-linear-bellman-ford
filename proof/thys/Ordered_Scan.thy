section \<open>The DFS-order certificate scan\<close>
theory Ordered_Scan
  imports NREST_Loops "Mikan_Math.Scan_Model"
begin

text \<open>
  \<open>Graph::ordered_distances\<close> in \<open>src/almost_linear.cpp\<close> (lines 141--162), refining
  \<open>Scan_Model.scan_run\<close>. Labels are 128-bit; the C++ uses 256-bit \<open>Wide\<close> values.
\<close>

subsection \<open>Sepref setup\<close>

lemma sint_scast_up: "is_up' SCAST('a::len \<rightarrow> 'b::len) \<Longrightarrow> sint (SCAST('a \<rightarrow> 'b) x) = sint x"
  by (rule sint_up_scast) (simp add: is_up is_up')

lemma sint_sext_64_128_hnr[sepref_fr_rules]:
  "(\<lambda>x. ll_sext x TYPE(128 word), PR_CONST (SPECc1 ''sext'' (id :: int \<Rightarrow> int)))
     \<in> (sint_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE(128)"
proof -
  have up: "is_up' SCAST(64 \<rightarrow> 128)"
    by (simp add: is_up')
  show ?thesis
    unfolding SPECc1_def PR_CONST_def
    unfolding one_enat_def lift_acost_cost[symmetric]
    supply [simp] = in_br_conv sint_rel_def sint.rel_def
    apply sepref_to_hoare
    apply (subst llvm_prim_arith_setup.ll_sext_simp[OF up])
    apply vcg
    apply (simp add: sint_scast_up[OF up] sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

text \<open>Sepref needs these registered to bind constant arguments, and a rule for the constant 0.\<close>

sepref_register mop_array_upd mop_array_nth

lemma hn_sint_0'[sepref_fr_rules]:
  "hn_refine \<box> (return 0::_ llM) \<box> (sint_assn' TYPE('a::len)) (RETURNTecost$PR_CONST (sint_const TYPE('a) 0))"
  unfolding APP_def
  apply sepref_to_hoare unfolding sint_rel_def sint.rel_def in_br_conv by vcg

text \<open>The frame rule frees arrays with a bare \<open>narray_free\<close>; inline it so code generation accepts it.\<close>

declare narray_free_def [llvm_inline]

subsection \<open>Relaxing one edge\<close>

definition relax_edge_prog :: "nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<times> bool list
                                 \<Rightarrow> (int list \<times> bool list, ecost) nrest" where
  "relax_edge_prog to w u e \<equiv> \<lambda>(lab, fin). doN {
    v \<leftarrow> mop_array_nth to e;
    we \<leftarrow> mop_array_nth w e;
    we \<leftarrow> SPECc1 ''sext'' id we;
    lu \<leftarrow> mop_array_nth lab u;
    ASSERT (lu + we \<in> sints 128);
    val \<leftarrow> SPECc2 ''add'' (+) lu we;
    fv \<leftarrow> mop_array_nth fin v;
    lv \<leftarrow> mop_array_nth lab v;
    better \<leftarrow> SPECc2 ''icmp_slt'' (<) val lv;
    nfv \<leftarrow> SPECc1 ''add'' Not fv;
    upd \<leftarrow> SPECc2 ''or'' (\<or>) nfv better;
    MIf upd (doN {
      lab \<leftarrow> mop_array_upd lab v val;
      fin \<leftarrow> mop_array_upd fin v True;
      RETURN (lab, fin)
    }) (RETURN (lab, fin))
  }"

definition relax_edge_cost :: "(char list, nat) acost" where
  "relax_edge_cost = cost ''load'' 5 + cost ''store'' 2 + cost ''ofs_ptr'' 7 + cost ''sext'' 1
     + cost ''add'' 2 + cost ''icmp_slt'' 1 + cost ''or'' 1 + cost ''if'' 1"

lemma relax_edge_prog_spec:
  assumes "e < length to" "e < length w" "to ! e < length lab" "length fin = length lab"
    "u < length lab" "lab ! u + w ! e \<in> sints 128"
  shows "relax_edge_prog to w u e (lab, fin)
           \<le> SPECT (emb (\<lambda>s. s = relax_edge to w u e (lab, fin)) (lift_acost relax_edge_cost))"
  unfolding relax_edge_prog_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def
    SPECc1_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms
  apply (simp_all add: relax_edge_def Let_def emb'_def)
  apply (simp_all add: relax_edge_cost_def lift_acost_propagate lift_acost_cost)
  by (sc_solve; simp add: one_enat_def numeral_eq_enat)+

subsection \<open>Relaxing the out-edges of a vertex\<close>

definition relax_vertex_prog :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list \<times> bool list
                                   \<Rightarrow> (int list \<times> bool list, ecost) nrest" where
  "relax_vertex_prog st to w u s \<equiv> doN {
    a \<leftarrow> mop_array_nth st u;
    ASSERT (u + 1 < max_snat 64);
    u1 \<leftarrow> SPECc2 ''add'' (+) u 1;
    b \<leftarrow> mop_array_nth st u1;
    for_loop a b (\<lambda>e s. relax_edge_prog to w u e s) s
  }"

definition relax_vertex_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "relax_vertex_cost k = cost ''load'' 2 + cost ''ofs_ptr'' 2 + cost ''add'' 1
     + k *m (relax_edge_cost + for_it_cost) + for_exit_cost"

lemma relax_vertex_cost_split:
  "lift_acost (relax_vertex_cost k) = lift_acost (cost ''load'' 2 + cost ''ofs_ptr'' 2 + cost ''add'' 1)
     + lift_acost (k *m (relax_edge_cost + for_it_cost) + for_exit_cost)"
  by (simp add: relax_vertex_cost_def lift_acost_propagate add.assoc)

lemma sum_list_const_acost: "sum_list (map (\<lambda>_. c) xs) = length xs *m (c :: ('a, nat) acost)"
  by (induction xs) (cases c; auto simp: costmult_def plus_acost_alt zero_acost_def algebra_simps)+

definition scan_pre :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool" where
  "scan_pre n st to w \<longleftrightarrow> csr n st to w \<and> wbounded w \<and> length to < 2 ^ 62 \<and> n < 2 ^ 62"

lemma sints_128: "\<bar>x\<bar> < 2 ^ 127 \<Longrightarrow> x \<in> sints 128"
  by (auto simp: min_sint_def max_sint_def)

lemma relax_vertex_prog_spec:
  assumes pre: "scan_pre n st to w" and u: "u < n" and len: "length (fst s) = n" "length (snd s) = n"
    and bd: "bounded k s" "k + deg st u \<le> length to"
  shows "relax_vertex_prog st to w u s
           \<le> SPECT (emb (\<lambda>s'. s' = relax_vertex st to w u s) (lift_acost (relax_vertex_cost (deg st u))))"
proof -
  have csr: "csr n st to w" and wb: "wbounded w" and m: "length to < 2 ^ 62" "n < 2 ^ 62"
    using pre unfolding scan_pre_def by auto
  have c: "length st = Suc n" "sorted st" "st ! n = length to" "length w = length to"
    "\<forall>e<length to. to ! e < n"
    using csr unfolding csr_def by auto
  define a where "a = st ! u"
  define b where "b = st ! Suc u"
  have "st ! u \<le> st ! Suc u" "st ! Suc u \<le> st ! n"
    using c(1,2) u by (intro sorted_nth_mono; simp)+
  then have ab: "a \<le> b" "b \<le> length to"
    using c(3) by (simp_all add: a_def b_def)
  have degab: "deg st u = b - a"
    by (simp add: deg_def out_edges_def a_def b_def)
  define I where "I = (\<lambda>e s'. s' = fold (relax_edge to w u) [a..<e] s)"
  have loop: "for_loop a b (\<lambda>e s. relax_edge_prog to w u e s) s
      \<le> SPECT (emb (I b) (lift_acost (sum_list (map (\<lambda>i. relax_edge_cost + for_it_cost) [a..<b])
                                       + for_exit_cost)))"
  proof (rule for_loop_rule)
    show "a \<le> b" by (rule ab(1))
    show "b < max_snat 64" using ab(2) m by (simp add: max_snat_def)
    show "I a s" by (simp add: I_def)
    show "wfR2 relax_edge_cost" for i :: nat by (simp add: relax_edge_cost_def)
    fix e s' assume e: "a \<le> e" "e < b" and Is: "I e s'"
    have s': "s' = fold (relax_edge to w u) [a..<e] s"
      using Is by (simp add: I_def)
    have es: "\<forall>x\<in>set [a..<e]. x < length w"
      using e ab c by auto
    have bnd: "bounded (k + length [a..<e]) s'"
      unfolding s' using fold_relax_bounded[OF bd(1) wb _ es] u len by simp
    obtain lab fin where lf: "s' = (lab, fin)" by (cases s')
    have lens: "length lab = n" "length fin = n"
      using len lf s' by (metis fold_relax_length fst_conv snd_conv)+
    have eto: "e < length to" using e ab by simp
    define K where "K = int (k + (e - a))"
    have h1: "\<bar>lab ! u\<bar> \<le> K * 2 ^ 63"
      using bnd lf lens u unfolding bounded_def K_def by auto
    have "k + (e - a) < length to"
      using bd(2) degab e by linarith
    then have "k + (e - a) + 1 \<le> 2 ^ 62"
      using m(1) by linarith
    then have "int (k + (e - a) + 1) \<le> int (2 ^ 62)"
      by (simp only: of_nat_le_iff)
    then have h2: "K + 1 \<le> 2 ^ 62"
      unfolding K_def by simp
    have h3: "\<bar>w ! e\<bar> \<le> 2 ^ 63"
      using eto c wbounded_abs[OF wb] by simp
    have "\<bar>lab ! u + w ! e\<bar> \<le> \<bar>lab ! u\<bar> + \<bar>w ! e\<bar>"
      by (rule abs_triangle_ineq)
    also have "\<dots> \<le> K * 2 ^ 63 + 2 ^ 63"
      using h1 h3 by linarith
    also have "\<dots> = (K + 1) * 2 ^ 63"
      by (simp add: algebra_simps)
    also have "\<dots> \<le> 2 ^ 62 * 2 ^ 63"
      using h2 by (intro mult_right_mono) auto
    also have "\<dots> < (2 :: int) ^ 127"
      by simp
    finally have "\<bar>lab ! u + w ! e\<bar> < 2 ^ 127" .
    then have sum: "lab ! u + w ! e \<in> sints 128" by (rule sints_128)
    have "relax_edge_prog to w u e (lab, fin)
            \<le> SPECT (emb (\<lambda>x. x = relax_edge to w u e (lab, fin)) (lift_acost relax_edge_cost))"
      using relax_edge_prog_spec[of e to w lab fin u] eto c lens u sum by auto
    moreover have "relax_edge to w u e (lab, fin) = fold (relax_edge to w u) [a..<Suc e] s"
      using e lf s' by simp
    ultimately show "relax_edge_prog to w u e s' \<le> SPECT (emb (I (Suc e)) (lift_acost relax_edge_cost))"
      unfolding I_def lf by simp
  qed
  have u1: "u + 1 < max_snat 64" "Suc u < length st"
    using u m(2) c(1) by (auto simp: max_snat_def)
  show ?thesis
    unfolding relax_vertex_prog_def mop_array_nth_def mop_list_get_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using u1
    apply (simp_all only: Suc_eq_plus1[symmetric])
    apply (rule gwp_use_spec[OF loop[unfolded a_def b_def]])
    apply (simp add: I_def emb'_def relax_vertex_def out_edges_def a_def)
    apply (simp only: deg_def out_edges_def sum_list_const_acost relax_vertex_cost_split length_upt)
    apply (rule acost_add_le_add)
     apply (simp add: lift_acost_propagate lift_acost_cost)
     apply sc_solve
     apply (simp add: one_enat_def)
    by (simp add: less_eq_acost_def)
qed

subsection \<open>Visiting the vertices in order\<close>

definition visit_prog :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int list \<times> bool list
                           \<Rightarrow> (int list \<times> bool list, ecost) nrest" where
  "visit_prog st to w ord i \<equiv> \<lambda>(lab, fin). doN {
    u \<leftarrow> mop_array_nth ord i;
    fu \<leftarrow> mop_array_nth fin u;
    MIf fu (relax_vertex_prog st to w u (lab, fin)) (RETURN (lab, fin))
  }"

definition visit_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "visit_cost k = cost ''load'' 2 + cost ''ofs_ptr'' 2 + cost ''if'' 1 + relax_vertex_cost k"

lemma visit_cost_split:
  "lift_acost (visit_cost k) = lift_acost (cost ''load'' 2 + cost ''ofs_ptr'' 2 + cost ''if'' 1)
     + lift_acost (relax_vertex_cost k)"
  by (simp add: visit_cost_def lift_acost_propagate add.assoc)

lemma ecost_nonneg: "(0 :: ecost) \<le> c"
  by (cases c) (simp add: less_eq_acost_def zero_acost_def)

lemma visit_prog_spec:
  assumes pre: "scan_pre n st to w" and i: "i < length ord" "ord ! i < n"
    and len: "length lab = n" "length fin = n"
    and bd: "bounded k (lab, fin)" "k + deg st (ord ! i) \<le> length to"
  shows "visit_prog st to w ord i (lab, fin)
           \<le> SPECT (emb (\<lambda>s'. s' = visit st to w (ord ! i) (lab, fin))
                         (lift_acost (visit_cost (deg st (ord ! i)))))"
proof -
  have rv: "relax_vertex_prog st to w (ord ! i) (lab, fin)
     \<le> SPECT (emb (\<lambda>s'. s' = relax_vertex st to w (ord ! i) (lab, fin))
                   (lift_acost (relax_vertex_cost (deg st (ord ! i)))))"
    using relax_vertex_prog_spec[OF pre i(2), of "(lab, fin)" k] len bd by simp
  show ?thesis
    unfolding visit_prog_def mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using i len
    apply (simp_all add: visit_def)
    subgoal
      apply (rule gwp_use_spec[OF rv])
      apply (simp add: emb'_def visit_cost_split)
      apply (rule acost_add_le_add)
       apply (simp add: lift_acost_propagate lift_acost_cost)
       apply sc_solve
       apply (simp add: one_enat_def)
      by (simp add: less_eq_acost_def)
    subgoal
      apply (simp add: emb'_def visit_cost_split)
      apply (rule acost_le_add_right)
      apply (simp add: lift_acost_propagate lift_acost_cost)
      apply sc_solve
      by (simp add: one_enat_def)
    done
qed

definition main_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> int list \<times> bool list
                          \<Rightarrow> (int list \<times> bool list, ecost) nrest" where
  "main_prog n st to w ord s \<equiv> for_loop 0 n (visit_prog st to w ord) s"

definition ord_pre :: "nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "ord_pre n ord \<longleftrightarrow> length ord = n \<and> distinct ord \<and> set ord = {0..<n}"

lemma main_prog_spec:
  assumes pre: "scan_pre n st to w" and ord: "ord_pre n ord" and n: "0 < n"
  shows "main_prog n st to w ord (scan_state0 n)
           \<le> SPECT (emb (\<lambda>s'. s' = scan_run n st to w ord)
                (lift_acost (sum_list (map (\<lambda>i. visit_cost (deg st (ord ! i)) + for_it_cost) [0..<n])
                             + for_exit_cost)))"
proof -
  have csr: "csr n st to w" and m: "n < 2 ^ 62"
    using pre unfolding scan_pre_def by auto
  have o: "length ord = n" "distinct ord" "set ord = {0..<n}"
    using ord unfolding ord_pre_def by auto
  define I where "I = (\<lambda>i s. s = fold (visit st to w) (take i ord) (scan_state0 n))"
  have "main_prog n st to w ord (scan_state0 n)
      \<le> SPECT (emb (I n) (lift_acost (sum_list (map (\<lambda>i. visit_cost (deg st (ord ! i)) + for_it_cost) [0..<n])
                             + for_exit_cost)))"
    unfolding main_prog_def
  proof (rule for_loop_rule)
    show "0 \<le> n" "n < max_snat 64" using m by (auto simp: max_snat_def)
    show "I 0 (scan_state0 n)" by (simp add: I_def)
    show "wfR2 (visit_cost (deg st (ord ! i)))" for i
      by (simp add: visit_cost_def relax_vertex_cost_def relax_edge_cost_def for_it_cost_def
          for_exit_cost_def costmult_add_distrib costmult_cost)
    fix i s assume i: "0 \<le> i" "i < n" and Is: "I i s"
    have s: "s = fold (visit st to w) (take i ord) (scan_state0 n)"
      using Is by (simp add: I_def)
    have oi: "ord ! i < n" "i < length ord"
      using o i by (auto simp: nth_mem)
    have set_take: "set (take i ord) \<subseteq> {0..<n}"
      using o by (metis set_take_subset)
    have len0: "length (fst (scan_state0 n)) = n" "length (snd (scan_state0 n)) = n"
      by (simp_all add: scan_state0_def)
    obtain lab fin where lf: "s = (lab, fin)" by (cases s)
    have lens: "length lab = n" "length fin = n"
      using s lf len0 by (metis fold_visit_length fst_conv snd_conv)+
    have b0: "bounded 0 (scan_state0 n)"
      by (simp add: bounded_def scan_state0_def)
    have bd: "bounded (sum_list (map (deg st) (take i ord))) (lab, fin)"
      using fold_visit_bounded[OF b0 csr _ set_take len0(1)] s lf pre
      unfolding scan_pre_def by simp
    have dt: "distinct (take (Suc i) ord)"
      using o(2) by (rule distinct_take)
    have st': "set (take (Suc i) ord) \<subseteq> {0..<n}"
      using o(3) set_take_subset[of "Suc i" ord] by blast
    have "sum_list (map (deg st) (take (Suc i) ord)) \<le> length to"
      by (rule deg_sum_distinct[OF csr dt st'])
    then have kd: "sum_list (map (deg st) (take i ord)) + deg st (ord ! i) \<le> length to"
      using oi by (simp add: take_Suc_conv_app_nth)
    have "visit_prog st to w ord i (lab, fin)
        \<le> SPECT (emb (\<lambda>s'. s' = visit st to w (ord ! i) (lab, fin)) (lift_acost (visit_cost (deg st (ord ! i)))))"
      by (rule visit_prog_spec[OF pre oi(2,1) lens bd kd])
    moreover have "visit st to w (ord ! i) (lab, fin) = fold (visit st to w) (take (Suc i) ord) (scan_state0 n)"
      using s lf oi by (simp add: take_Suc_conv_app_nth)
    ultimately show "visit_prog st to w ord i s
        \<le> SPECT (emb (I (Suc i)) (lift_acost (visit_cost (deg st (ord ! i)))))"
      unfolding I_def lf by simp
  qed
  moreover have "I n = (\<lambda>s'. s' = scan_run n st to w ord)"
    using o by (simp add: I_def scan_run_def)
  ultimately show ?thesis by simp
qed

subsection \<open>The check\<close>

definition check_edge_prog :: "nat list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int list \<times> bool list \<Rightarrow> nat \<Rightarrow> bool
                               \<Rightarrow> (bool, ecost) nrest" where
  "check_edge_prog to w lu \<equiv> \<lambda>(lab, fin) e ok. doN {
    v \<leftarrow> mop_array_nth to e;
    we \<leftarrow> mop_array_nth w e;
    we \<leftarrow> SPECc1 ''sext'' id we;
    ASSERT (lu + we \<in> sints 128);
    val \<leftarrow> SPECc2 ''add'' (+) lu we;
    fv \<leftarrow> mop_array_nth fin v;
    lv \<leftarrow> mop_array_nth lab v;
    worse \<leftarrow> SPECc2 ''icmp_slt'' (<) val lv;
    nfv \<leftarrow> SPECc1 ''add'' Not fv;
    bad \<leftarrow> SPECc2 ''or'' (\<or>) nfv worse;
    good \<leftarrow> SPECc1 ''add'' Not bad;
    SPECc2 ''and'' (\<and>) ok good
  }"

definition check_edge_cost :: "(char list, nat) acost" where
  "check_edge_cost = cost ''load'' 4 + cost ''ofs_ptr'' 4 + cost ''sext'' 1 + cost ''add'' 3
     + cost ''icmp_slt'' 1 + cost ''or'' 1 + cost ''and'' 1"

lemma check_edge_prog_spec:
  assumes "e < length to" "e < length w" "to ! e < length lab" "length fin = length lab"
    "lu + w ! e \<in> sints 128"
  shows "check_edge_prog to w lu (lab, fin) e ok
           \<le> SPECT (emb (\<lambda>r. r = (ok \<and> fin ! (to ! e) \<and> lab ! (to ! e) \<le> lu + w ! e))
                         (lift_acost check_edge_cost))"
  unfolding check_edge_prog_def mop_array_nth_def mop_list_get_def SPECc1_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms
  apply (simp_all add: emb'_def check_edge_cost_def lift_acost_propagate lift_acost_cost not_less)
  by (sc_solve; simp add: one_enat_def numeral_eq_enat)+

definition check_vertex_prog :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list \<times> bool list
                                   \<Rightarrow> (bool, ecost) nrest" where
  "check_vertex_prog st to w u \<equiv> \<lambda>(lab, fin). doN {
    a \<leftarrow> mop_array_nth st u;
    ASSERT (u + 1 < max_snat 64);
    u1 \<leftarrow> SPECc2 ''add'' (+) u 1;
    b \<leftarrow> mop_array_nth st u1;
    lu \<leftarrow> mop_array_nth lab u;
    for_loop a b (\<lambda>e ok. check_edge_prog to w lu (lab, fin) e ok) True
  }"

definition check_vertex_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "check_vertex_cost k = cost ''load'' 3 + cost ''ofs_ptr'' 3 + cost ''add'' 1
     + k *m (check_edge_cost + for_it_cost) + for_exit_cost"

lemma check_vertex_cost_split:
  "lift_acost (check_vertex_cost k) = lift_acost (cost ''load'' 3 + cost ''ofs_ptr'' 3 + cost ''add'' 1)
     + lift_acost (k *m (check_edge_cost + for_it_cost) + for_exit_cost)"
  by (simp add: check_vertex_cost_def lift_acost_propagate add.assoc)

text \<open>After the scan every label is at most \<open>m \<cdot> 2\<^sup>6\<^sup>3\<close> in magnitude, so the check's sums fit.\<close>

lemma sum_fits:
  assumes "\<bar>x\<bar> \<le> int k * 2 ^ 63" "\<bar>y\<bar> \<le> 2 ^ 63" "k < 2 ^ 62"
  shows "x + y \<in> sints 128"
proof -
  have "k + 1 \<le> 2 ^ 62" using assms(3) by linarith
  then have "int (k + 1) \<le> int (2 ^ 62)" by (simp only: of_nat_le_iff)
  then have h: "int k + 1 \<le> 2 ^ 62" by simp
  have "\<bar>x + y\<bar> \<le> \<bar>x\<bar> + \<bar>y\<bar>" by (rule abs_triangle_ineq)
  also have "\<dots> \<le> int k * 2 ^ 63 + 2 ^ 63" using assms(1,2) by linarith
  also have "\<dots> = (int k + 1) * 2 ^ 63" by (simp add: algebra_simps)
  also have "\<dots> \<le> 2 ^ 62 * 2 ^ 63" using h by (intro mult_right_mono) auto
  also have "\<dots> < (2 :: int) ^ 127" by simp
  finally show ?thesis by (rule sints_128)
qed

lemma check_vertex_prog_spec:
  assumes pre: "scan_pre n st to w" and u: "u < n" and len: "length lab = n" "length fin = n"
    and bd: "bounded (length to) (lab, fin)"
  shows "check_vertex_prog st to w u (lab, fin)
           \<le> SPECT (emb (\<lambda>r. r = (\<forall>e\<in>set (out_edges st u). edge_ok to w (lab, fin) u e))
                         (lift_acost (check_vertex_cost (deg st u))))"
proof -
  have csr: "csr n st to w" and wb: "wbounded w" and m: "length to < 2 ^ 62" "n < 2 ^ 62"
    using pre unfolding scan_pre_def by auto
  have c: "length st = Suc n" "sorted st" "st ! n = length to" "length w = length to"
    "\<forall>e<length to. to ! e < n"
    using csr unfolding csr_def by auto
  define a where "a = st ! u"
  define b where "b = st ! Suc u"
  have "st ! u \<le> st ! Suc u" "st ! Suc u \<le> st ! n"
    using c(1,2) u by (intro sorted_nth_mono; simp)+
  then have ab: "a \<le> b" "b \<le> length to"
    using c(3) by (simp_all add: a_def b_def)
  have lu: "\<bar>lab ! u\<bar> \<le> int (length to) * 2 ^ 63"
    using bd len u unfolding bounded_def by auto
  define I where "I = (\<lambda>e ok. ok = (\<forall>e'\<in>set [a..<e]. edge_ok to w (lab, fin) u e'))"
  have loop: "for_loop a b (\<lambda>e ok. check_edge_prog to w (lab ! u) (lab, fin) e ok) True
      \<le> SPECT (emb (I b) (lift_acost (sum_list (map (\<lambda>i. check_edge_cost + for_it_cost) [a..<b])
                                       + for_exit_cost)))"
  proof (rule for_loop_rule)
    show "a \<le> b" by (rule ab(1))
    show "b < max_snat 64" using ab(2) m by (simp add: max_snat_def)
    show "I a True" by (simp add: I_def)
    show "wfR2 check_edge_cost" for i :: nat by (simp add: check_edge_cost_def)
    fix e ok assume e: "a \<le> e" "e < b" and Iok: "I e ok"
    have eto: "e < length to" using e ab by simp
    have "\<bar>w ! e\<bar> \<le> 2 ^ 63" using eto c wbounded_abs[OF wb] by simp
    then have sum: "lab ! u + w ! e \<in> sints 128"
      using sum_fits[OF lu _ m(1)] by blast
    have "check_edge_prog to w (lab ! u) (lab, fin) e ok
        \<le> SPECT (emb (\<lambda>r. r = (ok \<and> fin ! (to ! e) \<and> lab ! (to ! e) \<le> lab ! u + w ! e))
                      (lift_acost check_edge_cost))"
      using check_edge_prog_spec[of e to w lab fin "lab ! u" ok] eto c len sum by auto
    moreover have "(ok \<and> fin ! (to ! e) \<and> lab ! (to ! e) \<le> lab ! u + w ! e)
        = (\<forall>e'\<in>set [a..<Suc e]. edge_ok to w (lab, fin) u e')"
      using Iok e by (auto simp: I_def edge_ok_def)
    ultimately show "check_edge_prog to w (lab ! u) (lab, fin) e ok
        \<le> SPECT (emb (I (Suc e)) (lift_acost check_edge_cost))"
      unfolding I_def by simp
  qed
  have u1: "u + 1 < max_snat 64" "Suc u < length st"
    using u m(2) c(1) by (auto simp: max_snat_def)
  show ?thesis
    unfolding check_vertex_prog_def prod.case mop_array_nth_def mop_list_get_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using u1 len u
    apply (simp_all only: Suc_eq_plus1[symmetric])
    apply (rule gwp_use_spec[OF loop[unfolded a_def b_def]])
    apply (simp add: I_def emb'_def out_edges_def a_def)
    apply (simp only: deg_def out_edges_def sum_list_const_acost check_vertex_cost_split length_upt)
    apply (rule acost_add_le_add)
     apply (simp add: lift_acost_propagate lift_acost_cost)
     apply sc_solve
     apply (simp add: one_enat_def)
    by (simp add: less_eq_acost_def)
qed

definition check_all_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<times> bool list
                                \<Rightarrow> (bool, ecost) nrest" where
  "check_all_prog n st to w s \<equiv> for_loop 0 n (\<lambda>u ok. doN {
     c \<leftarrow> check_vertex_prog st to w u s;
     SPECc2 ''and'' (\<and>) ok c
   }) True"

lemma check_all_prog_spec:
  assumes pre: "scan_pre n st to w" and len: "length lab = n" "length fin = n"
    and bd: "bounded (length to) (lab, fin)"
  shows "check_all_prog n st to w (lab, fin)
           \<le> SPECT (emb (\<lambda>r. r = scan_ok n st to w (lab, fin))
                (lift_acost (sum_list (map (\<lambda>u. check_vertex_cost (deg st u) + cost ''and'' 1 + for_it_cost)
                                          [0..<n]) + for_exit_cost)))"
proof -
  have m: "n < 2 ^ 62" using pre unfolding scan_pre_def by auto
  define I where "I = (\<lambda>u ok. ok = (\<forall>u'<u. \<forall>e\<in>set (out_edges st u'). edge_ok to w (lab, fin) u' e))"
  have "check_all_prog n st to w (lab, fin)
      \<le> SPECT (emb (I n) (lift_acost (sum_list (map (\<lambda>u. check_vertex_cost (deg st u) + cost ''and'' 1
                                                       + for_it_cost) [0..<n]) + for_exit_cost)))"
    unfolding check_all_prog_def
  proof (rule for_loop_rule)
    show "0 \<le> n" "n < max_snat 64" using m by (auto simp: max_snat_def)
    show "I 0 True" by (simp add: I_def)
    show "wfR2 (check_vertex_cost (deg st u) + cost ''and'' 1)" for u
      by (simp add: check_vertex_cost_def check_edge_cost_def for_it_cost_def for_exit_cost_def
          costmult_add_distrib costmult_cost)
    fix u ok assume u: "0 \<le> u" "u < n" and Iok: "I u ok"
    have cv: "check_vertex_prog st to w u (lab, fin)
        \<le> SPECT (emb (\<lambda>r. r = (\<forall>e\<in>set (out_edges st u). edge_ok to w (lab, fin) u e))
                      (lift_acost (check_vertex_cost (deg st u))))"
      by (rule check_vertex_prog_spec[OF pre u(2) len bd])
    show "doN { c \<leftarrow> check_vertex_prog st to w u (lab, fin); SPECc2 ''and'' (\<and>) ok c }
        \<le> SPECT (emb (I (Suc u)) (lift_acost (check_vertex_cost (deg st u) + cost ''and'' 1)))"
      unfolding SPECc2_def
      apply (rule gwp_specifies_I)
      apply (rule gwp_bindT_I)
      apply (rule gwp_use_spec[OF cv])
      apply (refine_vcg \<open>-\<close>)
      using Iok
      apply (auto simp: I_def emb'_def less_Suc_eq lift_acost_propagate lift_acost_cost add.commute
          one_enat_def less_eq_acost_def)
      done
  qed
  moreover have "I n = (\<lambda>r. r = scan_ok n st to w (lab, fin))"
    by (auto simp: I_def scan_ok_def fun_eq_iff)
  ultimately show ?thesis by simp
qed

subsection \<open>The whole scan\<close>

definition scan_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list
                          \<Rightarrow> (int list \<times> bool, ecost) nrest" where
  "scan_prog n st to w ord \<equiv> doN {
    lab \<leftarrow> mop_array_new (sint_assn' TYPE(128)) 0 n;
    fin \<leftarrow> mop_array_new bool1_assn False n;
    fin \<leftarrow> mop_array_upd fin 0 True;
    (lab, fin) \<leftarrow> main_prog n st to w ord (lab, fin);
    ok \<leftarrow> check_all_prog n st to w (lab, fin);
    RETURN (lab, ok)
  }"

definition scan_cost :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (char list, nat) acost" where
  "scan_cost n st ord = cost'_narray_new n + cost'_narray_new n + cost ''store'' 1 + cost ''ofs_ptr'' 1
     + (sum_list (map (\<lambda>i. visit_cost (deg st (ord ! i)) + for_it_cost) [0..<n]) + for_exit_cost)
     + (sum_list (map (\<lambda>u. check_vertex_cost (deg st u) + cost ''and'' 1 + for_it_cost) [0..<n])
        + for_exit_cost)"

theorem scan_prog_spec:
  assumes pre: "scan_pre n st to w" and ord: "ord_pre n ord" and n: "0 < n"
  shows "scan_prog n st to w ord
           \<le> SPECT (emb (\<lambda>(lab, ok). lab = fst (scan_run n st to w ord)
                                     \<and> ok = scan_ok n st to w (scan_run n st to w ord))
                         (lift_acost (scan_cost n st ord)))"
proof -
  have csr: "csr n st to w" using pre unfolding scan_pre_def by auto
  have o: "length ord = n" "distinct ord" "set ord = {0..<n}"
    using ord unfolding ord_pre_def by auto
  define r where "r = scan_run n st to w ord"
  have init: "(replicate n 0, (replicate n False)[0 := True]) = scan_state0 n"
    by (simp add: scan_state0_def)
  have main: "main_prog n st to w ord (scan_state0 n)
      \<le> SPECT (emb (\<lambda>s'. s' = r) (lift_acost (sum_list (map (\<lambda>i. visit_cost (deg st (ord ! i)) + for_it_cost)
                                                     [0..<n]) + for_exit_cost)))"
    unfolding r_def by (rule main_prog_spec[OF pre ord n])
  have lenr: "length (fst r) = n" "length (snd r) = n"
    by (simp_all add: r_def scan_run_def scan_state0_def)
  have bdr: "bounded (length to) r"
  proof -
    have b0: "bounded 0 (scan_state0 n)"
      by (simp add: bounded_def scan_state0_def)
    have l0: "length (fst (scan_state0 n)) = n"
      by (simp add: scan_state0_def)
    have wb: "wbounded w"
      using pre unfolding scan_pre_def by simp
    have so: "set ord \<subseteq> {0..<n}"
      using o(3) by simp
    have "bounded (0 + sum_list (map (deg st) ord)) (fold (visit st to w) ord (scan_state0 n))"
      by (rule fold_visit_bounded[OF b0 csr wb so l0])
    then have "bounded (sum_list (map (deg st) ord)) r"
      by (simp add: r_def scan_run_def)
    moreover have "sum_list (map (deg st) ord) \<le> length to"
      by (rule deg_sum_distinct[OF csr o(2) so])
    ultimately show ?thesis
      by (rule bounded_mono)
  qed
  obtain lab fin where r: "r = (lab, fin)" by (cases r)
  have chk: "check_all_prog n st to w (lab, fin)
      \<le> SPECT (emb (\<lambda>x. x = scan_ok n st to w (lab, fin))
                (lift_acost (sum_list (map (\<lambda>u. check_vertex_cost (deg st u) + cost ''and'' 1 + for_it_cost)
                                          [0..<n]) + for_exit_cost)))"
    using check_all_prog_spec[OF pre, of lab fin] lenr bdr r by simp
  show ?thesis
    unfolding scan_prog_def mop_array_new_def mop_list_init_def mop_array_upd_def mop_list_set_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using n
    apply simp_all
    apply (rule gwp_use_spec[OF main[folded init]])
    apply (simp only: r prod.case)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF chk])
    apply (refine_vcg \<open>-\<close>)
    apply (simp add: emb'_def r[symmetric] r_def)
    using r unfolding r_def
    by (simp add: scan_cost_def lift_acost_propagate add_ac)
qed

subsection \<open>Refinement to LLVM\<close>

sepref_def scan_impl is "uncurry4 scan_prog"
  :: "(snat_assn' TYPE(64))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE(64)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE(64)))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE(64)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE(64)))\<^sup>k
      \<rightarrow>\<^sub>a array_assn (sint_assn' TYPE(128)) \<times>\<^sub>a bool1_assn"
  unfolding scan_prog_def main_prog_def check_all_prog_def visit_prog_def relax_vertex_prog_def
    relax_edge_prog_def check_vertex_prog_def check_edge_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)")
  apply (annot_sint_const "TYPE(128)")
  by sepref

text \<open>No C header: the result holds a 128-bit array, which the header generator cannot declare.\<close>

export_llvm scan_impl file "../generated/mikan_scan.ll"

subsection \<open>Correctness and cost of the generated LLVM\<close>

abbreviation "scan_post n st to w ord \<equiv> \<lambda>(lab, ok). lab = fst (scan_run n st to w ord)
                                         \<and> ok = scan_ok n st to w (scan_run n st to w ord)"

lemma scan_impl_hnr:
  "hn_refine
     (hn_ctxt (snat_assn' TYPE(64)) n ni ** hn_ctxt (array_assn (snat_assn' TYPE(64))) st sti
      ** hn_ctxt (array_assn (snat_assn' TYPE(64))) to toi ** hn_ctxt (array_assn (sint_assn' TYPE(64))) w wi
      ** hn_ctxt (array_assn (snat_assn' TYPE(64))) ord ordi)
     (scan_impl ni sti toi wi ordi)
     (hn_ctxt (snat_assn' TYPE(64)) n ni ** hn_ctxt (array_assn (snat_assn' TYPE(64))) st sti
      ** hn_ctxt (array_assn (snat_assn' TYPE(64))) to toi ** hn_ctxt (array_assn (sint_assn' TYPE(64))) w wi
      ** hn_ctxt (array_assn (snat_assn' TYPE(64))) ord ordi)
     (hr_comp (array_assn (sint_assn' TYPE(128)) \<times>\<^sub>a bool1_assn) Id)
     (timerefine TId (do {
        _ \<leftarrow> ASSERT (scan_pre n st to w \<and> ord_pre n ord \<and> 0 < n);
        SPECT (emb (scan_post n st to w ord) (lift_acost (scan_cost n st ord))) }))"
  apply (rule hn_refine_result[OF scan_impl.refine[to_hnr], unfolded APP_def])
  subgoal
    unfolding timerefine_id conc_Id id_def
    apply (cases "scan_pre n st to w \<and> ord_pre n ord \<and> 0 < n")
    subgoal premises p
    proof -
      have "scan_prog n st to w ord \<le> SPECT (emb (scan_post n st to w ord) (lift_acost (scan_cost n st ord)))"
        using scan_prog_spec p by blast
      moreover have "(scan_pre n st to w \<and> ord_pre n ord \<and> 0 < n) = True"
        using p by blast
      ultimately show ?thesis
        by (simp only:) simp
    qed
    subgoal premises p
    proof -
      have "(scan_pre n st to w \<and> ord_pre n ord \<and> 0 < n) = False"
        using p by blast
      then show ?thesis
        by (simp only:) simp
    qed
    done
  subgoal
    by (rule attains_sup_sv) simp
  done

text \<open>
  The headline result for the scan. Given the credits of \<open>scan_cost\<close>, the generated LLVM
  returns the model's labels and check result. When the check passes, the labels are the exact
  shortest distances from vertex 0 and no reachable cycle is negative (\<open>scan_correct\<close>).
\<close>

theorem scan_impl_correct:
  assumes "scan_pre n st to w" "ord_pre n ord" "0 < n"
  shows "llvm_htriple
     ($lift_acost (scan_cost n st ord) ** snat_assn' TYPE(64) n ni ** array_assn (snat_assn' TYPE(64)) st sti
      ** array_assn (snat_assn' TYPE(64)) to toi ** array_assn (sint_assn' TYPE(64)) w wi
      ** array_assn (snat_assn' TYPE(64)) ord ordi)
     (scan_impl ni sti toi wi ordi)
     (\<lambda>r. (EXS res. \<up>(scan_post n st to w ord res) ** (array_assn (sint_assn' TYPE(128)) \<times>\<^sub>a bool1_assn) res r)
          ** snat_assn' TYPE(64) n ni ** array_assn (snat_assn' TYPE(64)) st sti
          ** array_assn (snat_assn' TYPE(64)) to toi ** array_assn (sint_assn' TYPE(64)) w wi
          ** array_assn (snat_assn' TYPE(64)) ord ordi)"
  using ht_from_hnr[OF scan_impl_hnr[unfolded hr_comp_Id2]] assms
  by (simp add: hn_ctxt_def)

end
