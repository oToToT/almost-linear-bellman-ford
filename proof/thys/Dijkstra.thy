section \<open>The final Dijkstra\<close>
theory Dijkstra
  imports Heap Solver_Refinement "Mikan_Math.Dijkstra_Model"
begin

text \<open>
  \<open>Dijkstra_Model\<close> in NREST, on 256-bit labels and keys. The state is the label array, the
  reached flags and the two heap arrays with the heap size; its abstraction is the model state
  with \<open>hlist\<close> as the heap.
\<close>

lemma sints_256: "\<bar>x\<bar> < 2 ^ 255 \<Longrightarrow> x \<in> sints 256"
  by (auto simp: min_sint_def max_sint_def)

lemma red_arith:
  fixes a b c k :: int
  assumes "\<bar>a\<bar> \<le> 2 ^ 128" "\<bar>b\<bar> \<le> 2 ^ 250" "\<bar>c\<bar> \<le> 2 ^ 250" "0 \<le> k"
    "k \<le> int (n - 1) * (2 ^ 128 + 2) + 2 ^ 251" "n < 2 ^ 62"
  shows "a + 2 \<in> sints 256" "a + 2 + b \<in> sints 256" "a + 2 + b - c \<in> sints 256"
    "k + (a + 2 + b - c) \<in> sints 256"
proof -
  have m: "int (n - 1) * (2 ^ 128 + 2) \<le> 2 ^ 62 * (2 ^ 128 + 2)"
    using assms(6) by (intro mult_right_mono) simp_all
  have p: "(2::int) ^ 62 * (2 ^ 128 + 2) + 2 ^ 251 + 2 ^ 128 + 2 + 2 ^ 250 + 2 ^ 250 < 2 ^ 255"
    "(2::int) ^ 128 + 2 + 2 ^ 250 + 2 ^ 250 < 2 ^ 255" "0 \<le> (2::int) ^ 128" "0 \<le> (2::int) ^ 250"
    by simp_all
  show "a + 2 \<in> sints 256" "a + 2 + b \<in> sints 256" "a + 2 + b - c \<in> sints 256"
    "k + (a + 2 + b - c) \<in> sints 256"
    using assms(1-5) m p by (intro sints_256; simp only: abs_le_iff abs_less_iff; linarith)+
qed

type_synonym dimpl = "int list \<times> bool list \<times> int list \<times> nat list \<times> nat"

definition dabs :: "dimpl \<Rightarrow> dstate" where
  "dabs = (\<lambda>(lab, fin, hk, hv, hn). (lab, fin, hlist hk hv hn))"

subsection \<open>Relaxing one edge\<close>

definition relax_prog :: "nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> dimpl
                           \<Rightarrow> (dimpl, ecost) nrest" where
  "relax_prog to sc pr u k e \<equiv> \<lambda>(lab, fin, hk, hv, hn). doN {
    v \<leftarrow> mop_array_nth to e;
    se \<leftarrow> mop_array_nth sc e;
    pu \<leftarrow> mop_array_nth pr u;
    pv \<leftarrow> mop_array_nth pr v;
    ASSERT (se + 2 \<in> sints 256);
    l \<leftarrow> SPECc2 ''add'' (+) se 2;
    ASSERT (l + pu \<in> sints 256);
    l \<leftarrow> SPECc2 ''add'' (+) l pu;
    ASSERT (l - pv \<in> sints 256);
    l \<leftarrow> SPECc2 ''sub'' (-) l pv;
    ASSERT (k + l \<in> sints 256);
    nk \<leftarrow> SPECc2 ''add'' (+) k l;
    fv \<leftarrow> mop_array_nth fin v;
    lv \<leftarrow> mop_array_nth lab v;
    better \<leftarrow> SPECc2 ''icmp_slt'' (<) nk lv;
    nfv \<leftarrow> SPECc1 ''add'' Not fv;
    upd \<leftarrow> SPECc2 ''or'' (\<or>) nfv better;
    MIf upd (doN {
      lab \<leftarrow> mop_array_upd lab v nk;
      fin \<leftarrow> mop_array_upd fin v True;
      (hk, hv, hn) \<leftarrow> heap_push hk hv hn nk v;
      RETURN (lab, fin, hk, hv, hn)
    }) (RETURN (lab, fin, hk, hv, hn))
  }"

definition relax_fix :: "(char list, nat) acost" where
  "relax_fix = cost ''load'' 6 + cost ''ofs_ptr'' 8 + cost ''add'' 4 + cost ''sub'' 1
     + cost ''icmp_slt'' 1 + cost ''or'' 1 + cost ''if'' 1 + cost ''store'' 2"

definition relax_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "relax_cost cap = relax_fix + push_cost cap"

lemma relax_prog_spec:
  assumes pre: "dpre n st to sc pr" and u: "u < n" and e: "e \<in> set (out_edges st u)"
    and k: "0 \<le> k" "k \<le> int (n - 1) * (2 ^ 128 + 2) + 2 ^ 251"
    and len: "length lab = n" "length fin = n" "length hk = cap" "length hv = cap" "hn < cap"
      "cap < 2 ^ 62"
  shows "relax_prog to sc pr u k e (lab, fin, hk, hv, hn)
     \<le> SPECT (emb (\<lambda>(lab', fin', hk', hv', hn'). length hk' = cap \<and> length hv' = cap \<and> hn' \<le> Suc hn
                \<and> dabs (lab', fin', hk', hv', hn') = relax_d to sc pr u k e (dabs (lab, fin, hk, hv, hn)))
             (lift_acost (relax_cost cap)))"
proof -
  have e': "e < length to" "to ! e < n" using dpre_head[OF pre u e] by auto
  have lens: "length sc = length to" "length pr = n" using pre by (auto simp: dpre_def csr_def)
  have bnd: "\<bar>sc ! e\<bar> \<le> 2 ^ 128" "\<bar>pr ! u\<bar> \<le> 2 ^ 250" "\<bar>pr ! (to ! e)\<bar> \<le> 2 ^ 250"
    using pre e' u by (auto simp: dpre_def)
  have n62: "n < 2 ^ 62" using pre by (simp add: dpre_def)
  note ar = red_arith[OF bnd k n62]
  have hl: "length (hlist hk hv hn) = hn" using len by (simp add: length_hlist)
  have ps: "heap_push hk hv hn x y
      \<le> SPECT (emb (\<lambda>(ks', vs', n'). length ks' = length hk \<and> length vs' = length hk \<and> n' = Suc hn
                     \<and> hlist ks' vs' n' = push (hlist hk hv hn) (x, y)) (lift_acost (push_cost cap)))"
    for x y using heap_push_spec[of hv hk hn x y] len by simp
  show ?thesis
    unfolding relax_prog_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def
      SPECc1_def SPECc2_def prod.case
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises q
      apply (rule gwp_use_spec[OF ps])
      subgoal for y
        apply (cases y)
        apply (simp only: prod.case)
        apply (refine_vcg \<open>-\<close>)
        apply (rule emb_leI)
        subgoal using q len hl by (auto simp: dabs_def relax_d_def Let_def red_def)
        apply (simp add: relax_cost_def relax_fix_def lift_acost_propagate lift_acost_cost)
        apply sc_solve
        by (simp add: sym_cost_simps)
      done
    subgoal using e' lens len by simp
    subgoal using e' lens len by simp
    subgoal premises q
      apply (rule emb_leI)
      subgoal using q len by (auto simp: dabs_def relax_d_def Let_def red_def)
      apply (simp add: relax_cost_def relax_fix_def lift_acost_propagate lift_acost_cost)
      apply (rule acost_le_add_right)
      apply sc_solve
      by (simp add: one_enat_def numeral_eq_enat)
    using e' lens len ar u by simp_all
qed

subsection \<open>Cost algebra\<close>

lemma costmult_zero_left [simp]: "(0::nat) *m (c :: ('a, nat) acost) = 0"
  by (cases c) (simp add: costmult_def zero_acost_def)

lemma sum_list_const_costmult: "sum_list (map (\<lambda>_. c) xs) = length xs *m (c :: ('a, nat) acost)"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs) then show ?case using costmult_Suc[of "length xs" c] by (simp add: add.commute)
qed

text \<open>One pop costs \<open>P\<close>; each edge of a settled vertex costs \<open>R\<close> and pays for the pop of its entry.\<close>

lemma potential_step:
  fixes P R :: "('a, nat) acost"
  assumes "h' + 1 \<le> h + d" "u' + d \<le> u"
  shows "h' *m P + u' *m (R + P) + (P + d *m R) \<le> h *m P + u *m (R + P)"
proof -
  obtain p r where P: "P = acostC p" and R: "R = acostC r" by (cases P; cases R)
  have "h' * p x + u' * (r x + p x) + (p x + d * r x) \<le> h * p x + u * (r x + p x)" for x
  proof -
    have "h' * p x + u' * (r x + p x) + (p x + d * r x) = (h' + 1 + u') * p x + (u' + d) * r x"
      by (simp add: algebra_simps)
    also have "\<dots> \<le> (h + u) * p x + u * r x"
    proof (rule add_mono[OF mult_right_mono mult_right_mono])
      show "h' + 1 + u' \<le> h + u" "u' + d \<le> u" using assms by linarith+
    qed simp_all
    also have "\<dots> = h * p x + u * (r x + p x)" by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  then show ?thesis by (simp add: P R costmult_def less_eq_acost_def plus_acost_alt)
qed

lemma SPECT_emb_mono: "(\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> SPECT (emb P T) \<le> SPECT (emb Q T)"
  by (auto simp: le_fun_def emb'_def)

lemma relax_d_lengths:
  "length (fst (relax_d to sc pr u k e s)) = length (fst s)"
  "length (fst (snd (relax_d to sc pr u k e s))) = length (fst (snd s))"
  by (cases s; simp add: relax_d_def Let_def)+

lemma wfR2_relax_cost: "wfR2 (relax_cost cap)"
  by (simp add: relax_cost_def relax_fix_def push_cost_def up_iter_cost_def up_body_cost_def swap_cost_def
      wfR2_costmult)

subsection \<open>Settling a vertex\<close>

definition settle_prog :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> dimpl
                            \<Rightarrow> (dimpl, ecost) nrest" where
  "settle_prog st to sc pr u k s \<equiv> doN {
    ASSERT (u + 1 < max_snat 64);
    a \<leftarrow> mop_array_nth st u;
    u1 \<leftarrow> SPECc2 ''add'' (+) u 1;
    b \<leftarrow> mop_array_nth st u1;
    for_loop a b (\<lambda>e s. relax_prog to sc pr u k e s) s
  }"

definition settle_fix :: "(char list, nat) acost" where
  "settle_fix = cost ''load'' 2 + cost ''ofs_ptr'' 2 + cost ''add'' 1 + for_exit_cost"

definition settle_cost :: "nat \<Rightarrow> nat \<Rightarrow> (char list, nat) acost" where
  "settle_cost cap d = settle_fix + d *m (relax_cost cap + for_it_cost)"

lemma settle_prog_spec:
  assumes pre: "dpre n st to sc pr" and u: "u < n"
    and k: "0 \<le> k" "k \<le> int (n - 1) * (2 ^ 128 + 2) + 2 ^ 251"
    and len: "length lab = n" "length fin = n" "length hk = cap" "length hv = cap"
      "hn + deg st u \<le> cap" "cap < 2 ^ 62"
  shows "settle_prog st to sc pr u k (lab, fin, hk, hv, hn)
     \<le> SPECT (emb (\<lambda>(lab', fin', hk', hv', hn'). length hk' = cap \<and> length hv' = cap
                \<and> hn' \<le> hn + deg st u
                \<and> dabs (lab', fin', hk', hv', hn') = settle st to sc pr u k (dabs (lab, fin, hk, hv, hn)))
             (lift_acost (settle_cost cap (deg st u))))"
proof -
  have c: "csr n st to sc" using pre by (simp add: dpre_def)
  have cs: "length st = Suc n" "sorted st" "st ! n = length to" using c by (auto simp: csr_def)
  define a where "a = st ! u"
  define b where "b = st ! Suc u"
  have "st ! u \<le> st ! Suc u" "st ! Suc u \<le> st ! n"
    using cs(1,2) u by (intro sorted_nth_mono; simp)+
  then have ab: "a \<le> b" "b \<le> length to" using cs(3) by (simp_all add: a_def b_def)
  have degab: "deg st u = b - a" by (simp add: deg_def out_edges_def a_def b_def)
  have oe: "out_edges st u = [a..<b]" by (simp add: out_edges_def a_def b_def)
  have "Suc (length to) < 2 ^ 62" using pre by (simp add: dpre_def)
  then have m62: "length to < 2 ^ 62" by simp
  define s0 where "s0 = (lab, fin, hk, hv, hn)"
  define I where "I = (\<lambda>e s'. case s' of (lab', fin', hk', hv', hn') \<Rightarrow> length hk' = cap \<and> length hv' = cap
       \<and> hn' \<le> hn + (e - a) \<and> length lab' = n \<and> length fin' = n
       \<and> dabs s' = fold (relax_d to sc pr u k) [a..<e] (dabs s0))"
  have loop: "for_loop a b (\<lambda>e s. relax_prog to sc pr u k e s) s0
      \<le> SPECT (emb (I b) (lift_acost (sum_list (map (\<lambda>i. relax_cost cap + for_it_cost) [a..<b])
                                       + for_exit_cost)))"
  proof (rule for_loop_rule)
    show "a \<le> b" by (rule ab(1))
    show "b < max_snat 64" using ab(2) m62 by (simp add: max_snat_def)
    show "I a s0" using len by (simp add: I_def s0_def)
    show "wfR2 (relax_cost cap)" for i :: nat by (rule wfR2_relax_cost)
    fix e s' assume e: "a \<le> e" "e < b" and Is: "I e s'"
    obtain lab' fin' hk' hv' hn' where s': "s' = (lab', fin', hk', hv', hn')" by (cases s')
    have J: "length hk' = cap" "length hv' = cap" "hn' \<le> hn + (e - a)" "length lab' = n" "length fin' = n"
      "dabs s' = fold (relax_d to sc pr u k) [a..<e] (dabs s0)"
      using Is by (simp_all add: I_def s')
    have ee: "e \<in> set (out_edges st u)" using e by (simp add: oe)
    have room: "hn' < cap" using J(3) e len(5) degab by linarith
    note sp = relax_prog_spec[OF pre u ee k J(4) J(5) J(1) J(2) room len(6)]
    have post: "I (Suc e) r"
      if "case r of (lab'', fin'', hk'', hv'', hn'') \<Rightarrow> length hk'' = cap \<and> length hv'' = cap
            \<and> hn'' \<le> Suc hn' \<and> dabs (lab'', fin'', hk'', hv'', hn'') = relax_d to sc pr u k e (dabs (lab', fin', hk', hv', hn'))"
      for r
    proof -
      obtain lab'' fin'' hk'' hv'' hn'' where rr: "r = (lab'', fin'', hk'', hv'', hn'')" by (cases r)
      have r: "length hk'' = cap" "length hv'' = cap" "hn'' \<le> Suc hn'"
        "dabs (lab'', fin'', hk'', hv'', hn'') = relax_d to sc pr u k e (dabs (lab', fin', hk', hv', hn'))"
        using that by (simp_all add: rr)
      have f: "dabs (lab'', fin'', hk'', hv'', hn'') = fold (relax_d to sc pr u k) [a..<Suc e] (dabs s0)"
        using r(4) J(6) e by (simp add: s')
      have "length lab'' = n" "length fin'' = n"
        using arg_cong[OF r(4), of "\<lambda>s. length (fst s)"] arg_cong[OF r(4), of "\<lambda>s. length (fst (snd s))"]
          relax_d_lengths J(4,5) by (simp_all add: dabs_def)
      then show ?thesis using r(1-3) J(3) f e by (simp add: I_def rr)
    qed
    show "relax_prog to sc pr u k e s' \<le> SPECT (emb (I (Suc e)) (lift_acost (relax_cost cap)))"
      unfolding s' by (rule order.trans[OF sp SPECT_emb_mono[OF post]])
  qed
  have sl: "sum_list (map (\<lambda>i. relax_cost cap + for_it_cost) [a..<b]) = deg st u *m (relax_cost cap + for_it_cost)"
    by (simp add: sum_list_const_costmult degab)
  show ?thesis
    unfolding settle_prog_def mop_array_nth_def mop_list_get_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule gwp_use_spec[OF loop[unfolded a_def b_def s0_def Suc_eq_plus1]])
      subgoal for x
        apply (cases x)
        apply (rule emb_leI)
        subgoal using ab degab oe by (auto simp: I_def settle_def a_def b_def s0_def)
        apply (simp add: settle_cost_def settle_fix_def for_exit_cost_def sl[unfolded a_def b_def]
            lift_acost_propagate lift_acost_cost)
        apply sc_solve
        by (simp add: sym_cost_simps)
      done
    using u cs(1) pre by (simp_all add: dpre_def max_snat_def)
qed

subsection \<open>One iteration of the main loop\<close>

definition dbody :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dimpl \<Rightarrow> (dimpl, ecost) nrest" where
  "dbody st to sc pr \<equiv> \<lambda>(lab, fin, hk, hv, hn). doN {
    (hk, hv, hn, k, u) \<leftarrow> heap_pop hk hv hn;
    lu \<leftarrow> mop_array_nth lab u;
    eq \<leftarrow> SPECc2 ''icmp_eq'' (=) k lu;
    MIf eq (settle_prog st to sc pr u k (lab, fin, hk, hv, hn)) (RETURN (lab, fin, hk, hv, hn))
  }"

definition body_fix :: "(char list, nat) acost" where
  "body_fix = cost ''load'' 1 + cost ''ofs_ptr'' 1 + cost ''icmp_eq'' 1 + cost ''if'' 1"

definition dhn :: "dimpl \<Rightarrow> nat" where
  "dhn s = snd (snd (snd (snd s)))"

text \<open>The out-degree of the vertex a step settles, or 0 for a stale entry.\<close>

definition dsettles :: "nat list \<Rightarrow> dimpl \<Rightarrow> nat" where
  "dsettles st s = (case dabs s of (lab, fin, h) \<Rightarrow> case h ! 0 of (k, u) \<Rightarrow> if k = lab ! u then deg st u else 0)"

definition dbody_cost :: "nat \<Rightarrow> nat list \<Rightarrow> dimpl \<Rightarrow> (char list, nat) acost" where
  "dbody_cost cap st s = pop_cost cap + body_fix + settle_fix + dsettles st s *m (relax_cost cap + for_it_cost)"

definition dloop_inv :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> dimpl \<Rightarrow> bool" where
  "dloop_inv n st to sc pr cap s \<longleftrightarrow> (case s of (lab, fin, hk, hv, hn) \<Rightarrow> length hk = cap \<and> length hv = cap
     \<and> hn \<le> cap \<and> dinv n st to sc pr (dabs s) \<and> hn + usum n st (dabs s) \<le> cap)"

lemma dbody_spec:
  assumes pre: "dpre n st to sc pr" and cap: "cap = Suc (length to)"
    and I: "dloop_inv n st to sc pr cap s" and ne: "0 < dhn s"
  shows "dbody st to sc pr s
     \<le> SPECT (emb (\<lambda>s'. dloop_inv n st to sc pr cap s' \<and> dabs s' = dstep st to sc pr (dabs s)
                     \<and> dhn s' + 1 \<le> dhn s + dsettles st s
                     \<and> usum n st (dabs s') + dsettles st s \<le> usum n st (dabs s))
             (lift_acost (dbody_cost cap st s)))"
proof -
  obtain lab fin hk hv hn where s: "s = (lab, fin, hk, hv, hn)" by (cases s)
  define h where "h = hlist hk hv hn"
  have L: "length hk = cap" "length hv = cap" "hn \<le> cap" "dinv n st to sc pr (lab, fin, h)"
    "hn + usum n st (lab, fin, h) \<le> cap"
    using I by (simp_all add: dloop_inv_def s dabs_def h_def)
  note F = dinv_facts[OF L(4)]
  have hn0: "0 < hn" using ne by (simp add: dhn_def s)
  have hl: "length h = hn" using L by (simp add: h_def length_hlist)
  have hne: "h \<noteq> []" using hl hn0 by auto
  have c62: "cap < 2 ^ 62" using pre cap by (simp add: dpre_def)
  obtain k u where hk0: "h ! 0 = (k, u)" by (cases "h ! 0")
  have pp: "heap_pop hk hv hn
      \<le> SPECT (emb (\<lambda>(ks', vs', n', k', v'). length ks' = cap \<and> length vs' = cap \<and> n' = hn - 1
                     \<and> hlist ks' vs' n' = pop h \<and> (k', v') = h ! 0) (lift_acost (pop_cost cap)))"
    using heap_pop_spec[of hv hk hn] L hn0 c62 by (simp add: h_def)
  have mem: "(k, u) \<in> set h" using hne hk0 nth_mem[of 0 h] by auto
  have u: "u < n" using mem F(4) by auto
  have dstep_eq: "dstep st to sc pr (lab, fin, h)
      = (if k = lab ! u then settle st to sc pr u k (lab, fin, pop h) else (lab, fin, pop h))"
    by (simp add: dstep_def hk0)
  have ds: "dsettles st s = (if k = lab ! u then deg st u else 0)"
    by (simp add: dsettles_def s dabs_def h_def[symmetric] hk0)
  note dc = dstep_correct[OF pre L(4) hne, unfolded hk0 prod.case]
  have post: "dloop_inv n st to sc pr cap s' \<and> dabs s' = dstep st to sc pr (dabs s)
       \<and> dhn s' + 1 \<le> dhn s + dsettles st s \<and> usum n st (dabs s') + dsettles st s \<le> usum n st (dabs s)"
    if r: "dabs s' = dstep st to sc pr (lab, fin, h)" "dhn s' \<le> cap"
      "length (fst (snd (snd s'))) = cap" "length (fst (snd (snd (snd s')))) = cap" for s'
  proof -
    obtain lab' fin' hk' hv' hn' where s': "s' = (lab', fin', hk', hv', hn')" by (cases s')
    have hl': "length (hlist hk' hv' hn') = hn'" using r(2,3,4) by (simp add: s' dhn_def length_hlist)
    have d': "dabs s' = (lab', fin', hlist hk' hv' hn')" by (simp add: s' dabs_def)
    have eq: "dstep st to sc pr (lab, fin, h) = (lab', fin', hlist hk' hv' hn')" using r(1) d' by simp
    have "hn' + 1 \<le> hn + dsettles st s" "usum n st (dabs s') + dsettles st s \<le> usum n st (lab, fin, h)"
      using dc(2,3) hl' hl ds unfolding eq d' by simp_all
    moreover have "dinv n st to sc pr (dabs s')" using dc(1) r(1) by simp
    ultimately show ?thesis
      using r L(5) by (auto simp: dloop_inv_def s s' dhn_def dabs_def h_def)
  qed
  show ?thesis
    unfolding s dbody_def prod.case
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF pp])
    subgoal for x
      apply (cases x)
      apply (simp only: prod.case mop_array_nth_def mop_list_get_def SPECc2_def)
      apply (refine_vcg \<open>-\<close>)
      subgoal premises q for a b c d e aa ba
      proof -
        have kk: "aa = k" "ba = u" using q(3) hk0 by simp_all
        have P: "length a = cap" "length b = cap" "c = hn - 1" "hlist a b c = pop h" using q(1) by auto
        have ku: "k = lab ! u" using q(5) kk by simp
        note st0 = settle_start[OF L(4) hne hk0 ku]
        have "deg st u \<le> usum n st (lab, fin, h)" by (rule usum_ge[OF u st0(3)])
        then have room: "hn - 1 + deg st u \<le> cap" using L(5) hn0 by linarith
        note kb = settle_key_bound[OF pre L(4) hne hk0 ku]
        note sp = settle_prog_spec[OF pre u kb F(1,2) P(1,2) room c62]
        have ab: "dabs (lab, fin, a, b, hn - 1) = (lab, fin, pop h)" using P by (simp add: dabs_def)
        have dc': "dbody_cost cap st (lab, fin, hk, hv, hn) = pop_cost cap + body_fix + settle_cost cap (deg st u)"
          using ds ku by (simp add: s dbody_cost_def settle_cost_def add.assoc)
        show ?thesis
          unfolding kk
          apply (rule gwp_use_spec[OF sp])
          subgoal for y
          proof (cases y)
            case (fields lab' fin' hk' hv' hn')
            assume Q: "case y of (lab', fin', hk', hv', hn') \<Rightarrow> length hk' = cap \<and> length hv' = cap
                \<and> hn' \<le> hn - 1 + deg st u
                \<and> dabs (lab', fin', hk', hv', hn') = settle st to sc pr u k (dabs (lab, fin, a, b, hn - 1))"
            have Q': "length hk' = cap" "length hv' = cap" "hn' \<le> hn - 1 + deg st u"
              "dabs y = dstep st to sc pr (lab, fin, h)"
              using Q ab dstep_eq ku by (simp_all add: fields)
            have dh: "dhn y \<le> cap" using Q'(3) room by (simp add: fields dhn_def)
            have l3: "length (fst (snd (snd y))) = cap" "length (fst (snd (snd (snd y)))) = cap"
              using Q' by (simp_all add: fields)
            note pq = post[OF Q'(4) dh l3, unfolded s]
            show ?thesis
              apply (rule emb_leI)
              subgoal by (rule pq)
              unfolding dc'
              by (simp add: body_fix_def lift_acost_propagate lift_acost_cost sym_cost_simps)
          qed
          done
      qed
      subgoal premises q for a b c d e aa ba
      proof -
        have kk: "aa = k" "ba = u" using q(3) hk0 by simp_all
        have P: "length a = cap" "length b = cap" "c = hn - 1" "hlist a b c = pop h" using q(1) by auto
        have nku: "k \<noteq> lab ! u" using q(5) kk by simp
        have Q': "dabs (lab, fin, a, b, hn - 1) = dstep st to sc pr (lab, fin, h)"
          using P dstep_eq nku by (simp add: dabs_def)
        have dc': "dbody_cost cap st (lab, fin, hk, hv, hn) = (pop_cost cap + body_fix) + settle_fix"
          using ds nku by (simp add: s dbody_cost_def)
        show ?thesis
          apply (rule emb_leI)
          subgoal by (rule post[OF Q', unfolded s]) (use P L(3) in \<open>simp_all add: dhn_def\<close>)
          unfolding dc' lift_acost_propagate
          apply (rule acost_le_add_right)
          by (simp add: body_fix_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      qed
      using u F(1) by (simp add: hk0)
    done
qed

subsection \<open>The whole pass\<close>

text \<open>The potential: a pop for every heap entry, and for every edge of an unsettled vertex its
  relaxation and the pop of the entry it may push.\<close>

definition dloop_P :: "nat \<Rightarrow> (char list, nat) acost" where
  "dloop_P cap = cost ''icmp_slt'' 1 + pop_cost cap + body_fix + settle_fix + cost ''if'' 1 + cost ''call'' 1"

definition dloop_R :: "nat \<Rightarrow> (char list, nat) acost" where
  "dloop_R cap = relax_cost cap + for_it_cost"

definition dpot :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> dimpl \<Rightarrow> (char list, nat) acost" where
  "dpot n st cap s = dhn s *m dloop_P cap + usum n st (dabs s) *m (dloop_R cap + dloop_P cap)"

definition dloop_prog :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dimpl \<Rightarrow> (dimpl, ecost) nrest" where
  "dloop_prog st to sc pr s \<equiv>
     monadic_WHILEIT (\<lambda>_. True) (\<lambda>(lab, fin, hk, hv, hn). SPECc2 ''icmp_slt'' (<) 0 hn) (dbody st to sc pr) s"

lemma wfR2_pop_cost: "wfR2 (pop_cost cap)"
  by (simp add: pop_cost_def down_iter_cost_def down_body_cost_def swap_cost_def wfR2_costmult)

lemma dloop_spec:
  assumes pre: "dpre n st to sc pr" and cap: "cap = Suc (length to)" and I: "dloop_inv n st to sc pr cap s0"
  shows "dloop_prog st to sc pr s0
     \<le> SPECT (emb (\<lambda>s. dloop_inv n st to sc pr cap s \<and> dhn s = 0)
             (lift_acost (dpot n st cap s0 + (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1))))"
proof -
  have W: "dloop_prog st to sc pr s0
     \<le> SPECT (emb (\<lambda>s. dloop_inv n st to sc pr cap s \<and> \<not> 0 < dhn s)
             (lift_acost (dpot n st cap s0 + (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1))))"
    unfolding dloop_prog_def
  proof (rule while_rule[where B = "dbody_cost cap st"])
    show "dloop_inv n st to sc pr cap s0" by (rule I)
    show "wfR2 (dpot n st cap s)" for s
      by (simp add: dpot_def dloop_P_def dloop_R_def body_fix_def settle_fix_def for_exit_cost_def
          for_it_cost_def wfR2_costmult wfR2_pop_cost wfR2_relax_cost)
    show "(case s of (lab, fin, hk, hv, hn) \<Rightarrow> SPECc2 ''icmp_slt'' (<) 0 hn)
          \<le> SPECT [0 < dhn s \<mapsto> lift_acost (cost ''icmp_slt'' 1)]" for s
      by (cases s) (simp add: SPECc2_def dhn_def lift_acost_cost one_enat_def)
    fix s assume Is: "dloop_inv n st to sc pr cap s" and g: "0 < dhn s"
    note bs = dbody_spec[OF pre cap Is g]
    have eq: "cost ''icmp_slt'' 1 + dbody_cost cap st s + cost ''if'' 1 + cost ''call'' 1
        = dloop_P cap + dsettles st s *m dloop_R cap"
      by (simp add: dloop_P_def dbody_cost_def dloop_R_def add_ac)
    have post: "dloop_inv n st to sc pr cap s' \<and> dpot n st cap s'
        + (cost ''icmp_slt'' 1 + dbody_cost cap st s + cost ''if'' 1 + cost ''call'' 1) \<le> dpot n st cap s"
      if "dloop_inv n st to sc pr cap s' \<and> dabs s' = dstep st to sc pr (dabs s)
          \<and> dhn s' + 1 \<le> dhn s + dsettles st s \<and> usum n st (dabs s') + dsettles st s \<le> usum n st (dabs s)"
      for s'
    proof -
      have a: "dhn s' + 1 \<le> dhn s + dsettles st s" "usum n st (dabs s') + dsettles st s \<le> usum n st (dabs s)"
        "dloop_inv n st to sc pr cap s'" using that by auto
      have "dpot n st cap s' + (cost ''icmp_slt'' 1 + dbody_cost cap st s + cost ''if'' 1 + cost ''call'' 1)
          \<le> dpot n st cap s"
        unfolding eq dpot_def using potential_step[OF a(1,2), of "dloop_P cap" "dloop_R cap"]
        by (simp only: add.assoc)
      then show ?thesis using a(3) by simp
    qed
    show "dbody st to sc pr s \<le> SPECT (emb (\<lambda>s'. dloop_inv n st to sc pr cap s' \<and> dpot n st cap s'
        + (cost ''icmp_slt'' 1 + dbody_cost cap st s + cost ''if'' 1 + cost ''call'' 1) \<le> dpot n st cap s)
        (lift_acost (dbody_cost cap st s)))"
      by (rule order.trans[OF bs SPECT_emb_mono[OF post]])
  qed
  then show ?thesis by simp
qed

definition dijkstra_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list
                              \<Rightarrow> (int list \<times> bool list, ecost) nrest" where
  "dijkstra_prog n st to sc pr \<equiv> doN {
    m \<leftarrow> mop_array_nth st n;
    ASSERT (m + 1 < max_snat 64);
    cap \<leftarrow> SPECc2 ''add'' (+) m 1;
    lab \<leftarrow> mop_array_new key_assn 0 n;
    fin \<leftarrow> mop_array_new bool1_assn False n;
    fin \<leftarrow> mop_array_upd fin 0 True;
    hk \<leftarrow> mop_array_new key_assn 0 cap;
    hv \<leftarrow> mop_array_new vid_assn 0 cap;
    (hk, hv, hn) \<leftarrow> heap_push hk hv 0 0 0;
    (lab, fin, hk, hv, hn) \<leftarrow> dloop_prog st to sc pr (lab, fin, hk, hv, hn);
    RETURN (lab, fin)
  }"

definition dijkstra_cost :: "nat \<Rightarrow> nat \<Rightarrow> (char list, nat) acost" where
  "dijkstra_cost n m = cost'_narray_new n + cost'_narray_new n + cost'_narray_new (Suc m)
     + cost'_narray_new (Suc m) + cost ''load'' 1 + cost ''ofs_ptr'' 2 + cost ''add'' 1 + cost ''store'' 1
     + cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1
     + push_cost (Suc m) + dloop_P (Suc m) + m *m (dloop_R (Suc m) + dloop_P (Suc m))"

theorem dijkstra_prog_spec:
  assumes pre: "dpre n st to sc pr"
  shows "dijkstra_prog n st to sc pr
           \<le> SPECT (emb (\<lambda>(lab, fin). dinv n st to sc pr (lab, fin, []))
                         (lift_acost (dijkstra_cost n (length to))))"
proof -
  have c: "csr n st to sc" and n: "0 < n" and m62: "Suc (length to) < 2 ^ 62"
    using pre by (simp_all add: dpre_def)
  have cs: "length st = Suc n" "st ! n = length to" using c by (auto simp: csr_def)
  define cap where "cap = Suc (length to)"
  have ps: "heap_push (replicate cap 0) (replicate cap 0) 0 0 0
      \<le> SPECT (emb (\<lambda>(ks', vs', n'). length ks' = cap \<and> length vs' = cap \<and> n' = 1
                     \<and> hlist ks' vs' n' = [(0, 0)]) (lift_acost (push_cost cap)))"
  proof -
    have "sift_up [(0, 0)] 0 = [(0, 0)]" by (subst sift_up.simps) simp
    then show ?thesis using heap_push_spec[of "replicate cap 0" "replicate cap (0::int)" 0 0 0] m62
      by (simp add: cap_def hlist_def push_def)
  qed
  have lp: "dloop_prog st to sc pr (replicate n 0, (replicate n False)[0 := True], hk, hv, 1)
      \<le> SPECT (emb (\<lambda>s. dloop_inv n st to sc pr cap s \<and> dhn s = 0)
              (lift_acost (dloop_P cap + length to *m (dloop_R cap + dloop_P cap)
                           + (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1))))"
    if "length hk = cap" "length hv = cap" "hlist hk hv 1 = [(0, 0)]" for hk hv
  proof -
    have d0: "dabs (replicate n 0, (replicate n False)[0 := True], hk, hv, 1) = dstate0 n"
      using that by (simp add: dabs_def dstate0_def)
    have I0: "dloop_inv n st to sc pr cap (replicate n 0, (replicate n False)[0 := True], hk, hv, 1)"
      using that dinv_init[OF pre] usum_init[OF pre] d0 by (simp add: dloop_inv_def cap_def)
    have "dpot n st cap (replicate n 0, (replicate n False)[0 := True], hk, hv, 1)
        = dloop_P cap + length to *m (dloop_R cap + dloop_P cap)"
      using usum_init[OF pre] d0 by (simp add: dpot_def dhn_def)
    then show ?thesis using dloop_spec[OF pre cap_def I0] by simp
  qed
  show ?thesis
    unfolding dijkstra_prog_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def
      mop_array_new_def mop_list_init_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      unfolding cs(2) Suc_eq_plus1[symmetric] cap_def[symmetric]
      apply (rule gwp_use_spec[OF ps])
      subgoal for y
      proof (cases y)
        case (fields hk hv hn)
        assume "case y of (ks', vs', n') \<Rightarrow> length ks' = cap \<and> length vs' = cap \<and> n' = 1
            \<and> hlist ks' vs' n' = [(0, 0)]"
        then have H: "length hk = cap" "length hv = cap" "hn = 1" "hlist hk hv 1 = [(0, 0)]"
          by (auto simp: fields)
        show ?thesis
          unfolding fields prod.case H(3)
          apply (rule gwp_bindT_I)
          apply (rule gwp_use_spec[OF lp[OF H(1,2,4)]])
          subgoal for z
          proof (cases z)
            case (fields lab fin hk' hv' hn')
            assume "dloop_inv n st to sc pr cap z \<and> dhn z = 0"
            then have "dinv n st to sc pr (lab, fin, [])"
              by (auto simp: fields dloop_inv_def dhn_def dabs_def hlist_def)
            then show ?thesis
              unfolding fields prod.case
              apply (refine_vcg \<open>-\<close>)
              apply (rule emb_leI)
              apply simp
              by (simp add: dijkstra_cost_def cap_def lift_acost_propagate lift_acost_cost sym_cost_simps)
          qed
          done
      qed
      done
    using n cs m62 by (simp_all add: max_snat_def)
qed

text \<open>The pass in terms of \<open>SSSP_Spec\<close>: under the reduced lengths, the flags mark exactly the
  reachable vertices and the labels are their distances from vertex 0.\<close>

corollary dijkstra_correct:
  assumes pre: "dpre n st to sc pr"
  shows "dijkstra_prog n st to sc pr
           \<le> SPECT (emb (\<lambda>(lab, fin). length lab = n \<and> length fin = n
                \<and> (\<forall>v<n. (fin ! v \<longleftrightarrow> reachable (rarcs n st to sc pr) 0 v)
                       \<and> (fin ! v \<longrightarrow> is_shortest_distance (rarcs n st to sc pr) 0 v (lab ! v))))
             (lift_acost (dijkstra_cost n (length to))))"
proof (rule order.trans[OF dijkstra_prog_spec[OF pre] SPECT_emb_mono], clarify)
  fix lab fin assume I: "dinv n st to sc pr (lab, fin, [])"
  show "length lab = n \<and> length fin = n
      \<and> (\<forall>v<n. (fin ! v \<longleftrightarrow> reachable (rarcs n st to sc pr) 0 v)
             \<and> (fin ! v \<longrightarrow> is_shortest_distance (rarcs n st to sc pr) 0 v (lab ! v)))"
    using dinv_facts(1,2)[OF I] dijkstra_final[OF pre I] by blast
qed

subsection \<open>Refinement to LLVM\<close>

sepref_register heap_push heap_pop

sepref_def dijkstra_impl is "uncurry4 dijkstra_prog"
  :: "vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k
      *\<^sub>a (array_assn key_assn)\<^sup>k *\<^sub>a (array_assn key_assn)\<^sup>k
      \<rightarrow>\<^sub>a array_assn key_assn \<times>\<^sub>a array_assn bool1_assn"
  unfolding dijkstra_prog_def dloop_prog_def dbody_def settle_prog_def relax_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)")
  apply (annot_sint_const "TYPE(256)")
  by sepref_solver

text \<open>The heap operations are inlined. No C header: the arrays hold 256-bit integers, which the
  header generator cannot declare.\<close>

declare heap_push_impl_def [llvm_inline] heap_pop_impl_def [llvm_inline]

export_llvm dijkstra_impl file "../generated/mikan_dijkstra.ll"

abbreviation "dijkstra_input n st to sc pr ni sti toi sci pri \<equiv>
    vid_assn n ni ** array_assn vid_assn st sti ** array_assn vid_assn to toi
    ** array_assn key_assn sc sci ** array_assn key_assn pr pri"

abbreviation "dijkstra_post n st to sc pr \<equiv> \<lambda>(lab, fin).
    length lab = n \<and> length fin = n \<and> (\<forall>v<n.
    (fin ! v \<longleftrightarrow> reachable (rarcs n st to sc pr) 0 v) \<and>
    (fin ! v \<longrightarrow> is_shortest_distance (rarcs n st to sc pr) 0 v (lab ! v)))"

theorem dijkstra_impl_correct:
  assumes pre: "dpre n st to sc pr"
  shows "llvm_htriple
    ($lift_acost (dijkstra_cost n (length to)) ** dijkstra_input n st to sc pr ni sti toi sci pri)
    (dijkstra_impl ni sti toi sci pri)
    (\<lambda>r. (EXS res. \<up>(dijkstra_post n st to sc pr res) **
                  (array_assn key_assn \<times>\<^sub>a array_assn bool1_assn) res r)
              ** dijkstra_input n st to sc pr ni sti toi sci pri)"
  by (rule llvm_costed_refinement[OF dijkstra_impl.refine[to_hnr, unfolded APP_def hn_ctxt_def]
         dijkstra_correct[OF pre]])

end
