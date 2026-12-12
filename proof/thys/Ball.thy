section \<open>The ball search\<close>
theory Ball
  imports Dijkstra "Mikan_Math.Split_Model"
begin

text \<open>
  \<open>Ball_Model\<close> in NREST, on 64-bit labels and keys. Admissibility is computed from the region
  marks \<open>mem\<close> (equal to \<open>rid\<close>) and the banned marks \<open>ban\<close> (different from \<open>ex\<close>). The heap and
  the points live in arrays of capacity \<open>budget + 1\<close>, so that each heap operation costs the
  logarithm of the budget.
\<close>

type_synonym brel = "int list \<times> nat list \<times> int list \<times> nat list \<times> nat"

definition rabs :: "brel \<Rightarrow> int list \<times> nat list \<times> helem list" where
  "rabs = (\<lambda>(lab, seen, hk, hv, hn). (lab, seen, hlist hk hv hn))"

lemma sints_64: "- (2 ^ 63) < x \<Longrightarrow> x < 2 ^ 63 \<Longrightarrow> x \<in> sints 64"
  by (auto simp: min_sint_def max_sint_def)

lemma p63: "(2::int) ^ 63 = 2 * 2 ^ 62" by simp

type_synonym bimpl = "int list \<times> nat list \<times> int list \<times> nat list \<times> nat \<times> int list \<times> nat list \<times> nat \<times> nat \<times> bool \<times> int"

locale ball_arrays =
  fixes st to eid :: "nat list" and cst :: "int list" and mass :: "nat list"
    and cap :: int and t :: nat
begin

definition brelax_prog :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> brel \<Rightarrow> (brel, ecost) nrest" where
  "brelax_prog mem rid ban ex k e \<equiv> \<lambda>(lab, seen, hk, hv, hn). doN {
    u \<leftarrow> mop_array_nth to e;
    mu \<leftarrow> mop_array_nth mem u;
    inr \<leftarrow> SPECc2 ''icmp_eq'' (=) mu rid;
    MIf inr (doN {
      bu \<leftarrow> mop_array_nth ban u;
      bnd \<leftarrow> SPECc2 ''icmp_eq'' (=) bu ex;
      MIf bnd (RETURN (lab, seen, hk, hv, hn)) (doN {
        i \<leftarrow> mop_array_nth eid e;
        ci \<leftarrow> mop_array_nth cst i;
        pos \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 ci;
        l \<leftarrow> MIf pos (RETURN ci) (RETURN 0);
        ASSERT (k + l \<in> sints 64);
        nk \<leftarrow> SPECc2 ''add'' (+) k l;
        le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) nk cap;
        MIf le (doN {
          su \<leftarrow> mop_array_nth seen u;
          old \<leftarrow> SPECc2 ''icmp_eq'' (=) su t;
          lu \<leftarrow> mop_array_nth lab u;
          better \<leftarrow> SPECc2 ''icmp_slt'' (<) nk lu;
          nold \<leftarrow> SPECc1 ''add'' Not old;
          upd \<leftarrow> SPECc2 ''or'' (\<or>) nold better;
          MIf upd (doN {
            lab \<leftarrow> mop_array_upd lab u nk;
            seen \<leftarrow> mop_array_upd seen u t;
            (hk, hv, hn) \<leftarrow> heap_push hk hv hn nk u;
            RETURN (lab, seen, hk, hv, hn)
          }) (RETURN (lab, seen, hk, hv, hn))
        }) (RETURN (lab, seen, hk, hv, hn))
      })
    }) (RETURN (lab, seen, hk, hv, hn))
  }"

definition bsettle_prog :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> brel \<Rightarrow> (brel, ecost) nrest" where
  "bsettle_prog mem rid ban ex v k s \<equiv> doN {
    ASSERT (v + 1 < max_snat 64);
    a \<leftarrow> mop_array_nth st v;
    v1 \<leftarrow> SPECc2 ''add'' (+) v 1;
    b \<leftarrow> mop_array_nth st v1;
    for_loop a b (\<lambda>e s. brelax_prog mem rid ban ex k e s) s
  }"

definition bhn :: "bimpl \<Rightarrow> nat" where "bhn = (\<lambda>(lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik). hn)"
definition bbud :: "bimpl \<Rightarrow> nat" where "bbud = (\<lambda>(lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik). bud)"

definition bbody :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bimpl \<Rightarrow> (bimpl, ecost) nrest" where
  "bbody mem rid ban ex \<equiv> \<lambda>(lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik). doN {
    (hk, hv, hn, k, v) \<leftarrow> heap_pop hk hv hn;
    lv \<leftarrow> mop_array_nth lab v;
    eq \<leftarrow> SPECc2 ''icmp_eq'' (=) k lv;
    MIf eq (doN {
      mv \<leftarrow> mop_array_nth mass v;
      lt \<leftarrow> SPECc2 ''icmp_slt'' (<) bud mv;
      MIf lt (RETURN (lab, seen, hk, hv, hn, pk, pv, pn, bud, True, k)) (doN {
        bud \<leftarrow> SPECc2 ''sub'' (-) bud mv;
        pk \<leftarrow> mop_array_upd pk pn k;
        pv \<leftarrow> mop_array_upd pv pn v;
        ASSERT (pn + 1 < max_snat 64);
        pn \<leftarrow> SPECc2 ''add'' (+) pn 1;
        (lab, seen, hk, hv, hn) \<leftarrow> bsettle_prog mem rid ban ex v k (lab, seen, hk, hv, hn);
        RETURN (lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik)
      })
    }) (RETURN (lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik))
  }"

definition bstopped :: "bimpl \<Rightarrow> bool" where
  "bstopped = (\<lambda>(lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik). stop)"

definition bcond :: "bimpl \<Rightarrow> (bool, ecost) nrest" where
  "bcond s = doN {
     ne \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 (bhn s);
     go \<leftarrow> SPECc1 ''add'' Not (bstopped s);
     SPECc2 ''and'' (\<and>) ne go
   }"

definition bloop_prog where
  "bloop_prog mem rid ban ex = monadic_WHILEIT (\<lambda>_. True) bcond (bbody mem rid ban ex)"

definition ball_prog where
  "ball_prog mem rid ban ex c b lab seen = doN {
     ASSERT (b + 1 < max_snat 64);
     hc \<leftarrow> SPECc2 ''add'' (+) b 1;
     hk \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 hc;
     hv \<leftarrow> mop_array_new vid_assn 0 hc;
     pk \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 hc;
     pv \<leftarrow> mop_array_new vid_assn 0 hc;
     hv \<leftarrow> mop_array_upd hv 0 c;
     lab \<leftarrow> mop_array_upd lab c 0;
     seen \<leftarrow> mop_array_upd seen c t;
     (lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik) \<leftarrow>
       bloop_prog mem rid ban ex (lab, seen, hk, hv, 1, pk, pv, 0, b, False, 0);
     RETURN (lab, seen, pk, pv, pn, stop, ik)
   }"

end


sublocale bsearch < ball_arrays st to eid cst mass cap t .

context bsearch
begin

subsection \<open>Relaxing one edge\<close>

definition brelax_fix :: "(char list, nat) acost" where
  "brelax_fix = cost ''load'' 7 + cost ''ofs_ptr'' 9 + cost ''icmp_eq'' 3 + cost ''icmp_slt'' 2
     + cost ''icmp_sle'' 1 + cost ''add'' 2 + cost ''or'' 1 + cost ''if'' 5 + cost ''store'' 2"

definition brelax_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "brelax_cost hc = brelax_fix + push_cost hc"

text \<open>The admissibility test and the bounds the arithmetic needs.\<close>

definition okm :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool" where
  "okm mem rid ban ex \<longleftrightarrow> length mem = N \<and> length ban = N \<and> (\<forall>u<N. ok u \<longleftrightarrow> mem ! u = rid \<and> ban ! u \<noteq> ex)"

definition cbound :: bool where
  "cbound \<longleftrightarrow> cap < 2 ^ 62 \<and> (\<forall>i<length cst. \<bar>cst ! i\<bar> < 2 ^ 62)"

lemma brelax_prog_spec:
  assumes om: "okm mem rid ban ex" and cb: "cbound"
    and u: "v < N" and e: "e \<in> set (out_edges st v)" and k: "0 \<le> k" "k \<le> cap"
    and len: "length lab = N" "length seen = N" "length hk = hc" "length hv = hc" "hn < hc" "hc < 2 ^ 62"
  shows "brelax_prog mem rid ban ex k e (lab, seen, hk, hv, hn)
     \<le> SPECT (emb (\<lambda>(lab', seen', hk', hv', hn'). length hk' = hc \<and> length hv' = hc \<and> hn' \<le> Suc hn
                \<and> length lab' = N \<and> length seen' = N
                \<and> rabs (lab', seen', hk', hv', hn') = brelax k e (rabs (lab, seen, hk, hv, hn)))
             (lift_acost (brelax_cost hc)))"
proof -
  have el: "e < length to" by (rule out_edge_bound[OF u e])
  have ut: "to ! e < N" "eid ! e < length cst" using heads[OF el] by auto
  have om': "length mem = N" "length ban = N" "ok (to ! e) \<longleftrightarrow> mem ! (to ! e) = rid \<and> ban ! (to ! e) \<noteq> ex"
    using om ut(1) by (auto simp: okm_def)
  have cb': "cap < 2 ^ 62" "\<bar>cst ! (eid ! e)\<bar> < 2 ^ 62" using cb ut(2) by (auto simp: cbound_def)
  have c1: "cst ! (eid ! e) < 2 ^ 62" "- (2 ^ 62) < cst ! (eid ! e)" using cb'(2) by (simp_all only: abs_less_iff) auto
  have ar1: "k + cst ! (eid ! e) \<in> sints 64" using cb'(1) c1 k p63 by (intro sints_64) linarith+
  have ar2: "k + 0 \<in> sints 64" using cb'(1) k p63 by (intro sints_64) linarith+
  have hl: "length (hlist hk hv hn) = hn" using len by (simp add: length_hlist)
  have ps: "heap_push hk hv hn x y
      \<le> SPECT (emb (\<lambda>(ks', vs', n'). length ks' = length hk \<and> length vs' = length hk \<and> n' = Suc hn
                     \<and> hlist ks' vs' n' = push (hlist hk hv hn) (x, y)) (lift_acost (push_cost hc)))"
    for x y using heap_push_spec[of hv hk hn x y] len by simp
  have bl: "blen e = max 0 (cst ! (eid ! e))" by (simp add: blen_def)
  show ?thesis
    unfolding brelax_prog_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def
      SPECc1_def SPECc2_def prod.case
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (all \<open>(solves \<open>use el ut len om' ar1 ar2 csr in simp\<close>)?\<close>)
    apply (all \<open>(rule gwp_use_spec[OF ps], simp only: split_paired_all prod.case, refine_vcg \<open>-\<close>)?\<close>)
    apply (all \<open>rule emb_leI\<close>)
    apply (all \<open>(solves \<open>use om' ut len hl in \<open>auto simp: rabs_def brelax_def Let_def bl\<close>\<close>)?\<close>)
    apply (all \<open>simp add: brelax_cost_def brelax_fix_def lift_acost_propagate lift_acost_cost\<close>)
    apply (all \<open>(solves \<open>sc_solve, simp add: sym_cost_simps\<close>)
      | (rule acost_le_add_right, sc_solve, simp add: one_enat_def numeral_eq_enat)\<close>)
    done
qed

lemma brelax_lengths:
  "length (fst (brelax k e s)) = length (fst s)" "length (fst (snd (brelax k e s))) = length (fst (snd s))"
  by (cases s; simp add: brelax_def Let_def)+

lemma wfR2_brelax_cost: "wfR2 (brelax_cost hc)"
  by (simp add: brelax_cost_def brelax_fix_def push_cost_def up_iter_cost_def up_body_cost_def swap_cost_def
      wfR2_costmult)

subsection \<open>Settling a vertex\<close>

definition bsettle_cost :: "nat \<Rightarrow> nat \<Rightarrow> (char list, nat) acost" where
  "bsettle_cost hc d = settle_fix + d *m (brelax_cost hc + for_it_cost)"

lemma bsettle_prog_spec:
  assumes om: "okm mem rid ban ex" and cb: "cbound" and v: "v < N" and k: "0 \<le> k" "k \<le> cap"
    and len: "length lab = N" "length seen = N" "length hk = hc" "length hv = hc"
      "hn + deg st v \<le> hc" "hc < 2 ^ 62" and n62: "length to < 2 ^ 62" "N < 2 ^ 62"
  shows "bsettle_prog mem rid ban ex v k (lab, seen, hk, hv, hn)
     \<le> SPECT (emb (\<lambda>(lab', seen', hk', hv', hn'). length hk' = hc \<and> length hv' = hc
                \<and> hn' \<le> hn + deg st v \<and> length lab' = N \<and> length seen' = N
                \<and> rabs (lab', seen', hk', hv', hn') = fold (brelax k) (out_edges st v) (rabs (lab, seen, hk, hv, hn)))
             (lift_acost (bsettle_cost hc (deg st v))))"
proof -
  define a where "a = st ! v"
  define b where "b = st ! Suc v"
  have "st ! v \<le> st ! Suc v" "st ! Suc v \<le> st ! N"
    using csr(1,2) v by (intro sorted_nth_mono; simp)+
  then have ab: "a \<le> b" "b \<le> length to" using csr(3) by (simp_all add: a_def b_def)
  have degab: "deg st v = b - a" by (simp add: deg_def out_edges_def a_def b_def)
  have oe: "out_edges st v = [a..<b]" by (simp add: out_edges_def a_def b_def)
  define s0 where "s0 = (lab, seen, hk, hv, hn)"
  define I where "I = (\<lambda>e s'. case s' of (lab', seen', hk', hv', hn') \<Rightarrow> length hk' = hc \<and> length hv' = hc
       \<and> hn' \<le> hn + (e - a) \<and> length lab' = N \<and> length seen' = N
       \<and> rabs s' = fold (brelax k) [a..<e] (rabs s0))"
  have loop: "for_loop a b (\<lambda>e s. brelax_prog mem rid ban ex k e s) s0
      \<le> SPECT (emb (I b) (lift_acost (sum_list (map (\<lambda>i. brelax_cost hc + for_it_cost) [a..<b])
                                       + for_exit_cost)))"
  proof (rule for_loop_rule)
    show "a \<le> b" by (rule ab(1))
    show "b < max_snat 64" using ab(2) n62(1) by (simp add: max_snat_def)
    show "I a s0" using len by (simp add: I_def s0_def)
    show "wfR2 (brelax_cost hc)" for i :: nat by (rule wfR2_brelax_cost)
    fix e s' assume e: "a \<le> e" "e < b" and Is: "I e s'"
    obtain lab' seen' hk' hv' hn' where s': "s' = (lab', seen', hk', hv', hn')" by (cases s')
    have J: "length hk' = hc" "length hv' = hc" "hn' \<le> hn + (e - a)" "length lab' = N" "length seen' = N"
      "rabs s' = fold (brelax k) [a..<e] (rabs s0)"
      using Is by (simp_all add: I_def s')
    have ee: "e \<in> set (out_edges st v)" using e by (simp add: oe)
    have room: "hn' < hc" using J(3) e len(5) degab by linarith
    note sp = brelax_prog_spec[OF om cb v ee k J(4) J(5) J(1) J(2) room len(6)]
    have post: "I (Suc e) r"
      if "case r of (lab'', seen'', hk'', hv'', hn'') \<Rightarrow> length hk'' = hc \<and> length hv'' = hc
            \<and> hn'' \<le> Suc hn' \<and> length lab'' = N \<and> length seen'' = N
            \<and> rabs (lab'', seen'', hk'', hv'', hn'') = brelax k e (rabs (lab', seen', hk', hv', hn'))"
      for r
    proof -
      obtain lab'' seen'' hk'' hv'' hn'' where rr: "r = (lab'', seen'', hk'', hv'', hn'')" by (cases r)
      have r: "length hk'' = hc" "length hv'' = hc" "hn'' \<le> Suc hn'" "length lab'' = N" "length seen'' = N"
        "rabs (lab'', seen'', hk'', hv'', hn'') = brelax k e (rabs (lab', seen', hk', hv', hn'))"
        using that by (simp_all add: rr)
      have f: "rabs (lab'', seen'', hk'', hv'', hn'') = fold (brelax k) [a..<Suc e] (rabs s0)"
        using r(6) J(6) e by (simp add: s')
      then show ?thesis using r(1-5) J(3) e by (simp add: I_def rr)
    qed
    show "brelax_prog mem rid ban ex k e s' \<le> SPECT (emb (I (Suc e)) (lift_acost (brelax_cost hc)))"
      unfolding s' by (rule order.trans[OF sp SPECT_emb_mono[OF post]])
  qed
  have sl: "sum_list (map (\<lambda>i. brelax_cost hc + for_it_cost) [a..<b]) = deg st v *m (brelax_cost hc + for_it_cost)"
    by (simp add: sum_list_const_costmult degab)
  show ?thesis
    unfolding bsettle_prog_def mop_array_nth_def mop_list_get_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule gwp_use_spec[OF loop[unfolded a_def b_def s0_def Suc_eq_plus1]])
      subgoal for x
        apply (cases x)
        apply (rule emb_leI)
        subgoal using ab degab oe by (auto simp: I_def a_def b_def s0_def)
        apply (simp add: bsettle_cost_def settle_fix_def for_exit_cost_def sl[unfolded a_def b_def]
            lift_acost_propagate lift_acost_cost)
        apply sc_solve
        by (simp add: sym_cost_simps)
      done
    using v csr(1) n62 by (simp_all add: max_snat_def)
qed

subsection \<open>One step of the search\<close>

definition babs :: "bimpl \<Rightarrow> bstate" where
  "babs = (\<lambda>(lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik).
     (lab, seen, hlist hk hv hn, hlist pk pv pn, bud, if stop then Some ik else None))"

definition bbody_fix :: "(char list, nat) acost" where
  "bbody_fix = cost ''load'' 2 + cost ''ofs_ptr'' 4 + cost ''icmp_eq'' 1 + cost ''icmp_slt'' 1
     + cost ''sub'' 1 + cost ''add'' 1 + cost ''store'' 2 + cost ''if'' 2"

text \<open>The out-degree of the vertex a step settles, or 0.\<close>

definition bdset :: "bimpl \<Rightarrow> nat" where
  "bdset s = (case babs s of (lab, seen, h, pts, bud, inc) \<Rightarrow> case h ! 0 of (k, v) \<Rightarrow>
     if k = lab ! v \<and> mass ! v \<le> bud then deg st v else 0)"

definition bbody_cost :: "nat \<Rightarrow> bimpl \<Rightarrow> (char list, nat) acost" where
  "bbody_cost hc s = pop_cost hc + bbody_fix + bsettle_cost hc (bdset s)"

definition bl_inv :: "nat \<Rightarrow> nat \<Rightarrow> bstate \<Rightarrow> bimpl \<Rightarrow> bool" where
  "bl_inv b0 hc s0 s \<longleftrightarrow> (case s of (lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik) \<Rightarrow>
     length hk = hc \<and> length hv = hc \<and> length pk = hc \<and> length pv = hc \<and> hn \<le> hc
     \<and> hn + bud \<le> b0 + 1 \<and> pn + bud \<le> b0 \<and> length lab = N \<and> length seen = N
     \<and> (\<not> stop \<longrightarrow> binv b0 (babs s)) \<and> brun (babs s) = brun s0)"

definition sizes :: bool where
  "sizes \<longleftrightarrow> N < 2 ^ 62 \<and> length to < 2 ^ 62 \<and> length mass = N \<and> (\<forall>v<N. deg st v < mass ! v)"

lemma brun_step: "\<not> bdone s \<Longrightarrow> brun (bstep s) = brun s"
  unfolding brun_def by (subst (2) while_option_unfold) simp

lemma key_nonneg:
  assumes "binv b0 (lab, seen, h, pts, bud, None)" "(k, v) \<in> set h" "k = lab ! v"
  shows "0 \<le> k"
proof -
  note F = binv_facts[OF assms(1)]
  have "v < N" "seen ! v = t" using F(5) assms(2) by auto
  then obtain p where p: "is_arc_walk A c p v" "walk_weight p = lab ! v" using F(6) by blast
  have "0 \<le> walk_weight p" by (rule A_walk_nonneg[OF p(1)])
  then show ?thesis using p(2) assms(3) by simp
qed

lemma ecost_mid_mono: "(y :: ecost) \<le> z \<Longrightarrow> x + y + w \<le> x + z + w"
  by (cases x; cases y; cases z; cases w) (auto simp: less_eq_acost_def plus_acost_alt intro: add_mono)

lemma ecost_left_mono: "(y :: ecost) \<le> z \<Longrightarrow> x + y \<le> x + z"
  by (cases x; cases y; cases z) (auto simp: less_eq_acost_def plus_acost_alt intro: add_mono)

lemma bbody_spec:
  assumes om: "okm mem rid ban ex" and cb: cbound and sz: sizes and hc: "hc = Suc b0" "hc < 2 ^ 62"
    and I: "bl_inv b0 hc s0 s" and nd: "\<not> bdone (babs s)"
  shows "bbody mem rid ban ex s
     \<le> SPECT (emb (\<lambda>s'. bl_inv b0 hc s0 s' \<and> bhn s' + 1 \<le> bhn s + bdset s \<and> bbud s' + bdset s \<le> bbud s)
             (lift_acost (bbody_cost hc s)))"
proof -
  obtain lab seen hk hv hn pk pv pn bud stop ik where s: "s = (lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik)"
    apply (cases s)
    subgoal for a b c d e f g by (cases g) blast
    done
  define h where "h = hlist hk hv hn"
  define pts where "pts = hlist pk pv pn"
  have L: "length hk = hc" "length hv = hc" "length pk = hc" "length pv = hc" "hn \<le> hc"
    "hn + bud \<le> b0 + 1" "pn + bud \<le> b0" "length lab = N" "length seen = N"
    "\<not> stop \<longrightarrow> binv b0 (babs s)" "brun (babs s) = brun s0"
    using I by (simp_all add: bl_inv_def s)
  have hl: "length h = hn" using L by (simp add: h_def length_hlist)
  have nd': "h \<noteq> []" "\<not> stop" using nd by (auto simp: bdone_def babs_def s h_def[symmetric] split: if_splits)
  have bs: "babs s = (lab, seen, h, pts, bud, None)" using nd'(2) by (simp add: babs_def s h_def pts_def)
  have B: "binv b0 (lab, seen, h, pts, bud, None)" using L(10) nd'(2) bs by simp
  note F = binv_facts[OF B]
  have hn0: "0 < hn" using hl nd'(1) by auto
  obtain k v where hk0: "h ! 0 = (k, v)" by (cases "h ! 0")
  have pp: "heap_pop hk hv hn
      \<le> SPECT (emb (\<lambda>(ks', vs', n', k', v'). length ks' = hc \<and> length vs' = hc \<and> n' = hn - 1
                     \<and> hlist ks' vs' n' = pop h \<and> (k', v') = h ! 0) (lift_acost (pop_cost hc)))"
    using heap_pop_spec[of hv hk hn] L hn0 hc by (simp add: h_def)
  have mem: "(k, v) \<in> set h" using nd'(1) hk0 nth_mem[of 0 h] by auto
  have vN: "v < N" "k \<le> cap" using mem F(5) by auto
  have ml: "length mass = N" "deg st v < mass ! v" "N < 2 ^ 62" "length to < 2 ^ 62"
    using sz vN by (auto simp: sizes_def)
  have ds: "bdset s = (if k = lab ! v \<and> mass ! v \<le> bud then deg st v else 0)"
    by (simp add: bdset_def bs hk0)
  have bd: "\<not> bdone (lab, seen, h, pts, bud, None)" using nd bs by simp
  have pnb: "pn < hc" "pn + 1 < max_snat 64" if "mass ! v \<le> bud"
    using that L(7) ml(2) hc by (simp_all add: max_snat_def)
  have head: "ba = v" if "h ! 0 = (aa, ba)" for aa ba using that hk0 by simp
  show ?thesis
    unfolding s bbody_def prod.case
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF pp])
    subgoal for x
      apply (cases x)
      apply (simp only: prod.case mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def SPECc2_def)
      apply (refine_vcg \<open>-\<close>)
      prefer 8
      subgoal premises q using head[OF q(3)] vN(1) L(8) by simp
      prefer 6
      subgoal premises q using head[OF q(3)] vN(1) ml(1) by simp
      prefer 5
      subgoal premises q using head[OF q(3)] q(7) pnb(1) L(3) by simp
      prefer 4
      subgoal premises q using head[OF q(3)] q(7) pnb(1) L(4) by simp
      prefer 3
      subgoal premises q using head[OF q(3)] q(7) pnb(2) by simp
      subgoal premises q for a b ca d e aa ba
      proof -
        have kk: "aa = k" "ba = v" using q(3) hk0 by simp_all
        have P: "length a = hc" "length b = hc" "ca = hn - 1" "hlist a b ca = pop h" using q(1) by auto
        have m: "bud < mass ! v" "k = lab ! v" using q kk by simp_all
        note so = bstep_stop[OF B nd'(1) hk0 m(2) m(1)]
        have st': "babs (lab, seen, a, b, hn - 1, pk, pv, pn, bud, True, k) = bstep (babs s)"
          using so(1) P bs by (simp add: babs_def pts_def)
        have br: "brun (babs (lab, seen, a, b, hn - 1, pk, pv, pn, bud, True, k)) = brun s0"
          using st' brun_step[OF bd] L(11) bs by simp
        have ds0: "bdset s = 0" using ds m by simp
        show ?thesis
          unfolding kk
          apply (rule emb_leI)
          subgoal using P L br hn0 ds0[unfolded s] by (auto simp: bl_inv_def bhn_def bbud_def s)
          apply (simp add: bbody_cost_def bbody_fix_def bsettle_cost_def settle_fix_def for_exit_cost_def
              ds0[unfolded s] lift_acost_propagate lift_acost_cost)
          apply sc_solve
          apply (simp add: sym_cost_simps)
          by (rule acost_le_add_right[OF acost_le_refl]
              | (rule ecost_left_mono; sc_solve; simp add: one_enat_def numeral_eq_enat))
      qed
      subgoal premises q for a b ca d e aa ba
      proof -
        have kk: "aa = k" "ba = v" using q(3) hk0 by simp_all
        have P: "length a = hc" "length b = hc" "ca = hn - 1" "hlist a b ca = pop h" using q(1) by auto
        have m: "mass ! v \<le> bud" "k = lab ! v" using q kk by simp_all
        note st0 = bstep_settle[OF B nd'(1) hk0 m(2) m(1)]
        have k0: "0 \<le> k" by (rule key_nonneg[OF B mem m(2)])
        have room: "hn - 1 + deg st v \<le> hc" using L(6) ml(2) m(1) hc hn0 by linarith
        note sp = bsettle_prog_spec[OF om cb vN(1) k0 vN(2) L(8) L(9) P(1) P(2) room hc(2) ml(4) ml(3)]
        have pl: "hlist (pk[pn := k]) (pv[pn := v]) (Suc pn) = pts @ [(k, v)]"
          using hlist_snoc[of pn pk pv k v] pnb(1)[OF m(1)] L(3,4) by (simp add: pts_def)
        have bstep_eq: "bstep (lab, seen, h, pts, bud, None) = (case fold (brelax k) (out_edges st v) (lab, seen, pop h) of
            (lab', seen', h') \<Rightarrow> (lab', seen', h', pts @ [(k, v)], bud - mass ! v, None))"
          using hk0 m by (simp add: bstep_def)
        have ds1: "bdset s = deg st v" using ds m by simp
        have ra: "rabs (lab, seen, a, b, hn - 1) = (lab, seen, pop h)" using P by (simp add: rabs_def)
        show ?thesis
          unfolding kk
          apply (rule gwp_use_spec[OF sp])
          subgoal for y
          proof (cases y)
            case (fields lab' seen' hk' hv' hn')
            assume Q: "case y of (lab', seen', hk', hv', hn') \<Rightarrow> length hk' = hc \<and> length hv' = hc
                \<and> hn' \<le> hn - 1 + deg st v \<and> length lab' = N \<and> length seen' = N
                \<and> rabs (lab', seen', hk', hv', hn') = fold (brelax k) (out_edges st v) (rabs (lab, seen, a, b, hn - 1))"
            have Q': "length hk' = hc" "length hv' = hc" "hn' \<le> hn - 1 + deg st v" "length lab' = N" "length seen' = N"
              "(lab', seen', hlist hk' hv' hn') = fold (brelax k) (out_edges st v) (lab, seen, pop h)"
              using Q ra by (simp_all add: fields rabs_def)
            define s' where "s' = (lab', seen', hk', hv', hn', pk[pn := k], pv[pn := v], Suc pn, bud - mass ! v, stop, ik)"
            have new: "babs s' = bstep (babs s)"
              using Q'(6)[symmetric] bs bstep_eq pl nd'(2) by (simp add: babs_def s'_def split: prod.splits)
            have inv: "bl_inv b0 hc s0 s'"
            proof -
              have "binv b0 (babs s')" using new st0(1) bs by simp
              moreover have "brun (babs s') = brun s0" using new brun_step[OF bd] bs L(11) by simp
              moreover have "hn' + (bud - mass ! v) \<le> b0 + 1" "Suc pn + (bud - mass ! v) \<le> b0" "hn' \<le> hc"
                using Q'(3) L(6,7) ml(2) m(1) room hn0 by linarith+
              ultimately show ?thesis using Q' L nd'(2) by (simp add: bl_inv_def s'_def)
            qed
            have hb: "bhn s' + 1 \<le> bhn s + bdset s" "bbud s' + bdset s \<le> bbud s"
              using Q'(3) hn0 ds1 ml(2) m(1) by (simp_all add: s'_def s bhn_def bbud_def)
            show ?thesis
              unfolding fields prod.case
              apply (refine_vcg \<open>-\<close>)
              apply (rule emb_leI)
              subgoal using inv hb by (simp only: s'_def s Suc_eq_plus1)
              apply (simp add: bbody_cost_def bbody_fix_def ds1[unfolded s] lift_acost_propagate lift_acost_cost)
              apply sc_solve
              by (simp add: sym_cost_simps)
          qed
          done
      qed
      subgoal premises q for a b ca d e aa ba
      proof -
        have kk: "aa = k" "ba = v" using q(3) hk0 by simp_all
        have P: "length a = hc" "length b = hc" "ca = hn - 1" "hlist a b ca = pop h" using q(1) by auto
        have nk: "k \<noteq> lab ! v" using q kk by simp
        note so = bstep_stale[OF B nd'(1) hk0 nk]
        define s' where "s' = (lab, seen, a, b, hn - 1, pk, pv, pn, bud, stop, ik)"
        have new: "babs s' = bstep (babs s)" using so(2) P bs nd'(2) by (simp add: babs_def s'_def pts_def)
        have inv: "bl_inv b0 hc s0 s'"
        proof -
          have "binv b0 (babs s')" using new so(1) bs by simp
          moreover have "brun (babs s') = brun s0" using new brun_step[OF bd] bs L(11) by simp
          ultimately show ?thesis using L P hn0 by (auto simp: bl_inv_def s'_def)
        qed
        have ds0: "bdset s = 0" using ds nk by simp
        show ?thesis
          apply (rule emb_leI)
          subgoal using inv hn0 ds0[unfolded s] P by (auto simp: s'_def s bhn_def bbud_def)
          apply (simp add: bbody_cost_def bbody_fix_def bsettle_cost_def settle_fix_def for_exit_cost_def
              ds0[unfolded s] lift_acost_propagate lift_acost_cost)
          apply sc_solve
          apply (simp add: sym_cost_simps)
          by (rule acost_le_add_right[OF acost_le_refl]
              | (rule ecost_left_mono; sc_solve; simp add: one_enat_def numeral_eq_enat))
      qed
      done
    done
qed

subsection \<open>Work of the ball-search loop\<close>

definition bcond_cost :: "(char list, nat) acost" where
  "bcond_cost = cost ''icmp_slt'' 1 + cost ''add'' 1 + cost ''and'' 1"

definition bpop_charge where
  "bpop_charge hc = bcond_cost + pop_cost hc + bbody_fix + settle_fix + cost ''if'' 1 + cost ''call'' 1"

definition bedge_charge where
  "bedge_charge hc = brelax_cost hc + for_it_cost"

definition bcredits where
  "bcredits hc s = bhn s *m bpop_charge hc + bbud s *m (bedge_charge hc + bpop_charge hc)"

lemma bguard:
  assumes "bl_inv b0 hc s0 s"
  shows "(0 < bhn s \<and> \<not> bstopped s) = (\<not> bdone (babs s))"
proof -
  obtain lab seen hk hv hn pk pv pn bud stop ik where s: "s = (lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik)"
    apply (cases s)
    subgoal for a b c d e f g by (cases g) blast
    done
  have "length (hlist hk hv hn) = hn" using assms by (simp add: bl_inv_def s length_hlist)
  then have "0 < hn \<longleftrightarrow> hlist hk hv hn \<noteq> []" by (metis length_greater_0_conv)
  then show ?thesis by (cases stop) (auto simp: s babs_def bhn_def bstopped_def bdone_def)
qed

theorem bloop_correct:
  assumes om: "okm mem rid ban ex" and cb: cbound and sz: sizes and hc: "hc = Suc b0" "hc < 2 ^ 62"
    and I: "bl_inv b0 hc s0 start"
  shows "bloop_prog mem rid ban ex start
    \<le> SPECT (emb (\<lambda>s. bl_inv b0 hc s0 s \<and> brun s0 = Some (babs s))
          (lift_acost (bcredits hc start + (bcond_cost + cost ''if'' 1 + cost ''call'' 1))))"
proof -
  let ?I = "bl_inv b0 hc s0"
  let ?g = "\<lambda>s. 0 < bhn s \<and> \<not> bstopped s"
  let ?E = "bcredits hc"
  let ?over = "bcond_cost + cost ''if'' 1 + cost ''call'' 1"
  have W: "bloop_prog mem rid ban ex start \<le> SPECT (emb (\<lambda>s. ?I s \<and> \<not> ?g s)
               (lift_acost (?E start + ?over)))"
    unfolding bloop_prog_def
  proof (rule NREST_Loops.while_rule[where B = "bbody_cost hc"])
    show "?I start" by (rule I)
    show "wfR2 (?E s)" for s
      by (simp add: bcredits_def bpop_charge_def bedge_charge_def bcond_cost_def bbody_fix_def
           settle_fix_def for_exit_cost_def for_it_cost_def wfR2_costmult wfR2_pop_cost wfR2_brelax_cost)
    show "bcond s \<le> SPECT [?g s \<mapsto> lift_acost bcond_cost]" for s
      unfolding bcond_def SPECc1_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      by (simp add: bcond_cost_def lift_acost_propagate lift_acost_cost one_enat_def add_ac)
    fix s assume Is: "?I s" and g: "?g s"
    have nd: "\<not> bdone (babs s)" using g bguard[OF Is] by simp
    note bs = bbody_spec[OF om cb sz hc Is nd]
    have eq: "bcond_cost + bbody_cost hc s + cost ''if'' 1 + cost ''call'' 1
         = bpop_charge hc + bdset s *m bedge_charge hc"
      by (simp add: bbody_cost_def bsettle_cost_def bpop_charge_def bedge_charge_def add_ac)
    show "bbody mem rid ban ex s \<le> SPECT (emb (\<lambda>s'. ?I s' \<and> ?E s'
      + (bcond_cost + bbody_cost hc s + cost ''if'' 1 + cost ''call'' 1) \<le> ?E s)
       (lift_acost (bbody_cost hc s)))"
    proof (rule order.trans[OF bs SPECT_emb_mono])
      fix s' assume a: "?I s' \<and> bhn s' + 1 \<le> bhn s + bdset s \<and> bbud s' + bdset s \<le> bbud s"
      have "?E s' + (bpop_charge hc + bdset s *m bedge_charge hc) \<le> ?E s"
        unfolding bcredits_def by (rule potential_step) (use a in auto)
      then show "?I s' \<and> ?E s' + (bcond_cost + bbody_cost hc s + cost ''if'' 1 + cost ''call'' 1) \<le> ?E s"
        using a by (simp only: eq)
    qed
  qed
  show ?thesis
  proof (rule order.trans[OF W SPECT_emb_mono])
    fix s assume a: "?I s \<and> \<not> ?g s"
    have stopped: "bdone (babs s)" using a bguard by blast
    have "brun (babs s) = Some (babs s)" unfolding brun_def by (subst while_option_unfold) (simp add: stopped)
    moreover have "brun (babs s) = brun s0"
      using a unfolding bl_inv_def by (auto split: prod.splits)
    ultimately show "?I s \<and> brun s0 = Some (babs s)" using a by simp
  qed
qed

subsection \<open>Initialization, output and cost of one search\<close>

definition ball_cost where
  "ball_cost b = (let hc = Suc b in
    cost ''add'' 1 + cost'_narray_new hc + cost'_narray_new hc + cost'_narray_new hc + cost'_narray_new hc + cost ''store'' 3 + cost ''ofs_ptr'' 3
    + bpop_charge hc + b *m (bedge_charge hc + bpop_charge hc)
    + bcond_cost + cost ''if'' 1 + cost ''call'' 1)"

theorem ball_prog_correct:
  assumes om: "okm mem rid ban ex" and cb: cbound and sz: sizes and fits: "Suc b < 2 ^ 62"
    and fresh: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v \<noteq> t"
  shows "ball_prog mem rid ban ex c b lab seen \<le> SPECT (emb
    (\<lambda>(lab', seen', pk, pv, pn, stop, ik). \<exists>h rem.
       brun (lab[c := 0], seen[c := t], [(0,c)], [], b, None) =
         Some (lab', seen', h, hlist pk pv pn, rem, if stop then Some ik else None)
       \<and> pn \<le> b \<and> length pk = Suc b \<and> length pv = Suc b)
    (lift_acost (ball_cost b)))"
proof -
  let ?s0 = "(lab[c := 0], seen[c := t], [(0::int,c)], []::helem list, b, None::int option)"
  let ?a = "replicate (Suc b) 0"
  let ?start = "(lab[c := 0], seen[c := t], ?a, (?a::nat list)[0 := c], 1::nat,
                  ?a::int list, ?a::nat list, 0::nat, b, False, 0::int)"
  have I: "bl_inv b (Suc b) ?s0 ?start"
    using binit[OF fresh, of b] fresh by (simp add: bl_inv_def babs_def hlist_def)
  note loop = bloop_correct[OF om cb sz refl fits I]
  have cc: "bcredits (Suc b) ?start = bpop_charge (Suc b) + b *m (bedge_charge (Suc b) + bpop_charge (Suc b))"
    by (simp add: bcredits_def bhn_def bbud_def costmult_def split: acost.splits)
  show ?thesis
    unfolding ball_prog_def mop_array_new_def mop_list_init_def mop_array_upd_def mop_list_set_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      unfolding Suc_eq_plus1[symmetric]
      apply (rule gwp_use_spec[OF loop[unfolded cc]])
      subgoal for z
      proof -
        obtain la se hk hv hn pk pv pn rem stop ik where Z: "z = (la,se,hk,hv,hn,pk,pv,pn,rem,stop,ik)"
          apply (cases z) subgoal for a b c d e f g by (cases g) blast done
        assume post: "bl_inv b (Suc b) ?s0 z \<and> brun ?s0 = Some (babs z)"
        have res: "brun ?s0 = Some (la,se,hlist hk hv hn,hlist pk pv pn,rem,if stop then Some ik else None)"
          and bounds: "pn \<le> b" "length pk = Suc b" "length pv = Suc b"
          using post by (auto simp: Z babs_def bl_inv_def)
        show ?thesis
          unfolding Z prod.case
          apply (refine_vcg \<open>-\<close>)
          apply (rule emb_leI)
          subgoal using res bounds by blast
          by (simp add: ball_cost_def Let_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      qed
      done
    using fresh c fits by (simp_all add: max_snat_def)
qed


abbreviation "ball_result b lab seen \<equiv>
  \<lambda>(lab',seen',pk,pv,pn,stop,ik).
    ball_post b (hlist pk pv pn) (if stop then Some ik else None)
    \<and> length pk = Suc b \<and> length pv = Suc b \<and> pn \<le> b
    \<and> (\<exists>h rem. brun (lab[c := 0],seen[c := t],[(0,c)],[],b,None)
           = Some (lab',seen',h,hlist pk pv pn,rem,if stop then Some ik else None))"

theorem ball_search_correct:
  assumes om: "okm mem rid ban ex" and cb: cbound and sz: sizes and fits: "Suc b < 2 ^ 62"
    and fresh: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v \<noteq> t"
  shows "ball_prog mem rid ban ex c b lab seen \<le> SPECT
    (emb (ball_result b lab seen) (lift_acost (ball_cost b)))"
proof -
  let ?s0 = "(lab[c := 0],seen[c := t],[(0::int,c)],[]::helem list,b,None::int option)"
  have I: "binv b ?s0" by (rule binit[OF fresh])
  have deg: "\<And>v. v<N \<Longrightarrow> deg st v < mass ! v" using sz by (simp add: sizes_def)
  obtain z where run: "brun ?s0 = Some z"
    and post: "ball_post b (fst (snd (snd (snd z)))) (snd (snd (snd (snd (snd z)))))"
    using brun_post[OF I deg] by blast
  show ?thesis
    apply (rule order.trans[OF ball_prog_correct[OF om cb sz fits fresh] SPECT_emb_mono])
    using run post by (auto split: prod.splits)
qed

lemma ball_credit_total:
  "Sum_any (the_acost (ball_cost b)) =
    (let L = Suc (Discrete.log (Suc b)) in 80 + 37 * L + b * (91 + 65 * L))"
  unfolding ball_cost_def bpop_charge_def bedge_charge_def bcond_cost_def brelax_cost_def
    bbody_fix_def brelax_fix_def settle_fix_def pop_cost_def push_cost_def for_exit_cost_def
    for_it_cost_def up_iter_cost_def up_body_cost_def down_iter_cost_def down_body_cost_def swap_cost_def
  apply (simp only: Let_def sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost)
  by (simp add: algebra_simps)

corollary ball_credit_bound:
  "Sum_any (the_acost (ball_cost b)) \<le> 156 * (Suc b) * Suc (Discrete.log (Suc b))"
  unfolding ball_credit_total Let_def by (simp add: algebra_simps)

end

end
