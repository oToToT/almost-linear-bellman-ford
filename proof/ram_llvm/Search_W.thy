section \<open>The ball search in LLVM\<close>
theory Search_W
  imports Radix_W Mikan_RAM.Search_Mag
begin

text \<open>The ball search of \<open>Search_RAM\<close> as an LLVM program at every word size, on the radix
  queue of \<open>Radix_W\<close>. The arrays are the counted program's lists; the queue is related to the
  counted one by \<open>brel\<close>; the settled pairs grow in a growable array; the vertex filter
  \<open>ok\<close> becomes a boolean array \<open>ua\<close>.

  Each piece simulates its counted twin within its counted time times the cost vector \<open>Ks\<close>:
  one edge (\<open>wrelax_simr\<close>), the edges of a vertex (\<open>wrfold_spec\<close>), one step
  (\<open>wstep_simr\<close>), the search loop and the drain (\<open>wsloop_simr\<close>, \<open>wdrain_simr\<close>), and the
  whole search (\<open>wsearch_simr\<close>, with the closed bound \<open>wsearch_spec\<close>). The word-size
  premises are those of \<open>Search_Mag\<close>: \<open>sconst B\<close> bounds every count and value the search
  holds by \<open>B\<close>, and \<open>2B + 4\<close> and \<open>2^r\<close> fit the signed word.\<close>

lemma split8: obtains x1 x2 x3 x4 x5 x6 x7 x8 where "x = (x1, x2, x3, x4, x5, x6, x7, x8)"
  by (rule that[of "fst x" "fst (snd x)" "fst (snd (snd x))" "fst (snd (snd (snd x)))" "fst (snd (snd (snd (snd x))))"
      "fst (snd (snd (snd (snd (snd x)))))" "fst (snd (snd (snd (snd (snd (snd x))))))" "snd (snd (snd (snd (snd (snd (snd x))))))"]) simp

subsection \<open>A nonnegative integer as a natural\<close>

definition wnat :: "int \<Rightarrow> (nat, ecost) nrest" where "wnat x = RETURN (nat x)"

lemma wnat_hnr[sepref_fr_rules]:
  "(\<lambda>x. return x, wnat) \<in> [\<lambda>x. 0 \<le> x]\<^sub>a (sint_assn' TYPE('l::len2))\<^sup>k \<rightarrow> snat_assn' TYPE('l)"
  unfolding wnat_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

sepref_register wnat

subsection \<open>Loop rules\<close>

text \<open>A while loop whose machine state is related to the counted state by a relation \<open>Rel\<close>
  rather than an abstraction function (the radix queue's heap matches the counted heap only up
  to its multiset). By induction on the counted loop's time.\<close>

lemma twhile_simrel:
  fixes Rel :: "'t \<Rightarrow> 'a \<Rightarrow> bool"
  assumes run: "while_option b (\<lambda>s. tval (f s)) s0 \<noteq> None" and R0: "Rel t0 s0"
    and cond: "\<And>t s. Rel t s \<Longrightarrow> cq t \<le> SPECT [b s \<mapsto> lift_acost Cc]"
    and body: "\<And>t s. Rel t s \<Longrightarrow> b s \<Longrightarrow> simr Rel K (f s) (fq t)"
    and cost: "Cc + cost ''if'' 1 + cost ''call'' 1 \<le> c *m K"
  shows "simr Rel K (twhile c b f s0) (monadic_WHILEIT (\<lambda>_. True) cq fq t0)"
proof -
  have c0: "0 < c"
  proof -
    have "the_acost (cost ''if'' (1::nat)) ''if'' \<le> the_acost (Cc + cost ''if'' 1 + cost ''call'' 1) ''if''"
      by (cases Cc) (simp add: cost_def plus_acost_alt)
    also have "\<dots> \<le> the_acost (c *m K) ''if''" using cost by (simp add: less_eq_acost_def)
    finally show ?thesis by (cases K) (auto simp: cost_def costmult_def intro: Nat.gr0I)
  qed
  have main: "monadic_WHILEIT (\<lambda>_. True) cq fq t \<le> SPECT (emb (\<lambda>t'. Rel t' (tval (twhile c b f s)))
      (lift_acost (ttime (twhile c b f s) *m K)))"
    if "while_option b (\<lambda>s. tval (f s)) s \<noteq> None" "Rel t s" for s t
    using that
  proof (induction "ttime (twhile c b f s)" arbitrary: s t rule: less_induct)
    case less
    note U = twhile_unfold[OF less.prems(1)]
    have C: "cq t \<le> SPECT (emb' (\<lambda>y. y = b s) (\<lambda>_. lift_acost Cc))"
      using cond[OF less.prems(2)] by (simp only: SPECT_single_emb')
    show ?case
    proof (cases "b s")
      case True
      have rn: "while_option b (\<lambda>s. tval (f s)) (tval (f s)) \<noteq> None" by (rule twhile_run_next[OF less.prems(1) True])
      have lt: "ttime (twhile c b f (tval (f s))) < ttime (twhile c b f s)" using U(2)[OF True] c0 by simp
      have IH: "monadic_WHILEIT (\<lambda>_. True) cq fq t' \<le> SPECT (emb (\<lambda>t''. Rel t'' (tval (twhile c b f s)))
          (lift_acost (ttime (twhile c b f (tval (f s))) *m K)))" if "Rel t' (tval (f s))" for t'
        using less.hyps[OF lt rn that] U(1)[OF True] by simp
      have B: "fq t \<le> SPECT (emb (\<lambda>t'. Rel t' (tval (f s))) (lift_acost (ttime (f s) *m K)))"
        using body[OF less.prems(2) True] by (simp add: simr_def)
      have W: "monadic_WHILEIT (\<lambda>_. True) cq fq t \<le> SPECT (emb (\<lambda>t'. Rel t' (tval (twhile c b f s)))
          (lift_acost (Cc + cost ''if'' 1 + cost ''call'' 1 + (ttime (f s) *m K + ttime (twhile c b f (tval (f s))) *m K))))"
        apply (subst monadic_WHILEIT_unfold)
        apply (rule gwp_specifies_I)
        apply (refine_vcg \<open>-\<close>)
        apply (rule gwp_use_spec[OF C])
        subgoal premises p for x
          using True p
          apply (refine_vcg \<open>-\<close>)
          subgoal
            apply (rule gwp_use_spec[OF B])
            subgoal for t'
              apply (rule gwp_use_spec[OF IH], assumption)
              apply (rule emb_leI)
              apply simp
              by (simp add: lift_acost_propagate lift_acost_cost add_ac one_enat_def)
            done
          by simp
        by simp
      have E: "ttime (twhile c b f s) *m K = c *m K + (ttime (f s) *m K + ttime (twhile c b f (tval (f s))) *m K)"
        using U(2)[OF True] by (simp add: costmult_add_left add.assoc)
      show ?thesis unfolding E using W by (rule spec_weaken) (rule acost_add_mono_nat[OF cost acost_le_refl])
    next
      case False
      have W: "monadic_WHILEIT (\<lambda>_. True) cq fq t \<le> SPECT (emb (\<lambda>t'. Rel t' (tval (twhile c b f s)))
          (lift_acost (Cc + cost ''if'' 1 + cost ''call'' 1)))"
        apply (subst monadic_WHILEIT_unfold)
        apply (rule gwp_specifies_I)
        apply (refine_vcg \<open>-\<close>)
        apply (rule gwp_use_spec[OF C])
        subgoal premises p for x
          using False p
          apply (refine_vcg \<open>-\<close>)
          subgoal by simp
          apply (rule emb_leI)
          subgoal using less.prems(2) U(3)[OF False] by simp
          by (simp add: lift_acost_propagate lift_acost_cost add_ac one_enat_def)
        by simp
      show ?thesis using W unfolding U(4)[OF False] by (rule spec_weaken) (rule cost)
    qed
  qed
  show ?thesis unfolding simr_def by (rule main[OF run R0])
qed

text \<open>A counted fold whose empty case is free, and its loop over an index range: each round
  of the machine loop pays its index update from the round's own counted steps, so the counted
  body must take a step; the loop's exit is left to the caller.\<close>

primrec tfold0 :: "('x \<Rightarrow> 's::mag \<Rightarrow> 's tick) \<Rightarrow> 'x list \<Rightarrow> 's \<Rightarrow> 's tick" where
  "tfold0 f [] s = tret s"
| "tfold0 f (x # xs) s = do { s' \<leftarrow> f x s; tfold0 f xs s' }"

lemma tfold0_val: "tval (tfold0 f xs s) = fold (\<lambda>x s. tval (f x s)) xs s"
  by (induction xs arbitrary: s) simp_all

lemma tfold0_time:
  "ttime (tfold0 f xs s) = sum_list (map (\<lambda>i. ttime (f (xs ! i) (fstate f xs s i))) [0..<length xs])"
proof (induction xs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case unfolding length_Cons sum_upt_Suc_shift using Cons.IH[of "tval (f x s)"] by (simp add: fstate_Cons)
qed

lemma tfold0_mag: "i < length xs \<Longrightarrow> tmag (f (xs ! i) (fstate f xs s i)) \<le> tmag (tfold0 f xs s)"
proof (induction xs arbitrary: s i)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases i)
    case 0 then show ?thesis by simp
  next
    case (Suc j)
    then have "tmag (f (xs ! j) (fstate f xs (tval (f x s)) j)) \<le> tmag (tfold0 f xs (tval (f x s)))"
      using Cons by (intro Cons.IH) simp
    then show ?thesis using Suc by (simp add: fstate_Cons le_max_iff_disj)
  qed
qed

lemma fstate_length0: "fstate f xs s (length xs) = tval (tfold0 f xs s)"
  by (simp add: fstate_def tfold0_val)

lemma upt_shift_nth: "i \<le> j \<Longrightarrow> k < j - i \<Longrightarrow> [i..<j] ! k = i + k" by simp

lemma wfor_tfold0:
  fixes f :: "nat \<Rightarrow> 's::mag \<Rightarrow> 's tick" and q :: "nat \<Rightarrow> 't \<Rightarrow> ('t, ecost) nrest"
  fixes R :: "nat \<Rightarrow> 't \<Rightarrow> 's \<Rightarrow> bool"
  assumes ij: "i \<le> j" "j < max_snat LENGTH('l::len2)" and R0: "R 0 t0 s0" and wf: "wfR2 K0"
    and body: "\<And>k t. k < j - i \<Longrightarrow> R k t (fstate f [i..<j] s0 k)
       \<Longrightarrow> simr (R (Suc k)) K0 (f (i + k) (fstate f [i..<j] s0 k)) (q (i + k) t)"
    and pos: "\<And>k. k < j - i \<Longrightarrow> 0 < ttime (f (i + k) (fstate f [i..<j] s0 k))"
    and K: "K0 + for_it_cost \<le> K"
  shows "wfor TYPE('l) i j q t0 \<le> SPECT (emb (\<lambda>t. R (j - i) t (tval (tfold0 f [i..<j] s0)))
      (lift_acost (ttime (tfold0 f [i..<j] s0) *m K + for_exit_cost)))"
proof -
  define st where "st = (\<lambda>e. fstate f [i..<j] s0 (e - i))"
  define C where "C = (\<lambda>e. ttime (f e (st e)) *m K0)"
  define I where "I = (\<lambda>e t. i \<le> e \<and> R (e - i) t (st e))"
  have L: "wfor TYPE('l) i j q t0 \<le> SPECT (emb (I j) (lift_acost (sum_list (map (\<lambda>e. C e + for_it_cost) [i..<j]) + for_exit_cost)))"
  proof (rule wfor_rule)
    show "i \<le> j" "j < max_snat LENGTH('l)" by (rule ij(1), rule ij(2))
    show "I i t0" using R0 by (simp add: I_def st_def)
    show "wfR2 (C e)" for e unfolding C_def by (rule wfR2_costmult[OF wf])
  next
    fix e t assume e: "i \<le> e" "e < j" and It: "I e t"
    define k where "k = e - i"
    have ek: "e = i + k" "k < j - i" using e by (simp_all add: k_def)
    have Rt: "R k t (fstate f [i..<j] s0 k)" using It by (simp add: I_def st_def k_def)
    have S: "fstate f [i..<j] s0 (Suc k) = tval (f e (fstate f [i..<j] s0 k))"
      using fstate_Suc[of k "[i..<j]" f s0] ek by simp
    have "q e t \<le> SPECT (emb (\<lambda>t'. R (Suc k) t' (tval (f e (fstate f [i..<j] s0 k)))) (lift_acost (C e)))"
      using body[OF ek(2) Rt] by (simp add: simr_def C_def st_def ek(1))
    moreover have "I (Suc e) t'" if "R (Suc k) t' (tval (f e (fstate f [i..<j] s0 k)))" for t'
    proof -
      have "Suc e - i = Suc k" using e(1) by (simp add: k_def)
      then show ?thesis using that e(1) by (simp add: I_def st_def S)
    qed
    ultimately show "q e t \<le> SPECT (emb (I (Suc e)) (lift_acost (C e)))"
      by (auto simp: le_fun_def emb'_def elim!: order_trans)
  qed
  have P: "C e + for_it_cost \<le> ttime (f e (st e)) *m K" if "e \<in> set [i..<j]" for e
  proof -
    have e: "i \<le> e" "e - i < j - i" using that by auto
    have p: "1 \<le> ttime (f e (st e))" using pos[OF e(2)] e(1) by (simp add: st_def)
    have "C e + for_it_cost \<le> ttime (f e (st e)) *m K0 + ttime (f e (st e)) *m for_it_cost"
      unfolding C_def by (rule acost_add_mono_nat[OF acost_le_refl acost_le_scale[OF p]])
    also have "\<dots> = ttime (f e (st e)) *m (K0 + for_it_cost)" by (simp add: costmult_add_distrib)
    also have "\<dots> \<le> ttime (f e (st e)) *m K" by (rule costmult_mono_right[OF K])
    finally show ?thesis .
  qed
  have T: "sum_list (map (\<lambda>e. ttime (f e (st e))) [i..<j]) = ttime (tfold0 f [i..<j] s0)"
  proof -
    have "[i..<j] = map (\<lambda>k. k + i) [0..<j - i]" using ij(1) by (simp add: map_add_upt)
    then have "sum_list (map (\<lambda>e. ttime (f e (st e))) [i..<j])
        = sum_list (map (\<lambda>k. ttime (f (i + k) (fstate f [i..<j] s0 k))) [0..<j - i])"
      by (simp add: st_def comp_def add.commute)
    also have "\<dots> = ttime (tfold0 f [i..<j] s0)" unfolding tfold0_time length_upt
      by (intro arg_cong[where f = sum_list] map_cong) auto
    finally show ?thesis .
  qed
  have "sum_list (map (\<lambda>e. C e + for_it_cost) [i..<j]) \<le> ttime (tfold0 f [i..<j] s0) *m K"
    unfolding T[symmetric] by (rule sum_list_costmult_le[OF P])
  then have "sum_list (map (\<lambda>e. C e + for_it_cost) [i..<j]) + for_exit_cost \<le> ttime (tfold0 f [i..<j] s0) *m K + for_exit_cost"
    by (rule acost_add_mono_nat[OF _ acost_le_refl])
  with L have L': "wfor TYPE('l) i j q t0 \<le> SPECT (emb (I j) (lift_acost (ttime (tfold0 f [i..<j] s0) *m K + for_exit_cost)))"
    by (rule spec_weaken)
  have Ij: "R (j - i) t (tval (tfold0 f [i..<j] s0))" if "I j t" for t
  proof -
    have "fstate f [i..<j] s0 (length [i..<j]) = tval (tfold0 f [i..<j] s0)" by (rule fstate_length0)
    then show ?thesis using that by (simp add: I_def st_def)
  qed
  show ?thesis using L' by (rule order_trans) (simp add: le_fun_def emb'_def Ij)
qed


subsection \<open>Relaxing one edge\<close>

text \<open>The machine state of a relaxation: labels, marks and the queue's buckets and heap. The
  queue's base key is the key \<open>a\<close> of the vertex being settled. Admissibility is the flag
  array \<open>ua\<close>; the edge length is \<open>max 0 (cst ! (eid ! e))\<close>. The guard is computed without
  short cuts, as one block, and returns the head and the new label with it.\<close>

type_synonym wrx = "int list \<times> nat list \<times> wbks"

definition wrguard :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list
    \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> (bool \<times> int \<times> nat, ecost) nrest" where
  "wrguard T to eid cst ua cap t a e lab seen = doN {
     u \<leftarrow> mop_array_nth to e;
     i \<leftarrow> mop_array_nth eid e;
     ci \<leftarrow> mop_array_nth cst i;
     pos \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 ci;
     l \<leftarrow> MIf pos (RETURN ci) (RETURN 0);
     ai \<leftarrow> wint a;
     ASSERT (ai + l \<in> sints LENGTH('l));
     nk \<leftarrow> SPECc2 ''add'' (+) ai l;
     okv \<leftarrow> mop_array_nth ua u;
     le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) nk cap;
     su \<leftarrow> mop_array_nth seen u;
     old \<leftarrow> SPECc2 ''icmp_eq'' (=) su t;
     lu \<leftarrow> mop_array_nth lab u;
     better \<leftarrow> SPECc2 ''icmp_slt'' (<) nk lu;
     nold \<leftarrow> SPECc1 ''add'' Not old;
     upd \<leftarrow> SPECc2 ''or'' (\<or>) nold better;
     g1 \<leftarrow> SPECc2 ''and'' (\<and>) le upd;
     g \<leftarrow> SPECc2 ''and'' (\<and>) okv g1;
     RETURN (g, nk, u) }"

sepref_register "wrguard TYPE('l::len2)"

sepref_def wrguard_impl is "uncurry9 (PR_CONST (wrguard TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wrguard_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

definition wrelax :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list
    \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wrx \<Rightarrow> (wrx, ecost) nrest" where
  "wrelax T r lt to eid cst ua cap t a e s = (case s of (lab, seen, q) \<Rightarrow> doN {
     (g, nk, u) \<leftarrow> wrguard T to eid cst ua cap t a e lab seen;
     MIf g (doN {
       lab \<leftarrow> mop_array_upd lab u nk;
       seen \<leftarrow> mop_array_upd seen u t;
       ASSERT (0 \<le> nk);
       kn \<leftarrow> wnat nk;
       q \<leftarrow> wpush T r lt a (kn, u) q;
       RETURN (lab, seen, q) }) (RETURN (lab, seen, q)) })"

abbreviation wrx_assn :: "'l::len2 itself \<Rightarrow> wrx \<Rightarrow> _ \<Rightarrow> assn" where
  "wrx_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a array_assn (snat_assn' T) \<times>\<^sub>a bstate_assn T"

sepref_register "wrelax TYPE('l::len2)"

sepref_def wrelax_impl is "uncurry10 (PR_CONST (wrelax TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wrx_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wrx_assn TYPE('l)"
  unfolding PR_CONST_def wrelax_def
  by sepref

text \<open>The machine state of the search: labels, marks, the queue's base key, buckets and
  heap, the settled pairs (as naturals), the budget, and the stop flag with its key.\<close>

type_synonym wss = "int list \<times> nat list \<times> nat \<times> wbks \<times> (nat \<times> nat) list \<times> nat \<times> bool \<times> nat"

definition wstep :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> wss \<Rightarrow> (wss, ecost) nrest" where
  "wstep T r lt st to eid cst ua mass cap t s = (case s of (lab, seen, l, q, pts, bud, stop, ik) \<Rightarrow> doN {
     (p, q) \<leftarrow> wpop T r lt q;
     (case p of (a, v) \<Rightarrow> doN {
       ai \<leftarrow> wint a;
       lv \<leftarrow> mop_array_nth lab v;
       fresh \<leftarrow> SPECc2 ''icmp_eq'' (=) ai lv;
       MIf fresh (doN {
         mv \<leftarrow> mop_array_nth mass v;
         short \<leftarrow> SPECc2 ''icmp_slt'' (<) bud mv;
         MIf short (RETURN (lab, seen, a, q, pts, bud, True, a)) (doN {
           i \<leftarrow> mop_array_nth st v;
           ASSERT (v + 1 < max_snat LENGTH('l));
           v1 \<leftarrow> SPECc2 ''add'' (+) v 1;
           j \<leftarrow> mop_array_nth st v1;
           (lab, seen, q) \<leftarrow> wfor T i j (\<lambda>e s. wrelax T r lt to eid cst ua cap t a e s) (lab, seen, q);
           ASSERT (length pts + length pts + 1 < max_snat LENGTH('l));
           pts \<leftarrow> mop_dpush pts (a, v);
           bud \<leftarrow> SPECc2 ''sub'' (-) bud mv;
           RETURN (lab, seen, a, q, pts, bud, stop, ik) }) })
       (RETURN (lab, seen, a, q, pts, bud, stop, ik)) }) })"

abbreviation wss_assn :: "'l::len2 itself \<Rightarrow> wss \<Rightarrow> _ \<Rightarrow> assn" where
  "wss_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a array_assn (snat_assn' T) \<times>\<^sub>a snat_assn' T \<times>\<^sub>a bstate_assn T
     \<times>\<^sub>a bkt_assn T \<times>\<^sub>a snat_assn' T \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' T"

sepref_register "wstep TYPE('l::len2)"

sepref_def wstep_impl is "uncurry10 (PR_CONST (wstep TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wss_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wss_assn TYPE('l)"
  unfolding PR_CONST_def wstep_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

text \<open>The loop test: the heap is not empty and the search has not stopped.\<close>

definition wlive :: "wss \<Rightarrow> (bool, ecost) nrest" where
  "wlive x = (case x of (lab, seen, l, (bks, hk, hv, hn), pts, bud, stop, ik) \<Rightarrow> doN {
     ne \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 hn;
     go \<leftarrow> SPECc1 ''add'' Not stop;
     SPECc2 ''and'' (\<and>) ne go })"

sepref_register wlive

sepref_def wlive_impl is "wlive" :: "(wss_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wlive_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

text \<open>Draining the queue: pop until the heap is empty.\<close>

definition wdcond :: "wbks \<Rightarrow> (bool, ecost) nrest" where
  "wdcond qm = (case qm of (bks, hk, hv, hn) \<Rightarrow> SPECc2 ''icmp_slt'' (<) 0 hn)"

definition wdbody :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wbks \<Rightarrow> (wbks, ecost) nrest" where
  "wdbody T r lt qm = doN { (p, qm) \<leftarrow> wpop T r lt qm; RETURN qm }"

sepref_register wdcond "wdbody TYPE('l::len2)"

sepref_def wdcond_impl is "wdcond" :: "(bstate_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wdcond_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wdbody_impl is "uncurry2 (PR_CONST (wdbody TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bstate_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a bstate_assn TYPE('l)"
  unfolding PR_CONST_def wdbody_def
  by sepref

definition wsloop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> wss \<Rightarrow> (wss, ecost) nrest" where
  "wsloop T r lt st to eid cst ua mass cap t x
     = monadic_WHILEIT (\<lambda>_. True) wlive (wstep T r lt st to eid cst ua mass cap t) x"

definition wdrain :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wbks \<Rightarrow> (wbks, ecost) nrest" where
  "wdrain T r lt qm = monadic_WHILEIT (\<lambda>_. True) wdcond (wdbody T r lt) qm"

sepref_register "wsloop TYPE('l::len2)" "wdrain TYPE('l::len2)"

sepref_def wsloop_impl is "uncurry10 (PR_CONST (wsloop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wss_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wss_assn TYPE('l)"
  unfolding PR_CONST_def wsloop_def
  by sepref

sepref_def wdrain_impl is "uncurry2 (PR_CONST (wdrain TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bstate_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a bstate_assn TYPE('l)"
  unfolding PR_CONST_def wdrain_def
  by sepref

text \<open>The search: label and mark the centre, push it, run the steps, then drain the queue so
  the workspace is empty again.\<close>

type_synonym wsr = "int list \<times> nat list \<times> wbks \<times> (nat \<times> nat) list \<times> bool \<times> nat"

definition wsearch :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> wbks \<Rightarrow> (wsr, ecost) nrest" where
  "wsearch T r lt st to eid cst ua mass cap t c b lab seen qm = doN {
     lab \<leftarrow> mop_array_upd lab c 0;
     seen \<leftarrow> mop_array_upd seen c t;
     qm \<leftarrow> wpush T r lt 0 (0, c) qm;
     pts \<leftarrow> mop_dempty (wpair_assn T) T;
     (lab, seen, l, qm, pts, bud, stop, ik) \<leftarrow> wsloop T r lt st to eid cst ua mass cap t (lab, seen, 0, qm, pts, b, False, 0);
     qm \<leftarrow> wdrain T r lt qm;
     RETURN (lab, seen, qm, pts, stop, ik) }"

abbreviation wsr_assn :: "'l::len2 itself \<Rightarrow> wsr \<Rightarrow> _ \<Rightarrow> assn" where
  "wsr_assn T \<equiv> array_assn (sint_assn' T) \<times>\<^sub>a array_assn (snat_assn' T) \<times>\<^sub>a bstate_assn T
     \<times>\<^sub>a bkt_assn T \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' T"

sepref_register "wsearch TYPE('l::len2)"

sepref_def wsearch_impl is "uncurry14 (PR_CONST (wsearch TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d *\<^sub>a (bstate_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wsr_assn TYPE('l)"
  unfolding PR_CONST_def wsearch_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

definition rg_cost :: "(char list, nat) acost" where
  "rg_cost = cost ''load'' 6 + cost ''ofs_ptr'' 6 + cost ''icmp_slt'' 2 + cost ''if'' 1 + cost ''add'' 2
     + cost ''icmp_sle'' 1 + cost ''icmp_eq'' 1 + cost ''or'' 1 + cost ''and'' 2"

definition rx_upd :: "(char list, nat) acost" where
  "rx_upd = cost ''if'' 1 + cost ''store'' 2 + cost ''ofs_ptr'' 2"

context search_ram
begin

lemma wrguard_spec:
  assumes e: "e < length to" and ua: "length ua = N" "\<forall>u<N. ok u \<longleftrightarrow> ua ! u"
    and lens: "length lab = N" "length seen = N" and nk: "int a + blen e \<in> sints LENGTH('l::len2)"
  shows "wrguard TYPE('l) to eid cst ua cap t a e lab seen \<le> SPECT (emb (\<lambda>(g, nk, u). u = to ! e \<and> nk = int a + blen e
      \<and> g = (ok (to ! e) \<and> int a + blen e \<le> cap \<and> (seen ! (to ! e) \<noteq> t \<or> int a + blen e < lab ! (to ! e))))
      (lift_acost rg_cost))"
proof -
  have u: "to ! e < N" "e < length eid" "eid ! e < length cst" using heads[OF e] csr(4) e by simp_all
  show ?thesis
    unfolding wrguard_def mop_array_nth_def mop_list_get_def SPECc2_def SPECc1_def wint_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule emb_leI)
      subgoal using ua u by (simp add: blen_def)
      unfolding rg_cost_def lift_acost_propagate lift_acost_cost
      apply sc_solve by (simp add: one_enat_def numeral_eq_enat)
    subgoal using u lens by simp
    subgoal using u lens by simp
    subgoal using u ua by simp
    subgoal using nk by (simp add: blen_def)
    subgoal
      apply (rule emb_leI)
      subgoal using ua u by (simp add: blen_def)
      unfolding rg_cost_def lift_acost_propagate lift_acost_cost
      apply sc_solve by (simp add: one_enat_def numeral_eq_enat)
    using e u ua lens nk by (simp_all add: blen_def)
qed


lemma rx_if_le: "rg_cost + cost ''if'' 1 \<le> rg_cost + rx_upd"
proof (rule acost_add_mono_nat[OF acost_le_refl])
  show "cost ''if'' 1 \<le> rx_upd" unfolding rx_upd_def by (auto simp: less_eq_acost_def cost_def plus_acost_alt zero_acost_def)
qed

lemma wrelax_simr:
  assumes inv: "rq_inv (a, bk, hp)" and rel: "brel (Suc K) qm (bk, hp)" and e: "e < length to"
    and ua: "length ua = N" "\<forall>u<N. ok u \<longleftrightarrow> ua ! u" and lens: "length lab = N" "length seen = N"
    and acap: "a \<le> nat cap" and C: "sconst B"
    and fit: "2 * B + 4 < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and rb: "size (recs bk) \<le> B" and Kx: "rg_cost + rx_upd \<le> Kx" "Kr \<le> Kx"
  shows "simr (\<lambda>(lab', seen', qm') s. lab' = fst s \<and> seen' = fst (snd s) \<and> brel (Suc K) qm' (snd (snd (snd s)))) Kx
     (rrelax a e (lab, seen, (a, bk, hp))) (wrelax TYPE('l) r lt to eid cst ua cap t a e (lab, seen, qm))"
proof -
  let ?u = "to ! e" and ?nk = "int a + blen e"
  let ?g = "ok ?u \<and> ?nk \<le> cap \<and> (seen ! ?u \<noteq> t \<or> ?nk < lab ! ?u)"
  let ?p = "rq_push (nat ?nk, ?u) (a, bk, hp)"
  have u: "?u < N" using heads[OF e] by simp
  have cB: "Suc K \<le> B" "2^w \<le> B" "nat cap + mag cst \<le> B" using C by (simp_all add: sconst_def)
  have bl: "0 \<le> blen e" "blen e \<le> int (mag cst)" using blen_mag[OF e] by (simp_all add: blen_def)
  have ms: "B < max_snat LENGTH('l)" using fit(1) by simp
  have nk0: "0 \<le> ?nk" using bl by simp
  have nkB: "?nk \<le> int B" using bl acap cB(3) cap by linarith
  have nkS: "?nk \<in> sints LENGTH('l)" using nk0 nkB ms by (intro wsints) simp
  have G: "wrguard TYPE('l) to eid cst ua cap t a e lab seen \<le> SPECT (emb (\<lambda>(g, nk, u). u = ?u \<and> nk = ?nk \<and> g = ?g)
      (lift_acost rg_cost))"
    by (rule wrguard_spec[OF e ua lens nkS])
  have fitw: "w < LENGTH('l)"
  proof -
    have "B < 2 ^ (LENGTH('l) - 1)" using ms by (simp add: max_snat_def)
    then have "(2::nat) ^ w < 2 ^ (LENGTH('l) - 1)" by (rule le_less_trans[OF cB(2)])
    then have "w < LENGTH('l) - 1" by (rule power_less_imp_less_exp[rotated]) simp
    then show ?thesis by simp
  qed
  have fx: "2 * Suc x < max_snat LENGTH('l)" if "x \<le> B" for x using that fit(1) by presburger
  have fitK: "2 * Suc K < max_snat LENGTH('l)" using cB(1) by (intro fx) simp
  have rbs: "2 * Suc (size (recs bk)) < max_snat LENGTH('l)" using rb by (rule fx)
  have T0: "ttime (rrelax a e (lab, seen, (a, bk, hp))) = 13 + (if ?g then ttime ?p + 2 else 0)"
    by (cases ?g) (auto simp: rrelax_def)
  have V0: "tval (rrelax a e (lab, seen, (a, bk, hp)))
      = (if ?g then (lab[?u := ?nk], seen[?u := t], tval ?p) else (lab, seen, (a, bk, hp)))"
    by (cases ?g) (auto simp: rrelax_def)
  have Kx1: "rg_cost + rx_upd \<le> 13 *m Kx" by (rule acost_le_trans_nat[OF Kx(1) acost_le_scale]) simp
  show ?thesis
  proof (cases ?g)
    case True
    have kx: "fst (nat ?nk, ?u) < 2^w" using True cap_w by simp
    have WS: "wpush TYPE('l) r lt a (nat ?nk, ?u) qm \<le> SPECT (emb (\<lambda>s'. brel (Suc K) s' (snd (tval ?p)))
        (lift_acost (ttime ?p *m Kr)))"
      using wpush_simr[OF inv kx rel fitw fit(2) fitK rbs] by (simp add: simr_def)
    have B: "wrelax TYPE('l) r lt to eid cst ua cap t a e (lab, seen, qm)
        \<le> SPECT (emb (\<lambda>(lab', seen', qm'). lab' = lab[?u := ?nk] \<and> seen' = seen[?u := t] \<and> brel (Suc K) qm' (snd (tval ?p)))
          (lift_acost (rg_cost + rx_upd + ttime ?p *m Kr)))"
      unfolding wrelax_def mop_array_upd_def mop_list_set_def wnat_def prod.case
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply (rule gwp_use_spec[OF G])
      subgoal premises p for y
      proof -
        obtain g nk v where y: "y = (g, nk, v)" by (cases y)
        have yv: "v = ?u" "nk = ?nk" "g = ?g" using p y by simp_all
        show ?thesis unfolding y prod.case yv using True
          apply (refine_vcg \<open>-\<close>)
          subgoal
            apply (rule gwp_use_spec[OF WS])
            apply (refine_vcg \<open>-\<close>)
            apply (rule emb_leI)
            subgoal by simp
            unfolding rx_upd_def lift_acost_propagate lift_acost_cost
            apply sc_solve
            by (simp add: sym_cost_simps)
          subgoal using nk0 by simp
          subgoal using u lens by simp
          subgoal using u lens by simp
          by simp
      qed
      done
    have C: "rg_cost + rx_upd + ttime ?p *m Kr \<le> ttime (rrelax a e (lab, seen, (a, bk, hp))) *m Kx"
    proof -
      have "rg_cost + rx_upd + ttime ?p *m Kr \<le> 13 *m Kx + (ttime ?p + 2) *m Kx"
        by (rule acost_add_mono_nat[OF Kx1 acost_le_trans_nat[OF costmult_mono_right[OF Kx(2)] costmult_mono_left]]) simp
      also have "\<dots> = (13 + (ttime ?p + 2)) *m Kx" by (simp only: costmult_add_left)
      also have "\<dots> = ttime (rrelax a e (lab, seen, (a, bk, hp))) *m Kx"
        by (rule arg_cong[where f = "\<lambda>n. n *m Kx"]) (use True in \<open>simp add: T0\<close>)
      finally show ?thesis .
    qed
    have V: "tval (rrelax a e (lab, seen, (a, bk, hp))) = (lab[?u := ?nk], seen[?u := t], tval ?p)"
      using V0 True by simp
    show ?thesis unfolding simr_def V using spec_weaken[OF B C]
      by (rule order_trans) (auto simp: le_fun_def emb'_def)
  next
    case False
    have B: "wrelax TYPE('l) r lt to eid cst ua cap t a e (lab, seen, qm)
        \<le> SPECT (emb (\<lambda>(lab', seen', qm'). lab' = lab \<and> seen' = seen \<and> qm' = qm) (lift_acost (rg_cost + cost ''if'' 1)))"
      unfolding wrelax_def prod.case
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply (rule gwp_use_spec[OF G])
      subgoal premises p for y
      proof -
        obtain g nk v where y: "y = (g, nk, v)" by (cases y)
        have yv: "v = ?u" "nk = ?nk" "g = ?g" using p y by simp_all
        show ?thesis unfolding y prod.case yv using False
          apply (refine_vcg \<open>-\<close>)
          subgoal by simp
          apply (rule emb_leI)
          subgoal by simp
          unfolding lift_acost_propagate lift_acost_cost
          apply sc_solve
          by (simp add: sym_cost_simps)
      qed
      done
    have T: "ttime (rrelax a e (lab, seen, (a, bk, hp))) = 13" unfolding T0 if_not_P[OF False] by simp
    have C: "rg_cost + cost ''if'' 1 \<le> ttime (rrelax a e (lab, seen, (a, bk, hp))) *m Kx"
      unfolding T by (rule acost_le_trans_nat[OF rx_if_le Kx1])
    have R: "brel (Suc K) qm (snd (snd (snd (lab, seen, (a, bk, hp)))))" using rel by simp
    have V: "tval (rrelax a e (lab, seen, (a, bk, hp))) = (lab, seen, (a, bk, hp))"
      unfolding V0 if_not_P[OF False] ..
    show ?thesis unfolding simr_def V using spec_weaken[OF B C] R
      by (elim order_trans) (auto simp: le_fun_def emb'_def)
  qed
qed


subsection \<open>Relaxing the edges of a vertex\<close>

lemma rfold_tfold0: "rfold a es = tfold0 (rrelax a) es"
proof (induction es)
  case Nil show ?case by (rule ext) simp
next
  case (Cons e es) show ?case by (rule ext) (simp add: Cons.IH)
qed

lemma rrelax_facts:
  assumes inv: "rq_inv (a, bk, hp)" and e: "e < length to" and lens: "length lab = N" "length seen = N"
  defines "x \<equiv> tval (rrelax a e (lab, seen, (a, bk, hp)))"
  shows "rq_inv (snd (snd x)) \<and> fst (snd (snd x)) = a \<and> size (recs (fst (snd (snd (snd x))))) \<le> Suc (size (recs bk))
    \<and> length (fst x) = N \<and> length (fst (snd x)) = N"
proof -
  let ?u = "to ! e" and ?nk = "int a + blen e"
  let ?g = "ok ?u \<and> ?nk \<le> cap \<and> (seen ! ?u \<noteq> t \<or> ?nk < lab ! ?u)"
  show ?thesis
  proof (cases ?g)
    case True
    have kv: "fst (nat ?nk, ?u) < 2^w" using True cap_w by simp
    have la: "a \<le> fst (nat ?nk, ?u)" using blen_nonneg[of e] by simp
    note P = rq_push_spec[OF inv kv la]
    have xv: "x = (lab[?u := ?nk], seen[?u := t], tval (rq_push (nat ?nk, ?u) (a, bk, hp)))"
      unfolding x_def using True by (simp add: rrelax_def)
    show ?thesis unfolding xv using P(1,2,3) lens by simp
  next
    case False
    have xv: "x = (lab, seen, (a, bk, hp))" unfolding x_def using False by (auto simp: rrelax_def)
    show ?thesis unfolding xv using inv lens by simp
  qed
qed

lemma rrelax_time: "0 < ttime (rrelax a e s)"
  by (cases s) (simp add: rrelax_def split: if_splits)

text \<open>The machine relation of a relaxation round, with the counted facts the next round needs:
  after \<open>k\<close> rounds the queue holds at most \<open>k\<close> more records.\<close>

definition rxrel :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wrx \<Rightarrow> int list \<times> nat list \<times> (nat, nat) rq \<Rightarrow> bool" where
  "rxrel a n m x s \<longleftrightarrow> (case x of (lab', seen', qm') \<Rightarrow> lab' = fst s \<and> seen' = fst (snd s) \<and> brel (Suc K) qm' (snd (snd (snd s))))
     \<and> rq_inv (snd (snd s)) \<and> fst (snd (snd s)) = a \<and> size (recs (fst (snd (snd (snd s))))) \<le> n + m
     \<and> length (fst s) = N \<and> length (fst (snd s)) = N"

lemma wrfold_spec:
  assumes v: "v < N" and inv: "rq_inv (a, bk, hp)" and rel: "brel (Suc K) qm (bk, hp)"
    and ua: "length ua = N" "\<forall>u<N. ok u \<longleftrightarrow> ua ! u" and lens: "length lab = N" "length seen = N"
    and acap: "a \<le> nat cap" and C: "sconst B"
    and fit: "2 * B + 4 < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and rb: "size (recs bk) + length (out_edges st v) \<le> B" and Kx: "rg_cost + rx_upd \<le> Kx" "Kr \<le> Kx" "wfR2 Kx"
  shows "wfor TYPE('l) (st ! v) (st ! Suc v) (\<lambda>e s. wrelax TYPE('l) r lt to eid cst ua cap t a e s) (lab, seen, qm)
     \<le> SPECT (emb (\<lambda>x. rxrel a (size (recs bk)) (length (out_edges st v)) x (tval (rfold a (out_edges st v) (lab, seen, (a, bk, hp)))))
        (lift_acost (ttime (rfold a (out_edges st v) (lab, seen, (a, bk, hp))) *m (Kx + for_it_cost) + for_exit_cost)))"
proof -
  let ?i = "st ! v" and ?j = "st ! Suc v" and ?s0 = "(lab, seen, (a, bk, hp))"
  have ij: "?i \<le> ?j" using csr(1,2) v by (intro sorted_nth_mono) auto
  have jN: "?j \<le> length to" using csr(1,2,3) v by (metis Suc_leI le_imp_less_Suc nth_mem sorted_nth_mono less_Suc_eq_le order.refl)
  have cB: "length to \<le> B" using C by (simp add: sconst_def)
  have jm: "?j < max_snat LENGTH('l)" using jN cB fit(1) by linarith
  have oe: "out_edges st v = [?i..<?j]" by (simp add: out_edges_def)
  have L: "wfor TYPE('l) ?i ?j (\<lambda>e s. wrelax TYPE('l) r lt to eid cst ua cap t a e s) (lab, seen, qm)
      \<le> SPECT (emb (\<lambda>x. rxrel a (size (recs bk)) (?j - ?i) x (tval (tfold0 (rrelax a) [?i..<?j] ?s0)))
        (lift_acost (ttime (tfold0 (rrelax a) [?i..<?j] ?s0) *m (Kx + for_it_cost) + for_exit_cost)))"
  proof (rule wfor_tfold0[where R = "rxrel a (size (recs bk))"])
    show "?i \<le> ?j" "?j < max_snat LENGTH('l)" by (rule ij, rule jm)
    show "rxrel a (size (recs bk)) 0 (lab, seen, qm) ?s0" using rel inv lens by (simp add: rxrel_def)
    show "wfR2 Kx" by (rule Kx(3))
    show "Kx + for_it_cost \<le> Kx + for_it_cost" by (rule acost_le_refl)
  next
    fix m assume "m < ?j - ?i"
    show "0 < ttime (rrelax a (?i + m) (fstate (rrelax a) [?i..<?j] ?s0 m))" by (rule rrelax_time)
  next
    fix m x assume m: "m < ?j - ?i" and R: "rxrel a (size (recs bk)) m x (fstate (rrelax a) [?i..<?j] ?s0 m)"
    obtain lab1 seen1 l1 bk1 hp1 where s1: "fstate (rrelax a) [?i..<?j] ?s0 m = (lab1, seen1, (l1, bk1, hp1))"
      by (metis prod.exhaust)
    obtain labm seenm qm1 where x: "x = (labm, seenm, qm1)" by (cases x)
    have R1: "labm = lab1" "seenm = seen1" "brel (Suc K) qm1 (bk1, hp1)" "rq_inv (l1, bk1, hp1)" "l1 = a"
      "size (recs bk1) \<le> size (recs bk) + m" "length lab1 = N" "length seen1 = N"
      using R by (auto simp: rxrel_def s1 x)
    have e: "?i + m < length to" using m jN by linarith
    have rb1: "size (recs bk1) \<le> B" using R1(6) rb m oe by simp
    note W = wrelax_simr[OF R1(4)[unfolded R1(5)] R1(3) e ua R1(7,8) acap C fit rb1 Kx(1,2)]
    note F = rrelax_facts[OF R1(4)[unfolded R1(5)] e R1(7,8)]
    show "simr (rxrel a (size (recs bk)) (Suc m)) Kx (rrelax a (?i + m) (fstate (rrelax a) [?i..<?j] ?s0 m))
        (wrelax TYPE('l) r lt to eid cst ua cap t a (?i + m) x)"
      unfolding s1 x R1(1,2,5) using W
      by (rule simr_rel) (use F R1(6) in \<open>auto simp: rxrel_def\<close>)
  qed
  show ?thesis using L unfolding oe rfold_tfold0 by simp
qed


subsection \<open>One step of the search\<close>

definition srel :: "wss \<Rightarrow> rstate \<Rightarrow> bool" where
  "srel x s \<longleftrightarrow> (case x of (lab', seen', l', qm, pts', bud', stop', ik') \<Rightarrow> case s of (lab, seen, q, pts, bud, inc) \<Rightarrow>
     lab' = lab \<and> seen' = seen \<and> l' = fst q \<and> brel (Suc K) qm (snd q) \<and> pts = map hrec pts' \<and> bud' = bud
     \<and> inc = (if stop' then Some (int ik') else None))"

lemma pts_len:
  assumes "binv b (lab, seen, h, pts, bud, None)"
  shows "length pts \<le> b"
proof -
  note F = binv_facts[OF assms]
  have m: "1 \<le> (case p of (k, x) \<Rightarrow> mass ! x)" if "p \<in> set pts" for p
  proof -
    obtain k x where p: "p = (k, x)" by (cases p)
    have "x \<in> set (map snd pts)" using that p by force
    then have "x < N" using F(13) by auto
    then show ?thesis using degrees[of x] p by simp
  qed
  have "sum_list (map (\<lambda>_. 1::nat) pts) \<le> sum_list (map (\<lambda>(k, x). mass ! x) pts)"
    by (rule sum_list_mono) (use m in auto)
  then show ?thesis using F(16) by (simp add: sum_list_triv)
qed

lemma rstep_cases:
  fixes lab :: "int list" and seen :: "nat list"
  assumes q: "q = (l, bk, hp)" and pop: "tval (rq_pop (l, bk, hp)) = ((a, v), q')"
  defines "rf \<equiv> rfold a (out_edges st v) (lab, seen, q')"
  shows "int a \<noteq> lab ! v \<Longrightarrow> tval (rstep (lab, seen, q, pts, bud, None)) = (lab, seen, q', pts, bud, None)
      \<and> ttime (rstep (lab, seen, q, pts, bud, None)) = ttime (rq_pop (l, bk, hp)) + 2"
    "int a = lab ! v \<Longrightarrow> bud < mass ! v \<Longrightarrow> tval (rstep (lab, seen, q, pts, bud, None)) = (lab, seen, q', pts, bud, Some (int a))
      \<and> ttime (rstep (lab, seen, q, pts, bud, None)) = ttime (rq_pop (l, bk, hp)) + 4"
    "int a = lab ! v \<Longrightarrow> \<not> bud < mass ! v \<Longrightarrow> tval (rstep (lab, seen, q, pts, bud, None))
        = (fst (tval rf), fst (snd (tval rf)), snd (snd (tval rf)), pts @ [(int a, v)], bud - mass ! v, None)
      \<and> ttime (rstep (lab, seen, q, pts, bud, None)) = ttime (rq_pop (l, bk, hp)) + 11 + ttime rf"
  by (simp_all add: rstep_def q pop rf_def)

end

text \<open>The search's cost vector \<open>Ks\<close>: a relaxation round (\<open>Kx\<close>, which holds the queue's
  \<open>Kr\<close>), and each straight-line block of a step, of a loop test and of the set-up.\<close>

definition blk_fresh :: "(char list, nat) acost" where
  "blk_fresh = cost ''load'' 1 + cost ''ofs_ptr'' 1 + cost ''icmp_eq'' 1 + cost ''if'' 1"

definition blk_short :: "(char list, nat) acost" where
  "blk_short = cost ''load'' 1 + cost ''ofs_ptr'' 1 + cost ''icmp_slt'' 1 + cost ''if'' 1"

definition blk_settle :: "(char list, nat) acost" where
  "blk_settle = cost ''load'' 2 + cost ''ofs_ptr'' 2 + cost ''add'' 1 + cost ''sub'' 1 + for_exit_cost + dpush_acost"

definition Kx :: "(char list, nat) acost" where "Kx = Kr + (rg_cost + rx_upd)"

definition blk_cond :: "(char list, nat) acost" where
  "blk_cond = cost ''icmp_slt'' 1 + cost ''add'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''call'' 1"

definition blk_dcond :: "(char list, nat) acost" where
  "blk_dcond = cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1"

definition blk_init :: "(char list, nat) acost" where
  "blk_init = cost ''store'' 2 + cost ''ofs_ptr'' 2 + cost'_narray_new 0"

definition Ks :: "(char list, nat) acost" where
  "Ks = Kx + for_it_cost + (blk_fresh + (blk_short + (blk_settle + (blk_cond + (blk_dcond + blk_init)))))"

method ks_le = (unfold Ks_def Kx_def, (rule acost_le_add_nat acost_le_refl acost_le_add_left acost_le_add_left_trans acost_le_add_right_trans)+)

lemma Kx_Kr: "Kr \<le> Kx" unfolding Kx_def by (rule acost_le_add_nat)
lemma Kx_rg: "rg_cost + rx_upd \<le> Kx" unfolding Kx_def by (rule acost_le_add_left)
lemma wfR2_Kx: "wfR2 Kx" unfolding Kx_def rg_cost_def rx_upd_def using wfR2_Kr by simp
lemma Ks_Kx: "Kx + for_it_cost \<le> Ks" unfolding Ks_def by (rule acost_le_add_nat)
lemma Ks_Kr: "Kr \<le> Ks" by ks_le
lemma Ks_fresh: "blk_fresh \<le> Ks" by ks_le
lemma Ks_short: "blk_short \<le> Ks" by ks_le
lemma Ks_settle: "blk_settle \<le> Ks" by ks_le
lemma Ks_cond: "blk_cond \<le> Ks" by ks_le
lemma Ks_dcond: "blk_dcond \<le> Ks" by ks_le
lemma Ks_init: "blk_init \<le> Ks" by ks_le
lemma costmult_one: "1 *m (X :: ('x, nat) acost) = X" by (cases X) (simp add: costmult_def)

context search_ram
begin

lemma wstep_simr:
  assumes R: "rrel b s" and Lv: "rlive s" and S: "srel x s" and M: "rmeas s \<le> Suc b" and bB: "b \<le> B"
    and ua: "length ua = N" "\<forall>u<N. ok u \<longleftrightarrow> ua ! u" and ml: "length mass = N" and C: "sconst B"
    and fit: "2 * B + 4 < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
  shows "simr srel Ks (rstep s) (wstep TYPE('l) r lt st to eid cst ua mass cap t x)"
proof -
  obtain lab seen q pts bud inc where s: "s = (lab, seen, q, pts, bud, inc)" by (cases s)
  obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
  obtain lab' seen' l' qm pts' bud' stop' ik' where x: "x = (lab', seen', l', qm, pts', bud', stop', ik')"
    by (rule split8)
  have inc: "inc = None" and hp: "hp \<noteq> Tree.Leaf" using Lv by (simp_all add: rlive_def s q)
  have inv: "rq_inv (l, bk, hp)" and lens: "length lab = N" "length seen = N" using R by (simp_all add: rrel_def s q)
  obtain h where I: "binv b (lab, seen, h, pts, bud, None)" using R by (auto simp: rrel_def s q inc)
  have X: "lab' = lab" "seen' = seen" "l' = l" "brel (Suc K) qm (bk, hp)" "pts = map hrec pts'" "bud' = bud" "\<not> stop'"
    using S by (auto simp: srel_def x s q inc split: if_splits)
  have ne: "recs bk \<noteq> {#}" using empty_heap[OF inv] hp by simp
  have cB: "Suc K \<le> B" "2^w \<le> B" "N \<le> B" using C by (simp_all add: sconst_def)
  have ms: "B < max_snat LENGTH('l)" using fit(1) by simp
  have fx: "2 * Suc n < max_snat LENGTH('l)" if "n \<le> B" for n using that fit(1) by presburger
  have fitw: "w < LENGTH('l)"
  proof -
    have "B < 2 ^ (LENGTH('l) - 1)" using ms by (simp add: max_snat_def)
    then have "(2::nat) ^ w < 2 ^ (LENGTH('l) - 1)" by (rule le_less_trans[OF cB(2)])
    then have "w < LENGTH('l) - 1" by (rule power_less_imp_less_exp[rotated]) simp
    then show ?thesis by simp
  qed
  have fitK: "2 * Suc K < max_snat LENGTH('l)" using cB(1) by (intro fx) simp
  have rm: "size (recs bk) + bud \<le> Suc b" using M by (simp add: rmeas_def s q)
  have rbp: "2 * size (recs bk) < max_snat LENGTH('l)" using rm bB fit(1) by presburger
  obtain a v q' where pop: "tval (rq_pop (l, bk, hp)) = ((a, v), q')" by (metis prod.exhaust)
  note P = rq_pop_spec[OF inv ne]
  have P1: "(a, v) \<in># recs bk" "rq_inv q'" "fst q' = a" "recs (fst (snd q')) + {#(a, v)#} = recs bk"
    using P(1,3,4,5) pop by simp_all
  obtain bk' hp' where q': "q' = (a, bk', hp')" using P1(3) by (cases q') auto
  have av: "int a \<le> cap" "v < N" using rrel_recs[OF R[unfolded s q inc] P1(1)] by simp_all
  have acap: "a \<le> nat cap" using av(1) by linarith
  have sz: "size (recs bk') + 1 = size (recs bk)" using arg_cong[OF P1(4), of size] q' by simp
  have PS: "wpop TYPE('l) r lt qm \<le> SPECT (emb (\<lambda>y. fst y = (a, v) \<and> brel (Suc K) (snd y) (bk', hp'))
      (lift_acost (ttime (rq_pop (l, bk, hp)) *m Kr)))"
    using wpop_simr[OF inv ne X(4) fitw fit(2) fitK rbp] by (simp add: simr_def prel_def pop q')
  let ?rf = "rfold a (out_edges st v) (lab, seen, q')"
  let ?Tp = "ttime (rq_pop (l, bk, hp))"
  have RF: "wfor TYPE('l) (st ! v) (st ! (v + 1)) (wrelax TYPE('l) r lt to eid cst ua cap t a) (lab, seen, qm2)
      \<le> SPECT (emb (\<lambda>z. rxrel a (size (recs bk')) (length (out_edges st v)) z (tval ?rf))
        (lift_acost (ttime ?rf *m (Kx + for_it_cost) + for_exit_cost)))"
    if "\<not> bud < mass ! v" "brel (Suc K) qm2 (bk', hp')" for qm2
  proof -
    have "length (out_edges st v) < mass ! v" using degrees[OF av(2)] by (simp add: deg_def)
    then have "size (recs bk') + length (out_edges st v) \<le> B" using that(1) sz rm bB by linarith
    note W = wrfold_spec[OF av(2) P1(2)[unfolded q'] that(2) ua lens acap C fit this Kx_rg Kx_Kr wfR2_Kx]
    show ?thesis using W unfolding q' by simp
  qed
  have pl: "length pts' + length pts' + 1 < max_snat LENGTH('l)"
    using pts_len[OF I] X(5) bB fit(1) by simp
  let ?tg = "?Tp *m Kr + blk_fresh + (if int a = lab ! v then blk_short
      + (if bud < mass ! v then 0 else blk_settle + ttime ?rf *m (Kx + for_it_cost)) else 0)"
  have B: "wstep TYPE('l) r lt st to eid cst ua mass cap t x \<le> SPECT (emb (\<lambda>x'. srel x' (tval (rstep s))) (lift_acost ?tg))"
    unfolding x X(1,2,3,6) wstep_def prod.case mop_array_nth_def mop_list_get_def SPECc2_def wint_def mop_dpush_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF PS])
    subgoal premises p for y
    proof -
      obtain pm qm2 where y: "y = (pm, qm2)" by (cases y)
      have Y: "pm = (a, v)" "brel (Suc K) qm2 (bk', hp')" using p y by simp_all
      show ?thesis unfolding y Y(1) prod.case
        apply (refine_vcg \<open>-\<close>)
        subgoal premises pp
          apply (rule emb_leI)
          subgoal using rstep_cases(2)[OF q pop pp(2,4), of seen pts] Y(2) X(5,7) by (simp add: s inc srel_def q')
          unfolding if_P[OF pp(2)] if_P[OF pp(4)] blk_fresh_def blk_short_def lift_acost_propagate lift_acost_cost
          apply sc_solve
          by (simp add: sym_cost_simps lift_acost_zero)
        subgoal premises pp
          apply (rule gwp_use_spec[OF RF[OF pp(4) Y(2)]])
          subgoal premises pz for z
          proof -
            obtain lab2 seen2 qm3 where z: "z = (lab2, seen2, qm3)" by (cases z)
            have Z: "lab2 = fst (tval ?rf)" "seen2 = fst (snd (tval ?rf))" "brel (Suc K) qm3 (snd (snd (snd (tval ?rf))))"
              "fst (snd (snd (tval ?rf))) = a"
              using pz unfolding z by (simp_all add: rxrel_def)
            show ?thesis unfolding z prod.case
              apply (refine_vcg \<open>-\<close>)
              apply (rule emb_leI)
              subgoal using rstep_cases(3)[OF q pop pp(2,4), of seen pts] Z X(5,7)
                by (simp add: s inc srel_def hrec_def)
              subgoal
                unfolding if_P[OF pp(2)] if_not_P[OF pp(4)] blk_fresh_def blk_short_def blk_settle_def
                  lift_acost_propagate lift_acost_cost
                apply sc_solve
                by (simp add: sym_cost_simps lift_acost_zero)
              using pl by simp
          qed
          done
        subgoal using av csr(1) by simp
        subgoal using av cB ms by simp
        subgoal using av csr(1) by simp
        subgoal using av ml by simp
        subgoal premises pp
          apply (rule emb_leI)
          subgoal using rstep_cases(1)[OF q pop pp(2), of seen pts bud] Y(2) X(5,7) by (simp add: s inc srel_def q')
          unfolding if_not_P[OF pp(2)] blk_fresh_def lift_acost_propagate lift_acost_cost
          apply sc_solve
          by (simp add: sym_cost_simps lift_acost_zero)
        subgoal using av lens by simp
        done
    qed
    done
  have Cst: "?tg \<le> ttime (rstep s) *m Ks"
  proof (cases "int a = lab ! v")
    case False
    note rc = rstep_cases(1)[OF q pop False, of seen pts bud]
    have "?tg = ?Tp *m Kr + blk_fresh" using False by simp
    also have "\<dots> \<le> ?Tp *m Ks + 1 *m Ks"
      by (intro acost_add_mono_nat costmult_mono_right Ks_Kr) (simp add: costmult_one Ks_fresh)
    also have "\<dots> = (?Tp + 1) *m Ks" by (simp only: costmult_add_left)
    also have "\<dots> \<le> ttime (rstep s) *m Ks" using rc by (intro costmult_mono_left) (simp add: s inc)
    finally show ?thesis .
  next
    case fresh: True
    show ?thesis
    proof (cases "bud < mass ! v")
      case True
      note rc = rstep_cases(2)[OF q pop fresh True, of seen pts]
      have "?tg = ?Tp *m Kr + blk_fresh + blk_short" using fresh True by simp
      also have "\<dots> \<le> ?Tp *m Ks + 1 *m Ks + 1 *m Ks"
        by (intro acost_add_mono_nat costmult_mono_right Ks_Kr) (simp_all add: costmult_one Ks_fresh Ks_short)
      also have "\<dots> = (?Tp + 1 + 1) *m Ks" by (simp only: costmult_add_left)
      also have "\<dots> \<le> ttime (rstep s) *m Ks" using rc by (intro costmult_mono_left) (simp add: s inc)
      finally show ?thesis .
    next
      case False
      note rc = rstep_cases(3)[OF q pop fresh False, of seen pts]
      have "?tg = ?Tp *m Kr + blk_fresh + (blk_short + (blk_settle + ttime ?rf *m (Kx + for_it_cost)))"
        using fresh False by simp
      also have "\<dots> \<le> ?Tp *m Ks + 1 *m Ks + (1 *m Ks + (1 *m Ks + ttime ?rf *m Ks))"
        by (intro acost_add_mono_nat costmult_mono_right Ks_Kr Ks_Kx) (simp_all add: costmult_one Ks_fresh Ks_short Ks_settle)
      also have "\<dots> = (?Tp + 1 + (1 + (1 + ttime ?rf))) *m Ks" by (simp only: costmult_add_left)
      also have "\<dots> \<le> ttime (rstep s) *m Ks" using rc by (intro costmult_mono_left) (simp add: s inc)
      finally show ?thesis .
    qed
  qed
  show ?thesis unfolding simr_def using B Cst by (rule spec_weaken)
qed


subsection \<open>The search loop and the drain\<close>

lemma hrel_hn: "hrel C (hk, hv, hn) hp \<Longrightarrow> hn = size hp"
proof -
  assume H: "hrel C (hk, hv, hn) hp"
  have l: "length (hlist hk hv hn) = hn" using H by (simp add: hrel_def length_hlist)
  have "size (mset (hlist hk hv hn)) = size (mset_tree hp)" using H by (simp add: hrel_def)
  then show "hn = size hp" using l by (simp add: size_mset_tree)
qed

lemma size_leaf: "(0 < size (hp :: 'a tree)) = (hp \<noteq> Tree.Leaf)" by (cases hp) simp_all

lemma wlive_spec:
  assumes "srel x s"
  shows "wlive x \<le> SPECT [rlive s \<mapsto> lift_acost (cost ''icmp_slt'' 1 + cost ''add'' 1 + cost ''and'' 1)]"
proof -
  obtain lab' seen' l' qm pts' bud' stop' ik' where x: "x = (lab', seen', l', qm, pts', bud', stop', ik')"
    by (rule split8)
  obtain bks hk hv hn where qm: "qm = (bks, hk, hv, hn)" by (cases qm)
  obtain lab seen q pts bud inc where s: "s = (lab, seen, q, pts, bud, inc)" by (cases s)
  obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
  have H: "hrel (Suc K) (hk, hv, hn) hp" and st: "inc = (if stop' then Some (int ik') else None)"
    using assms by (simp_all add: srel_def x s q qm brel_def)
  have hn: "hn = size hp" by (rule hrel_hn[OF H])
  have g: "(0 < hn \<and> \<not> stop') = rlive s" using st size_leaf[of hp] by (cases stop') (auto simp: rlive_def s q hn)
  show ?thesis unfolding x qm wlive_def prod.case SPECc1_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using g by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)
qed

lemma wsloop_simr:
  assumes R0: "rrel b s0" and S0: "srel x0 s0" and M0: "rmeas s0 \<le> Suc b" and bB: "b \<le> B"
    and ua: "length ua = N" "\<forall>u<N. ok u \<longleftrightarrow> ua ! u" and ml: "length mass = N" and C: "sconst B"
    and fit: "2 * B + 4 < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
  shows "simr (\<lambda>x s. srel x s \<and> rrel b s \<and> rmeas s \<le> Suc b) Ks (twhile 3 rlive rstep s0)
    (wsloop TYPE('l) r lt st to eid cst ua mass cap t x0)"
  unfolding wsloop_def
proof (rule twhile_simrel)
  have "\<exists>s'. while_option rlive (\<lambda>s. tval (rstep s)) s0 = Some s'"
  proof (rule wf_while_option_Some[where P = "rrel b"])
    show "wf {(s', s). (rrel b s \<and> rlive s) \<and> s' = tval (rstep s)}"
      by (rule wf_subset[OF wf_measure[of rmeas]]) (auto dest: rstep_spec(2))
    show "rrel b (tval (rstep s))" if "rrel b s" "rlive s" for s using rstep_spec(1)[OF that] .
  qed (rule R0)
  then show "while_option rlive (\<lambda>s. tval (rstep s)) s0 \<noteq> None" by auto
  show "srel x0 s0 \<and> rrel b s0 \<and> rmeas s0 \<le> Suc b" using S0 R0 M0 by simp
  show "wlive x \<le> SPECT [rlive s \<mapsto> lift_acost (cost ''icmp_slt'' 1 + cost ''add'' 1 + cost ''and'' 1)]"
    if "srel x s \<and> rrel b s \<and> rmeas s \<le> Suc b" for x s using that by (intro wlive_spec) simp
  show "cost ''icmp_slt'' 1 + cost ''add'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> 3 *m Ks"
    using acost_le_trans_nat[OF Ks_cond acost_le_scale[of 3 Ks]] by (simp add: blk_cond_def)
next
  fix x s assume a: "srel x s \<and> rrel b s \<and> rmeas s \<le> Suc b" and L: "rlive s"
  have a1: "srel x s" "rrel b s" "rmeas s \<le> Suc b" using a by simp_all
  note W = wstep_simr[OF a1(2) L a1(1) a1(3) bB ua ml C fit]
  note F = rstep_spec[OF a1(2) L]
  show "simr (\<lambda>x s. srel x s \<and> rrel b s \<and> rmeas s \<le> Suc b) Ks (rstep s) (wstep TYPE('l) r lt st to eid cst ua mass cap t x)"
    using W by (rule simr_rel) (use F a1 in auto)
qed

definition drel :: "nat \<Rightarrow> wbks \<Rightarrow> (nat, nat) rq \<Rightarrow> bool" where
  "drel n qm q \<longleftrightarrow> brel (Suc K) qm (snd q) \<and> rq_inv q \<and> size (recs (fst (snd q))) \<le> n"

lemma wdcond_spec:
  assumes "drel n qm q"
  shows "wdcond qm \<le> SPECT [(snd (snd q) \<noteq> Tree.Leaf) \<mapsto> lift_acost (cost ''icmp_slt'' 1)]"
proof -
  obtain bks hk hv hn where qm: "qm = (bks, hk, hv, hn)" by (cases qm)
  obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
  have H: "hrel (Suc K) (hk, hv, hn) hp" using assms by (simp add: drel_def brel_def qm q)
  have g: "(0 < hn) = (snd (snd q) \<noteq> Tree.Leaf)" using hrel_hn[OF H] size_leaf[of hp] by (simp add: q)
  show ?thesis unfolding qm wdcond_def prod.case SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using g by (simp add: lift_acost_propagate lift_acost_cost one_enat_def)
qed

lemma wdrain_simr:
  assumes D0: "drel n qm q" and n: "2 * n < max_snat LENGTH('l::len2)"
    and fit: "w < LENGTH('l)" "2 ^ r < max_snat LENGTH('l)" "2 * Suc K < max_snat LENGTH('l)"
  shows "simr (drel n) Ks (rdrain q) (wdrain TYPE('l) r lt qm)"
  unfolding rdrain_def wdrain_def
proof (rule twhile_simrel)
  define f :: "(nat, nat) rq \<Rightarrow> (nat, nat) rq tick" where "f = (\<lambda>q. do { res \<leftarrow> rq_pop q; tret (snd res) })"
  have fv: "rq_inv (tval (f q)) \<and> size (recs (fst (snd (tval (f q))))) < size (recs (fst (snd q)))"
    if "rq_inv q" "snd (snd q) \<noteq> Tree.Leaf" for q
  proof -
    obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
    have inv: "rq_inv (l, bk, hp)" using that(1) q by simp
    have ne: "recs bk \<noteq> {#}" using empty_heap[OF inv] that(2) q by simp
    note P = rq_pop_spec[OF inv ne]
    have "size (recs bk) = Suc (size (recs (fst (snd (snd (tval (rq_pop (l, bk, hp))))))))"
      using arg_cong[OF P(5), of size] by simp
    then show ?thesis using P(3) by (simp add: f_def q)
  qed
  have "\<exists>q'. while_option (\<lambda>q. snd (snd q) \<noteq> Tree.Leaf) (\<lambda>q. tval (f q)) q = Some q'"
  proof (rule wf_while_option_Some[where P = rq_inv])
    show "wf {(q', q). (rq_inv q \<and> snd (snd q) \<noteq> Tree.Leaf) \<and> q' = tval (f q)}"
      by (rule wf_subset[OF wf_measure[of "\<lambda>q. size (recs (fst (snd q)))"]]) (auto dest: fv)
    show "rq_inv (tval (f q))" if "rq_inv q" "snd (snd q) \<noteq> Tree.Leaf" for q using fv[OF that] by simp
  qed (use D0 in \<open>simp add: drel_def\<close>)
  then show "while_option (\<lambda>q. snd (snd q) \<noteq> Tree.Leaf) (\<lambda>q. tval (do { res \<leftarrow> rq_pop q; tret (snd res) })) q \<noteq> None"
    by (auto simp: f_def)
  show "drel n qm q" by (rule D0)
  show "wdcond qm' \<le> SPECT [(snd (snd q') \<noteq> Tree.Leaf) \<mapsto> lift_acost (cost ''icmp_slt'' 1)]" if "drel n qm' q'" for qm' q'
    using that by (rule wdcond_spec)
  show "cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> 2 *m Ks"
    using acost_le_trans_nat[OF Ks_dcond acost_le_scale[of 2 Ks]] by (simp add: blk_dcond_def)
next
  fix qm' q' assume D: "drel n qm' q'" and L: "snd (snd q') \<noteq> Tree.Leaf"
  obtain l bk hp where q: "q' = (l, bk, hp)" by (cases q')
  have rel: "brel (Suc K) qm' (bk, hp)" and inv: "rq_inv (l, bk, hp)" and sz: "size (recs bk) \<le> n"
    using D by (simp_all add: drel_def q)
  have ne: "recs bk \<noteq> {#}" using empty_heap[OF inv] L q by simp
  have rb: "2 * size (recs bk) < max_snat LENGTH('l)" using sz n by linarith
  note P = rq_pop_spec[OF inv ne]
  have PS: "wpop TYPE('l) r lt qm' \<le> SPECT (emb (\<lambda>y. fst y = fst (tval (rq_pop (l, bk, hp)))
        \<and> brel (Suc K) (snd y) (snd (snd (tval (rq_pop (l, bk, hp))))))
      (lift_acost (ttime (rq_pop (l, bk, hp)) *m Kr)))"
    using wpop_simr[OF inv ne rel fit rb] by (simp add: simr_def prel_def)
  have B: "wdbody TYPE('l) r lt qm' \<le> SPECT (emb (\<lambda>y. brel (Suc K) y (snd (snd (tval (rq_pop (l, bk, hp))))))
      (lift_acost (ttime (rq_pop (l, bk, hp)) *m Kr)))"
    unfolding wdbody_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF PS])
    subgoal premises p for y
    proof -
      obtain pm qm2 where y: "y = (pm, qm2)" by (cases y)
      have Y: "brel (Suc K) qm2 (snd (snd (tval (rq_pop (l, bk, hp)))))" using p y by simp
      show ?thesis unfolding y prod.case
        apply (refine_vcg \<open>-\<close>)
        apply (rule emb_leI)
        subgoal using Y by simp
        by (simp add: lift_acost_propagate lift_acost_cost)
    qed
    done
  have sz': "size (recs (fst (snd (snd (tval (rq_pop (l, bk, hp))))))) \<le> n"
    using arg_cong[OF P(5), of size] sz by simp
  show "simr (drel n) Ks (do { res \<leftarrow> rq_pop q'; tret (snd res) }) (wdbody TYPE('l) r lt qm')"
    unfolding simr_def q using spec_weaken[OF B costmult_mono_right[OF Ks_Kr]]
    by (rule order_trans) (use P(3) sz' in \<open>auto simp: le_fun_def emb'_def drel_def\<close>)
qed


subsection \<open>The search\<close>

lemma fit_facts:
  assumes C: "sconst B" and fit: "2 * B + 4 < max_snat LENGTH('l::len2)"
  shows "w < LENGTH('l)" "2 * Suc K < max_snat LENGTH('l)"
proof -
  have cB: "Suc K \<le> B" "2^w \<le> B" using C by (simp_all add: sconst_def)
  have "B < 2 ^ (LENGTH('l) - 1)" using fit by (simp add: max_snat_def)
  then have "(2::nat) ^ w < 2 ^ (LENGTH('l) - 1)" by (rule le_less_trans[OF cB(2)])
  then have "w < LENGTH('l) - 1" by (rule power_less_imp_less_exp[rotated]) simp
  then show "w < LENGTH('l)" by simp
  have fx: "2 * Suc n < max_snat LENGTH('l)" if "n \<le> B" for n using that fit by presburger
  show "2 * Suc K < max_snat LENGTH('l)" using cB(1) by (intro fx) simp
qed

definition wsrel :: "wsr \<Rightarrow> int list \<times> nat list \<times> (nat, nat) rq \<times> helem list \<times> int option \<Rightarrow> bool" where
  "wsrel x s \<longleftrightarrow> (case x of (lab', seen', qm, pts', stop, ik) \<Rightarrow> case s of (lab, seen, q, pts, inc) \<Rightarrow>
     lab' = lab \<and> seen' = seen \<and> brel (Suc K) qm (snd q) \<and> pts = map hrec pts' \<and> inc = (if stop then Some (int ik) else None))"

theorem wsearch_simr:
  fixes b :: nat
  assumes len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen ! v < t"
    and Q: "rq_inv q" "recs (fst (snd q)) = {#}" "fst q = 0" and rel: "brel (Suc K) qm (snd q)"
    and bB: "b \<le> B" and ua: "length ua = N" "\<forall>u<N. ok u \<longleftrightarrow> ua ! u" and ml: "length mass = N" and C: "sconst B"
    and fit: "2 * B + 4 < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
  shows "simr wsrel Ks (rsearch b lab seen q) (wsearch TYPE('l) r lt st to eid cst ua mass cap t c b lab seen qm)"
proof -
  obtain l0 bk0 hp0 where q3: "q = (l0, bk0, hp0)" by (cases q)
  have q: "q = (0, bk0, hp0)" using q3 Q(3) by simp
  have inv0: "rq_inv (0, bk0, hp0)" and e0: "recs bk0 = {#}" using Q q by simp_all
  note fw = fit_facts[OF C fit(1)]
  have kv0: "fst (0::nat, c) < 2^w" by simp
  have le0: "(0::nat) \<le> fst (0::nat, c)" by simp
  have rel0: "brel (Suc K) qm (bk0, hp0)" using rel q by simp
  have two: "2 < max_snat LENGTH('l)" using fit(1) by linarith
  have rb0: "2 * Suc (size (recs bk0)) < max_snat LENGTH('l)" using two e0 by simp
  have nb: "2 * Suc b < max_snat LENGTH('l)" using bB fit(1) by presburger
  note P = rq_push_spec[OF inv0 kv0 le0]
  let ?q1 = "tval (rq_push (0, c) (0, bk0, hp0))"
  let ?s0 = "(lab[c := 0], seen[c := t], ?q1, [] :: helem list, b, None :: int option)"
  let ?Tp = "ttime (rq_push (0, c) (0, bk0, hp0))"
  have r1: "recs (fst (snd ?q1)) = {#(0, c)#}" using P(3) e0 by simp
  have nt: "\<forall>v<N. seen ! v \<noteq> t" using old by (simp add: less_imp_neq)
  have B0: "binv b (lab[c := 0], seen[c := t], [(0, c)], [], b, None)" by (rule binit[OF len nt])
  have mk0: "\<forall>v<N. seen[c := t] ! v \<le> t"
  proof (intro allI impI)
    fix v assume v: "v < N"
    show "seen[c := t] ! v \<le> t"
    proof (cases "v = c")
      case True then show ?thesis using v len(2) by simp
    next
      case False then show ?thesis using old v by (simp add: less_imp_le)
    qed
  qed
  have R0: "rrel b ?s0" unfolding rrel_def prod.case option.case
  proof (intro conjI)
    show "\<exists>h. binv b (lab[c := 0], seen[c := t], h, [], b, None) \<and> mset h = image_mset hrec (recs (fst (snd ?q1)))"
      using B0 r1 by (intro exI[of _ "[(0, c)]"]) simp
  qed (use P(1) len mk0 in simp_all)
  have M0: "rmeas ?s0 \<le> Suc b" using r1 by (simp add: rmeas_def)
  let ?W = "twhile 3 rlive rstep ?s0"
  obtain labF seenF qF ptsF budF incF where sF: "tval ?W = (labF, seenF, qF, ptsF, budF, incF)" by (metis prod.exhaust)
  let ?TD = "ttime (rdrain qF)"
  have PS: "wpush TYPE('l) r lt 0 (0, c) qm \<le> SPECT (emb (\<lambda>s'. brel (Suc K) s' (snd ?q1)) (lift_acost (?Tp *m Kr)))"
    using wpush_simr[OF inv0 kv0 rel0 fw(1) fit(2) fw(2) rb0] by (simp add: simr_def)
  have LS: "wsloop TYPE('l) r lt st to eid cst ua mass cap t x0 \<le> SPECT (emb (\<lambda>x. srel x (labF, seenF, qF, ptsF, budF, incF)
      \<and> rrel b (labF, seenF, qF, ptsF, budF, incF) \<and> rmeas (labF, seenF, qF, ptsF, budF, incF) \<le> Suc b) (lift_acost (ttime ?W *m Ks)))"
    if "srel x0 ?s0" for x0
    using wsloop_simr[OF R0 that M0 bB ua ml C fit] sF by (simp add: simr_def)
  have DS: "wdrain TYPE('l) r lt qm' \<le> SPECT (emb (\<lambda>y. drel (Suc b) y (tval (rdrain qF))) (lift_acost (?TD *m Ks)))"
    if "drel (Suc b) qm' qF" for qm'
    using wdrain_simr[OF that nb fw(1) fit(2) fw(2)] by (simp add: simr_def)
  have tm: "ttime (rsearch b lab seen q) = 3 + ?Tp + ttime ?W + ?TD"
    using sF q by (simp add: rsearch_def)
  have rv: "tval (rsearch b lab seen q) = (labF, seenF, (0, snd (tval (rdrain qF))), ptsF, incF)"
    using sF q by (simp add: rsearch_def)
  let ?tg = "blk_init + ?Tp *m Kr + ttime ?W *m Ks + ?TD *m Ks"
  have B: "wsearch TYPE('l) r lt st to eid cst ua mass cap t c b lab seen qm
      \<le> SPECT (emb (\<lambda>x. wsrel x (tval (rsearch b lab seen q))) (lift_acost ?tg))"
    unfolding wsearch_def mop_array_upd_def mop_list_set_def mop_dempty_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF PS])
    apply (refine_vcg \<open>-\<close>)
    subgoal premises p for qm1 ys
    proof -
      have S0: "srel (lab[c := 0], seen[c := t], 0, qm1, ys, b, False, 0) ?s0"
        using p(3,4) P(2) by (simp add: srel_def)
      show ?thesis
        apply (rule gwp_use_spec[OF LS[OF S0]])
        subgoal premises pl for xF
        proof -
          obtain labX seenX lX qmX ptsX budX stopX ikX where xF: "xF = (labX, seenX, lX, qmX, ptsX, budX, stopX, ikX)"
            by (rule split8)
          have XS: "labX = labF" "seenX = seenF" "brel (Suc K) qmX (snd qF)" "ptsF = map hrec ptsX"
              "incF = (if stopX then Some (int ikX) else None)"
            using pl unfolding xF by (simp_all add: srel_def)
          have invF: "rq_inv qF" using pl by (simp add: rrel_def)
          have D0: "drel (Suc b) qmX qF" using pl XS(3) invF by (simp add: drel_def rmeas_def)
          show ?thesis unfolding xF prod.case
            apply (refine_vcg \<open>-\<close>)
            apply (rule gwp_use_spec[OF DS[OF D0]])
            subgoal premises pd for qmD
              apply (refine_vcg \<open>-\<close>)
              apply (rule emb_leI)
              subgoal using pd XS by (simp add: rv wsrel_def drel_def)
              unfolding blk_init_def lift_acost_propagate lift_acost_cost
              apply sc_solve
              by (simp add: sym_cost_simps lift_acost_zero)
            done
        qed
        done
    qed
    subgoal using len by simp
    subgoal using len c by simp
    done
  have Cst: "?tg \<le> ttime (rsearch b lab seen q) *m Ks"
  proof -
    have "?tg \<le> 3 *m Ks + ?Tp *m Ks + ttime ?W *m Ks + ?TD *m Ks"
      by (intro acost_add_mono_nat costmult_mono_right Ks_Kr acost_le_refl)
        (use acost_le_trans_nat[OF Ks_init acost_le_scale[of 3 Ks]] in simp)
    also have "\<dots> = (3 + ?Tp + ttime ?W + ?TD) *m Ks" by (simp only: costmult_add_left)
    finally show ?thesis using tm by simp
  qed
  show ?thesis unfolding simr_def using B Cst by (rule spec_weaken)
qed


text \<open>With the RAM search's step count: the program fits in a constant multiple of
  \<open>21 + 15k + 2hc + CA + CD\<cdot>b\<close> basic operations, \<open>O((b + 1)(k + hc))\<close>.\<close>

corollary wsearch_spec:
  fixes b :: nat
  assumes len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen ! v < t"
    and Q: "rq_inv q" "recs (fst (snd q)) = {#}" "fst q = 0" and rel: "brel (Suc K) qm (snd q)"
    and bB: "b \<le> B" and ua: "length ua = N" "\<forall>u<N. ok u \<longleftrightarrow> ua ! u" and ml: "length mass = N" and C: "sconst B"
    and fit: "2 * B + 4 < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
  shows "wsearch TYPE('l) r lt st to eid cst ua mass cap t c b lab seen qm
    \<le> SPECT (emb (\<lambda>x. wsrel x (tval (rsearch b lab seen q))) (lift_acost ((21 + 15 * k + 2 * hc + CA + CD * b) *m Ks)))"
proof -
  have T: "ttime (rsearch b lab seen q) *m Ks \<le> (21 + 15 * k + 2 * hc + CA + CD * b) *m Ks"
    using rsearch_spec(9)[OF len old Q] by (rule costmult_mono_left)
  have W: "wsearch TYPE('l) r lt st to eid cst ua mass cap t c b lab seen qm
      \<le> SPECT (emb (\<lambda>x. wsrel x (tval (rsearch b lab seen q))) (lift_acost (ttime (rsearch b lab seen q) *m Ks)))"
    using wsearch_simr[OF assms] by (simp only: simr_def)
  show ?thesis by (rule spec_weaken[OF W T])
qed

end

end
