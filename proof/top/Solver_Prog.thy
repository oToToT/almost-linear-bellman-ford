section \<open>The solver on the compact graph\<close>
theory Solver_Prog
  imports Scaling_Prog ALBF_Verified.Ordered_Scan ALBF_Verified.Dijkstra "ALBF_Math.Compact_Solver"
begin

text \<open>
  \<open>compact_solve\<close> of \<open>Compact_Solver\<close>: the scan in depth-first order settles graphs without
  negative edges on their reachable cycles; otherwise the scaling loop computes prices and a
  Dijkstra pass on the reduced lengths gives the distances. This theory first computes the
  parameters of the scaling loop from the graph.
\<close>

subsection \<open>Parameters\<close>

lemma sint_sext_64_256_hnr[sepref_fr_rules]:
  "(\<lambda>x. ll_sext x TYPE(256 word), PR_CONST (SPECc1 ''sext'' (id :: int \<Rightarrow> int)))
     \<in> (sint_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE(256)"
proof -
  have up: "is_up' SCAST(64 \<rightarrow> 256)" by (simp add: is_up')
  show ?thesis
    unfolding SPECc1_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
    supply [simp] = in_br_conv sint_rel_def sint.rel_def
    apply sepref_to_hoare
    apply (subst llvm_prim_arith_setup.ll_sext_simp[OF up])
    apply vcg
    apply (simp add: sint_scast_up[OF up] sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

text \<open>Sign extension to 128 bits gets its own name, so that Sepref does not confuse it with the
  extension to 256 bits.\<close>

definition id128 :: "int \<Rightarrow> int" where "id128 = id"

lemma sext128_fold: "SPECc1 ''sext'' id = SPECc1 ''sext'' id128"
  by (simp add: id128_def)

lemma sint_sext_64_128_hnr[sepref_fr_rules]:
  "(\<lambda>x. ll_sext x TYPE(128 word), PR_CONST (SPECc1 ''sext'' id128))
     \<in> (sint_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE(128)"
proof -
  have up: "is_up' SCAST(64 \<rightarrow> 128)" by (simp add: is_up')
  show ?thesis
    unfolding SPECc1_def PR_CONST_def one_enat_def lift_acost_cost[symmetric] id128_def
    supply [simp] = in_br_conv sint_rel_def sint.rel_def
    apply sepref_to_hoare
    apply (subst llvm_prim_arith_setup.ll_sext_simp[OF up])
    apply vcg
    apply (simp add: sint_scast_up[OF up] sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

lemma log_suc_le: "1 \<le> x \<Longrightarrow> Suc (Discrete.log x) \<le> x"
proof -
  assume "1 \<le> x"
  then have b: "2 ^ Discrete.log x \<le> x" by (intro Discrete.log_exp2_le) simp
  have a: "Discrete.log x < 2 ^ Discrete.log x" by (rule less_exp)
  show ?thesis using order.strict_trans2[OF a b] by simp
qed

lemma atom_le_ecredits3[simp]:
  "Abstract_Cost.cost ''sdiv'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''ashr'' (1::enat) \<le> ecredits 1"
  "Abstract_Cost.cost ''trunc'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''zext'' (1::enat) \<le> ecredits 1"
  "Abstract_Cost.cost ''sext'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''and'' (1::enat) \<le> ecredits 1"
  by (rule cost_one_le_ecredits; simp add: llvm_currencies_def)+

method credits_sum3 = (rule ecredits_trans, (rule ecredits_sum_le | rule order_refl | rule zero_le_ecredits
  | rule atom_le_ecredits | rule atom_le_ecredits3
  | (rule lift_le_ecredits, (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def; fail)))+)

definition bits_prog :: "nat \<Rightarrow> (nat, ecost) nrest" where
  "bits_prog x = doN {
     z \<leftarrow> SPECc2 ''icmp_eq'' (=) x 0;
     MIf z (RETURN 0) (doN {
       l \<leftarrow> log2_iter x;
       ASSERT (l + 1 < max_snat 64);
       SPECc2 ''add'' (+) l 1
     })
   }"

lemma bits_prog_correct:
  assumes x: "x < max_snat 64"
  shows "bits_prog x \<le> SPECT (emb (\<lambda>r. r = bits x) (ecredits (5 * x + 5)))"
proof (cases "x = 0")
  case True
  then show ?thesis unfolding bits_prog_def SPECc2_def
    apply (rule_tac gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply ((rule emb_leI, (simp; fail), (credits_sum, simp)) | (simp; fail))+
    done
next
  case False
  have LOG: "log2_iter x \<le> SPECT (emb (\<lambda>r. r = Discrete.log x) (ecredits (5 * x)))"
  proof -
    have s: "Sum_any (the_acost (Suc (Discrete.log x) *m log_body)) = 5 * Suc (Discrete.log x)"
      by (simp only: credit_sums; simp)
    show ?thesis
      apply (rule spec_to_credits[OF log_budget])
       apply simp
      unfolding s using log_suc_le[of x] False by simp
  qed
  have lx: "Discrete.log x + 1 < max_snat 64" using log_suc_le[of x] False x by simp
  have b: "bits x = Discrete.log x + 1" using False by (simp add: bits_is_bit_length bit_length_def)
  show ?thesis unfolding bits_prog_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF LOG])
    apply ((rule emb_leI, (use b in simp; fail), (credits_sum, simp)) | (use False lx in simp; fail))+
    done
qed

definition negative_prog :: "int list \<Rightarrow> nat \<Rightarrow> (int, ecost) nrest" where
  "negative_prog w m = for_loop 0 m (\<lambda>i acc. doN {
     x \<leftarrow> mop_array_nth w i;
     xw \<leftarrow> SPECc1 ''sext'' id x;
     ASSERT (0 - xw \<in> sints 128);
     nx \<leftarrow> SPECc2 ''sub'' (-) 0 xw;
     big \<leftarrow> SPECc2 ''icmp_slt'' (<) acc nx;
     MIf big (RETURN nx) (RETURN acc)
   }) 0"

lemma negative_prog_correct:
  assumes m: "m = length w" "m < max_snat 64" and w: "\<forall>i<m. - (2 ^ 63) \<le> w ! i \<and> w ! i < 2 ^ 63"
  shows "negative_prog w m \<le> SPECT (emb (\<lambda>r. r = int (fold (\<lambda>x a. max a (nat (- x))) w 0)) (ecredits (11 * m + 3)))"
proof -
  let ?f = "\<lambda>x a. max a (nat (- x))"
  let ?I = "\<lambda>i acc. acc = int (fold ?f (take i w) 0)"
  let ?C = "mop_array_nth_cost + Abstract_Cost.cost ''sext'' 1 + Abstract_Cost.cost ''sub'' (1::nat)
    + Abstract_Cost.cost ''icmp_slt'' 1 + Abstract_Cost.cost ''if'' 1"
  have loop: "negative_prog w m \<le> SPECT (emb (?I m) (lift_acost (row_loop_cost m ?C)))"
    unfolding negative_prog_def
  proof (rule row_loop_rule[OF m(2), where I="?I"])
    show "?I 0 0" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i acc assume i: "i < m" and I: "?I i acc"
    have wi: "- (2 ^ 63) \<le> w ! i" "w ! i < 2 ^ 63" using w i by simp_all
    have s: "0 - w ! i \<in> sints 128" using wi by (simp add: sints_num)
    have tk: "take (Suc i) w = take i w @ [w ! i]" using i m(1) by (simp add: take_Suc_conv_app_nth)
    have nn: "0 \<le> int (fold ?f (take i w) 0)" by simp
    have mx: "max acc (0 - w ! i) = int (?f (w ! i) (fold ?f (take i w) 0))" using I nn by auto
    show "doN { x \<leftarrow> mop_array_nth w i; xw \<leftarrow> SPECc1 ''sext'' id x; ASSERT (0 - xw \<in> sints 128);
        nx \<leftarrow> SPECc2 ''sub'' (-) 0 xw; big \<leftarrow> SPECc2 ''icmp_slt'' (<) acc nx; MIf big (RETURN nx) (RETURN acc) }
      \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding SPECc1_def SPECc2_def mop_array_nth_def mop_list_get_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using i m s mx tk I by (auto simp: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps max_def)
  qed
  have loop2: "negative_prog w m \<le> SPECT (emb (\<lambda>r. r = int (fold ?f w 0)) (lift_acost (row_loop_cost m ?C)))"
    using loop m(1) by simp
  show ?thesis
    apply (rule spec_to_credits[OF loop2])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
qed


definition bits_wide :: "int \<Rightarrow> (nat, ecost) nrest" where
  "bits_wide x0 = doN {
     (x, c) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(x, c). SPECc2 ''icmp_slt'' (<) 0 x) (\<lambda>(x, c). doN {
        ASSERT (x sdiv 2 \<in> sints 128);
        x \<leftarrow> SPECc2 ''sdiv'' (sdiv) x 2;
        ASSERT (c + 1 < max_snat 64);
        c \<leftarrow> SPECc2 ''add'' (+) c (1::nat);
        RETURN (x, c)
      }) (x0, 0);
     RETURN c
   }"

lemma bits_half: "0 < x \<Longrightarrow> bits (nat x) = Suc (bits (nat (x div 2)))"
  by (simp add: bits_pos nat_div_distrib)

lemma bits_lt_pow: "x < 2 ^ k \<Longrightarrow> bits x \<le> k"
proof (rule ccontr)
  assume x: "x < 2 ^ k" and "\<not> bits x \<le> k"
  then have k: "k \<le> bits x - 1" by simp
  have "0 < x" using \<open>\<not> bits x \<le> k\<close> by (cases x) auto
  then have "2 ^ (bits x - 1) \<le> x" by (rule two_power_bits_le)
  moreover have "(2::nat) ^ k \<le> 2 ^ (bits x - 1)" using k by (intro power_increasing) auto
  ultimately show False using x by linarith
qed

lemma bits_nat_le: "0 \<le> x \<Longrightarrow> x < 2 ^ k \<Longrightarrow> bits (nat x) \<le> k"
proof -
  assume "0 \<le> x" "x < 2 ^ k"
  then have "nat x < 2 ^ k" by (simp add: nat_less_iff)
  then show ?thesis by (rule bits_lt_pow)
qed

lemma bits_wide_correct:
  assumes x0: "0 \<le> x0" "x0 < 2 ^ 127"
  shows "bits_wide x0 \<le> SPECT (emb (\<lambda>c. c = bits (nat x0)) (ecredits 650))"
proof -
  let ?I = "\<lambda>(x::int, c::nat). 0 \<le> x \<and> x < 2 ^ 127 \<and> c + bits (nat x) = bits (nat x0)"
  let ?P = "\<lambda>(x::int, c::nat). 5 * bits (nat x)"
  have bx0: "bits (nat x0) \<le> 127" by (rule bits_nat_le[OF x0])
  have cond: "(\<lambda>(x, c). SPECc2 ''icmp_slt'' (<) 0 x) st \<le> SPECT [(\<lambda>(x, c). 0 < x) st \<mapsto> lift_acost (Abstract_Cost.cost ''icmp_slt'' 1)]"
    for st :: "int \<times> nat"
    by (cases st) (simp add: SPECc2_def consume_RETURNT lift_acost_cost one_enat_def)
  have Cc: "Abstract_Cost.cost ''icmp_slt'' 1 \<le> credits 1" by (rule cost_le_credits) (simp_all add: llvm_currencies_def)
  have body: "(\<lambda>(x, c). doN { ASSERT (x sdiv 2 \<in> sints 128); x \<leftarrow> SPECc2 ''sdiv'' (sdiv) x 2;
        ASSERT (c + 1 < max_snat 64); c \<leftarrow> SPECc2 ''add'' (+) c (1::nat); RETURN (x, c) }) st
      \<le> SPECT (emb' (\<lambda>st'. ?I st' \<and> ?P st' + (1 + 2) \<le> ?P st) (\<lambda>st'. ecredits (?P st - ?P st' - (1 + 2))))"
    if I: "?I st" and g: "(\<lambda>(x, c). 0 < x) st" for st
  proof -
    obtain x c where st: "st = (x, c)" by (cases st)
    have xg: "0 < x" "x < 2 ^ 127" "c + bits (nat x) = bits (nat x0)" using I g st by simp_all
    have h: "bits (nat x) = Suc (bits (nat (x div 2)))" by (rule bits_half[OF xg(1)])
    have d: "0 \<le> x div 2" "x div 2 \<le> x" using xg(1) by (simp_all add: zdiv_le_dividend)
    have s: "x sdiv 2 \<in> sints 128" "x sdiv 2 = x div 2" using xg d by (simp_all add: sints_num)
    have c1: "c + 1 < max_snat 64" using xg(3) h bx0 by (simp add: max_snat_def)
    show ?thesis unfolding st prod.case SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb'_leI, (use xg h s d in simp; fail), (credits_sum3, use h s in simp))
        | (use s c1 in simp; fail))+
      done
  qed
  note W = while_credits[where I="?I" and P="?P" and g="\<lambda>(x, c). 0 < x", OF _ cond Cc body]
  show ?thesis unfolding bits_wide_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF W])
       apply (use x0 in simp)
      apply assumption+
    subgoal for st
      apply (cases st)
      apply (simp only: prod.case)
      apply (refine_vcg \<open>-\<close>)
      apply (rule emb_leI)
       apply (auto)[1]
      apply simp
      apply (rule ecredits_mono)
      using bx0 by simp
    done
qed

definition pow2_prog :: "nat \<Rightarrow> (int, ecost) nrest" where
  "pow2_prog k = for_loop 0 k (\<lambda>i p. doN { ASSERT (p + p \<in> sints 256); SPECc2 ''add'' (+) p p }) 1"

lemma pow2_prog_correct:
  assumes "k \<le> 200"
  shows "pow2_prog k \<le> SPECT (emb (\<lambda>p. p = 2 ^ k) (ecredits (5 * k + 3)))"
proof -
  have km: "k < max_snat 64" using assms by (simp add: max_snat_def)
  have loop: "pow2_prog k \<le> SPECT (emb (\<lambda>p. p = 2 ^ k) (lift_acost (row_loop_cost k (Abstract_Cost.cost ''add'' (1::nat)))))"
    unfolding pow2_prog_def
  proof (rule row_loop_rule[OF km, where I="\<lambda>i p. p = 2 ^ i"])
    fix i p assume i: "i < k" and p: "p = (2::int) ^ i"
    have "(2::int) ^ i \<le> 2 ^ 200" using i assms by (intro power_increasing) simp_all
    then have p1: "p \<le> 2 ^ 200" using p by simp
    have p0: "0 \<le> p" using p by simp
    have s: "p + p \<in> sints 256" using p0 p1 by (auto simp: sints_num)
    show "doN { ASSERT (p + p \<in> sints 256); SPECc2 ''add'' (+) p p } \<le> SPECT (emb (\<lambda>p. p = 2 ^ Suc i) (lift_acost (Abstract_Cost.cost ''add'' 1)))"
      unfolding SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using s p by (simp_all add: emb'_def lift_acost_cost one_enat_def)
  qed simp_all
  show ?thesis
    apply (rule spec_to_credits[OF loop])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
qed

definition gather_prog :: "('a \<Rightarrow> 'c \<Rightarrow> assn) \<Rightarrow> 'a list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> ('a list, ecost) nrest" where
  "gather_prog A src idx m x0 = doN {
     dst \<leftarrow> mop_array_new A x0 m;
     for_loop 0 m (\<lambda>e dst. doN {
       i \<leftarrow> mop_array_nth idx e;
       x \<leftarrow> mop_array_nth src i;
       mop_array_upd dst e x
     }) dst
   }"

lemma gather_prog_correct:
  assumes m: "m \<le> length idx" "m < max_snat 64" and inb: "\<forall>e<m. idx ! e < length src"
  shows "gather_prog A src idx m x0 \<le> SPECT (emb (\<lambda>r. r = map (\<lambda>e. src ! (idx ! e)) [0..<m]) (ecredits (12 * m + 9)))"
proof -
  let ?I = "\<lambda>i r. r = map (\<lambda>e. src ! (idx ! e)) [0..<i] @ replicate (m - i) x0"
  let ?C = "mop_array_nth_cost + mop_array_nth_cost + mop_array_upd_cost"
  have loop: "for_loop 0 m (\<lambda>e dst. doN { i \<leftarrow> mop_array_nth idx e; x \<leftarrow> mop_array_nth src i; mop_array_upd dst e x })
      (replicate m x0) \<le> SPECT (emb (?I m) (lift_acost (row_loop_cost m ?C)))"
  proof (rule row_loop_rule[OF m(2), where I="?I"])
    show "?I 0 (replicate m x0)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i r assume i: "i < m" and I: "?I i r"
    have ie: "i < length idx" "idx ! i < length src" "i < length r" using i m inb I by simp_all
    have up: "r[i := src ! (idx ! i)] = map (\<lambda>e. src ! (idx ! e)) [0..<Suc i] @ replicate (m - Suc i) x0"
    proof -
      have "m - i = Suc (m - Suc i)" using i by arith
      then have R: "replicate (m - i) x0 = x0 # replicate (m - Suc i) x0" by (simp only: replicate_Suc)
      show ?thesis using I R by (simp add: list_update_append)
    qed
    show "doN { e \<leftarrow> mop_array_nth idx i; x \<leftarrow> mop_array_nth src e; mop_array_upd r i x }
        \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using ie up by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed
  have loop2: "for_loop 0 m (\<lambda>e dst. doN { i \<leftarrow> mop_array_nth idx e; x \<leftarrow> mop_array_nth src i; mop_array_upd dst e x })
      (replicate m x0) \<le> SPECT (emb (\<lambda>r. r = map (\<lambda>e. src ! (idx ! e)) [0..<m]) (ecredits (11 * m + 3)))"
    apply (rule spec_to_credits[OF order.trans[OF loop]])
      apply (auto simp: le_fun_def emb'_def)[1]
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
  show ?thesis unfolding gather_prog_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop2])
    apply ((rule emb_leI, (simp; fail), (credits_sum3, simp add: credit_sums)) | (simp add: Autoref_Tagging.PROTECT_def; fail))+
    done
qed


definition mass_prog :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat list, ecost) nrest" where
  "mass_prog st0 st1 n = doN {
     ms \<leftarrow> mop_array_new vid_assn 0 n;
     for_loop 0 n (\<lambda>v ms. doN {
       a \<leftarrow> mop_array_nth st0 v;
       ASSERT (v + 1 < max_snat 64);
       v1 \<leftarrow> SPECc2 ''add'' (+) v 1;
       b \<leftarrow> mop_array_nth st0 v1;
       c \<leftarrow> mop_array_nth st1 v;
       d \<leftarrow> mop_array_nth st1 v1;
       ASSERT (a \<le> b \<and> c \<le> d);
       x \<leftarrow> SPECc2 ''sub'' (-) b a;
       y \<leftarrow> SPECc2 ''sub'' (-) d c;
       ASSERT (x + y + 1 < max_snat 64);
       s1 \<leftarrow> SPECc2 ''add'' (+) x y;
       s2 \<leftarrow> SPECc2 ''add'' (+) s1 1;
       mop_array_upd ms v s2
     }) ms
   }"

lemma mass_prog_correct:
  assumes l: "length st0 = Suc n" "length st1 = Suc n" "sorted st0" "sorted st1"
    and fit: "st0 ! n + st1 ! n + n < max_snat 64"
  shows "mass_prog st0 st1 n \<le> SPECT (emb (\<lambda>r. r = map (\<lambda>v. Suc (deg st0 v + deg st1 v)) [0..<n]) (ecredits (21 * n + 9)))"
proof -
  let ?m = "map (\<lambda>v. Suc (deg st0 v + deg st1 v)) [0..<n]"
  let ?I = "\<lambda>i r. r = take i ?m @ replicate (n - i) 0"
  let ?C = "mop_array_nth_cost + Abstract_Cost.cost ''add'' (1::nat) + mop_array_nth_cost + mop_array_nth_cost
    + mop_array_nth_cost + Abstract_Cost.cost ''sub'' 2 + Abstract_Cost.cost ''add'' 2 + mop_array_upd_cost"
  have nm: "n < max_snat 64" using fit by simp
  have loop: "for_loop 0 n (\<lambda>v ms. doN {
       a \<leftarrow> mop_array_nth st0 v; ASSERT (v + 1 < max_snat 64); v1 \<leftarrow> SPECc2 ''add'' (+) v 1;
       b \<leftarrow> mop_array_nth st0 v1; c \<leftarrow> mop_array_nth st1 v; d \<leftarrow> mop_array_nth st1 v1;
       ASSERT (a \<le> b \<and> c \<le> d); x \<leftarrow> SPECc2 ''sub'' (-) b a; y \<leftarrow> SPECc2 ''sub'' (-) d c;
       ASSERT (x + y + 1 < max_snat 64); s1 \<leftarrow> SPECc2 ''add'' (+) x y; s2 \<leftarrow> SPECc2 ''add'' (+) s1 1;
       mop_array_upd ms v s2 }) (replicate n 0)
    \<le> SPECT (emb (?I n) (lift_acost (row_loop_cost n ?C)))"
  proof (rule row_loop_rule[OF nm, where I="?I"])
    show "?I 0 (replicate n 0)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix v r assume v: "v < n" and I: "?I v r"
    have m0: "st0 ! v \<le> st0 ! Suc v" "st1 ! v \<le> st1 ! Suc v" using l v by (simp_all add: sorted_nth_mono)
    have mn: "st0 ! Suc v \<le> st0 ! n" "st1 ! Suc v \<le> st1 ! n" using l v by (simp_all add: sorted_nth_mono)
    have d: "deg st0 v = st0 ! Suc v - st0 ! v" "deg st1 v = st1 ! Suc v - st1 ! v" by (simp_all add: deg_def out_edges_def)
    have b: "st0 ! Suc v - st0 ! v + (st1 ! Suc v - st1 ! v) + 1 < max_snat 64" using m0 mn fit v by arith
    have up: "r[v := st0 ! Suc v - st0 ! v + (st1 ! Suc v - st1 ! v) + 1] = take (Suc v) ?m @ replicate (n - Suc v) 0"
    proof -
      have "n - v = Suc (n - Suc v)" using v by arith
      then have R: "replicate (n - v) (0::nat) = 0 # replicate (n - Suc v) 0" by (simp only: replicate_Suc)
      show ?thesis using I v d R by (simp add: take_Suc_conv_app_nth list_update_append)
    qed
    have lr: "v < length r" using I v by simp
    show "doN { a \<leftarrow> mop_array_nth st0 v; ASSERT (v + 1 < max_snat 64); v1 \<leftarrow> SPECc2 ''add'' (+) v 1;
       b \<leftarrow> mop_array_nth st0 v1; c \<leftarrow> mop_array_nth st1 v; d \<leftarrow> mop_array_nth st1 v1;
       ASSERT (a \<le> b \<and> c \<le> d); x \<leftarrow> SPECc2 ''sub'' (-) b a; y \<leftarrow> SPECc2 ''sub'' (-) d c;
       ASSERT (x + y + 1 < max_snat 64); s1 \<leftarrow> SPECc2 ''add'' (+) x y; s2 \<leftarrow> SPECc2 ''add'' (+) s1 1;
       mop_array_upd r v s2 } \<le> SPECT (emb (?I (Suc v)) (lift_acost ?C))"
      unfolding SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb_leI, (use up in simp; fail), (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use v l m0 b lr nm in simp; fail))+
      done
  qed
  have loop2: "for_loop 0 n (\<lambda>v ms. doN {
       a \<leftarrow> mop_array_nth st0 v; ASSERT (v + 1 < max_snat 64); v1 \<leftarrow> SPECc2 ''add'' (+) v 1;
       b \<leftarrow> mop_array_nth st0 v1; c \<leftarrow> mop_array_nth st1 v; d \<leftarrow> mop_array_nth st1 v1;
       ASSERT (a \<le> b \<and> c \<le> d); x \<leftarrow> SPECc2 ''sub'' (-) b a; y \<leftarrow> SPECc2 ''sub'' (-) d c;
       ASSERT (x + y + 1 < max_snat 64); s1 \<leftarrow> SPECc2 ''add'' (+) x y; s2 \<leftarrow> SPECc2 ''add'' (+) s1 1;
       mop_array_upd ms v s2 }) (replicate n 0) \<le> SPECT (emb (\<lambda>r. r = ?m) (ecredits (20 * n + 3)))"
    apply (rule spec_to_credits[OF order.trans[OF loop]])
      apply (auto simp: le_fun_def emb'_def)[1]
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
  show ?thesis unfolding mass_prog_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop2])
    apply ((rule emb_leI, (simp; fail), (credits_sum3, simp add: credit_sums)) | (simp add: Autoref_Tagging.PROTECT_def; fail))+
    done
qed

definition sw_prog :: "int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (int list, ecost) nrest" where
  "sw_prog w m pw = doN {
     sw \<leftarrow> mop_array_new wide_assn 0 m;
     for_loop 0 m (\<lambda>i sw. doN {
       x \<leftarrow> mop_array_nth w i;
       xw \<leftarrow> SPECc1 ''sext'' id x;
       ASSERT (xw * pw \<in> sints 256);
       y \<leftarrow> SPECc2 ''mul'' (*) xw pw;
       mop_array_upd sw i y
     }) sw
   }"

lemma sw_prog_correct:
  assumes m: "m = length w" "m < max_snat 64" and w: "\<forall>i<m. \<bar>w ! i\<bar> \<le> 2 ^ 63" and pw: "0 \<le> pw" "pw \<le> 2 ^ 63"
  shows "sw_prog w m pw \<le> SPECT (emb (\<lambda>r. r = map (\<lambda>x. x * pw) w) (ecredits (11 * m + 9)))"
proof -
  let ?I = "\<lambda>i r. r = map (\<lambda>x. x * pw) (take i w) @ replicate (m - i) 0"
  let ?C = "mop_array_nth_cost + Abstract_Cost.cost ''sext'' (1::nat) + Abstract_Cost.cost ''mul'' 1 + mop_array_upd_cost"
  have loop: "for_loop 0 m (\<lambda>i sw. doN { x \<leftarrow> mop_array_nth w i; xw \<leftarrow> SPECc1 ''sext'' id x;
       ASSERT (xw * pw \<in> sints 256); y \<leftarrow> SPECc2 ''mul'' (*) xw pw; mop_array_upd sw i y }) (replicate m 0)
    \<le> SPECT (emb (?I m) (lift_acost (row_loop_cost m ?C)))"
  proof (rule row_loop_rule[OF m(2), where I="?I"])
    show "?I 0 (replicate m 0)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i r assume i: "i < m" and I: "?I i r"
    have wi: "\<bar>w ! i\<bar> \<le> 2 ^ 63" using w i by simp
    have b: "\<bar>w ! i * pw\<bar> \<le> 2 ^ 63 * 2 ^ 63"
      unfolding abs_mult using wi pw by (intro mult_mono) simp_all
    then have s: "w ! i * pw \<in> sints 256" by (auto simp: sints_num abs_le_iff)
    have up: "r[i := w ! i * pw] = map (\<lambda>x. x * pw) (take (Suc i) w) @ replicate (m - Suc i) 0"
    proof -
      have "m - i = Suc (m - Suc i)" using i by arith
      then have R: "replicate (m - i) (0::int) = 0 # replicate (m - Suc i) 0" by (simp only: replicate_Suc)
      show ?thesis using I i m(1) R by (simp add: take_Suc_conv_app_nth list_update_append)
    qed
    have lr: "i < length r" "i < length w" using I i m(1) by simp_all
    show "doN { x \<leftarrow> mop_array_nth w i; xw \<leftarrow> SPECc1 ''sext'' id x; ASSERT (xw * pw \<in> sints 256);
        y \<leftarrow> SPECc2 ''mul'' (*) xw pw; mop_array_upd r i y } \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding SPECc1_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb_leI, (use up in simp; fail), (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use s lr in simp; fail))+
      done
  qed
  have tw: "take m w = w" using m(1) by simp
  have loop2: "for_loop 0 m (\<lambda>i sw. doN { x \<leftarrow> mop_array_nth w i; xw \<leftarrow> SPECc1 ''sext'' id x;
       ASSERT (xw * pw \<in> sints 256); y \<leftarrow> SPECc2 ''mul'' (*) xw pw; mop_array_upd sw i y }) (replicate m 0)
    \<le> SPECT (emb (\<lambda>r. r = map (\<lambda>x. x * pw) w) (ecredits (10 * m + 3)))"
    apply (rule spec_to_credits[OF order.trans[OF loop]])
      apply (auto simp: le_fun_def emb'_def tw)[1]
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
  show ?thesis unfolding sw_prog_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop2])
    apply ((rule emb_leI, (simp; fail), (credits_sum3, simp add: credit_sums)) | (simp add: Autoref_Tagging.PROTECT_def; fail))+
    done
qed


definition params_prog :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat, ecost) nrest" where
  "params_prog n l0 l1 = doN {
     ASSERT (n + l0 + l1 < max_snat 64);
     t0 \<leftarrow> SPECc2 ''add'' (+) n l0;
     t \<leftarrow> SPECc2 ''add'' (+) t0 l1;
     ASSERT (1 \<le> t);
     t1 \<leftarrow> SPECc2 ''sub'' (-) t 1;
     b \<leftarrow> bits_prog t1;
     small \<leftarrow> SPECc2 ''icmp_slt'' (<) b 1;
     lg \<leftarrow> MIf small (RETURN 1) (RETURN b);
     ASSERT (1 \<le> lg);
     l1' \<leftarrow> SPECc2 ''sub'' (-) lg 1;
     bl \<leftarrow> bits_prog l1';
     sm \<leftarrow> SPECc2 ''icmp_slt'' (<) bl 1;
     ml \<leftarrow> MIf sm (RETURN 1) (RETURN bl);
     ASSERT (384 * lg < max_snat 64 \<and> 384 * lg * ml < max_snat 64);
     x \<leftarrow> SPECc2 ''mul'' (*) 384 lg;
     sv \<leftarrow> SPECc2 ''mul'' (*) x ml;
     bn \<leftarrow> bits_prog n;
     ASSERT (bn + 1 < max_snat 64);
     sh \<leftarrow> SPECc2 ''add'' (+) bn 1;
     RETURN (lg, sv, sh)
   }"

lemma params_prog_correct:
  assumes fit: "n + l0 + l1 < 2 ^ 53" "1 \<le> n"
  shows "params_prog n l0 l1 \<le> SPECT (emb (\<lambda>r. r = (max 1 (bits (n + l0 + l1 - 1)),
      384 * max 1 (bits (n + l0 + l1 - 1)) * max 1 (bits (max 1 (bits (n + l0 + l1 - 1)) - 1)), bits n + 1))
    (ecredits (10 * (n + l0 + l1) + 10 * n + 400)))"
proof -
  have tm: "n + l0 + l1 < max_snat 64" "n + l0 + l1 - 1 < max_snat 64" "n < max_snat 64"
    using fit by (simp_all add: max_snat_def)
  have bt: "bits (n + l0 + l1 - 1) \<le> 53" using fit by (intro bits_lt_pow) simp
  have bn: "bits n \<le> 53" using fit by (intro bits_lt_pow) simp
  have bl: "bits (x - 1) \<le> 6" if "x \<le> 53" for x using that by (intro bits_lt_pow) simp
  have big: "384 * x * y < max_snat 64" if "x \<le> 53" "y \<le> 6" for x y
  proof -
    have "384 * x * y \<le> 384 * 53 * 6" using that by (intro mult_mono) simp_all
    then show ?thesis by (simp add: max_snat_def)
  qed
  show ?thesis
    unfolding params_prog_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF bits_prog_correct])
    apply (all \<open>(use fit tm bt bn bl big in \<open>simp add: max_def max_snat_def\<close>; fail)?\<close>)
    apply ((rule emb_leI, (simp add: max_def; fail), (credits_sum3, use bt bl[OF bt] bn in \<open>simp add: max_def\<close>;
      (use bt bl[OF bt] bn in arith)?)))+
    done
qed

lemma sint_trunc128_eq:
  fixes x :: "128 word"
  assumes "sint x \<in> sints 64"
  shows "sint (UCAST(128 \<rightarrow> 64) x) = sint x"
proof -
  have r: "- (2 ^ 63) \<le> sint x" "sint x < 2 ^ 63" using assms by (simp_all add: sints_num)
  have "sint (UCAST(128 \<rightarrow> 64) x) = signed_take_bit 63 (uint x)"
    by (simp add: sint_uint unsigned_ucast_eq signed_take_bit_take_bit)
  also have "\<dots> = signed_take_bit 63 (sint x)"
    by (simp add: sint_uint signed_take_bit_signed_take_bit)
  also have "\<dots> = sint x" using r by (simp add: signed_take_bit_int_eq_self)
  finally show ?thesis .
qed

lemma sint_trunc_128_64_hnr[sepref_fr_rules]:
  "(\<lambda>x. ll_trunc x TYPE(64 word), PR_CONST (SPECc1 ''trunc'' (id :: int \<Rightarrow> int)))
     \<in> [\<lambda>x. x \<in> sints 64]\<^sub>a (sint_assn' TYPE(128))\<^sup>k \<rightarrow> sint_assn' TYPE(64)"
proof -
  have down: "is_down' UCAST(128 \<rightarrow> 64)" by (simp add: is_down')
  show ?thesis unfolding SPECc1_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
    supply [simp] = in_br_conv sint_rel_def sint.rel_def
    apply sepref_to_hoare
    apply (subst llvm_prim_arith_setup.ll_trunc_simp[OF down])
    apply vcg
    apply (simp add: sint_trunc128_eq sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed


subsection \<open>The answer\<close>

text \<open>Labels are returned when all of them fit in 64 bits; otherwise the answer is an overflow.\<close>

definition finish_scan :: "int list \<Rightarrow> nat \<Rightarrow> (bool \<times> int list, ecost) nrest" where
  "finish_scan lab n = doN {
     out \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 n;
     for_loop 0 n (\<lambda>v (ok, out). doN {
       x \<leftarrow> mop_array_nth lab v;
       lo \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) (-9223372036854775808) x;
       hi \<leftarrow> SPECc2 ''icmp_slt'' (<) x 9223372036854775808;
       f \<leftarrow> SPECc2 ''and'' (\<and>) lo hi;
       MIf f (doN {
           ASSERT (x \<in> sints 64);
           y \<leftarrow> SPECc1 ''trunc'' id x;
           out \<leftarrow> mop_array_upd out v y;
           RETURN (ok, out)
         }) (RETURN (False, out))
     }) (True, out)
   }"

lemma finish_scan_correct:
  assumes n: "n \<le> length lab" "n < max_snat 64"
  shows "finish_scan lab n \<le> SPECT (emb (\<lambda>(ok, out). (ok \<longleftrightarrow> (\<forall>v<n. lab ! v \<in> sints 64)) \<and> (ok \<longrightarrow> out = take n lab))
    (ecredits (14 * n + 9)))"
proof -
  let ?I = "\<lambda>i (ok, out). length out = n \<and> (ok \<longleftrightarrow> (\<forall>v<i. lab ! v \<in> sints 64)) \<and> (ok \<longrightarrow> take i out = take i lab)"
  let ?C = "mop_array_nth_cost + Abstract_Cost.cost ''icmp_sle'' (1::nat) + Abstract_Cost.cost ''icmp_slt'' 1
    + Abstract_Cost.cost ''and'' 1 + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''trunc'' 1 + mop_array_upd_cost"
  have loop: "for_loop 0 n (\<lambda>v (ok, out). doN {
       x \<leftarrow> mop_array_nth lab v;
       lo \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) (-9223372036854775808) x;
       hi \<leftarrow> SPECc2 ''icmp_slt'' (<) x 9223372036854775808;
       f \<leftarrow> SPECc2 ''and'' (\<and>) lo hi;
       MIf f (doN { ASSERT (x \<in> sints 64); y \<leftarrow> SPECc1 ''trunc'' id x; out \<leftarrow> mop_array_upd out v y; RETURN (ok, out) })
         (RETURN (False, out)) }) (True, replicate n 0)
    \<le> SPECT (emb (?I n) (lift_acost (row_loop_cost n ?C)))"
  proof (rule row_loop_rule[OF n(2), where I="?I"])
    show "?I 0 (True, replicate n 0)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i st assume i: "i < n" and I: "?I i st"
    obtain ok out where st: "st = (ok, out)" by (cases st)
    have Is: "length out = n" "ok \<longleftrightarrow> (\<forall>v<i. lab ! v \<in> sints 64)" "ok \<longrightarrow> take i out = take i lab"
      using I st by simp_all
    have li: "i < length lab" "i < length out" using i n Is(1) by simp_all
    have fit: "(-9223372036854775808 \<le> lab ! i \<and> lab ! i < 9223372036854775808) \<longleftrightarrow> lab ! i \<in> sints 64"
      by (simp add: sints_num)
    have all: "(\<forall>v<Suc i. lab ! v \<in> sints 64) \<longleftrightarrow> (\<forall>v<i. lab ! v \<in> sints 64) \<and> lab ! i \<in> sints 64"
      by (auto simp: less_Suc_eq)
    have tk: "take (Suc i) (out[i := lab ! i]) = take (Suc i) lab" if "take i out = take i lab"
      using that li by (simp add: take_Suc_conv_app_nth list_update_append)
    show "(case st of (ok, out) \<Rightarrow> doN {
       x \<leftarrow> mop_array_nth lab i;
       lo \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) (-9223372036854775808) x;
       hi \<leftarrow> SPECc2 ''icmp_slt'' (<) x 9223372036854775808;
       f \<leftarrow> SPECc2 ''and'' (\<and>) lo hi;
       MIf f (doN { ASSERT (x \<in> sints 64); y \<leftarrow> SPECc1 ''trunc'' id x; out \<leftarrow> mop_array_upd out i y; RETURN (ok, out) })
         (RETURN (False, out)) }) \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding st prod.case SPECc1_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb_leI, (use Is li fit all tk in auto; fail),
          (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use li fit in simp; fail))+
      done
  qed
  have loop2: "for_loop 0 n (\<lambda>v (ok, out). doN {
       x \<leftarrow> mop_array_nth lab v;
       lo \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) (-9223372036854775808) x;
       hi \<leftarrow> SPECc2 ''icmp_slt'' (<) x 9223372036854775808;
       f \<leftarrow> SPECc2 ''and'' (\<and>) lo hi;
       MIf f (doN { ASSERT (x \<in> sints 64); y \<leftarrow> SPECc1 ''trunc'' id x; out \<leftarrow> mop_array_upd out v y; RETURN (ok, out) })
         (RETURN (False, out)) }) (True, replicate n 0)
    \<le> SPECT (emb (\<lambda>(ok, out). (ok \<longleftrightarrow> (\<forall>v<n. lab ! v \<in> sints 64)) \<and> (ok \<longrightarrow> out = take n lab))
       (lift_acost (row_loop_cost n ?C)))"
    by (rule order.trans[OF loop]) (auto simp: le_fun_def emb'_def split: prod.splits)
  have loop3: "for_loop 0 n (\<lambda>v (ok, out). doN {
       x \<leftarrow> mop_array_nth lab v;
       lo \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) (-9223372036854775808) x;
       hi \<leftarrow> SPECc2 ''icmp_slt'' (<) x 9223372036854775808;
       f \<leftarrow> SPECc2 ''and'' (\<and>) lo hi;
       MIf f (doN { ASSERT (x \<in> sints 64); y \<leftarrow> SPECc1 ''trunc'' id x; out \<leftarrow> mop_array_upd out v y; RETURN (ok, out) })
         (RETURN (False, out)) }) (True, replicate n 0)
    \<le> SPECT (emb (\<lambda>(ok, out). (ok \<longleftrightarrow> (\<forall>v<n. lab ! v \<in> sints 64)) \<and> (ok \<longrightarrow> out = take n lab)) (ecredits (13 * n + 3)))"
    apply (rule spec_to_credits[OF loop2])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
  show ?thesis unfolding finish_scan_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop3])
    apply ((rule emb_leI, (simp; fail), (credits_sum3, simp add: credit_sums)) | (simp add: Autoref_Tagging.PROTECT_def; fail))+
    done
qed


text \<open>A Dijkstra label of magnitude \<open>2^253\<close> or more cannot give a 64-bit distance, so the answer is
  an overflow without the arithmetic on it.\<close>

lemma huge_not_fit:
  fixes d p q :: int
  assumes d: "2 ^ 253 \<le> \<bar>d\<bar>" and p: "\<bar>p\<bar> \<le> 2 ^ 250" "\<bar>q\<bar> \<le> 2 ^ 250" and sh: "sh \<le> 63"
  shows "(d + p - q) div 2 ^ sh \<notin> sints 64"
proof -
  have pw: "(2::int) ^ sh \<le> 2 ^ 63" "0 < (2::int) ^ sh"
    using power_increasing[OF sh, of "2::int"] by simp_all
  have ds: "2 ^ 253 \<le> d \<or> d \<le> - (2 ^ 253)" using d by (cases "0 \<le> d") auto
  have pq: "- (2 ^ 250) \<le> p" "p \<le> 2 ^ 250" "- (2 ^ 250) \<le> q" "q \<le> 2 ^ 250" using p by (simp_all add: abs_le_iff)
  have dd: "2 ^ 252 \<le> d + p - q \<or> d + p - q \<le> - (2 ^ 252)"
    using ds
  proof
    assume "2 ^ 253 \<le> d"
    then show ?thesis using pq by (intro disjI1) (simp; linarith)
  next
    assume "d \<le> - (2 ^ 253)"
    then show ?thesis using pq by (intro disjI2) (simp; linarith)
  qed
  then consider "2 ^ 252 \<le> d + p - q" | "d + p - q \<le> - (2 ^ 252)" by blast
  then show ?thesis
  proof cases
    case 1
    have "(2 ^ 252) div 2 ^ 63 \<le> (2 ^ 252) div (2::int) ^ sh" using pw by (intro zdiv_mono2) simp_all
    also have "\<dots> \<le> (d + p - q) div 2 ^ sh" using 1 pw by (intro zdiv_mono1) simp_all
    finally have "2 ^ 189 \<le> (d + p - q) div 2 ^ sh" by simp
    then show ?thesis by (auto simp: sints_num)
  next
    case 2
    have "(d + p - q) div 2 ^ sh \<le> (- (2 ^ 252)) div (2::int) ^ sh" using 2 pw by (intro zdiv_mono1) simp_all
    also have "\<dots> \<le> (- (2 ^ 252)) div 2 ^ 63" using pw by (intro zdiv_mono2_neg) simp_all
    finally have "(d + p - q) div 2 ^ sh \<le> - (2 ^ 189)" by simp
    then show ?thesis by (auto simp: sints_num)
  qed
qed

definition finish_dist :: "int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool \<times> int list, ecost) nrest" where
  "finish_dist dl pr sh n = doN {
     out \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 n;
     p0 \<leftarrow> mop_array_nth pr 0;
     shw \<leftarrow> SPECc1 ''zext'' id sh;
     for_loop 0 n (\<lambda>v (ok, out). doN {
       d \<leftarrow> mop_array_nth dl v;
       lo1 \<leftarrow> SPECc2 ''icmp_slt'' (<) (-14474011154664524427946373126085988481658748083205070504932198000989141204992) d;
       hi1 \<leftarrow> SPECc2 ''icmp_slt'' (<) d 14474011154664524427946373126085988481658748083205070504932198000989141204992;
       g \<leftarrow> SPECc2 ''and'' (\<and>) lo1 hi1;
       MIf g (doN {
           p \<leftarrow> mop_array_nth pr v;
           ASSERT (d + p \<in> sints 256);
           s1 \<leftarrow> SPECc2 ''add'' (+) d p;
           ASSERT (s1 - p0 \<in> sints 256);
           s2 \<leftarrow> SPECc2 ''sub'' (-) s1 p0;
           ASSERT (shw < 256);
           x \<leftarrow> SPECc2 ''ashr'' ashr_int s2 shw;
           lo \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) (-9223372036854775808) x;
           hi \<leftarrow> SPECc2 ''icmp_slt'' (<) x 9223372036854775808;
           f \<leftarrow> SPECc2 ''and'' (\<and>) lo hi;
           MIf f (doN {
               ASSERT (x \<in> sints 64);
               y \<leftarrow> SPECc1 ''trunc'' id x;
               out \<leftarrow> mop_array_upd out v y;
               RETURN (ok, out)
             }) (RETURN (False, out))
         }) (RETURN (False, out))
     }) (True, out)
   }"

definition dist_step :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<times> int list \<Rightarrow> (bool \<times> int list, ecost) nrest" where
  "dist_step dl pr p0 sh = (\<lambda>v (ok, out). doN {
       d \<leftarrow> mop_array_nth dl v;
       lo1 \<leftarrow> SPECc2 ''icmp_slt'' (<) (-14474011154664524427946373126085988481658748083205070504932198000989141204992) d;
       hi1 \<leftarrow> SPECc2 ''icmp_slt'' (<) d 14474011154664524427946373126085988481658748083205070504932198000989141204992;
       g \<leftarrow> SPECc2 ''and'' (\<and>) lo1 hi1;
       MIf g (doN {
           p \<leftarrow> mop_array_nth pr v;
           ASSERT (d + p \<in> sints 256);
           s1 \<leftarrow> SPECc2 ''add'' (+) d p;
           ASSERT (s1 - p0 \<in> sints 256);
           s2 \<leftarrow> SPECc2 ''sub'' (-) s1 p0;
           ASSERT (sh < 256);
           x \<leftarrow> SPECc2 ''ashr'' ashr_int s2 sh;
           lo \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) (-9223372036854775808) x;
           hi \<leftarrow> SPECc2 ''icmp_slt'' (<) x 9223372036854775808;
           f \<leftarrow> SPECc2 ''and'' (\<and>) lo hi;
           MIf f (doN {
               ASSERT (x \<in> sints 64);
               y \<leftarrow> SPECc1 ''trunc'' id x;
               out \<leftarrow> mop_array_upd out v y;
               RETURN (ok, out)
             }) (RETURN (False, out))
         }) (RETURN (False, out))
     })"

lemma finish_dist_alt: "finish_dist dl pr sh n = doN {
     out \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 n;
     p0 \<leftarrow> mop_array_nth pr 0;
     shw \<leftarrow> SPECc1 ''zext'' id sh;
     for_loop 0 n (dist_step dl pr p0 shw) (True, out) }"
  unfolding finish_dist_def dist_step_def ..

lemma finish_dist_correct:
  assumes n: "0 < n" "n \<le> length dl" "n \<le> length pr" "n < max_snat 64"
    and pb: "\<forall>v<n. \<bar>pr ! v\<bar> \<le> 2 ^ 250" and sh: "sh \<le> 63"
  defines "xs \<equiv> map (\<lambda>v. (dl ! v + pr ! v - pr ! 0) div 2 ^ sh) [0..<n]"
  shows "finish_dist dl pr sh n \<le> SPECT (emb (\<lambda>(ok, out). (ok \<longleftrightarrow> (\<forall>v<n. xs ! v \<in> sints 64)) \<and> (ok \<longrightarrow> out = xs))
    (ecredits (23 * n + 12)))"
proof -
  let ?p0 = "pr ! 0"
  let ?I = "\<lambda>i (ok, out). length out = n \<and> (ok \<longleftrightarrow> (\<forall>v<i. xs ! v \<in> sints 64)) \<and> (ok \<longrightarrow> take i out = take i xs)"
  let ?C = "mop_array_nth_cost + Abstract_Cost.cost ''icmp_slt'' (2::nat) + Abstract_Cost.cost ''and'' 2
    + Abstract_Cost.cost ''if'' 2 + mop_array_nth_cost + Abstract_Cost.cost ''add'' 1 + Abstract_Cost.cost ''sub'' 1
    + Abstract_Cost.cost ''ashr'' 1 + Abstract_Cost.cost ''icmp_sle'' 1 + Abstract_Cost.cost ''icmp_slt'' 1
    + Abstract_Cost.cost ''trunc'' 1 + mop_array_upd_cost"
  have p0: "\<bar>?p0\<bar> \<le> 2 ^ 250" using pb n(1) by simp
  have loop: "for_loop 0 n (dist_step dl pr ?p0 sh) (True, replicate n 0) \<le> SPECT (emb (?I n) (lift_acost (row_loop_cost n ?C)))"
  proof (rule row_loop_rule[OF n(4), where I="?I"])
    show "?I 0 (True, replicate n 0)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i st assume i: "i < n" and I: "?I i st"
    obtain ok out where st: "st = (ok, out)" by (cases st)
    have Is: "length out = n" "ok \<longleftrightarrow> (\<forall>v<i. xs ! v \<in> sints 64)" "ok \<longrightarrow> take i out = take i xs"
      using I st by simp_all
    have li: "i < length dl" "i < length pr" "i < length out" using i n Is(1) by simp_all
    have pi: "\<bar>pr ! i\<bar> \<le> 2 ^ 250" using pb i by simp
    have xi: "xs ! i = ashr_int (dl ! i + pr ! i - ?p0) sh" using i by (simp add: xs_def ashr_int_def)
    have all: "(\<forall>v<Suc i. xs ! v \<in> sints 64) \<longleftrightarrow> (\<forall>v<i. xs ! v \<in> sints 64) \<and> xs ! i \<in> sints 64"
      by (auto simp: less_Suc_eq)
    have lx: "length xs = n" by (simp add: xs_def)
    have tk: "take (Suc i) (out[i := xs ! i]) = take (Suc i) xs" if "take i out = take i xs"
      using that li lx i by (simp add: take_Suc_conv_app_nth list_update_append)
    have big: "xs ! i \<notin> sints 64" if "\<not> (- 14474011154664524427946373126085988481658748083205070504932198000989141204992 < dl ! i \<and> dl ! i < 14474011154664524427946373126085988481658748083205070504932198000989141204992)"
    proof -
      have "2 ^ 253 \<le> \<bar>dl ! i\<bar>" using that by (auto simp: abs_if)
      then show ?thesis unfolding xi ashr_int_def by (rule huge_not_fit[OF _ pi p0 sh])
    qed
    have small: "dl ! i + pr ! i \<in> sints 256" "dl ! i + pr ! i - ?p0 \<in> sints 256"
      if "- 14474011154664524427946373126085988481658748083205070504932198000989141204992 < dl ! i \<and> dl ! i < 14474011154664524427946373126085988481658748083205070504932198000989141204992" using that pi p0 by (auto simp: sints_num abs_le_iff)
    have fit: "(-9223372036854775808 \<le> x \<and> x < 9223372036854775808) \<longleftrightarrow> x \<in> sints 64" for x :: int
      by (simp add: sints_num)
    show "dist_step dl pr ?p0 sh i st \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding dist_step_def st prod.case SPECc1_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb_leI, (use Is li all tk big xi fit in \<open>auto simp: ashr_int_def\<close>; fail),
          (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use li small sh fit in simp; fail))+
      done
  qed
  have loop2: "for_loop 0 n (dist_step dl pr ?p0 sh) (True, replicate n 0)
    \<le> SPECT (emb (\<lambda>(ok, out). (ok \<longleftrightarrow> (\<forall>v<n. xs ! v \<in> sints 64)) \<and> (ok \<longrightarrow> out = xs)) (lift_acost (row_loop_cost n ?C)))"
    by (rule order.trans[OF loop]) (auto simp: le_fun_def emb'_def xs_def split: prod.splits)
  have loop3: "for_loop 0 n (dist_step dl pr ?p0 sh) (True, replicate n 0)
    \<le> SPECT (emb (\<lambda>(ok, out). (ok \<longleftrightarrow> (\<forall>v<n. xs ! v \<in> sints 64)) \<and> (ok \<longrightarrow> out = xs)) (ecredits (22 * n + 3)))"
    apply (rule spec_to_credits[OF loop2])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
  have l0: "0 < length pr" using n by linarith
  show ?thesis unfolding finish_dist_alt mop_array_new_def mop_list_init_def mop_array_nth_def mop_list_get_def SPECc1_def id_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop3])
    apply ((rule emb_leI, (simp; fail), (credits_sum3, simp add: credit_sums)) | (use l0 in \<open>simp add: Autoref_Tagging.PROTECT_def\<close>; fail))+
    done
qed


subsection \<open>The costs of the scan and of the final Dijkstra pass\<close>

lemma in_llvm_scan_cost: "in_llvm (scan_cost n st ord)"
  unfolding scan_cost_def visit_cost_def relax_vertex_cost_def relax_edge_cost_def check_vertex_cost_def
    check_edge_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (auto intro!: in_llvm_sum_list in_llvm_add)

lemma in_llvm_dijkstra_cost: "in_llvm (dijkstra_cost n m)"
  unfolding dijkstra_cost_def dloop_P_def dloop_R_def push_cost_def pop_cost_def relax_cost_def relax_fix_def
    settle_fix_def body_fix_def up_iter_cost_def down_iter_cost_def up_body_cost_def down_body_cost_def
    swap_cost_def child_cost_def for_it_cost_def for_exit_cost_def
  by (auto intro!: in_llvm_sum_list in_llvm_add)


lemma wfR2_sum_list: "(\<forall>x\<in>set xs. wfR2 x) \<Longrightarrow> wfR2 (sum_list xs)" for xs :: "(string, nat) acost list"
  by (induction xs) (simp_all add: wfR2_add wfR2_zero)

lemma sum_credits_list:
  "(\<forall>x\<in>set xs. wfR2 x) \<Longrightarrow> Sum_any (the_acost (sum_list xs)) = sum_list (map (\<lambda>x. Sum_any (the_acost x)) xs)"
  for xs :: "(string, nat) acost list"
  by (induction xs) (simp_all add: sum_credits_add wfR2_sum_list sum_credits_zero)

lemma sum_list_lin: "(\<And>x. g x \<le> a * h x + b) \<Longrightarrow> sum_list (map g xs) \<le> a * sum_list (map h xs) + b * length xs"
  for g h :: "'a \<Rightarrow> nat"
proof (induction xs)
  case (Cons x xs)
  have "g x \<le> a * h x + b" by (rule Cons(2))
  moreover have "sum_list (map g xs) \<le> a * sum_list (map h xs) + b * length xs" using Cons by blast
  ultimately show ?case by (simp add: algebra_simps)
qed simp

lemma scan_cost_credits:
  assumes csr: "csr n st to w" and ord: "ord_pre n ord"
  shows "Sum_any (the_acost (scan_cost n st ord)) \<le> 60 * (n + length to) + 30"
proof -
  have o: "length ord = n" "distinct ord" "set ord \<subseteq> {0..<n}" using ord by (auto simp: ord_pre_def)
  have wv: "wfR2 (visit_cost k + for_it_cost)" "wfR2 (check_vertex_cost k + Abstract_Cost.cost ''and'' j + for_it_cost)" for k j
    by (simp_all add: visit_cost_def relax_vertex_cost_def relax_edge_cost_def check_vertex_cost_def check_edge_cost_def
        for_it_cost_def for_exit_cost_def wfR2_add wfR2_cost wfR2_costmult)
  have sv: "Sum_any (the_acost (visit_cost k + for_it_cost)) \<le> 30 * k + 20" for k
    unfolding visit_cost_def relax_vertex_cost_def relax_edge_cost_def for_it_cost_def for_exit_cost_def
    by (simp only: credit_sums; simp)
  have sc: "Sum_any (the_acost (check_vertex_cost k + Abstract_Cost.cost ''and'' 1 + for_it_cost)) \<le> 30 * k + 20" for k
    unfolding check_vertex_cost_def check_edge_cost_def for_it_cost_def for_exit_cost_def
    by (simp only: credit_sums; simp)
  have d1: "sum_list (map (\<lambda>i. deg st (ord ! i)) [0..<n]) \<le> length to"
  proof -
    have "map (\<lambda>i. deg st (ord ! i)) [0..<n] = map (deg st) ord" using o(1) by (intro nth_equalityI) simp_all
    then show ?thesis using deg_sum_distinct[OF csr o(2,3)] by simp
  qed
  have d2: "sum_list (map (deg st) [0..<n]) \<le> length to" by (rule deg_sum_distinct[OF csr]) auto
  have v: "sum_list (map (\<lambda>i. Sum_any (the_acost (visit_cost (deg st (ord ! i)) + for_it_cost))) [0..<n])
      \<le> 30 * sum_list (map (\<lambda>i. deg st (ord ! i)) [0..<n]) + 20 * length [0..<n]"
    by (rule sum_list_lin) (rule sv)
  have c: "sum_list (map (\<lambda>u. Sum_any (the_acost (check_vertex_cost (deg st u) + Abstract_Cost.cost ''and'' 1 + for_it_cost))) [0..<n])
      \<le> 30 * sum_list (map (deg st) [0..<n]) + 20 * length [0..<n]"
    by (rule sum_list_lin) (rule sc)
  have e: "Sum_any (the_acost (scan_cost n st ord)) \<le> 2 * n + 30
      + sum_list (map (\<lambda>i. Sum_any (the_acost (visit_cost (deg st (ord ! i)) + for_it_cost))) [0..<n])
      + sum_list (map (\<lambda>u. Sum_any (the_acost (check_vertex_cost (deg st u) + Abstract_Cost.cost ''and'' 1 + for_it_cost))) [0..<n])"
    unfolding scan_cost_def for_exit_cost_def
    by (simp add: sum_credits_add sum_credits_mult sum_credits_single sum_credits_list wfR2_sum_list wv o_def)
  show ?thesis using e v c d1 d2 by simp
qed

lemma dijkstra_cost_credits:
  "Sum_any (the_acost (dijkstra_cost n m)) \<le> 400 * (n + m + 1) * (Discrete.log (Suc m) + 1)"
proof -
  let ?l = "Discrete.log (Suc m) + 1"
  have e: "Sum_any (the_acost (dijkstra_cost n m)) \<le> 2 * n + 300 * m + 300 + 100 * ?l + 100 * (m * ?l)"
    unfolding dijkstra_cost_def dloop_P_def dloop_R_def push_cost_def pop_cost_def relax_cost_def relax_fix_def
      settle_fix_def body_fix_def up_iter_cost_def down_iter_cost_def up_body_cost_def down_body_cost_def
      swap_cost_def for_it_cost_def for_exit_cost_def
    by (simp only: credit_sums; simp add: algebra_simps)
  have ar: "2 * n + 300 * m + 300 + 100 * l + 100 * (m * l) \<le> 400 * (n + m + 1) * l" if l: "1 \<le> l" for l :: nat
  proof -
    have a: "2 * n \<le> 400 * (n * l)" "300 * m + 100 * (m * l) \<le> 400 * (m * l)" "300 + 100 * l \<le> 400 * l"
      using l mult_le_mono2[OF l, of n] mult_le_mono2[OF l, of m] by simp_all
    have "400 * (n + m + 1) * l = 400 * (n * l) + 400 * (m * l) + 400 * l" by (simp add: algebra_simps)
    then show ?thesis using a by linarith
  qed
  show ?thesis using e ar[of ?l] by simp
qed

subsection \<open>The parameters of the scaling loop\<close>

definition setup_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat list \<times> nat \<times> nat \<times> nat \<times> nat \<times> int list \<times> int, ecost) nrest" where
  "setup_prog n st0 st1 w m0 m1 m = doN {
     mass \<leftarrow> mass_prog st0 st1 n;
     (lg, sv, sh) \<leftarrow> params_prog n m0 m1;
     ng \<leftarrow> negative_prog w m;
     nz \<leftarrow> SPECc2 ''icmp_eq'' (=) ng 0;
     scales \<leftarrow> MIf nz (RETURN 0) (doN {
         b \<leftarrow> bits_wide ng;
         ASSERT (b + sh < max_snat 64);
         SPECc2 ''add'' (+) b sh
       });
     pw \<leftarrow> pow2_prog sh;
     sw \<leftarrow> sw_prog w m pw;
     ASSERT (4 * n + 4 < max_snat 64);
     n4 \<leftarrow> SPECc2 ''mul'' (*) 4 n;
     lm \<leftarrow> SPECc2 ''add'' (+) n4 4;
     lw \<leftarrow> SPECc1 ''zext'' int lm;
     RETURN (mass, lg, sv, sh, scales, sw, lw)
   }"

context scale_prog
begin

lemma setup_prog_correct:
  assumes m: "m0 = length to0" "m1 = length to1" "M = length w"
  shows "setup_prog N st0 st1 w m0 m1 M \<le> SPECT (emb (\<lambda>r. r = (mass, L, S, shift, scales, sw, limit))
    (ecredits (41 * N + 10 * m0 + 10 * m1 + 22 * M + 1500)))"
proof -
  have Mm: "M < max_snat 64" "M \<le> length to0" using M_le small m(3) by (simp_all add: M_def max_snat_def)
  have fitm: "st0 ! N + st1 ! N + N < max_snat 64" using csr0 csr1 small by (simp add: max_snat_def)
  note MASS = mass_prog_correct[OF csr0(1) csr1(1) csr0(3) csr1(3) fitm]
  have mass_eq: "map (\<lambda>v. Suc (deg st0 v + deg st1 v)) [0..<N] = mass" by (simp add: mass_def)
  have fitp: "N + m0 + m1 < 2 ^ 53" "1 \<le> N" using small sizes(1) m by simp_all
  note PAR = params_prog_correct[OF fitp]
  have par_eq: "(max 1 (bits (N + m0 + m1 - 1)), 384 * max 1 (bits (N + m0 + m1 - 1)) * max 1 (bits (max 1 (bits (N + m0 + m1 - 1)) - 1)),
      bits N + 1) = (L, S, shift)"
    using vol m by (simp add: L_def S_def shift_def)
  have wb: "\<forall>i<M. - (2 ^ 63) \<le> w ! i \<and> w ! i < 2 ^ 63" using w64 m(3) by simp
  note NEG = negative_prog_correct[OF m(3) Mm(1) wb]
  have nb: "0 \<le> int negative" "int negative < 2 ^ 127" using negative_le by simp_all
  note BW = bits_wide_correct[OF nb]
  have sh: "shift \<le> 200" using shift_le by simp
  note POW = pow2_prog_correct[OF sh]
  have wb2: "\<forall>i<M. \<bar>w ! i\<bar> \<le> 2 ^ 63"
  proof (intro allI impI)
    fix i assume "i < M"
    then have "- (2 ^ 63) \<le> w ! i" "w ! i < 2 ^ 63" using w64 m(3) by simp_all
    then show "\<bar>w ! i\<bar> \<le> 2 ^ 63" by (simp add: abs_le_iff)
  qed
  have pw: "0 \<le> (2::int) ^ shift" "(2::int) ^ shift \<le> 2 ^ 63"
    using power_increasing[OF shift_le, of "2::int"] by simp_all
  note SW = sw_prog_correct[OF m(3) Mm(1) wb2 pw]
  have sw_eq: "map (\<lambda>x. x * 2 ^ shift) w = sw" by (simp add: sw_def)
  have sc: "scales = (if negative = 0 then 0 else bits negative + shift)" by (simp add: scales_def)
  have bnn: "bits (nat (int negative)) = bits negative" by simp
  have bsm: "bits negative + shift < max_snat 64"
  proof -
    have "bits negative \<le> 64" using negative_le by (intro bits_lt_pow) simp
    then show ?thesis using shift_le by (simp add: max_snat_def)
  qed
  have n4: "4 * N + 4 < max_snat 64" using small by (simp add: max_snat_def)
  have lim: "int (4 * N + 4) = limit" by (simp add: limit_def)
  have shu: "bits N + 1 \<le> 200" "0 \<le> (2::int) ^ (bits N + 1)" "(2::int) ^ (bits N + 1) \<le> 2 ^ 63"
    using sh pw by (simp_all add: shift_def)
  have nbu: "0 \<le> int (fold (\<lambda>x a. max a (nat (- x))) w 0)" "int (fold (\<lambda>x a. max a (nat (- x))) w 0) < 2 ^ 127"
    using nb by (simp_all add: negative_def)
  have bsmu: "bits (fold (\<lambda>x a. max a (nat (- x))) w 0) + (bits N + 1) < max_snat 64"
    using bsm by (simp add: negative_def shift_def)
  have eqs: "max 1 (bits (N + m0 + m1 - 1)) = L"
    "384 * L * max 1 (bits (L - 1)) = S"
    "shift = bits N + 1" "fold (\<lambda>x a. max a (nat (- x))) w 0 = negative"
    "map (\<lambda>v. Suc (deg st0 v + deg st1 v)) [0..<N] = mass" "map (\<lambda>x. x * 2 ^ (bits N + 1)) w = sw"
    "int (4 * N + 4) = limit"
    using par_eq mass_eq sw_eq lim by (simp_all add: negative_def shift_def S_def)
  have shb: "bits N + 1 \<le> 63" using shift_le by (simp add: shift_def)
  show ?thesis
    unfolding setup_prog_def SPECc2_def SPECc1_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF MASS] gwp_use_spec[OF PAR] gwp_use_spec[OF NEG]
        gwp_use_spec[OF bits_wide_correct] gwp_use_spec[OF pow2_prog_correct] gwp_use_spec[OF sw_prog_correct[OF m(3) Mm(1) wb2]])
    apply (all \<open>(use bsmu n4 nbu shu in simp; fail)?\<close>)
    apply ((rule emb_leI, (use eqs sc in simp; fail), (credits_sum3, use shb in simp)))+
    done
qed

end


subsection \<open>The answer after the scaling loop\<close>

text \<open>The solver returns a status and a 64-bit array: 0 for distances, 1 for a negative cycle,
  2 for an overflow.\<close>

definition answer :: "nat \<times> int list \<Rightarrow> result" where
  "answer r = (case r of (s, out) \<Rightarrow>
     if s = 0 then Distances (map Some out) else if s = 1 then Negative_Cycle else Overflow)"

lemma in_int64_sints: "in_int64 x \<longleftrightarrow> x \<in> sints 64"
  by (auto simp: in_int64_def int64_min_def int64_max_def sints_num)

definition price_finish :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat
    \<Rightarrow> (nat \<times> int list, ecost) nrest" where
  "price_finish n st0 to0 eid0 m0 sw pr sh = doN {
     sc \<leftarrow> gather_prog wide_assn sw eid0 m0 0;
     (dl, fin) \<leftarrow> dijkstra_prog n st0 to0 sc pr;
     (ok, out) \<leftarrow> finish_dist dl pr sh n;
     s \<leftarrow> MIf ok (RETURN 0) (RETURN 2);
     RETURN (s, out)
   }"

context scale_prog
begin

lemma price_bound:
  assumes "fst scaling = SPrice pr"
  shows "length pr = N" "\<forall>v<N. \<bar>pr ! v\<bar> \<le> 2 ^ 250"
proof -
  have r: "pbound scales pr" using scaling_ok assms by simp
  then show "length pr = N" by (simp add: pbound_def)
  show "\<forall>v<N. \<bar>pr ! v\<bar> \<le> 2 ^ 250"
  proof (intro allI impI)
    fix v assume v: "v < N"
    have b: "- (2 * int N * (2 ^ scales - 1)) \<le> pr ! v" "pr ! v \<le> 0" using r v by (simp_all add: pbound_def)
    have "2 * int N \<le> 2 ^ 63" using sizes(2) by simp
    moreover have "(2::int) ^ scales - 1 \<le> 2 ^ 127"
    proof -
      have "(2::int) ^ scales \<le> 2 ^ 127" using scales_le by (intro power_increasing) simp_all
      then show ?thesis by linarith
    qed
    ultimately have "2 * int N * (2 ^ scales - 1) \<le> 2 ^ 63 * 2 ^ 127" by (intro mult_mono) simp_all
    then have "2 * int N * (2 ^ scales - 1) \<le> 2 ^ 250" by simp
    then show "\<bar>pr ! v\<bar> \<le> 2 ^ 250" using b by linarith
  qed
qed

lemma dist_answer:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v" and SP: "fst scaling = SPrice pr"
    and len: "length dl = N"
    and D: "\<forall>v<N. (fin ! v \<longleftrightarrow> reachable (rarcs N st0 to0 sc pr) 0 v)
                \<and> (fin ! v \<longrightarrow> is_distance (rarcs N st0 to0 sc pr) 0 v (dl ! v))"
  defines "xs \<equiv> map (\<lambda>v. (dl ! v + pr ! v - pr ! 0) div 2 ^ shift) [0..<N]"
  assumes ok: "ok \<longleftrightarrow> (\<forall>v<N. xs ! v \<in> sints 64)" and out: "ok \<longrightarrow> out = xs"
  shows "sssp_correct N W 0 (answer (if ok then 0 else 2, out))"
proof -
  note res = scaling_result[OF reach]
  have pre: "dpre N st0 to0 sc pr" and sh: "shifted N st0 to0 sc pr w0 shift"
    and nc: "\<not> reachable_negative_cycle W 0" using res SP by simp_all
  have exact: "is_distance W 0 v (xs ! v)" if v: "v < N" for v
  proof -
    have "fin ! v" using D v shifted.reach_iff[OF sh] reach[OF v] by blast
    then have "is_distance (rarcs N st0 to0 sc pr) 0 v (dl ! v)" using D v by blast
    then show ?thesis using v unfolding xs_def by (simp add: shifted.distance[OF sh])
  qed
  have lx: "length xs = N" by (simp add: xs_def)
  have "sssp_correct N W 0 (finish_labels xs)" by (rule finish_labels_correct[OF nc lx exact])
  moreover have "answer (if ok then 0 else 2, out) = finish_labels xs"
    using ok out by (auto simp: answer_def finish_labels_def list_all_length in_int64_sints xs_def)
  ultimately show ?thesis by simp
qed

lemma dist_ok:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v" and SP: "fst scaling = SPrice pr"
    and len: "length dl = N"
    and D: "\<forall>v<N. (fin ! v \<longleftrightarrow> reachable (rarcs N st0 to0 sc pr) 0 v)
                \<and> (fin ! v \<longrightarrow> is_distance (rarcs N st0 to0 sc pr) 0 v (dl ! v))"
    and ok: "\<forall>v<N. map (\<lambda>v. (dl ! v + pr ! v - pr ! 0) div 2 ^ shift) [0..<N] ! v \<in> sints 64"
    and out: "out = map (\<lambda>v. (dl ! v + pr ! v - pr ! 0) div 2 ^ shift) [0..<N]"
  shows "sssp_correct N W 0 (answer (0, out))"
  using dist_answer[OF reach SP len D, of True out] ok out by simp

lemma dist_ovf:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v" and SP: "fst scaling = SPrice pr"
    and len: "length dl = N"
    and D: "\<forall>v<N. (fin ! v \<longleftrightarrow> reachable (rarcs N st0 to0 sc pr) 0 v)
                \<and> (fin ! v \<longrightarrow> is_distance (rarcs N st0 to0 sc pr) 0 v (dl ! v))"
    and ok: "\<not> (\<forall>v<N. map (\<lambda>v. (dl ! v + pr ! v - pr ! 0) div 2 ^ shift) [0..<N] ! v \<in> sints 64)"
  shows "sssp_correct N W 0 (answer (2, out))"
  using dist_answer[OF reach SP len D, of False out] ok by simp

lemma dijkstra_credits:
  assumes "dpre N st0 to0 sc' pr"
  shows "dijkstra_prog N st0 to0 sc' pr \<le> SPECT (emb (\<lambda>(lab, fin). length lab = N \<and> length fin = N
                \<and> (\<forall>v<N. (fin ! v \<longleftrightarrow> reachable (rarcs N st0 to0 sc' pr) 0 v)
                       \<and> (fin ! v \<longrightarrow> is_distance (rarcs N st0 to0 sc' pr) 0 v (lab ! v))))
      (ecredits (400 * (N + length to0 + 1) * (Discrete.log (Suc (length to0)) + 1))))"
  by (rule spec_to_credits[OF dijkstra_correct[OF assms] in_llvm_dijkstra_cost dijkstra_cost_credits])

lemma price_finish_correct:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v" and SP: "fst scaling = SPrice pr" and m0: "m0 = length to0"
  shows "price_finish N st0 to0 eid0 m0 sw pr shift \<le> SPECT (emb (\<lambda>r. sssp_correct N W 0 (answer r))
    (ecredits (400 * (N + m0 + 1) * (Discrete.log (Suc m0) + 1) + 12 * m0 + 23 * N + 30)))"
proof -
  note res = scaling_result[OF reach]
  have pre: "dpre N st0 to0 sc pr" using res SP by simp
  note pb = price_bound[OF SP]
  have g: "m0 \<le> length eid0" "m0 < max_snat 64" "\<forall>e<m0. eid0 ! e < length sw"
    using csr0 sizes h0 m0 by (simp_all add: max_snat_def sw_def)
  have gs: "map (\<lambda>e. sw ! (eid0 ! e)) [0..<m0] = sc" by (simp add: sc_def m0)
  have DJ: "dijkstra_prog N st0 to0 sc' pr \<le> SPECT (emb (\<lambda>(lab, fin). length lab = N \<and> length fin = N
                \<and> (\<forall>v<N. (fin ! v \<longleftrightarrow> reachable (rarcs N st0 to0 sc pr) 0 v)
                       \<and> (fin ! v \<longrightarrow> is_distance (rarcs N st0 to0 sc pr) 0 v (lab ! v))))
      (ecredits (400 * (N + m0 + 1) * (Discrete.log (Suc m0) + 1))))" if "sc' = sc" for sc'
    using dijkstra_credits[OF pre] that m0 by simp
  have n: "0 < N" "N < max_snat 64" using sizes by (simp_all add: max_snat_def)
  have sh: "shift \<le> 63" by (rule shift_le)
  show ?thesis
    unfolding price_finish_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF gather_prog_correct[OF g]] gwp_use_spec[OF DJ]
        gwp_use_spec[OF finish_dist_correct])
    apply (all \<open>(use gs n pb sh in \<open>auto simp: max_snat_def\<close>; fail)?\<close>)
    apply ((rule emb_leI, (elim conjE; (rule dist_ok[OF reach SP] dist_ovf[OF reach SP]); assumption?; simp; fail),
        (credits_sum3, simp)))+
    done
qed

end


subsection \<open>The compact solver\<close>

definition scaled_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int list, ecost) nrest" where
  "scaled_prog n st0 to0 eid0 st1 to1 eid1 ef et w ord m0 m1 m = doN {
     (mass, lg, sv, sh, scales, sw, lmt) \<leftarrow> setup_prog n st0 st1 w m0 m1 m;
     pr \<leftarrow> mop_array_new wide_assn 0 n;
     cst \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 m;
     ix \<leftarrow> mop_array_new vid_assn 0 n;
     mem \<leftarrow> mop_array_new vid_assn 0 n;
     ban0 \<leftarrow> mop_array_new vid_assn 0 n;
     ban1 \<leftarrow> mop_array_new vid_assn 0 n;
     lab \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 n;
     seen \<leftarrow> mop_array_new vid_assn 0 n;
     (k, neg, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e) \<leftarrow>
       scaling_loop n st0 to0 eid0 st1 to1 eid1 mass lg sv ef et sw lmt m scales pr cst ord ix mem ban0 ban1 lab seen 0;
     MIf neg (doN {
         out \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 n;
         RETURN (1, out)
       }) (price_finish n st0 to0 eid0 m0 sw pr sh)
   }"

definition compact_prog :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int list, ecost) nrest" where
  "compact_prog n st0 to0 eid0 st1 to1 eid1 ef et w ord m0 m1 m = doN {
     w0 \<leftarrow> gather_prog (sint_assn' TYPE(64)) w eid0 m0 0;
     (lab, ok) \<leftarrow> scan_prog n st0 to0 w0 ord;
     MIf ok (doN {
         (fok, out) \<leftarrow> finish_scan lab n;
         s \<leftarrow> MIf fok (RETURN 0) (RETURN 2);
         RETURN (s, out)
       }) (scaled_prog n st0 to0 eid0 st1 to1 eid1 ef et w ord m0 m1 m)
   }"

context scale_prog
begin

lemma neg_answer:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v" and neg: "fst scaling = SNeg" and s: "s = 1"
  shows "sssp_correct N W 0 (answer (s, out))"
  using scaling_result[OF reach] neg s by (simp add: answer_def sssp_correct_def)

lemma scaled_prog_correct:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v"
    and m: "m0 = length to0" "m1 = length to1" "M = length w"
  shows "scaled_prog N st0 to0 eid0 st1 to1 eid1 ef et w order m0 m1 M \<le> SPECT (emb (\<lambda>r. sssp_correct N W 0 (answer r))
    (ecredits (400 * (N + m0 + 1) * (Discrete.log (Suc m0) + 1) + 80 * N + 25 * m0 + 10 * m1 + 25 * M + 1700
       + (SC * scales + sum_list (map tw (snd scaling))))))"
proof -
  note SL = scaling_loop_correct[of "replicate M 0"]
  have n: "N < max_snat 64" "M < max_snat 64" using small M_le m by (simp_all add: max_snat_def)
  have PF: "price_finish N st0 to0 eid0 m0 sw pr shift \<le> SPECT (emb (\<lambda>r. sssp_correct N W 0 (answer r))
    (ecredits (400 * (N + m0 + 1) * (Discrete.log (Suc m0) + 1) + 12 * m0 + 23 * N + 30)))"
    if "fst scaling = SPrice pr" for pr
    by (rule price_finish_correct[OF reach that m(1)])
  show ?thesis
    unfolding scaled_prog_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF setup_prog_correct[OF m]] gwp_use_spec[OF SL] gwp_use_spec[OF PF])
    apply (all \<open>(use n in \<open>simp add: Autoref_Tagging.PROTECT_def\<close>; fail)?\<close>)
    apply ((rule emb_leI, (auto intro: neg_answer[OF reach]; fail), (credits_sum3, simp add: credit_sums)))+
    done
qed

lemma ord_pre_order: "ord_pre N order"
  unfolding ord_pre_def
proof (intro conjI)
  show "distinct order" by (rule order(1))
  show "set order = {0..<N}" using order(2) by (simp only: lessThan_atLeast0)
  have "length order = card (set order)" using order(1) by (simp only: distinct_card)
  then show "length order = N" using order(2) by simp
qed

lemma scan_pre_w0: "scan_pre N st0 to0 w0"
proof -
  have "in_int64 x" if x: "x \<in> set w0" for x
  proof -
    obtain e where e: "e < length to0" "x = w ! (eid0 ! e)" using x by (auto simp: w0_def)
    have "eid0 ! e < length w" using h0 e(1) by simp
    then have "- (2 ^ 63) \<le> x" "x < 2 ^ 63" using w64 e(2) by simp_all
    then show ?thesis by (simp add: in_int64_def int64_min_def int64_max_def)
  qed
  then show ?thesis using compact_csr sizes by (auto simp: scan_pre_def wbounded_def)
qed

lemma scan_credits:
  "scan_prog N st0 to0 w0 order \<le> SPECT (emb (\<lambda>(lab, ok). lab = fst (Scan_Model.scan_run N st0 to0 w0 order)
      \<and> ok = scan_ok N st0 to0 w0 (Scan_Model.scan_run N st0 to0 w0 order)) (ecredits (60 * (N + length to0) + 30)))"
  by (rule spec_to_credits[OF scan_prog_spec[OF scan_pre_w0 ord_pre_order sizes(1)] in_llvm_scan_cost
        scan_cost_credits[OF compact_csr ord_pre_order]])

lemma scan_answer:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v" and ok: "scan_ok N st0 to0 w0 (Scan_Model.scan_run N st0 to0 w0 order)"
  shows "sssp_correct N W 0 (finish_labels (fst (Scan_Model.scan_run N st0 to0 w0 order)))"
    "length (fst (Scan_Model.scan_run N st0 to0 w0 order)) = N"
proof -
  let ?r = "Scan_Model.scan_run N st0 to0 w0 order"
  have O: "set order \<subseteq> {0..<N}" unfolding order(2) by (intro subsetI) simp
  have into: "\<And>v. v < N \<Longrightarrow> v \<noteq> 0 \<Longrightarrow> \<exists>u<N. \<exists>e\<in>set (out_edges st0 u). to0 ! e = v"
    using reach reachable_incoming by blast
  note ex = Scan_Model.scan_correct[OF compact_csr sizes(1) O into ok]
  show l: "length (fst ?r) = N" using scan_run_inv[OF compact_csr sizes(1) O refl] by (simp add: scan_inv_def)
  show "sssp_correct N W 0 (finish_labels (fst ?r))" using finish_labels_correct[OF ex(2) l] ex(1) by blast
qed

lemma scan_ok_answer:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v" and ok: "scan_ok N st0 to0 w0 (Scan_Model.scan_run N st0 to0 w0 order)"
    and fit: "\<forall>v<N. fst (Scan_Model.scan_run N st0 to0 w0 order) ! v \<in> sints 64"
    and out: "out = take N (fst (Scan_Model.scan_run N st0 to0 w0 order))"
  shows "sssp_correct N W 0 (answer (0, out))"
proof -
  note a = scan_answer[OF reach ok]
  have "answer (0, out) = finish_labels (fst (Scan_Model.scan_run N st0 to0 w0 order))"
    using a(2) fit out by (auto simp: answer_def finish_labels_def list_all_length in_int64_sints)
  then show ?thesis using a(1) by simp
qed

lemma scan_ovf_answer:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v" and ok: "scan_ok N st0 to0 w0 (Scan_Model.scan_run N st0 to0 w0 order)"
    and fit: "\<not> (\<forall>v<N. fst (Scan_Model.scan_run N st0 to0 w0 order) ! v \<in> sints 64)"
  shows "sssp_correct N W 0 (answer (2, out))"
proof -
  note a = scan_answer[OF reach ok]
  have "answer (2, out) = finish_labels (fst (Scan_Model.scan_run N st0 to0 w0 order))"
    using a(2) fit by (auto simp: answer_def finish_labels_def list_all_length in_int64_sints)
  then show ?thesis using a(1) by simp
qed

definition compact_bound :: nat where
  "compact_bound = 400 * (N + length to0 + 1) * (Discrete.log (Suc (length to0)) + 1)
     + 200 * (N + length to0 + length to1 + M) + 2000 + (SC * scales + sum_list (map tw (snd scaling)))"

theorem compact_prog_correct:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v"
    and m: "m0 = length to0" "m1 = length to1" "M = length w"
  shows "compact_prog N st0 to0 eid0 st1 to1 eid1 ef et w order m0 m1 M
    \<le> SPECT (emb (\<lambda>r. sssp_correct N W 0 (answer r)) (ecredits compact_bound))"
proof -
  have g: "m0 \<le> length eid0" "m0 < max_snat 64" "\<forall>e<m0. eid0 ! e < length w"
    using csr0 sizes h0 m(1) by (simp_all add: max_snat_def)
  have gw: "map (\<lambda>e. w ! (eid0 ! e)) [0..<m0] = w0" by (simp add: w0_def m(1))
  have SC: "scan_prog N st0 to0 w0' order \<le> SPECT (emb (\<lambda>(lab, ok). lab = fst (Scan_Model.scan_run N st0 to0 w0 order)
      \<and> ok = scan_ok N st0 to0 w0 (Scan_Model.scan_run N st0 to0 w0 order)) (ecredits (60 * (N + m0) + 30)))"
    if "w0' = w0" for w0'
    using scan_credits that m(1) by simp
  have O: "set order \<subseteq> {0..<N}" unfolding order(2) by (intro subsetI) simp
  have lr: "N \<le> length (fst (Scan_Model.scan_run N st0 to0 w0 order))" "N < max_snat 64"
    using scan_run_inv[OF compact_csr sizes(1) O refl] sizes(2)
    by (auto simp: scan_inv_def max_snat_def)
  have SR: "scaled_prog N st0 to0 eid0 st1 to1 eid1 ef et w order m0 m1 M \<le> SPECT (emb (\<lambda>r. sssp_correct N W 0 (answer r))
    (ecredits (400 * (N + m0 + 1) * (Discrete.log (Suc m0) + 1) + 80 * N + 25 * m0 + 10 * m1 + 25 * M + 1700
       + (SC * scales + sum_list (map tw (snd scaling))))))"
    by (rule scaled_prog_correct[OF reach m])
  show ?thesis
    unfolding compact_prog_def compact_bound_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF gather_prog_correct[OF g]] gwp_use_spec[OF SC]
        gwp_use_spec[OF finish_scan_correct[OF lr]] gwp_use_spec[OF SR])
    apply (all \<open>(use gw in simp; fail)?\<close>)
    apply ((rule emb_leI, (auto intro: scan_ok_answer[OF reach] scan_ovf_answer[OF reach]; fail),
        (credits_sum3, use m in simp)))+
    done
qed

end


subsection \<open>Refinement to LLVM\<close>

text \<open>The gather loop is used at two widths. Constants of a second width are annotated before the
  others, so that the bulk annotation leaves them alone.\<close>

definition "gather64 src idx m = gather_prog (sint_assn' TYPE(64)) src idx m 0"
definition "gatherw src idx m = gather_prog wide_assn src idx m 0"

lemma new64: "mop_array_new (sint_assn' TYPE(64)) 0 n = mop_array_new (sint_assn' TYPE(64)) (sint_const TYPE(64) 0) n"
  by simp

lemma neww: "mop_array_new wide_assn 0 n = mop_array_new wide_assn (sint_const TYPE(256) 0) n"
  by simp

method annot_with uses rl = (rule hfref_absfun_convI, (simp only: rl cong: annot_num_const_cong), rule CNV_I)

sepref_register bits_prog negative_prog bits_wide pow2_prog mass_prog sw_prog params_prog setup_prog
  finish_scan finish_dist price_finish scaled_prog gather64 gatherw scan_prog dijkstra_prog scaling_loop

sepref_def gather64_impl is "uncurry2 gather64"
  :: "light_kbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a light_kbuf"
  unfolding gather64_def gather_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

sepref_def gatherw_impl is "uncurry2 gatherw"
  :: "wide_buf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a wide_buf"
  unfolding gatherw_def gather_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(256)") by sepref

sepref_def bits_impl is "bits_prog" :: "vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding bits_prog_def
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_def negative_impl is "uncurry negative_prog" :: "light_kbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE(128)"
  unfolding negative_prog_def for_loop_def sext128_fold
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(128)") by sepref

sepref_def bits_wide_impl is "bits_wide" :: "(sint_assn' TYPE(128))\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding bits_wide_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(128)") by sepref

sepref_def pow2_impl is "pow2_prog" :: "vid_assn\<^sup>k \<rightarrow>\<^sub>a wide_assn"
  unfolding pow2_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(256)") by sepref

sepref_def mass_impl is "uncurry2 mass_prog" :: "light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a light_vbuf"
  unfolding mass_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_def sw_impl is "uncurry2 sw_prog" :: "light_kbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a wide_assn\<^sup>k \<rightarrow>\<^sub>a wide_buf"
  unfolding sw_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(256)") by sepref

sepref_def params_impl is "uncurry2 params_prog" :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
  unfolding params_prog_def
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_def setup_impl is "uncurry6 setup_prog"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a wide_buf \<times>\<^sub>a wide_assn"
  unfolding setup_prog_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(128)") by sepref

sepref_def finish_scan_impl is "uncurry finish_scan"
  :: "(array_assn (sint_assn' TYPE(128)))\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a light_kbuf"
  unfolding finish_scan_def for_loop_def
  apply (annot_with rl: new64)
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(128)") by sepref

sepref_def finish_dist_impl is "uncurry3 finish_dist"
  :: "wide_buf\<^sup>k *\<^sub>a wide_buf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a light_kbuf"
  unfolding finish_dist_def for_loop_def
  apply (annot_with rl: new64)
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(256)") by sepref

sepref_def price_finish_impl is "uncurry7 price_finish"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a wide_buf\<^sup>k *\<^sub>a wide_buf\<^sup>k
    *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a light_kbuf"
  unfolding price_finish_def gatherw_def[symmetric]
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_def scaled_impl is "uncurry13 scaled_prog"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>d
    *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a light_kbuf"
  unfolding scaled_prog_def
  apply (annot_with rl: neww)
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

sepref_def compact_impl is "uncurry13 compact_prog"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>d
    *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a light_kbuf"
  unfolding compact_prog_def gather64_def[symmetric]
  apply (annot_snat_const "TYPE(64)") by sepref


subsection \<open>Correctness and cost of the generated LLVM\<close>

text \<open>The generated code returns a status and a 64-bit array whose answer is correct for the
  compact graph, and runs within \<open>compact_bound\<close> credits of every LLVM currency.\<close>

context scale_prog
begin

lemmas compact_impl_correct =
  llvm_costed_refinement[OF compact_impl.refine[to_hnr, unfolded APP_def] compact_prog_correct]

end

definition [llvm_code]: "compact_into n st0 to0 eid0 st1 to1 eid1 ef et w ord m0 m1 m out \<equiv> doM {
    r \<leftarrow> compact_impl n st0 to0 eid0 st1 to1 eid1 ef et w ord m0 m1 m;
    ll_store r out
  }"

lemmas (in scale_prog) compact_into_correct =
  store_refined_result[OF compact_impl_correct, folded compact_into_def]

end
