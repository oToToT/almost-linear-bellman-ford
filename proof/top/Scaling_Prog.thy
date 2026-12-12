section \<open>The scaling loop\<close>
theory Scaling_Prog
  imports Mikan_Solver.Potential_Prog "Word_Lib.Word_Lemmas" "Mikan_Math.Scaling_Model"
begin

text \<open>
  \<open>sloop\<close> of \<open>Scaling_Model\<close>. Each scale doubles the prices, computes the reduced costs of the
  scale, runs the recursive potential on them and adds its labels to the prices. Prices reach
  about \<open>2^190\<close> and the scaled weights \<open>2^126\<close>, so they are 256-bit integers; the reduced costs
  fit in 64 bits and are passed to the potential as such.
\<close>

subsection \<open>Wide arithmetic\<close>

definition ashr_int :: "int \<Rightarrow> nat \<Rightarrow> int" where "ashr_int a b = a div 2 ^ b"

lemma sint_ashr_hnr[sepref_fr_rules]:
  "(uncurry ll_ashr, uncurry (PR_CONST (SPECc2 ''ashr'' ashr_int)))
     \<in> [\<lambda>(a,b). b < LENGTH('a)]\<^sub>a (sint_assn' TYPE('a::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('a))\<^sup>k \<rightarrow> sint_assn' TYPE('a)"
  unfolding SPECc2_def PR_CONST_def
  unfolding one_enat_def lift_acost_cost[symmetric]
  apply sepref_to_hoare
  unfolding sint_rel_def sint.rel_def snat_rel_def snat.rel_def in_br_conv
  supply [simp] = snat_eq_unat sshiftr_div_2n ashr_int_def
  apply vcg
  apply (subst llvm_prim_arith_setup.ll_ashr_simp, assumption)
  apply vcg
  done

lemma ucast_64_256_snat: "snat_invar x \<Longrightarrow> snat_invar (UCAST(64 \<rightarrow> 256) x) \<and> snat (UCAST(64 \<rightarrow> 256) x) = snat x"
proof -
  assume x: "snat_invar x"
  have u: "unat (UCAST(64 \<rightarrow> 256) x) = unat x" by (rule unat_ucast_up_simp) simp
  have "unat x < 2 ^ 64" using unat_lt2p[of x] by simp
  then have i: "snat_invar (UCAST(64 \<rightarrow> 256) x)" unfolding snat_invar_alt u by (intro exI[of _ 255]) simp
  show ?thesis using i x u by (simp add: snat_eq_unat)
qed

lemma snat_zext_64_256_hnr[sepref_fr_rules]:
  "(\<lambda>x. ll_zext x TYPE(256 word), PR_CONST (SPECc1 ''zext'' (id :: nat \<Rightarrow> nat)))
     \<in> (snat_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE(256)"
proof -
  have up: "is_up' UCAST(64 \<rightarrow> 256)" by (simp add: is_up')
  show ?thesis
    unfolding SPECc1_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
    apply sepref_to_hoare
    unfolding snat_rel_def snat.rel_def in_br_conv
    apply (subst llvm_prim_arith_setup.ll_zext_simp[OF up])
    apply vcg
    apply (simp add: ucast_64_256_snat sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

lemma snat_zext_sint_hnr[sepref_fr_rules]:
  "(\<lambda>x. ll_zext x TYPE(256 word), PR_CONST (SPECc1 ''zext'' (int :: nat \<Rightarrow> int)))
     \<in> (snat_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE(256)"
proof -
  have up: "is_up' UCAST(64 \<rightarrow> 256)" by (simp add: is_up')
  have s: "sint (UCAST(64 \<rightarrow> 256) x) = int (snat x)" if "snat_invar x" for x :: "64 word"
  proof -
    have i: "snat_invar (UCAST(64 \<rightarrow> 256) x)" "snat (UCAST(64 \<rightarrow> 256) x) = snat x" using ucast_64_256_snat[OF that] by simp_all
    have "sint (UCAST(64 \<rightarrow> 256) x) = int (unat (UCAST(64 \<rightarrow> 256) x))"
      using i(1) by (simp add: snat_invar_def sint_eq_uint)
    also have "\<dots> = int (unat x)" using ucast_64_256_snat[OF that] by (simp add: unat_ucast_up_simp)
    finally show ?thesis using that by (simp add: snat_eq_unat)
  qed
  show ?thesis
    unfolding SPECc1_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
    apply sepref_to_hoare
    unfolding snat_rel_def snat.rel_def sint_rel_def sint.rel_def in_br_conv
    apply (subst llvm_prim_arith_setup.ll_zext_simp[OF up])
    apply vcg
    apply (simp add: s sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

lemma sint_trunc_eq:
  fixes x :: "256 word"
  assumes "sint x \<in> sints 64"
  shows "sint (UCAST(256 \<rightarrow> 64) x) = sint x"
proof -
  have r: "- (2 ^ 63) \<le> sint x" "sint x < 2 ^ 63" using assms by (simp_all add: sints_num)
  have "sint (UCAST(256 \<rightarrow> 64) x) = signed_take_bit 63 (uint x)"
    by (simp add: sint_uint unsigned_ucast_eq signed_take_bit_take_bit)
  also have "\<dots> = signed_take_bit 63 (sint x)"
    by (simp add: sint_uint signed_take_bit_signed_take_bit)
  also have "\<dots> = sint x" using r by (simp add: signed_take_bit_int_eq_self)
  finally show ?thesis .
qed

lemma sint_trunc_256_64_hnr[sepref_fr_rules]:
  "(\<lambda>x. ll_trunc x TYPE(64 word), PR_CONST (SPECc1 ''trunc'' (id :: int \<Rightarrow> int)))
     \<in> [\<lambda>x. x \<in> sints 64]\<^sub>a (sint_assn' TYPE(256))\<^sup>k \<rightarrow> sint_assn' TYPE(64)"
proof -
  have down: "is_down' UCAST(256 \<rightarrow> 64)" by (simp add: is_down')
  show ?thesis unfolding SPECc1_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
    supply [simp] = in_br_conv sint_rel_def sint.rel_def
    apply sepref_to_hoare
    apply (subst llvm_prim_arith_setup.ll_trunc_simp[OF down])
    apply vcg
    apply (simp add: sint_trunc_eq sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

abbreviation "wide_assn \<equiv> sint_assn' TYPE(256)"
abbreviation "wide_buf \<equiv> array_assn wide_assn"

subsection \<open>The steps of a scale\<close>

definition double_prices :: "int list \<Rightarrow> nat \<Rightarrow> (int list, ecost) nrest" where
  "double_prices pr n = for_loop 0 n (\<lambda>v pr. doN {
     p \<leftarrow> mop_array_nth pr v;
     ASSERT (p + p \<in> sints 256);
     q \<leftarrow> SPECc2 ''add'' (+) p p;
     mop_array_upd pr v q
   }) pr"

definition edge_cost :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> (int, ecost) nrest" where
  "edge_cost ef et sw pr jw lmt i = doN {
     u \<leftarrow> mop_array_nth ef i;
     v \<leftarrow> mop_array_nth et i;
     s \<leftarrow> mop_array_nth sw i;
     ASSERT (jw < 256);
     q \<leftarrow> SPECc2 ''ashr'' ashr_int s jw;
     pu \<leftarrow> mop_array_nth pr u;
     pv \<leftarrow> mop_array_nth pr v;
     ASSERT (q + 2 \<in> sints 256);
     x1 \<leftarrow> SPECc2 ''add'' (+) q 2;
     ASSERT (x1 + pu \<in> sints 256);
     x2 \<leftarrow> SPECc2 ''add'' (+) x1 pu;
     ASSERT (x2 - pv \<in> sints 256);
     x \<leftarrow> SPECc2 ''sub'' (-) x2 pv;
     big \<leftarrow> SPECc2 ''icmp_slt'' (<) lmt x;
     MIf big (RETURN lmt) (RETURN x)
   }"

definition scale_costs :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> nat
    \<Rightarrow> (int list, ecost) nrest" where
  "scale_costs ef et sw pr jw lmt cst m = for_loop 0 m (\<lambda>i cst. doN {
     c \<leftarrow> edge_cost ef et sw pr jw lmt i;
     ASSERT (c \<in> sints 64);
     c64 \<leftarrow> SPECc1 ''trunc'' id c;
     mop_array_upd cst i c64
   }) cst"

definition add_corr_prog :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> (int list, ecost) nrest" where
  "add_corr_prog order lv z pr n = for_loop 0 n (\<lambda>a pr. doN {
     v \<leftarrow> mop_array_nth order a;
     l \<leftarrow> mop_array_nth lv a;
     ASSERT (l \<le> z);
     dl \<leftarrow> SPECc2 ''sub'' (-) z l;
     dw \<leftarrow> SPECc1 ''zext'' int dl;
     p \<leftarrow> mop_array_nth pr v;
     ASSERT (p - dw \<in> sints 256);
     q \<leftarrow> SPECc2 ''sub'' (-) p dw;
     mop_array_upd pr v q
   }) pr"


subsection \<open>Correctness of the steps\<close>

lemma double_prices_correct:
  assumes n: "length pr = n" "n < max_snat 64" and b: "\<forall>v<n. \<bar>pr ! v\<bar> \<le> 2 ^ 250"
  shows "double_prices pr n \<le> SPECT (emb (\<lambda>r. r = map (\<lambda>p. 2 * p) pr) (ecredits (9 * n + 3)))"
proof -
  let ?I = "\<lambda>i r. r = map (\<lambda>p. 2 * p) (take i pr) @ drop i pr"
  let ?C = "mop_array_nth_cost + Abstract_Cost.cost ''add'' 1 + mop_array_upd_cost"
  have loop: "double_prices pr n \<le> SPECT (emb (?I n) (lift_acost (row_loop_cost n ?C)))"
    unfolding double_prices_def
  proof (rule row_loop_rule[OF n(2)])
    show "?I 0 pr" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i r assume i: "i < n" and I: "?I i r"
    have ri: "r ! i = pr ! i" "length r = n" "i < length r" using I i n by (simp_all add: nth_append)
    have s: "pr ! i + pr ! i \<in> sints 256" using b i by (auto simp: sints_num abs_le_iff)
    have up: "r[i := 2 * pr ! i] = map (\<lambda>p. 2 * p) (take (Suc i) pr) @ drop (Suc i) pr"
      using I i n by (simp add: take_Suc_conv_app_nth list_update_append Cons_nth_drop_Suc[symmetric])
    show "doN { p \<leftarrow> mop_array_nth r i; ASSERT (p + p \<in> sints 256); q \<leftarrow> SPECc2 ''add'' (+) p p; mop_array_upd r i q }
        \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding SPECc2_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using ri s up by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed
  have loop2: "double_prices pr n \<le> SPECT (emb (\<lambda>r. r = map (\<lambda>p. 2 * p) pr) (lift_acost (row_loop_cost n ?C)))"
    using loop n(1) by simp
  show ?thesis
    apply (rule spec_to_credits[OF loop2])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
qed


lemma atom_le_ecredits2[simp]:
  "Abstract_Cost.cost ''ashr'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''trunc'' (1::enat) \<le> ecredits 1"
  "Abstract_Cost.cost ''zext'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''sext'' (1::enat) \<le> ecredits 1"
  by (rule cost_one_le_ecredits; simp add: llvm_currencies_def)+

method credits_sum2 = (rule ecredits_trans, (rule ecredits_sum_le | rule order_refl | rule zero_le_ecredits
  | rule atom_le_ecredits | rule atom_le_ecredits2
  | (rule lift_le_ecredits, (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def; fail)))+)

abbreviation "edge_charge \<equiv> mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost
  + mop_array_nth_cost + Abstract_Cost.cost ''ashr'' (1::nat) + Abstract_Cost.cost ''add'' 2 + Abstract_Cost.cost ''sub'' 1
  + Abstract_Cost.cost ''icmp_slt'' 1 + Abstract_Cost.cost ''if'' 1"

lemma edge_cost_correct:
  assumes i: "i < length ef" "i < length et" "i < length sw" and uv: "ef ! i < length pr" "et ! i < length pr"
    and jw: "jw < 256"
    and b: "sw ! i div 2 ^ jw + 2 \<in> sints 256" "sw ! i div 2 ^ jw + 2 + pr ! (ef ! i) \<in> sints 256"
      "sw ! i div 2 ^ jw + 2 + pr ! (ef ! i) - pr ! (et ! i) \<in> sints 256"
  shows "edge_cost ef et sw pr jw lmt i
    \<le> SPECT (emb (\<lambda>c. c = min lmt (sw ! i div 2 ^ jw + 2 + pr ! (ef ! i) - pr ! (et ! i))) (lift_acost edge_charge))"
  unfolding edge_cost_def SPECc2_def mop_array_nth_def mop_list_get_def ashr_int_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (simp add: min_def; fail), (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
    | (use i uv jw b in simp; fail))+
  done

context scaling_graph
begin

lemma sw_bound: "i < M \<Longrightarrow> \<bar>sw ! i\<bar> \<le> 2 ^ 126"
proof -
  assume i: "i < M"
  have w: "\<bar>w ! i\<bar> \<le> 2 ^ 63" using w64[of i] i by (simp add: M_def abs_le_iff)
  have s: "(2::int) ^ shift \<le> 2 ^ 63" using shift_le by (intro power_increasing) simp_all
  have "\<bar>sw ! i\<bar> = \<bar>w ! i\<bar> * 2 ^ shift" using i by (simp add: sw_def M_def abs_mult)
  also have "\<dots> \<le> 2 ^ 63 * 2 ^ 63" using w s by (intro mult_mono) simp_all
  finally show ?thesis by (simp add: power_add[symmetric])
qed

lemma div_bound: "\<bar>a\<bar> \<le> (2::int) ^ 126 \<Longrightarrow> \<bar>a div 2 ^ j\<bar> \<le> 2 ^ 126"
proof -
  assume a: "\<bar>a\<bar> \<le> (2::int) ^ 126"
  have lo: "(- (2 ^ 126)) div (2::int) ^ j \<le> a div 2 ^ j" using a by (intro zdiv_mono1) simp_all
  have lo': "- (2 ^ 126) \<le> (- (2 ^ 126)) div (2::int) ^ j"
    using zdiv_mono2_neg[of "- (2 ^ 126)" 1 "(2::int) ^ j"] by simp
  have hi: "a div 2 ^ j \<le> 2 ^ 126"
  proof -
    have "a div (2::int) ^ j \<le> (2 ^ 126) div 2 ^ j" using a by (intro zdiv_mono1) simp_all
    also have "\<dots> \<le> 2 ^ 126" by (rule zdiv_le_dividend) simp_all
    finally show ?thesis .
  qed
  show ?thesis using lo lo' hi by simp
qed


lemma scale_costs_correct:
  assumes pr: "length pr = N" "\<forall>v<N. \<bar>pr ! v\<bar> \<le> 2 ^ 250" and j: "j < 256"
    and fit: "\<forall>i<M. costs j pr ! i \<in> sints 64" and cst: "length cst = M" and Mm: "M < max_snat 64"
  shows "scale_costs ef et sw pr j limit cst M \<le> SPECT (emb (\<lambda>r. r = costs j pr) (ecredits (23 * M + 3)))"
proof -
  let ?I = "\<lambda>i r. r = take i (costs j pr) @ drop i cst"
  let ?C = "edge_charge + Abstract_Cost.cost ''trunc'' (1::nat) + mop_array_upd_cost"
  have lc: "length (costs j pr) = M" by (simp add: costs_def)
  have loop: "scale_costs ef et sw pr j limit cst M \<le> SPECT (emb (?I M) (lift_acost (row_loop_cost M ?C)))"
    unfolding scale_costs_def
  proof (rule row_loop_rule[OF Mm])
    show "?I 0 cst" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i r assume i: "i < M" and I: "?I i r"
    have u: "ef ! i < N" "et ! i < N" using ends i by (simp_all add: M_def)
    have li: "i < length ef" "i < length et" "i < length sw" using i lens by (simp_all add: M_def sw_def)
    have q: "\<bar>sw ! i div 2 ^ j\<bar> \<le> 2 ^ 126" by (rule div_bound[OF sw_bound[OF i]])
    have p: "\<bar>pr ! (ef ! i)\<bar> \<le> 2 ^ 250" "\<bar>pr ! (et ! i)\<bar> \<le> 2 ^ 250" using pr(2) u by simp_all
    have b: "sw ! i div 2 ^ j + 2 \<in> sints 256" "sw ! i div 2 ^ j + 2 + pr ! (ef ! i) \<in> sints 256"
      "sw ! i div 2 ^ j + 2 + pr ! (ef ! i) - pr ! (et ! i) \<in> sints 256"
      using q p by (auto simp: sints_num abs_le_iff)
    note E = edge_cost_correct[OF li u[folded pr(1)] j b, of limit]
    have ci: "costs j pr ! i = min limit (sw ! i div 2 ^ j + 2 + pr ! (ef ! i) - pr ! (et ! i))"
      using i by (simp add: costs_def)
    have up: "r[i := costs j pr ! i] = take (Suc i) (costs j pr) @ drop (Suc i) cst"
      using I i lc cst by (simp add: take_Suc_conv_app_nth list_update_append Cons_nth_drop_Suc[symmetric])
    have ri: "i < length r" using I i lc cst by simp
    show "doN { c \<leftarrow> edge_cost ef et sw pr j limit i; ASSERT (c \<in> sints 64); c64 \<leftarrow> SPECc1 ''trunc'' id c;
        mop_array_upd r i c64 } \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding SPECc1_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF E])
      apply ((rule emb_leI, (use up ci in simp; fail), (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use fit[rule_format, OF i] ci ri in simp; fail))+
      done
  qed
  have loop2: "scale_costs ef et sw pr j limit cst M \<le> SPECT (emb (\<lambda>r. r = costs j pr) (lift_acost (row_loop_cost M ?C)))"
    using loop lc cst by simp
  show ?thesis
    apply (rule spec_to_credits[OF loop2])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
qed

end

lemma add_corr_prog_correct:
  assumes n: "length pr = n" "length lv = n" "length ord = n" "n < max_snat 64" "\<forall>a<n. ord ! a < n"
    and z: "\<forall>a<n. lv ! a \<le> z \<and> z - lv ! a \<le> 2 ^ 62" and b: "\<forall>v<n. \<bar>pr ! v\<bar> \<le> 2 ^ 250"
  shows "add_corr_prog ord lv z pr n \<le> SPECT (emb
    (\<lambda>r. r = fold (\<lambda>i p. p[ord ! i := p ! (ord ! i) + (int (lv ! i) - int z)]) [0..<n] pr) (ecredits (17 * n + 3)))"
proof -
  let ?f = "\<lambda>i p. p[ord ! i := p ! (ord ! i) + (int (lv ! i) - int z)]"
  let ?I = "\<lambda>i r. r = fold ?f [0..<i] pr \<and> length r = n \<and> (\<forall>v<n. \<bar>r ! v\<bar> \<le> 2 ^ 250 + int i * 2 ^ 62)"
  let ?C = "mop_array_nth_cost + mop_array_nth_cost + Abstract_Cost.cost ''sub'' (1::nat) + Abstract_Cost.cost ''zext'' 1
    + mop_array_nth_cost + Abstract_Cost.cost ''sub'' 1 + mop_array_upd_cost"
  have loop: "add_corr_prog ord lv z pr n \<le> SPECT (emb (?I n) (lift_acost (row_loop_cost n ?C)))"
    unfolding add_corr_prog_def
  proof (rule row_loop_rule[OF n(4), where I="?I"])
    show "?I 0 pr" using n b by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i r assume i: "i < n" and I: "?I i r"
    have Ir: "length r = n" "\<forall>v<n. \<bar>r ! v\<bar> \<le> 2 ^ 250 + int i * 2 ^ 62" using I by blast+
    have o: "ord ! i < n" "ord ! i < length r" using n(5) i Ir(1) by simp_all
    have l: "lv ! i \<le> z" "z - lv ! i \<le> 2 ^ 62" using z i by simp_all
    have rb: "\<bar>r ! (ord ! i)\<bar> \<le> 2 ^ 250 + int i * 2 ^ 62" using Ir(2) o(1) by simp
    have ib: "int i * 2 ^ 62 \<le> 2 ^ 63 * 2 ^ 62" using i n(4) by (intro mult_right_mono) (simp_all add: max_snat_def)
    have dz: "int (z - lv ! i) \<le> 2 ^ 62" using l(2) by simp
    have s: "r ! (ord ! i) - int (z - lv ! i) \<in> sints 256"
      using rb ib dz by (auto simp: sints_num abs_le_iff)
    have zl: "z - lv ! i < max_snat 64" using l(2) by (simp add: max_snat_def)
    have eq: "r[ord ! i := r ! (ord ! i) - int (z - lv ! i)] = ?f i r" using l(1) by (simp add: of_nat_diff algebra_simps)
    have nb: "\<forall>v<n. \<bar>(?f i r) ! v\<bar> \<le> 2 ^ 250 + int (Suc i) * 2 ^ 62"
    proof (intro allI impI)
      fix v assume v: "v < n"
      show "\<bar>(?f i r) ! v\<bar> \<le> 2 ^ 250 + int (Suc i) * 2 ^ 62"
      proof (cases "v = ord ! i")
        case True
        then show ?thesis using rb dz l(1) o by (simp add: nth_list_update abs_le_iff of_nat_diff)
      next
        case False
        have "\<bar>r ! v\<bar> \<le> 2 ^ 250 + int i * 2 ^ 62" using Ir(2) v by simp
        then show ?thesis using False by (simp add: nth_list_update)
      qed
    qed
    have li: "i < length ord" "i < length lv" using i n by simp_all
    have fe: "?f i r = fold ?f [0..<Suc i] pr" using I by simp
    have nI: "?I (Suc i) (?f i r)" by (intro conjI fe nb) (simp add: Ir(1))
    show "doN { v \<leftarrow> mop_array_nth ord i; l \<leftarrow> mop_array_nth lv i; ASSERT (l \<le> z);
        dl \<leftarrow> SPECc2 ''sub'' (-) z l; dw \<leftarrow> SPECc1 ''zext'' int dl; p \<leftarrow> mop_array_nth r v;
        ASSERT (p - dw \<in> sints 256); q \<leftarrow> SPECc2 ''sub'' (-) p dw; mop_array_upd r v q }
      \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding SPECc1_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb_leI, (simp only: eq, rule nI), (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use li o l s zl in simp; fail))+
      done
  qed
  have loop2: "add_corr_prog ord lv z pr n \<le> SPECT (emb (\<lambda>r. r = fold ?f [0..<n] pr) (lift_acost (row_loop_cost n ?C)))"
    by (rule order.trans[OF loop]) (auto simp: le_fun_def emb'_def)
  show ?thesis
    apply (rule spec_to_credits[OF loop2])
     apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
    by (simp only: credit_sums; simp)
qed


subsection \<open>One scale\<close>

type_synonym sstate = "nat \<times> bool \<times> int list \<times> int list \<times> nat list \<times> nat list \<times> nat list \<times> nat list \<times> nat list
  \<times> int list \<times> nat list \<times> nat"

text \<open>The potential is called rather than inlined, so that the recursion is a function of its own
  in the generated code; the call costs one \<open>call\<close> credit per round.\<close>

definition potential_call where
  "potential_call N st0 to0 eid0 st1 to1 eid1 cst mass L S vs n d0 ix mem ban0 ban1 lab seen e
     = mop_call (potential_prog N st0 to0 eid0 st1 to1 eid1 cst mass L S vs n d0 ix mem ban0 ban1 lab seen e)"

definition scale_step where
  "scale_step N st0 to0 eid0 st1 to1 eid1 mass L S ef et sw lmt M =
    (\<lambda>(k, neg, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e). doN {
     ASSERT (1 \<le> k);
     j \<leftarrow> SPECc2 ''sub'' (-) k 1;
     jw \<leftarrow> SPECc1 ''zext'' id j;
     pr \<leftarrow> double_prices pr N;
     cst \<leftarrow> scale_costs ef et sw pr jw lmt cst M;
     ASSERT (4 * N < max_snat 64);
     n4 \<leftarrow> SPECc2 ''mul'' (*) 4 N;
     (ord, st, z, lv, ix, mem, ban0, ban1, lab, seen, e) \<leftarrow>
       potential_call N st0 to0 eid0 st1 to1 eid1 cst mass L S ord N n4 ix mem ban0 ban1 lab seen e;
     ok \<leftarrow> SPECc2 ''icmp_eq'' (=) st 1;
     MIf ok (doN {
         pr \<leftarrow> add_corr_prog ord lv z pr N;
         RETURN (j, False, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e)
       }) (RETURN (j, True, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e))
   })"

definition scaling_cond :: "sstate \<Rightarrow> (bool, ecost) nrest" where
  "scaling_cond = (\<lambda>(k, neg, _). MIf neg (RETURN False) (SPECc2 ''icmp_slt'' (<) 0 k))"

definition scaling_loop where
  "scaling_loop N st0 to0 eid0 st1 to1 eid1 mass L S ef et sw lmt M scales pr cst ord ix mem ban0 ban1 lab seen e =
     monadic_WHILEIT (\<lambda>_. True) scaling_cond (scale_step N st0 to0 eid0 st1 to1 eid1 mass L S ef et sw lmt M)
       (scales, False, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e)"

definition scaling_test :: "nat \<Rightarrow> sstate \<Rightarrow> (bool, ecost) nrest" where
  "scaling_test h = (\<lambda>(k, neg, _). MIf neg (RETURN False) (SPECc2 ''icmp_slt'' (<) h k))"

definition scaling_until where
  "scaling_until h N st0 to0 eid0 st1 to1 eid1 mass L S ef et sw lmt M scales pr cst ord ix mem ban0 ban1 lab seen e =
     monadic_WHILEIT (\<lambda>_. True) (scaling_test h) (scale_step N st0 to0 eid0 st1 to1 eid1 mass L S ef et sw lmt M)
       (scales, False, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e)"

lemma emb'_weaken:
  "M \<le> SPECT (emb' Q T) \<Longrightarrow> (\<And>x. Q x \<Longrightarrow> Q' x \<and> T x \<le> T' x) \<Longrightarrow> M \<le> SPECT (emb' Q' T')"
  by (erule order.trans) (auto simp: emb'_def le_fun_def)

text \<open>The graph of the scaling loop: the potential needs the number of heads of a vertex bounded
  by its reverse degree, and all volumes below \<open>2^53\<close>.\<close>

locale scale_prog = scaling_graph N st0 to0 eid0 st1 to1 eid1 ef et w order
  for N st0 to0 eid0 st1 to1 eid1 ef et w order +
  assumes heads0: "\<And>x. x < N \<Longrightarrow> count_list to0 x \<le> deg st1 x"
    and small: "N + length to0 + length to1 < 2 ^ 53"
begin

lemma L_small: "(2::nat) ^ L < 2 ^ 56"
proof -
  have "sum_list mass - 1 < 2 ^ 53" using vol small by simp
  then have "bits (sum_list mass - 1) \<le> 53" by (rule bits_below)
  then have "L \<le> 53" by (simp add: L_def)
  then have "(2::nat) ^ L \<le> 2 ^ 53" by (intro power_increasing) simp_all
  then show ?thesis by simp
qed

lemma limit_small: "limit < 2 ^ 56" using small by (simp add: limit_def)

lemma M_le: "M \<le> length to0"
proof -
  have "{..<M} \<subseteq> (\<lambda>e. eid0 ! e) ` {..<length to0}"
  proof
    fix i assume "i \<in> {..<M}"
    then have i: "i < length w" "ef ! i < N" using ends by (simp_all add: M_def)
    obtain e where e: "e \<in> set (out_edges st0 (ef ! i))" "eid0 ! e = i" using all0[OF i(1)] by blast
    have "e < st0 ! N" by (rule out_lt[OF csr0(3,1) i(2) e(1)])
    then show "i \<in> (\<lambda>e. eid0 ! e) ` {..<length to0}" using e(2) csr0(4) by force
  qed
  then have "card {..<M} \<le> card ((\<lambda>e. eid0 ! e) ` {..<length to0})" by (rule card_mono[rotated]) simp
  also have "\<dots> \<le> card {..<length to0}" by (rule card_image_le) simp
  finally show ?thesis by simp
qed

lemma scale_pot:
  assumes c: "\<forall>i<M. - 2 \<le> costs j pr ! i"
  shows "pot_prog N st0 to0 eid0 st1 to1 eid1 (costs j pr) mass L S Eg (cwj j pr) {..<N}"
proof -
  have r: "pot_root N st0 to0 eid0 st1 to1 eid1 (costs j pr) mass L S Eg (cwj j pr) {..<N}" by (rule scale_root[OF c])
  have cb: "\<bar>costs j pr ! i\<bar> < 2 ^ 56" if "i < length (costs j pr)" for i
  proof -
    have i: "i < M" using that by (simp add: len_costs M_def)
    have "costs j pr ! i \<le> limit" using i by (simp add: costs_def)
    then show ?thesis using c i limit_small by (auto simp: abs_less_iff)
  qed
  show ?thesis
    unfolding pot_prog_def pot_prog_axioms_def
    using r heads0 small L_small cb by auto
qed

abbreviation "tw \<equiv> pot_ctx.twork mass S"

definition SC :: nat where "SC = 26 * N + 23 * M + 21"

lemma pbound_wide: "pbound t pr \<Longrightarrow> t \<le> 127 \<Longrightarrow> v < N \<Longrightarrow> \<bar>2 * pr ! v\<bar> \<le> 2 ^ 250"
proof -
  assume b: "pbound t pr" and t: "t \<le> 127" and v: "v < N"
  have p: "- (2 * int N * (2 ^ t - 1)) \<le> pr ! v" "pr ! v \<le> 0" using b v by (simp_all add: pbound_def)
  have "2 * int N * (2 ^ t - 1) \<le> 2 * 2 ^ 62 * 2 ^ 127"
  proof (intro mult_mono)
    show "int N \<le> 2 ^ 62" using sizes(2) by simp
    have "(2::int) ^ t \<le> 2 ^ 127" using t by (intro power_increasing) simp_all
    then show "(2::int) ^ t - 1 \<le> 2 ^ 127" by simp
  qed simp_all
  then show ?thesis using p by (simp add: abs_le_iff)
qed

context fixes cut :: nat
begin

definition interval_run where "interval_run = sloop (rev [cut..<scales]) (replicate N 0) state0"

definition sinv :: "sstate \<Rightarrow> bool" where
  "sinv = (\<lambda>(k, neg, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e).
     cut \<le> k \<and> k \<le> scales \<and> ord = order \<and> mem = replicate N 0 \<and> ban0 = replicate N 0 \<and> ban1 = replicate N 0
     \<and> length cst = M \<and> length pr = N \<and> sok (ix, (lab, seen, e))
     \<and> (\<exists>ts. (\<not> neg \<longrightarrow> red_ok k pr \<and> pbound (scales - k) pr
              \<and> interval_run = (case sloop (rev [cut..<k]) pr (ix, (lab, seen, e)) of (r, ts') \<Rightarrow> (r, ts @ ts')))
          \<and> (neg \<longrightarrow> interval_run = (SNeg, ts))))"

definition spot :: "sstate \<Rightarrow> nat" where
  "spot = (\<lambda>(k, neg, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e).
     e + (if neg then 0 else SC * (k-cut) + sum_list (map tw (snd (sloop (rev [cut..<k]) pr (ix, (lab, seen, e)))))))"

lemma spot_simp: "spot (k, neg, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e)
    = e + (if neg then 0 else SC * (k-cut) + sum_list (map tw (snd (sloop (rev [cut..<k]) pr (ix, (lab, seen, e))))))"
  by (simp add: spot_def)

lemma scale_step_correct:
  assumes I: "sinv s" and g: "\<not> fst (snd s) \<and> cut < fst s"
  shows "scale_step N st0 to0 eid0 st1 to1 eid1 mass L S ef et sw limit M s
    \<le> SPECT (emb' (\<lambda>s'. sinv s' \<and> spot s' + (1 + 2) \<le> spot s) (\<lambda>s'. ecredits (spot s - spot s' - (1 + 2))))"
proof -
  obtain k neg pr cst ord ix mem ban0 ban1 lab seen e where s: "s = (k, neg, pr, cst, ord, ix, mem, ban0, ban1, lab, seen, e)"
    by (rule that[of "fst s" "fst (snd s)" "fst (snd (snd s))" "fst (snd (snd (snd s)))" "fst (snd (snd (snd (snd s))))" "fst (snd (snd (snd (snd (snd s)))))" "fst (snd (snd (snd (snd (snd (snd s))))))" "fst (snd (snd (snd (snd (snd (snd (snd s)))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd s))))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd (snd s)))))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd s))))))))))" "snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd s))))))))))"]) simp
  obtain ts where I': "k \<le> scales" "ord = order" "mem = replicate N 0" "ban0 = replicate N 0" "ban1 = replicate N 0"
    "length cst = M" "length pr = N" "sok (ix, (lab, seen, e))" "red_ok k pr" "pbound (scales - k) pr"
    "interval_run = (case sloop (rev [cut..<k]) pr (ix, (lab, seen, e)) of (r, ts') \<Rightarrow> (r, ts @ ts'))"
    using I g unfolding s sinv_def prod.case by auto
  obtain j where kj: "k = Suc j" using g s by (cases k) auto
  have cj: "cut \<le> j" using g s kj by simp
  have diff: "k-cut=Suc (j-cut)" using kj cj by arith
  let ?s = "(ix, (lab, seen, e))" and ?pr2 = "map (\<lambda>p. 2 * p) pr"
  let ?c = "costs j ?pr2"
  have cl: "\<forall>i<M. - 2 \<le> ?c ! i" by (rule costs_low[OF I'(9)[unfolded kj] I'(7)])
  interpret P: pot_prog N st0 to0 eid0 st1 to1 eid1 ?c mass L S Eg "cwj j ?pr2" "{..<N}" by (rule scale_pot[OF cl])
  have so: "split_ctx.marks_ok N (lab, seen, e)" "length ix = N" using I'(8) by (simp_all add: sok_def)
  have pre: "P.pre order (4 * N) ?s" using order sizes(1) so by (cases order) (auto simp: P.pre_def len_order)
  obtain r t s' where pc: "P.potential order (4 * N) ?s = Some (r, t, s')" "P.post order (4 * N) r t s'"
    using P.potential_correct[OF pre] by blast
  have pres: "P.pres order (4 * N) ix (lab, seen, e) = (r, t, s')" using pc(1) by (simp add: P.pres_def)
  have nb: "\<not> (\<exists>i<M. ?c ! i < - 2)" using cl by force
  have sl: "sloop (rev [cut..<k]) pr ?s = (case r of NegCycle \<Rightarrow> (SNeg, [t])
      | Return corr \<Rightarrow> (case sloop (rev [cut..<j]) (add_corr ?pr2 corr) s' of (r', ts') \<Rightarrow> (r', t # ts')))"
    using pc(1) nb cj unfolding kj by (cases r) (auto simp: Let_def)
  have po: "split_ctx.marks_ok N (snd s')" "length (fst s') = N"
    "\<And>corr. r = Return corr \<Longrightarrow> P.labels_ok order corr" using pc(2) by (simp_all add: P.post_def)
  have Nm: "N < max_snat 64" "M < max_snat 64" using sizes M_le by (simp_all add: max_snat_def)
  have t127: "scales - k \<le> 127" using scales_le by simp
  have b2: "\<forall>v<N. \<bar>?pr2 ! v\<bar> \<le> 2 ^ 250" using pbound_wide[OF I'(10) t127] I'(7) by simp
  have b1: "\<forall>v<N. \<bar>pr ! v\<bar> \<le> 2 ^ 250" using b2 I'(7) by (auto simp: abs_le_iff)
  note DP = double_prices_correct[OF I'(7) Nm(1) b1]
  have j256: "j < 256" using I'(1) kj scales_le by simp
  have fit: "\<forall>i<M. ?c ! i \<in> sints 64"
  proof (intro allI impI)
    fix i assume i: "i < M"
    have "?c ! i \<le> limit" using i by (simp add: costs_def)
    then show "?c ! i \<in> sints 64" using cl i limit_small by (auto simp: sints_num)
  qed
  have SCg: "scale_costs ef et sw pp jj limit cst M \<le> SPECT (emb (\<lambda>r. r = ?c) (ecredits (23 * M + 3)))"
    if "pp = ?pr2" "jj = j" for pp jj
    unfolding that using scale_costs_correct[of ?pr2 j cst] I'(6,7) b2 j256 fit Nm(2) by simp
  have POTg: "potential_prog N st0 to0 eid0 st1 to1 eid1 cc mass L S order N n4 ix (replicate N 0) (replicate N 0)
      (replicate N 0) lab seen e
    \<le> SPECT (emb' (P.pot_post order (4 * N) ix (lab, seen, e)) (P.pot_cost order (4 * N) ix (lab, seen, e)))"
    if "cc = ?c" "n4 = 4 * N" for cc n4
  proof -
    have "P.pot_pre (order, N, 4 * N, ix, replicate N 0, replicate N 0, replicate N 0, lab, seen, e)"
      using pre by (simp add: P.pot_pre_def len_order)
    from P.potential_prog_correct[OF this] show ?thesis
      unfolding that potential_prog_def by (simp add: P.pot_spec_def)
  qed
  have POTc: "potential_call N st0 to0 eid0 st1 to1 eid1 cc mass L S order N n4 ix (replicate N 0) (replicate N 0)
      (replicate N 0) lab seen e
    \<le> SPECT (emb' (P.pot_post order (4 * N) ix (lab, seen, e))
        (\<lambda>r. Abstract_Cost.cost ''call'' 1 + P.pot_cost order (4 * N) ix (lab, seen, e) r))"
    if "cc = ?c" "n4 = 4 * N" for cc n4
    unfolding potential_call_def by (rule call_add_cost[OF POTg[OF that]])
  have RES: "ord' = order \<and> mem' = replicate N 0 \<and> b0 = replicate N 0 \<and> b1 = replicate N 0
      \<and> s' = (ix', (lab', seen', e')) \<and> e' \<le> e + tw t
      \<and> P.pot_cost order (4 * N) ix (lab, seen, e) (ord', st, z, lv, ix', mem', b0, b1, lab', seen', e') = ecredits (e + tw t - e')
      \<and> (st = 1 \<longrightarrow> r = Return (map (\<lambda>x. int x - int z) lv) \<and> length lv = N
           \<and> (\<forall>a<N. lv ! a \<le> z \<and> z - lv ! a \<le> 2 ^ 62))
      \<and> (st \<noteq> 1 \<longrightarrow> r = NegCycle)"
    if post: "P.pot_post order (4 * N) ix (lab, seen, e) (ord', st, z, lv, ix', mem', b0, b1, lab', seen', e')"
    for ord' st z lv ix' mem' b0 b1 lab' seen' e'
  proof -
    have q: "ord' = order" "mem' = replicate N 0" "b0 = replicate N 0" "b1 = replicate N 0" "s' = (ix', (lab', seen', e'))"
      "P.res_ok order r (st, z, lv)" "e' \<le> e + tw t"
      using post unfolding P.pot_post_def pres by simp_all
    have c: "P.pot_cost order (4 * N) ix (lab, seen, e) (ord', st, z, lv, ix', mem', b0, b1, lab', seen', e') = ecredits (e + tw t - e')"
      by (simp add: P.pot_cost_def pres)
    have r1: "r = Return (map (\<lambda>x. int x - int z) lv) \<and> length lv = N \<and> (\<forall>a<N. lv ! a \<le> z \<and> z - lv ! a \<le> 2 ^ 62)"
      if st: "st = 1"
    proof -
      obtain corr where rc: "r = Return corr" using q(6) st by (cases r) (auto simp: P.res_ok_def)
      have cz: "map (\<lambda>x. int x - int z) lv = corr" "2 * length order \<le> z" using q(6) rc by (simp_all add: P.res_ok_def)
      have lo: "P.labels_ok order corr" by (rule po(3)[OF rc])
      have lc: "length corr = N" "\<forall>a<N. - 2 * int N \<le> corr ! a \<and> corr ! a \<le> 0"
        using lo by (simp_all add: P.labels_ok_def len_order)
      have ll: "length lv = N" using cz(1) lc(1) by (metis length_map)
      have "lv ! a \<le> z \<and> z - lv ! a \<le> 2 ^ 62" if a: "a < N" for a
      proof -
        have "corr ! a = int (lv ! a) - int z" using cz(1) a ll by (metis nth_map)
        moreover have "- 2 * int N \<le> corr ! a" "corr ! a \<le> 0" using lc(2) a by simp_all
        moreover have "2 * int N \<le> 2 ^ 62" using small by simp
        ultimately have i: "int (lv ! a) \<le> int z" "int z - int (lv ! a) \<le> 2 ^ 62" by linarith+
        then have l1: "lv ! a \<le> z" by simp
        have "int (z - lv ! a) \<le> 2 ^ 62" using i(2) l1 by (simp add: of_nat_diff)
        then have "int (z - lv ! a) \<le> int (2 ^ 62)" by simp
        then have "z - lv ! a \<le> 2 ^ 62" by (simp only: of_nat_le_iff)
        then show ?thesis using l1 by simp
      qed
      then show ?thesis using rc cz(1) ll by simp
    qed
    have r0: "r = NegCycle" if st: "st \<noteq> 1" using q(6) st by (cases r) (auto simp: P.res_ok_def)
    show ?thesis using q c r1 r0 by blast
  qed
  have ADDg: "add_corr_prog ord' lv z pp N \<le> SPECT (emb (\<lambda>r. r = add_corr ?pr2 (map (\<lambda>x. int x - int z) lv))
      (ecredits (17 * N + 3)))"
    if "ord' = order" "pp = ?pr2" "length lv = N" "\<forall>a<N. lv ! a \<le> z \<and> z - lv ! a \<le> 2 ^ 62" for ord' pp lv z
  proof -
    have "add_corr_prog order lv z ?pr2 N \<le> SPECT (emb (\<lambda>r. r = fold (\<lambda>i p. p[order ! i := p ! (order ! i)
        + (int (lv ! i) - int z)]) [0..<N] ?pr2) (ecredits (17 * N + 3)))"
      by (rule add_corr_prog_correct) (use that I'(7) b2 Nm order in \<open>auto simp: len_order\<close>)
    moreover have "fold (\<lambda>i p. p[order ! i := p ! (order ! i) + (int (lv ! i) - int z)]) [0..<N] ?pr2
        = add_corr ?pr2 (map (\<lambda>x. int x - int z) lv)"
      unfolding add_corr_def using that(3) by (intro fold_cong) simp_all
    ultimately show ?thesis unfolding that(1,2) by simp
  qed
  have lpr2: "length ?pr2 = N" using I'(7) by simp
  have nf: "\<not> neg" using g s by simp
  have spotS: "spot s = e + SC * (k-cut) + sum_list (map tw (snd (sloop (rev [cut..<k]) pr ?s)))"
    using nf by (simp add: s spot_def)
  have NR: "sinv (j, False, add_corr ?pr2 corr, ?c, order, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
      \<and> spot (j, False, add_corr ?pr2 corr, ?c, order, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
          + e + tw t + SC = spot s + e'"
    if rc: "r = Return corr" and ss: "s' = (ix', (lab', seen', e'))" for corr ix' lab' seen' e'
  proof -
    have lo: "P.labels_ok order corr" by (rule po(3)[OF rc])
    have lc: "length corr = N" "\<forall>a<N. - 2 * int N \<le> corr ! a \<and> corr ! a \<le> 0"
      "\<forall>a<N. \<forall>b<N. (order ! a, order ! b) \<in> Eg \<longrightarrow> corr ! b \<le> corr ! a + cwj j ?pr2 (order ! a) (order ! b)"
      using lo by (simp_all add: P.labels_ok_def len_order)
    note SO = step_ok[OF I'(10) lc]
    have ps: "Suc (scales - k) = scales - j" using I'(1) kj by simp
    have sl': "sloop (rev [cut..<k]) pr ?s = (case sloop (rev [cut..<j]) (add_corr ?pr2 corr) s' of (r', ts') \<Rightarrow> (r', t # ts'))"
      using sl rc by simp
    have so': "sok (ix', (lab', seen', e'))" using po(1,2) ss by (simp add: sok_def)
    have la: "length (add_corr ?pr2 corr) = N" by (rule add_corr_nth(1)[OF lpr2])
    have lcst: "length ?c = M" by (simp add: len_costs M_def)
    have inv: "sinv (j, False, add_corr ?pr2 corr, ?c, order, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')"
      unfolding sinv_def prod.case
      using I'(1,11) kj cj SO ps sl' so' la lcst ss
      by (intro conjI exI[of _ "ts @ [t]"]) (auto split: prod.splits)
    have pt: "spot (j, False, add_corr ?pr2 corr, ?c, order, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
          + e + tw t + SC = spot s + e'"
    proof -
      obtain r' ts' where sq: "sloop (rev [cut..<j]) (add_corr ?pr2 corr) s' = (r', ts')" by (cases "sloop (rev [cut..<j]) (add_corr ?pr2 corr) s'")
      show ?thesis unfolding spotS spot_simp sl' ss[symmetric] sq using diff by (simp add: algebra_simps)
    qed
    show ?thesis using inv pt by blast
  qed
  have NN: "sinv (j, True, ?pr2, ?c, order, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
      \<and> spot (j, True, ?pr2, ?c, order, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
          + e + tw t + SC \<le> spot s + e'"
    if rc: "r = NegCycle" and ss: "s' = (ix', (lab', seen', e'))" for ix' lab' seen' e'
  proof -
    have sl': "sloop (rev [cut..<k]) pr ?s = (SNeg, [t])" using sl rc by simp
    have so': "sok (ix', (lab', seen', e'))" using po(1,2) ss by (simp add: sok_def)
    have lcst: "length ?c = M" by (simp add: len_costs M_def)
    have inv: "sinv (j, True, ?pr2, ?c, order, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')"
      unfolding sinv_def prod.case
      using I'(1,11) kj cj sl' so' lpr2 lcst
      by (intro conjI exI[of _ "ts @ [t]"]) auto
    have pt: "spot (j, True, ?pr2, ?c, order, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
          + e + tw t + SC \<le> spot s + e'"
      unfolding spotS spot_simp sl' diff by simp
    show ?thesis using inv pt by blast
  qed
  show ?thesis
    unfolding scale_step_def s prod.case I'(2-5) SPECc2_def SPECc1_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF DP] gwp_use_spec[OF SCg] gwp_use_spec[OF POTc] gwp_use_spec[OF ADDg])
    apply (all \<open>(simp add: kj Nm(1) max_snat_def; fail)?\<close>)
    apply (all \<open>(use RES in blast)?\<close>)
    subgoal premises p for x xa xb od st z lv ix' mem' g b0 b1 lab' seen' e' xc
    proof -
      note R = RES[OF p(3)]
      have eqs: "od = order" "mem' = replicate N 0" "b0 = replicate N 0" "b1 = replicate N 0" "s' = (ix', (lab', seen', e'))"
        "e' \<le> e + tw t" "P.pot_cost order (4 * N) ix (lab, seen, e) (order, st, z, lv, ix', replicate N 0, replicate N 0, replicate N 0,
          lab', seen', e') = ecredits (e + tw t - e')" "r = Return (map (\<lambda>x. int x - int z) lv)"
        using R p(4) by auto
      note NX = NR[OF eqs(8) eqs(5)]
      have sS: "spot (k, neg, pr, cst, order, ix, replicate N 0, replicate N 0, replicate N 0, lab, seen, e) = spot s"
        using s I'(2-5) by simp
      have kj1: "k - 1 = j" using kj by simp
      have ar: "spot (j, False, add_corr ?pr2 (map (\<lambda>x. int x - int z) lv), ?c, order, ix', replicate N 0, replicate N 0,
          replicate N 0, lab', seen', e') + e + tw t + SC = spot s + e'" using NX by blast
      show ?thesis
        unfolding p(5) eqs(1-4) sS kj1 eqs(7)
        apply (rule emb'_leI)
        subgoal using NX ar eqs(6) by (simp add: SC_def)
        apply credits_sum2
        using ar eqs(6) by (simp add: SC_def; arith)
    qed
    subgoal premises p for x xa xb od st z lv ix' mem' g b0 b1 lab' seen' e'
    proof -
      note R = RES[OF p(3)]
      have eqs: "od = order" "mem' = replicate N 0" "b0 = replicate N 0" "b1 = replicate N 0" "s' = (ix', (lab', seen', e'))"
        "e' \<le> e + tw t" "P.pot_cost order (4 * N) ix (lab, seen, e) (order, st, z, lv, ix', replicate N 0, replicate N 0, replicate N 0,
          lab', seen', e') = ecredits (e + tw t - e')" "r = NegCycle"
        using R p(4) by auto
      note NX = NN[OF eqs(8) eqs(5)]
      have sS: "spot (k, neg, pr, cst, order, ix, replicate N 0, replicate N 0, replicate N 0, lab, seen, e) = spot s"
        using s I'(2-5) by simp
      have kj1: "k - 1 = j" using kj by simp
      have ar: "spot (j, True, ?pr2, ?c, order, ix', replicate N 0, replicate N 0, replicate N 0, lab', seen', e')
          + e + tw t + SC \<le> spot s + e'" using NX by blast
      show ?thesis
        unfolding eqs(1-4) sS kj1 eqs(7)
        apply (rule emb'_leI)
        subgoal using NX ar eqs(6) by (simp add: SC_def)
        apply credits_sum2
        using ar eqs(6) by (simp add: SC_def; arith)
    qed
    using small by (simp add: max_snat_def)
qed


lemma scaling_test_spec: "scaling_test cut st \<le> SPECT [(\<not> fst (snd st) \<and> cut < fst st) \<mapsto>
    lift_acost (Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''icmp_slt'' 1)]"
proof -
  obtain k neg rest where st: "st = (k, neg, rest)" by (cases st) auto
  show ?thesis
    unfolding st scaling_test_def prod.case SPECc2_def SPECT_single_emb
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (all \<open>rule emb_leI\<close>)
    apply (all \<open>(simp; fail)?\<close>)
    by (simp_all add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def)+
qed

theorem scaling_until_correct:
  assumes room: "cut \<le> scales" and cst: "length cst = M"
  defines "B \<equiv> SC * (scales-cut) + sum_list (map tw (snd interval_run))"
  shows "scaling_until cut N st0 to0 eid0 st1 to1 eid1 mass L S ef et sw limit M scales (replicate N 0) cst order
      (replicate N 0) (replicate N 0) (replicate N 0) (replicate N 0) (replicate N 0) (replicate N 0) 0
    \<le> SPECT (emb' (\<lambda>(k, neg, pr, cst', ord, ix, mem, ban0, ban1, lab, seen, e).
        (neg \<longleftrightarrow> fst interval_run = SNeg) \<and> (\<not> neg \<longrightarrow> fst interval_run = SPrice pr) \<and> ord = order \<and> e \<le> B)
      (\<lambda>(k, neg, pr, cst', ord, ix, mem, ban0, ban1, lab, seen, e). ecredits (B + (1 + 2) - e)))"
proof -
  let ?s0 = "(scales, False, replicate N (0::int), cst, order, replicate N 0, replicate N 0, replicate N 0, replicate N 0,
    replicate N (0::int), replicate N 0, 0::nat)"
  have I0: "sinv ?s0"
    unfolding sinv_def prod.case using room cst red0 sok0
    by (intro conjI exI[of _ "[]"]) (auto simp: pbound_def state0_def interval_run_def split: prod.splits)
  have P0: "spot ?s0 = B" by (simp add: spot_simp B_def interval_run_def state0_def)
  have Cc: "Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''icmp_slt'' 1 \<le> credits 1"
    by (auto simp: Abstract_Cost.cost_def credits_def less_eq_acost_def zero_acost_def llvm_currencies_def plus_acost_alt)
  note W = while_credits[where I=sinv and P=spot and g="\<lambda>st. \<not> fst (snd st) \<and> cut < fst st", OF I0 scaling_test_spec Cc
      scale_step_correct]
  show ?thesis
    unfolding scaling_until_def
  proof (rule emb'_weaken[OF W])
    fix st assume Q: "sinv st \<and> \<not> (\<not> fst (snd st) \<and> cut < fst st) \<and> spot st \<le> spot ?s0"
    obtain k neg pr cst' ord ix mem ban0 ban1 lab seen e where st: "st = (k, neg, pr, cst', ord, ix, mem, ban0, ban1, lab, seen, e)"
      by (rule that[of "fst st" "fst (snd st)" "fst (snd (snd st))" "fst (snd (snd (snd st)))" "fst (snd (snd (snd (snd st))))" "fst (snd (snd (snd (snd (snd st)))))" "fst (snd (snd (snd (snd (snd (snd st))))))" "fst (snd (snd (snd (snd (snd (snd (snd st)))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd st))))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd (snd st)))))))))" "fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd st))))))))))" "snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd st))))))))))"]) simp
    obtain ts where I': "ord = order"
      "\<not> neg \<longrightarrow> red_ok k pr \<and> pbound (scales - k) pr
         \<and> interval_run = (case sloop (rev [cut..<k]) pr (ix, (lab, seen, e)) of (r, ts') \<Rightarrow> (r, ts @ ts'))"
      "neg \<longrightarrow> interval_run = (SNeg, ts)"
      using Q unfolding st sinv_def prod.case by blast
    have stop: "neg \<or> k = cut" using Q unfolding st sinv_def by auto
    have eB: "e \<le> B" using Q P0 st by (simp add: spot_simp)
    have res: "(neg \<longleftrightarrow> fst interval_run = SNeg) \<and> (\<not> neg \<longrightarrow> fst interval_run = SPrice pr)"
    proof (cases neg)
      case True then show ?thesis using I'(3) by simp
    next
      case False
      then have "k = cut" using stop by simp
      then show ?thesis using I'(2) False by simp
    qed
    show "(case st of (k, neg, pr, cst', ord, ix, mem, ban0, ban1, lab, seen, e) \<Rightarrow>
          (neg \<longleftrightarrow> fst interval_run = SNeg) \<and> (\<not> neg \<longrightarrow> fst interval_run = SPrice pr) \<and> ord = order \<and> e \<le> B)
        \<and> ecredits (spot ?s0 - spot st + (1 + 2))
          \<le> (case st of (k, neg, pr, cst', ord, ix, mem, ban0, ban1, lab, seen, e) \<Rightarrow> ecredits (B + (1 + 2) - e))"
      using res I'(1) eB P0 st by (auto intro!: ecredits_mono simp: spot_simp)
  qed
qed


end

theorem scaling_loop_correct:
  assumes cst: "length cst = M"
  defines "B \<equiv> SC * scales + sum_list (map tw (snd scaling))"
  shows "scaling_loop N st0 to0 eid0 st1 to1 eid1 mass L S ef et sw limit M scales (replicate N 0) cst order
      (replicate N 0) (replicate N 0) (replicate N 0) (replicate N 0) (replicate N 0) (replicate N 0) 0
    \<le> SPECT (emb' (\<lambda>(k, neg, pr, cst', ord, ix, mem, ban0, ban1, lab, seen, e).
        (neg \<longleftrightarrow> fst scaling = SNeg) \<and> (\<not> neg \<longrightarrow> fst scaling = SPrice pr) \<and> ord = order \<and> e \<le> B)
      (\<lambda>(k, neg, pr, cst', ord, ix, mem, ban0, ban1, lab, seen, e). ecredits (B + (1 + 2) - e)))"
  using scaling_until_correct[where cut=0, OF zero_le cst]
  by (simp only: scaling_until_def scaling_loop_def scaling_test_def scaling_cond_def
      interval_run_def scaling_def B_def diff_zero)

text \<open>The work of the potentials over all scales is almost linear in the size of the graph.\<close>

theorem scaling_work:
  defines "V \<equiv> real (N + length to0 + length to1)"
  shows "real (sum_list (map tw (snd scaling)))
    \<le> 127 * (2300000 * (98307 * 9 * 429 / 384) * V * (log 2 V + 1)^2)"
proof -
  have c: "\<forall>i<M. - 2 \<le> costs scales (replicate N 0) ! i"
    using red0 limit_pos by (auto simp: red_ok_def costs_def)
  interpret C: pot_ctx N st0 to0 eid0 st1 to1 eid1 "costs scales (replicate N 0)" mass L S Eg "cwj scales (replicate N 0)"
    using scale_root[OF c] by (rule pot_root.axioms)
  have lw: "real (C.pwork s) \<le> 2300000 * (real (call_volume (piece s)) * log 2 (real (call_volume (piece s)))
        + real (128 * S + 1) * (real (call_volume (piece s)) + (\<Sum>c\<leftarrow>children s. real (call_volume (piece c)))))"
    if t: "t \<in> set (snd scaling)" "s \<in> subtrees t" for t s
  proof -
    interpret R: recursion "{..<N}" "\<lambda>v. mass ! v" L
      using L_bounds by unfold_locales (auto simp: mass_def sum_list_sum_nth atLeast0LessThan)
    have "round_tree t" using scaling_trees(2) t(1) by (simp add: list_all_iff)
    then have "R.wf s" using t(2) by (auto simp: round_tree_def intro: R.wf_subtrees)
    then have ps: "piece s \<subseteq> {..<N}" by (rule R.wf_piece)
    have m: "1 \<le> mass ! v" if "v \<in> piece s" for v using ps that by (auto simp: mass_nth)
    have f: "finite (piece s)" using ps finite_subset by blast
    have pv: "C.pvol c = call_volume (piece c)" for c by (simp add: C.pvol_def)
    show ?thesis using C.pwork_local[OF m f] by (simp add: pv)
  qed
  have tw_eq: "real (tw t) = tsum (\<lambda>s. real (C.pwork s)) t" for t by (rule C.twork_tsum)
  have "real (sum_list (map tw (snd scaling))) = sum_list (map (tsum (\<lambda>s. real (C.pwork s))) (snd scaling))"
    by (simp add: of_nat_sum_list_nat comp_def tw_eq)
  also have "\<dots> \<le> 127 * (2300000 * (98307 * 9 * 429 / 384) * V * (log 2 V + 1)^2)"
    unfolding V_def by (rule scaling_recursion_cost) (simp, rule lw)
  finally show ?thesis .
qed

end


subsection \<open>Refinement to LLVM\<close>

abbreviation "uncurry21 f \<equiv> uncurry (uncurry20 f)"
abbreviation "uncurry22 f \<equiv> uncurry (uncurry21 f)"
abbreviation "uncurry23 f \<equiv> uncurry (uncurry22 f)"
abbreviation "uncurry24 f \<equiv> uncurry (uncurry23 f)"
abbreviation "uncurry25 f \<equiv> uncurry (uncurry24 f)"

sepref_register double_prices edge_cost scale_costs add_corr_prog potential_prog ashr_int

sepref_def double_prices_impl is "uncurry double_prices" :: "wide_buf\<^sup>d *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a wide_buf"
  unfolding double_prices_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_def scale_costs_impl is "uncurry7 scale_costs"
  :: "light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a wide_buf\<^sup>k *\<^sub>a wide_buf\<^sup>k *\<^sub>a (snat_assn' TYPE(256))\<^sup>k *\<^sub>a wide_assn\<^sup>k
    *\<^sub>a light_kbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a light_kbuf"
  unfolding scale_costs_def edge_cost_def for_loop_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(256)") by sepref

sepref_def add_corr_impl is "uncurry4 add_corr_prog"
  :: "light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a wide_buf\<^sup>d *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a wide_buf"
  unfolding add_corr_prog_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_def scaling_loop_impl is "uncurry25 scaling_loop"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a wide_buf\<^sup>k *\<^sub>a wide_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a wide_buf\<^sup>d *\<^sub>a light_kbuf\<^sup>d
    *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d
    *\<^sub>a light_kbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a wide_buf \<times>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf
      \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn"
  unfolding scaling_loop_def scale_step_def scaling_cond_def potential_call_def
  apply (annot_snat_const "TYPE(64)") by sepref_solver

sepref_def scaling_until_impl is "uncurry (uncurry25 scaling_until)"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a wide_buf\<^sup>k *\<^sub>a wide_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a wide_buf\<^sup>d *\<^sub>a light_kbuf\<^sup>d
    *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d
    *\<^sub>a light_kbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a wide_buf \<times>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf
      \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn"
  unfolding scaling_until_def scale_step_def scaling_test_def potential_call_def
  apply (annot_snat_const "TYPE(64)") by sepref_solver

end
