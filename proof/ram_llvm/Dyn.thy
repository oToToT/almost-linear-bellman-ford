section \<open>Growable arrays\<close>
theory Dyn
  imports Mikan_RAM_LLVM.Sim_Lists
begin

text \<open>A growable array is an array, its length and its capacity, for elements of any pure
  assertion \<open>A\<close> with an initial value \<open>z\<close>. A push into a full array allocates twice the
  capacity plus one and copies. The copy costs as much as the array is long, so a push costs a
  constant only on average: the assertion of a growable array holds credits for the next copy
  (\<open>dyn_assn\<close> below). The operations are refinements of abstract list operations with
  constant costs (\<open>mop_dpush\<close>, \<open>mop_dpop\<close>, \<open>mop_dlast\<close>, \<open>mop_dnth\<close>, \<open>mop_dset\<close>,
  \<open>mop_dlen\<close>, \<open>mop_dempty\<close>), so Sepref can use them in other programs.\<close>

abbreviation "wn_assn \<equiv> snat_assn' TYPE('l::len2)"

lemma take_drop_update:
  assumes "i < length c" "i < length d"
  shows "(take i c @ drop i d)[i := c ! i] = take (Suc i) c @ drop (Suc i) d"
proof -
  have "drop i d = d ! i # drop (Suc i) d" using assms(2) by (rule Cons_nth_drop_Suc[symmetric])
  then show ?thesis using assms by (simp add: list_update_append take_Suc_conv_app_nth)
qed

lemma costmult_mono_nat: "a \<le> b \<Longrightarrow> a *m (K :: ('x, nat) acost) \<le> b *m K"
  by (cases K) (auto simp: costmult_def less_eq_acost_def intro: mult_right_mono)

lemma acost_le_ex: "(a :: ('x, nat) acost) \<le> b \<Longrightarrow> \<exists>d. b = a + d"
proof (cases a; cases b)
  fix f g assume ab: "a \<le> b" and a: "a = acostC f" and b: "b = acostC g"
  have "\<forall>x. f x \<le> g x" using ab a b by (simp add: less_eq_acost_def)
  then have "b = a + acostC (\<lambda>x. g x - f x)" using a b by (simp add: plus_acost_alt fun_eq_iff)
  then show ?thesis by blast
qed

lemma dollar_zero: "($(0::ecost)) = (\<box> :: ll_assn)"
  by (rule ext) (auto simp: time_credits_assn_def EXACT_def SND_def sep_algebra_simps zero_prod_def)

lemma htriple_EXS_pre: "(\<And>x. htriple \<alpha> (P x) c Q) \<Longrightarrow> htriple \<alpha> (EXS x. P x) c Q"
  unfolding htriple_def by (auto simp: sep_conj_exists)

lemma ent_EXS_pre: "(\<And>x. P x \<turnstile> Q) \<Longrightarrow> (EXS x. P x) \<turnstile> Q"
  by (auto simp: entails_def)

lemma llvm_waste: "llvm_htriple P c Q \<Longrightarrow> llvm_htriple ($X ** P) c Q"
proof -
  assume h: "llvm_htriple P c Q"
  have h1: "htriple ll_\<alpha> (P ** $X) c (\<lambda>r. (Q r ** GC) ** $X)" by (rule frame_rule[OF h])
  have ent: "(Q r ** GC) ** $X \<turnstile> Q r ** GC" for r
  proof -
    have g: "$X \<turnstile> GC" unfolding GC_def time_credits_assn_def by (auto simp: entails_def SND_def)
    have a: "(Q r ** GC) ** $X \<turnstile> (Q r ** GC) ** GC" by (rule conj_entails_mono[OF entails_refl g])
    have b: "((Q r ** GC) ** GC) = (Q r ** GC)" by (simp only: sep_conj_assoc GC_absorb)
    show ?thesis using a unfolding b .
  qed
  have "htriple ll_\<alpha> (P ** $X) c (\<lambda>r. Q r ** GC)" by (rule htriple_ent_post[OF ent h1])
  then show ?thesis by (simp add: sep_conj_commute)
qed


subsection \<open>Costs\<close>

text \<open>A copy of \<open>n\<close> cells, a growth, and a push; they do not depend on the elements.\<close>

definition copy_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "copy_cost n = n *m (mop_array_nth_cost + mop_array_upd_cost + for_it_cost) + for_exit_cost"

definition grow_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "grow_cost cap = cost ''add'' 1 + cost ''add'' 1 + cost'_narray_new (cap + cap + 1) + copy_cost cap"

definition dpush_cost :: "nat \<Rightarrow> nat \<Rightarrow> (char list, nat) acost" where
  "dpush_cost n cap = cost ''icmp_slt'' 1 + cost ''if'' 1 + mop_array_upd_cost + cost ''add'' 1
     + (if n < cap then 0 else grow_cost cap)"

text \<open>\<open>Kdyn\<close> pays for one copied element, two allocated cells and the fixed parts of a growth.
  An array of length \<open>n\<close> and capacity \<open>cap\<close> holds \<open>(2 n - cap) Kdyn\<close>: a push adds at most two
  units, and a push into a full array, where \<open>n = cap\<close>, finds \<open>cap\<close> units, which pay for the
  copy and leave one.\<close>

definition Kdyn :: "(char list, nat) acost" where
  "Kdyn = cost ''malloc'' 2 + mop_array_nth_cost + mop_array_upd_cost + for_it_cost + cost ''add'' 2
     + cost'_narray_new 1 + for_exit_cost"

definition dphi :: "nat \<Rightarrow> nat \<Rightarrow> (char list, nat) acost" where
  "dphi n cap = (2 * n - cap) *m Kdyn"

definition dpush_acost :: "(char list, nat) acost" where
  "dpush_acost = cost ''icmp_slt'' 1 + cost ''if'' 1 + mop_array_upd_cost + cost ''add'' 1 + 2 *m Kdyn"

context
  fixes A :: "'a \<Rightarrow> 'c::llvm_rep \<Rightarrow> assn" and z :: 'a
  assumes INIT: "GEN_ALGO z (is_init A)"
begin

lemma A_pure: "CONSTRAINT is_pure A"
  using INIT unfolding GEN_ALGO_def CONSTRAINT_def is_init_def by simp

lemma A_free: "MK_FREE A (\<lambda>_. return ())"
  by (rule mk_free_is_pure) (use A_pure in \<open>simp add: CONSTRAINT_def\<close>)

lemma A_array_free: "MK_FREE (array_assn A) narray_free"
  by (rule FREE_array_assn) (use A_pure in \<open>simp add: CONSTRAINT_def\<close>)

lemma array_nth_spec: "i < length (xs :: 'a list) \<Longrightarrow> mop_array_nth xs i \<le> SPECT (emb (\<lambda>r. r = xs ! i) (lift_acost mop_array_nth_cost))"
  unfolding mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp_all add: emb'_def)

definition dcopy :: "'l::len2 itself \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> ('a list, ecost) nrest" where
  "dcopy T c d n = wfor T 0 n (\<lambda>i d. doN { y \<leftarrow> mop_array_nth c i; mop_array_upd d i y }) d"



lemma dcopy_spec:
  assumes n: "n \<le> length c" "n \<le> length d" "n < max_snat LENGTH('l::len2)"
  shows "dcopy TYPE('l) c d n \<le> SPECT (emb (\<lambda>d'. d' = take n c @ drop n d) (lift_acost (copy_cost n)))"
proof -
  define I where "I = (\<lambda>i d'. d' = take i c @ drop i d)"
  have L: "dcopy TYPE('l) c d n \<le> SPECT (emb (I n)
      (lift_acost (sum_list (map (\<lambda>i. (mop_array_nth_cost + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost)))"
    unfolding dcopy_def
  proof (rule wfor_rule)
    show "0 \<le> n" "n < max_snat LENGTH('l)" using n by simp_all
    show "I 0 d" by (simp add: I_def)
    show "wfR2 (mop_array_nth_cost + mop_array_upd_cost)" by simp
  next
    fix i d' assume i: "0 \<le> i" "i < n" and inv: "I i d'"
    have lc: "i < length c" and lo: "i < length d'" using i inv n by (auto simp: I_def)
    have nxt: "I (Suc i) (d'[i := c ! i])" using inv i n by (simp add: I_def take_drop_update)
    show "doN { y \<leftarrow> mop_array_nth c i; mop_array_upd d' i y } \<le> SPECT (emb (I (Suc i)) (lift_acost (mop_array_nth_cost + mop_array_upd_cost)))"
      by (rule spec_bind[OF array_nth_spec[OF lc]]) (use lo nxt in \<open>auto intro: order_trans[OF array_upd_spec] simp: le_fun_def emb'_def\<close>)
  qed
  have e: "sum_list (map (\<lambda>i. (mop_array_nth_cost + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost = copy_cost n"
    unfolding copy_cost_def by (simp only: sum_list_const_acost length_upt diff_zero add.assoc)
  show ?thesis using L unfolding e I_def .
qed

text \<open>The push. Only a full array doubles, so only then must twice its capacity fit a word.\<close>

definition dpush :: "'l::len2 itself \<Rightarrow> 'a list \<times> nat \<times> nat \<Rightarrow> 'a \<Rightarrow> ('a list \<times> nat \<times> nat, ecost) nrest" where
  "dpush T s x = (case s of (c, n, cap) \<Rightarrow> doN {
     ASSERT (n \<le> cap \<and> n + 1 < max_snat LENGTH('l::len2));
     b \<leftarrow> SPECc2 ''icmp_slt'' (<) n cap;
     MIf b (doN {
         c \<leftarrow> mop_array_upd c n x;
         n \<leftarrow> SPECc2 ''add'' (+) n 1;
         RETURN (c, n, cap) })
       (doN {
         ASSERT (cap + cap + 1 < max_snat LENGTH('l));
         cap2 \<leftarrow> SPECc2 ''add'' (+) cap cap;
         cap \<leftarrow> SPECc2 ''add'' (+) cap2 1;
         d \<leftarrow> mop_array_new A z cap;
         d \<leftarrow> dcopy T c d n;
         d \<leftarrow> mop_array_upd d n x;
         n \<leftarrow> SPECc2 ''add'' (+) n 1;
         RETURN (d, n, cap) }) })"



definition dpost :: "'a list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a list \<times> nat \<times> nat \<Rightarrow> bool" where
  "dpost c n cap x = (\<lambda>(c', n', cap'). n' = Suc n \<and> length c' = cap'
     \<and> take n' c' = take n c @ [x] \<and> cap' = (if n < cap then cap else cap + cap + 1))"

lemma dpush_spec:
  assumes c: "length c = cap" "n \<le> cap" "n + n + 1 < max_snat LENGTH('l::len2)"
  shows "dpush TYPE('l) (c, n, cap) x \<le> SPECT (emb (dpost c n cap x) (lift_acost (dpush_cost n cap)))"
proof (cases "n < cap")
  case True
  show ?thesis
    unfolding dpush_def mop_array_upd_def mop_list_set_def SPECc2_def MIf_def prod.case
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using c True
    by (auto simp: emb'_def dpost_def dpush_cost_def take_update_last lift_acost_propagate lift_acost_cost
        one_enat_def add_ac intro!: lift_acost_mono)
next
  case False
  then have nc: "n = cap" using c by simp
  have cp0: "dcopy TYPE('l) c (replicate (cap + cap + 1) z) n
      \<le> SPECT (emb (\<lambda>d'. d' = take n c @ drop n (replicate (cap + cap + 1) z)) (lift_acost (copy_cost n)))"
    by (rule dcopy_spec) (use c nc in simp_all)
  have e: "take n c @ drop n (replicate (cap + cap + 1) z) = c @ replicate (cap + 1) z"
    using c nc by (simp del: replicate_Suc add: drop_replicate)
  note cp = cp0[unfolded e]
  show ?thesis
    unfolding dpush_def SPECc2_def MIf_def prod.case
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using False apply simp
    apply (rule gwp_use_spec[OF array_new_spec])
    subgoal for d
      apply hypsubst
      apply (rule gwp_bindT_I)
      apply (rule gwp_use_spec[OF cp])
      subgoal for d'
        apply hypsubst
        unfolding mop_array_upd_def mop_list_set_def
        apply (refine_vcg \<open>-\<close>)
        using c nc
        by (auto simp: emb'_def dpost_def dpush_cost_def grow_cost_def take_update_last
            lift_acost_propagate lift_acost_cost one_enat_def One_nat_def add_ac acost_le_refl)
      done
    using c nc by simp_all
qed

sepref_register "dpush TYPE('l::len2)"

abbreviation "raw_dyn_assn \<equiv> array_assn A \<times>\<^sub>a (wn_assn :: _ \<Rightarrow> 'l::len2 word \<Rightarrow> _) \<times>\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)"

sepref_def dpush_impl is "uncurry (PR_CONST (dpush TYPE('l::len2)))"
  :: "(raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l word \<times> 'l word \<Rightarrow> _)\<^sup>d *\<^sub>a A\<^sup>k
      \<rightarrow>\<^sub>a (raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l word \<times> 'l word \<Rightarrow> _)"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding PR_CONST_def dpush_def dcopy_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  supply INIT[sepref_gen_algo_rules]
  by sepref

lemmas dpush_conc = llvm_costed_refinement[OF dpush_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF dpush_spec]

subsection \<open>The credits of a growable array\<close>

lemma grow_cost_le: "grow_cost cap \<le> (cap + 1) *m Kdyn"
  unfolding grow_cost_def copy_cost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (auto simp: less_eq_acost_def costmult_def cost_def plus_acost_alt zero_acost_def algebra_simps)

lemma dpush_amort:
  assumes "n \<le> cap"
  shows "dpush_cost n cap + dphi (Suc n) (if n < cap then cap else cap + cap + 1) \<le> dpush_acost + dphi n cap"
proof -
  define b where "b = cost ''icmp_slt'' 1 + cost ''if'' 1 + mop_array_upd_cost + cost ''add'' (1::nat)"
  have base: "dpush_cost n cap = b + (if n < cap then 0 else grow_cost cap)" "dpush_acost = b + 2 *m Kdyn"
    by (simp_all add: dpush_cost_def dpush_acost_def b_def)
  have key: "(if n < cap then 0 else grow_cost cap) + dphi (Suc n) (if n < cap then cap else cap + cap + 1)
      \<le> 2 *m Kdyn + dphi n cap"
  proof (cases "n < cap")
    case True
    have a: "dphi (Suc n) cap \<le> (2 + (2 * n - cap)) *m Kdyn" unfolding dphi_def by (rule costmult_mono_nat) simp
    have b: "(2 + (2 * n - cap)) *m Kdyn = 2 *m Kdyn + dphi n cap" unfolding dphi_def by (rule costmult_add_left)
    have "0 + dphi (Suc n) cap \<le> 2 *m Kdyn + dphi n cap" using acost_le_eq_trans[OF a b] by simp
    then show ?thesis using True by simp
  next
    case False
    then have nc: "n = cap" using assms by simp
    have q: "dphi (Suc n) (if n < cap then cap else cap + cap + 1) = 1 *m Kdyn" using False nc by (simp add: dphi_def)
    have p2: "dphi n cap = cap *m Kdyn" unfolding dphi_def nc by simp
    have "grow_cost cap + 1 *m Kdyn \<le> (cap + 1) *m Kdyn + 1 *m Kdyn"
      by (rule acost_add_mono_nat[OF grow_cost_le acost_le_refl])
    also have "\<dots> = 2 *m Kdyn + cap *m Kdyn" by (simp only: costmult_add_left[symmetric]) simp
    finally have r: "grow_cost cap + 1 *m Kdyn \<le> 2 *m Kdyn + dphi n cap" unfolding p2 .
    show ?thesis unfolding q using False r by simp
  qed
  show ?thesis using acost_add_mono_nat[OF acost_le_refl[of b] key] unfolding base by (simp only: add.assoc)
qed

definition dyn_assn :: "'a list \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> assn" where
  "dyn_assn xs r = (EXS c n cap. raw_dyn_assn (c, n, cap) r
      ** \<up>(length c = cap \<and> n \<le> cap \<and> xs = take n c) ** $lift_acost (dphi n cap))"

text \<open>The push into a growable array: its credits and \<open>dpush_acost\<close> pay for the concrete
  push and leave the credits of the longer array.\<close>


text \<open>An operation that changes a growable array: if the concrete program, given credits
  \<open>C n cap\<close>, turns the array into one of length \<open>N n cap\<close> and capacity \<open>CP n cap\<close> holding
  \<open>ys\<close>, and \<open>C n cap\<close> plus the new credits are at most \<open>Acost\<close> plus the old ones, then
  \<open>Acost\<close> pays for the operation on the growable array.\<close>

lemma dyn_modify_core:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word" and f :: "('c ptr \<times> 'l word \<times> 'l word) llM"
  assumes c: "length c = cap" "n \<le> cap" "xs = take n c"
    and ppd: "pure_part (dyn_assn xs si)" and ppr: "pure_part (raw_dyn_assn (c, n, cap) si)"
    and conc: "llvm_htriple ($lift_acost (C n cap) ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) f
        (\<lambda>r. (EXS y. \<up>(Q y) ** raw_dyn_assn y r) ** hn_invalid raw_dyn_assn (c, n, cap) si ** G)"
    and amort: "C n cap + dphi n' cap' \<le> Acost + dphi n cap"
    and post: "\<And>c2 n2 cap2. Q (c2, n2, cap2) \<Longrightarrow> n2 = n' \<and> cap2 = cap' \<and> length c2 = cap2 \<and> n2 \<le> cap2 \<and> take n2 c2 = ys"
  shows "llvm_htriple (($lift_acost Acost ** $lift_acost (dphi n cap)) ** raw_dyn_assn (c, n, cap) si ** G) f
     (\<lambda>r. (EXS ys'. \<up>(ys' = ys) ** dyn_assn ys' r) ** hn_invalid dyn_assn xs si ** G)"
proof -
  obtain D where D: "Acost + dphi n cap = C n cap + dphi n' cap' + D"
    using acost_le_ex[OF amort] by blast
  have cr: "($lift_acost Acost ** $lift_acost (dphi n cap))
      = ($lift_acost D ** ($lift_acost (C n cap) ** $lift_acost (dphi n' cap')))"
    by (simp only: lift_acost_plus_distrib[symmetric] D add.commute add.left_commute)
  have conc': "htriple ll_\<alpha> (($lift_acost (C n cap) ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G)
      ** $lift_acost (dphi n' cap')) f
      (\<lambda>r. (((EXS y. \<up>(Q y) ** raw_dyn_assn y r) ** hn_invalid raw_dyn_assn (c, n, cap) si ** G) ** GC)
        ** $lift_acost (dphi n' cap'))"
    by (rule frame_rule[OF conc])
  have post': "(((EXS y. \<up>(Q y) ** raw_dyn_assn y r) ** hn_invalid raw_dyn_assn (c, n, cap) si ** G) ** GC)
        ** $lift_acost (dphi n' cap')
      \<turnstile> ((EXS ys'. \<up>(ys' = ys) ** dyn_assn ys' r) ** hn_invalid dyn_assn xs si ** G) ** GC"
    for r :: "'c ptr \<times> 'l word \<times> 'l word"
  proof -
    have i1: "hn_invalid raw_dyn_assn (c, n, cap) si = \<box>" using ppr by (simp add: hn_ctxt_def invalid_assn_def pure_true_conv)
    have i2: "hn_invalid dyn_assn xs si = \<box>" using ppd by (simp add: hn_ctxt_def invalid_assn_def pure_true_conv)
    have l: "((((EXS y. \<up>(Q y) ** raw_dyn_assn y r) ** \<box> ** G) ** GC) ** $lift_acost (dphi n' cap'))
      = (EXS y. \<up>(Q y) ** (raw_dyn_assn y r ** G ** GC ** $lift_acost (dphi n' cap')))"
      by (simp only: sep_conj_exists sep_conj_empty' sep_conj_ac)
    show ?thesis
      unfolding i1 i2 l
    proof (rule ent_EXS_pre)
      fix y :: "'a list \<times> nat \<times> nat"
      obtain c2 n2 cap2 where y: "y = (c2, n2, cap2)" by (cases y)
      show "\<up>(Q y) ** (raw_dyn_assn y r ** G ** GC ** $lift_acost (dphi n' cap'))
          \<turnstile> ((EXS ys'. \<up>(ys' = ys) ** dyn_assn ys' r) ** \<box> ** G) ** GC"
        unfolding entails_lift_extract_simps
      proof
        assume q: "Q y"
        have v: "n2 = n'" "cap2 = cap'" and inv: "length c2 = cap2 \<and> n2 \<le> cap2 \<and> ys = take n2 c2"
          using post[OF q[unfolded y]] by auto
        show "raw_dyn_assn y r ** G ** GC ** $lift_acost (dphi n' cap')
            \<turnstile> ((EXS ys'. \<up>(ys' = ys) ** dyn_assn ys' r) ** \<box> ** G) ** GC"
          unfolding dyn_assn_def sep_conj_exists
          apply (rule entails_exI[where x = ys])
          apply (rule entails_exI[where x = c2])
          apply (rule entails_exI[where x = n2])
          apply (rule entails_exI[where x = cap2])
          using inv unfolding y v[symmetric] by (simp add: sep_conj_ac pure_true_conv sep_conj_empty sep_conj_empty')
      qed
    qed
  qed
  show ?thesis
    unfolding cr
    apply (rule htriple_ent_pre[where P' = "$lift_acost D ** (($lift_acost (C n cap)
        ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) ** $lift_acost (dphi n' cap'))"])
    subgoal by (simp add: hn_ctxt_def sep_conj_ac)
    apply (rule llvm_waste)
    by (rule htriple_ent_post[OF post' conc'])
qed

lemma dyn_modify:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word" and f :: "('c ptr \<times> 'l word \<times> 'l word) llM"
  assumes conc: "\<And>c n cap. length c = cap \<Longrightarrow> n \<le> cap \<Longrightarrow> xs = take n c \<Longrightarrow>
      llvm_htriple ($lift_acost (C n cap) ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) f
        (\<lambda>r. (EXS y. \<up>(Q c n cap y) ** raw_dyn_assn y r) ** hn_invalid raw_dyn_assn (c, n, cap) si ** G)"
    and amort: "\<And>c n cap. length c = cap \<Longrightarrow> n \<le> cap \<Longrightarrow> xs = take n c \<Longrightarrow>
      C n cap + dphi (N n cap) (CP n cap) \<le> Acost + dphi n cap"
    and post: "\<And>c n cap c2 n2 cap2. length c = cap \<Longrightarrow> n \<le> cap \<Longrightarrow> xs = take n c \<Longrightarrow> Q c n cap (c2, n2, cap2) \<Longrightarrow>
      n2 = N n cap \<and> cap2 = CP n cap \<and> length c2 = cap2 \<and> n2 \<le> cap2 \<and> take n2 c2 = ys"
  shows "llvm_htriple ($lift_acost Acost ** hn_ctxt dyn_assn xs si ** G) f
     (\<lambda>r. (EXS ys'. \<up>(ys' = ys) ** dyn_assn ys' r) ** hn_invalid dyn_assn xs si ** G)"
proof (rule htriple_pure_preI)
  assume pp: "pure_part ($lift_acost Acost ** hn_ctxt dyn_assn xs si ** G)"
  then have ppd: "pure_part (dyn_assn xs si)" by (auto simp: hn_ctxt_def dest!: pure_part_split_conj)
  have pre: "($lift_acost Acost ** hn_ctxt dyn_assn xs si ** G)
      = (EXS c n cap. \<up>(length c = cap \<and> n \<le> cap \<and> xs = take n c)
          ** (($lift_acost Acost ** $lift_acost (dphi n cap)) ** raw_dyn_assn (c, n, cap) si ** G))"
    unfolding hn_ctxt_def dyn_assn_def[of xs si] by (simp add: sep_conj_exists sep_conj_ac)
  show ?thesis
    unfolding pre
  proof (rule htriple_EXS_pre)+
    fix c n cap
    show "llvm_htriple (\<up>(length c = cap \<and> n \<le> cap \<and> xs = take n c)
        ** (($lift_acost Acost ** $lift_acost (dphi n cap)) ** raw_dyn_assn (c, n, cap) si ** G)) f
      (\<lambda>r. (EXS ys'. \<up>(ys' = ys) ** dyn_assn ys' r) ** hn_invalid dyn_assn xs si ** G)"
      unfolding htriple_extract_pre_pure
    proof (intro impI, elim conjE)
      assume c: "length c = cap" "n \<le> cap" "xs = take n c"
      show "llvm_htriple (($lift_acost Acost ** $lift_acost (dphi n cap)) ** raw_dyn_assn (c, n, cap) si ** G) f
          (\<lambda>r. (EXS ys'. \<up>(ys' = ys) ** dyn_assn ys' r) ** hn_invalid dyn_assn xs si ** G)"
      proof (rule htriple_pure_preI)
        assume "pure_part (($lift_acost Acost ** $lift_acost (dphi n cap)) ** raw_dyn_assn (c, n, cap) si ** G)"
        then have ppr: "pure_part (raw_dyn_assn (c, n, cap) si)" by (blast dest: pure_part_split_conj)
        show ?thesis
          by (rule dyn_modify_core[where C = C and Q = "Q c n cap" and G = G and f = f
                and n' = "N n cap" and cap' = "CP n cap" and Acost = Acost and ys = ys, OF c ppd ppr conc[OF c] amort[OF c]])
            (rule post[OF c])
      qed
    qed
  qed
qed

lemma dpush_triple:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  assumes len: "length xs + length xs + 1 < max_snat LENGTH('l)"
  shows "llvm_htriple ($lift_acost dpush_acost ** hn_ctxt dyn_assn xs si ** hn_ctxt A x xi)
     (dpush_impl si xi)
     (\<lambda>r. (EXS ys. \<up>(ys = xs @ [x]) ** dyn_assn ys r) ** hn_invalid dyn_assn xs si ** hn_ctxt A x xi)"
proof (rule dyn_modify[where C = dpush_cost and N = "\<lambda>n cap. Suc n"
    and CP = "\<lambda>n cap. if n < cap then cap else cap + cap + 1" and Q = "\<lambda>c n cap. dpost c n cap x"])
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have nx: "length xs = n" using c by simp
  show "llvm_htriple ($lift_acost (dpush_cost n cap) ** hn_ctxt raw_dyn_assn (c, n, cap) si ** hn_ctxt A x xi)
      (dpush_impl si xi)
      (\<lambda>r. (EXS y. \<up>(dpost c n cap x y) ** raw_dyn_assn y r) ** hn_invalid raw_dyn_assn (c, n, cap) si ** hn_ctxt A x xi)"
    by (rule dpush_conc[OF c(1,2)]) (use len nx in simp)
  show "dpush_cost n cap + dphi (Suc n) (if n < cap then cap else cap + cap + 1) \<le> dpush_acost + dphi n cap"
    by (rule dpush_amort[OF c(2)])
next
  fix c n cap c2 n2 cap2 assume c: "length c = cap" "n \<le> cap" "xs = take n c" and q: "dpost c n cap x (c2, n2, cap2)"
  have v: "n2 = Suc n" "cap2 = (if n < cap then cap else cap + cap + 1)" "length c2 = cap2" "take n2 c2 = xs @ [x]"
    using q c unfolding dpost_def by auto
  have "length (take n2 c2) = Suc n" using v(4) c by simp
  then have "n2 \<le> cap2" using v(1,3) by (simp add: min_def split: if_splits)
  then show "n2 = Suc n \<and> cap2 = (if n < cap then cap else cap + cap + 1) \<and> length c2 = cap2 \<and> n2 \<le> cap2 \<and> take n2 c2 = xs @ [x]"
    using v by simp
qed

text \<open>An operation that only reads a growable array keeps its credits.\<close>

lemma dyn_read:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word" and f :: "'r llM"
  assumes conc: "\<And>c n cap. length c = cap \<Longrightarrow> n \<le> cap \<Longrightarrow> xs = take n c \<Longrightarrow>
      llvm_htriple ($lift_acost C ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) f
        (\<lambda>r. X r ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G)"
  shows "llvm_htriple ($lift_acost C ** hn_ctxt dyn_assn xs si ** G) f (\<lambda>r. X r ** hn_ctxt dyn_assn xs si ** G)"
proof -
  have pre: "($lift_acost C ** hn_ctxt dyn_assn xs si ** G)
      = (EXS c n cap. \<up>(length c = cap \<and> n \<le> cap \<and> xs = take n c)
          ** (($lift_acost C ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) ** $lift_acost (dphi n cap)))"
    unfolding hn_ctxt_def dyn_assn_def[of xs si] by (simp add: sep_conj_exists sep_conj_ac)
  show ?thesis
    unfolding pre
  proof (rule htriple_EXS_pre)+
    fix c n cap
    show "llvm_htriple (\<up>(length c = cap \<and> n \<le> cap \<and> xs = take n c)
        ** (($lift_acost C ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) ** $lift_acost (dphi n cap))) f
      (\<lambda>r. X r ** hn_ctxt dyn_assn xs si ** G)"
      unfolding htriple_extract_pre_pure
    proof (intro impI, elim conjE)
      assume c: "length c = cap" "n \<le> cap" "xs = take n c"
      have h: "htriple ll_\<alpha> (($lift_acost C ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) ** $lift_acost (dphi n cap)) f
          (\<lambda>r. ((X r ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) ** GC) ** $lift_acost (dphi n cap))"
        by (rule frame_rule[OF conc[OF c]])
      have rp: "hn_ctxt raw_dyn_assn (c, n, cap) si ** $lift_acost (dphi n cap) \<turnstile> hn_ctxt dyn_assn xs si"
        unfolding hn_ctxt_def dyn_assn_def
        apply (rule entails_exI[where x = c])
        apply (rule entails_exI[where x = n])
        apply (rule entails_exI[where x = cap])
        using c by (simp add: pure_true_conv sep_conj_empty sep_conj_empty' sep_conj_ac)
      have post: "((X r ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) ** GC) ** $lift_acost (dphi n cap)
          \<turnstile> (X r ** hn_ctxt dyn_assn xs si ** G) ** GC" for r
      proof -
        have e1: "(((X r ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) ** GC) ** $lift_acost (dphi n cap))
            = ((hn_ctxt raw_dyn_assn (c, n, cap) si ** $lift_acost (dphi n cap)) ** (X r ** G ** GC))"
          by (simp only: sep_conj_ac)
        have e2: "((X r ** hn_ctxt dyn_assn xs si ** G) ** GC) = (hn_ctxt dyn_assn xs si ** (X r ** G ** GC))"
          by (simp only: sep_conj_ac)
        show ?thesis unfolding e1 e2 by (rule conj_entails_mono[OF rp entails_refl])
      qed
      show "llvm_htriple (($lift_acost C ** hn_ctxt raw_dyn_assn (c, n, cap) si ** G) ** $lift_acost (dphi n cap)) f
          (\<lambda>r. X r ** hn_ctxt dyn_assn xs si ** G)"
        by (rule htriple_ent_post[OF post h])
    qed
  qed
qed

subsection \<open>The other operations\<close>

text \<open>Reading a cell, the last cell and the length; dropping the last cell and writing a cell;
  the empty array.\<close>

definition dnth :: "'a list \<times> nat \<times> nat \<Rightarrow> nat \<Rightarrow> ('a, ecost) nrest" where
  "dnth s i = (case s of (c, n, cap) \<Rightarrow> mop_array_nth c i)"

definition dlast :: "'a list \<times> nat \<times> nat \<Rightarrow> ('a, ecost) nrest" where
  "dlast s = (case s of (c, n, cap) \<Rightarrow> doN { ASSERT (0 < n); m \<leftarrow> SPECc2 ''sub'' (-) n 1; mop_array_nth c m })"

definition dlen :: "'a list \<times> nat \<times> nat \<Rightarrow> (nat, ecost) nrest" where
  "dlen s = (case s of (c, n, cap) \<Rightarrow> RETURN n)"

definition dpop :: "'a list \<times> nat \<times> nat \<Rightarrow> ('a list \<times> nat \<times> nat, ecost) nrest" where
  "dpop s = (case s of (c, n, cap) \<Rightarrow> doN { ASSERT (0 < n); m \<leftarrow> SPECc2 ''sub'' (-) n 1; RETURN (c, m, cap) })"

definition dset :: "'a list \<times> nat \<times> nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> ('a list \<times> nat \<times> nat, ecost) nrest" where
  "dset s i x = (case s of (c, n, cap) \<Rightarrow> doN { c \<leftarrow> mop_array_upd c i x; RETURN (c, n, cap) })"

definition dempty :: "('a list \<times> nat \<times> nat, ecost) nrest" where
  "dempty = doN { c \<leftarrow> mop_array_new A z 0; RETURN (c, 0, 0) }"

lemma dnth_spec: "i < length c \<Longrightarrow> dnth (c, n, cap) i \<le> SPECT (emb (\<lambda>v. v = c ! i) (lift_acost mop_array_nth_cost))"
  unfolding dnth_def prod.case by (rule array_nth_spec)

lemma dlast_spec:
  assumes "0 < n" "n \<le> length c"
  shows "dlast (c, n, cap) \<le> SPECT (emb (\<lambda>v. v = c ! (n - 1)) (lift_acost (cost ''sub'' 1 + mop_array_nth_cost)))"
  unfolding dlast_def SPECc2_def prod.case mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms by (auto simp: emb'_def lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma dlen_spec: "dlen (c, n, cap) \<le> SPECT (emb (\<lambda>v. v = n) (lift_acost 0))"
  unfolding dlen_def prod.case
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (auto simp: emb'_def lift_acost_zero)

lemma dpop_spec:
  assumes "0 < n"
  shows "dpop (c, n, cap) \<le> SPECT (emb (\<lambda>y. y = (c, n - 1, cap)) (lift_acost (cost ''sub'' 1)))"
  unfolding dpop_def SPECc2_def prod.case
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms by (auto simp: emb'_def lift_acost_cost one_enat_def)

lemma dset_spec:
  assumes "i < length c"
  shows "dset (c, n, cap) i x \<le> SPECT (emb (\<lambda>y. y = (c[i := x], n, cap)) (lift_acost mop_array_upd_cost))"
  unfolding dset_def prod.case mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms by (auto simp: emb'_def lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma dempty_spec: "dempty \<le> SPECT (emb (\<lambda>y. y = ([], 0, 0)) (lift_acost (cost'_narray_new 0)))"
  unfolding dempty_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF array_new_spec])
  apply (refine_vcg \<open>-\<close>)
  by (auto simp: emb'_def)

sepref_register dnth dlast dlen dpop dset "dempty"

sepref_def dnth_impl is "uncurry dnth"
  :: "(raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k *\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a A"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dnth_def by sepref

sepref_def dlast_impl is "dlast"
  :: "(raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a A"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dlast_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def dlen_impl is "dlen"
  :: "(raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dlen_def by sepref

sepref_def dpop_impl is "dpop"
  :: "(raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d \<rightarrow>\<^sub>a (raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dpop_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def dset_impl is "uncurry2 dset"
  :: "(raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d *\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)\<^sup>k *\<^sub>a A\<^sup>k
      \<rightarrow>\<^sub>a (raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dset_def by sepref

sepref_def dempty_impl is "uncurry0 (PR_CONST dempty)"
  :: "unit_assn\<^sup>k \<rightarrow>\<^sub>a (raw_dyn_assn :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)"
  supply A_pure[safe_constraint_rules] A_free[sepref_frame_free_rules] A_array_free[sepref_frame_free_rules]
  unfolding dempty_def PR_CONST_def
  apply (annot_snat_const "TYPE('l)")
  supply INIT[sepref_gen_algo_rules]
  by sepref

lemmas dnth_conc = llvm_costed_refinement[OF dnth_impl.refine[to_hnr, unfolded APP_def], OF dnth_spec]
lemmas dlast_conc = llvm_costed_refinement[OF dlast_impl.refine[to_hnr, unfolded APP_def], OF dlast_spec]
lemmas dlen_conc = llvm_costed_refinement[OF dlen_impl.refine[to_hnr, unfolded APP_def], OF dlen_spec]
lemmas dpop_conc = llvm_costed_refinement[OF dpop_impl.refine[to_hnr, unfolded APP_def], OF dpop_spec]
lemmas dset_conc = llvm_costed_refinement[OF dset_impl.refine[to_hnr, unfolded APP_def], OF dset_spec]
lemmas dempty_conc = llvm_costed_refinement[OF dempty_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF dempty_spec]

lemma dnth_triple:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word" and ii :: "'l word"
  assumes i: "i < length xs"
  shows "llvm_htriple ($lift_acost mop_array_nth_cost ** hn_ctxt dyn_assn xs si ** hn_val snat_rel i ii) (dnth_impl si ii)
     (\<lambda>r. (EXS v. \<up>(v = xs ! i) ** A v r) ** hn_ctxt dyn_assn xs si ** hn_val snat_rel i ii)"
proof (rule dyn_read)
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have e: "c ! i = xs ! i" and l: "i < length c" using c i by auto
  show "llvm_htriple ($lift_acost mop_array_nth_cost ** hn_ctxt raw_dyn_assn (c, n, cap) si ** hn_val snat_rel i ii)
      (dnth_impl si ii) (\<lambda>r. (EXS v. \<up>(v = xs ! i) ** A v r) ** hn_ctxt raw_dyn_assn (c, n, cap) si ** hn_val snat_rel i ii)"
    using dnth_conc[OF l, of n cap si ii] unfolding e .
qed

lemma dlast_triple0:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  assumes ne: "xs \<noteq> []"
  shows "llvm_htriple ($lift_acost (cost ''sub'' 1 + mop_array_nth_cost) ** hn_ctxt dyn_assn xs si ** \<box>) (dlast_impl si)
     (\<lambda>r. (EXS v. \<up>(v = last xs) ** A v r) ** hn_ctxt dyn_assn xs si ** \<box>)"
proof (rule dyn_read)
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have n: "0 < n" "n \<le> length c" using c ne by auto
  have ne': "take n c \<noteq> []" using n by (cases c) auto
  have "last (take n c) = take n c ! (n - 1)" using last_conv_nth[OF ne'] n by (simp add: min_def)
  then have e: "c ! (n - 1) = last xs" using c n by simp
  show "llvm_htriple ($lift_acost (cost ''sub'' 1 + mop_array_nth_cost) ** hn_ctxt raw_dyn_assn (c, n, cap) si ** \<box>)
      (dlast_impl si) (\<lambda>r. (EXS v. \<up>(v = last xs) ** A v r) ** hn_ctxt raw_dyn_assn (c, n, cap) si ** \<box>)"
    unfolding sep_conj_empty using dlast_conc[OF n, of cap si] unfolding e .
qed

lemmas dlast_triple = dlast_triple0[unfolded sep_conj_empty]

lemma dlen_triple0:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  shows "llvm_htriple ($lift_acost 0 ** hn_ctxt dyn_assn xs si ** \<box>) (dlen_impl si)
     (\<lambda>r. (EXS v. \<up>(v = length xs) ** snat_assn v r) ** hn_ctxt dyn_assn xs si ** \<box>)"
proof (rule dyn_read)
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have e: "n = length xs" using c by simp
  show "llvm_htriple ($lift_acost 0 ** hn_ctxt raw_dyn_assn (c, n, cap) si ** \<box>)
      (dlen_impl si) (\<lambda>r. (EXS v. \<up>(v = length xs) ** snat_assn v r) ** hn_ctxt raw_dyn_assn (c, n, cap) si ** \<box>)"
    unfolding sep_conj_empty using dlen_conc[of c n cap si] unfolding e .
qed

lemmas dlen_triple = dlen_triple0[unfolded sep_conj_empty]

lemma dpop_triple0:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  assumes ne: "xs \<noteq> []"
  shows "llvm_htriple ($lift_acost (cost ''sub'' 1) ** hn_ctxt dyn_assn xs si ** \<box>) (dpop_impl si)
     (\<lambda>r. (EXS ys. \<up>(ys = butlast xs) ** dyn_assn ys r) ** hn_invalid dyn_assn xs si ** \<box>)"
proof (rule dyn_modify[where C = "\<lambda>n cap. cost ''sub'' 1" and N = "\<lambda>n cap. n - 1" and CP = "\<lambda>n cap. cap"
    and Q = "\<lambda>c n cap y. y = (c, n - 1, cap)"])
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have n: "0 < n" using c ne by auto
  show "llvm_htriple ($lift_acost (cost ''sub'' 1) ** hn_ctxt raw_dyn_assn (c, n, cap) si ** \<box>) (dpop_impl si)
      (\<lambda>r. (EXS y. \<up>(y = (c, n - 1, cap)) ** raw_dyn_assn y r) ** hn_invalid raw_dyn_assn (c, n, cap) si ** \<box>)"
    unfolding sep_conj_empty by (rule dpop_conc[OF n])
  have "dphi (n - 1) cap \<le> dphi n cap" unfolding dphi_def by (rule costmult_mono_nat) simp
  then show "cost ''sub'' 1 + dphi (n - 1) cap \<le> cost ''sub'' 1 + dphi n cap"
    by (rule acost_add_mono_nat[OF acost_le_refl])
next
  fix c n cap c2 n2 cap2 assume c: "length c = cap" "n \<le> cap" "xs = take n c" and q: "(c2, n2, cap2) = (c, n - 1, cap)"
  then show "n2 = n - 1 \<and> cap2 = cap \<and> length c2 = cap2 \<and> n2 \<le> cap2 \<and> take n2 c2 = butlast xs"
    by (auto simp: butlast_take)
qed

lemmas dpop_triple = dpop_triple0[unfolded sep_conj_empty]

lemma dset_triple:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word" and ii :: "'l word"
  assumes i: "i < length xs"
  shows "llvm_htriple ($lift_acost mop_array_upd_cost ** hn_ctxt dyn_assn xs si ** hn_val snat_rel i ii ** hn_ctxt A x xi)
     (dset_impl si ii xi)
     (\<lambda>r. (EXS ys. \<up>(ys = xs[i := x]) ** dyn_assn ys r) ** hn_invalid dyn_assn xs si ** hn_val snat_rel i ii ** hn_ctxt A x xi)"
proof (rule dyn_modify[where C = "\<lambda>n cap. mop_array_upd_cost" and N = "\<lambda>n cap. n" and CP = "\<lambda>n cap. cap"
    and Q = "\<lambda>c n cap y. y = (c[i := x], n, cap)"])
  fix c n cap assume c: "length c = cap" "n \<le> cap" "xs = take n c"
  have l: "i < length c" using c i by auto
  show "llvm_htriple ($lift_acost mop_array_upd_cost ** hn_ctxt raw_dyn_assn (c, n, cap) si ** hn_val snat_rel i ii ** hn_ctxt A x xi)
      (dset_impl si ii xi)
      (\<lambda>r. (EXS y. \<up>(y = (c[i := x], n, cap)) ** raw_dyn_assn y r) ** hn_invalid raw_dyn_assn (c, n, cap) si
        ** hn_val snat_rel i ii ** hn_ctxt A x xi)"
    by (rule dset_conc[OF l])
  show "mop_array_upd_cost + dphi n cap \<le> mop_array_upd_cost + dphi n cap" by (rule acost_le_refl)
next
  fix c n cap c2 n2 cap2 assume c: "length c = cap" "n \<le> cap" "xs = take n c" and q: "(c2, n2, cap2) = (c[i := x], n, cap)"
  then show "n2 = n \<and> cap2 = cap \<and> length c2 = cap2 \<and> n2 \<le> cap2 \<and> take n2 c2 = xs[i := x]"
    by (auto simp: take_update_swap)
qed

lemma dempty_triple:
  fixes r :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  shows "llvm_htriple ($lift_acost (cost'_narray_new 0) ** \<box>) (dempty_impl :: ('c ptr \<times> 'l word \<times> 'l word) llM)
     (\<lambda>r. (EXS ys. \<up>(ys = []) ** dyn_assn ys r) ** \<box>)"
proof -
  have ent: "(EXS y. \<up>(y = ([], 0, 0)) ** raw_dyn_assn y r) ** \<box> \<turnstile> (EXS ys. \<up>(ys = []) ** dyn_assn ys r) ** \<box>"
    for r :: "'c ptr \<times> 'l word \<times> 'l word"
    unfolding sep_conj_empty dyn_assn_def sep_conj_exists
    apply (rule ent_EXS_pre)
    apply (simp only: entails_lift_extract_simps)
    apply (rule impI)
    apply (rule entails_exI[where x = "[]"])
    apply (rule entails_exI[where x = "[]"])
    apply (rule entails_exI[where x = 0])
    apply (rule entails_exI[where x = 0])
    by (simp add: dphi_def dollar_zero lift_acost_zero pure_true_conv sep_conj_empty sep_conj_empty')
  show ?thesis
    apply (rule cons_post_rule[OF dempty_conc])
    using conj_entails_mono[OF ent entails_refl[of GC]] unfolding entails_def by blast
qed

end

text \<open>A triple gives a refinement of the specification it proves (as in \<open>Entry\<close>).\<close>

lemma hnr_of_htriple:
  assumes ht: "llvm_htriple ($T ** \<Gamma>) c (\<lambda>r. (EXS x. \<up>(P x) ** R x r) ** \<Gamma>')"
  shows "hn_refine \<Gamma> c \<Gamma>' R (SPECT (emb P T))"
proof (rule hn_refineI)
  fix F s cr M
  assume M: "SPECT (emb P T) = REST M" and pre: "(\<Gamma> ** F) (ll_\<alpha> (s, cr))"
  have "((\<Gamma> ** F) ** $T) (ll_\<alpha> (s, cr + T))"
    using pre unfolding lift_\<alpha>_cost_def ll_\<alpha>_def
    apply (rule sep_conjI[where y="(0, T)"])
    subgoal by (simp add: time_credits_assn_def sep_algebra_simps)
    subgoal by (simp add: sep_disj_enat_def sep_disj_acost_def sep_algebra_simps)
    subgoal by (simp add: sep_disj_enat_def sep_disj_acost_def sep_algebra_simps)
    done
  then have "(($T ** \<Gamma>) ** F) (ll_\<alpha> (s, cr + T))" by (simp add: sep_conj_c)
  note W = ht[unfolded htriple_def, rule_format, OF this]
  from W[unfolded wp_alt] obtain r c' s' where run: "run c s = SUCC r c' s'" and le: "le_cost_ecost c' (cr + T)"
    and Q: "((((EXS x. \<up>(P x) ** R x r) ** \<Gamma>') ** GC) ** F) (ll_\<alpha> (s', minus_ecost_cost (cr + T) c'))"
    by blast
  from Q have "\<exists>x. P x \<and> (R x r ** \<Gamma>' ** GC ** F) (ll_\<alpha> (s', minus_ecost_cost (cr + T) c'))"
    by (simp add: sep_conj_exists sep_conj_assoc pred_lift_extract_simps)
  then obtain x where Px: "P x" and Q': "(R x r ** \<Gamma>' ** GC ** F) (ll_\<alpha> (s', minus_ecost_cost (cr + T) c'))"
    by blast
  have Q'': "(\<Gamma>' ** R x r ** F ** GC) (ll_\<alpha> (s', minus_ecost_cost (cr + T) c'))"
    using Q' by (simp add: sep_conj_ac)
  show "\<exists>ra Ca. M ra \<ge> Some Ca \<and> wp c (\<lambda>r s. (\<Gamma>' ** R ra r ** F ** GC) (ll_\<alpha> s)) (s, cr + Ca)"
  proof (intro exI conjI)
    show "M x \<ge> Some T" using M Px by (auto simp: emb'_def)
    show "wp c (\<lambda>r s. (\<Gamma>' ** R x r ** F ** GC) (ll_\<alpha> s)) (s, cr + T)"
      unfolding wp_alt using run le Q'' by blast
  qed
qed

text \<open>The abstract operations do not depend on the element assertion.\<close>

definition mop_dpush :: "'a list \<Rightarrow> 'a \<Rightarrow> ('a list, ecost) nrest" where
  "mop_dpush xs x = SPECT (emb (\<lambda>ys. ys = xs @ [x]) (lift_acost dpush_acost))"

definition mop_dnth :: "'a list \<Rightarrow> nat \<Rightarrow> ('a, ecost) nrest" where
  "mop_dnth xs i = doN { ASSERT (i < length xs); SPECT (emb (\<lambda>v. v = xs ! i) (lift_acost mop_array_nth_cost)) }"
definition mop_dlast :: "'a list \<Rightarrow> ('a, ecost) nrest" where
  "mop_dlast xs = doN { ASSERT (xs \<noteq> []); SPECT (emb (\<lambda>v. v = last xs) (lift_acost (cost ''sub'' 1 + mop_array_nth_cost))) }"
definition mop_dlen :: "'a list \<Rightarrow> (nat, ecost) nrest" where
  "mop_dlen xs = SPECT (emb (\<lambda>v. v = length xs) (lift_acost 0))"
definition mop_dpop :: "'a list \<Rightarrow> ('a list, ecost) nrest" where
  "mop_dpop xs = doN { ASSERT (xs \<noteq> []); SPECT (emb (\<lambda>ys. ys = butlast xs) (lift_acost (cost ''sub'' 1))) }"
definition mop_dset :: "'a list \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> ('a list, ecost) nrest" where
  "mop_dset xs i x = doN { ASSERT (i < length xs); SPECT (emb (\<lambda>ys. ys = xs[i := x]) (lift_acost mop_array_upd_cost)) }"

context
  fixes A :: "'a \<Rightarrow> 'c::llvm_rep \<Rightarrow> assn" and z :: 'a
  assumes INIT: "GEN_ALGO z (is_init A)"
begin

lemma dpush_hnr:
  fixes si :: "'c ptr \<times> 'l::len2 word \<times> 'l word"
  assumes "length xs + length xs + 1 < max_snat LENGTH('l)"
  shows "hn_refine (hn_ctxt (dyn_assn A) xs si ** hn_ctxt A x xi) (dpush_impl si xi)
    (hn_invalid (dyn_assn A) xs si ** hn_ctxt A x xi) (dyn_assn A) (mop_dpush xs x)"
  unfolding mop_dpush_def by (rule hnr_of_htriple[OF dpush_triple[OF INIT assms]])

lemma dpush_hfref:
  "(uncurry dpush_impl, uncurry mop_dpush)
     \<in> [\<lambda>(xs, x). length xs + length xs + 1 < max_snat LENGTH('l::len2)]\<^sub>a
       (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l word \<times> 'l word \<Rightarrow> _)\<^sup>d *\<^sub>a A\<^sup>k \<rightarrow> dyn_assn A"
  apply (rule hfrefI)
  apply (clarsimp simp only: prod.case uncurry_apply split: prod.splits)
  apply (simp only: hfprod_fst_snd keep_drop_sels prod_assn_def prod.case)
  apply (rule dpush_hnr[unfolded hn_ctxt_def])
  by simp

lemma dnth_hfref: "(uncurry dnth_impl, uncurry mop_dnth)
    \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k *\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a A"
  apply (rule hfrefI)
  apply (clarsimp simp only: prod.case uncurry_apply split: prod.splits)
  apply (simp only: hfprod_fst_snd keep_drop_sels prod_assn_def prod.case mop_dnth_def)
  apply (rule hnr_ASSERT)
  apply (rule hnr_of_htriple[OF dnth_triple[OF INIT], unfolded hn_ctxt_def])
  by assumption

lemma dlast_hfref: "(dlast_impl, mop_dlast) \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a A"
  apply (rule hfrefI)
  apply (simp only: keep_drop_sels mop_dlast_def)
  apply (rule hnr_ASSERT)
  apply (rule hnr_of_htriple[OF dlast_triple[OF INIT], unfolded hn_ctxt_def])
  by assumption

lemma dlen_hfref: "(dlen_impl, mop_dlen) \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>k \<rightarrow>\<^sub>a snat_assn"
  apply (rule hfrefI)
  apply (simp only: keep_drop_sels mop_dlen_def)
  by (rule hnr_of_htriple[OF dlen_triple[OF INIT], unfolded hn_ctxt_def])

lemma dpop_hfref: "(dpop_impl, mop_dpop) \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d \<rightarrow>\<^sub>a dyn_assn A"
  apply (rule hfrefI)
  apply (simp only: keep_drop_sels mop_dpop_def)
  apply (rule hnr_ASSERT)
  apply (rule hnr_of_htriple[OF dpop_triple[OF INIT], unfolded hn_ctxt_def])
  by assumption

lemma dset_hfref: "(uncurry2 dset_impl, uncurry2 mop_dset)
    \<in> (dyn_assn A :: _ \<Rightarrow> 'c ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _)\<^sup>d *\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)\<^sup>k *\<^sub>a A\<^sup>k \<rightarrow>\<^sub>a dyn_assn A"
  apply (rule hfrefI)
  apply (clarsimp simp only: prod.case uncurry_apply split: prod.splits)
  apply (simp only: hfprod_fst_snd keep_drop_sels prod_assn_def prod.case mop_dset_def sep_conj_assoc)
  apply (rule hnr_ASSERT)
  apply (rule hnr_of_htriple[OF dset_triple[OF INIT], unfolded hn_ctxt_def])
  by assumption

end

definition mop_dempty :: "('a \<Rightarrow> 'c \<Rightarrow> assn) \<Rightarrow> 'l itself \<Rightarrow> ('a list, ecost) nrest" where
  "mop_dempty A T = SPECT (emb (\<lambda>ys. ys = []) (lift_acost (cost'_narray_new 0)))"

lemma dempty_hfref:
  assumes INIT: "GEN_ALGO z (is_init A)"
  shows "(uncurry0 dempty_impl, uncurry0 (PR_CONST (mop_dempty A TYPE('l::len2))))
    \<in> unit_assn\<^sup>k \<rightarrow>\<^sub>a (dyn_assn A :: _ \<Rightarrow> 'c::llvm_rep ptr \<times> 'l word \<times> 'l word \<Rightarrow> _)"
  apply (rule hfrefI)
  apply (simp only: keep_drop_sels mop_dempty_def PR_CONST_def uncurry0_apply)
  apply (rule hnr_of_htriple)
  using dempty_triple[OF INIT] unfolding hn_ctxt_def pure_def by (simp add: sep_conj_empty sep_conj_empty' pure_true_conv)

lemma is_init_prod[sepref_gen_algo_rules]:
  assumes "GEN_ALGO a (is_init A)" "GEN_ALGO b (is_init B)"
  shows "GEN_ALGO (a, b) (is_init (A \<times>\<^sub>a B))"
proof -
  from assms(1) obtain R where A: "A = pure R" "(init, a) \<in> R" unfolding GEN_ALGO_def is_init_def is_pure_conv by auto
  from assms(2) obtain S where B: "B = pure S" "(init, b) \<in> S" unfolding GEN_ALGO_def is_init_def is_pure_conv by auto
  show ?thesis using A B unfolding GEN_ALGO_def is_init_def by (auto simp: is_pure_conv)
qed

lemma is_init_pure_prod[sepref_gen_algo_rules]:
  "GEN_ALGO a (is_init (pure R)) \<Longrightarrow> GEN_ALGO b (is_init (pure S)) \<Longrightarrow> GEN_ALGO (a, b) (is_init (pure (R \<times>\<^sub>r S)))"
  using is_init_prod[of a "pure R" b "pure S"] by simp

lemma is_init_invalid_pure[sepref_gen_algo_rules]:
  "GEN_ALGO z (is_init (pure R)) \<Longrightarrow> GEN_ALGO z (is_init (invalid_assn (pure R)))"
proof -
  have "invalid_assn (pure R) = pure R" by (rule ext, rule ext, rule invalid_pure_recover)
  then show "GEN_ALGO z (is_init (pure R)) \<Longrightarrow> GEN_ALGO z (is_init (invalid_assn (pure R)))" by simp
qed

text \<open>Sepref resolves an initial-value condition in one step, so the element types in use get
  their own rules: pairs of words, also as a relation and after their assertion was invalidated.\<close>

lemma is_init_snat2[sepref_gen_algo_rules]:
  "GEN_ALGO (0::nat, 0::nat) (is_init (snat_assn' TYPE('l::len2) \<times>\<^sub>a snat_assn' TYPE('l)))"
  using is_init_prod[OF is_init_snat is_init_snat] by simp

lemma is_init_snat2_rel[sepref_gen_algo_rules]:
  "GEN_ALGO (0::nat, 0::nat) (is_init (pure ((snat_rel :: ('l::len2 word \<times> nat) set) \<times>\<^sub>r (snat_rel :: ('l word \<times> nat) set))))"
  using is_init_pure_prod[OF is_init_snat[where 'a='l] is_init_snat[where 'a='l]] by simp

lemma is_init_snat2_inv[sepref_gen_algo_rules]:
  "GEN_ALGO (0::nat, 0::nat) (is_init (invalid_assn (pure ((snat_rel :: ('l::len2 word \<times> nat) set) \<times>\<^sub>r (snat_rel :: ('l word \<times> nat) set)))))"
  by (rule is_init_invalid_pure[OF is_init_snat2_rel])

text \<open>Freeing a growable array frees its array and drops its credits.\<close>

definition dfree_impl :: "'c::llvm_rep ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> unit llM" where
  "dfree_impl = (\<lambda>(c1, c2). doM { narray_free c1; (\<lambda>(c3, c4). doM { return (); return () }) c2 })"

lemma dyn_free[sepref_frame_free_rules]:
  assumes INIT: "GEN_ALGO z (is_init A)"
  shows "MK_FREE (dyn_assn A :: _ \<Rightarrow> 'c::llvm_rep ptr \<times> 'l::len2 word \<times> 'l word \<Rightarrow> _) dfree_impl"
proof (rule MK_FREEI)
  have pure: "is_pure A" using INIT unfolding GEN_ALGO_def is_init_def by simp
  have raw: "MK_FREE (array_assn A \<times>\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _) \<times>\<^sub>a (wn_assn :: _ \<Rightarrow> 'l word \<Rightarrow> _)) dfree_impl"
    unfolding dfree_impl_def by (rule mk_free_pair[OF FREE_array_assn[OF pure] mk_free_pair[OF mk_free_pure mk_free_pure]])
  fix xs and si :: "'c ptr \<times> 'l word \<times> 'l word"
  show "llvm_htriple (dyn_assn A xs si) (dfree_impl si) (\<lambda>_. \<box>)"
    apply (subst dyn_assn_def[OF INIT])
    apply (rule htriple_EXS_pre)+
    subgoal for c n cap
    proof -
      have e: "((array_assn A \<times>\<^sub>a wn_assn \<times>\<^sub>a wn_assn) (c, n, cap) si ** \<up>(length c = cap \<and> n \<le> cap \<and> xs = take n c)
            ** $lift_acost (dphi n cap))
          = (\<up>(length c = cap \<and> n \<le> cap \<and> xs = take n c)
            ** ($lift_acost (dphi n cap) ** (array_assn A \<times>\<^sub>a wn_assn \<times>\<^sub>a wn_assn) (c, n, cap) si))"
        by (simp only: sep_conj_ac)
      show ?thesis unfolding e htriple_extract_pre_pure
        using llvm_waste[OF MK_FREED[OF raw, of "(c, n, cap)" si], of "lift_acost (dphi n cap)"] by blast
    qed
    done
qed

sepref_register mop_dnth mop_dlast mop_dlen mop_dpop mop_dset mop_dpush
context fixes A :: "'a \<Rightarrow> 'c::llvm_rep \<Rightarrow> assn" begin
  sepref_register "mop_dempty A TYPE('l::len2)"
end

lemmas [sepref_fr_rules] = dnth_hfref dlast_hfref dlen_hfref dpop_hfref dset_hfref dpush_hfref dempty_hfref

subsection \<open>A client\<close>

text \<open>Sepref builds a program on growable arrays of pairs of words from the rules above.\<close>

abbreviation "w64 \<equiv> snat_assn' TYPE(64)"

definition dtest :: "nat \<Rightarrow> ((nat \<times> nat) list \<times> nat \<times> nat, ecost) nrest" where
  "dtest x = doN {
     d \<leftarrow> mop_dempty (w64 \<times>\<^sub>a w64) TYPE(64);
     ASSERT (length d + length d + 1 < max_snat LENGTH(64));
     d \<leftarrow> mop_dpush d (x, x);
     ASSERT (length d + length d + 1 < max_snat LENGTH(64));
     d \<leftarrow> mop_dpush d (x, 0);
     (a, b) \<leftarrow> mop_dlast d;
     d \<leftarrow> mop_dpop d;
     l \<leftarrow> mop_dlen d;
     RETURN (d, a, l) }"

sepref_def dtest_impl is "PR_CONST dtest"
  :: "w64\<^sup>k \<rightarrow>\<^sub>a (dyn_assn (w64 \<times>\<^sub>a w64) :: _ \<Rightarrow> (64 word \<times> 64 word) ptr \<times> 64 word \<times> 64 word \<Rightarrow> _) \<times>\<^sub>a w64 \<times>\<^sub>a w64"
  unfolding dtest_def PR_CONST_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

end
