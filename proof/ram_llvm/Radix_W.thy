section \<open>The radix queue in LLVM\<close>
theory Radix_W
  imports Dyn Finish_W Mikan_RAM.Radix_Keys
begin

text \<open>The queue of \<open>Radix_RAM\<close> with the keys of \<open>Radix_Keys\<close>, as an LLVM program at every
  word size. A bucket is a growable array holding its records last first, so the counted
  program's \<open>#\<close>, \<open>hd\<close> and \<open>tl\<close> are a push, the last cell and a pop; the buckets sit in an
  array whose cells can be taken out and put back; the heap of occupied tags is \<open>Heap_W\<close> with
  each tag as both key and value. \<open>brel\<close> relates this state to the counted one.

  Each operation simulates its counted twin: it returns the same value, related by \<open>brel\<close>,
  within its steps times the one cost vector \<open>Kr\<close> (\<open>wpush_simr\<close>, \<open>wpop_simr\<close>,
  \<open>wspread_simr\<close>, \<open>wminrec_simr\<close>, \<open>wtake0_simr\<close>); creating the queue costs at most
  \<open>c + 1\<close> times \<open>Kr\<close> for \<open>c\<close> buckets (\<open>wqinit_spec\<close>, \<open>init_cost_le\<close>). Array lengths
  must fit a word: a bucket holds at most all records, so the operations assume twice the
  record count plus one is below \<open>max_snat\<close>.\<close>

subsection \<open>Bitwise operations on nonnegative words\<close>

lemma and_below: "(a::nat) < 2^n \<Longrightarrow> a AND b < 2^n"
proof -
  have "int (a AND b) \<le> int a" unfolding of_nat_and_eq by (rule AND_upper1) simp
  then show "a < 2^n \<Longrightarrow> a AND b < 2^n" by simp
qed

context begin
interpretation llvm_prim_arith_setup .

lemma snat_bit_ops:
  "snat.is_bin_op ''xor'' (\<lambda>_ _ _. True) ll_xor (XOR) (XOR)"
  "snat.is_bin_op ''and'' (\<lambda>_ _ _. True) ll_and (AND) (AND)"
  by (all \<open>prove_snat_op simp: unat_xor unat_and xor_below and_below\<close>)
end

lemma snat_bit_hnr[sepref_fr_rules]:
  "(uncurry ll_xor, uncurry (PR_CONST (SPECc2 ''xor'' (XOR)))) \<in> snat_assn\<^sup>k *\<^sub>a snat_assn\<^sup>k \<rightarrow>\<^sub>a snat_assn"
  "(uncurry ll_and, uncurry (PR_CONST (SPECc2 ''and'' (AND)))) \<in> snat_assn\<^sup>k *\<^sub>a snat_assn\<^sup>k \<rightarrow>\<^sub>a snat_assn"
  unfolding PR_CONST_def
  using snat_bit_ops[THEN snat.hn_bin_op, folded snat_rel_def] by (simp_all add: case_prod_unfold)

text \<open>A natural below \<open>2^(l-1)\<close> has the same bits as an integer; the conversion is free.\<close>

definition wint :: "nat \<Rightarrow> (int, ecost) nrest" where "wint x = RETURN (int x)"

lemma wint_hnr[sepref_fr_rules]: "(\<lambda>x. return x, wint) \<in> (snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding wint_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

sepref_register wint

subsection \<open>A fold whose body is a counted program\<close>

text \<open>\<open>spread\<close> walks a list and runs a counted program on each element; its rounds cost
  different amounts (a heap insertion or not). \<open>wfor_rule\<close> takes a cost per round, so the
  rounds are paid one by one.\<close>

lemma tbind_assoc: "tbind (tbind m f) g = tbind m (\<lambda>x. tbind (f x) g)"
  by (rule tick_eqI) (simp_all add: add.assoc max.assoc)

primrec tfoldm :: "('x \<Rightarrow> 's::mag \<Rightarrow> 's tick) \<Rightarrow> 'x list \<Rightarrow> 's \<Rightarrow> 's tick" where
  "tfoldm f [] s = step 1 s"
| "tfoldm f (x # xs) s = do { s' \<leftarrow> f x s; tfoldm f xs s' }"

definition fstate :: "('x \<Rightarrow> 's::mag \<Rightarrow> 's tick) \<Rightarrow> 'x list \<Rightarrow> 's \<Rightarrow> nat \<Rightarrow> 's" where
  "fstate f xs s i = fold (\<lambda>x s. tval (f x s)) (take i xs) s"

lemma fstate_0 [simp]: "fstate f xs s 0 = s" by (simp add: fstate_def)

lemma fstate_Suc: "i < length xs \<Longrightarrow> fstate f xs s (Suc i) = tval (f (xs ! i) (fstate f xs s i))"
  by (simp add: fstate_def take_Suc_conv_app_nth)

lemma fstate_Cons: "fstate f (x # xs) s (Suc i) = fstate f xs (tval (f x s)) i"
  by (simp add: fstate_def)

lemma tfoldm_val: "tval (tfoldm f xs s) = fold (\<lambda>x s. tval (f x s)) xs s"
  by (induction xs arbitrary: s) simp_all

lemma fstate_length: "fstate f xs s (length xs) = tval (tfoldm f xs s)"
  by (simp add: fstate_def tfoldm_val)

lemma sum_upt_Suc_shift: "sum_list (map h [0..<Suc n]) = (h 0 :: nat) + sum_list (map (\<lambda>i. h (Suc i)) [0..<n])"
  by (induction n) simp_all

lemma tfoldm_time:
  "ttime (tfoldm f xs s) = sum_list (map (\<lambda>i. ttime (f (xs ! i) (fstate f xs s i))) [0..<length xs]) + 1"
proof (induction xs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case unfolding length_Cons sum_upt_Suc_shift using Cons.IH[of "tval (f x s)"] by (simp add: fstate_Cons)
qed

lemma sum_list_costmult_le:
  assumes "\<And>i. i \<in> set I \<Longrightarrow> (A i :: (char list, nat) acost) \<le> B i *m K"
  shows "sum_list (map A I) \<le> sum_list (map B I) *m K"
  using assms
proof (induction I)
  case Nil then show ?case by (simp add: acost_le_refl)
next
  case (Cons a I)
  have "A a + sum_list (map A I) \<le> B a *m K + sum_list (map B I) *m K"
    by (rule acost_add_mono_nat) (use Cons in auto)
  then show ?case by (simp add: costmult_add_left)
qed

lemma tfoldm_simr:
  fixes f :: "'x \<Rightarrow> 's::mag \<Rightarrow> 's tick" and body :: "nat \<Rightarrow> 't \<Rightarrow> ('t, ecost) nrest"
  assumes len: "length xs < max_snat LENGTH('l::len2)"
    and init: "I 0 t0" and wf: "\<And>i. wfR2 (C i)"
    and body: "\<And>i t. i < length xs \<Longrightarrow> I i t \<Longrightarrow> body i t \<le> SPECT (emb (I (Suc i)) (lift_acost (C i)))"
    and cost: "\<And>i. i < length xs \<Longrightarrow> C i + for_it_cost \<le> ttime (f (xs ! i) (fstate f xs s0 i)) *m K"
      "for_exit_cost \<le> 1 *m K"
  shows "simr (\<lambda>t s. I (length xs) t) K (tfoldm f xs s0) (wfor TYPE('l) 0 (length xs) body t0)"
proof (rule simrI)
  show "wfor TYPE('l) 0 (length xs) body t0
      \<le> SPECT (emb (\<lambda>t. I (length xs) t) (lift_acost (sum_list (map (\<lambda>i. C i + for_it_cost) [0..<length xs]) + for_exit_cost)))"
    by (rule wfor_rule) (use len init wf body in auto)
  have "sum_list (map (\<lambda>i. C i + for_it_cost) [0..<length xs])
      \<le> sum_list (map (\<lambda>i. ttime (f (xs ! i) (fstate f xs s0 i))) [0..<length xs]) *m K"
    by (rule sum_list_costmult_le) (use cost(1) in simp)
  then show "sum_list (map (\<lambda>i. C i + for_it_cost) [0..<length xs]) + for_exit_cost \<le> ttime (tfoldm f xs s0) *m K"
    unfolding tfoldm_time costmult_add_left using cost(2) by (rule acost_add_mono_nat)
qed

lemma specc2_spec: "SPECc2 n f a b \<le> SPECT (emb (\<lambda>v. v = f a b) (lift_acost (cost n 1)))"
  unfolding SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp_all add: emb'_def lift_acost_cost one_enat_def)

lemma dnth_spec: "j < length xs \<Longrightarrow> mop_dnth xs j \<le> SPECT (emb (\<lambda>v. v = xs ! j) (lift_acost mop_array_nth_cost))"
  unfolding mop_dnth_def by simp

subsection \<open>Tags\<close>

text \<open>A nonzero \<open>z\<close> has \<open>radix_level r z\<close> digits of \<open>r\<close> bits, so its top digit starts at bit
  \<open>r (radix_level r z - 1)\<close>.\<close>

lemma radix_level_low: "0 < r \<Longrightarrow> 0 < z \<Longrightarrow> 2 ^ (r * (radix_level r z - 1)) \<le> z"
proof (induction r z rule: radix_level.induct)
  case (1 r z)
  show ?case
  proof (cases "drop_bit r z = 0")
    case True
    then show ?thesis using 1(2,3) by (subst radix_level.simps) simp
  next
    case False
    have ih: "2 ^ (r * (radix_level r (drop_bit r z) - 1)) \<le> drop_bit r z"
      using 1(1)[OF _ 1(2)] 1(2,3) False by simp
    have pos: "0 < radix_level r (drop_bit r z)" using radix_level_pos[OF 1(2) False] .
    have lv: "radix_level r z = Suc (radix_level r (drop_bit r z))" using 1(2,3) by (subst radix_level.simps) simp
    obtain m where m: "radix_level r (drop_bit r z) = Suc m" using gr0_implies_Suc[OF pos] by blast
    have e: "r * (radix_level r z - 1) = r * (radix_level r (drop_bit r z) - 1) + r"
      unfolding lv m by (simp add: algebra_simps)
    have "(2::nat) ^ (r * (radix_level r z - 1)) = 2 ^ (r * (radix_level r (drop_bit r z) - 1)) * 2 ^ r"
      unfolding e by (simp add: power_add)
    also have "\<dots> \<le> drop_bit r z * 2 ^ r" using ih by simp
    also have "\<dots> \<le> z" by (simp add: drop_bit_eq_div)
    finally show ?thesis .
  qed
qed

definition wtag :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wtag T r tb l x = doN {
     z \<leftarrow> SPECc2 ''xor'' (XOR) l x;
     e \<leftarrow> SPECc2 ''icmp_eq'' (=) z 0;
     MIf e (RETURN 0) (doN {
       j1 \<leftarrow> mop_array_nth tb z;
       ASSERT (1 \<le> j1);
       j \<leftarrow> SPECc2 ''sub'' (-) j1 1;
       ASSERT (r < LENGTH('l) \<and> j << r < max_snat LENGTH('l) \<and> 1 << r < max_snat LENGTH('l)
         \<and> r * j < LENGTH('l) \<and> r * j < max_snat LENGTH('l) \<and> 1 < max_snat LENGTH('l));
       h \<leftarrow> SPECc2 ''shl'' (<<) j r;
       pw \<leftarrow> SPECc2 ''shl'' (<<) 1 r;
       ASSERT (1 \<le> pw);
       msk \<leftarrow> SPECc2 ''sub'' (-) pw 1;
       sh \<leftarrow> SPECc2 ''mul'' (*) r j;
       d \<leftarrow> SPECc2 ''lshr'' (>>) x sh;
       g \<leftarrow> SPECc2 ''and'' (AND) d msk;
       ASSERT (h + g + 1 < max_snat LENGTH('l));
       a \<leftarrow> SPECc2 ''add'' (+) h g;
       SPECc2 ''add'' (+) a 1 }) }"

sepref_register "wtag TYPE('l::len2)"

sepref_def wtag_impl is "uncurry3 (PR_CONST (wtag TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wtag_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition tag_cost :: "(char list, nat) acost" where
  "tag_cost = cost ''xor'' 1 + cost ''icmp_eq'' 1 + cost ''if'' 1 + cost ''load'' 1 + cost ''ofs_ptr'' 1
     + cost ''sub'' 2 + cost ''shl'' 2 + cost ''mul'' 1 + cost ''lshr'' 1 + cost ''and'' 1 + cost ''add'' 2"

lemma tagn_val: "tval (tagn r tb l x) = lookup_tag r tb l x"
  by (simp add: tagn_def lookup_tag_def Let_def)

lemma tagn_time: "1 \<le> ttime (tagn r tb l x)"
  by (simp add: tagn_def)

context nat_keys
begin

lemma wtag_spec:
  assumes keys: "l < 2^w" "x < 2^w"
    and fit: "w < LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)" "Suc K < max_snat LENGTH('l)"
  shows "wtag TYPE('l) r lt l x \<le> SPECT (emb (\<lambda>v. v = tval (tagn r lt l x)) (lift_acost tag_cost))"
proof -
  have tb: "lt = level_table r (2^w)" by (rule lt)
  note LT = lookup_tag_correct[OF r_pos w keys, folded tb]
  have zl: "l XOR x < length lt" by (rule LT(1))
  have ms: "2 ^ w \<le> max_snat LENGTH('l)" using fit(1) unfolding max_snat_def by (intro power_increasing) simp_all
  have rl: "r < LENGTH('l)"
  proof -
    have "(2::nat) ^ r < 2 ^ (LENGTH('l) - 1)" using fit(2) by (simp add: max_snat_def)
    then have "r < LENGTH('l) - 1" by (rule power_less_imp_less_exp[rotated]) simp
    then show ?thesis by simp
  qed
  have sh1: "(1::nat) << r = 2 ^ r" by (simp add: shiftl_def push_bit_eq_mult)
  have F: "1 \<le> lt ! (l XOR x) \<and> r * (lt ! (l XOR x) - 1) < w
      \<and> (lt ! (l XOR x) - 1 << r) + ((x >> r * (lt ! (l XOR x) - 1)) AND (1 << r) - 1) + 1 = lookup_tag r lt l x"
    if nz: "l XOR x \<noteq> 0"
  proof -
    let ?z = "l XOR x"
    have lv: "lt ! ?z = radix_level r ?z" using level_table_correct zl by (simp add: tb)
    have pos: "1 \<le> lt ! ?z" using radix_level_pos[OF r_pos nz] lv by simp
    have zp: "0 < ?z" using nz by (simp only: neq0_conv)
    have low: "2 ^ (r * (lt ! ?z - 1)) \<le> ?z" unfolding lv by (rule radix_level_low[OF r_pos zp])
    have zw: "?z < 2 ^ w" using zl tb by simp
    have "(2::nat) ^ (r * (lt ! ?z - 1)) < 2 ^ w" using low zw by (rule le_less_trans)
    then have rj: "r * (lt ! ?z - 1) < w" by (rule power_less_imp_less_exp[rotated]) simp
    have ne: "l \<noteq> x" using nz by simp
    have m: "(d::nat) AND (2 ^ r - 1) = take_bit r d" for d by (simp only: take_bit_eq_mask mask_eq_exp_minus_1)
    have "(lt ! ?z - 1 << r) + ((x >> r * (lt ! ?z - 1)) AND (1 << r) - 1) + 1 = lookup_tag r lt l x"
      unfolding sh1 m lookup_tag_def Let_def using ne by (simp add: shiftl_def shiftr_def push_bit_eq_mult)
    then show ?thesis using pos rj by simp
  qed
  have tK: "lookup_tag r lt l x \<le> K" by (rule LT(3))
  show ?thesis
    unfolding wtag_def mop_array_nth_def mop_list_get_def SPECc2_def tagn_val
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule emb_leI)
      subgoal by (simp add: lookup_tag_def)
      unfolding tag_cost_def lift_acost_propagate lift_acost_cost
      apply sc_solve by (simp add: one_enat_def)
    subgoal premises p
      apply (rule emb_leI)
      subgoal using F[OF p(1)] by simp
      unfolding tag_cost_def lift_acost_propagate lift_acost_cost
      apply sc_solve by (simp add: one_enat_def numeral_eq_enat)
    subgoal premises p using F[OF p(1)] tK fit(3) by simp
    subgoal using sh1 by simp
    subgoal premises p
    proof -
      have f: "r * (lt ! (l XOR x) - 1) < w" using F[OF p(1)] by simp
      have j: "lt ! (l XOR x) - 1 << r \<le> lookup_tag r lt l x" using F[OF p(1)] by linarith
      have w2: "w < 2 ^ w" by simp
      have m: "r * (lt ! (l XOR x) - 1) < max_snat LENGTH('l)" using less_trans[OF f w2] ms by (rule less_le_trans)
      show ?thesis using f j tK fit rl sh1 m by simp
    qed
    subgoal premises p using F[OF p(1)] by simp
    subgoal by (rule zl)
    done
qed

end

subsection \<open>The buckets and the tag heap\<close>

type_synonym 'l wpair = "'l word \<times> 'l word"
type_synonym 'l wbkt = "'l wpair ptr \<times> 'l word \<times> 'l word"
type_synonym 'l wbstate = "'l wbkt ptr \<times> 'l word ptr \<times> 'l word ptr \<times> 'l word"

abbreviation wpair_assn :: "'l::len2 itself \<Rightarrow> nat \<times> nat \<Rightarrow> 'l wpair \<Rightarrow> assn" where
  "wpair_assn T \<equiv> snat_assn \<times>\<^sub>a snat_assn"
abbreviation bkt_assn :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list \<Rightarrow> 'l wbkt \<Rightarrow> assn" where
  "bkt_assn T \<equiv> dyn_assn (wpair_assn T)"
abbreviation bstate_assn :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list option list \<times> int list \<times> nat list \<times> nat \<Rightarrow> 'l wbstate \<Rightarrow> assn" where
  "bstate_assn T \<equiv> eoarray_assn (bkt_assn T) \<times>\<^sub>a array_assn sint_assn \<times>\<^sub>a array_assn snat_assn \<times>\<^sub>a snat_assn"

type_synonym wbks = "(nat \<times> nat) list option list \<times> int list \<times> nat list \<times> nat"

definition wput :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> wbks \<Rightarrow> (wbks, ecost) nrest" where
  "wput T t p s = (case s of (bks, hk, hv, hn) \<Rightarrow> doN {
     (b, bks) \<leftarrow> mop_oarray_extract bks t;
     m \<leftarrow> mop_dlen b;
     e \<leftarrow> SPECc2 ''icmp_eq'' (=) m 0;
     (hk, hv, hn) \<leftarrow> MIf e (doN { ti \<leftarrow> wint t; wheap_push T hk hv hn ti t }) (RETURN (hk, hv, hn));
     ASSERT (length b + length b + 1 < max_snat LENGTH('l));
     b \<leftarrow> mop_dpush b p;
     bks \<leftarrow> mop_oarray_upd bks t b;
     RETURN (bks, hk, hv, hn) })"

sepref_register "wput TYPE('l::len2)"

sepref_def wput_impl is "uncurry2 (PR_CONST (wput TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpair_assn TYPE('l))\<^sup>k *\<^sub>a (bstate_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bstate_assn TYPE('l)"
  unfolding PR_CONST_def wput_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

text \<open>Spreading a bucket: its records are read from the last array cell down, which is the
  order of the counted list.\<close>

definition wspread :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> wbks \<Rightarrow> (wbks, ecost) nrest" where
  "wspread T r tb l b s = doN {
     n \<leftarrow> mop_dlen b;
     wfor T 0 n (\<lambda>i s. doN {
       ASSERT (i < n);
       j1 \<leftarrow> SPECc2 ''sub'' (-) n i;
       j \<leftarrow> SPECc2 ''sub'' (-) j1 1;
       p \<leftarrow> mop_dnth b j;
       case p of (key, v) \<Rightarrow> doN {
         t \<leftarrow> wtag T r tb l key;
         wput T t (key, v) s } }) s }"

sepref_register "wspread TYPE('l::len2)"

sepref_def wspread_impl is "uncurry4 (PR_CONST (wspread TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (bstate_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bstate_assn TYPE('l)"
  unfolding PR_CONST_def wspread_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

text \<open>The least record of a bucket other than its first: the counted \<open>min_rec\<close> starts from
  the first record, the last array cell, and reads the others from the cell before it down.\<close>

sepref_register mop_oarray_upd

definition wminrec :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat, ecost) nrest" where
  "wminrec T b n1 m0 = wfor T 0 n1 (\<lambda>i m. doN {
       ASSERT (i < n1);
       j1 \<leftarrow> SPECc2 ''sub'' (-) n1 i;
       j \<leftarrow> SPECc2 ''sub'' (-) j1 1;
       p \<leftarrow> mop_dnth b j;
       case p of (pk, pv) \<Rightarrow> case m of (mk, mv) \<Rightarrow> doN {
         c \<leftarrow> SPECc2 ''icmp_slt'' (<) pk mk;
         MIf c (RETURN (pk, pv)) (RETURN (mk, mv)) } }) m0"

sepref_register "wminrec TYPE('l::len2)"

sepref_def wminrec_impl is "uncurry2 (PR_CONST (wminrec TYPE('l::len2)))"
  :: "(bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpair_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpair_assn TYPE('l)"
  unfolding PR_CONST_def wminrec_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

text \<open>Taking the first record of bucket 0, the last cell of its array.\<close>

definition wtake0 :: "'l::len2 itself \<Rightarrow> wbks \<Rightarrow> ((nat \<times> nat) \<times> wbks, ecost) nrest" where
  "wtake0 T s = (case s of (bks, hk, hv, hn) \<Rightarrow> doN {
     (b, bks) \<leftarrow> mop_oarray_extract bks 0;
     x \<leftarrow> mop_dlast b;
     b \<leftarrow> mop_dpop b;
     n \<leftarrow> mop_dlen b;
     e \<leftarrow> SPECc2 ''icmp_eq'' (=) n 0;
     bks \<leftarrow> mop_oarray_upd bks 0 b;
     (hk, hv, hn) \<leftarrow> MIf e (doN { (hk, hv, hn, _, _) \<leftarrow> wheap_pop T hk hv hn; RETURN (hk, hv, hn) })
       (RETURN (hk, hv, hn));
     RETURN (x, (bks, hk, hv, hn)) })"

sepref_register "wtake0 TYPE('l::len2)"

sepref_def wtake0_impl is "PR_CONST (wtake0 TYPE('l::len2))"
  :: "(bstate_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpair_assn TYPE('l) \<times>\<^sub>a bstate_assn TYPE('l)"
  unfolding PR_CONST_def wtake0_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

text \<open>The pop: if the least tag is 0, bucket 0 holds the least record; otherwise the least
  record \<open>m\<close> of the least occupied bucket becomes the new last key, the bucket is spread by
  \<open>m\<close>, and \<open>m\<close> lands in bucket 0. An empty array takes the bucket's place.\<close>

definition wpop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wbks \<Rightarrow> ((nat \<times> nat) \<times> wbks, ecost) nrest" where
  "wpop T r tb s = (case s of (bks, hk, hv, hn) \<Rightarrow> doN {
     t \<leftarrow> mop_array_nth hv 0;
     e \<leftarrow> SPECc2 ''icmp_eq'' (=) t 0;
     MIf e (wtake0 T (bks, hk, hv, hn)) (doN {
       (b, bks) \<leftarrow> mop_oarray_extract bks t;
       m0 \<leftarrow> mop_dlast b;
       n \<leftarrow> mop_dlen b;
       ASSERT (1 \<le> n);
       n1 \<leftarrow> SPECc2 ''sub'' (-) n 1;
       m \<leftarrow> wminrec T b n1 m0;
       z \<leftarrow> mop_dempty (wpair_assn T) T;
       bks \<leftarrow> mop_oarray_upd bks t z;
       (hk, hv, hn, _, _) \<leftarrow> wheap_pop T hk hv hn;
       case m of (mk, mv) \<Rightarrow> doN {
         s \<leftarrow> wspread T r tb mk b (bks, hk, hv, hn);
         wtake0 T s } }) })"

sepref_register "wpop TYPE('l::len2)"

sepref_def wpop_impl is "uncurry2 (PR_CONST (wpop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bstate_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wpair_assn TYPE('l) \<times>\<^sub>a bstate_assn TYPE('l)"
  supply dyn_free[OF is_init_snat2, sepref_frame_free_rules]
  unfolding PR_CONST_def wpop_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition wpush :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> wbks \<Rightarrow> (wbks, ecost) nrest" where
  "wpush T r tb l p s = (case p of (key, v) \<Rightarrow> doN {
     t \<leftarrow> wtag T r tb l key;
     wput T t (key, v) s })"

sepref_register "wpush TYPE('l::len2)"

sepref_def wpush_impl is "uncurry4 (PR_CONST (wpush TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wpair_assn TYPE('l))\<^sup>k *\<^sub>a (bstate_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bstate_assn TYPE('l)"
  unfolding PR_CONST_def wpush_def
  by sepref

text \<open>An empty queue of \<open>c\<close> buckets: each cell gets an empty array, and the heap arrays are
  allocated at full capacity.\<close>

sepref_register mop_oarray_new

definition wqinit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (wbks, ecost) nrest" where
  "wqinit T c = doN {
     bks \<leftarrow> mop_oarray_new c;
     bks \<leftarrow> wfor T 0 c (\<lambda>i bks. doN {
       z \<leftarrow> mop_dempty (wpair_assn T) T;
       mop_oarray_upd bks i z }) bks;
     hk \<leftarrow> mop_array_new (sint_assn' TYPE('l)) 0 c;
     hv \<leftarrow> mop_array_new (snat_assn' TYPE('l)) 0 c;
     RETURN (bks, hk, hv, 0) }"

sepref_register "wqinit TYPE('l::len2)"

sepref_def wqinit_impl is "PR_CONST (wqinit TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bstate_assn TYPE('l)"
  unfolding PR_CONST_def wqinit_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref


subsection \<open>Relating the buckets and the tag heap\<close>

text \<open>The machine keeps bucket \<open>t\<close> reversed in a growable array, so that a cons is a push and
  the head is the last element, and the tags in a binary heap of pairs \<open>(t, t)\<close>.\<close>

definition hrel :: "nat \<Rightarrow> int list \<times> nat list \<times> nat \<Rightarrow> nat lheap \<Rightarrow> bool" where
  "hrel C h hp \<longleftrightarrow> (case h of (hk, hv, hn) \<Rightarrow> length hk = C \<and> length hv = C \<and> hn \<le> C
     \<and> heap_ok (hlist hk hv hn) \<and> mset (hlist hk hv hn) = image_mset (\<lambda>t. (int t, t)) (mset_tree hp))"

definition brel :: "nat \<Rightarrow> wbks \<Rightarrow> (nat, nat) bks \<Rightarrow> bool" where
  "brel C s b \<longleftrightarrow> (case s of (bks, h) \<Rightarrow> case b of (bk, hp) \<Rightarrow> bks = map (Some \<circ> rev) bk \<and> hrel C h hp)"

lemma bind_consume_return:
  fixes f :: "'a \<Rightarrow> ('b, (string, enat) acost) nrest"
  shows "bindT (NREST.consume (RETURNT x) T) f = NREST.consume (f x) T"
  by (simp add: consume_alt2 nres_acost_bind_assoc)

lemma hrel_size:
  assumes "hrel C (hk, hv, hn) hp"
  shows "hn = size hp"
proof -
  have l: "length hk = C" "length hv = C" "hn \<le> C" and m: "mset (hlist hk hv hn) = image_mset (\<lambda>t. (int t, t)) (mset_tree hp)"
    using assms by (simp_all add: hrel_def)
  have "length (hlist hk hv hn) = hn" using l by (simp add: length_hlist)
  then have "hn = size (mset (hlist hk hv hn))" by simp
  also have "\<dots> = size (mset_tree hp)" unfolding m by simp
  also have "\<dots> = size hp" by (induction hp) auto
  finally show ?thesis .
qed

lemma hrel_push:
  assumes "hrel C (hk, hv, hn) hp" "length ks' = C" "length vs' = C" "n' = Suc hn" "n' \<le> C"
    "hlist ks' vs' n' = push (hlist hk hv hn) (int t, t)"
  shows "hrel C (ks', vs', n') (Leftist_Heap.insert t hp)"
proof -
  have ok: "heap_ok (hlist hk hv hn)" and m: "mset (hlist hk hv hn) = image_mset (\<lambda>t. (int t, t)) (mset_tree hp)"
    using assms(1) by (simp_all add: hrel_def)
  note P = push_correct[OF ok, of "(int t, t)"]
  show ?thesis using assms(2-6) P m by (simp add: hrel_def mset_insert)
qed

lemma hrel_root:
  assumes rel: "hrel C (hk, hv, hn) hp" and ne: "hp \<noteq> Tree.Leaf" and hp: "heap hp"
  shows "hlist hk hv hn ! 0 = (int (get_min hp), get_min hp)"
proof -
  let ?h = "hlist hk hv hn"
  have ok: "heap_ok ?h" and m: "mset ?h = image_mset (\<lambda>t. (int t, t)) (mset_tree hp)"
    using rel by (simp_all add: hrel_def)
  have len: "length ?h = hn" using rel by (simp add: hrel_def length_hlist)
  have pos: "0 < hn" using ne hrel_size[OF rel] by (cases hp) auto
  have "?h ! 0 \<in># mset ?h" using len pos by simp
  then obtain t0 where t0: "t0 \<in># mset_tree hp" "?h ! 0 = (int t0, t0)" unfolding m by auto
  have le: "t0 \<le> t" if "t \<in> set_tree hp" for t
  proof -
    have "(int t, t) \<in># mset ?h" unfolding m using that by (simp add: set_tree_mset)
    then obtain j where j: "j < length ?h" "?h ! j = (int t, t)" by (auto simp: in_set_conv_nth)
    show ?thesis using heap_root_min[OF ok j(1)] j(2) t0(2) by simp
  qed
  have "get_min hp = Min (set_tree hp)" by (rule get_min[OF hp ne])
  also have "\<dots> = t0" using t0(1) le by (intro Min_eqI) (simp_all add: set_tree_mset)
  finally show ?thesis using t0(2) by simp
qed

lemma hrel_pop:
  assumes rel: "hrel C (hk, hv, hn) hp" and ne: "hp \<noteq> Tree.Leaf" and hp: "heap hp"
    and r: "length ks' = C" "length vs' = C" "n' = hn - 1" "hlist ks' vs' n' = pop (hlist hk hv hn)"
  shows "hrel C (ks', vs', n') (del_min hp)"
proof -
  let ?h = "hlist hk hv hn"
  have ok: "heap_ok ?h" and m: "mset ?h = image_mset (\<lambda>t. (int t, t)) (mset_tree hp)" and l: "hn \<le> C"
    using rel by (simp_all add: hrel_def)
  have len: "length ?h = hn" using rel by (simp add: hrel_def length_hlist)
  have pos: "0 < hn" using ne hrel_size[OF rel] by (cases hp) auto
  have hne: "?h \<noteq> []" using len pos by auto
  note P = pop_correct[OF ok hne]
  have root: "?h ! 0 = (int (get_min hp), get_min hp)" by (rule hrel_root[OF rel ne hp])
  have gm: "get_min hp \<in># mset_tree hp"
    unfolding get_min[OF hp ne] set_tree_mset[symmetric] using ne by (intro Min_in) simp_all
  show ?thesis unfolding hrel_def prod.case using r P l
    by (simp add: m root mset_del_min image_mset_Diff gm)
qed

definition put_base :: "(char list, nat) acost" where
  "put_base = cost ''load'' 1 + cost ''ofs_ptr'' 2 + cost ''icmp_eq'' 1 + cost ''if'' 1 + cost ''store'' 1 + dpush_acost"

definition put_cost :: "nat \<Rightarrow> bool \<Rightarrow> (char list, nat) acost" where
  "put_cost n e = put_base + (if e then push_cost (Suc n) else 0)"

context nat_keys
begin

lemma empty_bucket_heap:
  assumes ok: "bk_ok bk hp" and t: "t < Suc K" and e: "bk ! t = []"
  shows "size hp < Suc K"
proof -
  have m: "mset_tree hp = mset_set (occ bk)" using ok by (simp add: bk_ok_def)
  have "size hp = size (mset_tree hp)" by (rule size_mset_tree[symmetric])
  also have "\<dots> = card (occ bk)" unfolding m using occ_finite(1)[of bk] by simp
  finally have s: "size hp = card (occ bk)" .
  have sub: "occ bk \<subseteq> {..<Suc K} - {t}" using e by (auto simp: occ_def)
  have "card (occ bk) \<le> card ({..<Suc K} - {t})" by (rule card_mono[OF _ sub]) simp
  also have "\<dots> = K" using t by simp
  finally show ?thesis using s by simp
qed

lemma wput_spec:
  assumes ok: "bk_ok bk hp" and t: "t < Suc K" and rel: "brel (Suc K) s (bk, hp)"
    and cap: "2 * Suc K < max_snat LENGTH('l::len2)"
    and len: "length (bk ! t) + length (bk ! t) + 1 < max_snat LENGTH('l)"
  shows "wput TYPE('l) t p s
    \<le> SPECT (emb (\<lambda>s'. brel (Suc K) s' (tval (put t p (bk, hp)))) (lift_acost (put_cost (size hp) (bk ! t = []))))"
proof -
  obtain bks hk hv hn where s: "s = (bks, hk, hv, hn)" by (cases s) auto
  have lb: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  have H: "hrel (Suc K) (hk, hv, hn) hp" and B: "bks = map (Some \<circ> rev) bk" using rel by (simp_all add: s brel_def)
  have R: "length hk = Suc K" "length hv = Suc K" "hn \<le> Suc K" using H by (simp_all add: hrel_def)
  have hn: "hn = size hp" by (rule hrel_size[OF H])
  have bt: "bks ! t = Some (rev (bk ! t))" "t < length bks" using B lb t by simp_all
  have ps: "wheap_push TYPE('l) hk hv hn x y
      \<le> SPECT (emb (\<lambda>(ks', vs', n'). length ks' = length hk \<and> length vs' = length hk \<and> n' = Suc hn
                     \<and> hlist ks' vs' n' = push (hlist hk hv hn) (x, y)) (lift_acost (push_cost (Suc hn))))"
    if "hn < Suc K" for x y using wheap_push_spec_le[where 'l = 'l, of hv hk hn "Suc hn" x y] R cap that by simp
  show ?thesis
    unfolding wput_def s prod.case mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def
      mop_dlen_def mop_dpush_def SPECc2_def wint_def
    apply (simp only: bt(1) option.sel nres_acost_bind_assoc bind_consume_return prod.case)
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises q
    proof -
      have e: "bk ! t = []" using q by simp
      have hK: "hn < Suc K" using empty_bucket_heap[OF ok t e] hn by simp
      show ?thesis
        apply (rule gwp_use_spec[OF ps[OF hK]])
        subgoal for y
          apply (cases y)
          apply (simp only: prod.case)
          apply (refine_vcg \<open>-\<close>)
          subgoal premises q2
            apply (rule emb_leI)
            subgoal
              using q2 e B R hK hrel_push[OF H, of "fst y" "fst (snd y)" "snd (snd y)" t]
              by (clarsimp simp: put_spec(1)[OF ok t] brel_def map_update)
            unfolding put_cost_def put_base_def using e hn
            apply (simp add: lift_acost_propagate lift_acost_cost)
            apply sc_solve
            by (simp add: sym_cost_simps lift_acost_zero)
          using bt len by simp_all
        done
    qed
    subgoal premises q
      apply (rule emb_leI)
      subgoal using q B H by (simp add: put_spec(1)[OF ok t] brel_def map_update)
      unfolding put_cost_def put_base_def using q
      apply (simp add: lift_acost_propagate lift_acost_cost lift_acost_zero)
      apply sc_solve
      by (simp add: sym_cost_simps)
    using bt len by simp_all
qed

end


subsection \<open>One cost vector for the queue\<close>

text \<open>\<open>Kr\<close> pays one counted step of the queue: every operation's fixed part is one of its
  blocks, and a heap operation, at \<open>log (s + 1) + 1\<close> rounds, is paid by the \<open>log (s + 1) + 3\<close>
  steps its counted twin idles.\<close>

definition spr_cost :: "(char list, nat) acost" where
  "spr_cost = cost ''sub'' 1 + cost ''sub'' 1 + mop_array_nth_cost + tag_cost + for_it_cost"

definition mr_body :: "(char list, nat) acost" where
  "mr_body = cost ''sub'' 1 + cost ''sub'' 1 + mop_array_nth_cost + cost ''icmp_slt'' 1 + cost ''if'' 1"

definition take_base :: "(char list, nat) acost" where
  "take_base = mop_array_nth_cost + (cost ''sub'' 1 + mop_array_nth_cost) + cost ''sub'' 1 + cost ''icmp_eq'' 1
     + mop_array_upd_cost + cost ''if'' 1"

definition take_cost :: "nat \<Rightarrow> bool \<Rightarrow> (char list, nat) acost" where
  "take_cost n e = take_base + (if e then pop_cost n else 0)"

definition popf0 :: "(char list, nat) acost" where
  "popf0 = mop_array_nth_cost + cost ''icmp_eq'' 1 + cost ''if'' 1"

text \<open>The fixed part of a pop that spreads a bucket: reading the root, extracting the bucket,
  its last record and length, an empty array in its place.\<close>

definition popf1 :: "(char list, nat) acost" where
  "popf1 = cost ''if'' 3 + cost ''sub'' 2 + cost ''free'' 1 + cost ''load'' 3 + cost ''malloc'' 0 + cost ''icmp_eq'' 2
     + cost ''ofs_ptr'' 4 + cost ''ptrcmp_eq'' 1 + cost ''store'' 1"

definition init_it :: "(char list, nat) acost" where
  "init_it = cost ''malloc'' 3 + (cost'_narray_new 0 + mop_array_upd_cost + for_it_cost)"

definition init_fix :: "(char list, nat) acost" where
  "init_fix = cost'_narray_new 0 + cost'_narray_new 0 + cost'_narray_new 0 + for_exit_cost"

definition Kr :: "(char list, nat) acost" where
  "Kr = spr_cost + (put_base + (push_cost 0 + (pop_cost 0 + (mr_body + for_it_cost
     + (take_base + (popf1 + (init_it + (init_fix + for_exit_cost))))))))"

lemma acost_le_add_left_trans: "(a :: ('x, nat) acost) \<le> x \<Longrightarrow> a \<le> y + x"
  using acost_le_trans_nat[OF _ acost_le_add_left] .

lemma acost_le_add_right_trans: "(a :: ('x, nat) acost) \<le> x \<Longrightarrow> a \<le> x + y"
  using acost_le_trans_nat[OF _ acost_le_add_nat] .

method kr_le = (unfold Kr_def, (rule acost_le_add_nat acost_le_refl acost_le_add_left_trans)+)

lemma Kr_spr: "spr_cost \<le> Kr" by kr_le
lemma Kr_put: "put_base \<le> Kr" by kr_le
lemma Kr_push: "push_cost 0 \<le> Kr" by kr_le
lemma Kr_exit: "for_exit_cost \<le> Kr" by kr_le
lemma Kr_pop: "pop_cost 0 \<le> Kr" by kr_le
lemma Kr_mr: "mr_body + for_it_cost \<le> Kr" by kr_le
lemma Kr_take: "take_base \<le> Kr" by kr_le
lemma Kr_popf1: "popf1 \<le> Kr" by kr_le
lemma Kr_init_it: "init_it \<le> Kr" by kr_le
lemma Kr_init_fix: "init_fix \<le> Kr" by kr_le

lemma Kr_tag: "tag_cost \<le> Kr"
proof -
  have "tag_cost \<le> spr_cost" unfolding spr_cost_def by (rule acost_le_add_right_trans, rule acost_le_add_left)
  then show ?thesis using Kr_spr by (rule acost_le_trans_nat)
qed

lemma Kr_popf0: "popf0 \<le> Kr"
proof -
  have "popf0 \<le> popf1" unfolding popf0_def popf1_def
    by (auto simp: less_eq_acost_def cost_def plus_acost_alt zero_acost_def)
  then show ?thesis using Kr_popf1 by (rule acost_le_trans_nat)
qed

lemma wfR2_zero_nat [simp]: "wfR2 (0 :: ('x, nat) acost)"
  by (simp add: wfR2_def zero_acost_def)

lemma wfR2_tag_cost: "wfR2 tag_cost" by (simp add: tag_cost_def)

lemma wfR2_put_cost: "wfR2 (put_cost n e)"
  unfolding put_cost_def put_base_def dpush_acost_def Kdyn_def push_cost_def up_iter_cost_def up_body_cost_def
    swap_cost_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wfR2_Kr: "wfR2 Kr"
  unfolding Kr_def spr_cost_def tag_cost_def put_base_def dpush_acost_def Kdyn_def push_cost_def up_iter_cost_def
    pop_cost_def down_iter_cost_def down_body_cost_def mr_body_def take_base_def popf0_def popf1_def
    init_it_def init_fix_def
    for_it_cost_def for_exit_cost_def up_body_cost_def swap_cost_def
  by (simp add: wfR2_costmult)

context nat_keys
begin

lemma ttime_put: "ttime (put t p (bk, hp))
    = 4 + (if bk ! t = [] then max (T_insert t hp) (Discrete.log (size hp + 1) + 3) else 0)"
  by (simp add: put_def)

lemma put_cost_le: "put_cost (size hp) (bk ! t = []) \<le> ttime (put t p (bk, hp)) *m Kr"
proof -
  have b: "put_base \<le> 4 *m Kr" using acost_le_trans_nat[OF Kr_put acost_le_scale[of 4 Kr]] by simp
  have h: "(if bk ! t = [] then push_cost (Suc (size hp)) else 0)
      \<le> (if bk ! t = [] then max (T_insert t hp) (Discrete.log (size hp + 1) + 3) else 0) *m Kr"
  proof (cases "bk ! t = []")
    case True
    have "push_cost (Suc (size hp)) \<le> (Discrete.log (Suc (size hp)) + 1) *m push_cost 0" by (rule push_cost_scale)
    also have "\<dots> \<le> (Discrete.log (Suc (size hp)) + 1) *m Kr" by (rule costmult_mono_right[OF Kr_push])
    also have "\<dots> \<le> max (T_insert t hp) (Discrete.log (size hp + 1) + 3) *m Kr" by (rule costmult_mono_left) simp
    finally show ?thesis using True by simp
  next
    case False then show ?thesis by (simp add: acost_le_refl)
  qed
  show ?thesis unfolding put_cost_def ttime_put costmult_add_left by (rule acost_add_mono_nat[OF b h])
qed

lemma bucket_le_recs:
  assumes t: "t < Suc K"
  shows "length (bk ! t) \<le> size (recs bk)"
proof -
  have "recs bk = mset (bk ! t) + (\<Sum>u\<in>{..<Suc K} - {t}. mset (bk ! u))"
    unfolding recs_def by (rule sum.remove) (use t in auto)
  then show ?thesis by (metis le_add1 size_mset size_union)
qed

lemma spread_tfoldm: "spread l ps s = tfoldm (\<lambda>p s. do { t \<leftarrow> tagn r lt l (fst p); put t p s }) ps s"
proof (induction ps arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  have e: "spread l ps = tfoldm (\<lambda>p s. do { t \<leftarrow> tagn r lt l (fst p); put t p s }) ps"
    using Cons.IH by (intro ext)
  show ?case by (simp add: tbind_assoc e)
qed

lemma min_rec_tfoldl: "min_rec m ps = tfoldl 2 (\<lambda>p m. if fst p < fst m then p else m) ps m"
  by (induction ps arbitrary: m) simp_all

lemma mop_dlen_ret: "mop_dlen xs = RETURNT (length xs)"
  by (auto simp: mop_dlen_def RETURNT_def emb'_def lift_acost_zero intro!: ext)

lemma wspread_simr:
  assumes ok: "bk_ok bk hp" and l: "l < 2^w" and ps: "\<forall>p\<in>set ps. fst p < 2^w"
    and rel: "brel (Suc K) s (bk, hp)"
    and fit: "w < LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)" "2 * Suc K < max_snat LENGTH('l)"
    and rb: "2 * (size (recs bk) + length ps) < max_snat LENGTH('l)"
  shows "simr (brel (Suc K)) Kr (spread l ps (bk, hp)) (wspread TYPE('l) r lt l (rev ps) s)"
proof -
  define F where "F = (\<lambda>(p :: nat \<times> nat) s. do { t \<leftarrow> tagn r lt l (fst p); put t p s })"
  define st where "st = fstate F ps (bk, hp)"
  have tg: "tval (tagn r lt l x) = tg l x" "tg l x < Suc K" if "x < 2^w" for x
    using tagc_spec(1)[of l x] tg_le[of l x] l that by simp_all
  have stS: "st (Suc i) = tval (F (ps ! i) (st i))" if "i < length ps" for i
    unfolding st_def by (rule fstate_Suc[OF that])
  have ST: "bk_ok (fst (st i)) (snd (st i)) \<and> size (recs (fst (st i))) = size (recs bk) + i" if "i \<le> length ps" for i
    using that
  proof (induction i)
    case 0 show ?case using ok by (simp add: st_def)
  next
    case (Suc i)
    obtain bk' hp' where e: "st i = (bk', hp')" by (cases "st i")
    have IH: "bk_ok bk' hp'" "size (recs bk') = size (recs bk) + i" using Suc e by simp_all
    have i: "i < length ps" using Suc by simp
    have kx: "fst (ps ! i) < 2^w" using ps i by simp
    note T = tg[OF kx]
    have nx: "st (Suc i) = tval (put (tg l (fst (ps ! i))) (ps ! i) (bk', hp'))"
      using stS[OF i] e by (simp add: F_def T(1))
    note P = put_spec[OF IH(1) T(2), of "ps ! i"]
    have lb: "length bk' = Suc K" using IH(1) by (simp add: bk_ok_def)
    have R: "recs (bk'[tg l (fst (ps ! i)) := ps ! i # bk' ! tg l (fst (ps ! i))]) + mset (bk' ! tg l (fst (ps ! i)))
        = recs bk' + mset (ps ! i # bk' ! tg l (fst (ps ! i)))" by (rule recs_update[OF lb T(2)])
    have "size (recs (fst (st (Suc i)))) = Suc (size (recs bk'))"
      using arg_cong[OF R, of size] unfolding nx P(1) fst_conv by simp
    then show ?case using P(2) IH(2) unfolding nx by simp
  qed
  define body where "body = (\<lambda>i s. doN {
       ASSERT (i < length ps);
       j1 \<leftarrow> SPECc2 ''sub'' (-) (length ps) i;
       j \<leftarrow> SPECc2 ''sub'' (-) j1 1;
       p \<leftarrow> mop_dnth (rev ps) j;
       case p of (key, v) \<Rightarrow> doN {
         t \<leftarrow> wtag TYPE('l) r lt l key;
         wput TYPE('l) t (key, v) s } })"
  have W: "wspread TYPE('l) r lt l (rev ps) s = wfor TYPE('l) 0 (length ps) body s"
    unfolding wspread_def mop_dlen_ret body_def by simp
  define C where "C = (\<lambda>i. cost ''sub'' 1 + (cost ''sub'' 1 + (mop_array_nth_cost + (tag_cost
      + put_cost (size (snd (st i))) (fst (st i) ! tg l (fst (ps ! i)) = [])))))"
  have B: "body i t \<le> SPECT (emb (\<lambda>t'. brel (Suc K) t' (st (Suc i))) (lift_acost (C i)))"
    if i: "i < length ps" and It: "brel (Suc K) t (st i)" for i t
  proof -
    obtain bk' hp' where e: "st i = (bk', hp')" by (cases "st i")
    have okI: "bk_ok bk' hp'" "size (recs bk') = size (recs bk) + i" using ST[of i] i e by simp_all
    obtain key v where pv: "ps ! i = (key, v)" by (cases "ps ! i")
    have kx: "key < 2^w" using ps i pv by (metis fst_conv nth_mem)
    note T = tg[OF kx]
    have nx: "st (Suc i) = tval (put (tg l key) (key, v) (bk', hp'))"
      using stS[OF i] e pv by (simp add: F_def T(1))
    have lb: "length (bk' ! tg l key) \<le> size (recs bk')" by (rule bucket_le_recs[OF T(2)])
    have lenb: "length (bk' ! tg l key) + length (bk' ! tg l key) + 1 < max_snat LENGTH('l)"
    proof -
      have "length (bk' ! tg l key) + length (bk' ! tg l key) + 1 \<le> 2 * (size (recs bk) + length ps)"
        using lb okI(2) i by presburger
      then show ?thesis using rb by (rule le_less_trans)
    qed
    have TS: "wtag TYPE('l) r lt l key \<le> SPECT (emb (\<lambda>v. v = tg l key) (lift_acost tag_cost))"
      using wtag_spec[OF l kx fit(1,2)] T(1) fit(3) by simp
    have PS: "wput TYPE('l) (tg l key) (key, v) t
        \<le> SPECT (emb (\<lambda>s'. brel (Suc K) s' (st (Suc i))) (lift_acost (put_cost (size hp') (bk' ! tg l key = []))))"
      using wput_spec[OF okI(1) T(2) It[unfolded e] _ lenb, of "(key, v)"] fit(3) nx by simp
    have TP: "doN { t' \<leftarrow> wtag TYPE('l) r lt l key; wput TYPE('l) t' (key, v) t }
        \<le> SPECT (emb (\<lambda>s'. brel (Suc K) s' (st (Suc i))) (lift_acost (tag_cost + put_cost (size hp') (bk' ! tg l key = []))))"
      by (rule spec_bind[OF TS]) (use PS in simp)
    have rv: "rev ps ! (length ps - Suc i) = (key, v)" using i pv by (simp add: rev_nth)
    have b: "body i t = doN {
         j1 \<leftarrow> SPECc2 ''sub'' (-) (length ps) i;
         j \<leftarrow> SPECc2 ''sub'' (-) j1 1;
         p \<leftarrow> mop_dnth (rev ps) j;
         case p of (key, v) \<Rightarrow> doN {
           t' \<leftarrow> wtag TYPE('l) r lt l key;
           wput TYPE('l) t' (key, v) t } }"
      unfolding body_def using i by simp
    show ?thesis
      unfolding b C_def e snd_conv fst_conv pv fst_conv
      apply (rule spec_bind[OF specc2_spec], rule spec_bind[OF specc2_spec], rule spec_bind[OF dnth_spec])
      subgoal using i by simp
      subgoal using TP rv by simp
      done
  qed
  have S: "simr (\<lambda>t s. brel (Suc K) t (st (length ps))) Kr (tfoldm F ps (bk, hp)) (wfor TYPE('l) 0 (length ps) body s)"
  proof (rule tfoldm_simr[where I = "\<lambda>i t. brel (Suc K) t (st i)" and C = C])
    show "length ps < max_snat LENGTH('l)" using rb by presburger
    show "brel (Suc K) s (st 0)" using rel by (simp add: st_def)
    show "wfR2 (C i)" for i unfolding C_def by (simp add: wfR2_put_cost wfR2_tag_cost)
    show "body i t \<le> SPECT (emb (\<lambda>t. brel (Suc K) t (st (Suc i))) (lift_acost (C i)))"
      if "i < length ps" "brel (Suc K) t (st i)" for i t using B[OF that] .
    show "for_exit_cost \<le> 1 *m Kr" using Kr_exit by simp
    show "C i + for_it_cost \<le> ttime (F (ps ! i) (fstate F ps (bk, hp) i)) *m Kr" if i: "i < length ps" for i
    proof -
      obtain bk' hp' where e: "st i = (bk', hp')" by (cases "st i")
      have kx: "fst (ps ! i) < 2^w" using ps i by simp
      have eq: "C i + for_it_cost = spr_cost + put_cost (size hp') (bk' ! tg l (fst (ps ! i)) = [])"
        unfolding C_def spr_cost_def e by (simp add: add_ac)
      have a: "spr_cost \<le> ttime (tagn r lt l (fst (ps ! i))) *m Kr"
        using acost_le_trans_nat[OF Kr_spr acost_le_scale[OF tagn_time]] .
      have tt: "ttime (F (ps ! i) (st i))
          = ttime (tagn r lt l (fst (ps ! i))) + ttime (put (tg l (fst (ps ! i))) (ps ! i) (bk', hp'))"
        unfolding F_def e using tg(1)[OF kx] by simp
      show ?thesis unfolding st_def[symmetric] eq tt costmult_add_left
        by (rule acost_add_mono_nat[OF a put_cost_le])
    qed
  qed
  have SP: "spread l ps (bk, hp) = tfoldm F ps (bk, hp)" unfolding F_def by (rule spread_tfoldm)
  have SL: "st (length ps) = tval (tfoldm F ps (bk, hp))" unfolding st_def by (rule fstate_length)
  show ?thesis using S unfolding simr_def SP W SL .
qed


lemma wminrec_simr:
  assumes ne: "ps \<noteq> []" and len: "length ps < max_snat LENGTH('l::len2)"
  shows "simr (=) Kr (min_rec (hd ps) (tl ps)) (wminrec TYPE('l) (rev ps) (length ps - 1) (hd ps))"
proof -
  define f where "f = (\<lambda>p m. if fst p < fst (m :: nat \<times> nat) then p else (m :: nat \<times> nat))"
  have L: "length ps - 1 = length (tl ps)" by simp
  have rv: "rev ps ! (length (tl ps) - i - 1) = tl ps ! i" if "i < length (tl ps)" for i
    using that by (cases ps) (simp_all add: rev_nth Suc_diff_Suc nth_append)
  have S: "simr (\<lambda>t s. t = s \<and> True) Kr (tfoldl 2 f (tl ps) (hd ps)) (wminrec TYPE('l) (rev ps) (length ps - 1) (hd ps))"
    unfolding wminrec_def L
    apply (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True" and B = mr_body])
    subgoal using len by simp
    subgoal by (rule refl)
    subgoal by (rule TrueI)
    subgoal by (simp add: mr_body_def)
    subgoal premises p for i t
      unfolding mop_dnth_def SPECc2_def case_prod_unfold
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      subgoal
        apply (rule emb_leI)
        subgoal using p rv[OF p(1)] by (simp add: f_def)
        unfolding mr_body_def lift_acost_propagate lift_acost_cost
        apply sc_solve by (simp add: one_enat_def)
      subgoal
        apply (rule emb_leI)
        subgoal using p rv[OF p(1)] by (simp add: f_def)
        unfolding mr_body_def lift_acost_propagate lift_acost_cost
        apply sc_solve by (simp add: one_enat_def)
      subgoal by simp
      subgoal using p by simp
      done
    subgoal using acost_le_trans_nat[OF Kr_mr acost_le_scale[of 2 Kr]] by simp
    subgoal using Kr_exit by simp
    done
  show ?thesis using S unfolding min_rec_tfoldl f_def[symmetric] simr_def by simp
qed


text \<open>A popped record and the queue left behind.\<close>

definition prel :: "nat \<Rightarrow> (nat \<times> nat) \<times> wbks \<Rightarrow> (nat \<times> nat) \<times> (nat, nat) rq \<Rightarrow> bool" where
  "prel C res a \<longleftrightarrow> fst res = fst a \<and> brel C (snd res) (snd (snd a))"

lemma occ_heap_ne:
  assumes ok: "bk_ok bk hp" and t: "t < Suc K" and ne: "bk ! t \<noteq> []"
  shows "hp \<noteq> Tree.Leaf"
proof
  assume "hp = Tree.Leaf"
  then have "mset_set (occ bk) = {#}" using ok by (simp add: bk_ok_def)
  then have "occ bk = {}" using occ_finite(1)[of bk] by (simp add: mset_set_empty_iff)
  moreover have "t \<in> occ bk" using t ne by (simp add: occ_def)
  ultimately show False by simp
qed

lemma wtake0_spec:
  assumes ok: "bk_ok bk hp" and ne: "bk ! 0 \<noteq> []" and rel: "brel (Suc K) s (bk, hp)"
    and cap: "2 * Suc K < max_snat LENGTH('l::len2)"
  shows "wtake0 TYPE('l) s
    \<le> SPECT (emb (\<lambda>res. prel (Suc K) res (tval (take0 (l, bk, hp)))) (lift_acost (take_cost (size hp) (tl (bk ! 0) = []))))"
proof -
  obtain bks hk hv hn where s: "s = (bks, hk, hv, hn)" by (cases s) auto
  have lb: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  have H: "hrel (Suc K) (hk, hv, hn) hp" and B: "bks = map (Some \<circ> rev) bk" using rel by (simp_all add: s brel_def)
  have R: "length hk = Suc K" "length hv = Suc K" "hn \<le> Suc K" using H by (simp_all add: hrel_def)
  have hn: "hn = size hp" by (rule hrel_size[OF H])
  have bt: "bks ! 0 = Some (rev (bk ! 0))" "0 < length bks" using B lb by simp_all
  have hp: "heap hp" using ok by (simp add: bk_ok_def)
  have hne: "hp \<noteq> Tree.Leaf" by (rule occ_heap_ne[OF ok _ ne]) simp
  have pos: "0 < hn" using hne hn by (cases hp) auto
  have V: "tval (take0 (l, bk, hp))
      = (hd (bk ! 0), (l, bk[0 := tl (bk ! 0)], if tl (bk ! 0) = [] then del_min hp else hp))"
    by (simp add: take0_def hdel_def)
  have pp: "wheap_pop TYPE('l) hk hv hn \<le> SPECT (emb (\<lambda>(ks', vs', n', k, v). length ks' = length hk
      \<and> length vs' = length hk \<and> n' = hn - 1 \<and> hlist ks' vs' n' = pop (hlist hk hv hn)
      \<and> (k, v) = hlist hk hv hn ! 0) (lift_acost (pop_cost hn)))"
    using wheap_pop_spec_le[where 'l = 'l, of hv hk hn hn] R cap pos by simp
  show ?thesis
    unfolding wtake0_def s prod.case mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def
      mop_dlen_def mop_dlast_def mop_dpop_def SPECc2_def
    apply (simp only: bt(1) option.sel nres_acost_bind_assoc bind_consume_return prod.case)
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises q
    proof -
      have e0: "length (tl (bk ! 0)) = 0" using q by (simp add: butlast_rev)
      have e: "tl (bk ! 0) = []" using e0 by (simp only: length_0_conv)
      show ?thesis
        apply (rule gwp_use_spec[OF pp])
        subgoal for y
          apply (cases y)
          apply (simp only: prod.case)
          apply (refine_vcg \<open>-\<close>)
          subgoal premises q2
            apply (rule emb_leI)
            subgoal using q q2 e B R hrel_pop[OF H hne hp, of "fst y" "fst (snd y)" "fst (snd (snd y))"]
              by (clarsimp simp: V prel_def brel_def map_update butlast_rev last_rev)
            unfolding take_cost_def take_base_def using e hn
            apply (simp add: lift_acost_propagate lift_acost_cost lift_acost_zero)
            apply sc_solve
            by (simp add: sym_cost_simps lift_acost_zero)
          done
        done
    qed
    subgoal premises q
    proof -
      have t0: "length (tl (bk ! 0)) \<noteq> 0" using q by (simp add: butlast_rev)
      have tne: "tl (bk ! 0) \<noteq> []" using t0 by (simp only: length_0_conv not_False_eq_True)
      show ?thesis
      apply (rule emb_leI)
      subgoal using q B H tne by (clarsimp simp: V prel_def brel_def map_update butlast_rev last_rev)
      unfolding take_cost_def take_base_def using q tne
      apply (simp add: lift_acost_propagate lift_acost_cost lift_acost_zero butlast_rev)
      apply sc_solve
      by (simp add: sym_cost_simps)
    qed
    using bt ne by simp_all
qed

lemma take_cost_le: "take_cost (size hp) (tl (bk ! 0) = []) \<le> ttime (take0 (l, bk, hp)) *m Kr"
proof -
  have tt: "ttime (take0 (l, bk, hp))
      = 4 + (if tl (bk ! 0) = [] then max (T_del_min hp) (2 * Discrete.log (size hp + 1) + 2) else 0)"
    by (simp add: take0_def hdel_def)
  have b: "take_base \<le> 4 *m Kr" using acost_le_trans_nat[OF Kr_take acost_le_scale[of 4 Kr]] by simp
  have h: "(if tl (bk ! 0) = [] then pop_cost (size hp) else 0)
      \<le> (if tl (bk ! 0) = [] then max (T_del_min hp) (2 * Discrete.log (size hp + 1) + 2) else 0) *m Kr"
  proof (cases "tl (bk ! 0) = []")
    case True
    have lg: "Discrete.log (size hp) + 1 \<le> 2 * Discrete.log (size hp + 1) + 2"
      using Discrete.log_le_iff[of "size hp" "size hp + 1"] by linarith
    have "pop_cost (size hp) \<le> (Discrete.log (size hp) + 1) *m pop_cost 0" by (rule pop_cost_scale)
    also have "\<dots> \<le> (Discrete.log (size hp) + 1) *m Kr" by (rule costmult_mono_right[OF Kr_pop])
    also have "\<dots> \<le> max (T_del_min hp) (2 * Discrete.log (size hp + 1) + 2) *m Kr"
      by (rule costmult_mono_left) (rule max.coboundedI2[OF lg])
    finally show ?thesis using True by simp
  next
    case False then show ?thesis by (simp add: acost_le_refl)
  qed
  show ?thesis unfolding take_cost_def tt costmult_add_left by (rule acost_add_mono_nat[OF b h])
qed

lemma wtake0_simr:
  assumes ok: "bk_ok bk hp" and ne: "bk ! 0 \<noteq> []" and rel: "brel (Suc K) s (bk, hp)"
    and cap: "2 * Suc K < max_snat LENGTH('l::len2)"
  shows "simr (prel (Suc K)) Kr (take0 (l, bk, hp)) (wtake0 TYPE('l) s)"
  unfolding simr_def using wtake0_spec[OF ok ne rel cap] take_cost_le by (rule spec_weaken)


lemma wpop_simr:
  assumes inv: "rq_inv (l, bk, hp)" and ne: "recs bk \<noteq> {#}" and rel: "brel (Suc K) s (bk, hp)"
    and fit: "w < LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)" "2 * Suc K < max_snat LENGTH('l)"
    and rb: "2 * size (recs bk) < max_snat LENGTH('l)"
  shows "simr (prel (Suc K)) Kr (rq_pop (l, bk, hp)) (wpop TYPE('l) r lt s)"
proof -
  obtain bks hk hv hn where s: "s = (bks, hk, hv, hn)" by (cases s) auto
  have ok: "bk_ok bk hp" and l: "l < 2^w"
    and bkt: "\<forall>t<Suc K. \<forall>q\<in>set (bk ! t). fst q < 2^w \<and> l \<le> fst q \<and> tg l (fst q) = t"
    using inv by (simp_all add: rq_inv_def)
  have len: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  have H: "hrel (Suc K) (hk, hv, hn) hp" and B: "bks = map (Some \<circ> rev) bk" using rel by (simp_all add: s brel_def)
  have R: "length hk = Suc K" "length hv = Suc K" "hn \<le> Suc K" using H by (simp_all add: hrel_def)
  have hn: "hn = size hp" by (rule hrel_size[OF H])
  have hh: "heap hp" using ok by (simp add: bk_ok_def)
  obtain p0 where p0: "p0 \<in># recs bk" using ne by (meson multiset_nonemptyE)
  have occne: "occ bk \<noteq> {}" using inv_recs(3,4)[OF inv p0] by (auto simp: occ_def)
  have fin: "finite (occ bk)" by (rule occ_finite)
  define t0 where "t0 = Min (occ bk)"
  have t0occ: "t0 \<in> occ bk" unfolding t0_def by (rule Min_in[OF fin occne])
  have gm: "get_min hp = t0" using heap_min(2)[OF ok occne] t0_def by simp
  have hne: "hp \<noteq> Tree.Leaf" using heap_min(1)[OF ok occne] by simp
  have t0K: "t0 < Suc K" and bt0: "bk ! t0 \<noteq> []" using t0occ by (simp_all add: occ_def)
  have pos: "0 < hn" using hne hn by (cases hp) auto
  have root: "hv ! 0 = t0"
    using hrel_root[OF H hne hh] hlist_nth[of 0 hn hk hv] pos R gm by simp
  show ?thesis
  proof (cases "t0 = 0")
    case True
    have tt: "ttime (rq_pop (l, bk, hp)) = 2 + ttime (take0 (l, bk, hp))"
      and vv: "tval (rq_pop (l, bk, hp)) = tval (take0 (l, bk, hp))"
      unfolding rq_pop_def using gm True by simp_all
    have WT: "wtake0 TYPE('l) s \<le> SPECT (emb (\<lambda>res. prel (Suc K) res (tval (take0 (l, bk, hp))))
        (lift_acost (ttime (take0 (l, bk, hp)) *m Kr)))"
      using wtake0_simr[OF ok _ rel fit(3)] bt0 True unfolding simr_def by simp
    have B1: "wpop TYPE('l) r lt s \<le> SPECT (emb (\<lambda>res. prel (Suc K) res (tval (take0 (l, bk, hp))))
        (lift_acost (popf0 + ttime (take0 (l, bk, hp)) *m Kr)))"
      unfolding wpop_def s prod.case mop_array_nth_def mop_list_get_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      subgoal
        apply (rule gwp_use_spec[OF WT[unfolded s]])
        apply (rule emb_leI)
        subgoal by simp
        unfolding popf0_def lift_acost_propagate lift_acost_cost
        apply sc_solve
        by (simp add: sym_cost_simps)
      subgoal using root True by simp
      subgoal using R by simp
      done
    have C: "popf0 + ttime (take0 (l, bk, hp)) *m Kr \<le> (2 + ttime (take0 (l, bk, hp))) *m Kr"
      unfolding costmult_add_left
      by (rule acost_add_mono_nat[OF acost_le_trans_nat[OF Kr_popf0 acost_le_scale] acost_le_refl]) simp
    show ?thesis unfolding simr_def vv tt using B1 C by (rule spec_weaken)
  next
    case False
    let ?b = "bk ! t0"
    define m where "m = tval (min_rec (hd ?b) (tl ?b))"
    define x where "x = fst m"
    have mr0: "m \<in> set (hd ?b # tl ?b) \<and> (\<forall>y\<in>set (hd ?b # tl ?b). fst m \<le> fst y)"
      unfolding m_def using min_rec_spec by blast
    have ht: "hd ?b # tl ?b = ?b" using bt0 by simp
    have mr: "m \<in> set ?b" "\<forall>y\<in>set ?b. fst m \<le> fst y" using mr0 unfolding ht by simp_all
    have xb: "x < 2^w" "l \<le> x" "tg l x = t0" using bkt t0K mr(1) unfolding x_def by auto
    define bk1 where "bk1 = bk[t0 := []]"
    define hp1 where "hp1 = del_min hp"
    have o1: "occ bk1 = occ bk - {t0}" unfolding bk1_def using len t0K by (auto simp: occ_def nth_list_update)
    have ok1: "bk_ok bk1 hp1"
    proof -
      have mt: "mset_tree hp = mset_set (occ bk)" and lt': "ltree hp" using ok by (simp_all add: bk_ok_def)
      have "mset_tree hp1 = mset_set (occ bk) - {#t0#}" unfolding hp1_def using mset_del_min[of hp] gm mt by simp
      also have "\<dots> = mset_set (occ bk - {t0})" using mset_set_Diff[OF fin, of "{t0}"] t0occ by simp
      finally have m1: "mset_tree hp1 = mset_set (occ bk1)" using o1 by simp
      have l1: "length bk1 = Suc K" by (simp add: bk1_def len)
      have h1: "ltree hp1" "heap hp1" by (simp_all add: hp1_def ltree_del_min[OF lt'] heap_del_min[OF hh])
      show ?thesis unfolding bk_ok_def using m1 l1 h1 by blast
    qed
    have kb: "\<forall>q\<in>set ?b. fst q < 2^w" using bkt t0K by blast
    define s2 where "s2 = tval (spread x ?b (bk1, hp1))"
    have ok2: "bk_ok (fst s2) (snd s2)" using spread_spec(1)[OF ok1 xb(1) kb] unfolding s2_def .
    have m2: "\<forall>u<Suc K. mset (fst s2 ! u) = mset (bk1 ! u) + filter_mset (\<lambda>q. tg x (fst q) = u) (mset ?b)"
      using spread_spec(2)[OF ok1 xb(1) kb] unfolding s2_def .
    have z2: "fst s2 ! 0 \<noteq> []"
    proof -
      have tx: "tg x x = 0" using tg_zero[OF xb(1) xb(1)] by simp
      have "m \<in># filter_mset (\<lambda>q. tg x (fst q) = 0) (mset ?b)" using mr(1) tx unfolding x_def by simp
      then have "m \<in># mset (fst s2 ! 0)" using m2 by simp
      then show ?thesis by auto
    qed
    have r1: "recs bk1 + mset ?b = recs bk" using recs_update[OF len t0K, of "[]"] unfolding bk1_def by simp
    have sz: "size (recs bk1) + length ?b = size (recs bk)" using arg_cong[OF r1, of size] by simp
    have lb: "length ?b < max_snat LENGTH('l)" using sz rb by presburger
    have vv: "tval (rq_pop (l, bk, hp)) = tval (take0 (x, fst s2, snd s2))"
      unfolding rq_pop_def using gm False by (simp add: x_def m_def bk1_def hp1_def s2_def)
    have tt: "ttime (rq_pop (l, bk, hp)) = 6 + ttime (min_rec (hd ?b) (tl ?b))
        + max (T_del_min hp) (2 * Discrete.log (size hp + 1) + 2)
        + ttime (spread x ?b (bk1, hp1)) + ttime (take0 (x, fst s2, snd s2))"
      unfolding rq_pop_def using gm False by (simp add: x_def m_def bk1_def hp1_def s2_def hdel_def)
    have bt: "bks ! t0 = Some (rev ?b)" "t0 < length bks" using B len t0K by simp_all
    obtain mv where mx: "m = (x, mv)" by (cases m) (simp add: x_def)
    let ?Tm = "ttime (min_rec (hd ?b) (tl ?b))" and ?Ts = "ttime (spread x ?b (bk1, hp1))"
      and ?Tt = "ttime (take0 (x, fst s2, snd s2))"
    have WM: "wminrec TYPE('l) (rev ?b) (n - 1) m0 \<le> SPECT (emb (\<lambda>y. y = m) (lift_acost (?Tm *m Kr)))"
      if "m0 = last (rev ?b)" "n = length (rev ?b)" for n m0
      using wminrec_simr[OF bt0 lb] that unfolding simr_def m_def by (simp add: last_rev)
    have PP: "wheap_pop TYPE('l) hk hv hn \<le> SPECT (emb (\<lambda>(ks', vs', n', k, v). length ks' = length hk
        \<and> length vs' = length hk \<and> n' = hn - 1 \<and> hlist ks' vs' n' = pop (hlist hk hv hn)
        \<and> (k, v) = hlist hk hv hn ! 0) (lift_acost (pop_cost hn)))"
      using wheap_pop_spec_le[where 'l = 'l, of hv hk hn hn] R fit(3) pos by simp
    have WS: "wspread TYPE('l) r lt x (rev ?b) s1
        \<le> SPECT (emb (\<lambda>s'. brel (Suc K) s' s2) (lift_acost (?Ts *m Kr)))"
      if "brel (Suc K) s1 (bk1, hp1)" for s1
    proof -
      have rb1: "2 * (size (recs bk1) + length ?b) < max_snat LENGTH('l)" using sz rb by simp
      show ?thesis using wspread_simr[OF ok1 xb(1) kb that fit rb1] unfolding simr_def s2_def .
    qed
    have WT: "wtake0 TYPE('l) s3 \<le> SPECT (emb (\<lambda>res. prel (Suc K) res (tval (take0 (x, fst s2, snd s2))))
        (lift_acost (?Tt *m Kr)))"
      if "brel (Suc K) s3 s2" for s3
      using wtake0_simr[OF ok2 z2 _ fit(3), of s3 x] that unfolding simr_def by simp
    have B2: "wpop TYPE('l) r lt s \<le> SPECT (emb (\<lambda>res. prel (Suc K) res (tval (rq_pop (l, bk, hp))))
        (lift_acost (popf1 + ?Tm *m Kr + pop_cost hn + ?Ts *m Kr + ?Tt *m Kr)))"
      unfolding wpop_def s prod.case mop_array_nth_def mop_list_get_def SPECc2_def mop_oarray_extract_def
        mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def mop_dlen_def mop_dlast_def mop_dempty_def
      apply (simp only: root bt(1) option.sel nres_acost_bind_assoc bind_consume_return prod.case)
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      subgoal using False by simp
      subgoal premises q for m0 n
        apply (rule gwp_use_spec[OF WM[OF q(5) q(6)]])
        subgoal premises q2 for y
          unfolding q2 mx prod.case
          apply (refine_vcg \<open>-\<close>)
          subgoal premises q3 for z0
            apply (rule gwp_use_spec[OF PP])
            subgoal premises q4 for hq
              apply (cases hq)
              apply (simp only: prod.case)
              subgoal premises q5 for ks' vs' n' k v
              proof -
                have P: "length ks' = length hk" "length vs' = length hk" "n' = hn - 1"
                    "hlist ks' vs' n' = pop (hlist hk hv hn)"
                  using q4 unfolding q5 by auto
                have H1: "hrel (Suc K) (ks', vs', n') hp1" unfolding hp1_def using hrel_pop[OF H hne hh] P R by simp
                have z0: "z0 = []" using q3 by simp
                have B1': "brel (Suc K) (bks[t0 := None, t0 := Some z0], ks', vs', n') (bk1, hp1)"
                  unfolding brel_def prod.case using B z0 H1 by (simp add: bk1_def map_update)
                show ?thesis
                  apply (rule gwp_bindT_I)
                  apply (rule gwp_use_spec[OF WS[OF B1']])
                  subgoal premises q6 for s3
                    apply (rule gwp_use_spec[OF WT[OF q6]])
                    apply (rule emb_leI)
                    subgoal using vv by simp
                    unfolding popf1_def lift_acost_propagate lift_acost_cost
                    apply sc_solve
                    by (simp add: sym_cost_simps lift_acost_zero)
                  done
              qed
              done
            done
          subgoal using bt by simp
          done
        done
      subgoal using bt0 by simp
      subgoal using bt0 by simp
      subgoal using bt by simp
      subgoal using R by simp
      done
    have D: "pop_cost hn \<le> max (T_del_min hp) (2 * Discrete.log (size hp + 1) + 2) *m Kr"
    proof -
      have lg: "Discrete.log (size hp) + 1 \<le> 2 * Discrete.log (size hp + 1) + 2"
        using Discrete.log_le_iff[of "size hp" "size hp + 1"] by linarith
      have "pop_cost hn \<le> (Discrete.log (size hp) + 1) *m pop_cost 0" unfolding hn by (rule pop_cost_scale)
      also have "\<dots> \<le> (Discrete.log (size hp) + 1) *m Kr" by (rule costmult_mono_right[OF Kr_pop])
      also have "\<dots> \<le> max (T_del_min hp) (2 * Discrete.log (size hp + 1) + 2) *m Kr"
        by (rule costmult_mono_left) (rule max.coboundedI2[OF lg])
      finally show ?thesis .
    qed
    have P6: "popf1 \<le> 6 *m Kr" using acost_le_trans_nat[OF Kr_popf1 acost_le_scale[of 6 Kr]] by simp
    have C2: "popf1 + ?Tm *m Kr + pop_cost hn + ?Ts *m Kr + ?Tt *m Kr \<le> ttime (rq_pop (l, bk, hp)) *m Kr"
      unfolding tt costmult_add_left by (intro acost_add_mono_nat P6 D acost_le_refl)
    show ?thesis unfolding simr_def using B2 C2 by (rule spec_weaken)
  qed
qed


lemma wpush_simr:
  assumes inv: "rq_inv (l, bk, hp)" and p: "fst p < 2^w" and rel: "brel (Suc K) s (bk, hp)"
    and fit: "w < LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)" "2 * Suc K < max_snat LENGTH('l)"
    and rb: "2 * Suc (size (recs bk)) < max_snat LENGTH('l)"
  shows "simr (\<lambda>s' q. brel (Suc K) s' (snd q)) Kr (rq_push p (l, bk, hp)) (wpush TYPE('l) r lt l p s)"
proof -
  have ok: "bk_ok bk hp" and l: "l < 2^w" using inv by (simp_all add: rq_inv_def)
  obtain key v where pv: "p = (key, v)" by (cases p)
  have kx: "key < 2^w" using p pv by simp
  have T: "tval (tagn r lt l key) = tg l key" "tg l key < Suc K"
    using tagc_spec(1)[of l key] tg_le[of l key] l kx by simp_all
  have lb: "length (bk ! tg l key) \<le> size (recs bk)" by (rule bucket_le_recs[OF T(2)])
  have lenb: "length (bk ! tg l key) + length (bk ! tg l key) + 1 < max_snat LENGTH('l)" using lb rb by presburger
  have TS: "wtag TYPE('l) r lt l key \<le> SPECT (emb (\<lambda>v. v = tg l key) (lift_acost tag_cost))"
    using wtag_spec[OF l kx fit(1,2)] T(1) fit(3) by simp
  have PS: "wput TYPE('l) (tg l key) (key, v) s
      \<le> SPECT (emb (\<lambda>s'. brel (Suc K) s' (tval (put (tg l key) (key, v) (bk, hp))))
          (lift_acost (put_cost (size hp) (bk ! tg l key = []))))"
    by (rule wput_spec[OF ok T(2) rel fit(3) lenb])
  have W: "wpush TYPE('l) r lt l p s
      \<le> SPECT (emb (\<lambda>s'. brel (Suc K) s' (tval (put (tg l key) (key, v) (bk, hp))))
          (lift_acost (tag_cost + put_cost (size hp) (bk ! tg l key = []))))"
    unfolding wpush_def pv prod.case by (rule spec_bind[OF TS]) (use PS in simp)
  have V: "snd (tval (rq_push p (l, bk, hp))) = tval (put (tg l key) (key, v) (bk, hp))"
    unfolding rq_push_def pv by (simp add: T(1))
  have tt: "ttime (rq_push p (l, bk, hp)) = ttime (tagn r lt l key) + ttime (put (tg l key) (key, v) (bk, hp))"
    unfolding rq_push_def pv by (simp add: T(1))
  have C: "tag_cost + put_cost (size hp) (bk ! tg l key = []) \<le> ttime (rq_push p (l, bk, hp)) *m Kr"
    unfolding tt costmult_add_left
    by (rule acost_add_mono_nat[OF acost_le_trans_nat[OF Kr_tag acost_le_scale[OF tagn_time]] put_cost_le])
  show ?thesis unfolding simr_def V using W C by (rule spec_weaken)
qed


end

definition init_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "init_cost c = cost'_narray_new c + (c *m (cost'_narray_new 0 + mop_array_upd_cost + for_it_cost) + for_exit_cost)
     + cost'_narray_new c + cost'_narray_new c"

lemma repl_upd: "i < c \<Longrightarrow> (replicate i a @ replicate (c - i) b)[i := a] = replicate (Suc i) a @ replicate (c - Suc i) b"
proof -
  assume i: "i < c"
  have e: "c - i = Suc (c - Suc i)" using Suc_diff_Suc[OF i] by simp
  show ?thesis unfolding e by (simp add: list_update_append replicate_app_Cons_same)
qed

lemma wqinit_spec:
  assumes c: "c < max_snat LENGTH('l::len2)"
  shows "wqinit TYPE('l) c \<le> SPECT (emb (\<lambda>s. brel c s (replicate c [], Tree.Leaf)) (lift_acost (init_cost c)))"
proof -
  define body where "body = (\<lambda>i bks. doN {
       z \<leftarrow> mop_dempty (wpair_assn TYPE('l)) TYPE('l);
       mop_oarray_upd bks i z })"
  define I where "I = (\<lambda>i (bks :: (nat \<times> nat) list option list). bks = replicate i (Some []) @ replicate (c - i) None)"
  have L: "wfor TYPE('l) 0 c body (replicate c None)
      \<le> SPECT (emb (I c) (lift_acost (sum_list (map (\<lambda>i. (cost'_narray_new 0 + mop_array_upd_cost) + for_it_cost) [0..<c])
          + for_exit_cost)))"
  proof (rule wfor_rule)
    show "0 \<le> c" "c < max_snat LENGTH('l)" using c by simp_all
    show "I 0 (replicate c None)" by (simp add: I_def)
    show "wfR2 (cost'_narray_new 0 + mop_array_upd_cost)" for i :: nat by simp
  next
    fix i bks assume i: "0 \<le> i" "i < c" and inv: "I i bks"
    have b: "bks = replicate i (Some []) @ replicate (c - i) None" using inv by (simp add: I_def)
    show "body i bks \<le> SPECT (emb (I (Suc i)) (lift_acost (cost'_narray_new 0 + mop_array_upd_cost)))"
      unfolding body_def mop_dempty_def mop_oarray_upd_def mop_eo_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      subgoal
        apply (rule emb_leI)
        subgoal using i b by (simp add: I_def repl_upd[OF i(2)])
        apply (simp add: lift_acost_propagate lift_acost_cost)
        apply sc_solve
        by (simp add: sym_cost_simps)
      subgoal using i b by (simp add: nth_append)
      done
  qed
  have L': "wfor TYPE('l) 0 c body (replicate c None)
      \<le> SPECT (emb (I c) (lift_acost (c *m (cost'_narray_new 0 + mop_array_upd_cost + for_it_cost) + for_exit_cost)))"
    using L by (simp add: sum_list_const_acost)
  show ?thesis
    unfolding wqinit_def mop_oarray_new_def mop_olist_new_def mop_array_new_def mop_list_init_def
      body_def[symmetric]
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal
      apply (rule gwp_use_spec[OF L'])
      subgoal premises q for bks
        apply (refine_vcg \<open>-\<close>)
        apply (rule emb_leI)
        subgoal using q by (simp add: I_def brel_def hrel_def hlist_def heap_ok_def)
        unfolding init_cost_def lift_acost_propagate lift_acost_cost
        apply sc_solve
        apply (simp add: sym_cost_simps)
        by (simp_all add: Autoref_Tagging.PROTECT_def)
      done
    subgoal by (simp add: Autoref_Tagging.PROTECT_def)
    done
qed

lemma init_cost_le: "init_cost c \<le> (c + 1) *m Kr"
proof -
  have "init_cost c \<le> c *m init_it + init_fix"
    unfolding init_cost_def init_it_def init_fix_def for_it_cost_def for_exit_cost_def
    by (auto simp: less_eq_acost_def costmult_def cost_def plus_acost_alt zero_acost_def algebra_simps)
  also have "\<dots> \<le> (1 * c + 1) *m Kr"
    by (rule linear_cost) (use Kr_init_it Kr_init_fix in simp_all)
  finally show ?thesis by simp
qed

context nat_keys
begin

end

end
