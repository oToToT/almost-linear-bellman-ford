section \<open>Array helpers for assembling a cover\<close>
theory Split_Arrays
  imports Build_Rows Credits
begin

text \<open>
  The split keeps its sets as mark arrays and its pieces as arrays of exactly their length.
  These loops mark the vertices of a prefix, sum their masses, copy a prefix, and filter a list
  by the mark of each vertex in two passes, counting before allocating the result.
\<close>

lemma nth_in_take: "i < k \<Longrightarrow> i < length xs \<Longrightarrow> xs ! i \<in> set (take k xs)"
  using nth_mem[of i "take k xs"] by simp

definition mark_prefix where
  "mark_prefix xs k arr (v::nat) = for_loop 0 k (\<lambda>i a. doN {
     x \<leftarrow> mop_array_nth xs i;
     mop_array_upd a x v
   }) arr"

abbreviation "mark_charge \<equiv> mop_array_nth_cost + mop_array_upd_cost"

lemma mark_prefix_correct:
  assumes k: "k \<le> length xs" "k < max_snat 64" and inb: "\<forall>x\<in>set (take k xs). x < length arr"
  shows "mark_prefix xs k arr v \<le> SPECT (emb (\<lambda>a. a = fold (\<lambda>x a. a[x := v]) (take k xs) arr)
    (lift_acost (row_loop_cost k mark_charge)))"
proof -
  let ?I = "\<lambda>i a. a = fold (\<lambda>x a. a[x := v]) (take i xs) arr"
  have len: "length (fold (\<lambda>x a. a[x := v]) ys arr) = length arr" for ys
    by (induction ys arbitrary: arr) simp_all
  show ?thesis unfolding mark_prefix_def
  proof (rule row_loop_rule[OF k(2), where I="?I"])
    fix i a assume i: "i < k" and a: "?I i a"
    have x: "xs ! i < length a" using inb nth_in_take[of i k xs] i k(1) a len by auto
    show "doN { x \<leftarrow> mop_array_nth xs i; mop_array_upd a x v } \<le> SPECT (emb (?I (Suc i)) (lift_acost mark_charge))"
      unfolding mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using i k x a by (simp_all add: take_Suc_conv_app_nth emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed simp_all
qed

definition volume_prefix where
  "volume_prefix xs k mass = for_loop 0 k (\<lambda>i acc. doN {
     x \<leftarrow> mop_array_nth xs i;
     w \<leftarrow> mop_array_nth mass x;
     ASSERT (acc + w < max_snat 64);
     SPECc2 ''add'' (+) acc w
   }) (0::nat)"

abbreviation "volume_charge \<equiv> mop_array_nth_cost + mop_array_nth_cost + Abstract_Cost.cost ''add'' (1::nat)"

lemma volume_prefix_correct:
  assumes k: "k \<le> length xs" "k < max_snat 64" and inb: "\<forall>x\<in>set (take k xs). x < length mass"
    and fit: "sum_list (map (\<lambda>x. mass ! x) (take k xs)) < max_snat 64"
  shows "volume_prefix xs k mass \<le> SPECT (emb (\<lambda>w. w = sum_list (map (\<lambda>x. mass ! x) (take k xs)))
    (lift_acost (row_loop_cost k volume_charge)))"
proof -
  let ?I = "\<lambda>i w. w = sum_list (map (\<lambda>x. mass ! x) (take i xs))"
  show ?thesis unfolding volume_prefix_def
  proof (rule row_loop_rule[OF k(2), where I="?I"])
    fix i w assume i: "i < k" and w: "?I i w"
    have x: "xs ! i < length mass" using inb nth_in_take[of i k xs] i k(1) by auto
    have le: "sum_list (map (\<lambda>x. mass ! x) (take (Suc i) xs)) \<le> sum_list (map (\<lambda>x. mass ! x) (take k xs))"
    proof -
      obtain ys where "take k xs = take (Suc i) xs @ ys"
        using i by (metis Suc_leI append_take_drop_id min.absorb1 take_take)
      then show ?thesis by simp
    qed
    have s: "sum_list (map (\<lambda>x. mass ! x) (take (Suc i) xs)) = w + mass ! (xs ! i)"
      using i k(1) w by (simp add: take_Suc_conv_app_nth)
    show "doN { x \<leftarrow> mop_array_nth xs i; w' \<leftarrow> mop_array_nth mass x; ASSERT (w + w' < max_snat 64);
        SPECc2 ''add'' (+) w w' } \<le> SPECT (emb (?I (Suc i)) (lift_acost volume_charge))"
      unfolding mop_array_nth_def mop_list_get_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using i k x le s fit by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed simp_all
qed

definition copy_prefix where
  "copy_prefix xs k = doN {
     out \<leftarrow> mop_array_new vid_assn 0 k;
     for_loop 0 k (\<lambda>i buf. doN { x \<leftarrow> mop_array_nth xs i; mop_array_upd buf i x }) out
   }"

lemma copy_prefix_correct:
  assumes k: "k \<le> length xs" "k < max_snat 64"
  shows "copy_prefix xs k \<le> SPECT (emb (\<lambda>ys. ys = take k xs)
    (lift_acost (cost'_narray_new k + row_loop_cost k mark_charge)))"
proof -
  let ?I = "\<lambda>i ys. length ys = k \<and> take i ys = take i xs"
  have loop: "for_loop 0 k (\<lambda>i buf. doN { x \<leftarrow> mop_array_nth xs i; mop_array_upd buf i x }) (replicate k 0)
      \<le> SPECT (emb (?I k) (lift_acost (row_loop_cost k mark_charge)))"
  proof (rule row_loop_rule[OF k(2), where I="?I"])
    fix i ys assume i: "i < k" and ys: "?I i ys"
    have t: "take (Suc i) (ys[i := xs ! i]) = take (Suc i) xs"
      using i k ys by (simp add: take_Suc_conv_app_nth list_update_append min_def)
    show "doN { x \<leftarrow> mop_array_nth xs i; mop_array_upd ys i x } \<le> SPECT (emb (?I (Suc i)) (lift_acost mark_charge))"
      unfolding mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using i k ys t by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed simp_all
  show ?thesis unfolding copy_prefix_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF loop])
    using k by (auto simp: emb'_def lift_acost_propagate add_ac)
qed

text \<open>Filtering by a mark: \<open>keep_ne\<close> keeps the vertices whose mark differs from \<open>a\<close>, and
  \<open>keep_in\<close> those whose mark is \<open>a\<close> or \<open>b\<close>.\<close>

definition mark_test where
  "mark_test arr a b (inside::bool) x = doN {
     m \<leftarrow> mop_array_nth arr x;
     ea \<leftarrow> SPECc2 ''icmp_eq'' (=) m a;
     eb \<leftarrow> SPECc2 ''icmp_eq'' (=) m b;
     hit \<leftarrow> SPECc2 ''or'' (\<or>) ea eb;
     MIf inside (RETURN hit) (MIf hit (RETURN False) (RETURN True))
   }"

abbreviation "test_charge \<equiv> mop_array_nth_cost + Abstract_Cost.cost ''icmp_eq'' (2::nat) + Abstract_Cost.cost ''or'' 1
  + Abstract_Cost.cost ''if'' 2"

abbreviation "keep_of arr a b inside x \<equiv> (if inside then arr ! x = a \<or> arr ! x = b else \<not> (arr ! x = a \<or> arr ! x = b))"

lemma mark_test_correct:
  assumes "x < length arr"
  shows "mark_test arr a b inside x \<le> SPECT (emb (\<lambda>r. r = keep_of arr a b inside x) (lift_acost test_charge))"
  unfolding mark_test_def mop_array_nth_def mop_list_get_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule emb_leI, (simp; fail), (simp add: lift_acost_propagate lift_acost_cost, sc_solve, simp add: one_enat_def))+
  using assms by simp

definition filter_marked where
  "filter_marked xs k arr a b inside = doN {
     cnt \<leftarrow> for_loop 0 k (\<lambda>i c. doN {
       x \<leftarrow> mop_array_nth xs i;
       keep \<leftarrow> mark_test arr a b inside x;
       MIf keep (doN { ASSERT (c + 1 < max_snat 64); SPECc2 ''add'' (+) c 1 }) (RETURN c)
     }) (0::nat);
     out \<leftarrow> mop_array_new vid_assn 0 cnt;
     (out,_) \<leftarrow> for_loop 0 k (\<lambda>i (buf,j). doN {
       x \<leftarrow> mop_array_nth xs i;
       keep \<leftarrow> mark_test arr a b inside x;
       MIf keep (doN {
         buf \<leftarrow> mop_array_upd buf j x;
         ASSERT (j + 1 < max_snat 64);
         j \<leftarrow> SPECc2 ''add'' (+) j 1;
         RETURN (buf,j)
       }) (RETURN (buf,j))
     }) (out,0::nat);
     RETURN (cnt,out)
   }"

abbreviation "filter_charge \<equiv> mop_array_nth_cost + test_charge + mop_array_upd_cost + Abstract_Cost.cost ''add'' (1::nat)
  + Abstract_Cost.cost ''if'' 1"

definition filter_cost where
  "filter_cost k c = row_loop_cost k filter_charge + cost'_narray_new c + row_loop_cost k filter_charge"

lemma filter_marked_correct:
  fixes a b :: nat and inside :: bool
  assumes k: "k \<le> length xs" "k < max_snat 64" and inb: "\<forall>x\<in>set (take k xs). x < length arr"
  defines "ys \<equiv> filter (keep_of arr a b inside) (take k xs)"
  shows "filter_marked xs k arr a b inside \<le> SPECT (emb (\<lambda>r. r = (length ys, ys))
    (lift_acost (filter_cost k (length ys))))"
proof -
  let ?f = "keep_of arr a b inside"
  have xi: "xs ! i < length arr" if "i < k" for i using inb nth_in_take[of i k xs] that k(1) by auto
  have test: "mark_test arr a b inside (xs ! i) \<le> SPECT (emb (\<lambda>r. r = ?f (xs ! i)) (lift_acost test_charge))"
    if "i < k" for i by (rule mark_test_correct[OF xi[OF that]])
  have ylen: "length (filter ?f (take i xs)) \<le> i" for i
    by (rule order.trans[OF length_filter_le]) simp
  let ?I = "\<lambda>i c. c = length (filter ?f (take i xs))"
  have count: "for_loop 0 k (\<lambda>i c. doN {
       x \<leftarrow> mop_array_nth xs i; keep \<leftarrow> mark_test arr a b inside x;
       MIf keep (doN { ASSERT (c + 1 < max_snat 64); SPECc2 ''add'' (+) c 1 }) (RETURN c) }) 0
     \<le> SPECT (emb (?I k) (lift_acost (row_loop_cost k filter_charge)))"
  proof (rule row_loop_rule[OF k(2), where I="?I"])
    fix i c assume i: "i < k" and c: "?I i c"
    have fit: "c + 1 < max_snat 64" using c ylen[of i] i k(2) by simp
    show "doN { x \<leftarrow> mop_array_nth xs i; keep \<leftarrow> mark_test arr a b inside x;
       MIf keep (doN { ASSERT (c + 1 < max_snat 64); SPECc2 ''add'' (+) c 1 }) (RETURN c) }
      \<le> SPECT (emb (?I (Suc i)) (lift_acost filter_charge))"
      unfolding mop_array_nth_def mop_list_get_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF test[OF i]])
      by ((rule emb_leI, (use i k c in \<open>simp add: take_Suc_conv_app_nth\<close>; fail),
          (simp add: lift_acost_propagate lift_acost_cost, sc_solve, simp add: one_enat_def))
        | (use i k fit in simp; fail))+
  qed simp_all
  let ?J = "\<lambda>i (buf::nat list, j). length buf = length ys \<and> j = length (filter ?f (take i xs))
     \<and> take j buf = filter ?f (take i xs)"
  have pre: "filter ?f (take i xs) @ filter ?f (drop i (take k xs)) = ys" if "i \<le> k" for i
  proof -
    have eq: "take k xs = take i xs @ drop i (take k xs)"
      using append_take_drop_id[of i "take k xs"] that by (simp add: min_absorb1)
    show ?thesis using arg_cong[OF eq, of "filter ?f"] unfolding ys_def by simp
  qed
  have room: "length (filter ?f (take i xs)) < length ys" if "i < k" "?f (xs ! i)" for i
  proof -
    have d: "drop i (take k xs) = xs ! i # drop (Suc i) (take k xs)"
      using that k(1) Cons_nth_drop_Suc[of i "take k xs"] by simp
    have "length ys = length (filter ?f (take i xs)) + length (filter ?f (drop i (take k xs)))"
      using arg_cong[OF pre[of i], of length] that by simp
    moreover have "1 \<le> length (filter ?f (drop i (take k xs)))" unfolding d using that(2) by simp
    ultimately show ?thesis by simp
  qed
  have fill: "for_loop 0 k (\<lambda>i (buf,j). doN {
       x \<leftarrow> mop_array_nth xs i; keep \<leftarrow> mark_test arr a b inside x;
       MIf keep (doN { buf \<leftarrow> mop_array_upd buf j x; ASSERT (j + 1 < max_snat 64); j \<leftarrow> SPECc2 ''add'' (+) j 1; RETURN (buf,j) })
         (RETURN (buf,j)) }) (replicate (length ys) 0, 0)
     \<le> SPECT (emb (?J k) (lift_acost (row_loop_cost k filter_charge)))"
  proof (rule row_loop_rule[OF k(2), where I="?J"])
    fix i s assume i: "i < k" and s: "?J i s"
    obtain buf j where oj: "s = (buf,j)" by (cases s)
    have J: "length buf = length ys" "j = length (filter ?f (take i xs))" "take j buf = filter ?f (take i xs)"
      using s unfolding oj prod.case by blast+
    have fit: "j + 1 < max_snat 64" using J(2) ylen[of i] i k(2) by simp
    have upd: "take (Suc j) (buf[j := xs ! i]) = filter ?f (take i xs) @ [xs ! i]" if "?f (xs ! i)"
      using room[OF i that] J by (simp add: take_Suc_conv_app_nth take_update_cancel)
    show "(case s of (buf,j) \<Rightarrow> doN { x \<leftarrow> mop_array_nth xs i; keep \<leftarrow> mark_test arr a b inside x;
       MIf keep (doN { buf \<leftarrow> mop_array_upd buf j x; ASSERT (j + 1 < max_snat 64); j \<leftarrow> SPECc2 ''add'' (+) j 1; RETURN (buf,j) })
         (RETURN (buf,j)) }) \<le> SPECT (emb (?J (Suc i)) (lift_acost filter_charge))"
      unfolding oj prod.case mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF test[OF i]])
      by ((rule emb_leI, (use i k J upd in \<open>simp add: take_Suc_conv_app_nth\<close>; fail),
          (simp add: lift_acost_propagate lift_acost_cost, sc_solve, simp add: one_enat_def))
        | (use i k J fit room[OF i] in simp; fail))+
  qed simp_all
  have whole: "buf = ys" if "?J k (buf,j)" for buf j
  proof -
    have J: "length buf = length ys" "j = length (filter ?f (take k xs))" "take j buf = filter ?f (take k xs)"
      using that unfolding prod.case by blast+
    have f: "filter ?f (take k xs) = ys" using pre[of k] by simp
    show ?thesis using J unfolding f by (metis take_all order_refl)
  qed
  show ?thesis unfolding filter_marked_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF count])
    subgoal premises c for cnt
      unfolding c ys_def[symmetric] apply (refine_vcg \<open>-\<close>)
      apply (simp only: Autoref_Tagging.PROTECT_def)
      apply (rule gwp_use_spec[OF fill])
      subgoal premises q for r
      proof -
        obtain buf j where r: "r = (buf,j)" by (cases r)
        have b: "buf = ys" using whole[of buf j] q unfolding r by blast
        show ?thesis unfolding r prod.case
          apply (refine_vcg \<open>-\<close>)
          apply (rule emb_leI)
          subgoal using b by simp
          by (simp add: filter_cost_def lift_acost_propagate add_ac)
      qed
      by simp
    done
qed

text \<open>The loops cost a constant per element.\<close>

lemma in_llvm_row_loop: "in_llvm c \<Longrightarrow> in_llvm (row_loop_cost k c)"
  by (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)

lemma row_loop_credits: "wfR2 c \<Longrightarrow> Sum_any (the_acost (row_loop_cost k c)) = k * (Sum_any (the_acost c) + 4) + 3"
  unfolding row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_add wfR2_cost wfR2_costmult; simp add: algebra_simps)

end
