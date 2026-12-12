section \<open>LLVM refinement of execution\<close>

theory Exec_W
  imports Merge_W Mikan_RAM.Exec_Mag
begin

text \<open>The execution passes use signed-word arrays and the merge's owned child
  records. The regional trial packs its edge scan, runs the Gauss--Seidel rounds
  and restores both workspaces. Restrictions preserve the sources and move the
  target rows into the result. Combining compacts the children, runs the merge,
  and clears the region index. Each LLVM proof relates its pass to its counted
  program within a fixed cost vector.\<close>

subsection \<open>Writing and clearing the region index in LLVM\<close>

text \<open>The two passes share an indexed loop with a read-only vertex array and an owned
  index array. The caller supplies the number of vertices, avoiding a machine array-length
  lookup. Each iteration reads one vertex and overwrites its index entry in place.\<close>

definition wix_body :: "nat list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wix_body vs f i a = doN { v \<leftarrow> mop_array_nth vs i; mop_array_upd a v (f i) }"

definition wix_region :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wix_region TY vs n a = wfor TY 0 n (wix_body vs (\<lambda>i. i)) a"

definition wix_reset :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wix_reset TY vs n a = wfor TY 0 n (wix_body vs (\<lambda>_. 0)) a"

definition blk_ix :: "(char list, nat) acost" where
  "blk_ix = mop_array_nth_cost + mop_array_upd_cost"

definition Kix :: "(char list, nat) acost" where
  "Kix = (blk_ix + for_it_cost) + for_exit_cost"

lemma one_costmult_ix: "1 *m (K :: (char list, nat) acost) = K"
  by (cases K) (simp add: costmult_def)

lemma wfR2_Kix: "wfR2 Kix"
  by (simp add: Kix_def blk_ix_def for_it_cost_def for_exit_cost_def)

lemma wix_array_nth_spec:
  "i < length vs \<Longrightarrow> mop_array_nth vs i \<le> SPECT (emb (\<lambda>v. v = vs ! i) (lift_acost mop_array_nth_cost))"
  unfolding mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp_all add: emb'_def)

lemma wix_body_spec:
  assumes i: "i < length vs" and v: "vs ! i < length a"
  shows "wix_body vs f i a \<le> SPECT (emb (\<lambda>r. r = a[vs ! i := f i]) (lift_acost blk_ix))"
  unfolding wix_body_def blk_ix_def
  by (rule spec_bind[OF wix_array_nth_spec[OF i]]) (use v in \<open>simp add: array_upd_spec\<close>)

lemma wix_sim:
  assumes n: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v \<in> set vs. v < length a"
  shows "sim Kix (step (2 * n + 1) (fold (\<lambda>i a. a[vs ! i := f i]) [0..<n] a))
    (wfor TYPE('l) 0 n (wix_body vs f) a)"
proof (rule simI)
  let ?f = "\<lambda>i a. a[vs ! i := f i]"
  define I where "I i r \<longleftrightarrow> r = fold ?f [0..<i] a" for i r
  have len: "length (fold ?f js a) = length a" for js
    by (induction js arbitrary: a) simp_all
  have loop: "wfor TYPE('l) 0 n (wix_body vs f) a
      \<le> SPECT (emb (I n) (lift_acost (sum_list (map (\<lambda>i. blk_ix + for_it_cost) [0..<n]) + for_exit_cost)))"
  proof (rule wfor_rule[where C = "\<lambda>_. blk_ix"])
    show "0 \<le> n" "n < max_snat LENGTH('l)" using n by simp_all
    show "I 0 a" by (simp add: I_def)
    show "wfR2 blk_ix" by (simp add: blk_ix_def)
  next
    fix i r assume "0 \<le> i" and i: "i < n" and inv: "I i r"
    have iv: "i < length vs" using i n by simp
    have v: "vs ! i < length r" using inv V nth_mem[OF iv] by (simp add: I_def len)
    have I: "I (Suc i) = (\<lambda>r'. r' = r[vs ! i := f i])"
      using inv by (auto simp: I_def)
    show "wix_body vs f i r \<le> SPECT (emb (I (Suc i)) (lift_acost blk_ix))"
      unfolding I by (rule wix_body_spec[OF iv v])
  qed
  have In: "I n = (\<lambda>r. r = fold ?f [0..<n] a)" by (rule ext) (simp add: I_def)
  show "wfor TYPE('l) 0 n (wix_body vs f) a
      \<le> SPECT (emb (\<lambda>r. r = tval (step (2 * n + 1) (fold ?f [0..<n] a)))
        (lift_acost (sum_list (map (\<lambda>i. blk_ix + for_it_cost) [0..<n]) + for_exit_cost)))"
    using loop by (simp only: In tick_simps)
  have it1: "blk_ix + for_it_cost \<le> 1 *m Kix"
    unfolding Kix_def one_costmult_ix by (subst add.commute, rule acost_le_add_left)
  have it: "blk_ix + for_it_cost \<le> 2 *m Kix"
    by (rule acost_le_trans_nat[OF it1 costmult_mono_left]) simp
  have exit: "for_exit_cost \<le> 1 *m Kix"
    unfolding Kix_def one_costmult_ix by (rule acost_le_add_left)
  have "n *m (blk_ix + for_it_cost) + for_exit_cost \<le> (2 * n + 1) *m Kix"
    by (rule linear_cost[OF it exit])
  then show "sum_list (map (\<lambda>i. blk_ix + for_it_cost) [0..<n]) + for_exit_cost
      \<le> ttime (step (2 * n + 1) (fold ?f [0..<n] a)) *m Kix"
    by (simp add: sum_list_const_acost)
qed

lemma wix_region_sim:
  assumes n: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v \<in> set vs. v < length a"
  shows "sim Kix (tix_region vs a) (wix_region TYPE('l) vs n a)"
  using wix_sim[OF n V, of "\<lambda>i. i"]
  by (simp add: wix_region_def sim_def tix_region_eq potential_ops.region_def n(1))

lemma wix_reset_sim:
  assumes n: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v \<in> set vs. v < length a"
  shows "sim Kix (tix_reset vs a) (wix_reset TYPE('l) vs n a)"
proof -
  have e: "fold (\<lambda>i a. a[vs ! i := (0::nat)]) [0..<length vs] a
    = fold (\<lambda>v a. a[v := (0::nat)]) vs a"
  proof -
    have "fold (\<lambda>i a. a[vs ! i := (0::nat)]) [0..<length vs] a
      = fold (\<lambda>v a. a[v := (0::nat)]) (map ((!) vs) [0..<length vs]) a"
      by (simp only: fold_map comp_def)
    also have "\<dots> = fold (\<lambda>v a. a[v := (0::nat)]) vs a" by (simp only: map_nth)
    finally show ?thesis .
  qed
  show ?thesis using wix_sim[OF n V, of "\<lambda>_. 0"]
    by (simp add: wix_reset_def sim_def tix_reset_eq n(1) e)
qed

sepref_register "wix_region TYPE('l::len2)" "wix_reset TYPE('l::len2)"

sepref_def wix_region_impl is "uncurry2 (PR_CONST (wix_region TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wix_region_def wix_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wix_reset_impl is "uncurry2 (PR_CONST (wix_reset TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wix_reset_def wix_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemmas tix_region_llvm = llvm_costed_refinement[OF wix_region_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wix_region_sim[unfolded sim_def]]
lemmas tix_reset_llvm = llvm_costed_refinement[OF wix_reset_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wix_reset_sim[unfolded sim_def]]

subsection \<open>Compacting the owned child records\<close>

type_synonym wkid_count = "nat \<times> nat \<times> cp_children"
type_synonym wkid_move = "nat \<times> cp_children \<times> cp_children"

abbreviation "wkid_count_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a cpcs_assn TY"
abbreviation "wkid_move_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a cpcs_assn TY \<times>\<^sub>a cpcs_assn TY"

definition wkid_count :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wkid_count \<Rightarrow> (wkid_count, ecost) nrest" where
  "wkid_count TY i s = (case s of (m, K, cs) \<Rightarrow> doN {
     (ent, cs) \<leftarrow> mop_oarray_extract cs i;
     (case ent of (k, vs, ys) \<Rightarrow> doN {
       ASSERT (K + k < max_snat LENGTH('l));
       K' \<leftarrow> SPECc2 ''add'' (+) K k;
       nonempty \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 k;
       m' \<leftarrow> MIf nonempty
               (doN { ASSERT (m + 1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) m 1 })
               (RETURN m);
       cs \<leftarrow> mop_oarray_upd cs i (k, vs, ys);
       RETURN (m', K', cs) }) })"

definition wkid_move :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wkid_move \<Rightarrow> (wkid_move, ecost) nrest" where
  "wkid_move TY i s = (case s of (m, cs, ds) \<Rightarrow> doN {
     (ent, cs) \<leftarrow> mop_oarray_extract cs i;
     (case ent of (k, vs, ys) \<Rightarrow> doN {
       nonempty \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 k;
       MIf nonempty
         (doN { ds \<leftarrow> mop_oarray_upd ds m (k, vs, ys);
                ASSERT (m + 1 < max_snat LENGTH('l));
                m' \<leftarrow> SPECc2 ''add'' (+) m 1;
                RETURN (m', cs, ds) })
         (doN { mop_free vs; mop_free ys; RETURN (m, cs, ds) }) }) })"

definition wkids :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> (wkid_count, ecost) nrest" where
  "wkids TY n cs = doN {
     (m, K, cs) \<leftarrow> wfor TY 0 n (wkid_count TY) (0, 0, cs);
     ds \<leftarrow> mop_oarray_new m;
     (_, cs, ds) \<leftarrow> wfor TY 0 n (wkid_move TY) (0, cs, ds);
     mop_oarray_free cs;
     RETURN (m, K, ds) }"

sepref_register mop_oarray_new mop_oarray_free
  "wkid_count TYPE('l::len2)" "wkid_move TYPE('l::len2)" "wkids TYPE('l::len2)"

sepref_def wkid_count_impl is "uncurry (PR_CONST (wkid_count TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wkid_count_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wkid_count_assn TYPE('l)"
  unfolding PR_CONST_def wkid_count_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wkid_move_impl is "uncurry (PR_CONST (wkid_move TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wkid_move_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wkid_move_assn TYPE('l)"
  unfolding PR_CONST_def wkid_move_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wkids_impl is "uncurry (PR_CONST (wkids TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wkid_count_assn TYPE('l)"
  unfolding PR_CONST_def wkids_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kkids :: "(char list, nat) acost" where
  "Kkids = mop_array_nth_cost + (mop_array_upd_cost + (cost ''add'' 1 +
     (cost ''icmp_slt'' 1 + (cost ''if'' 1 + (for_it_cost + (for_exit_cost + cost'_narray_new 1))))))"

lemma Kkids_parts:
  "mop_array_nth_cost \<le> Kkids" "mop_array_upd_cost \<le> Kkids"
  "cost ''add'' 1 \<le> Kkids" "cost ''icmp_slt'' 1 \<le> Kkids" "cost ''if'' 1 \<le> Kkids"
  "for_it_cost \<le> Kkids" "for_exit_cost \<le> Kkids" "cost'_narray_new 1 \<le> Kkids"
  unfolding Kkids_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kkids: "wfR2 Kkids"
  unfolding Kkids_def for_it_cost_def for_exit_cost_def by simp

lemma Kkids_for_it:
  "a *m Kkids + for_it_cost \<le> (a + 1) *m Kkids"
  unfolding costmult_add_left costmult_one by (intro acost_add_mono_nat acost_le_refl Kkids_parts)

lemma wkid_extract_K:
  assumes "i < length cs" "cs ! i = Some ent"
  shows "mop_oarray_extract cs i \<le> SPECT
    (emb (\<lambda>r. r = (ent, cs[i := None])) (lift_acost (1 *m Kkids)))"
  by (rule spec_oneK[OF _ Kkids_parts(1)]) (use extract_spec[of i cs] assms in simp)

lemma wkid_count_spec:
  assumes i: "i < length cs" "cs ! i = Some (k, vs, ys)"
    and fit: "K + k < max_snat LENGTH('l::len2)" "m + 1 < max_snat LENGTH('l)"
  shows "wkid_count TYPE('l) i (m, K, cs) \<le> SPECT
    (emb (\<lambda>r. r = ((if 0 < k then m + 1 else m), K + k, cs)) (lift_acost (6 *m Kkids)))"
proof -
  let ?z = "(k,vs,ys)"
  let ?P = "\<lambda>r. r = ((if 0 < k then m+1 else m), K+k, cs)"
  have put: "(cs[i := None])[i := Some ?z] = cs" using i by (metis list_update_id list_update_overwrite)
  have U: "mop_oarray_upd (cs[i := None]) i ?z \<le> SPECT (emb (\<lambda>x. x = cs) (lift_acost (1 *m Kkids)))"
    using upd_K[where xs="cs[i := None]" and i=i, OF _ _ Kkids_parts(2), of ?z] i put by simp
  have M: "MIf (0 < k) (doN { ASSERT (m + 1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) m 1 }) (RETURN m)
    \<le> SPECT (emb (\<lambda>x. x = (if 0 < k then m+1 else m)) (lift_acost ((1 + 1) *m Kkids)))"
  proof (rule mif_K[OF _ _ Kkids_parts(5)])
    assume k: "0 < k"
    show "doN { ASSERT (m + 1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) m 1 }
      \<le> SPECT (emb (\<lambda>x. x = (if 0 < k then m+1 else m)) (lift_acost (1 *m Kkids)))"
      by (rule spec_assertK[OF fit(2)]) (simp only: k if_True; rule specc2_K[OF Kkids_parts(3)])
  next
    assume k: "\<not> (0 < k)"
    show "RETURN m \<le> SPECT (emb (\<lambda>x. x = (if 0 < k then m+1 else m)) (lift_acost (1 *m Kkids)))"
      by (rule spec_retK) (simp only: k if_False)
  qed
  show ?thesis unfolding wkid_count_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wkid_extract_K[OF i]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_assertK[OF fit(1)])
     apply (rule spec_bindK[OF specc2_K[OF Kkids_parts(3)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF Kkids_parts(4)]], hypsubst)
     apply (rule spec_bindK[OF M], hypsubst)
     apply (rule spec_bindK[OF U], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemma wkid_move_spec:
  assumes i: "i < length cs" "cs ! i = Some (k, vs, ys)"
    and m: "0 < k \<Longrightarrow> m < length ds" "0 < k \<Longrightarrow> ds ! m = None"
    and fit: "m + 1 < max_snat LENGTH('l::len2)"
  shows "wkid_move TYPE('l) i (m, cs, ds) \<le> SPECT
    (emb (\<lambda>r. r = ((if 0 < k then m + 1 else m), cs[i := None],
                  (if 0 < k then ds[m := Some (k,vs,ys)] else ds))) (lift_acost (5 *m Kkids)))"
proof -
  let ?z = "(k,vs,ys)"
  let ?P = "\<lambda>r. r = ((if 0 < k then m+1 else m), cs[i := None], (if 0 < k then ds[m := Some ?z] else ds))"
  let ?L = "doN { ds \<leftarrow> mop_oarray_upd ds m ?z;
                 ASSERT (m+1 < max_snat LENGTH('l)); m' \<leftarrow> SPECc2 ''add'' (+) m 1;
                 RETURN (m', cs[i := None], ds) }"
  let ?R = "doN { mop_free vs; mop_free ys; RETURN (m, cs[i := None], ds) }"
  have M: "MIf (0 < k) ?L ?R \<le> SPECT (emb ?P (lift_acost ((2 + 1) *m Kkids)))"
  proof (rule mif_K[OF _ _ Kkids_parts(5)])
    assume k: "0 < k"
    show "?L \<le> SPECT (emb ?P (lift_acost (2 *m Kkids)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF upd_K[OF m(1)[OF k] m(2)[OF k] Kkids_parts(2)]], hypsubst)
       apply (rule spec_assertK[OF fit])
       apply (rule spec_bindK[OF specc2_K[OF Kkids_parts(3)]], hypsubst)
       apply (rule spec_retK[where n=0])
      by (simp_all add: k)
  next
    assume k: "\<not> (0 < k)"
    show "?R \<le> SPECT (emb ?P (lift_acost (2 *m Kkids)))"
      unfolding mop_free_def nres_bind_left_identity by (rule spec_retK) (simp only: k if_False)
  qed
  show ?thesis unfolding wkid_move_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wkid_extract_K[OF i]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF specc2_K[OF Kkids_parts(4)]], hypsubst)
     apply (rule M)
    by simp
qed

abbreviation "wkeepkids ks \<equiv> filter (\<lambda>z. fst z \<noteq> []) ks"
abbreviation "wkidcopies ks \<equiv> sum_list (map (length \<circ> fst) ks)"

lemma wkidcopies_compact: "wkidcopies (wkeepkids ks) = wkidcopies ks"
  by (induction ks) simp_all

lemma wkeepkids_take_Suc:
  "i < length ks \<Longrightarrow> wkeepkids (take (Suc i) ks) =
    wkeepkids (take i ks) @ (if fst (ks ! i) = [] then [] else [ks ! i])"
  by (simp add: take_Suc_conv_app_nth)

lemma wkidcopies_take_Suc:
  "i < length ks \<Longrightarrow> wkidcopies (take (Suc i) ks) =
    wkidcopies (take i ks) + length (fst (ks ! i))"
  by (simp add: take_Suc_conv_app_nth)

lemma wkidcopies_take_le:
  "wkidcopies (take i ks) \<le> wkidcopies ks"
proof -
  have "wkidcopies (take i ks) \<le> wkidcopies (take i ks @ drop i ks)"
    by (simp only: map_append sum_list_append; simp)
  then show ?thesis unfolding append_take_drop_id .
qed

lemma wkeepkids_take_le:
  "length (wkeepkids (take i ks)) \<le> length (wkeepkids ks)"
proof -
  have "length (wkeepkids (take i ks)) \<le> length (wkeepkids (take i ks @ drop i ks))"
    by (simp only: filter_append length_append; simp)
  then show ?thesis unfolding append_take_drop_id .
qed

lemma wkid_count_pass:
  assumes F: "length ks < max_snat LENGTH('l::len2)" "wkidcopies ks < max_snat LENGTH('l)"
  shows "wfor TYPE('l) 0 (length ks) (wkid_count TYPE('l)) (0, 0, cp_children_of ks) \<le> SPECT
    (emb (\<lambda>s. s = (length (wkeepkids ks), wkidcopies ks, cp_children_of ks))
      (lift_acost ((7 * length ks + 1) *m Kkids)))"
proof -
  let ?m = "\<lambda>i. length (wkeepkids (take i ks))"
  let ?K = "\<lambda>i. wkidcopies (take i ks)"
  let ?cs = "cp_children_of ks"
  let ?I = "\<lambda>i s. s = (?m i, ?K i, ?cs)"
  have L: "wfor TYPE('l) 0 (length ks) (wkid_count TYPE('l)) (0, 0, ?cs) \<le> SPECT
    (emb (?I (length ks)) (lift_acost ((sum_list (map (\<lambda>_. 7) [0..<length ks]) + 1) *m Kkids)))"
  proof (rule wfor_nrule[OF zero_le F(1), where I="?I" and C="\<lambda>_. 6 *m Kkids"])
    show "?I 0 (0,0,?cs)" by simp
    show "wfR2 (6 *m Kkids)" by (rule wfR2_costmult[OF wfR2_Kkids])
    show "6 *m Kkids + for_it_cost \<le> 7 *m Kkids" using Kkids_for_it[of 6] by simp
    show "for_exit_cost \<le> Kkids" by (rule Kkids_parts(7))
  next
    fix i s assume j: "0 \<le> i" "i < length ks" and S: "?I i s"
    let ?k = "length (fst (ks ! i))"
    have spos: "i < length ?cs" by (simp add: j)
    have X: "?cs ! i = Some (?k, fst (ks ! i), snd (ks ! i))" by (simp add: cp_child_of_def j)
    have fm: "?m i + 1 < max_snat LENGTH('l)"
    proof -
      have "?m i \<le> length (take i ks)" by (rule length_filter_le)
      then show ?thesis using j F(1) by simp
    qed
    have fk: "?K i + ?k < max_snat LENGTH('l)" using wkidcopies_take_le[of "Suc i" ks] F(2)
      unfolding wkidcopies_take_Suc[OF j(2)] by (rule le_less_trans)
    have sm: "?m (Suc i) = (if 0 < ?k then ?m i + 1 else ?m i)"
      by (simp add: wkeepkids_take_Suc[OF j(2)] split: if_splits)
    show "wkid_count TYPE('l) i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (6 *m Kkids)))"
      unfolding S sm wkidcopies_take_Suc[OF j(2)] by (rule wkid_count_spec[OF spos X fk fm])
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute)
qed

lemma wkid_move_pass:
  assumes F: "length ks < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 (length ks) (wkid_move TYPE('l)) (0, cp_children_of ks, replicate (length (wkeepkids ks)) None)
    \<le> SPECT (emb (\<lambda>s. s = (length (wkeepkids ks), replicate (length ks) None, cp_children_of (wkeepkids ks)))
      (lift_acost ((6 * length ks + 1) *m Kkids)))"
proof -
  let ?p = "\<lambda>i. wkeepkids (take i ks)"
  let ?m = "\<lambda>i. length (?p i)"
  let ?M = "length (wkeepkids ks)"
  let ?cs = "cp_children_of ks"
  let ?C = "\<lambda>i. replicate i None @ drop i ?cs"
  let ?D = "\<lambda>i. cp_children_of (?p i) @ replicate (?M - ?m i) None"
  let ?I = "\<lambda>i s. s = (?m i, ?C i, ?D i)"
  have L: "wfor TYPE('l) 0 (length ks) (wkid_move TYPE('l)) (0, ?cs, replicate ?M None) \<le> SPECT
    (emb (?I (length ks)) (lift_acost ((sum_list (map (\<lambda>_. 6) [0..<length ks]) + 1) *m Kkids)))"
  proof (rule wfor_nrule[OF zero_le F, where I="?I" and C="\<lambda>_. 5 *m Kkids"])
    show "?I 0 (0, ?cs, replicate ?M None)" by simp
    show "wfR2 (5 *m Kkids)" by (rule wfR2_costmult[OF wfR2_Kkids])
    show "5 *m Kkids + for_it_cost \<le> 6 *m Kkids" using Kkids_for_it[of 5] by simp
    show "for_exit_cost \<le> Kkids" by (rule Kkids_parts(7))
  next
    fix i s assume j: "0 \<le> i" "i < length ks" and S: "?I i s"
    let ?k = "length (fst (ks ! i))"
    let ?ent = "(?k, fst (ks ! i), snd (ks ! i))"
    have spos: "i < length ?cs" by (simp add: j)
    note R = rnone_step[OF spos]
    have X: "?C i ! i = Some ?ent" using R(1) by (simp add: cp_child_of_def j)
    have i: "i < length (?C i)" using R(2) spos by simp
    have rm: "?m i \<le> ?M" by (rule wkeepkids_take_le)
    have dl: "length (?D i) = ?M" using rm by simp
    have sm: "?m (Suc i) = (if 0 < ?k then ?m i + 1 else ?m i)"
      by (simp add: wkeepkids_take_Suc[OF j(2)] split: if_splits)
    have mi: "?m i < ?M" if k: "0 < ?k"
      using wkeepkids_take_le[of "Suc i" ks] k unfolding sm by simp
    have fm: "?m i + 1 < max_snat LENGTH('l)"
    proof -
      have "?m i \<le> length (take i ks)" by (rule length_filter_le)
      then show ?thesis using j F by simp
    qed
    have Dn: "?D i ! (?m i) = None" if k: "0 < ?k"
      using mi[OF k] by (simp add: nth_append)
    have Ds: "?D (Suc i) = (if 0 < ?k then (?D i)[?m i := Some ?ent] else ?D i)"
    proof (cases "0 < ?k")
      case k: True
      have d: "?M - ?m i = Suc (?M - Suc (?m i))" using mi[OF k] by simp
      show ?thesis
        unfolding wkeepkids_take_Suc[OF j(2)] sm
        using k by (simp add: d cp_child_of_def list_update_append)
    next
      case False
      then show ?thesis unfolding wkeepkids_take_Suc[OF j(2)] sm by simp
    qed
    let ?ans = "((if 0 < ?k then ?m i + 1 else ?m i), (?C i)[i := None],
                     (if 0 < ?k then (?D i)[?m i := Some ?ent] else ?D i))"
    have eq: "?ans = (?m (Suc i), ?C (Suc i), ?D (Suc i))"
      using sm R(3) Ds by (simp only: prod.inject)
    have W: "wkid_move TYPE('l) i (?m i, ?C i, ?D i) \<le> SPECT
       (emb (\<lambda>s. s = ?ans) (lift_acost (5 *m Kkids)))"
      apply (rule wkid_move_spec[OF i X _ Dn fm])
      using mi dl by simp
    show "wkid_move TYPE('l) i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (5 *m Kkids)))"
      using W unfolding S eq .
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute)
qed

definition Kkids_total :: "(char list, nat) acost" where
  "Kkids_total = 14 *m Kkids"

lemma wfR2_Kkids_total: "wfR2 Kkids_total"
  unfolding Kkids_total_def by (rule wfR2_costmult[OF wfR2_Kkids])

lemma wkids_spec:
  assumes n: "n = length ks"
    and fit: "n < max_snat LENGTH('l::len2)" "wkidcopies ks < max_snat LENGTH('l)"
  shows "wkids TYPE('l) n (cp_children_of ks) \<le> SPECT
    (emb (\<lambda>r. r = (length (wkeepkids ks), wkidcopies (wkeepkids ks), cp_children_of (wkeepkids ks)))
      (lift_acost ((n + 1) *m Kkids_total)))"
proof -
  let ?m = "length (wkeepkids ks)"
  let ?D = "cp_children_of (wkeepkids ks)"
  let ?U = "replicate (length ks) None :: cp_children"
  note C = wkid_count_pass[OF fit(1)[unfolded n] fit(2)]
  note M = wkid_move_pass[OF fit(1)[unfolded n]]
  have A: "mop_oarray_new ?m \<le> SPECT
    (emb (\<lambda>r. r = replicate ?m (None :: cp_child option)) (lift_acost ((?m + 1) *m Kkids)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kkids_parts(8)]])
  have F: "mop_oarray_free ?U \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m Kkids)))"
    by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  show ?thesis
    unfolding wkids_def Kkids_total_def costmult_assoc n wkidcopies_compact
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF C], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF M], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF F])
     apply (rule spec_retK[where n=0], rule refl)
    using length_filter_le[of "\<lambda>z. fst z \<noteq> []" ks] by presburger
qed

lemma wkids_simr:
  assumes n: "n = length ks"
    and fit: "n < max_snat LENGTH('l::len2)" "wkidcopies ks < max_snat LENGTH('l)"
  shows "simr (\<lambda>r ch. r = (length ch, wkidcopies ch, cp_children_of ch)) Kkids_total
      (tkids ks) (wkids TYPE('l) n (cp_children_of ks))"
  unfolding simr_def tkids_eq tick_simps n[symmetric]
  by (rule wkids_spec[OF n fit])


context merge_ctx
begin

lemma wkidcopies_eq_K: "wkidcopies children = K"
proof -
  have E: "K = sum_list (map (\<lambda>j. (length \<circ> fst) (children ! j)) [0..<length children])"
    unfolding K_def orig_def cvs_def m_def by (simp add: length_concat comp_def)
  have T: "map (\<lambda>j. (length \<circ> fst) (children ! j)) [0..<length children] = map (length \<circ> fst) children"
    by (rule nth_equalityI) simp_all
  show ?thesis using E unfolding T by (rule sym)
qed

end

subsection \<open>The merge context inside the execution pass\<close>

context signed_rows
begin

lemma rcombine_merge_graph:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}" and ix: "length ix = N"
    and ks: "\<forall>z\<in>set ks. valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
  shows "Merge_Model.merge_graph N st to eid cst vs (potential_ops.region vs ix)
    (filter (\<lambda>z. fst z \<noteq> []) ks) E c"
proof -
  let ?ks = "filter (\<lambda>z. fst z \<noteq> []) ks"
  let ?ix = "potential_ops.region vs ix"
  have I: "length ?ix = N" "\<And>i. i < length vs \<Longrightarrow> ?ix ! (vs ! i) = i"
    using potential_ops.region_props[OF vs, of ix] ix by auto
  have inside: "fst (?ks ! j) \<noteq> [] \<and> set (fst (?ks ! j)) \<subseteq> set vs \<and>
      valid_region E c (set (fst (?ks ! j))) (fst (?ks ! j)) (snd (?ks ! j))" if j: "j < length ?ks" for j
    using nth_mem[OF j] ks by auto
  show ?thesis
    apply unfold_locales
    apply (rule csr | rule heads | rule edge | rule incident | rule lower | rule vs | rule I | assumption)+
    by (use inside in \<open>auto simp: merge_ctx.n_def merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def valid_region_def\<close>)
qed

lemma rcombine_nonempty_ticks:
  fixes vs ks b mb ix ix1 chs r
  assumes ne: "vs \<noteq> []"
  defines "ix1 \<equiv> potential_ops.region vs ix"
    and "chs \<equiv> filter (\<lambda>z. fst z \<noteq> []) ks"
    and "r \<equiv> merge_graph.rmerge st to eid cst vs ix1 chs b mb"
  shows "tval (rcombine vs ks b mb ix) =
    (fst (tval r), snd (tval r), fold (\<lambda>v a. a[v := 0]) vs ix1)"
    "ttime (rcombine vs ks b mb ix) =
      1 + (2 * length vs + 1) + (length ks + 1) + ttime r + (2 * length vs + 1)"
  using ne unfolding r_def chs_def ix1_def by (simp_all add: rcombine_def)

lemma rcombine_merge_width:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}" and ix: "length ix = N"
    and ks: "\<forall>z\<in>set ks. valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
    and ne: "vs \<noteq> []" and B: "mag cst + 5 * N + 16 * ttime (rcombine vs ks b mb ix) + 4 \<le> B"
  shows "merge_graph.mconst cst vs (potential_ops.region vs ix)
    (filter (\<lambda>z. fst z \<noteq> []) ks) B"
proof -
  interpret M: merge_graph N st to eid cst vs "potential_ops.region vs ix"
    "filter (\<lambda>z. fst z \<noteq> []) ks" b E c
    by (rule rcombine_merge_graph[OF vs ix ks])
  have n: "M.n \<le> N" unfolding M.n_def by (rule len_le_N[OF vs])
  have k: "M.K \<le> ttime (M.rmerge mb)"
    by (simp add: M.rmerge_def del: merge_graph.rrounds.simps)
  have t: "ttime (M.rmerge mb) \<le> ttime (rcombine vs ks b mb ix)"
    using ne by (simp add: rcombine_def)
  show ?thesis unfolding M.mconst_def using B n k t by linarith
qed

end

subsection \<open>Combining the child results of one call\<close>

type_synonym wex_combined = "cp_children \<times> bool list \<times> nat list \<times> bool \<times> int list"

abbreviation "wex_combined_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a array_assn bool1_assn
  \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TY"

definition wex_combine :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> (wex_combined, ecost) nrest" where
  "wex_combine TY gr vs n nchildren b cs mb ix = doN {
     emp \<leftarrow> SPECc2 ''icmp_eq'' (=) n 0;
     MIf emp
       (doN { l \<leftarrow> wmsetup_labels TY 0; RETURN (cs,mb,ix,True,l) })
       (doN {
          ix \<leftarrow> wix_region TY vs n ix;
          (nc,K,cs) \<leftarrow> wkids TY nchildren cs;
          (cs,mb,ok,l) \<leftarrow> wmmerge TY gr vs ix n nc K b cs mb;
          ix \<leftarrow> wix_reset TY vs n ix;
          RETURN (cs,mb,ix,ok,l) }) }"

definition wex_combined_result :: "wex_combined \<Rightarrow> mresult \<times> bool list \<times> nat list" where
  "wex_combined_result r = (case r of (cs,mb,ix,ok,l) \<Rightarrow> (mround_result (ok,l),mb,ix))"

sepref_register "wex_combine TYPE('l::len2)"

sepref_def wex_combine_impl is "uncurry7 (PR_CONST (wex_combine TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (mnat_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wex_combined_assn TYPE('l)"
  unfolding PR_CONST_def wex_combine_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kex_combine :: "(char list, nat) acost" where
  "Kex_combine = Kmerge_word + (Kix + (Kkids_total + (cost ''icmp_eq'' 1 + (cost ''if'' 1 + cost'_narray_new 0))))"

lemma Kex_combine_parts:
  "Kmerge_word \<le> Kex_combine" "Kix \<le> Kex_combine" "Kkids_total \<le> Kex_combine"
  "cost ''icmp_eq'' 1 \<le> Kex_combine" "cost ''if'' 1 \<le> Kex_combine" "cost'_narray_new 0 \<le> Kex_combine"
  unfolding Kex_combine_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

context signed_rows
begin

theorem wex_combine_simr:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and kids: "\<forall>z\<in>set ks. valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
    and blank: "length mb = N" "\<forall>u<N. \<not> mb ! u" "length ix = N"
    and width: "N < max_snat LENGTH('l::len2)" "length to \<le> B" "2 * B + 1 < max_snat LENGTH('l)"
    and sized: "vs \<noteq> [] \<Longrightarrow> mag cst + 5 * N + 16 * ttime (rcombine vs ks b mb ix) + 4 \<le> B"
  shows "simr (\<lambda>r s. wex_combined_result r = s \<and>
      fst r = cp_children_of (if vs = [] then ks else tval (tkids ks))) (3 *m Kex_combine)
    (rcombine vs ks b mb ix)
    (wex_combine TYPE('l) (st,to,eid,cst) vs (length vs) (length ks) b (cp_children_of ks) mb ix)"
proof (rule simrI)
  let ?n = "length vs"
  let ?nc = "length ks"
  let ?empty = "vs = []"
  let ?r = "rcombine vs ks b mb ix"
  let ?C = Kex_combine
  let ?P = "\<lambda>x. wex_combined_result x = tval ?r \<and>
          fst x = cp_children_of (if ?empty then ks else tval (tkids ks))"
  let ?e = "doN { l \<leftarrow> wmsetup_labels TYPE('l) 0; RETURN (cp_children_of ks,mb,ix,True,l) }"
  let ?u = "doN {
          a \<leftarrow> wix_region TYPE('l) vs ?n ix;
          (nc,K,cs) \<leftarrow> wkids TYPE('l) ?nc (cp_children_of ks);
          (cs,mb1,ok,l) \<leftarrow> wmmerge TYPE('l) (st,to,eid,cst) vs a ?n nc K b cs mb;
          a \<leftarrow> wix_reset TYPE('l) vs ?n a;
          RETURN (cs,mb1,a,ok,l) }"
  let ?cnt = "if ?empty then 1 else ttime ?r - 1"
  have E: "?e \<le> SPECT (emb ?P (lift_acost (?cnt *m ?C)))" if emp: ?empty
  proof -
    have A: "wmsetup_labels TYPE('l) 0 \<le> SPECT (emb (\<lambda>x. x = []) (lift_acost (1 *m ?C)))"
      using spec_oneK[OF wmsetup_labels_spec[where n=0] Kex_combine_parts(6)] by simp
    have H: "?e \<le> SPECT (emb ?P (lift_acost ((1 + 0) *m ?C)))"
      apply (rule spec_bindK[OF A], hypsubst, rule spec_retK[where n=0])
      using emp by (simp add: wex_combined_result_def rcombine_flat mround_result_def)
    show ?thesis using H emp by simp
  qed
  have U: "?u \<le> SPECT (emb ?P (lift_acost (?cnt *m ?C)))" if ne: "\<not> ?empty"
  proof -
    let ?ks = "wkeepkids ks"
    let ?i1 = "potential_ops.region vs ix"
    let ?i2 = "fold (\<lambda>v a. a[v := 0]) vs ?i1"
    interpret M: merge_graph N st to eid cst vs ?i1 ?ks b E c
      by (rule rcombine_merge_graph[OF vs blank(3) kids])
    let ?mr = "M.rmerge mb"
    let ?t = "ttime (tix_region vs ix) + (ttime (tkids ks) + (ttime ?mr + (ttime (tix_reset vs ?i1) + 0)))"
    have wt: "M.mconst B" by (rule rcombine_merge_width[OF vs blank(3) kids ne sized[OF ne]])
    have N: "M.n = ?n" by (rule M.n_def)
    have M: "M.m = length ?ks" by (rule M.m_def)
    have K: "M.K = wkidcopies ?ks" by (rule M.K_sum)
    have f0: "?n < max_snat LENGTH('l)"
      by (rule le_less_trans[OF len_le_N[OF vs] width(1)])
    have f1: "?nc < max_snat LENGTH('l)"
    proof -
      have "?nc \<le> ttime ?r" using ne unfolding rcombine_def by simp
      then show ?thesis using sized[OF ne] width(3) by linarith
    qed
    have f2: "wkidcopies ks < max_snat LENGTH('l)"
      using wt width(3) unfolding M.mconst_def K wkidcopies_compact by linarith
    have i: "length ?i1 = N" using potential_ops.region_props[OF vs, of ix] blank(3) by auto
    have V: "\<forall>x\<in>set vs. x < length ix" "\<forall>x\<in>set vs. x < length ?i1"
      using vs(2) blank(3) i by auto
    have IX: "wix_region TYPE('l) vs ?n ix \<le>
      SPECT (emb (\<lambda>x. x = ?i1) (lift_acost (ttime (tix_region vs ix) *m ?C)))"
      using sim_mono[OF wix_region_sim[OF refl f0 V(1)] Kex_combine_parts(2)]
      unfolding sim_def by (simp only: tix_region_eq tick_simps)
    have FS: "wkids TYPE('l) ?nc (cp_children_of ks) \<le>
      SPECT (emb (\<lambda>x. x = (M.m,M.K,cp_children_of ?ks)) (lift_acost (ttime (tkids ks) *m ?C)))"
      using simr_mono[OF wkids_simr[OF refl f1 f2] Kex_combine_parts(3)]
      unfolding simr_def M K by (simp only: tkids_eq tick_simps)
    have MK: "wmmerge TYPE('l) (st,to,eid,cst) vs ?i1 ?n M.m M.K b (cp_children_of ?ks) mb \<le>
      SPECT (emb (\<lambda>x. fst x = cp_children_of ?ks \<and> fst (snd x) = snd (tval ?mr) \<and> wmo_result x = fst (tval ?mr))
        (lift_acost (ttime ?mr *m ?C)))"
      using simr_mono[OF M.wmmerge_simr[OF blank(1,2) width(1,2) wt width(3)] Kex_combine_parts(1)]
      unfolding simr_def N .
    have IX2: "wix_reset TYPE('l) vs ?n ?i1 \<le>
      SPECT (emb (\<lambda>x. x = ?i2) (lift_acost (ttime (tix_reset vs ?i1) *m ?C)))"
      using sim_mono[OF wix_reset_sim[OF refl f0 V(2)] Kex_combine_parts(2)]
      unfolding sim_def by (simp only: tix_reset_eq tick_simps)
    have O: "tval ?r = (fst (tval ?mr), snd (tval ?mr), ?i2)"
      using ne by (simp add: rcombine_def)
    have L: "?cnt = ?t"
      using ne by (simp add: rcombine_def tix_reset_eq tix_region_eq tkids_eq add_ac)
    have cont: "(case x of (cs,mb1,ok,l) \<Rightarrow> doN {
          a \<leftarrow> wix_reset TYPE('l) vs ?n ?i1;
          RETURN (cs,mb1,a,ok,l) }) \<le>
       SPECT (emb ?P (lift_acost ((ttime (tix_reset vs ?i1) + 0) *m ?C)))"
      if R: "fst x = cp_children_of ?ks \<and> fst (snd x) = snd (tval ?mr) \<and> wmo_result x = fst (tval ?mr)" for x
    proof -
      obtain cs a ok lab where X: "x = (cs,a,ok,lab)" by (cases x) auto
      show ?thesis unfolding X prod.case
        apply (rule spec_bindK[OF IX2], hypsubst)
        apply (rule spec_retK[where n=0])
        using ne R unfolding X O wex_combined_result_def wmo_result_def
        by (simp add: tkids_eq)
    qed
    have "?u \<le> SPECT (emb ?P (lift_acost (?t *m ?C)))"
      apply (rule spec_bindK[OF IX], hypsubst)
      apply (rule spec_bindK[OF FS], hypsubst, simp only: prod.case)
      by (rule spec_bindK[OF MK cont])
    then show ?thesis unfolding L .
  qed
  have I: "MIf ?empty ?e ?u \<le> SPECT (emb ?P (lift_acost ((?cnt + 1) *m ?C)))"
    by (rule mif_K[OF E U Kex_combine_parts(5)])
  show "wex_combine TYPE('l) (st,to,eid,cst) vs ?n ?nc b (cp_children_of ks) mb ix \<le>
      SPECT (emb ?P (lift_acost ((1 + (?cnt + 1)) *m ?C)))"
    unfolding wex_combine_def
    apply (rule spec_bindK[OF specc2_K[OF Kex_combine_parts(4)]], hypsubst)
    using I by simp
  show "(1 + (?cnt + 1)) *m ?C \<le> ttime ?r *m (3 *m ?C)"
    unfolding costmult_assoc
  proof (rule costmult_mono_left)
    show "1 + (?cnt + 1) \<le> ttime ?r * 3"
    proof (cases ?empty)
      case True
      then show ?thesis by (simp add: rcombine_flat)
    next
      case False
      have T: "1 \<le> ttime ?r" using False by (simp add: rcombine_flat)
      have "1 + (ttime ?r - 1 + 1) \<le> ttime ?r * 3" using T by presburger
      then show ?thesis using False by simp
    qed
  qed
qed

lemmas wex_combine_llvm =
  llvm_costed_refinement[OF wex_combine_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
    OF wex_combine_simr[unfolded simr_def]]

end

subsection \<open>A Gauss--Seidel relaxation on word arrays\<close>

text \<open>A floor failure retains the label array for reclamation and sets a
separate flag. The model observes failure before consulting that array.\<close>

type_synonym wgstate = "int list \<times> bool \<times> bool"

abbreviation "wgs_nat TY \<equiv> array_assn (snat_assn' TY)"
abbreviation "wgs_int TY \<equiv> array_assn (sint_assn' TY)"
abbreviation "wgs_pair TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY"
abbreviation "wgstate_assn TY \<equiv> wgs_int TY \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"

definition wgs_test_update :: "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool \<Rightarrow> (wgstate, ecost) nrest" where
  "wgs_test_update fl t z lab ch = doN {
    old \<leftarrow> mop_array_nth lab t;
    better \<leftarrow> SPECc2 ''icmp_slt'' (<) z old;
    MIf better (doN {
      below \<leftarrow> SPECc2 ''icmp_slt'' (<) z fl;
      MIf below (RETURN (lab,ch,True)) (doN {
        lab \<leftarrow> mop_array_upd lab t z;
        RETURN (lab,True,False) }) })
      (RETURN (lab,ch,False)) }"

definition wgs_step :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow>
    nat list \<Rightarrow> int \<Rightarrow> nat \<times> nat \<Rightarrow> int list \<Rightarrow> bool \<Rightarrow> (wgstate, ecost) nrest" where
  "wgs_step TY to eid cst mb ix fl p lab ch = (case p of (i,e) \<Rightarrow> doN {
    v \<leftarrow> mop_array_nth to e;
    marked \<leftarrow> mop_array_nth mb v;
    MIf marked (doN {
      a \<leftarrow> mop_array_nth lab i;
      j \<leftarrow> mop_array_nth eid e;
      b \<leftarrow> mop_array_nth cst j;
      t \<leftarrow> mop_array_nth ix v;
      ASSERT (a + b \<in> sints LENGTH('l));
      z \<leftarrow> SPECc2 ''add'' (+) a b;
      wgs_test_update fl t z lab ch }) (RETURN (lab,ch,False)) })"

sepref_register wgs_test_update "wgs_step TYPE('l::len2)"

sepref_def wgs_test_update_impl is "uncurry4 wgs_test_update"
  :: "(sint_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_int TYPE('l))\<^sup>d *\<^sub>a bool1_assn\<^sup>k
      \<rightarrow>\<^sub>a wgstate_assn TYPE('l)"
  unfolding wgs_test_update_def
  by sepref

sepref_def wgs_step_impl is "uncurry8 (PR_CONST (wgs_step TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l::len2))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_int TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_pair TYPE('l))\<^sup>k *\<^sub>a (wgs_int TYPE('l))\<^sup>d *\<^sub>a bool1_assn\<^sup>k
      \<rightarrow>\<^sub>a wgstate_assn TYPE('l)"
  unfolding PR_CONST_def wgs_step_def
  by sepref

definition wgs_test_value :: "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool \<Rightarrow> wgstate" where
  "wgs_test_value fl t z lab ch = (if z < lab ! t then
    (if z < fl then (lab,ch,True) else (lab[t := z],True,False)) else (lab,ch,False))"

definition wgs_step_value :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow>
    int \<Rightarrow> nat \<times> nat \<Rightarrow> int list \<Rightarrow> bool \<Rightarrow> wgstate" where
  "wgs_step_value to eid cst mb ix fl p lab ch = (case p of (i,e) \<Rightarrow>
    if mb ! (to ! e) then wgs_test_value fl (ix ! (to ! e)) (lab ! i + cst ! (eid ! e)) lab ch
    else (lab,ch,False))"

lemma gsm_cons_wgs_step:
  "gsm to eid cst mb ix fl (p # es) lab_ch = (case lab_ch of (lab,ch) \<Rightarrow>
    (case wgs_step_value to eid cst mb ix fl p lab ch of (lab',ch',bad) \<Rightarrow>
      if bad then None else gsm to eid cst mb ix fl es (lab',ch')))"
  by (cases p; cases lab_ch) (simp add: wgs_step_value_def wgs_test_value_def Let_def)

definition Kgs_step :: "(char list, nat) acost" where
  "Kgs_step = mop_array_nth_cost + (mop_array_upd_cost + (cost ''icmp_slt'' 1 +
    (cost ''if'' 1 + cost ''add'' 1)))"

lemma Kgs_step_parts:
  "mop_array_nth_cost \<le> Kgs_step" "mop_array_upd_cost \<le> Kgs_step"
  "cost ''icmp_slt'' 1 \<le> Kgs_step" "cost ''if'' 1 \<le> Kgs_step" "cost ''add'' 1 \<le> Kgs_step"
  unfolding Kgs_step_def by kh_le+

lemma wfR2_Kgs_step: "wfR2 Kgs_step"
  unfolding Kgs_step_def by simp

lemma wgs_test_update_spec:
  assumes t: "t < length lab"
  shows "wgs_test_update fl t z lab ch \<le> SPECT
    (emb (\<lambda>r. r = wgs_test_value fl t z lab ch) (lift_acost (6 *m Kgs_step)))"
proof -
  let ?better = "z < lab ! t"
  let ?below = "z < fl"
  let ?P = "\<lambda>r. r = wgs_test_value fl t z lab ch"
  let ?U = "doN { lab \<leftarrow> mop_array_upd lab t z; RETURN (lab,True,False) }"
  note K = Kgs_step_parts
  have inner: "MIf ?below (RETURN (lab,ch,True)) ?U \<le> SPECT (emb ?P (lift_acost ((1 + 1) *m Kgs_step)))"
    if better: ?better
  proof (rule mif_K[OF _ _ K(4)])
    assume b: ?below
    show "RETURN (lab,ch,True) \<le> SPECT (emb ?P (lift_acost (1 *m Kgs_step)))"
      by (rule spec_retK) (simp add: wgs_test_value_def better b)
  next
    assume b: "\<not> ?below"
    show "?U \<le> SPECT (emb ?P (lift_acost (1 *m Kgs_step)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF spec_oneK[OF array_upd_spec[OF t] K(2)]], hypsubst)
       apply (rule spec_retK[where n=0])
      by (simp_all add: wgs_test_value_def better b)
  qed
  have outer: "MIf ?better
      (doN { below \<leftarrow> SPECc2 ''icmp_slt'' (<) z fl; MIf below (RETURN (lab,ch,True)) ?U })
      (RETURN (lab,ch,False)) \<le> SPECT (emb ?P (lift_acost ((3 + 1) *m Kgs_step)))"
  proof (rule mif_K[OF _ _ K(4)])
    assume b: ?better
    show "doN { below \<leftarrow> SPECc2 ''icmp_slt'' (<) z fl; MIf below (RETURN (lab,ch,True)) ?U }
        \<le> SPECT (emb ?P (lift_acost (3 *m Kgs_step)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
       apply (rule inner[OF b])
      by simp
  next
    assume b: "\<not> ?better"
    show "RETURN (lab,ch,False) \<le> SPECT (emb ?P (lift_acost (3 *m Kgs_step)))"
      by (rule spec_retK) (simp add: wgs_test_value_def b)
  qed
  show ?thesis unfolding wgs_test_update_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF t K(1)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
     apply (rule outer)
    by simp
qed

lemma wgs_step_spec:
  assumes e: "e < length to" and v: "to ! e < length mb"
    and marked: "mb ! (to ! e) \<Longrightarrow> i < length lab \<and> e < length eid \<and> eid ! e < length cst \<and>
      to ! e < length ix \<and> ix ! (to ! e) < length lab \<and>
      lab ! i + cst ! (eid ! e) \<in> sints LENGTH('l::len2)"
  shows "wgs_step TYPE('l) to eid cst mb ix fl (i,e) lab ch \<le> SPECT (emb
    (\<lambda>r. r = wgs_step_value to eid cst mb ix fl (i,e) lab ch) (lift_acost (14 *m Kgs_step)))"
proof -
  let ?v = "to ! e"
  let ?t = "ix ! ?v"
  let ?z = "lab ! i + cst ! (eid ! e)"
  let ?P = "\<lambda>r. r = wgs_step_value to eid cst mb ix fl (i,e) lab ch"
  let ?B = "doN {
      a \<leftarrow> mop_array_nth lab i;
      j \<leftarrow> mop_array_nth eid e;
      b \<leftarrow> mop_array_nth cst j;
      t \<leftarrow> mop_array_nth ix ?v;
      ASSERT (a + b \<in> sints LENGTH('l));
      z \<leftarrow> SPECc2 ''add'' (+) a b;
      wgs_test_update fl t z lab ch }"
  note K = Kgs_step_parts
  have B: "MIf (mb ! ?v) ?B (RETURN (lab,ch,False)) \<le> SPECT (emb ?P (lift_acost ((11 + 1) *m Kgs_step)))"
  proof (rule mif_K[OF _ _ K(4)])
    assume mark: "mb ! ?v"
    have i: "i < length lab" and j: "e < length eid" and c: "eid ! e < length cst"
      and x: "?v < length ix" and t: "?t < length lab" and fit: "?z \<in> sints LENGTH('l)"
      using marked[OF mark] by blast+
    have U: "wgs_test_update fl ?t ?z lab ch \<le> SPECT (emb ?P (lift_acost (6 *m Kgs_step)))"
      by (rule spec_postK[OF wgs_test_update_spec[OF t]]) (simp add: wgs_step_value_def mark)
    show "?B \<le> SPECT (emb ?P (lift_acost (11 *m Kgs_step)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF nth_K[OF i K(1)]], hypsubst)
       apply (rule spec_bindK[OF nth_K[OF j K(1)]], hypsubst)
       apply (rule spec_bindK[OF nth_K[OF c K(1)]], hypsubst)
       apply (rule spec_bindK[OF nth_K[OF x K(1)]], hypsubst)
       apply (rule spec_assertK[OF fit])
       apply (rule spec_bindK[OF specc2_K[OF K(5)]], hypsubst)
       apply (rule U)
      by simp
  next
    assume mark: "\<not> mb ! ?v"
    show "RETURN (lab,ch,False) \<le> SPECT (emb ?P (lift_acost (11 *m Kgs_step)))"
      by (rule spec_retK) (simp add: wgs_step_value_def mark)
  qed
  show ?thesis unfolding wgs_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF e K(1)]], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF v K(1)]], hypsubst)
     apply (rule B)
    by simp
qed

lemmas wgs_step_llvm = llvm_costed_refinement[OF wgs_step_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wgs_step_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wgs_step_llvm gsm_cons_wgs_step}) then ()
  else error "The Gauss--Seidel edge step depends on an oracle"
\<close>

subsection \<open>Packing the edges scanned by a trial\<close>

abbreviation "wgs_edges_assn TY \<equiv> bkt_assn TY"

lemmas [sepref_fr_rules] = dpush_hfref[OF is_init_snat2] dempty_hfref[OF is_init_snat2]

definition wgs_emit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list
    \<Rightarrow> ((nat \<times> nat) list, ecost) nrest" where
  "wgs_emit TY i e acc = doN {
     ASSERT (length acc + length acc + 1 < max_snat LENGTH('l));
     mop_dpush acc (i,e) }"

definition wgs_edge_row :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> (nat \<times> nat) list \<Rightarrow> ((nat \<times> nat) list, ecost) nrest" where
  "wgs_edge_row TY st vs i acc = doN {
     v \<leftarrow> mop_array_nth vs i;
     a \<leftarrow> mop_array_nth st v;
     ASSERT (v + 1 < max_snat LENGTH('l));
     w \<leftarrow> SPECc2 ''add'' (+) v 1;
     z \<leftarrow> mop_array_nth st w;
     wfor TY a z (wgs_emit TY i) acc }"

definition wgs_edges :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> ((nat \<times> nat) list, ecost) nrest" where
  "wgs_edges TY st vs n = doN {
     acc \<leftarrow> mop_dempty (snat_assn' TY \<times>\<^sub>a snat_assn' TY) TY;
     wfor TY 0 n (wgs_edge_row TY st vs) acc }"

sepref_register "wgs_emit TYPE('l::len2)" "wgs_edge_row TYPE('l::len2)" "wgs_edges TYPE('l::len2)"

sepref_def wgs_emit_impl is "uncurry2 (PR_CONST (wgs_emit TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_edges_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wgs_edges_assn TYPE('l)"
  unfolding PR_CONST_def wgs_emit_def
  by sepref

sepref_def wgs_edge_row_impl is "uncurry3 (PR_CONST (wgs_edge_row TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_edges_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wgs_edges_assn TYPE('l)"
  unfolding PR_CONST_def wgs_edge_row_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wgs_edges_impl is "uncurry2 (PR_CONST (wgs_edges TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wgs_edges_assn TYPE('l)"
  unfolding PR_CONST_def wgs_edges_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kgs_pack :: "(char list, nat) acost" where
  "Kgs_pack = (dpush_acost + for_it_cost) + ((for_exit_cost + mop_array_nth_cost) +
       (cost ''add'' 1 + cost'_narray_new 0))"

lemma Kgs_pack_parts:
  "dpush_acost + for_it_cost \<le> Kgs_pack" "for_exit_cost \<le> Kgs_pack"
  "mop_array_nth_cost \<le> Kgs_pack" "cost ''add'' 1 \<le> Kgs_pack"
  "cost'_narray_new 0 \<le> Kgs_pack" "for_it_cost \<le> Kgs_pack"
  unfolding Kgs_pack_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kgs_pack: "wfR2 Kgs_pack"
  unfolding Kgs_pack_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wgs_edge_row_spec:
  assumes i: "i < length vs" and v: "Suc (vs ! i) < length st"
    and fit: "Suc (vs ! i) < max_snat LENGTH('l::len2)" "st ! Suc (vs ! i) < max_snat LENGTH('l)"
    and order: "st ! (vs ! i) \<le> st ! Suc (vs ! i)"
    and cap: "2 * (length acc + deg st (vs ! i)) + 1 < max_snat LENGTH('l)"
  shows "wgs_edge_row TYPE('l) st vs i acc \<le> SPECT
    (emb (\<lambda>r. r = acc @ map (Pair i) (out_edges st (vs ! i)))
      (lift_acost ((deg st (vs ! i) + 5) *m Kgs_pack)))"
proof -
  let ?u = "vs ! i"
  let ?a = "st ! ?u"
  let ?z = "st ! Suc ?u"
  let ?I = "\<lambda>j s. s = acc @ map (Pair i) [?a..<j]"
  let ?C = Kgs_pack
  have W: "wfor TYPE('l) ?a ?z (wgs_emit TYPE('l) i) acc \<le>
    SPECT (emb (?I ?z) (lift_acost ((sum_list (map (\<lambda>_. 1::nat) [?a..<?z]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF order fit(2), where I = ?I and C = "\<lambda>_. dpush_acost"])
    show "?I ?a acc" by simp
    show "wfR2 dpush_acost" unfolding dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
      by (simp add: wfR2_costmult)
    show "dpush_acost + for_it_cost \<le> 1 *m ?C" by (simp only: costmult_one Kgs_pack_parts(1))
    show "for_exit_cost \<le> ?C" by (rule Kgs_pack_parts(2))
  next
    fix j xs assume j: "?a \<le> j" "j < ?z" and X: "?I j xs"
    have l: "length xs \<le> length acc + deg st ?u"
      using j X by (simp add: deg_def out_edges_def)
    have f: "length xs + length xs + 1 < max_snat LENGTH('l)" using cap l by presburger
    show "wgs_emit TYPE('l) i j xs \<le> SPECT (emb (?I (Suc j)) (lift_acost dpush_acost))"
      unfolding wgs_emit_def
      apply (rule spec_assertK[OF f])
      unfolding mop_dpush_def
      by (rule spec_postK) (use j X in \<open>simp_all add: upt_Suc_append\<close>)
  qed
  have Ws: "wfor TYPE('l) ?a ?z (wgs_emit TYPE('l) i) acc \<le>
    SPECT (emb (?I ?z) (lift_acost ((deg st ?u + 1) *m ?C)))"
    using W by (simp add: sum_list_triv deg_def out_edges_def)
  have v0: "?u < length st" using v by simp
  have V: "mop_array_nth st (?u + 1) \<le>
    SPECT (emb (\<lambda>x. x = st ! Suc ?u) (lift_acost (1 *m ?C)))"
    using nth_K[OF v Kgs_pack_parts(3)] by simp
  show ?thesis
    unfolding wgs_edge_row_def out_edges_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF i Kgs_pack_parts(3)]], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF v0 Kgs_pack_parts(3)]], hypsubst)
     apply (rule spec_assertK, use fit(1) in simp)
     apply (rule spec_bindK[OF specc2_K[OF Kgs_pack_parts(4)]], hypsubst)
     apply (rule spec_bindK[OF V], hypsubst)
     apply (rule Ws)
    by presburger
qed

context signed_rows
begin

lemma wgs_edges_card:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
  shows "length (potential_ops.gs_edges st vs) \<le> length to"
proof -
  have A: "sum_list (map (deg st) [0..<k]) = st ! k - st ! 0" if "k \<le> N" for k
    using that
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have L: "st ! 0 \<le> st ! k" "st ! k \<le> st ! Suc k" using Suc.prems csr(1,2)
      by (simp_all add: sorted_nth_mono)
    then show ?case using Suc by (simp add: deg_def out_edges_def)
  qed
  have "length (potential_ops.gs_edges st vs) = sum (deg st) (set vs)"
    using vs(1) by (simp add: gs_edges_length sum_list_distinct_conv_sum_set)
  also have "\<dots> \<le> sum (deg st) {..<N}" using vs(2) by (intro sum_mono2) auto
  also have "\<dots> = sum_list (map (deg st) [0..<N])"
    by (simp add: sum_list_distinct_conv_sum_set atLeast0LessThan)
  also have "\<dots> \<le> length to" using A[OF order_refl] csr(3) by simp
  finally show ?thesis .
qed

lemma wgs_edges_simr:
  assumes n: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and domain: "set vs \<subseteq> {..<N}" "N < max_snat LENGTH('l)" "length to < max_snat LENGTH('l)"
    and cap: "2 * length (potential_ops.gs_edges st vs) + 1 < max_snat LENGTH('l)"
  shows "simr (=) (3 *m Kgs_pack) (tgs_edges st vs 0 n)
    (wgs_edges TYPE('l) st vs n)"
proof (rule simrI)
  let ?rows = "\<lambda>i. map (Pair i) (out_edges st (vs ! i))"
  let ?prefix = "\<lambda>i. concat (map ?rows [0..<i])"
  let ?c = "\<lambda>i. deg st (vs ! i)"
  let ?C = Kgs_pack
  let ?T = "potential_ops.gs_edges st vs"
  let ?L = "length ?T"
  have packed: "?prefix n = ?T" by (simp only: potential_ops.gs_edges_def n(1))
  have lengths: "\<And>i. length (?rows i) = ?c i" by (simp add: deg_def)
  have extend: "?prefix (Suc i) = ?prefix i @ ?rows i" for i by (simp add: upt_Suc_append)
  have subset: "length (?prefix j) \<le> ?L" if "j \<le> n" for j
  proof -
    have u: "[0..<n] = [0..<j] @ [j..<n]"
      using that by (simp add: upt_add_eq_append[of 0 j "n-j", simplified])
    show ?thesis unfolding packed[symmetric] by (subst u) simp
  qed
  have W: "wfor TYPE('l) 0 n (wgs_edge_row TYPE('l) st vs) [] \<le>
    SPECT (emb (\<lambda>r. r = ?T)
      (lift_acost ((sum_list (map (\<lambda>i. ?c i + 6) [0..<n]) + 1) *m ?C)))"
    unfolding packed[symmetric]
  proof (rule wfor_nrule[OF zero_le n(2), where I = "\<lambda>i r. r = ?prefix i" and C = "\<lambda>i. (?c i + 5) *m ?C"])
    show "[] = ?prefix 0" by simp
    show "wfR2 ((?c i + 5) *m ?C)" for i by (rule wfR2_costmult[OF wfR2_Kgs_pack])
    show "for_exit_cost \<le> ?C" by (rule Kgs_pack_parts(2))
    have le: "for_it_cost \<le> 1 *m ?C" using Kgs_pack_parts(6) by (simp only: costmult_one)
    show "(?c i + 5) *m ?C + for_it_cost \<le> (?c i + 6) *m ?C" for i
    proof -
      have "(?c i + 5) *m ?C + for_it_cost \<le> (?c i + 5) *m ?C + 1 *m ?C"
        by (rule acost_add_mono_nat[OF acost_le_refl le])
      also have "\<dots> = ((?c i + 5) + 1) *m ?C" by (rule costmult_add_left[symmetric])
      also have "\<dots> = (?c i + 6) *m ?C" by (simp add: add.commute)
      finally show ?thesis .
    qed
  next
    fix i xs assume i: "0 \<le> i" "i < n" and X: "xs = ?prefix i"
    have q: "i < length vs" using i unfolding n(1) by simp
    let ?u = "vs ! i"
    have u: "?u < N" using domain(1) nth_mem[OF q] by blast
    have st: "Suc ?u < length st" "Suc ?u < max_snat LENGTH('l)" using u csr(1) domain(2) by simp_all
    have up: "st ! Suc ?u \<le> st ! N"
      by (rule sorted_nth_mono[OF csr(2)]) (use csr(1) u in simp_all)
    have hi: "st ! Suc ?u < max_snat LENGTH('l)" using up csr(3) domain(3) by simp
    have le: "st ! ?u \<le> st ! Suc ?u"
      by (rule sorted_nth_mono[OF csr(2) _ st(1)]) simp
    have l: "length xs + ?c i \<le> ?L" using subset[of "Suc i"] i
      unfolding X extend by (simp add: deg_def)
    have f: "2 * (length xs + ?c i) + 1 < max_snat LENGTH('l)" using l cap by presburger
    show "wgs_edge_row TYPE('l) st vs i xs \<le> SPECT (emb (\<lambda>r. r = ?prefix (Suc i))
        (lift_acost ((?c i + 5) *m ?C)))"
      using wgs_edge_row_spec[OF q st hi le f] unfolding X extend by simp
  qed
  have csum: "sum_list (map (\<lambda>i. ?c i + 6) [0..<n]) = ?L + 6 * n"
    using arg_cong[OF packed, of length] by (simp add: length_concat comp_def deg_def sum_list_addf sum_list_triv)
  have A: "mop_dempty (snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)) TYPE('l) \<le>
    SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m ?C)))"
    by (rule spec_oneK[OF _ Kgs_pack_parts(5)]) (simp add: mop_dempty_def)
  have val: "tval (tgs_edges st vs 0 n) = ?T" and time: "ttime (tgs_edges st vs 0 n) = 2 * n + 2 * ?L + 1"
    using tgs_edges_gs[of st vs] unfolding n(1) by simp_all
  show "wgs_edges TYPE('l) st vs n \<le>
    SPECT (emb (\<lambda>r. r = tval (tgs_edges st vs 0 n)) (lift_acost ((1 + (?L + 6 * n + 1)) *m ?C)))"
    unfolding wgs_edges_def val
    by (rule spec_bindK[OF A], hypsubst, rule W[unfolded csum])
  show "(1 + (?L + 6 * n + 1)) *m ?C \<le> ttime (tgs_edges st vs 0 n) *m (3 *m ?C)"
    unfolding time costmult_assoc by (rule costmult_mono_left) simp
qed

lemmas wgs_edges_llvm = llvm_costed_refinement[OF wgs_edges_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wgs_edges_simr[unfolded simr_def]]

end

subsection \<open>A Gauss--Seidel sweep in CSR order\<close>

text \<open>The backing array stores pairs of a local tail position and a CSR
arc position, in the order of the counted edge list. A floor failure makes
the remaining iterations inert while preserving ownership of the labels.\<close>

definition wgs_pass_body :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow>
    bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> wgstate
    \<Rightarrow> (wgstate, ecost) nrest" where
  "wgs_pass_body TY to eid cst mb ix fl es j x = (case x of (lab,ch,bad) \<Rightarrow>
    MIf bad (RETURN (lab,ch,bad)) (doN {
      p \<leftarrow> mop_dnth es j;
      wgs_step TY to eid cst mb ix fl p lab ch }))"

definition wgs_pass :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow>
    bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> (nat \<times> nat) list \<Rightarrow> int list \<Rightarrow> bool
    \<Rightarrow> (wgstate, ecost) nrest" where
  "wgs_pass TY to eid cst mb ix fl es lab ch = doN {
    ne \<leftarrow> mop_dlen es;
    wfor TY 0 ne (wgs_pass_body TY to eid cst mb ix fl es) (lab,ch,False) }"

sepref_register "wgs_pass_body TYPE('l::len2)" "wgs_pass TYPE('l::len2)"

sepref_def wgs_pass_body_impl is "uncurry8 (PR_CONST (wgs_pass_body TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l::len2))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_int TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgstate_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wgstate_assn TYPE('l)"
  unfolding PR_CONST_def wgs_pass_body_def
  by sepref

sepref_def wgs_pass_impl is "uncurry8 (PR_CONST (wgs_pass TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l::len2))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_int TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_int TYPE('l))\<^sup>d *\<^sub>a bool1_assn\<^sup>k
      \<rightarrow>\<^sub>a wgstate_assn TYPE('l)"
  unfolding PR_CONST_def wgs_pass_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition wgs_layout_fits :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> bool" where
  "wgs_layout_fits to eid cst mb ix n p \<longleftrightarrow> (case p of (i,e) \<Rightarrow>
    e < length to \<and> to ! e < length mb \<and> (mb ! (to ! e) \<longrightarrow>
      i < n \<and> e < length eid \<and> eid ! e < length cst \<and> to ! e < length ix \<and> ix ! (to ! e) < n))"

definition wgs_observe :: "wgstate \<Rightarrow> (int list \<times> bool) option" where
  "wgs_observe x = (case x of (lab,ch,bad) \<Rightarrow> if bad then None else Some (lab,ch))"

definition wgs_advance :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> int \<Rightarrow> nat \<times> nat \<Rightarrow> wgstate \<Rightarrow> wgstate" where
  "wgs_advance to eid cst mb ix fl p x = (case x of (lab,ch,bad) \<Rightarrow>
    if bad then x else wgs_step_value to eid cst mb ix fl p lab ch)"

definition wgs_continue :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> int \<Rightarrow> (nat \<times> nat) list \<Rightarrow> wgstate \<Rightarrow> (int list \<times> bool) option" where
  "wgs_continue to eid cst mb ix fl es x = Option.bind (wgs_observe x) (gsm to eid cst mb ix fl es)"

lemma wgs_continue_cons:
  "wgs_continue to eid cst mb ix fl (p # ps) x =
    wgs_continue to eid cst mb ix fl ps (wgs_advance to eid cst mb ix fl p x)"
proof -
  obtain lab ch bad where x: "x = (lab,ch,bad)" by (cases x rule: prod_cases3)
  obtain lab' ch' bad' where A: "wgs_step_value to eid cst mb ix fl p lab ch = (lab',ch',bad')"
    by (cases "wgs_step_value to eid cst mb ix fl p lab ch" rule: prod_cases3)
  show ?thesis unfolding x by (simp add: wgs_continue_def wgs_observe_def wgs_advance_def gsm_cons_wgs_step A)
qed

definition wgs_frame :: "int \<Rightarrow> nat \<Rightarrow> wgstate \<Rightarrow> bool" where
  "wgs_frame fl n x \<longleftrightarrow> length (fst x) = n \<and> (\<forall>y\<in>set (fst x). fl \<le> y \<and> y \<le> 0)"

lemma wgs_test_range:
  assumes range: "\<forall>y\<in>set lab. fl \<le> y \<and> y \<le> 0" and t: "t < length lab"
  shows "wgs_frame fl (length lab) (wgs_test_value fl t z lab ch)"
proof -
  have old: "lab ! t \<le> 0" using range nth_mem[OF t] by blast
  show ?thesis using range old
    by (auto simp: wgs_frame_def wgs_test_value_def split: if_splits dest: set_update_subset_insert[THEN subsetD])
qed

lemma wgs_advance_frame:
  assumes layout: "wgs_layout_fits to eid cst mb ix n p" and frame: "wgs_frame fl n x"
  shows "wgs_frame fl n (wgs_advance to eid cst mb ix fl p x)"
proof -
  obtain i e where p: "p = (i,e)" by (cases p)
  obtain lab ch bad where x: "x = (lab,ch,bad)" by (cases x rule: prod_cases3)
  have L: "length lab = n" and V: "\<forall>y\<in>set lab. fl \<le> y \<and> y \<le> 0"
    using frame unfolding x wgs_frame_def by simp_all
  have t: "mb ! (to ! e) \<Longrightarrow> ix ! (to ! e) < length lab"
    using layout unfolding p wgs_layout_fits_def L by simp
  show ?thesis unfolding p x wgs_advance_def wgs_step_value_def prod.case
    using L V wgs_test_range[OF V t, unfolded L]
    unfolding wgs_frame_def
    by (simp split: if_splits)
qed

lemma wgs_candidate_fit:
  assumes i: "i < length lab" and j: "j < length cst"
    and range: "\<forall>y\<in>set lab. fl \<le> y \<and> y \<le> 0"
    and W: "nat \<bar>fl\<bar> + mag cst < max_snat LENGTH('l::len2)"
  shows "lab ! i + cst ! j \<in> sints LENGTH('l)"
proof -
  have li: "fl \<le> lab ! i" "lab ! i \<le> 0" using range nth_mem[OF i] by blast+
  have fl: "fl \<le> 0" using li by linarith
  have l: "\<bar>lab ! i\<bar> \<le> \<bar>fl\<bar>" using li fl by (simp add: abs_of_nonpos)
  have c: "\<bar>cst ! j\<bar> \<le> int (mag cst)"
    using mag_nth_le[OF order_refl j] by (auto simp: mag_int_le abs_le_iff; linarith)
  have z: "\<bar>lab ! i + cst ! j\<bar> \<le> \<bar>fl\<bar> + int (mag cst)"
    by (rule order_trans[OF abs_triangle_ineq add_mono[OF l c]])
  have "int (nat \<bar>fl\<bar> + mag cst) < int (max_snat LENGTH('l))" using W by simp
  then have w: "\<bar>fl\<bar> + int (mag cst) < int (max_snat LENGTH('l))" by simp
  show ?thesis by (rule wsints[OF le_less_trans[OF z w]])
qed

lemma wgs_step_from_layout:
  assumes P: "wgs_layout_fits to eid cst mb ix (length lab) p"
    and F: "\<forall>y\<in>set lab. fl \<le> y \<and> y \<le> 0"
    and W: "nat \<bar>fl\<bar> + mag cst < max_snat LENGTH('l::len2)"
  shows "wgs_step TYPE('l) to eid cst mb ix fl p lab ch \<le> SPECT (emb
    (\<lambda>r. r = wgs_step_value to eid cst mb ix fl p lab ch) (lift_acost (14 *m Kgs_step)))"
proof -
  obtain i e where p: "p = (i,e)" by (cases p)
  have e: "e < length to" and v: "to ! e < length mb"
    using P unfolding p wgs_layout_fits_def by simp_all
  show ?thesis unfolding p
  proof (rule wgs_step_spec[OF e v])
    assume m: "mb ! (to ! e)"
    then have I: "i < length lab" "e < length eid" "eid ! e < length cst"
      "to ! e < length ix" "ix ! (to ! e) < length lab"
      using P unfolding p wgs_layout_fits_def by simp_all
    show "i < length lab \<and> e < length eid \<and> eid ! e < length cst \<and>
      to ! e < length ix \<and> ix ! (to ! e) < length lab \<and>
      lab ! i + cst ! (eid ! e) \<in> sints LENGTH('l)"
      using I wgs_candidate_fit[OF I(1,3) F W] by blast
  qed
qed

definition Kgs_base :: "(char list, nat) acost" where
  "Kgs_base = Kgs_step + (for_it_cost + for_exit_cost)"

lemma Kgs_base_parts:
  "Kgs_step \<le> Kgs_base" "mop_array_nth_cost \<le> Kgs_base" "cost ''if'' 1 \<le> Kgs_base"
  "for_it_cost \<le> Kgs_base" "for_exit_cost \<le> Kgs_base"
proof -
  show K: "Kgs_step \<le> Kgs_base"
    unfolding Kgs_base_def by (rule acost_le_add_right_trans[OF acost_le_refl])
  show "mop_array_nth_cost \<le> Kgs_base" "cost ''if'' 1 \<le> Kgs_base"
    by (rule acost_le_trans_nat[OF Kgs_step_parts(1) K], rule acost_le_trans_nat[OF Kgs_step_parts(4) K])
  show "for_it_cost \<le> Kgs_base"
    unfolding Kgs_base_def by (rule acost_le_add_left_trans[OF acost_le_add_right_trans[OF acost_le_refl]])
  show "for_exit_cost \<le> Kgs_base"
    unfolding Kgs_base_def by (rule acost_le_add_left_trans[OF acost_le_add_left])
qed

lemma wfR2_Kgs_base: "wfR2 Kgs_base"
  unfolding Kgs_base_def for_it_cost_def for_exit_cost_def using wfR2_Kgs_step by simp

lemma wgs_pass_body_spec:
  assumes j: "j < length es" and P: "wgs_layout_fits to eid cst mb ix n (es ! j)"
    and F: "wgs_frame fl n x" and W: "nat \<bar>fl\<bar> + mag cst < max_snat LENGTH('l::len2)"
  shows "wgs_pass_body TYPE('l) to eid cst mb ix fl es j x \<le> SPECT (emb
    (\<lambda>r. r = wgs_advance to eid cst mb ix fl (es ! j) x) (lift_acost (16 *m Kgs_base)))"
proof -
  obtain lab ch bad where x: "x = (lab,ch,bad)" by (cases x rule: prod_cases3)
  have L: "length lab = n" and V: "\<forall>y\<in>set lab. fl \<le> y \<and> y \<le> 0"
    using F unfolding x wgs_frame_def by simp_all
  let ?R = "\<lambda>r. r = wgs_advance to eid cst mb ix fl (es ! j) (lab,ch,bad)"
  note K = Kgs_base_parts
  have S: "wgs_step TYPE('l) to eid cst mb ix fl (es ! j) lab ch \<le> SPECT (emb
      (\<lambda>r. r = wgs_step_value to eid cst mb ix fl (es ! j) lab ch) (lift_acost (14 *m Kgs_base)))"
    by (rule spec_weaken[OF wgs_step_from_layout[OF P[folded L] V W] costmult_mono_right[OF K(1)]])
  let ?B = "doN { p \<leftarrow> mop_dnth es j; wgs_step TYPE('l) to eid cst mb ix fl p lab ch }"
  have B: "MIf bad (RETURN (lab,ch,bad)) ?B \<le> SPECT (emb ?R (lift_acost ((15 + 1) *m Kgs_base)))"
  proof (rule mif_K[OF _ _ K(3)])
    assume bad: bad
    show "RETURN (lab,ch,bad) \<le> SPECT (emb ?R (lift_acost (15 *m Kgs_base)))"
      by (rule spec_retK) (simp add: wgs_advance_def bad)
  next
    assume bad: "\<not> bad"
    show "?B \<le> SPECT (emb ?R (lift_acost (15 *m Kgs_base)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF spec_oneK[OF Radix_W.dnth_spec[OF j] K(2)]], hypsubst)
       apply (rule spec_postK[OF S])
      by (simp_all add: wgs_advance_def bad)
  qed
  show ?thesis unfolding x wgs_pass_body_def prod.case using B by simp
qed

lemma wgs_continue_empty [simp]: "wgs_continue to eid cst mb ix fl [] x = wgs_observe x"
  unfolding wgs_continue_def by (cases "wgs_observe x") simp_all

definition Kgs_pass :: "(char list, nat) acost" where "Kgs_pass = 3 *m Kgs_base"

lemma wfR2_Kgs_pass: "wfR2 Kgs_pass"
  unfolding Kgs_pass_def by (rule wfR2_costmult[OF wfR2_Kgs_base])

lemma wgs_pass_simr:
  assumes es: "length es < max_snat LENGTH('l::len2)"
    and layout: "\<And>p. p \<in> set es \<Longrightarrow> wgs_layout_fits to eid cst mb ix (length lab) p"
    and range: "\<forall>y\<in>set lab. fl \<le> y \<and> y \<le> 0"
    and widths: "nat \<bar>fl\<bar> + mag cst < max_snat LENGTH('l)"
  shows "simr (\<lambda>r x. wgs_observe r = x \<and> wgs_frame fl (length lab) r) Kgs_pass
    (tgs_pass to eid cst mb ix fl es lab ch) (wgs_pass TYPE('l) to eid cst mb ix fl es lab ch)"
proof -
  let ?g = "gsm to eid cst mb ix fl es (lab,ch)"
  let ?I = "\<lambda>j s. wgs_frame fl (length lab) s \<and>
    wgs_continue to eid cst mb ix fl (drop j es) s = ?g"
  let ?K = "Kgs_base"
  have W: "wfor TYPE('l) 0 (length es) (wgs_pass_body TYPE('l) to eid cst mb ix fl es) (lab,ch,False)
    \<le> SPECT (emb (?I (length es)) (lift_acost
      (sum_list (map (\<lambda>_. 16 *m ?K + for_it_cost) [0..<length es]) + for_exit_cost)))"
  proof (rule wfor_rule[OF zero_le es, where I = ?I and C = "\<lambda>_. 16 *m ?K"])
    show "?I 0 (lab,ch,False)" using range by (simp add: wgs_frame_def wgs_continue_def wgs_observe_def)
    show "wfR2 (16 *m ?K)" by (rule wfR2_costmult[OF wfR2_Kgs_base])
  next
    fix j s
    assume j: "0 \<le> j" "j < length es" and I: "?I j s"
    have f: "wgs_frame fl (length lab) s" using I by simp
    have p: "wgs_layout_fits to eid cst mb ix (length lab) (es ! j)"
      by (rule layout[OF nth_mem[OF j(2)]])
    let ?s = "wgs_advance to eid cst mb ix fl (es ! j) s"
    have F: "wgs_frame fl (length lab) ?s" by (rule wgs_advance_frame[OF p f])
    have D: "drop j es = es ! j # drop (Suc j) es" by (rule Cons_nth_drop_Suc[symmetric, OF j(2)])
    have "wgs_continue to eid cst mb ix fl (drop j es) s = ?g" using I by simp
    then have A: "?I (Suc j) ?s" unfolding D wgs_continue_cons using F by simp
    show "wgs_pass_body TYPE('l) to eid cst mb ix fl es j s \<le> SPECT (emb (?I (Suc j)) (lift_acost (16 *m ?K)))"
      by (rule spec_postK[OF wgs_pass_body_spec[OF j(2) p f widths]]) (simp add: A)
  qed
  have "16 *m ?K + for_it_cost \<le> (16 + 1) *m ?K"
    by (subst costmult_add_left, rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kgs_base_parts(4))
  then have it: "16 *m ?K + for_it_cost \<le> 17 *m ?K"
    by simp
  have bound: "length es *m (16 *m ?K + for_it_cost) + for_exit_cost \<le> (17 * length es + 1) *m ?K"
    by (rule linear_cost[OF it]) (simp only: costmult_one Kgs_base_parts(5))
  have count: "17 * length es + 1 \<le> ttime (tgs_pass to eid cst mb ix fl es lab ch) * 3"
    by (simp only: tgs_pass_time; presburger)
  have bound': "(17 * length es + 1) *m ?K \<le> ttime (tgs_pass to eid cst mb ix fl es lab ch) *m Kgs_pass"
    unfolding Kgs_pass_def costmult_assoc by (rule costmult_mono_left[OF count])
  have C: "wgs_pass TYPE('l) to eid cst mb ix fl es lab ch \<le> SPECT (emb (?I (length es))
      (lift_acost (ttime (tgs_pass to eid cst mb ix fl es lab ch) *m Kgs_pass)))"
    unfolding wgs_pass_def mop_dlen_bind
    by (rule spec_weaken[OF _ acost_le_trans_nat[OF bound bound']]) (use W in \<open>simp add: sum_list_const_acost\<close>)
  show ?thesis unfolding simr_def
    by (rule spec_postK[OF C]) auto
qed

lemmas wgs_pass_llvm = llvm_costed_refinement[OF wgs_pass_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wgs_pass_simr[unfolded simr_def]]

subsection \<open>Fitting the packed edge list of a region\<close>

lemma wgs_gs_edges_layout:
  assumes st: "length st = Suc N" "sorted st" "st ! N = length to"
    and to: "\<And>e. e < length to \<Longrightarrow> to ! e < N"
    and eid: "length eid = length to" "\<And>e. e < length eid \<Longrightarrow> eid ! e < length cst"
    and vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and mb: "length mb = N" "\<And>v. v < N \<Longrightarrow> mb ! v \<longleftrightarrow> v \<in> set vs"
    and ix: "length a = N" and p: "p \<in> set (potential_ops.gs_edges st vs)"
  shows "wgs_layout_fits to eid cst mb (potential_ops.region vs a) (length vs) p"
proof -
  obtain i e where p': "p = (i,e)" by (cases p)
  have i: "i < length vs" and o: "e \<in> set (out_edges st (vs ! i))"
    using p unfolding p' by (auto simp: potential_ops.gs_edges_def)
  have v: "vs ! i < N" using vs(2) nth_mem[OF i] by blast
  have "e < st ! Suc (vs ! i)" using o by (simp add: out_edges_def)
  also have "st ! Suc (vs ! i) \<le> st ! N"
    by (rule sorted_nth_mono[OF st(2)]) (use v st(1) in simp_all)
  finally have e: "e < length to" unfolding st(3) .
  have et: "e < length eid" using e unfolding eid(1) .
  have dest: "to ! e < N" by (rule to[OF e])
  note R = potential_ops.region_props[OF vs ix]
  have idx: "potential_ops.region vs a ! (to ! e) < length vs" if mark: "mb ! (to ! e)"
  proof -
    have "to ! e \<in> set vs" using mark mb(2)[OF dest] by simp
    then obtain j where j: "j < length vs" "to ! e = vs ! j" by (auto simp: in_set_conv_nth)
    show ?thesis unfolding j(2) R(2)[OF j(1)] by (rule j(1))
  qed
  show ?thesis unfolding p' wgs_layout_fits_def prod.case
    using e dest et i idx eid(2)[OF et] R(1) mb(1) by simp
qed

lemma wgs_pass_region_simr:
  assumes st: "length st = Suc N" "sorted st" "st ! N = length to"
    and to: "\<And>e. e < length to \<Longrightarrow> to ! e < N"
    and eid: "length eid = length to" "\<And>e. e < length eid \<Longrightarrow> eid ! e < length cst"
    and vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and mb: "length mb = N" "\<And>v. v < N \<Longrightarrow> mb ! v \<longleftrightarrow> v \<in> set vs"
    and ix: "length a = N"
    and ne: "length (potential_ops.gs_edges st vs) < max_snat LENGTH('l::len2)"
    and L: "length lab = length vs" and range: "\<forall>y\<in>set lab. fl \<le> y \<and> y \<le> 0"
    and widths: "nat \<bar>fl\<bar> + mag cst < max_snat LENGTH('l)"
  shows "simr (\<lambda>r x. wgs_observe r = x \<and> wgs_frame fl (length lab) r) Kgs_pass
    (tgs_pass to eid cst mb (potential_ops.region vs a) fl (potential_ops.gs_edges st vs) lab ch)
    (wgs_pass TYPE('l) to eid cst mb (potential_ops.region vs a) fl (potential_ops.gs_edges st vs) lab ch)"
  by (rule wgs_pass_simr[OF ne _ range widths])
    (simp only: L, rule wgs_gs_edges_layout[OF st to eid vs mb ix], assumption)

lemmas wgs_pass_region_llvm = llvm_costed_refinement[OF wgs_pass_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wgs_pass_region_simr[unfolded simr_def]]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wgs_pass_simr wgs_pass_llvm wgs_pass_region_simr wgs_pass_region_llvm}) then ()
  else error "The Gauss--Seidel pass depends on an oracle"
\<close>

subsection \<open>The trial's Gauss--Seidel round controller\<close>

type_synonym wgs_round_state = "nat \<times> bool \<times> bool \<times> bool \<times> int list"
type_synonym wgs_round_out = "bool \<times> bool \<times> int list"

abbreviation "wgs_round_state_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a wgs_int TY"
abbreviation "wgs_round_out_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a wgs_int TY"

definition wgs_run_guard :: "wgs_round_state \<Rightarrow> (bool, ecost) nrest" where
  "wgs_run_guard s = (case s of (_,active,_,_,_) \<Rightarrow> RETURN active)"

definition wgs_run_body :: "(int list \<Rightarrow> (wgstate,ecost) nrest) \<Rightarrow> wgs_round_state
    \<Rightarrow> (wgs_round_state, ecost) nrest" where
  "wgs_run_body H s = (case s of (k, active, bad, done, lab) \<Rightarrow> doN {
     (lab,ch,f) \<leftarrow> H lab;
     MIf f (RETURN (k,False,True,False,lab)) (MIf ch (doN {
       ASSERT (0 < k);
       k \<leftarrow> SPECc2 ''sub'' (-) k 1;
       active \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 k;
       RETURN (k,active,False,False,lab) }) (RETURN (k,False,False,True,lab))) })"

definition wgs_run_row :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list
    \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> (nat \<times> nat) list \<Rightarrow> wgs_round_state
    \<Rightarrow> (wgs_round_state, ecost) nrest" where
  "wgs_run_row TY to eid cst mb ix fl es = wgs_run_body (\<lambda>lab. wgs_pass TY to eid cst mb ix fl es lab False)"

definition wgs_run :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list
    \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> int list
    \<Rightarrow> (wgs_round_out, ecost) nrest" where
  "wgs_run TY to eid cst mb ix fl es k lab = doN {
     active \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 k;
     (k,active,bad,done,lab) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) wgs_run_guard
       (wgs_run_row TY to eid cst mb ix fl es) (k,active,False,False,lab);
     RETURN (bad,done,lab) }"

definition wgs_run_observe :: "wgs_round_out \<Rightarrow> potential_ops.gres" where
  "wgs_run_observe r = (case r of (bad,done,lab) \<Rightarrow> if bad then potential_ops.GNeg
      else if done then potential_ops.GDone lab else potential_ops.GMore)"

sepref_register wgs_run_guard "wgs_run_row TYPE('l::len2)" "wgs_run TYPE('l::len2)"

sepref_def wgs_run_guard_impl is "wgs_run_guard"
  :: "(wgs_round_state_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wgs_run_guard_def by sepref

sepref_def wgs_run_row_impl is "uncurry7 (PR_CONST (wgs_run_row TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l::len2))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_int TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
    *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_round_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wgs_round_state_assn TYPE('l)"
  unfolding PR_CONST_def wgs_run_row_def wgs_run_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wgs_run_impl is "uncurry8 (PR_CONST (wgs_run TYPE('l::len2)))"
  :: "(wgs_nat TYPE('l::len2))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (wgs_int TYPE('l))\<^sup>k
    *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
    *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wgs_int TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wgs_round_out_assn TYPE('l)"
  unfolding PR_CONST_def wgs_run_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition wgs_run_cost :: "(char list, nat) acost" where
  "wgs_run_cost = Kgs_pass + ((cost ''if'' 1 + cost ''call'' 1) + (cost ''icmp_slt'' 1 + cost ''sub'' 1))"

lemma wgs_run_cost_parts:
   "Kgs_pass \<le> wgs_run_cost" "cost ''if'' 1 \<le> wgs_run_cost"
   "cost ''icmp_slt'' 1 \<le> wgs_run_cost" "cost ''sub'' 1 \<le> wgs_run_cost"
   "cost ''if'' 1 + cost ''call'' 1 \<le> wgs_run_cost"
  unfolding wgs_run_cost_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_wgs_run_cost: "wfR2 wgs_run_cost"
  unfolding wgs_run_cost_def by (simp add: wfR2_Kgs_pass)

definition wgs_run_next :: "nat \<Rightarrow> wgstate \<Rightarrow> wgs_round_state" where
  "wgs_run_next k x = (case x of (lab,ch,f) \<Rightarrow> if f then (k,False,True,False,lab)
     else if ch then (k-1,0<k-1,False,False,lab) else (k,False,False,True,lab))"

lemma wgs_run_branch_spec:
  assumes k: "0 < k"
  shows "MIf f (RETURN (k,False,True,False,lab)) (MIf ch (doN {
       ASSERT (0 < k);
       k \<leftarrow> SPECc2 ''sub'' (-) k 1;
       a \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 k;
       RETURN (k,a,False,False,lab) }) (RETURN (k,False,False,True,lab))) \<le>
    SPECT (emb (\<lambda>s. s = wgs_run_next k (lab,ch,f)) (lift_acost (4 *m wgs_run_cost)))"
proof -
  let ?C = wgs_run_cost
  let ?P = "\<lambda>s. s = wgs_run_next k (lab,ch,f)"
  let ?body = "doN { ASSERT (0 < k); j \<leftarrow> SPECc2 ''sub'' (-) k 1;
       a \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 j; RETURN (j,a,False,False,lab) }"
  have A: "?body \<le> SPECT (emb ?P (lift_acost (2 *m ?C)))" if "\<not> f" ch
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF k])
     apply (rule spec_bindK[OF specc2_K[OF wgs_run_cost_parts(4)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF wgs_run_cost_parts(3)]], hypsubst)
     apply (rule spec_retK[where n=0])
    using that by (simp_all add: wgs_run_next_def)
  have B: "RETURN (k,False,False,True,lab) \<le> SPECT (emb ?P (lift_acost (2 *m ?C)))" if "\<not> f" "\<not> ch"
    by (rule spec_retK) (use that in \<open>simp add: wgs_run_next_def\<close>)
  have C: "MIf ch ?body (RETURN (k,False,False,True,lab)) \<le> SPECT (emb ?P (lift_acost ((2 + 1) *m ?C)))"
    if "\<not> f" by (rule mif_K[OF A[OF that] B[OF that] wgs_run_cost_parts(2)])
  have D: "RETURN (k,False,True,False,lab) \<le> SPECT (emb ?P (lift_acost ((2 + 1) *m ?C)))" if f
    by (rule spec_retK) (use that in \<open>simp add: wgs_run_next_def\<close>)
  show ?thesis using mif_K[OF D C wgs_run_cost_parts(2)] by simp
qed

lemma wgs_run_body_spec:
  assumes k: "0 < k"
    and H: "H lab \<le> SPECT (emb P (lift_acost (t *m Kgs_pass)))"
  shows "wgs_run_body H (k,a,b,d,lab) \<le>
    SPECT (emb (\<lambda>s. \<exists>x. P x \<and> s = wgs_run_next k x) (lift_acost ((t + 4) *m wgs_run_cost)))"
  unfolding wgs_run_body_def prod.case
proof (rule spec_bindK[OF spec_weaken[OF H costmult_mono_right[OF wgs_run_cost_parts(1)]]])
  fix x assume P: "P x"
  obtain ls ch f where X: "x = (ls,ch,f)" by (cases x) auto
  show "(case x of (lab,ch,f) \<Rightarrow>
    MIf f (RETURN (k,False,True,False,lab)) (MIf ch (doN {
       ASSERT (0 < k); k \<leftarrow> SPECc2 ''sub'' (-) k 1;
       a \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 k;
       RETURN (k,a,False,False,lab) }) (RETURN (k,False,False,True,lab)))) \<le>
    SPECT (emb (\<lambda>s. \<exists>x. P x \<and> s = wgs_run_next k x) (lift_acost (4 *m wgs_run_cost)))"
    unfolding X prod.case
    by (rule spec_postK[OF wgs_run_branch_spec[OF k]]) (use P X in blast)
qed

definition wgs_running :: "wgs_round_state \<Rightarrow> bool" where
  "wgs_running s = (case s of (k,a,b,d,l) \<Rightarrow> a)"

definition wgs_run_out :: "wgs_round_state \<Rightarrow> wgs_round_out" where
  "wgs_run_out s = (case s of (k,a,b,d,l) \<Rightarrow> (b,d,l))"

definition wgs_run_ok :: "int \<Rightarrow> nat \<Rightarrow> wgs_round_state \<Rightarrow> bool" where
  "wgs_run_ok fl n s = (case s of (k,a,b,d,l) \<Rightarrow>
     a = (0 < k \<and> \<not> b \<and> \<not> d) \<and> wgs_frame fl n (l,False,False))"

lemma wgs_run_guard_spec:
  "wgs_run_guard s \<le> SPECT [wgs_running s \<mapsto> lift_acost 0]"
  by (cases s) (simp add: split_beta wgs_run_guard_def wgs_running_def RETURNT_def lift_acost_zero le_fun_def fun_upd_def)

lemma wgs_run_next_ok:
  "wgs_frame fl n x \<Longrightarrow> wgs_run_ok fl n (wgs_run_next k x)"
  by (cases x) (auto simp: split_beta wgs_run_next_def wgs_run_ok_def wgs_frame_def)

locale wgs_counted =
  fixes to eid :: "nat list" and cst :: "int list" and mb :: "bool list" and ix :: "nat list"
    and fl :: int and es :: "(nat \<times> nat) list"
begin

abbreviation "RGS \<equiv> rgs to eid cst mb ix fl es"
abbreviation "GPass l \<equiv> tgs_pass to eid cst mb ix fl es l False"

definition wgs_run_answer :: "wgs_round_state \<Rightarrow> potential_ops.gres" where
  "wgs_run_answer s = (case s of (k,a,b,d,l) \<Rightarrow>
      if b \<or> d then wgs_run_observe (b,d,l) else tval (RGS k l))"

definition wgs_run_left :: "wgs_round_state \<Rightarrow> nat" where
  "wgs_run_left s = (case s of (k,a,b,d,l) \<Rightarrow> if b \<or> d then 0 else ttime (RGS k l))"

lemma wgs_run_model:
  assumes k: "0 < k" and P: "wgs_observe x = tval (GPass l)"
  shows "wgs_run_answer (wgs_run_next k x) = tval (RGS k l)"
    "ttime (RGS k l) = ttime (GPass l) + wgs_run_left (wgs_run_next k x)"
proof -
  obtain j where J: "k = Suc j"
  proof (cases k)
    case 0 then show thesis using k by simp
  next
    case (Suc j) then show thesis by (rule that)
  qed
  obtain ls ch f where X: "x = (ls,ch,f)" by (cases x) auto
  have E: "tval (GPass l) = (if f then None else Some (ls,ch))" using P unfolding X wgs_observe_def by simp
  show "wgs_run_answer (wgs_run_next k x) = tval (RGS k l)"
    unfolding J X wgs_run_next_def prod.case
    by (cases f; cases ch; simp add: E wgs_run_answer_def wgs_run_observe_def del: tgs_pass_val)
  show "ttime (RGS k l) = ttime (GPass l) + wgs_run_left (wgs_run_next k x)"
    unfolding J X wgs_run_next_def prod.case
    by (cases f; cases ch; simp add: E wgs_run_left_def del: tgs_pass_val)
qed

lemma wgs_run_exit:
  assumes "wgs_run_ok fl n s" "\<not> wgs_running s"
  shows "wgs_run_answer s = wgs_run_observe (wgs_run_out s)"
  using assms by (cases s) (auto simp: split_beta wgs_run_ok_def wgs_run_answer_def wgs_running_def
      wgs_run_out_def wgs_run_observe_def)

theorem wgs_run_from_pass:
  assumes H: "\<And>ls. length ls = n \<Longrightarrow> (\<forall>y\<in>set ls. fl \<le> y \<and> y \<le> 0) \<Longrightarrow>
    simr (\<lambda>x y. wgs_observe x = y \<and> wgs_frame fl n x) Kgs_pass (GPass ls)
      (wgs_pass TYPE('l::len2) to eid cst mb ix fl es ls False)"
    and I0: "length lab = n" "\<forall>y\<in>set lab. fl \<le> y \<and> y \<le> 0"
  shows "wgs_run TYPE('l) to eid cst mb ix fl es k lab \<le>
    SPECT (emb (\<lambda>r. wgs_run_observe r = tval (RGS k lab))
      (lift_acost ((4 * ttime (RGS k lab) + 2) *m wgs_run_cost)))"
proof -
  let ?C = wgs_run_cost
  let ?R = "\<lambda>r. wgs_run_observe r = tval (RGS k lab)"
  let ?I = "\<lambda>s. wgs_run_ok fl n s \<and> wgs_run_answer s = tval (RGS k lab)"
  let ?P = "\<lambda>s. (4 * wgs_run_left s) *m ?C"
  let ?Q = "cost ''if'' 1 + cost ''call'' 1"
  let ?c = "6 * length es + 2"
  let ?D = "(?c + 4) *m ?C"
  let ?s = "(k,0<k,False,False,lab)"
  let ?body = "wgs_run_row TYPE('l) to eid cst mb ix fl es"
  let ?W = "monadic_WHILEIT (\<lambda>_. True) wgs_run_guard ?body ?s"
  have L: "?W \<le> SPECT (emb (\<lambda>s. ?I s \<and> \<not> wgs_running s) (lift_acost (?P ?s + ?Q)))"
  proof (rule while_rule[where I="?I" and g=wgs_running and E="?P" and Cc=0 and B="\<lambda>_. ?D", simplified add_0_left])
    show "?I ?s" using I0 by (simp add: wgs_run_answer_def wgs_run_ok_def wgs_frame_def)
    show "wfR2 (?P s)" for s by (rule wfR2_costmult[OF wfR2_wgs_run_cost])
    show "wgs_run_guard s \<le> SPECT [wgs_running s \<mapsto> lift_acost 0]" if "?I s" for s by (rule wgs_run_guard_spec)
  next
    fix s assume I: "?I s" and go: "wgs_running s"
    obtain j a b d ls where S: "s = (j,a,b,d,ls)" by (cases s) auto
    have j: "0 < j" and b: "\<not> b" "\<not> d" and l: "length ls = n" and rng: "\<forall>y\<in>set ls. fl \<le> y \<and> y \<le> 0"
      using I go unfolding S by (auto simp: wgs_running_def wgs_run_ok_def wgs_frame_def)
    let ?post = "\<lambda>x. wgs_observe x = tval (GPass ls) \<and> wgs_frame fl n x"
    have GS: "wgs_pass TYPE('l) to eid cst mb ix fl es ls False \<le> SPECT (emb ?post (lift_acost (?c *m Kgs_pass)))"
      using H[OF l rng] unfolding simr_def by simp
    have M: "?body s \<le> SPECT (emb (\<lambda>s'. \<exists>x. ?post x \<and> s' = wgs_run_next j x) (lift_acost ?D))"
      unfolding S wgs_run_row_def by (rule wgs_run_body_spec[OF j], rule GS)
    have after: "?I t" "?P t + (?D + cost ''if'' 1 + cost ''call'' 1) \<le> ?P s"
      if Q: "?post x" and T: "t = wgs_run_next j x" for t x
    proof -
      note C = wgs_run_model[OF j conjunct1[OF Q]]
      have yes: "wgs_run_ok fl n t" unfolding T by (rule wgs_run_next_ok[OF conjunct2[OF Q]])
      show "?I t" using I C(1) yes unfolding T S by (simp add: b wgs_run_answer_def del: wgs_run_next_def)
      have p: "wgs_run_left s = ?c + wgs_run_left t"
        using C(2) unfolding S T by (simp add: b wgs_run_left_def del: wgs_run_next_def)
      have ar: "4 * wgs_run_left t + (?c + 4) + 1 \<le> 4 * wgs_run_left s"
        unfolding p by presburger
      have "?P t + (?D + cost ''if'' 1 + cost ''call'' 1) = ?P t + (?D + ?Q)"
        by (simp add: add.assoc)
      also have "\<dots> \<le> ?P t + (?D + 1 *m ?C)"
        by (intro acost_add_mono_nat acost_le_refl) (simp only: costmult_one wgs_run_cost_parts(5))
      also have "\<dots> = (4 * wgs_run_left t + (?c + 4) + 1) *m ?C"
        by (simp only: costmult_add_left add.assoc)
      also have "\<dots> \<le> ?P s" by (rule costmult_mono_left[OF ar])
      finally show "?P t + (?D + cost ''if'' 1 + cost ''call'' 1) \<le> ?P s" .
    qed
    show "?body s \<le> SPECT (emb (\<lambda>s'. ?I s' \<and>
      ?P s' + (?D + cost ''if'' 1 + cost ''call'' 1) \<le> ?P s) (lift_acost ?D))"
      by (rule spec_postK[OF M]) (use after in blast)
  qed
  have start: "wgs_run_left ?s = ttime (RGS k lab)" by (simp add: wgs_run_left_def)
  have G: "?P ?s + ?Q \<le> (4 * ttime (RGS k lab) + 1) *m ?C"
  proof -
    have q: "?Q \<le> 1 *m ?C" using wgs_run_cost_parts(5) by (simp only: costmult_one)
    have "?P ?s + ?Q \<le> ?P ?s + 1 *m ?C" by (rule acost_add_mono_nat[OF acost_le_refl q])
    also have "\<dots> = (4 * ttime (RGS k lab) + 1) *m ?C"
      unfolding start by (rule costmult_add_left[symmetric])
    finally show ?thesis .
  qed
  have T: "doN { (k,a,b,d,lab) \<leftarrow> ?W; RETURN (b,d,lab) } \<le>
    SPECT (emb ?R (lift_acost (((4 * ttime (RGS k lab) + 1) + 0) *m ?C)))"
  proof (rule spec_bindK[OF spec_weaken[OF L G]])
    fix s assume E: "?I s \<and> \<not> wgs_running s"
    have OK: "wgs_run_ok fl n s" and stop: "\<not> wgs_running s" using E by simp_all
    have Q: "?R (wgs_run_out s)" using wgs_run_exit[OF OK stop] E by simp
    obtain j a b d ls where S: "s = (j,a,b,d,ls)" by (cases s) auto
    show "(case s of (k,a,b,d,lab) \<Rightarrow> RETURN (b,d,lab)) \<le>
      SPECT (emb ?R (lift_acost (0 *m ?C)))"
      unfolding S prod.case
      by (rule spec_retK) (use Q[unfolded S wgs_run_out_def prod.case] in simp)
  qed
  show ?thesis unfolding wgs_run_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF wgs_run_cost_parts(3)]], hypsubst)
     apply (rule T)
    by presburger
qed

end

theorem wgs_run_region_spec:
  assumes st: "length st = Suc N" "sorted st" "st ! N = length to"
    and to: "\<And>e. e < length to \<Longrightarrow> to ! e < N"
    and eid: "length eid = length to" "\<And>e. e < length eid \<Longrightarrow> eid ! e < length cst"
    and vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and mb: "length mb = N" "\<And>v. v < N \<Longrightarrow> mb ! v \<longleftrightarrow> v \<in> set vs"
    and ix: "length a = N"
    and ne: "length (potential_ops.gs_edges st vs) < max_snat LENGTH('l::len2)"
    and L: "length lab = length vs" and range: "\<forall>y\<in>set lab. fl \<le> y \<and> y \<le> 0"
    and widths: "nat \<bar>fl\<bar> + mag cst < max_snat LENGTH('l)"
  shows "wgs_run TYPE('l) to eid cst mb (potential_ops.region vs a) fl (potential_ops.gs_edges st vs) k lab \<le>
    SPECT (emb (\<lambda>r. wgs_run_observe r = tval
      (rgs to eid cst mb (potential_ops.region vs a) fl (potential_ops.gs_edges st vs) k lab))
      (lift_acost ((4 * ttime
        (rgs to eid cst mb (potential_ops.region vs a) fl (potential_ops.gs_edges st vs) k lab) + 2) *m wgs_run_cost)))"
proof -
  interpret W: wgs_counted to eid cst mb "potential_ops.region vs a" fl "potential_ops.gs_edges st vs" .
  show ?thesis
  proof (rule W.wgs_run_from_pass[OF _ L range])
    fix ls assume ls: "length ls = length vs" "\<forall>y\<in>set ls. fl \<le> y \<and> y \<le> 0"
    show "simr (\<lambda>x y. wgs_observe x = y \<and> wgs_frame fl (length vs) x) Kgs_pass (W.GPass ls)
        (wgs_pass TYPE('l) to eid cst mb (potential_ops.region vs a) fl (potential_ops.gs_edges st vs) ls False)"
      using wgs_pass_region_simr[OF st to eid vs mb ix ne ls widths] unfolding ls(1) .
  qed
qed

lemmas wgs_run_region_llvm =
  llvm_costed_refinement[OF wgs_run_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wgs_run_region_spec]

subsection \<open>The trial's setup and cleanup\<close>

type_synonym wgs_trial_out = "wgs_round_out \<times> bool list \<times> nat list"

abbreviation "wgs_trial_out_assn TY \<equiv> wgs_round_out_assn TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a wgs_nat TY"

definition wgs_trial_scalars :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (int \<times> nat, ecost) nrest" where
  "wgs_trial_scalars TY n = doN {
    ASSERT (16 < max_snat LENGTH('l) \<and> 2 * n < max_snat LENGTH('l));
    d \<leftarrow> SPECc2 ''mul'' (*) 2 n;
    a \<leftarrow> wcp_int d;
    ASSERT (-a \<in> sints LENGTH('l));
    fl \<leftarrow> SPECc2 ''sub'' (-) 0 a;
    short \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) n 16;
    k \<leftarrow> MIf short (RETURN n) (RETURN 2);
    RETURN (fl,k) }"

definition wgs_trial :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> (wgs_trial_out, ecost) nrest" where
  "wgs_trial TY gr vs n mb ix = (case gr of (st,to,eid,cst) \<Rightarrow> doN {
    mb \<leftarrow> wmp_mark TY vs n True mb;
    ix \<leftarrow> wix_region TY vs n ix;
    es \<leftarrow> wgs_edges TY st vs n;
    lab \<leftarrow> wmsetup_labels TY n;
    (fl,k) \<leftarrow> wgs_trial_scalars TY n;
    r \<leftarrow> wgs_run TY to eid cst mb ix fl es k lab;
    _ \<leftarrow> wforget es;
    mb \<leftarrow> wmp_mark TY vs n False mb;
    ix \<leftarrow> wix_reset TY vs n ix;
    RETURN (r,mb,ix) })"

definition wgs_trial_observe :: "wgs_trial_out \<Rightarrow> potential_ops.gres \<times> bool list \<times> nat list" where
  "wgs_trial_observe r = (case r of (z,mb,ix) \<Rightarrow> (wgs_run_observe z,mb,ix))"

sepref_register "wgs_trial_scalars TYPE('l::len2)" "wgs_trial TYPE('l::len2)"

sepref_def wgs_trial_scalars_impl is "PR_CONST (wgs_trial_scalars TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wgs_trial_scalars_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wgs_trial_impl is "uncurry4 (PR_CONST (wgs_trial TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (wgs_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (array_assn bool1_assn)\<^sup>d *\<^sub>a (wgs_nat TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wgs_trial_out_assn TYPE('l)"
  unfolding PR_CONST_def wgs_trial_def
  by sepref

definition Kgs_trial_scalar :: "(char list, nat) acost" where
  "Kgs_trial_scalar = cost ''mul'' 1 + (cost ''sub'' 1 + (cost ''icmp_sle'' 1 + cost ''if'' 1))"

lemma Kgs_trial_scalar_parts:
  "cost ''mul'' 1 \<le> Kgs_trial_scalar" "cost ''sub'' 1 \<le> Kgs_trial_scalar"
  "cost ''icmp_sle'' 1 \<le> Kgs_trial_scalar" "cost ''if'' 1 \<le> Kgs_trial_scalar"
  unfolding Kgs_trial_scalar_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kgs_trial_scalar: "wfR2 Kgs_trial_scalar"
  unfolding Kgs_trial_scalar_def by simp

lemma wgs_trial_scalars_spec:
  assumes W: "16 < max_snat LENGTH('l::len2)" and n: "2 * n < max_snat LENGTH('l)"
  shows "wgs_trial_scalars TYPE('l) n \<le> SPECT (emb
    (\<lambda>r. r = (- 2 * int n, if n \<le> 16 then n else 2)) (lift_acost (4 *m Kgs_trial_scalar)))"
proof -
  let ?C = Kgs_trial_scalar
  let ?k = "if n \<le> 16 then n else 2"
  have fit: "- int (2 * n) \<in> sints LENGTH('l)"
    by (rule wsints) (use n in simp)
  have cast: "wcp_int (2 * n) \<le> SPECT
      (emb (\<lambda>a. a = int (2 * n)) (lift_acost (0 *m ?C)))"
    unfolding wcp_int_def by (rule spec_retK, rule refl)
  have fuel: "MIf (n \<le> 16) (RETURN n) (RETURN 2) \<le> SPECT (emb (\<lambda>k. k = ?k) (lift_acost ((0+1) *m ?C)))"
    by (rule mif_K[OF _ _ Kgs_trial_scalar_parts(4)]) (rule spec_retK, simp)+
  show ?thesis unfolding wgs_trial_scalars_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF conjI[OF W n]])
     apply (rule spec_bindK[OF specc2_K[OF Kgs_trial_scalar_parts(1)]], hypsubst)
     apply (rule spec_bindK[OF cast], hypsubst)
     apply (rule spec_assertK[OF fit])
     apply (rule spec_bindK[OF specc2_K[OF Kgs_trial_scalar_parts(2)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF Kgs_trial_scalar_parts(3)]], hypsubst)
     apply (rule spec_bindK[OF fuel], hypsubst)
     apply (rule spec_retK[where n=0])
    by simp_all
qed

definition Kgs_trial_labels :: "(char list, nat) acost" where "Kgs_trial_labels = cost'_narray_new 1"

definition Kgs_trial_total :: "(char list, nat) acost" where
  "Kgs_trial_total = Kwmo_mark + (Kix + (3 *m Kgs_pack + (Kgs_trial_labels +
    (4 *m Kgs_trial_scalar + (6 *m wgs_run_cost + (Kwmo_mark + Kix))))))"

lemma wfR2_Kgs_trial_total: "wfR2 Kgs_trial_total"
  unfolding Kgs_trial_total_def Kgs_trial_labels_def Kwmo_mark_def blk_mp_mark_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult wfR2_Kgs_trial_scalar wfR2_Kgs_pack wfR2_wgs_run_cost wfR2_Kix)

context signed_rows
begin

abbreviation "wgs_trial_counted vs mb ix \<equiv>
  rgs to eid cst (fold (\<lambda>v a. a[v := True]) vs mb) (potential_ops.region vs ix)
    (- 2 * int (length vs)) (potential_ops.gs_edges st vs)
    (if length vs \<le> 16 then length vs else 2) (replicate (length vs) 0)"

lemma wgs_trial_from_run:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}" and mb: "length mb = N" and ix: "length ix = N"
    and W: "N < max_snat LENGTH('l::len2)" "2 * length to + 1 < max_snat LENGTH('l)"
      "16 < max_snat LENGTH('l)" "2 * length vs < max_snat LENGTH('l)"
    and R: "wgs_run TYPE('l) to eid cst (fold (\<lambda>v a. a[v := True]) vs mb) (potential_ops.region vs ix)
        (- 2 * int (length vs)) (potential_ops.gs_edges st vs)
        (if length vs \<le> 16 then length vs else 2) (replicate (length vs) 0) \<le>
      SPECT (emb (\<lambda>r. wgs_run_observe r = tval (wgs_trial_counted vs mb ix))
        (lift_acost ((4 * ttime (wgs_trial_counted vs mb ix) + 2) *m wgs_run_cost)))"
  shows "simr (\<lambda>x y. wgs_trial_observe x = y) Kgs_trial_total (Exec_RAM.rtrial st to eid cst vs mb ix)
    (wgs_trial TYPE('l) (st,to,eid,cst) vs (length vs) mb ix)"
proof -
  let ?n = "length vs"
  let ?mb1 = "fold (\<lambda>v a. a[v := True]) vs mb"
  let ?mb2 = "fold (\<lambda>v a. a[v := False]) vs ?mb1"
  let ?ix1 = "potential_ops.region vs ix"
  let ?ix2 = "fold (\<lambda>v a. a[v := 0]) vs ?ix1"
  let ?es = "potential_ops.gs_edges st vs"
  let ?rc = "wgs_trial_counted vs mb ix"
  let ?T = "ttime (Exec_RAM.rtrial st to eid cst vs mb ix)"
  let ?m = "2 * ?n + 1"
  let ?e = "2 * ?n + 2 * length ?es + 1"
  let ?P = "\<lambda>x. wgs_trial_observe x = (tval ?rc,?mb2,?ix2)"
  have tval: "tval (Exec_RAM.rtrial st to eid cst vs mb ix) = (tval ?rc,?mb2,?ix2)"
    by (simp add: Exec_RAM.rtrial_def del: rgs.simps split del: if_split cong: if_cong)
  have time: "?T = (?n + 1) + ?m + ?m + ?e + (?n + 1) + ttime ?rc + ?m + ?m"
    by (simp add: Exec_RAM.rtrial_def del: rgs.simps split del: if_split cong: if_cong)
  have time_fit: "?m \<le> ?T" "?e \<le> ?T" "?n + 1 \<le> ?T" "1 \<le> ?T" "4 * ttime ?rc + 2 \<le> 6 * ?T"
    using time by presburger+
  have n: "?n < max_snat LENGTH('l)" and to: "length to < max_snat LENGTH('l)"
    using W(2,4) by presburger+
  have cap: "2 * length ?es + 1 < max_snat LENGTH('l)"
    using wgs_edges_card[OF vs] W(2) by presburger
  have V: "\<forall>v\<in>set vs. v < length mb" "\<forall>v\<in>set vs. v < length ?mb1"
    "\<forall>v\<in>set vs. v < length ix" "\<forall>v\<in>set vs. v < length ?ix1"
    using vs(2) unfolding region_len wmp_fold_set_len mb ix by auto
  note m1 = wmp_mark_simr[OF refl n V(1) Kwmo_mark_budget, of True, unfolded simr_def tick_simps]
  note m2 = wmp_mark_simr[OF refl n V(2) Kwmo_mark_budget, of False, unfolded simr_def tick_simps]
  note i1 = wix_region_sim[OF refl n V(3), unfolded sim_def tix_region_eq tick_simps add_0_left]
  note i2 = wix_reset_sim[OF refl n V(4), unfolded sim_def tix_reset_eq tick_simps add_0_left]
  note e = wgs_edges_simr[OF refl n vs(2) W(1) to cap, unfolded simr_def tgs_edges_gs tick_simps]
  have M1: "wmp_mark TYPE('l) vs ?n True mb \<le> SPECT (emb (\<lambda>r. r = ?mb1) (lift_acost (?T *m Kwmo_mark)))"
    by (rule spec_weaken[OF m1 costmult_mono_left[OF time_fit(1)]])
  have M2: "wmp_mark TYPE('l) vs ?n False ?mb1 \<le> SPECT (emb (\<lambda>r. r = ?mb2) (lift_acost (?T *m Kwmo_mark)))"
    by (rule spec_weaken[OF m2 costmult_mono_left[OF time_fit(1)]])
  have I1: "wix_region TYPE('l) vs ?n ix \<le> SPECT (emb (\<lambda>r. r = ?ix1) (lift_acost (?T *m Kix)))"
    by (rule spec_weaken[OF i1 costmult_mono_left[OF time_fit(1)]])
  have I2: "wix_reset TYPE('l) vs ?n ?ix1 \<le> SPECT (emb (\<lambda>r. r = ?ix2) (lift_acost (?T *m Kix)))"
    by (rule spec_weaken[OF i2 costmult_mono_left[OF time_fit(1)]])
  have E: "wgs_edges TYPE('l) st vs ?n \<le> SPECT (emb (\<lambda>r. r = ?es) (lift_acost (?T *m (3 *m Kgs_pack))))"
    by (rule spec_weaken[OF e costmult_mono_left[OF time_fit(2)]])
  have L: "wmsetup_labels TYPE('l) ?n \<le> SPECT (emb (\<lambda>r. r = replicate ?n 0)
      (lift_acost (?T *m Kgs_trial_labels)))"
    unfolding Kgs_trial_labels_def
    by (rule spec_weaken[OF wmsetup_labels_spec acost_le_trans_nat[OF narray_new_K[OF acost_le_refl]
          costmult_mono_left[OF time_fit(3)]]])
  have S: "wgs_trial_scalars TYPE('l) ?n \<le> SPECT (emb (\<lambda>r. r = (- 2 * int ?n, if ?n \<le> 16 then ?n else 2))
      (lift_acost (?T *m (4 *m Kgs_trial_scalar))))"
    by (rule spec_weaken[OF wgs_trial_scalars_spec[OF W(3,4)]])
      (subst costmult_one[symmetric], rule costmult_mono_left[OF time_fit(4)])
  have rt: "(4 * ttime ?rc + 2) *m wgs_run_cost \<le> ?T *m (6 *m wgs_run_cost)"
    unfolding costmult_assoc by (rule costmult_mono_left) (use time_fit(5) in \<open>simp add: mult.commute\<close>)
  note R' = spec_weaken[OF R rt]
  have tail: "doN { _ \<leftarrow> wforget ?es;
      mb \<leftarrow> wmp_mark TYPE('l) vs ?n False ?mb1;
      ix \<leftarrow> wix_reset TYPE('l) vs ?n ?ix1;
      RETURN (r,mb,ix) } \<le> SPECT (emb ?P (lift_acost (?T *m Kwmo_mark + ?T *m Kix)))"
    if Rv: "wgs_run_observe r = tval ?rc" for r
    unfolding wforget_ret nres_bind_left_identity
    apply (rule spec_bind[OF M2], hypsubst)
    apply (subst add.right_neutral[symmetric, of "?T *m Kix"])
    apply (rule spec_bind[OF I2], hypsubst)
    apply (rule spec_postK[OF ret_spec])
    using Rv by (simp add: wgs_trial_observe_def)
  show ?thesis unfolding simr_def tval wgs_trial_def prod.case Kgs_trial_total_def costmult_add_distrib
    apply (rule spec_bind[OF M1], hypsubst)
    apply (rule spec_bind[OF I1], hypsubst)
    apply (rule spec_bind[OF E], hypsubst)
    apply (rule spec_bind[OF L], hypsubst)
    apply (rule spec_bind[OF S], hypsubst, simp only: prod.case)
    apply (rule spec_bind[OF R'])
    by (rule tail)
qed

theorem wgs_trial_simr:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and mb: "length mb = N" "\<forall>v<N. \<not> mb ! v" and ix: "length ix = N"
    and W: "N < max_snat LENGTH('l::len2)" "2 * length to + 1 < max_snat LENGTH('l)"
      "16 < max_snat LENGTH('l)" "2 * length vs + mag cst < max_snat LENGTH('l)"
  shows "simr (\<lambda>x y. wgs_trial_observe x = y) Kgs_trial_total (Exec_RAM.rtrial st to eid cst vs mb ix)
    (wgs_trial TYPE('l) (st,to,eid,cst) vs (length vs) mb ix)"
proof -
  let ?n = "length vs"
  let ?es = "potential_ops.gs_edges st vs"
  let ?mb1 = "fold (\<lambda>v a. a[v := True]) vs mb"
  let ?fl = "- 2 * int ?n"
  let ?lab = "replicate ?n (0::int)"
  have head: "to ! e < N" if "e < length to" for e using heads[OF that] by simp
  have eid: "eid ! e < length cst" if "e < length eid" for e using heads[of e] that unfolding csr(4) by simp
  note M = fold_mark[OF mb(1) vs(2), of True]
  have M': "length ?mb1 = N" "v < N \<Longrightarrow> ?mb1 ! v \<longleftrightarrow> v \<in> set vs" for v
    using M mb(2) by auto
  have ne: "length ?es < max_snat LENGTH('l)" using wgs_edges_card[OF vs] W(2) by presburger
  have n: "2 * ?n < max_snat LENGTH('l)" using W(4) by presburger
  have Z: "length ?lab = ?n" "\<forall>y\<in>set ?lab. ?fl \<le> y \<and> y \<le> 0" by simp_all
  have widths: "nat \<bar>?fl\<bar> + mag cst < max_snat LENGTH('l)" using W(4) by simp
  note R = wgs_run_region_spec[OF csr(1,2,3) head csr(4) eid vs M' ix ne Z widths]
  show ?thesis by (rule wgs_trial_from_run[OF vs mb(1) ix W(1,2,3) n R])
qed

lemmas wgs_trial_llvm = llvm_costed_refinement[OF wgs_trial_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wgs_trial_simr[unfolded simr_def]]

theorem wgs_trial_bound:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and W: "N < max_snat LENGTH('l::len2)" "2 * length to + 1 < max_snat LENGTH('l)"
      "16 < max_snat LENGTH('l)" "2 * length vs + mag cst < max_snat LENGTH('l)"
  shows "wgs_trial TYPE('l) (st,to,eid,cst) vs (length vs) (replicate N False) (replicate N 0) \<le>
    SPECT (emb (\<lambda>x. wgs_trial_observe x = (trial_region N st to eid cst vs,replicate N False,replicate N 0))
      (lift_acost ((100 * (length vs + sum_list (map (deg st) vs) + 1)) *m Kgs_trial_total)))"
proof -
  let ?r = "Exec_RAM.rtrial st to eid cst vs (replicate N False) (replicate N 0)"
  have B: "length (replicate N False) = N" "\<forall>v<N. \<not> replicate N False ! v"
    "length (replicate N (0::nat)) = N" by simp_all
  have head: "to ! e < N" if "e < length to" for e using heads[OF that] by simp
  have V: "tval ?r = (trial_region N st to eid cst vs,replicate N False,replicate N 0)"
    by (rule Exec_RAM.rtrial_spec(1)[OF csr(1,2,3) head vs])
  have T: "ttime ?r \<le> 100 * (length vs + sum_list (map (deg st) vs) + 1)"
    by (rule Exec_RAM.rtrial_spec(2)[OF csr(1,2,3) head vs])
  note S = wgs_trial_simr[OF vs B W, unfolded simr_def]
  show ?thesis by (rule spec_weaken[OF S[unfolded V] costmult_mono_left[OF T]])
qed

lemmas wgs_trial_bound_llvm = llvm_costed_refinement[OF wgs_trial_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wgs_trial_bound]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms signed_rows.wgs_trial_simr signed_rows.wgs_trial_llvm signed_rows.wgs_trial_bound_llvm}) then ()
  else error "The outer Gauss--Seidel trial depends on an oracle"
\<close>

subsection \<open>Grouping targets by source\<close>

text \<open>Each source owns a growable array of target indices. The counted
  pass conses onto its per-source lists; the machine appends to its arrays.
  Thus every bucket is stored in reverse counted order, with its stack top at
  the end. Only the source field of each target is needed by this pass.\<close>

definition wgr_step :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list option list
    \<Rightarrow> (nat list option list, ecost) nrest" where
  "wgr_step TY src j bk = doN {
     s \<leftarrow> mop_array_nth src j;
     (bk, _) \<leftarrow> wbpush TY s j bk;
     RETURN bk }"

definition wgr :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat list option list, ecost) nrest" where
  "wgr TY src nt ns = doN {
     bk \<leftarrow> wonew TY ns;
     wfor TY 0 nt (wgr_step TY src) bk }"

sepref_register "wgr_step TYPE('l::len2)" "wgr TYPE('l::len2)"

sepref_def wgr_step_impl is "uncurry2 (PR_CONST (wgr_step TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wgr_step_def wbpush_def
  by sepref

sepref_def wgr_impl is "uncurry2 (PR_CONST (wgr TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wgr_def wonew_def wonb_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wgr_step_spec:
  assumes j: "j < length src" and s: "src ! j < length bk"
    and fit: "length (bk ! (src ! j)) + length (bk ! (src ! j)) + 1 < max_snat LENGTH('l::len2)"
  shows "wgr_step TYPE('l) src j (map Some bk) \<le> SPECT
    (emb (\<lambda>r. r = map Some (bk[src ! j := bk ! (src ! j) @ [j]])) (lift_acost blk_rb))"
proof -
  have N: "mop_array_nth src j \<le> SPECT (emb (\<lambda>r. r = src ! j) (lift_acost mop_array_nth_cost))"
    using nth_K[OF j acost_le_refl] by (simp only: costmult_one)
  have S: "(doN { s \<leftarrow> mop_array_nth src j; (bk, _) \<leftarrow> wbpush TYPE('l) s j (map Some bk); RETURN bk })
      \<le> SPECT (emb (\<lambda>r. r = map Some (bk[src ! j := bk ! (src ! j) @ [j]]))
        (lift_acost (mop_array_nth_cost + (blk_bp + 0))))"
    apply (rule spec_bind[OF N], hypsubst)
    apply (rule spec_bind[OF wbpush_spec[OF s fit]])
    by (simp add: ret_spec)
  show ?thesis using S unfolding wgr_step_def blk_rb_def by simp
qed

definition Kgr :: "(char list, nat) acost" where
  "Kgr = (blk_on + for_it_cost) + ((blk_rb + for_it_cost) + (for_exit_cost + cost'_narray_new 1))"

lemma Kgr_parts:
  "blk_on + for_it_cost \<le> Kgr" "blk_rb + for_it_cost \<le> Kgr"
  "for_exit_cost \<le> Kgr" "cost'_narray_new 1 \<le> Kgr"
  unfolding Kgr_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kgr: "wfR2 Kgr"
  unfolding Kgr_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_blk_rb wfR2_blk_on)

abbreviation "wgr_prefix src ns j \<equiv> map (\<lambda>s. filter (\<lambda>i. src ! i = s) [0..<j]) [0..<ns]"

lemma wgr_prefix_Suc:
  assumes s: "src ! j < ns"
  shows "wgr_prefix src ns (Suc j) =
     (wgr_prefix src ns j)[src ! j := wgr_prefix src ns j ! (src ! j) @ [j]]"
proof (rule nth_equalityI)
  show "length (wgr_prefix src ns (Suc j)) =
        length ((wgr_prefix src ns j)[src ! j := wgr_prefix src ns j ! (src ! j) @ [j]])"
    by simp
next
  fix i assume i: "i < length (wgr_prefix src ns (Suc j))"
  have "i < ns" using i by simp
  then show "wgr_prefix src ns (Suc j) ! i =
          (wgr_prefix src ns j)[src ! j := wgr_prefix src ns j ! (src ! j) @ [j]] ! i"
    using s by (simp add: nth_list_update)
qed

lemma wgr_bucket_bound:
  "s < ns \<Longrightarrow> length (wgr_prefix src ns j ! s) \<le> j"
  using length_filter_le[of "\<lambda>i. src ! i = s" "[0..<j]"] by simp

lemma wgr_pass_spec:
  assumes ns: "ns < max_snat LENGTH('l::len2)"
    and nt: "nt = length src" "2 * nt + 1 < max_snat LENGTH('l)"
    and S: "\<And>j. j < nt \<Longrightarrow> src ! j < ns"
  shows "wgr TYPE('l) src nt ns \<le> SPECT
    (emb (\<lambda>r. r = map Some (wgr_prefix src ns nt)) (lift_acost ((2 * ns + nt + 3) *m Kgr)))"
proof -
  let ?I = "\<lambda>j bk. bk = map Some (wgr_prefix src ns j)"
  have nf: "nt < max_snat LENGTH('l)" using nt(2) by linarith
  have E: "wgr_prefix src ns 0 = replicate ns []"
    by (rule nth_equalityI) simp_all
  have W: "wfor TYPE('l) 0 nt (wgr_step TYPE('l) src) (map Some (replicate ns [])) \<le> SPECT
    (emb (?I nt) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<nt]) + 1) *m Kgr)))"
  proof (rule wfor_nrule[OF zero_le nf, where I="?I" and C="\<lambda>_. blk_rb"])
    show "?I 0 (map Some (replicate ns []))" by (simp only: E)
    show "wfR2 blk_rb" by (rule wfR2_blk_rb)
    show "blk_rb + for_it_cost \<le> 1 *m Kgr" unfolding costmult_one by (rule Kgr_parts(2))
    show "for_exit_cost \<le> Kgr" by (rule Kgr_parts(3))
  next
    fix i bk assume i: "0 \<le> i" "i < nt" and B: "?I i bk"
    let ?j = "src ! i"
    let ?b = "wgr_prefix src ns i"
    have j: "i < length src" using i nt by simp
    have v: "?j < ns" by (rule S[OF i(2)])
    have bi: "?j < length ?b" using v by simp
    have lb: "length (?b ! ?j) \<le> i" by (rule wgr_bucket_bound[OF v])
    have f: "length (?b ! ?j) + length (?b ! ?j) + 1 < max_snat LENGTH('l)"
      using lb i(2) nt(2) by linarith
    show "wgr_step TYPE('l) src i bk \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_rb))"
      unfolding B wgr_prefix_Suc[OF v] by (rule wgr_step_spec[OF j bi f])
  qed
  have A: "wfor TYPE('l) 0 nt (wgr_step TYPE('l) src) (map Some (replicate ns [])) \<le> SPECT
    (emb (?I nt) (lift_acost ((nt + 1) *m Kgr)))" using W by (simp add: sum_list_triv)
  show ?thesis
    unfolding wgr_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wonew_spec[OF ns Kgr_parts(1,3,4)]], hypsubst)
     apply (rule A)
    by presburger
qed

definition Kgr_total :: "(char list, nat) acost" where "Kgr_total = 3 *m Kgr"

lemma wfR2_Kgr_total: "wfR2 Kgr_total"
  unfolding Kgr_total_def by (rule wfR2_costmult[OF wfR2_Kgr])

lemma wgr_value:
  assumes S: "\<forall>j<length tg. fst (tg ! j) < ns"
  shows "map Some (wgr_prefix (map fst tg) ns (length tg)) = map (Some \<circ> rev) (groups ns tg)"
proof (rule nth_equalityI)
  show "length (map Some (wgr_prefix (map fst tg) ns (length tg))) = length (map (Some \<circ> rev) (groups ns tg))"
    by (simp add: groups_nth(1)[OF S])
next
  fix s assume I: "s < length (map Some (wgr_prefix (map fst tg) ns (length tg)))"
  then have s: "s < ns" by simp
  have "filter (\<lambda>i. map fst tg ! i = s) [0..<length tg] = filter (\<lambda>i. fst (tg ! i) = s) [0..<length tg]"
    by (intro filter_cong) simp_all
  then show "map Some (wgr_prefix (map fst tg) ns (length tg)) ! s = map (Some \<circ> rev) (groups ns tg) ! s"
    by (simp add: s groups_nth[OF S])
qed

lemma wgr_group_bounds:
  assumes S: "\<forall>j<length tg. fst (tg ! j) < ns" and s: "s < ns"
  shows "distinct (groups ns tg ! s)" "set (groups ns tg ! s) \<subseteq> {..<length tg}"
    "length (groups ns tg ! s) \<le> length tg"
  unfolding groups_nth(2)[OF S s]
  using length_filter_le[of "\<lambda>j. fst (tg ! j) = s" "[0..<length tg]"] by auto

lemma wgr_group_width:
  assumes S: "\<forall>j<length tg. fst (tg ! j) < ns" and s: "s < ns"
    and cap: "2 * length tg + 1 < max_snat LENGTH('l::len2)"
  shows "length (groups ns tg ! s) + length (groups ns tg ! s) + 1 < max_snat LENGTH('l)"
  using wgr_group_bounds(3)[OF S s] cap by linarith

lemma wgr_simr:
  assumes ns: "ns < max_snat LENGTH('l::len2)"
    and nt: "nt = length tg" "2 * nt + 1 < max_snat LENGTH('l)"
    and S: "\<forall>j<nt. fst (tg ! j) < ns"
  shows "simr (\<lambda>bk g. bk = map (Some \<circ> rev) g) Kgr_total (tgr ns tg)
        (wgr TYPE('l) (map fst tg) nt ns)"
proof -
  have s: "\<And>j. j < nt \<Longrightarrow> map fst tg ! j < ns" using S nt(1) by simp
  have nt': "nt = length (map fst tg)" using nt by simp
  have S': "\<forall>j<length tg. fst (tg ! j) < ns" using S nt(1) by simp
  have V: "map Some (wgr_prefix (map fst tg) ns nt) = map (Some \<circ> rev) (groups ns tg)"
    unfolding nt(1) by (rule wgr_value[OF S'])
  have P0: "wgr TYPE('l) (map fst tg) nt ns \<le> SPECT
    (emb (\<lambda>r. r = map Some (wgr_prefix (map fst tg) ns nt)) (lift_acost ((2 * ns + nt + 3) *m Kgr)))"
    by (rule wgr_pass_spec[OF ns nt' nt(2) s])
  have P: "wgr TYPE('l) (map fst tg) nt ns \<le> SPECT
    (emb (\<lambda>r. r = map (Some \<circ> rev) (groups ns tg)) (lift_acost ((2 * ns + nt + 3) *m Kgr)))"
    using P0 unfolding V .
  show ?thesis unfolding simr_def tgr_eq tick_simps Kgr_total_def costmult_assoc nt(1)[symmetric]
    by (rule spec_moreK[OF P]) presburger
qed

subsection \<open>Registering and clearing a source's targets\<close>

text \<open>The source's group is stored as a stack with its top at the end,
  so the target indices are read back-to-front. The target vertex table
  is returned unchanged, and each machine array is moved out only for the
  duration of the corresponding vertex loop.\<close>

type_synonym wtarget_rows = "(nat \<times> nat list) option list"
type_synonym wmark_state = "wtarget_rows \<times> nat list option list"

abbreviation "wtarget_row_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a array_assn (snat_assn' TY)"
abbreviation "wtarget_assn TY \<equiv> eoarray_assn (wtarget_row_assn TY)"
abbreviation "wmark_state_assn TY \<equiv> wtarget_assn TY \<times>\<^sub>a bk_assn TY"
abbreviation "wtarget_rows tg \<equiv> map (\<lambda>p. Some (length (snd p), snd p)) tg"

definition wmark_rnth :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat, ecost) nrest" where
  "wmark_rnth TY js n i = doN {
     ASSERT (i < n);
     r \<leftarrow> SPECc2 ''sub'' (-) n i;
     p \<leftarrow> SPECc2 ''sub'' (-) r 1;
     mop_dnth js p }"

definition wmark_add :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat list option list \<Rightarrow> (nat list option list, ecost) nrest" where
  "wmark_add TY vs j i mb = doN {
     v \<leftarrow> mop_array_nth vs i;
     (mb, _) \<leftarrow> wbpush TY v j mb;
     RETURN mb }"

definition wmark_row :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (nat list option list, ecost) nrest" where
  "wmark_row TY clear vs n j mb =
    MIf clear
      (doN { (mb, _) \<leftarrow> wfor TY 0 n (wclb TY vs) (mb, 0); RETURN mb })
      (wfor TY 0 n (wmark_add TY vs j) mb)"

definition wmark_target :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> wmark_state \<Rightarrow> (wmark_state, ecost) nrest" where
  "wmark_target TY clear js n i s = (case s of (rows, mb) \<Rightarrow> doN {
     j \<leftarrow> wmark_rnth TY js n i;
     (ent, rows) \<leftarrow> mop_oarray_extract rows j;
     (case ent of (nv, vs) \<Rightarrow> doN {
       mb \<leftarrow> wmark_row TY clear vs nv j mb;
       rows \<leftarrow> mop_oarray_upd rows j (nv, vs);
       RETURN (rows, mb) }) })"

definition wmark_targets :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat list
    \<Rightarrow> wtarget_rows \<Rightarrow> nat list option list \<Rightarrow> (wmark_state, ecost) nrest" where
  "wmark_targets TY clear js rows mb = doN {
     n \<leftarrow> mop_dlen js;
     wfor TY 0 n (wmark_target TY clear js n) (rows, mb) }"

sepref_register "wmark_rnth TYPE('l::len2)" "wmark_add TYPE('l::len2)" "wmark_row TYPE('l::len2)"
  "wmark_target TYPE('l::len2)" "wmark_targets TYPE('l::len2)"

sepref_def wmark_rnth_impl is "uncurry2 (PR_CONST (wmark_rnth TYPE('l::len2)))"
  :: "(vs_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wmark_rnth_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmark_add_impl is "uncurry3 (PR_CONST (wmark_add TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
       (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wmark_add_def wbpush_def
  by sepref

sepref_def wmark_row_impl is "uncurry4 (PR_CONST (wmark_row TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a
       (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wmark_row_def wfor_def wclb_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmark_target_impl is "uncurry4 (PR_CONST (wmark_target TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (vs_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wmark_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wmark_state_assn TYPE('l)"
  unfolding PR_CONST_def wmark_target_def
  by sepref

sepref_def wmark_targets_impl is "uncurry3 (PR_CONST (wmark_targets TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (vs_assn TYPE('l::len2))\<^sup>k *\<^sub>a
       (wtarget_assn TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wmark_state_assn TYPE('l)"
  unfolding PR_CONST_def wmark_targets_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kmark :: "(char list, nat) acost" where
  "Kmark = (blk_rb + for_it_cost) + (for_exit_cost + (for_it_cost +
    (mop_array_nth_cost + (mop_array_upd_cost + (cost'_narray_new 0 +
      (cost ''sub'' 1 + cost ''if'' 1))))))"

lemma Kmark_parts:
  "blk_rb + for_it_cost \<le> Kmark" "for_exit_cost \<le> Kmark" "for_it_cost \<le> Kmark"
  "mop_array_nth_cost \<le> Kmark" "mop_array_upd_cost \<le> Kmark"
  "cost'_narray_new 0 \<le> Kmark" "cost ''sub'' 1 \<le> Kmark" "cost ''if'' 1 \<le> Kmark"
  unfolding Kmark_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kmark: "wfR2 Kmark"
  unfolding Kmark_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_blk_rb)

lemma Kmark_for_it:
  "a *m Kmark + for_it_cost \<le> (a + 1) *m Kmark"
  unfolding costmult_add_left costmult_one by (intro acost_add_mono_nat acost_le_refl Kmark_parts)

lemma wmark_rnth_spec:
  assumes n: "n = length js" and i: "i < n"
  shows "wmark_rnth TYPE('l::len2) (rev js) n i \<le>
    SPECT (emb (\<lambda>r. r = js ! i) (lift_acost (3 *m Kmark)))"
proof -
  have N: "n - i - 1 < length (rev js)" using i n by simp
  have V: "rev js ! (n - i - 1) = js ! i"
  proof -
    have "length js - Suc (n - i - 1) = i" using i n by simp
    then show ?thesis using N by (simp add: rev_nth)
  qed
  have R: "mop_dnth (rev js) (n - i - 1) \<le> SPECT (emb (\<lambda>r. r = js ! i) (lift_acost (1 *m Kmark)))"
    by (rule spec_oneK[OF Radix_W.dnth_spec[OF N, unfolded V] Kmark_parts(4)])
  show ?thesis unfolding wmark_rnth_def
    apply (rule spec_assertK[OF i])
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF Kmark_parts(7)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF Kmark_parts(7)]], hypsubst)
     apply (rule R)
    by simp
qed

abbreviation "wmarked rows \<equiv> map Some (map rev rows)"

lemma wmark_add_spec:
  assumes i: "i < length vs" and v: "vs ! i < length mb"
    and fit: "length (mb ! (vs ! i)) + length (mb ! (vs ! i)) + 1 < max_snat LENGTH('l::len2)"
  shows "wmark_add TYPE('l) vs j i (wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = wmarked (mb[vs ! i := j # mb ! (vs ! i)])) (lift_acost blk_rb))"
proof -
  let ?v = "vs ! i"
  have L: "?v < length (map rev mb)" using v by simp
  have G: "length (map rev mb ! ?v) + length (map rev mb ! ?v) + 1 < max_snat LENGTH('l)"
    using v fit by simp
  have E: "(map rev mb)[?v := map rev mb ! ?v @ [j]] = map rev (mb[?v := j # mb ! ?v])"
    using v by (simp add: map_update)
  have N: "mop_array_nth vs i \<le> SPECT (emb (\<lambda>r. r = ?v) (lift_acost mop_array_nth_cost))"
    using nth_K[OF i acost_le_refl] by (simp only: costmult_one)
  have M: "(doN { v \<leftarrow> mop_array_nth vs i; (mb, _) \<leftarrow> wbpush TYPE('l) v j (wmarked mb); RETURN mb })
    \<le> SPECT (emb (\<lambda>r. r = wmarked (mb[?v := j # mb ! ?v]))
      (lift_acost (mop_array_nth_cost + (blk_bp + 0))))"
    apply (rule spec_bind[OF N], hypsubst)
    apply (rule spec_bind[OF wbpush_spec[OF L G]])
    by (simp add: E ret_spec)
  then show ?thesis unfolding wmark_add_def blk_rb_def by simp
qed

lemma wmark_nth_fresh:
  assumes "distinct vs" "i < length vs"
  shows "vs ! i \<notin> set (take i vs)"
proof -
  have eq: "take (Suc i) vs = take i vs @ [vs ! i]"
    by (rule take_Suc_conv_app_nth[OF assms(2)])
  have "distinct (take (Suc i) vs)" using assms(1) by (rule distinct_take)
  then show ?thesis unfolding eq by simp
qed

lemma wmark_add_row_spec:
  assumes f: "length vs < max_snat LENGTH('l::len2)" and D: "distinct vs" and V: "set vs \<subseteq> {..<length mb}"
    and cap: "\<And>v. v \<in> set vs \<Longrightarrow> length (mb ! v) + length (mb ! v) + 1 < max_snat LENGTH('l)"
  shows "wfor TYPE('l) 0 (length vs) (wmark_add TYPE('l) vs j) (wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = wmarked (fold (\<lambda>v a. a[v := j # a ! v]) vs mb))
      (lift_acost ((length vs + 1) *m Kmark)))"
proof -
  let ?a = "\<lambda>i. fold (\<lambda>v a. a[v := j # a ! v]) (take i vs) mb"
  let ?I = "\<lambda>i r. r = wmarked (?a i)"
  have W: "wfor TYPE('l) 0 (length vs) (wmark_add TYPE('l) vs j) (wmarked mb) \<le> SPECT
    (emb (?I (length vs)) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<length vs]) + 1) *m Kmark)))"
  proof (rule wfor_nrule[OF zero_le f, where I="?I" and C="\<lambda>_. blk_rb"])
    show "?I 0 (wmarked mb)" by simp
    show "wfR2 blk_rb" by (rule wfR2_blk_rb)
    show "blk_rb + for_it_cost \<le> 1 *m Kmark" unfolding costmult_one by (rule Kmark_parts(1))
    show "for_exit_cost \<le> Kmark" by (rule Kmark_parts(2))
  next
    fix i b assume i: "0 \<le> i" "i < length vs" and B: "?I i b"
    let ?v = "vs ! i"
    have vi: "?v \<in> set vs" by (rule nth_mem[OF i(2)])
    have v: "?v < length mb" using V vi by blast
    have d: "distinct (take i vs)" using D by (rule distinct_take)
    have s: "set (take i vs) \<subseteq> {..<length mb}" using V set_take_subset[of i vs] by blast
    note F = fold_cons_at[OF d s, of j]
    have L: "?v < length (?a i)" using v F by simp
    have E: "?a i ! ?v = mb ! ?v" using F v wmark_nth_fresh[OF D i(2)] by simp
    have U: "?a (Suc i) = (?a i)[?v := j # ?a i ! ?v]" by (simp add: take_Suc_conv_app_nth[OF i(2)])
    show "wmark_add TYPE('l) vs j i b \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_rb))"
      unfolding B U by (rule wmark_add_spec[OF i(2) L cap[OF vi, folded E]])
  qed
  show ?thesis using W by (simp add: sum_list_triv)
qed

lemma wmark_clear_row_spec:
  assumes f: "length vs < max_snat LENGTH('l::len2)" and V: "set vs \<subseteq> {..<length mb}"
  shows "(doN { (mb, _) \<leftarrow> wfor TYPE('l) 0 (length vs) (wclb TYPE('l) vs) (wmarked mb, 0);
                RETURN mb }) \<le> SPECT
    (emb (\<lambda>r. r = wmarked (fold (\<lambda>v a. a[v := []]) vs mb))
      (lift_acost ((5 * length vs + 1) *m Kmark)))"
proof -
  let ?a = "\<lambda>i. fold (\<lambda>v a. a[v := []]) (take i vs) mb"
  let ?I = "\<lambda>i (r :: nat list option list \<times> nat). fst r = wmarked (?a i)"
  have W: "wfor TYPE('l) 0 (length vs) (wclb TYPE('l) vs) (wmarked mb, 0) \<le> SPECT
    (emb (?I (length vs)) (lift_acost ((sum_list (map (\<lambda>_. 5) [0..<length vs]) + 1) *m Kmark)))"
  proof (rule wfor_nrule[OF zero_le f, where I="?I" and C="\<lambda>_. 4 *m Kmark"])
    show "?I 0 (wmarked mb, 0)" by simp
    show "wfR2 (4 *m Kmark)" by (rule wfR2_costmult[OF wfR2_Kmark])
    show "4 *m Kmark + for_it_cost \<le> 5 *m Kmark" using Kmark_for_it[of 4] by simp
    show "for_exit_cost \<le> Kmark" by (rule Kmark_parts(2))
  next
    fix i r assume i: "0 \<le> i" "i < length vs" and R: "?I i r"
    let ?v = "vs ! i"
    obtain b u where R': "r = (b,u)" by (cases r) simp
    have B: "b = wmarked (?a i)" using R R' by simp
    have v0: "?v < length mb" using V nth_mem[OF i(2)] by blast
    have v: "?v < length (map rev (?a i))" using v0 by simp
    have U: "?a (Suc i) = (?a i)[?v := []]" by (simp add: take_Suc_conv_app_nth[OF i(2)])
    have E: "(map rev (?a i))[?v := []] = map rev (?a (Suc i))" unfolding U by (simp add: map_update)
    show "wclb TYPE('l) vs i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (4 *m Kmark)))"
      unfolding R' B by (rule wclb_spec[OF i(2) v Kmark_parts(4,5,6), unfolded E])
  qed
  have W': "wfor TYPE('l) 0 (length vs) (wclb TYPE('l) vs) (wmarked mb, 0) \<le> SPECT
    (emb (?I (length vs)) (lift_acost ((5 * length vs + 1) *m Kmark)))"
    using W by (simp add: sum_list_triv mult.commute)
  have R: "(doN { (mb, _) \<leftarrow> wfor TYPE('l) 0 (length vs) (wclb TYPE('l) vs) (wmarked mb, 0);
                 RETURN mb }) \<le> SPECT
    (emb (\<lambda>r. r = wmarked (fold (\<lambda>v a. a[v := []]) vs mb))
      (lift_acost ((5 * length vs + 1) *m Kmark + 0)))"
    apply (rule spec_bind[OF W'])
    by (auto split: prod.splits simp add: ret_spec)
  then show ?thesis by simp
qed

definition mark_row :: "bool \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "mark_row clear vs j mb = fold (\<lambda>v a. a[v := (if clear then [] else j # a ! v)]) vs mb"

lemma wmark_row_spec:
  assumes fit: "length vs < max_snat LENGTH('l::len2)" and V: "set vs \<subseteq> {..<length mb}"
    and D: "\<not> clear \<Longrightarrow> distinct vs"
    and cap: "\<And>v. \<not> clear \<Longrightarrow> v \<in> set vs \<Longrightarrow>
      length (mb ! v) + length (mb ! v) + 1 < max_snat LENGTH('l)"
  shows "wmark_row TYPE('l) clear vs (length vs) j (wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = wmarked (mark_row clear vs j mb))
      (lift_acost (((5 * length vs + 1) + 1) *m Kmark)))"
  unfolding wmark_row_def
proof (rule mif_K[OF _ _ Kmark_parts(8)])
  assume C: "clear"
  show "(doN { (mb, _) \<leftarrow> wfor TYPE('l) 0 (length vs) (wclb TYPE('l) vs) (wmarked mb, 0); RETURN mb })
      \<le> SPECT (emb (\<lambda>r. r = wmarked (mark_row clear vs j mb))
        (lift_acost ((5 * length vs + 1) *m Kmark)))"
    by (simp only: mark_row_def C if_True; rule wmark_clear_row_spec[OF fit V])
next
  assume C: "\<not> clear"
  have B: "wfor TYPE('l) 0 (length vs) (wmark_add TYPE('l) vs j) (wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = wmarked (fold (\<lambda>v a. a[v := j # a ! v]) vs mb)) (lift_acost ((length vs + 1) *m Kmark)))"
    by (rule wmark_add_row_spec[OF fit D[OF C] V]) (erule cap[OF C])
  have P: "length vs + 1 \<le> 5 * length vs + 1" by presburger
  show "wfor TYPE('l) 0 (length vs) (wmark_add TYPE('l) vs j) (wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = wmarked (mark_row clear vs j mb)) (lift_acost ((5 * length vs + 1) *m Kmark)))"
    by (simp only: mark_row_def C if_False; rule spec_moreK[OF B P])
qed

lemma wmark_target_spec:
  assumes i: "i < length js" and j: "js ! i < length tg"
    and f: "length (snd (tg ! (js ! i))) < max_snat LENGTH('l::len2)"
    and V: "set (snd (tg ! (js ! i))) \<subseteq> {..<length mb}"
    and D: "\<not> clear \<Longrightarrow> distinct (snd (tg ! (js ! i)))"
    and cap: "\<And>v. \<not> clear \<Longrightarrow> v \<in> set (snd (tg ! (js ! i))) \<Longrightarrow>
       length (mb ! v) + length (mb ! v) + 1 < max_snat LENGTH('l)"
  shows "wmark_target TYPE('l) clear (rev js) (length js) i (wtarget_rows tg, wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = (wtarget_rows tg, wmarked (mark_row clear (snd (tg ! (js ! i))) (js ! i) mb)))
      (lift_acost ((5 * length (snd (tg ! (js ! i))) + 7) *m Kmark)))"
proof -
  let ?j = "js ! i"
  let ?vs = "snd (tg ! ?j)"
  let ?entry = "(length ?vs, ?vs)"
  let ?rows = "wtarget_rows tg"
  have J: "?j < length ?rows" "?rows ! ?j \<noteq> None" using j by simp_all
  have X: "mop_oarray_extract ?rows ?j \<le> SPECT
    (emb (\<lambda>r. r = (?entry, ?rows[?j := None])) (lift_acost (1 *m Kmark)))"
    using extract_K[OF J Kmark_parts(4)] j by simp
  have R: "?rows ! ?j = Some ?entry" using j by simp
  have put: "(?rows[?j := None])[?j := Some ?entry] = ?rows"
    unfolding list_update_overwrite R[symmetric] by (rule list_update_id)
  have U: "mop_oarray_upd (?rows[?j := None]) ?j ?entry \<le> SPECT
    (emb (\<lambda>r. r = ?rows) (lift_acost (1 *m Kmark)))"
    using upd_K[where xs="?rows[?j := None]" and i="?j", OF _ _ Kmark_parts(5), of ?entry] J(1) put by simp
  have P: "wmark_row TYPE('l) clear ?vs (length ?vs) ?j (wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = wmarked (mark_row clear ?vs ?j mb))
      (lift_acost (((5 * length ?vs + 1) + 1) *m Kmark)))"
    by (intro wmark_row_spec[OF f V] D cap; assumption)
  show ?thesis unfolding wmark_target_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wmark_rnth_spec[OF refl i]], hypsubst)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF P], hypsubst)
     apply (rule spec_bindK[OF U], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by presburger
qed

definition mark_tg :: "bool \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "mark_tg clear tg js mb = (if clear then unreg_tg tg js mb else reg_tg tg js mb)"

lemma mark_tg_snoc:
  "mark_tg clear tg (js @ [j]) mb = mark_row clear (snd (tg ! j)) j (mark_tg clear tg js mb)"
  by (cases clear) (simp_all add: mark_tg_def mark_row_def reg_tg_def unreg_tg_def)

lemma mark_tg_empty [simp]: "mark_tg clear tg [] mb = mb"
  by (simp add: mark_tg_def reg_tg_def unreg_tg_def)

lemma wmark_targets_spec:
  assumes n: "length js < max_snat LENGTH('l::len2)"
    and J: "\<And>j. j \<in> set js \<Longrightarrow> j < length tg"
    and F: "\<And>j. j \<in> set js \<Longrightarrow> length (snd (tg ! j)) < max_snat LENGTH('l)"
    and V: "\<And>j. j \<in> set js \<Longrightarrow> set (snd (tg ! j)) \<subseteq> {..<length mb}"
    and D: "\<And>j. \<not> clear \<Longrightarrow> j \<in> set js \<Longrightarrow> distinct (snd (tg ! j))"
    and C: "\<And>v. \<not> clear \<Longrightarrow> v < length mb \<Longrightarrow> 2 * (length (mb ! v) + length js) + 1 < max_snat LENGTH('l)"
  shows "wmark_targets TYPE('l) clear (rev js) (wtarget_rows tg) (wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = (wtarget_rows tg, wmarked (mark_tg clear tg js mb)))
      (lift_acost ((sum_list (map (\<lambda>j. 5 * length (snd (tg ! j)) + 8) js) + 1) *m Kmark)))"
proof -
  let ?a = "\<lambda>i. mark_tg clear tg (take i js) mb"
  let ?I = "\<lambda>i r. r = (wtarget_rows tg, wmarked (?a i))"
  let ?m = "\<lambda>j. 5 * length (snd (tg ! j))"
  have W: "wfor TYPE('l) 0 (length js) (wmark_target TYPE('l) clear (rev js) (length js))
        (wtarget_rows tg, wmarked mb) \<le> SPECT
     (emb (?I (length js)) (lift_acost ((sum_list (map (\<lambda>i. ?m (js ! i) + 8) [0..<length js]) + 1) *m Kmark)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>i. (?m (js ! i) + 7) *m Kmark"])
    show "?I 0 (wtarget_rows tg, wmarked mb)" by simp
    show "wfR2 ((?m (js ! i) + 7) *m Kmark)" for i by (rule wfR2_costmult[OF wfR2_Kmark])
    show "(?m (js ! i) + 7) *m Kmark + for_it_cost \<le> (?m (js ! i) + 8) *m Kmark" for i
      using Kmark_for_it[of "?m (js ! i) + 7"] by (simp add: add_ac)
    show "for_exit_cost \<le> Kmark" by (rule Kmark_parts(2))
  next
    fix i r assume i: "0 \<le> i" "i < length js" and R: "?I i r"
    let ?vs = "snd (tg ! (js ! i))"
    have t: "js ! i \<in> set js" by (rule nth_mem[OF i(2)])
    have Vi: "\<forall>j\<in>set (take i js). set (snd (tg ! j)) \<subseteq> {..<length mb}"
      using V set_take_subset[of i js] by blast
    have Ri: "length (reg_tg tg (take i js) mb) = length mb \<and>
       (\<forall>v<length mb. reg_tg tg (take i js) mb ! v =
          rev (filter (\<lambda>j. v \<in> set (snd (tg ! j))) (take i js)) @ mb ! v)"
      if "\<not> clear"
      by (rule reg_tg_nth) (use Vi D[OF that] set_take_subset[of i js] in blast)
    have A: "length (?a i) = length mb"
      using Ri unreg_tg_nth[OF Vi] unfolding mark_tg_def by (cases clear) simp_all
    have V': "set ?vs \<subseteq> {..<length (?a i)}" using V[OF t] A by simp
    have cap: "length (?a i ! v) + length (?a i ! v) + 1 < max_snat LENGTH('l)"
      if c: "\<not> clear" and v: "v \<in> set ?vs" for v
    proof -
      have v': "v < length mb" using v V[OF t] by blast
      have P: "length (filter (\<lambda>j. v \<in> set (snd (tg ! j))) (take i js)) \<le> i"
        by (rule order_trans[OF length_filter_le]) (use i(2) in simp)
      have B: "length (?a i ! v) \<le> length (mb ! v) + i"
        using Ri[OF c] v' P by (simp add: mark_tg_def c add_ac)
      have M: "length (?a i ! v) \<le> length (mb ! v) + length js" using B i(2) by linarith
      show ?thesis using add_le_mono[OF M M] C[OF c v'] by (simp add: mult_2; linarith)
    qed
    have upd: "?a (Suc i) = mark_row clear ?vs (js ! i) (?a i)"
      by (simp add: take_Suc_conv_app_nth[OF i(2)] mark_tg_snoc)
    show "wmark_target TYPE('l) clear (rev js) (length js) i r \<le> SPECT
      (emb (?I (Suc i)) (lift_acost ((?m (js ! i) + 7) *m Kmark)))"
      unfolding R upd
      apply (rule wmark_target_spec[OF i(2) J[OF t] F[OF t] V'])
       using D[OF _ t] cap by auto
  qed
  have Mp: "map (\<lambda>i. ?m (js ! i) + 8) [0..<length js] = map (\<lambda>j. ?m j + 8) js"
    by (rule nth_equalityI) simp_all
  show ?thesis using W unfolding wmark_targets_def mop_dlen_bind Mp
    by (simp only: take_all length_rev)
qed

definition Kmark_total :: "(char list, nat) acost" where "Kmark_total = 8 *m Kmark"

lemma wfR2_Kmark_total: "wfR2 Kmark_total"
  unfolding Kmark_total_def by (rule wfR2_costmult[OF wfR2_Kmark])

lemma wmark_price:
  fixes f :: "'a \<Rightarrow> nat"
  shows "(sum_list (map (\<lambda>j. 5 * f j + 8) js) + 1) \<le> (sum_list (map (\<lambda>j. f j + 1) js) + 1) * 8"
proof -
  have T: "sum_list (map (\<lambda>j. 5 * f j + 8) js) \<le> sum_list (map (\<lambda>j. f j + 1) js) * 8"
  proof (induction js)
    case Nil then show ?case by simp
  next
    case (Cons j js)
    have C: "5 * f j + 8 \<le> (f j + 1) * 8" by presburger
    show ?case
      unfolding list.map sum_list.Cons distrib_right by (rule add_le_mono[OF C[unfolded distrib_right] Cons.IH])
  qed
  have N: "(1::nat) \<le> 1 * 8" by simp
  show ?thesis unfolding distrib_right by (rule add_le_mono[OF T N])
qed

lemma wmark_register_simr:
  assumes n: "length js < max_snat LENGTH('l::len2)"
    and tgt: "\<And>j. j \<in> set js \<Longrightarrow> j < length tg"
    and f: "\<And>j. j \<in> set js \<Longrightarrow> length (snd (tg ! j)) < max_snat LENGTH('l)"
    and v: "\<And>j. j \<in> set js \<Longrightarrow> set (snd (tg ! j)) \<subseteq> {..<length mb}"
    and d: "\<And>j. j \<in> set js \<Longrightarrow> distinct (snd (tg ! j))"
    and c: "\<And>v. v < length mb \<Longrightarrow> 2 * (length (mb ! v) + length js) + 1 < max_snat LENGTH('l)"
  shows "simr (\<lambda>r m. r = (wtarget_rows tg, wmarked m)) Kmark_total (tdist_reg tg js mb)
     (wmark_targets TYPE('l) False (rev js) (wtarget_rows tg) (wmarked mb))"
proof -
  have A: "wmark_targets TYPE('l) False (rev js) (wtarget_rows tg) (wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = (wtarget_rows tg, wmarked (reg_tg tg js mb)))
      (lift_acost ((sum_list (map (\<lambda>j. 5 * length (snd (tg ! j)) + 8) js) + 1) *m Kmark)))"
    using wmark_targets_spec[OF n tgt f v, of False] d c by (simp add: mark_tg_def)
  have G: "sum_list (map (\<lambda>j. length (snd (tg ! j)) + 1) js) \<le> sum_list (map (\<lambda>j. 2 * length (snd (tg ! j)) + 1) js)"
    by (induction js) simp_all
  have B: "(sum_list (map (\<lambda>j. length (snd (tg ! j)) + 1) js) + 1) * 8
      \<le> (sum_list (map (\<lambda>j. 2 * length (snd (tg ! j)) + 1) js) + 1) * 8"
    by (rule mult_le_mono1[OF add_le_mono1[OF G]])
  show ?thesis
    unfolding simr_def tdist_reg_val tdist_reg_time Kmark_total_def costmult_assoc
    by (rule spec_moreK[OF A order_trans[OF wmark_price B]])
qed

lemma wmark_clear_simr:
  assumes n: "length js < max_snat LENGTH('l::len2)"
    and tgt: "\<And>j. j \<in> set js \<Longrightarrow> j < length tg"
    and f: "\<And>j. j \<in> set js \<Longrightarrow> length (snd (tg ! j)) < max_snat LENGTH('l)"
    and v: "\<And>j. j \<in> set js \<Longrightarrow> set (snd (tg ! j)) \<subseteq> {..<length mb}"
  shows "simr (\<lambda>r m. r = (wtarget_rows tg, wmarked m)) Kmark_total (tdist_unreg tg js mb)
     (wmark_targets TYPE('l) True (rev js) (wtarget_rows tg) (wmarked mb))"
proof -
  have A: "wmark_targets TYPE('l) True (rev js) (wtarget_rows tg) (wmarked mb) \<le> SPECT
    (emb (\<lambda>r. r = (wtarget_rows tg, wmarked (unreg_tg tg js mb)))
      (lift_acost ((sum_list (map (\<lambda>j. 5 * length (snd (tg ! j)) + 8) js) + 1) *m Kmark)))"
    using wmark_targets_spec[OF n tgt f v, of True] by (simp add: mark_tg_def)
  show ?thesis
    unfolding simr_def tdist_unreg_val tdist_unreg_time Kmark_total_def costmult_assoc
    by (rule spec_moreK[OF A wmark_price])
qed

lemma wmark_clear_registered:
  assumes V: "\<forall>j\<in>set js. distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}"
  shows "unreg_tg tg js (reg_tg tg js (replicate N [])) = replicate N []"
proof -
  let ?r = "reg_tg tg js (replicate N [])"
  have R: "length ?r = N \<and> (\<forall>v<N.
      ?r ! v = rev (filter (\<lambda>j. v \<in> set (snd (tg ! j))) js))"
    using V reg_tg_nth[of js tg "replicate N []"] by simp
  have U: "\<forall>j\<in>set js. set (snd (tg ! j)) \<subseteq> {..<length ?r}" using R V by simp
  note E = unreg_tg_nth[OF U]
  show ?thesis
  proof (rule nth_equalityI)
    show "length (unreg_tg tg js ?r) = length (replicate N ([]::nat list))" using E R by simp
  next
    fix i assume i0: "i < length (unreg_tg tg js ?r)"
    have i: "i < N" using i0 E R by simp
    show "unreg_tg tg js ?r ! i = replicate N [] ! i"
      using E R i by (auto simp: filter_empty_conv)
  qed
qed

subsection \<open>Distributing the sorted labels of a source\<close>

type_synonym wpush_table = "(nat \<times> int) list option list"

abbreviation "wpush_table_assn TY \<equiv> eoarray_assn (darc_assn TY)"

lemmas [sepref_fr_rules] = dpush_hfref[OF is_init_darc]

definition wpush_one :: "'l::len2 itself \<Rightarrow> nat \<times> int \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    nat \<Rightarrow> wpush_table \<times> nat \<Rightarrow> (wpush_table \<times> nat, ecost) nrest" where
  "wpush_one TY p ts m j s = (case s of (out,dummy) \<Rightarrow> doN {
     ASSERT (j + 1 \<le> m);
     i \<leftarrow> SPECc2 ''sub'' (-) m j;
     i \<leftarrow> SPECc2 ''sub'' (-) i 1;
     t \<leftarrow> mop_dnth ts i;
     (row,out) \<leftarrow> mop_oarray_extract out t;
     ASSERT (length row + length row + 1 < max_snat LENGTH('l));
     row \<leftarrow> mop_dpush row p;
     out \<leftarrow> mop_oarray_upd out t row;
     RETURN (out,dummy) })"

definition wpush_pair :: "'l::len2 itself \<Rightarrow> (nat \<times> int) list \<Rightarrow> nat \<Rightarrow>
    wpush_table \<times> nat list option list \<Rightarrow> (wpush_table \<times> nat list option list, ecost) nrest" where
  "wpush_pair TY ps i s = (case s of (out,mb) \<Rightarrow> doN {
     p \<leftarrow> mop_dnth ps i;
     (case p of (v,l) \<Rightarrow> doN {
         (ts,mb) \<leftarrow> mop_oarray_extract mb v;
         m \<leftarrow> mop_dlen ts;
         (out,dummy) \<leftarrow> wfor TY 0 m (wpush_one TY (v,l) ts m) (out,0);
         mb \<leftarrow> mop_oarray_upd mb v ts;
         RETURN (out,mb) }) })"

definition wpush_all :: "'l::len2 itself \<Rightarrow> (nat \<times> int) list \<Rightarrow> wpush_table \<times> nat list option list
    \<Rightarrow> (wpush_table \<times> nat list option list, ecost) nrest" where
  "wpush_all TY ps s = doN {
     n \<leftarrow> mop_dlen ps;
     wfor TY 0 n (wpush_pair TY ps) s }"

sepref_register "wpush_one TYPE('l::len2)" "wpush_pair TYPE('l::len2)" "wpush_all TYPE('l::len2)"

sepref_def wpush_one_impl is "uncurry4 (PR_CONST (wpush_one TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2) \<times>\<^sub>a sint_assn' TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wpush_table_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wpush_table_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpush_one_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpush_pair_impl is "uncurry2 (PR_CONST (wpush_pair TYPE('l::len2)))"
  :: "(darc_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wpush_table_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wpush_table_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wpush_pair_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpush_all_impl is "uncurry (PR_CONST (wpush_all TYPE('l::len2)))"
  :: "(darc_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wpush_table_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wpush_table_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wpush_all_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kex_push :: "(char list, nat) acost" where
  "Kex_push = cost ''sub'' 1 + (mop_array_nth_cost + (dpush_acost + (mop_array_upd_cost + (for_it_cost + for_exit_cost))))"

lemma Kex_push_parts:
  "cost ''sub'' 1 \<le> Kex_push" "mop_array_nth_cost \<le> Kex_push" "dpush_acost \<le> Kex_push"
  "mop_array_upd_cost \<le> Kex_push" "for_it_cost \<le> Kex_push" "for_exit_cost \<le> Kex_push"
  unfolding Kex_push_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kex_push: "wfR2 Kex_push"
  unfolding Kex_push_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wpush_one_spec:
  assumes j: "j < length js"
    and b: "js ! j < length bs"
    and fit: "2 * length (bs ! (js ! j)) + 1 < max_snat LENGTH('l::len2)"
  shows "wpush_one TYPE('l) p (rev js) (length js) j (map (Some \<circ> rev) bs,dummy) \<le> SPECT
    (emb (\<lambda>x. x = (map (Some \<circ> rev) (bs[js ! j := p # bs ! (js ! j)]),dummy))
      (lift_acost (6 *m Kex_push)))"
proof -
  let ?m = "length js"
  let ?t = "js ! j"
  let ?bs = "map (Some \<circ> rev) bs"
  let ?bs' = "?bs[?t := None]"
  let ?row = "rev (bs ! ?t)"
  let ?C = Kex_push
  have J: "j + 1 \<le> ?m" using j by simp
  have e: "?m - j - 1 < ?m" and ix: "?m - Suc (?m - j - 1) = j" using j by presburger+
  have E: "?m - j - 1 < length (rev js)" "rev js ! (?m - j - 1) = ?t"
  proof -
    show "?m - j - 1 < length (rev js)" using e by simp
    show "rev js ! (?m - j - 1) = ?t" using rev_nth[OF e] unfolding ix .
  qed
  have N: "mop_dnth (rev js) (?m - j - 1) \<le>
      SPECT (emb (\<lambda>x. x = ?t) (lift_acost (1 *m ?C)))"
    using spec_oneK[OF Radix_W.dnth_spec[OF E(1)] Kex_push_parts(2)] unfolding E(2) .
  have P: "?t < length ?bs" "?bs ! ?t = Some ?row" using b by simp_all
  have X: "mop_oarray_extract ?bs ?t \<le> SPECT (emb (\<lambda>x. x = (?row,?bs')) (lift_acost (1 *m ?C)))"
    using extract_K[OF P(1) _ Kex_push_parts(2)] P(2) by simp
  have U: "?t < length ?bs'" "?bs' ! ?t = None" using P(1) by simp_all
  have F: "length ?row + length ?row + 1 < max_snat LENGTH('l)" using fit by (simp; presburger)
  have D: "mop_dpush ?row p \<le> SPECT (emb (\<lambda>x. x = ?row @ [p]) (lift_acost (1 *m ?C)))"
    unfolding mop_dpush_def by (rule spec_oneK[OF order_refl Kex_push_parts(3)])
  have Y: "?bs'[?t := Some (?row @ [p])] = map (Some \<circ> rev) (bs[?t := p # bs ! ?t])"
    by (simp add: map_update)
  have price: "(1 + (1 + (1 + (1 + (1 + (1 + 0)))))) = (6::nat)" by simp
  show ?thesis unfolding price[symmetric] wpush_one_def prod.case
     apply (rule spec_assertK[OF J])
     apply (rule spec_bindK[OF specc2_K[OF Kex_push_parts(1)]], hypsubst)+
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_bindK[OF X], hypsubst, simp only: prod.case)
     apply (rule spec_assertK[OF F])
     apply (rule spec_bindK[OF D], hypsubst)
     apply (rule spec_bindK[OF upd_K[OF U Kex_push_parts(4)]], hypsubst)
     apply (rule spec_retK[where n = 0])
    by (simp only: Y)
qed

lemma wpush_targets_spec:
  fixes p :: "nat \<times> int"
  assumes n: "length js < max_snat LENGTH('l::len2)"
    and fit: "\<And>j. j < length js \<Longrightarrow>
      js ! j < length (fold (\<lambda>t bs. bs[t := p # bs ! t]) (take j js) b)"
      "\<And>j. j < length js \<Longrightarrow>
      2 * length (fold (\<lambda>t bs. bs[t := p # bs ! t]) (take j js) b ! (js ! j)) + 1 < max_snat LENGTH('l)"
  shows "wfor TYPE('l) 0 (length js) (wpush_one TYPE('l) p (rev js) (length js)) (map (Some \<circ> rev) b,dummy)
      \<le> SPECT (emb (\<lambda>x. x = (map (Some \<circ> rev) (fold (\<lambda>t bs. bs[t := p # bs ! t]) js b),dummy))
       (lift_acost ((7 * length js + 1) *m Kex_push)))"
proof -
  let ?C = Kex_push
  let ?f = "\<lambda>t bs. bs[t := p # bs ! t]"
  let ?I = "\<lambda>i s. s = (map (Some \<circ> rev) (fold ?f (take i js) b),dummy)"
  have S: "wfor TYPE('l) 0 (length js) (wpush_one TYPE('l) p (rev js) (length js)) (map (Some \<circ> rev) b,dummy)
      \<le> SPECT (emb (?I (length js)) (lift_acost ((sum_list (map (\<lambda>_. 7::nat) [0..<length js]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. 6 *m ?C"])
    show "?I 0 (map (Some \<circ> rev) b,dummy)" by simp
    show "wfR2 (6 *m ?C)" by (rule wfR2_costmult[OF wfR2_Kex_push])
    show "for_exit_cost \<le> ?C" by (rule Kex_push_parts(6))
    have le: "for_it_cost \<le> 1 *m ?C" using Kex_push_parts(5) by (simp only: costmult_one)
    have eq: "6 *m ?C + 1 *m ?C = (6 + 1) *m ?C" by (rule costmult_add_left[symmetric])
    show "6 *m ?C + for_it_cost \<le> 7 *m ?C" using acost_add_mono_nat[OF acost_le_refl le, of "6 *m ?C"] eq by simp
  next
    fix j x assume j: "0 \<le> j" "j < length js" and x: "?I j x"
    show "wpush_one TYPE('l) p (rev js) (length js) j x \<le> SPECT (emb (?I (Suc j)) (lift_acost (6 *m ?C)))"
      using wpush_one_spec[OF j(2) fit(1)[OF j(2)] fit(2)[OF j(2)], of p dummy]
      unfolding x by (simp add: take_Suc_conv_app_nth[OF j(2)])
  qed
  show ?thesis using S by (simp add: sum_list_triv mult.commute)
qed

abbreviation "wpush_add_pair p js bk \<equiv> fold (\<lambda>t bs. bs[t := p # bs ! t]) js bk"

definition wpush_pair_fits :: "'l::len2 itself \<Rightarrow> nat list list \<Rightarrow> nat \<times> int \<Rightarrow>
  (nat \<times> int) list list \<Rightarrow> bool" where
  "wpush_pair_fits TY mb p b \<longleftrightarrow> fst p < length mb \<and>
     (let js = mb ! fst p in length js < max_snat LENGTH('l) \<and>
        (\<forall>j<length js. js ! j < length (wpush_add_pair p (take j js) b) \<and>
         2 * length (wpush_add_pair p (take j js) b ! (js ! j)) + 1 < max_snat LENGTH('l)))"

definition wpush_fits :: "'l::len2 itself \<Rightarrow> nat list list \<Rightarrow> (nat \<times> int) list \<Rightarrow>
  (nat \<times> int) list list \<Rightarrow> bool" where
  "wpush_fits TY mb ps b \<longleftrightarrow> length ps < max_snat LENGTH('l) \<and>
     (\<forall>i<length ps. wpush_pair_fits TY mb (ps ! i) (push_src mb (take i ps) b))"

lemma wpush_pair_spec:
  assumes i: "i < length ps"
    and fit: "wpush_pair_fits TYPE('l::len2) mb (ps ! i) bs"
  shows "wpush_pair TYPE('l) ps i (map (Some \<circ> rev) bs,map (Some \<circ> rev) mb) \<le> SPECT
    (emb (\<lambda>x. x = (map (Some \<circ> rev) (wpush_add_pair (ps ! i) (mb ! fst (ps ! i)) bs),map (Some \<circ> rev) mb))
      (lift_acost ((7 * length (mb ! fst (ps ! i)) + 4) *m Kex_push)))"
proof -
  let ?C = Kex_push
  obtain v l where P: "ps ! i = (v,l)" by (cases "ps ! i")
  let ?M = "map (Some \<circ> rev) mb"
  let ?js = "mb ! v"
  have v: "v < length mb" and n: "length ?js < max_snat LENGTH('l)"
    and f: "\<And>j. j < length ?js \<Longrightarrow> ?js ! j < length (wpush_add_pair (v,l) (take j ?js) bs)"
    "\<And>j. j < length ?js \<Longrightarrow>
        2 * length (wpush_add_pair (v,l) (take j ?js) bs ! (?js ! j)) + 1 < max_snat LENGTH('l)"
    using fit unfolding P wpush_pair_fits_def by auto
  have p: "v < length ?M" "?M ! v = Some (rev ?js)" using v by simp_all
  have N: "mop_dnth ps i \<le> SPECT (emb (\<lambda>x. x = (v,l)) (lift_acost (1 *m ?C)))"
    using spec_oneK[OF Radix_W.dnth_spec[OF i] Kex_push_parts(2)] unfolding P .
  have X: "mop_oarray_extract ?M v \<le>
    SPECT (emb (\<lambda>x. x = (rev ?js,?M[v := None])) (lift_acost (1 *m ?C)))"
    using extract_K[OF p(1) _ Kex_push_parts(2)] p(2) by simp
  have U: "v < length (?M[v := None])" "(?M[v := None]) ! v = None" using p(1) by simp_all
  have xv: "v < length (map rev mb)" using v by simp
  have R: "(?M[v := None])[v := Some (rev ?js)] = ?M"
    using some_back[OF xv, unfolded map_map] xv by simp
  let ?w = "wfor TYPE('l) 0 (length ?js) (wpush_one TYPE('l) (v,l) (rev ?js) (length ?js))"
  let ?bs = "map (Some \<circ> rev) (wpush_add_pair (v,l) ?js bs)"
  have W: "?w (map (Some \<circ> rev) bs,0) \<le>
      SPECT (emb (\<lambda>x. x = (?bs,0)) (lift_acost ((7 * length ?js + 1) *m ?C)))"
    by (rule wpush_targets_spec[OF n f])
  have price: "1 + (1 + (0 + ((7 * length ?js + 1) + (1 + 0)))) = 7 * length ?js + 4" by presburger
  show ?thesis unfolding P fst_conv price[symmetric] wpush_pair_def prod.case
    apply (rule spec_bindK[OF N], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF X], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF dlen_K], hypsubst, simp only: length_rev)
    apply (rule spec_bindK[OF W], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF upd_K[OF U Kex_push_parts(4)]], hypsubst)
    apply (rule spec_retK[where n=0])
    by (simp only: R)
qed

definition Kpush_total :: "(char list, nat) acost" where "Kpush_total = 5 *m Kex_push"

lemma wfR2_Kpush_total: "wfR2 Kpush_total"
  unfolding Kpush_total_def by (rule wfR2_costmult[OF wfR2_Kex_push])

lemma wpush_all_simr:
  assumes fit: "wpush_fits TYPE('l::len2) mb ps bs"
  shows "simr (\<lambda>x b. x = (map (Some \<circ> rev) b,map (Some \<circ> rev) mb)) Kpush_total
    (tdist_push mb ps bs) (wpush_all TYPE('l) ps (map (Some \<circ> rev) bs,map (Some \<circ> rev) mb))"
proof -
  let ?C = Kex_push
  let ?nat = "\<lambda>i. length (mb ! fst (ps ! i))"
  let ?cnt = "\<lambda>i. 7 * ?nat i + 5"
  let ?B = "\<lambda>i. (7 * ?nat i + 4) *m ?C"
  let ?M = "map (Some \<circ> rev) mb"
  let ?I = "\<lambda>i x. x = (map (Some \<circ> rev) (push_src mb (take i ps) bs),?M)"
  let ?start = "(map (Some \<circ> rev) bs,?M)"
  have len: "length ps < max_snat LENGTH('l)" using fit unfolding wpush_fits_def by simp
  have base: "?I 0 ?start" by (simp add: push_src_def)
  have W: "wfor TYPE('l) 0 (length ps) (wpush_pair TYPE('l) ps) ?start \<le>
    SPECT (emb (?I (length ps)) (lift_acost ((sum_list (map ?cnt [0..<length ps]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le len, where I="?I" and C="?B"])
    show "?I 0 ?start" by (rule base)

    show "wfR2 (?B i)" for i by (rule wfR2_costmult[OF wfR2_Kex_push])
    show "for_exit_cost \<le> ?C" by (rule Kex_push_parts(6))
    have le: "for_it_cost \<le> 1 *m ?C" using Kex_push_parts(5) by (simp only: costmult_one)
    show "?B i + for_it_cost \<le> ?cnt i *m ?C" for i
    proof -
      have "?B i + for_it_cost \<le> ?B i + 1 *m ?C" by (rule acost_add_mono_nat[OF acost_le_refl le])
      also have "\<dots> = ((7 * ?nat i + 4) + 1) *m ?C" by (rule costmult_add_left[symmetric])
      also have "\<dots> = ?cnt i *m ?C" by (simp add: add.commute)
      finally show ?thesis .
    qed
  next
    fix i x assume i: "0 \<le> i" "i < length ps" and X: "?I i x"
    have f: "wpush_pair_fits TYPE('l) mb (ps ! i) (push_src mb (take i ps) bs)"
      using fit i unfolding wpush_fits_def by blast
    show "wpush_pair TYPE('l) ps i x \<le> SPECT (emb (?I (Suc i)) (lift_acost (?B i)))"
      unfolding X using wpush_pair_spec[OF i(2) f]
      by (simp add: push_src_def take_Suc_conv_app_nth[OF i(2)])
  qed
  have L: "wpush_all TYPE('l) ps ?start \<le>
    SPECT (emb (\<lambda>x. x = (map (Some \<circ> rev) (push_src mb ps bs),?M))
      (lift_acost ((sum_list (map ?cnt [0..<length ps]) + 1) *m ?C)))"
    unfolding wpush_all_def mop_dlen_bind using W by simp
  have m: "map ?cnt [0..<length ps] = map (\<lambda>p. 7 * length (mb ! fst p) + 5) ps"
    by (rule nth_equalityI) simp_all
  have sums: "sum_list (map ?cnt [0..<length ps]) = sum_list (map (\<lambda>p. 7 * length (mb ! fst p) + 5) ps)"
    unfolding m ..
  have price: "sum_list (map (\<lambda>p. 7 * length (mb ! fst p) + 5) xs) + 1 \<le>
    5 * (sum_list (map (\<lambda>p. 2 * length (mb ! fst p) + 1) xs) + 1)" for xs :: "(nat \<times> int) list"
  proof (induction xs)
    case Nil then show ?case by simp
  next
    case (Cons x xs)
    show ?case unfolding list.map sum_list.Cons using Cons.IH by presburger
  qed
  show ?thesis unfolding simr_def tdist_push_val tdist_push_time Kpush_total_def costmult_assoc
    by (rule spec_moreK[OF L]) (use price[of ps] in \<open>simp only: sums mult.commute\<close>)
qed

lemmas wpush_all_llvm = llvm_costed_refinement[OF wpush_all_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wpush_all_simr[unfolded simr_def]]

subsection \<open>Distribution snapshots and the widths of their buckets\<close>

definition dist_restriction :: "(nat \<times> int) list \<Rightarrow> (nat \<times> nat list) \<Rightarrow> (nat \<times> int) list" where
  "dist_restriction ps t = rev (filter (\<lambda>p. fst p \<in> set (snd t)) ps)"

definition dist_snapshot :: "(nat \<times> int) list list \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> nat
    \<Rightarrow> (nat \<times> int) list list" where
  "dist_snapshot Ts tg s = map (\<lambda>t. if fst t < s then dist_restriction (Ts ! fst t) t else []) tg"

definition dist_in_source :: "(nat \<times> int) list list \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> nat
    \<Rightarrow> (nat \<times> int) list \<Rightarrow> (nat \<times> int) list list" where
  "dist_in_source Ts tg s ps = map (\<lambda>t. if fst t < s then dist_restriction (Ts ! fst t) t
       else if fst t = s then dist_restriction ps t else []) tg"

abbreviation "dist_marks N Ts tg s \<equiv> reg_tg tg (groups (length Ts) tg ! s) (replicate N [])"

lemma dist_snapshot_zero [simp]: "dist_snapshot Ts tg 0 = replicate (length tg) []"
  unfolding dist_snapshot_def by (rule nth_equalityI) simp_all

lemma dist_snapshot_len [simp]: "length (dist_snapshot Ts tg s) = length tg"
  by (simp add: dist_snapshot_def)

lemma dist_in_source_len [simp]: "length (dist_in_source Ts tg s ps) = length tg"
  by (simp add: dist_in_source_def)

lemma dist_in_source_empty [simp]: "dist_in_source Ts tg s [] = dist_snapshot Ts tg s"
  unfolding dist_in_source_def dist_snapshot_def dist_restriction_def by simp

lemma dist_in_source_done [simp]: "dist_in_source Ts tg s (Ts ! s) = dist_snapshot Ts tg (Suc s)"
  unfolding dist_in_source_def dist_snapshot_def
  by (intro map_cong) (auto simp: less_Suc_eq)

lemma dist_restriction_len:
  "distinct (map fst ps) \<Longrightarrow> length (dist_restriction ps t) \<le> length (snd t)"
  unfolding dist_restriction_def length_rev by (rule filter_fst_len)

lemma dist_restriction_distinct:
  "distinct (map fst ps) \<Longrightarrow> distinct (map fst (dist_restriction ps t))"
  by (simp add: dist_restriction_def distinct_map_filter rev_map[symmetric])

lemma dist_restriction_set:
  "set (map fst (dist_restriction ps t)) = set (map fst ps) \<inter> set (snd t)"
  unfolding dist_restriction_def by auto

lemma dist_len_N:
  assumes "distinct xs" "set xs \<subseteq> {..<N}"
  shows "length xs \<le> N"
  using card_mono[of "{..<N}" "set xs"] assms by (simp add: distinct_card)

locale dist_fit =
  fixes N :: nat and Ts :: "(nat \<times> int) list list" and tg :: "(nat \<times> nat list) list"
  assumes targets: "\<forall>j<length tg. fst (tg ! j) < length Ts \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}"
    and sources: "\<forall>s<length Ts. distinct (map fst (Ts ! s)) \<and> (\<forall>p\<in>set (Ts ! s). fst p < N)"
begin

lemma dist_target:
  "j < length tg \<Longrightarrow> fst (tg ! j) < length Ts"
  "j < length tg \<Longrightarrow> distinct (snd (tg ! j))"
  "j < length tg \<Longrightarrow> set (snd (tg ! j)) \<subseteq> {..<N}"
  using targets by blast+

lemma dist_source:
  "s < length Ts \<Longrightarrow> distinct (map fst (Ts ! s))"
  "s < length Ts \<Longrightarrow> p \<in> set (Ts ! s) \<Longrightarrow> fst p < N"
  using sources by blast+

lemma dist_target_len: "j < length tg \<Longrightarrow> length (snd (tg ! j)) \<le> N"
  by (rule dist_len_N[OF dist_target(2) dist_target(3)])

lemma dist_source_len:
  assumes "s < length Ts"
  shows "length (Ts ! s) \<le> N"
proof -
  have D: "distinct (map fst (Ts ! s))" using dist_source(1)[OF assms] .
  have V: "set (map fst (Ts ! s)) \<subseteq> {..<N}" using dist_source(2)[OF assms] by auto
  show ?thesis using dist_len_N[OF D V] by simp
qed

lemma dist_group:
  assumes s: "s < length Ts"
  defines "js \<equiv> groups (length Ts) tg ! s"
  shows "js = rev (filter (\<lambda>j. fst (tg ! j) = s) [0..<length tg])"
    "distinct js" "set js = {j. j < length tg \<and> fst (tg ! j) = s}" "length js \<le> length tg"
proof -
  have G: "\<forall>j<length tg. fst (tg ! j) < length Ts" using targets by blast
  show E: "js = rev (filter (\<lambda>j. fst (tg ! j) = s) [0..<length tg])"
    unfolding js_def by (rule groups_nth(2)[OF G s])
  show "distinct js" "set js = {j. j < length tg \<and> fst (tg ! j) = s}" unfolding E by auto
  show "length js \<le> length tg" unfolding E using length_filter_le[of "\<lambda>j. fst (tg ! j) = s" "[0..<length tg]"] by simp
qed

lemma dist_marks_nth:
  assumes s: "s < length Ts"
  shows "length (dist_marks N Ts tg s) = N"
    "\<And>v. v < N \<Longrightarrow> dist_marks N Ts tg s ! v =
      rev (filter (\<lambda>j. v \<in> set (snd (tg ! j))) (groups (length Ts) tg ! s))"
proof -
  have P: "\<forall>j\<in>set (groups (length Ts) tg ! s).
    distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<length (replicate N ([]::nat list))}"
    using dist_group(3)[OF s] targets by auto
  note R = reg_tg_nth[OF P]
  show "length (dist_marks N Ts tg s) = N" using R by simp
  show "\<And>v. v < N \<Longrightarrow> dist_marks N Ts tg s ! v =
      rev (filter (\<lambda>j. v \<in> set (snd (tg ! j))) (groups (length Ts) tg ! s))" using R by simp
qed

lemma dist_marks_mem:
  assumes s: "s < length Ts" and v: "v < N"
  shows "j \<in> set (dist_marks N Ts tg s ! v) \<longleftrightarrow> j < length tg \<and> fst (tg ! j) = s \<and> v \<in> set (snd (tg ! j))"
  unfolding dist_marks_nth(2)[OF s v] set_rev set_filter dist_group(3)[OF s] by auto

lemma dist_marks_row:
  assumes s: "s < length Ts" and v: "v < N"
  shows "distinct (dist_marks N Ts tg s ! v)"
    "set (dist_marks N Ts tg s ! v) \<subseteq> {..<length tg}"
    "length (dist_marks N Ts tg s ! v) \<le> length (groups (length Ts) tg ! s)"
  unfolding dist_marks_nth(2)[OF s v]
  using dist_group(2,3)[OF s]
    length_filter_le[of "\<lambda>j. v \<in> set (snd (tg ! j))" "groups (length Ts) tg ! s"] by auto

lemma dist_clear:
  assumes "s < length Ts"
  shows "unreg_tg tg (groups (length Ts) tg ! s) (dist_marks N Ts tg s) = replicate N []"
  by (rule reg_restore) (use dist_group(3)[OF assms] targets in auto)

lemma dist_snapshot_nth:
  assumes "j < length tg"
  shows "dist_snapshot Ts tg s ! j = (if fst (tg ! j) < s then dist_restriction (Ts ! fst (tg ! j)) (tg ! j) else [])"
  using assms by (simp add: dist_snapshot_def)

lemma dist_source_nth:
  assumes "j < length tg"
  shows "dist_in_source Ts tg s ps ! j = (if fst (tg ! j) < s then dist_restriction (Ts ! fst (tg ! j)) (tg ! j)
       else if fst (tg ! j) = s then dist_restriction ps (tg ! j) else [])"
  using assms by (simp add: dist_in_source_def)

lemma dist_source_bucket:
  assumes s: "s < length Ts" and j: "j < length tg"
  shows "length (dist_in_source Ts tg s (take i (Ts ! s)) ! j) \<le> length (snd (tg ! j))"
    "distinct (map fst (dist_in_source Ts tg s (take i (Ts ! s)) ! j))"
    "set (map fst (dist_in_source Ts tg s (take i (Ts ! s)) ! j)) \<subseteq> set (snd (tg ! j))"
proof -
  have D: "distinct (map fst (take i (Ts ! s)))" unfolding take_map[symmetric] by (rule distinct_take[OF dist_source(1)[OF s]])
  have O: "distinct (map fst (Ts ! fst (tg ! j)))" by (rule dist_source(1)[OF dist_target(1)[OF j]])
  show "length (dist_in_source Ts tg s (take i (Ts ! s)) ! j) \<le> length (snd (tg ! j))"
    unfolding dist_source_nth[OF j] using dist_restriction_len[OF D, of "tg ! j"] dist_restriction_len[OF O, of "tg ! j"] by simp
  show "distinct (map fst (dist_in_source Ts tg s (take i (Ts ! s)) ! j))"
    unfolding dist_source_nth[OF j] using dist_restriction_distinct[OF D, of "tg ! j"] dist_restriction_distinct[OF O, of "tg ! j"] by simp
  show "set (map fst (dist_in_source Ts tg s (take i (Ts ! s)) ! j)) \<subseteq> set (snd (tg ! j))"
    unfolding dist_source_nth[OF j] by (auto simp: dist_restriction_def)
qed

lemma dist_push_snapshot:
  assumes s: "s < length Ts" and ps: "set ps \<subseteq> set (Ts ! s)"
  shows "push_src (dist_marks N Ts tg s) ps (dist_snapshot Ts tg s) = dist_in_source Ts tg s ps"
proof -
  let ?M = "dist_marks N Ts tg s"
  let ?B = "dist_snapshot Ts tg s"
  have P: "\<forall>p\<in>set ps. distinct (?M ! fst p) \<and> set (?M ! fst p) \<subseteq> {..<length ?B}"
  proof (intro ballI)
    fix p assume p: "p \<in> set ps"
    have v: "fst p < N" using dist_source(2)[OF s] ps p by blast
    show "distinct (?M ! fst p) \<and> set (?M ! fst p) \<subseteq> {..<length ?B}"
      using dist_marks_row(1,2)[OF s v] by simp
  qed
  note Q = push_src_nth[OF P]
  show ?thesis
  proof (rule nth_equalityI)
    show "length (push_src ?M ps ?B) = length (dist_in_source Ts tg s ps)" using Q by simp
  next
    fix j assume J: "j < length (push_src ?M ps ?B)"
    then have j: "j < length tg" using Q by simp
    have e: "push_src ?M ps ?B ! j = rev (filter (\<lambda>p. j \<in> set (?M ! fst p)) ps) @ ?B ! j"
      using Q j by simp
    have mem: "j \<in> set (?M ! fst p) \<longleftrightarrow> fst (tg ! j) = s \<and> fst p \<in> set (snd (tg ! j))" if "p \<in> set ps" for p
    proof -
      have v: "fst p < N" using ps that dist_source(2)[OF s] by blast
      show ?thesis using dist_marks_mem[OF s v, of j] j by simp
    qed
    have F: "filter (\<lambda>p. j \<in> set (?M ! fst p)) ps =
        (if fst (tg ! j) = s then filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) ps else [])"
      using mem by (auto intro: filter_cong simp: filter_empty_conv)
    show "push_src ?M ps ?B ! j = dist_in_source Ts tg s ps ! j"
      unfolding e F dist_snapshot_nth[OF j] dist_source_nth[OF j] dist_restriction_def by simp
  qed
qed

lemma dist_push_prefix:
  "s < length Ts \<Longrightarrow>
     push_src (dist_marks N Ts tg s) (take i (Ts ! s)) (dist_snapshot Ts tg s) =
       dist_in_source Ts tg s (take i (Ts ! s))"
  by (intro dist_push_snapshot set_take_subset; assumption)

lemma dist_next:
  assumes s: "s < length Ts"
  shows "push_src (dist_marks N Ts tg s) (Ts ! s) (dist_snapshot Ts tg s) = dist_snapshot Ts tg (Suc s)"
  using dist_push_snapshot[OF s order_refl] by simp

lemma dist_snapshot_fold:
  assumes k: "k \<le> length Ts"
  shows "fold (\<lambda>s (bk, mb). let mb1 = reg_tg tg (groups (length Ts) tg ! s) mb in
         (push_src mb1 (Ts ! s) bk, unreg_tg tg (groups (length Ts) tg ! s) mb1)) [0..<k]
         (replicate (length tg) [], replicate N []) = (dist_snapshot Ts tg k, replicate N [])"
  using k
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have k: "k < length Ts" using Suc.prems by simp
  show ?case using Suc.IH[OF less_imp_le[OF k]] dist_next[OF k] dist_clear[OF k] by (simp add: Let_def)
qed

lemma dist_tail:
  assumes sn: "s \<le> n" and n: "n \<le> length Ts"
  shows "tval (tdist Ts tg (groups (length Ts) tg) s n (dist_snapshot Ts tg s) (replicate N [])) =
      (dist_snapshot Ts tg n, replicate N [])"
  using sn
proof (induction "n - s" arbitrary: s)
  case 0
  then have "s = n" by simp
  then show ?case by (simp add: tdist_val)
next
  case (Suc k)
  have s: "s < n" and k: "n - Suc s = k" using Suc.hyps(2) by simp_all
  have sl: "s < length Ts" using s n by linarith
  have H: "Suc s \<le> n" using s by simp
  note IH = Suc.hyps(1)[OF k[symmetric] H]
  show ?case
    by (subst tdist.simps) (simp add: s tdist_reg_val tdist_unreg_val tdist_push_val dist_clear[OF sl] dist_next[OF sl] IH)
qed

lemma dist_registration_fits:
  assumes s: "s < length Ts" and N: "2 * N + 1 < W" and T: "2 * length tg + 1 < W"
  defines "js \<equiv> groups (length Ts) tg ! s"
  shows "length js < W"
    "j \<in> set js \<Longrightarrow> j < length tg"
    "j \<in> set js \<Longrightarrow> length (snd (tg ! j)) < W"
    "j \<in> set js \<Longrightarrow> set (snd (tg ! j)) \<subseteq> {..<N}"
    "j \<in> set js \<Longrightarrow> distinct (snd (tg ! j))"
    "v < N \<Longrightarrow> 2 * (length ((replicate N ([]::nat list)) ! v) + length js) + 1 < W"
proof -
  have L: "length js \<le> length tg" using dist_group(4)[OF s] unfolding js_def .
  have E: "set js = {j. j < length tg \<and> fst (tg ! j) = s}" using dist_group(3)[OF s] unfolding js_def .
  show "length js < W" using L T by linarith
  assume m: "j \<in> set js"
  then show j: "j < length tg" unfolding E by simp
  show "length (snd (tg ! j)) < W" using dist_target_len[OF j] N by linarith
  show "set (snd (tg ! j)) \<subseteq> {..<N}" "distinct (snd (tg ! j))" by (rule dist_target(3,2)[OF j])+
next
  assume v: "v < N"
  have L: "length js \<le> length tg" using dist_group(4)[OF s] unfolding js_def .
  have LE: "2 * length js + 1 \<le> 2 * length tg + 1" by (intro add_le_mono1 mult_le_mono2 L)
  show "2 * (length ((replicate N ([]::nat list)) ! v) + length js) + 1 < W"
    using v le_less_trans[OF LE T] by simp
qed

lemma dist_job_safety:
  assumes s: "s < length Ts" and N: "2 * N + 1 < W" and T: "2 * length tg + 1 < W"
  shows "length (Ts ! s) < W"
    "p \<in> set (Ts ! s) \<Longrightarrow> fst p < length (dist_marks N Ts tg s)"
    "p \<in> set (Ts ! s) \<Longrightarrow> length (dist_marks N Ts tg s ! fst p) < W"
proof -
  show "length (Ts ! s) < W" using dist_source_len[OF s] N by linarith
  assume p: "p \<in> set (Ts ! s)"
  have v: "fst p < N" by (rule dist_source(2)[OF s p])
  show "fst p < length (dist_marks N Ts tg s)" unfolding dist_marks_nth(1)[OF s] by (rule v)
  have "length (dist_marks N Ts tg s ! fst p) \<le> length tg"
    by (rule order_trans[OF dist_marks_row(3)[OF s v] dist_group(4)[OF s]])
  then show "length (dist_marks N Ts tg s ! fst p) < W" using T by linarith
qed

abbreviation "dist_inner s i q \<equiv>
  fold (\<lambda>t bs. bs[t := Ts ! s ! i # bs ! t])
    (take q (dist_marks N Ts tg s ! fst (Ts ! s ! i)))
    (push_src (dist_marks N Ts tg s) (take i (Ts ! s)) (dist_snapshot Ts tg s))"

lemma dist_inner_len:
  assumes s: "s < length Ts"
  shows "length (dist_inner s i q) = length tg"
proof -
  have L: "length (fold (\<lambda>t a. a[t := p # a ! t]) ts b) = length b"
    for p :: "nat \<times> int" and ts b
    by (induction ts arbitrary: b) simp_all
  show ?thesis by (simp only: L dist_push_prefix[OF s] dist_in_source_len)
qed

lemma dist_inner_bucket:
  assumes s: "s < length Ts" and i: "i < length (Ts ! s)" and t: "t < length tg"
  shows "length (dist_inner s i q ! t) \<le> length (snd (tg ! t))"
    "distinct (map fst (dist_inner s i q ! t))"
    "set (map fst (dist_inner s i q ! t)) \<subseteq> set (snd (tg ! t))"
proof -
  let ?M = "dist_marks N Ts tg s"
  let ?p = "Ts ! s ! i"
  let ?js = "?M ! fst ?p"
  let ?b = "push_src ?M (take i (Ts ! s)) (dist_snapshot Ts tg s)"
  let ?b1 = "push_src ?M (take (Suc i) (Ts ! s)) (dist_snapshot Ts tg s)"
  have p: "?p \<in> set (Ts ! s)" by (rule nth_mem[OF i])
  have v: "fst ?p < N" by (rule dist_source(2)[OF s p])
  have b: "length ?b = length tg" by (simp only: dist_push_prefix[OF s] dist_in_source_len)
  note R = dist_marks_row(1,2)[OF s v]
  have P: "distinct (take q ?js)" "set (take q ?js) \<subseteq> {..<length ?b}"
    using R set_take_subset[of q ?js] by (auto simp: b intro: distinct_take)
  have B: "?b1 = fold (\<lambda>t a. a[t := ?p # a ! t]) ?js ?b"
    by (simp add: push_src_def take_Suc_conv_app_nth[OF i])
  have full: "?b1 ! t = (if t \<in> set ?js then ?p # ?b ! t else ?b ! t)"
    using fold_cons_at[OF R(1), of ?b ?p] R(2) t b B by simp
  have piece: "dist_inner s i q ! t = (if t \<in> set (take q ?js) then ?p # ?b ! t else ?b ! t)"
    using fold_cons_at[OF P, of ?p] b t by simp
  have E: "dist_inner s i q ! t = ?b1 ! t \<or> dist_inner s i q ! t = ?b ! t"
    using set_take_subset[of q ?js] unfolding full piece by auto
  note Q = dist_source_bucket[OF s t]
  show "length (dist_inner s i q ! t) \<le> length (snd (tg ! t))"
    using E Q(1)[of i] Q(1)[of "Suc i"] unfolding dist_push_prefix[OF s] by auto
  show "distinct (map fst (dist_inner s i q ! t))"
    using E Q(2)[of i] Q(2)[of "Suc i"] unfolding dist_push_prefix[OF s] by auto
  show "set (map fst (dist_inner s i q ! t)) \<subseteq> set (snd (tg ! t))"
    using E Q(3)[of i] Q(3)[of "Suc i"] unfolding dist_push_prefix[OF s] by (elim disjE; simp only:)
qed

lemma dist_inner_safety:
  assumes s: "s < length Ts" and i: "i < length (Ts ! s)"
    and q: "q < length (dist_marks N Ts tg s ! fst (Ts ! s ! i))" and N: "2 * N + 1 < W"
  defines "j \<equiv> dist_marks N Ts tg s ! fst (Ts ! s ! i) ! q"
  shows "j < length (dist_inner s i q)" "2 * length (dist_inner s i q ! j) + 1 < W"
proof -
  let ?p = "Ts ! s ! i"
  let ?js = "dist_marks N Ts tg s ! fst ?p"
  have v: "fst ?p < N" by (rule dist_source(2)[OF s nth_mem[OF i]])
  have j: "j < length tg"
    using dist_marks_row(2)[OF s v] nth_mem[OF q] unfolding j_def by blast
  show "j < length (dist_inner s i q)" unfolding dist_inner_len[OF s] by (rule j)
  have L: "length (dist_inner s i q ! j) \<le> N"
    by (rule order_trans[OF dist_inner_bucket(1)[OF s i j] dist_target_len[OF j]])
  show "2 * length (dist_inner s i q ! j) + 1 < W"
    by (rule le_less_trans[OF add_le_mono1[OF mult_le_mono2[OF L]] N])
qed

lemma dist_source_mono:
  assumes i: "i \<le> k" and j: "j < length tg"
  shows "\<exists>l. dist_in_source Ts tg s (take k (Ts ! s)) ! j =
       l @ dist_in_source Ts tg s (take i (Ts ! s)) ! j"
proof -
  let ?T = "Ts ! s"
  have E: "take k ?T = take i ?T @ drop i (take k ?T)"
  proof -
    have "take i (take k ?T) = take i ?T" by (simp add: min.absorb1 i)
    then show ?thesis using append_take_drop_id[of i "take k ?T"] by simp
  qed
  show ?thesis
  proof (cases "fst (tg ! j) = s")
    case False
    then show ?thesis unfolding dist_source_nth[OF j] by (intro exI[where x="[]"]) simp
  next
    case True
    let ?F = "dist_restriction (drop i (take k ?T)) (tg ! j)"
    have A: "\<not> fst (tg ! j) < s" using True by simp
    have "dist_restriction (take k ?T) (tg ! j) = dist_restriction (take i ?T @ drop i (take k ?T)) (tg ! j)"
      by (rule arg_cong[OF E])
    also have "\<dots> = ?F @ dist_restriction (take i ?T) (tg ! j)" by (simp add: dist_restriction_def)
    finally have F: "dist_restriction (take k ?T) (tg ! j) = ?F @ dist_restriction (take i ?T) (tg ! j)" .
    show ?thesis by (intro exI[where x="?F"]) (simp only: dist_source_nth[OF j] A True less_irrefl if_True if_False simp_thms F)
  qed
qed

lemma dist_source_length_mono:
  "i \<le> k \<Longrightarrow> j < length tg \<Longrightarrow>
     length (dist_in_source Ts tg s (take i (Ts ! s)) ! j) \<le>
     length (dist_in_source Ts tg s (take k (Ts ! s)) ! j)"
  using dist_source_mono[of i k j s] by auto

end

lemma dist_srt_source:
  assumes z: "src_ok N z"
  shows "distinct (map fst (srt z))" "set (map fst (srt z)) = set (fst z)" "sorted (map snd (srt z))"
    "set (map fst (srt z)) \<subseteq> {..<N}" "mag (srt z) \<le> 2 * N"
proof -
  have S: "distinct (fst z)" "length (snd z) = length (fst z)"
      "\<forall>y\<in>set (snd z). - 2 * int (length (fst z)) \<le> y \<and> y \<le> 0"
      "set (fst z) \<subseteq> {..<N}" using z unfolding src_ok_def by blast+
  show "distinct (map fst (srt z))" "set (map fst (srt z)) = set (fst z)" "sorted (map snd (srt z))"
    by (rule srt_spec(1,2,3)[OF S(1,2,3)])+
  then show "set (map fst (srt z)) \<subseteq> {..<N}" using S(4) by simp
  show "mag (srt z) \<le> 2 * N" by (rule srt_mag[OF z])
qed

lemma dist_fit_rmany:
  assumes srcs: "\<forall>z\<in>set srcs. src_ok N z"
    and tg: "\<forall>t\<in>set tg. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
  shows "dist_fit N (map srt srcs) tg"
proof (rule dist_fit.intro)
  show "\<forall>j<length tg. fst (tg ! j) < length (map srt srcs) \<and>
       distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}"
  proof (intro allI impI)
    fix j assume j: "j < length tg"
    have T: "fst (tg ! j) < length srcs \<and> distinct (snd (tg ! j)) \<and>
         set (snd (tg ! j)) \<subseteq> set (fst (srcs ! fst (tg ! j)))" using tg nth_mem[OF j] by blast
    have S: "src_ok N (srcs ! fst (tg ! j))" using T srcs by simp
    show "fst (tg ! j) < length (map srt srcs) \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}"
      using T S by (auto simp: src_ok_def)
  qed
  show "\<forall>s<length (map srt srcs). distinct (map fst (map srt srcs ! s)) \<and> (\<forall>p\<in>set (map srt srcs ! s). fst p < N)"
  proof (intro allI impI)
    fix s assume s: "s < length (map srt srcs)"
    have S: "src_ok N (srcs ! s)" using srcs s by simp
    show "distinct (map fst (map srt srcs ! s)) \<and> (\<forall>p\<in>set (map srt srcs ! s). fst p < N)"
      using s dist_srt_source(1,4)[OF S] by auto
  qed
qed

lemma dist_final_from_rmany:
  assumes srcs: "\<forall>z\<in>set srcs. src_ok N z"
    and tg: "\<forall>t\<in>set tg. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    and j: "j < length tg"
  defines "out \<equiv> dist_snapshot (map srt srcs) tg (length srcs) ! j"
  shows "length out = length (snd (tg ! j))" "distinct (map fst out)"
    "set (map fst out) = set (snd (tg ! j))" "sorted (map snd (rev out))"
proof -
  interpret D: dist_fit N "map srt srcs" tg by (rule dist_fit_rmany[OF srcs tg])
  let ?t = "tg ! j"
  let ?s = "fst ?t"
  let ?z = "srcs ! ?s"
  have s: "?s < length srcs" using D.dist_target(1)[OF j] by simp
  have tz: "set (snd ?t) \<subseteq> set (fst ?z)" using tg nth_mem[OF j] by blast
  have z: "src_ok N ?z" using srcs s by simp
  have out: "out = dist_restriction (srt ?z) ?t"
    unfolding out_def D.dist_snapshot_nth[OF j] using s by simp
  show S: "set (map fst out) = set (snd ?t)"
    unfolding out dist_restriction_set dist_srt_source(2)[OF z] using tz by auto
  show F: "distinct (map fst out)"
    unfolding out by (rule dist_restriction_distinct[OF dist_srt_source(1)[OF z]])
  show "length out = length (snd ?t)"
    using distinct_card[OF F] distinct_card[OF D.dist_target(2)[OF j]] S by simp
  show "sorted (map snd (rev out))"
    unfolding out dist_restriction_def rev_rev_ident by (rule sorted_filter[OF dist_srt_source(3)[OF z]])
qed

subsection \<open>Distributing source labels to all restriction targets\<close>

text \<open>The outer loop uses the groups in source order. It extracts one sorted
  source row and one group, registers the targets, distributes the labels,
  and clears the marks. The group and sorted row are freed before the next
  source since neither will be used again.\<close>

type_synonym wd_targets = "(nat \<times> nat list) option list"
type_synonym wdist_state = "wpush_table \<times> nat list option list \<times> wd_targets \<times> wpush_table \<times> nat list option list"

abbreviation "wdist_state_assn TY \<equiv> wpush_table_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a wtarget_assn TY \<times>\<^sub>a wpush_table_assn TY \<times>\<^sub>a bk_assn TY"

definition wdist_source :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wdist_state \<Rightarrow> (wdist_state,ecost) nrest" where
  "wdist_source TY s x = (case x of (ss,gs,targets,bs,mb) \<Rightarrow> doN {
     (ps,ss) \<leftarrow> mop_oarray_extract ss s;
     (js,gs) \<leftarrow> mop_oarray_extract gs s;
     (targets,mb) \<leftarrow> wmark_targets TY False js targets mb;
     (bs,mb) \<leftarrow> wpush_all TY ps (bs,mb);
     (targets,mb) \<leftarrow> wmark_targets TY True js targets mb;
     darc_forget ps;
     vforget js;
     RETURN (ss,gs,targets,bs,mb) })"

definition wdist_all :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wdist_state
    \<Rightarrow> (wd_targets \<times> wpush_table \<times> nat list option list,ecost) nrest" where
  "wdist_all TY ns x = doN {
     (ss,gs,tg,bs,mb) \<leftarrow> wfor TY 0 ns (wdist_source TY) x;
     mop_oarray_free ss;
     mop_oarray_free gs;
     RETURN (tg,bs,mb) }"

sepref_register darc_forget "wdist_source TYPE('l::len2)" "wdist_all TYPE('l::len2)"

sepref_def wdist_source_impl is "uncurry (PR_CONST (wdist_source TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wdist_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wdist_state_assn TYPE('l)"
  unfolding PR_CONST_def wdist_source_def by sepref

sepref_def wdist_all_impl is "uncurry (PR_CONST (wdist_all TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wdist_state_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wtarget_assn TYPE('l) \<times>\<^sub>a wpush_table_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdist_all_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kdist :: "(char list, nat) acost" where
  "Kdist = Kpush_total + (Kmark_total + (mop_array_nth_cost + (for_it_cost + for_exit_cost)))"

lemma Kdist_parts:
  "Kpush_total \<le> Kdist" "Kmark_total \<le> Kdist" "mop_array_nth_cost \<le> Kdist"
  "for_it_cost \<le> Kdist" "for_exit_cost \<le> Kdist"
  unfolding Kdist_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kdist: "wfR2 Kdist"
  unfolding Kdist_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_Kpush_total wfR2_Kmark_total)

lemma darc_forget_K:
  "darc_forget xs \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding darc_forget_def by (simp add: lift_acost_zero)

definition wdist_row_time ::
  "(nat \<times> nat list) list \<Rightarrow> nat list \<Rightarrow> (nat \<times> int) list \<Rightarrow> nat list list \<Rightarrow> nat" where
  "wdist_row_time tg js ps mb =
    ttime (tdist_reg tg js mb) +
      (ttime (tdist_push (reg_tg tg js mb) ps []) +
        ttime (tdist_unreg tg js (reg_tg tg js mb)))"

lemma wdist_source_spec:
  assumes ss: "s < length SS" "SS ! s = Some ps"
    and gs: "s < length GG" "GG ! s = Some (rev js)"
    and n: "length js < max_snat LENGTH('l::len2)"
    and tgt: "\<And>j. j \<in> set js \<Longrightarrow> j < length tg"
    and tf: "\<And>j. j \<in> set js \<Longrightarrow> length (snd (tg ! j)) < max_snat LENGTH('l)"
    and vs: "\<And>j. j \<in> set js \<Longrightarrow> set (snd (tg ! j)) \<subseteq> {..<length mb}"
    and d: "\<And>j. j \<in> set js \<Longrightarrow> distinct (snd (tg ! j))"
    and c: "\<And>v. v < length mb \<Longrightarrow> 2 * (length (mb ! v) + length js) + 1 < max_snat LENGTH('l)"
    and f: "wpush_fits TYPE('l) (reg_tg tg js mb) ps bs"
  shows "wdist_source TYPE('l) s (SS,GG,wtarget_rows tg,map (Some \<circ> rev) bs,wmarked mb) \<le>
    SPECT (emb (\<lambda>x. x = (SS[s := None],GG[s := None],wtarget_rows tg,
         map (Some \<circ> rev) (push_src (reg_tg tg js mb) ps bs),wmarked (unreg_tg tg js (reg_tg tg js mb))))
      (lift_acost ((2 + wdist_row_time tg js ps mb) *m Kdist)))"
proof -
  let ?C = Kdist
  let ?mb1 = "reg_tg tg js mb"
  let ?mb2 = "unreg_tg tg js ?mb1"
  let ?R = "tdist_reg tg js mb"
  let ?P = "tdist_push ?mb1 ps bs"
  let ?U = "tdist_unreg tg js ?mb1"
  let ?B = "map (Some \<circ> rev) bs"
  let ?BR = "map (Some \<circ> rev) (push_src ?mb1 ps bs)"
  let ?tg = "wtarget_rows tg"
  have A: "mop_oarray_extract SS s \<le> SPECT
      (emb (\<lambda>x. x = (ps,SS[s := None])) (lift_acost (1 *m ?C)))"
    using extract_K[OF ss(1) _ Kdist_parts(3)] ss(2) by simp
  have B: "mop_oarray_extract GG s \<le> SPECT
      (emb (\<lambda>x. x = (rev js,GG[s := None])) (lift_acost (1 *m ?C)))"
    using extract_K[OF gs(1) _ Kdist_parts(3)] gs(2) by simp
  have R: "wmark_targets TYPE('l) False (rev js) ?tg (wmarked mb) \<le> SPECT
      (emb (\<lambda>x. x = (?tg,wmarked ?mb1)) (lift_acost (ttime ?R *m ?C)))"
    using simr_mono[OF wmark_register_simr[OF n tgt tf vs d c] Kdist_parts(2)]
    by (simp only: simr_def tdist_reg_val)
  have P: "wpush_all TYPE('l) ps (?B,wmarked ?mb1) \<le> SPECT
      (emb (\<lambda>x. x = (?BR,wmarked ?mb1)) (lift_acost (ttime ?P *m ?C)))"
    using simr_mono[OF wpush_all_simr[OF f] Kdist_parts(1)] unfolding simr_def map_map tdist_push_val .
  have len: "length ?mb1 = length mb"
  proof -
    have "\<forall>j\<in>set js. distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<length mb}"
      using d vs by blast
    then show ?thesis using reg_tg_nth by blast
  qed
  have vb: "set (snd (tg ! j)) \<subseteq> {..<length ?mb1}" if "j \<in> set js" for j
    using vs[OF that] unfolding len .
  have U: "wmark_targets TYPE('l) True (rev js) ?tg (wmarked ?mb1) \<le> SPECT
      (emb (\<lambda>x. x = (?tg,wmarked ?mb2)) (lift_acost (ttime ?U *m ?C)))"
    using simr_mono[OF wmark_clear_simr[OF n tgt tf vb] Kdist_parts(2)]
    unfolding simr_def tdist_unreg_val .
  have price: "1 + (1 + (ttime ?R + (ttime ?P + (ttime ?U + (0 + (0 + 0)))))) =
      2 + wdist_row_time tg js ps mb"
    unfolding wdist_row_time_def tdist_push_time by presburger
  show ?thesis unfolding wdist_source_def prod.case price[symmetric]
    apply (rule spec_bindK[OF A], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF B], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF R], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF P], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF U], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF darc_forget_K])
    apply (rule spec_bindK[OF vforget_K])
    by (rule spec_retK[where n=0]) simp
qed

context dist_fit
begin

lemma wdist_push_fits:
  assumes s: "s < length Ts"
    and W: "2 * N + 1 < max_snat LENGTH('l::len2)" "2 * length tg + 1 < max_snat LENGTH('l)"
  shows "wpush_fits TYPE('l) (dist_marks N Ts tg s) (Ts ! s) (dist_snapshot Ts tg s)"
  unfolding wpush_fits_def
proof (intro conjI allI impI)
  show "length (Ts ! s) < max_snat LENGTH('l)" by (rule dist_job_safety(1)[OF s W])
  fix i assume i: "i < length (Ts ! s)"
  let ?p = "Ts ! s ! i"
  let ?mb = "dist_marks N Ts tg s"
  let ?js = "?mb ! fst ?p"
  let ?b = "push_src ?mb (take i (Ts ! s)) (dist_snapshot Ts tg s)"
  note P = dist_job_safety(2,3)[OF s W nth_mem[OF i]]
  show "wpush_pair_fits TYPE('l) ?mb ?p ?b"
    unfolding wpush_pair_fits_def Let_def
    by (intro conjI allI impI P dist_inner_safety[OF s i _ W(1)])
qed

abbreviation "wdist_steps s \<equiv> wdist_row_time tg (groups (length Ts) tg ! s) (Ts ! s) (replicate N [])"

lemma wdist_steps_pos: "3 \<le> wdist_steps s"
  unfolding wdist_row_time_def tdist_reg_time tdist_unreg_time tdist_push_time by presburger

lemma wdist_steps_exact:
  assumes sn: "s \<le> n" and n: "n \<le> length Ts"
  shows "ttime (tdist Ts tg (groups (length Ts) tg) s n (dist_snapshot Ts tg s) (replicate N [])) =
    sum_list (map wdist_steps [s..<n]) + 1"
  using sn
proof (induction "n - s" arbitrary: s)
  case 0
  then have "s = n" by simp
  then show ?case by (simp add: tdist.simps)
next
  case (Suc k)
  have s: "s < n" using Suc.hyps(2) Suc.prems by simp
  have sl: "s < length Ts" using s n by linarith
  have k: "n - Suc s = k" using Suc.hyps(2) by simp
  have ns: "Suc s \<le> n" using s by simp
  note IH = Suc.hyps(1)[OF k[symmetric] ns]
  show ?case
    apply (subst tdist.simps)
    unfolding if_P[OF s] tick_simps tdist_reg_val tdist_push_val tdist_unreg_val
      dist_clear[OF sl] dist_next[OF sl] IH wdist_row_time_def
      upt_conv_Cons[OF s] list.map sum_list.Cons
    by (simp only: tdist_push_time add.assoc)
qed

definition wdist_consumed :: "nat \<Rightarrow> 'a option list \<Rightarrow> 'a option list" where
  "wdist_consumed i rows = replicate i None @ drop i rows"

lemma wdist_consumed_next:
  assumes "i < length rows"
  shows "i < length (wdist_consumed i rows)"
    "wdist_consumed i rows ! i = rows ! i"
    "(wdist_consumed i rows)[i := None] = wdist_consumed (Suc i) rows"
  using rnone_step[OF assms] assms unfolding wdist_consumed_def by simp_all

theorem wdist_all_simr:
  assumes ns: "ns = length Ts" "ns < max_snat LENGTH('l::len2)"
    and W: "2 * N + 1 < max_snat LENGTH('l)" "2 * length tg + 1 < max_snat LENGTH('l)"
  shows "simr (\<lambda>r x. r = (wtarget_rows tg,map (Some \<circ> rev) (fst x),wmarked (snd x))) (2 *m Kdist)
    (tdist Ts tg (groups ns tg) 0 ns (replicate (length tg) []) (replicate N []))
    (wdist_all TYPE('l) ns (map Some Ts,map (Some \<circ> rev) (groups ns tg),wtarget_rows tg,
      map Some (replicate (length tg) []),wmarked (replicate N [])))"
proof -
  let ?C = Kdist
  let ?G = "groups (length Ts) tg"
  let ?S = "map Some Ts"
  let ?GS = "map (Some \<circ> rev) ?G"
  let ?T = "wtarget_rows tg"
  let ?M = "replicate N [] :: nat list list"
  let ?bk = "\<lambda>s. map (Some \<circ> rev) (dist_snapshot Ts tg s)"
  let ?X = "\<lambda>s. (wdist_consumed s ?S,wdist_consumed s ?GS,?T,?bk s,wmarked ?M)"
  let ?I = "\<lambda>s x. x = ?X s"
  let ?L = "(?S,?GS,?T,map Some (replicate (length tg) [] :: (nat \<times> int) list list),wmarked ?M)"
  let ?q = "\<lambda>s. 2 + wdist_steps s"
  let ?p = "\<lambda>s. 2 * wdist_steps s"
  let ?sum = "sum_list (map ?p [0..<ns]) + 1"
  let ?t = "tdist Ts tg ?G 0 ns (replicate (length tg) []) ?M"
  have I0: "?I 0 ?L" by (simp add: wdist_consumed_def)
  have T: "\<forall>j<length tg. fst (tg ! j) < length Ts" using targets by blast
  have lg: "length ?G = length Ts" by (rule groups_nth(1)[OF T])
  have U: "wfor TYPE('l) 0 ns (wdist_source TYPE('l)) ?L \<le>
      SPECT (emb (?I ns) (lift_acost (?sum *m ?C)))"
  proof (rule wfor_nrule[OF zero_le ns(2), where I="?I" and C="\<lambda>s. ?q s *m ?C"])
    show "?I 0 ?L" by (rule I0)
    show "wfR2 (?q s *m ?C)" for s by (rule wfR2_costmult[OF wfR2_Kdist])
    show "for_exit_cost \<le> ?C" by (rule Kdist_parts(5))
    have fee: "for_it_cost \<le> 1 *m ?C" using Kdist_parts(4) by (simp only: costmult_one)
    show "?q s *m ?C + for_it_cost \<le> ?p s *m ?C" for s
    proof -
      have "?q s *m ?C + for_it_cost \<le> ?q s *m ?C + 1 *m ?C" by (rule acost_add_mono_nat[OF acost_le_refl fee])
      also have "\<dots> = (?q s + 1) *m ?C" by (rule costmult_add_left[symmetric])
      also have "\<dots> \<le> ?p s *m ?C" by (rule costmult_mono_left) (use wdist_steps_pos[of s] in presburger)
      finally show ?thesis .
    qed
  next
    fix s x assume s: "0 \<le> s" "s < ns" and X: "?I s x"
    have k: "s < length Ts" using s ns by simp
    let ?js = "?G ! s"
    have g: "s < length ?G" using lg k by simp
    have a: "s < length ?S" "s < length ?GS" using k g by simp_all
    note S = wdist_consumed_next[OF a(1)]
    note G = wdist_consumed_next[OF a(2)]
    have Y: "wdist_consumed s ?S ! s = Some (Ts ! s)" "wdist_consumed s ?GS ! s = Some (rev ?js)"
      unfolding S(2) G(2) using k g by simp_all
    note F = dist_registration_fits[OF k W]
    have V: "set (snd (tg ! j)) \<subseteq> {..<length ?M}" if "j \<in> set ?js" for j using F(4)[OF that] by simp
    have B: "2 * (length (?M ! v) + length ?js) + 1 < max_snat LENGTH('l)" if "v < length ?M" for v
      by (rule F(6)) (use that in simp)
    note L = wdist_source_spec[OF S(1) Y(1) G(1) Y(2) F(1,2,3) V F(5) B wdist_push_fits[OF k W]]
    show "wdist_source TYPE('l) s x \<le> SPECT (emb (?I (Suc s)) (lift_acost (?q s *m ?C)))"
      unfolding X using L unfolding S(3) G(3) dist_next[OF k] dist_clear[OF k] .
  qed
  have Ta: "tval ?t = (dist_snapshot Ts tg ns,?M)" using dist_tail[OF zero_le, of ns] ns by simp
  have ar: "sum_list (map ?p xs) = 2 * sum_list (map wdist_steps xs)" for xs
    by (induction xs) (simp_all add: algebra_simps)
  have full: "ns \<le> length Ts" using ns(1) by simp
  have ct: "ttime ?t = sum_list (map wdist_steps [0..<ns]) + 1"
    using wdist_steps_exact[OF zero_le full] ns(1) by simp
  have cost: "?sum \<le> ttime ?t * 2" unfolding ct ar by presburger
  have empty: "wdist_consumed ns ?S = replicate ns None" "wdist_consumed ns ?GS = replicate ns None"
    using lg ns unfolding wdist_consumed_def by simp_all
  have F: "mop_oarray_free (wdist_consumed ns ?S) \<le> SPECT (emb (\<lambda>x. x = ()) (lift_acost (0 *m ?C)))"
    unfolding empty by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  have G: "mop_oarray_free (wdist_consumed ns ?GS) \<le> SPECT (emb (\<lambda>x. x = ()) (lift_acost (0 *m ?C)))"
    unfolding empty by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  have X: "wdist_all TYPE('l) ns ?L \<le>
      SPECT (emb (\<lambda>x. x = (?T,?bk ns,wmarked ?M)) (lift_acost ((?sum + (0 + (0 + 0))) *m ?C)))"
    unfolding wdist_all_def
    apply (rule spec_bindK[OF U], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF F], rule spec_bindK[OF G])
    by (rule spec_retK[where n=0]) simp
  show ?thesis unfolding simr_def ns(1) costmult_assoc
    apply (rule spec_moreK)
     apply (use X Ta ns in \<open>simp only: add_0_right fst_conv snd_conv\<close>)
    using cost ns by simp
qed

lemmas wdist_all_llvm = llvm_costed_refinement[OF wdist_all_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wdist_all_simr[unfolded simr_def]]

end

subsection \<open>Bucket sorting the labelled vertices of a child\<close>

type_synonym wsrt_pairs = "(nat \<times> int) list"
type_synonym wsrt_buckets = "wsrt_pairs option list"

abbreviation "wsrt_pair_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a sint_assn' TY"
abbreviation "wsrt_buckets_assn TY \<equiv> eoarray_assn (darc_assn TY)"

lemma wsrt_init_rel[sepref_gen_algo_rules]:
  "GEN_ALGO (0::nat, 0::int)
    (is_init (pure ((snat_rel :: ('l::len2 word \<times> nat) set) \<times>\<^sub>r
         (sint_rel :: ('l word \<times> int) set))))"
  using is_init_pure_prod[OF is_init_snat[where 'a='l] is_init_sint[where 'a='l]] by simp

lemma wsrt_init_inv[sepref_gen_algo_rules]:
  "GEN_ALGO (0::nat, 0::int)
    (is_init (invalid_assn (pure ((snat_rel :: ('l::len2 word \<times> nat) set) \<times>\<^sub>r
         (sint_rel :: ('l word \<times> int) set)))))"
  by (rule is_init_invalid_pure[OF wsrt_init_rel])

lemmas [sepref_fr_rules] = dpush_hfref[OF is_init_darc] dempty_hfref[OF is_init_darc]

definition wsrt_alloc_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wsrt_buckets \<Rightarrow> (wsrt_buckets, ecost) nrest" where
  "wsrt_alloc_at TY i b = doN { e \<leftarrow> mop_dempty (wsrt_pair_assn TY) TY; mop_oarray_upd b i e }"

definition wsrt_alloc :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (wsrt_buckets, ecost) nrest" where
  "wsrt_alloc TY n = doN { b \<leftarrow> mop_oarray_new n; wfor TY 0 n (wsrt_alloc_at TY) b }"

definition wsrt_bpush :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<times> int
    \<Rightarrow> wsrt_buckets \<Rightarrow> (wsrt_buckets \<times> nat, ecost) nrest" where
  "wsrt_bpush TY j p b = doN {
     (xs,b) \<leftarrow> mop_oarray_extract b j;
     ASSERT (length xs + length xs + 1 < max_snat LENGTH('l));
     xs \<leftarrow> mop_dpush xs p;
     b \<leftarrow> mop_oarray_upd b j xs;
     RETURN (b,j) }"

definition wsrt_push :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int
    \<Rightarrow> nat \<Rightarrow> wsrt_buckets \<Rightarrow> (wsrt_buckets, ecost) nrest" where
  "wsrt_push TY vs ys sh i b = doN {
     v \<leftarrow> mop_array_nth vs i;
     y \<leftarrow> mop_array_nth ys i;
     ASSERT (0 \<le> y + sh \<and> y + sh \<in> sints LENGTH('l));
     a \<leftarrow> SPECc2 ''add'' (+) y sh;
     j \<leftarrow> wnat a;
     (b,_) \<leftarrow> wsrt_bpush TY j (v,y) b;
     RETURN b }"

definition wsrt_emit :: "'l::len2 itself \<Rightarrow> wsrt_pairs \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wsrt_pairs
    \<Rightarrow> (wsrt_pairs, ecost) nrest" where
  "wsrt_emit TY row n i out = doN {
     ASSERT (i < n);
     j \<leftarrow> SPECc2 ''sub'' (-) n i;
     k \<leftarrow> SPECc2 ''sub'' (-) j 1;
     x \<leftarrow> mop_dnth row k;
     ASSERT (length out + length out + 1 < max_snat LENGTH('l));
     mop_dpush out x }"

definition wsrt_row :: "'l::len2 itself \<Rightarrow> wsrt_pairs \<Rightarrow> wsrt_pairs \<Rightarrow> (wsrt_pairs, ecost) nrest" where
  "wsrt_row TY row out = doN {
     n \<leftarrow> mop_dlen row;
     wfor TY 0 n (wsrt_emit TY row n) out }"

definition wsrt_drain :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wsrt_buckets \<times> wsrt_pairs
    \<Rightarrow> (wsrt_buckets \<times> wsrt_pairs, ecost) nrest" where
  "wsrt_drain TY i x = (case x of (b,out) \<Rightarrow> doN {
     (row,b) \<leftarrow> mop_oarray_extract b i;
     out \<leftarrow> wsrt_row TY row out;
     darc_forget row;
     RETURN (b,out) })"

definition wsrt :: "'l::len2 itself \<Rightarrow> cp_child \<Rightarrow> (wsrt_pairs, ecost) nrest" where
  "wsrt TY c = (case c of (n,vs,ys) \<Rightarrow> doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 2*n+1 < max_snat LENGTH('l));
     n2 \<leftarrow> SPECc2 ''mul'' (*) 2 n;
     k \<leftarrow> SPECc2 ''add'' (+) n2 1;
     s \<leftarrow> wcp_int n2;
     b \<leftarrow> wsrt_alloc TY k;
     b \<leftarrow> wfor TY 0 n (wsrt_push TY vs ys s) b;
     out \<leftarrow> mop_dempty (wsrt_pair_assn TY) TY;
     (b,out) \<leftarrow> wfor TY 0 k (wsrt_drain TY) (b,out);
     mop_oarray_free b;
     RETURN out })"

sepref_register "wsrt_alloc_at TYPE('l::len2)" "wsrt_alloc TYPE('l::len2)" "wsrt_bpush TYPE('l::len2)"
  "wsrt_push TYPE('l::len2)" "wsrt_emit TYPE('l::len2)" "wsrt_row TYPE('l::len2)"
  "wsrt_drain TYPE('l::len2)" "wsrt TYPE('l::len2)"

sepref_def wsrt_alloc_impl is "PR_CONST (wsrt_alloc TYPE('l::len2))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a wsrt_buckets_assn TYPE('l)"
  unfolding PR_CONST_def wsrt_alloc_def wsrt_alloc_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wsrt_bpush_impl is "uncurry2 (PR_CONST (wsrt_bpush TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wsrt_pair_assn TYPE('l))\<^sup>k
      *\<^sub>a (wsrt_buckets_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsrt_buckets_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wsrt_bpush_def by sepref

sepref_def wsrt_push_impl is "uncurry4 (PR_CONST (wsrt_push TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (cpint_assn TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wsrt_buckets_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsrt_buckets_assn TYPE('l)"
  unfolding PR_CONST_def wsrt_push_def by sepref

sepref_def wsrt_emit_impl is "uncurry3 (PR_CONST (wsrt_emit TYPE('l::len2)))"
  :: "(darc_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (darc_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a darc_assn TYPE('l)"
  unfolding PR_CONST_def wsrt_emit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wsrt_row_impl is "uncurry (PR_CONST (wsrt_row TYPE('l::len2)))"
  :: "(darc_assn TYPE('l::len2))\<^sup>k *\<^sub>a (darc_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a darc_assn TYPE('l)"
  unfolding PR_CONST_def wsrt_row_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wsrt_drain_impl is "uncurry (PR_CONST (wsrt_drain TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wsrt_buckets_assn TYPE('l) \<times>\<^sub>a darc_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wsrt_buckets_assn TYPE('l) \<times>\<^sub>a darc_assn TYPE('l)"
  unfolding PR_CONST_def wsrt_drain_def by sepref

sepref_def wsrt_impl is "PR_CONST (wsrt TYPE('l::len2))"
  :: "(cpc_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a darc_assn TYPE('l)"
  unfolding PR_CONST_def wsrt_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wsrt_alloc_at_spec:
  assumes "i < length a" "a ! i = None"
  shows "wsrt_alloc_at TYPE('l::len2) i a \<le> SPECT (emb (\<lambda>r. r = a[i := Some []]) (lift_acost blk_on))"
  unfolding wsrt_alloc_at_def mop_dempty_def mop_oarray_upd_def mop_eo_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_on_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (use assms in simp; fail))+
  done

lemma wsrt_alloc_spec:
  assumes n: "n < max_snat LENGTH('l::len2)" and K: "blk_on + for_it_cost \<le> K" "for_exit_cost \<le> K"
    "cost'_narray_new 1 \<le> K"
  shows "wsrt_alloc TYPE('l) n \<le> SPECT (emb (\<lambda>r. r = map Some (replicate n [])) (lift_acost ((2 * n + 2) *m K)))"
proof -
  let ?I = "\<lambda>i a. a = map Some (replicate i ([] :: wsrt_pairs)) @ replicate (n - i) None"
  have W: "wfor TYPE('l) 0 n (wsrt_alloc_at TYPE('l)) (replicate n None)
      \<le> SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le n, where I = "?I" and C = "\<lambda>_. blk_on"])
    show "?I 0 (replicate n None)" by simp
    show "wfR2 blk_on" by (rule wfR2_blk_on)
    show "blk_on + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K" using K by simp_all
  next
    fix i a assume i: "0 \<le> i" "i < n" and a: "?I i a"
    have e: "n - i = Suc (n - Suc i)" using i by simp
    have upd: "(replicate i (Some ([]::wsrt_pairs)) @ None # ys)[i := Some []] =
        replicate i (Some []) @ Some [] # ys" for ys
      using list_update_length[of "replicate i (Some ([]::wsrt_pairs))" None ys "Some []"] by simp
    have r: "(map Some (replicate i ([]::wsrt_pairs)) @ replicate (n - i) None)[i := Some []] = map Some (replicate (Suc i) []) @ replicate (n - Suc i) None"
    proof -
      have "((map Some (replicate i ([]::wsrt_pairs))) @ replicate (n - i) None)[i := Some []] =
          replicate i (Some []) @ Some [] # replicate (n - Suc i) None"
        unfolding e replicate_Suc map_replicate by (rule upd)
      also have "\<dots> = map Some (replicate (Suc i) ([]::wsrt_pairs)) @ replicate (n - Suc i) None"
        by (simp add: replicate_append_same[symmetric, where x="Some []"])
      finally show ?thesis .
    qed
    show "wsrt_alloc_at TYPE('l) i a \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_on))"
      unfolding a
      apply (rule spec_postK[OF wsrt_alloc_at_spec])
        using i apply simp
       apply (simp add: nth_append e)
      by (simp only: r)
  qed
  have N: "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n None) (lift_acost ((n + 1) *m K)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF K(3)]])
  show ?thesis
    unfolding wsrt_alloc_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_postK[OF W])
     apply simp
    by (simp add: sum_list_triv)
qed

lemma wsrt_bpush_spec:
  assumes v: "v < length bk" and f: "length (bk ! v) + length (bk ! v) + 1 < max_snat LENGTH('l::len2)"
  shows "wsrt_bpush TYPE('l) v j (map Some bk) \<le> SPECT (emb (\<lambda>r. r = (map Some (bk[v := bk ! v @ [j]]), v)) (lift_acost blk_bp))"
  unfolding wsrt_bpush_def mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def mop_dpush_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using v f
  apply (simp_all add: nth_list_update)
  apply (rule emb_leI)
   apply (simp add: map_update)
  unfolding blk_bp_def
  by (simp add: lift_acost_propagate lift_acost_cost add_ac cost_same_curr_add cost_same_curr_left_add)


definition Ksrt0 :: "(char list, nat) acost" where
  "Ksrt0 = (blk_on + for_it_cost) + (for_exit_cost + (cost'_narray_new 1 + (cost'_narray_new 0 +
     (blk_bp + (mop_array_nth_cost + (dpush_acost + (cost ''add'' 1 + (cost ''sub'' 1 + (cost ''mul'' 1 + for_it_cost)))))))))"

lemma Ksrt0_parts:
  "blk_on + for_it_cost \<le> Ksrt0" "for_exit_cost \<le> Ksrt0" "cost'_narray_new 1 \<le> Ksrt0"
  "cost'_narray_new 0 \<le> Ksrt0" "blk_bp \<le> Ksrt0" "mop_array_nth_cost \<le> Ksrt0"
  "dpush_acost \<le> Ksrt0" "cost ''add'' 1 \<le> Ksrt0" "cost ''sub'' 1 \<le> Ksrt0" "cost ''mul'' 1 \<le> Ksrt0"
  "for_it_cost \<le> Ksrt0"
  unfolding Ksrt0_def blk_on_def by kh_le+

lemma wfR2_Ksrt0:
  "wfR2 Ksrt0"
  unfolding Ksrt0_def blk_on_def blk_bp_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wsrt_local_budget:
  "a *m Ksrt0 + for_it_cost \<le> (a + 1) *m Ksrt0"
  unfolding costmult_add_left costmult_one
  by (rule acost_add_mono_nat[OF acost_le_refl Ksrt0_parts(11)])

lemma wsrt_dpush_K:
  "length ls + length ls + 1 < max_snat LENGTH('l::len2) \<Longrightarrow>
    mop_dpush ls p \<le> SPECT (emb (\<lambda>r. r = ls @ [p]) (lift_acost (1 *m Ksrt0)))"
  by (rule spec_oneK[OF _ Ksrt0_parts(7)]) (simp add: mop_dpush_def)

lemma wsrt_empty_K:
  "mop_dempty (wsrt_pair_assn TYPE('l::len2)) TYPE('l)
     \<le> SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m Ksrt0)))"
  by (rule spec_oneK[OF _ Ksrt0_parts(4)]) (simp add: mop_dempty_def)

lemma wsrt_push_spec:
  fixes sh :: int
  assumes i: "i < length vs" "i < length ys"
    and range: "0 \<le> ys ! i + sh \<and> ys ! i + sh \<in> sints LENGTH('l::len2)"
    and j: "nat (ys ! i + sh) < length b"
    and cap: "length (b ! nat (ys ! i + sh)) + length (b ! nat (ys ! i + sh)) + 1 < max_snat LENGTH('l)"
  shows "wsrt_push TYPE('l) vs ys sh i (map Some b) \<le> SPECT
      (emb (\<lambda>r. r = map Some (b[nat (ys ! i + sh) := b ! nat (ys ! i + sh) @ [(vs ! i, ys ! i)]]))
        (lift_acost (4 *m Ksrt0)))"
proof -
  let ?j = "nat (ys ! i + sh)"
  note K = Ksrt0_parts
  have B: "wsrt_bpush TYPE('l) ?j (vs ! i, ys ! i) (map Some b) \<le> SPECT
    (emb (\<lambda>r. r = (map Some (b[?j := b ! ?j @ [(vs ! i, ys ! i)]]), ?j)) (lift_acost (1 *m Ksrt0)))"
    by (rule spec_oneK[OF wsrt_bpush_spec[OF j cap] K(5)])
  have Z: "wnat x \<le> SPECT (emb (\<lambda>r. r = nat x) (lift_acost (0 *m Ksrt0)))" for x
    unfolding wnat_def by (rule spec_retK) simp
  show ?thesis unfolding wsrt_push_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF i(1) K(6)]], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF i(2) K(6)]], hypsubst)
     apply (rule spec_assertK[OF range])
     apply (rule spec_bindK[OF specc2_K[OF K(8)]], hypsubst)
     apply (rule spec_bindK[OF Z], hypsubst)
     apply (rule spec_bindK[OF B], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_retK[where n=0])
    by simp_all
qed


definition wsrt_cons :: "int \<Rightarrow> nat \<times> int \<Rightarrow> wsrt_pairs list \<Rightarrow> wsrt_pairs list" where
  "wsrt_cons sh x b = b[nat (snd x + sh) := x # b ! nat (snd x + sh)]"

definition wsrt_bins :: "nat \<Rightarrow> wsrt_pairs \<Rightarrow> wsrt_pairs list" where
  "wsrt_bins n xs = fold (wsrt_cons (int (2 * n))) xs (replicate (2*n+1) [])"

lemma wsrt_bins_len[simp]: "length (wsrt_bins n xs) = 2*n+1"
  unfolding wsrt_bins_def wsrt_cons_def by (simp only: fold_push_len length_replicate)

lemma wsrt_bins_flat_len: "length (concat (wsrt_bins n xs)) \<le> length xs"
  using fold_push_count[of "\<lambda>x. nat (snd x + int (2*n))" "xs :: wsrt_pairs" "replicate (2*n+1) []"]
  unfolding wsrt_bins_def wsrt_cons_def by (simp del: replicate_Suc)

lemma wsrt_row_le:
  assumes "j < length rows"
  shows "length (rows ! j) \<le> length (concat rows)"
  using assms
proof (induction rows arbitrary: j)
  case Nil then show ?case by simp
next
  case (Cons a rows)
  show ?case
  proof (cases j)
    case 0 then show ?thesis by simp
  next
    case (Suc k)
    have k: "k < length rows" using Cons.prems unfolding Suc by simp
    show ?thesis using Cons.IH[OF k] unfolding Suc by simp
  qed
qed

lemma wsrt_push_for:
  assumes len: "length vs = n" "length ys = n"
    and rng: "\<forall>y\<in>set ys. - int (2*n) \<le> y \<and> y \<le> 0"
    and fit: "2*n+1 < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 n (wsrt_push TYPE('l) vs ys (int (2*n))) (map Some (replicate (2*n+1) []))
    \<le> SPECT (emb (\<lambda>r. r = map (Some \<circ> rev) (wsrt_bins n (zip vs ys))) (lift_acost ((5*n+1) *m Ksrt0)))"
proof -
  let ?z = "zip vs ys"
  let ?B = "\<lambda>i. wsrt_bins n (take i ?z)"
  let ?I = "\<lambda>i b. b = map (Some \<circ> rev) (?B i)"
  have n: "n < max_snat LENGTH('l)" using fit[unfolded distrib_left] by linarith
  have W: "wfor TYPE('l) 0 n (wsrt_push TYPE('l) vs ys (int (2*n))) (map Some (replicate (2*n+1) []))
    \<le> SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 5::nat) [0..<n])+1) *m Ksrt0)))"
  proof (rule wfor_nrule[OF zero_le n, where I = ?I and C = "\<lambda>_. 4 *m Ksrt0"])
    show "?I 0 (map Some (replicate (2*n+1) []))"
      by (simp add: wsrt_bins_def del: replicate_Suc)
    show "wfR2 (4 *m Ksrt0)" by (rule wfR2_costmult[OF wfR2_Ksrt0])
    show "4 *m Ksrt0 + for_it_cost \<le> 5 *m Ksrt0"
      using wsrt_local_budget[of 4] by simp
    show "for_exit_cost \<le> Ksrt0" by (rule Ksrt0_parts(2))
  next
    fix i b assume i: "0 \<le> i" "i < n" and b: "?I i b"
    let ?j = "nat (ys ! i + int (2*n))"
    have v: "i < length vs" "i < length ys" "i < length ?z" using i len by simp_all
    have y: "- int (2*n) \<le> ys ! i" "ys ! i \<le> 0" using v rng by simp_all
    have z: "0 \<le> ys ! i + int (2*n)" "ys ! i + int (2*n) \<le> int (2*n)" using y by simp_all
    have iw: "int (2*n) < int (max_snat LENGTH('l))" using fit by simp
    have fitz: "ys ! i + int (2*n) \<in> sints LENGTH('l)"
      by (rule wsints) (use z iw in linarith)
    have j: "?j < length (?B i)" using z by simp
    have L: "length ((?B i) ! ?j) \<le> i"
      by (rule le_trans[OF wsrt_row_le[OF j] le_trans[OF wsrt_bins_flat_len]]) simp
    have cap: "length (map rev (?B i) ! ?j) + length (map rev (?B i) ! ?j) + 1 < max_snat LENGTH('l)"
      using L fit i by (simp only: nth_map[OF j] length_rev; linarith)
    have upd: "?B (Suc i) = (?B i)[?j := ?z ! i # ?B i ! ?j]"
      unfolding wsrt_bins_def take_Suc_conv_app_nth[OF v(3)] fold_append
      by (simp add: wsrt_cons_def nth_zip[OF v(1,2)])
    have bn: "map (Some \<circ> rev) (?B (Suc i)) =
        map Some ((map rev (?B i))[?j := (map rev (?B i)) ! ?j @ [(vs ! i, ys ! i)]])"
      unfolding upd by (simp only: nth_map[OF j] nth_zip[OF v(1,2)] map_update map_map rev.simps o_apply)
    have jb: "?j < length (map rev (?B i))" using j by simp
    note P = wsrt_push_spec[OF v(1,2) conjI[OF z(1) fitz] jb cap]
    show "wsrt_push TYPE('l) vs ys (int (2*n)) i b \<le> SPECT (emb (?I (Suc i)) (lift_acost (4 *m Ksrt0)))"
      unfolding b using P by (simp only: map_map bn[symmetric])
  qed
  show ?thesis using W len by (simp add: sum_list_triv mult.commute)
qed


lemma wsrt_dnth_K:
  "i < length ls \<Longrightarrow> mop_dnth ls i \<le> SPECT (emb (\<lambda>r. r = ls ! i) (lift_acost (1 *m Ksrt0)))"
  by (rule spec_oneK[OF _ Ksrt0_parts(6)]) (simp add: mop_dnth_def)

lemma wsrt_emit_spec:
  assumes j: "i < length row"
    and fit: "length out + length out + 1 < max_snat LENGTH('l::len2)"
  shows "wsrt_emit TYPE('l) row (length row) i out \<le> SPECT
    (emb (\<lambda>r. r = out @ [(rev row) ! i]) (lift_acost (4 *m Ksrt0)))"
proof -
  have k: "length row - i - 1 < length row" using j by linarith
  have rev: "(rev row) ! i = row ! (length row - i - 1)"
    using rev_nth[OF j] by simp
  show ?thesis unfolding wsrt_emit_def rev
    apply (rule spec_assertK[OF j])
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF Ksrt0_parts(9)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF Ksrt0_parts(9)]], hypsubst)
     apply (rule spec_bindK[OF wsrt_dnth_K[OF k]], hypsubst)
     apply (rule spec_assertK[OF fit])
     apply (rule wsrt_dpush_K[OF fit])
    by simp
qed

lemma wsrt_row_spec:
  assumes fit: "2 * (length out + length row) + 1 < max_snat LENGTH('l::len2)"
  shows "wsrt_row TYPE('l) row out \<le> SPECT (emb (\<lambda>r. r = out @ rev row)
    (lift_acost ((5*length row+1) *m Ksrt0)))"
proof -
  let ?I = "\<lambda>i y. y = out @ take i (rev row)"
  let ?n = "length row"
  have n: "?n < max_snat LENGTH('l)" using fit[unfolded distrib_left] by linarith
  have W: "wfor TYPE('l) 0 ?n (wsrt_emit TYPE('l) row ?n) out \<le> SPECT (emb (?I ?n)
    (lift_acost ((sum_list (map (\<lambda>_. 5::nat) [0..<?n]) + 1) *m Ksrt0)))"
  proof (rule wfor_nrule[OF zero_le n, where I = "?I" and C = "\<lambda>_. 4 *m Ksrt0"])
    show "?I 0 out" by simp
    show "wfR2 (4 *m Ksrt0)" by (rule wfR2_costmult[OF wfR2_Ksrt0])
    show "4 *m Ksrt0 + for_it_cost \<le> 5 *m Ksrt0"
      using wsrt_local_budget[of 4] by simp
    show "for_exit_cost \<le> Ksrt0" by (rule Ksrt0_parts(2))
  next
    fix i y assume i: "0 \<le> i" "i < ?n" and y: "?I i y"
    have ly: "length y \<le> length out + ?n" unfolding y by simp
    have cap: "length y + length y + 1 < max_snat LENGTH('l)" using ly fit[unfolded distrib_left] by linarith
    have take: "take (Suc i) (rev row) = take i (rev row) @ [(rev row) ! i]"
      by (rule take_Suc_conv_app_nth) (use i in simp)
    show "wsrt_emit TYPE('l) row ?n i y \<le> SPECT (emb (?I (Suc i)) (lift_acost (4 *m Ksrt0)))"
      using wsrt_emit_spec[OF i(2) cap] by (simp only: take y append_assoc)
  qed
  show ?thesis unfolding wsrt_row_def mop_dlen_bind
    using W by (simp add: sum_list_triv mult.commute)
qed


lemma wsrt_drain_at:
  assumes i: "i < length b" "b ! i = Some row"
    and fit: "2 * (length out + length row) + 1 < max_snat LENGTH('l::len2)"
  shows "wsrt_drain TYPE('l) i (b,out) \<le> SPECT (emb (\<lambda>r. r = (b[i := None], out @ rev row))
    (lift_acost ((5*length row+2) *m Ksrt0)))"
proof -
  have E: "mop_oarray_extract b i \<le> SPECT (emb (\<lambda>r. r = (row,b[i := None])) (lift_acost (1 *m Ksrt0)))"
    using spec_oneK[OF extract_spec[OF i(1)] Ksrt0_parts(6)] i by simp
  show ?thesis unfolding wsrt_drain_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF E], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF wsrt_row_spec[OF fit]], hypsubst)
     apply (simp only: darc_forget_ret nres_bind_left_identity)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemma wsrt_prefix_len:
  "length (concat (take i xs)) \<le> length (concat xs)"
proof -
  have "length (concat (take i xs)) + length (concat (drop i xs)) = length (concat xs)"
    by (metis append_take_drop_id concat_append length_append)
  then show ?thesis by linarith
qed

lemma wsrt_drain_for:
  assumes len: "length rows = k" "length (concat rows) \<le> n"
    and fit: "k < max_snat LENGTH('l::len2)" "2*n+1 < max_snat LENGTH('l)"
  shows "wfor TYPE('l) 0 k (wsrt_drain TYPE('l)) (map (Some \<circ> rev) rows, []) \<le> SPECT
    (emb (\<lambda>r. r = (replicate k None, concat rows)) (lift_acost ((5*n+3*k+1) *m Ksrt0)))"
proof -
  let ?P = "map (Some \<circ> rev) rows"
  let ?b = "\<lambda>i. replicate i None @ drop i ?P"
  let ?I = "\<lambda>i r. r = (?b i, concat (take i rows))"
  let ?c = "\<lambda>i. 5 * length (rows ! i) + 3"
  have W: "wfor TYPE('l) 0 k (wsrt_drain TYPE('l)) (?P,[]) \<le> SPECT
      (emb (?I k) (lift_acost ((sum_list (map ?c [0..<k])+1) *m Ksrt0)))"
  proof (rule wfor_nrule[OF zero_le fit(1), where I = ?I and C = "\<lambda>i. (5*length (rows ! i)+2) *m Ksrt0"])
    show "?I 0 (?P,[])" by simp
    show "wfR2 ((5*length (rows ! i)+2) *m Ksrt0)" for i
      by (rule wfR2_costmult[OF wfR2_Ksrt0])
    have p: "(a + 2) + 1 = a + 3" for a :: nat by presburger
    show "(5*length (rows ! i)+2) *m Ksrt0 + for_it_cost \<le> ?c i *m Ksrt0" for i
      using wsrt_local_budget[of "5*length (rows ! i)+2"] unfolding p .
    show "for_exit_cost \<le> Ksrt0" by (rule Ksrt0_parts(2))
  next
    fix i r assume i: "0 \<le> i" "i < k" and r: "?I i r"
    have ir: "i < length rows" "i < length ?P" using i len by simp_all
    note D = rnone_step[OF ir(2)]
    have E: "i < length (?b i)" "?b i ! i = Some (rev (rows ! i))" "(?b i)[i := None] = ?b (Suc i)"
      using D ir by simp_all
    have cp: "concat (take (Suc i) rows) = concat (take i rows) @ rows ! i"
      unfolding take_Suc_conv_app_nth[OF ir(1)] by simp
    have c: "length (concat (take i rows)) + length (rev (rows ! i)) \<le> n"
      using wsrt_prefix_len[of "Suc i" rows] len(2) unfolding cp by simp
    have fc: "2 * (length (concat (take i rows)) + length (rev (rows ! i))) + 1 < max_snat LENGTH('l)"
      using c fit(2) unfolding distrib_left by linarith
    show "wsrt_drain TYPE('l) i r \<le> SPECT (emb (?I (Suc i)) (lift_acost ((5*length (rows ! i)+2) *m Ksrt0)))"
      using wsrt_drain_at[OF E(1,2) fc] unfolding r E(3) cp by simp
  qed
  have calc: "sum_list (map ?c [0..<k]) = 5 * length (concat rows) + 3 * k"
  proof -
    have ss: "sum_list (map (\<lambda>r. 5 * length r + 3) rs) = 5 * length (concat rs) + 3 * length rs"
      for rs :: "wsrt_pairs list" by (induction rs) (simp_all add: algebra_simps)
    show ?thesis unfolding len(1)[symmetric] sum_upt_nth[of "\<lambda>r. 5 * length r + 3" rows] by (rule ss)
  qed
  have WE: "wfor TYPE('l) 0 k (wsrt_drain TYPE('l)) (?P,[]) \<le> SPECT
      (emb (\<lambda>r. r = (replicate k None, concat rows)) (lift_acost ((5 * length (concat rows) + 3*k+1)*m Ksrt0)))"
    using W unfolding calc using len(1) by simp
  show ?thesis by (rule spec_weaken[OF WE costmult_mono_left]) (use len(2) in linarith)
qed


definition Ksrt :: "(char list, nat) acost" where "Ksrt = 3 *m Ksrt0"

lemma wfR2_Ksrt: "wfR2 Ksrt"
  unfolding Ksrt_def by (rule wfR2_costmult[OF wfR2_Ksrt0])

lemma wsrt_spec:
  assumes len: "length (snd child) = length (fst child)"
    and rng: "\<forall>y\<in>set (snd child). - int (2*length (fst child)) \<le> y \<and> y \<le> 0"
    and fit: "2 < max_snat LENGTH('l::len2)" "2*length (fst child)+1 < max_snat LENGTH('l)"
  shows "wsrt TYPE('l) (cp_child_of child) \<le> SPECT (emb (\<lambda>r. r = tval (tsrt child))
    (lift_acost (ttime (tsrt child) *m Ksrt)))"
proof -
  let ?n = "length (fst child)"
  let ?k = "2*?n+1"
  let ?vs = "fst child"
  let ?ys = "snd child"
  let ?zs = "zip ?vs ?ys"
  let ?bin = "wsrt_bins ?n ?zs"
  let ?cap = "1 + (1 + (0 + ((2*?k+2) + ((5*?n+1) + (1 + ((5*?n+3*?k+1) + (0+0)))))))"
  note K = Ksrt0_parts
  note A = wsrt_alloc_spec[OF fit(2) K(1,2,3)]
  note P = wsrt_push_for[OF refl len rng fit(2)]
  have L: "length (concat ?bin) \<le> ?n" by (rule le_trans[OF wsrt_bins_flat_len]) simp
  note D = wsrt_drain_for[OF wsrt_bins_len L fit(2,2)]
  have cast: "wcp_int x \<le> SPECT (emb (\<lambda>r. r = int x) (lift_acost (0 *m Ksrt0)))" for x
    unfolding wcp_int_def by (rule spec_retK) simp
  have F: "set (replicate ?k None) \<subseteq> {None}" by (simp add: set_replicate_conv_if)
  have s: "tval (tsrt child) = concat ?bin"
    by (simp add: tsrt_eq srt_def bsort_def wsrt_bins_def wsrt_cons_def[abs_def])
  have t: "?cap \<le> (8 * ?n + 7) * 3" by presburger
  have W: "wsrt TYPE('l) (cp_child_of child) \<le> SPECT (emb (\<lambda>r. r = concat ?bin)
      (lift_acost (?cap *m Ksrt0)))"
    unfolding wsrt_def cp_child_of_def prod.case
    apply (rule spec_assertK[OF conjI[OF fit]])
    apply (rule spec_bindK[OF specc2_K[OF K(10)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF K(8)]], hypsubst)
    apply (rule spec_bindK[OF cast], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF P], hypsubst)
    apply (rule spec_bindK[OF wsrt_empty_K], hypsubst)
    apply (rule spec_bindK[OF D], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF oarray_free_K[OF F]])
    by (rule spec_retK[where n=0]) (rule refl)
  show ?thesis
    unfolding s
    unfolding Ksrt_def costmult_assoc tsrt_eq tick_simps
    by (rule spec_weaken[OF W costmult_mono_left[OF t]])
qed

lemma wsrt_simr:
  "length (snd child) = length (fst child) \<Longrightarrow>
   \<forall>y\<in>set (snd child). - int (2*length (fst child)) \<le> y \<and> y \<le> 0 \<Longrightarrow>
   2 < max_snat LENGTH('l::len2) \<Longrightarrow> 2*length (fst child)+1 < max_snat LENGTH('l) \<Longrightarrow>
   simr (=) Ksrt (tsrt child) (wsrt TYPE('l) (cp_child_of child))"
  unfolding simr_def by (rule wsrt_spec)

lemmas wsrt_llvm = llvm_costed_refinement[OF wsrt_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wsrt_spec]

subsection \<open>Bucket sorting an owned table of children\<close>

type_synonym wsrt_table = "cp_children \<times> wsrt_buckets"

abbreviation "wsrt_table_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a wsrt_buckets_assn TY"

definition wsrt_all_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wsrt_table \<Rightarrow> (wsrt_table, ecost) nrest" where
  "wsrt_all_at TY i t = (case t of (cs,ss) \<Rightarrow> doN {
     (c,cs) \<leftarrow> mop_oarray_extract cs i;
     s \<leftarrow> wsrt TY c;
     cs \<leftarrow> mop_oarray_upd cs i c;
     ss \<leftarrow> mop_oarray_upd ss i s;
     RETURN (cs,ss) })"

definition wsrt_all :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> (wsrt_table, ecost) nrest" where
  "wsrt_all TY n cs = doN {
     ss \<leftarrow> mop_oarray_new n;
     wfor TY 0 n (wsrt_all_at TY) (cs,ss) }"

sepref_register "wsrt_all_at TYPE('l::len2)" "wsrt_all TYPE('l::len2)"

sepref_def wsrt_all_at_impl is "uncurry (PR_CONST (wsrt_all_at TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wsrt_table_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsrt_table_assn TYPE('l)"
  unfolding PR_CONST_def wsrt_all_at_def by sepref

sepref_def wsrt_all_impl is "uncurry (PR_CONST (wsrt_all TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsrt_table_assn TYPE('l)"
  unfolding PR_CONST_def wsrt_all_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Ksrt_all0 :: "(char list, nat) acost" where
  "Ksrt_all0 = Ksrt + (mop_array_nth_cost + (mop_array_upd_cost +
    (for_it_cost + (for_exit_cost + cost'_narray_new 1))))"

lemma Ksrt_all0_parts:
  "Ksrt \<le> Ksrt_all0" "mop_array_nth_cost \<le> Ksrt_all0" "mop_array_upd_cost \<le> Ksrt_all0"
  "for_it_cost \<le> Ksrt_all0" "for_exit_cost \<le> Ksrt_all0" "cost'_narray_new 1 \<le> Ksrt_all0"
  unfolding Ksrt_all0_def by kh_le+

lemma wfR2_Ksrt_all0: "wfR2 Ksrt_all0"
  unfolding Ksrt_all0_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_Ksrt)

lemma wsrt_all_at_spec:
  assumes i: "i < length cs" "cs ! i = Some (cp_child_of child)" "i < length ss" "ss ! i = None"
    and v: "length (snd child) = length (fst child)"
     "\<forall>y\<in>set (snd child). - int (2*length (fst child)) \<le> y \<and> y \<le> 0"
    and fit: "2 < max_snat LENGTH('l::len2)" "2*length (fst child)+1 < max_snat LENGTH('l)"
  shows "wsrt_all_at TYPE('l) i (cs,ss) \<le> SPECT (emb (\<lambda>r. r = (cs,ss[i := Some (tval (tsrt child))]))
      (lift_acost ((ttime (tsrt child)+3) *m Ksrt_all0)))"
proof -
  let ?ch = "cp_child_of child"
  let ?c = "cs[i := None]"
  let ?s = "tval (tsrt child)"
  let ?n = "ttime (tsrt child)"
  note K = Ksrt_all0_parts
  note GET = spec_oneK[OF cp_extract_spec[OF i(1,2)] K(2)]
  have ci: "i < length ?c" "?c ! i = None" using i by simp_all
  have restore: "?c[i := Some ?ch] = cs" by (simp only: list_update_overwrite i(2)[symmetric] list_update_id)
  note PUT = upd_K[OF ci K(3), of ?ch, unfolded restore]
  have W: "wsrt TYPE('l) ?ch \<le> SPECT (emb (\<lambda>r. r = ?s) (lift_acost (?n *m Ksrt_all0)))"
    by (rule spec_weaken[OF wsrt_spec[OF v fit] costmult_mono_right[OF K(1)]])
  have exact: "1 + (x + (1 + (1 + 0))) = x + 3" for x :: nat by presburger
  show ?thesis unfolding wsrt_all_at_def prod.case exact[symmetric, of ?n]
    apply (rule spec_bindK[OF GET], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF W], hypsubst)
    apply (rule spec_bindK[OF PUT], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF i(3,4) K(3)]], hypsubst)
    by (rule spec_retK[where n=0]) simp
qed

lemma wsrt_update_prefix:
  assumes i: "i < length xs"
  shows "(take i xs @ replicate (length xs - i) None)[i := xs ! i] =
        take (Suc i) xs @ replicate (length xs - Suc i) None"
proof -
  have e: "length xs - i = Suc (length xs - Suc i)" using i by simp
  have l: "length (take i xs) = i" using i by simp
  show ?thesis unfolding e take_Suc_conv_app_nth[OF i] replicate_Suc
    using list_update_length[of "take i xs" None "replicate (length xs - Suc i) None" "xs ! i"] l by simp
qed

definition Ksrt_all :: "(char list, nat) acost" where "Ksrt_all = 2 *m Ksrt_all0"

lemma wfR2_Ksrt_all: "wfR2 Ksrt_all"
  unfolding Ksrt_all_def by (rule wfR2_costmult[OF wfR2_Ksrt_all0])


lemma wsrt_all_spec:
  assumes len: "m = length xs" "m < max_snat LENGTH('l::len2)"
    and tiny: "2 < max_snat LENGTH('l)"
    and each: "\<And>z. z \<in> set xs \<Longrightarrow> length (snd z) = length (fst z)"
      "\<And>z. z \<in> set xs \<Longrightarrow> \<forall>y\<in>set (snd z). - int (2*length (fst z)) \<le> y \<and> y \<le> 0"
      "\<And>z. z \<in> set xs \<Longrightarrow> 2*length (fst z)+1 < max_snat LENGTH('l)"
  shows "wsrt_all TYPE('l) m (cp_children_of xs) \<le> SPECT
      (emb (\<lambda>r. r = (cp_children_of xs, map Some (tval (tsrt_all xs))))
        (lift_acost (ttime (tsrt_all xs) *m Ksrt_all)))"
proof -
  let ?cs = "cp_children_of xs"
  let ?rows = "map Some (map srt xs)"
  let ?s = "\<lambda>i. take i ?rows @ replicate (m-i) None"
  let ?I = "\<lambda>i r. r = (?cs, ?s i)"
  let ?a = "\<lambda>i. ttime (tsrt (xs ! i))"
  have ic: "a *m Ksrt_all0 + for_it_cost \<le> (a + 1) *m Ksrt_all0" for a
    unfolding costmult_add_left costmult_one
    by (rule acost_add_mono_nat[OF acost_le_refl Ksrt_all0_parts(4)])
  have W: "wfor TYPE('l) 0 m (wsrt_all_at TYPE('l)) (?cs,replicate m None) \<le> SPECT
      (emb (?I m) (lift_acost ((sum_list (map (\<lambda>i. ?a i+4) [0..<m]) + 1)*m Ksrt_all0)))"
  proof (rule wfor_nrule[OF zero_le len(2), where I = ?I and C = "\<lambda>i. (?a i+3) *m Ksrt_all0"])
    show "?I 0 (?cs,replicate m None)" by simp
    show "wfR2 ((?a i+3) *m Ksrt_all0)" for i by (rule wfR2_costmult[OF wfR2_Ksrt_all0])
    have a: "((t::nat)+3)+1 = t+4" for t by presburger
    show "(?a i+3) *m Ksrt_all0 + for_it_cost \<le> (?a i+4) *m Ksrt_all0" for i
      using ic[of "?a i+3"] unfolding a .
    show "for_exit_cost \<le> Ksrt_all0" by (rule Ksrt_all0_parts(5))
  next
    fix i r assume i: "0 \<le> i" "i < m" and r: "?I i r"
    have ix: "i < length xs" "i < length ?rows" using i len by simp_all
    have Z: "xs ! i \<in> set xs" using ix(1) by simp
    have S: "i < length (?s i)" "?s i ! i = None" using i len by (simp_all add: nth_append)
    have C: "i < length ?cs" "?cs ! i = Some (cp_child_of (xs ! i))" using ix by simp_all
    note Q = wsrt_all_at_spec[OF C S each(1,2)[OF Z] tiny each(3)[OF Z]]
    have s: "?rows ! i = Some (tval (tsrt (xs ! i)))" using ix by (simp add: tsrt_eq)
    have U: "(?s i)[i := Some (tval (tsrt (xs ! i)))] = ?s (Suc i)"
      using wsrt_update_prefix[OF ix(2)] s len(1) by simp
    show "wsrt_all_at TYPE('l) i r \<le> SPECT (emb (?I (Suc i)) (lift_acost ((?a i+3)*m Ksrt_all0)))"
      using Q unfolding U r .
  qed
  have S: "sum_list (map (\<lambda>i. ?a i+4) [0..<m]) = 8 * sum_list (map (length \<circ> fst) xs) + 11 * m"
  proof -
    have SS: "sum_list (map (\<lambda>c. ttime (tsrt c) + 4) ys) =
       8 * sum_list (map (length \<circ> fst) ys) + 11 * length ys"
      for ys by (induction ys) (simp_all add: tsrt_eq algebra_simps)
    show ?thesis using SS[of xs]
      unfolding len(1) sum_upt_nth[of "\<lambda>c. ttime (tsrt c) + 4" xs] .
  qed
  have N: "mop_oarray_new m \<le> SPECT (emb (\<lambda>r. r = replicate m None) (lift_acost ((m+1)*m Ksrt_all0)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Ksrt_all0_parts(6)]])
  have out: "?s m = map Some (tval (tsrt_all xs))" using len(1) by (simp add: tsrt_all_eq)
  show ?thesis
    unfolding wsrt_all_def Ksrt_all_def costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_postK[OF W], simp only: out)
    unfolding S
    unfolding tsrt_all_eq tick_simps len(1) distrib_right distrib_left
    by linarith
qed

lemma wsrt_all_simr:
  assumes "m = length xs" "m < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    "\<And>z. z \<in> set xs \<Longrightarrow> length (snd z) = length (fst z)"
    "\<And>z. z \<in> set xs \<Longrightarrow> \<forall>y\<in>set (snd z). - int (2*length (fst z)) \<le> y \<and> y \<le> 0"
    "\<And>z. z \<in> set xs \<Longrightarrow> 2*length (fst z)+1 < max_snat LENGTH('l)"
  shows "simr (\<lambda>r y. r = (cp_children_of xs, map Some y)) Ksrt_all (tsrt_all xs)
             (wsrt_all TYPE('l) m (cp_children_of xs))"
  unfolding simr_def by (rule wsrt_all_spec[OF assms])

lemmas wsrt_all_llvm = llvm_costed_refinement[OF wsrt_all_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wsrt_all_spec]

lemma wsrt_srcs_simr:
  assumes m: "m = length srcs" "m < max_snat LENGTH('l::len2)"
    and width: "2 < max_snat LENGTH('l)" "2 * N + 1 < max_snat LENGTH('l)"
    and valid: "\<forall>z\<in>set srcs. src_ok N z"
  shows "simr (\<lambda>r y. r = (cp_children_of srcs, map Some y)) Ksrt_all (tsrt_all srcs)
             (wsrt_all TYPE('l) m (cp_children_of srcs))"
proof (rule wsrt_all_simr[OF m width(1)])
  fix z assume V: "z \<in> set srcs"
  have S: "src_ok N z" using valid V by blast
  show "length (snd z) = length (fst z)"
    "\<forall>y\<in>set (snd z). - int (2 * length (fst z)) \<le> y \<and> y \<le> 0"
    using S by (simp_all add: src_ok_def)
  have size: "length (fst z) \<le> N"
    using S distinct_card[of "fst z"] card_mono[of "{..<N}" "set (fst z)"]
    by (simp add: src_ok_def)
  show "2 * length (fst z) + 1 < max_snat LENGTH('l)" using size width(2) by linarith
qed

subsection \<open>Squeezing one received target bucket into shared labels\<close>

type_synonym wsq_state = "int \<times> int \<times> int list"

abbreviation "wsq_state_assn TY \<equiv> sint_assn' TY \<times>\<^sub>a sint_assn' TY \<times>\<^sub>a cpint_assn TY"

definition wsq_step :: "'l::len2 itself \<Rightarrow> (nat \<times> int) list \<Rightarrow> nat \<Rightarrow> wsq_state
    \<Rightarrow> (wsq_state, ecost) nrest" where
  "wsq_step TY ps i t = (case t of (prev,lastq,sq) \<Rightarrow> doN {
    (v,y) \<leftarrow> mop_dnth ps i;
    ASSERT (2 \<in> sints LENGTH('l) \<and> prev - y \<in> sints LENGTH('l));
    d \<leftarrow> SPECc2 ''sub'' (-) prev y;
    c \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) d 2;
    g \<leftarrow> MIf c (RETURN d) (RETURN 2);
    ASSERT (lastq - g \<in> sints LENGTH('l));
    q \<leftarrow> SPECc2 ''sub'' (-) lastq g;
    sq \<leftarrow> mop_array_upd sq v q;
    RETURN (y,q,sq) })"

definition wsq_scatter :: "'l::len2 itself \<Rightarrow> (nat \<times> int) list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "wsq_scatter TY ps sq = doN {
    n \<leftarrow> mop_dlen ps;
    emp \<leftarrow> SPECc2 ''icmp_eq'' (=) n 0;
    MIf emp (RETURN sq) (doN {
      (v,y) \<leftarrow> mop_dnth ps 0;
      sq \<leftarrow> mop_array_upd sq v 0;
      (_,_,sq) \<leftarrow> wfor TY 1 n (wsq_step TY ps) (y,0,sq);
      RETURN sq }) }"

sepref_register "wsq_step TYPE('l::len2)" "wsq_scatter TYPE('l::len2)"

sepref_def wsq_step_impl is "uncurry2 (PR_CONST (wsq_step TYPE('l::len2)))"
  :: "(darc_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wsq_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsq_state_assn TYPE('l)"
  unfolding PR_CONST_def wsq_step_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wsq_scatter_impl is "uncurry (PR_CONST (wsq_scatter TYPE('l::len2)))"
  :: "(darc_assn TYPE('l::len2))\<^sup>k *\<^sub>a (cpint_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a cpint_assn TYPE('l)"
  unfolding PR_CONST_def wsq_scatter_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

definition wsq_rev_values :: "(nat \<times> int) list \<Rightarrow> int list" where
  "wsq_rev_values b = rev (squeeze (map snd (rev b)))"

lemma wsq_rev_values_len[simp]:
  "length (wsq_rev_values b) = length b"
  by (simp add: wsq_rev_values_def)

lemma wsq_squeeze_last:
  assumes "xs \<noteq> []"
  shows "squeeze xs ! (length xs - 1) = 0"
  using assms by (induction xs rule: squeeze.induct) simp_all

lemma wsq_squeeze_adjacent:
  assumes "Suc j < length xs"
  shows "squeeze xs ! j = squeeze xs ! Suc j - min 2 (xs ! Suc j - xs ! j)"
  using assms
proof (induction xs arbitrary: j rule: squeeze.induct)
  case 1 then show ?case by simp
next
  case (2 x) then show ?case by simp
next
  case (3 x y xs)
  have "squeeze (y # xs) \<noteq> []" by (simp flip: length_0_conv)
  then have H: "hd (squeeze (y # xs)) = squeeze (y # xs) ! 0" by (rule hd_conv_nth)
  show ?case using 3 by (cases j) (simp_all add: H)
qed

lemma wsq_values_zero:
  assumes "b \<noteq> []"
  shows "wsq_rev_values b ! 0 = 0"
proof -
  let ?s = "map snd (rev b)"
  have S: "?s \<noteq> []" using assms by simp
  have L: "0 < length (squeeze ?s)" using assms by (simp add: length_greater_0_conv)
  show ?thesis unfolding wsq_rev_values_def rev_nth[OF L]
    using wsq_squeeze_last[OF S] by simp
qed

lemma wsq_values_next:
  assumes i: "0 < i" "i < length b"
  shows "wsq_rev_values b ! i = wsq_rev_values b ! (i-1) - min 2 (snd (b ! (i-1)) - snd (b ! i))"
proof -
  let ?n = "length b"
  let ?s = "map snd (rev b)"
  let ?j = "?n - Suc i"
  have e: "?n - Suc (i-1) = Suc ?j" using i by presburger
  have u: "?j < ?n" "Suc ?j < ?n" "i-1 < ?n" using i by presburger+
  have f: "?n - Suc ?j = i" "?n - Suc (Suc ?j) = i-1" using i by presburger+
  have R: "?j < length (rev b)" "Suc ?j < length (rev b)" using u by simp_all
  have y: "?s ! ?j = snd (b ! i)" "?s ! Suc ?j = snd (b ! (i-1))"
    by (simp_all only: nth_map[OF R(1)] nth_map[OF R(2)] rev_nth[OF u(1)] rev_nth[OF u(2)] f)
  have ri: "i < length (squeeze ?s)" "i-1 < length (squeeze ?s)" using i u by simp_all
  have q: "wsq_rev_values b ! i = squeeze ?s ! ?j"
    "wsq_rev_values b ! (i-1) = squeeze ?s ! Suc ?j"
    by (simp_all only: wsq_rev_values_def rev_nth[OF ri(1)] rev_nth[OF ri(2)] squeeze_length length_map length_rev e)
  have jj: "Suc ?j < length ?s" using u by simp
  show ?thesis using wsq_squeeze_adjacent[OF jj] unfolding q y .
qed

text \<open>The constancy of the scatter order is required only between writes to
  the same vertex. Here they are distinct, so a reversed scan may scatter
  directly without allocating a temporary value vector.\<close>

definition wsq_put :: "(nat \<times> int) \<times> int \<Rightarrow> int list \<Rightarrow> int list" where
  "wsq_put x sq = sq[fst (fst x) := snd x]"

lemma wsq_put_rev:
  assumes d: "distinct (map fst b)" and len: "length ys = length b"
  shows "fold wsq_put (rev (zip b ys)) sq = fold wsq_put (zip b ys) sq"
proof -
  have Z: "map (fst \<circ> fst) (zip b ys) = map fst b" using len by (simp flip: map_map)
  have md: "distinct (map (fst \<circ> fst) (zip b ys))" unfolding Z by (rule d)
  have inj: "inj_on (fst \<circ> fst) (set (zip b ys))"
    by (rule distinct_map[THEN iffD1, THEN conjunct2, OF md])
  have "fold wsq_put (rev (zip b ys)) = fold wsq_put (zip b ys)"
  proof (rule fold_rev)
    fix x y assume X: "x \<in> set (zip b ys)" and Y: "y \<in> set (zip b ys)"
    show "wsq_put y \<circ> wsq_put x = wsq_put x \<circ> wsq_put y"
    proof (cases "x = y")
      case True then show ?thesis by simp
    next
      case False
      have "fst (fst x) \<noteq> fst (fst y)" using inj X Y False by (auto simp: inj_on_def)
      then show ?thesis by (auto simp: wsq_put_def list_update_swap fun_eq_iff)
    qed
  qed
  then show ?thesis by (simp add: fun_eq_iff)
qed

definition tsq_scatter :: "(nat \<times> int) list \<Rightarrow> int list \<Rightarrow> int list tick" where
  "tsq_scatter b sq = do {
     ys \<leftarrow> tsq_squeeze (rev b);
     tsq_write (rev b) ys sq }"

lemma tsq_scatter_time:
  "ttime (tsq_scatter b sq) = 2 * length b + 2"
  by (simp add: tsq_scatter_def tsq_squeeze_eq tsq_write_fold tfoldl_parts)

lemma tsq_scatter_value:
  "distinct (map fst b) \<Longrightarrow>
    tval (tsq_scatter b sq) = fold wsq_put (zip b (wsq_rev_values b)) sq"
proof -
  assume d: "distinct (map fst b)"
  let ?s = "squeeze (map snd (rev b))"
  have ZE: "zip (rev b) ?s = rev (zip b (wsq_rev_values b))"
    using zip_rev[of b "wsq_rev_values b"] by (simp add: wsq_rev_values_def)
  have P: "(\<lambda>(p, q) a. a[fst p := q]) = wsq_put"
    by (auto simp: fun_eq_iff wsq_put_def)
  show ?thesis
    unfolding tsq_scatter_def tsq_squeeze_eq tsq_write_fold
    by (simp only: tick_simps tfoldl_parts P ZE wsq_put_rev[OF d wsq_rev_values_len])
qed


definition Ksq0 :: "(char list, nat) acost" where
  "Ksq0 = mop_array_nth_cost + (mop_array_upd_cost + (cost ''sub'' 1 +
   (cost ''icmp_sle'' 1 + (cost ''icmp_eq'' 1 + (cost ''if'' 1 + (for_it_cost + for_exit_cost))))))"

lemma Ksq0_parts:
  "mop_array_nth_cost \<le> Ksq0" "mop_array_upd_cost \<le> Ksq0" "cost ''sub'' 1 \<le> Ksq0"
  "cost ''icmp_sle'' 1 \<le> Ksq0" "cost ''icmp_eq'' 1 \<le> Ksq0" "cost ''if'' 1 \<le> Ksq0"
  "for_it_cost \<le> Ksq0" "for_exit_cost \<le> Ksq0"
  unfolding Ksq0_def by kh_le+

lemma wfR2_Ksq0: "wfR2 Ksq0"
  unfolding Ksq0_def for_it_cost_def for_exit_cost_def by simp

lemma wsq_dnth_K:
  "i < length b \<Longrightarrow> mop_dnth b i \<le> SPECT (emb (\<lambda>r. r = b ! i) (lift_acost (1 *m Ksq0)))"
  by (rule spec_oneK[OF _ Ksq0_parts(1)]) (simp add: mop_dnth_def)

lemma wsq_step_spec:
  assumes i: "i < length b" and v: "fst (b ! i) < length sq"
    and fit: "2 \<in> sints LENGTH('l::len2) \<and> prev - snd (b ! i) \<in> sints LENGTH('l)"
      "p - min 2 (prev - snd (b ! i)) \<in> sints LENGTH('l)"
  shows "wsq_step TYPE('l) b i (prev,p,sq) \<le> SPECT (emb (\<lambda>r.
    r = (snd (b ! i), p - min 2 (prev - snd (b ! i)), sq[fst (b ! i) := p - min 2 (prev - snd (b ! i))]))
    (lift_acost (6 *m Ksq0)))"
proof -
  obtain x y where b: "b ! i = (x,y)" by (cases "b ! i") auto
  let ?d = "prev-y"
  note K = Ksq0_parts
  have C: "MIf (?d \<le> 2) (RETURN ?d) (RETURN 2) \<le> SPECT
      (emb (\<lambda>r. r = min 2 ?d) (lift_acost (1 *m Ksq0)))"
    by (subst add_0_left[symmetric, of 1], rule mif_K[OF _ _ K(6)])
       (rule spec_retK, simp add: min_def)+
  note D = wsq_dnth_K[OF i, unfolded b]
  note V = spec_oneK[OF array_upd_spec[OF v[unfolded b fst_conv]] K(2)]
  show ?thesis unfolding wsq_step_def b prod.case fst_conv snd_conv
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF D], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_assertK[OF fit(1)[unfolded b snd_conv]])
     apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF C], hypsubst)
     apply (rule spec_assertK[OF fit(2)[unfolded b snd_conv]])
     apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF V], hypsubst)
     apply (rule spec_retK[where n=0])
    by simp_all
qed

lemma wsq_fold_len[simp]:
  "length (fold wsq_put xs a) = length a"
  by (induction xs arbitrary: a) (simp_all add: wsq_put_def)

lemma wsq_values_range:
  assumes sorted: "sorted (map snd (rev b))" and i: "i < length b"
  shows "- int (2 * length b) \<le> wsq_rev_values b ! i \<and> wsq_rev_values b ! i \<le> 0"
proof -
  let ?s = "map snd (rev b)"
  let ?j = "length b - Suc i"
  have j: "?j < length ?s" using i by simp
  have w: "length ?s - 1 - ?j \<le> length b" by simp
  have WI: "int (length ?s - 1 - ?j) \<le> int (length b)" using w by simp
  have ri: "i < length (squeeze ?s)" using i by simp
  show ?thesis
    unfolding wsq_rev_values_def rev_nth[OF ri] squeeze_length length_rev length_map
    using squeeze_range[OF sorted j] WI by linarith
qed


definition wsq_prefix :: "(nat \<times> int) list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list" where
  "wsq_prefix b sq i = fold wsq_put (take i (zip b (wsq_rev_values b))) sq"

lemma wsq_prefix_len[simp]: "length (wsq_prefix b sq i) = length sq"
  by (simp add: wsq_prefix_def)

lemma wsq_prefix_step:
  assumes "i < length b"
  shows "wsq_prefix b sq (Suc i) = (wsq_prefix b sq i)[fst (b ! i) := wsq_rev_values b ! i]"
proof -
  have a: "i < length (wsq_rev_values b)" "i < length (zip b (wsq_rev_values b))"
    using assms by simp_all
  show ?thesis
    unfolding wsq_prefix_def take_Suc_conv_app_nth[OF a(2)]
    by (simp add: wsq_put_def nth_zip[OF assms a(1)])
qed

lemma wsq_prefix_full:
  "wsq_prefix b sq (length b) = fold wsq_put (zip b (wsq_rev_values b)) sq"
  by (simp add: wsq_prefix_def)

lemma wsq_for_spec:
  assumes nonempty: "b \<noteq> []"
    and vertex: "\<forall>x\<in>set b. fst x < length sq"
    and sort: "sorted (map snd (rev b))" and bounds: "\<forall>x\<in>set b. - int B \<le> snd x \<and> snd x \<le> 0"
    and width: "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)" "2 * length b + 1 < max_snat LENGTH('l)"
  shows "wfor TYPE('l) 1 (length b) (wsq_step TYPE('l) b)
    (snd (b ! 0), 0, sq[fst (b ! 0) := 0]) \<le> SPECT
    (emb (\<lambda>r. snd (snd r) = fold wsq_put (zip b (wsq_rev_values b)) sq)
      (lift_acost ((7 * (length b - 1) + 1) *m Ksq0)))"
proof -
  let ?n = "length b"
  let ?qs = "wsq_rev_values b"
  let ?S = "wsq_prefix b sq"
  let ?I = "\<lambda>i t. t = (snd (b ! (i-1)), ?qs ! (i-1), ?S i)"
  let ?st = "(snd (b ! 0), 0, sq[fst (b ! 0) := 0])"
  have n: "1 \<le> ?n" "?n < max_snat LENGTH('l)" using nonempty width(3) by (simp_all add: Suc_leI)
  have i0: "0 < ?n" using nonempty by simp
  have s0: "?S (Suc 0) = sq[fst (b ! 0) := 0]"
    using wsq_prefix_step[OF i0, of sq]
    by (simp add: wsq_prefix_def wsq_values_zero[OF nonempty])
  have two: "(2 :: int) \<in> sints LENGTH('l)" by (rule wsints) (use width(2) in simp)
  have it: "6 *m Ksq0 + for_it_cost \<le> 7 *m Ksq0"
  proof -
    have H: "6 *m Ksq0 + for_it_cost \<le> 6 *m Ksq0 + 1 *m Ksq0"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp add: costmult_one Ksq0_parts(7))
    have E: "(6 + 1) *m Ksq0 = 7 *m Ksq0" by simp
    show ?thesis using H unfolding costmult_add_left[symmetric] E .
  qed
  have W: "wfor TYPE('l) 1 ?n (wsq_step TYPE('l) b) ?st \<le> SPECT (emb (?I ?n)
      (lift_acost ((sum_list (map (\<lambda>_. 7::nat) [1..<?n]) + 1) *m Ksq0)))"
  proof (rule wfor_nrule[OF n, where I = ?I and C = "\<lambda>_. 6 *m Ksq0"])
    show "?I 1 ?st" by (simp add: s0 wsq_values_zero[OF nonempty])
    show "wfR2 (6 *m Ksq0)" by (rule wfR2_costmult[OF wfR2_Ksq0])
    show "6 *m Ksq0 + for_it_cost \<le> 7 *m Ksq0" by (rule it)
    show "for_exit_cost \<le> Ksq0" by (rule Ksq0_parts(8))
  next
    fix i t assume i: "1 \<le> i" "i < ?n" and t: "?I i t"
    have i': "0 < i" "i-1 < ?n" using i by linarith+
    have real: "\<And>j. j < ?n \<Longrightarrow> - int B \<le> snd (b ! j) \<and> snd (b ! j) \<le> 0"
      using bounds by simp
    have SD: "snd (b ! (i-1)) - snd (b ! i) \<in> sints LENGTH('l)"
    proof (rule wsints)
      have "int B < int (max_snat LENGTH('l))" using width(1) by simp
      then show "\<bar>snd (b ! (i-1)) - snd (b ! i)\<bar> < int (max_snat LENGTH('l))"
        using real[OF i'(2)] real[OF i(2)] by (simp add: abs_less_iff; linarith)
    qed
    have alsoq: "?qs ! i = ?qs ! (i-1) - min 2 (snd (b ! (i-1)) - snd (b ! i))"
      by (rule wsq_values_next[OF i'(1) i(2)])
    have Q: "?qs ! i \<in> sints LENGTH('l)"
    proof (rule wsints)
      have "int (2*?n) < int (max_snat LENGTH('l))" using width(3) by simp
      then show "\<bar>?qs ! i\<bar> < int (max_snat LENGTH('l))"
        using wsq_values_range[OF sort i(2)] by (simp add: abs_less_iff; linarith)
    qed
    have V: "fst (b ! i) < length (?S i)" using vertex i by simp
    note E = wsq_step_spec[OF i(2) V conjI[OF two SD] Q[unfolded alsoq]]
    show "wsq_step TYPE('l) b i t \<le> SPECT (emb (?I (Suc i)) (lift_acost (6 *m Ksq0)))"
      unfolding t wsq_prefix_step[OF i(2)] using E by (simp only: diff_Suc_1 alsoq)
  qed
  show ?thesis
    apply (rule spec_postK[where T="lift_acost ((7 * (length b - 1) + 1) *m Ksq0)"])
     using W apply (simp add: sum_list_triv mult.commute)
    by (simp add: wsq_prefix_full)
qed


definition Ksq :: "(char list, nat) acost" where "Ksq = 5 *m Ksq0"

lemma wfR2_Ksq: "wfR2 Ksq"
  unfolding Ksq_def by (rule wfR2_costmult[OF wfR2_Ksq0])

lemma wsq_scatter_raw:
  assumes vertex: "\<forall>x\<in>set b. fst x < length sq"
    and sort: "sorted (map snd (rev b))" and bounds: "\<forall>x\<in>set b. - int B \<le> snd x \<and> snd x \<le> 0"
    and width: "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)" "2 * length b + 1 < max_snat LENGTH('l)"
  shows "wsq_scatter TYPE('l) b sq \<le> SPECT
    (emb (\<lambda>r. r = fold wsq_put (zip b (wsq_rev_values b)) sq) (lift_acost ((7 * length b + 5) *m Ksq0)))"
proof -
  let ?n = "length b"
  let ?P = "\<lambda>r. r = fold wsq_put (zip b (wsq_rev_values b)) sq"
  let ?B = "doN {
      (v,y) \<leftarrow> mop_dnth b 0;
      sq \<leftarrow> mop_array_upd sq v 0;
      (_,_,sq) \<leftarrow> wfor TYPE('l) 1 ?n (wsq_step TYPE('l) b) (y,0,sq);
      RETURN sq }"
  note K = Ksq0_parts
  have G: "?B \<le> SPECT (emb ?P (lift_acost ((7 * ?n + 3) *m Ksq0)))"
    if nz: "b \<noteq> []"
  proof -
    obtain v y where head: "b ! 0 = (v,y)" by (cases "b ! 0") auto
    have lt: "0 < length b" using nz by simp
    have iv: "v < length sq" by (rule vertex[rule_format, OF nth_mem[OF lt], unfolded head fst_conv])
    note W = wsq_for_spec[OF nz vertex sort bounds width, unfolded head fst_conv snd_conv]
    note D = wsq_dnth_K[OF lt, unfolded head]
    note U = spec_oneK[OF array_upd_spec[OF iv] K(2)]
    have P: "(case t of (a,b,r) \<Rightarrow> (RETURN r :: (int list, ecost) nrest)) = RETURN (snd (snd t))"
      for t :: wsq_state by (cases t) auto
    show ?thesis
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF D], hypsubst)
       apply (simp only: prod.case)
       apply (rule spec_bindK[OF U], hypsubst)
       apply (rule spec_bindK[OF W, where b=0])
       subgoal for t1 t2 t
         unfolding P by (rule spec_retK[where n=0]) assumption
      by presburger
  qed
  have I: "MIf (?n = 0) (RETURN sq) ?B \<le> SPECT
      (emb ?P (lift_acost (((7 * ?n + 3) + 1) *m Ksq0)))"
  proof (rule mif_K[OF _ _ K(6)])
    assume "?n = 0"
    then have "b = []" by simp
    then show "RETURN sq \<le> SPECT (emb ?P (lift_acost ((7 * ?n + 3) *m Ksq0)))"
      by (intro spec_retK) simp
  next
    assume "\<not> ?n = 0"
    then show "?B \<le> SPECT (emb ?P (lift_acost ((7 * ?n + 3) *m Ksq0)))"
      by (intro G) simp
  qed
  have ar: "1 + ((7 * n + 3) + 1) = 7 * n + 5" for n :: nat by presburger
  show ?thesis unfolding wsq_scatter_def mop_dlen_bind ar[symmetric, of ?n]
    apply (rule spec_bindK[OF specc2_K[OF K(5)]], hypsubst)
    by (rule I)
qed

lemma wsq_scatter_spec:
  assumes distinct: "distinct (map fst b)"
    and vertex: "\<forall>x\<in>set b. fst x < length sq"
    and sort: "sorted (map snd (rev b))" and bounds: "\<forall>x\<in>set b. - int B \<le> snd x \<and> snd x \<le> 0"
    and width: "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)" "2 * length b + 1 < max_snat LENGTH('l)"
  shows "wsq_scatter TYPE('l) b sq \<le> SPECT
    (emb (\<lambda>r. r = tval (tsq_scatter b sq)) (lift_acost (ttime (tsq_scatter b sq) *m Ksq)))"
proof -
  have A: "7 * length b + 5 \<le> (2 * length b + 2) * 5" by presburger
  show ?thesis unfolding tsq_scatter_value[OF distinct] tsq_scatter_time Ksq_def costmult_assoc
    by (rule spec_weaken[OF wsq_scatter_raw[OF vertex sort bounds width] costmult_mono_left[OF A]])
qed

lemma wsq_scatter_simr:
  assumes "distinct (map fst b)" "\<forall>x\<in>set b. fst x < length sq"
    "sorted (map snd (rev b))" "\<forall>x\<in>set b. - int B \<le> snd x \<and> snd x \<le> 0"
    "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)" "2 * length b + 1 < max_snat LENGTH('l)"
  shows "simr (=) Ksq (tsq_scatter b sq) (wsq_scatter TYPE('l) b sq)"
  unfolding simr_def by (rule wsq_scatter_spec[OF assms])

lemma tsq_scatter_sq_one:
  "tval (tsq_scatter b sq) = snd (sq_one sq (rev b) vs)"
  by (simp add: tsq_scatter_def tsq_squeeze_eq tsq_write_fold tfoldl_parts sq_one_def)

lemmas wsq_scatter_llvm =
  llvm_costed_refinement[OF wsq_scatter_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wsq_scatter_spec]

definition wsq_look_at :: "nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> (int, ecost) nrest" where
  "wsq_look_at vs sq i = doN { v \<leftarrow> mop_array_nth vs i; mop_array_nth sq v }"

definition wsq_look :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> (int list, ecost) nrest" where
  "wsq_look TY vs sq n = nmap TY (sint_assn' TY) 0 n (wsq_look_at vs sq)"

sepref_register wsq_look_at "wsq_look TYPE('l::len2)"

sepref_def wsq_look_at_impl is "uncurry2 wsq_look_at"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (cpint_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding wsq_look_at_def by sepref

sepref_def wsq_look_impl is "uncurry2 (PR_CONST (wsq_look TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (cpint_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a cpint_assn TYPE('l)"
  unfolding PR_CONST_def wsq_look_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

abbreviation "wsq_look_rd \<equiv> mop_array_nth_cost + mop_array_nth_cost"

definition Ksq_look0 :: "(char list, nat) acost" where
  "Ksq_look0 = (wsq_look_rd + mop_array_upd_cost + for_it_cost) + (cost'_narray_new 1 + for_exit_cost)"

definition Ksq_look :: "(char list, nat) acost" where "Ksq_look = 2 *m Ksq_look0"

lemma wfR2_Ksq_look: "wfR2 Ksq_look"
  unfolding Ksq_look_def Ksq_look0_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)

lemma wsq_look_spec:
  assumes n: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and vs: "\<forall>v\<in>set vs. v < length sq"
  shows "wsq_look TYPE('l) vs sq n \<le> SPECT (emb (\<lambda>r. r = tval (tlook sq vs))
    (lift_acost (ttime (tlook sq vs) *m Ksq_look)))"
proof -
  let ?B = "wsq_look_rd"
  let ?A = "cost'_narray_new 1 + for_exit_cost"
  have it: "?B + mop_array_upd_cost + for_it_cost \<le> 1 *m Ksq_look0"
    unfolding costmult_one Ksq_look0_def by (rule acost_le_add_right_trans[OF acost_le_refl])
  have F: "for_exit_cost \<le> (n + 1) *m for_exit_cost"
    using costmult_mono_left[of 1 "n+1" for_exit_cost] by (simp add: costmult_one)
  have new: "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m Ksq_look0"
    by (rule acost_le_trans_nat[OF acost_add_mono_nat[OF narray_new_K[OF acost_le_refl] F]])
       (unfold costmult_add_distrib[symmetric], rule costmult_mono_right, unfold Ksq_look0_def, rule acost_le_add_left)
  have R: "i < length xs \<Longrightarrow> mop_array_nth xs i \<le>
      SPECT (emb (\<lambda>r. r = xs ! i) (lift_acost mop_array_nth_cost))" for i xs
    unfolding mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    by (simp_all add: emb'_def)
  have S: "sim Ksq_look0 (tmap 1 ((!) sq) vs) (wsq_look TYPE('l) vs sq n)"
    unfolding wsq_look_def
  proof (rule tmap_sim[OF n _ _ it new])
    show "wfR2 ?B" by simp
    fix i assume i: "i < n"
    have I: "i < length vs" using i n by simp
    have V: "vs ! i < length sq" using vs I by simp
    show "wsq_look_at vs sq i \<le> SPECT (emb (\<lambda>y. y = sq ! (vs ! i)) (lift_acost ?B))"
      unfolding wsq_look_at_def
      apply (rule spec_bind[OF R[OF I]], hypsubst)
      by (rule R[OF V])
  qed
  have S': "wsq_look TYPE('l) vs sq n \<le> SPECT (emb (\<lambda>r. r = map ((!) sq) vs)
    (lift_acost ((2 * length vs + 1) *m Ksq_look0)))"
    using S unfolding sim_simr simr_def tmap_eq tick_simps by (simp add: mult_2)
  have T: "2 * length vs + 1 \<le> (length vs + 1) * 2" by presburger
  show ?thesis unfolding tlook_eq tick_simps Ksq_look_def costmult_assoc
    by (rule spec_weaken[OF S' costmult_mono_left[OF T]])
qed

lemma wsq_look_simr:
  "n = length vs \<Longrightarrow> n < max_snat LENGTH('l::len2) \<Longrightarrow> \<forall>v\<in>set vs. v < length sq
    \<Longrightarrow> simr (=) Ksq_look (tlook sq vs) (wsq_look TYPE('l) vs sq n)"
  unfolding simr_def by (rule wsq_look_spec)

lemmas wsq_look_llvm = llvm_costed_refinement[OF wsq_look_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wsq_look_spec]

subsection \<open>Squeezing the targets in order\<close>

type_synonym wsqa_state = "wtarget_rows \<times> wsrt_buckets \<times> cp_children \<times> int list"
type_synonym wsqa_out = "cp_children \<times> int list"

abbreviation "wsqa_state_assn TY \<equiv> wtarget_assn TY \<times>\<^sub>a wsrt_buckets_assn TY \<times>\<^sub>a cpcs_assn TY \<times>\<^sub>a cpint_assn TY"
abbreviation "wsqa_out_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a cpint_assn TY"

text \<open>Received rows are stored opposite to the counted cons-built buckets.
  Reverse this one row, then run the fused backwards-squeeze scatter. Both
  row buffers are released before reading the squeezed labels in target order.\<close>

definition wsqa_reverse :: "'l::len2 itself \<Rightarrow> wsrt_pairs \<Rightarrow> (wsrt_pairs, ecost) nrest" where
  "wsqa_reverse TY row = doN {
     b \<leftarrow> mop_dempty (wsrt_pair_assn TY) TY;
     wsrt_row TY row b }"

definition wsqa_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wsqa_state \<Rightarrow> (wsqa_state, ecost) nrest" where
  "wsqa_at TY i t = (case t of (ts,bs,cs,sq) \<Rightarrow> doN {
     ((n,vs), ts) \<leftarrow> mop_oarray_extract ts i;
     (row, bs) \<leftarrow> mop_oarray_extract bs i;
     back \<leftarrow> wsqa_reverse TY row;
     darc_forget row;
     sq \<leftarrow> wsq_scatter TY back sq;
     darc_forget back;
     ys \<leftarrow> wsq_look TY vs sq n;
     cs \<leftarrow> mop_oarray_upd cs i (n,vs,ys);
     RETURN (ts,bs,cs,sq) })"

definition wsqa_all :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wtarget_rows \<Rightarrow> wsrt_buckets \<Rightarrow> int list
    \<Rightarrow> (wsqa_out, ecost) nrest" where
  "wsqa_all TY m ts bs sq = doN {
     cs \<leftarrow> mop_oarray_new m;
     (ts,bs,cs,sq) \<leftarrow> wfor TY 0 m (wsqa_at TY) (ts,bs,cs,sq);
     mop_oarray_free ts;
     mop_oarray_free bs;
     RETURN (cs,sq) }"

sepref_register "wsqa_reverse TYPE('l::len2)" "wsqa_at TYPE('l::len2)" "wsqa_all TYPE('l::len2)"

sepref_def wsqa_reverse_impl is "PR_CONST (wsqa_reverse TYPE('l::len2))"
  :: "(darc_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a darc_assn TYPE('l)"
  unfolding PR_CONST_def wsqa_reverse_def by sepref

sepref_def wsqa_at_impl is "uncurry (PR_CONST (wsqa_at TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wsqa_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsqa_state_assn TYPE('l)"
  unfolding PR_CONST_def wsqa_at_def by sepref

sepref_def wsqa_all_impl is "uncurry3 (PR_CONST (wsqa_all TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wtarget_assn TYPE('l))\<^sup>d
      *\<^sub>a (wsrt_buckets_assn TYPE('l))\<^sup>d *\<^sub>a (cpint_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wsqa_out_assn TYPE('l)"
  unfolding PR_CONST_def wsqa_all_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wsqa_reverse_spec:
  "2 * length row + 1 < max_snat LENGTH('l::len2) \<Longrightarrow>
    wsqa_reverse TYPE('l) row \<le> SPECT (emb (\<lambda>r. r = rev row)
      (lift_acost ((5 * length row + 2) *m Ksrt0)))"
proof -
  assume fit: "2 * length row + 1 < max_snat LENGTH('l)"
  have fit': "2 * (length ([]::wsrt_pairs) + length row) + 1 < max_snat LENGTH('l)" using fit by simp
  show ?thesis unfolding wsqa_reverse_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wsrt_empty_K], hypsubst)
     apply (rule wsrt_row_spec[OF fit', simplified])
    by simp
qed

definition Ksqa0 :: "(char list, nat) acost" where
  "Ksqa0 = Ksrt0 + (Ksq + (Ksq_look + (mop_array_nth_cost + (mop_array_upd_cost +
     (for_it_cost + (for_exit_cost + cost'_narray_new 1))))))"

lemma Ksqa0_parts:
  "Ksrt0 \<le> Ksqa0" "Ksq \<le> Ksqa0" "Ksq_look \<le> Ksqa0"
  "mop_array_nth_cost \<le> Ksqa0" "mop_array_upd_cost \<le> Ksqa0"
  "for_it_cost \<le> Ksqa0" "for_exit_cost \<le> Ksqa0" "cost'_narray_new 1 \<le> Ksqa0"
  unfolding Ksqa0_def by kh_le+

lemma wfR2_Ksqa0: "wfR2 Ksqa0"
  unfolding Ksqa0_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_Ksrt0 wfR2_Ksq wfR2_Ksq_look)

lemma wsqa_sq_one_len:
  assumes "distinct (map fst b)"
  shows "length (snd (sq_one sq (rev b) W)) = length sq"
proof -
  have E: "tval (tsq_scatter b sq) = snd (sq_one sq (rev b) W)" by (rule tsq_scatter_sq_one)
  show ?thesis unfolding E[symmetric] tsq_scatter_value[OF assms] by simp
qed

lemma wsqa_at_spec:
  assumes ti: "i < length ts" "ts ! i = Some (length W,W)"
    and bi: "i < length bs" "bs ! i = Some (rev b)"
    and ci: "i < length cs" "cs ! i = None"
    and distinct: "distinct (map fst b)"
    and vertex: "\<forall>x\<in>set b. fst x < length sq" "\<forall>x\<in>set W. x < length sq"
    and sort: "sorted (map snd (rev b))" and bounds: "\<forall>x\<in>set b. - int B \<le> snd x \<and> snd x \<le> 0"
    and width: "B < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
      "2 * length b + 1 < max_snat LENGTH('l)" "length W < max_snat LENGTH('l)"
  shows "wsqa_at TYPE('l) i (ts,bs,cs,sq) \<le> SPECT
    (emb (\<lambda>r. r = (ts[i:=None], bs[i:=None],
      cs[i := Some (cp_child_of (W,fst (sq_one sq (rev b) W)))], snd (sq_one sq (rev b) W)))
      (lift_acost ((7 * length b + length W + 8) *m Ksqa0)))"
proof -
  let ?s = "snd (sq_one sq (rev b) W)"
  let ?l = "fst (sq_one sq (rev b) W)"
  note K = Ksqa0_parts
  have width': "2 * length (rev b) + 1 < max_snat LENGTH('l)" using width(3) by simp
  note T = spec_oneK[OF cp_extract_spec[OF ti] K(4)]
  note P = spec_oneK[OF cp_extract_spec[OF bi] K(4)]
  have R: "wsqa_reverse TYPE('l) (rev b) \<le> SPECT (emb (\<lambda>r. r = b) (lift_acost ((5 * length b + 2) *m Ksqa0)))"
    by (rule spec_weaken[OF _ costmult_mono_right[OF K(1)]]) (use wsqa_reverse_spec[OF width'] in simp)
  have Evs: "tval (tsq_scatter b sq) = ?s" by (rule tsq_scatter_sq_one)
  have S: "wsq_scatter TYPE('l) b sq \<le> SPECT (emb (\<lambda>r. r = ?s) (lift_acost ((2 * length b + 2) *m Ksqa0)))"
    using spec_weaken[OF wsq_scatter_spec[OF distinct vertex(1) sort bounds width(1,2,3)]
      costmult_mono_right[OF K(2)]] unfolding Evs tsq_scatter_time .
  have Vk: "\<forall>x\<in>set W. x < length ?s" using wsqa_sq_one_len[OF distinct, of sq W] vertex(2) by simp
  have E: "tval (tlook ?s W) = ?l" by (simp add: tlook_eq sq_one_def)
  have tl: "ttime (tlook ?s W) = length W + 1" by (simp add: tlook_eq)
  have L: "wsq_look TYPE('l) W ?s (length W) \<le> SPECT (emb (\<lambda>r. r = ?l) (lift_acost ((length W + 1) *m Ksqa0)))"
    using spec_weaken[OF wsq_look_spec[OF refl width(4) Vk] costmult_mono_right[OF K(3)]]
    unfolding E tl .
  have exact: "1 + (1 + ((5 * d + 2) + ((2 * d + 2) + ((w + 1) + (1 + 0))))) = 7 * d + w + 8"
    for d w :: nat by presburger
  show ?thesis
    unfolding wsqa_at_def prod.case exact[symmetric, of "length b" "length W"]
    apply (rule spec_bindK[OF T], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF P], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF R], hypsubst)
    apply (simp only: darc_forget_ret nres_bind_left_identity)
    apply (rule spec_bindK[OF S], hypsubst)
    apply (rule spec_bindK[OF L], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF ci K(5)]], hypsubst)
    by (rule spec_retK[where n=0]) (simp only: cp_child_of_def prod.case fst_conv snd_conv)
qed


lemma wsqa_sq_all_sizes:
  "length (fst (sq_all sq xs)) = length xs" "length (snd (sq_all sq xs)) = length sq"
proof -
  have P: "(\<lambda>(p,q) a. a[fst p := q]) = wsq_put" by (auto simp: wsq_put_def fun_eq_iff)
  have L: "length (snd (sq_one a ps W)) = length a" for a ps W
    unfolding sq_one_def Let_def snd_conv P by simp
  show "length (fst (sq_all sq xs)) = length xs" "length (snd (sq_all sq xs)) = length sq"
    by (induction xs arbitrary: sq) (simp_all add: Let_def L)
qed

lemma wsqa_sq_all_snoc:
  "sq_all sq (xs @ [(ps,W)]) =
    (fst (sq_all sq xs) @ [(W,fst (sq_one (snd (sq_all sq xs)) ps W))], snd (sq_one (snd (sq_all sq xs)) ps W))"
  by (induction xs arbitrary: sq) (simp_all add: Let_def)

lemma wsqa_add_child:
  assumes i: "length os = i" "i < m"
  shows "(cp_children_of os @ replicate (m-i) None)[i := Some (cp_child_of z)] =
       cp_children_of (os @ [z]) @ replicate (m-Suc i) None"
proof -
  have E: "m-i = Suc (m-Suc i)" using i by simp
  have L: "length (cp_children_of os) = i" using i by simp
  show ?thesis unfolding E replicate_Suc
    using list_update_length[of "cp_children_of os" None "replicate (m-Suc i) None" "Some (cp_child_of z)"] L
    by simp
qed

lemma wsqa_counted_time:
  assumes "length bks = length tg"
  shows "ttime (tsq_all sq bks tg) =
    3 * sum_list (map length bks) + sum_list (map (length \<circ> snd) tg) + 5 * length tg + 1"
  using assms
proof (induction tg arbitrary: sq bks)
  case Nil then show ?case by (cases bks) simp_all
next
  case (Cons t ts)
  obtain b bs where E: "bks = b # bs" using Cons.prems by (cases bks) auto
  have L: "length bs = length ts" using Cons.prems E by simp
  note IH = Cons.IH[OF L]
  show ?case unfolding E
    by (simp add: trev_eq tsq_squeeze_eq tsq_write_fold tfoldl_parts tlook_eq IH algebra_simps)
qed

definition Ksqa :: "(char list, nat) acost" where "Ksqa = 3 *m Ksqa0"

lemma wfR2_Ksqa: "wfR2 Ksqa"
  unfolding Ksqa_def by (rule wfR2_costmult[OF wfR2_Ksqa0])


lemma wsqa_all_spec:
  assumes len: "m = length tg" "m = length bks" "m < max_snat LENGTH('l::len2)"
    and width: "B < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
    and row: "\<And>i. i < m \<Longrightarrow> distinct (map fst (bks ! i))"
      "\<And>i. i < m \<Longrightarrow> \<forall>p\<in>set (bks ! i). fst p < length sq"
      "\<And>i. i < m \<Longrightarrow> \<forall>v\<in>set (snd (tg ! i)). v < length sq"
      "\<And>i. i < m \<Longrightarrow> sorted (map snd (rev (bks ! i)))"
      "\<And>i. i < m \<Longrightarrow> \<forall>p\<in>set (bks ! i). - int B \<le> snd p \<and> snd p \<le> 0"
      "\<And>i. i < m \<Longrightarrow> 2 * length (bks ! i) + 1 < max_snat LENGTH('l)"
      "\<And>i. i < m \<Longrightarrow> length (snd (tg ! i)) < max_snat LENGTH('l)"
  shows "wsqa_all TYPE('l) m (wtarget_rows tg) (map (Some \<circ> rev) bks) sq \<le> SPECT
    (emb (\<lambda>r. r = (cp_children_of (fst (tval (tsq_all sq bks tg))), snd (tval (tsq_all sq bks tg))))
      (lift_acost (ttime (tsq_all sq bks tg) *m Ksqa)))"
proof -
  let ?ts = "wtarget_rows tg"
  let ?bs = "map (Some \<circ> rev) bks"
  let ?T = "\<lambda>i. replicate i None @ drop i ?ts"
  let ?D = "\<lambda>i. replicate i None @ drop i ?bs"
  let ?zs = "zip (map rev bks) (map snd tg)"
  let ?P = "\<lambda>i. sq_all sq (take i ?zs)"
  let ?C = "\<lambda>i. cp_children_of (fst (?P i)) @ replicate (m-i) None"
  let ?I = "\<lambda>i t. t = (?T i, ?D i, ?C i, snd (?P i))"
  let ?co = "\<lambda>i. 7 * length (bks ! i) + length (snd (tg ! i))"
  note K = Ksqa0_parts
  have zl: "length ?zs = m" using len by simp
  have B: "a *m Ksqa0 + for_it_cost \<le> (a + 1) *m Ksqa0" for a
    unfolding costmult_add_left costmult_one
    by (rule acost_add_mono_nat[OF acost_le_refl K(6)])
  have WC: "wfor TYPE('l) 0 m (wsqa_at TYPE('l)) (?ts,?bs,replicate m None,sq) \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>i. ?co i + 9) [0..<m]) + 1) *m Ksqa0)))"
  proof (rule wfor_nrule[OF zero_le len(3), where I="?I" and C = "\<lambda>i. (?co i+8) *m Ksqa0"])
    show "?I 0 (?ts,?bs,replicate m None,sq)" by simp
    show "wfR2 ((?co i+8) *m Ksqa0)" for i by (rule wfR2_costmult[OF wfR2_Ksqa0])
    have F: "(a + 8) + 1 = a + 9" for a :: nat by presburger
    show "(?co i + 8) *m Ksqa0 + for_it_cost \<le> (?co i+9) *m Ksqa0" for i
      using B[of "?co i + 8"] unfolding F .
    show "for_exit_cost \<le> Ksqa0" by (rule K(7))
  next
    fix i t assume i: "0 \<le> i" "i < m" and t: "?I i t"
    let ?b = "bks ! i"
    let ?w = "snd (tg ! i)"
    let ?q = "snd (?P i)"
    let ?v = "sq_one ?q (rev ?b) ?w"
    have ix: "i < length ?ts" "i < length ?bs" "i < length ?zs" using i len zl by simp_all
    note T = rnone_step[OF ix(1)]
    note D = rnone_step[OF ix(2)]
    have tv: "i < length (?T i)" "?T i ! i = Some (length ?w,?w)"
      using T ix len i by (simp_all add: nth_map)
    have bv: "i < length (?D i)" "?D i ! i = Some (rev ?b)"
      using D ix len i by (simp_all add: nth_map)
    have cl: "length (fst (?P i)) = i" using ix(3) by (simp add: wsqa_sq_all_sizes)
    have cv: "i < length (?C i)" "?C i ! i = None" using cl i by (simp_all add: nth_append)
    have sl: "length ?q = length sq" by (rule wsqa_sq_all_sizes)
    have E: "?zs ! i = (rev ?b, ?w)" using i len by (simp add: nth_zip)
    have P1: "?P (Suc i) = (fst (?P i) @ [(?w,fst ?v)], snd ?v)"
      unfolding take_Suc_conv_app_nth[OF ix(3)] E by (rule wsqa_sq_all_snoc)
    have R: "(?C i)[i := Some (cp_child_of (?w, fst ?v))] = ?C (Suc i)"
      unfolding P1 fst_conv by (rule wsqa_add_child[OF cl i(2)])
    note L = wsqa_at_spec[OF tv bv cv row(1)[OF i(2)] row(2,3)[OF i(2), folded sl]
      row(4,5)[OF i(2)] width row(6,7)[OF i(2)]]
    show "wsqa_at TYPE('l) i t \<le> SPECT (emb (?I (Suc i)) (lift_acost ((?co i+8) *m Ksqa0)))"
      using L unfolding t T(3) D(3) R P1 snd_conv .
  qed
  let ?r = "tval (tsq_all sq bks tg)"
  have ET: "?T m = replicate m None" using len(1) by simp
  have ED: "?D m = replicate m None" using len(2) by simp
  have ES: "?P m = ?r" unfolding tsq_all_val using zl by simp
  have W: "wfor TYPE('l) 0 m (wsqa_at TYPE('l)) (?ts,?bs,replicate m None,sq) \<le> SPECT
      (emb (\<lambda>r. r = (replicate m None, replicate m None, cp_children_of (fst ?r), snd ?r))
        (lift_acost ((sum_list (map (\<lambda>i. ?co i+9) [0..<m]) + 1) *m Ksqa0)))"
    using WC unfolding ET ED ES diff_self_eq_0 replicate_0 append_Nil2 .
  have A: "mop_oarray_new m \<le> SPECT (emb (\<lambda>r. r = replicate m None) (lift_acost ((m+1) *m Ksqa0)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF K(8)]])
  have free: "set (replicate m None) \<subseteq> {None}" by (simp add: set_replicate_conv_if)
  have count: "sum_list (map (\<lambda>i. ?co i + 9) [0..<m]) =
        7 * sum_list (map length bks) + sum_list (map (length \<circ> snd) tg) + 9 * m"
  proof -
    have b: "sum_list (map (\<lambda>i. 7 * length (bks ! i)) [0..<m]) = 7 * sum_list (map length bks)"
    proof -
      have U: "sum_list (map (\<lambda>b. 7 * length b) bs) = 7 * sum_list (map length bs)" for bs :: "wsrt_pairs list"
        by (induction bs) (simp_all add: algebra_simps)
      show ?thesis using U[of bks]
        unfolding len(2) sum_upt_nth[of "\<lambda>b. 7 * length b" bks] .
    qed
    have t: "sum_list (map (\<lambda>i. length (snd (tg ! i))) [0..<m]) = sum_list (map (length \<circ> snd) tg)"
      using sum_upt_nth[of "length \<circ> snd" tg] unfolding len(1) comp_apply .
    have c: "sum_list (map (\<lambda>_. 9::nat) [0..<m]) = 9 * m" by (simp add: sum_list_triv mult.commute)
    show ?thesis unfolding sum_list_addf b t c ..
  qed
  have align: "length bks = length tg" using len by simp
  have ar: "(m + 1) + ((7 * S + T + 9 * m + 1) + (0 + (0 + 0))) \<le> (3 * S + T + 5 * m + 1) * 3"
    for m S T :: nat by presburger
  show ?thesis unfolding wsqa_all_def Ksqa_def costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF W], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_bindK[OF oarray_free_K[OF free]])
     apply (rule spec_retK[where n=0], rule refl)
    unfolding count
    unfolding wsqa_counted_time[OF align] len(1)
    by (rule ar)
qed

lemma wsqa_all_simr:
  assumes "m = length tg" "m = length bks" "m < max_snat LENGTH('l::len2)"
    "B < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
    "\<And>i. i < m \<Longrightarrow> distinct (map fst (bks ! i))"
    "\<And>i. i < m \<Longrightarrow> \<forall>p\<in>set (bks ! i). fst p < length sq"
    "\<And>i. i < m \<Longrightarrow> \<forall>v\<in>set (snd (tg ! i)). v < length sq"
    "\<And>i. i < m \<Longrightarrow> sorted (map snd (rev (bks ! i)))"
    "\<And>i. i < m \<Longrightarrow> \<forall>p\<in>set (bks ! i). - int B \<le> snd p \<and> snd p \<le> 0"
    "\<And>i. i < m \<Longrightarrow> 2 * length (bks ! i) + 1 < max_snat LENGTH('l)"
    "\<And>i. i < m \<Longrightarrow> length (snd (tg ! i)) < max_snat LENGTH('l)"
  shows "simr (\<lambda>r y. r = (cp_children_of (fst y), snd y)) Ksqa (tsq_all sq bks tg)
     (wsqa_all TYPE('l) m (wtarget_rows tg) (map (Some \<circ> rev) bks) sq)"
  unfolding simr_def by (rule wsqa_all_spec[OF assms])

lemmas wsqa_all_llvm =
  llvm_costed_refinement[OF wsqa_all_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wsqa_all_spec]

lemma wsqa_rmany_inputs_simr:
  assumes lens: "m = length tg" "length bks = length tg" "length sq = N"
    and width: "m < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)" "2 * N + 1 < max_snat LENGTH('l)"
    and src: "\<forall>z\<in>set srcs. src_ok N z"
    and targets: "\<forall>t\<in>set tg. fst t < length srcs \<and> distinct (snd t) \<and>
       set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    and received: "\<And>j. j < length tg \<Longrightarrow> bks ! j =
       rev (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (srt (srcs ! fst (tg ! j))))"
  shows "simr (\<lambda>r y. r = (cp_children_of (fst y), snd y)) Ksqa (tsq_all sq bks tg)
     (wsqa_all TYPE('l) m (wtarget_rows tg) (map (Some \<circ> rev) bks) sq)"
proof -
  have len: "m = length bks" using lens by simp
  have B: "2 * N < max_snat LENGTH('l)" using width(3) by linarith
  show ?thesis
  proof (rule wsqa_all_simr[OF lens(1) len width(1) B width(2)])
    fix i assume i: "i < m"
    have il: "i < length tg" using lens i by simp
    let ?t = "tg ! i"
    let ?w = "snd ?t"
    let ?z = "srcs ! fst ?t"
    let ?ps = "srt ?z"
    let ?f = "filter (\<lambda>p. fst p \<in> set ?w) ?ps"
    note E = received[OF il]
    have ts: "fst ?t < length srcs" "distinct ?w" "set ?w \<subseteq> set (fst ?z)"
      using targets il by simp_all
    have z: "src_ok N ?z" using src ts by simp
    have zf: "set (fst ?z) \<subseteq> {..<N}" using z by (simp add: src_ok_def)
    have wN: "set ?w \<subseteq> {..<N}" by (rule subset_trans[OF ts(3) zf])
    have wl: "length ?w \<le> N" by (rule len_le_N[OF ts(2) wN])
    have zargs: "distinct (fst ?z)" "length (snd ?z) = length (fst ?z)"
      "\<forall>y\<in>set (snd ?z). - 2 * int (length (fst ?z)) \<le> y \<and> y \<le> 0"
      using z by (simp_all add: src_ok_def)
    note R = srt_spec[OF zargs]
    show "distinct (map fst (bks ! i))" unfolding E rev_map[symmetric] distinct_rev
      by (rule distinct_map_filter[OF R(1)])
    show "\<forall>p\<in>set (bks ! i). fst p < length sq"
      using wN unfolding E set_rev lens(3) by auto
    show "\<forall>v\<in>set ?w. v < length sq"
      using wN unfolding lens(3) by auto
    show "sorted (map snd (rev (bks ! i)))" unfolding E rev_rev_ident sorted_wrt_map
      using R(3)[unfolded sorted_wrt_map] by (rule sorted_wrt_filter)
    show "\<forall>p\<in>set (bks ! i). - int (2 * N) \<le> snd p \<and> snd p \<le> 0"
    proof (intro ballI)
      fix p assume P: "p \<in> set (bks ! i)"
      have Z: "p \<in> set (zip (fst ?z) (snd ?z))" using P by (simp add: E srt_set(1)[OF z])
      have L: "- 2 * int (length (fst ?z)) \<le> snd p \<and> snd p \<le> 0"
        using zip_snd_mem[OF Z] zargs(3) by blast
      show "- int (2 * N) \<le> snd p \<and> snd p \<le> 0"
        using L src_len[OF z] by simp
    qed
    have bl: "length (bks ! i) \<le> N"
      unfolding E length_rev
      by (rule le_trans[OF length_filter_le le_trans[OF srt_len le_trans[OF _ src_len[OF z]]]]) simp
    show "2 * length (bks ! i) + 1 < max_snat LENGTH('l)" using bl width(3) by linarith
    show "length (snd (tg ! i)) < max_snat LENGTH('l)" using wl width(3) by linarith
  qed
qed

subsection \<open>The complete restriction pass\<close>

type_synonym wmany_in = "cp_children \<times> nat list \<times> wd_targets \<times> nat list option list \<times> int list"
type_synonym wmany_out = "cp_children \<times> cp_children \<times> nat list option list \<times> int list"

abbreviation "wmany_in_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a wtarget_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a cpint_assn TY"
abbreviation "wmany_out_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a cpcs_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a cpint_assn TY"

definition wmany :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wmany_in \<Rightarrow> (wmany_out,ecost) nrest" where
  "wmany TY ns nt x = (case x of (cs,src,targets,mb,sq) \<Rightarrow> doN {
      (cs,sorted) \<leftarrow> wsrt_all TY ns cs;
      gs \<leftarrow> wgr TY src nt ns;
      mop_free src;
      bs \<leftarrow> wsrt_alloc TY nt;
      (targets,bs,mb) \<leftarrow> wdist_all TY ns (sorted,gs,targets,bs,mb);
      (ys,sq) \<leftarrow> wsqa_all TY nt targets bs sq;
      RETURN (cs,ys,mb,sq) })"

sepref_register "wmany TYPE('l::len2)"

sepref_def wmany_impl is "uncurry2 (PR_CONST (wmany TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wmany_in_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wmany_out_assn TYPE('l)"
  unfolding PR_CONST_def wmany_def by sepref

definition Kwmany :: "(char list, nat) acost" where
  "Kwmany = Ksrt_all + (Kgr_total + ((2 *m Ksrt0) + ((2 *m Kdist) + Ksqa)))"

lemma Kwmany_parts:
  "Ksrt_all \<le> Kwmany" "Kgr_total \<le> Kwmany" "2 *m Ksrt0 \<le> Kwmany"
  "2 *m Kdist \<le> Kwmany" "Ksqa \<le> Kwmany"
  unfolding Kwmany_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kwmany: "wfR2 Kwmany"
  unfolding Kwmany_def by (simp add: wfR2_Ksrt_all wfR2_Kgr_total wfR2_Ksrt0 wfR2_Kdist wfR2_Ksqa wfR2_costmult)

theorem wmany_simr:
  assumes src: "\<forall>z\<in>set srcs. src_ok N z"
    and tg: "\<forall>t\<in>set ts. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    and sq: "length sq = N"
    and ns: "ns = length srcs" "ns < max_snat LENGTH('l::len2)"
    and nt: "nt = length ts" "2 * nt + 1 < max_snat LENGTH('l)"
    and W: "2 * N + 1 < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
  shows "simr (\<lambda>r x. r = (cp_children_of srcs,cp_children_of (fst x),wmarked (fst (snd x)),snd (snd x)))
    Kwmany (rmany srcs ts (replicate N []) sq)
    (wmany TYPE('l) ns nt (cp_children_of srcs,map fst ts,wtarget_rows ts,wmarked (replicate N []),sq))"
proof -
  let ?M = "replicate N [] :: nat list list"
  let ?C = Kwmany
  let ?H = "tval (rmany srcs ts ?M sq)"
  let ?T = "map srt srcs"
  let ?g = "groups ns ts"
  let ?b = "dist_snapshot ?T ts ns"
  let ?s = "tsrt_all srcs"
  let ?gT = "tgr ns ts"
  let ?d = "tdist ?T ts ?g 0 ns (replicate nt []) ?M"
  let ?Q = "tsq_all sq ?b ts"
  let ?a = "nt + 1"
  let ?Cop = "cp_children_of srcs"
  let ?Tg = "wtarget_rows ts"
  let ?Out = "map Some (replicate nt [] :: (nat \<times> int) list list)"
  let ?E = "\<lambda>r. r = (?Cop,cp_children_of (fst ?H),wmarked (fst (snd ?H)),snd (snd ?H))"
  interpret D: dist_fit N ?T ts by (rule dist_fit_rmany[OF src tg])
  have Ns: "ns = length ?T" using ns(1) by simp
  have fit: "nt < max_snat LENGTH('l)" using nt(2) by linarith
  have s: "tval ?s = ?T" by (simp add: tsrt_all_eq)
  have g: "tval ?gT = ?g" by (simp add: tgr_eq)
  have d: "tval ?d = (?b,?M)" using D.dist_tail[OF zero_le, of ns] ns(1) nt(1) by simp
  have cnt: "ttime (rmany srcs ts ?M sq) = ttime ?s + (ttime ?gT + (?a + (ttime ?d + ttime ?Q)))"
    unfolding rmany_flat using s g d Ns nt(1) by simp
  have val: "?H = (fst (tval ?Q),?M,snd (tval ?Q))"
    unfolding rmany_flat using s g d Ns nt(1) by simp
  have Gf: "\<forall>j<nt. fst (ts ! j) < ns" using D.targets nt(1) Ns by simp
  have S: "wsrt_all TYPE('l) ns ?Cop \<le> SPECT
      (emb (\<lambda>x. x = (?Cop,map Some ?T)) (lift_acost (ttime ?s *m ?C)))"
    using simr_mono[OF wsrt_srcs_simr[OF ns W(2,1) src] Kwmany_parts(1)] unfolding simr_def s .
  have G: "wgr TYPE('l) (map fst ts) nt ns \<le> SPECT
      (emb (\<lambda>x. x = map (Some \<circ> rev) ?g) (lift_acost (ttime ?gT *m ?C)))"
    using simr_mono[OF wgr_simr[OF ns(2) nt Gf] Kwmany_parts(2)] unfolding simr_def g .
  have AL: "wsrt_alloc TYPE('l) nt \<le> SPECT
      (emb (\<lambda>x. x = ?Out) (lift_acost (?a *m ?C)))"
  proof -
    note P = wsrt_alloc_spec[OF fit Ksrt0_parts(1,2,3)]
    have t: "2 * nt + 2 = ?a * 2" by presburger
    show ?thesis by (rule spec_weaken[OF P[unfolded t costmult_assoc[symmetric]] costmult_mono_right[OF Kwmany_parts(3)]])
  qed
  have DW: "2 * length ts + 1 < max_snat LENGTH('l)" using nt by simp
  have DS: "wdist_all TYPE('l) ns (map Some ?T,map (Some \<circ> rev) ?g,?Tg,?Out,wmarked ?M) \<le> SPECT
      (emb (\<lambda>x. x = (?Tg,map (Some \<circ> rev) ?b,wmarked ?M)) (lift_acost (ttime ?d *m ?C)))"
    using simr_mono[OF D.wdist_all_simr[OF Ns ns(2) W(1) DW] Kwmany_parts(4)]
    unfolding simr_def nt(1)[symmetric] d fst_conv snd_conv .
  have rec: "?b ! i = rev (filter (\<lambda>p. fst p \<in> set (snd (ts ! i))) (srt (srcs ! fst (ts ! i))))"
    if i: "i < length ts" for i
  proof -
    have "fst (ts ! i) < length srcs" using D.dist_target(1)[OF i] by simp
    then show ?thesis unfolding D.dist_snapshot_nth[OF i] dist_restriction_def ns(1) by simp
  qed
  have Q: "wsqa_all TYPE('l) nt ?Tg (map (Some \<circ> rev) ?b) sq \<le> SPECT
      (emb (\<lambda>x. x = (cp_children_of (fst (tval ?Q)), snd (tval ?Q))) (lift_acost (ttime ?Q *m ?C)))"
    using simr_mono[OF wsqa_rmany_inputs_simr[OF nt(1) dist_snapshot_len sq fit W(2,1) src tg rec] Kwmany_parts(5)]
    unfolding simr_def .
  have price: "ttime (rmany srcs ts ?M sq) = ttime ?s + (ttime ?gT + (?a + (ttime ?d + (ttime ?Q + 0))))"
    unfolding add_0_right by (rule cnt)
  show ?thesis unfolding simr_def price wmany_def prod.case
    apply (rule spec_bindK[OF S], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF G], hypsubst)
    apply (simp only: mop_free_def nres_bind_left_identity)
    apply (rule spec_bindK[OF AL], hypsubst)
    apply (rule spec_bindK[OF DS], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF Q], hypsubst, simp only: prod.case)
    by (rule spec_retK[where n=0]) (simp only: val fst_conv snd_conv)
qed

lemmas wmany_llvm = llvm_costed_refinement[OF wmany_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wmany_simr[unfolded simr_def]]

end
