section \<open>Masked signed recovery in LLVM\<close>
theory Residue_Word imports "Mikan_Verified.Credits" "Word_Lib.Word_Lemmas" begin

unbundle bit_operations_syntax

lemma sint_and_hnr[sepref_fr_rules]:
  "(uncurry ll_and, uncurry (PR_CONST (SPECc2 ''and'' (AND))))
    \<in> (sint_assn' TYPE('a::len2))\<^sup>k *\<^sub>a (sint_assn' TYPE('a))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('a)"
  unfolding SPECc2_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
  apply sepref_to_hoare
  unfolding sint_rel_def sint.rel_def in_br_conv
  apply vcg
  apply (subst llvm_prim_arith_setup.ll_and_simp)
  apply vcg
  by (simp add: signed_and_eq sep_algebra_simps ENTAILS_def)

definition recover_word :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int,ecost) nrest" where
  "recover_word q r m = doN {
     ASSERT (q-r \<in> sints 256);
     x \<leftarrow> SPECc2 ''sub'' (-) q r;
     t \<leftarrow> SPECc2 ''and'' (AND) x m;
     ASSERT (q-t \<in> sints 256);
     SPECc2 ''sub'' (-) q t
   }"

lemma recover_word_correct:
  assumes fit: "q-r \<in> sints 256" "q-((q-r) AND m) \<in> sints 256"
  shows "recover_word q r m \<le> SPECT (emb (\<lambda>z. z=q-((q-r) AND m)) (ecredits 3))"
  unfolding recover_word_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using fit apply (simp_all add: emb'_def)
  by (credits_bound, simp)

sepref_def recover_word_impl is "uncurry2 recover_word"
  :: "(sint_assn' TYPE(256))\<^sup>k *\<^sub>a (sint_assn' TYPE(256))\<^sup>k *\<^sub>a (sint_assn' TYPE(256))\<^sup>k
      \<rightarrow>\<^sub>a sint_assn' TYPE(256)"
  unfolding recover_word_def by sepref

end
