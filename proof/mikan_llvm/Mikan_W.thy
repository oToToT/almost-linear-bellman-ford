theory Mikan_W
  imports Mikan_RAM_LLVM.Exec_W Mikan_RAM.Public_RAM Mikan_RAM.Public_Mag Mikan_Math.Stable_Rows Mikan_RAM.Scale_RAM Mikan_RAM.Scale_Mag Mikan_RAM_LLVM.Band_W
begin

(* Source: FrontWork/Public_Input.thy *)
section \<open>The public word-machine input check\<close>


abbreviation "wpub_arc_assn TY \<equiv>
  snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a sint_assn' TY"
abbreviation "wpub_arcs_assn TY \<equiv> array_assn (wpub_arc_assn TY)"

definition wpub_input_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow>
    nat \<Rightarrow> bool \<Rightarrow> (bool,ecost) nrest" where
  "wpub_input_at TY n A i ok = doN {
     (u,v,z) \<leftarrow> mop_array_nth A i;
     p \<leftarrow> SPECc2 ''icmp_slt'' (<) u n;
     q \<leftarrow> SPECc2 ''icmp_slt'' (<) v n;
     r \<leftarrow> SPECc2 ''and'' (\<and>) p q;
     SPECc2 ''and'' (\<and>) ok r }"

definition wpub_input :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    arc list \<Rightarrow> (bool,ecost) nrest" where
  "wpub_input TY n m s A = doN {
     ok \<leftarrow> wfor TY 0 m (wpub_input_at TY n A) True;
     sn \<leftarrow> SPECc2 ''icmp_slt'' (<) s n;
     SPECc2 ''and'' (\<and>) sn ok }"

sepref_register "wpub_input TYPE('l::len2)"

sepref_def wpub_input_impl is "uncurry3 (PR_CONST (wpub_input TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wpub_input_def wpub_input_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_input0 :: "(char list,nat) acost" where
  "Kpub_input0 = mop_array_nth_cost + (cost ''icmp_slt'' 1 + (cost ''and'' 1 + (for_it_cost + for_exit_cost)))"

lemma Kpub_input0_parts:
  "mop_array_nth_cost \<le> Kpub_input0" "cost ''icmp_slt'' 1 \<le> Kpub_input0" "cost ''and'' 1 \<le> Kpub_input0"
  "for_it_cost \<le> Kpub_input0" "for_exit_cost \<le> Kpub_input0"
  unfolding Kpub_input0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_input0: "wfR2 Kpub_input0" unfolding Kpub_input0_def for_it_cost_def for_exit_cost_def by simp

definition Kpub_input :: "(char list,nat) acost" where "Kpub_input = 3 *m Kpub_input0"

lemma wfR2_Kpub_input: "wfR2 Kpub_input"
  unfolding Kpub_input_def by (rule wfR2_costmult[OF wfR2_Kpub_input0])

lemma wpub_input_at_spec:
  assumes i: "i < length A"
  shows "wpub_input_at TYPE('l::len2) n A i ok \<le> SPECT
    (emb (\<lambda>r. r = (ok \<and> (case A!i of (u,v,z) \<Rightarrow> u<n \<and> v<n)))
      (lift_acost (5 *m Kpub_input0)))"
proof -
  obtain u v z where a: "A ! i = (u,v,z)" by (cases "A ! i") (auto split: prod.splits)
  note P = Kpub_input0_parts
  show ?thesis unfolding wpub_input_at_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF i P(1)]], hypsubst)
     apply (simp only: a prod.case)
     apply (rule spec_bindK[OF specc2_K[OF P(2)]], hypsubst)+
     apply (rule spec_bindK[OF specc2_K[OF P(3)]], hypsubst)
     apply (rule specc2_K[OF P(3)])
    by simp
qed

lemma wpub_input_simr:
  assumes m: "m = length A" "m < max_snat LENGTH('l::len2)"
  shows "simr (=) Kpub_input (tinput n A s) (wpub_input TYPE('l) n m s A)"
proof -
  let ?C = Kpub_input0
  let ?H = "\<lambda>(u,v,z). u<n \<and> v<n"
  let ?I = "\<lambda>i b. b = list_all ?H (take i A)"
  have S: "wfor TYPE('l) 0 m (wpub_input_at TYPE('l) n A) True \<le> SPECT
     (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 6) [0..<m]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. 5 *m ?C"])
    show "?I 0 True" by simp
    show "wfR2 (5 *m ?C)" by (rule wfR2_costmult[OF wfR2_Kpub_input0])
    have C: "(5+1::nat) = 6" by simp
    have E: "(5 *m ?C) + (1 *m ?C) = 6 *m ?C" using costmult_add_left[of 5 1 ?C] unfolding C by (rule sym)
    show "(5 *m ?C) + for_it_cost \<le> 6 *m ?C" unfolding E[symmetric] costmult_one
      by (rule acost_add_mono_nat[OF acost_le_refl Kpub_input0_parts(4)])
    show "for_exit_cost \<le> ?C" by (rule Kpub_input0_parts(5))
  next
    fix i b assume i: "0 \<le> i" "i < m" and B: "?I i b"
    have j: "i < length A" using i m(1) by simp
    show "wpub_input_at TYPE('l) n A i b \<le> SPECT (emb (?I (Suc i)) (lift_acost (5 *m ?C)))"
      by (rule spec_postK[OF wpub_input_at_spec[OF j]])
        (simp add: B take_Suc_conv_app_nth[OF j])
  qed
  have Q: "wfor TYPE('l) 0 m (wpub_input_at TYPE('l) n A) True \<le> SPECT
     (emb (\<lambda>r. r = list_all ?H A) (lift_acost ((6 * m+1) *m ?C)))"
    using S m(1) by (simp add: sum_list_triv mult.commute)
  have H: "wpub_input TYPE('l) n m s A \<le> SPECT (emb (\<lambda>r. r = valid_unbounded_input n A s)
      (lift_acost (((6 * m+1) + (1+1)) *m ?C)))"
    unfolding wpub_input_def valid_unbounded_input_def
    apply (rule spec_bindK[OF Q], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_input0_parts(2)]], hypsubst)
    by (rule specc2_K[OF Kpub_input0_parts(3)])
  have c: "(6 * m+1) + (1+1) \<le> (3 * length A+2) * 3" using m(1) by presburger
  show ?thesis unfolding simr_def tinput_eq tick_simps Kpub_input_def costmult_assoc
    by (rule spec_weaken[OF H costmult_mono_left[OF c]])
qed

lemmas wpub_input_llvm =
  llvm_costed_refinement[OF wpub_input_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_input_simr[unfolded simr_def]]



(* Source: FrontWork/Public_Buckets.thy *)
section \<open>Public adjacency and weighted adjacency on the word machine\<close>


definition wpub_append :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a list option list
      \<Rightarrow> ('a list option list \<times> nat,ecost) nrest" where
  "wpub_append TY u x b = doN {
     (row,b) \<leftarrow> mop_oarray_extract b u;
     ASSERT (length row + length row + 1 < max_snat LENGTH('l));
     row \<leftarrow> mop_dpush row x;
     b \<leftarrow> mop_oarray_upd b u row;
     RETURN (b,u) }"

definition wpub_bucket_at :: "'l::len2 itself \<Rightarrow> (arc \<Rightarrow> 'a) \<Rightarrow> arc list
      \<Rightarrow> nat \<Rightarrow> 'a list option list \<times> nat \<Rightarrow> ('a list option list \<times> nat,ecost) nrest" where
  "wpub_bucket_at TY f A i state = (case state of (b,k) \<Rightarrow> doN {
      (u,v,z) \<leftarrow> mop_array_nth A i;
      wpub_append TY u (f (u,v,z)) b })"

definition wpub_bucket_loop :: "'l::len2 itself \<Rightarrow> (arc \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> arc list
      \<Rightarrow> 'a list option list \<Rightarrow> ('a list option list,ecost) nrest" where
  "wpub_bucket_loop TY f m A b = doN {
      (b,_) \<leftarrow> wfor TY 0 m (wpub_bucket_at TY f A) (b,0);
      RETURN b }"

definition wpub_bucket :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
      \<Rightarrow> (nat list option list,ecost) nrest" where
  "wpub_bucket TY n m A = doN {
      b \<leftarrow> wonew TY n;
      wpub_bucket_loop TY (\<lambda>(_,v,_). v) m A b }"

definition wpub_bucket_w :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
      \<Rightarrow> ((nat \<times> int) list option list,ecost) nrest" where
  "wpub_bucket_w TY n m A = doN {
      b \<leftarrow> wsrt_alloc TY n;
      wpub_bucket_loop TY (\<lambda>(_,v,z). (v,z)) m A b }"

sepref_register "wpub_bucket TYPE('l::len2)" "wpub_bucket_w TYPE('l::len2)"

sepref_def wpub_bucket_impl is "uncurry2 (PR_CONST (wpub_bucket TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wpub_bucket_def wpub_bucket_loop_def wpub_bucket_at_def wpub_append_def
    wonew_def wonb_def wfor_def
  apply (simp only: prod.case)
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_bucket_w_impl is "uncurry2 (PR_CONST (wpub_bucket_w TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a eoarray_assn (darc_assn TYPE('l))"
  unfolding PR_CONST_def wpub_bucket_w_def wpub_bucket_loop_def wpub_bucket_at_def wpub_append_def
    wsrt_alloc_def wsrt_alloc_at_def wfor_def
  apply (simp only: prod.case)
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma pub_bucket_snoc:
  assumes V: "\<And>x. x \<in> set xs \<Longrightarrow> fst x < n" and a: "fst a < n"
  shows "bucket fst f n (xs @ [a]) =
    (bucket fst f n xs)[fst a := bucket fst f n xs ! fst a @ [f a]]"
proof (rule nth_equalityI)
  show "length (bucket fst f n (xs @ [a])) =
    length ((bucket fst f n xs)[fst a := bucket fst f n xs ! fst a @ [f a]])"
    by (simp add: bucket_length)
next
  fix u assume "u < length (bucket fst f n (xs @ [a]))"
  then have u: "u < n" by (simp add: bucket_length)
  have A: "fst x < n" if "x \<in> set (xs @ [a])" for x
    using V[of x] a that by auto
  have U: "fst a < length (bucket fst f n xs)" using a by (simp add: bucket_length)
  have X: "bucket fst f n (xs @ [a]) ! u = map f (filter (\<lambda>x. fst x = u) (xs @ [a]))"
    by (rule bucket_nth[OF A u])
  show "bucket fst f n (xs @ [a]) ! u =
    (bucket fst f n xs)[fst a := bucket fst f n xs ! fst a @ [f a]] ! u"
    unfolding nth_list_update[OF U] X
    by (cases "fst a = u") (simp_all add: bucket_nth[OF V u] bucket_nth[OF V a])
qed

lemma pub_bucket_row_le:
  assumes V: "\<And>x. x \<in> set xs \<Longrightarrow> fst x < n" and u: "u < n"
  shows "length (bucket fst f n xs ! u) \<le> length xs"
proof -
  have X: "bucket fst f n xs ! u = map f (filter (\<lambda>x. fst x = u) xs)"
    by (rule bucket_nth[OF V u])
  show ?thesis unfolding X length_map by (rule length_filter_le)
qed

lemma pub_tbucket_time:
  fixes kf :: "'a::mag \<Rightarrow> nat" and f :: "'a \<Rightarrow> 'b::mag"
  shows "ttime (tbucket kf f n xs) = n + 7 * length xs + 3"
proof -
  have A: "ttime (tfold (\<lambda>x a. step (c::nat) (g x a)) ys a) = c * length ys + 1"
    for c ys and g :: "'a \<Rightarrow> 'b list list \<Rightarrow> 'b list list" and a
    by (induction ys arbitrary: a) (simp_all add: add_ac)
  show ?thesis unfolding tbucket_def
    by (simp only: tick_simps A length_rev)
qed

definition Kpub_bucket :: "(char list,nat) acost" where
  "Kpub_bucket = (blk_on + for_it_cost) + (cost'_narray_new 1 + (for_exit_cost +
     ((mop_array_nth_cost + blk_bp) + for_it_cost)))"

lemma Kpub_bucket_parts:
  "blk_on + for_it_cost \<le> Kpub_bucket" "cost'_narray_new 1 \<le> Kpub_bucket" "for_exit_cost \<le> Kpub_bucket"
  "(mop_array_nth_cost + blk_bp) + for_it_cost \<le> Kpub_bucket"
  unfolding Kpub_bucket_def for_it_cost_def for_exit_cost_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_blk_bp_pub: "wfR2 blk_bp" unfolding blk_bp_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)

lemma wfR2_Kpub_bucket: "wfR2 Kpub_bucket"
  unfolding Kpub_bucket_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_blk_on wfR2_blk_bp_pub)

lemma wpub_append_spec:
  assumes u: "u < length b" and sz: "length (b ! u) + length (b ! u) + 1 < max_snat LENGTH('l::len2)"
  shows "wpub_append TYPE('l) u x (map Some b) \<le> SPECT
     (emb (\<lambda>r. r = (map Some (b[u := b ! u @ [x]]),u)) (lift_acost blk_bp))"
  unfolding wpub_append_def mop_oarray_extract_def mop_eo_extract_def mop_dpush_def mop_oarray_upd_def mop_eo_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (use u in \<open>auto simp: map_update\<close>; fail),
    (unfold blk_bp_def lift_acost_propagate lift_acost_cost)?, sc_solve,
    (simp add: sym_cost_simps lift_acost_zero)?) | (use u sz in \<open>simp add: nth_list_update\<close>; fail))+
  done

lemma wpub_bucket_at_spec:
  assumes i: "i < length A" and u: "fst (A ! i) < length b"
    and sz: "length (b ! fst (A ! i)) + length (b ! fst (A ! i)) + 1 < max_snat LENGTH('l::len2)"
  shows "wpub_bucket_at TYPE('l) f A i (map Some b,k) \<le> SPECT
     (emb (\<lambda>r. r = (map Some (b[fst (A ! i) := b ! fst (A ! i) @ [f (A ! i)]]),fst (A ! i)))
       (lift_acost (mop_array_nth_cost + blk_bp)))"
proof -
  obtain x y z where A: "A ! i = (x,y,z)" by (cases "A ! i") (auto split: prod.splits)
  have N: "mop_array_nth A i \<le> SPECT (emb (\<lambda>r. r = A ! i) (lift_acost mop_array_nth_cost))"
    using nth_K[OF i acost_le_refl] by (simp only: costmult_one)
  show ?thesis
    unfolding wpub_bucket_at_def prod.case
    apply (rule spec_bind[OF N], hypsubst)
    unfolding A prod.case fst_conv using u sz unfolding A fst_conv
    by (rule wpub_append_spec)
qed

lemma wpub_bucket_loop_spec:
  assumes m: "m = length A" "m < max_snat LENGTH('l::len2)" "2 * m + 1 < max_snat LENGTH('l)"
    and V: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n"
  shows "wpub_bucket_loop TYPE('l) f m A (map Some (replicate n [])) \<le> SPECT
    (emb (\<lambda>r. r = map Some (bucket fst f n A)) (lift_acost ((m+1) *m Kpub_bucket)))"
proof -
  let ?B = "\<lambda>i. bucket fst f n (take i A)"
  let ?I = "\<lambda>i b. fst (b :: _ \<times> nat) = map Some (?B i)"
  let ?c = "mop_array_nth_cost + blk_bp"
  have L: "wfor TYPE('l) 0 m (wpub_bucket_at TYPE('l) f A) (map Some (replicate n []),0) \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<m]) + 1) *m Kpub_bucket)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. ?c"])
    show "?I 0 (map Some (replicate n []),0)" by (simp add: bucket_def)
    show "wfR2 ?c" using wfR2_blk_bp_pub by simp
    show "?c + for_it_cost \<le> 1 *m Kpub_bucket" using Kpub_bucket_parts(4) by simp
    show "for_exit_cost \<le> Kpub_bucket" by (rule Kpub_bucket_parts(3))
  next
    fix i bs assume i: "0 \<le> i" "i < m" and B: "?I i bs"
    obtain b r where G: "bs = (b,r)" by (cases bs)
    have R: "bs = (map Some (?B i),r)" using B unfolding G fst_conv by simp
    have j: "i < length A" using m(1) i by simp
    have t: "fst a < n" if "a \<in> set (take i A)" for a
      using that set_take_subset[of i A] by (auto intro: V)
    have u: "fst (A ! i) < n" by (rule V[OF nth_mem[OF j]])
    have l: "length (?B i ! fst (A ! i)) \<le> length (take i A)" by (rule pub_bucket_row_le[OF t u])
    have tlen: "length (take i A) \<le> length A" by simp
    have s: "length (?B i ! fst (A ! i)) + length (?B i ! fst (A ! i)) + 1 < max_snat LENGTH('l)"
      using l tlen m(1,3) by presburger
    have e: "?B (Suc i) = (?B i)[fst (A ! i) := ?B i ! fst (A ! i) @ [f (A ! i)]]"
      unfolding take_Suc_conv_app_nth[OF j] by (rule pub_bucket_snoc[OF t u])
    have x: "fst (A ! i) < length (?B i)" using u by (simp add: bucket_length)
    show "wpub_bucket_at TYPE('l) f A i bs \<le> SPECT (emb (?I (Suc i)) (lift_acost ?c))"
      unfolding R by (rule spec_postK[OF wpub_bucket_at_spec[OF j x s]]) (simp add: e)
  qed
  have R: "wfor TYPE('l) 0 m (wpub_bucket_at TYPE('l) f A) (map Some (replicate n []),0) \<le> SPECT
    (emb (\<lambda>b. fst b = map Some (bucket fst f n A)) (lift_acost ((m+1) *m Kpub_bucket)))"
    using L m(1) by (simp add: sum_list_triv)
  show ?thesis unfolding wpub_bucket_loop_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF R])
     apply (simp only: split_beta)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemma wpub_bucket_open:
  fixes base :: "('a::mag list option list,ecost) nrest"
  assumes N: "base \<le> SPECT (emb (\<lambda>r. r = map Some (replicate n [])) (lift_acost ((2 * n+2) *m Kpub_bucket)))"
    and m: "m = length A" "m < max_snat LENGTH('l::len2)" "2 * m+1 < max_snat LENGTH('l)"
    and V: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n"
  shows "simr (\<lambda>r p. r = map Some p) (2 *m Kpub_bucket) (tbucket fst f n A)
    (doN { b \<leftarrow> base; wpub_bucket_loop TYPE('l) f m A b })"
proof -
  have S: "(doN { b \<leftarrow> base; wpub_bucket_loop TYPE('l) f m A b }) \<le> SPECT
    (emb (\<lambda>r. r = map Some (bucket fst f n A))
      (lift_acost (((2 * n+2)+(m+1)) *m Kpub_bucket)))"
    by (rule spec_bindK[OF N], hypsubst, rule wpub_bucket_loop_spec[OF m V])
  have C: "(2 * n+2)+(m+1) \<le> (n+7 * length A+3) * 2" using m(1) by presburger
  show ?thesis unfolding simr_def tbucket(1) pub_tbucket_time costmult_assoc
    by (rule spec_weaken[OF S costmult_mono_left[OF C]])
qed

lemma wpub_bucket_simr:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and m: "m = length A" "m < max_snat LENGTH('l)" "2 * m+1 < max_snat LENGTH('l)"
    and V: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n"
  shows "simr (\<lambda>r p. r = map Some p) (2 *m Kpub_bucket) (tbucket fst (\<lambda>(_,v,_). v) n A)
    (wpub_bucket TYPE('l) n m A)"
  unfolding wpub_bucket_def
  by (rule wpub_bucket_open[OF wonew_spec[OF n Kpub_bucket_parts(1,3,2)] m V])

lemma wpub_bucket_w_simr:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and m: "m = length A" "m < max_snat LENGTH('l)" "2 * m+1 < max_snat LENGTH('l)"
    and V: "\<And>a. a \<in> set A \<Longrightarrow> fst a < n"
  shows "simr (\<lambda>r p. r = map Some p) (2 *m Kpub_bucket) (tbucket fst (\<lambda>(_,v,z). (v,z)) n A)
    (wpub_bucket_w TYPE('l) n m A)"
  unfolding wpub_bucket_w_def
  by (rule wpub_bucket_open[OF wsrt_alloc_spec[OF n Kpub_bucket_parts(1,3,2)] m V])

lemmas wpub_bucket_llvm =
  llvm_costed_refinement[OF wpub_bucket_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_bucket_simr[unfolded simr_def]]

lemmas wpub_bucket_w_llvm =
  llvm_costed_refinement[OF wpub_bucket_w_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_bucket_w_simr[unfolded simr_def]]



(* Source: FrontWork/Public_CID.thy *)
section \<open>Reachability compaction: dense vertex ids\<close>


definition wpub_cid_at :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list,ecost) nrest" where
  "wpub_cid_at ns i c = doN { v \<leftarrow> mop_dnth ns i; mop_array_upd c v i }"

definition wpub_cid :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat list,ecost) nrest" where
  "wpub_cid TY n ns = doN {
     k \<leftarrow> mop_dlen ns;
     c \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     c \<leftarrow> wfor TY 0 k (wpub_cid_at ns) c;
     RETURN (k,c) }"

sepref_register "wpub_cid TYPE('l::len2)"

sepref_def wpub_cid_impl is "uncurry (PR_CONST (wpub_cid TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a cpnat_assn TYPE('l)"
  unfolding PR_CONST_def wpub_cid_def wpub_cid_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_cid :: "(char list,nat) acost" where
  "Kpub_cid = Kix + cost'_narray_new 1"

lemma wfR2_Kpub_cid: "wfR2 Kpub_cid"
  by (simp add: Kpub_cid_def wfR2_Kix)

lemma wpub_cid_at_spec:
  assumes "i < length ns" "ns ! i < length c"
  shows "wpub_cid_at ns i c \<le> SPECT (emb (\<lambda>r. r = c[ns ! i := i]) (lift_acost blk_ix))"
  unfolding wpub_cid_at_def blk_ix_def
  by (rule spec_bind[OF Radix_W.dnth_spec[OF assms(1)]]) (use assms(2) in \<open>simp add: array_upd_spec\<close>)

lemma wpub_tfold_const:
  "ttime (tfold (\<lambda>x st. step (t::nat) (f x st)) xs s) = t * length xs + 1"
  by (induction xs arbitrary: s) (simp_all add: add_ac)

lemma wpub_tcid_time:
  "ttime (tcid n ns) = (n + 1) + (3 * length ns + 1)"
  unfolding tcid_def by (simp only: tick_simps wpub_tfold_const length_upt diff_zero)

lemma wpub_cid_simr:
  assumes V: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and k: "length ns < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>r p. r = (length ns,p)) Kpub_cid (tcid n ns) (wpub_cid TYPE('l) n ns)"
proof -
  let ?k = "length ns"
  let ?base = "replicate n (0::nat)"
  let ?F = "\<lambda>i (a::nat list). a[ns ! i := i]"
  let ?I = "\<lambda>i c. c = fold ?F [0..<i] ?base"
  let ?K = Kpub_cid
  have E: "for_exit_cost \<le> ?K" and S: "blk_ix + for_it_cost \<le> ?K"
    unfolding Kpub_cid_def Kix_def
    by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have L: "wfor TYPE('l) 0 ?k (wpub_cid_at ns) ?base \<le> SPECT (emb (?I ?k)
    (lift_acost ((sum_list (map (\<lambda>_. 1::nat) [0..<?k]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le k, where I="?I" and C="\<lambda>_. blk_ix"])
    show "?I 0 ?base" by simp
    show "wfR2 blk_ix" by (simp add: blk_ix_def)
    show "for_exit_cost \<le> ?K" by (rule E)
    show "blk_ix + for_it_cost \<le> 1 *m ?K" using S by (simp only: costmult_one)
  next
    fix i c assume i: "i < ?k" and I: "?I i c"
    have l: "length (fold ?F js a) = length (a::nat list)" for js a
      by (induction js arbitrary: a) simp_all
    have v: "ns ! i < length c" using V[OF nth_mem[OF i]] I by (simp add: l)
    show "wpub_cid_at ns i c \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_ix))"
      using wpub_cid_at_spec[OF i v] I by simp
  qed
  have Ln: "wfor TYPE('l) 0 ?k (wpub_cid_at ns) ?base \<le> SPECT
    (emb (\<lambda>r. r = tval (tcid n ns)) (lift_acost ((?k+1) *m ?K)))"
    using L by (simp add: tcid(1) sum_list_triv)
  have N: "mop_array_new (snat_assn' TYPE('l)) (0::nat) n \<le> SPECT
    (emb (\<lambda>x. x = ?base) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K]) (simp add: Kpub_cid_def acost_le_add_left)
  have X: "wpub_cid TYPE('l) n ns \<le> SPECT (emb (\<lambda>x. x = (?k,tval (tcid n ns)))
    (lift_acost ((0 + ((n+1) + ((?k+1) + 0))) *m ?K)))"
    unfolding wpub_cid_def
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    apply (rule spec_bindK[OF N], hypsubst)
    apply (rule spec_bindK[OF Ln], hypsubst)
    by (rule spec_retK) simp
  show ?thesis unfolding simr_def
    by (rule spec_moreK[OF X]) (simp add: wpub_tcid_time)
qed

lemmas wpub_cid_llvm =
  llvm_costed_refinement[OF wpub_cid_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_cid_simr[unfolded simr_def]]



(* Source: FrontWork/Public_Compact.thy *)
section \<open>Stable weighted compaction of reachable vertices\<close>


text \<open>The compact records grow by append. A per-row epoch and a dense
  position array let a repeated head overwrite its one existing record. The
  original weighted rows are extracted only for a read and restored to the
  same slots; the caller can dispose of the entire table separately.\<close>

type_synonym wpc_state = "arc list \<times> nat list \<times> nat list"
type_synonym wpc_rows = "(nat \<times> int) list option list"

abbreviation "wpc_state_assn TY \<equiv> medge_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpnat_assn TY"
abbreviation "wpc_rows_assn TY \<equiv> eoarray_assn (darc_assn TY)"

definition wpc_edge :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> int)
    \<Rightarrow> wpc_state \<Rightarrow> (wpc_state,ecost) nrest" where
  "wpc_edge TY i e cid p st = (case (p,st) of ((v,z),acc,sp,po) \<Rightarrow> doN {
    j \<leftarrow> mop_array_nth cid v;
    ep \<leftarrow> mop_array_nth sp v;
    old \<leftarrow> SPECc2 ''icmp_eq'' (=) ep e;
    MIf old
      (doN {
         pos \<leftarrow> mop_array_nth po v;
         (_,_,w) \<leftarrow> mop_dnth acc pos;
         better \<leftarrow> SPECc2 ''icmp_slt'' (<) z w;
         w \<leftarrow> MIf better (RETURN z) (RETURN w);
         acc \<leftarrow> mop_dset acc pos (i,j,w);
         RETURN (acc,sp,po) })
      (doN {
         lp \<leftarrow> mop_dlen acc;
         sp \<leftarrow> mop_array_upd sp v e;
         po \<leftarrow> mop_array_upd po v lp;
         ASSERT (length acc + length acc + 1 < max_snat LENGTH('l));
         acc \<leftarrow> mop_dpush acc (i,j,z);
         RETURN (acc,sp,po) }) })"

definition wpc_edge_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> int) list
    \<Rightarrow> nat \<Rightarrow> wpc_state \<Rightarrow> (wpc_state,ecost) nrest" where
  "wpc_edge_at TY i e cid row j st = doN { p \<leftarrow> mop_dnth row j; wpc_edge TY i e cid p st }"

definition wpc_row_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    wpc_rows \<times> wpc_state \<Rightarrow> (wpc_rows \<times> wpc_state,ecost) nrest" where
  "wpc_row_at TY ns cid i state = (case state of (adj,st) \<Rightarrow> doN {
    u \<leftarrow> mop_dnth ns i;
    (row,adj) \<leftarrow> mop_oarray_extract adj u;
    sz \<leftarrow> mop_dlen row;
    ASSERT (i + 1 < max_snat LENGTH('l));
    e \<leftarrow> SPECc2 ''add'' (+) i 1;
    st \<leftarrow> wfor TY 0 sz (wpc_edge_at TY i e cid row) st;
    adj \<leftarrow> mop_oarray_upd adj u row;
    RETURN (adj,st) })"

definition wpub_compact :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> wpc_rows
    \<Rightarrow> (wpc_rows \<times> nat \<times> arc list,ecost) nrest" where
  "wpub_compact TY n ns cid adj = doN {
    k \<leftarrow> mop_dlen ns;
    sp \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
    po \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
    acc \<leftarrow> mop_dempty (wpub_arc_assn TY) TY;
    (adj,acc,sp,po) \<leftarrow> wfor TY 0 k (wpc_row_at TY ns cid) (adj,acc,sp,po);
    _ \<leftarrow> mop_free sp;
    _ \<leftarrow> mop_free po;
    m \<leftarrow> mop_dlen acc;
    RETURN (adj,m,acc) }"

lemmas [sepref_fr_rules] = dset_hfref[OF is_init_medge]

sepref_register "wpc_edge TYPE('l::len2)" "wpc_edge_at TYPE('l::len2)" "wpc_row_at TYPE('l::len2)"
  "wpub_compact TYPE('l::len2)"

sepref_def wpc_edge_impl is "uncurry4 (PR_CONST (wpc_edge TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l))\<^sup>k *\<^sub>a (wpc_state_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wpc_state_assn TYPE('l)"
  unfolding PR_CONST_def wpc_edge_def by sepref

sepref_def wpc_edge_at_impl is "uncurry5 (PR_CONST (wpc_edge_at TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (darc_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpc_state_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wpc_state_assn TYPE('l)"
  unfolding PR_CONST_def wpc_edge_at_def by sepref

sepref_def wpc_row_at_impl is "uncurry3 (PR_CONST (wpc_row_at TYPE('l::len2)))"
  :: "(vs_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wpc_rows_assn TYPE('l) \<times>\<^sub>a wpc_state_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wpc_rows_assn TYPE('l) \<times>\<^sub>a wpc_state_assn TYPE('l)"
  unfolding PR_CONST_def wpc_row_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_compact_impl is "uncurry3 (PR_CONST (wpub_compact TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (wpc_rows_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wpc_rows_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a medge_assn TYPE('l)"
  unfolding PR_CONST_def wpub_compact_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref



(* Source: FrontWork/Public_Compact_Model.thy *)


definition wpc_row_inv :: "nat \<Rightarrow> nat \<Rightarrow> wpc_state \<Rightarrow> bool" where
  "wpc_row_inv n i st \<longleftrightarrow> (case st of (acc,sp,po) \<Rightarrow>
    length sp = n \<and> length po = n \<and>
    (\<forall>v<n. sp ! v \<le> Suc i \<and> (sp ! v = Suc i \<longrightarrow> po ! v < length acc)))"

lemma wpc_row_init:
  assumes "length sp = n" "length po = n" "\<forall>v<n. sp ! v \<le> i"
  shows "wpc_row_inv n i (acc,sp,po)"
  unfolding wpc_row_inv_def prod.case using assms by fastforce

lemma wpc_row_step:
  assumes I: "wpc_row_inv n i st" and v: "fst p < n"
  shows "wpc_row_inv n i (cstep i cid p st)"
    "length (fst st) \<le> length (fst (cstep i cid p st))"
    "length (fst (cstep i cid p st)) \<le> Suc (length (fst st))"
proof -
  obtain acc sp po where S: "st = (acc,sp,po)" by (cases st rule: prod_cases3)
  obtain u z where P: "p = (u,z)" by (cases p)
  have A: "u < length sp" "u < length po" using I v by (simp_all add: S P wpc_row_inv_def)
  have upd: "wpc_row_inv n i (acc @ [(i,cid ! u,z)], sp[u := Suc i], po[u := length acc])"
    using I A by (auto simp: S wpc_row_inv_def nth_list_update)
  show "wpc_row_inv n i (cstep i cid p st)"
    using I upd by (simp add: S P wpc_row_inv_def)
  show "length (fst st) \<le> length (fst (cstep i cid p st))"
    "length (fst (cstep i cid p st)) \<le> Suc (length (fst st))"
    by (simp_all add: S P)
qed

lemma wpc_row_fold:
  assumes I: "wpc_row_inv n i st" and V: "\<And>p. p \<in> set ps \<Longrightarrow> fst p < n"
  shows "wpc_row_inv n i (fold (cstep i cid) ps st)"
    "length (fst (fold (cstep i cid) ps st)) \<le> length (fst st) + length ps"
proof -
  have "wpc_row_inv n i (fold (cstep i cid) ps st) \<and>
      length (fst (fold (cstep i cid) ps st)) \<le> length (fst st) + length ps"
    using I V
  proof (induction ps arbitrary: st)
    case Nil
    then show ?case by simp
  next
    case (Cons p ps)
    have v: "fst p < n" using Cons.prems(2) by simp
    note S = wpc_row_step[OF Cons.prems(1) v, of cid]
    have IH: "wpc_row_inv n i (fold (cstep i cid) ps (cstep i cid p st)) \<and>
      length (fst (fold (cstep i cid) ps (cstep i cid p st))) \<le> length (fst (cstep i cid p st)) + length ps"
      by (rule Cons.IH[OF S(1)]) (simp add: Cons.prems(2))
    then show ?case using S(3) by simp
  qed
  then show "wpc_row_inv n i (fold (cstep i cid) ps st)"
    "length (fst (fold (cstep i cid) ps st)) \<le> length (fst st) + length ps" by auto
qed

lemma wpc_tcompact_time:
  "ttime (tcompact n ns cid adjw) =
    2 * n + 3 + sum_list (map (\<lambda>i. 9 * length (adjw ! (ns ! i)) + 3) [0..<length ns])"
proof -
  have A: "ttime (tfold (\<lambda>i st. do { ps \<leftarrow> step 2 (adjw ! (ns ! i));
      tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st }) js st)
      = sum_list (map (\<lambda>i. 9 * length (adjw ! (ns ! i)) + 3) js) + 1" for js st
    by (induction js arbitrary: st) (simp_all add: wpub_tfold_const add_ac)
  show ?thesis unfolding tcompact_def using A by simp
qed



(* Source: FrontWork/Public_Compact_Edge.thy *)


definition Kpc :: "(char list,nat) acost" where
  "Kpc = mop_array_nth_cost + (mop_array_upd_cost + (dpush_acost +
    (cost ''icmp_eq'' 1 + (cost ''icmp_slt'' 1 + (cost ''if'' 1 + (cost ''add'' 1 +
    (cost'_narray_new 1 + (cost'_narray_new 0 + (for_it_cost + for_exit_cost)))))))))"

lemma Kpc_parts:
  "mop_array_nth_cost \<le> Kpc" "mop_array_upd_cost \<le> Kpc" "dpush_acost \<le> Kpc"
  "cost ''icmp_eq'' 1 \<le> Kpc" "cost ''icmp_slt'' 1 \<le> Kpc" "cost ''if'' 1 \<le> Kpc" "cost ''add'' 1 \<le> Kpc"
  "cost'_narray_new 1 \<le> Kpc" "cost'_narray_new 0 \<le> Kpc" "for_it_cost \<le> Kpc" "for_exit_cost \<le> Kpc"
  unfolding Kpc_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpc:
  "wfR2 Kpc"
  unfolding Kpc_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wpc_iter_K: "a *m Kpc + for_it_cost \<le> (a+1) *m Kpc"
  unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl Kpc_parts(10)])

lemma wpc_nth_K:
  "j < length A \<Longrightarrow> mop_array_nth A j \<le> SPECT
    (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kpc)))"
  by (rule spec_oneK[OF wix_array_nth_spec Kpc_parts(1)])

lemma wpc_dnth_K:
  "j < length A \<Longrightarrow> mop_dnth A j \<le> SPECT
    (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kpc)))"
  by (rule spec_oneK[OF Radix_W.dnth_spec Kpc_parts(1)])

lemma wpc_set_K:
  "j < length A \<Longrightarrow> mop_array_upd A j x \<le> SPECT
    (emb (\<lambda>r. r = A[j := x]) (lift_acost (1 *m Kpc)))"
  by (rule spec_oneK[OF array_upd_spec Kpc_parts(2)])

lemma wpc_dset_K:
  "j < length A \<Longrightarrow> mop_dset A j x \<le> SPECT
    (emb (\<lambda>r. r = A[j := x]) (lift_acost (1 *m Kpc)))"
  unfolding mop_dset_def
  by (erule spec_assertK) (rule spec_oneK[OF order_refl Kpc_parts(2)])

lemma wpc_push_K:
  "mop_dpush A x \<le> SPECT (emb (\<lambda>r. r = A @ [x]) (lift_acost (1 *m Kpc)))"
  by (rule spec_oneK[OF _ Kpc_parts(3)]) (simp add: mop_dpush_def)

lemma wpc_min_K:
  "(doN { b \<leftarrow> SPECc2 ''icmp_slt'' (<) (z::int) w; MIf b (RETURN z) (RETURN w) }) \<le> SPECT
    (emb (\<lambda>r. r = min z w) (lift_acost ((1+(0+1)) *m Kpc)))"
  apply (rule spec_bindK[OF specc2_K[OF Kpc_parts(5)]], hypsubst)
  apply (rule mif_K[OF _ _ Kpc_parts(6)])
  by (rule spec_retK[where n=0]; simp add: min_def)+

lemma wpc_edge_spec:
  assumes I: "wpc_row_inv n i (acc,sp,po)" and v: "v < n" and C: "length cid = n"
    and W: "length acc + length acc + 1 < max_snat LENGTH('l::len2)"
  shows "wpc_edge TYPE('l) i (Suc i) cid (v,z) (acc,sp,po) \<le> SPECT
    (emb (\<lambda>r. r = cstep i cid (v,z) (acc,sp,po)) (lift_acost (9 *m Kpc)))"
proof -
  let ?e = "sp ! v = Suc i"
  let ?P = "\<lambda>r. r = cstep i cid (v,z) (acc,sp,po)"
  let ?old = "doN { pos \<leftarrow> mop_array_nth po v; (_,_,w) \<leftarrow> mop_dnth acc pos;
    better \<leftarrow> SPECc2 ''icmp_slt'' (<) z w; w \<leftarrow> MIf better (RETURN z) (RETURN w);
    acc \<leftarrow> mop_dset acc pos (i,cid ! v,w); RETURN (acc,sp,po) }"
  let ?new = "doN { lp \<leftarrow> mop_dlen acc; sp \<leftarrow> mop_array_upd sp v (Suc i);
    po \<leftarrow> mop_array_upd po v lp; ASSERT (length acc + length acc + 1 < max_snat LENGTH('l));
    acc \<leftarrow> mop_dpush acc (i,cid ! v,z); RETURN (acc,sp,po) }"
  have b: "v < length cid" "v < length sp" "v < length po"
    using v C I by (simp_all add: wpc_row_inv_def)
  have old: "?old \<le> SPECT (emb ?P (lift_acost (5 *m Kpc)))" if e: ?e
  proof -
    have pos: "po ! v < length acc" using I v e by (simp add: wpc_row_inv_def)
    obtain a b w where E: "acc ! (po ! v) = (a,b,w)" by (cases "acc ! (po ! v)" rule: prod_cases3)
    have B: "(doN { w' \<leftarrow> (doN { better \<leftarrow> SPECc2 ''icmp_slt'' (<) z w;
           MIf better (RETURN z) (RETURN w) }); acc' \<leftarrow> mop_dset acc (po ! v) (i,cid ! v,w');
           RETURN (acc',sp,po) }) \<le> SPECT (emb ?P (lift_acost (((1+(0+1))+(1+0)) *m Kpc)))"
      apply (rule spec_bindK[OF wpc_min_K], hypsubst)
      apply (rule spec_bindK[OF wpc_dset_K[OF pos]], hypsubst)
      by (rule spec_retK[where n=0]) (simp add: e E)
    have A: "?old \<le> SPECT (emb ?P (lift_acost ((1+(1+((1+(0+1))+(1+0)))) *m Kpc)))"
      apply (rule spec_bindK[OF wpc_nth_K[OF b(3)]], hypsubst)
      apply (rule spec_bindK[OF wpc_dnth_K[OF pos]], hypsubst)
      unfolding E prod.case
      by (rule B[unfolded nres_acost_bind_assoc])
    have E5: "(1+(1+((1+(0+1))+(1+0)))) = (5::nat)" by simp
    show ?thesis by (rule A[unfolded E5])
  qed
  have new: "?new \<le> SPECT (emb ?P (lift_acost (5 *m Kpc)))" if e: "\<not> ?e"
  proof (rule spec_moreK)
    show "?new \<le> SPECT (emb ?P (lift_acost ((0+(1+(1+(1+0)))) *m Kpc)))"
      apply (rule spec_bindK[OF dlen_K], hypsubst)
      apply (rule spec_bindK[OF wpc_set_K[OF b(2)]], hypsubst)
      apply (rule spec_bindK[OF wpc_set_K[OF b(3)]], hypsubst)
      apply (rule spec_assertK[OF W])
      apply (rule spec_bindK[OF wpc_push_K], hypsubst)
      by (rule spec_retK[where n=0]) (simp add: e)
  qed simp
  have M: "MIf ?e ?old ?new \<le> SPECT (emb ?P (lift_acost ((5+1) *m Kpc)))"
    by (rule mif_K[OF old new Kpc_parts(6)])
  have F: "wpc_edge TYPE('l) i (Suc i) cid (v,z) (acc,sp,po) \<le>
     SPECT (emb ?P (lift_acost ((1+(1+(1+(5+1)))) *m Kpc)))"
    unfolding wpc_edge_def prod.case
    apply (rule spec_bindK[OF wpc_nth_K[OF b(1)]], hypsubst)
    apply (rule spec_bindK[OF wpc_nth_K[OF b(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpc_parts(4)]], hypsubst)
    by (rule M)
  have E9: "(1+(1+(1+(5+1)))) = (9::nat)" by simp
  show ?thesis by (rule F[unfolded E9])
qed



(* Source: FrontWork/Public_Compact_Row.thy *)


lemma wpc_edge_at_spec:
  assumes j: "j < length row" and I: "wpc_row_inv n i st" and v: "fst (row ! j) < n"
    and C: "length cid = n" and W: "length (fst st) + length (fst st) + 1 < max_snat LENGTH('l::len2)"
  shows "wpc_edge_at TYPE('l) i (Suc i) cid row j st \<le> SPECT
    (emb (\<lambda>r. r = cstep i cid (row ! j) st) (lift_acost (10 *m Kpc)))"
proof -
  obtain x z where p: "row ! j = (x,z)" by (cases "row ! j")
  obtain acc sp po where S: "st = (acc,sp,po)" by (cases st rule: prod_cases3)
  have w: "length acc + length acc + 1 < max_snat LENGTH('l)" using W unfolding S by simp
  have x: "x < n" using v unfolding p by simp
  have "wpc_edge_at TYPE('l) i (Suc i) cid row j st \<le> SPECT
    (emb (\<lambda>r. r = cstep i cid (row ! j) st) (lift_acost ((1+9) *m Kpc)))"
    unfolding wpc_edge_at_def
    apply (rule spec_bindK[OF wpc_dnth_K[OF j]], hypsubst)
    unfolding p S by (rule wpc_edge_spec[OF I[unfolded S] x C w])
  thus ?thesis by simp
qed

lemma wpc_row_loop:
  assumes I: "wpc_row_inv n i st" and V: "\<And>p. p \<in> set row \<Longrightarrow> fst p < n"
    and C: "length cid = n" and W: "2 * (length (fst st) + length row) + 1 < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 (length row) (wpc_edge_at TYPE('l) i (Suc i) cid row) st \<le> SPECT
    (emb (\<lambda>r. r = fold (cstep i cid) row st) (lift_acost ((11*length row+1) *m Kpc)))"
proof -
  let ?b = "length row"
  let ?F = "\<lambda>j. fold (cstep i cid) (take j row) st"
  let ?I = "\<lambda>j x. x = ?F j"
  have bl: "?b \<le> length (fst st) + ?b" by simp
  have bb: "length (fst st) + ?b \<le> 2 * (length (fst st) + ?b) + 1" by simp
  have b: "?b < max_snat LENGTH('l)" by (rule le_less_trans[OF le_trans[OF bl bb] W])
  have L: "wfor TYPE('l) 0 ?b (wpc_edge_at TYPE('l) i (Suc i) cid row) st \<le> SPECT
    (emb (?I ?b) (lift_acost ((sum_list (map (\<lambda>_. 11::nat) [0..<?b]) + 1) *m Kpc)))"
  proof (rule wfor_nrule[OF zero_le b, where I="?I" and C="\<lambda>_. 10 *m Kpc"])
    show "?I 0 st" by simp
    show "wfR2 (10 *m Kpc)" by (rule wfR2_costmult[OF wfR2_Kpc])
    show "for_exit_cost \<le> Kpc" by (rule Kpc_parts(11))
    show "10 *m Kpc + for_it_cost \<le> 11 *m Kpc" using wpc_iter_K[of "10::nat"] by simp
  next
    fix j x assume j: "0 \<le> j" "j < ?b" and x: "?I j x"
    have V': "fst p < n" if "p \<in> set (take j row)" for p
      by (rule V[OF subsetD[OF set_take_subset that]])
    note S = wpc_row_fold[where ps="take j row" and cid=cid, OF I V']
    have lx: "length (fst x) \<le> length (fst st) + length (take j row)" using S(2)[folded x] .
    have take: "length (take j row) \<le> length row" by simp
    have lxx: "length (fst x) \<le> length (fst st) + length row"
      by (rule le_trans[OF lx add_left_mono[OF take]])
    have d: "length (fst x)+length (fst x)+1 \<le>
        (length (fst st)+length row)+(length (fst st)+length row)+1"
      using add_le_mono[OF lxx lxx] by simp
    have W': "length (fst x)+length (fst x)+1 < max_snat LENGTH('l)"
      by (rule le_less_trans[OF d]) (use W in \<open>simp add: mult_2\<close>)
    have R: "?F (Suc j) = cstep i cid (row ! j) x"
      unfolding take_Suc_conv_app_nth[OF j(2)] using x by simp
    show "wpc_edge_at TYPE('l) i (Suc i) cid row j x \<le> SPECT (emb (?I (Suc j)) (lift_acost (10 *m Kpc)))"
      unfolding R by (rule wpc_edge_at_spec[OF j(2) S(1)[folded x] V[OF nth_mem[OF j(2)]] C W'])
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute)
qed

lemma wpc_row_at_spec:
  assumes i: "i < length ns" "i+1 < max_snat LENGTH('l::len2)" and u: "ns ! i < length adj"
    and I: "wpc_row_inv n i st" and V: "\<And>p. p \<in> set (adj ! (ns ! i)) \<Longrightarrow> fst p < n"
    and C: "length cid = n"
    and W: "2 * (length (fst st) + length (adj ! (ns ! i))) + 1 < max_snat LENGTH('l)"
  shows "wpc_row_at TYPE('l) ns cid i (map Some adj,st) \<le> SPECT
    (emb (\<lambda>r. r = (map Some adj,fold (cstep i cid) (adj ! (ns ! i)) st))
      (lift_acost ((11 * length (adj ! (ns ! i)) + 5) *m Kpc)))"
proof -
  let ?u = "ns ! i"
  let ?A = "map Some adj"
  let ?row = "adj ! ?u"
  let ?D = "?A[?u := None]"
  let ?P = "\<lambda>r. r = (?A,fold (cstep i cid) ?row st)"
  let ?count = "11 * length ?row + 1"
  have b: "?u < length ?A" "?A ! ?u \<noteq> None" using u by simp_all
  have d: "?u < length ?D" "?D ! ?u = None" using u by simp_all
  have E: "the (?A ! ?u) = ?row" using u by simp
  have ie: "i+1 = Suc i" by simp
  have E': "?D[?u := Some ?row] = ?A" by (rule some_back[OF u])
  have L: "wfor TYPE('l) 0 (length ?row) (wpc_edge_at TYPE('l) i (Suc i) cid ?row) st \<le> SPECT
    (emb (\<lambda>r. r = fold (cstep i cid) ?row st) (lift_acost (?count *m Kpc)))"
    by (rule wpc_row_loop[OF I _ C W]) (erule V)
  have A: "wpc_row_at TYPE('l) ns cid i (?A,st) \<le> SPECT
    (emb ?P (lift_acost ((1+(1+(0+(1+(?count+(1+0)))))) *m Kpc)))"
    unfolding wpc_row_at_def prod.case
    apply (rule spec_bindK[OF wpc_dnth_K[OF i(1)]], hypsubst)
    apply (rule spec_bindK[OF extract_K[OF b Kpc_parts(1)]], hypsubst)
    apply (simp only: E prod.case)
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    apply (rule spec_assertK[OF i(2)])
    apply (rule spec_bindK[OF specc2_K[OF Kpc_parts(7)]], hypsubst)
    apply (simp only: ie)
    apply (rule spec_bindK[OF L], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF d Kpc_parts(2)]], hypsubst)
    by (rule spec_retK[where n=0]) (simp only: E')
  have N: "1+(1+(0+(1+(?count+(1+0))))) = (11 * length ?row + 5)" by simp
  show ?thesis by (rule A[unfolded N])
qed



(* Source: FrontWork/Public_Compact_Spec.thy *)


text \<open>Lengths, stamp validity, and the exact logical prefix suffice for
  the machine loop. Only the selected rows are traversed by compaction.\<close>

lemma wpc_full_loop:
  assumes U: "\<And>u. u \<in> set ns \<Longrightarrow> u < length adj"
    and V: "\<And>i p. i < length ns \<Longrightarrow> p \<in> set (adj ! (ns ! i)) \<Longrightarrow> fst p < n"
    and C: "length cid = n" and k: "length ns < max_snat LENGTH('l::len2)"
    and W: "2 * sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) + 1 < max_snat LENGTH('l)"
  shows "wfor TYPE('l) 0 (length ns) (wpc_row_at TYPE('l) ns cid)
    (map Some adj,[],replicate n 0,replicate n 0) \<le> SPECT
    (emb (\<lambda>r. r = (map Some adj,compact_fold n ns cid adj))
      (lift_acost ((sum_list (map (\<lambda>i. 11 * length (adj ! (ns ! i)) + 6) [0..<length ns]) + 1) *m Kpc)))"
proof -
  let ?m = "length ns"
  let ?A = "map Some adj"
  let ?sz = "\<lambda>i. length (adj ! (ns ! i))"
  let ?B = "\<lambda>i. sum_list (map ?sz [0..<i])"
  let ?F = "\<lambda>i st. fold (cstep i cid) (adj ! (ns ! i)) st"
  let ?s0 = "([] :: arc list,replicate n (0::nat),replicate n (0::nat))"
  let ?G = "\<lambda>i. fold ?F [0..<i] ?s0"
  let ?P = "\<lambda>i x. \<exists>acc sp po. x = (?A,(acc,sp,po)) \<and> (acc,sp,po) = ?G i \<and>
    length acc \<le> ?B i \<and> length sp = n \<and> length po = n \<and> (\<forall>v<n. sp ! v \<le> i)"
  have S: "wfor TYPE('l) 0 ?m (wpc_row_at TYPE('l) ns cid) (?A,?s0) \<le> SPECT
     (emb (?P ?m) (lift_acost ((sum_list (map (\<lambda>i. 11 * ?sz i + 6) [0..<?m]) + 1) *m Kpc)))"
  proof (rule wfor_nrule[OF zero_le k, where I="?P" and C="\<lambda>i. (11 * ?sz i + 5) *m Kpc"])
    show "?P 0 (?A,?s0)" by auto
    show "\<And>i. wfR2 ((11 * ?sz i + 5) *m Kpc)" by (rule wfR2_costmult[OF wfR2_Kpc])
    show "for_exit_cost \<le> Kpc" by (rule Kpc_parts(11))
    show "(11 * ?sz j + 5) *m Kpc + for_it_cost \<le> (11 * ?sz j + 6) *m Kpc" for j
    proof -
      have eq: "(11 * ?sz j + 5) + 1 = 11 * ?sz j + 6" by simp
      show ?thesis by (rule wpc_iter_K[of "11 * ?sz j + 5", unfolded eq])
    qed
  next
    fix i x assume i: "0 \<le> i" "i < ?m" and I: "?P i x"
    obtain acc sp po where p: "x = (?A,(acc,sp,po))" "(acc,sp,po) = ?G i"
      "length acc \<le> ?B i" "length sp = n" "length po = n" "\<forall>v<n. sp ! v \<le> i" using I by blast
    have u: "ns ! i < length adj" using U nth_mem[OF i(2)] by blast
    have im: "i+1 < max_snat LENGTH('l)" using i k by linarith
    have E: "[0..<Suc i] = [0..<i] @ [i]" by simp
    have B: "?B (Suc i) = ?B i + ?sz i" by (simp only: E map_append sum_list_append list.map sum_list.Cons sum_list.Nil add_0)
    have t: "take (Suc i) [0..<?m] = [0..<Suc i]"
      using i(2) by (intro nth_equalityI) simp_all
    have wt: "?B (Suc i) \<le> ?B ?m" using sum_take_le[of ?sz "Suc i" "[0..<?m]"] unfolding t .
    have a: "length acc + ?sz i \<le> ?B (Suc i)" unfolding B by (rule add_right_mono[OF p(3)])
    have z: "2 * (length acc + ?sz i) + 1 \<le> 2 * ?B ?m + 1"
      by (rule add_right_mono[OF mult_le_mono2[OF le_trans[OF a wt]]])
    have w: "2 * (length (fst (acc,sp,po)) + ?sz i) + 1 < max_snat LENGTH('l)"
      using le_less_trans[OF z W] by (simp only: fst_conv)
    have ip: "wpc_row_inv n i (acc,sp,po)" by (rule wpc_row_init[OF p(4-6)])
    have R: "wpc_row_at TYPE('l) ns cid i (?A,acc,sp,po) \<le> SPECT
      (emb (\<lambda>r. r = (?A,?F i (acc,sp,po))) (lift_acost ((11 * ?sz i+5) *m Kpc)))"
      by (rule wpc_row_at_spec[OF i(2) im u ip _ C w]) (erule V[OF i(2)])
    show "wpc_row_at TYPE('l) ns cid i x \<le> SPECT
      (emb (?P (Suc i)) (lift_acost ((11 * ?sz i+5) *m Kpc)))"
    proof (unfold p(1), rule spec_postK[OF R])
      fix r assume r: "r = (?A,?F i (acc,sp,po))"
      obtain acs sps pos where Q: "?F i (acc,sp,po) = (acs,sps,pos)"
        by (cases "?F i (acc,sp,po)" rule: prod_cases3)
      have h: "fst pp < n" if "pp \<in> set (adj ! (ns ! i))" for pp by (rule V[OF i(2) that])
      note F = wpc_row_fold[where ps="adj ! (ns ! i)" and cid=cid, OF ip h]
      have lb: "length acs \<le> ?B (Suc i)" by (rule le_trans[OF F(2)[unfolded Q fst_conv] a])
      show "?P (Suc i) r" unfolding r Q
      proof (intro exI conjI)
        show "(?A,(acs,sps,pos)) = (?A,(acs,sps,pos))" by (rule refl)
        show "(acs,sps,pos) = ?G (Suc i)" unfolding Q[symmetric] E fold_append p(2) by simp
        show "length acs \<le> ?B (Suc i)" by (rule lb)
        show "length sps = n" "length pos = n" "\<forall>v<n. sps ! v \<le> Suc i"
          using F(1) unfolding Q wpc_row_inv_def by auto
      qed
    qed
  qed
  show ?thesis by (rule spec_postK[OF S]) (auto simp: compact_fold_def)
qed


lemma wpub_compact_simr:
  assumes U: "\<And>u. u \<in> set ns \<Longrightarrow> u < length adj"
    and V: "\<And>i p. i < length ns \<Longrightarrow> p \<in> set (adj ! (ns ! i)) \<Longrightarrow> fst p < n"
    and C: "length cid = n" and k: "length ns < max_snat LENGTH('l::len2)"
    and W: "2 * sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) + 1 < max_snat LENGTH('l)"
  shows "simr (\<lambda>r p. r = (map Some adj,length (fst p),fst p)) (2 *m Kpc)
     (tcompact n ns cid adj) (wpub_compact TYPE('l) n ns cid (map Some adj))"
proof -
  let ?P = "\<lambda>r. r = (map Some adj,length (fst (tval (tcompact n ns cid adj))),fst (tval (tcompact n ns cid adj)))"
  let ?A = "map Some adj"
  let ?z = "replicate n (0::nat)"
  let ?sz = "\<lambda>i. length (adj ! (ns ! i))"
  let ?m = "length ns"
  let ?I = "[0..<?m]"
  let ?cost = "sum_list (map (\<lambda>i. 11 * ?sz i + 6) ?I)"
  have N: "mop_array_new (snat_assn' TYPE('l)) (0::nat) n \<le> SPECT
    (emb (\<lambda>x. x = ?z) (lift_acost ((n+1) *m Kpc)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpc_parts(8)]])
  have E: "mop_dempty (wpub_arc_assn TYPE('l)) TYPE('l) \<le> SPECT
    (emb (\<lambda>x. x = []) (lift_acost (1 *m Kpc)))"
    unfolding mop_dempty_def by (rule spec_oneK[OF order_refl Kpc_parts(9)])
  have L: "wfor TYPE('l) 0 ?m (wpc_row_at TYPE('l) ns cid) (?A,[],?z,?z) \<le> SPECT
      (emb (\<lambda>r. r = (?A,compact_fold n ns cid adj)) (lift_acost ((?cost+1) *m Kpc)))"
    by (rule wpc_full_loop[OF _ _ C k W]) (erule U, erule V)
  let ?stfinal = "compact_fold n ns cid adj"
  obtain acc sp po where P: "?stfinal = (acc,sp,po)" by (cases ?stfinal rule: prod_cases3)
  have SS: "wpub_compact TYPE('l) n ns cid ?A \<le> SPECT (emb ?P
    (lift_acost ((0+((n+1)+((n+1)+(1+((?cost+1)+(0+0)))))) *m Kpc)))"
    unfolding wpub_compact_def
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    apply (rule spec_bindK[OF N], hypsubst)
    apply (rule spec_bindK[OF N], hypsubst)
    apply (rule spec_bindK[OF E], hypsubst)
    apply (rule spec_bindK[OF L], hypsubst)
    apply (simp only: P prod.case mop_free_def nres_bind_left_identity)
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    by (rule spec_retK[where n=0]) (simp add: tcompact(1) P)
  have Z: "?cost \<le> sum_list (map (\<lambda>i. 2 * (9 * ?sz i+3)) ?I)"
    by (rule sum_list_mono) simp
  have Z': "sum_list (map (\<lambda>i. 2 * (9 * ?sz i+3)) ?I)
      = 2 * sum_list (map (\<lambda>i. 9 * ?sz i+3) ?I)"
    by (simp only: sum_list_const_mult)
  have ar: "x \<le> 2 * y \<Longrightarrow> 0+((a+1)+((a+1)+(1+((x+1)+(0+0))))) \<le> (2*a+3+y)*2"
    for x y a :: nat by presburger
  have T: "0+((n+1)+((n+1)+(1+((?cost+1)+(0+0))))) \<le> ttime (tcompact n ns cid adj) * 2"
    unfolding wpc_tcompact_time by (rule ar[OF Z[unfolded Z']])
  show ?thesis unfolding simr_def costmult_assoc
    by (rule spec_moreK[OF SS T])
qed

lemmas wpub_compact_llvm =
  llvm_costed_refinement[OF wpub_compact_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_compact_simr[unfolded simr_def]]

ML \<open>
  val checked_compaction = @{thms wpub_cid_simr wpub_cid_llvm wfR2_Kpub_cid wpc_edge_spec wpc_row_loop
    wpub_compact_simr wpub_compact_llvm wfR2_Kpc};
  val _ = if null (Thm_Deps.all_oracles checked_compaction) then
    writeln "Public CID and compaction refinements are oracle-free"
    else error "Oracle dependency in public compaction";
\<close>



(* Source: FrontWork/Public_DFS.thy *)
section \<open>Original-order DFS on the owned public adjacency\<close>


type_synonym wpd_events = "(nat \<times> nat) list"
type_synonym wpd_state = "nat list option list \<times> wpd_events \<times> nat list \<times> nat list \<times> bool list"
type_synonym wpd_output = "nat list option list \<times> nat list \<times> nat list \<times> bool list"

abbreviation "wpd_state_assn TY \<equiv> bk_assn TY \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a vs_assn TY
    \<times>\<^sub>a vs_assn TY \<times>\<^sub>a array_assn bool1_assn"
abbreviation "wpd_output_assn TY \<equiv> bk_assn TY \<times>\<^sub>a vs_assn TY \<times>\<^sub>a vs_assn TY \<times>\<^sub>a array_assn bool1_assn"

definition wpd_push_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
     wpd_events \<Rightarrow> (wpd_events,ecost) nrest" where
  "wpd_push_at TY row r i evs = doN {
      ASSERT (i < r);
      j \<leftarrow> SPECc2 ''sub'' (-) r i;
      ASSERT (1 \<le> j);
      k \<leftarrow> SPECc2 ''sub'' (-) j 1;
      u \<leftarrow> mop_dnth row k;
      ASSERT (length evs + length evs + 1 < max_snat LENGTH('l));
      mop_dpush evs (0,u) }"

definition wpd_push :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> wpd_events \<Rightarrow> (wpd_events,ecost) nrest" where
  "wpd_push TY row evs = doN {
      r \<leftarrow> mop_dlen row;
      wfor TY 0 r (wpd_push_at TY row r) evs }"

definition wpd_open :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wpd_state \<Rightarrow> (wpd_state,ecost) nrest" where
  "wpd_open TY v st = (case st of (adj,evs,seen,ord,mk) \<Rightarrow> doN {
      (row,adj) \<leftarrow> mop_oarray_extract adj v;
      ASSERT (length evs + length evs + 1 < max_snat LENGTH('l));
      evs \<leftarrow> mop_dpush evs (1,v);
      evs \<leftarrow> wpd_push TY row evs;
      adj \<leftarrow> mop_oarray_upd adj v row;
      ASSERT (length seen + length seen + 1 < max_snat LENGTH('l));
      seen \<leftarrow> mop_dpush seen v;
      mk \<leftarrow> mop_array_upd mk v True;
      RETURN (adj,evs,seen,ord,mk) })"

definition wpd_guard :: "wpd_state \<Rightarrow> (bool,ecost) nrest" where
  "wpd_guard st = (case st of (adj,evs,seen,ord,mk) \<Rightarrow> doN {
      k \<leftarrow> mop_dlen evs;
      SPECc2 ''icmp_slt'' (<) 0 k })"

definition wpd_step :: "'l::len2 itself \<Rightarrow> wpd_state \<Rightarrow> (wpd_state,ecost) nrest" where
  "wpd_step TY st = (case st of (adj,evs,seen,ord,mk) \<Rightarrow> doN {
      (tg,v) \<leftarrow> mop_dlast evs;
      evs \<leftarrow> mop_dpop evs;
      finish \<leftarrow> SPECc2 ''icmp_eq'' (=) tg 1;
      MIf finish (doN {
        ASSERT (length ord + length ord + 1 < max_snat LENGTH('l));
        ord \<leftarrow> mop_dpush ord v;
        RETURN (adj,evs,seen,ord,mk) })
      (doN {
        visited \<leftarrow> mop_array_nth mk v;
        MIf visited (RETURN (adj,evs,seen,ord,mk))
          (wpd_open TY v (adj,evs,seen,ord,mk)) }) })"

definition wpd_start :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (wpd_state,ecost) nrest" where
  "wpd_start TY n src adj = doN {
      evs \<leftarrow> mop_dempty (wpair_assn TY) TY;
      seen \<leftarrow> mop_dempty (snat_assn' TY) TY;
      ord \<leftarrow> mop_dempty (snat_assn' TY) TY;
      mk \<leftarrow> mop_array_new bool1_assn False n;
      wpd_open TY src (adj,evs,seen,ord,mk) }"

definition wpub_dfs :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (wpd_output,ecost) nrest" where
  "wpub_dfs TY n src adj = doN {
      st \<leftarrow> wpd_start TY n src adj;
      (adj,evs,seen,ord,mk) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) wpd_guard (wpd_step TY) st;
      wforget evs;
      RETURN (adj,seen,ord,mk) }"

sepref_register "wpd_push_at TYPE('l::len2)" "wpd_push TYPE('l::len2)" "wpd_open TYPE('l::len2)" "wpd_step TYPE('l::len2)"
  "wpd_start TYPE('l::len2)" "wpub_dfs TYPE('l::len2)"

sepref_def wpd_push_at_impl is "uncurry3 (PR_CONST (wpd_push_at TYPE('l::len2)))"
  :: "(vs_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
     (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bkt_assn TYPE('l)"
  unfolding PR_CONST_def wpd_push_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpd_push_impl is "uncurry (PR_CONST (wpd_push TYPE('l::len2)))"
  :: "(vs_assn TYPE('l::len2))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bkt_assn TYPE('l)"
  unfolding PR_CONST_def wpd_push_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpd_open_impl is "uncurry (PR_CONST (wpd_open TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wpd_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpd_state_assn TYPE('l)"
  unfolding PR_CONST_def wpd_open_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpd_step_impl is "PR_CONST (wpd_step TYPE('l::len2))"
  :: "(wpd_state_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a wpd_state_assn TYPE('l)"
  unfolding PR_CONST_def wpd_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpd_start_impl is "uncurry2 (PR_CONST (wpd_start TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpd_state_assn TYPE('l)"
  unfolding PR_CONST_def wpd_start_def by sepref

sepref_def wpub_dfs_impl is "uncurry2 (PR_CONST (wpub_dfs TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpd_output_assn TYPE('l)"
  unfolding PR_CONST_def wpub_dfs_def wpd_guard_def
  apply (annot_snat_const "TYPE('l)")
  by sepref



(* Source: FrontWork/Public_DFS_Model.thy *)
section \<open>DFS order, loop termination, and stack occupancy\<close>


type_synonym pd_state = "dfs_state \<times> bool list"

definition wpd_valid where
  "wpd_valid adj \<longleftrightarrow> (\<forall>v<length adj. \<forall>u\<in>set (adj ! v). u < length adj)"

definition wpd_ok :: "nat list list \<Rightarrow> pd_state \<Rightarrow> bool" where
  "wpd_ok adj s \<longleftrightarrow>
    length (snd s) = length adj \<and> (\<forall>e\<in>set (fst (fst s)). ev_vertex e < length adj)"

definition wpd_left :: "nat list list \<Rightarrow> bool list \<Rightarrow> nat" where
  "wpd_left adj mk = (\<Sum>v\<in>{v. v<length adj \<and> \<not> mk ! v}. length (adj ! v) + 2)"

definition wpd_amount :: "nat list list \<Rightarrow> pd_state \<Rightarrow> nat" where
  "wpd_amount adj s = (case s of ((evs,seen,ord),mk) \<Rightarrow>
     length evs + length seen + length ord + wpd_left adj mk)"

definition wpd_work :: "nat list list \<Rightarrow> pd_state \<Rightarrow> nat" where
  "wpd_work adj s = length (fst (fst s)) + wpd_left adj (snd s)"

definition wpd_grow :: "nat list list \<Rightarrow> nat \<Rightarrow> pd_state \<Rightarrow> pd_state" where
  "wpd_grow adj v s = (case s of ((evs,seen,ord),mk) \<Rightarrow>
     ((map Discover (adj ! v) @ Finish v # evs, v # seen,ord),mk[v:=True]))"

definition wpd_initial :: "nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> pd_state" where
  "wpd_initial adj n src = wpd_grow adj src (([],[],[]),replicate n False)"

lemma wpd_left_remove:
  assumes mk: "length mk = length adj" and v: "v < length adj" "\<not> mk ! v"
  shows "wpd_left adj mk = (length (adj ! v) + 2) + wpd_left adj (mk[v:=True])"
proof -
  let ?U = "{u. u < length adj \<and> \<not> mk ! u}"
  have E: "{u. u < length adj \<and> \<not> (mk[v:=True]) ! u} = ?U - {v}"
    using mk v by (auto simp: nth_list_update)
  show ?thesis unfolding wpd_left_def E
    by (rule sum.remove[OF _ _]) (use v in auto)
qed

lemma wpd_left_sum:
  assumes L: "length mk = length adj"
  shows "wpd_left adj mk \<le> sum_list (map length adj) + 2 * length adj"
proof -
  let ?n = "length adj"
  have "wpd_left adj mk \<le> (\<Sum>v<?n. length (adj ! v) + 2)"
    unfolding wpd_left_def by (rule sum_mono2) auto
  also have "\<dots> = (\<Sum>v<?n. length (adj ! v)) + 2 * ?n"
    by (subst sum.distrib) simp
  also have "(\<Sum>v<?n. length (adj ! v)) + 2 * ?n = sum_list (map length adj) + 2 * ?n"
  proof -
    have "(\<Sum>v\<in>set [0..<?n]. length (adj ! v)) = sum_list (map (\<lambda>v. length (adj ! v)) [0..<?n])"
      by (rule sum_list_distinct_conv_sum_set[symmetric]) simp
    then show ?thesis by (simp add: map_nth_comp lessThan_atLeast0)
  qed
  finally show ?thesis .
qed

lemma wpd_grow_ok:
  assumes V: "wpd_valid adj" and X: "wpd_ok adj s" and v: "v < length adj" "\<not> snd s ! v"
  shows "wpd_ok adj (wpd_grow adj v s)"
    "wpd_amount adj (wpd_grow adj v s) = wpd_amount adj s"
proof -
  obtain es seen ord mk where S: "s = ((es,seen,ord),mk)" by (cases s) (auto split: prod.splits)
  have L: "length mk = length adj" using X by (simp add: S wpd_ok_def)
  have M: "\<not> mk ! v" using v(2) by (simp add: S)
  note R = wpd_left_remove[OF L v(1) M]
  show "wpd_ok adj (wpd_grow adj v s)"
    using V X v(1) unfolding S wpd_valid_def wpd_ok_def wpd_grow_def by auto
  show "wpd_amount adj (wpd_grow adj v s) = wpd_amount adj s"
    unfolding S wpd_grow_def wpd_amount_def prod.case
    using R by (simp add: add_ac)
qed

lemma wpd_initial_ok:
  assumes V: "wpd_valid adj" and n: "n = length adj" and src: "src < n"
  shows "wpd_ok adj (wpd_initial adj n src)"
    "wpd_amount adj (wpd_initial adj n src) \<le> sum_list (map length adj) + 2 * n"
proof -
  let ?s = "(([],[],[]),replicate n False)"
  have I: "wpd_ok adj ?s" unfolding wpd_ok_def n by simp
  have S: "src < length adj" "\<not> snd ?s ! src" using n src by simp_all
  show "wpd_ok adj (wpd_initial adj n src)" unfolding wpd_initial_def by (rule wpd_grow_ok(1)[OF V I S])
  have E: "wpd_amount adj (wpd_initial adj n src) = wpd_amount adj ?s"
    unfolding wpd_initial_def by (rule wpd_grow_ok(2)[OF V I S])
  show "wpd_amount adj (wpd_initial adj n src) \<le> sum_list (map length adj) + 2 * n"
    unfolding E
    using wpd_left_sum[of "replicate n False" adj] n by (simp add: wpd_amount_def)
qed

lemma wpd_step_ok:
  assumes V: "wpd_valid adj" and X: "wpd_ok adj s" and N: "fst (fst s) \<noteq> []"
  shows "wpd_ok adj (rdfs_step adj s)"
    "wpd_amount adj (rdfs_step adj s) \<le> wpd_amount adj s"
    "wpd_work adj (rdfs_step adj s) < wpd_work adj s"
proof -
  obtain es seen ord mk where S: "s = ((es,seen,ord),mk)" by (cases s) (auto split: prod.splits)
  obtain e xs where E: "es = e # xs" using N unfolding S fst_conv by (cases es) auto
  have A: "length mk = length adj" "\<forall>e\<in>set (e # xs). ev_vertex e < length adj"
    using X unfolding S E wpd_ok_def fst_conv snd_conv by blast+
  have P: "wpd_ok adj (rdfs_step adj s) \<and>
    wpd_amount adj (rdfs_step adj s) \<le> wpd_amount adj s \<and>
    wpd_work adj (rdfs_step adj s) < wpd_work adj s"
  proof (cases e)
    case (Finish v)
    then show ?thesis using A unfolding S E
      by (simp add: wpd_ok_def wpd_amount_def wpd_work_def add_ac)
  next
    case (Discover v)
    have v: "v < length adj" using A(2) Discover by simp
    show ?thesis
    proof (cases "mk ! v")
      case True
      then show ?thesis using A unfolding S E Discover
        by (simp add: wpd_ok_def wpd_amount_def wpd_work_def add_ac)
    next
      case False
      note R = wpd_left_remove[OF A(1) v False]
      have H: "\<forall>u\<in>set (adj ! v). u < length adj" using V v by (auto simp: wpd_valid_def)
      show ?thesis using A H v False R unfolding S E Discover
        by (auto simp: wpd_ok_def wpd_amount_def wpd_work_def add_ac)
    qed
  qed
  then show "wpd_ok adj (rdfs_step adj s)" "wpd_amount adj (rdfs_step adj s) \<le> wpd_amount adj s"
    "wpd_work adj (rdfs_step adj s) < wpd_work adj s" by blast+
qed

lemma wpd_runs:
  assumes V: "wpd_valid adj" and X: "wpd_ok adj s"
  shows "while_option (\<lambda>s. fst (fst s) \<noteq> []) (rdfs_step adj) s \<noteq> None"
  using measure_while_option_Some[where P="wpd_ok adj" and f="wpd_work adj" and s=s
      and b="\<lambda>s. fst (fst s) \<noteq> []" and c="rdfs_step adj"]
    X wpd_step_ok[OF V]
  by blast

lemma wpd_tdfs_counted:
  "tdfs adj n src = do {
      t \<leftarrow> step (2 * length (adj ! src) + n + 6) (wpd_initial adj n src);
      twhile 2 (\<lambda>s. fst (fst s) \<noteq> []) (tdfs_step adj) t }"
proof -
  have F: "tdfs_step adj = (\<lambda>s. step (rdfs_cost adj s) (rdfs_step adj s))"
    by (rule ext, rule tdfs_step)
  show ?thesis unfolding tdfs_def wpd_initial_def wpd_grow_def prod.case F by simp
qed



(* Source: FrontWork/Public_DFS_Cost.thy *)


definition Kpd0 :: "(char list,nat) acost" where
  "Kpd0 = (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1) +
    (cost ''icmp_eq'' 1 + (cost ''if'' 1 + (cost ''sub'' 1 + ((cost ''sub'' 1 + mop_array_nth_cost) +
    (mop_array_nth_cost + (mop_array_upd_cost + (dpush_acost + (cost'_narray_new 0 +
    (cost'_narray_new 1 + (for_it_cost + for_exit_cost))))))))))"

lemma Kpd0_parts:
  "cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> Kpd0"
  "cost ''icmp_eq'' 1 \<le> Kpd0" "cost ''if'' 1 \<le> Kpd0" "cost ''sub'' 1 \<le> Kpd0"
  "cost ''sub'' 1 + mop_array_nth_cost \<le> Kpd0" "mop_array_nth_cost \<le> Kpd0"
  "mop_array_upd_cost \<le> Kpd0" "dpush_acost \<le> Kpd0"
  "cost'_narray_new 0 \<le> Kpd0" "cost'_narray_new 1 \<le> Kpd0"
  "for_it_cost \<le> Kpd0" "for_exit_cost \<le> Kpd0"
  unfolding Kpd0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpd0: "wfR2 Kpd0"
  unfolding Kpd0_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wpd_dpush_K:
  "mop_dpush xs x \<le> SPECT (emb (\<lambda>r. r = xs @ [x]) (lift_acost (1 *m Kpd0)))"
  by (rule spec_oneK[OF _ Kpd0_parts(8)]) (simp add: mop_dpush_def)

lemma wpd_dempty_K:
  "mop_dempty R TY \<le> SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m Kpd0)))"
  by (rule spec_oneK[OF _ Kpd0_parts(9)]) (simp add: mop_dempty_def)

lemma wpd_dlast_K:
  "xs \<noteq> [] \<Longrightarrow> mop_dlast xs \<le> SPECT (emb (\<lambda>r. r = last xs) (lift_acost (1 *m Kpd0)))"
  by (rule spec_oneK[OF _ Kpd0_parts(5)]) (simp add: mop_dlast_def)

lemma wpd_dpop_K:
  "xs \<noteq> [] \<Longrightarrow> mop_dpop xs \<le> SPECT (emb (\<lambda>r. r = butlast xs) (lift_acost (1 *m Kpd0)))"
  by (rule spec_oneK[OF _ Kpd0_parts(4)]) (simp add: mop_dpop_def)

lemma wpd_it_K: "a *m Kpd0 + for_it_cost \<le> (a+1) *m Kpd0"
  unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl Kpd0_parts(11)])

lemma wpd_push_at_spec:
  assumes r: "r = length row" "i < r" and fit: "length es + length es + 1 < max_snat LENGTH('l::len2)"
  shows "wpd_push_at TYPE('l) row r i es \<le> SPECT
    (emb (\<lambda>x. x = es @ [(0,row ! (r-i-1))]) (lift_acost (4 *m Kpd0)))"
proof -
  have k: "r-i-1 < length row" and j: "1 \<le> r-i" using r by simp_all
  have N: "mop_dnth row (r-i-1) \<le> SPECT
    (emb (\<lambda>x. x = row ! (r-i-1)) (lift_acost (1 *m Kpd0)))"
    by (rule spec_oneK[OF Radix_W.dnth_spec[OF k] Kpd0_parts(6)])
  show ?thesis unfolding wpd_push_at_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF r(2)])
     apply (rule spec_bindK[OF specc2_K[OF Kpd0_parts(4)]], hypsubst)
     apply (rule spec_assertK[OF j])
     apply (rule spec_bindK[OF specc2_K[OF Kpd0_parts(4)]], hypsubst)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_assertK[OF fit])
     apply (rule wpd_dpush_K)
    by simp
qed

lemma wpd_push_spec:
  assumes fit: "2 * (length es + length row) + 1 < max_snat LENGTH('l::len2)"
  shows "wpd_push TYPE('l) row es \<le> SPECT
    (emb (\<lambda>x. x = es @ map (Pair (0::nat)) (rev row)) (lift_acost ((5 * length row+1) *m Kpd0)))"
proof -
  let ?r = "length row"
  let ?I = "\<lambda>i x. x = es @ map (Pair (0::nat)) (rev (drop (?r-i) row))"
  have F: "?r < max_snat LENGTH('l)" using fit by presburger
  have L: "wfor TYPE('l) 0 ?r (wpd_push_at TYPE('l) row ?r) es \<le> SPECT
      (emb (?I ?r) (lift_acost ((sum_list (map (\<lambda>_. 5) [0..<?r]) + 1) *m Kpd0)))"
  proof (rule wfor_nrule[OF zero_le F, where I="?I" and C="\<lambda>_. 4 *m Kpd0"])
    show "?I 0 es" by simp
    show "wfR2 (4 *m Kpd0)" by (rule wfR2_costmult[OF wfR2_Kpd0])
    have X: "(4+1::nat) = 5" by simp
    show "(4 *m Kpd0) + for_it_cost \<le> 5 *m Kpd0" using wpd_it_K[of 4] unfolding X .
    show "for_exit_cost \<le> Kpd0" by (rule Kpd0_parts(12))
  next
    fix i xs assume i: "0 \<le> i" "i < ?r" and X: "?I i xs"
    let ?j = "?r-i-1"
    have j: "?j < ?r" "Suc ?j = ?r-i" "?r-Suc i = ?j" using i by simp_all
    have D: "drop (?r-Suc i) row = row ! ?j # drop (?r-i) row"
    proof -
      have "drop (?r-Suc i) row = drop ?j row" unfolding j(3) ..
      also have "drop ?j row = row ! ?j # drop (Suc ?j) row" by (rule Cons_nth_drop_Suc[OF j(1), symmetric])
      also have "drop (Suc ?j) row = drop (?r-i) row" unfolding j(2) ..
      finally show ?thesis .
    qed
    have W: "map (Pair (0::nat)) (rev (drop (?r - Suc i) row)) =
       map (Pair (0::nat)) (rev (drop (?r-i) row)) @ [(0,row ! ?j)]"
      by (subst D) simp
    have H: "xs = es @ map (Pair (0::nat)) (rev (drop (?r-i) row))" by (rule X)
    have Y: "?I (Suc i) (xs @ [(0,row ! ?j)])"
      apply (subst H)
      apply (subst W)
      by (rule append_assoc)
    have l: "length xs = length es + i" using i by (simp add: X)
    have q: "length xs + length xs + 1 < max_snat LENGTH('l)" using l i(2) fit by presburger
    show "wpd_push_at TYPE('l) row ?r i xs \<le> SPECT (emb (?I (Suc i)) (lift_acost (4 *m Kpd0)))"
      by (rule spec_postK[OF wpd_push_at_spec[OF refl i(2) q]]) (hypsubst, rule Y)
  qed
  have S: "wfor TYPE('l) 0 ?r (wpd_push_at TYPE('l) row ?r) es \<le> SPECT
      (emb (\<lambda>x. x = es @ map (Pair (0::nat)) (rev row)) (lift_acost ((5 * ?r+1) *m Kpd0)))"
    using L by (simp add: sum_list_triv mult.commute)
  show ?thesis unfolding wpd_push_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF dlen_K], hypsubst)
     apply (rule S)
    by simp
qed

fun wpd_tag :: "dfs_event \<Rightarrow> nat \<times> nat" where
  "wpd_tag (Discover v) = (0,v)"
| "wpd_tag (Finish v) = (1,v)"

fun wpd_event :: "nat \<times> nat \<Rightarrow> dfs_event" where
  "wpd_event (d,v) = (if d=1 then Finish v else Discover v)"

lemma wpd_untag [simp]: "wpd_event (wpd_tag e) = e" by (cases e) simp_all

definition wpd_pack :: "nat list list \<Rightarrow> pd_state \<Rightarrow> wpd_state" where
  "wpd_pack adj s = (case s of ((evs,seen,ord),mk) \<Rightarrow>
     (map Some adj,map wpd_tag (rev evs),rev seen,rev ord,mk))"

definition wpd_unpack :: "wpd_state \<Rightarrow> pd_state" where
  "wpd_unpack st = (case st of (adj,evs,seen,ord,mk) \<Rightarrow>
     ((map wpd_event (rev evs),rev seen,rev ord),mk))"

lemma wpd_unpack_pack [simp]: "wpd_unpack (wpd_pack adj s) = s"
proof -
  have A: "map wpd_event (map wpd_tag es) = es" for es by (induction es) simp_all
  show ?thesis by (cases s) (simp add: wpd_unpack_def wpd_pack_def rev_map A comp_def split: prod.splits)
qed

lemma wpd_open_spec:
  assumes v: "v < length adj" "v < length mk"
    and fit: "2 * ((length es+1) + length (adj ! v)) + 1 < max_snat LENGTH('l::len2)"
      "length seen + length seen + 1 < max_snat LENGTH('l)"
  shows "wpd_open TYPE('l) v (map Some adj,es,seen,ord,mk) \<le> SPECT
    (emb (\<lambda>x. x = (map Some adj,(es@[(1,v)]) @ map (Pair (0::nat)) (rev (adj ! v)),seen@[v],ord,mk[v:=True]))
      (lift_acost ((5 * length (adj ! v)+6) *m Kpd0)))"
proof -
  let ?adj = "map Some adj"
  let ?c = "length (adj ! v)"
  have vl: "v < length ?adj" "?adj ! v \<noteq> None" using v(1) by simp_all
  have eb: "?adj[v:=None] ! v = None" "v < length (?adj[v:=None])" using v(1) by simp_all
  have f1: "length es + length es + 1 < max_snat LENGTH('l)" using fit(1) by presburger
  have f2: "2 * (length (es@[(1,v)]) + ?c) + 1 < max_snat LENGTH('l)" using fit(1) by simp
  have N: "mop_array_upd mk v True \<le> SPECT
     (emb (\<lambda>x. x = mk[v:=True]) (lift_acost (1 *m Kpd0)))"
    by (rule spec_oneK[OF Sim_Lists.array_upd_spec[OF v(2)] Kpd0_parts(7)])
  have E: "the (?adj ! v) = adj ! v" using v(1) by simp
  have ar: "1+(1+((5 * k+1)+(1+(1+(1+0))))) \<le> 5 * k+6" for k :: nat by presburger
  show ?thesis unfolding wpd_open_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF extract_K[OF vl Kpd0_parts(6)]], hypsubst)
     apply (simp only: prod.case E)
     apply (rule spec_assertK[OF f1])
     apply (rule spec_bindK[OF wpd_dpush_K], hypsubst)
     apply (rule spec_bindK[OF wpd_push_spec[OF f2]], hypsubst)
     apply (rule spec_bindK[OF upd_K[OF eb(2) eb(1) Kpd0_parts(7)]], hypsubst)
     apply (rule spec_assertK[OF fit(2)])
     apply (rule spec_bindK[OF wpd_dpush_K], hypsubst)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp only: some_back[OF v(1)])
    by (rule ar)
qed



(* Source: FrontWork/Public_DFS_Step.thy *)


definition Kpd :: "(char list,nat) acost" where "Kpd = 10 *m Kpd0"

lemma wfR2_Kpd: "wfR2 Kpd" unfolding Kpd_def by (rule wfR2_costmult[OF wfR2_Kpd0])

lemma wpd_step_spec:
  assumes V: "wpd_ok adj s" and N: "fst (fst s) \<noteq> []"
    and L: "wpd_amount adj s \<le> B" and F: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>r next. r = wpd_pack adj next) Kpd
    (tdfs_step adj s) (wpd_step TYPE('l) (wpd_pack adj s))"
proof -
  obtain es seen ord mk where S: "s = ((es,seen,ord),mk)" by (cases s) (auto split: prod.splits)
  obtain e xs where E: "es = e # xs" using N unfolding S fst_conv by (cases es) auto
  obtain tg v where T: "wpd_tag e = (tg,v)" by (cases "wpd_tag e")
  have v: "v < length adj" "v < length mk"
    using V unfolding S E wpd_ok_def by (cases e; use T in auto)+
  have M: "length mk = length adj" using V by (simp add: S wpd_ok_def)
  let ?adj = "map Some adj"
  let ?es = "map wpd_tag (rev xs)"
  let ?seen = "rev seen"
  let ?ord = "rev ord"
  let ?pt = "(?adj,?es,?seen,?ord,mk)"
  let ?P = "\<lambda>r. r = wpd_pack adj (rdfs_step adj s)"
  let ?C = Kpd0
  let ?t = "rdfs_cost adj s"
  let ?yn = "doN { ASSERT (length ?ord + length ?ord + 1 < max_snat LENGTH('l));
    ord' \<leftarrow> mop_dpush ?ord v; RETURN (?adj,?es,?seen,ord',mk) }"
  let ?open = "wpd_open TYPE('l) v ?pt"
  let ?branch = "MIf (mk ! v) (RETURN ?pt) ?open"
  let ?nn = "doN { visited \<leftarrow> mop_array_nth mk v;
    MIf visited (RETURN ?pt) ?open }"
  have Vol: "length xs + 1 + length seen + length ord + wpd_left adj mk \<le> B"
    using L unfolding S E wpd_amount_def prod.case by simp
  have time: "3 \<le> ?t" unfolding S E by (cases e) auto
  have Cap: "length ?ord + length ?ord + 1 < max_snat LENGTH('l)" using Vol F by (simp only: length_rev; presburger)
  have X: "?yn \<le> SPECT (emb ?P (lift_acost ((10 * ?t - 4) *m ?C)))"
    if f: "tg = 1"
  proof -
    have e: "e = Finish v" using T f by (cases e) auto
    have P: "?P (?adj,?es,?seen,?ord@[v],mk)" unfolding S E e by (simp add: wpd_pack_def)
    show ?thesis
      apply (rule spec_moreK)
       apply (rule spec_assertK[OF Cap])
       apply (rule spec_bindK[OF wpd_dpush_K], hypsubst)
       apply (rule spec_retK[where n=0], rule P)
      using time by presburger
  qed
  have Y: "?nn \<le> SPECT (emb ?P (lift_acost ((10 * ?t - 4) *m ?C)))"
    if f: "tg \<noteq> 1"
  proof -
    have e: "e = Discover v" using T f by (cases e) auto
    have H: "?branch \<le> SPECT (emb ?P (lift_acost (((10 * ?t - 6) + 1) *m ?C)))"
    proof (rule mif_K[OF _ _ Kpd0_parts(3)])
      assume m: "mk ! v"
      have "?P ?pt" unfolding S E e using m by (simp add: wpd_pack_def)
      then show "RETURNT ?pt \<le> SPECT (emb ?P (lift_acost ((10 * ?t - 6) *m ?C)))"
        by (rule spec_retK)
    next
      assume m: "\<not> mk ! v"
      have R: "length (adj ! v) + 2 \<le> wpd_left adj mk" using wpd_left_remove[OF M v(1) m] by simp
      have fi: "2 * ((length ?es+1) + length (adj ! v)) + 1 < max_snat LENGTH('l)"
        "length ?seen + length ?seen + 1 < max_snat LENGTH('l)"
        using Vol F R by (simp only: length_map length_rev; presburger)+
      have P: "wpd_pack adj (rdfs_step adj s) =
        (?adj,(?es@[(1,v)]) @ map (Pair 0) (rev (adj ! v)),?seen@[v],?ord,mk[v:=True])"
        unfolding S E e using m by (simp add: wpd_pack_def rev_map map_map comp_def)
      have pc: "5 * length (adj ! v) + 6 \<le> 10 * ?t - 6"
        unfolding S E e using m by (simp only: rdfs_cost.simps if_False; presburger)
      show "?open \<le> SPECT (emb ?P (lift_acost ((10 * ?t - 6) *m ?C)))"
        unfolding P by (rule spec_moreK[OF wpd_open_spec[OF v fi] pc])
    qed
    have pc: "1 + ((10 * ?t - 6) + 1) \<le> 10 * ?t - 4" using time by presburger
    show ?thesis
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF nth_K[OF v(2) Kpd0_parts(6)]], hypsubst)
       apply (rule H)
      by (rule pc)
  qed
  have K: "MIf (tg = 1) ?yn ?nn \<le> SPECT (emb ?P (lift_acost (((10 * ?t - 4) + 1) *m ?C)))"
    by (rule mif_K[OF X Y Kpd0_parts(3)])
  have EL: "(?es@[(tg,v)]) \<noteq> []" by simp
  have ep: "wpd_pack adj s = (?adj,?es@[(tg,v)],?seen,?ord,mk)"
    unfolding S E wpd_pack_def prod.case by (simp add: T)
  have ar: "1+(1+(1+((10 * ?t - 4)+1))) \<le> ?t * 10" using time by presburger
  show ?thesis unfolding simr_def tdfs_step tick_simps Kpd_def costmult_assoc wpd_step_def ep prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wpd_dlast_K[OF EL]], hypsubst)
     apply (simp only: last_snoc prod.case)
     apply (rule spec_bindK[OF wpd_dpop_K[OF EL]], hypsubst)
     apply (simp only: butlast_snoc)
     apply (rule spec_bindK[OF specc2_K[OF Kpd0_parts(2)]], hypsubst)
     apply (rule K)
    by (rule ar)
qed

lemma wpd_guard_pack:
  "wpd_guard (wpd_pack adj s) \<le> SPECT [(fst (fst s) \<noteq> []) \<mapsto> lift_acost (cost ''icmp_slt'' 1)]"
proof -
  obtain es seen ord mk where S: "s = ((es,seen,ord),mk)" by (cases s) (auto split: prod.splits)
  have E: "(0 < length (map wpd_tag (rev es))) = (es \<noteq> [])" by auto
  show ?thesis unfolding wpd_guard_def wpd_pack_def S prod.case mop_dlen_def nres_bind_left_identity
      fst_conv E SPECc2_def
    by (rule gwp_specifies_I) (refine_vcg \<open>-\<close>, simp add: lift_acost_cost one_enat_def lift_acost_zero)
qed

lemma wpd_loop_simr:
  assumes V: "wpd_valid adj" and I: "wpd_ok adj s" and L: "wpd_amount adj s \<le> B"
    and F: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>r v. r = wpd_pack adj v) Kpd
    (twhile 2 (\<lambda>s. fst (fst s) \<noteq> []) (tdfs_step adj) s)
    (monadic_WHILEIT (\<lambda>_. True) wpd_guard (wpd_step TYPE('l)) (wpd_pack adj s))"
proof -
  let ?S = "wpd_pack adj s"
  let ?b = "\<lambda>s::pd_state. fst (fst s) \<noteq> []"
  let ?f = "tdfs_step adj"
  let ?a = wpd_unpack
  let ?I = "\<lambda>t. t = wpd_pack adj (?a t) \<and> wpd_ok adj (?a t) \<and> wpd_amount adj (?a t) \<le> B"
  let ?r = "\<lambda>t v. v = ?a t \<and> ?I t"
  let ?cc = "cost ''icmp_slt'' 1"
  have Q0: "?I ?S" by (simp add: I L)
  have run: "while_option ?b (\<lambda>s. tval (?f s)) (?a ?S) \<noteq> None"
    using wpd_runs[OF V I] by (simp add: tdfs_step)
  have K: "?cc + cost ''if'' 1 + cost ''call'' 1 \<le> 2 *m Kpd"
  proof -
    have A: "(1::nat) \<le> 2 * 10" by simp
    have B: "1 *m Kpd0 \<le> (2 * 10) *m Kpd0" by (rule costmult_mono_left[OF A])
    show ?thesis unfolding Kpd_def costmult_assoc
      by (rule acost_le_trans_nat[OF Kpd0_parts(1) B[unfolded costmult_one]])
  qed
  have H: "simr ?r Kpd (twhile 2 ?b ?f (?a ?S))
       (monadic_WHILEIT (\<lambda>_. True) wpd_guard (wpd_step TYPE('l)) ?S)"
  proof (rule twhile_simr[where \<alpha>="?a" and W="?I" and b="?b" and f="?f"
      and c=2 and K=Kpd and Cc="?cc" and cq=wpd_guard and fq="wpd_step TYPE('l)",
      OF run Q0 wfR2_Kpd _ _ K])
    fix t assume A: "?I t"
    then have E: "t = wpd_pack adj (?a t)" by blast
    show "wpd_guard t \<le> SPECT [?b (?a t) \<mapsto> lift_acost ?cc]" using wpd_guard_pack[of adj "?a t"] E by metis
  next
    fix t assume A: "?I t" "?b (?a t)"
    have E: "t = wpd_pack adj (?a t)" and I: "wpd_ok adj (?a t)" and L: "wpd_amount adj (?a t) \<le> B"
      using A by blast+
    note S = wpd_step_spec[OF I A(2) L F, unfolded simr_def]
    note G = wpd_step_ok[OF V I A(2)]
    show "simr ?r Kpd (?f (?a t)) (wpd_step TYPE('l) t)"
      unfolding simr_def
      by (rule spec_postK[OF S[folded E]]) (use G L in \<open>auto simp: tdfs_step\<close>)
  qed
  show ?thesis
    unfolding simr_def
    by (rule spec_postK[OF H[unfolded wpd_unpack_pack simr_def]]) auto
qed



(* Source: FrontWork/Public_DFS_Spec.thy *)


lemma wpd_start_spec:
  assumes n: "n = length adj" and src: "src < n"
    and f: "2 * (length (adj ! src) + 1) + 1 < max_snat LENGTH('l::len2)"
  shows "wpd_start TYPE('l) n src (map Some adj) \<le> SPECT
    (emb (\<lambda>x. x = wpd_pack adj (wpd_initial adj n src)) (lift_acost ((5 * length (adj!src)+ n + 10) *m Kpd0)))"
proof -
  let ?r = "length (adj ! src)"
  have s: "src < length adj" "src < length (replicate n False)" using n src by simp_all
  have fsmall: "(1::nat) < max_snat LENGTH('l)" using f by presburger
  have f1: "2 * ((length ([]::wpd_events)+1) + ?r) + 1 < max_snat LENGTH('l)"
    "length ([]::nat list) + length ([]::nat list) + 1 < max_snat LENGTH('l)"
    using f fsmall by simp_all
  have A: "mop_array_new bool1_assn False n \<le> SPECT (emb (\<lambda>x. x = replicate n False)
       (lift_acost ((n+1) *m Kpd0)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpd0_parts(10)]])
  have O: "wpd_open TYPE('l) src (map Some adj,[],[],[],replicate n False) \<le> SPECT
    (emb (\<lambda>x. x = wpd_pack adj (wpd_initial adj n src)) (lift_acost ((5 * ?r + 6) *m Kpd0)))"
    using wpd_open_spec[OF s f1, of "[]"] unfolding wpd_initial_def wpd_grow_def wpd_pack_def prod.case
    by (simp add: rev_map map_map comp_def)
  have ar: "1 + (1 + (1 + ((n+1) + (5 * ?r+6)))) \<le> 5 * ?r + n + 10"
    by presburger
  show ?thesis unfolding wpd_start_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wpd_dempty_K], hypsubst)+
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule O)
    by (rule ar)
qed

definition wpub_dfs_result :: "nat list list \<Rightarrow> wpd_output \<Rightarrow> pd_state \<Rightarrow> bool" where
  "wpub_dfs_result adj r q \<longleftrightarrow>
    (case q of ((evs,seen,ord),mk) \<Rightarrow> evs=[] \<and> r=(map Some adj,rev seen,rev ord,mk))"

theorem wpub_dfs_simr:
  assumes V: "wpd_valid adj" and n: "n = length adj" and src: "src < n"
    and L: "sum_list (map length adj) + 2 * n \<le> B"
    and F: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "simr (wpub_dfs_result adj) Kpd (tdfs adj n src) (wpub_dfs TYPE('l) n src (map Some adj))"
proof -
  let ?S = "wpd_initial adj n src"
  let ?b = "\<lambda>s::pd_state. fst (fst s) \<noteq> []"
  let ?f = "tdfs_step adj"
  let ?x = "twhile 2 ?b ?f ?S"
  let ?r = "length (adj ! src)"
  let ?g = "wpd_guard"
  let ?bs = "wpd_step TYPE('l)"
  let ?d = "map Some adj"
  let ?P = "\<lambda>r. wpub_dfs_result adj r (tval ?x)"
  let ?init = "2 * ?r + n + 6"
  have s: "src < length adj" using n src by simp
  have I: "wpd_ok adj ?S" and A: "wpd_amount adj ?S \<le> B" using wpd_initial_ok[OF V n src] L by auto
  have R: "?r \<le> sum_list (map length adj)" using wsrt_row_le[OF s] by (simp add: length_concat)
  have q: "2 * (?r + 1) + 1 < max_snat LENGTH('l)" using R L F src by presburger
  have C: "5 * ?r + n + 10 \<le> ?init * 10" by presburger
  have Init: "wpd_start TYPE('l) n src ?d \<le> SPECT
      (emb (\<lambda>x. x = wpd_pack adj ?S) (lift_acost (?init *m Kpd)))"
    unfolding Kpd_def costmult_assoc by (rule spec_moreK[OF wpd_start_spec[OF n src q] C])
  have Loop: "monadic_WHILEIT (\<lambda>_. True) ?g ?bs (wpd_pack adj ?S) \<le> SPECT
      (emb (\<lambda>r. r = wpd_pack adj (tval ?x)) (lift_acost (ttime ?x *m Kpd)))"
    using wpd_loop_simr[OF V I A F] unfolding simr_def .
  obtain a where run: "while_option ?b (\<lambda>s. tval (?f s)) ?S = Some a"
    using wpd_runs[OF V I] by (cases "while_option ?b (rdfs_step adj) ?S") (simp_all add: tdfs_step)
  have av: "tval ?x = a" by (rule twhile_value[OF run])
  have qt: "fst (fst (tval ?x)) = []" using while_option_stop[OF run] unfolding av by blast
  obtain evs seen ord mk where e: "tval ?x = ((evs,seen,ord),mk)"
    by (cases "tval ?x") (auto split: prod.splits)
  have Fini: "(case wpd_pack adj (tval ?x) of (adj,evs,seen,ord,mk) \<Rightarrow>
          doN { wforget evs; RETURN (adj,seen,ord,mk) })
       \<le> SPECT (emb ?P (lift_acost (0 *m Kpd)))"
  proof -
    have en: "evs=[]" using qt unfolding e by simp
    show ?thesis unfolding e en wpd_pack_def prod.case
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF wforget_K])
       apply (rule spec_retK[where n=0])
       apply (simp only: wpub_dfs_result_def prod.case)
      by simp
  qed
  show ?thesis unfolding simr_def wpd_tdfs_counted tick_simps wpub_dfs_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF Init], hypsubst)
     apply (rule spec_bindK[OF Loop], hypsubst)
     apply (rule Fini)
    by simp
qed

lemmas wpub_dfs_llvm =
  llvm_costed_refinement[OF wpub_dfs_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_dfs_simr[unfolded simr_def]]



(* Source: FrontWork/Public_Buckets_Call.thy *)
section \<open>Adjacency on the successful public-input branch\<close>


lemma wpub_input_ends:
  assumes V: "valid_unbounded_input n A s"
  shows "s < n" "\<And>a. a \<in> set A \<Longrightarrow> fst a < n \<and> fst (snd a) < n"
  using V by (auto simp: valid_unbounded_input_def list_all_iff)

definition wpub_buckets :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
      \<Rightarrow> (nat list option list \<times> (nat \<times> int) list option list,ecost) nrest" where
  "wpub_buckets TY n m A = doN {
      adj \<leftarrow> wpub_bucket TY n m A;
      adjw \<leftarrow> wpub_bucket_w TY n m A;
      RETURN (adj,adjw) }"

definition tpub_buckets :: "nat \<Rightarrow> arc list \<Rightarrow> (nat list list \<times> (nat \<times> int) list list) tick" where
  "tpub_buckets n A = do {
      adj \<leftarrow> tbucket fst (\<lambda>(_,v,_). v) n A;
      adjw \<leftarrow> tbucket fst (\<lambda>(_,v,z). (v,z)) n A;
      tret (adj,adjw) }"

definition wpub_buckets_rel where
  "wpub_buckets_rel a b \<longleftrightarrow> fst a = map Some (fst b) \<and> snd a = map Some (snd b)"

sepref_register "wpub_buckets TYPE('l::len2)"

sepref_def wpub_buckets_impl is "uncurry2 (PR_CONST (wpub_buckets TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a eoarray_assn (darc_assn TYPE('l))"
  unfolding PR_CONST_def wpub_buckets_def by sepref

lemma wpub_buckets_simr:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and m: "m = length A" "m < max_snat LENGTH('l)" "2 * m+1 < max_snat LENGTH('l)"
    and V: "valid_unbounded_input n A s"
  shows "simr wpub_buckets_rel (2 *m Kpub_bucket) (tpub_buckets n A) (wpub_buckets TYPE('l) n m A)"
proof -
  let ?U = "tbucket fst (\<lambda>(_,v,_). v) n A"
  let ?W = "tbucket fst (\<lambda>(_,v,z). (v,z)) n A"
  let ?K = "2 *m Kpub_bucket"
  have E: "fst a < n" if "a \<in> set A" for a using wpub_input_ends(2)[OF V that] by simp
  note U = wpub_bucket_simr[OF n m E, unfolded simr_def]
  note W = wpub_bucket_w_simr[OF n m E, unfolded simr_def]
  show ?thesis
    unfolding simr_def wpub_buckets_def tpub_buckets_def tick_simps wpub_buckets_rel_def prod.case fst_conv snd_conv
    apply (rule spec_bindK[where a="ttime ?U" and b="ttime ?W + 0" and K="?K"])
     apply (rule U, assumption)
    apply (rule spec_bindK[where a="ttime ?W" and b="0" and K="?K"])
     apply (rule W, assumption)
    by (rule spec_retK[where n=0]) simp
qed

lemmas wpub_buckets_llvm =
  llvm_costed_refinement[OF wpub_buckets_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_buckets_simr[unfolded simr_def]]

lemma tpub_buckets_bind:
  fixes f :: "nat list list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> 'a tick"
  shows "tval (tbind (tpub_buckets n A) (case_prod f)) =
    tval (do { a \<leftarrow> tbucket fst (\<lambda>(_,v,_). v) n A;
      b \<leftarrow> tbucket fst (\<lambda>(_,v,z). (v,z)) n A; f a b })"
    "ttime (tbind (tpub_buckets n A) (case_prod f)) =
    ttime (do { a \<leftarrow> tbucket fst (\<lambda>(_,v,_). v) n A;
      b \<leftarrow> tbucket fst (\<lambda>(_,v,z). (v,z)) n A; f a b })"
  unfolding tpub_buckets_def by (simp_all only: tick_simps prod.case add_0_right add.assoc)

ML \<open>
  val checked_front = @{thms wpub_input_simr wpub_input_llvm wpub_bucket_simr wpub_bucket_llvm
    wpub_bucket_w_simr wpub_bucket_w_llvm wpub_buckets_simr wpub_buckets_llvm tpub_buckets_bind
    wfR2_Kpub_input wfR2_Kpub_bucket};
  val _ = if null (Thm_Deps.all_oracles checked_front) then
    writeln "Public input and adjacency refinements are oracle-free"
    else error "Oracle dependency in public front";
\<close>



(* Source: FrontWork/Public_DFS_Call.thy *)


abbreviation "wpub_adj n A \<equiv> tval (tbucket fst (\<lambda>(_,v,_). v) n A)"

lemma wpub_adj_valid:
  fixes A :: "arc list"
  assumes V: "valid_unbounded_input n A src"
  shows "wpd_valid (wpub_adj n A)" "length (wpub_adj n A) = n"
    "sum_list (map length (wpub_adj n A)) = length A"
proof -
  let ?f = "(\<lambda>(u,v,z). v)::arc \<Rightarrow> nat"
  let ?adj = "wpub_adj n A"
  have E: "fst a < n" "?f a < n" if "a \<in> set A" for a :: arc
    using wpub_input_ends(2)[OF V that] by (cases a; auto split: prod.splits)+
  have L: "length ?adj = n" by (simp add: tbucket(1) bucket_length)
  show "length ?adj = n" by fact
  have I: "?adj ! v = map ?f (filter (\<lambda>a. fst a = v) A)" if "v < n" for v
    unfolding tbucket(1) by (rule bucket_nth[OF _ that]) (erule E(1))
  show "wpd_valid ?adj" unfolding wpd_valid_def L using I E(2) by auto
  have Ml: "map (\<lambda>v. length (?adj ! v)) [0..<n] = map length ?adj"
    using map_nth_comp[of length ?adj] unfolding L .
  have "(\<Sum>v\<in>set [0..<n]. length (?adj ! v)) =
      sum_list (map (\<lambda>v. length (?adj ! v)) [0..<n])"
    by (rule sum_list_distinct_conv_sum_set[symmetric]) simp
  then have S: "(\<Sum>v<n. length (?adj ! v)) = sum_list (map length ?adj)"
    by (simp add: lessThan_atLeast0 Ml)
  have "(\<Sum>v<n. length (?adj ! v)) = (\<Sum>v<n. length (filter (\<lambda>a. fst a = v) A))"
    by (intro sum.cong) (simp_all add: I)
  also have "\<dots> = length A" by (rule bucket_count) (erule E(1))
  finally show "sum_list (map length ?adj) = length A" unfolding S .
qed

lemma wpub_dfs_public_simr:
  fixes A :: "arc list"
  assumes V: "valid_unbounded_input n A src"
    and W: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)"
  shows "simr (wpub_dfs_result (wpub_adj n A)) Kpd
    (tdfs (wpub_adj n A) n src) (wpub_dfs TYPE('l) n src (map Some (wpub_adj n A)))"
  by (rule wpub_dfs_simr[OF wpub_adj_valid(1)[OF V] wpub_adj_valid(2)[OF V, symmetric] wpub_input_ends(1)[OF V] _ W])
    (simp only: wpub_adj_valid(3)[OF V] order_refl)

lemmas wpub_dfs_public_llvm =
  llvm_costed_refinement[OF wpub_dfs_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_dfs_public_simr[unfolded simr_def]]

ML \<open>
  val checked_dfs = @{thms wpd_grow_ok wpd_step_ok wpd_runs wpd_push_spec wpd_open_spec wpd_step_spec
    wpd_loop_simr wpub_dfs_simr wpub_dfs_llvm wpub_dfs_public_simr wpub_dfs_public_llvm wfR2_Kpd};
  val _ = if null (Thm_Deps.all_oracles checked_dfs) then
    writeln "Public DFS refinement and caller are oracle-free"
    else error "Oracle dependency in public DFS";
\<close>



(* Source: FrontWork/Public_Prepare.thy *)
section \<open>The public preparation stage\<close>


text \<open>The unweighted adjacency and finish order are not needed by the
  compact graph. Return the already-forward discovery vector and its
  marks with the owned weighted adjacency.\<close>

definition wpub_adj_dispose_at :: "nat \<Rightarrow> nat list option list \<Rightarrow> (nat list option list,ecost) nrest" where
  "wpub_adj_dispose_at i rows = doN {
     (row,rows) \<leftarrow> mop_oarray_extract rows i;
     vforget row;
     RETURN rows }"

definition wpub_adj_dispose :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (unit,ecost) nrest" where
  "wpub_adj_dispose TY n rows = doN {
     rows \<leftarrow> wfor TY 0 n wpub_adj_dispose_at rows;
     mop_oarray_free rows }"

definition wpub_prepare :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (nat list \<times> bool list \<times> (nat \<times> int) list option list,ecost) nrest" where
  "wpub_prepare TY n m src A = doN {
     (adj,adjw) \<leftarrow> wpub_buckets TY n m A;
     (adj,seen,ord,mk) \<leftarrow> wpub_dfs TY n src adj;
     wpub_adj_dispose TY n adj;
     vforget ord;
     RETURN (seen,mk,adjw) }"

sepref_register wpub_adj_dispose_at "wpub_adj_dispose TYPE('l::len2)" "wpub_prepare TYPE('l::len2)"

sepref_def wpub_adj_dispose_impl is "uncurry (PR_CONST (wpub_adj_dispose TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wpub_adj_dispose_def wpub_adj_dispose_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_prepare_impl is "uncurry3 (PR_CONST (wpub_prepare TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a
      vs_assn TYPE('l) \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a eoarray_assn (darc_assn TYPE('l))"
  unfolding PR_CONST_def wpub_prepare_def by sepref

lemma wpub_vforget_ret: "vforget x = RETURNT ()"
  unfolding vforget_def RETURNT_def by (auto simp: emb'_def fun_eq_iff)

lemma wpub_adj_dispose_body_spec:
  assumes i: "i < length rows" "rows ! i \<noteq> None"
  shows "wpub_adj_dispose_at i rows \<le> SPECT (emb (\<lambda>r. r = rows[i := None]) (lift_acost mop_array_nth_cost))"
  unfolding wpub_adj_dispose_at_def
  by (rule spec_bind[OF extract_spec[OF i], where C = 0, simplified])
    (simp add: wpub_vforget_ret ret_spec)

lemma wpub_adj_dispose_spec:
  assumes n: "n = length rows" "n < max_snat LENGTH('l::len2)"
  shows "wpub_adj_dispose TYPE('l) n (map Some rows) \<le> SPECT
      (emb (\<lambda>r. r = ()) (lift_acost ((n + 1) *m Kdown_free)))"
proof -
  let ?xs = "map Some rows"
  let ?I = "\<lambda>i r. r = replicate i None @ drop i ?xs"
  let ?K = Kdown_free
  have W: "wfor TYPE('l) 0 n wpub_adj_dispose_at ?xs \<le> SPECT
    (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I = ?I and C = "\<lambda>_. mop_array_nth_cost"])
    show "?I 0 ?xs" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m ?K"
      unfolding Kdown_free_def costmult_one by (subst add.commute, rule acost_le_add_left)
    show "for_exit_cost \<le> ?K" unfolding Kdown_free_def by (rule acost_le_add_left)
  next
    fix i r assume i: "0 \<le> i" "i < n" and r: "?I i r"
    have ix: "i < length ?xs" using i n by simp
    note E = rnone_step[OF ix]
    have a: "i < length r" "r ! i \<noteq> None" using r E ix by simp_all
    show "wpub_adj_dispose_at i r \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wpub_adj_dispose_body_spec[OF a]]) (simp only: r E)
  qed
  have empty: "set (replicate n None @ drop n ?xs) \<subseteq> {None}" using n by (simp add: set_replicate_conv_if)
  have F: "wfor TYPE('l) 0 n wpub_adj_dispose_at ?xs \<le> SPECT
    (emb (?I n) (lift_acost ((n + 1) *m ?K)))"
    using W by (simp add: sum_list_triv)
  show ?thesis unfolding wpub_adj_dispose_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF F], hypsubst)
     apply (rule oarray_free_K[OF empty])
    by simp
qed

definition tpub_prepare :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> (nat list \<times> bool list \<times> (nat \<times> int) list list) tick" where
  "tpub_prepare n A src = do {
     bs \<leftarrow> tpub_buckets n A;
     d \<leftarrow> tdfs (fst bs) n src;
     ns \<leftarrow> trev 2 (fst (snd (fst d))) [];
     tret (ns,snd d,snd bs) }"

definition wpub_prepare_rel where
  "wpub_prepare_rel q r \<longleftrightarrow> (case r of (ns,mk,adjw) \<Rightarrow> q = (ns,mk,map Some adjw))"

definition Kpub_prep_component :: "(char list,nat) acost" where
  "Kpub_prep_component = (2 *m Kpub_bucket) + (Kpd + Kdown_free)"

lemma Kpub_prep_components:
  "2 *m Kpub_bucket \<le> Kpub_prep_component" "Kpd \<le> Kpub_prep_component" "Kdown_free \<le> Kpub_prep_component"
  unfolding Kpub_prep_component_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kpub_prep :: "(char list,nat) acost" where
  "Kpub_prep = 2 *m Kpub_prep_component"

lemma wfR2_Kpub_prep: "wfR2 Kpub_prep"
  unfolding Kpub_prep_def Kpub_prep_component_def
  by (simp add: wfR2_costmult wfR2_Kpub_bucket wfR2_Kpd wfR2_Kdown_free)

lemma wpub_prepare_simr:
  assumes V: "valid_unbounded_input n A src" and m: "m = length A"
    and fit: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)"
  shows "simr wpub_prepare_rel Kpub_prep (tpub_prepare n A src)
    (wpub_prepare TYPE('l) n m src A)"
proof -
  let ?B = "tpub_buckets n A"
  let ?adj = "wpub_adj n A"
  let ?adjw = "tval (tbucket fst (\<lambda>(_,v,z). (v,z)) n A)"
  let ?D = "tdfs ?adj n src"
  let ?R = "trev 2 (fst (snd (fst (tval ?D)))) []"
  let ?P = "tpub_prepare n A src"
  let ?K = Kpub_prep_component
  let ?E = "\<lambda>r. wpub_prepare_rel r (tval ?P)"
  have w1: "n < max_snat LENGTH('l)" using fit by presburger
  have w2: "m < max_snat LENGTH('l)" using fit unfolding m by presburger
  have w3: "2 * m + 1 < max_snat LENGTH('l)" using fit unfolding m by presburger
  note w = w1 w2 w3
  have B: "wpub_buckets TYPE('l) n m A \<le> SPECT
      (emb (\<lambda>r. r = (map Some ?adj,map Some ?adjw)) (lift_acost (ttime ?B *m ?K)))"
    using simr_mono[OF wpub_buckets_simr[OF w(1) m w(2,3) V] Kpub_prep_components(1)]
    unfolding simr_def tpub_buckets_def wpub_buckets_rel_def tick_simps
    by (simp add: prod_eq_iff)
  obtain evs seen ord mk where D0: "tval ?D = ((evs,seen,ord),mk)" by (cases "tval ?D") (auto split: prod.splits)
  note DD = simr_mono[OF wpub_dfs_public_simr[OF V fit] Kpub_prep_components(2),
    unfolded simr_def D0 wpub_dfs_result_def prod.case]
  have D: "wpub_dfs TYPE('l) n src (map Some ?adj) \<le> SPECT
      (emb (\<lambda>r. r = (map Some ?adj,rev seen,rev ord,mk)) (lift_acost (ttime ?D *m ?K)))"
    by (rule spec_postK[OF DD]) blast
  have G: "wpub_adj_dispose TYPE('l) n (map Some ?adj) \<le> SPECT
      (emb (\<lambda>r. r = ()) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF wpub_adj_dispose_spec[OF wpub_adj_valid(2)[OF V, symmetric] w(1)]
      costmult_mono_right[OF Kpub_prep_components(3)]])
  have Val: "tval ?P = (rev seen,mk,?adjw)"
    unfolding tpub_prepare_def tpub_buckets_def
    by (simp only: tick_simps D0 trev_eq fst_conv snd_conv prod.case append_Nil2)
  have Ti: "ttime ?P = ttime ?B + (ttime ?D + ttime ?R)"
    unfolding tpub_prepare_def tpub_buckets_def by (simp only: tick_simps fst_conv snd_conv add_0_right)
  have c: "n + 1 \<le> ttime ?B" unfolding tpub_buckets_def tbucket_def tick_simps by simp
  have price: "ttime ?B + (ttime ?D + ((n+1) + (0+0))) \<le> ttime ?P * 2"
    using c unfolding Ti by presburger
  show ?thesis unfolding simr_def Kpub_prep_def costmult_assoc wpub_prepare_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF B], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF D], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF G])
     apply (rule spec_bindK[OF vforget_K])
     apply (rule spec_retK[where n=0])
     apply (simp only: Val wpub_prepare_rel_def prod.case)
    by (rule price)
qed

lemmas wpub_prepare_llvm =
  llvm_costed_refinement[OF wpub_prepare_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_prepare_simr[unfolded simr_def]]

lemma tpub_prepare_bind:
  fixes f :: "nat list \<Rightarrow> bool list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> 'a tick"
    and n src :: nat and A :: "arc list"
  defines "q \<equiv> (do {
      a \<leftarrow> tbucket fst (\<lambda>(_,v,_). v) n A;
      b \<leftarrow> tbucket fst (\<lambda>(_,v,z). (v,z)) n A;
      d \<leftarrow> tdfs a n src;
      ns \<leftarrow> trev 2 (fst (snd (fst d))) [];
      f ns (snd d) b })"
  shows "tval (tbind (tpub_prepare n A src) (\<lambda>(ns,mk,adjw). f ns mk adjw)) = tval q"
    "ttime (tbind (tpub_prepare n A src) (\<lambda>(ns,mk,adjw). f ns mk adjw)) = ttime q"
  unfolding tpub_prepare_def tpub_buckets_def q_def
  by (simp_all only: tick_simps prod.case fst_conv snd_conv add_0_right add.assoc)

ML \<open>
  val checked_prep = @{thms wpub_adj_dispose_spec wfR2_Kpub_prep wpub_prepare_simr wpub_prepare_llvm tpub_prepare_bind};
  val _ = if null (Thm_Deps.all_oracles checked_prep) then
    writeln "Public preparation refinement and counted connector are oracle-free"
    else error "Oracle dependency in public preparation";
\<close>



(* Source: FrontWork/Public_Prepare_Ready.thy *)
section \<open>Properties of the reachable public prefix\<close>


lemma tpub_prepare_ready:
  fixes A :: "arc list"
  assumes V: "valid_unbounded_input n A src"
  obtains ns mk adjw where
    "tval (tpub_prepare n A src) = (ns,mk,adjw)"
    "unbounded_compaction n A src ns"
    "0 < length ns" "length ns \<le> n" "distinct ns"
    "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    "length mk = n" "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
    "length adjw = n"
    "\<And>u. u < n \<Longrightarrow> adjw ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
    "\<And>i p. i < length ns \<Longrightarrow> p \<in> set (adjw ! (ns ! i)) \<Longrightarrow> fst p < n"
    "sum_list (map length adjw) = length A"
proof -
  let ?f = "(\<lambda>(_,v,z). (v,z)) :: arc \<Rightarrow> nat \<times> int"
  let ?adj = "bucket fst (\<lambda>(_,v,_). v) n A"
  let ?adjw = "bucket fst ?f n A"
  have ends: "fst x < n" "fst (snd x) < n" if "x \<in> set A" for x
    using wpub_input_ends(2)[OF V that] by blast+
  interpret G: input_graph n "erase_weights A" src
    by (rule erased_input_graph[OF V])
  have adj: "length ?adj = n" "\<And>u. u < n \<Longrightarrow> ?adj ! u = G.heads u"
    by (simp_all add: bucket_length bucket_nth[OF ends(1)] dfs_data.heads_def erase_weights_def filter_map comp_def case_prod_unfold)
  obtain seen ord mk where D: "G.dfs = Some ([],seen,ord)" "G.dfs_inv ([],seen,ord)"
    "tval (tdfs ?adj n src) = (([],seen,ord),mk)" "length mk = n"
    "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set seen"
    "ttime (tdfs ?adj n src) \<le> 15 * n + 14 * length (erase_weights A) + 13"
    by (rule G.tdfs_spec[OF adj]) blast+
  let ?ns = "rev seen"
  note g = G.dfs_reachable[OF D(2)]
  have C: "unbounded_compaction n A src ?ns"
    by (rule unbounded_compaction.intro[OF G.input_graph_axioms], rule unbounded_compaction_axioms.intro)
       (use g in \<open>simp_all add: rev_nth last_conv_nth\<close>)
  have range: "v < n" if "v \<in> set ?ns" for v using D(2) that by (auto simp: G.dfs_inv_def)
  have dst: "distinct ?ns" and ne: "0 < length ?ns" using g by (simp_all)
  have len: "length ?ns \<le> n"
  proof -
    have "length ?ns = card (set ?ns)" by (rule distinct_card[OF dst, symmetric])
    also have "\<dots> \<le> card {..<n}" by (rule card_mono) (use range in auto)
    finally show ?thesis by simp
  qed
  have val: "tval (tpub_prepare n A src) = (?ns,mk,?adjw)"
    unfolding tpub_prepare_def tpub_buckets_def
    by (simp only: tick_simps tbucket(1) fst_conv snd_conv D(3) trev_eq append_Nil2)
  have marks: "mk ! v \<longleftrightarrow> v \<in> set ?ns" if "v < n" for v using D(5)[OF that] by simp
  have lw: "length ?adjw = n" by (rule bucket_length)
  have row: "?adjw ! u = map ?f (filter (\<lambda>a. fst a = u) A)" if "u<n" for u by (rule bucket_nth[OF ends(1) that])
  have head: "fst p < n" if i: "i < length ?ns" and p: "p \<in> set (?adjw ! (?ns ! i))" for i p
  proof -
    have v: "?ns ! i < n" by (rule range[OF nth_mem[OF i]])
    obtain x where x: "x \<in> set A" "p = (fst (snd x), snd (snd x))"
      using p unfolding row[OF v] by (auto split: prod.splits)
    show ?thesis using ends(2)[OF x(1)] unfolding x(2) by simp
  qed
  have Ml: "map (\<lambda>v. length (?adjw ! v)) [0..<n] = map length ?adjw"
    using map_nth_comp[of length ?adjw] unfolding lw .
  have S: "(\<Sum>v\<in> set [0..<n]. length (?adjw ! v)) =
      sum_list (map (\<lambda>v. length (?adjw ! v)) [0..<n])"
    by (rule sum_list_distinct_conv_sum_set[symmetric]) simp
  have U: "set [0..<n] = {..<n}" by (simp add: lessThan_atLeast0)
  have cp: "(\<Sum>v<n. length (?adjw ! v)) = sum_list (map length ?adjw)"
    by (rule S[unfolded U Ml])
  have "(\<Sum>v<n. length (?adjw ! v)) = (\<Sum>v<n. length (filter (\<lambda>a. fst a = v) A))"
  proof (rule sum.cong[OF refl])
    fix v assume "v \<in> {..<n}"
    then have Vn: "v<n" by simp
    show "length (?adjw ! v) = length (filter (\<lambda>a. fst a = v) A)"
      unfolding row[OF Vn] length_map ..
  qed
  also have "\<dots> = length A" by (rule bucket_count[OF ends(1)])
  finally have count: "sum_list (map length ?adjw) = length A" unfolding cp .
  show thesis by (rule that[OF val C ne len dst range D(4) marks lw row head count])
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms tpub_prepare_ready}) then
    writeln "Reachable preparation invariants are oracle-free"
    else error "Oracle dependency in reachable preparation invariants";
\<close>



(* Source: FrontWork/Public_Condense.thy *)


definition wpub_condense :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wpc_rows
    \<Rightarrow> (wpc_rows \<times> nat \<times> nat list \<times> nat \<times> arc list,ecost) nrest" where
  "wpub_condense TY n ns adj = doN {
    (k,cid) \<leftarrow> wpub_cid TY n ns;
    (adj,m,C) \<leftarrow> wpub_compact TY n ns cid adj;
    RETURN (adj,k,cid,m,C) }"

sepref_register "wpub_condense TYPE('l::len2)"

sepref_def wpub_condense_impl is "uncurry2 (PR_CONST (wpub_condense TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (wpc_rows_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wpc_rows_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a cpnat_assn TYPE('l)
      \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a medge_assn TYPE('l)"
  unfolding PR_CONST_def wpub_condense_def by sepref

definition tpub_condense :: "nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> (nat list \<times> wpc_state) tick" where
  "tpub_condense n ns adj = do {
     cid \<leftarrow> tcid n ns;
     st \<leftarrow> tcompact n ns cid adj;
     tret (cid,st) }"

abbreviation "wpub_condense_result ns adj r p \<equiv> r = (map Some adj,length ns,fst p,length (fst (snd p)),fst (snd p))"

definition Kpub_condense :: "(char list,nat) acost" where "Kpub_condense = Kpub_cid + 2 *m Kpc"

lemma wfR2_Kpub_condense: "wfR2 Kpub_condense"
  unfolding Kpub_condense_def by (simp add: wfR2_Kpub_cid wfR2_Kpc wfR2_costmult)

lemma wpub_cid_len: "length (tval (tcid n ns)) = n"
proof -
  have "length (fold (\<lambda>i a. a[ns ! i := i]) js c) = length c" for js c
    by (induction js arbitrary: c) simp_all
  then show ?thesis by (simp only: tcid(1) length_replicate)
qed

lemma wpub_condense_simr:
  assumes U: "\<And>u. u \<in> set ns \<Longrightarrow> u < n" and A: "length adj = n"
    and V: "\<And>i p. i < length ns \<Longrightarrow> p \<in> set (adj ! (ns ! i)) \<Longrightarrow> fst p < n"
    and k: "length ns < max_snat LENGTH('l::len2)"
    and W: "2 * sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) + 1 < max_snat LENGTH('l)"
  shows "simr (wpub_condense_result ns adj) Kpub_condense
     (tpub_condense n ns adj) (wpub_condense TYPE('l) n ns (map Some adj))"
proof -
  let ?ci = "tval (tcid n ns)"
  let ?c = "tcompact n ns ?ci adj"
  let ?f = "fst (tval ?c)"
  let ?P = "\<lambda>r. r = (map Some adj,length ns,?ci,length ?f,?f)"
  let ?K = Kpub_condense
  have U': "\<And>u. u \<in> set ns \<Longrightarrow> u < length adj" unfolding A by (rule U)
  have K: "Kpub_cid \<le> ?K" "2 *m Kpc \<le> ?K"
    unfolding Kpub_condense_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+
  have II: "simr (\<lambda>r p. r = (length ns,p)) Kpub_cid (tcid n ns) (wpub_cid TYPE('l) n ns)"
    by (rule wpub_cid_simr[OF _ k]) (erule U)
  have CC: "simr (\<lambda>r p. r = (map Some adj,length (fst p),fst p)) (2 *m Kpc)
       ?c (wpub_compact TYPE('l) n ns ?ci (map Some adj))"
    by (rule wpub_compact_simr[OF _ _ wpub_cid_len k W]) (blast intro: U', blast intro: V)
  note I = simr_mono[OF II K(1), unfolded simr_def]
  note C = simr_mono[OF CC K(2), unfolded simr_def]
  have S: "wpub_condense TYPE('l) n ns (map Some adj) \<le> SPECT
      (emb ?P (lift_acost ((ttime (tcid n ns) + (ttime ?c+0)) *m ?K)))"
    unfolding wpub_condense_def
    apply (rule spec_bindK[OF I], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF C], hypsubst)
    apply (simp only: prod.case)
    by (rule spec_retK[where n=0]) (rule refl)
  show ?thesis using S unfolding simr_def tpub_condense_def by (simp only: tick_simps fst_conv snd_conv add_0)
qed

lemmas wpub_condense_llvm =
  llvm_costed_refinement[OF wpub_condense_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_condense_simr[unfolded simr_def]]


lemma wpub_condense_ready:
  assumes V: "valid_unbounded_input n A src" and P: "tval (tpub_prepare n A src) = (ns,mk,adj)"
    and W: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)"
  shows "simr (wpub_condense_result ns adj) Kpub_condense (tpub_condense n ns adj)
    (wpub_condense TYPE('l) n ns (map Some adj))"
proof -
  obtain ns' mk' adj' where H:
    "tval (tpub_prepare n A src) = (ns',mk',adj')" "length ns' \<le> n" "distinct ns'"
    "\<And>v. v \<in> set ns' \<Longrightarrow> v < n" "length adj' = n"
    "\<And>u. u < n \<Longrightarrow> adj' ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
    "\<And>i p. i < length ns' \<Longrightarrow> p \<in> set (adj' ! (ns' ! i)) \<Longrightarrow> fst p < n"
    by (rule tpub_prepare_ready[OF V]) blast
  have E: "ns' = ns" "adj' = adj" using P H(1) by simp_all
  note D = H(2-7)[unfolded E]
  have row: "length (adj ! u) = length (filter (\<lambda>a. fst a = u) A)" if "u \<in> set ns" for u
    using D(5)[OF D(3)[OF that]] by simp
  have "map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns] = map (\<lambda>u. length (adj ! u)) ns"
    by (rule map_nth_comp)
  also have "\<dots> = map (\<lambda>u. length (filter (\<lambda>a. fst a = u) A)) ns" by (rule map_cong[OF refl row])
  finally have len: "sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) \<le> length A"
    using bucket_count_distinct[OF D(2), where kf=fst and xs=A] by simp
  have ar: "u \<le> n \<Longrightarrow> u \<le> 2*(m+2*n)+1" for u n m :: nat by presburger
  have k: "length ns < max_snat LENGTH('l)" by (rule le_less_trans[OF ar[OF D(1)] W])
  have fit: "2 * sum_list (map (\<lambda>i. length (adj ! (ns ! i))) [0..<length ns]) + 1 < max_snat LENGTH('l)"
    by (rule le_less_trans[OF add_right_mono[OF mult_le_mono2[OF le_trans[OF len _]]] W]) simp
  show ?thesis by (rule wpub_condense_simr[OF _ D(4) _ k fit]) (blast intro: D(3), blast intro: D(6))
qed

lemmas wpub_condense_ready_llvm =
  llvm_costed_refinement[OF wpub_condense_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_condense_ready[unfolded simr_def]]

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_condense_simr wpub_condense_llvm
      wpub_condense_ready wpub_condense_ready_llvm wfR2_Kpub_condense}) then
    writeln "Public condense refinements are oracle-free"
    else error "Oracle dependency in public condense";
\<close>



(* Source: FrontWork/Public_Condense_Ready.thy *)


lemma tpub_condense_bind:
  fixes F :: "nat list \<Rightarrow> wpc_state \<Rightarrow> 'a::mag tick" and n :: nat and ns :: "nat list" and adj :: "(nat \<times> int) list list"
  defines "x \<equiv> do { p \<leftarrow> tpub_condense n ns adj; F (fst p) (snd p) }"
    and "y \<equiv> do { cid \<leftarrow> tcid n ns; st \<leftarrow> tcompact n ns cid adj; F cid st }"
  shows "tval x = tval y" "ttime x = ttime y"
  unfolding x_def y_def tpub_condense_def by (simp_all add: tick_simps add.assoc)

lemma tpub_condense_core_ready:
  assumes C: "unbounded_compaction n A src ns"
    and D: "distinct ns"
    and R: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and Adj: "\<And>u. u < n \<Longrightarrow> adj ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
  defines "out \<equiv> tval (tpub_condense n ns adj)"
  shows "fst out = tval (tcid n ns)" "length (fst out) = n"
    "\<And>i. i < length ns \<Longrightarrow> fst out ! (ns ! i) = i"
    "fst (snd out) = weighted_records A ns"
proof -
  interpret C: unbounded_compaction n A src ns by (rule C)
  let ?ci = "tval (tcid n ns)"
  have O: "out = (?ci, compact_fold n ns ?ci adj)"
    unfolding out_def tpub_condense_def by (simp only: tick_simps tcompact(1))
  have q: "?ci ! (ns ! j) = j" if "j < length ns" for j
    unfolding tcid(1) by (rule cid_nth[OF D R that])
  show "fst out = ?ci" "length (fst out) = n" using O wpub_cid_len[of n ns] by simp_all
  show "\<And>i. i < length ns \<Longrightarrow> fst out ! (ns ! i) = i" by (simp only: O fst_conv q)
  show "fst (snd out) = weighted_records A ns" unfolding O snd_conv
    by (rule C.weighted_records_ram) (blast intro: Adj, erule q, erule R)
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms tpub_condense_bind tpub_condense_core_ready}) then
    writeln "Public condense connector and compact arc equality are oracle-free"
    else error "Oracle dependency in public condense connector";
\<close>



(* Source: FrontWork/Public_Restore.thy *)
section \<open>Restoring compact public results to original vertex IDs\<close>


text \<open>Flag and label arrays are separate. Tag zero represents rejected
  input, one a negative cycle, two overflow, and three distances.\<close>

type_synonym wpub_dists = "bool list \<times> int list"
type_synonym wpub_result = "nat \<times> wpub_dists"
abbreviation "wpub_dists_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a mlab_assn TY"
abbreviation "wpub_result_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wpub_dists_assn TY"

definition wpub_project :: "wpub_dists \<Rightarrow> nat \<Rightarrow> int option" where
  "wpub_project D i = (if fst D ! i then Some (snd D ! i) else None)"

definition wpub_observe :: "wpub_result \<Rightarrow> shortest_path_result option" where
  "wpub_observe z = (case z of (tag,ds) \<Rightarrow>
     if tag = 0 then None else if tag = 1 then Some Negative_Cycle else if tag = 2 then Some Overflow
     else Some (Distances (map (wpub_project ds) [0..<length (fst ds)])))"

definition wpub_restore_at :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> wpub_dists
  \<Rightarrow> nat \<Rightarrow> wpub_dists \<Rightarrow> (wpub_dists,ecost) nrest" where
  "wpub_restore_at TY mk cid src i out = (case (src,out) of ((has,labels),(om,ol)) \<Rightarrow> doN {
    reach \<leftarrow> mop_array_nth mk i;
    MIf reach (doN {
      j \<leftarrow> mop_array_nth cid i;
      finite \<leftarrow> mop_array_nth has j;
      MIf finite (doN {
        x \<leftarrow> mop_array_nth labels j;
        om \<leftarrow> mop_array_upd om i True;
        ol \<leftarrow> mop_array_upd ol i x;
        RETURN (om,ol) }) (RETURN (om,ol)) }) (RETURN (om,ol)) })"

definition wpub_restore_dist :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> wpub_dists
  \<Rightarrow> (wpub_dists,ecost) nrest" where
  "wpub_restore_dist TY n mk cid src = doN {
    om \<leftarrow> mop_array_new bool1_assn False n;
    ol \<leftarrow> wmsetup_labels TY n;
    wfor TY 0 n (wpub_restore_at TY mk cid src) (om,ol) }"

definition wpub_drop_dists :: "'l::len2 itself \<Rightarrow> wpub_dists \<Rightarrow> (unit,ecost) nrest" where
  "wpub_drop_dists TY src = (case src of (has,labels) \<Rightarrow> doN {
     mop_free has; mop_free labels; RETURN () })"

sepref_register "wpub_drop_dists TYPE('l::len2)"

sepref_def wpub_drop_dists_impl is "PR_CONST (wpub_drop_dists TYPE('l::len2))"
  :: "(wpub_dists_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wpub_drop_dists_def by sepref

definition wpub_restore :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> wpub_result
    \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_restore TY n mk cid z = (case z of (tag,src) \<Rightarrow> doN {
      ASSERT (3 < max_snat LENGTH('l));
      copy \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 3;
      r \<leftarrow> MIf copy
        (doN {
          ds \<leftarrow> wpub_restore_dist TY n mk cid src;
          wpub_drop_dists TY src;
          mop_free mk;
          mop_free cid;
          RETURN (tag,ds) })
        (doN { mop_free mk; mop_free cid; RETURN (tag,src) });
      RETURN r })"

sepref_register "wpub_restore_at TYPE('l::len2)" "wpub_restore_dist TYPE('l::len2)" "wpub_restore TYPE('l::len2)"

sepref_def wpub_restore_at_impl is "uncurry4 (PR_CONST (wpub_restore_at TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wpub_dists_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_dists_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_dists_assn TYPE('l)"
  unfolding PR_CONST_def wpub_restore_at_def by sepref

sepref_def wpub_restore_dist_impl is "uncurry3 (PR_CONST (wpub_restore_dist TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (wpub_dists_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_dists_assn TYPE('l)"
  unfolding PR_CONST_def wpub_restore_dist_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_restore_impl is "uncurry3 (PR_CONST (wpub_restore TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (mnat_assn TYPE('l))\<^sup>d
      *\<^sub>a (wpub_result_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_restore_def
  apply (annot_snat_const "TYPE('l)")
  by sepref



(* Source: FrontWork/Public_Restore_Spec.thy *)


definition Kpub_rest :: "(char list,nat) acost" where
  "Kpub_rest = mop_array_nth_cost + (mop_array_upd_cost + (for_it_cost + (for_exit_cost +
    (cost'_narray_new 1 + (cost ''icmp_eq'' 1 + cost ''if'' 1)))))"

lemma Kpub_rest_parts:
  "mop_array_nth_cost \<le> Kpub_rest" "mop_array_upd_cost \<le> Kpub_rest"
  "for_it_cost \<le> Kpub_rest" "for_exit_cost \<le> Kpub_rest" "cost'_narray_new 1 \<le> Kpub_rest"
  "cost ''icmp_eq'' 1 \<le> Kpub_rest" "cost ''if'' 1 \<le> Kpub_rest"
  unfolding Kpub_rest_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_rest: "wfR2 Kpub_rest"
  unfolding Kpub_rest_def for_it_cost_def for_exit_cost_def by simp

definition wpub_restore_next where
  "wpub_restore_next mk cid src i out =
    (if mk ! i \<and> fst src ! (cid ! i)
     then ((fst out)[i := True],(snd out)[i := snd src ! (cid ! i)])
     else out)"

lemma wpub_restore_at_spec:
  assumes I: "i < length mk" "i < length cid" "i < length (fst out)" "i < length (snd out)"
    and J: "mk ! i \<Longrightarrow> cid ! i < length (fst src)" "mk ! i \<Longrightarrow> cid ! i < length (snd src)"
  shows "wpub_restore_at TYPE('l::len2) mk cid src i out \<le> SPECT
    (emb (\<lambda>r. r = wpub_restore_next mk cid src i out) (lift_acost (8 *m Kpub_rest)))"
proof -
  obtain has labels om ol where D: "src = (has,labels)" "out = (om,ol)" by (cases src; cases out) auto
  let ?C = Kpub_rest
  let ?P = "\<lambda>r. r = wpub_restore_next mk cid src i out"
  let ?j = "cid ! i"
  let ?copy = "doN {
     x \<leftarrow> mop_array_nth labels ?j;
     om' \<leftarrow> mop_array_upd om i True;
     ol' \<leftarrow> mop_array_upd ol i x;
     RETURN (om',ol') }"
  have reach: "mop_array_nth mk i \<le> SPECT (emb (\<lambda>x. x = mk ! i) (lift_acost (1 *m ?C)))"
    by (rule nth_K[OF I(1) Kpub_rest_parts(1)])
  have id: "mop_array_nth cid i \<le> SPECT (emb (\<lambda>x. x = ?j) (lift_acost (1 *m ?C)))"
    by (rule nth_K[OF I(2) Kpub_rest_parts(1)])
  have B: "MIf (has ! ?j) ?copy (RETURNT out) \<le> SPECT (emb ?P (lift_acost ((3+1) *m ?C)))"
    if T: "mk ! i"
  proof (rule mif_K[OF _ _ Kpub_rest_parts(7)])
    assume F: "has ! ?j"
    have lab: "?j < length labels" using J(2)[OF T] by (simp add: D)
    have fit: "i < length om" "i < length ol" using I(3,4) by (simp_all add: D)
    have C: "?copy \<le> SPECT (emb ?P (lift_acost ((1+(1+(1+0))) *m ?C)))"
      apply (rule spec_bindK[OF nth_K[OF lab Kpub_rest_parts(1)]], hypsubst)
      apply (rule spec_bindK[OF spec_oneK[OF array_upd_spec[OF fit(1)] Kpub_rest_parts(2)]], hypsubst)
      apply (rule spec_bindK[OF spec_oneK[OF array_upd_spec[OF fit(2)] Kpub_rest_parts(2)]], hypsubst)
      by (rule spec_retK) (simp add: wpub_restore_next_def D T F)
    have e: "1+(1+(1+0::nat)) = 3" by simp
    show "?copy \<le> SPECT (emb ?P (lift_acost (3 *m ?C)))" by (rule C[unfolded e])
  next
    assume nf: "\<not> has ! ?j"
    show "RETURNT out \<le> SPECT (emb ?P (lift_acost (3 *m ?C)))"
      apply (rule spec_retK)
      using nf by (simp add: wpub_restore_next_def D)
  qed

  have H: "(doN { j \<leftarrow> mop_array_nth cid i;
      b \<leftarrow> mop_array_nth has j;
      MIf b (doN {
        x \<leftarrow> mop_array_nth labels j;
        om' \<leftarrow> mop_array_upd om i True;
        ol' \<leftarrow> mop_array_upd ol i x;
        RETURN (om',ol') }) (RETURN out) })
      \<le> SPECT (emb ?P (lift_acost ((1+(1+(3+1))) *m ?C)))"
    if T: "mk ! i"
  proof -
    have u: "?j < length has" using J(1)[OF T] by (simp add: D)
    show ?thesis
      apply (rule spec_bindK[OF id], hypsubst)
      apply (rule spec_bindK[OF nth_K[OF u Kpub_rest_parts(1)]], hypsubst)
      by (rule B[OF T])
  qed
  have F: "wpub_restore_at TYPE('l) mk cid src i out \<le> SPECT
      (emb ?P (lift_acost ((1+((1+(1+(3+1)))+1)) *m ?C)))"
    unfolding wpub_restore_at_def D prod.case
    apply (rule spec_bindK[OF reach], hypsubst)
    apply (rule mif_K[OF _ _ Kpub_rest_parts(7)])
    subgoal using H by (simp add: D)
    by (rule spec_retK) (simp add: wpub_restore_next_def D)
  have e: "1+((1+(1+(3+1)))+1::nat) = 8" by simp
  show ?thesis by (rule F[unfolded e])
qed


definition wpub_rest_inv where
  "wpub_rest_inv mk cid src n k out \<longleftrightarrow>
    length (fst out) = n \<and> length (snd out) = n \<and>
    (\<forall>v<n. wpub_project out v = (if v < k \<and> mk ! v then wpub_project src (cid ! v) else None))"

lemma wpub_rest_next_inv:
  assumes k: "k < n" and I: "wpub_rest_inv mk cid src n k out"
  shows "wpub_rest_inv mk cid src n (Suc k) (wpub_restore_next mk cid src k out)"
proof -
  have J: "length (fst out) = n" "length (snd out) = n"
    and i: "\<And>v. v < n \<Longrightarrow> wpub_project out v = (if v < k \<and> mk ! v then wpub_project src (cid ! v) else None)"
    using I unfolding wpub_rest_inv_def by auto
  have L: "length (fst (wpub_restore_next mk cid src k out)) = n"
    "length (snd (wpub_restore_next mk cid src k out)) = n"
    unfolding wpub_restore_next_def using J by simp_all
  have V: "wpub_project (wpub_restore_next mk cid src k out) v
        = (if v < Suc k \<and> mk ! v then wpub_project src (cid ! v) else None)" if "v < n" for v
  proof (cases "v = k")
    case True
    have N: "wpub_project out k = None" using i[OF k] by simp
    show ?thesis unfolding True using N k J
      by (cases "mk ! k"; cases "fst src ! (cid ! k)"; simp add: wpub_project_def wpub_restore_next_def)
  next
    case False
    then have V: "v < Suc k \<longleftrightarrow> v < k" by presburger
    have W: "wpub_project (wpub_restore_next mk cid src k out) v = wpub_project out v"
      using False by (simp add: wpub_project_def wpub_restore_next_def nth_list_update)
    show ?thesis unfolding W V by (rule i[OF that])
  qed
  show ?thesis unfolding wpub_rest_inv_def using L V by blast
qed

lemma wpub_restore_dist_spec:
  assumes n: "n < max_snat LENGTH('l::len2)" "length mk = n" "length cid = n"
    and J: "\<And>v. v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (fst src)"
      "\<And>v. v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (snd src)"
  shows "wpub_restore_dist TYPE('l) n mk cid src \<le> SPECT
    (emb (wpub_rest_inv mk cid src n n) (lift_acost ((11*n+3) *m Kpub_rest)))"
proof -
  let ?C = Kpub_rest
  let ?I = "wpub_rest_inv mk cid src n"
  let ?m = "replicate n False"
  let ?l = "replicate n (0::int)"
  have M: "mop_array_new bool1_assn False n \<le> SPECT (emb (\<lambda>x. x = ?m) (lift_acost ((n+1) *m ?C)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_rest_parts(5)]])
  have L: "wmsetup_labels TYPE('l) n \<le> SPECT (emb (\<lambda>x. x = ?l) (lift_acost ((n+1) *m ?C)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kpub_rest_parts(5)]])
  have W: "wfor TYPE('l) 0 n (wpub_restore_at TYPE('l) mk cid src) (?m,?l) \<le>
    SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 9::nat) [0..<n]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le n(1), where I="?I" and C="\<lambda>_. 8 *m ?C"])
    show "?I 0 (?m,?l)" by (simp add: wpub_rest_inv_def wpub_project_def)
    show "wfR2 (8 *m ?C)" for i by (rule wfR2_costmult[OF wfR2_Kpub_rest])
    show "for_exit_cost \<le> ?C" by (rule Kpub_rest_parts(4))
    have "8 *m ?C + for_it_cost \<le> (8 *m ?C) + (1 *m ?C)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kpub_rest_parts(3))
    then show "8 *m ?C + for_it_cost \<le> 9 *m ?C" unfolding costmult_add_left[symmetric] by simp
  next
    fix i x assume I: "0 \<le> i" "i < n" "?I i x"
    have F: "i < length mk" "i < length cid" "i < length (fst x)" "i < length (snd x)"
      using I n(2,3) by (simp_all add: wpub_rest_inv_def)
    show "wpub_restore_at TYPE('l) mk cid src i x \<le> SPECT (emb (?I (Suc i)) (lift_acost (8 *m ?C)))"
    proof (rule spec_postK[OF wpub_restore_at_spec[OF F J(1)[OF I(2)] J(2)[OF I(2)]]])
      fix y assume y: "y = wpub_restore_next mk cid src i x"
      show "?I (Suc i) y" unfolding y by (rule wpub_rest_next_inv[OF I(2,3)])
    qed
  qed
  have e: "11*n+3 = (n+1) + ((n+1)+(9*n+1))" by presburger
  show ?thesis unfolding wpub_restore_dist_def e
    apply (rule spec_bindK[OF M], hypsubst)
    apply (rule spec_bindK[OF L], hypsubst)
    using W by (simp add: sum_list_triv mult.commute)
qed


lemma wpub_restore_dist_observe:
  assumes I: "wpub_rest_inv mk cid src n n ds"
    and J: "\<And>v. v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (fst src)"
  shows "wpub_observe (3,ds) =
      Some (rrestore n mk cid (Distances (map (wpub_project src) [0..<length (fst src)])))"
proof -
  have N: "length (fst ds) = n" and E: "\<And>v. v < n \<Longrightarrow>
      wpub_project ds v = (if mk ! v then wpub_project src (cid ! v) else None)"
    using I by (auto simp: wpub_rest_inv_def)
  let ?src = "map (wpub_project src) [0..<length (fst src)]"
  have A: "map (wpub_project ds) [0..<n] =
      map (\<lambda>v. if mk ! v then ?src ! (cid ! v) else None) [0..<n]"
  proof (rule map_cong[OF refl])
    fix v assume v: "v \<in> set [0..<n]"
    have V: "v < n" using v by simp
    show "wpub_project ds v = (if mk ! v then ?src ! (cid ! v) else None)"
      unfolding E[OF V] using J[OF V] by (cases "mk ! v") (simp_all add: nth_map)
  qed
  show ?thesis unfolding wpub_observe_def rrestore_def N prod.case shortest_path_result.case by (simp add: A)
qed

lemma wpub_drop_dists_ret: "wpub_drop_dists TY x = RETURNT ()"
  by (cases x) (simp add: wpub_drop_dists_def mop_free_def nres_bind_left_identity)

theorem wpub_restore_simr:
  assumes z: "wpub_observe z = Some r" "fst z \<in> {1,2,3}"
    and n: "n < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)" "length mk = n" "length cid = n"
    and J: "\<And>v. fst z = 3 \<Longrightarrow> v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (fst (snd z))"
      "\<And>v. fst z = 3 \<Longrightarrow> v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (snd (snd z))"
  shows "simr (\<lambda>x y. wpub_observe x = y) (5 *m Kpub_rest)
    (trestore n mk cid r) (wpub_restore TYPE('l) n mk cid z)"
proof -
  obtain tag src where Z: "z = (tag,src)" by (cases z)
  let ?P = "\<lambda>x. wpub_observe x = Some (rrestore n mk cid r)"
  let ?C = Kpub_rest
  let ?N = "11*n+3"
  let ?yes = "doN {
          ds \<leftarrow> wpub_restore_dist TYPE('l) n mk cid src;
          wpub_drop_dists TYPE('l) src;
          mop_free mk;
          mop_free cid;
          RETURN (tag,ds) }"
  let ?no = "doN { mop_free mk; mop_free cid; RETURN (tag,src) }"
  have F: "MIf (tag=3) ?yes ?no \<le> SPECT (emb ?P (lift_acost ((?N+1) *m ?C)))"
  proof (rule mif_K[OF _ _ Kpub_rest_parts(7)])
    assume t: "tag=3"
    have fz: "fst z = 3" using Z t by simp
    have D: "wpub_restore_dist TYPE('l) n mk cid src \<le> SPECT
        (emb (wpub_rest_inv mk cid src n n) (lift_acost (?N *m ?C)))"
      by (rule wpub_restore_dist_spec[OF n(1,3,4) J(1)[OF fz, unfolded Z snd_conv] J(2)[OF fz, unfolded Z snd_conv]])
    have R: "r = Distances (map (wpub_project src) [0..<length (fst src)])"
      using z(1) unfolding Z t wpub_observe_def prod.case by simp
    have "?yes \<le> SPECT (emb ?P (lift_acost ((?N+0) *m ?C)))"
      unfolding wpub_drop_dists_ret mop_free_def nres_bind_left_identity
      apply (rule spec_bindK[OF D])
      apply (rule spec_retK[where n=0])
      unfolding R t
      by (rule wpub_restore_dist_observe[OF _ J(1)[OF fz, unfolded Z snd_conv]]) assumption
    then show "?yes \<le> SPECT (emb ?P (lift_acost (?N *m ?C)))" by simp
  next
    assume t: "tag \<noteq> 3"
    have tags: "tag=1 \<or> tag=2" using z(2) unfolding Z fst_conv using t by auto
    have "?P (tag,src)" using z(1) tags unfolding Z wpub_observe_def prod.case
      by (auto simp: rrestore_def)
    then show "?no \<le> SPECT (emb ?P (lift_acost (?N *m ?C)))"
      unfolding mop_free_def nres_bind_left_identity by (rule spec_retK)
  qed
  have c: "1 + ((?N+1)+0) \<le> (3*n+1)*5" by presburger
  show ?thesis unfolding simr_def Z wpub_restore_def prod.case trestore_eq tick_simps costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF n(2)])
     apply (rule spec_bindK[OF specc2_K[OF Kpub_rest_parts(6)]], hypsubst)
     apply (rule spec_bindK[OF F])
     apply (rule spec_retK[where n=0], assumption)
    by (rule c)
qed

lemmas wpub_restore_llvm =
  llvm_costed_refinement[OF wpub_restore_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_restore_simr[unfolded simr_def]]

lemma wfR2_Kpub_restore: "wfR2 (5 *m Kpub_rest)"
  by (rule wfR2_costmult[OF wfR2_Kpub_rest])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_restore_at_spec wpub_restore_dist_spec
       wpub_restore_dist_observe wpub_restore_simr wpub_restore_llvm wfR2_Kpub_restore}) then
    writeln "Public restoration refinement is oracle-free" else error "Oracle dependency in public restore";
\<close>



(* Source: FrontWork/Public_Restore_Call.thy *)
section \<open>Restoration from the counted compact names\<close>


lemma tpub_cid_len: "length (tval (tcid n ns)) = n"
proof -
  let ?F = "\<lambda>i (c::nat list). c[ns ! i := i]"
  have L: "length (fold ?F js c) = length c" for js c
    by (induction js arbitrary: c) simp_all
  show ?thesis unfolding tcid(1) L by simp
qed

lemma tpub_cid_guard:
  assumes D: "distinct ns" and R: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and M: "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
    and v: "v < n" "mk ! v"
  shows "tval (tcid n ns) ! v < length ns"
proof -
  have "v \<in> set ns" using M[OF v(1)] v(2) by simp
  then obtain j where j: "j < length ns" "v = ns ! j" by (auto simp: in_set_conv_nth)
  have "tval (tcid n ns) ! v = j" unfolding j(2) tcid(1) by (rule cid_nth[OF D R j(1)])
  then show ?thesis using j(1) by simp
qed

lemma wpub_restore_call_simr:
  assumes z: "wpub_observe z = Some r" "fst z \<in> {1,2,3}"
    and n: "n < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)" "length mk = n"
    and D: "distinct ns" and R: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and M: "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
    and L: "fst z=3 \<Longrightarrow> length (fst (snd z)) = length ns"
      "fst z=3 \<Longrightarrow> length (snd (snd z)) = length ns"
  shows "simr (\<lambda>x y. wpub_observe x = y) (5 *m Kpub_rest)
    (trestore n mk (tval (tcid n ns)) r) (wpub_restore TYPE('l) n mk (tval (tcid n ns)) z)"
proof (rule wpub_restore_simr[OF z n tpub_cid_len])
  fix v
  assume t: "fst z=3" and v: "v < n" "mk ! v"
  show "tval (tcid n ns) ! v < length (fst (snd z))"
    unfolding L(1)[OF t] by (rule tpub_cid_guard[OF D R M v])
next
  fix v
  assume t: "fst z=3" and v: "v < n" "mk ! v"
  show "tval (tcid n ns) ! v < length (snd (snd z))"
    unfolding L(2)[OF t] by (rule tpub_cid_guard[OF D R M v])
qed

lemmas wpub_restore_call_llvm =
  llvm_costed_refinement[OF wpub_restore_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_restore_call_simr[unfolded simr_def]]

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms tpub_cid_guard wpub_restore_call_llvm}) then
    writeln "Public restoration caller is oracle-free" else error "Oracle dependency in public restore";
\<close>



(* Source: FrontWork/Public_Entry.thy *)
section \<open>The public entry point with a typed compact core callback\<close>



type_synonym wpub_core_cb = "nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> (wpub_result,ecost) nrest"

definition wpub_rejected :: "'l::len2 itself \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_rejected TY = doN {
     mk \<leftarrow> mop_array_new bool1_assn False 0;
     ds \<leftarrow> wmsetup_labels TY 0;
     RETURN (0,mk,ds) }"

definition wpub_entry_valid :: "'l::len2 itself \<Rightarrow> wpub_core_cb \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    arc list \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_entry_valid TY core n m s A = doN {
     (ns,mk,adj) \<leftarrow> wpub_prepare TY n m s A;
     (adj,N,cid,M,C) \<leftarrow> wpub_condense TY n ns adj;
     vforget ns;
     wdown_free TY n adj;
     z \<leftarrow> core N M C;
     mop_free C;
     wpub_restore TY n mk cid z }"

definition wpub_entry :: "'l::len2 itself \<Rightarrow> wpub_core_cb \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    arc list \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_entry TY core n m s A = doN {
     ok \<leftarrow> wpub_input TY n m s A;
     MIf ok (wpub_entry_valid TY core n m s A) (wpub_rejected TY) }"

context
  fixes core :: wpub_core_cb and core_impl
  assumes core_rule [sepref_fr_rules]:
    "(uncurry2 core_impl, uncurry2 (PR_CONST core)) \<in>
     (snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a
      wpub_result_assn TYPE('l)"
begin

sepref_register "PR_CONST core" "wpub_entry_valid TYPE('l::len2) core" "wpub_entry TYPE('l::len2) core"

sepref_def wpub_entry_valid_impl is "uncurry3 (PR_CONST (wpub_entry_valid TYPE('l::len2) core))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  supply dyn_free[OF is_init_medge, sepref_frame_free_rules]
  unfolding PR_CONST_def wpub_entry_valid_def
  apply (subst PR_CONST_def[of core,symmetric])
  by sepref

sepref_def wpub_entry_impl is "uncurry3 (PR_CONST (wpub_entry TYPE('l::len2) core))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_entry_def wpub_rejected_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

end



(* Source: CoreWork/Public_CSR.thy *)
section \<open>Stable CSR construction for the public core\<close>


type_synonym wcr_out = "nat list \<times> nat list \<times> nat list"
type_synonym wcr_flat = "nat \<times> wcr_out"
type_synonym wcr_fill_state = "nat list option list \<times> wcr_flat"

abbreviation "wcr_out_assn TY \<equiv> cpnat_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpnat_assn TY"
abbreviation "wcr_flat_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wcr_out_assn TY"
abbreviation "wcr_fill_assn TY \<equiv> bk_assn TY \<times>\<^sub>a wcr_flat_assn TY"

definition wcr_group_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list option list \<times> nat
    \<Rightarrow> (nat list option list \<times> nat,ecost) nrest" where
  "wcr_group_at TY keys i state = (case state of (bk,_) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth keys i;
     wpub_append TY v i bk })"

definition wcr_group :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list
    \<Rightarrow> (nat list option list,ecost) nrest" where
  "wcr_group TY n m keys = doN {
     bk \<leftarrow> wonew TY n;
     (bk,_) \<leftarrow> wfor TY 0 m (wcr_group_at TY keys) (bk,0);
     RETURN bk }"

definition wcr_write_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wcr_flat
    \<Rightarrow> (wcr_flat,ecost) nrest" where
  "wcr_write_at TY other row j state = (case state of (p,st,dest,ids) \<Rightarrow> doN {
     eid \<leftarrow> mop_dnth row j;
     v \<leftarrow> mop_array_nth other eid;
     dest \<leftarrow> mop_array_upd dest p v;
     ids \<leftarrow> mop_array_upd ids p eid;
     ASSERT (p+1 < max_snat LENGTH('l));
     p \<leftarrow> SPECc2 ''add'' (+) p 1;
     RETURN (p,st,dest,ids) })"

definition wcr_fill_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wcr_fill_state
    \<Rightarrow> (wcr_fill_state,ecost) nrest" where
  "wcr_fill_at TY other i state = (case state of (bk,p,st,dest,ids) \<Rightarrow> doN {
     (row,bk) \<leftarrow> mop_oarray_extract bk i;
     st \<leftarrow> mop_array_upd st i p;
     sz \<leftarrow> mop_dlen row;
     out \<leftarrow> wfor TY 0 sz (wcr_write_at TY other row) (p,st,dest,ids);
     vforget row;
     RETURN (bk,out) })"

definition wpub_rows :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> (wcr_out,ecost) nrest" where
  "wpub_rows TY n m keys other = doN {
     bk \<leftarrow> wcr_group TY n m keys;
     ASSERT (n+1 < max_snat LENGTH('l));
     nn \<leftarrow> SPECc2 ''add'' (+) n 1;
     st \<leftarrow> mop_array_new (snat_assn' TY) 0 nn;
     dest \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     ids \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     (bk,p,st,dest,ids) \<leftarrow> wfor TY 0 n (wcr_fill_at TY other) (bk,0,st,dest,ids);
     mop_oarray_free bk;
     st \<leftarrow> mop_array_upd st n p;
     RETURN (st,dest,ids) }"

sepref_register "wcr_group_at TYPE('l::len2)" "wcr_group TYPE('l::len2)" "wcr_write_at TYPE('l::len2)"
  "wcr_fill_at TYPE('l::len2)" "wpub_rows TYPE('l::len2)"

sepref_def wcr_group_impl is "uncurry2 (PR_CONST (wcr_group TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wcr_group_def wcr_group_at_def wpub_append_def wonew_def wonb_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcr_write_at_impl is "uncurry3 (PR_CONST (wcr_write_at TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wcr_flat_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wcr_flat_assn TYPE('l)"
  unfolding PR_CONST_def wcr_write_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcr_fill_at_impl is "uncurry2 (PR_CONST (wcr_fill_at TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wcr_fill_assn TYPE('l))\<^sup>d
        \<rightarrow>\<^sub>a wcr_fill_assn TYPE('l)"
  unfolding PR_CONST_def wcr_fill_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_rows_impl is "uncurry3 (PR_CONST (wpub_rows TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a wcr_out_assn TYPE('l)"
  unfolding PR_CONST_def wpub_rows_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref



(* Source: CoreWork/Public_CSR_Group.thy *)


abbreviation "wcr_buckets n keys i \<equiv> bucket ((!) keys) id n [0..<i]"

lemma wcr_group_step:
  assumes K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
    and i: "i < length keys"
  shows "wcr_buckets n keys (Suc i) =
    (wcr_buckets n keys i)[keys ! i := wcr_buckets n keys i ! (keys ! i) @ [i]]"
proof (rule nth_equalityI)
  show "length (wcr_buckets n keys (Suc i)) =
    length ((wcr_buckets n keys i)[keys ! i := wcr_buckets n keys i ! (keys ! i) @ [i]])"
    by (simp add: bucket_length)
next
  fix u assume u: "u < length (wcr_buckets n keys (Suc i))"
  have u': "u<n" using u by (simp add: bucket_length)
  have kn: "keys ! i < n" by (rule K[OF i])
  have a: "keys ! j < n" if "j \<in> set [0..<Suc i]" for j using that i by (intro K) (auto intro: less_trans)
  have b: "keys ! j < n" if "j \<in> set [0..<i]" for j using that i by (intro K) (auto intro: less_trans)
  have x: "wcr_buckets n keys (Suc i) ! u = filter (\<lambda>j. keys ! j = u) [0..<Suc i]"
    using bucket_nth[where xs="[0..<Suc i]" and kf="(!) keys" and f=id, OF _ u'] a by simp
  have y: "wcr_buckets n keys i ! u = filter (\<lambda>j. keys ! j = u) [0..<i]"
    using bucket_nth[where xs="[0..<i]" and kf="(!) keys" and f=id, OF _ u'] b by simp
  have z: "wcr_buckets n keys i ! (keys ! i) = filter (\<lambda>j. keys ! j = keys ! i) [0..<i]"
    using bucket_nth[where xs="[0..<i]" and kf="(!) keys" and f=id, OF _ kn] b by simp
  show "wcr_buckets n keys (Suc i) ! u =
    (wcr_buckets n keys i)[keys ! i := wcr_buckets n keys i ! (keys ! i) @ [i]] ! u"
    unfolding x by (cases "keys ! i = u") (simp_all add: y z bucket_length nth_list_update kn u')
qed

lemma wcr_group_row_le:
  assumes K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n" and i: "i \<le> length keys" and u: "u<n"
  shows "length (wcr_buckets n keys i ! u) \<le> i"
proof -
  have b: "keys ! j < n" if "j \<in> set [0..<i]" for j using that i by (intro K) (auto intro: less_le_trans)
  have y: "wcr_buckets n keys i ! u = filter (\<lambda>j. keys ! j = u) [0..<i]"
    using bucket_nth[where xs="[0..<i]" and kf="(!) keys" and f=id, OF _ u] b by simp
  show ?thesis unfolding y using length_filter_le[of "\<lambda>j. keys ! j = u" "[0..<i]"] by simp
qed

lemma wcr_group_at_spec:
  assumes i: "i < length keys" and k: "keys ! i < length bk"
    and fit: "length (bk ! (keys ! i)) + length (bk ! (keys ! i)) + 1 < max_snat LENGTH('l::len2)"
  shows "wcr_group_at TYPE('l) keys i (map Some bk,dummy) \<le> SPECT
    (emb (\<lambda>x. x = (map Some (bk[keys ! i := bk ! (keys ! i) @ [i]]),keys ! i))
      (lift_acost (mop_array_nth_cost + blk_bp)))"
  unfolding wcr_group_at_def prod.case
  by (rule spec_bind[OF wix_array_nth_spec[OF i]], hypsubst, rule wpub_append_spec[OF k fit])

lemma wcr_group_loop:
  assumes m: "m = length keys" "m < max_snat LENGTH('l::len2)" "2 * m + 1 < max_snat LENGTH('l)"
    and K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "wfor TYPE('l) 0 m (wcr_group_at TYPE('l) keys) (map Some (replicate n []),0) \<le> SPECT
    (emb (\<lambda>r. fst r = map Some (edge_rows n keys)) (lift_acost ((m+1) *m Kpub_bucket)))"
proof -
  let ?B = "\<lambda>i. wcr_buckets n keys i"
  let ?I = "\<lambda>i b. fst (b :: _ \<times> nat) = map Some (?B i)"
  let ?c = "mop_array_nth_cost + blk_bp"
  have L: "wfor TYPE('l) 0 m (wcr_group_at TYPE('l) keys) (map Some (replicate n []),0) \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<m]) + 1) *m Kpub_bucket)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. ?c"])
    show "?I 0 (map Some (replicate n []),0)" by (simp add: bucket_def)
    show "wfR2 ?c" using wfR2_blk_bp_pub by simp
    show "?c + for_it_cost \<le> 1 *m Kpub_bucket" using Kpub_bucket_parts(4) by (simp only: costmult_one)
    show "for_exit_cost \<le> Kpub_bucket" by (rule Kpub_bucket_parts(3))
  next
    fix i bs assume i: "0 \<le> i" "i < m" and I: "?I i bs"
    obtain bk d where R: "bs = (map Some (?B i),d)" using I by (cases bs) auto
    have j: "i < length keys" using i m(1) by simp
    have u: "keys ! i < n" by (rule K[OF j])
    have xl: "keys ! i < length (?B i)" using u by (simp add: bucket_length)
    have l: "length (?B i ! (keys ! i)) \<le> i" by (rule wcr_group_row_le[OF K less_imp_le[OF j] u])
    have b: "length (?B i ! (keys ! i)) \<le> m" using l i by simp
    have fit: "length (?B i ! (keys ! i)) + length (?B i ! (keys ! i)) + 1 < max_snat LENGTH('l)"
      by (rule le_less_trans[OF _ m(3)]) (use add_le_mono[OF b b] in \<open>simp add: mult_2\<close>)
    have E: "?B (Suc i) = (?B i)[keys ! i := ?B i ! (keys ! i) @ [i]]"
      by (rule wcr_group_step[OF K j])
    show "wcr_group_at TYPE('l) keys i bs \<le> SPECT (emb (?I (Suc i)) (lift_acost ?c))"
      unfolding R by (rule spec_postK[OF wcr_group_at_spec[OF j xl fit]]) (simp only: fst_conv E)
  qed
  show ?thesis using L by (simp add: sum_list_triv m(1) bucket_rows[OF K])
qed

lemma wcr_group_spec:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and m: "m = length keys" "m < max_snat LENGTH('l)" "2 * m + 1 < max_snat LENGTH('l)"
    and K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "wcr_group TYPE('l) n m keys \<le> SPECT (emb (\<lambda>r. r = map Some (edge_rows n keys))
     (lift_acost (((2*n+2)+(m+1)) *m Kpub_bucket)))"
proof -
  have G: "wfor TYPE('l) 0 m (wcr_group_at TYPE('l) keys) (map Some (replicate n []),0) \<le> SPECT
    (emb (\<lambda>r. fst r = map Some (edge_rows n keys)) (lift_acost ((m+1) *m Kpub_bucket)))"
    by (rule wcr_group_loop[OF m]) (erule K)
  show ?thesis unfolding wcr_group_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wonew_spec[OF n Kpub_bucket_parts(1,3,2)]], hypsubst)
     apply (rule spec_bindK[OF G])
     apply (simp only: split_beta)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed



(* Source: CoreWork/Public_CSR_Fill.thy *)


definition Kcr :: "(char list,nat) acost" where
  "Kcr = Kpub_bucket + (mop_array_nth_cost + (mop_array_upd_cost +
    (cost ''add'' 1 + (cost'_narray_new 1 + (for_it_cost + for_exit_cost)))))"

lemma Kcr_parts:
  "Kpub_bucket \<le> Kcr" "mop_array_nth_cost \<le> Kcr" "mop_array_upd_cost \<le> Kcr" "cost ''add'' 1 \<le> Kcr"
  "cost'_narray_new 1 \<le> Kcr" "for_it_cost \<le> Kcr" "for_exit_cost \<le> Kcr"
  unfolding Kcr_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kcr:
  "wfR2 Kcr" unfolding Kcr_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_Kpub_bucket)

lemma wcr_iter_K: "a *m Kcr + for_it_cost \<le> (a+1) *m Kcr"
  unfolding costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl Kcr_parts(6)])

lemma wcr_dnth_K:
  "j < length A \<Longrightarrow> mop_dnth A j \<le> SPECT (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kcr)))"
  by (rule spec_oneK[OF Radix_W.dnth_spec Kcr_parts(2)])

lemma wcr_nth_K:
  "j < length A \<Longrightarrow> mop_array_nth A j \<le> SPECT (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kcr)))"
  by (rule spec_oneK[OF wix_array_nth_spec Kcr_parts(2)])

lemma wcr_set_K:
  "j < length A \<Longrightarrow> mop_array_upd A j x \<le> SPECT
    (emb (\<lambda>r. r = A[j := x]) (lift_acost (1 *m Kcr)))"
  by (rule spec_oneK[OF array_upd_spec Kcr_parts(3)])

lemma wcr_write_spec:
  assumes j: "j < length row" "row ! j < length other"
    and p: "p < length dest" "p < length ids" "p+1 < max_snat LENGTH('l::len2)"
  shows "wcr_write_at TYPE('l) other row j (p,st,dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (p+1,st,dest[p := other ! (row ! j)],ids[p := row ! j])) (lift_acost (5 *m Kcr)))"
proof -
  have X: "wcr_write_at TYPE('l) other row j (p,st,dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (p+1,st,dest[p := other ! (row ! j)],ids[p := row ! j])) (lift_acost ((1+(1+(1+(1+(1+0))))) *m Kcr)))"
    unfolding wcr_write_at_def prod.case
    apply (rule spec_bindK[OF wcr_dnth_K[OF j(1)]], hypsubst)
    apply (rule spec_bindK[OF wcr_nth_K[OF j(2)]], hypsubst)
    apply (rule spec_bindK[OF wcr_set_K[OF p(1)]], hypsubst)
    apply (rule spec_bindK[OF wcr_set_K[OF p(2)]], hypsubst)
    apply (rule spec_assertK[OF p(3)])
    apply (rule spec_bindK[OF specc2_K[OF Kcr_parts(4)]], hypsubst)
    by (rule spec_retK[where n=0], rule refl)
  have E: "1+(1+(1+(1+(1+0)))) = (5::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

lemma wcr_write_row:
  assumes H: "\<And>v. v \<in> set row \<Longrightarrow> v < length other"
    and p: "p+length row \<le> length dest" "p+length row \<le> length ids" "p+length row < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 (length row) (wcr_write_at TYPE('l) other row) (p,st,dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (p+length row,st,cp_segment p (map ((!) other) row) dest,cp_segment p row ids))
      (lift_acost ((6 * length row + 1) *m Kcr)))"
proof -
  let ?k = "length row"
  let ?D = "\<lambda>i. cp_segment p (map ((!) other) (take i row)) dest"
  let ?E = "\<lambda>i. cp_segment p (take i row) ids"
  let ?I = "\<lambda>i x. x = (p+i,st,?D i,?E i)"
  have n: "?k < max_snat LENGTH('l)" using p(3) by linarith
  have S: "wfor TYPE('l) 0 ?k (wcr_write_at TYPE('l) other row) (p,st,dest,ids) \<le> SPECT
       (emb (?I ?k) (lift_acost ((sum_list (map (\<lambda>_. 6::nat) [0..<?k]) + 1) *m Kcr)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. 5 *m Kcr"])
    show "?I 0 (p,st,dest,ids)" by simp
    show "wfR2 (5 *m Kcr)" by (rule wfR2_costmult[OF wfR2_Kcr])
    show "for_exit_cost \<le> Kcr" by (rule Kcr_parts(7))
    show "5 *m Kcr + for_it_cost \<le> 6 *m Kcr" using wcr_iter_K[of "5::nat"] by simp
  next
    fix j x assume j: "0 \<le> j" "j < ?k" and x: "?I j x"
    have t: "length (take j row) = j" using j by simp
    have D: "p+j < length dest" "p+j < length ids" "(p+j)+1 < max_snat LENGTH('l)"
      using j(2) p by linarith+
    have O: "p+j < length (?D j)" "p+j < length (?E j)"
      using D(1,2) by (simp_all add: cp_segment_length t)
    have E: "?D (Suc j) = (?D j)[p+j := other ! (row ! j)]"
      unfolding take_Suc_conv_app_nth[OF j(2)] map_append list.map
      using cp_segment_snoc[of p "map ((!) other) (take j row)" dest "other ! (row ! j)"] D(1) t by simp
    have F: "?E (Suc j) = (?E j)[p+j := row ! j]"
      unfolding take_Suc_conv_app_nth[OF j(2)]
      using cp_segment_snoc[of p "take j row" ids "row ! j"] D(2) t by simp
    show "wcr_write_at TYPE('l) other row j x \<le> SPECT (emb (?I (Suc j)) (lift_acost (5 *m Kcr)))"
      using wcr_write_spec[OF j(2) H[OF nth_mem[OF j(2)]] O D(3), of st]
      unfolding x E F by simp
  qed
  show ?thesis using S by (simp add: sum_list_triv mult.commute)
qed


lemma wcr_fill_at_spec:
  assumes i: "i < length bk" "bk ! i \<noteq> None" "i < length st"
    and row: "row = the (bk ! i)" and H: "\<And>v. v \<in> set row \<Longrightarrow> v < length other"
    and p: "p+length row \<le> length dest" "p+length row \<le> length ids" "p+length row < max_snat LENGTH('l::len2)"
  shows "wcr_fill_at TYPE('l) other i (bk,p,st,dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (bk[i := None],p+length row,st[i := p],cp_segment p (map ((!) other) row) dest,cp_segment p row ids))
      (lift_acost ((6 * length row + 3) *m Kcr)))"
proof -
  let ?k = "length row"
  let ?P = "\<lambda>x. x = (bk[i:=None],p+?k,st[i:=p],cp_segment p (map ((!) other) row) dest,cp_segment p row ids)"
  have W: "wfor TYPE('l) 0 ?k (wcr_write_at TYPE('l) other row) (p,st[i:=p],dest,ids) \<le> SPECT
    (emb (\<lambda>x. x = (p+?k,st[i:=p],cp_segment p (map ((!) other) row) dest,cp_segment p row ids))
      (lift_acost ((6 * ?k + 1) *m Kcr)))"
    by (rule wcr_write_row[OF _ p]) (erule H)
  have X: "wcr_fill_at TYPE('l) other i (bk,p,st,dest,ids) \<le> SPECT
      (emb ?P (lift_acost ((1+(1+(0+((6 * ?k + 1)+(0+0))))) *m Kcr)))"
    unfolding wcr_fill_at_def prod.case
    apply (rule spec_bindK[OF extract_K[OF i(1,2) Kcr_parts(2)]], hypsubst)
    apply (simp only: prod.case row[symmetric])
    apply (rule spec_bindK[OF wcr_set_K[OF i(3)]], hypsubst)
    apply (rule spec_bindK[OF dlen_K], hypsubst)
    apply (rule spec_bindK[OF W], hypsubst)
    apply (rule spec_bindK[OF vforget_K])
    by (rule spec_retK[where n=0], rule refl)
  have z: "1+(1+(0+((6 * ?k + 1)+(0+0)))) = 6 * ?k + 3" by simp
  show ?thesis by (rule X[unfolded z])
qed



(* Source: CoreWork/Public_Arc_Projection.thy *)


type_synonym wproj_out = "nat list \<times> nat list \<times> int list"
abbreviation "wproj_assn TY \<equiv> cpnat_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpint_assn TY"

definition wproj_at :: "arc list \<Rightarrow> nat \<Rightarrow> wproj_out \<Rightarrow> (wproj_out,ecost) nrest" where
  "wproj_at src i st = (case st of (ef,et,wl) \<Rightarrow> doN {
     (u,v,z) \<leftarrow> mop_dnth src i;
     ef \<leftarrow> mop_array_upd ef i u;
     et \<leftarrow> mop_array_upd et i v;
     wl \<leftarrow> mop_array_upd wl i z;
     RETURN (ef,et,wl) })"

definition wpub_proj :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> (wproj_out,ecost) nrest" where
  "wpub_proj TY m src = doN {
     ef \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     et \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     wl \<leftarrow> wmsetup_labels TY m;
     wfor TY 0 m (wproj_at src) (ef,et,wl) }"

definition wpub_raw_at :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wpub_raw_at wl eid i raw = doN {
     j \<leftarrow> mop_array_nth eid i;
     z \<leftarrow> mop_array_nth wl j;
     mop_array_upd raw i z }"

definition wpub_raw :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> (int list,ecost) nrest" where
  "wpub_raw TY m wl eid = doN {
     raw \<leftarrow> wmsetup_labels TY m;
     wfor TY 0 m (wpub_raw_at wl eid) raw }"

sepref_register "wpub_proj TYPE('l::len2)" "wpub_raw TYPE('l::len2)"

sepref_def wpub_proj_impl is "uncurry (PR_CONST (wpub_proj TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wproj_assn TYPE('l)"
  unfolding PR_CONST_def wpub_proj_def wproj_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_raw_impl is "uncurry2 (PR_CONST (wpub_raw TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpint_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a cpint_assn TYPE('l)"
  unfolding PR_CONST_def wpub_raw_def wpub_raw_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition tpub_proj :: "arc list \<Rightarrow> wproj_out tick" where
  "tpub_proj src = do {
     ef \<leftarrow> tmap 1 fst src;
     et \<leftarrow> tmap 1 (fst \<circ> snd) src;
     wl \<leftarrow> tmap 1 (snd \<circ> snd) src;
     tret (ef,et,wl) }"

lemma wproj_at_spec:
  assumes i: "i < length src" "i < length ef" "i < length et" "i < length wl"
    and arc: "src ! i = (u,v,z)"
  shows "wproj_at src i (ef,et,wl) \<le> SPECT
    (emb (\<lambda>r. r = (ef[i:=u],et[i:=v],wl[i:=z])) (lift_acost (4 *m Kcr)))"
proof -
  have X: "wproj_at src i (ef,et,wl) \<le> SPECT
    (emb (\<lambda>r. r = (ef[i:=u],et[i:=v],wl[i:=z])) (lift_acost ((1+(1+(1+(1+0)))) *m Kcr)))"
    unfolding wproj_at_def prod.case
    apply (rule spec_bindK[OF wcr_dnth_K[OF i(1)]], hypsubst)
    apply (simp only: arc prod.case)
    apply (rule spec_bindK[OF wcr_set_K[OF i(2)]], hypsubst)
    apply (rule spec_bindK[OF wcr_set_K[OF i(3)]], hypsubst)
    apply (rule spec_bindK[OF wcr_set_K[OF i(4)]], hypsubst)
    by (rule spec_retK[where n=0], rule refl)
  have E: "1+(1+(1+(1+0))) = (4::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

lemma wpub_raw_at_spec:
  assumes i: "i < length eid" "eid ! i < length wl" "i < length raw"
  shows "wpub_raw_at wl eid i raw \<le> SPECT
    (emb (\<lambda>r. r = raw[i:=wl ! (eid ! i)]) (lift_acost (3 *m Kcr)))"
proof -
  have X: "wpub_raw_at wl eid i raw \<le> SPECT
    (emb (\<lambda>r. r = raw[i:=wl ! (eid ! i)]) (lift_acost ((1+(1+1)) *m Kcr)))"
    unfolding wpub_raw_at_def
    apply (rule spec_bindK[OF wcr_nth_K[OF i(1)]], hypsubst)
    apply (rule spec_bindK[OF wcr_nth_K[OF i(2)]], hypsubst)
    by (rule wcr_set_K[OF i(3)])
  have E: "1+(1+1) = (3::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed



(* Source: CoreWork/Public_Arc_Projection_Spec.thy *)


lemma wproj_snoc:
  assumes i: "i < length xs" "i < length a"
  shows "(cp_segment 0 (map f (take i xs)) a)[i := f (xs ! i)] = cp_segment 0 (map f (take (Suc i) xs)) a"
proof -
  have len: "length (map f (take i xs)) = i" using i by simp
  show ?thesis unfolding take_Suc_conv_app_nth[OF i(1)] map_append list.map
    using cp_segment_snoc[where b=0 and xs="map f (take i xs)" and a=a and x="f (xs ! i)"] i(2)
    by (simp only: len add_0)
qed

lemma wproj_loop:
  assumes m: "m = length src" "m < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 m (wproj_at src) (replicate m 0,replicate m 0,replicate m 0) \<le> SPECT
    (emb (\<lambda>r. r = (map fst src,map (fst \<circ> snd) src,map (snd \<circ> snd) src))
      (lift_acost ((5 * m + 1) *m Kcr)))"
proof -
  let ?z = "replicate m (0::nat)"
  let ?zi = "replicate m (0::int)"
  let ?F = "\<lambda>i. cp_segment 0 (map fst (take i src)) ?z"
  let ?T = "\<lambda>i. cp_segment 0 (map (fst \<circ> snd) (take i src)) ?z"
  let ?W = "\<lambda>i. cp_segment 0 (map (snd \<circ> snd) (take i src)) ?zi"
  let ?I = "\<lambda>i r. r = (?F i,?T i,?W i)"
  have L: "wfor TYPE('l) 0 m (wproj_at src) (?z,?z,?zi) \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 5::nat) [0..<m])+1) *m Kcr)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. 4 *m Kcr"])
    show "?I 0 (?z,?z,?zi)" by simp
    show "wfR2 (4 *m Kcr)" by (rule wfR2_costmult[OF wfR2_Kcr])
    show "for_exit_cost \<le> Kcr" by (rule Kcr_parts(7))
    show "4 *m Kcr + for_it_cost \<le> 5 *m Kcr" using wcr_iter_K[of "4::nat"] by simp
  next
    fix i r assume i: "0 \<le> i" "i<m" and r: "?I i r"
    have j: "i < length src" using i m by simp
    have a: "i < length ?z" "i < length ?zi" using i by simp_all
    have b: "i < length (?F i)" "i < length (?T i)" "i < length (?W i)"
      using a j by (simp_all add: cp_segment_length)
    obtain u v z where X: "src ! i = (u,v,z)" by (cases "src ! i" rule: prod_cases3)
    have E: "(?F i)[i:=u] = ?F (Suc i)" "(?T i)[i:=v] = ?T (Suc i)" "(?W i)[i:=z] = ?W (Suc i)"
      using wproj_snoc[OF j a(1), where f=fst] wproj_snoc[OF j a(1), where f="fst \<circ> snd"]
        wproj_snoc[OF j a(2), where f="snd \<circ> snd"] by (simp_all only: X fst_conv snd_conv comp_apply)
    show "wproj_at src i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (4 *m Kcr)))"
      using wproj_at_spec[OF j b X] unfolding r E .
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute m(1) cp_segment_def)
qed

lemma wpub_proj_simr:
  assumes m: "m = length src" "m < max_snat LENGTH('l::len2)"
  shows "simr (=) (2 *m Kcr) (tpub_proj src) (wpub_proj TYPE('l) m src)"
proof -
  have A: "mop_array_new (snat_assn' TYPE('l)) 0 m \<le> SPECT
     (emb (\<lambda>r. r = replicate m 0) (lift_acost ((m+1) *m Kcr)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kcr_parts(5)]])
  have W: "wmsetup_labels TYPE('l) m \<le> SPECT
     (emb (\<lambda>r. r = replicate m 0) (lift_acost ((m+1) *m Kcr)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kcr_parts(5)]])
  have X: "wpub_proj TYPE('l) m src \<le> SPECT
     (emb (\<lambda>r. r = (map fst src,map (fst \<circ> snd) src,map (snd \<circ> snd) src))
       (lift_acost (((m+1)+((m+1)+((m+1)+(5 * m+1)))) *m Kcr)))"
    unfolding wpub_proj_def
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF W], hypsubst)
    by (rule wproj_loop[OF m])
  have T: "ttime (tpub_proj src) = 6 * m + 3"
    by (simp add: tpub_proj_def tmap_eq m(1)[symmetric] algebra_simps)
  have V: "tval (tpub_proj src) = (map fst src,map (fst \<circ> snd) src,map (snd \<circ> snd) src)"
    by (simp add: tpub_proj_def tmap_eq)
  have C: "(m+1)+((m+1)+((m+1)+(5 * m+1))) \<le> (6 * m + 3) * 2" by presburger
  show ?thesis unfolding simr_def T V costmult_assoc by (rule spec_moreK[OF X C])
qed

lemmas wpub_proj_llvm =
  llvm_costed_refinement[OF wpub_proj_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_proj_simr[unfolded simr_def]]

lemma wpub_raw_loop:
  assumes m: "m = length eid" "m < max_snat LENGTH('l::len2)"
    and ids: "\<And>i. i < m \<Longrightarrow> eid ! i < length wl"
  shows "wfor TYPE('l) 0 m (wpub_raw_at wl eid) (replicate m 0) \<le> SPECT
    (emb (\<lambda>r. r = map ((!) wl) eid) (lift_acost ((4 * m + 1) *m Kcr)))"
proof -
  let ?z = "replicate m (0::int)"
  let ?W = "\<lambda>i. cp_segment 0 (map ((!) wl) (take i eid)) ?z"
  let ?I = "\<lambda>i r. r = ?W i"
  have L: "wfor TYPE('l) 0 m (wpub_raw_at wl eid) ?z \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 4::nat) [0..<m])+1) *m Kcr)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. 3 *m Kcr"])
    show "?I 0 ?z" by simp
    show "wfR2 (3 *m Kcr)" by (rule wfR2_costmult[OF wfR2_Kcr])
    show "for_exit_cost \<le> Kcr" by (rule Kcr_parts(7))
    show "3 *m Kcr + for_it_cost \<le> 4 *m Kcr" using wcr_iter_K[of "3::nat"] by simp
  next
    fix i r assume i: "0 \<le> i" "i<m" and r: "?I i r"
    have j: "i < length eid" using i m by simp
    have a: "i < length ?z" using i by simp
    have b: "i < length (?W i)" using a j by (simp add: cp_segment_length)
    have E: "(?W i)[i:=wl ! (eid ! i)] = ?W (Suc i)"
      by (rule wproj_snoc[OF j a, where f="(!) wl"])
    show "wpub_raw_at wl eid i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (3 *m Kcr)))"
      using wpub_raw_at_spec[OF j ids[OF i(2)] b] unfolding r E .
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute m(1) cp_segment_def)
qed

lemma wpub_raw_simr:
  assumes m: "m = length eid" "m < max_snat LENGTH('l::len2)"
    and ids: "\<And>i. i < m \<Longrightarrow> eid ! i < length wl"
  shows "simr (=) (3 *m Kcr) (tmap 1 ((!) wl) eid) (wpub_raw TYPE('l) m wl eid)"
proof -
  have A: "wmsetup_labels TYPE('l) m \<le> SPECT
     (emb (\<lambda>r. r = replicate m 0) (lift_acost ((m+1) *m Kcr)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kcr_parts(5)]])
  have X: "wpub_raw TYPE('l) m wl eid \<le> SPECT
     (emb (\<lambda>r. r = map ((!) wl) eid) (lift_acost (((m+1)+(4 * m+1)) *m Kcr)))"
    unfolding wpub_raw_def
    apply (rule spec_bindK[OF A], hypsubst)
    by (rule wpub_raw_loop[OF m ids])
  have T: "ttime (tmap 1 ((!) wl) eid) = 2 * m + 1"
    by (simp add: tmap_eq m(1)[symmetric])
  have V: "tval (tmap 1 ((!) wl) eid) = map ((!) wl) eid" by (simp add: tmap_eq)
  have C: "(m+1)+(4 * m+1) \<le> (2 * m + 1) * 3" by presburger
  show ?thesis unfolding simr_def T V costmult_assoc by (rule spec_moreK[OF X C])
qed

lemmas wpub_raw_llvm =
  llvm_costed_refinement[OF wpub_raw_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_raw_simr[unfolded simr_def]]

ML \<open>
  val audited = @{thms wpub_proj_simr wpub_proj_llvm wpub_raw_simr wpub_raw_llvm wfR2_Kcr};
  val _ = if null (Thm_Deps.all_oracles audited)
    then writeln "Public arc projections and weight gathering are oracle-free"
    else error "Unexpected oracles in public arc projections or weight gathering";
\<close>



(* Source: CoreWork/Public_CSR_Spec.thy *)


abbreviation "wcr_size rows i \<equiv> length (concat (take i rows))"
abbreviation "wcr_starts rows i \<equiv> map (wcr_size rows) [0..<i]"

lemma wcr_prefix_len: "length (concat (take i rows)) \<le> length (concat rows)"
proof -
  have "length (concat rows) = length (concat (take i rows)) + length (concat (drop i rows))"
    by (metis append_take_drop_id concat_append length_append)
  then show ?thesis by simp
qed

lemma wcr_table_loop:
  assumes n: "length rows = n" "n+1 < max_snat LENGTH('l::len2)"
    and m: "length (concat rows) = m" "m < max_snat LENGTH('l)"
    and H: "\<And>i v. i < n \<Longrightarrow> v \<in> set (rows ! i) \<Longrightarrow> v < length other"
  shows "wfor TYPE('l) 0 n (wcr_fill_at TYPE('l) other)
      (map Some rows,0,replicate (n+1) 0,replicate m 0,replicate m 0) \<le> SPECT
    (emb (\<lambda>x. x = (replicate n None,m,cp_segment 0 (wcr_starts rows n) (replicate (n+1) 0),
      map ((!) other) (concat rows),concat rows))
      (lift_acost ((sum_list (map (\<lambda>i. 6 * length (rows ! i) + 4) [0..<n])+1) *m Kcr)))"
proof -
  let ?bk = "map Some rows"
  let ?B = "\<lambda>i. replicate i None @ drop i ?bk"
  let ?z = "replicate m (0::nat)"
  let ?zt = "replicate (n+1) (0::nat)"
  let ?xs = "\<lambda>i. concat (take i rows)"
  let ?p = "\<lambda>i. length (?xs i)"
  let ?st = "\<lambda>i. cp_segment 0 (wcr_starts rows i) ?zt"
  let ?D = "\<lambda>i. cp_segment 0 (map ((!) other) (?xs i)) ?z"
  let ?E = "\<lambda>i. cp_segment 0 (?xs i) ?z"
  let ?I = "\<lambda>i x. x = (?B i,?p i,?st i,?D i,?E i)"
  let ?cost = "\<lambda>i. 6 * length (rows ! i)"
  have n': "n < max_snat LENGTH('l)" using n(2) by linarith
  have L: "wfor TYPE('l) 0 n (wcr_fill_at TYPE('l) other) (?bk,0,?zt,?z,?z) \<le> SPECT
     (emb (?I n) (lift_acost ((sum_list (map (\<lambda>i. ?cost i + 4) [0..<n])+1) *m Kcr)))"
  proof (rule wfor_nrule[OF zero_le n', where I="?I" and C="\<lambda>i. (?cost i+3) *m Kcr"])
    show "?I 0 (?bk,0,?zt,?z,?z)" by simp
    show "\<And>i. wfR2 ((?cost i+3) *m Kcr)" by (rule wfR2_costmult[OF wfR2_Kcr])
    show "for_exit_cost \<le> Kcr" by (rule Kcr_parts(7))
    show "(?cost i+3) *m Kcr + for_it_cost \<le> (?cost i+4) *m Kcr" for i
    proof -
      have E: "(?cost i+3)+1 = ?cost i+4" by simp
      show ?thesis by (rule wcr_iter_K[of "?cost i+3", unfolded E])
    qed
  next
    fix i x assume i: "0 \<le> i" "i<n" and x: "?I i x"
    have ix: "i < length ?bk" using n i by simp
    note N = rnone_step[OF ix]
    have a: "i < length (?B i)" "(?B i) ! i \<noteq> None" "rows ! i = the ((?B i) ! i)" using N ix by simp_all
    have lt: "i < length (?zt)" using i by simp
    have lt': "i < length (?st i)" using lt by (simp add: cp_segment_length)
    have T: "?xs (Suc i) = ?xs i @ rows ! i"
      unfolding take_Suc_conv_app_nth[OF ix[unfolded length_map]] by simp
    have s: "?p i + length (rows ! i) \<le> m"
      using wcr_prefix_len[of "Suc i" rows] by (simp add: T m(1))
    have P: "?p i + length (rows ! i) \<le> length (?D i)"
      "?p i + length (rows ! i) \<le> length (?E i)" "?p i + length (rows ! i) < max_snat LENGTH('l)"
      using s le_less_trans[OF s m(2)] by (simp_all add: cp_segment_length)
    have out: "wcr_fill_at TYPE('l) other i (?B i,?p i,?st i,?D i,?E i) \<le> SPECT
       (emb (\<lambda>x. x = ((?B i)[i := None],?p i+length (rows ! i),(?st i)[i := ?p i],
          cp_segment (?p i) (map ((!) other) (rows ! i)) (?D i),cp_segment (?p i) (rows ! i) (?E i)))
         (lift_acost ((?cost i+3) *m Kcr)))"
      by (rule wcr_fill_at_spec[OF a(1,2) lt' a(3) _ P]) (erule H[OF i(2)])
    have ST: "(?st i)[i := ?p i] = ?st (Suc i)"
      using cp_segment_snoc[where b=0 and xs="wcr_starts rows i" and a="?zt" and x="?p i"] lt
      by simp
    have DD: "cp_segment (?p i) (map ((!) other) (rows ! i)) (?D i) = ?D (Suc i)"
      using cp_segment_append[where b=0 and xs="map ((!) other) (?xs i)" and ys="map ((!) other) (rows ! i)" and a="?z"] s
      by (simp add: T)
    have EE: "cp_segment (?p i) (rows ! i) (?E i) = ?E (Suc i)"
      using cp_segment_append[where b=0 and xs="?xs i" and ys="rows ! i" and a="?z"] s
      by (simp add: T)
    show "wcr_fill_at TYPE('l) other i x \<le> SPECT (emb (?I (Suc i)) (lift_acost ((?cost i+3) *m Kcr)))"
      using out unfolding x N(3) ST DD EE by (simp add: T)
  qed
  have P: "?p n = m" using m n by simp
  have D: "?D n = map ((!) other) (concat rows)" using n m by (simp add: cp_segment_def)
  have E: "?E n = concat rows" using n m by (simp add: cp_segment_def)
  show ?thesis using L unfolding P D E by (simp add: n(1))
qed


lemma wcr_edge_rows_props:
  assumes K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "length (edge_rows n keys) = n"
    "length (concat (edge_rows n keys)) = length keys"
    "\<And>j x. j<n \<Longrightarrow> x \<in> set (edge_rows n keys ! j) \<Longrightarrow> x < length keys"
proof -
  let ?F = "\<lambda>u. length (filter (\<lambda>i. keys ! i = u) [0..<length keys])"
  have "length (concat (edge_rows n keys)) = sum_list (map ?F [0..<n])"
    by (simp add: edge_rows_def edge_row_def length_concat comp_def)
  also have "\<dots> = (\<Sum>u<n. ?F u)"
    using sum_list_distinct_conv_sum_set[of "[0..<n]" ?F] by (simp add: lessThan_atLeast0)
  also have "\<dots> = length [0..<length keys]"
    by (rule bucket_count) (use K in auto)
  finally show "length (concat (edge_rows n keys)) = length keys" by simp
  show "length (edge_rows n keys) = n" by (simp add: edge_rows_def)
  show "\<And>j x. j<n \<Longrightarrow> x \<in> set (edge_rows n keys ! j) \<Longrightarrow> x < length keys"
    by (simp add: edge_rows_def edge_row_def)
qed

lemma wcr_rows_time:
  assumes K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "ttime (trows n keys other) = 5*n + 12 * length keys + 8"
proof -
  note S = wcr_edge_rows_props[OF K]
  have B: "bucket ((!) keys) id n [0..<length keys] = edge_rows n keys" by (rule bucket_rows[OF K])
  show ?thesis unfolding trows_def by (simp add: pub_tbucket_time tbucket(1) B S(1,2) algebra_simps)
qed

lemma wcr_fill_charge:
  "sum_list (map (\<lambda>i. 6 * length (rows ! i) + 4) [0..<length rows]) =
     6 * length (concat rows) + 4 * length rows"
proof -
  have Q: "sum_list (map (\<lambda>r. 6 * length r + 4) xs) = 6 * length (concat xs) + 4 * length xs" for xs
    by (induction xs) (simp_all add: algebra_simps)
  have E: "map (\<lambda>i. 6 * length (rows ! i) + 4) [0..<length rows] = map (\<lambda>r. 6 * length r + 4) rows"
    by (rule map_nth_comp[of "\<lambda>r. 6 * length r + 4" rows])
  show ?thesis unfolding E by (rule Q)
qed

lemma wpub_rows_simr:
  assumes n: "n+1 < max_snat LENGTH('l::len2)"
    and m: "length keys = m" "length other = m" "2 * m + 1 < max_snat LENGTH('l)"
    and K: "\<And>j. j < length keys \<Longrightarrow> keys ! j < n"
  shows "simr (=) (2 *m Kcr) (trows n keys other) (wpub_rows TYPE('l) n m keys other)"
proof -
  let ?rows = "edge_rows n keys"
  let ?xs = "concat ?rows"
  let ?c = "map ((!) other) ?xs"
  let ?st = "cp_segment 0 (wcr_starts ?rows n) (replicate (n+1) 0)"
  let ?out = "\<lambda>r. r = tval (trows n keys other)"
  let ?g = "(2*n+2)+(m+1)"
  let ?f = "6 * m + 4 * n + 1"
  have S: "length ?rows = n" "length (concat ?rows) = length keys"
    by (rule wcr_edge_rows_props, erule K)+
  have R: "v < length keys" if "i < n" "v \<in> set (?rows ! i)" for i v
    by (rule wcr_edge_rows_props(3)[OF _ that]) (erule K)
  have N: "n < max_snat LENGTH('l)" using n by linarith
  have M: "m < max_snat LENGTH('l)" using m(3) by linarith
  have G0: "wcr_group TYPE('l) n m keys \<le> SPECT
     (emb (\<lambda>r. r = map Some ?rows) (lift_acost (?g *m Kpub_bucket)))"
    by (rule wcr_group_spec[OF N m(1)[symmetric] M m(3)]) (erule K)
  have G: "wcr_group TYPE('l) n m keys \<le> SPECT
    (emb (\<lambda>r. r = map Some ?rows) (lift_acost (?g *m Kcr)))"
    by (rule spec_weaken[OF G0 costmult_mono_right[OF Kcr_parts(1)]])
  have A: "mop_array_new (snat_assn' TYPE('l)) 0 p \<le> SPECT
    (emb (\<lambda>r. r = replicate p 0) (lift_acost ((p+1) *m Kcr)))" for p
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kcr_parts(5)]])
  have O: "v < length other" if "i<n" "v \<in> set (?rows ! i)" for i v
    using R[OF that] m by simp
  have T: "wfor TYPE('l) 0 n (wcr_fill_at TYPE('l) other)
      (map Some ?rows,0,replicate (n+1) 0,replicate m 0,replicate m 0) \<le> SPECT
      (emb (\<lambda>x. x = (replicate n None,m,?st,?c,?xs)) (lift_acost (?f *m Kcr)))"
  proof -
    have X: "wfor TYPE('l) 0 n (wcr_fill_at TYPE('l) other)
      (map Some ?rows,0,replicate (n+1) 0,replicate m 0,replicate m 0) \<le> SPECT
      (emb (\<lambda>x. x = (replicate n None,m,?st,?c,?xs))
      (lift_acost ((sum_list (map (\<lambda>i. 6 * length (?rows ! i) + 4) [0..<n])+1) *m Kcr)))"
      by (rule wcr_table_loop[OF S(1) n S(2)[unfolded m(1)] M]) (blast intro: O)
    show ?thesis using X unfolding wcr_fill_charge[of ?rows, unfolded S(1) S(2) m(1)] .
  qed
  have F: "set (replicate n (None :: nat list option)) \<subseteq> {None}" by (simp add: set_replicate_conv_if)
  have l: "n < length ?st" by (simp add: cp_segment_length)
  have off: "?st[n := m] = offsets ?rows"
  proof -
    have N: "n < length (replicate (n+1) (0::nat))" by simp
    have X: "(cp_segment 0 (wcr_starts ?rows n) (replicate (n+1) 0))[n := m] =
      cp_segment 0 ((wcr_starts ?rows n) @ [m]) (replicate (n+1) 0)"
      using cp_segment_snoc[where b=0 and xs="wcr_starts ?rows n" and a="replicate (n+1) (0::nat)" and x=m] N by simp
    have L: "take n ?rows = ?rows" using S(1) by simp
    have Y: "(wcr_starts ?rows n) @ [m] = offsets ?rows"
      unfolding offsets_def S(1) using S(2) m(1) by (simp add: L)
    have Z: "length (offsets ?rows) = n+1" by (simp add: offsets_def S(1))
    show ?thesis unfolding X Y by (simp add: cp_segment_def Z)
  qed
  have out: "(offsets ?rows,?c,?xs) = tval (trows n keys other)" by (rule trows(1)[symmetric]) (erule K)
  have run: "wpub_rows TYPE('l) n m keys other \<le> SPECT (emb ?out
    (lift_acost ((?g + (1 + (((n+1)+1) + ((m+1) + ((m+1) + (?f + (0 + (1+0)))))))) *m Kcr)))"
    unfolding wpub_rows_def
    apply (rule spec_bindK[OF G], hypsubst)
    apply (rule spec_assertK[OF n])
    apply (rule spec_bindK[OF specc2_K[OF Kcr_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF T], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF oarray_free_K[OF F]])
    apply (rule spec_bindK[OF wcr_set_K[OF l]], hypsubst)
    by (rule spec_retK[where n=0]) (simp only: off out)
  have TT: "ttime (trows n keys other) = 5*n + 12 * length keys + 8"
    by (rule wcr_rows_time) (erule K)
  have p: "?g + (1 + (((n+1)+1) + ((m+1) + ((m+1) + (?f + (0 + (1+0))))))) \<le> ttime (trows n keys other) * 2"
    unfolding TT m(1) by presburger
  show ?thesis unfolding simr_def costmult_assoc by (rule spec_moreK[OF run p])
qed

lemmas wpub_rows_llvm =
  llvm_costed_refinement[OF wpub_rows_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_rows_simr[unfolded simr_def]]

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_rows_simr wpub_rows_llvm wfR2_Kcr}) then
    writeln "Public CSR refinement is oracle-free"
    else error "Oracle dependency in public CSR";
\<close>



(* Source: CoreWork/Public_Rows_Ready.thy *)


definition tpub_rows where
  "tpub_rows cs N = do {
     (ef,et,wl) \<leftarrow> tpub_proj cs;
     fw \<leftarrow> trows N ef et;
     bw \<leftarrow> trows N et ef;
     raw \<leftarrow> tmap 1 ((!) wl) (snd (snd fw));
     tret (fw,bw,raw) }"

lemma tpub_rows_bind:
  fixes F :: "(nat list \<times> nat list \<times> nat list) \<Rightarrow>
    (nat list \<times> nat list \<times> nat list) \<Rightarrow> int list \<Rightarrow> 'a::mag tick"
    and cs :: "arc list" and N :: nat
  defines "x \<equiv> do { p \<leftarrow> tpub_rows cs N; F (fst p) (fst (snd p)) (snd (snd p)) }"
    and "y \<equiv> do {
       ef \<leftarrow> tmap 1 fst cs;
       et \<leftarrow> tmap 1 (fst \<circ> snd) cs;
       wl \<leftarrow> tmap 1 (snd \<circ> snd) cs;
       fw \<leftarrow> trows N ef et;
       bw \<leftarrow> trows N et ef;
       raw \<leftarrow> tmap 1 ((!) wl) (snd (snd fw));
       F fw bw raw }"
  shows "tval x = tval y" "ttime x = ttime y"
  unfolding x_def y_def tpub_rows_def tpub_proj_def by (simp_all add: tick_simps add.assoc)

lemma wcr_rows_eid:
  fixes other :: "nat list"
  assumes K: "\<And>i. i < length keys \<Longrightarrow> keys ! i < N"
  defines "eid \<equiv> snd (snd (tval (trows N keys other)))"
  shows "length eid = length keys" "\<And>i. i < length eid \<Longrightarrow> eid ! i < length keys"
proof -
  have T: "tval (trows N keys other) = (offsets (edge_rows N keys),
    map ((!) other) (concat (edge_rows N keys)),concat (edge_rows N keys))"
    by (rule trows(1)) (erule K)
  have E: "eid = concat (edge_rows N keys)" by (simp only: eid_def T snd_conv)
  have R: "length (edge_rows N keys) = N" "length (concat (edge_rows N keys)) = length keys"
    using wcr_edge_rows_props[OF K] by auto
  have B: "j < N \<Longrightarrow> v \<in> set (edge_rows N keys ! j) \<Longrightarrow> v < length keys" for j v
    by (rule wcr_edge_rows_props(3)[OF K])
  show "length eid = length keys" unfolding E by (rule R(2))
  show "eid ! i < length keys" if "i < length eid" for i
  proof -
    have "eid ! i \<in> set eid" by (rule nth_mem[OF that])
    then obtain row where row: "row \<in> set (edge_rows N keys)" "eid ! i \<in> set row"
      unfolding E by auto
    obtain j where j: "j < length (edge_rows N keys)" "row = edge_rows N keys ! j"
      using row(1) by (auto simp: in_set_conv_nth)
    show ?thesis using B[of j "eid ! i"] j row(2) R(1) by simp
  qed
qed

lemma tpub_proj_exact:
  "tval (tpub_proj cs) = (tails cs, targets cs, weights cs)"
  "ttime (tpub_proj cs) = 6 * length cs + 3"
  by (simp_all add: tpub_proj_def tmap_eq algebra_simps)

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms tpub_rows_bind wcr_rows_eid tpub_proj_exact}) then
    writeln "Public rows counted regrouping and edge-id bounds are oracle-free"
    else error "Unexpected oracles in public rows counted regrouping or edge-id bounds";
\<close>



(* Source: CoreWork/Public_Rows_Assembly.thy *)


type_synonym wpub_rows_out = "nat list \<times> nat list \<times> int list \<times> wcr_out \<times> wcr_out \<times> int list"

abbreviation "wpub_rows_out_assn TY \<equiv> cpnat_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpint_assn TY
  \<times>\<^sub>a wcr_out_assn TY \<times>\<^sub>a wcr_out_assn TY \<times>\<^sub>a cpint_assn TY"

definition wpub_rows_ready :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (wpub_rows_out,ecost) nrest" where
  "wpub_rows_ready TY N m cs = doN {
     (ef,et,wl) \<leftarrow> wpub_proj TY m cs;
     (fs,fd,fi) \<leftarrow> wpub_rows TY N m ef et;
     bw \<leftarrow> wpub_rows TY N m et ef;
     raw \<leftarrow> wpub_raw TY m wl fi;
     RETURN (ef,et,wl,(fs,fd,fi),bw,raw) }"

sepref_register "wpub_rows_ready TYPE('l::len2)"

sepref_def wpub_rows_ready_impl is "uncurry2 (PR_CONST (wpub_rows_ready TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a wpub_rows_out_assn TYPE('l)"
  unfolding PR_CONST_def wpub_rows_ready_def by sepref

definition tpub_rows_full :: "arc list \<Rightarrow> nat \<Rightarrow> wpub_rows_out tick" where
  "tpub_rows_full cs N = do {
     (ef,et,wl) \<leftarrow> tpub_proj cs;
     fw \<leftarrow> trows N ef et;
     bw \<leftarrow> trows N et ef;
     raw \<leftarrow> tmap 1 ((!) wl) (snd (snd fw));
     tret (ef,et,wl,fw,bw,raw) }"

lemma tpub_rows_full_bind:
  fixes F :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> wcr_out \<Rightarrow> wcr_out \<Rightarrow> int list \<Rightarrow> 'a::mag tick"
    and cs :: "arc list" and N :: nat
  defines "x \<equiv> do { (ef,et,wl,fw,bw,raw) \<leftarrow> tpub_rows_full cs N; F ef et wl fw bw raw }"
    and "y \<equiv> do {
       ef \<leftarrow> tmap 1 fst cs;
       et \<leftarrow> tmap 1 (fst \<circ> snd) cs;
       wl \<leftarrow> tmap 1 (snd \<circ> snd) cs;
       fw \<leftarrow> trows N ef et;
       bw \<leftarrow> trows N et ef;
       raw \<leftarrow> tmap 1 ((!) wl) (snd (snd fw));
       F ef et wl fw bw raw }"
  shows "tval x = tval y" "ttime x = ttime y"
  unfolding x_def y_def tpub_rows_full_def tpub_proj_def by (simp_all add: tick_simps add.assoc)

lemma tpub_rows_full_exact:
  fixes cs :: "arc list" and N :: nat
  defines "fw \<equiv> tval (trows N (tails cs) (targets cs))"
    and "bw \<equiv> tval (trows N (targets cs) (tails cs))"
  shows "tval (tpub_rows_full cs N) = (tails cs,targets cs,weights cs,fw,bw,map ((!) (weights cs)) (snd (snd fw)))"
    "ttime (tpub_rows_full cs N) = ttime (tpub_proj cs) +
      (ttime (trows N (tails cs) (targets cs)) +
      (ttime (trows N (targets cs) (tails cs)) +
      ttime (tmap 1 ((!) (weights cs)) (snd (snd fw)))))"
  unfolding fw_def bw_def tpub_rows_full_def by (simp_all only: tick_simps tpub_proj_exact(1) prod.case tmap_eq add_0)

lemma wfR2_Kpub_rows_ready:
  "wfR2 (3 *m Kcr)"
  by (rule wfR2_costmult[OF wfR2_Kcr])

lemma wpub_rows_ready_simr:
  assumes N: "N+1 < max_snat LENGTH('l::len2)"
    and m: "m = length cs" "2 * m + 1 < max_snat LENGTH('l)"
    and ends: "\<And>i. i < length cs \<Longrightarrow> fst (cs ! i) < N"
      "\<And>i. i < length cs \<Longrightarrow> fst (snd (cs ! i)) < N"
  shows "simr (=) (3 *m Kcr) (tpub_rows_full cs N) (wpub_rows_ready TYPE('l) N m cs)"
proof -
  let ?ef = "tails cs" and ?et = "targets cs" and ?wl = "weights cs"
  let ?p = "tpub_proj cs"
  let ?f = "trows N ?ef ?et" and ?b = "trows N ?et ?ef"
  let ?fw = "tval ?f" and ?bw = "tval ?b"
  let ?eid = "snd (snd ?fw)"
  let ?raw = "tmap 1 ((!) ?wl) ?eid"
  let ?out = "\<lambda>r. r = (?ef,?et,?wl,?fw,?bw,map ((!) ?wl) ?eid)"
  let ?K = "3 *m Kcr"
  have len: "length ?ef = m" "length ?et = m" "length ?wl = m" using m(1) by simp_all
  have fit: "m < max_snat LENGTH('l)" using m(2) by arith
  have ef: "i < length ?ef \<Longrightarrow> ?ef ! i < N" for i using ends(1)[of i] by simp
  have et: "i < length ?et \<Longrightarrow> ?et ! i < N" for i using ends(2)[of i] by simp
  have ei: "m = length ?eid" "i < m \<Longrightarrow> ?eid ! i < length ?wl" for i
    using wcr_rows_eid[OF ef, where other="?et"] len by simp_all
  have c: "2 *m Kcr \<le> ?K" by (rule costmult_mono_left) simp
  note P = simr_mono[OF wpub_proj_simr[OF m(1) fit] c, unfolded simr_def tpub_proj_exact(1)]
  have FF: "simr (=) (2 *m Kcr) ?f (wpub_rows TYPE('l) N m ?ef ?et)"
    by (rule wpub_rows_simr[OF N len(1,2) m(2)]) (erule ef)
  have BB: "simr (=) (2 *m Kcr) ?b (wpub_rows TYPE('l) N m ?et ?ef)"
    by (rule wpub_rows_simr[OF N len(2,1) m(2)]) (erule et)
  note F = simr_mono[OF FF c, unfolded simr_def]
  note B = simr_mono[OF BB c, unfolded simr_def]
  have RR: "simr (=) ?K ?raw (wpub_raw TYPE('l) m ?wl ?eid)"
    by (rule wpub_raw_simr[OF ei(1) fit]) (erule ei(2))
  note R = RR[unfolded simr_def]
  have X: "wpub_rows_ready TYPE('l) N m cs \<le> SPECT
     (emb ?out (lift_acost ((ttime ?p + (ttime ?f + (ttime ?b + (ttime ?raw + 0)))) *m ?K)))"
    unfolding wpub_rows_ready_def
    apply (rule spec_bindK[OF P], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF F], hypsubst)
    apply (simp only: case_prod_beta fst_conv snd_conv)
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF R], hypsubst)
    by (rule spec_retK[where n=0]) (simp only: tmap_eq tick_simps prod.collapse)
  show ?thesis unfolding simr_def tpub_rows_full_exact by (rule X[unfolded add_0_right])
qed

lemmas wpub_rows_ready_llvm =
  llvm_costed_refinement[OF wpub_rows_ready_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_rows_ready_simr[unfolded simr_def]]

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_rows_ready_llvm wpub_rows_ready_simr
      tpub_rows_full_bind tpub_rows_full_exact wfR2_Kpub_rows_ready}) then
    writeln "Public rows assembly and counted refinements are oracle-free"
    else error "Unexpected oracles in public rows assembly";
\<close>



(* Source: CoreWork/Public_Rows_Bounds.thy *)


lemma trows_machine_dimensions:
  fixes n :: nat and keys other :: "nat list" and x :: wcr_out
  assumes K: "\<And>i. i < length keys \<Longrightarrow> keys ! i < n"
    and V: "\<And>i. i < length keys \<Longrightarrow> other ! i < n"
  defines "x \<equiv> tval (trows n keys other)" and "st \<equiv> fst x"
    and "dest \<equiv> fst (snd x)" and "eid \<equiv> snd (snd x)"
  shows "length st = n+1" "st ! 0 = 0" "sorted st" "st ! n = length keys"
    "\<And>u. u \<le> n \<Longrightarrow> st ! u \<le> length keys"
    "length dest = length keys" "length eid = length keys"
    "\<And>j. j < length eid \<Longrightarrow> eid ! j < length keys"
    "\<And>j. j < length dest \<Longrightarrow> dest ! j < n"
proof -
  interpret R: row_layout n keys by unfold_locales (rule K)
  have T: "x = (R.starts,map ((!) other) R.flat,R.flat)"
    unfolding x_def by (rule trows(1)) (erule K)
  have E: "st = R.starts" "dest = map ((!) other) R.flat" "eid = R.flat"
    by (simp_all only: st_def dest_def eid_def T fst_conv snd_conv)
  show "length st = n+1" using R.starts_len by (simp add: E)
  show "st ! 0 = 0" unfolding E(1) by (rule R.starts_zero)
  show "sorted st" unfolding E(1) by (rule offsets_properties)
  show "st ! n = length keys" unfolding E(1) by (rule R.starts_end)
  show "st ! u \<le> length keys" if "u \<le> n" for u unfolding E(1) by (rule R.starts_bound[OF that])
  show "length dest = length keys" "length eid = length keys" by (simp_all add: E R.flat_len)
  have J: "j < length keys \<Longrightarrow> R.flat ! j < length keys" for j by (rule R.slot_inverse)
  show "eid ! j < length keys" if j: "j < length eid" for j
    using J[of j] j by (simp add: E(3) R.flat_len)
  show "dest ! j < n" if j: "j < length dest" for j
  proof -
    have "j < length R.flat" using j by (simp only: E(2) length_map)
    then have "dest ! j = other ! (R.flat ! j)" unfolding E(2) by (rule nth_map)
    moreover have "R.flat ! j < length keys" using J j by (simp add: E(2) R.flat_len)
    ultimately show ?thesis using V by simp
  qed
qed

lemma wpub_rows_fit_from_input_fit:
  fixes N n m M L :: nat
  assumes ns: "N \<le> n" and ms: "m \<le> M" and F: "2 * (M + 2 * n) + 1 < L"
  shows "N + 1 < L" "2 * m + 1 < L" "N + 2 * m + 1 < L"
proof -
  have a: "N \<le> 2 * (2 * n)" using ns by simp
  have b: "2 * m \<le> 2 * M" by (rule mult_le_mono2[OF ms])
  have "N + 2 * m \<le> 2 * (2 * n) + 2 * M" by (rule add_mono[OF a b])
  also have "\<dots> = 2 * (M + 2 * n)" by (simp add: distrib_left add.commute)
  finally show H: "N + 2 * m + 1 < L" using F by simp
  then show "N + 1 < L" "2 * m + 1 < L" by linarith+
qed

context unbounded_compaction
begin

lemma tpub_rows_full_compact:
  fixes N :: nat
  defines "N \<equiv> length ns" and "st \<equiv> row_offsets N C"
    and "dest \<equiv> row_heads N C" and "eid \<equiv> row_ids N C"
  shows "tval (tpub_rows_full C N) = (tails C,targets C,weights C,
    (st True,dest True,eid True),(st False,dest False,eid False),map ((!) (weights C)) (eid True))"
  unfolding tpub_rows_full_exact(1) st_def dest_def eid_def N_def rows_val(1,2) snd_conv by (rule refl)

lemma wpub_rows_ready_compact_simr:
  assumes N: "length ns + 1 < max_snat LENGTH('l::len2)" and m: "2 * length C + 1 < max_snat LENGTH('l)"
  shows "simr (=) (3 *m Kcr) (tpub_rows_full C (length ns)) (wpub_rows_ready TYPE('l) (length ns) (length C) C)"
  by (rule wpub_rows_ready_simr[OF N refl m]) (drule compact_ends, erule conjunct1, drule compact_ends, erule conjunct2)

lemmas wpub_rows_ready_compact_llvm =
  llvm_costed_refinement[OF wpub_rows_ready_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_rows_ready_compact_simr[unfolded simr_def]]

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms trows_machine_dimensions wpub_rows_fit_from_input_fit
      unbounded_compaction.tpub_rows_full_compact unbounded_compaction.wpub_rows_ready_compact_llvm}) then
    writeln "Public row dimensions, word bounds, and compact call are oracle-free"
    else error "Unexpected oracle in the public row bounds";
\<close>



(* Source: CoreWork/Public_Arcs.thy *)


definition wpub_arc_write :: "nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    arc list \<Rightarrow> (arc list,ecost) nrest" where
  "wpub_arc_write to raw u e xs = doN {
     v \<leftarrow> mop_array_nth to e;
     z \<leftarrow> mop_array_nth raw e;
     mop_array_upd xs e (u,v,z) }"

definition wpub_arc_row :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow>
    nat \<Rightarrow> arc list \<Rightarrow> (arc list,ecost) nrest" where
  "wpub_arc_row TY st to raw u xs = doN {
     a \<leftarrow> mop_array_nth st u;
     ASSERT (u + 1 < max_snat LENGTH('l));
     up \<leftarrow> SPECc2 ''add'' (+) u 1;
     b \<leftarrow> mop_array_nth st up;
     wfor TY a b (wpub_arc_write to raw u) xs }"

definition wpub_arcs :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow>
    nat list \<Rightarrow> int list \<Rightarrow> (arc list,ecost) nrest" where
  "wpub_arcs TY n m st to raw = doN {
     xs \<leftarrow> mop_array_new (wpub_arc_assn TY) (0,0,0) m;
     wfor TY 0 n (wpub_arc_row TY st to raw) xs }"

sepref_register "wpub_arc_row TYPE('l::len2)" "wpub_arcs TYPE('l::len2)"

lemma wpa_arc_init[sepref_gen_algo_rules]:
  "GEN_ALGO (snat_const TYPE('l::len2) 0,snat_const TYPE('l) 0,sint_const TYPE('l) 0)
    (is_init (wpub_arc_assn TYPE('l)))"
  using is_init_medge[where 'l='l] by simp

sepref_def wpub_arc_row_impl is "uncurry4 (PR_CONST (wpub_arc_row TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a
      (cpint_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wpub_arcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_arcs_assn TYPE('l)"
  unfolding PR_CONST_def wpub_arc_row_def wpub_arc_write_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_arcs_impl is "uncurry4 (PR_CONST (wpub_arcs TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a
      (cpint_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_arcs_assn TYPE('l)"
  unfolding PR_CONST_def wpub_arcs_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref



(* Source: CoreWork/Public_Arcs_Spec.thy *)


text \<open>The CSR rows already partition the output index range. Write each tuple
  directly at its edge index, preserving the counted row order, including empty rows.\<close>

lemma wpa_arc_append:
  "arcs (Suc u) st to raw =
   arcs u st to raw @ map (\<lambda>e. (u,to ! e,raw ! e)) [st ! u..<st ! Suc u]"
  by (simp add: arcs_def out_edges_def upt_Suc_append)

lemma wpa_prefix_length:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0"
    and k: "k \<le> n"
  shows "length (arcs k st to raw) = st ! k"
  using k
proof (induction k)
  case 0
  show ?case using S(3) by (simp add: arcs_def)
next
  case (Suc k)
  have l: "Suc k < length st" using S(2) Suc.prems by simp
  have a: "st ! k \<le> st ! Suc k" by (rule sorted_nth_mono[OF S(1) _ l]) simp
  have p: "length (arcs k st to raw) = st ! k" by (rule Suc.IH) (use Suc.prems in simp)
  show ?case unfolding wpa_arc_append using a by (simp add: p)
qed

lemma wpa_arc_nth:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0"
    and u: "u < n" and e: "st ! u \<le> e" "e < st ! Suc u"
  shows "arcs n st to raw ! e = (u,to ! e,raw ! e)"
proof -
  let ?R = "\<lambda>v. map (\<lambda>j. (v,to ! j,raw ! j)) (out_edges st v)"
  let ?L = "map (\<lambda>j. (u,to ! j,raw ! j)) [st ! u..<st ! Suc u]"
  have k: "Suc u \<le> n" using u by simp
  have U: "[0..<n] = [0..<Suc u] @ [Suc u..<n]"
    using upt_add_eq_append[of 0 "Suc u" "n - Suc u"] k by simp
  have W: "arcs n st to raw = arcs (Suc u) st to raw @ concat (map ?R [Suc u..<n])"
    unfolding arcs_def by (subst U) simp
  have A: "length (arcs (Suc u) st to raw) = st ! Suc u" by (rule wpa_prefix_length[OF S k])
  have B: "length (arcs u st to raw) = st ! u" by (rule wpa_prefix_length[OF S less_imp_le[OF u]])
  have i: "e - st ! u < st ! Suc u - st ! u" using e by presburger
  have h: "st ! u + (e - st ! u) = e" using e(1) by simp
  have "arcs n st to raw ! e = arcs (Suc u) st to raw ! e"
    by (simp only: W nth_append A if_P[OF e(2)])
  also have "\<dots> = ?L ! (e - st ! u)"
    unfolding wpa_arc_append nth_append B using e(1) by simp
  also have "\<dots> = (u,to ! e,raw ! e)"
    using i by (simp add: nth_upt h)
  finally show ?thesis .
qed

lemma wpa_row_units:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0"
    and k: "k \<le> n"
  shows "sum_list (map (\<lambda>u. 4 * (st ! Suc u - st ! u) + 5) [0..<k]) =
     4 * st ! k + 5 * k"
  using k
proof (induction k)
  case 0
  show ?case using S(3) by simp
next
  case (Suc k)
  have l: "Suc k < length st" using S(2) Suc.prems by simp
  have a: "st ! k \<le> st ! Suc k" by (rule sorted_nth_mono[OF S(1) _ l]) simp
  have b: "k \<le> n" using Suc.prems by simp
  have "sum_list (map (\<lambda>u. 4 * (st ! Suc u - st ! u) + 5) [0..<Suc k]) =
      (4 * st ! k + 5 * k) + (4 * (st ! Suc k - st ! k) + 5)"
    by (simp only: upt_Suc_append zero_le map_append sum_list_append list.map sum_list.Cons sum_list.Nil
         add_0_right Suc.IH[OF b])
  also have "\<dots> = 4 * st ! Suc k + 5 * Suc k" using a by presburger
  finally show ?case .
qed

definition Kpub_arcs0 :: "(char list,nat) acost" where
  "Kpub_arcs0 = mop_array_nth_cost + (mop_array_upd_cost +
    (cost ''add'' 1 + (cost'_narray_new 1 + (for_it_cost + for_exit_cost))))"

lemma Kpub_arcs0_parts:
  "mop_array_nth_cost \<le> Kpub_arcs0" "mop_array_upd_cost \<le> Kpub_arcs0"
  "cost ''add'' 1 \<le> Kpub_arcs0" "cost'_narray_new 1 \<le> Kpub_arcs0"
  "for_it_cost \<le> Kpub_arcs0" "for_exit_cost \<le> Kpub_arcs0"
  unfolding Kpub_arcs0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_arcs0: "wfR2 Kpub_arcs0"
  unfolding Kpub_arcs0_def for_it_cost_def for_exit_cost_def by simp

definition Kpub_arcs :: "(char list,nat) acost" where "Kpub_arcs = 3 *m Kpub_arcs0"

lemma wfR2_Kpub_arcs: "wfR2 Kpub_arcs"
  unfolding Kpub_arcs_def by (rule wfR2_costmult[OF wfR2_Kpub_arcs0])

lemma wpa_iter_K: "a *m Kpub_arcs0 + for_it_cost \<le> (a+1) *m Kpub_arcs0"
  unfolding costmult_add_left costmult_one
  by (rule acost_add_mono_nat[OF acost_le_refl Kpub_arcs0_parts(5)])

lemma wpa_nth_K:
  "j < length A \<Longrightarrow> mop_array_nth A j \<le> SPECT (emb (\<lambda>r. r = A ! j) (lift_acost (1 *m Kpub_arcs0)))"
  by (rule spec_oneK[OF wix_array_nth_spec Kpub_arcs0_parts(1)])

lemma wpa_arc_write_spec:
  assumes e: "e < length to" "e < length raw" "e < length xs"
  shows "wpub_arc_write to raw u e xs \<le> SPECT
     (emb (\<lambda>r. r = xs[e := (u,to ! e,raw ! e)]) (lift_acost (3 *m Kpub_arcs0)))"
  unfolding wpub_arc_write_def
  apply (rule spec_moreK)
   apply (rule spec_bindK[OF wpa_nth_K[OF e(1)]], hypsubst)
   apply (rule spec_bindK[OF wpa_nth_K[OF e(2)]], hypsubst)
   apply (rule spec_oneK[OF array_upd_spec[OF e(3)] Kpub_arcs0_parts(2)])
  by simp

abbreviation "wpa_inv m A e xs \<equiv> length xs = m \<and> (\<forall>j<e. xs ! j = A ! j)"

lemma wpa_arc_inner_spec:
  assumes ab: "a \<le> b" "b < max_snat LENGTH('l::len2)" "b \<le> m"
    and len: "length to = m" "length raw = m"
    and A: "\<And>e. a \<le> e \<Longrightarrow> e < b \<Longrightarrow> A ! e = (u,to ! e,raw ! e)"
    and I: "wpa_inv m A a xs"
  shows "wfor TYPE('l) a b (wpub_arc_write to raw u) xs \<le> SPECT
     (emb (wpa_inv m A b) (lift_acost ((4 * (b-a)+1) *m Kpub_arcs0)))"
proof -
  let ?K = Kpub_arcs0
  have L: "wfor TYPE('l) a b (wpub_arc_write to raw u) xs \<le> SPECT
     (emb (wpa_inv m A b) (lift_acost ((sum_list (map (\<lambda>_. 4) [a..<b])+1) *m ?K)))"
  proof (rule wfor_nrule[OF ab(1,2), where I="wpa_inv m A" and C="\<lambda>_. 3 *m ?K"])
    show "wpa_inv m A a xs" by (rule I)
    show "wfR2 (3 *m ?K)" by (rule wfR2_costmult[OF wfR2_Kpub_arcs0])
    show "3 *m ?K + for_it_cost \<le> 4 *m ?K" using wpa_iter_K[of 3] by simp
    show "for_exit_cost \<le> ?K" by (rule Kpub_arcs0_parts(6))
  next
    fix e ys assume e: "a \<le> e" "e < b" and C: "wpa_inv m A e ys"
    have T: "e < length to" "e < length raw" "e < length ys" using e(2) ab(3) len C by auto
    have P: "wpa_inv m A (Suc e) (ys[e := (u,to ! e,raw ! e)])"
      using C A[OF e] T(3) by (auto simp: nth_list_update less_Suc_eq)
    show "wpub_arc_write to raw u e ys \<le> SPECT
      (emb (wpa_inv m A (Suc e)) (lift_acost (3 *m ?K)))"
      by (rule spec_postK[OF wpa_arc_write_spec[OF T]]) (hypsubst, rule P)
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute)
qed

lemma wpa_arc_row_spec:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0" "st ! n = m"
    and len: "length to = m" "length raw = m"
    and fit: "n < max_snat LENGTH('l::len2)" "m < max_snat LENGTH('l)"
    and u: "u < n" and I: "wpa_inv m (arcs n st to raw) (st ! u) xs"
  shows "wpub_arc_row TYPE('l) st to raw u xs \<le> SPECT
    (emb (wpa_inv m (arcs n st to raw) (st ! Suc u))
      (lift_acost ((4 * (st ! Suc u - st ! u) + 4) *m Kpub_arcs0)))"
proof -
  let ?K = Kpub_arcs0
  let ?b = "st ! Suc u"
  let ?a = "st ! u"
  have k: "Suc u \<le> n" using u by simp
  have l: "n < length st" using S(2) by simp
  have sl: "Suc u < length st" using k l by simp
  have ul: "u < length st" using sl by simp
  have z: "?b \<le> m" unfolding S(4)[symmetric] by (rule sorted_nth_mono[OF S(1) k l])
  have ab: "?a \<le> ?b" "?b < max_snat LENGTH('l)"
    by (rule sorted_nth_mono[OF S(1) _ sl], simp, rule le_less_trans[OF z fit(2)])
  have W: "wfor TYPE('l) ?a ?b (wpub_arc_write to raw u) xs \<le> SPECT
      (emb (wpa_inv m (arcs n st to raw) ?b) (lift_acost ((4 * (?b-?a)+1) *m ?K)))"
    by (rule wpa_arc_inner_spec[OF ab z len _ I]) (rule wpa_arc_nth[OF S(1,2,3) u]; assumption)
  have ul': "u+1 < length st" using sl by simp
  have uf: "u+1 < max_snat LENGTH('l)" using k fit(1) by simp
  show ?thesis unfolding wpub_arc_row_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wpa_nth_K[OF ul]], hypsubst)
     apply (rule spec_assertK[OF uf])
     apply (rule spec_bindK[OF specc2_K[OF Kpub_arcs0_parts(3)]], hypsubst)
     apply (rule spec_bindK[OF wpa_nth_K[OF ul']], hypsubst)
     apply (simp only: Suc_eq_plus1[symmetric])
     apply (rule W)
    by presburger
qed

lemma wpub_arcs_spec:
  assumes S: "sorted st" "length st = Suc n" "st ! 0 = 0" "st ! n = m"
    and len: "length to = m" "length raw = m"
    and fit: "n < max_snat LENGTH('l::len2)" "m < max_snat LENGTH('l)"
  shows "wpub_arcs TYPE('l) n m st to raw \<le> SPECT
     (emb (\<lambda>r. r = arcs n st to raw) (lift_acost (((m+1) + (4 * m + 5 * n + 1)) *m Kpub_arcs0)))"
proof -
  let ?K = Kpub_arcs0
  let ?A = "arcs n st to raw"
  let ?Z = "replicate m (0,0,0)"
  let ?I = "\<lambda>u. wpa_inv m ?A (st ! u)"
  let ?c = "\<lambda>u. 4 * (st ! Suc u - st ! u)"
  have L: "wfor TYPE('l) 0 n (wpub_arc_row TYPE('l) st to raw) ?Z \<le> SPECT
      (emb (?I n) (lift_acost ((sum_list (map (\<lambda>u. ?c u + 5) [0..<n])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le fit(1), where I="?I" and C="\<lambda>u. (?c u + 4) *m ?K"])
    show "?I 0 ?Z" using S(3) by simp
    show "wfR2 ((?c u + 4) *m ?K)" for u by (rule wfR2_costmult[OF wfR2_Kpub_arcs0])
    have add5: "(?c u + 4) + 1 = ?c u + 5" for u by presburger
    show "(?c u + 4) *m ?K + for_it_cost \<le> (?c u + 5) *m ?K" for u
      by (rule wpa_iter_K[of "?c u + 4", unfolded add5[of u]])
    show "for_exit_cost \<le> ?K" by (rule Kpub_arcs0_parts(6))
  next
    fix u xs assume "0 \<le> u" and u: "u < n" and I: "?I u xs"
    show "wpub_arc_row TYPE('l) st to raw u xs \<le> SPECT
        (emb (?I (Suc u)) (lift_acost ((?c u + 4) *m ?K)))"
      by (rule wpa_arc_row_spec[OF S len fit u I])
  qed
  have count: "sum_list (map (\<lambda>u. ?c u + 5) [0..<n]) = 4 * m + 5 * n"
    using wpa_row_units[OF S(1,2,3) order_refl] S(4) by simp
  have lengthA: "length ?A = m" using wpa_prefix_length[OF S(1,2,3) order_refl] S(4) by simp
  have out: "xs = ?A" if "?I n xs" for xs
    using that lengthA S(4) by (intro nth_equalityI) auto
  have Z: "mop_array_new (wpub_arc_assn TYPE('l)) (0,0,0) m \<le> SPECT
      (emb (\<lambda>r. r = ?Z) (lift_acost ((m+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_arcs0_parts(4)]])
  show ?thesis unfolding wpub_arcs_def
    by (rule spec_bindK[OF Z], hypsubst, rule spec_postK[OF L[unfolded count] out])
qed

lemma tarcs_csr_exact:
  assumes C: "csr n st to raw" and m: "m = length to"
  shows "tval (tarcs n st to raw m) = arcs n st to raw"
    "ttime (tarcs n st to raw m) = 2 * n + 4 * m + 2"
    "length (tval (tarcs n st to raw m)) = m"
proof -
  from C m have S: "sorted st" "length st = Suc n" "st ! 0 = 0" "st ! n = m"
    by (auto simp: csr_def)
  have A: "length (arcs n st to raw) = m" by (simp add: length_arcs[OF S(1,2)] S(3,4))
  have E: "tarcs n st to raw m = step (2 * n + 4 * m + 2) (arcs n st to raw)"
    by (rule tarcs_eq) (simp add: A)
  show "tval (tarcs n st to raw m) = arcs n st to raw"
    "ttime (tarcs n st to raw m) = 2 * n + 4 * m + 2"
    "length (tval (tarcs n st to raw m)) = m"
    by (simp_all only: E tick_simps A)
qed

lemma wpub_arcs_simr:
  assumes C: "csr n st to raw" and m: "m = length to"
    and fit: "n < max_snat LENGTH('l::len2)" "m < max_snat LENGTH('l)"
  shows "simr (=) Kpub_arcs (tarcs n st to raw m) (wpub_arcs TYPE('l) n m st to raw)"
proof -
  from C m have S: "sorted st" "length st = Suc n" "st ! 0 = 0" "st ! n = m"
    and len: "length to = m" "length raw = m" by (auto simp: csr_def)
  show ?thesis unfolding simr_def tarcs_csr_exact(1,2)[OF C m] Kpub_arcs_def costmult_assoc
    by (rule spec_moreK[OF wpub_arcs_spec[OF S len fit]]) presburger
qed

lemmas wpub_arcs_llvm =
  llvm_costed_refinement[OF wpub_arcs_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_arcs_simr[unfolded simr_def]]

ML \<open>
  if null (Thm_Deps.all_oracles @{thms tarcs_csr_exact wpub_arcs_impl.refine
    wpub_arcs_spec wpub_arcs_simr wpub_arcs_llvm})
  then writeln "Public CSR arc packing refinements are oracle-free"
  else error "Unexpected oracle in public CSR arc packing"
\<close>



(* Source: CoreWork/Public_Trim.thy *)
section \<open>Modular residues and bit trimming for the public certificate\<close>


text \<open>Only the low bits of the signed difference are observed. The raw
word operations may therefore wrap, without requiring the full integer
addition or subtraction to fit the signed machine type.\<close>

definition wcert_bits :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> ('l word,ecost) nrest" where
  "wcert_bits TY x = RETURN (word_of_int x)"

definition wcert_signed :: "'l::len2 word \<Rightarrow> (int,ecost) nrest" where
  "wcert_signed x = RETURN (sint x)"

sepref_register "wcert_bits TYPE('l::len2)" wcert_signed

lemma wcert_bits_hnr[sepref_fr_rules]:
  "(\<lambda>x. return x, PR_CONST (wcert_bits TYPE('l::len2))) \<in>
    (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a word_assn' TYPE('l)"
  unfolding wcert_bits_def PR_CONST_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def
  apply sepref_to_hoare
  by vcg

lemma wcert_signed_hnr[sepref_fr_rules]:
  "(\<lambda>x. return x, wcert_signed) \<in>
    (word_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding wcert_signed_def PR_CONST_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def
  apply sepref_to_hoare
  by vcg

context
begin

interpretation llvm_prim_arith_setup .

lemma wcert_word_ops[sepref_fr_rules]:
  "(uncurry ll_add, uncurry (PR_CONST (SPECc2 ''add'' (+)))) \<in>
       word_assn\<^sup>k *\<^sub>a word_assn\<^sup>k \<rightarrow>\<^sub>a word_assn"
  "(uncurry ll_sub, uncurry (PR_CONST (SPECc2 ''sub'' (-)))) \<in>
       word_assn\<^sup>k *\<^sub>a word_assn\<^sup>k \<rightarrow>\<^sub>a word_assn"
  "(uncurry ll_and, uncurry (PR_CONST (SPECc2 ''and'' (AND)))) \<in>
       word_assn\<^sup>k *\<^sub>a word_assn\<^sup>k \<rightarrow>\<^sub>a word_assn"
  unfolding SPECc2_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
  by (sepref_to_hoare, vcg')+

end

definition wcert_low :: "nat \<Rightarrow> 'l::len2 word \<Rightarrow> ('l word,ecost) nrest" where
  "wcert_low h w = doN {
     ASSERT (h < LENGTH('l));
     p \<leftarrow> SPECc2 ''shl'' (<<) (1::'l word) h;
     m \<leftarrow> SPECc2 ''sub'' (-) p 1;
     SPECc2 ''and'' (AND) w m }"

definition wcert_trim_guard :: "'l::len2 word \<Rightarrow> nat \<Rightarrow> (bool,ecost) nrest" where
  "wcert_trim_guard d h = doN {
     q \<leftarrow> wcert_low h d;
     SPECc2 ''icmp_ne'' op_neq q 0 }"

definition wcert_trim_step :: "nat \<Rightarrow> (nat,ecost) nrest" where
  "wcert_trim_step h = doN {
     ASSERT (0 < h); SPECc2 ''sub'' (-) h 1 }"

definition wcert_trim_word :: "'l::len2 word \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wcert_trim_word d h = monadic_WHILEIT (\<lambda>_. True) (wcert_trim_guard d) wcert_trim_step h"

definition wcert_trim :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (nat,ecost) nrest" where
  "wcert_trim TY h z a c = doN {
     zw \<leftarrow> wcert_bits TY z;
     aw \<leftarrow> wcert_bits TY a;
     cw \<leftarrow> wcert_bits TY c;
     p \<leftarrow> SPECc2 ''add'' (+) zw aw;
     d \<leftarrow> SPECc2 ''sub'' (-) p cw;
     wcert_trim_word d h }"

definition wcert_residue :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int,ecost) nrest" where
  "wcert_residue TY b z a = doN {
     zw \<leftarrow> wcert_bits TY z;
     aw \<leftarrow> wcert_bits TY a;
     d \<leftarrow> SPECc2 ''add'' (+) zw aw;
     out \<leftarrow> wcert_low b d;
     wcert_signed out }"

sepref_register wcert_low wcert_trim_guard wcert_trim_step wcert_trim_word
  "wcert_trim TYPE('l::len2)" "wcert_residue TYPE('l::len2)"

sepref_def wcert_low_impl is "uncurry (wcert_low::nat \<Rightarrow> 'l::len2 word \<Rightarrow> _)"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (word_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a word_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_low_def by sepref

sepref_def wcert_trim_guard_impl is "uncurry (wcert_trim_guard::'l::len2 word \<Rightarrow> _)"
  :: "(word_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wcert_trim_guard_def by sepref

sepref_def wcert_trim_step_impl is "wcert_trim_step"
  :: "(snat_assn' TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_trim_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcert_trim_word_impl is "uncurry (wcert_trim_word :: 'l::len2 word \<Rightarrow> _)"
  :: "(word_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_trim_word_def by sepref

sepref_def wcert_trim_impl is "uncurry3 (PR_CONST (wcert_trim TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
       *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_trim_def by sepref

sepref_def wcert_residue_impl is "uncurry2 (PR_CONST (wcert_residue TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
       *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wcert_residue_def by sepref


definition Kcert_trim :: "(char list,nat) acost" where
  "Kcert_trim = cost ''if'' 1 + (cost ''call'' 1 + (cost ''shl'' 1 + (cost ''add'' 1 +
      (cost ''sub'' 1 + (cost ''and'' 1 + cost ''icmp_ne'' 1)))))"

lemma Kcert_trim_parts:
  "cost ''if'' 1 \<le> Kcert_trim" "cost ''call'' 1 \<le> Kcert_trim"
  "cost ''shl'' 1 \<le> Kcert_trim" "cost ''add'' 1 \<le> Kcert_trim"
  "cost ''sub'' 1 \<le> Kcert_trim" "cost ''and'' 1 \<le> Kcert_trim"
  "cost ''icmp_ne'' 1 \<le> Kcert_trim"
  unfolding Kcert_trim_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kcert_trim: "wfR2 Kcert_trim"
  unfolding Kcert_trim_def by simp

lemma wcert_low_spec:
  assumes W: "h < LENGTH('l::len2)"
  shows "wcert_low h (w::'l word) \<le> SPECT
    (emb (\<lambda>q. q = take_bit h w) (lift_acost (3 *m Kcert_trim)))"
proof -
  let ?K = Kcert_trim
  have S: "((1::'l word) << h) - 1 = mask h"
    unfolding shiftl_def push_bit_eq_mult mask_eq_exp_minus_1 by simp
  have B: "wcert_low h (w::'l word) \<le> SPECT
    (emb (\<lambda>q. q = take_bit h w) (lift_acost ((1+(1+1)) *m ?K)))"
    unfolding wcert_low_def
    apply (rule spec_assertK[OF W])
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(5)]], hypsubst)
    unfolding S take_bit_eq_mask
    by (rule specc2_K[OF Kcert_trim_parts(6)])
  have e: "1+(1+1) = (3::nat)" by simp
  show ?thesis by (rule B[unfolded e])
qed

lemma wcert_word_low_int:
  "take_bit h (word_of_int x :: 'l::len2 word) = word_of_int (take_bit h x)"
  by (simp add: of_int_take_bit)

lemma wcert_int_low_word:
  assumes "h < LENGTH('l::len2)"
  shows "sint (take_bit h (word_of_int x :: 'l word)) = take_bit h x"
proof -
  have U: "(2::int)^h \<le> 2^(LENGTH('l)-1)" using assms by (intro power_increasing) simp_all
  have C: "take_bit h x < (2::int)^h" by (rule take_bit_int_less_exp)
  have L: "0 \<le> take_bit h x" by (rule take_bit_nonnegative)
  have L': "- ((2::int)^(LENGTH('l)-1)) \<le> take_bit h x"
    by (rule order_trans[OF _ L]) simp
  have A: "signed_take_bit (LENGTH('l)-1) (take_bit h x) = take_bit h x"
    by (rule signed_take_bit_int_eq_self[OF L' less_le_trans[OF C U]])
  show ?thesis unfolding wcert_word_low_int signed_of_int of_int_eq_id id_apply
    using A by (simp only: One_nat_def)
qed

lemma wcert_trim_guard_spec:
  assumes W: "h < LENGTH('l::len2)"
  shows "wcert_trim_guard (word_of_int x :: 'l word) h \<le>
       SPECT [(take_bit h x \<noteq> 0) \<mapsto> lift_acost (4 *m Kcert_trim)]"
proof -
  let ?K = Kcert_trim
  have eq: "(take_bit h (word_of_int x :: 'l word) = 0) = (take_bit h x = 0)"
    using wcert_int_low_word[OF W, of x] by (metis of_int_0 sint_0 wcert_word_low_int)
  have S: "wcert_trim_guard (word_of_int x :: 'l word) h \<le> SPECT
    (emb (\<lambda>r. r = (take_bit h x \<noteq> 0)) (lift_acost ((3+1) *m ?K)))"
    unfolding wcert_trim_guard_def
    apply (rule spec_bindK[OF wcert_low_spec[OF W]], hypsubst)
    apply (rule spec_postK[OF specc2_K[OF Kcert_trim_parts(7)]])
    by (simp only: op_neq_def eq)
  have e: "3+1 = (4::nat)" by simp
  show ?thesis unfolding SPECT_single_emb' by (rule S[unfolded e])
qed

lemma wcert_trim_step_spec:
  assumes H: "0 < h"
  shows "wcert_trim_step h \<le> SPECT
     (emb (\<lambda>q. q = h-1) (lift_acost (1 *m Kcert_trim)))"
  unfolding wcert_trim_step_def
  by (rule spec_assertK[OF H], rule specc2_K[OF Kcert_trim_parts(5)])

lemma wcert_trim_word_spec:
  fixes x :: int
  assumes W: "h < LENGTH('l::len2)"
  defines "b \<equiv> fst (trim_bits h x)"
  shows "wcert_trim_word (word_of_int x :: 'l word) h \<le> SPECT
    (emb (\<lambda>q. q=b) (lift_acost ((7 * (h-b) + 6) *m Kcert_trim)))"
proof -
  let ?K = Kcert_trim
  let ?D = "4 *m ?K"
  let ?J = "cost ''if'' 1"
  let ?A = "cost ''call'' 1"
  let ?g = "\<lambda>i. take_bit i x \<noteq> 0"
  let ?I = "\<lambda>i. b \<le> i \<and> i \<le> h"
  let ?E = "\<lambda>i. (7 * (i-b)) *m ?K"
  have S: "b \<le> h" "\<forall>i. i \<le> b \<longleftrightarrow> i \<le> h \<and> (2::int)^i dvd x"
    using trim_bits_spec[OF prod.collapse[symmetric], of h x] by (simp_all add: b_def)
  have R: "wcert_trim_word (word_of_int x :: 'l word) h \<le> SPECT
    (emb (\<lambda>q. ?I q \<and> \<not>?g q) (lift_acost (?E h + (?D + ?J + ?A))))"
    unfolding wcert_trim_word_def
  proof (rule while_rule[where I="?I" and g="?g" and E="?E" and B="\<lambda>_. 1 *m ?K" and Cc="?D"])
    show "?I h" using S(1) by simp
    show "wfR2 (?E i)" for i by (rule wfR2_costmult[OF wfR2_Kcert_trim])
    fix i assume I: "?I i"
    have i: "i < LENGTH('l)" using I W by simp
    show "wcert_trim_guard (word_of_int x :: 'l word) i \<le> SPECT [?g i \<mapsto> lift_acost ?D]"
      by (rule wcert_trim_guard_spec[OF i])
  next
    fix i assume I: "?I i" and G: "?g i"
    have p: "b < i"
    proof (rule ccontr)
      assume "\<not>b<i"
      then have ib: "i \<le> b" by simp
      have dv: "(2::int)^i dvd x" using iffD1[OF S(2)[rule_format, of i] ib] by blast
      have "take_bit i x = 0" using dv by (simp only: take_bit_eq_0_iff)
      then show False using G by contradiction
    qed
    then have p0: "0 < i" by simp
    have I': "?I (i-1)" using I p by presburger
    have E': "?E i = ?E (i-1) + 7 *m ?K"
    proof -
      have e: "7 * (i-b) = 7 * (i-1-b) + 7" using p by presburger
      show ?thesis unfolding e costmult_add_left ..
    qed
    have e: "4+1+1+1 = (7::nat)" by simp
    have B: "(4 *m ?K + 1 *m ?K) + ?J + ?A \<le>
                (4 *m ?K + 1 *m ?K) + (1 *m ?K) + (1 *m ?K)"
      unfolding costmult_one
      by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF acost_le_refl Kcert_trim_parts(1)] Kcert_trim_parts(2)])
    have B': "(4 *m ?K + 1 *m ?K) + ?J + ?A \<le> 7 *m ?K"
    proof -
      note B
      also have "(4 *m ?K + 1 *m ?K) + (1 *m ?K) + (1 *m ?K) = (4+1+1+1) *m ?K"
        by (simp only: costmult_add_left)
      also have "(4+1+1+1) *m ?K = 7 *m ?K" unfolding e ..
      finally show ?thesis .
    qed
    have BB: "?E (i-1) + (?D + 1 *m ?K + ?J + ?A) \<le> ?E i"
      unfolding E' by (rule acost_add_mono_nat[OF acost_le_refl B'])
    show "wcert_trim_step i \<le>
       SPECT (emb (\<lambda>r. ?I r \<and> ?E r + (?D + 1 *m ?K + ?J + ?A) \<le> ?E i)
           (lift_acost (1 *m ?K)))"
      apply (rule spec_postK[OF wcert_trim_step_spec[OF p0]])
      using I' BB by auto
  qed
  have E: "wcert_trim_word (word_of_int x :: 'l word) h \<le> SPECT
    (emb (\<lambda>q. q=b) (lift_acost (?E h + (?D + ?J + ?A))))"
  proof (rule spec_postK[OF R])
    fix q assume Q: "?I q \<and> \<not>?g q"
    have dv: "(2::int)^q dvd x" using Q by (simp only: not_not take_bit_eq_0_iff)
    have bq: "b\<le>q" and qh: "q\<le>h" using Q by blast+
    show "q=b" by (rule antisym[OF iffD2[OF S(2)[rule_format, of q] conjI[OF qh dv]] bq])
  qed
  have B: "(4 *m ?K) + ?J + ?A \<le> (4 *m ?K) + (1 *m ?K) + (1 *m ?K)"
    unfolding costmult_one
    by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF acost_le_refl Kcert_trim_parts(1)] Kcert_trim_parts(2)])
  have e: "4+1+1 = (6::nat)" by simp
  have B': "(4 *m ?K) + ?J + ?A \<le> 6 *m ?K"
  proof -
    note B
    also have "(4 *m ?K) + (1 *m ?K) + (1 *m ?K) = (4+1+1) *m ?K"
      by (simp only: costmult_add_left)
    also have "(4+1+1) *m ?K = 6 *m ?K" unfolding e ..
    finally show ?thesis .
  qed
  show ?thesis unfolding costmult_add_left
    by (rule spec_weaken[OF E acost_add_mono_nat[OF acost_le_refl B']])
qed


lemma wcert_trim_spec:
  fixes z a c :: int
  assumes W: "h < LENGTH('l::len2)"
  defines "b \<equiv> fst (trim_bits h (z+a-c))"
  shows "wcert_trim TYPE('l) h z a c \<le> SPECT
    (emb (\<lambda>q. q=b) (lift_acost ((7 * (h-b) + 8) *m Kcert_trim)))"
proof -
  let ?K = Kcert_trim
  let ?z = "word_of_int z :: 'l word"
  let ?a = "word_of_int a :: 'l word"
  let ?c = "word_of_int c :: 'l word"
  have R: "wcert_trim_word ((?z+?a)-?c) h \<le> SPECT
      (emb (\<lambda>q. q=b) (lift_acost ((7 * (h-b) + 6) *m ?K)))"
    using wcert_trim_word_spec[OF W, of "z+a-c"] unfolding b_def by simp
  have X: "wcert_trim TYPE('l) h z a c \<le> SPECT
    (emb (\<lambda>q. q=b) (lift_acost ((1+(1+(7 * (h-b)+6))) *m ?K)))"
    unfolding wcert_trim_def wcert_bits_def nres_bind_left_identity
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(5)]], hypsubst)
    by (rule R)
  have eq: "1+(1+(7 * (h-b)+6)) = 7 * (h-b)+8" by presburger
  show ?thesis by (rule X[unfolded eq])
qed

lemma wcert_residue_spec:
  assumes W: "b < LENGTH('l::len2)"
  shows "wcert_residue TYPE('l) b z a \<le> SPECT
    (emb (\<lambda>q. q=take_bit b (z+a)) (lift_acost (4 *m Kcert_trim)))"
proof -
  let ?K = Kcert_trim
  have E: "sint (take_bit b (word_of_int z + word_of_int a :: 'l word)) = take_bit b (z+a)"
    using wcert_int_low_word[OF W, of "z+a"] by simp
  have X: "wcert_residue TYPE('l) b z a \<le> SPECT
    (emb (\<lambda>q. q=take_bit b (z+a)) (lift_acost ((1+(3+0)) *m ?K)))"
    unfolding wcert_residue_def wcert_bits_def wcert_signed_def nres_bind_left_identity
    apply (rule spec_bindK[OF specc2_K[OF Kcert_trim_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF wcert_low_spec[OF W]], hypsubst)
    by (rule spec_retK) (rule E)
  have eq: "(1+(3+0)) = (4::nat)" by simp
  show ?thesis by (rule X[unfolded eq])
qed

lemma wcert_trim_simr:
  assumes "h < LENGTH('l::len2)"
  shows "simr (=) (3 *m Kcert_trim) (ttrim h z a c 0) (wcert_trim TYPE('l) h z a c)"
  unfolding simr_def ttrim tick_simps costmult_assoc
  by (rule spec_moreK[OF wcert_trim_spec[OF assms]]) presburger

lemmas wcert_trim_llvm =
  llvm_costed_refinement[OF wcert_trim_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wcert_trim_simr[unfolded simr_def]]

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wcert_trim_simr wcert_trim_llvm wcert_residue_spec wfR2_Kcert_trim}) then
    writeln "Public certificate trimming and residues are oracle-free" else error "Oracle dependency in public certificate trim";
\<close>



(* Source: CoreWork/Public_Cert.thy *)
section \<open>Public certificate scan over the flat row-ordered arcs\<close>


type_synonym wcert_st = "nat \<times> bool list \<times> int list"
type_synonym wcert_loop_st = "nat \<times> wcert_st"

abbreviation "wcert_st_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a mlab_assn TY"
abbreviation "wcert_loop_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wcert_st_assn TY"

definition wcert_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> wcert_loop_st
    \<Rightarrow> (wcert_loop_st,ecost) nrest" where
  "wcert_at TY b es s = (case s of (i,h,sn,ta) \<Rightarrow> doN {
    (u,v,z) \<leftarrow> mop_array_nth es i;
    sn' \<leftarrow> mop_array_upd sn u True;
    seen \<leftarrow> mop_array_nth sn' v;
    a \<leftarrow> mop_array_nth ta u;
    s' \<leftarrow> MIf seen
       (doN { c \<leftarrow> mop_array_nth ta v;
              h' \<leftarrow> wcert_trim TY h z a c;
              RETURN (h',sn',ta) })
       (doN { sn'' \<leftarrow> mop_array_upd sn' v True;
              r \<leftarrow> wcert_residue TY b z a;
              ta' \<leftarrow> mop_array_upd ta v r;
              RETURN (h,sn'',ta') });
    ASSERT (i+1 < max_snat LENGTH('l));
    j \<leftarrow> SPECc2 ''add'' (+) i 1;
    RETURN (j,s') })"

definition wcert_go :: "nat \<Rightarrow> wcert_loop_st \<Rightarrow> (bool,ecost) nrest" where
  "wcert_go m s = (case s of (i,h,sn,ta) \<Rightarrow> doN {
    left \<leftarrow> SPECc2 ''icmp_slt'' (<) i m;
    live \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 h;
    SPECc2 ''and'' (\<and>) left live })"

definition wcert_scan :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> wcert_st
    \<Rightarrow> (wcert_st,ecost) nrest" where
  "wcert_scan TY b m es s = doN {
    (_,out) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (wcert_go m) (wcert_at TY b es) (0,s);
    RETURN out }"

definition wpub_cert :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (wcert_st,ecost) nrest" where
  "wpub_cert TY n h m es = doN {
    sn0 \<leftarrow> mop_array_new bool1_assn False n;
    sn \<leftarrow> mop_array_upd sn0 0 True;
    ta \<leftarrow> wmsetup_labels TY n;
    wcert_scan TY h m es (h,sn,ta) }"

sepref_register wcert_go "wcert_at TYPE('l::len2)" "wcert_scan TYPE('l::len2)" "wpub_cert TYPE('l::len2)"

sepref_def wcert_go_impl is "uncurry wcert_go"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wcert_loop_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wcert_go_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcert_at_impl is "uncurry2 (PR_CONST (wcert_at TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k *\<^sub>a (wcert_loop_assn TYPE('l))\<^sup>d
       \<rightarrow>\<^sub>a wcert_loop_assn TYPE('l)"
  unfolding PR_CONST_def wcert_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcert_scan_impl is "uncurry3 (PR_CONST (wcert_scan TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k
       *\<^sub>a (wcert_st_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wcert_st_assn TYPE('l)"
  unfolding PR_CONST_def wcert_scan_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_cert_impl is "uncurry3 (PR_CONST (wpub_cert TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wcert_st_assn TYPE('l)"
  unfolding PR_CONST_def wpub_cert_def
  apply (annot_snat_const "TYPE('l)")
  by sepref


definition Kpub_cert :: "(char list,nat) acost" where
  "Kpub_cert = mop_array_nth_cost + (mop_array_upd_cost + (cost'_narray_new 1 +
     (cost ''icmp_slt'' 1 + Kcert_trim)))"

lemma Kpub_cert_parts:
  "mop_array_nth_cost \<le> Kpub_cert" "mop_array_upd_cost \<le> Kpub_cert"
  "cost'_narray_new 1 \<le> Kpub_cert" "cost ''icmp_slt'' 1 \<le> Kpub_cert"
  "Kcert_trim \<le> Kpub_cert"
  unfolding Kpub_cert_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemmas Kpub_cert_prim =
  Kcert_trim_parts[THEN acost_le_trans_nat[OF _ Kpub_cert_parts(5)]]

lemma wfR2_Kpub_cert: "wfR2 Kpub_cert"
  unfolding Kpub_cert_def using wfR2_Kcert_trim by simp

lemma wcert_set_K:
  "j < length A \<Longrightarrow> mop_array_upd A j x \<le> SPECT
    (emb (\<lambda>r. r = A[j := x]) (lift_acost (1 *m Kpub_cert)))"
  by (rule spec_oneK[OF array_upd_spec Kpub_cert_parts(2)])

definition wcert_model_at :: "nat \<Rightarrow> arc \<Rightarrow> wcert_st \<Rightarrow> wcert_st" where
  "wcert_model_at b e s = (case (e,s) of ((u,v,z),(h,sn,ta)) \<Rightarrow>
    let sn' = sn[u:=True] in
      if sn' ! v then (fst (trim_bits h (z + ta ! u - ta ! v)),sn',ta)
      else (h,sn'[v:=True],ta[v:=take_bit b (z + ta ! u)]))"

lemma wcert_model_bounds:
  "fst (wcert_model_at b e s) \<le> fst s"
  "length (fst (snd (wcert_model_at b e s))) = length (fst (snd s))"
  "length (snd (snd (wcert_model_at b e s))) = length (snd (snd s))"
proof -
  obtain u v z h sn ta where E: "e = (u,v,z)" "s = (h,sn,ta)" by (cases e; cases s) auto
  have F: "fst (trim_bits h (z + ta ! u - ta ! v)) \<le> h"
    using trim_bits_spec[OF prod.collapse[symmetric]] by blast
  show "fst (wcert_model_at b e s) \<le> fst s" unfolding wcert_model_at_def E using F by (simp add: Let_def)
  show "length (fst (snd (wcert_model_at b e s))) = length (fst (snd s))"
    unfolding wcert_model_at_def E by (simp add: Let_def)
  show "length (snd (snd (wcert_model_at b e s))) = length (snd (snd s))"
    unfolding wcert_model_at_def E by (simp add: Let_def)
qed

lemma wcert_counted_at:
  assumes "0 < fst s"
  shows "tval (tscan b (e#es) (fst s) (fst (snd s)) (snd (snd s))) =
    tval (tscan b es (fst (wcert_model_at b e s))
      (fst (snd (wcert_model_at b e s))) (snd (snd (wcert_model_at b e s))))"
    "ttime (tscan b (e#es) (fst s) (fst (snd s)) (snd (snd s))) =
     (3 * (fst s - fst (wcert_model_at b e s)) + 11)
       + ttime (tscan b es (fst (wcert_model_at b e s)) (fst (snd (wcert_model_at b e s))) (snd (snd (wcert_model_at b e s))))"
proof -
  obtain u v z h sn ta where E: "e = (u,v,z)" "s = (h,sn,ta)" by (cases e; cases s) auto
  note H = assms[unfolded E fst_conv]
  show "tval (tscan b (e#es) (fst s) (fst (snd s)) (snd (snd s))) =
    tval (tscan b es (fst (wcert_model_at b e s))
      (fst (snd (wcert_model_at b e s))) (snd (snd (wcert_model_at b e s))))"
    using H unfolding E wcert_model_at_def by (cases "sn[u:=True] ! v") simp_all
  show "ttime (tscan b (e#es) (fst s) (fst (snd s)) (snd (snd s))) =
     (3 * (fst s - fst (wcert_model_at b e s)) + 11)
       + ttime (tscan b es (fst (wcert_model_at b e s)) (fst (snd (wcert_model_at b e s))) (snd (snd (wcert_model_at b e s))))"
    using H unfolding E wcert_model_at_def by (cases "sn[u:=True] ! v") (simp_all add: add_ac)
qed

lemma wcert_at_spec:
  assumes I: "i < length es" "es ! i = (u,v,z)" "i+1 < max_snat LENGTH('l::len2)"
    and W: "h \<le> b" "b < LENGTH('l)"
    and U: "u < length sn" "v < length sn" "u < length ta" "v < length ta"
  defines "r \<equiv> wcert_model_at b (u,v,z) (h,sn,ta)"
  shows "wcert_at TYPE('l) b es (i,h,sn,ta) \<le>
     SPECT (emb (\<lambda>q. q=(Suc i,r)) (lift_acost ((7 * (h-fst r) + 15) *m Kpub_cert)))"
proof -
  let ?K = Kpub_cert
  let ?sn = "sn[u:=True]"
  let ?s = "?sn ! v"
  let ?a = "ta ! u"
  let ?c = "ta ! v"
  let ?d = "7 * (h-fst r)"
  let ?P = "\<lambda>q. q = r"
  let ?hit = "doN { c \<leftarrow> mop_array_nth ta v;
                  h' \<leftarrow> wcert_trim TYPE('l) h z ?a c;
                  RETURN (h',?sn,ta) }"
  let ?miss = "doN { sn'' \<leftarrow> mop_array_upd ?sn v True;
                   t \<leftarrow> wcert_residue TYPE('l) b z ?a;
                   ta' \<leftarrow> mop_array_upd ta v t;
                   RETURN (h,sn'',ta') }"
  have h: "h < LENGTH('l)" using W by simp
  have v: "v < length ?sn" using U by simp
  have T: "MIf ?s ?hit ?miss \<le> SPECT (emb ?P (lift_acost (((1+(?d+8))+1) *m ?K)))"
  proof (rule mif_K[OF _ _ Kpub_cert_prim(1)])
    assume S: "?s"
    have R: "r = (fst (trim_bits h (z+?a-?c)),?sn,ta)" unfolding r_def wcert_model_at_def using S by simp
    have X: "?hit \<le> SPECT (emb ?P (lift_acost ((1+((?d+8)+0)) *m ?K)))"
      apply (rule spec_bindK[OF nth_K[OF U(4) Kpub_cert_parts(1)]], hypsubst)
      unfolding R fst_conv
      apply (rule spec_bindK[OF spec_weaken[OF wcert_trim_spec[OF h] costmult_mono_right[OF Kpub_cert_parts(5)]]], hypsubst)
      by (rule spec_retK, rule refl)
    have e: "1+((?d+8)+0) = 1+(?d+8)" by simp
    show "?hit \<le> SPECT (emb ?P (lift_acost ((1+(?d+8)) *m ?K)))" by (rule X[unfolded e])
  next
    assume S: "\<not>?s"
    have R: "r = (h,?sn[v:=True],ta[v:=take_bit b (z+?a)])" unfolding r_def wcert_model_at_def using S by simp
    have X: "?miss \<le> SPECT (emb ?P (lift_acost ((1+(4+(1+0))) *m ?K)))"
      apply (rule spec_bindK[OF wcert_set_K[OF v]], hypsubst)
      apply (rule spec_bindK[OF spec_weaken[OF wcert_residue_spec[OF W(2)] costmult_mono_right[OF Kpub_cert_parts(5)]]], hypsubst)
      apply (rule spec_bindK[OF wcert_set_K[OF U(4)]], hypsubst)
      unfolding R by (rule spec_retK, rule refl)
    show "?miss \<le> SPECT (emb ?P (lift_acost ((1+(?d+8)) *m ?K)))"
      by (rule spec_moreK[OF X]) simp
  qed
  have X: "wcert_at TYPE('l) b es (i,h,sn,ta) \<le>
    SPECT (emb (\<lambda>q. q=(Suc i,r)) (lift_acost ((1+(1+(1+(1+(((1+(?d+8))+1)+(1+0)))))) *m ?K)))"
    unfolding wcert_at_def prod.case
    apply (rule spec_bindK[OF nth_K[OF I(1) Kpub_cert_parts(1)]], hypsubst)
    apply (simp only: I(2) prod.case)
    apply (rule spec_bindK[OF wcert_set_K[OF U(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF v Kpub_cert_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF U(3) Kpub_cert_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF T], hypsubst)
    apply (rule spec_assertK[OF I(3)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_cert_prim(4)]], hypsubst)
    by (rule spec_retK) simp
  have e: "1+(1+(1+(1+(((1+(?d+8))+1)+(1+0))))) = ?d+15" by presburger
  show ?thesis by (rule X[unfolded e])
qed


lemma wcert_go_spec:
  "wcert_go m q \<le> SPECT
      [(fst q < m \<and> 0 < fst (snd q)) \<mapsto> lift_acost (3 *m Kpub_cert)]"
proof -
  obtain i h sn ta where Q: "q = (i,h,sn,ta)" by (cases q) auto
  have R: "wcert_go m q \<le> SPECT
    (emb (\<lambda>r. r = (i < m \<and> 0 < h)) (lift_acost ((1+(1+1)) *m Kpub_cert)))"
    unfolding Q wcert_go_def prod.case
    apply (rule spec_bindK[OF specc2_K[OF Kpub_cert_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_cert_parts(4)]], hypsubst)
    by (rule specc2_K[OF Kpub_cert_prim(6)])
  have E: "1+(1+1) = (3::nat)" by simp
  show ?thesis unfolding Q fst_conv snd_conv SPECT_single_emb' by (rule R[unfolded E Q])
qed

lemma tscan_time_pos: "0 < ttime (tscan b es h sn ta)"
proof (cases es)
  case Nil then show ?thesis by simp
next
  case (Cons e xs)
  obtain u v z where E: "e=(u,v,z)" by (cases e)
  show ?thesis unfolding Cons E by simp
qed

lemma tscan_stop: "tval (tscan b es 0 sn ta) = (0,sn,ta)"
proof (cases es)
  case Nil then show ?thesis by simp
next
  case (Cons e xs)
  obtain u v z where E: "e=(u,v,z)" by (cases e)
  show ?thesis unfolding Cons E by simp
qed

definition wcert_remaining :: "nat \<Rightarrow> arc list \<Rightarrow> wcert_loop_st \<Rightarrow> wcert_st tick" where
  "wcert_remaining b es q = (case q of (i,h,sn,ta) \<Rightarrow> tscan b (drop i es) h sn ta)"

lemma wcert_remaining_pos: "0 < ttime (wcert_remaining b es q)"
  unfolding wcert_remaining_def by (cases q) (auto intro: tscan_time_pos)

lemma wcert_remaining_call:
  fixes b :: nat
  assumes "fst q < length es" "0 < fst (snd q)"
  defines "q' \<equiv> (Suc (fst q),wcert_model_at b (es ! fst q) (snd q))"
  shows "tval (wcert_remaining b es q) = tval (wcert_remaining b es q')"
    "ttime (wcert_remaining b es q) =
      (3 * (fst (snd q)-fst (snd q'))+11) + ttime (wcert_remaining b es q')"
proof -
  obtain i h sn ta where Q: "q = (i,h,sn,ta)" by (cases q) auto
  have i: "i < length es" and h: "0 < fst (h,sn,ta)" using assms unfolding Q by simp_all
  have D: "drop i es = es ! i # drop (Suc i) es" by (rule Cons_nth_drop_Suc[OF i, symmetric])
  show "tval (wcert_remaining b es q) = tval (wcert_remaining b es q')"
    unfolding q'_def Q fst_conv snd_conv wcert_remaining_def prod.case D
    using wcert_counted_at(1)[OF h, of b "es ! i" "drop (Suc i) es"] by (cases "wcert_model_at b (es ! i) (h,sn,ta)") auto
  show "ttime (wcert_remaining b es q) =
    (3 * (fst (snd q)-fst (snd q'))+11) + ttime (wcert_remaining b es q')"
    unfolding q'_def Q fst_conv snd_conv wcert_remaining_def prod.case D
    using wcert_counted_at(2)[OF h, of b "es ! i" "drop (Suc i) es"] by (cases "wcert_model_at b (es ! i) (h,sn,ta)") auto
qed

lemma wcert_remaining_exit:
  assumes "m = length es" "\<not> (fst q<m \<and> 0 < fst (snd q))"
  shows "tval (wcert_remaining b es q) = snd q"
proof -
  obtain i h sn ta where Q: "q = (i,h,sn,ta)" by (cases q) auto
  show ?thesis unfolding Q wcert_remaining_def prod.case snd_conv
    using assms unfolding Q by (cases "i<m") (auto simp: tscan_stop)
qed

lemma wcert_time_split:
  fixes t u d :: nat
  assumes "t=(3*d+11)+u" "0<u"
  shows "3*(t-1) = 3*(u-1) + 3*(3*d+11)"
  using assms by presburger

theorem wcert_scan_simr:
  assumes m: "m = length es" "m < max_snat LENGTH('l::len2)"
    and W: "h \<le> b" "b < LENGTH('l)"
    and L: "length sn=n" "length ta=n"
    and A: "\<forall>(u,v,z)\<in>set es. u<n \<and> v<n"
  shows "simr (=) (5 *m Kpub_cert) (tscan b es h sn ta)
     (wcert_scan TYPE('l) b m es (h,sn,ta))"
proof -
  let ?K = Kpub_cert
  let ?body = "wcert_at TYPE('l) b es"
  let ?s0 = "(0,h,sn,ta)"
  let ?R = "wcert_remaining b es"
  let ?T = "\<lambda>q. ttime (?R q)"
  let ?V = "tval (?R ?s0)"
  let ?G = "\<lambda>q. fst q < m \<and> 0 < fst (snd q)"
  let ?I = "\<lambda>q. fst q \<le> m \<and> fst (snd q) \<le> b \<and>
     length (fst (snd (snd q)))=n \<and> length (snd (snd (snd q)))=n \<and> tval (?R q)=?V"
  let ?Q = "\<lambda>q. wcert_model_at b (es ! fst q) (snd q)"
  let ?d = "\<lambda>q. fst (snd q) - fst (?Q q)"
  let ?B = "\<lambda>q. (7 * ?d q + 15) *m ?K"
  let ?E = "\<lambda>q. (3*(?T q-1)) *m ?K"
  let ?C = "3 *m ?K"
  let ?J = "cost ''if'' 1"
  let ?CC = "cost ''call'' 1"
  let ?M = "monadic_WHILEIT (\<lambda>_. True) (wcert_go m) ?body ?s0"
  have Z: "?M \<le> SPECT (emb (\<lambda>q. ?I q \<and> \<not>?G q) (lift_acost (?E ?s0 + (?C + ?J + ?CC))))"
  proof (rule while_rule[where I="?I" and g="?G" and E="?E" and B="?B" and Cc="?C"])
    show "?I ?s0" using L W by simp
    show "wfR2 (?E q)" for q by (rule wfR2_costmult[OF wfR2_Kpub_cert])
    fix q assume I: "?I q"
    show "wcert_go m q \<le> SPECT [?G q \<mapsto> lift_acost ?C]" by (rule wcert_go_spec)
  next
    fix q assume I: "?I q" and G: "?G q"
    obtain i' h' sn' ta' where q: "q = (i',h',sn',ta')" by (cases q) auto
    let ?q = "(Suc (fst q),?Q q)"
    have i: "i'<length es" and hp: "0 < fst (snd q)" using G m(1) unfolding q by simp_all
    have wi: "i'+1 < max_snat LENGTH('l)" using i m by presburger
    obtain u v z where E: "es ! i' = (u,v,z)" by (cases "es ! i'") auto
    have uv: "u<n" "v<n" using A nth_mem[OF i] unfolding E by auto
    have L': "length sn'=n" "length ta'=n" "h'\<le>b" using I unfolding q by simp_all
    have S: "tval (?R q) = tval (?R ?q)"
      by (rule wcert_remaining_call(1)[OF _ hp]) (use i q in simp)
    have I': "?I ?q" using I G S wcert_model_bounds[of b "es ! fst q" "snd q"] by auto
    have T: "?T q = (3 * ?d q+11) + ?T ?q"
      by (rule wcert_remaining_call(2)[OF _ hp, simplified]) (use i q in simp)
    have e: "3*(?T q-1) = 3*(?T ?q-1) + 3*(3 * ?d q+11)"
      by (rule wcert_time_split[OF T wcert_remaining_pos])
    have EC: "?E q = ?E ?q + (3*(3 * ?d q+11)) *m ?K"
      unfolding e costmult_add_left ..
    have U: "?C + ?B q + ?J + ?CC \<le>
           ?C + ?B q + (1 *m ?K) + (1 *m ?K)"
      unfolding costmult_one
      by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF acost_le_refl Kpub_cert_prim(1)] Kpub_cert_prim(2)])
    have U': "?C + ?B q + ?J + ?CC \<le> (3*(3 * ?d q+11)) *m ?K"
    proof -
      note U
      also have "?C + ?B q + (1 *m ?K) + (1 *m ?K) = (3+(7 * ?d q+15)+1+1) *m ?K"
        by (simp only: costmult_add_left)
      also have "\<dots> \<le> (3*(3 * ?d q+11)) *m ?K"
      proof (rule costmult_mono_left)
        have "3+(7*d+15)+1+1 \<le> (3*(3*d+11)::nat)" for d by presburger
        then show "3+(7 * ?d q+15)+1+1 \<le> 3*(3 * ?d q+11)" .
      qed
      finally show ?thesis .
    qed
    have E': "?E ?q + (?C + ?B q + ?J + ?CC) \<le> ?E q"
      unfolding EC by (rule acost_add_mono_nat[OF acost_le_refl U'])
    have S': "?body q \<le> SPECT (emb (\<lambda>r. r=?q) (lift_acost (?B q)))"
      unfolding q fst_conv snd_conv E
      by (rule wcert_at_spec[OF i E wi L'(3) W(2)]) (use L' uv in simp_all)
    show "?body q \<le> SPECT (emb (\<lambda>r. ?I r \<and> ?E r + (?C + ?B q + ?J + ?CC) \<le> ?E q) (lift_acost (?B q)))"
      by (rule spec_postK[OF S']) (use I' E' in auto)
  qed
  have B: "?C + ?J + ?CC \<le> ?C + (1 *m ?K) + (1 *m ?K)"
    unfolding costmult_one
    by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF acost_le_refl Kpub_cert_prim(1)] Kpub_cert_prim(2)])
  have e: "3+1+1 = (5::nat)" by simp
  have B': "?C + ?J + ?CC \<le> 5 *m ?K"
  proof -
    note B
    also have "?C + (1 *m ?K) + (1 *m ?K) = (3+1+1) *m ?K"
      by (simp only: costmult_add_left)
    also have "\<dots> = 5 *m ?K" unfolding e ..
    finally show ?thesis .
  qed
  have Lim: "?E ?s0 + (?C + ?J + ?CC) \<le> (5 * ?T ?s0) *m ?K"
  proof -
    have "?E ?s0 + (?C + ?J + ?CC) \<le> ?E ?s0 + (5 *m ?K)"
      by (rule acost_add_mono_nat[OF acost_le_refl B'])
    also have "\<dots> \<le> (5 * ?T ?s0) *m ?K"
      unfolding costmult_add_left[symmetric]
    proof (rule costmult_mono_left)
      have "0<t \<Longrightarrow> 3*(t-1)+5 \<le> (5*t::nat)" for t by presburger
      then show "3*(?T ?s0-1)+5 \<le> 5 * ?T ?s0" using wcert_remaining_pos by blast
    qed
    finally show ?thesis .
  qed
  have M: "?M \<le> SPECT (emb (\<lambda>q. snd q=?V) (lift_acost ((5 * ?T ?s0) *m ?K)))"
    apply (rule spec_weaken[OF _ Lim])
    apply (rule spec_postK[OF Z])
    using wcert_remaining_exit[OF m(1)] by metis
  have S: "wcert_scan TYPE('l) b m es (h,sn,ta) \<le> SPECT
    (emb (\<lambda>r. r=?V) (lift_acost (((5 * ?T ?s0)+0) *m ?K)))"
    unfolding wcert_scan_def
    apply (rule spec_bindK[OF M])
    apply (simp only: case_prod_beta)
    by (rule spec_retK, rule refl)
  show ?thesis unfolding simr_def costmult_assoc
    using S unfolding wcert_remaining_def prod.case drop_0 add_0
    by (simp only: add_0_right mult.commute)
qed


theorem wpub_cert_simr:
  assumes m: "m = length es" "m < max_snat LENGTH('l::len2)"
    and h: "h < LENGTH('l)" and n: "0<n"
    and A: "\<forall>(u,v,z)\<in>set es. u<n \<and> v<n"
  shows "simr (=) (5 *m Kpub_cert) (tcert n h es) (wpub_cert TYPE('l) n h m es)"
proof -
  let ?K = Kpub_cert
  let ?base_mark = "replicate n False"
  let ?sn = "?base_mark[0:=True]"
  let ?ta = "replicate n (0::int)"
  let ?r = "tscan h es h ?sn ?ta"
  let ?Q = "\<lambda>q. q=tval ?r"
  have A0: "length ?sn=n" "length ?ta=n" by simp_all
  have S: "wcert_scan TYPE('l) h m es (h,?sn,?ta) \<le> SPECT
     (emb ?Q (lift_acost ((ttime ?r * 5) *m ?K)))"
    by (rule wcert_scan_simr[OF m le_refl h A0 A, unfolded simr_def costmult_assoc])
  have B: "mop_array_new bool1_assn False n \<le> SPECT
       (emb (\<lambda>q. q=?base_mark) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_cert_parts(3)]])
  have L: "wmsetup_labels TYPE('l) n \<le> SPECT
       (emb (\<lambda>q. q=?ta) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kpub_cert_parts(3)]])
  have U: "0 < length ?base_mark" using n by simp
  have X: "wpub_cert TYPE('l) n h m es \<le> SPECT
        (emb ?Q (lift_acost (((n+1)+(1+((n+1)+(ttime ?r * 5)))) *m ?K)))"
    unfolding wpub_cert_def
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF wcert_set_K[OF U]], hypsubst)
    apply (rule spec_bindK[OF L], hypsubst)
    by (rule S)
  have V: "tval (tcert n h es) = tval ?r" unfolding tcert_flat by simp
  have T: "ttime (tcert n h es) = 2*n+3+ttime ?r" unfolding tcert_flat by (simp add: add_ac)
  show ?thesis unfolding simr_def V T costmult_assoc
  proof (rule spec_moreK[OF X])
    have "(n+1)+(1+((n+1)+(t*5))) \<le> (2*n+3+t)*5" for t :: nat by presburger
    then show "(n+1)+(1+((n+1)+(ttime ?r * 5))) \<le> (2*n+3+ttime ?r)*5" .
  qed
qed

lemma wcert_scan_layout:
  "fst (tval (tscan b es h sn ta)) \<le> h \<and>
   length (fst (snd (tval (tscan b es h sn ta)))) = length sn \<and>
   length (snd (snd (tval (tscan b es h sn ta)))) = length ta"
proof (induction es arbitrary: h sn ta)
  case Nil then show ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases "0<h")
    case False then have "h=0" by simp
    then show ?thesis by (simp only: tscan_stop fst_conv snd_conv le_refl)
  next
    case True
    let ?r = "wcert_model_at b e (h,sn,ta)"
    have hp: "0<fst (h,sn,ta)" using True by simp
    note T = wcert_counted_at(1)[OF hp, of b e es, unfolded fst_conv snd_conv]
    note I = Cons.IH[of "fst ?r" "fst (snd ?r)" "snd (snd ?r)"]
    note W = wcert_model_bounds[of b e "(h,sn,ta)", unfolded fst_conv snd_conv]
    show ?thesis unfolding T using I W by auto
  qed
qed

lemma wpub_cert_layout:
  "fst (tval (tcert n h es)) \<le> h"
  "length (fst (snd (tval (tcert n h es)))) = n"
  "length (snd (snd (tval (tcert n h es)))) = n"
  using wcert_scan_layout[of h es h "(replicate n False)[0:=True]" "replicate n 0"]
  unfolding tcert_flat by simp_all

lemmas wcert_scan_llvm =
  llvm_costed_refinement[OF wcert_scan_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wcert_scan_simr[unfolded simr_def]]

lemmas wpub_cert_llvm =
  llvm_costed_refinement[OF wpub_cert_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_cert_simr[unfolded simr_def]]

lemma wfR2_wpub_cert: "wfR2 (5 *m Kpub_cert)"
  by (rule wfR2_costmult[OF wfR2_Kpub_cert])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wcert_scan_simr wcert_scan_llvm wpub_cert_simr wpub_cert_llvm wfR2_wpub_cert wpub_cert_layout}) then
    writeln "Public certificate scan and setup are oracle-free" else error "Oracle dependency in public certificate scan";
\<close>



(* Source: CoreWork/Public_Bits.thy *)
section \<open>Computing the public core's bit length\<close>


definition wpub_bits_guard :: "nat \<times> nat \<Rightarrow> (bool,ecost) nrest" where
  "wpub_bits_guard s = (case s of (x,c) \<Rightarrow> SPECc2 ''icmp_slt'' (<) 0 x)"

definition wpub_bits_step :: "'l::len2 itself \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wpub_bits_step TY s = (case s of (x,c) \<Rightarrow> doN {
      ASSERT (2 < max_snat LENGTH('l) \<and> c+1 < max_snat LENGTH('l));
      xn \<leftarrow> SPECc2 ''udiv'' (div) x 2;
      cn \<leftarrow> SPECc2 ''add'' (+) c 1;
      RETURN (xn,cn) })"

definition wpub_bits :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wpub_bits TY x = doN {
      (_,c) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) wpub_bits_guard (wpub_bits_step TY) (x,0);
      RETURN c }"

sepref_register "wpub_bits_step TYPE('l::len2)" "wpub_bits TYPE('l::len2)"

sepref_def wpub_bits_step_impl is "PR_CONST (wpub_bits_step TYPE('l::len2))"
  :: "(snat_assn' TYPE('l::len2) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_bits_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_bits_impl is "PR_CONST (wpub_bits TYPE('l::len2))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_bits_def wpub_bits_guard_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_bits :: "(char list,nat) acost" where
  "Kpub_bits = (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1)
      + (cost ''udiv'' 1 + cost ''add'' 1)"

lemma Kpub_bits_parts:
  "cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> Kpub_bits"
  "cost ''udiv'' 1 \<le> Kpub_bits" "cost ''add'' 1 \<le> Kpub_bits"
  unfolding Kpub_bits_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_bits: "wfR2 Kpub_bits"
  unfolding Kpub_bits_def by simp

lemma wpub_bits_cond_spec:
  "wpub_bits_guard s \<le> SPECT [(0 < fst s) \<mapsto> lift_acost (cost ''icmp_slt'' 1)]"
  unfolding wpub_bits_guard_def SPECc2_def
  by (cases s) (rule gwp_specifies_I; refine_vcg \<open>-\<close>; simp add: lift_acost_cost one_enat_def lift_acost_zero)

lemma wpub_bits_step_spec:
  assumes F: "2 < max_snat LENGTH('l::len2)" "c+1 < max_snat LENGTH('l)"
  shows "wpub_bits_step TYPE('l) (x,c) \<le> SPECT
     (emb (\<lambda>r. r = (x div 2,Suc c)) (lift_acost (2 *m Kpub_bits)))"
proof -
  have e0: "(2::nat) = 1+(1+0)" by simp
  have e: "2 *m Kpub_bits = (1+(1+0)) *m Kpub_bits" by (rule arg_cong[OF e0])
  show ?thesis unfolding wpub_bits_step_def prod.case e
    apply (rule spec_assertK[OF conjI[OF F(1) F(2)]])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_bits_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_bits_parts(3)]], hypsubst)
    by (rule spec_retK[where n=0]) simp
qed

theorem wpub_bits_simr:
  assumes W: "x < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
  shows "simr (=) (3 *m Kpub_bits) (tbits x) (wpub_bits TYPE('l) x)"
proof -
  let ?K = Kpub_bits
  let ?s = "(x,0::nat)"
  let ?I = "\<lambda>(z,c). c + bits z = bits x"
  let ?P = "\<lambda>q. (3 * bits (fst q)) *m ?K"
  let ?C = "cost ''icmp_slt'' 1"
  let ?Q = "?C + cost ''if'' 1 + cost ''call'' 1"
  let ?body = "wpub_bits_step TYPE('l)"
  let ?L = "monadic_WHILEIT (\<lambda>_. True) wpub_bits_guard ?body ?s"
  have L: "?L \<le> SPECT (emb (\<lambda>q. ?I q \<and> \<not>0 < fst q) (lift_acost (?P ?s + ?Q)))"
  proof (rule while_rule[where I="?I" and g="\<lambda>q. 0 < fst q" and E="?P" and Cc="?C" and B="\<lambda>_. 2 *m ?K"])
    show "?I ?s" by simp
    show "wfR2 (?P q)" for q by (rule wfR2_costmult[OF wfR2_Kpub_bits])
    fix q assume inv: "?I q"
    show "wpub_bits_guard q \<le> SPECT [(0 < fst q) \<mapsto> lift_acost ?C]" by (rule wpub_bits_cond_spec)
  next
    fix q assume inv: "?I q" and go: "0 < fst q"
    obtain z c where q: "q = (z,c)" by (cases q)
    let ?q = "(z div 2,Suc c)"
    have pos: "0 < z" using go unfolding q by simp
    have remain: "bits z = Suc (bits (z div 2))" by (rule bits_pos[OF pos])
    have c: "c+1 < max_snat LENGTH('l)"
      using remain bits_le[of x] inv[unfolded q prod.case] W(1) by presburger
    have I': "?I ?q" using inv remain unfolding q by simp
    have C: "?C + 2 *m ?K + cost ''if'' 1 + cost ''call'' 1 \<le> 3 *m ?K"
    proof -
      have eq: "(3::nat) = 2+1" by simp
      show ?thesis unfolding eq costmult_add_left costmult_one
        using acost_add_mono_nat[OF acost_le_refl Kpub_bits_parts(1), of "2 *m ?K"] by (simp add: add_ac)
    qed
    have pieces: "3 * bits z = 3 * bits (z div 2) + 3" using remain by presburger
    have eq: "?P q = ?P ?q + 3 *m ?K" unfolding q fst_conv pieces costmult_add_left ..
    have D: "?P ?q + (?C + 2 *m ?K + cost ''if'' 1 + cost ''call'' 1) \<le> ?P q"
      unfolding eq by (rule acost_add_mono_nat[OF acost_le_refl C])
    show "?body q \<le> SPECT (emb (\<lambda>r. ?I r \<and>
         ?P r + (?C + 2 *m ?K + cost ''if'' 1 + cost ''call'' 1) \<le> ?P q) (lift_acost (2 *m ?K)))"
      unfolding q
      apply (rule spec_postK[OF wpub_bits_step_spec[OF W(2) c]])
      using I' D unfolding q by auto
  qed
  have H: "?L \<le> SPECT (emb (\<lambda>q. snd q = bits x) (lift_acost (?P ?s + ?Q)))"
  proof (rule spec_postK[OF L])
    fix q assume i: "?I q \<and> \<not>0 < fst q"
    show "snd q = bits x" using i by (cases q) auto
  qed
  have rate: "?P ?s + ?Q \<le> (3 * bits x + 1) *m ?K"
    unfolding fst_conv costmult_add_left costmult_one by (rule acost_add_mono_nat[OF acost_le_refl Kpub_bits_parts(1)])
  have R: "wpub_bits TYPE('l) x \<le> SPECT (emb (\<lambda>r. r = bits x) (lift_acost (((3 * bits x + 1)+0) *m ?K)))"
    unfolding wpub_bits_def
    apply (rule spec_bindK[OF spec_weaken[OF H rate]])
    apply (simp only: case_prod_beta)
    by (rule spec_retK[where n=0]) (rule refl)
  show ?thesis unfolding simr_def tbits_val tbits_time costmult_assoc
    by (rule spec_moreK[OF R]) presburger
qed

lemmas wpub_bits_llvm =
  llvm_costed_refinement[OF wpub_bits_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_bits_simr[unfolded simr_def]]

lemma wfR2_wpub_bits: "wfR2 (3 *m Kpub_bits)"
  by (rule wfR2_costmult[OF wfR2_Kpub_bits])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_bits_simr wpub_bits_llvm wfR2_wpub_bits}) then
    writeln "Public bit-length refinement is oracle-free" else error "Oracle dependency in public bit-length";
\<close>



(* Source: CoreWork/Public_Sqrt.thy *)
section \<open>Computing the public core's integer square root\<close>


definition wpub_sqrt_step :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wpub_sqrt_step TY y i c = doN {
      ASSERT (i+1 < max_snat LENGTH('l));
      t \<leftarrow> SPECc2 ''add'' (+) i 1;
      ASSERT (t*t < max_snat LENGTH('l));
      tt \<leftarrow> SPECc2 ''mul'' (*) t t;
      fits \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) tt y;
      MIf fits (doN { ASSERT (c+1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) c 1 })
        (RETURN c) }"

definition wpub_sqrt :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wpub_sqrt TY y = wfor TY 0 y (wpub_sqrt_step TY y) 0"

sepref_register "wpub_sqrt_step TYPE('l::len2)" "wpub_sqrt TYPE('l::len2)"

sepref_def wpub_sqrt_step_impl is "uncurry2 (PR_CONST (wpub_sqrt_step TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>d \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_sqrt_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_sqrt_impl is "PR_CONST (wpub_sqrt TYPE('l::len2))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_sqrt_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_sqrt :: "(char list,nat) acost" where
  "Kpub_sqrt = cost ''add'' 1 + (cost ''mul'' 1 + (cost ''icmp_sle'' 1 + (cost ''if'' 1
      + (for_it_cost + for_exit_cost))))"

lemma Kpub_sqrt_parts:
  "cost ''add'' 1 \<le> Kpub_sqrt" "cost ''mul'' 1 \<le> Kpub_sqrt"
  "cost ''icmp_sle'' 1 \<le> Kpub_sqrt" "cost ''if'' 1 \<le> Kpub_sqrt"
  "for_it_cost \<le> Kpub_sqrt" "for_exit_cost \<le> Kpub_sqrt"
  unfolding Kpub_sqrt_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_sqrt: "wfR2 Kpub_sqrt"
  unfolding Kpub_sqrt_def for_it_cost_def for_exit_cost_def by simp

definition wpub_sqrt_f where "wpub_sqrt_f y t c = (if t*t \<le> y then Suc c else c)"

lemma wpub_sqrt_step_spec:
  assumes F: "i+1 < max_snat LENGTH('l::len2)" "(i+1)*(i+1) < max_snat LENGTH('l)" "c+1 < max_snat LENGTH('l)"
  shows "wpub_sqrt_step TYPE('l) y i c \<le> SPECT
     (emb (\<lambda>r. r = wpub_sqrt_f y (Suc i) c) (lift_acost (5 *m Kpub_sqrt)))"
proof -
  let ?t = "i+1"
  let ?K = Kpub_sqrt
  let ?P = "\<lambda>r. r = wpub_sqrt_f y (Suc i) c"
  have si: "Suc i = ?t" by simp
  have sc: "Suc c = c+1" by simp
  have B: "MIf (?t*?t \<le> y) (doN { ASSERT (c+1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) c 1 })
        (RETURN c) \<le> SPECT (emb ?P (lift_acost ((1+1) *m ?K)))"
  proof (rule mif_K[OF _ _ Kpub_sqrt_parts(4)])
    assume H: "?t*?t \<le> y"
    show "(doN { ASSERT (c+1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) c 1 })
        \<le> SPECT (emb ?P (lift_acost (1 *m ?K)))"
      apply (rule spec_assertK[OF F(3)])
      unfolding wpub_sqrt_f_def si sc if_P[OF H]
      by (rule specc2_K[OF Kpub_sqrt_parts(1)])
  next
    assume H: "\<not>?t*?t \<le> y"
    show "RETURNT c \<le> SPECT (emb ?P (lift_acost (1 *m ?K)))"
      apply (rule spec_retK)
      unfolding wpub_sqrt_f_def si if_not_P[OF H] ..
  qed
  have e0: "(5::nat) = 1+(1+(1+(1+1)))" by simp
  have e: "5 *m ?K = (1+(1+(1+(1+1)))) *m ?K" by (rule arg_cong[OF e0])
  show ?thesis unfolding wpub_sqrt_step_def e
    apply (rule spec_assertK[OF F(1)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_sqrt_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF F(2)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_sqrt_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_sqrt_parts(3)]], hypsubst)
    by (rule B)
qed

lemma tpub_sqrt_fold:
  "tval (tsqrt y) = fold (wpub_sqrt_f y) [1..<Suc y] 0"
  unfolding tsqrt_def wpub_sqrt_f_def by (simp add: tfold_val[of _ "\<lambda>t c. if t*t \<le> y then Suc c else c"])

lemma tpub_sqrt_time: "ttime (tsqrt y) = 3*y+1"
proof -
  have Q: "ttime (tfold (\<lambda>t c. step 3 (wpub_sqrt_f y t c)) xs c) = 3 * length xs + 1" for xs c
    by (induction xs arbitrary: c) (simp_all add: add_ac)
  show ?thesis unfolding tsqrt_def wpub_sqrt_f_def[symmetric]
    by (simp only: Q length_upt diff_Suc_1)
qed

theorem wpub_sqrt_simr:
  assumes F: "y*y < max_snat LENGTH('l::len2)"
  shows "simr (=) (2 *m Kpub_sqrt) (tsqrt y) (wpub_sqrt TYPE('l) y)"
proof -
  let ?K = Kpub_sqrt
  let ?I = "\<lambda>i c. c = fold (wpub_sqrt_f y) [1..<Suc i] 0"
  have y: "y < max_snat LENGTH('l)"
  proof -
    have "y \<le> y*y" by (cases y) simp_all
    then show ?thesis using F by (rule le_less_trans)
  qed
  have L: "wfor TYPE('l) 0 y (wpub_sqrt_step TYPE('l) y) 0 \<le> SPECT
      (emb (?I y) (lift_acost ((sum_list (map (\<lambda>_. 6::nat) [0..<y]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le y, where I="?I" and C="\<lambda>_. 5 *m ?K"])
    show "?I 0 0" by simp
    show "wfR2 (5 *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kpub_sqrt])
    show "for_exit_cost \<le> ?K" by (rule Kpub_sqrt_parts(6))
    have "5 *m ?K + for_it_cost \<le> (5 *m ?K) + (1 *m ?K)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kpub_sqrt_parts(5))
    then show "5 *m ?K + for_it_cost \<le> 6 *m ?K" unfolding costmult_add_left[symmetric] by simp
    fix i c assume i: "0 \<le> i" "i < y" and C: "?I i c"
    have t: "Suc i \<le> y" using i by simp
    have e: "i+1 < max_snat LENGTH('l)" using le_less_trans[OF t y] by simp
    have z: "i+1 \<le> y" using t by simp
    have s: "(i+1)*(i+1) < max_snat LENGTH('l)"
      by (rule le_less_trans[OF mult_le_mono[OF z z] F])
    have c: "c \<le> i" unfolding C wpub_sqrt_f_def
      using length_filter_le[of "\<lambda>t. t*t \<le> y" "[1..<Suc i]"]
      by (simp only: fold_count add_0 length_upt diff_Suc_1)
    have f: "c+1 < max_snat LENGTH('l)" using c e by presburger
    have U: "[1..<Suc (Suc i)] = [1..<Suc i] @ [Suc i]"
      by (rule upt_Suc_append) simp
    have n: "?I (Suc i) (wpub_sqrt_f y (Suc i) c)"
      unfolding C U fold_append by simp
    show "wpub_sqrt_step TYPE('l) y i c \<le> SPECT (emb (?I (Suc i)) (lift_acost (5 *m ?K)))"
    proof (rule spec_postK[OF wpub_sqrt_step_spec[OF e s f]])
      fix r assume r: "r = wpub_sqrt_f y (Suc i) c"
      show "?I (Suc i) r" unfolding r by (rule n)
    qed
  qed
  have R: "wpub_sqrt TYPE('l) y \<le> SPECT
     (emb (\<lambda>r. r=tval (tsqrt y)) (lift_acost ((6*y+1) *m ?K)))"
    using L unfolding wpub_sqrt_def tpub_sqrt_fold by (simp add: sum_list_triv mult.commute)
  show ?thesis unfolding simr_def tpub_sqrt_time costmult_assoc
    by (rule spec_moreK[OF R]) presburger
qed

lemmas wpub_sqrt_llvm =
  llvm_costed_refinement[OF wpub_sqrt_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_sqrt_simr[unfolded simr_def]]

lemma wfR2_wpub_sqrt: "wfR2 (2 *m Kpub_sqrt)"
  by (rule wfR2_costmult[OF wfR2_Kpub_sqrt])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms tpub_sqrt_time wpub_sqrt_simr wpub_sqrt_llvm wfR2_wpub_sqrt}) then
    writeln "Public square-root refinement is oracle-free" else error "Oracle dependency in public square root";
\<close>



(* Source: CoreWork/Public_Weight.thy *)
section \<open>Largest negated input weight\<close>


definition wpub_nat :: "int \<Rightarrow> (nat,ecost) nrest" where
  "wpub_nat x = doN { ASSERT (0 \<le> x); RETURN (nat x) }"

lemma wpub_nat_hfref[sepref_fr_rules]:
  "(\<lambda>x. return x,wpub_nat) \<in> (sint_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding wpub_nat_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

definition wpub_weight_at :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> (int,ecost) nrest" where
  "wpub_weight_at TY ws i acc = doN {
     x \<leftarrow> mop_array_nth ws i;
     neg \<leftarrow> SPECc2 ''icmp_slt'' (<) x (0::int);
     MIf neg
       (doN { ASSERT (- x \<in> sints LENGTH('l));
          p \<leftarrow> SPECc2 ''sub'' (-) (0::int) x;
          large \<leftarrow> SPECc2 ''icmp_slt'' (<) acc p;
          MIf large (RETURN p) (RETURN acc) })
       (RETURN acc) }"

definition wpub_weight :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (nat,ecost) nrest" where
  "wpub_weight TY m ws = doN {
     acc \<leftarrow> wfor TY 0 m (wpub_weight_at TY ws) (1::int);
     wpub_nat acc }"

sepref_register wpub_nat "wpub_weight_at TYPE('l::len2)" "wpub_weight TYPE('l::len2)"

sepref_def wpub_weight_at_impl is "uncurry2 (PR_CONST (wpub_weight_at TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_weight_at_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wpub_weight_impl is "uncurry (PR_CONST (wpub_weight TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_weight_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref



(* Source: CoreWork/Public_Weight_Spec.thy *)


definition Kpub_weight :: "(char list,nat) acost" where
  "Kpub_weight = mop_array_nth_cost + (cost ''icmp_slt'' 1 + (cost ''if'' 1 +
     (cost ''sub'' 1 + (for_it_cost + for_exit_cost))))"

lemma Kpub_weight_parts:
  "mop_array_nth_cost \<le> Kpub_weight" "cost ''icmp_slt'' 1 \<le> Kpub_weight"
  "cost ''if'' 1 \<le> Kpub_weight" "cost ''sub'' 1 \<le> Kpub_weight"
  "for_it_cost \<le> Kpub_weight" "for_exit_cost \<le> Kpub_weight"
  unfolding Kpub_weight_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_weight: "wfR2 Kpub_weight"
  unfolding Kpub_weight_def for_it_cost_def for_exit_cost_def by simp

lemma wpub_weight_at_spec:
  assumes i: "i < length ws" and a: "1 \<le> acc"
    and fit: "ws ! i < 0 \<Longrightarrow> - (ws ! i) \<in> sints LENGTH('l::len2)"
  shows "wpub_weight_at TYPE('l) ws i acc \<le> SPECT
    (emb (\<lambda>r. r = max (- (ws ! i)) acc) (lift_acost (6 *m Kpub_weight)))"
proof -
  let ?C = Kpub_weight
  let ?x = "ws ! i"
  let ?P = "\<lambda>r. r = max (- ?x) acc"
  have M: "MIf (acc < -?x) (RETURNT (-?x)) (RETURNT acc) \<le>
      SPECT (emb ?P (lift_acost ((0+1) *m ?C)))"
    by (rule mif_K[OF _ _ Kpub_weight_parts(3)]; rule spec_retK; simp)

  have H: "(doN { ASSERT (-?x \<in> sints LENGTH('l));
         p \<leftarrow> SPECc2 ''sub'' (-) (0::int) ?x;
         large \<leftarrow> SPECc2 ''icmp_slt'' (<) acc p;
         MIf large (RETURN p) (RETURN acc) })
      \<le> SPECT (emb ?P (lift_acost ((1+(1+(0+1))) *m ?C)))"
    if neg: "?x < 0"
    apply (rule spec_assertK[OF fit[OF neg]])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_weight_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_weight_parts(2)]], hypsubst)
    using M by simp
  have F: "wpub_weight_at TYPE('l) ws i acc \<le> SPECT
      (emb ?P (lift_acost ((1+(1+((1+(1+(0+1)))+1))) *m ?C)))"
    unfolding wpub_weight_at_def
    apply (rule spec_bindK[OF nth_K[OF i Kpub_weight_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kpub_weight_parts(2)]], hypsubst)
    apply (rule mif_K[OF H _ Kpub_weight_parts(3)])
    apply assumption
    by (rule spec_retK, rule sym, rule max_absorb2) (use a in linarith)
  have E: "1+(1+((1+(1+(0+1)))+1)) = (6::nat)" by presburger
  show ?thesis using F unfolding E .
qed

lemma wpub_weight_int_max:
  "max (-z) (int m) = int (max (nat (-z)) m)"
proof -
  have "int (max (nat (-z)) m) = max (max (-z) 0) (int m)"
    by (simp add: of_nat_max)
  also have "\<dots> = max (-z) (int m)" by (simp add: max.assoc)
  finally show ?thesis by (rule sym)
qed

lemma wpub_weight_simr:
  assumes m: "m = length cs" "m < max_snat LENGTH('l::len2)"
    and fit: "\<And>z. z \<in> set (weights cs) \<Longrightarrow> z < 0 \<Longrightarrow> -z \<in> sints LENGTH('l)"
  shows "simr (=) (3 *m Kpub_weight) (tweight cs) (wpub_weight TYPE('l) m (weights cs))"
proof (rule simrI)
  let ?C = Kpub_weight
  let ?ws = "weights cs"
  let ?f = "\<lambda>z m. max (nat (-z)) m"
  let ?I = "\<lambda>i r. r = int (fold ?f (take i ?ws) 1)"
  have len: "length ?ws = m" using m(1) by simp
  have W: "wfor TYPE('l) 0 m (wpub_weight_at TYPE('l) ?ws) 1 \<le>
    SPECT (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 7::nat) [0..<m])+1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C="\<lambda>_. 6 *m ?C"])
    show "?I 0 1" by simp
    show "wfR2 (6 *m ?C)" for i by (rule wfR2_costmult[OF wfR2_Kpub_weight])
    show "for_exit_cost \<le> ?C" by (rule Kpub_weight_parts(6))
    have "6 *m ?C + for_it_cost \<le> 6 *m ?C + 1 *m ?C"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kpub_weight_parts(5))
    then show "6 *m ?C + for_it_cost \<le> 7 *m ?C" unfolding costmult_add_left[symmetric] by simp
  next
    fix i acc assume z: "0 \<le> i" "i < m" "?I i acc"
    have idx: "i < length ?ws" using z(2) len by simp
    have pos: "1 \<le> acc" using fold_max_ge[of 1 "\<lambda>z. nat (-z)" "take i ?ws"] z(3) by simp
    have v: "\<And>y. y = max (- (?ws ! i)) acc \<Longrightarrow> ?I (Suc i) y"
      using z(3) unfolding take_Suc_conv_app_nth[OF idx] fold_append by (simp add: wpub_weight_int_max)
    show "wpub_weight_at TYPE('l) ?ws i acc \<le> SPECT (emb (?I (Suc i)) (lift_acost (6 *m ?C)))"
      by (rule spec_postK[OF wpub_weight_at_spec[OF idx pos fit[OF nth_mem[OF idx]]] v])
  qed
  have valW: "fold ?f ?ws 1 = weight_bound cs"
  proof -
    have "weight_bound cs = Max (set (1 # map (\<lambda>z. nat (-z)) ?ws))"
      by (simp add: weight_bound_def)
    also have "\<dots> = fold max (map (\<lambda>z. nat (-z)) ?ws) 1"
      by (rule Max.set_eq_fold)
    also have "\<dots> = fold ?f ?ws 1" by (simp only: fold_map comp_def)
    finally show ?thesis by (rule sym)
  qed
  have C: "wfor TYPE('l) 0 m (wpub_weight_at TYPE('l) ?ws) 1 \<le>
       SPECT (emb (\<lambda>r. r = int (weight_bound cs)) (lift_acost ((7 * m+1) *m ?C)))"
  proof -
    have T: "take m ?ws = ?ws" using len by simp
    have S: "sum_list (map (\<lambda>_. 7::nat) [0..<m])+1 = 7 * m+1"
      by (simp add: sum_list_triv mult.commute)
    show ?thesis using W unfolding S T valW .
  qed
  have e: "7 * m+1 = (7 * m+1)+0" by simp
  show "wpub_weight TYPE('l) m ?ws \<le> SPECT
      (emb (\<lambda>r. r = tval (tweight cs)) (lift_acost ((7 * m+1) *m ?C)))"
    unfolding tweight_eq tick_simps wpub_weight_def
    apply (subst e, rule spec_bindK[OF C], hypsubst)
    unfolding wpub_nat_def
    by (rule spec_assertK, simp, rule spec_retK) simp
  show "(7 * m+1) *m ?C \<le> ttime (tweight cs) *m (3 *m ?C)"
    unfolding tweight_eq tick_simps costmult_assoc
    by (rule costmult_mono_left) (use m(1) in simp)
qed

lemmas wpub_weight_llvm =
  llvm_costed_refinement[OF wpub_weight_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_weight_simr[unfolded simr_def]]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wpub_weight_simr wpub_weight_llvm})
  then writeln "Public weight refinement is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: CoreWork/Public_Power.thy *)


definition wpub_pow2 :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wpub_pow2 TY k = doN {
    ASSERT (k < LENGTH('l) \<and> (1::nat) << k < max_snat LENGTH('l));
    SPECc2 ''shl'' (<<) 1 k }"

sepref_register "wpub_pow2 TYPE('l::len2)"

sepref_def wpub_pow2_impl is "PR_CONST (wpub_pow2 TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_pow2_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wpub_shift_one: "(1::nat) << k = 2 ^ k"
  by (simp add: shiftl_def push_bit_eq_mult)

lemma wpub_pow2_simr:
  assumes k: "k < LENGTH('l::len2)" "2^k < max_snat LENGTH('l)"
  shows "simr (=) (cost ''shl'' 1) (tpow2 k) (wpub_pow2 TYPE('l) k)"
proof (rule simrI)
  have S: "SPECc2 ''shl'' (<<) (1::nat) k \<le> SPECT (emb (\<lambda>x. x = (1::nat) << k) (lift_acost (cost ''shl'' 1)))"
    by (rule specc2_spec)
  show "wpub_pow2 TYPE('l) k \<le> SPECT (emb (\<lambda>x. x = tval (tpow2 k)) (lift_acost (cost ''shl'' 1)))"
    unfolding wpub_pow2_def tpow2_val wpub_shift_one
    by (rule spec_assertK[OF conjI[OF k]]) (rule S[unfolded wpub_shift_one])
  show "cost ''shl'' 1 \<le> ttime (tpow2 k) *m cost ''shl'' 1"
    by (rule acost_le_scale) (simp add: tpow2_time)
qed

lemmas wpub_pow2_llvm =
  llvm_costed_refinement[OF wpub_pow2_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_pow2_simr[unfolded simr_def]]

lemma wfR2_Kpub_pow2: "wfR2 (cost ''shl'' (1::nat))"
  by simp

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wpub_pow2_simr wpub_pow2_llvm})
  then writeln "Public power refinement is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: CoreWork/Public_Level_Table.thy *)
section \<open>The public core's radix-level table\<close>


definition wpub_lev_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list,ecost) nrest" where
  "wpub_lev_at TY rad i xs = doN {
      zi \<leftarrow> SPECc2 ''icmp_eq'' (=) i 0;
      zr \<leftarrow> SPECc2 ''icmp_eq'' (=) rad 0;
      z \<leftarrow> SPECc2 ''or'' (\<or>) zi zr;
      MIf z (RETURN xs) (doN {
        ASSERT (rad < LENGTH('l));
        j \<leftarrow> SPECc2 ''lshr'' (>>) i rad;
        b \<leftarrow> mop_array_nth xs j;
        ASSERT (b+1 < max_snat LENGTH('l));
        bb \<leftarrow> SPECc2 ''add'' (+) b 1;
        mop_array_upd xs i bb }) }"

definition wpub_lev :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list,ecost) nrest" where
  "wpub_lev TY rad y = doN {
      a \<leftarrow> mop_array_new (snat_assn' TY) (0::nat) y;
      wfor TY 0 y (wpub_lev_at TY rad) a }"

sepref_register "wpub_lev_at TYPE('l::len2)" "wpub_lev TYPE('l::len2)"

sepref_def wpub_lev_at_impl is "uncurry2 (PR_CONST (wpub_lev_at TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (mnat_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mnat_assn TYPE('l)"
  unfolding PR_CONST_def wpub_lev_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_lev_impl is "uncurry (PR_CONST (wpub_lev TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mnat_assn TYPE('l)"
  unfolding PR_CONST_def wpub_lev_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_lev :: "(char list,nat) acost" where
  "Kpub_lev = cost ''icmp_eq'' 1 + (cost ''or'' 1 + (cost ''if'' 1 + (cost ''lshr'' 1 + (cost ''add'' 1
     + (mop_array_nth_cost + (mop_array_upd_cost + (cost'_narray_new 1 + (for_it_cost + for_exit_cost))))))))"

lemma Kpub_lev_parts:
  "cost ''icmp_eq'' 1 \<le> Kpub_lev" "cost ''or'' 1 \<le> Kpub_lev"
  "cost ''if'' 1 \<le> Kpub_lev" "cost ''lshr'' 1 \<le> Kpub_lev"
  "cost ''add'' 1 \<le> Kpub_lev" "mop_array_nth_cost \<le> Kpub_lev" "mop_array_upd_cost \<le> Kpub_lev"
  "cost'_narray_new 1 \<le> Kpub_lev" "for_it_cost \<le> Kpub_lev" "for_exit_cost \<le> Kpub_lev"
  unfolding Kpub_lev_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_lev: "wfR2 Kpub_lev"
  unfolding Kpub_lev_def for_it_cost_def for_exit_cost_def by simp

lemma wpub_lev_before:
  assumes "i\<noteq>0" "rad\<noteq>0"
  shows "drop_bit rad i < (i::nat)"
proof -
  have r1: "1 < (2::nat)^rad" by (rule one_less_power) (use assms(2) in simp_all)
  show ?thesis unfolding drop_bit_eq_div by (rule div_less_dividend[OF r1]) (use assms(1) in simp)
qed

lemma wpub_lev_at_spec:
  assumes I: "i < length xs" and W: "rad < LENGTH('l::len2)"
    and B: "\<not>(i=0 \<or> rad=0) \<Longrightarrow> xs ! drop_bit rad i + 1 < max_snat LENGTH('l)"
  shows "wpub_lev_at TYPE('l) rad i xs \<le> SPECT
    (emb (\<lambda>r. r = (if i=0 \<or> rad=0 then xs else xs[i := Suc (xs ! drop_bit rad i)]))
       (lift_acost (8 *m Kpub_lev)))"
proof -
  let ?K = Kpub_lev
  let ?z = "i=0 \<or> rad=0"
  let ?j = "drop_bit rad i"
  let ?P = "\<lambda>r. r = (if ?z then xs else xs[i := Suc (xs ! ?j)])"
  have V: "doN { ASSERT (rad < LENGTH('l)); j \<leftarrow> SPECc2 ''lshr'' (>>) i rad;
        b \<leftarrow> mop_array_nth xs j; ASSERT (b+1 < max_snat LENGTH('l));
        bb \<leftarrow> SPECc2 ''add'' (+) b 1; mop_array_upd xs i bb }
       \<le> SPECT (emb ?P (lift_acost ((1+(1+(1+1))) *m ?K)))" if Z: "\<not>?z"
  proof -
    have ji: "?j < i" using Z by (auto intro: wpub_lev_before)
    have j: "?j < length xs" by (rule less_trans[OF ji I])
    show ?thesis
      apply (rule spec_assertK[OF W])
      apply (rule spec_bindK[OF specc2_K[OF Kpub_lev_parts(4)]], hypsubst)
      apply (simp only: shiftr_def)
      apply (rule spec_bindK[OF nth_K[OF j Kpub_lev_parts(6)]], hypsubst)
      apply (rule spec_assertK[OF B[OF Z]])
      apply (rule spec_bindK[OF specc2_K[OF Kpub_lev_parts(5)]], hypsubst)
      apply (simp only: if_not_P[OF Z] Suc_eq_plus1[symmetric])
      by (rule spec_oneK[OF array_upd_spec[OF I] Kpub_lev_parts(7)])
  qed
  have e: "(8::nat) = 1+(1+(1+((1+(1+(1+1)))+1)))" by simp
  show ?thesis unfolding wpub_lev_at_def e
    apply (rule spec_bindK[OF specc2_K[OF Kpub_lev_parts(1)]], hypsubst)+
    apply (rule spec_bindK[OF specc2_K[OF Kpub_lev_parts(2)]], hypsubst)
    apply (rule mif_K[OF _ V Kpub_lev_parts(3)])
    by (rule spec_retK) simp
qed


lemma wpub_lev_at_invariant:
  fixes y i :: nat
  assumes W: "y < max_snat LENGTH('l::len2)" "rad < LENGTH('l)"
    and I: "i < y" "xs = tval (tlev rad i) @ replicate (y-i) 0"
  shows "wpub_lev_at TYPE('l) rad i xs \<le> SPECT
    (emb (\<lambda>r. r = tval (tlev rad (Suc i)) @ replicate (y-Suc i) 0) (lift_acost (8 *m Kpub_lev)))"
proof -
  let ?a = "tval (tlev rad i)"
  let ?j = "drop_bit rad i"
  have len: "length ?a = i" and lim: "\<And>j. j < i \<Longrightarrow> ?a ! j \<le> j" using tlev_mag[of rad i] by blast+
  have l: "length xs = y" using I len by simp
  have L: "i < length xs" using I(1) by (simp only: l)
  have j: "?j < i" if "\<not>(i=0 \<or> rad=0)" using that by (auto intro: wpub_lev_before)
  have read: "xs ! ?j = ?a ! ?j" if H: "\<not>(i=0 \<or> rad=0)"
    unfolding I(2) using j[OF H] by (simp add: nth_append len)
  have B: "xs ! ?j + 1 < max_snat LENGTH('l)" if H: "\<not>(i=0 \<or> rad=0)"
  proof -
    have le: "?a ! ?j \<le> ?j" by (rule lim[OF j[OF H]])
    show ?thesis unfolding read[OF H] using le j[OF H] I(1) W(1) by presburger
  qed
  have d: "y-i = Suc (y-Suc i)" using I(1) by presburger
  have up: "xs[i:=b] = ?a @ (b # replicate (y-Suc i) 0)" for b
    unfolding I(2) d replicate_Suc by (simp add: list_update_append len)
  have Nxt: "tval (tlev rad (Suc i)) = ?a @ [if i=0 \<or> rad=0 then 0 else Suc (?a ! ?j)]" by simp
  have v: "(if i=0 \<or> rad=0 then xs else xs[i := Suc (xs ! ?j)]) = tval (tlev rad (Suc i)) @ replicate (y-Suc i) 0"
  proof (cases "i=0 \<or> rad=0")
    case True
    show ?thesis unfolding I(2) d replicate_Suc Nxt using True by simp
  next
    case False
    show ?thesis unfolding up Nxt using False by (simp add: read[OF False])
  qed
  have A: "wpub_lev_at TYPE('l) rad i xs \<le> SPECT
    (emb (\<lambda>r. r = (if i=0 \<or> rad=0 then xs else xs[i := Suc (xs ! ?j)])) (lift_acost (8 *m Kpub_lev)))"
    by (rule wpub_lev_at_spec[OF L W(2)]) (rule B)
  show ?thesis
  proof (rule spec_postK[OF A])
    fix r assume r: "r = (if i=0 \<or> rad=0 then xs else xs[i := Suc (xs ! ?j)])"
    show "r = tval (tlev rad (Suc i)) @ replicate (y-Suc i) 0" unfolding r by (rule v)
  qed
qed

theorem wpub_lev_simr:
  assumes W: "y < max_snat LENGTH('l::len2)" "rad < LENGTH('l)"
  shows "simr (=) (3 *m Kpub_lev) (tlev rad y) (wpub_lev TYPE('l) rad y)"
proof -
  let ?C = Kpub_lev
  let ?I = "\<lambda>i a. a = tval (tlev rad i) @ replicate (y-i) 0"
  have L: "wfor TYPE('l) 0 y (wpub_lev_at TYPE('l) rad) (replicate y 0) \<le> SPECT
      (emb (?I y) (lift_acost ((sum_list (map (\<lambda>_. 9::nat) [0..<y]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le W(1), where I="?I" and C="\<lambda>_. 8 *m ?C"])
    show "?I 0 (replicate y 0)" by simp
    show "wfR2 (8 *m ?C)" for i by (rule wfR2_costmult[OF wfR2_Kpub_lev])
    show "for_exit_cost \<le> ?C" by (rule Kpub_lev_parts(10))
    have "8 *m ?C + for_it_cost \<le> (8 *m ?C) + (1 *m ?C)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kpub_lev_parts(9))
    then show "8 *m ?C + for_it_cost \<le> 9 *m ?C" unfolding costmult_add_left[symmetric] by simp
    fix i a assume I: "0 \<le> i" "i < y" "?I i a"
    show "wpub_lev_at TYPE('l) rad i a \<le> SPECT (emb (?I (Suc i)) (lift_acost (8 *m ?C)))"
      by (rule wpub_lev_at_invariant[OF W I(2,3)])
  qed
  have A: "mop_array_new (snat_assn' TYPE('l)) (0::nat) y \<le> SPECT
      (emb (\<lambda>r. r=replicate y 0) (lift_acost ((y+1) *m ?C)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_lev_parts(8)]])
  have P: "wpub_lev TYPE('l) rad y \<le> SPECT
      (emb (\<lambda>r. r=tval (tlev rad y)) (lift_acost (((y+1)+(9*y+1)) *m ?C)))"
    unfolding wpub_lev_def apply (rule spec_bindK[OF A], hypsubst)
    using L by (simp add: sum_list_triv mult.commute)
  show ?thesis unfolding simr_def costmult_assoc tlev_time
    by (rule spec_moreK[OF P]) presburger
qed

lemmas wpub_lev_llvm =
  llvm_costed_refinement[OF wpub_lev_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_lev_simr[unfolded simr_def]]

lemma wfR2_wpub_lev: "wfR2 (3 *m Kpub_lev)"
  by (rule wfR2_costmult[OF wfR2_Kpub_lev])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_lev_simr wpub_lev_llvm wfR2_wpub_lev}) then
    writeln "Public radix-level table refinement is oracle-free" else error "Oracle dependency in public radix-level table";
\<close>



(* Source: CoreWork/Public_Volume.thy *)
section \<open>Mass and volume of the compact CSR graph\<close>


type_synonym wpub_volume = "nat list \<times> nat"
abbreviation "wpub_volume_assn TY \<equiv> mnat_assn TY \<times>\<^sub>a snat_assn' TY"

definition wpub_mass :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "wpub_mass sf sb i = Suc (sf ! Suc i - sf ! i + (sb ! Suc i - sb ! i))"

definition wpub_vol_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> wpub_volume \<Rightarrow> (wpub_volume,ecost) nrest" where
  "wpub_vol_at TY sf sb i st = (case st of (ms,v) \<Rightarrow> doN {
      ASSERT (i+1 < max_snat LENGTH('l));
      j \<leftarrow> SPECc2 ''add'' (+) i 1;
      fa \<leftarrow> mop_array_nth sf i;
      fb \<leftarrow> mop_array_nth sf j;
      ba \<leftarrow> mop_array_nth sb i;
      bb \<leftarrow> mop_array_nth sb j;
      ASSERT (fa \<le> fb \<and> ba \<le> bb);
      df \<leftarrow> SPECc2 ''sub'' (-) fb fa;
      db \<leftarrow> SPECc2 ''sub'' (-) bb ba;
      ASSERT (df+db < max_snat LENGTH('l));
      d \<leftarrow> SPECc2 ''add'' (+) df db;
      ASSERT (d+1 < max_snat LENGTH('l));
      m \<leftarrow> SPECc2 ''add'' (+) d 1;
      ASSERT (v+m < max_snat LENGTH('l));
      sum \<leftarrow> SPECc2 ''add'' (+) v m;
      ms \<leftarrow> mop_array_upd ms i m;
      RETURN (ms,sum) })"

definition wpub_vol :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (wpub_volume,ecost) nrest" where
  "wpub_vol TY n sf sb = doN {
      a \<leftarrow> mop_array_new (snat_assn' TY) (0::nat) n;
      wfor TY 0 n (wpub_vol_at TY sf sb) (a,0) }"

sepref_register "wpub_vol_at TYPE('l::len2)" "wpub_vol TYPE('l::len2)"

sepref_def wpub_vol_at_impl is "uncurry3 (PR_CONST (wpub_vol_at TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wpub_volume_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_volume_assn TYPE('l)"
  unfolding PR_CONST_def wpub_vol_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_vol_impl is "uncurry2 (PR_CONST (wpub_vol TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wpub_volume_assn TYPE('l)"
  unfolding PR_CONST_def wpub_vol_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_vol :: "(char list,nat) acost" where
  "Kpub_vol = cost ''add'' 1 + (cost ''sub'' 1 + (mop_array_nth_cost + (mop_array_upd_cost
      + (cost'_narray_new 1 + (for_it_cost + for_exit_cost)))) )"

lemma Kpub_vol_parts:
  "cost ''add'' 1 \<le> Kpub_vol" "cost ''sub'' 1 \<le> Kpub_vol" "mop_array_nth_cost \<le> Kpub_vol"
  "mop_array_upd_cost \<le> Kpub_vol" "cost'_narray_new 1 \<le> Kpub_vol"
  "for_it_cost \<le> Kpub_vol" "for_exit_cost \<le> Kpub_vol"
  unfolding Kpub_vol_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_vol: "wfR2 Kpub_vol"
  unfolding Kpub_vol_def for_it_cost_def for_exit_cost_def by simp

lemma wpub_vol_at_spec:
  assumes I: "i < length ms" "Suc i < length sf" "Suc i < length sb"
    and row: "sf ! i \<le> sf ! Suc i" "sb ! i \<le> sb ! Suc i"
    and W: "Suc i < max_snat LENGTH('l::len2)" "v + wpub_mass sf sb i < max_snat LENGTH('l)"
  shows "wpub_vol_at TYPE('l) sf sb i (ms,v) \<le> SPECT
    (emb (\<lambda>r. r = (ms[i:=wpub_mass sf sb i],v+wpub_mass sf sb i))
      (lift_acost (11 *m Kpub_vol)))"
proof -
  let ?K = Kpub_vol
  let ?m = "wpub_mass sf sb i"
  let ?d = "sf ! Suc i - sf ! i + (sb ! Suc i - sb ! i)"
  note ADD = specc2_K[OF Kpub_vol_parts(1)]
  note SUB = specc2_K[OF Kpub_vol_parts(2)]
  note READ = nth_K[OF _ Kpub_vol_parts(3)]
  have Ii: "i < length sf" "i < length sb" using I(2,3) by simp_all
  have dm: "?d + 1 = ?m" by (simp add: wpub_mass_def)
  have fit: "?d < max_snat LENGTH('l)" "?m < max_snat LENGTH('l)" using W(2) dm by presburger+
  have U: "mop_array_upd ms i ?m \<le> SPECT (emb (\<lambda>r. r = ms[i:=?m]) (lift_acost (1 *m ?K)))"
    by (rule spec_oneK[OF array_upd_spec[OF I(1)] Kpub_vol_parts(4)])
  have e: "(11::nat) = 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))" by simp
  show ?thesis unfolding wpub_vol_at_def prod.case e
    apply (rule spec_assertK[where \<phi>="i+1 < max_snat LENGTH('l)"], use W(1) in simp)
    apply (rule spec_bindK[OF ADD], hypsubst)
    apply (rule spec_bindK[OF READ[OF Ii(1)]], hypsubst)
    apply (rule spec_bindK[OF READ[OF I(2)[unfolded Suc_eq_plus1]]], hypsubst)
    apply (rule spec_bindK[OF READ[OF Ii(2)]], hypsubst)
    apply (rule spec_bindK[OF READ[OF I(3)[unfolded Suc_eq_plus1]]], hypsubst)
    apply (rule spec_assertK, use row in simp)
    apply (rule spec_bindK[OF SUB], hypsubst)
    apply (rule spec_bindK[OF SUB], hypsubst)
    apply (rule spec_assertK, use fit in simp)
    apply (rule spec_bindK[OF ADD], hypsubst)
    apply (rule spec_assertK, use fit dm in simp)
    apply (rule spec_bindK[OF ADD], hypsubst)
    apply (rule spec_assertK, use W(2) dm in simp)
    apply (rule spec_bindK[OF ADD], hypsubst)
    apply (simp only: Suc_eq_plus1[symmetric] wpub_mass_def[symmetric])
    apply (rule spec_bindK[OF U], hypsubst)
    by (rule spec_retK[where n=0]) (simp add: wpub_mass_def)
qed


lemma tpub_vol_array:
  "tval (tvol n sf sb) = (map (wpub_mass sf sb) [0..<n],sum_list (map (wpub_mass sf sb) [0..<n]))"
  unfolding tvol_def wpub_mass_def by (simp add: tupt_eq Tick.tsum_eq)

lemma tpub_vol_time: "ttime (tvol n sf sb) = 5*n+2"
  by (simp only: tvol_eq tick_simps)

lemma tpub_vol_total:
  assumes R: "sorted sf" "sorted sb" "n < length sf" "n < length sb"
  shows "snd (tval (tvol n sf sb)) = n + (sf ! n - sf ! 0) + (sb ! n - sb ! 0)"
proof -
  have F: "\<And>i. deg sf i = sf ! Suc i - sf ! i" and B: "\<And>i. deg sb i = sb ! Suc i - sb ! i"
    by (simp_all add: deg_def out_edges_def)
  show ?thesis
    unfolding tpub_vol_array snd_conv wpub_mass_def
    by (simp only: sum_suc_split deg_tele[OF R(1,3), unfolded F] deg_tele[OF R(2,4), unfolded B])
qed

theorem wpub_vol_simr:
  assumes N: "n < max_snat LENGTH('l::len2)"
    and R: "sorted sf" "sorted sb" "length sf = Suc n" "length sb = Suc n"
    and V: "snd (tval (tvol n sf sb)) < max_snat LENGTH('l)"
  shows "simr (=) (3 *m Kpub_vol) (tvol n sf sb) (wpub_vol TYPE('l) n sf sb)"
proof -
  let ?K = Kpub_vol
  let ?m = "wpub_mass sf sb"
  let ?p = "\<lambda>i. map ?m [0..<i]"
  let ?I = "\<lambda>i q. q = (?p i @ replicate (n-i) 0,sum_list (?p i))"
  let ?A = "replicate n (0::nat)"
  have L: "wfor TYPE('l) 0 n (wpub_vol_at TYPE('l) sf sb) (?A,0) \<le> SPECT
      (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 12::nat) [0..<n]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le N, where I="?I" and C="\<lambda>_. 11 *m ?K"])
    show "?I 0 (?A,0)" by simp
    show "wfR2 (11 *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kpub_vol])
    show "for_exit_cost \<le> ?K" by (rule Kpub_vol_parts(7))
    have "11 *m ?K + for_it_cost \<le> (11 *m ?K) + (1 *m ?K)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kpub_vol_parts(6))
    then show "11 *m ?K + for_it_cost \<le> 12 *m ?K" unfolding costmult_add_left[symmetric] by simp
    fix i q assume i: "0 \<le> i" "i < n" and Q: "?I i q"
    let ?ms = "?p i @ replicate (n-i) 0"
    let ?v = "sum_list (?p i)"
    let ?j = "Suc i"
    have M: "i < length ?ms" using i by simp
    have n1: "?j \<le> n" using i by simp
    have r: "?j < length sf" "?j < length sb" using n1 R(3,4) by simp_all
    have less: "?j < max_snat LENGTH('l)" by (rule le_less_trans[OF n1 N])
    have ord: "sf ! i \<le> sf ! ?j" "sb ! i \<le> sb ! ?j"
      using r by (intro sorted_nth_mono[OF R(1)] sorted_nth_mono[OF R(2)]; simp)+
    have U: "[0..<n] = [0..<?j] @ [?j..<n]"
      using upt_add_eq_append[of 0 ?j "n - ?j"] n1 by simp
    have stk: "?p ?j = ?p i @ [?m i]" by (simp add: upt_Suc_append)
    have eq: "sum_list (?p n) = (?v + ?m i) + sum_list (map ?m [?j..<n])"
      by (subst U) (simp add: stk)
    have big: "?v + ?m i < max_snat LENGTH('l)" using V unfolding tpub_vol_array snd_conv eq by presburger
    have d: "n-i = Suc (n-Suc i)" using i by presburger
    have up: "?ms[i:=?m i] = ?p ?j @ replicate (n-?j) 0"
      unfolding d replicate_Suc stk by (simp add: list_update_append)
    have I': "?I ?j (?ms[i:=?m i],?v+?m i)" by (simp only: stk sum_list_append sum_list.Cons sum_list.Nil add_0_right up)
    show "wpub_vol_at TYPE('l) sf sb i q \<le> SPECT (emb (?I ?j) (lift_acost (11 *m ?K)))"
      unfolding Q
      by (rule spec_postK[OF wpub_vol_at_spec[OF M r ord less big]]) (hypsubst, rule I')
  qed
  have B: "mop_array_new (snat_assn' TYPE('l)) (0::nat) n \<le> SPECT
      (emb (\<lambda>r. r=?A) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_vol_parts(5)]])
  have X: "wpub_vol TYPE('l) n sf sb \<le> SPECT
      (emb (\<lambda>r. r=tval (tvol n sf sb)) (lift_acost (((n+1)+(12*n+1)) *m ?K)))"
    unfolding wpub_vol_def apply (rule spec_bindK[OF B], hypsubst)
    using L by (simp add: tpub_vol_array sum_list_triv mult.commute)
  show ?thesis unfolding simr_def costmult_assoc tpub_vol_time
    by (rule spec_moreK[OF X]) presburger
qed

lemmas wpub_vol_llvm =
  llvm_costed_refinement[OF wpub_vol_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_vol_simr[unfolded simr_def]]

lemma wfR2_wpub_vol: "wfR2 (3 *m Kpub_vol)"
  by (rule wfR2_costmult[OF wfR2_Kpub_vol])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms tpub_vol_total wpub_vol_simr wpub_vol_llvm wfR2_wpub_vol}) then
    writeln "Public volume refinement is oracle-free" else error "Oracle dependency in public volume";
\<close>



(* Source: CoreWork/Public_Bit_Table.thy *)
section \<open>The public core's bit-length table\<close>


definition wpub_bt_at :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list,ecost) nrest" where
  "wpub_bt_at TY i xs = doN {
      z \<leftarrow> SPECc2 ''icmp_eq'' (=) i 0;
      MIf z (RETURN xs) (doN {
        ASSERT (2 < max_snat LENGTH('l));
        j \<leftarrow> SPECc2 ''udiv'' (div) i 2;
        b \<leftarrow> mop_array_nth xs j;
        ASSERT (b+1 < max_snat LENGTH('l));
        bb \<leftarrow> SPECc2 ''add'' (+) b 1;
        mop_array_upd xs i bb }) }"

definition wpub_bt :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list,ecost) nrest" where
  "wpub_bt TY y = doN {
      a \<leftarrow> mop_array_new (snat_assn' TY) (0::nat) y;
      wfor TY 0 y (wpub_bt_at TY) a }"

sepref_register "wpub_bt_at TYPE('l::len2)" "wpub_bt TYPE('l::len2)"

sepref_def wpub_bt_at_impl is "uncurry (PR_CONST (wpub_bt_at TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mnat_assn TYPE('l)"
  unfolding PR_CONST_def wpub_bt_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_bt_impl is "PR_CONST (wpub_bt TYPE('l::len2))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a mnat_assn TYPE('l)"
  unfolding PR_CONST_def wpub_bt_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kpub_bt :: "(char list,nat) acost" where
  "Kpub_bt = cost ''icmp_eq'' 1 + (cost ''if'' 1 + (cost ''udiv'' 1 + (cost ''add'' 1
     + (mop_array_nth_cost + (mop_array_upd_cost + (cost'_narray_new 1 + (for_it_cost + for_exit_cost)))))))"

lemma Kpub_bt_parts:
  "cost ''icmp_eq'' 1 \<le> Kpub_bt" "cost ''if'' 1 \<le> Kpub_bt" "cost ''udiv'' 1 \<le> Kpub_bt"
  "cost ''add'' 1 \<le> Kpub_bt" "mop_array_nth_cost \<le> Kpub_bt" "mop_array_upd_cost \<le> Kpub_bt"
  "cost'_narray_new 1 \<le> Kpub_bt" "for_it_cost \<le> Kpub_bt" "for_exit_cost \<le> Kpub_bt"
  unfolding Kpub_bt_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_bt: "wfR2 Kpub_bt"
  unfolding Kpub_bt_def for_it_cost_def for_exit_cost_def by simp

lemma wpub_bt_at_spec:
  assumes I: "i < length xs" and W: "2 < max_snat LENGTH('l::len2)"
    and B: "i \<noteq> 0 \<Longrightarrow> xs ! (i div 2) + 1 < max_snat LENGTH('l)"
  shows "wpub_bt_at TYPE('l) i xs \<le> SPECT
    (emb (\<lambda>r. r = (if i=0 then xs else xs[i := Suc (xs ! (i div 2))]))
       (lift_acost (6 *m Kpub_bt)))"
proof -
  let ?K = Kpub_bt
  let ?j = "i div 2"
  let ?P = "\<lambda>r. r = (if i=0 then xs else xs[i := Suc (xs ! ?j)])"
  have V: "doN { ASSERT (2 < max_snat LENGTH('l)); j \<leftarrow> SPECc2 ''udiv'' (div) i 2;
        b \<leftarrow> mop_array_nth xs j; ASSERT (b+1 < max_snat LENGTH('l));
        bb \<leftarrow> SPECc2 ''add'' (+) b 1; mop_array_upd xs i bb }
       \<le> SPECT (emb ?P (lift_acost ((1+(1+(1+1))) *m ?K)))" if Z: "i \<noteq> 0"
  proof -
    have ji: "?j < i" using Z by simp
    have j: "?j < length xs" by (rule less_trans[OF ji I])
    show ?thesis
      apply (rule spec_assertK[OF W])
      apply (rule spec_bindK[OF specc2_K[OF Kpub_bt_parts(3)]], hypsubst)
      apply (rule spec_bindK[OF nth_K[OF j Kpub_bt_parts(5)]], hypsubst)
      apply (rule spec_assertK[OF B[OF Z]])
      apply (rule spec_bindK[OF specc2_K[OF Kpub_bt_parts(4)]], hypsubst)
      apply (simp only: if_not_P[OF Z] Suc_eq_plus1[symmetric])
      by (rule spec_oneK[OF array_upd_spec[OF I] Kpub_bt_parts(6)])
  qed
  have e: "6 = 1+((1+(1+(1+1)))+1::nat)" by simp
  show ?thesis unfolding wpub_bt_at_def e
    apply (rule spec_bindK[OF specc2_K[OF Kpub_bt_parts(1)]], hypsubst)
    apply (rule mif_K[OF _ V Kpub_bt_parts(2)])
    by (rule spec_retK) simp
qed


lemma wpub_bt_at_invariant:
  fixes y i :: nat
  assumes W: "y < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
    and I: "i < y" "xs = tval (tbt i) @ replicate (y-i) 0"
  shows "wpub_bt_at TYPE('l) i xs \<le> SPECT
    (emb (\<lambda>r. r = tval (tbt (Suc i)) @ replicate (y-Suc i) 0) (lift_acost (6 *m Kpub_bt)))"
proof -
  let ?a = "tval (tbt i)"
  let ?j = "i div 2"
  have len: "length ?a = i" and lim: "\<And>j. j < i \<Longrightarrow> ?a ! j \<le> j" using tbt_mag[of i] by blast+
  have l: "length xs = y" using I len by simp
  have L: "i < length xs" using I(1) by (simp only: l)
  have j: "?j < i" if "i \<noteq> 0" using that by simp
  have read: "xs ! ?j = ?a ! ?j" if H: "i \<noteq> 0"
    unfolding I(2) using j[OF H] by (simp add: nth_append len)
  have B: "xs ! ?j + 1 < max_snat LENGTH('l)" if H: "i \<noteq> 0"
  proof -
    have le: "?a ! ?j \<le> ?j" by (rule lim[OF j[OF H]])
    show ?thesis unfolding read[OF H] using le j[OF H] I(1) W(1) by presburger
  qed
  have d: "y-i = Suc (y-Suc i)" using I(1) by presburger
  have up: "xs[i:=b] = ?a @ (b # replicate (y-Suc i) 0)" for b
    unfolding I(2) d replicate_Suc by (simp add: list_update_append len)
  have Nxt: "tval (tbt (Suc i)) = ?a @ [if i=0 then 0 else Suc (?a ! ?j)]" by simp
  have v: "(if i=0 then xs else xs[i := Suc (xs ! ?j)]) = tval (tbt (Suc i)) @ replicate (y-Suc i) 0"
  proof (cases "i=0")
    case True
    show ?thesis unfolding I(2) d replicate_Suc Nxt using True by simp
  next
    case False
    show ?thesis unfolding up Nxt using False by (simp add: read[OF False])
  qed
  have A: "wpub_bt_at TYPE('l) i xs \<le> SPECT
    (emb (\<lambda>r. r = (if i=0 then xs else xs[i := Suc (xs ! ?j)])) (lift_acost (6 *m Kpub_bt)))"
    by (rule wpub_bt_at_spec[OF L W(2)]) (rule B)
  show ?thesis
  proof (rule spec_postK[OF A])
    fix r assume r: "r = (if i=0 then xs else xs[i := Suc (xs ! ?j)])"
    show "r = tval (tbt (Suc i)) @ replicate (y-Suc i) 0" unfolding r by (rule v)
  qed
qed

theorem wpub_bt_simr:
  assumes W: "y < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
  shows "simr (=) (2 *m Kpub_bt) (tbt y) (wpub_bt TYPE('l) y)"
proof -
  let ?C = Kpub_bt
  let ?I = "\<lambda>i a. a = tval (tbt i) @ replicate (y-i) 0"
  have L: "wfor TYPE('l) 0 y (wpub_bt_at TYPE('l)) (replicate y 0) \<le> SPECT
      (emb (?I y) (lift_acost ((sum_list (map (\<lambda>_. 7::nat) [0..<y]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le W(1), where I="?I" and C="\<lambda>_. 6 *m ?C"])
    show "?I 0 (replicate y 0)" by simp
    show "wfR2 (6 *m ?C)" for i by (rule wfR2_costmult[OF wfR2_Kpub_bt])
    show "for_exit_cost \<le> ?C" by (rule Kpub_bt_parts(9))
    have "6 *m ?C + for_it_cost \<le> (6 *m ?C) + (1 *m ?C)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kpub_bt_parts(8))
    then show "6 *m ?C + for_it_cost \<le> 7 *m ?C" unfolding costmult_add_left[symmetric] by simp
    fix i a assume I: "0 \<le> i" "i < y" "?I i a"
    show "wpub_bt_at TYPE('l) i a \<le> SPECT (emb (?I (Suc i)) (lift_acost (6 *m ?C)))"
      by (rule wpub_bt_at_invariant[OF W I(2,3)])
  qed
  have A: "mop_array_new (snat_assn' TYPE('l)) (0::nat) y \<le> SPECT
      (emb (\<lambda>r. r=replicate y 0) (lift_acost ((y+1) *m ?C)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_bt_parts(7)]])
  have P: "wpub_bt TYPE('l) y \<le> SPECT
      (emb (\<lambda>r. r=tval (tbt y)) (lift_acost (((y+1)+(7*y+1)) *m ?C)))"
    unfolding wpub_bt_def apply (rule spec_bindK[OF A], hypsubst)
    using L by (simp add: sum_list_triv mult.commute)
  show ?thesis unfolding simr_def costmult_assoc tbt_time
    by (rule spec_moreK[OF P]) presburger
qed

lemmas wpub_bt_llvm =
  llvm_costed_refinement[OF wpub_bt_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_bt_simr[unfolded simr_def]]

lemma wfR2_wpub_bt: "wfR2 (2 *m Kpub_bt)"
  by (rule wfR2_costmult[OF wfR2_Kpub_bt])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_bt_simr wpub_bt_llvm wfR2_wpub_bt}) then
    writeln "Public bit-length table refinement is oracle-free" else error "Oracle dependency in public bit-length table";
\<close>



(* Source: CoreWork/Public_Band_Consts.thy *)
section \<open>The band parameters from the public bit-length table\<close>



definition wpub_band_dec :: "nat \<Rightarrow> (nat,ecost) nrest" where
  "wpub_band_dec x = doN {
     z \<leftarrow> SPECc2 ''icmp_eq'' (=) x 0;
     MIf z (RETURN 0) (doN { ASSERT (1 \<le> x); SPECc2 ''sub'' (-) x 1 }) }"

definition wpub_band_params :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    (nat \<times> nat,ecost) nrest" where
  "wpub_band_params TY bt v = doN {
     b1 \<leftarrow> mop_array_nth bt v;
     i \<leftarrow> wpub_band_dec b1;
     b2 \<leftarrow> mop_array_nth bt i;
     d \<leftarrow> wpub_band_dec b2;
     ASSERT (3 < LENGTH('l) \<and> 3 < max_snat LENGTH('l));
     q \<leftarrow> SPECc2 ''lshr'' ((>>) :: nat \<Rightarrow> nat \<Rightarrow> nat) d 3;
     ASSERT (q+1 < max_snat LENGTH('l));
     b \<leftarrow> SPECc2 ''add'' (+) q 1;
     ASSERT (8 < max_snat LENGTH('l) \<and> 8 * b < max_snat LENGTH('l));
     e \<leftarrow> SPECc2 ''mul'' (*) 8 b;
     L \<leftarrow> wpub_pow2 TY e;
     RETURN (L,b) }"

sepref_register "wpub_band_params TYPE('l::len2)"

sepref_def wpub_band_params_impl is "uncurry (PR_CONST (wpub_band_params TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a
        snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wpub_band_params_def wpub_band_dec_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition tpub_band_params :: "nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) tick" where
  "tpub_band_params bt v = do {
     b1 \<leftarrow> step 1 (bt ! v);
     b2 \<leftarrow> step 1 (bt ! pdec b1);
     b \<leftarrow> step 1 (bsz b2);
     L \<leftarrow> step 1 (2 ^ (8 * b));
     tret (L,b) }"

lemma tpub_band_params_time: "ttime (tpub_band_params bt v) = 4"
  by (simp add: tpub_band_params_def tick_simps)

lemma tpub_band_params_bind:
  fixes F :: "nat \<Rightarrow> nat \<Rightarrow> 'a::mag tick"
    and bt :: "nat list" and v :: nat
  defines "p \<equiv> do { x \<leftarrow> tpub_band_params bt v; F (fst x) (snd x) }"
    and "q \<equiv> do {
       b1 \<leftarrow> step 1 (bt ! v);
       b2 \<leftarrow> step 1 (bt ! pdec b1);
       b \<leftarrow> step 1 (bsz b2);
       L \<leftarrow> step 1 (2 ^ (8 * b));
       F L b }"
  shows "tval p = tval q" "ttime p = ttime q"
  unfolding p_def q_def tpub_band_params_def by (simp_all only: tick_simps fst_conv snd_conv add.assoc add_0)

lemma wpub_band_table:
  assumes bt: "bt = btab_dp (Suc v)"
  shows "length bt = Suc v" "\<And>x. x \<le> v \<Longrightarrow> bt ! x = bits x"
proof -
  show "length bt = Suc v" unfolding bt using btab_dp[of "Suc v"] by blast
  fix x assume x: "x \<le> v"
  have l: "x < Suc v" using x by simp
  show "bt ! x = bits x" unfolding bt using btab_dp[of "Suc v"] l by blast
qed

lemma tpub_band_params_val:
  assumes bt: "bt = btab_dp (Suc v)"
  shows "tval (tpub_band_params bt v) = (band_levels v,band_bits v)"
proof -
  have p: "pdec (bits v) \<le> v" using bits_le[of v] by (simp add: pdec_def)
  have V: "bt ! v = bits v" "bt ! pdec (bits v) = bits (pdec (bits v))"
    by (rule wpub_band_table(2)[OF bt order_refl], rule wpub_band_table(2)[OF bt p])
  show ?thesis by (simp only: tpub_band_params_def tick_simps V band_bits_bsz band_levels_pow)
qed

definition Kpub_band_params0 :: "(char list,nat) acost" where
  "Kpub_band_params0 = cost ''icmp_eq'' 1 + (cost ''if'' 1 + (cost ''sub'' 1 +
    (mop_array_nth_cost + (cost ''lshr'' 1 + (cost ''add'' 1 + (cost ''mul'' 1 + cost ''shl'' 1))))))"

lemma Kpub_band_params0_parts:
  "cost ''icmp_eq'' 1 \<le> Kpub_band_params0" "cost ''if'' 1 \<le> Kpub_band_params0"
  "cost ''sub'' 1 \<le> Kpub_band_params0" "mop_array_nth_cost \<le> Kpub_band_params0"
  "cost ''lshr'' 1 \<le> Kpub_band_params0" "cost ''add'' 1 \<le> Kpub_band_params0"
  "cost ''mul'' 1 \<le> Kpub_band_params0" "cost ''shl'' 1 \<le> Kpub_band_params0"
  unfolding Kpub_band_params0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_band_params0: "wfR2 Kpub_band_params0"
  unfolding Kpub_band_params0_def by simp

definition Kpub_band_params :: "(char list,nat) acost" where "Kpub_band_params = 3 *m Kpub_band_params0"

lemma wfR2_Kpub_band_params: "wfR2 Kpub_band_params"
  unfolding Kpub_band_params_def by (rule wfR2_costmult[OF wfR2_Kpub_band_params0])

lemma wpub_band_dec_K:
  "wpub_band_dec x \<le> SPECT (emb (\<lambda>r. r = pdec x) (lift_acost (3 *m Kpub_band_params0)))"
proof -
  let ?K = Kpub_band_params0
  let ?P = "\<lambda>r. r = pdec x"
  have R: "RETURN 0 \<le> SPECT (emb ?P (lift_acost (1 *m ?K)))" if "x=0"
    by (rule spec_retK) (simp add: pdec_def that)
  have S: "doN { ASSERT (1 \<le> x); SPECc2 ''sub'' (-) x 1 } \<le> SPECT (emb ?P (lift_acost (1 *m ?K)))"
    if "x \<noteq> 0"
  proof -
    have "1 \<le> x" using that by simp
    then show ?thesis unfolding pdec_def
      by (rule spec_assertK) (rule specc2_K[OF Kpub_band_params0_parts(3)])
  qed
  have E: "(3::nat) = 1 + (1 + 1)" by simp
  show ?thesis unfolding wpub_band_dec_def E
    apply (rule spec_bindK[OF specc2_K[OF Kpub_band_params0_parts(1)]], hypsubst)
    by (rule mif_K[OF R S Kpub_band_params0_parts(2)])
qed

lemma wpub_band_pow2_K:
  assumes k: "k < LENGTH('l::len2)" "2^k < max_snat LENGTH('l)"
  shows "wpub_pow2 TYPE('l) k \<le> SPECT (emb (\<lambda>r. r = 2^k) (lift_acost (1 *m Kpub_band_params0)))"
  unfolding wpub_pow2_def
  apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF k])
  using specc2_K[OF Kpub_band_params0_parts(8), of "(<<)" "1::nat" k]
  by (simp only: wpub_shift_one)

lemma wpub_band_params_simr:
  assumes bt: "bt = btab_dp (Suc v)"
    and fit: "band_levels v < max_snat LENGTH('l::len2)"
  shows "simr (=) Kpub_band_params (tpub_band_params bt v) (wpub_band_params TYPE('l) bt v)"
proof -
  let ?K = Kpub_band_params0
  let ?M = "max_snat LENGTH('l)"
  let ?i = "pdec (bits v)"
  let ?b2 = "bits ?i"
  let ?b = "band_bits v"
  let ?e = "8 * ?b"
  have p: "?i \<le> v" using bits_le[of v] by (simp add: pdec_def)
  have len: "length bt = Suc v" by (rule wpub_band_table(1)[OF bt])
  have j: "v < length bt" "?i < length bt" using len p by simp_all
  have V: "bt ! v = bits v" "bt ! ?i = ?b2"
    by (rule wpub_band_table(2)[OF bt order_refl], rule wpub_band_table(2)[OF bt p])
  have vpos: "0 < ?b" by (simp add: band_bits_def)
  have e8: "8 \<le> ?e" using vpos by simp
  have pow: "2 ^ ?e < ?M" using fit by (simp only: band_levels_pow)
  have "(2::nat) ^ ?e < 2 ^ (LENGTH('l) - 1)" using pow unfolding max_snat_def .
  then have "?e < LENGTH('l) - 1" by simp
  then have el: "?e < LENGTH('l)" by simp
  have eM: "?e < ?M" by (rule less_trans[OF less_exp pow])
  have q: "(pdec ?b2 >> 3) + 1 = ?b"
    by (simp only: band_bits_bsz bsz_def pdec_def shiftr_def drop_bit_eq_div) simp
  have qb: "(pdec ?b2 >> 3) + 1 < ?M" unfolding q using eM by linarith
  have F: "3 < LENGTH('l) \<and> 3 < ?M" using e8 el eM by presburger
  have G: "8 < ?M \<and> 8 * ?b < ?M" using e8 eM by presburger
  have units: "(12::nat) = 1+(3+(1+(3+(1+(1+(1+(1+0)))))))" by simp
  have X: "wpub_band_params TYPE('l) bt v \<le> SPECT
      (emb (\<lambda>r. r = (band_levels v,band_bits v)) (lift_acost (12 *m ?K)))"
    unfolding wpub_band_params_def units
    apply (rule spec_bindK[OF nth_K[OF j(1) Kpub_band_params0_parts(4)]], hypsubst)
    apply (simp only: V(1))
    apply (rule spec_bindK[OF wpub_band_dec_K], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF j(2) Kpub_band_params0_parts(4)]], hypsubst)
    apply (simp only: V(2))
    apply (rule spec_bindK[OF wpub_band_dec_K], hypsubst)
    apply (rule spec_assertK[OF F])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_band_params0_parts(5)]], hypsubst)
    apply (rule spec_assertK[OF qb])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_band_params0_parts(6)]], hypsubst)
    apply (simp only: q)
    apply (rule spec_assertK[OF G])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_band_params0_parts(7)]], hypsubst)
    apply (rule spec_bindK[OF wpub_band_pow2_K[OF el pow]], hypsubst)
    apply (rule spec_retK[where n=0])
    by (simp only: band_levels_pow)
  have cost: "(4::nat) * 3 = 12" by simp
  show ?thesis unfolding simr_def tpub_band_params_time tpub_band_params_val[OF bt]
      Kpub_band_params_def costmult_assoc cost
    by (rule X)
qed

lemmas wpub_band_params_llvm =
  llvm_costed_refinement[OF wpub_band_params_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_band_params_simr[unfolded simr_def]]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms tpub_band_params_time tpub_band_params_val tpub_band_params_bind wpub_band_params_simr
    wpub_band_params_llvm wfR2_Kpub_band_params})
  then writeln "Public band-parameter refinements are oracle-free"
  else error "Unexpected oracle in public band parameters";
\<close>



(* Source: CoreWork/Public_Core_Init_Machine.thy *)
section \<open>Assemble the preprocessing for the timed public core\<close>


type_synonym wcore_mid_out = "nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat list \<times> int list"
type_synonym wcore_tail_out = "nat list \<times> nat \<times> nat list \<times> nat \<times> nat"
type_synonym wcore_init_out = "wpub_rows_out \<times> wcore_mid_out \<times> wcore_tail_out"

abbreviation "wcore_mid_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY
   \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a mlab_assn TY"
abbreviation "wcore_tail_assn TY \<equiv> mnat_assn TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a mnat_assn TY
   \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"
abbreviation "wcore_init_assn TY \<equiv> wpub_rows_out_assn TY \<times>\<^sub>a wcore_mid_assn TY \<times>\<^sub>a wcore_tail_assn TY"

definition wcore_add :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wcore_add TY a b = doN { ASSERT (a+b < max_snat LENGTH('l)); SPECc2 ''add'' (+) a b }"

definition wcore_sub :: "nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wcore_sub a b = doN { ASSERT (b\<le>a); SPECc2 ''sub'' (-) a b }"

definition wpub_tbt_succ :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list,ecost) nrest" where
  "wpub_tbt_succ TY v = doN { nbt \<leftarrow> wcore_add TY v 1; wpub_bt TY nbt }"

definition wpub_core_mid :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wpub_rows_out
    \<Rightarrow> (wcore_mid_out,ecost) nrest" where
  "wpub_core_mid TY N m rows = (case rows of (ef,et,wl,(fs,fd,fi),bw,raw) \<Rightarrow> doN {
     kw \<leftarrow> wpub_bits TY N;
     H \<leftarrow> wcore_add TY kw 1;
     es \<leftarrow> wpub_arcs TY N m fs fd raw;
     (ch,seen,T) \<leftarrow> wpub_cert TY N H m es;
     mop_free es;
     mop_free seen;
     W \<leftarrow> wpub_weight TY m wl;
     bW \<leftarrow> wpub_bits TY W;
     sb \<leftarrow> wcore_sub H ch;
     J \<leftarrow> wcore_add TY bW sb;
     q \<leftarrow> wpub_sqrt TY kw;
     r \<leftarrow> wcore_add TY q 1;
     p \<leftarrow> wpub_pow2 TY kw;
     lt \<leftarrow> wpub_lev TY r p;
     RETURN (W,kw,ch,sb,J,r,lt,T) })"

definition wpub_core_tail :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wpub_rows_out
    \<Rightarrow> (wcore_tail_out,ecost) nrest" where
  "wpub_core_tail TY N rows = (case rows of (ef,et,wl,(fs,fd,fi),(bs,bd,bi),raw) \<Rightarrow> doN {
     (ms,v) \<leftarrow> wpub_vol TY N fs bs;
     bt \<leftarrow> wpub_tbt_succ TY v;
     (L,b) \<leftarrow> wpub_band_params TY bt v;
     RETURN (ms,v,bt,L,b) })"

definition wpub_core_init :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (wcore_init_out,ecost) nrest" where
  "wpub_core_init TY N m cs = doN {
     rows \<leftarrow> wpub_rows_ready TY N m cs;
     mid \<leftarrow> wpub_core_mid TY N m rows;
     tail \<leftarrow> wpub_core_tail TY N rows;
     RETURN (rows,mid,tail) }"

sepref_register "wcore_add TYPE('l::len2)" wcore_sub "wpub_core_mid TYPE('l::len2)" "wpub_tbt_succ TYPE('l::len2)"
  "wpub_core_tail TYPE('l::len2)" "wpub_core_init TYPE('l::len2)"

sepref_def wcore_add_impl is "uncurry (PR_CONST (wcore_add TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wcore_add_def by sepref

sepref_def wcore_sub_impl is "uncurry wcore_sub"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding wcore_sub_def by sepref

sepref_def wpub_tbt_succ_impl is "PR_CONST (wpub_tbt_succ TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mnat_assn TYPE('l)"
  unfolding PR_CONST_def wpub_tbt_succ_def apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wpub_core_mid_impl is "uncurry2 (PR_CONST (wpub_core_mid TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (wpub_rows_out_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wcore_mid_assn TYPE('l)"
  unfolding PR_CONST_def wpub_core_mid_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wpub_core_tail_impl is "uncurry (PR_CONST (wpub_core_tail TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wpub_rows_out_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wcore_tail_assn TYPE('l)"
  unfolding PR_CONST_def wpub_core_tail_def by sepref

sepref_def wpub_core_init_impl is "uncurry2 (PR_CONST (wpub_core_init TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a wcore_init_assn TYPE('l)"
  unfolding PR_CONST_def wpub_core_init_def by sepref

definition tpub_core_mid :: "arc list \<Rightarrow> nat \<Rightarrow> wpub_rows_out \<Rightarrow> wcore_mid_out tick" where
  "tpub_core_mid cs N rows = (case rows of (ef,et,wl,fw,bw,raw) \<Rightarrow> do {
     kw \<leftarrow> tbits N;
     H \<leftarrow> step 1 (Suc kw);
     es \<leftarrow> tarcs N (fst fw) (fst (snd fw)) raw (length cs);
     c \<leftarrow> tcert N H es;
     W \<leftarrow> tweight cs;
     bW \<leftarrow> tbits W;
     sb \<leftarrow> step 1 (H - fst c);
     J \<leftarrow> step 1 (bW + sb);
     q \<leftarrow> tsqrt kw;
     r \<leftarrow> step 1 (q+1);
     p \<leftarrow> tpow2 kw;
     lt \<leftarrow> tlev r p;
     tret (W,kw,fst c,sb,J,r,lt,snd (snd c)) })"

definition tpub_core_tail :: "nat \<Rightarrow> wpub_rows_out \<Rightarrow> wcore_tail_out tick" where
  "tpub_core_tail N rows = (case rows of (ef,et,wl,fw,bw,raw) \<Rightarrow> do {
     mv \<leftarrow> tvol N (fst fw) (fst bw);
     bt \<leftarrow> tbt (Suc (snd mv));
     lb \<leftarrow> tpub_band_params bt (snd mv);
     tret (fst mv,snd mv,bt,fst lb,snd lb) })"

definition tpub_core_init :: "arc list \<Rightarrow> nat \<Rightarrow> wcore_init_out tick" where
  "tpub_core_init cs N = do {
     rows \<leftarrow> tpub_rows_full cs N;
     mid \<leftarrow> tpub_core_mid cs N rows;
     tail \<leftarrow> tpub_core_tail N rows;
     tret (rows,mid,tail) }"




(* Source: CoreWork/Public_Core_Init.thy *)


definition Kpub_core_init :: "(char list,nat) acost" where
  "Kpub_core_init = (3 *m Kcr) + ((3 *m Kpub_bits) + (Kpub_arcs + ((5 *m Kpub_cert)
    + ((3 *m Kpub_weight) + ((2 *m Kpub_sqrt) + (cost ''shl'' 1 + ((3 *m Kpub_lev)
    + ((3 *m Kpub_vol) + ((cost ''add'' 1 + 2 *m Kpub_bt) + (Kpub_band_params
    + (cost ''add'' 1 + cost ''sub'' 1)))))))))))"

lemma Kpub_core_init_parts:
  "3 *m Kcr \<le> Kpub_core_init"
  "3 *m Kpub_bits \<le> Kpub_core_init"
  "Kpub_arcs \<le> Kpub_core_init"
  "5 *m Kpub_cert \<le> Kpub_core_init"
  "3 *m Kpub_weight \<le> Kpub_core_init"
  "2 *m Kpub_sqrt \<le> Kpub_core_init"
  "cost ''shl'' 1 \<le> Kpub_core_init"
  "3 *m Kpub_lev \<le> Kpub_core_init"
  "3 *m Kpub_vol \<le> Kpub_core_init"
  "cost ''add'' 1 + 2 *m Kpub_bt \<le> Kpub_core_init"
  "Kpub_band_params \<le> Kpub_core_init"
  "cost ''add'' 1 \<le> Kpub_core_init"
  "cost ''sub'' 1 \<le> Kpub_core_init"
  unfolding Kpub_core_init_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_core_init: "wfR2 Kpub_core_init"
  unfolding Kpub_core_init_def using wfR2_Kpub_rows_ready wfR2_wpub_bits wfR2_Kpub_arcs wfR2_wpub_cert
    wfR2_Kpub_weight wfR2_wpub_sqrt wfR2_wpub_lev wfR2_wpub_vol wfR2_wpub_bt wfR2_Kpub_band_params
  by (simp add: wfR2_costmult)

lemma wcore_bind:
  assumes "simr (=) K p q" "simr (=) K (f (tval p)) (g (tval p))"
  shows "simr (=) K (tbind p f) (bindT q g)"
  by (rule simr_bind[OF assms(1)]) (simp only: assms(2))

lemma wcore_add_simr:
  assumes "a+b < max_snat LENGTH('l::len2)" "cost ''add'' 1 \<le> K"
  shows "simr (=) K (step 1 (a+b)) (wcore_add TYPE('l) a b)"
  unfolding simr_def wcore_add_def tick_simps
  by (rule spec_assertK[OF assms(1)], rule specc2_K[OF assms(2)])

lemma wcore_sub_simr:
  assumes "b\<le>a" "cost ''sub'' 1 \<le> K"
  shows "simr (=) K (step 1 (a-b)) (wcore_sub a b)"
  unfolding simr_def wcore_sub_def tick_simps
  by (rule spec_assertK[OF assms(1)], rule specc2_K[OF assms(2)])

lemma wpub_tbt_succ_simr:
  assumes V: "Suc v < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
  shows "simr (=) (cost ''add'' 1 + 2 *m Kpub_bt) (tbt (Suc v)) (wpub_tbt_succ TYPE('l) v)"
proof -
  let ?A = "cost ''add'' 1"
  let ?B = "2 *m Kpub_bt"
  let ?n = "ttime (tbt (Suc v))"
  let ?Q = "\<lambda>y. y=tval (tbt (Suc v))"
  have A: "wcore_add TYPE('l) v 1 \<le> SPECT (emb (\<lambda>x. x=Suc v) (lift_acost ?A))"
    unfolding wcore_add_def
    apply (rule spec_assertK, use V in simp)
    using specc2_spec[of "''add''" "(+)" v 1] by (simp only: add_Suc_right add_0_right One_nat_def)
  have B: "wpub_bt TYPE('l) (Suc v) \<le> SPECT (emb ?Q (lift_acost (?n *m ?B)))"
    by (rule wpub_bt_simr[OF V, unfolded simr_def])
  have T: "wpub_tbt_succ TYPE('l) v \<le> SPECT (emb ?Q (lift_acost (?A + ?n *m ?B)))"
    unfolding wpub_tbt_succ_def by (rule spec_bind[OF A]) (simp only: B)
  have p: "1 \<le> ?n" unfolding tbt_time by simp
  have R: "?A + ?n *m ?B \<le> ?n *m ?A + ?n *m ?B"
    by (rule acost_add_mono_nat[OF acost_le_scale acost_le_refl]) (rule p)
  show ?thesis unfolding simr_def costmult_add_distrib
    by (rule spec_weaken[OF T R])
qed

lemma wpub_mid_endpoints:
  assumes C: "csr N st to raw"
  shows "\<forall>(u,v,z)\<in>set (arcs N st to raw). u<N \<and> v<N"
proof safe
  fix u v z assume A: "(u,v,z) \<in> set (arcs N st to raw)"
  obtain e where E: "u<N" "e\<in>set (out_edges st u)" "v=to!e"
    using A unfolding in_arcs by blast
  show "u<N" by (rule E(1))
  have "e<length to" by (rule out_edges_bound[OF C E(1,2)])
  then show "v<N" using C unfolding E(3) csr_def by blast
qed

lemma wpub_core_mid_simr:
  assumes N: "0<N" "N+1 < max_snat LENGTH('l::len2)"
    and m: "m=length cs" "m < max_snat LENGTH('l)" "m=length (fst (snd fw))"
    and C: "csr N (fst fw) (fst (snd fw)) raw"
    and F: "2 < max_snat LENGTH('l)" "Suc (bits N) < LENGTH('l)"
      "bits N * bits N < max_snat LENGTH('l)" "2^(bits N) < max_snat LENGTH('l)"
      "weight_bound cs < max_snat LENGTH('l)" "bits (weight_bound cs) + Suc (bits N) < max_snat LENGTH('l)"
    and neg: "\<And>z. z \<in> set (weights cs) \<Longrightarrow> z<0 \<Longrightarrow> -z \<in> sints LENGTH('l)"
  shows "simr (=) Kpub_core_init (tpub_core_mid cs N (ef,et,weights cs,fw,bw,raw))
     (wpub_core_mid TYPE('l) N m (ef,et,weights cs,fw,bw,raw))"
proof -
  let ?width = "max_snat LENGTH('l)"
  let ?K = Kpub_core_init
  let ?kw = "bits N"
  let ?H = "Suc ?kw"
  let ?es = "arcs N (fst fw) (fst (snd fw)) raw"
  let ?c = "tval (tcert N ?H ?es)"
  let ?W = "weight_bound cs"
  let ?bW = "bits ?W"
  let ?sb = "?H-fst ?c"
  let ?q = "Discrete.sqrt ?kw"
  let ?r = "Suc ?q"
  let ?p = "2^?kw"
  have N0: "N < ?width" using N by presburger
  have H0: "?kw+1 < ?width" using N(2) bits_le[of N] by presburger
  have q: "?q \<le> ?kw" by (rule sqrt_le)
  have R0: "?q+1 < ?width" using q H0 by presburger
  have R1: "?r < LENGTH('l)" using q F(2) by simp
  have KW: "?kw < LENGTH('l)" using F(2) by simp
  have ch: "fst ?c \<le> ?H" by (rule wpub_cert_layout(1))
  have J: "?bW+?sb < ?width" using F(6) by (rule le_less_trans[rotated]) simp
  have len: "m=length ?es" using tarcs_csr_exact(1,3)[OF C m(3)] by simp
  have ends: "\<forall>(u,v,z)\<in>set ?es. u<N \<and> v<N" by (rule wpub_mid_endpoints[OF C])
  note bitsN = simr_mono[OF wpub_bits_simr[OF N0 F(1)] Kpub_core_init_parts(2)]
  have H: "simr (=) ?K (step 1 (Suc ?kw)) (wcore_add TYPE('l) ?kw 1)"
    using wcore_add_simr[OF H0 Kpub_core_init_parts(12)] by simp
  note arcs = simr_mono[OF wpub_arcs_simr[OF C m(3) N0 m(2)] Kpub_core_init_parts(3)]
  note cert = simr_mono[OF wpub_cert_simr[OF len m(2) F(2) N(1) ends] Kpub_core_init_parts(4)]
  have W: "simr (=) ?K (tweight cs) (wpub_weight TYPE('l) m (weights cs))"
    by (rule simr_mono[OF wpub_weight_simr[OF m(1,2)] Kpub_core_init_parts(5)], rule neg; assumption)
  note bitsW = simr_mono[OF wpub_bits_simr[OF F(5,1)] Kpub_core_init_parts(2)]
  note sb = wcore_sub_simr[OF ch Kpub_core_init_parts(13)]
  note J' = wcore_add_simr[OF J Kpub_core_init_parts(12)]
  note SQ = simr_mono[OF wpub_sqrt_simr[OF F(3)] Kpub_core_init_parts(6)]
  note r = wcore_add_simr[OF R0 Kpub_core_init_parts(12)]
  note P = simr_mono[OF wpub_pow2_simr[OF KW F(4)] Kpub_core_init_parts(7)]
  note lev = simr_mono[OF wpub_lev_simr[OF F(4) R1] Kpub_core_init_parts(8)]
  obtain ch s z where CH: "?c=(ch,s,z)" by (cases "?c") auto
  show ?thesis unfolding tpub_core_mid_def wpub_core_mid_def prod.case case_prod_beta mop_free_def nres_bind_left_identity
    apply (simp only: fst_conv snd_conv)
    apply (rule wcore_bind[OF bitsN])
    apply (simp only: tbits_val)
    apply (rule wcore_bind[OF H])
    apply (simp only: tick_simps m(1)[symmetric])
    apply (rule wcore_bind[OF arcs])
    apply (simp only: tarcs_csr_exact(1)[OF C m(3)])
    apply (rule wcore_bind[OF cert])
    apply (simp only: CH prod.case fst_conv snd_conv)
    apply (rule wcore_bind[OF W])
    apply (simp only: tweight_eq tick_simps)
    apply (rule wcore_bind[OF bitsW])
    apply (simp only: tbits_val)
    apply (rule wcore_bind[OF sb[unfolded CH fst_conv]])
    apply (simp only: tick_simps)
    apply (rule wcore_bind[OF J'[unfolded CH fst_conv]])
    apply (simp only: tick_simps)
    apply (rule wcore_bind[OF SQ])
    apply (simp only: tsqrt(1))
    apply (rule wcore_bind[OF r])
    apply (simp only: tick_simps add_Suc_right add_0_right One_nat_def)
    apply (rule wcore_bind[OF P])
    apply (simp only: tpow2_val)
    apply (rule wcore_bind[OF lev])
    by (rule simr_ret, rule refl)
qed


lemma wpub_core_tail_simr:
  assumes N: "N < max_snat LENGTH('l::len2)"
    and R: "sorted (fst fw)" "sorted (fst bw)" "length (fst fw) = Suc N" "length (fst bw) = Suc N"
    and V: "Suc (snd (tval (tvol N (fst fw) (fst bw)))) < max_snat LENGTH('l)"
    and F: "2 < max_snat LENGTH('l)" "band_levels (snd (tval (tvol N (fst fw) (fst bw)))) < max_snat LENGTH('l)"
  shows "simr (=) Kpub_core_init (tpub_core_tail N (ef,et,wl,fw,bw,raw))
     (wpub_core_tail TYPE('l) N (ef,et,wl,fw,bw,raw))"
proof -
  let ?mv = "tvol N (fst fw) (fst bw)"
  let ?v = "snd (tval ?mv)"
  let ?bt = "tbt (Suc ?v)"
  let ?lb = "tpub_band_params (tval ?bt) ?v"
  have v: "?v < max_snat LENGTH('l)" using V by simp
  note MV = simr_mono[OF wpub_vol_simr[OF N R v] Kpub_core_init_parts(9)]
  note BT = simr_mono[OF wpub_tbt_succ_simr[OF V F(1)] Kpub_core_init_parts(10)]
  note LB = simr_mono[OF wpub_band_params_simr[OF tbt_val F(2)] Kpub_core_init_parts(11)]
  obtain masses vol where A: "tval ?mv = (masses,vol)" by (cases "tval ?mv")
  obtain L b where B: "tval ?lb = (L,b)" by (cases "tval ?lb")
  show ?thesis unfolding tpub_core_tail_def wpub_core_tail_def prod.case case_prod_beta
    apply (simp only: fst_conv snd_conv)
    apply (rule wcore_bind[OF MV])
    apply (simp only: A prod.case fst_conv snd_conv)
    apply (rule wcore_bind[OF BT[unfolded A snd_conv]])
    apply (rule wcore_bind[OF LB[unfolded A snd_conv]])
    by (simp only: B[unfolded A snd_conv] prod.case fst_conv snd_conv, rule simr_ret, rule refl)
qed

lemma wpub_core_init_simr:
  assumes N: "0<N" "N+1 < max_snat LENGTH('l::len2)"
    and m: "m=length cs" "2 * m+1 < max_snat LENGTH('l)"
    and C: "\<And>i. i<length cs \<Longrightarrow> fst (cs!i)<N"
      "\<And>i. i<length cs \<Longrightarrow> fst (snd (cs!i))<N"
    and F: "2 < max_snat LENGTH('l)" "Suc (bits N) < LENGTH('l)"
      "bits N * bits N < max_snat LENGTH('l)" "2^(bits N) < max_snat LENGTH('l)"
      "weight_bound cs < max_snat LENGTH('l)" "bits (weight_bound cs) + Suc (bits N) < max_snat LENGTH('l)"
    and V: "N+2 * m+1 < max_snat LENGTH('l)" "band_levels (N+2 * m) < max_snat LENGTH('l)"
    and neg: "\<And>z. z \<in> set (weights cs) \<Longrightarrow> z<0 \<Longrightarrow> -z \<in> sints LENGTH('l)"
  shows "simr (=) Kpub_core_init (tpub_core_init cs N) (wpub_core_init TYPE('l) N m cs)"
proof -
  let ?M = "max_snat LENGTH('l)"
  let ?ef = "tails cs" and ?et = "targets cs" and ?wl = "weights cs"
  let ?fw = "tval (trows N ?ef ?et)" and ?bw = "tval (trows N ?et ?ef)"
  let ?raw = "map ((!) ?wl) (snd (snd ?fw))"
  let ?F = "fst ?fw" and ?B = "fst ?bw"
  let ?o = "(?ef,?et,?wl,?fw,?bw,?raw)"
  have E1: "i < length ?ef \<Longrightarrow> ?ef ! i < N" for i using C(1)[of i] by simp
  have E2: "i < length ?ef \<Longrightarrow> ?et ! i < N" for i using C(2)[of i] by simp
  have E3: "i < length ?et \<Longrightarrow> ?et ! i < N" for i using C(2)[of i] by simp
  have E4: "i < length ?et \<Longrightarrow> ?ef ! i < N" for i using C(1)[of i] by simp
  note FF = trows_machine_dimensions[OF E1 E2]
  note BB = trows_machine_dimensions[OF E3 E4]
  have N0: "N<?M" and m0: "m<?M" using N(2) m(2) by presburger+
  have mTo: "m = length (fst (snd ?fw))" using m(1) FF(6) by simp
  have mRaw: "m = length ?raw" using m(1) FF(7) by simp
  have CSR: "csr N ?F (fst (snd ?fw)) ?raw" unfolding csr_def
    using FF(1,2,3,4,6,9) mTo mRaw m(1) by auto
  have R: "simr (=) Kpub_core_init (tpub_rows_full cs N) (wpub_rows_ready TYPE('l) N m cs)"
    by (rule simr_mono[OF wpub_rows_ready_simr[OF N(2) m] Kpub_core_init_parts(1)]; rule C; assumption)
  have Mid: "simr (=) Kpub_core_init (tpub_core_mid cs N ?o) (wpub_core_mid TYPE('l) N m ?o)"
    by (rule wpub_core_mid_simr[OF N m(1) m0 mTo CSR F]; rule neg; assumption)
  have FBL: "length ?F = Suc N" "length ?B = Suc N" using FF(1) BB(1) by simp_all
  have fb: "N < length ?F" "N < length ?B" using FBL by simp_all
  have Vol0: "snd (tval (tvol N ?F ?B)) = N + (?F ! N - ?F ! 0) + (?B ! N - ?B ! 0)"
    by (rule tpub_vol_total[OF FF(3) BB(3) fb])
  have fLen: "?F ! N = m" using FF(4) m(1) by simp
  have bLen: "?B ! N = m" using BB(4) m(1) by simp
  have fZ: "?F ! 0 = 0" by (rule FF(2))
  have bZ: "?B ! 0 = 0" by (rule BB(2))
  have Vol: "snd (tval (tvol N ?F ?B)) = N+2 * m"
    using Vol0 fLen bLen fZ bZ by (simp add: numeral_2_eq_2 add.assoc)
  have vv: "Suc (snd (tval (tvol N ?F ?B))) < ?M" using V(1) unfolding Vol by simp
  have bl: "band_levels (snd (tval (tvol N ?F ?B))) < ?M" using V(2) unfolding Vol .
  have Tail: "simr (=) Kpub_core_init (tpub_core_tail N ?o) (wpub_core_tail TYPE('l) N ?o)"
    by (rule wpub_core_tail_simr[OF N0 FF(3) BB(3) FBL vv F(1) bl]; assumption)
  have O: "tval (tpub_rows_full cs N) = ?o" by (rule tpub_rows_full_exact(1))
  show ?thesis unfolding tpub_core_init_def wpub_core_init_def
    apply (rule wcore_bind[OF R])
    apply (simp only: O)
    apply (rule wcore_bind[OF Mid])
    apply (rule wcore_bind[OF Tail])
    by (rule simr_ret, rule refl)
qed

lemmas wpub_core_mid_llvm =
  llvm_costed_refinement[OF wpub_core_mid_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_core_mid_simr[unfolded simr_def]]

lemmas wpub_core_init_llvm =
  llvm_costed_refinement[OF wpub_core_init_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_core_init_simr[unfolded simr_def]]

definition tpub_core_finish :: "nat \<Rightarrow> wcore_init_out \<Rightarrow> shortest_path_result tick" where
  "tpub_core_finish N x = (case x of ((ef,et,wl,fw,bw,raw),(W,kw,ch,sb,J,r,lt,T),(ms,v,bt,bL,bb)) \<Rightarrow>
     band_scaling_ram.rcore N (\<lambda>out. if out then fst fw else fst bw) (\<lambda>out. if out then fst (snd fw) else fst (snd bw))
       (\<lambda>out. if out then snd (snd fw) else snd (snd bw)) ef et raw r r lt bt wl ms v bL bb ch sb J T)"

lemma rcore_answer_from_init:
  "tval (rcore_answer cs N) = tval (tbind (tpub_core_init cs N) (tpub_core_finish N))"
  "ttime (rcore_answer cs N) = ttime (tbind (tpub_core_init cs N) (tpub_core_finish N))"
  unfolding rcore_answer_flat tpub_core_init_def tpub_rows_full_def tpub_proj_def
    tpub_core_mid_def tpub_core_tail_def tpub_core_finish_def tpub_band_params_def
  by (simp_all only: tick_simps prod.case case_prod_beta fst_conv snd_conv prod.collapse add.assoc add_0_right)

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_core_mid_llvm wpub_core_init_llvm rcore_answer_from_init wfR2_Kpub_core_init}) then
    writeln "Public core initialization and counted split are oracle-free" else error "Oracle dependency in public core init";
\<close>



(* Source: CoreWork/Public_Core_Init_Call.thy *)
section \<open>Word-fit conditions for the compact public core entry\<close>


lemma wcore_square_exp:
  fixes k :: nat
  assumes "4\<le>k"
  shows "k*k \<le> 2^k"
  using assms
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "4\<le>k")
    case False
    then have "k=3" using Suc.prems by presburger
    then show ?thesis by simp
  next
    case True
    have M: "4*k \<le> k*k" by (rule mult_le_mono1[OF True])
    have k0: "0<k" using True by presburger
    have "2*k+1 \<le> 4*k" using k0 by presburger
    then have B: "2*k+1 \<le> k*k" by (rule order_trans[OF _ M])
    have "(Suc k)*(Suc k) = k*k+(2*k+1)" by (simp add: algebra_simps)
    also have "\<dots> \<le> k*k+k*k" by (rule add_left_mono[OF B])
    also have "\<dots> \<le> 2^k+2^k" by (rule add_mono[OF Suc.IH[OF True] Suc.IH[OF True]])
    also have "\<dots> = 2^Suc k" by simp
    finally show ?thesis .
  qed
qed

lemma wcore_init_fits:
  fixes N W v :: nat
  assumes N: "0<N" "2*N < max_snat LENGTH('l::len2)" and W: "W < max_snat LENGTH('l)"
    and B: "band_levels v < max_snat LENGTH('l)"
  shows "2 < max_snat LENGTH('l)" "Suc (bits N) < LENGTH('l)"
    "bits N * bits N < max_snat LENGTH('l)" "2^(bits N) < max_snat LENGTH('l)"
    "bits W + Suc (bits N) < max_snat LENGTH('l)"
proof -
  let ?M = "max_snat LENGTH('l)"
  let ?L = "LENGTH('l)-1"
  let ?k = "bits N"
  have e: "8 \<le> 8*band_bits v" by (simp add: band_bits_def)
  have X: "(2::nat)^8 \<le> band_levels v" unfolding band_levels_pow by (rule power_increasing[OF e]) simp
  have Y: "(2::nat)^8 < 2^?L" by (rule le_less_trans[OF X B, unfolded max_snat_def])
  have two: "(1::nat)<2" by simp
  have L: "8<?L" by (rule power_less_imp_less_exp[OF two Y])
  have M: "256 < ?M" using le_less_trans[OF X B] by simp
  show "2 < ?M" using M by presburger
  show P: "2^?k < ?M" by (rule le_less_trans[OF two_power_bits[OF N(1)] N(2)])
  have k: "?k < ?L" by (rule power_less_imp_less_exp[OF two P[unfolded max_snat_def]])
  then show "Suc ?k < LENGTH('l)" by presburger
  show "?k * ?k < ?M"
  proof (cases "4\<le>?k")
    case True then show ?thesis by (rule le_less_trans[OF wcore_square_exp P])
  next
    case False
    have "?k * ?k \<le> 3*3" by (rule mult_le_mono) (use False in presburger)+
    also have "\<dots> < ?M" using M by presburger
    finally show ?thesis .
  qed
  have Bw: "bits W \<le> ?L" by (rule bits_le_of_less[OF W[unfolded max_snat_def]])
  have "bits W + Suc ?k \<le> 2*?L" using k Bw by presburger
  also have "\<dots> < ?L * ?L"
  proof (rule mult_strict_right_mono)
    show "2 < ?L" using L by presburger
    show "0 < ?L" using L by presburger
  qed
  also have "?L * ?L \<le> ?M" unfolding max_snat_def by (rule wcore_square_exp) (use L in presburger)
  finally show "bits W + Suc ?k < ?M" .
qed

lemma wcore_neg_weight_fit:
  assumes W: "weight_bound cs < max_snat LENGTH('l::len2)" and z: "z \<in> set (weights cs)" "z<0"
  shows "-z \<in> sints LENGTH('l)"
proof -
  have A: "nat (-z) \<in> (\<lambda>x. nat (-x)) ` set (weights cs)" by (rule imageI[OF z(1)])
  have Z: "nat (-z) \<le> weight_bound cs" unfolding weight_bound_def using A
    by (intro Max_ge) (simp_all add: image_image)
  have z0: "0\<le>-z" using z(2) by simp
  have E: "int (max_snat LENGTH('l)) = max_sint LENGTH('l)" by (simp add: max_snat_def max_sint_def)
  have "-z < max_sint LENGTH('l)"
    using le_less_trans[OF Z W] z0 by (simp add: E[symmetric] nat_less_iff)
  moreover have "min_sint LENGTH('l) \<le> -z"
    by (rule order_trans[OF _ z0]) (simp add: min_sint_def)
  ultimately show ?thesis by simp
qed

context unbounded_compaction
begin

lemma wpub_core_init_compact_simr:
  assumes U: "2 * (length C + 2 * length ns) + 1 < max_snat LENGTH('l::len2)"
    and W: "weight_bound C < max_snat LENGTH('l)"
    and B: "band_levels (length ns + 2 * length C) < max_snat LENGTH('l)"
  shows "simr (=) Kpub_core_init (tpub_core_init C (length ns)) (wpub_core_init TYPE('l) (length ns) (length C) C)"
proof -
  let ?n = "length ns"
  let ?m = "length C"
  have n: "0<?n" using ns(2) by simp
  have D: "?n+1 < max_snat LENGTH('l)" "2*?m+1 < max_snat LENGTH('l)" "?n+2*?m+1 < max_snat LENGTH('l)"
    by (rule wpub_rows_fit_from_input_fit[OF order_refl order_refl U])+
  have Q: "2*?n < max_snat LENGTH('l)" using U by presburger
  note F = wcore_init_fits[OF n Q W B]
  show ?thesis
    by (rule wpub_core_init_simr[OF n D(1) refl D(2) _ _ F(1,2,3,4) W F(5) D(3) B])
       (use compact_ends wcore_neg_weight_fit[OF W] in blast)+
qed

lemmas wpub_core_init_compact_llvm =
  llvm_costed_refinement[OF wpub_core_init_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_core_init_compact_simr[unfolded simr_def]]

lemma tpub_core_init_compact_val:
  defines "ch \<equiv> fst (row_certificate rH rH (arcs rN (rst True) (rto True) rraw))"
  shows "tval (tpub_core_init C rN) =
     ((tails C,targets C,weights C,(rst True,rto True,rid True),(rst False,rto False,rid False),rraw),
      (rW,rkw,ch,rH-ch,bits rW+(rH-ch),rr,level_table rr (2^rkw),map rT [0..<rN]),
      (word_rows.masses rN rst,rvol,btab_dp (Suc rvol),band_levels rvol,band_bits rvol))"
proof -
  let ?ca = "arcs rN (rst True) (rto True) rraw"
  let ?c = "tval (tcert rN rH ?ca)"
  let ?ms = "word_rows.masses rN rst"
  let ?bt = "btab_dp (Suc rvol)"
  let ?o = "(tails C,targets C,weights C,(rst True,rto True,rid True),(rst False,rto False,rid False),rraw)"
  have p: "0<rN" using ns(2) by simp
  note CE = tcert[OF cert_ends p, of rH]
  have ch: "fst ?c = ch" unfolding ch_def by (rule CE(1))
  have T: "snd (snd ?c) = map rT [0..<rN]"
  proof (rule nth_equalityI)
    show "length (snd (snd ?c)) = length (map rT [0..<rN])" using CE(2) by simp
    fix i assume i: "i < length (snd (snd ?c))"
    then have i': "i<rN" unfolding CE(2) .
    have "snd (snd ?c) ! i = rT i" using CE(3) i' by blast
    also have "rT i = map rT [0..<rN] ! i" using i' by simp
    finally show "snd (snd ?c) ! i = map rT [0..<rN] ! i" .
  qed
  have A: "tval (tarcs rN (rst True) (rto True) rraw (length C)) = ?ca"
    unfolding tarcs_eq[OF len_input] by (rule tick_simps(5))
  have M: "tval (tpub_core_mid C rN ?o) = (rW,rkw,ch,rH-ch,bits rW+(rH-ch),rr,level_table rr (2^rkw),map rT [0..<rN])"
    unfolding tpub_core_mid_def by (simp only: prod.case fst_conv snd_conv tick_simps A ch T tweight_eq
       tbits_val tsqrt(1) tpow2_val tlev_val)
  have E: "(\<lambda>out. if out then rst True else rst False) = rst" by (rule ext) auto
  have V: "tval (tvol rN (rst True) (rst False)) = (?ms,rvol)" unfolding tvol_eq E by (rule tick_simps(5))
  have L: "tval (tpub_band_params ?bt rvol) = (band_levels rvol,band_bits rvol)"
    by (rule tpub_band_params_val) (rule refl)
  have Q: "tval (tpub_core_tail rN ?o) = (?ms,rvol,?bt,band_levels rvol,band_bits rvol)"
    unfolding tpub_core_tail_def by (simp only: prod.case fst_conv snd_conv tick_simps V tbt_val L)
  show ?thesis unfolding tpub_core_init_def by (simp only: tick_simps tpub_rows_full_compact M Q)
qed

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms unbounded_compaction.wpub_core_init_compact_llvm unbounded_compaction.tpub_core_init_compact_val wcore_init_fits wcore_neg_weight_fit})
    then writeln "Compact public core initialization fit is oracle-free" else error "Oracle dependency in core init caller";
\<close>



(* Source: ScaleWork/Scale_Arith.thy *)


text \<open>LLVM arithmetic right shift is floor division by a positive power
  of two, including for negative weights. Signed division would round
  toward zero instead.\<close>

definition scale_div_pow2 :: "int \<Rightarrow> nat \<Rightarrow> int" where
  "scale_div_pow2 x j = x div (2::int)^j"

lemma ll_ashr_sint_hfref[sepref_fr_rules]:
  "(uncurry ll_ashr, uncurry (PR_CONST (SPECc2 ''ashr'' scale_div_pow2)))
     \<in> [\<lambda>(x,j). j < LENGTH('l::len2)]\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
        (snat_assn' TYPE('l))\<^sup>k \<rightarrow> sint_assn' TYPE('l)"
  unfolding sint_rel_def sint.assn_is_rel[symmetric] sint.assn_def
    snat_rel_def snat.assn_is_rel[symmetric] snat.assn_def
  unfolding SPECc2_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
  supply [simp] = snat_eq_unat sshiftr_div_2n scale_div_pow2_def
  apply sepref_to_hoare
  apply vcg'
  apply (subst llvm_prim_arith_setup.ll_ashr_simp, assumption)
  apply (vcg'; simp add: snat_eq_unat)
  by defer_slot_dest

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms ll_ashr_sint_hfref})
  then writeln "Signed arithmetic shift refinement is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: CoreWork/Public_Core_Finish_Machine.thy *)
section \<open>Finish the public core with Dijkstra and residue decoding\<close>


type_synonym wfinish_dims = "nat \<times> nat \<times> nat \<times> nat"
type_synonym wfinish_input = "nat list \<times> nat list \<times> int list \<times> int list"
type_synonym wfinish_decode_in = "int list \<times> int list \<times> int list"
type_synonym wfinish_decode_par = "nat \<times> nat \<times> int \<times> int \<times> int"
type_synonym wfinish_decode_args = "nat \<times> nat \<times> int"

abbreviation "wfinish_dims_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"
abbreviation "wfinish_input_assn TY \<equiv> mnat_assn TY \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a mlab_assn TY"
abbreviation "wfinish_decode_in_assn TY \<equiv> mlab_assn TY \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a mlab_assn TY"
abbreviation "wfinish_decode_par_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a
  sint_assn' TY \<times>\<^sub>a sint_assn' TY \<times>\<^sub>a sint_assn' TY"
abbreviation "wfinish_decode_args_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a sint_assn' TY"

definition wfinish_power :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (int,ecost) nrest" where
  "wfinish_power TY e = doN { a \<leftarrow> wpub_pow2 TY e; Radix_W.wint a }"

definition wfinish_scaled_at :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wfinish_scaled_at TY raw a i sc = doN {
     z \<leftarrow> mop_array_nth raw i;
     ASSERT (a*z \<in> sints LENGTH('l));
     w \<leftarrow> SPECc2 ''mul'' (*) a z;
     mop_array_upd sc i w }"

definition wfinish_scaled :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> (int list,ecost) nrest" where
  "wfinish_scaled TY m raw a = doN {
     sc \<leftarrow> wmsetup_labels TY m;
     wfor TY 0 m (wfinish_scaled_at TY raw a) sc }"

definition wfinish_decode_at :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> wfinish_decode_args
    \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wfinish_decode_at TY lab q Tl p i out = (case p of (sb,sv,g) \<Rightarrow> doN {
     q0 \<leftarrow> mop_array_nth q 0;
     t0 \<leftarrow> mop_array_nth Tl 0;
     l \<leftarrow> mop_array_nth lab i;
     u \<leftarrow> mop_array_nth q i;
     t \<leftarrow> mop_array_nth Tl i;
     ASSERT (l+u \<in> sints LENGTH('l));
     d0 \<leftarrow> SPECc2 ''add'' (+) l u;
     ASSERT (d0-q0 \<in> sints LENGTH('l));
     d \<leftarrow> SPECc2 ''sub'' (-) d0 q0;
     ASSERT (sb < LENGTH('l));
     x \<leftarrow> SPECc2 ''ashr'' scale_div_pow2 d sb;
     ASSERT (t-t0 \<in> sints LENGTH('l));
     tr \<leftarrow> SPECc2 ''sub'' (-) t t0;
     ASSERT (x-tr \<in> sints LENGTH('l));
     y \<leftarrow> SPECc2 ''sub'' (-) x tr;
     ASSERT (sv < LENGTH('l));
     o0 \<leftarrow> SPECc2 ''ashr'' scale_div_pow2 y sv;
     ASSERT (g*o0 \<in> sints LENGTH('l));
     o1 \<leftarrow> SPECc2 ''mul'' (*) g o0;
     ASSERT (tr+o1 \<in> sints LENGTH('l));
     z \<leftarrow> SPECc2 ''add'' (+) tr o1;
     mop_array_upd out i z })"

definition wfinish_marks :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (bool list,ecost) nrest" where
  "wfinish_marks TY N = doN {
     marks \<leftarrow> mop_array_new bool1_assn False N;
     wfor TY 0 N (\<lambda>i mk. mop_array_upd mk i True) marks }"

definition wfinish_decode :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list
    \<Rightarrow> (wpub_dists,ecost) nrest" where
  "wfinish_decode TY N sb sv g lab q Tl = doN {
     labels \<leftarrow> wmsetup_labels TY N;
     labels' \<leftarrow> wfor TY 0 N (wfinish_decode_at TY lab q Tl (sb,sv,g)) labels;
     marks \<leftarrow> wfinish_marks TY N;
     RETURN (marks,labels') }"

definition wpub_core_finish_ok :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wfinish_input
    \<Rightarrow> int list \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_core_finish_ok TY N m sb sv dat q = (case dat of (st,to,raw,Tl) \<Rightarrow> doN {
     ASSERT (3 < max_snat LENGTH('l));
     a \<leftarrow> wfinish_power TY sb;
     g \<leftarrow> wfinish_power TY sv;
     sc \<leftarrow> wfinish_scaled TY m raw a;
     (lab,seen) \<leftarrow> wdijkstra_prog TY N st to sc q;
     mop_free sc;
     mop_free seen;
     out \<leftarrow> wfinish_decode TY N sb sv g lab q Tl;
     mop_free lab;
     RETURN (3,out) })"

definition wpub_core_finish :: "'l::len2 itself \<Rightarrow> wfinish_dims \<Rightarrow> wfinish_input
    \<Rightarrow> bool \<Rightarrow> int list \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_core_finish TY dims dat ok q = (case dims of (N,m,sb,sv) \<Rightarrow> doN {
     r \<leftarrow> MIf ok (wpub_core_finish_ok TY N m sb sv dat q) (doN {
       marks \<leftarrow> mop_array_new bool1_assn False 0;
       lab \<leftarrow> wmsetup_labels TY 0;
       RETURN (1,marks,lab) });
     mop_free q;
     RETURN r })"

sepref_register "wfinish_power TYPE('l::len2)" "wfinish_scaled_at TYPE('l::len2)" "wfinish_scaled TYPE('l::len2)"
  "wfinish_decode_at TYPE('l::len2)" "wfinish_decode TYPE('l::len2)" "wfinish_marks TYPE('l::len2)"
  "wpub_core_finish_ok TYPE('l::len2)" "wpub_core_finish TYPE('l::len2)"

sepref_def wfinish_power_impl is "PR_CONST (wfinish_power TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wfinish_power_def by sepref

sepref_def wfinish_scaled_at_impl is "uncurry3 (PR_CONST (wfinish_scaled_at TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_scaled_at_def by sepref

sepref_def wfinish_scaled_impl is "uncurry2 (PR_CONST (wfinish_scaled TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
     *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_scaled_def wfor_def apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wfinish_decode_at_impl is "uncurry5 (PR_CONST (wfinish_decode_at TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
      *\<^sub>a (wfinish_decode_args_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_decode_at_def apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wfinish_marks_impl is "PR_CONST (wfinish_marks TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a array_assn bool1_assn"
  unfolding PR_CONST_def wfinish_marks_def wfor_def apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wfinish_decode_impl is "uncurry6 (PR_CONST (wfinish_decode TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a wpub_dists_assn TYPE('l)"
  unfolding PR_CONST_def wfinish_decode_def wfor_def apply (annot_snat_const "TYPE('l)") by sepref_dbg_keep

sepref_def wpub_core_finish_ok_impl is "uncurry5 (PR_CONST (wpub_core_finish_ok TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wfinish_input_assn TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_core_finish_ok_def apply (annot_snat_const "TYPE('l)") by sepref_dbg_keep

sepref_def wpub_core_finish_impl is "uncurry3 (PR_CONST (wpub_core_finish TYPE('l::len2)))"
  :: "(wfinish_dims_assn TYPE('l))\<^sup>k *\<^sub>a (wfinish_input_assn TYPE('l))\<^sup>k
      *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_core_finish_def apply (annot_snat_const "TYPE('l)") by sepref



(* Source: CoreWork/Public_Core_Finish.thy *)


definition Kpub_finish0 :: "(char list,nat) acost" where
  "Kpub_finish0 = mop_array_nth_cost + (mop_array_upd_cost + (cost'_narray_new 1 + (for_it_cost + (for_exit_cost
     + (cost ''shl'' 1 + (cost ''mul'' 1 + (cost ''add'' 1 + (cost ''sub'' 1 + (cost ''ashr'' 1 + cost ''if'' 1)))))))))"

lemma Kpub_finish0_parts:
  "mop_array_nth_cost \<le> Kpub_finish0" "mop_array_upd_cost \<le> Kpub_finish0"
  "cost'_narray_new 1 \<le> Kpub_finish0" "for_it_cost \<le> Kpub_finish0" "for_exit_cost \<le> Kpub_finish0"
  "cost ''shl'' 1 \<le> Kpub_finish0" "cost ''mul'' 1 \<le> Kpub_finish0" "cost ''add'' 1 \<le> Kpub_finish0"
  "cost ''sub'' 1 \<le> Kpub_finish0" "cost ''ashr'' 1 \<le> Kpub_finish0" "cost ''if'' 1 \<le> Kpub_finish0"
  unfolding Kpub_finish0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kpub_finish0: "wfR2 Kpub_finish0"
  unfolding Kpub_finish0_def for_it_cost_def for_exit_cost_def by simp

lemma wfinish_set_K:
  "i<length xs \<Longrightarrow> mop_array_upd xs i x \<le>
       SPECT (emb (\<lambda>r. r=xs[i:=x]) (lift_acost (1 *m Kpub_finish0)))"
  by (rule spec_oneK[OF array_upd_spec Kpub_finish0_parts(2)])

lemma wfinish_setup_K:
  "wmsetup_labels TYPE('l::len2) n \<le> SPECT
       (emb (\<lambda>r. r=replicate n 0) (lift_acost ((n+1) *m Kpub_finish0)))"
  by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kpub_finish0_parts(3)]])

lemma wfinish_power_K:
  assumes F: "e<LENGTH('l::len2)" "2^e < max_snat LENGTH('l)"
  shows "wfinish_power TYPE('l) e \<le> SPECT
       (emb (\<lambda>r. r=(2::int)^e) (lift_acost (1 *m Kpub_finish0)))"
proof -
  have P: "wpub_pow2 TYPE('l) e \<le> SPECT (emb (\<lambda>r. r=2^e) (lift_acost (1 *m Kpub_finish0)))"
    unfolding wpub_pow2_def
    apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF F])
    using specc2_K[OF Kpub_finish0_parts(6), of "(<<)" "1::nat" e]
    by (simp only: wpub_shift_one)
  have X: "wfinish_power TYPE('l) e \<le> SPECT
      (emb (\<lambda>r. r=(2::int)^e) (lift_acost ((1+0) *m Kpub_finish0)))"
    unfolding wfinish_power_def
    apply (rule spec_bindK[OF P], hypsubst)
    unfolding Radix_W.wint_def by (rule spec_retK) simp
  show ?thesis by (rule X[unfolded add_0_right])
qed

lemma wfinish_map_loop_K:
  fixes f :: "nat \<Rightarrow> 'a list \<Rightarrow> ('a list,ecost) nrest" and F :: "nat \<Rightarrow> 'a"
  assumes n: "n < max_snat LENGTH('l::len2)"
    and A: "\<And>i a. i<n \<Longrightarrow> length a=n \<Longrightarrow>
       f i a \<le> SPECT (emb (\<lambda>r. r=a[i:=F i]) (lift_acost (k *m Kpub_finish0)))"
  shows "wfor TYPE('l) 0 n f (replicate n z) \<le> SPECT
        (emb (\<lambda>r. r=map F [0..<n]) (lift_acost (((k+1)*n+1) *m Kpub_finish0)))"
proof -
  let ?K = Kpub_finish0
  let ?I = "\<lambda>i a. length a = n \<and> (\<forall>j<i. a!j=F j)"
  have L: "wfor TYPE('l) 0 n f (replicate n z) \<le> SPECT
     (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_.k+1) [0..<n])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. k *m ?K"])
    show "?I 0 (replicate n z)" by simp
    show "wfR2 (k *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kpub_finish0])
    show "for_exit_cost \<le> ?K" by (rule Kpub_finish0_parts(5))
    show "k *m ?K + for_it_cost \<le> (k+1) *m ?K" unfolding costmult_add_left costmult_one
      by (rule acost_add_mono_nat[OF acost_le_refl Kpub_finish0_parts(4)])
    fix i a assume i: "0\<le>i" "i<n" and I: "?I i a"
    have len: "length a=n" using I by simp
    show "f i a \<le> SPECT (emb (?I (Suc i)) (lift_acost (k *m ?K)))"
      by (rule spec_postK[OF A[OF i(2) len]]) (use I i in \<open>auto simp: nth_list_update less_Suc_eq\<close>)
  qed
  have Q: "wfor TYPE('l) 0 n f (replicate n z) \<le> SPECT
    (emb (\<lambda>r. r=map F [0..<n]) (lift_acost ((sum_list (map (\<lambda>_. k+1) [0..<n])+1) *m ?K)))"
    by (rule spec_postK[OF L]) (intro nth_equalityI, simp_all)
  show ?thesis using Q by (simp add: sum_list_triv mult.commute)
qed

lemma wfinish_scaled_at_K:
  assumes i: "i<length raw" "i<length sc" and S: "a*(raw!i) \<in> sints LENGTH('l::len2)"
  shows "wfinish_scaled_at TYPE('l) raw a i sc \<le> SPECT
       (emb (\<lambda>r. r=sc[i:=a*(raw!i)]) (lift_acost (3 *m Kpub_finish0)))"
proof -
  have X: "wfinish_scaled_at TYPE('l) raw a i sc \<le> SPECT
       (emb (\<lambda>r. r=sc[i:=a*(raw!i)]) (lift_acost ((1+(1+1)) *m Kpub_finish0)))"
    unfolding wfinish_scaled_at_def
    apply (rule spec_bindK[OF nth_K[OF i(1) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF S])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(7)]], hypsubst)
    by (rule wfinish_set_K[OF i(2)])
  have E: "1+(1+1) = (3::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

lemma wfinish_scaled_K:
  assumes M: "m < max_snat LENGTH('l::len2)" "m=length raw"
    and F: "\<And>z. z\<in>set raw \<Longrightarrow> a*z \<in> sints LENGTH('l)"
  shows "wfinish_scaled TYPE('l) m raw a \<le> SPECT
      (emb (\<lambda>r. r=map ((*) a) raw) (lift_acost ((5 * m+2) *m Kpub_finish0)))"
proof -
  let ?K = Kpub_finish0
  have L: "wfor TYPE('l) 0 m (wfinish_scaled_at TYPE('l) raw a) (replicate m 0) \<le> SPECT
      (emb (\<lambda>r. r=map (\<lambda>i. a*(raw!i)) [0..<m]) (lift_acost (((3+1) * m+1) *m ?K)))"
  proof (rule wfinish_map_loop_K[OF M(1)])
    fix i :: nat and sc :: "int list"
    assume i: "i<m" and s: "length sc=m"
    have I: "i<length raw" "i<length sc" using i s M by simp_all
    show "wfinish_scaled_at TYPE('l) raw a i sc \<le> SPECT
        (emb (\<lambda>r. r=sc[i:=a*(raw!i)]) (lift_acost (3 *m ?K)))"
      by (rule wfinish_scaled_at_K[OF I F[OF nth_mem[OF I(1)]]])
  qed
  have E: "map (\<lambda>i. a*(raw!i)) [0..<m] = map ((*) a) raw"
    unfolding M(2) by (rule nth_equalityI) simp_all
  have X: "wfinish_scaled TYPE('l) m raw a \<le> SPECT
        (emb (\<lambda>r. r=map ((*) a) raw) (lift_acost (((m+1)+((3+1) * m+1)) *m ?K)))"
    unfolding wfinish_scaled_def by (rule spec_bindK[OF wfinish_setup_K]) (simp only: L[unfolded E])
  have U: "(m+1)+((3+1) * m+1) = 5 * m+2" by presburger
  show ?thesis by (rule X[unfolded U])
qed


definition wfinish_decoded :: "wfinish_decode_in \<Rightarrow> wfinish_decode_par \<Rightarrow> nat \<Rightarrow> int" where
  "wfinish_decoded dat p i = (case dat of (lab,q,Tl) \<Rightarrow> case p of (sb,sv,g,q0,t0) \<Rightarrow>
     let tr = Tl!i-t0; d = lab!i+q!i-q0; y = scale_div_pow2 d sb - tr
     in tr + g * scale_div_pow2 y sv)"

definition wfinish_decode_fit :: "'l::len2 itself \<Rightarrow> wfinish_decode_in \<Rightarrow>
  wfinish_decode_par \<Rightarrow> nat \<Rightarrow> bool" where
  "wfinish_decode_fit TY dat p i \<longleftrightarrow> (case dat of (lab,q,Tl) \<Rightarrow> case p of (sb,sv,g,q0,t0) \<Rightarrow>
     let tr = Tl!i-t0; d0 = lab!i+q!i; d=d0-q0; y=scale_div_pow2 d sb - tr;
         x=g*scale_div_pow2 y sv; S=sints LENGTH('l)
     in i<length lab \<and> i<length q \<and> i<length Tl \<and> sb<LENGTH('l) \<and> sv<LENGTH('l) \<and>
        d0\<in>S \<and> d\<in>S \<and> tr\<in>S \<and> y\<in>S \<and> x\<in>S \<and> tr+x\<in>S)"

lemma wfinish_decode_at_K:
  assumes F: "wfinish_decode_fit TYPE('l::len2) (lab,q,Tl) (sb,sv,g,q!0,Tl!0) i" and i: "i<length out"
  shows "wfinish_decode_at TYPE('l) lab q Tl (sb,sv,g) i out \<le> SPECT
    (emb (\<lambda>r. r=out[i:=wfinish_decoded (lab,q,Tl) (sb,sv,g,q!0,Tl!0) i]) (lift_acost (14 *m Kpub_finish0)))"
proof -
  let ?q0 = "q!0"
  let ?t0 = "Tl!0"
  let ?K = Kpub_finish0
  let ?tr = "Tl!i-?t0"
  let ?sum_lq = "lab!i+q!i"
  let ?d = "?sum_lq-?q0"
  let ?y = "scale_div_pow2 ?d sb - ?tr"
  let ?x = "g*scale_div_pow2 ?y sv"
  let ?S = "sints LENGTH('l)"
  have U: "i<length lab" "i<length q" "i<length Tl" "sb<LENGTH('l)" "sv<LENGTH('l)"
      "?sum_lq\<in>?S" "?d\<in>?S" "?tr\<in>?S" "?y\<in>?S" "?x\<in>?S" "?tr+?x\<in>?S"
    using F unfolding wfinish_decode_fit_def prod.case Let_def by simp_all
  have M: "0<length q" "0<length Tl" using U(2,3) by presburger+
  have X: "wfinish_decode_at TYPE('l) lab q Tl (sb,sv,g) i out \<le> SPECT
    (emb (\<lambda>r. r=out[i:=wfinish_decoded (lab,q,Tl) (sb,sv,g,q!0,Tl!0) i])
      (lift_acost ((1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+1))))))))))))) *m ?K)))"
    unfolding wfinish_decode_at_def prod.case wfinish_decoded_def Let_def
    apply (rule spec_bindK[OF nth_K[OF M(1) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF M(2) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF U(1) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF U(2) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF U(3) Kpub_finish0_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF U(6)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(8)]], hypsubst)
    apply (rule spec_assertK[OF U(7)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(9)]], hypsubst)
    apply (rule spec_assertK[OF U(4)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(10)]], hypsubst)
    apply (rule spec_assertK[OF U(8)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(9)]], hypsubst)
    apply (rule spec_assertK[OF U(9)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(9)]], hypsubst)
    apply (rule spec_assertK[OF U(5)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(10)]], hypsubst)
    apply (rule spec_assertK[OF U(10)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(7)]], hypsubst)
    apply (rule spec_assertK[OF U(11)])
    apply (rule spec_bindK[OF specc2_K[OF Kpub_finish0_parts(8)]], hypsubst)
    by (rule wfinish_set_K[OF i])
  have E: "1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+1)))))))))))) = (14::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

lemma wfinish_decode_K:
  assumes N: "N < max_snat LENGTH('l::len2)" "0<length q" "0<length Tl"
    and F: "\<And>i. i<N \<Longrightarrow> wfinish_decode_fit TYPE('l) (lab,q,Tl) (sb,sv,g,q!0,Tl!0) i"
  shows "wfinish_decode TYPE('l) N sb sv g lab q Tl \<le> SPECT
    (emb (\<lambda>r. r=(replicate N True,map (wfinish_decoded (lab,q,Tl) (sb,sv,g,q!0,Tl!0)) [0..<N]))
      (lift_acost ((19*N+4) *m Kpub_finish0)))"
proof -
  let ?K = Kpub_finish0
  let ?dat = "(lab,q,Tl)"
  let ?p = "(sb,sv,g,q!0,Tl!0)"
  let ?F = "wfinish_decoded ?dat ?p"
  let ?goal = "\<lambda>r. r=(replicate N True,map ?F [0..<N])"
  have A: "mop_array_new bool1_assn False N \<le> SPECT
      (emb (\<lambda>r. r=replicate N False) (lift_acost ((N+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kpub_finish0_parts(3)]])
  have L: "wfor TYPE('l) 0 N (wfinish_decode_at TYPE('l) lab q Tl (sb,sv,g)) (replicate N 0) \<le> SPECT
     (emb (\<lambda>r. r=map ?F [0..<N]) (lift_acost (((14+1)*N+1) *m ?K)))"
    by (rule wfinish_map_loop_K[OF N(1)]) (rule wfinish_decode_at_K[OF F], assumption, simp)
  have B: "wfor TYPE('l) 0 N (\<lambda>i mk. mop_array_upd mk i True) (replicate N False) \<le> SPECT
     (emb (\<lambda>r. r=map (\<lambda>_.True) [0..<N]) (lift_acost (((1+1)*N+1) *m ?K)))"
    by (rule wfinish_map_loop_K[OF N(1)]) (rule wfinish_set_K, simp)
  have E: "map (\<lambda>_.True) [0..<N] = replicate N True" by (rule nth_equalityI) simp_all
  have MB: "wfinish_marks TYPE('l) N \<le> SPECT (emb (\<lambda>r. r=replicate N True)
    (lift_acost (((N+1)+((1+1)*N+1)) *m ?K)))"
    unfolding wfinish_marks_def by (rule spec_bindK[OF A]) (simp only: B[unfolded E])
  have X: "wfinish_decode TYPE('l) N sb sv g lab q Tl \<le> SPECT
     (emb ?goal (lift_acost (((N+1)+(((14+1)*N+1)+(((N+1)+((1+1)*N+1))+0))) *m ?K)))"
    unfolding wfinish_decode_def prod.case
    apply (rule spec_bindK[OF wfinish_setup_K], hypsubst)
    apply (rule spec_bindK[OF L], hypsubst)
    apply (rule spec_bindK[OF MB], hypsubst)
    by (rule spec_retK, rule refl)
  have U: "(N+1)+(((14+1)*N+1)+(((N+1)+((1+1)*N+1))+0)) = 19*N+4"
    by presburger
  show ?thesis by (rule X[unfolded U])
qed


definition Kpub_finish :: "(char list,nat) acost" where
  "Kpub_finish = (5 *m Kpub_finish0) + Finish_W.Kd"

lemma wfR2_Kpub_finish: "wfR2 Kpub_finish"
  unfolding Kpub_finish_def Finish_W.Kd_def dloop_P_def dloop_R_def push_cost_def pop_cost_def relax_cost_def
    body_fix_def settle_fix_def for_it_cost_def for_exit_cost_def up_iter_cost_def down_iter_cost_def
    up_body_cost_def down_body_cost_def relax_fix_def swap_cost_def
  by (simp add: wfR2_costmult wfR2_Kpub_finish0)

lemma wfinish_K0: "5 *m Kpub_finish0 \<le> Kpub_finish"
  unfolding Kpub_finish_def by (rule acost_le_add_nat)

lemma wfinish_Kd: "Finish_W.Kd \<le> Kpub_finish"
  unfolding Kpub_finish_def by (rule acost_le_add_left)

lemma wfinish_power_simr:
  assumes F: "e<LENGTH('l::len2)" "2^e < max_snat LENGTH('l)"
  shows "simr (=) Kpub_finish (step 1 ((2::int)^e)) (wfinish_power TYPE('l) e)"
proof -
  have S: "simr (=) (5 *m Kpub_finish0) (step 1 ((2::int)^e)) (wfinish_power TYPE('l) e)"
    unfolding simr_def tick_simps costmult_assoc by (rule spec_moreK[OF wfinish_power_K[OF F]]) simp
  show ?thesis by (rule simr_mono[OF S wfinish_K0])
qed

lemma wfinish_scaled_simr:
  assumes M: "m < max_snat LENGTH('l::len2)" "m=length raw"
    and F: "\<And>z. z\<in>set raw \<Longrightarrow> a*z \<in> sints LENGTH('l)"
  shows "simr (=) Kpub_finish (step (2 * m+1) (map ((*) a) raw)) (wfinish_scaled TYPE('l) m raw a)"
proof -
  have S: "simr (=) (5 *m Kpub_finish0) (step (2 * m+1) (map ((*) a) raw)) (wfinish_scaled TYPE('l) m raw a)"
    unfolding simr_def tick_simps costmult_assoc
    by (rule spec_moreK[OF wfinish_scaled_K[OF M]]) (rule F, assumption, presburger)
  show ?thesis by (rule simr_mono[OF S wfinish_K0])
qed

definition wpub_finish_rel :: "nat \<Rightarrow> wpub_result \<Rightarrow> shortest_path_result \<Rightarrow> bool" where
  "wpub_finish_rel N r v \<longleftrightarrow> wpub_observe r = Some v \<and>
     (fst r=1 \<or> fst r=3) \<and> (fst r=3 \<longrightarrow> length (fst (snd r))=N \<and> length (snd (snd r))=N)"

lemma wpub_finish_rel_negative:
  "wpub_finish_rel N (1,a,b) Negative_Cycle"
  unfolding wpub_finish_rel_def wpub_observe_def by simp

lemma wpub_finish_rel_finite:
  "wpub_finish_rel N (3,replicate N True,map F [0..<N])
    (Distances (map (\<lambda>i. Some (F i)) [0..<N]))"
proof -
  have E: "wpub_project (replicate N True,map F [0..<N]) i = Some (F i)" if "i<N" for i
    using that by (simp add: wpub_project_def)
  have P: "map (wpub_project (replicate N True,map F [0..<N])) [0..<N] = map (\<lambda>i. Some (F i)) [0..<N]"
    by (rule map_cong[OF refl]) (simp add: E)
  show ?thesis unfolding wpub_finish_rel_def wpub_observe_def by (simp add: P)
qed

lemma wfinish_bind:
  assumes "simr (=) K p q" "simr R K (f (tval p)) (g (tval p))"
  shows "simr R K (tbind p f) (bindT q g)"
  by (rule simr_bind[OF assms(1)]) (simp only: assms(2))

definition tpub_finish :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list option \<Rightarrow> shortest_path_result tick" where
  "tpub_finish N st to raw Tl sb sv qo = (case qo of None \<Rightarrow> tret Negative_Cycle
  | Some q \<Rightarrow> do {
      a \<leftarrow> step 1 ((2::int)^sb);
      g \<leftarrow> step 1 ((2::int)^sv);
      sc \<leftarrow> step (2 * length raw+1) (map ((*) a) raw);
      s \<leftarrow> tdrun N st to sc q;
      step (20*N+1) (Distances (map
        (\<lambda>i. Some (Tl!i-Tl!0+g*(((fst s!i+q!i-q!0) div a-(Tl!i-Tl!0)) div g))) [0..<N])) })"

context band_scaling_ram
begin

lemma rcore_after_scale:
  "rcore Tl = tbind rresult (tpub_finish N (st True) (to True) raw Tl sb sv)"
  unfolding rcore_def tpub_finish_def ..

lemma tpub_rresult_positive: "1 \<le> ttime rresult"
  unfolding rresult_def by simp

end

definition wpub_finish_fit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wfinish_dims \<Rightarrow> wfinish_input \<Rightarrow> int list \<Rightarrow> bool" where
  "wpub_finish_fit TY M dims dat q \<longleftrightarrow> (case dims of (N,m,sb,sv) \<Rightarrow>
      case dat of (st,to,raw,Tl) \<Rightarrow>
      let a=(2::int)^sb; g=(2::int)^sv; sc=map ((*) a) raw; lab=fst (tval (tdrun N st to sc q))
      in m=length raw \<and> sb<LENGTH('l) \<and> sv<LENGTH('l) \<and>
         2^sb < max_snat LENGTH('l) \<and> 2^sv < max_snat LENGTH('l) \<and>
         wdpre TY M N st to sc q \<and> 0<length q \<and> 0<length Tl \<and>
         (\<forall>z\<in>set raw. a*z \<in> sints LENGTH('l)) \<and>
         (\<forall>i<N. wfinish_decode_fit TY (lab,q,Tl) (sb,sv,g,q!0,Tl!0) i))"

lemma wpub_core_finish_ok_simr:
  assumes F: "wpub_finish_fit TYPE('l::len2) M (N,m,sb,sv) (st,to,raw,Tl) q"
  shows "simr (wpub_finish_rel N) Kpub_finish (tpub_finish N st to raw Tl sb sv (Some q))
    (wpub_core_finish_ok TYPE('l) N m sb sv (st,to,raw,Tl) q)"
proof -
  let ?K = Kpub_finish
  let ?a = "(2::int)^sb"
  let ?g = "(2::int)^sv"
  let ?sc = "map ((*) ?a) raw"
  let ?d = "tdrun N st to ?sc q"
  let ?s = "tval ?d"
  let ?lab = "fst ?s"
  let ?seen = "fst (snd ?s)"
  let ?f = "wfinish_decoded (?lab,q,Tl) (sb,sv,?g,q!0,Tl!0)"
  let ?o = "(3,replicate N True,map ?f [0..<N])"
  let ?v = "Distances (map (\<lambda>i. Some (?f i)) [0..<N])"
  have U: "m=length raw" "sb<LENGTH('l)" "sv<LENGTH('l)"
       "2^sb < max_snat LENGTH('l)" "2^sv < max_snat LENGTH('l)"
       "wdpre TYPE('l) M N st to ?sc q" "0<length q" "0<length Tl"
       "\<And>z. z\<in>set raw \<Longrightarrow> ?a*z \<in> sints LENGTH('l)"
       "\<And>i. i<N \<Longrightarrow> wfinish_decode_fit TYPE('l) (?lab,q,Tl) (sb,sv,?g,q!0,Tl!0) i"
    using F unfolding wpub_finish_fit_def prod.case Let_def by auto
  have LEN: "length to = m" using wdpre_facts(1)[OF U(6)] U(1) unfolding nonnegative_csr_def csr_def by simp
  have M: "m < max_snat LENGTH('l)" using wdpre_facts(6)[OF U(6)] unfolding LEN .
  have N: "N < max_snat LENGTH('l)" and c: "3 < max_snat LENGTH('l)" using wdpre_facts(3)[OF U(6)] by presburger+
  have SC: "simr (=) ?K (step (2 * length raw+1) ?sc) (wfinish_scaled TYPE('l) m raw ?a)"
    unfolding U(1) by (rule wfinish_scaled_simr[OF M[unfolded U(1)] refl], rule U(9), assumption)
  note DD = simr_mono[OF tdrun_simr[OF U(6)] wfinish_Kd]
  have DE: "wfinish_decode TYPE('l) N sb sv ?g ?lab q Tl \<le> SPECT
      (emb (\<lambda>r. r=(replicate N True,map ?f [0..<N])) (lift_acost ((19*N+4) *m Kpub_finish0)))"
    by (rule wfinish_decode_K[OF N U(7,8)], rule U(10), assumption)
  have B0: "(doN { outc \<leftarrow> wfinish_decode TYPE('l) N sb sv ?g ?lab q Tl; RETURN (3,outc) }) \<le>
     SPECT (emb (\<lambda>r. r=?o) (lift_acost (((19*N+4)+0) *m Kpub_finish0)))"
    by (rule spec_bindK[OF DE], hypsubst, rule spec_retK, rule refl)
  have B: "(doN { outc \<leftarrow> wfinish_decode TYPE('l) N sb sv ?g ?lab q Tl; RETURN (3,outc) }) \<le>
     SPECT (emb (\<lambda>r. wpub_finish_rel N r ?v) (lift_acost (((19*N+4)+0) *m Kpub_finish0)))"
    by (rule spec_postK[OF B0], hypsubst, rule wpub_finish_rel_finite)
  have E: "simr (wpub_finish_rel N) (5 *m Kpub_finish0) (step (20*N+1) ?v)
     (doN { outc \<leftarrow> wfinish_decode TYPE('l) N sb sv ?g ?lab q Tl; RETURN (3,outc) })"
    unfolding simr_def tick_simps costmult_assoc
    by (rule spec_moreK[OF B]) presburger
  note EE = simr_mono[OF E wfinish_K0, unfolded wfinish_decoded_def prod.case Let_def scale_div_pow2_def]
  show ?thesis unfolding wpub_core_finish_ok_def tpub_finish_def prod.case option.case mop_free_def nres_bind_left_identity
    apply (simp only: c ASSERT_True nres_bind_left_identity)
    apply (rule wfinish_bind[OF wfinish_power_simr[OF U(2,4)]])
    apply (simp only: tick_simps)
    apply (rule wfinish_bind[OF wfinish_power_simr[OF U(3,5)]])
    apply (simp only: tick_simps)
    apply (rule wfinish_bind[OF SC])
    apply (simp only: tick_simps)
    apply (rule simr_bind[OF DD])
    by (simp only: case_prod_beta fst_conv snd_conv EE)
qed


lemma wfinish_K0_plain: "Kpub_finish0 \<le> Kpub_finish"
proof -
  have "Kpub_finish0 \<le> 5 *m Kpub_finish0" by (rule acost_le_scale) simp
  then show ?thesis by (rule acost_le_trans_nat[OF _ wfinish_K0])
qed

lemma wpub_core_finish_spec:
  assumes Q: "qo = (if ok then Some q else None)"
    and F: "ok \<Longrightarrow> wpub_finish_fit TYPE('l::len2) M (N,m,sb,sv) (st,to,raw,Tl) q"
  shows "wpub_core_finish TYPE('l) (N,m,sb,sv) (st,to,raw,Tl) ok q \<le> SPECT
    (emb (\<lambda>r. wpub_finish_rel N r (tval (tpub_finish N st to raw Tl sb sv qo)))
     (lift_acost ((ttime (tpub_finish N st to raw Tl sb sv qo)+3) *m Kpub_finish)))"
proof -
  let ?K = Kpub_finish
  let ?p = "tpub_finish N st to raw Tl sb sv qo"
  let ?R = "\<lambda>r. wpub_finish_rel N r (tval ?p)"
  let ?Y = "wpub_core_finish_ok TYPE('l) N m sb sv (st,to,raw,Tl) q"
  let ?X = "doN { marks \<leftarrow> mop_array_new bool1_assn False 0; lab \<leftarrow> wmsetup_labels TYPE('l) 0;
                  RETURN (1,marks,lab) }"
  have S: "MIf ok ?Y ?X \<le> SPECT (emb ?R (lift_acost (((ttime ?p+2)+1) *m ?K)))"
  proof (rule mif_K[OF _ _ acost_le_trans_nat[OF Kpub_finish0_parts(11) wfinish_K0_plain]])
    assume ok: "ok"
    have O: "qo = Some q" using ok Q by simp
    have Y: "?Y \<le> SPECT (emb ?R (lift_acost (ttime ?p *m ?K)))"
      unfolding O by (rule wpub_core_finish_ok_simr[OF F[OF ok], unfolded simr_def])
    show "?Y \<le> SPECT (emb ?R (lift_acost ((ttime ?p+2) *m ?K)))" by (rule spec_moreK[OF Y]) simp
  next
    assume ok: "\<not>ok"
    have O: "qo = None" using ok Q by simp
    have e: "0+1=(1::nat)" "1+(1+0)=(2::nat)" by simp_all
    have M: "mop_array_new bool1_assn False 0 \<le> SPECT (emb (\<lambda>r. r=[]) (lift_acost (1 *m Kpub_finish0)))"
      using spec_weaken[OF array_new_spec narray_new_K[OF Kpub_finish0_parts(3)], of bool1_assn False 0]
      by (simp only: replicate_0 e(1))
    have L: "wmsetup_labels TYPE('l) 0 \<le> SPECT (emb (\<lambda>r. r=[]) (lift_acost (1 *m Kpub_finish0)))"
      using wfinish_setup_K[of 0, where 'l='l] by (simp only: replicate_0 e(1))
    have X: "?X \<le> SPECT (emb ?R (lift_acost ((1+(1+0)) *m Kpub_finish0)))"
      apply (rule spec_bindK[OF M], hypsubst)
      apply (rule spec_bindK[OF L], hypsubst)
      unfolding O tpub_finish_def option.case tick_simps
      by (rule spec_retK, rule wpub_finish_rel_negative)
    show "?X \<le> SPECT (emb ?R (lift_acost ((ttime ?p+2) *m ?K)))"
      unfolding O tpub_finish_def option.case tick_simps add_0
      by (rule spec_weaken[OF X[unfolded e(2) O tpub_finish_def option.case tick_simps]
            costmult_mono_right[OF wfinish_K0_plain]])
  qed
  have E: "(ttime ?p+2)+1 = ttime ?p+3" by simp
  show ?thesis unfolding wpub_core_finish_def prod.case mop_free_def nres_bind_left_identity f_nres_bind_right_identity
    by (rule S[unfolded E])
qed

lemmas wpub_core_finish_ok_llvm =
  llvm_costed_refinement[OF wpub_core_finish_ok_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_core_finish_ok_simr[unfolded simr_def]]

lemmas wpub_core_finish_llvm =
  llvm_costed_refinement[OF wpub_core_finish_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_core_finish_spec]


definition wpub_scale_opt_rel :: "(bool \<times> int list) \<Rightarrow> int list option \<Rightarrow> bool" where
  "wpub_scale_opt_rel x qo \<longleftrightarrow> qo = (if fst x then Some (snd x) else None)"

lemma wpub_finish_after_scale_simr:
  assumes S: "simr wpub_scale_opt_rel Kscale p m"
    and P: "1 \<le> ttime p"
    and F: "\<And>q. tval p=Some q \<Longrightarrow> wpub_finish_fit TYPE('l::len2) M (N,mc,sb,sv) (st,to,raw,Tl) q"
  shows "simr (wpub_finish_rel N) (4 *m (Kscale+Kpub_finish)) (tbind p (tpub_finish N st to raw Tl sb sv))
    (doN { (ok,q) \<leftarrow> m; wpub_core_finish TYPE('l) (N,mc,sb,sv) (st,to,raw,Tl) ok q })"
proof -
  let ?K = "Kscale+Kpub_finish"
  let ?G = "tpub_finish N st to raw Tl sb sv"
  let ?B = "\<lambda>x. tbind (step 3 ()) (\<lambda>_. ?G x)"
  let ?A = "doN { (ok,q) \<leftarrow> m; wpub_core_finish TYPE('l) (N,mc,sb,sv) (st,to,raw,Tl) ok q }"
  have K: "Kpub_finish \<le> ?K" by (rule acost_le_add_left)
  have C: "simr (wpub_finish_rel N) ?K (tbind p ?B) ?A"
  proof (rule simr_bind[OF simr_mono[OF S acost_le_add_nat]])
    fix x assume X: "wpub_scale_opt_rel x (tval p)"
    obtain ok q where X0: "x=(ok,q)" by (cases x)
    have Q: "tval p = (if ok then Some q else None)" using X unfolding X0 wpub_scale_opt_rel_def by simp
    have V: "ok \<Longrightarrow> wpub_finish_fit TYPE('l) M (N,mc,sb,sv) (st,to,raw,Tl) q"
      by (rule F) (simp only: Q if_True)
    have E: "ttime (?G (tval p))+3 = 3+ttime (?G (tval p))" by (rule add.commute)
    show "simr (wpub_finish_rel N) ?K (?B (tval p))
      (case x of (ok,q) \<Rightarrow> wpub_core_finish TYPE('l) (N,mc,sb,sv) (st,to,raw,Tl) ok q)"
      unfolding X0 prod.case simr_def tick_simps
      by (rule spec_weaken[OF wpub_core_finish_spec[OF Q V, unfolded E] costmult_mono_right[OF K]])
  qed
  have V: "tval (tbind p ?B) = tval (tbind p ?G)" by simp
  have r: "1\<le>t \<Longrightarrow> t+(3+u) \<le> (t+u)*4" for t u :: nat by presburger
  have T: "ttime (tbind p ?B) \<le> ttime (tbind p ?G)*4"
    unfolding tick_simps by (rule r[OF P])
  show ?thesis unfolding simr_def costmult_assoc
    by (rule spec_moreK[OF C[unfolded simr_def V] T])
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_core_finish_ok_llvm wpub_core_finish_llvm
        wpub_finish_after_scale_simr wfR2_Kpub_finish band_scaling_ram.rcore_after_scale})
    then writeln "Public core finishing and post-scale composition are oracle-free"
    else error "Oracle dependency in core finishing";
\<close>



(* Source: FrontWork/Public_Entry_Model.thy *)
section \<open>The exact counted stages and public word bounds\<close>



definition tpub_entry_valid :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> shortest_path_result option tick" where
  "tpub_entry_valid n A s = do {
     (ns,mk,adj) \<leftarrow> tpub_prepare n A s;
     (cid,cs) \<leftarrow> tpub_condense n ns adj;
     r \<leftarrow> rcore_answer (fst cs) (length ns);
     trestore n mk cid r }"

definition tpub_entry :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> shortest_path_result option tick" where
  "tpub_entry n A s = do {
     ok \<leftarrow> tinput n A s;
     if ok then tpub_entry_valid n A s else tret None }"

lemma tpub_entry_exact:
  "tval (tpub_entry n A s) = tval (rpublic n A s)"
  "ttime (tpub_entry n A s) = ttime (rpublic n A s)"
  unfolding tpub_entry_def tpub_entry_valid_def rpublic_flat
    tpub_prepare_def tpub_buckets_def tpub_condense_def
  by (cases "tval (tinput n A s)"; simp only: tick_simps prod.case fst_conv snd_conv add.assoc add_0 if_True if_False)+

lemma tpub_entry_valid_exact:
  assumes P: "tval (tpub_prepare n A s) = (ns,mk,adj)"
    and D: "tval (tpub_condense n ns adj) = (cid,cs)"
    and R: "tval (rcore_answer (fst cs) (length ns)) = r"
  shows "tval (tpub_entry_valid n A s) = tval (trestore n mk cid r)"
    "ttime (tpub_entry_valid n A s) =
       ttime (tpub_prepare n A s) + (ttime (tpub_condense n ns adj) +
         (ttime (rcore_answer (fst cs) (length ns)) + ttime (trestore n mk cid r)))"
  unfolding tpub_entry_valid_def by (simp_all only: tick_simps P D R prod.case)

lemma tpub_entry_dfs_charge: "n+1 \<le> ttime (tpub_prepare n A s)"
  unfolding tpub_prepare_def tpub_buckets_def tbucket_def tick_simps by simp

lemma tpub_entry_valid_dfs_charge: "n+1 \<le> ttime (tpub_entry_valid n A s)"
proof -
  obtain ns mk adj where p: "tval (tpub_prepare n A s) = (ns,mk,adj)" by (cases "tval (tpub_prepare n A s)") auto
  obtain cid cs where c: "tval (tpub_condense n ns adj) = (cid,cs)" by (cases "tval (tpub_condense n ns adj)") auto
  show ?thesis unfolding tpub_entry_valid_exact(2)[OF p c refl]
    by (rule order_trans[OF tpub_entry_dfs_charge[of n A s]]) simp
qed

lemma tpub_entry_word_fit:
  assumes W: "2 ^ 62 * (n + length A + mag A + 2) ^ 4 < max_snat LENGTH('l::len2)"
  shows "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l)"
    "n < max_snat LENGTH('l)" "length A < max_snat LENGTH('l)" "3 < max_snat LENGTH('l)"
    "tmag (rpublic n A s) < max_snat LENGTH('l)"
proof -
  let ?x = "n + length A + mag A + 2"
  have x: "1 \<le> ?x" by simp
  have a: "?x^1 \<le> ?x^4" by (rule power_increasing[OF _ x]) simp
  have b: "?x \<le> ?x^4" using a by simp
  have S: "4 * ?x \<le> 2 ^ 62 * ?x ^ 4" by (rule mult_le_mono[OF _ b]) simp_all
  have T: "4 * ?x < max_snat LENGTH('l)" by (rule le_less_trans[OF S W])
  show "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l)" using T by presburger
  show "n < max_snat LENGTH('l)" using T by presburger
  show "length A < max_snat LENGTH('l)" using T by presburger
  show "3 < max_snat LENGTH('l)" using T by presburger
  show "tmag (rpublic n A s) < max_snat LENGTH('l)"
    by (rule le_less_trans[OF rpublic_word_ram(4) W])
qed

text \<open>The discriminator is part of the result representation.
  On a distance result both arrays cover every vertex; labels with
  a false flag need not be read. Non-distance payloads are opaque.\<close>

definition wpub_result_layout :: "nat \<Rightarrow> wpub_result \<Rightarrow> bool" where
  "wpub_result_layout n x \<longleftrightarrow>
     fst x \<le> 3 \<and> (fst x = 3 \<longrightarrow> length (fst (snd x)) = n \<and> length (snd (snd x)) = n)"

definition wpub_entry_rel :: "nat \<Rightarrow> wpub_result \<Rightarrow> shortest_path_result option \<Rightarrow> bool" where
  "wpub_entry_rel n x y \<longleftrightarrow> wpub_result_layout n x \<and> wpub_observe x = y"

definition wpub_core_rel :: "nat \<Rightarrow> wpub_result \<Rightarrow> shortest_path_result \<Rightarrow> bool" where
  "wpub_core_rel n x y \<longleftrightarrow> wpub_entry_rel n x (Some y)"

fun wpub_result_tag :: "shortest_path_result option \<Rightarrow> nat" where
  "wpub_result_tag None = 0"
| "wpub_result_tag (Some Negative_Cycle) = 1"
| "wpub_result_tag (Some Overflow) = 2"
| "wpub_result_tag (Some (Distances ds)) = 3"

lemma wpub_entry_rel_tag:
  assumes "wpub_entry_rel n x y"
  shows "fst x = wpub_result_tag y"
proof -
  obtain d a b where X: "x = (d,a,b)" by (cases x) (auto split: prod.splits)
  have d: "d \<le> 3" using assms unfolding X wpub_entry_rel_def wpub_result_layout_def by simp
  have D: "d=0 \<or> d=1 \<or> d=2 \<or> d=3" using d by arith
  show ?thesis using assms D unfolding X wpub_entry_rel_def wpub_observe_def prod.case by auto
qed

lemma wpub_core_rel_shape:
  assumes "wpub_core_rel n x r"
  shows "wpub_observe x = Some r" "fst x \<in> {1,2,3}"
    "fst x = 3 \<Longrightarrow> length (fst (snd x)) = n"
    "fst x = 3 \<Longrightarrow> length (snd (snd x)) = n"
proof -
  have R: "wpub_entry_rel n x (Some r)" using assms unfolding wpub_core_rel_def .
  have "fst x = wpub_result_tag (Some r)" by (rule wpub_entry_rel_tag[OF R])
  then show "fst x \<in> {1,2,3}" by (cases r) simp_all
  show "wpub_observe x = Some r"
    "fst x = 3 \<Longrightarrow> length (fst (snd x)) = n"
    "fst x = 3 \<Longrightarrow> length (snd (snd x)) = n"
    using R unfolding wpub_entry_rel_def wpub_result_layout_def by auto
qed



(* Source: CoreWork/Public_Core_Run_Machine.thy *)


type_synonym wcore_scale_fixed = "nat \<times> nat \<times> nat \<times> nat \<times> int \<times> (nat \<times> nat \<times> nat \<times> nat)"
type_synonym wcore_scale_sources = "int list \<times> nat list \<times> nat list"
type_synonym wcore_scale_graph = "wcr_out \<times> wcr_out \<times> wcr_out"
type_synonym wcore_scale_out = "bool \<times> wcr_out \<times> wcr_out \<times> wcr_out \<times> int list"
type_synonym wpub_scale_cb = "wcore_scale_fixed \<Rightarrow> wcore_scale_sources \<Rightarrow> int list \<Rightarrow> wcore_scale_graph \<Rightarrow> (wcore_scale_out,ecost) nrest"

abbreviation "wcore_scale_fixed_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY
  \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a sint_assn' TY \<times>\<^sub>a wfinish_dims_assn TY"
abbreviation "wcore_scale_sources_assn TY \<equiv> mlab_assn TY \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a mnat_assn TY"
abbreviation "wcore_scale_graph_assn TY \<equiv> wcr_out_assn TY \<times>\<^sub>a wcr_out_assn TY \<times>\<^sub>a wcr_out_assn TY"
abbreviation "wcore_scale_out_assn TY \<equiv> bool1_assn \<times>\<^sub>a wcr_out_assn TY \<times>\<^sub>a wcr_out_assn TY
  \<times>\<^sub>a wcr_out_assn TY \<times>\<^sub>a mlab_assn TY"

definition wcore_run_cap :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (int,ecost) nrest" where
  "wcore_run_cap TY N = doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> 4*N < max_snat LENGTH('l));
     cap0 \<leftarrow> SPECc2 ''mul'' (*) (4::nat) N;
     cap \<leftarrow> wcore_add TY cap0 4;
     Radix_W.wint cap }"

definition wcore_free_sources :: "'l::len2 itself \<Rightarrow> wcore_scale_sources \<Rightarrow> (unit,ecost) nrest" where
  "wcore_free_sources TY dat = (case dat of (wl,ef,et) \<Rightarrow> doN { mop_free wl; mop_free ef; mop_free et })"

definition wcore_free_fin :: "'l::len2 itself \<Rightarrow> wfinish_input \<Rightarrow> (unit,ecost) nrest" where
  "wcore_free_fin TY dat = (case dat of (st,to,raw,Tl) \<Rightarrow> doN { mop_free st; mop_free to; mop_free raw; mop_free Tl })"

definition wcore_free_triple :: "'l::len2 itself \<Rightarrow> wcr_out \<Rightarrow> (unit,ecost) nrest" where
  "wcore_free_triple TY dat = (case dat of (x,y,z) \<Rightarrow> doN { mop_free x; mop_free y; mop_free z })"

definition wpub_after_init :: "'l::len2 itself \<Rightarrow> wpub_scale_cb \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
  wcore_init_out \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_after_init TY scale N m data =
    (case data of ((ef,et,wl,fw,bw,raw),(W,kw,ch,sb,J,r,lt,T),(ms,v,bt,L,b)) \<Rightarrow> doN {
      cap \<leftarrow> wcore_run_cap TY N;
      sources \<leftarrow> RETURN (wl,ef,et);
      (ok,(fs,fd,fi),bw',tbl',q) \<leftarrow> scale (sb,m,r,J,cap,(r,L,b,N)) sources raw (fw,bw,(lt,ms,bt));
      wcore_free_sources TY sources;
      wcore_free_triple TY bw';
      wcore_free_triple TY tbl';
      mop_free fi;
      dat \<leftarrow> RETURN (fs,fd,raw,T);
      out \<leftarrow> wpub_core_finish TY (N,m,sb,ch) dat ok q;
      wcore_free_fin TY dat;
      RETURN out })"

definition wpub_core_run :: "'l::len2 itself \<Rightarrow> wpub_scale_cb \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
  \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_core_run TY scale N m cs = doN {
     data \<leftarrow> wpub_core_init TY N m cs;
     wpub_after_init TY scale N m data }"

sepref_register "wcore_run_cap TYPE('l::len2)" "wcore_free_sources TYPE('l::len2)"
  "wcore_free_fin TYPE('l::len2)" "wcore_free_triple TYPE('l::len2)"

sepref_def wcore_run_cap_impl is "PR_CONST (wcore_run_cap TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wcore_run_cap_def
  apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wcore_free_sources_impl is "PR_CONST (wcore_free_sources TYPE('l::len2))"
  :: "(wcore_scale_sources_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wcore_free_sources_def by sepref

sepref_def wcore_free_fin_impl is "PR_CONST (wcore_free_fin TYPE('l::len2))"
  :: "(wfinish_input_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wcore_free_fin_def by sepref

sepref_def wcore_free_triple_impl is "PR_CONST (wcore_free_triple TYPE('l::len2))"
  :: "(wcr_out_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wcore_free_triple_def by sepref

context
  fixes scale :: wpub_scale_cb and scale_impl
  assumes scale_rule [sepref_fr_rules]:
    "(uncurry3 scale_impl, uncurry3 (PR_CONST scale)) \<in>
      (wcore_scale_fixed_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wcore_scale_sources_assn TYPE('l))\<^sup>k
          *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (wcore_scale_graph_assn TYPE('l))\<^sup>d
          \<rightarrow>\<^sub>a wcore_scale_out_assn TYPE('l)"
begin

sepref_register "PR_CONST scale" "wpub_after_init TYPE('l::len2) scale" "wpub_core_run TYPE('l::len2) scale"

sepref_def wpub_after_init_impl is "uncurry2 (PR_CONST (wpub_after_init TYPE('l::len2) scale))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
     (wcore_init_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_after_init_def
  apply (subst PR_CONST_def[of scale,symmetric])
  by sepref

sepref_def wpub_core_run_impl is "uncurry2 (PR_CONST (wpub_core_run TYPE('l::len2) scale))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
     (medge_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding PR_CONST_def wpub_core_run_def by sepref

end



(* Source: ScaleNative/Scale_Edges.thy *)


type_synonym wscale_inputs = "int list \<times> nat list \<times> nat list \<times> int list"
type_synonym wscale_params = "int \<times> nat \<times> int"
abbreviation "wscale_inputs_assn l \<equiv> mlab_assn l \<times>\<^sub>a mnat_assn l \<times>\<^sub>a mnat_assn l \<times>\<^sub>a mlab_assn l"
abbreviation "wscale_params_assn l \<equiv> sint_assn' l \<times>\<^sub>a snat_assn' l \<times>\<^sub>a sint_assn' l"

definition wscale_cost_at ::
  "'l::len2 itself \<Rightarrow> wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> (int,ecost) nrest" where
  "wscale_cost_at TY dat p i = (case dat of (wl,ef,et,q) \<Rightarrow> case p of (a,j,cap) \<Rightarrow> doN {
    ASSERT ((2::int) \<in> sints LENGTH('l));
    w \<leftarrow> mop_array_nth wl i;
    ASSERT (w*a \<in> sints LENGTH('l));
    wa \<leftarrow> SPECc2 ''mul'' (*) w a;
    ASSERT (j < LENGTH('l));
    wj \<leftarrow> SPECc2 ''ashr'' scale_div_pow2 wa j;
    ASSERT (wj+2 \<in> sints LENGTH('l));
    z \<leftarrow> SPECc2 ''add'' (+) wj (2::int);
    u \<leftarrow> mop_array_nth ef i;
    v \<leftarrow> mop_array_nth et i;
    qu \<leftarrow> mop_array_nth q u;
    qv \<leftarrow> mop_array_nth q v;
    ASSERT (2*qu \<in> sints LENGTH('l) \<and> 2*qv \<in> sints LENGTH('l));
    qu2 \<leftarrow> SPECc2 ''mul'' (*) (2::int) qu;
    qv2 \<leftarrow> SPECc2 ''mul'' (*) (2::int) qv;
    ASSERT (z+qu2 \<in> sints LENGTH('l));
    y \<leftarrow> SPECc2 ''add'' (+) z qu2;
    ASSERT (y-qv2 \<in> sints LENGTH('l));
    x \<leftarrow> SPECc2 ''sub'' (-) y qv2;
    small \<leftarrow> SPECc2 ''icmp_slt'' (<) x cap;
    MIf small (RETURN x) (RETURN cap) })"

definition wscale_cost_write ::
  "'l::len2 itself \<Rightarrow> wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wscale_cost_write TY dat p i a = doN {
     x \<leftarrow> wscale_cost_at TY dat p i; mop_array_upd a i x }"

definition wscale_costs ::
  "'l::len2 itself \<Rightarrow> wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> (int list,ecost) nrest" where
  "wscale_costs TY dat p m = doN {
    a \<leftarrow> mop_array_new (sint_assn' TY) (0::int) m;
    wfor TY 0 m (wscale_cost_write TY dat p) a }"

sepref_register "wscale_cost_at TYPE('l::len2)" "wscale_cost_write TYPE('l::len2)" "wscale_costs TYPE('l::len2)"

sepref_def wscale_cost_at_impl is "uncurry2 (PR_CONST (wscale_cost_at TYPE('l::len2)))"
  :: "(wscale_inputs_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wscale_cost_at_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wscale_cost_write_impl is "uncurry3 (PR_CONST (wscale_cost_write TYPE('l::len2)))"
  :: "(wscale_inputs_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_cost_write_def
  by sepref

sepref_def wscale_costs_impl is "uncurry2 (PR_CONST (wscale_costs TYPE('l::len2)))"
  :: "(wscale_inputs_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_costs_def wfor_def
  apply (rewrite at "mop_array_new _ (\<hole>) _" fold_sint(1))
  apply (annot_snat_const "TYPE('l)")
  by sepref



(* Source: ScaleNative/Scale_Edge_Spec.thy *)


definition wscale_cap_value ::
  "wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> int" where
  "wscale_cap_value dat p i = (case dat of (wl,ef,et,q) \<Rightarrow> case p of (a,j,cap) \<Rightarrow>
    min cap (scale_div_pow2 (wl ! i * a) j + 2 + 2 * q ! (ef ! i) - 2 * q ! (et ! i)))"

definition wscale_cost_fit ::
  "nat \<Rightarrow> wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> bool" where
  "wscale_cost_fit l dat p i \<longleftrightarrow>
    (case dat of (wl,ef,et,q) \<Rightarrow> case p of (a,j,cap) \<Rightarrow>
      let u = ef ! i; v = et ! i; w = wl ! i * a;
          b = scale_div_pow2 w j + 2; qu = 2 * q ! u; qv = 2 * q ! v
      in i < length wl \<and> i < length ef \<and> i < length et
        \<and> u < length q \<and> v < length q \<and> j < l \<and> (2::int) \<in> sints l
        \<and> w \<in> sints l \<and> b \<in> sints l \<and> qu \<in> sints l \<and> qv \<in> sints l
        \<and> b+qu \<in> sints l \<and> b+qu-qv \<in> sints l)"

definition Kscale_edge :: "(char list, nat) acost" where
  "Kscale_edge = mop_array_nth_cost + (mop_array_upd_cost + (cost ''mul'' 1 +
     (cost ''ashr'' 1 + (cost ''add'' 1 + (cost ''sub'' 1 + (cost ''icmp_slt'' 1
       + (cost ''if'' 1 + (cost'_narray_new 1 + (for_it_cost + for_exit_cost)))))))))"

lemma Kscale_edge_parts:
  "mop_array_nth_cost \<le> Kscale_edge"
  "mop_array_upd_cost \<le> Kscale_edge"
  "cost ''mul'' 1 \<le> Kscale_edge"
  "cost ''ashr'' 1 \<le> Kscale_edge"
  "cost ''add'' 1 \<le> Kscale_edge"
  "cost ''sub'' 1 \<le> Kscale_edge"
  "cost ''icmp_slt'' 1 \<le> Kscale_edge"
  "cost ''if'' 1 \<le> Kscale_edge"
  "cost'_narray_new 1 \<le> Kscale_edge"
  "for_it_cost \<le> Kscale_edge"
  "for_exit_cost \<le> Kscale_edge"
  unfolding Kscale_edge_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_edge: "wfR2 Kscale_edge"
  unfolding Kscale_edge_def for_it_cost_def for_exit_cost_def by simp

lemma wscale_cost_at_spec:
  assumes f: "wscale_cost_fit LENGTH('l::len2) dat p i"
  shows "wscale_cost_at TYPE('l) dat p i \<le> SPECT
    (emb (\<lambda>r. r = wscale_cap_value dat p i) (lift_acost (14 *m Kscale_edge)))"
proof -
  obtain wl ef et q a j cap where D: "dat = (wl,ef,et,q)" "p = (a,j,cap)"
    by (cases dat; cases p) auto
  let ?K = Kscale_edge
  let ?w = "wl ! i * a"
  let ?b = "scale_div_pow2 ?w j + 2"
  let ?u = "ef ! i"
  let ?v = "et ! i"
  let ?s = "?b + 2 * q ! ?u"
  let ?x = "?s - 2 * q ! ?v"
  have F: "i < length wl" "i < length ef" "i < length et" "?u < length q" "?v < length q"
    "j < LENGTH('l)" "?w \<in> sints LENGTH('l)" "?b \<in> sints LENGTH('l)"
    "2 * q ! ?u \<in> sints LENGTH('l) \<and> 2 * q ! ?v \<in> sints LENGTH('l)"
    "?s \<in> sints LENGTH('l)" "?x \<in> sints LENGTH('l)" "(2::int) \<in> sints LENGTH('l)"
    using f unfolding D wscale_cost_fit_def prod.case Let_def by blast+
  have M: "MIf (?x < cap) (RETURNT ?x) (RETURNT cap) \<le> SPECT
    (emb (\<lambda>r. r = min cap ?x) (lift_acost ((0+1) *m ?K)))"
    by (rule mif_K[OF _ _ Kscale_edge_parts(8)]; rule spec_retK; simp)
  have E: "(14::nat) = (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(0+1))))))))))))))"
    by presburger
  show ?thesis
    unfolding D wscale_cost_at_def wscale_cap_value_def prod.case
    apply (subst E, rule spec_assertK[OF F(12)])
    apply (rule spec_bindK[OF nth_K[OF F(1) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF F(7)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(3)]], hypsubst)
    apply (rule spec_assertK[OF F(6)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(4)]], hypsubst)
    apply (rule spec_assertK[OF F(8)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(5)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF F(2) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF F(3) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF F(4) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF F(5) Kscale_edge_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF F(9)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(3)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(3)]], hypsubst)
    apply (rule spec_assertK[OF F(10)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(5)]], hypsubst)
    apply (rule spec_assertK[OF F(11)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(6)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_edge_parts(7)]], hypsubst)
    by (rule M)
qed

lemma wscale_cost_write_spec:
  assumes F: "wscale_cost_fit LENGTH('l::len2) dat p i" and i: "i < length xs"
  shows "wscale_cost_write TYPE('l) dat p i xs \<le> SPECT
    (emb (\<lambda>r. r = xs[i:=wscale_cap_value dat p i]) (lift_acost (15 *m Kscale_edge)))"
proof -
  have E: "15 = (14 + 1::nat)" by presburger
  show ?thesis
    unfolding wscale_cost_write_def E
    by (rule spec_bindK[OF wscale_cost_at_spec[OF F]], hypsubst,
        rule spec_oneK[OF array_upd_spec[OF i] Kscale_edge_parts(2)])
qed

lemma wscale_costs_simr:
  assumes M: "m < max_snat LENGTH('l::len2)"
    and F: "\<And>i. i < m \<Longrightarrow> wscale_cost_fit LENGTH('l) dat p i"
  shows "simr (=) (2 *m Kscale_edge)
     (step (12 * m + 1) (map (wscale_cap_value dat p) [0..<m]))
     (wscale_costs TYPE('l) dat p m)"
proof -
  let ?K = Kscale_edge
  let ?c = "wscale_cap_value dat p"
  let ?I = "\<lambda>i xs. xs = map ?c [0..<i] @ replicate (m-i) (0::int)"
  let ?A = "replicate m (0::int)"
  have L: "wfor TYPE('l) 0 m (wscale_cost_write TYPE('l) dat p) ?A \<le> SPECT
       (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 16::nat) [0..<m]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le M, where I="?I" and C="\<lambda>_. 15 *m ?K"])
    show "?I 0 ?A" by simp
    show "wfR2 (15 *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kscale_edge])
    show "for_exit_cost \<le> ?K" by (rule Kscale_edge_parts(11))
    have "15 *m ?K + for_it_cost \<le> 15 *m ?K + 1 *m ?K"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kscale_edge_parts(10))
    then show "15 *m ?K + for_it_cost \<le> 16 *m ?K" unfolding costmult_add_left[symmetric] by simp
    fix i xs assume z: "0 \<le> i" "i < m" "?I i xs"
    have I: "i < length xs" using z by simp
    have D: "m-i = Suc (m-Suc i)" using z(2) by presburger
    have U: "?I (Suc i) (xs[i:=?c i])"
      unfolding z(3) D replicate_Suc
      by (simp add: upt_Suc_append list_update_append)
    show "wscale_cost_write TYPE('l) dat p i xs \<le> SPECT (emb (?I (Suc i)) (lift_acost (15 *m ?K)))"
      by (rule spec_postK[OF wscale_cost_write_spec[OF F[OF z(2)] I]]) (hypsubst, rule U)
  qed
  have B: "mop_array_new (sint_assn' TYPE('l)) 0 m \<le> SPECT
      (emb (\<lambda>r. r=?A) (lift_acost ((m+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kscale_edge_parts(9)]])
  have X: "wscale_costs TYPE('l) dat p m \<le> SPECT
      (emb (\<lambda>r. r=map ?c [0..<m]) (lift_acost (((m+1)+(16 * m+1)) *m ?K)))"
    unfolding wscale_costs_def apply (rule spec_bindK[OF B], hypsubst)
    using L by (simp add: sum_list_triv mult.commute)
  show ?thesis unfolding simr_def tick_simps costmult_assoc
    by (rule spec_moreK[OF X]) presburger
qed

lemmas wscale_cost_at_llvm =
  llvm_costed_refinement[OF wscale_cost_at_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_cost_at_spec]

lemmas wscale_costs_llvm =
  llvm_costed_refinement[OF wscale_costs_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_costs_simr[unfolded simr_def]]

lemma wfR2_wscale_costs: "wfR2 (2 *m Kscale_edge)"
  by (rule wfR2_costmult[OF wfR2_Kscale_edge])

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wscale_cost_at_spec wscale_cost_at_llvm wscale_costs_simr wscale_costs_llvm})
  then writeln "Scaled and capped edge weights refine LLVM with time, oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: ScaleNative/Scale_Price.thy *)


text \<open>The potential update is in place. Only positions in the
  completed prefix have been changed when visiting the next vertex.\<close>

definition wscale_price_at ::
  "'l::len2 itself \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wscale_price_at TY ys i q = doN {
     ASSERT ((2::int) \<in> sints LENGTH('l));
     x \<leftarrow> mop_array_nth q i;
     h \<leftarrow> mop_array_nth ys i;
     ASSERT (2*x \<in> sints LENGTH('l));
     t \<leftarrow> SPECc2 ''mul'' (*) (2::int) x;
     ASSERT (t+h \<in> sints LENGTH('l));
     v \<leftarrow> SPECc2 ''add'' (+) t h;
     mop_array_upd q i v }"

definition wscale_price ::
  "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> (int list,ecost) nrest" where
  "wscale_price TY n ys q = wfor TY 0 n (wscale_price_at TY ys) q"

sepref_register "wscale_price_at TYPE('l::len2)" "wscale_price TYPE('l::len2)"

sepref_def wscale_price_at_impl is "uncurry2 (PR_CONST (wscale_price_at TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_price_at_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wscale_price_impl is "uncurry2 (PR_CONST (wscale_price TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
       *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_price_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kscale_price :: "(char list,nat) acost" where
  "Kscale_price = mop_array_nth_cost + (mop_array_upd_cost +
    (cost ''mul'' 1 + (cost ''add'' 1 + (for_it_cost + for_exit_cost))))"

lemma Kscale_price_parts:
  "mop_array_nth_cost \<le> Kscale_price" "mop_array_upd_cost \<le> Kscale_price"
  "cost ''mul'' 1 \<le> Kscale_price" "cost ''add'' 1 \<le> Kscale_price"
  "for_it_cost \<le> Kscale_price" "for_exit_cost \<le> Kscale_price"
  unfolding Kscale_price_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_price: "wfR2 Kscale_price"
  unfolding Kscale_price_def for_it_cost_def for_exit_cost_def by simp

lemma wscale_price_at_spec:
  assumes J: "i < length q" "i < length ys"
    and F: "(2::int) \<in> sints LENGTH('l::len2)" "2 * q ! i \<in> sints LENGTH('l)"
      "2 * q ! i + ys ! i \<in> sints LENGTH('l)"
  shows "wscale_price_at TYPE('l) ys i q \<le> SPECT
    (emb (\<lambda>r. r = q[i:=2 * q ! i + ys ! i]) (lift_acost (5 *m Kscale_price)))"
proof -
  have E: "(5::nat) = (1+(1+(1+(1+1))))" by presburger
  show ?thesis unfolding wscale_price_at_def E
    apply (rule spec_assertK[OF F(1)])
    apply (rule spec_bindK[OF nth_K[OF J(1) Kscale_price_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF J(2) Kscale_price_parts(1)]], hypsubst)
    apply (rule spec_assertK[OF F(2)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_price_parts(3)]], hypsubst)
    apply (rule spec_assertK[OF F(3)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_price_parts(4)]], hypsubst)
    by (rule spec_oneK[OF array_upd_spec[OF J(1)] Kscale_price_parts(2)])
qed

lemma wscale_price_simr:
  assumes N: "n < max_snat LENGTH('l::len2)" and len: "length q = n" "length ys = n"
    and two: "(2::int) \<in> sints LENGTH('l)"
    and F: "\<And>i. i < n \<Longrightarrow> 2 * q ! i \<in> sints LENGTH('l)"
      "\<And>i. i < n \<Longrightarrow> 2 * q ! i + ys ! i \<in> sints LENGTH('l)"
  shows "simr (=) (2 *m Kscale_price)
    (step (3 * n + 1) (map (\<lambda>i. 2 * q ! i + ys ! i) [0..<n]))
    (wscale_price TYPE('l) n ys q)"
proof -
  let ?K = Kscale_price
  let ?f = "\<lambda>i. 2 * q ! i + ys ! i"
  let ?I = "\<lambda>i xs. xs = map ?f [0..<i] @ drop i q"
  have L: "wfor TYPE('l) 0 n (wscale_price_at TYPE('l) ys) q \<le> SPECT
      (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 6::nat) [0..<n])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le N, where I="?I" and C="\<lambda>_. 5 *m ?K"])
    show "?I 0 q" by simp
    show "wfR2 (5 *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kscale_price])
    show "for_exit_cost \<le> ?K" by (rule Kscale_price_parts(6))
    have "5 *m ?K + for_it_cost \<le> 5 *m ?K + 1 *m ?K"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kscale_price_parts(5))
    then show "5 *m ?K + for_it_cost \<le> 6 *m ?K" unfolding costmult_add_left[symmetric] by simp
    fix i xs assume z: "0 \<le> i" "i < n" "?I i xs"
    have x: "i < length xs" using z len by simp
    have y: "i < length ys" using z(2) len(2) by simp
    have Q: "drop i q = q ! i # drop (Suc i) q"
      by (rule Cons_nth_drop_Suc[symmetric]) (use len(1) z(2) in simp)
    have nth: "xs ! i = q ! i" unfolding z(3) by (simp add: nth_append Q)
    have U: "?I (Suc i) (xs[i:=?f i])"
      unfolding z(3) by (subst Q) (simp add: list_update_append upt_Suc_append)
    show "wscale_price_at TYPE('l) ys i xs \<le> SPECT
      (emb (?I (Suc i)) (lift_acost (5 *m ?K)))"
      by (rule spec_postK[OF wscale_price_at_spec[OF x y two F(1)[OF z(2), folded nth] F(2)[OF z(2), folded nth]]])
         (simp only: nth, hypsubst, rule U)
  qed
  have X: "wscale_price TYPE('l) n ys q \<le>
      SPECT (emb (\<lambda>r. r = map ?f [0..<n]) (lift_acost ((6 * n + 1) *m ?K)))"
    unfolding wscale_price_def using L len(1) by (simp add: sum_list_triv mult.commute)
  show ?thesis unfolding simr_def tick_simps costmult_assoc
    by (rule spec_moreK[OF X]) presburger
qed

lemmas wscale_price_llvm =
  llvm_costed_refinement[OF wscale_price_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_price_simr[unfolded simr_def]]

lemma wfR2_wscale_price: "wfR2 (2 *m Kscale_price)"
  by (rule wfR2_costmult[OF wfR2_Kscale_price])

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wscale_price_at_spec wscale_price_simr wscale_price_llvm})
  then writeln "In-place potential update refinement is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: ScaleNative/Scale_Round_Inputs.thy *)


lemma scale_mag_fits:
  assumes "mag (x::int) \<le> B" "B < max_snat LENGTH('l::len2)"
  shows "x \<in> sints LENGTH('l)"
  by (rule wsints) (use assms in \<open>simp add: abs_less_iff; linarith\<close>)

context band_scaling_ram
begin

abbreviation "scale_frame jm \<equiv> 4*N + 6 + mag wid * 2^sh + 4 * (2*N * 2^jm)"

lemma wscale_round_cost_fit:
  assumes q: "length q = N" "mag q + 2*N \<le> 2*N * 2^(jm-Suc j)"
      and rd: "Suc j \<le> jm" "j < LENGTH('l::len2)"
      and wd: "scale_frame jm < max_snat LENGTH('l)"
      and i: "i < length ef"
  shows "wscale_cost_fit LENGTH('l) (wid,ef,et,q) ((2::int)^sh,j,4*int N+4) i"
proof -
  let ?w = "wid ! i * (2::int)^sh"
  let ?d = "scale_div_pow2 ?w j"
  let ?b = "?d + 2"
  let ?u = "q ! (ef ! i)"
  let ?v = "q ! (et ! i)"
  let ?F = "scale_frame jm"
  have W: "mag (wid ! i) \<le> mag wid" by (rule mag_list_elem) (use i wid(1) in simp)
  have PW: "mag ?w \<le> mag wid * 2^sh"
    unfolding mag_mult_int mag_pow2_int by (rule mult_le_mono1[OF W])
  have PD: "mag ?d \<le> mag ?w" unfolding scale_div_pow2_def by (rule mag_div_int) simp
  have X: "ef ! i < length q" "et ! i < length q" using q(1) ends_lt[OF i] by simp_all
  have U: "mag ?u \<le> mag q" "mag ?v \<le> mag q" by (rule mag_list_elem, rule nth_mem, rule X)+
  have H: "2*N * 2^(jm-Suc j) \<le> 2*N * 2^jm"
    by (intro mult_le_mono2 power_increasing) simp_all
  have Q: "mag q \<le> 2*N * 2^jm" using q(2) H by linarith
  have TWO: "mag (2::int) = 2" by simp
  have T: "mag (2*?u) = 2 * mag ?u" "mag (2*?v) = 2 * mag ?v"
    by (simp_all only: mag_mult_int TWO)
  have A: "mag ?b \<le> mag ?d + 2" using mag_add_le[of ?d "2::int"] by simp
  have C: "mag (?b+2*?u) \<le> mag ?b + mag (2*?u)" by (rule mag_add_le)
  have D: "mag (?b+2*?u-2*?v) \<le> mag (?b+2*?u) + mag (2*?v)" by (rule mag_diff_le)
  have fit: "mag (2::int) \<le> ?F" "mag ?w \<le> ?F" "mag ?b \<le> ?F"
    "mag (2*?u) \<le> ?F" "mag (2*?v) \<le> ?F"
    "mag (?b+2*?u) \<le> ?F" "mag (?b+2*?u-2*?v) \<le> ?F"
    using PW PD U Q TWO T A C D by linarith+
  have idx: "i < length wid" "i < length et" using i ends_len wid(1) by simp_all
  show ?thesis unfolding wscale_cost_fit_def prod.case Let_def
    by (intro conjI; rule i idx rd(2) X scale_mag_fits[OF fit(1) wd] scale_mag_fits[OF fit(2) wd]
       scale_mag_fits[OF fit(3) wd] scale_mag_fits[OF fit(4) wd]
       scale_mag_fits[OF fit(5) wd] scale_mag_fits[OF fit(6) wd] scale_mag_fits[OF fit(7) wd])
qed

lemma wscale_round_costs_simr:
  assumes q: "length q = N" "mag q + 2*N \<le> 2*N * 2^(jm-Suc j)"
      and rd: "Suc j \<le> jm" "j < LENGTH('l::len2)"
      and wd: "scale_frame jm < max_snat LENGTH('l)" "length ef < max_snat LENGTH('l)"
  shows "simr (=) (2 *m Kscale_edge)
    (step (12 * length ef + 1) (costs (Sb.capped j ((!) q))))
    (wscale_costs TYPE('l) (wid,ef,et,q) ((2::int)^sh,j,4*int N+4) (length ef))"
  using wscale_costs_simr[OF wd(2) wscale_round_cost_fit[OF q rd wd(1)]]
  unfolding wscale_cap_value_def prod.case scale_div_pow2_def capped_costs .

lemma wscale_round_price_bounds:
  assumes q: "length q = N" "mag q + 2*N \<le> 2*N * 2^(jm-Suc j)"
    and ys: "length ys = N" "mag ys \<le> 2*N"
    and r: "Suc j \<le> jm"
    and C: "scale_frame jm < max_snat LENGTH('l::len2)"
  shows "(2::int) \<in> sints LENGTH('l)"
    "i < N \<Longrightarrow> 2 * q ! i \<in> sints LENGTH('l)"
    "i < N \<Longrightarrow> 2 * q ! i + ys ! i \<in> sints LENGTH('l)"
    "mag (map (\<lambda>i. 2 * q ! i + ys ! i) [0..<N]) + 2*N \<le> 2*N * 2^(jm-j)"
proof -
  let ?D = "scale_frame jm"
  have p: "2*N * 2^(jm-Suc j) \<le> 2*N * 2^jm" by (intro mult_le_mono2 power_increasing) simp_all
  have twice: "jm - j = Suc (jm - Suc j)" using r by simp
  have p': "2*N * 2^(jm-j) = 2 * (2*N * 2^(jm-Suc j))" unfolding twice by simp
  have f: "mag (2::int) \<le> ?D" by simp
  show "(2::int) \<in> sints LENGTH('l)" by (rule scale_mag_fits[OF f C])
  have fit: "mag (2 * q ! i) \<le> 2 * mag q" "mag (2 * q ! i + ys ! i) \<le> 2 * mag q + 2*N" if i: "i<N" for i
  proof -
    have qI: "mag (q ! i) \<le> mag q" by (rule mag_list_elem) (use i q(1) in simp)
    have yI: "mag (ys ! i) \<le> mag ys" by (rule mag_list_elem) (use i ys(1) in simp)
    have M2: "mag (2::int) = 2" by simp
    show T: "mag (2 * q ! i) \<le> 2 * mag q"
      unfolding mag_mult_int M2 by (rule mult_le_mono2[OF qI])
    show "mag (2 * q ! i + ys ! i) \<le> 2 * mag q + 2*N"
      using mag_add_le[of "2 * q ! i" "ys ! i"] T yI ys(2) by linarith
  qed
  have B: "2 * mag q + 2 * N \<le> ?D" using q(2) p by linarith
  show "i < N \<Longrightarrow> 2 * q ! i \<in> sints LENGTH('l)"
    by (rule scale_mag_fits[OF order_trans[OF fit(1) _] C]) (use B in auto)
  show "i < N \<Longrightarrow> 2 * q ! i + ys ! i \<in> sints LENGTH('l)"
    by (rule scale_mag_fits[OF order_trans[OF fit(2) B] C])
  have z: "mag (map (\<lambda>i. 2 * q ! i + ys ! i) [0..<N]) \<le> 2 * mag q + 2*N"
    by (rule mag_map_le, rule fit(2)) simp
  show "mag (map (\<lambda>i. 2 * q ! i + ys ! i) [0..<N]) + 2*N \<le> 2*N * 2^(jm-j)"
    using z q(2) p' by linarith
qed

lemma wscale_round_budget:
  assumes B: "Bsc \<le> B" and wd: "B < max_snat LENGTH('l::len2)"
  shows "Bc \<le> B" "Tb \<le> B"
    "2^Jv \<le> B" "scale_frame Jv < max_snat LENGTH('l)"
    "j \<le> Jv \<Longrightarrow> j < LENGTH('l)"
    "N < max_snat LENGTH('l)"
proof -
  show "Bc \<le> B" "Tb \<le> B" "2^Jv \<le> B" using B unfolding Bsc_def JE by linarith+
  have F: "scale_frame Jv \<le> B" using B unfolding Bsc_def JE by linarith
  then show "scale_frame Jv < max_snat LENGTH('l)" "N < max_snat LENGTH('l)" using wd by linarith+
  have E: "(2::nat)^Jv < 2^(LENGTH('l)-1)" using \<open>2^Jv \<le> B\<close> wd unfolding max_snat_def by linarith
  have "Jv < LENGTH('l)-1" by (rule power_less_imp_less_exp[OF _ E]) simp
  then show "j \<le> Jv \<Longrightarrow> j < LENGTH('l)" by linarith
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_scaling_ram.wscale_round_cost_fit
    band_scaling_ram.wscale_round_costs_simr})
  then writeln "Scaling-round signed intermediate fit is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: ScaleNative/Scale_Valid.thy *)


definition wscale_ge_at ::
  "int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (bool,ecost) nrest" where
  "wscale_ge_at xs lo i ok = doN {
     x \<leftarrow> mop_array_nth xs i;
     ge \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) lo x;
     SPECc2 ''and'' (\<and>) ok ge }"

definition wscale_ge ::
  "'l::len2 itself \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> (bool,ecost) nrest" where
  "wscale_ge TY m xs lo = wfor TY 0 m (wscale_ge_at xs lo) True"

sepref_register wscale_ge_at "wscale_ge TYPE('l::len2)"

sepref_def wscale_ge_at_impl is "uncurry3 (PR_CONST wscale_ge_at)"
  :: "(mlab_assn TYPE('l::len2))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wscale_ge_at_def
  by sepref

sepref_def wscale_ge_impl is "uncurry2 (PR_CONST (wscale_ge TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
    *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wscale_ge_def wscale_ge_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kscale_ge :: "(char list,nat) acost" where
  "Kscale_ge = mop_array_nth_cost + (cost ''icmp_sle'' 1 +
    (cost ''and'' 1 + (for_it_cost + for_exit_cost)))"

lemma Kscale_ge_parts:
  "mop_array_nth_cost \<le> Kscale_ge" "cost ''icmp_sle'' 1 \<le> Kscale_ge"
  "cost ''and'' 1 \<le> Kscale_ge" "for_it_cost \<le> Kscale_ge" "for_exit_cost \<le> Kscale_ge"
  unfolding Kscale_ge_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_ge: "wfR2 Kscale_ge"
  unfolding Kscale_ge_def for_it_cost_def for_exit_cost_def by simp

lemma wscale_ge_at_spec:
  assumes "i < length xs"
  shows "wscale_ge_at xs lo i ok \<le> SPECT
    (emb (\<lambda>r. r = (ok \<and> lo \<le> xs ! i)) (lift_acost (3 *m Kscale_ge)))"
proof -
  have E: "(3::nat) = 1+(1+1)" by presburger
  show ?thesis unfolding wscale_ge_at_def E
    apply (rule spec_bindK[OF nth_K[OF assms Kscale_ge_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_ge_parts(2)]], hypsubst)
    by (rule specc2_K[OF Kscale_ge_parts(3)])
qed

lemma wscale_ge_simr:
  assumes M: "m < max_snat LENGTH('l::len2)" and len: "length xs = m"
  shows "simr (=) (4 *m Kscale_ge) (tall 1 (\<lambda>x. lo \<le> x) xs) (wscale_ge TYPE('l) m xs lo)"
proof -
  let ?K = Kscale_ge
  let ?I = "\<lambda>i b. b = list_all (\<lambda>x. lo \<le> x) (take i xs)"
  have L: "wfor TYPE('l) 0 m (wscale_ge_at xs lo) True \<le> SPECT
      (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 4::nat) [0..<m])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le M, where I="?I" and C="\<lambda>_. 3 *m ?K"])
    show "?I 0 True" by simp
    show "wfR2 (3 *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kscale_ge])
    show "for_exit_cost \<le> ?K" by (rule Kscale_ge_parts(5))
    have "3 *m ?K + for_it_cost \<le> 3 *m ?K + 1 *m ?K"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kscale_ge_parts(4))
    then show "3 *m ?K + for_it_cost \<le> 4 *m ?K" unfolding costmult_add_left[symmetric] by simp
    fix i b assume z: "0 \<le> i" "i < m" "?I i b"
    have J: "i < length xs" using z(2) len by simp
    have G: "?I (Suc i) (b \<and> lo \<le> xs ! i)"
      using z(3) unfolding take_Suc_conv_app_nth[OF J] by simp
    show "wscale_ge_at xs lo i b \<le> SPECT (emb (?I (Suc i)) (lift_acost (3 *m ?K)))"
      by (rule spec_postK[OF wscale_ge_at_spec[OF J]]) (hypsubst, rule G)
  qed
  have X: "wscale_ge TYPE('l) m xs lo \<le> SPECT
      (emb (\<lambda>r. r=tval (tall 1 (\<lambda>x. lo \<le> x) xs)) (lift_acost ((4 * m + 1) *m ?K)))"
    unfolding wscale_ge_def using L len by (simp add: sum_list_triv mult.commute tall_eq)
  show ?thesis unfolding simr_def tall_eq tick_simps costmult_assoc
    by (rule spec_moreK[OF X[unfolded tall_eq tick_simps]]) (use len in presburger)
qed

lemmas wscale_ge_llvm =
  llvm_costed_refinement[OF wscale_ge_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_ge_simr[unfolded simr_def]]

lemma wfR2_wscale_ge: "wfR2 (4 *m Kscale_ge)"
  by (rule wfR2_costmult[OF wfR2_Kscale_ge])

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wscale_ge_simr wscale_ge_llvm})
  then writeln "Scaled-cost validity scan refinement is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: ScaleNative/Scale_Round_Prepare.thy *)


text \<open>Compute the exponent by decrementing the loop index; arithmetic
  right shift implements division without materializing its power.\<close>

definition wscale_round_prepare ::
   "'l::len2 itself \<Rightarrow> wscale_inputs \<Rightarrow> wscale_params \<Rightarrow> nat
    \<Rightarrow> (nat \<times> bool \<times> int list,ecost) nrest" where
  "wscale_round_prepare TY dat p m = (case p of (a,j,cap) \<Rightarrow> doN {
    ASSERT (0 < j \<and> (-2::int) \<in> sints LENGTH('l));
    j' \<leftarrow> SPECc2 ''sub'' (-) j 1;
    cs \<leftarrow> wscale_costs TY dat (a,j',cap) m;
    ok \<leftarrow> wscale_ge TY m cs (-2::int);
    RETURN (j',ok,cs) })"

sepref_register "wscale_round_prepare TYPE('l::len2)"

sepref_def wscale_round_prepare_impl is "uncurry2 (PR_CONST (wscale_round_prepare TYPE('l::len2)))"
  :: "(wscale_inputs_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_round_prepare_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

definition Kscale_prepare :: "(char list,nat) acost" where
  "Kscale_prepare = cost ''sub'' 1 + (2 *m Kscale_edge + 4 *m Kscale_ge)"

lemma Kscale_prepare_parts:
  "cost ''sub'' 1 \<le> Kscale_prepare" "2 *m Kscale_edge \<le> Kscale_prepare" "4 *m Kscale_ge \<le> Kscale_prepare"
  unfolding Kscale_prepare_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_prepare: "wfR2 Kscale_prepare"
  unfolding Kscale_prepare_def by (simp add: wfR2_wscale_costs wfR2_wscale_ge)

context band_scaling_ram
begin

definition scale_round_prefix ::
  "nat \<Rightarrow> int list \<Rightarrow> (nat \<times> bool \<times> int list) tick" where
  "scale_round_prefix j q = do {
     _ \<leftarrow> step 1 ((2::int)^j);
     cs \<leftarrow> step (12 * length ef + 1) (costs (Sb.capped j ((!) q)));
     ok \<leftarrow> tall 1 (\<lambda>z. -2 \<le> z) cs;
     tret (j,ok,cs) }"

lemma wscale_round_prepare_simr:
  assumes q: "length q = N" "mag q + 2*N \<le> 2*N * 2^(jm-Suc j)"
      and rd: "Suc j \<le> jm" "j < LENGTH('l::len2)"
      and wd: "scale_frame jm < max_snat LENGTH('l)" "length ef < max_snat LENGTH('l)"
  shows "simr (=) Kscale_prepare (scale_round_prefix j q)
    (wscale_round_prepare TYPE('l) (wid,ef,et,q) ((2::int)^sh,Suc j,4*int N+4) (length ef))"
proof -
  let ?K = Kscale_prepare
  let ?m = "length ef"
  let ?cs = "costs (Sb.capped j ((!) q))"
  let ?ok = "list_all (\<lambda>z. -2 \<le> z) ?cs"
  have L: "length ?cs = ?m" unfolding costs_def by simp
  let ?goal = "\<lambda>x. x = (j,?ok,?cs)"
  have SIGN: "(-2::int) \<in> sints LENGTH('l)"
    by (rule scale_mag_fits[OF _ wd(1)]) simp
  have C: "wscale_costs TYPE('l) (wid,ef,et,q) ((2::int)^sh,j,4*int N+4) ?m
     \<le> SPECT (emb (\<lambda>x. x = ?cs) (lift_acost ((12 * ?m+1) *m ?K)))"
    using wscale_round_costs_simr[OF q rd wd, unfolded simr_def tick_simps]
    by (rule spec_weaken) (rule costmult_mono_right[OF Kscale_prepare_parts(2)])
  have O: "wscale_ge TYPE('l) ?m ?cs (-2::int) \<le>
     SPECT (emb (\<lambda>r. r = ?ok) (lift_acost ((1 * ?m+1) *m ?K)))"
    using wscale_ge_simr[OF wd(2) L, of "-2", unfolded simr_def tall_eq tick_simps L]
    by (rule spec_weaken) (rule costmult_mono_right[OF Kscale_prepare_parts(3)])
  have X: "wscale_round_prepare TYPE('l) (wid,ef,et,q) ((2::int)^sh,Suc j,4*int N+4) ?m
    \<le> SPECT (emb ?goal (lift_acost ((1+((12 * ?m+1)+((1 * ?m+1)+0))) *m ?K)))"
    unfolding wscale_round_prepare_def prod.case
    apply (rule spec_assertK[OF conjI[OF zero_less_Suc SIGN]])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_prepare_parts(1)]], hypsubst)
    apply (simp only: Suc_eq_plus1 add_diff_cancel_right')
    apply (rule spec_bindK[OF C], hypsubst)
    apply (rule spec_bindK[OF O], hypsubst)
    by (rule spec_retK) (rule refl)
  show ?thesis using X unfolding scale_round_prefix_def tall_eq tick_simps L simr_def by simp
qed

lemmas wscale_round_prepare_llvm =
  llvm_costed_refinement[OF wscale_round_prepare_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
     wscale_round_prepare_simr[unfolded simr_def]]

end



(* Source: ScaleNative/Scale_Config.thy *)
section \<open>Initializing the recursive Band configuration at runtime\<close>



type_synonym wscale_config_triple = "nat list \<times> nat list \<times> nat list"
type_synonym wscale_config_dims = "nat \<times> nat \<times> nat \<times> nat"
type_synonym wscale_config_consts = "nat \<times> nat \<times> nat \<times> nat \<times> nat"

abbreviation "wscale_cfg_triple TY \<equiv> wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY"
abbreviation "wscale_cfg_dims TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"
abbreviation "wscale_cfg_consts TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY"

text \<open>For a band scale, the common radix quantity \<open>g\<close> divides \<open>L\<close>.
  Dividing first avoids materializing \<open>384 * L + g - 1\<close> or \<open>12 * L\<close>.\<close>

definition wscale_config_params :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wscale_config_consts,ecost) nrest" where
  "wscale_config_params TY L b = doN {
     ASSERT (384 < max_snat LENGTH('l) \<and> 2 * b < max_snat LENGTH('l)
       \<and> 2 * b + 4 < max_snat LENGTH('l) \<and> 7 * b < max_snat LENGTH('l) \<and> b \<noteq> 0);
     b2 \<leftarrow> SPECc2 ''mul'' (*) 2 b;
     eg \<leftarrow> SPECc2 ''add'' (+) b2 4;
     g \<leftarrow> wpub_pow2 TY eg;
     eb \<leftarrow> SPECc2 ''mul'' (*) 7 b;
     p \<leftarrow> wpub_pow2 TY eb;
     ASSERT (g \<noteq> 0);
     lg \<leftarrow> SPECc2 ''udiv'' (div) L g;
     ASSERT (384 * lg < max_snat LENGTH('l) \<and> 12 * lg < max_snat LENGTH('l));
     h \<leftarrow> SPECc2 ''mul'' (*) 384 lg;
     t \<leftarrow> SPECc2 ''mul'' (*) 12 lg;
     lb \<leftarrow> SPECc2 ''udiv'' (div) L b;
     ASSERT (lb + 1 < max_snat LENGTH('l) \<and> lb + 1 + p < max_snat LENGTH('l)
       \<and> eb * t < max_snat LENGTH('l) \<and> lb + 1 + p + eb * t < max_snat LENGTH('l));
     lb1 \<leftarrow> SPECc2 ''add'' (+) lb 1;
     pb \<leftarrow> SPECc2 ''add'' (+) lb1 p;
     z \<leftarrow> SPECc2 ''mul'' (*) eb t;
     bn \<leftarrow> SPECc2 ''add'' (+) pb z;
     ASSERT (4 * g < max_snat LENGTH('l) \<and> 4 * g * h < max_snat LENGTH('l)
       \<and> 4 * g * bn < max_snat LENGTH('l));
     g4 \<leftarrow> SPECc2 ''mul'' (*) 4 g;
     hs \<leftarrow> SPECc2 ''mul'' (*) g4 h;
     bs \<leftarrow> SPECc2 ''mul'' (*) g4 bn;
     RETURN (g,h,hs,bs,bn) }"

definition wscale_config :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> wscale_config_triple \<Rightarrow> wscale_config_triple \<Rightarrow>
    wscale_config_dims \<Rightarrow> (wb_config,ecost) nrest" where
  "wscale_config TY gr revgr tbl dims0 = (case dims0 of (r,L,b,N) \<Rightarrow> doN {
     defs \<leftarrow> wscale_config_params TY L b;
     RETURN (gr,revgr,tbl,(r,L,b,N),defs) })"

sepref_register "wscale_config_params TYPE('l::len2)" "wscale_config TYPE('l::len2)"

sepref_def wscale_config_params_impl is "uncurry (PR_CONST (wscale_config_params TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wscale_cfg_consts TYPE('l)"
  unfolding PR_CONST_def wscale_config_params_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_config_impl is "uncurry3 (PR_CONST (wscale_config TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>d *\<^sub>a (wscale_cfg_triple TYPE('l))\<^sup>d *\<^sub>a
        (wscale_cfg_triple TYPE('l))\<^sup>d *\<^sub>a (wscale_cfg_dims TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wb_config_assn TYPE('l)"
  unfolding PR_CONST_def wscale_config_def by sepref



(* Source: ScaleNative/Scale_Config_Model.thy *)


abbreviation "wscale_cfg_g b \<equiv> (2::nat)^(2*b+4)"
abbreviation "wscale_cfg_p b \<equiv> (2::nat)^(7*b)"

definition wscale_cfg_model where
  "wscale_cfg_model L b = (let g = wscale_cfg_g b; h = bhf L g; bn = bnk L b g (wscale_cfg_p b) in
    (g,h,4*g*h,4*g*bn,bn))"

lemma wscale_cfg_divide_first:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
  shows "0 < L div wscale_cfg_g b"
    "bhf L (wscale_cfg_g b) = 384 * (L div wscale_cfg_g b)"
    "12 * L div wscale_cfg_g b = 12 * (L div wscale_cfg_g b)"
proof -
  let ?g = "wscale_cfg_g b"
  let ?q = "(2::nat)^(8*b - (2*b+4))"
  have g: "0 < ?g" by simp
  have e: "2*b+4 \<le> 8*b" using b by linarith
  have e': "2*b+4 + (8*b - (2*b+4)) = 8*b" using e by simp
  have Lg: "L = ?g * ?q" unfolding power_add[symmetric] e' by (rule L)
  have Q: "L div ?g = ?q" unfolding Lg by simp
  have A: "384*L = (384 * ?q) * ?g" unfolding Lg by (simp only: mult.assoc mult.left_commute mult.commute)
  have B: "12*L = (12 * ?q) * ?g" unfolding Lg by (simp only: mult.assoc mult.left_commute mult.commute)
  have g1: "1 \<le> ?g" using g by simp
  have N: "384*L + ?g - 1 = (384 * ?q) * ?g + (?g - 1)"
    unfolding A by (rule Nat.add_diff_assoc[OF g1, symmetric])
  have r: "?g - 1 < ?g" using g by simp
  have gn: "?g \<noteq> 0" using g by simp
  show "0 < L div ?g" unfolding Q by simp
  show "bhf L ?g = 384 * (L div ?g)" unfolding bhf_def N Q
    by (simp only: div_mult_self3[OF gn] div_less[OF r] add_0_right)
  show "12 * L div ?g = 12 * (L div ?g)" unfolding B Q by simp
qed

lemma wscale_cfg_bnk_exact:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
  shows "bnk L b (wscale_cfg_g b) (wscale_cfg_p b) =
    L div b + 1 + wscale_cfg_p b + 7 * b * (12 * (L div wscale_cfg_g b))"
  by (simp only: bnk_def wscale_cfg_divide_first(3)[OF b L] Suc_eq_plus1)



(* Source: ScaleNative/Scale_Config_Spec.thy *)


definition Kscale_cfg :: "(char list,nat) acost" where
  "Kscale_cfg = cost ''mul'' 1 + (cost ''add'' 1 + (cost ''shl'' 1 + cost ''udiv'' 1))"

lemma Kscale_cfg_parts:
  "cost ''mul'' 1 \<le> Kscale_cfg" "cost ''add'' 1 \<le> Kscale_cfg"
  "cost ''shl'' 1 \<le> Kscale_cfg" "cost ''udiv'' 1 \<le> Kscale_cfg"
  unfolding Kscale_cfg_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_cfg: "wfR2 Kscale_cfg" unfolding Kscale_cfg_def by simp

lemma wscale_cfg_pow_K:
  assumes k: "k < LENGTH('l::len2)" "(2::nat)^k < max_snat LENGTH('l)"
  shows "wpub_pow2 TYPE('l) k \<le> SPECT (emb (\<lambda>x. x = 2^k) (lift_acost (1 *m Kscale_cfg)))"
  unfolding wpub_pow2_def
  apply (rule spec_assertK, simp only: wpub_shift_one, rule conjI[OF k])
  using specc2_K[OF Kscale_cfg_parts(3), of "(<<)" "1::nat" k]
  by (simp only: wpub_shift_one)

lemma wscale_cfg_pow_width:
  assumes "(2::nat)^e < max_snat n"
  shows "e < n"
proof -
  have "(2::nat)^e < 2^(n-1)" using assms unfolding max_snat_def .
  then have "e < n-1" by simp
  then show ?thesis by simp
qed

lemma wscale_config_params_spec:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
    and M: "4 * wscale_cfg_g b * bhf L (wscale_cfg_g b) < max_snat LENGTH('l::len2)"
           "4 * wscale_cfg_g b * bnk L b (wscale_cfg_g b) (wscale_cfg_p b) < max_snat LENGTH('l)"
  shows "wscale_config_params TYPE('l) L b \<le> SPECT
    (emb (\<lambda>x. x = wscale_cfg_model L b) (lift_acost (16 *m Kscale_cfg)))"
proof -
  let ?K = Kscale_cfg
  let ?M = "max_snat LENGTH('l)"
  let ?eg = "2*b+4"
  let ?eb = "7*b"
  let ?g = "wscale_cfg_g b"
  let ?p = "wscale_cfg_p b"
  let ?q = "L div ?g"
  let ?h = "384 * ?q"
  let ?t = "12 * ?q"
  let ?pb = "L div b + 1 + ?p"
  let ?z = "?eb * ?t"
  let ?n = "?pb + ?z"
  note Hg = wscale_cfg_divide_first[OF b L]
  note Nb = wscale_cfg_bnk_exact[OF b L]
  have cap: "4 * ?g * ?h < ?M" "4 * ?g * ?n < ?M"
    by (rule M(1)[unfolded Hg(2)], rule M(2)[unfolded Nb])
  have h: "0 < ?h" using Hg(1) by simp
  have g: "?g \<noteq> 0" "0 < 4 * ?g" by simp_all
  have mult1: "x \<le> x * y" if "0 < y" for x y :: nat
    using mult_le_mono2[OF Suc_leI[OF that], of x] by simp
  have mult2: "x \<le> y * x" if "0 < y" for x y :: nat by (simp only: mult.commute[of y x], rule mult1[OF that])
  have gf: "4 * ?g < ?M" by (rule le_less_trans[OF mult1[OF h] cap(1)])
  have hf: "?h < ?M" by (rule le_less_trans[OF mult2[OF g(2)] cap(1)])
  have nf: "?n < ?M" by (rule le_less_trans[OF mult2[OF g(2)] cap(2)])
  have gF: "?g < ?M" using gf by linarith
  have pF: "?p < ?M" by (rule le_less_trans[OF _ nf]) simp
  have Fg: "?eg < LENGTH('l)" "?g < ?M" by (rule wscale_cfg_pow_width[OF gF], rule gF)
  have Fb: "?eb < LENGTH('l)" "?p < ?M" by (rule wscale_cfg_pow_width[OF pF], rule pF)
  have eg: "?eg < ?M" by (rule less_trans[OF less_exp gF])
  have eb: "?eb < ?M" by (rule less_trans[OF less_exp pF])
  have h384: "384 \<le> ?h" by (rule mult1[OF Hg(1)])
  have G0: "384 < ?M \<and> 2 * b < ?M \<and> 2 * b + 4 < ?M \<and> 7 * b < ?M \<and> b \<noteq> 0"
    using hf h384 eg eb b by (intro conjI; linarith)
  have t_le: "?t \<le> ?h" by (rule mult_le_mono1) simp
  have G1: "?h < ?M \<and> ?t < ?M" using hf t_le by (intro conjI; linarith)
  have low: "L div b + 1 \<le> ?n" "?pb \<le> ?n" "?z \<le> ?n" by simp_all
  have G2: "L div b + 1 < ?M \<and> ?pb < ?M \<and> ?z < ?M \<and> ?n < ?M"
    using le_less_trans[OF low(1) nf] le_less_trans[OF low(2) nf] le_less_trans[OF low(3) nf] nf by blast
  have G3: "4 * ?g < ?M \<and> 4 * ?g * ?h < ?M \<and> 4 * ?g * ?n < ?M" using gf cap by blast
  have E: "(16::nat) = (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))" by simp
  show ?thesis unfolding wscale_config_params_def E
    apply (rule spec_assertK[OF G0])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(2)]], hypsubst)
    apply (rule spec_bindK[OF wscale_cfg_pow_K[OF Fg]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF wscale_cfg_pow_K[OF Fb]], hypsubst)
    apply (rule spec_assertK[OF g(1)])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(4)]], hypsubst)
    apply (rule spec_assertK[OF G1])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)+
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(4)]], hypsubst)
    apply (rule spec_assertK[OF G2])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(2)]], hypsubst)+
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(2)]], hypsubst)
    apply (rule spec_assertK[OF G3])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_cfg_parts(1)]], hypsubst)+
    apply (rule spec_retK[where n=0])
    unfolding wscale_cfg_model_def Let_def Hg(2) Nb by (rule refl)
qed

lemma wscale_config_spec:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
    and M: "4 * wscale_cfg_g b * bhf L (wscale_cfg_g b) < max_snat LENGTH('l::len2)"
           "4 * wscale_cfg_g b * bnk L b (wscale_cfg_g b) (wscale_cfg_p b) < max_snat LENGTH('l)"
  shows "wscale_config TYPE('l) gr revgr tbl (r,L,b,N) \<le> SPECT
    (emb (\<lambda>x. x = (gr,revgr,tbl,(r,L,b,N),wscale_cfg_model L b)) (lift_acost (16 *m Kscale_cfg)))"
proof -
  have X: "wscale_config TYPE('l) gr revgr tbl (r,L,b,N) \<le> SPECT
    (emb (\<lambda>x. x = (gr,revgr,tbl,(r,L,b,N),wscale_cfg_model L b)) (lift_acost ((16+0) *m Kscale_cfg)))"
    unfolding wscale_config_def prod.case
    by (rule spec_bindK[OF wscale_config_params_spec[OF b L M]], hypsubst, rule spec_retK[where n=0], rule refl)
  show ?thesis by (rule X[unfolded add_0_right])
qed

lemma wscale_config_simr:
  assumes b: "0 < b" and L: "L = (2::nat)^(8*b)"
    and M: "4 * wscale_cfg_g b * bhf L (wscale_cfg_g b) < max_snat LENGTH('l::len2)"
           "4 * wscale_cfg_g b * bnk L b (wscale_cfg_g b) (wscale_cfg_p b) < max_snat LENGTH('l)"
  shows "simr (=) Kscale_cfg (step 16 (gr,revgr,tbl,(r,L,b,N),wscale_cfg_model L b))
    (wscale_config TYPE('l) gr revgr tbl (r,L,b,N))"
  unfolding simr_def tick_simps by (rule wscale_config_spec[OF b L M])

lemmas wscale_config_llvm =
  llvm_costed_refinement[OF wscale_config_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_config_simr[unfolded simr_def]]

context band_word_ram
begin

lemma wscale_config_width:
  assumes C: "BC B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "4 * wscale_cfg_g bb * bhf bL (wscale_cfg_g bb) < max_snat LENGTH('l)"
    "4 * wscale_cfg_g bb * bnk bL bb (wscale_cfg_g bb) (wscale_cfg_p bb) < max_snat LENGTH('l)"
proof -
  have d: "2 \<le> (2::nat)" "2 \<le> 4 * N" using npos by simp_all
  interpret Rd: band_ram V ms bL N st to eid cl edges c "2 div 64" 2 "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF d])
  have cb: "Rd.bconst B" using C d unfolding BC_def by blast
  have M: "B < max_snat LENGTH('l)" using shape_cube_fit(1)[OF fit] by linarith
  have H: "Rd.B.hS < max_snat LENGTH('l)" by (rule le_less_trans[OF Rd.bconst_facts(2)[OF cb] M])
  have S: "Rd.B.bS < max_snat LENGTH('l)" using Rd.bconst_facts(10)[OF cb] M by linarith
  show "4 * wscale_cfg_g bb * bhf bL (wscale_cfg_g bb) < max_snat LENGTH('l)"
    "4 * wscale_cfg_g bb * bnk bL bb (wscale_cfg_g bb) (wscale_cfg_p bb) < max_snat LENGTH('l)"
    by (simp only: Rd.band_flat H S)+
qed

lemma wscale_config_of_spec:
  assumes C: "BC B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wscale_config TYPE('l) (st True,to True,eid True,cst) (st False,to False,eid False)
      (lt,ms,btab) (r,bL,bb,N) \<le> SPECT
    (emb (\<lambda>x. x = wb_config_of) (lift_acost (16 *m Kscale_cfg)))"
proof -
  have b: "0 < bb" unfolding bb[symmetric] by (simp add: band_bits_def)
  have L: "bL = 2^(8*bb)" unfolding bL[symmetric] bb[symmetric] by (rule band_levels_pow)
  show ?thesis unfolding wb_config_of_def wscale_cfg_model_def Let_def
    using wscale_config_spec[OF b L wscale_config_width[OF C fit], unfolded wscale_cfg_model_def Let_def] .
qed

lemma wscale_config_charged:
  assumes C: "BC B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
  shows "wscale_config TYPE('l) (st True,to True,eid True,cst) (st False,to False,eid False)
      (lt,ms,btab) (r,bL,bb,N) \<le> SPECT
    (emb (\<lambda>x. x = wb_config_of) (lift_acost (ttime bws_init *m Kscale_cfg)))"
proof -
  have T: "16 \<le> ttime bws_init" unfolding bws_init(2) using npos by linarith
  show ?thesis by (rule spec_moreK[OF wscale_config_of_spec[OF C fit] T])
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wscale_cfg_divide_first wscale_config_llvm
    band_word_ram.wscale_config_width band_word_ram.wscale_config_charged})
  then writeln "The runtime Band configuration and its counted charge are oracle-free"
  else error "Unexpected oracle in the runtime Band configuration"
\<close>



(* Source: ScaleNative/Scale_Scratch.thy *)
section \<open>Fresh arrays and radix storage for a scale\<close>


type_synonym wscale_scratch = "wrws \<times> (bool list \<times> nat list \<times> nat list option list \<times> int list)"
abbreviation "wscale_scratch_assn TY \<equiv> wrws_assn TY \<times>\<^sub>a (array_assn bool1_assn \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a cpint_assn TY)"

definition wscale_buckets :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list option list, ecost) nrest" where
  "wscale_buckets TY n = wonew TY n"

definition wscale_capacity :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wscale_capacity TY k r = doN {
     p \<leftarrow> wpub_pow2 TY r;
     ASSERT (k * p < max_snat LENGTH('l));
     z \<leftarrow> SPECc2 ''mul'' (*) k p;
     ASSERT (z + 1 < max_snat LENGTH('l));
     SPECc2 ''add'' (+) z 1 }"

definition wscale_alloc :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (wscale_scratch, ecost) nrest" where
  "wscale_alloc TY N k r = doN {
     cap \<leftarrow> wscale_capacity TY k r;
     qm \<leftarrow> wqinit TY cap;
     ua \<leftarrow> mop_array_new bool1_assn False N;
     wa \<leftarrow> mop_array_new bool1_assn False N;
     pa \<leftarrow> mop_array_new (snat_assn' TY) 0 N;
     qa \<leftarrow> mop_array_new (snat_assn' TY) 0 N;
     bk \<leftarrow> wscale_buckets TY N;
     lab \<leftarrow> wmsetup_labels TY N;
     seen \<leftarrow> mop_array_new (snat_assn' TY) 0 N;
     mb \<leftarrow> mop_array_new bool1_assn False N;
     ix \<leftarrow> mop_array_new (snat_assn' TY) 0 N;
     mm \<leftarrow> wscale_buckets TY N;
     sq \<leftarrow> wmsetup_labels TY N;
     RETURN ((ua,wa,pa,qa,bk,lab,seen,qm,1),(mb,ix,mm,sq)) }"

sepref_register "wscale_buckets TYPE('l::len2)" "wscale_capacity TYPE('l::len2)"
  "wscale_alloc TYPE('l::len2)"

sepref_def wscale_buckets_impl is "PR_CONST (wscale_buckets TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wscale_buckets_def wonew_def wonb_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_capacity_impl is "uncurry (PR_CONST (wscale_capacity TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wscale_capacity_def apply (annot_snat_const "TYPE('l)") by sepref

sepref_def wscale_alloc_impl is "uncurry2 (PR_CONST (wscale_alloc TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a wscale_scratch_assn TYPE('l)"
  unfolding PR_CONST_def wscale_alloc_def apply (annot_snat_const "TYPE('l)") by sepref

definition Kscale_ws :: "(char list,nat) acost" where
  "Kscale_ws = Kr + ((blk_on + for_it_cost) + (for_exit_cost + (cost'_narray_new 1 +
      (cost ''shl'' 1 + (cost ''mul'' 1 + cost ''add'' 1)))))"

lemma Kscale_ws_parts:
  "Kr \<le> Kscale_ws" "blk_on + for_it_cost \<le> Kscale_ws" "for_exit_cost \<le> Kscale_ws"
  "cost'_narray_new 1 \<le> Kscale_ws" "cost ''shl'' 1 \<le> Kscale_ws"
  "cost ''mul'' 1 \<le> Kscale_ws" "cost ''add'' 1 \<le> Kscale_ws"
  unfolding Kscale_ws_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_ws: "wfR2 Kscale_ws"
  unfolding Kscale_ws_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_Kr wfR2_blk_on)

lemma wscale_pow_width:
  "(2::nat)^r < max_snat LENGTH('l::len2) \<Longrightarrow> r < LENGTH('l)"
proof -
  assume "(2::nat)^r < max_snat LENGTH('l)"
  then have "r < LENGTH('l)-1" by (simp add: max_snat_def)
  then show ?thesis by arith
qed

lemma wscale_capacity_spec:
  assumes r: "r < LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and c: "Suc (k * 2^r) < max_snat LENGTH('l)"
  shows "wscale_capacity TYPE('l) k r \<le> SPECT
    (emb (\<lambda>x. x = Suc (k * 2^r)) (lift_acost (3 *m Kscale_ws)))"
proof -
  have P: "wpub_pow2 TYPE('l) r \<le> SPECT (emb (\<lambda>x. x = 2^r) (lift_acost (1 *m Kscale_ws)))"
  proof -
    have F: "r < LENGTH('l) \<and> (1::nat) << r < max_snat LENGTH('l)"
      using r by (simp only: wpub_shift_one)
    have S: "SPECc2 ''shl'' (<<) (1::nat) r \<le> SPECT
        (emb (\<lambda>x. x = 2^r) (lift_acost (1 *m Kscale_ws)))"
      by (rule specc2_K[OF Kscale_ws_parts(5), where f="(<<)" and a="1::nat" and b=r,
        unfolded wpub_shift_one])
    show ?thesis unfolding wpub_pow2_def by (rule spec_assertK[OF F S])
  qed
  have B: "k * 2^r < max_snat LENGTH('l)" using c by simp
  have C: "k * 2^r + 1 < max_snat LENGTH('l)" using c by simp
  have A: "1+(1+1) = (3::nat)" by simp
  have "wscale_capacity TYPE('l) k r \<le> SPECT
    (emb (\<lambda>x. x = Suc (k * 2^r)) (lift_acost ((1+(1+1)) *m Kscale_ws)))"
    unfolding wscale_capacity_def
    apply (rule spec_bindK[OF P], hypsubst)
    apply (rule spec_assertK[OF B])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_ws_parts(6)]], hypsubst)
    apply (rule spec_assertK[OF C])
    using specc2_K[OF Kscale_ws_parts(7), where f="(+)" and a="k * 2^r" and b=1] by simp
  then show ?thesis unfolding A .
qed

abbreviation "wscale_scratch_ready N c x \<equiv> \<exists>qm.
  x = ((replicate N False,replicate N False,replicate N 0,replicate N 0,map Some (replicate N []),
        replicate N 0,replicate N 0,qm,1),
        (replicate N False,replicate N 0,wmarked (replicate N []),replicate N 0)) \<and>
  brel c qm (replicate c [], Tree.Leaf)"

lemma wscale_alloc_spec:
  assumes N: "N < max_snat LENGTH('l::len2)" and r: "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
    and c: "Suc (k * 2^r) < max_snat LENGTH('l)"
  shows "wscale_alloc TYPE('l) N k r \<le> SPECT
    (emb (wscale_scratch_ready N (Suc (k * 2^r))) (lift_acost ((13 * N + k * 2^r + 18) *m Kscale_ws)))"
proof -
  let ?C = "Suc (k * (2::nat)^r)"
  let ?K = Kscale_ws
  let ?a = "N+1"
  let ?b = "2 * N + 2"
  let ?X = "wscale_scratch_ready N ?C"
  have Q: "wqinit TYPE('l) ?C \<le> SPECT
     (emb (\<lambda>x. brel ?C x (replicate ?C [], Tree.Leaf)) (lift_acost ((?C+1) *m ?K)))"
    by (rule spec_weaken[OF wqinit_spec[OF c]
      acost_le_trans_nat[OF init_cost_le costmult_mono_right[OF Kscale_ws_parts(1)]]])
  have A: "mop_array_new (snat_assn' TYPE('l)) 0 N \<le> SPECT
     (emb (\<lambda>x. x = replicate N 0) (lift_acost (?a *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kscale_ws_parts(4)]])
  have B: "mop_array_new bool1_assn False N \<le> SPECT
     (emb (\<lambda>x. x = replicate N False) (lift_acost (?a *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kscale_ws_parts(4)]])
  have S: "wmsetup_labels TYPE('l) N \<le> SPECT
     (emb (\<lambda>x. x = replicate N 0) (lift_acost (?a *m ?K)))"
    by (rule spec_weaken[OF wmsetup_labels_spec narray_new_K[OF Kscale_ws_parts(4)]])
  have E: "wscale_buckets TYPE('l) N \<le> SPECT
     (emb (\<lambda>x. x = map Some (replicate N [])) (lift_acost (?b *m ?K)))"
    unfolding wscale_buckets_def by (rule wonew_spec[OF N Kscale_ws_parts(2-4)])
  have T: "wscale_alloc TYPE('l) N k r \<le> SPECT
    (emb ?X (lift_acost ((3+((?C+1)+(?a+(?a+(?a+(?a+(?b+(?a+(?a+(?a+(?a+(?b+(?a+0))))))))))))) *m ?K)))"
    unfolding wscale_alloc_def
    apply (rule spec_bindK[OF wscale_capacity_spec[OF r c]], hypsubst)
    apply (rule spec_bindK[OF Q])
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF E], hypsubst)
    apply (rule spec_bindK[OF S], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF B], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF E], hypsubst)
    apply (rule spec_bindK[OF S], hypsubst)
    by (rule spec_retK[where n=0]) simp
  have eq_nat: "3+((Suc x+1)+(?a+(?a+(?a+(?a+(?b+(?a+(?a+(?a+(?a+(?b+(?a+0)))))))))))) =
     13 * N + x + 18" for x :: nat
    unfolding Suc_eq_plus1 by arith
  have eq: "3+((?C+1)+(?a+(?a+(?a+(?a+(?b+(?a+(?a+(?a+(?a+(?b+(?a+0)))))))))))) =
     13 * N + k * 2^r + 18" by (rule eq_nat)
  show ?thesis by (rule T[unfolded eq])
qed



(* Source: ScaleNative/Scale_Workspace.thy *)
section \<open>Allocating a fresh Band workspace for one scale\<close>


text \<open>The graph and tables are passed through unchanged. The caller can keep
  their ownership separately by using the scratch-only allocator, or pass
  the existing configuration linearly when forming the workspace.\<close>

definition wscale_workspace :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wb_config \<Rightarrow> (wb_workspace,ecost) nrest" where
  "wscale_workspace TY k cfg = (case cfg of (gr,revgr,tbl,(r,L,b,N),defs) \<Rightarrow> doN {
     (sh,rt) \<leftarrow> wscale_alloc TY N k r;
     RETURN ((gr,revgr,tbl,(r,L,b,N),defs),sh,rt) })"

sepref_register "wscale_workspace TYPE('l::len2)"

sepref_def wscale_workspace_impl is "uncurry (PR_CONST (wscale_workspace TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wb_config_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_workspace_assn TYPE('l)"
  unfolding PR_CONST_def wscale_workspace_def by sepref

context band_word_ram
begin

lemma wscale_ws_alloc_eq:
  "wscale_workspace TYPE('l::len2) k wb_config_of =
    bindT (wscale_alloc TYPE('l) N k r) (\<lambda>(sh,rt). RETURNT (wb_config_of,sh,rt))"
  unfolding wscale_workspace_def wb_config_of_def Let_def prod.case by (rule refl)

lemma wscale_scratch_rel:
  "wscale_scratch_ready N (Suc RK.K) s \<Longrightarrow> wbws_rel RK.K wb_config_of (tval bws_init) (wb_config_of,s)"
  by (auto simp: wbws_rel_def wsr_def bws_init_val RK.rq_empty_def)

lemma wscale_radix_fit:
  assumes c: "Suc RK.K < max_snat LENGTH('l::len2)"
  shows "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
proof -
  have le: "1 * 2^r \<le> k * (2::nat)^r" by (rule mult_le_mono1) (use k_pos in simp)
  have "(2::nat)^r \<le> RK.K" using le by simp
  also have "\<dots> < max_snat LENGTH('l)" using c by simp
  finally show p: "2^r < max_snat LENGTH('l)" .
  show "r < LENGTH('l)" by (rule wscale_pow_width[OF p])
qed

lemma wscale_alloc_simr:
  assumes F: "N < max_snat LENGTH('l::len2)" "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
    "Suc RK.K < max_snat LENGTH('l)"
  shows "simr (\<lambda>x W. wbws_rel RK.K wb_config_of W (wb_config_of,x))
    (2 *m Kscale_ws) bws_init (wscale_alloc TYPE('l) N k r)"
proof -
  have bound: "x + 18 \<le> (x + 12) * 2" for x :: nat unfolding mult_2_right by arith
  have C: "13 * N + k * 2^r + 18 \<le> ttime bws_init * 2"
    unfolding bws_init(2) by (rule bound)
  show ?thesis unfolding simr_def costmult_assoc
    by (rule spec_moreK[OF spec_postK[OF wscale_alloc_spec[OF F] wscale_scratch_rel] C])
qed

lemma wscale_workspace_simr:
  assumes F: "N < max_snat LENGTH('l::len2)" "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
     "Suc RK.K < max_snat LENGTH('l)"
  shows "simr (\<lambda>x W. wbws_rel RK.K wb_config_of W x)
    (2 *m Kscale_ws) bws_init (wscale_workspace TYPE('l) k wb_config_of)"
proof -
  let ?K = "2 *m Kscale_ws"
  let ?P = "\<lambda>x. wbws_rel RK.K wb_config_of (tval bws_init) x"
  note A = wscale_alloc_simr[OF F, unfolded simr_def]
  have X: "wscale_workspace TYPE('l) k wb_config_of \<le> SPECT
    (emb ?P (lift_acost ((ttime bws_init+0) *m ?K)))"
    unfolding wscale_ws_alloc_eq
    apply (rule spec_bindK[OF A])
    subgoal for x by (cases x) (simp only: prod.case, rule spec_retK[where n=0], assumption)
    done
  show ?thesis unfolding simr_def by (rule X[unfolded add_0_right])
qed

lemmas wscale_alloc_llvm = llvm_costed_refinement[
  OF wscale_alloc_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_alloc_simr[unfolded simr_def]]
lemmas wscale_workspace_llvm = llvm_costed_refinement[
  OF wscale_workspace_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_workspace_simr[unfolded simr_def]]

lemma wscale_workspace_simr_fit:
  assumes n: "N < max_snat LENGTH('l::len2)" and c: "Suc RK.K < max_snat LENGTH('l)"
  shows "simr (\<lambda>x W. wbws_rel RK.K wb_config_of W x)
    (2 *m Kscale_ws) bws_init (wscale_workspace TYPE('l) k wb_config_of)"
  by (rule wscale_workspace_simr[OF n wscale_radix_fit[OF c] c])

lemmas wscale_workspace_llvm_fit = llvm_costed_refinement[
  OF wscale_workspace_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_workspace_simr_fit[unfolded simr_def]]

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wfR2_Kscale_ws band_word_ram.wscale_alloc_llvm
      band_word_ram.wscale_workspace_llvm band_word_ram.wscale_workspace_simr
      band_word_ram.wscale_workspace_llvm_fit}) then
    writeln "The fresh Scale workspace and its timing refinement are oracle-free"
    else error "An oracle was used in the Scale workspace";
\<close>



(* Source: ScaleNative/Scale_Band_Call.thy *)
section \<open>One counted scale calls the recursive LLVM Band program\<close>


definition wscale_vertices :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list,ecost) nrest" where
  "wscale_vertices TY n = nmap TY (snat_assn' TY) 0 n RETURNT"

text \<open>The recursive implementation does not read the termination fuel.
  It reads the vertex array, its length, the increment, and the owned
  workspace. The vertex array is released when the recursion returns it.\<close>

definition wscale_band :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wb_config \<Rightarrow> (wb_exec_out,ecost) nrest" where
  "wscale_band TY k cfg = (case cfg of (gr,revgr,tbl,(r,L,b,N),defs) \<Rightarrow> doN {
     W \<leftarrow> wscale_workspace TY k (gr,revgr,tbl,(r,L,b,N),defs);
     ASSERT (4 < max_snat LENGTH('l) \<and> 4 * N < max_snat LENGTH('l));
     inc \<leftarrow> SPECc2 ''mul'' (*) 4 N;
     vs \<leftarrow> wscale_vertices TY N;
     (vs',ok,ls,W') \<leftarrow> wb_band TY (vs,N,inc,W);
     mop_free vs';
     RETURN (ok,ls,W') })"

sepref_register "wscale_vertices TYPE('l::len2)" "wscale_band TYPE('l::len2)" "wb_band TYPE('l::len2)"

sepref_def wscale_vertices_impl is "PR_CONST (wscale_vertices TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mnat_assn TYPE('l)"
  unfolding PR_CONST_def wscale_vertices_def nmap_def wfor_def nres_bind_left_identity
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_band_impl is "uncurry (PR_CONST (wscale_band TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wb_config_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_exec_out_assn TYPE('l)"
  supply wb_band_refine[sepref_fr_rules]
  unfolding PR_CONST_def wscale_band_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kscale_vert :: "(char list,nat) acost" where
  "Kscale_vert = (mop_array_upd_cost + for_it_cost) + (cost'_narray_new 1 + for_exit_cost)"

lemma wfR2_Kscale_vert: "wfR2 Kscale_vert"
  unfolding Kscale_vert_def for_it_cost_def for_exit_cost_def by simp

lemma wscale_vertices_spec:
  assumes n: "n < max_snat LENGTH('l::len2)"
  shows "wscale_vertices TYPE('l) n \<le> SPECT (emb (\<lambda>x. x = [0..<n])
    (lift_acost ((n+1) *m (2 *m Kscale_vert))))"
proof -
  let ?K = Kscale_vert
  let ?Z = "0 :: (char list,nat) acost"
  let ?I = "[0..<n]"
  have Br: "mop_array_upd_cost + for_it_cost \<le> ?K"
    unfolding Kscale_vert_def by (rule acost_le_add_right_trans[OF acost_le_refl])
  have Al: "cost'_narray_new 1 + for_exit_cost \<le> ?K"
    unfolding Kscale_vert_def by (rule acost_le_add_left)
  have split: "(n+1) *m (cost'_narray_new 1 + for_exit_cost) =
      (n+1) *m cost'_narray_new 1 + (n+1) *m for_exit_cost"
    by (rule costmult_add_distrib)
  have X: "cost'_narray_new n + for_exit_cost \<le> (n+1) *m (cost'_narray_new 1 + for_exit_cost)"
    unfolding split
    by (rule acost_add_mono_nat[OF narray_new_K[OF acost_le_refl] acost_le_scale]) simp
  have Y: "cost'_narray_new n + for_exit_cost \<le> (n+1) *m ?K"
    by (rule acost_le_trans_nat[OF X costmult_mono_right[OF Al]])
  have G: "RETURNT i \<le> SPECT (emb (\<lambda>y. y = id (?I ! i)) (lift_acost ?Z))" if "i<n" for i
  proof -
    have R: "RETURNT i \<le> SPECT (emb (\<lambda>y. y = i) (lift_acost (0 *m ?K)))"
      by (rule spec_retK) (rule refl)
    show ?thesis using R that by simp
  qed
  have M: "sim ?K (tmap 1 id ?I) (wscale_vertices TYPE('l) n)"
    unfolding wscale_vertices_def
  proof (rule tmap_sim[where B="?Z"])
    show "n = length ?I" by simp
    show "n < max_snat LENGTH('l)" by (rule n)
    show "RETURNT i \<le> SPECT (emb (\<lambda>y. y = id (?I ! i)) (lift_acost ?Z))" if "i<n" for i
      by (rule G[OF that])
    show "wfR2 ?Z" by simp
    show "?Z + mop_array_upd_cost + for_it_cost \<le> 1 *m ?K" using Br by simp
    show "cost'_narray_new n + for_exit_cost \<le> (n+1) *m ?K" by (rule Y)
  qed
  have V: "wscale_vertices TYPE('l) n \<le> SPECT (emb (\<lambda>x. x = [0..<n])
    (lift_acost ((2 * n+1) *m ?K)))"
    using M unfolding sim_def by (simp add: tmap_eq mult_2)
  have A: "2 * n+1 \<le> (n+1) * 2" by (simp add: mult_2_right mult_2)
  show ?thesis unfolding costmult_assoc by (rule spec_moreK[OF V A])
qed

definition Kscale_band :: "(char list,nat) acost" where
  "Kscale_band = (2 *m Kscale_ws) + (Kbband + ((2 *m Kscale_vert) + cost ''mul'' 1))"

lemma Kscale_band_parts:
  "2 *m Kscale_ws \<le> Kscale_band" "Kbband \<le> Kscale_band"
  "2 *m Kscale_vert \<le> Kscale_band" "cost ''mul'' 1 \<le> Kscale_band"
  unfolding Kscale_band_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_band: "wfR2 Kscale_band"
  unfolding Kscale_band_def by (simp add: wfR2_Kscale_ws wfR2_Kbband wfR2_Kscale_vert wfR2_costmult)

lemma wb_exec_rel_view:
  assumes W: "wb_exec_rel K cfg (ok,ls,out) p"
  shows "mround_result (ok,ls) = fst p" "fst out = cfg"
    "ok \<Longrightarrow> wbws_rel K cfg (snd p) out"
proof -
  obtain result ws where p: "p = (result,ws)" by (cases p) auto
  have R: "mround_result (ok,ls) = result"
    "if ok then wbws_rel K cfg ws out else wbws_fail cfg out"
    using W by (simp_all add: p wb_exec_rel_def)
  show "mround_result (ok,ls) = fst p" using R(1) by (simp add: p)
  have F: "wbws_fail cfg out" using R(2) by (cases ok) (auto intro: wbws_rel_fail)
  show "fst out = cfg" using F by (simp add: wbws_fail_def)
  show "ok \<Longrightarrow> wbws_rel K cfg (snd p) out" using R(2) by (simp add: p)
qed

context band_word_ram
begin

abbreviation "rband_initial \<equiv> rband (Suc (vo + 4 * N)) [0..<N] (4 * N) (tval bws_init)"

lemma bscale_initial_eq:
  "tval bscale = tval rband_initial"
  "ttime bscale = ttime bws_init + (1 + (1 + ((N+1) + ttime rband_initial)))"
  unfolding bscale_def by (simp_all only: tick_simps)

lemma wb_band_initial_simr:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
    and initial: "wbws_rel RK.K wb_config_of (tval bws_init) x"
  shows "simr (wb_band_rel RK.K wb_config_of [0..<N]) Kbband rband_initial
    (wb_band TYPE('l) ([0..<N],N,4 * N,x))"
proof -
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  have so: "sorted_wrt (<) [0..<N]" by (simp add: sorted_wrt_upt)
  have sv: "set [0..<N] = V" by auto
  have inc: "1 \<le> 4 * N" using npos by simp
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have fuel: "sum ((!) masses) V + 4 * N < Suc (volume + 4 * N)"
    using mass_sum sum_list_distinct_conv_sum_set[of "[0..<N]" "(!) masses"] by (simp add: masses_def atLeast0LessThan)
  have vv: "volume = vo" unfolding ms by (rule vo)
  have M0: "bm B (tval bws_init)" unfolding bws_init_val bm_def by (simp add: R0.wmag_def rq_empty_mag)
  have E0: "bep (tval bws_init) = 1" by (simp add: bws_init_val)
  have tx: "ttime bscale = (13 * N + k * 2^r + 12) + (N + 3) + ttime rband_initial"
    unfolding bscale_def tick_simps using bws_init(2) by (simp del: rband.simps)
  have T0: "tok B (tval bws_init) (ttime rband_initial)"
    using T tx E0 by simp
  have C: "set [0..<N] \<subseteq> V" by (simp only: sv subset_refl)
  have I: "call_inv edges c (set [0..<N]) (4*N)" unfolding sv by (rule inv)
  have F: "sum ((!) masses) (set [0..<N]) + 4 * N < Suc (vo + 4 * N)"
    unfolding sv using fuel unfolding vv .
  have H: "simr (wb_band_rel RK.K wb_config_of [0..<N]) Kbband rband_initial
    (wb_band TYPE('l) ([0..<N],length [0..<N],4 * N,x))"
    by (rule wb_band_simr[OF SQ B W tab mass_len so C inc I F bws_init(1) M0 T0 initial])
  show ?thesis using H by simp
qed

lemma wscale_BC_capacity:
  "BC B \<Longrightarrow> 4 * N \<le> B \<and> Suc RK.K \<le> B"
proof -
  assume C: "BC B"
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  have d: "2 \<le> 4 * N" using npos by simp
  have bc: "R0.bconst B"
    using C unfolding BC_def by (blast intro: d le_refl)
  have "Suc RK.K \<le> B" using bc unfolding R0.bconst_def by simp
  then show ?thesis using C by (simp add: BC_def)
qed

lemma wscale_band_eq:
  "wscale_band TYPE('l::len2) k wb_config_of = doN {
     W \<leftarrow> wscale_workspace TYPE('l) k wb_config_of;
     ASSERT (4 < max_snat LENGTH('l) \<and> 4 * N < max_snat LENGTH('l));
     inc \<leftarrow> SPECc2 ''mul'' (*) 4 N;
     vs \<leftarrow> wscale_vertices TYPE('l) N;
     (vs',ok,ls,W') \<leftarrow> wb_band TYPE('l) (vs,N,inc,W);
     mop_free vs';
     RETURN (ok,ls,W') }"
  unfolding wscale_band_def wb_config_of_def Let_def prod.case by (rule refl)

lemma wscale_band_simr:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  shows "simr (wb_exec_rel RK.K wb_config_of) Kscale_band bscale (wscale_band TYPE('l) k wb_config_of)"
proof -
  let ?K = Kscale_band and ?M = "max_snat LENGTH('l)" and ?P = "wb_exec_rel RK.K wb_config_of"
  have b: "B < ?M" using fit_B[OF W] by linarith
  have D: "4 * N \<le> B" "Suc RK.K \<le> B" using wscale_BC_capacity[OF B] by blast+
  have F: "4 * N < ?M" "Suc RK.K < ?M" using le_less_trans[OF D(1) b] le_less_trans[OF D(2) b] by simp_all
  have nB: "N \<le> 4 * N" by simp
  have N: "N < ?M" by (rule le_less_trans[OF nB F(1)])
  have four: "4 \<le> 4 * N" using npos by simp
  have q: "4 < ?M \<and> 4 * N < ?M" by (rule conjI[OF le_less_trans[OF four F(1)] F(1)])
  have r: "2^r < ?M" by (rule wscale_radix_fit(2)[OF F(2)])
  note A = simr_mono[OF wscale_workspace_simr_fit[OF N F(2)] Kscale_band_parts(1), unfolded simr_def]
  have V: "wscale_vertices TYPE('l) N \<le> SPECT (emb (\<lambda>x. x = [0..<N])
      (lift_acost ((N+1) *m ?K)))"
    by (rule spec_weaken[OF wscale_vertices_spec[OF N] costmult_mono_right[OF Kscale_band_parts(3)]])
  have E: "wb_band TYPE('l) ([0..<N],N,4 * N,x) \<le>
      SPECT (emb (\<lambda>z. wb_band_rel RK.K wb_config_of [0..<N] z (tval rband_initial))
       (lift_acost (ttime rband_initial *m ?K)))"
    if "wbws_rel RK.K wb_config_of (tval bws_init) x" for x
  proof -
    have E: "simr (wb_band_rel RK.K wb_config_of [0..<N]) Kbband rband_initial
        (wb_band TYPE('l) ([0..<N],N,4 * N,x))"
      by (rule wb_band_initial_simr[OF SQ B W r T tab mass_len that])
    show ?thesis by (rule simr_mono[OF E Kscale_band_parts(2), unfolded simr_def])
  qed
  have finish: "(case z of (vs',ok,ls,W') \<Rightarrow> doN { mop_free vs'; RETURN (ok,ls,W') })
      \<le> SPECT (emb (\<lambda>x. ?P x (tval rband_initial)) (lift_acost (0 *m ?K)))"
    if z: "wb_band_rel RK.K wb_config_of [0..<N] z (tval rband_initial)" for z
  proof -
    obtain vs ok ls ws where Z: "z = (vs,ok,ls,ws)" by (cases z rule: prod_cases4)
    have R: "?P (ok,ls,ws) (tval rband_initial)" using z unfolding Z by (simp add: wb_band_rel_def)
    show ?thesis unfolding Z prod.case mop_free_def nres_bind_left_identity
      by (rule spec_retK, rule R)
  qed
  have X: "wscale_band TYPE('l) k wb_config_of \<le> SPECT (emb (\<lambda>x. ?P x (tval rband_initial))
      (lift_acost ((ttime bws_init + (1 + ((N+1) + (ttime rband_initial + 0)))) *m ?K)))"
    unfolding wscale_band_eq
    apply (rule spec_bindK[OF A])
    apply (rule spec_assertK[OF q])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_band_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF V], hypsubst)
    apply (rule spec_bindK[OF E], assumption)
    by (erule finish)
  have cost: "ttime bws_init + (1 + ((N+1) + (ttime rband_initial + 0))) \<le> ttime bscale"
    unfolding bscale_initial_eq(2) by simp
  show ?thesis unfolding simr_def bscale_initial_eq(1) by (rule spec_moreK[OF X cost])
qed

lemmas wscale_band_llvm =
  llvm_costed_refinement[OF wscale_band_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_band_simr[unfolded simr_def]]

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wfR2_Kscale_band
      wb_exec_rel_view band_word_ram.wb_band_initial_simr
      band_word_ram.wscale_band_simr band_word_ram.wscale_band_llvm}) then
    writeln "One scale uses the checked recursive Band program and is oracle-free"
    else error "An oracle was used in the Scale Band bridge";
\<close>



(* Source: ScaleNative/Scale_Band_Bounds.thy *)
section \<open>Bounds for an accepted scaling round\<close>



context band_scaling_ram
begin

lemma wscale_round_band_word:
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
  shows "band_word_ram N st to eid ef et r k kw lt c (costs c) ms vo bL bb btab Tm"
  by (rule word_at) (use ok checked_costs in blast)

lemma wscale_round_capped_mag:
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs (Sb.capped j q))"
  shows "mag (costs (Sb.capped j q)) \<le> 4 * N + 4"
proof -
  let ?C = "costs (Sb.capped j q)"
  have lo: "-2 \<le> z" if "z \<in> set ?C" for z using ok that by (simp add: list_all_iff)
  have hi: "z \<le> 4 * int N + 4" if "z \<in> set ?C" for z
    using that by (auto simp: costs_def Sb.capped_def)
  show ?thesis unfolding mag_list_le[of "?C"]
  proof
    fix z assume z: "z \<in> set ?C"
    show "mag z \<le> 4 * N + 4" using z lo hi by fastforce
  qed
qed

text \<open>These are the three hypotheses consumed by the recursive word
  implementation. They are the estimates used by \<open>band_call_mag\<close>,
  exposed before the magnitude theorem forgets them.\<close>

lemma wscale_round_band_bounds:
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4"
    and B: "Bc \<le> B" "Tb \<le> B"
  shows "band_word_ram.BC N to r k kw (costs c) bL bb Tm B"
    "band_word_ram.SHw r k \<le> 1270 * Suc (Discrete.sqrt bandL)"
    "16 * ttime (band_call (costs c)) + mag (costs c) + 5 * N + 5 \<le> B"
proof -
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm
    by (rule wscale_round_band_word[OF ok])
  have SQ: "Bw.SHw \<le> 1270 * Suc (Discrete.sqrt bandL)" by (rule Bw.SHw_bound[OF rk kwL])
  have C: "Bw.BC B" unfolding Bw.BC_def
  proof (intro conjI allI impI)
    show "4 * N \<le> B" using B(1) unfolding Bc_def by linarith
    have tt: "length (to True) \<le> B" "length (to False) \<le> B"
      using B(1) unfolding Bc_def by linarith+
    show "length (to out) \<le> B" for out using tt by (cases out) simp_all
    show "band_ram.bconst bL N to (costs c) (d div 64) d bb r k kw Tm B"
      if "2 \<le> d" "d \<le> 4 * N" for d
      by (rule bconst_at[OF Bw.ram_at[OF that] that(2) mc B(1)])
  qed
  have r1: "real (ttime Bw.bscale) \<le> 2740 * bill + real (13 * N + 8 * 2^kw + 14)"
    by (rule Bw.band_scale_ram_sqrt(2)[OF rk kwL])
  have r2: "2740 * bill \<le> 2740 * real (3 * 2^25 * volume * bandL^2)"
    using bill_le by (simp del: of_nat_sum)
  have "real (ttime Bw.bscale) \<le> real (Ab + (13 * N + 8 * 2^kw + 14))"
    using r1 r2 unfolding Ab_def by (simp only: of_nat_add of_nat_mult)
  then have tx: "ttime Bw.bscale \<le> Ab + (13 * N + 8 * 2^kw + 14)"
    by (simp only: of_nat_le_iff)
  have T1: "16 * ttime Bw.bscale \<le> 16 * (Ab + (13 * N + 8 * 2^kw + 14))"
    by (rule mult_le_mono2[OF tx])
  have T2: "16 * (Ab + (13 * N + 8 * 2^kw + 14)) + mag (costs c) + 5 * N + 5 \<le> B"
    using mc B(2) unfolding Tb_def by linarith
  show "band_word_ram.BC N to r k kw (costs c) bL bb Tm B" by (rule C)
  show "band_word_ram.SHw r k \<le> 1270 * Suc (Discrete.sqrt bandL)" by (rule SQ)
  show "16 * ttime (band_call (costs c)) + mag (costs c) + 5 * N + 5 \<le> B"
    unfolding band_call_def using T1 T2 by linarith
qed

lemma wscale_round_band_result:
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4" and B: "Bc \<le> B" "Tb \<le> B"
    and y: "fst (tval (band_call (costs c))) = Return ys"
  shows "length ys = N" "mag ys \<le> 2 * N"
  using band_call_mag(2)[OF _ mc B y] ok unfolding checked_costs by blast+

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_scaling_ram.wscale_round_band_word
    band_scaling_ram.wscale_round_capped_mag band_scaling_ram.wscale_round_band_bounds
    band_scaling_ram.wscale_round_band_result})
  then writeln "The accepted scaling round's Band word bounds are oracle-free"
  else error "Unexpected oracle in scaling round bounds";
\<close>



(* Source: ScaleNative/Scale_Band_Round.thy *)
section \<open>Constructing and executing the Band workspace for one scaling round\<close>



definition wscale_band_round :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wmp_csr \<Rightarrow>
    wscale_config_triple \<Rightarrow> wscale_config_triple \<Rightarrow> wscale_config_dims \<Rightarrow> (wb_exec_out,ecost) nrest" where
  "wscale_band_round TY k gr revgr tbl dims0 = doN {
     cfg \<leftarrow> wscale_config TY gr revgr tbl dims0;
     wscale_band TY k cfg }"

sepref_register "wscale_band_round TYPE('l::len2)"

sepref_def wscale_band_round_impl is "uncurry4 (PR_CONST (wscale_band_round TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wmp_csr_assn TYPE('l))\<^sup>d *\<^sub>a (wscale_cfg_triple TYPE('l))\<^sup>d *\<^sub>a
      (wscale_cfg_triple TYPE('l))\<^sup>d *\<^sub>a (wscale_cfg_dims TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wb_exec_out_assn TYPE('l)"
  unfolding PR_CONST_def wscale_band_round_def by sepref

definition Kscale_band_round :: "(char list,nat) acost" where
  "Kscale_band_round = Kscale_cfg + Kscale_band"

lemma wfR2_Kscale_band_round: "wfR2 Kscale_band_round"
  unfolding Kscale_band_round_def by (simp add: wfR2_Kscale_cfg wfR2_Kscale_band)

context band_word_ram
begin

lemma wscale_band_round_simr:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  shows "simr (wb_exec_rel RK.K wb_config_of) Kscale_band_round bscale
    (wscale_band_round TYPE('l) k (st True,to True,eid True,cst)
      (st False,to False,eid False) (lt,ms,btab) (r,bL,bb,N))"
proof -
  have cost: "ttime bws_init \<le> ttime bscale" unfolding bscale_initial_eq(2) by simp
  have CFG: "wscale_config TYPE('l) (st True,to True,eid True,cst) (st False,to False,eid False)
      (lt,ms,btab) (r,bL,bb,N) \<le> SPECT
      (emb (\<lambda>x. x = wb_config_of) (lift_acost (ttime bscale *m Kscale_cfg)))"
    by (rule spec_moreK[OF wscale_config_charged[OF B W] cost])
  note EX = wscale_band_simr[OF SQ B W T tab mass_len, unfolded simr_def]
  show ?thesis unfolding simr_def wscale_band_round_def Kscale_band_round_def costmult_add_distrib
    by (rule spec_bind[OF CFG], hypsubst, rule EX)
qed

lemmas wscale_band_round_llvm =
  llvm_costed_refinement[OF wscale_band_round_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_band_round_simr[unfolded simr_def]]

end

context band_scaling_ram
begin

lemma wscale_round_accepted_simr:
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4"
    and B: "Bc \<le> B" "Tb \<le> B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  defines "cfg \<equiv> ((st True,to True,eid True,costs c),(st False,to False,eid False),
      (lt,ms,btab),(r,bL,bb,N),wscale_cfg_model bL bb)"
  shows "simr (wb_exec_rel RK.K cfg) Kscale_band_round (band_call (costs c))
    (wscale_band_round TYPE('l) k (st True,to True,eid True,costs c)
      (st False,to False,eid False) (lt,ms,btab) (r,bL,bb,N))"
proof -
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm
    by (rule wscale_round_band_word[OF ok])
  note C = wscale_round_band_bounds[OF ok mc B]
  have E: "band_call (costs c) = Bw.bscale" unfolding band_call_def by (rule refl)
  have cfg': "cfg = Bw.wb_config_of"
    unfolding cfg_def Bw.wb_config_of_def wscale_cfg_model_def Let_def by (rule refl)
  show ?thesis unfolding E cfg'
    by (rule Bw.wscale_band_round_simr[OF C(2,1) W C(3)[unfolded E] tab mass_len])
qed

lemmas wscale_round_accepted_llvm =
  llvm_costed_refinement[OF wscale_band_round_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_round_accepted_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wfR2_Kscale_band_round band_word_ram.wscale_band_round_llvm
    band_scaling_ram.wscale_round_accepted_llvm})
  then writeln "The runtime Band round and its accepted scaling call are oracle-free"
  else error "Unexpected oracle in the runtime Band round";
\<close>



(* Source: ScaleNative/Scale_Release_Machine.thy *)
section \<open>Reclaiming scratch storage between scaling rounds\<close>


definition wscale_clear_at :: "('a \<Rightarrow> (unit,ecost) nrest) \<Rightarrow> nat \<Rightarrow> 'a option list
    \<Rightarrow> ('a option list,ecost) nrest" where
  "wscale_clear_at dropf i arr = doN {
     (x,arr) \<leftarrow> mop_oarray_extract arr i;
     dropf x;
     RETURN arr }"

definition wscale_clear :: "'l::len2 itself \<Rightarrow> ('a \<Rightarrow> (unit,ecost) nrest) \<Rightarrow> nat
    \<Rightarrow> 'a option list \<Rightarrow> (unit,ecost) nrest" where
  "wscale_clear TY dropf n arr = doN {
     arr \<leftarrow> wfor TY 0 n (wscale_clear_at dropf) arr;
     mop_oarray_free arr }"

definition wscale_clear_vs :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (unit,ecost) nrest" where
  "wscale_clear_vs TY n arr = wscale_clear TY vforget n arr"

definition wscale_clear_pairs :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list option list
    \<Rightarrow> (unit,ecost) nrest" where
  "wscale_clear_pairs TY n arr = wscale_clear TY wforget n arr"

definition wscale_release :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wb_workspace \<Rightarrow> (wb_config,ecost) nrest" where
  "wscale_release TY k W = (case W of
    ((gr,revgr,tbl,(r,L,b,N),defs),(ua,wa,pa,qa,bk,lab,seen,(qb,hk,hv,hn),epoch),(mb,ix,mm,sq)) \<Rightarrow> doN {
     cap \<leftarrow> wscale_capacity TY k r;
     wscale_clear_vs TY N bk;
     wscale_clear_vs TY N mm;
     wscale_clear_pairs TY cap qb;
     mop_free ua; mop_free wa; mop_free pa; mop_free qa;
     mop_free lab; mop_free seen; mop_free hk; mop_free hv;
     mop_free mb; mop_free ix; mop_free sq;
     RETURN (gr,revgr,tbl,(r,L,b,N),defs) })"

sepref_register "wscale_clear_vs TYPE('l::len2)" "wscale_clear_pairs TYPE('l::len2)" "wscale_release TYPE('l::len2)"

sepref_def wscale_clear_vs_impl is "uncurry (PR_CONST (wscale_clear_vs TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wscale_clear_vs_def wscale_clear_def wscale_clear_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_clear_pairs_impl is "uncurry (PR_CONST (wscale_clear_pairs TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (eoarray_assn (bkt_assn TYPE('l)))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wscale_clear_pairs_def wscale_clear_def wscale_clear_at_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wscale_release_impl is "uncurry (PR_CONST (wscale_release TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wb_workspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_config_assn TYPE('l)"
  unfolding PR_CONST_def wscale_release_def by sepref



(* Source: ScaleNative/Scale_Round_Tail_Machine.thy *)
section \<open>The successful-price or negative-cycle continuation of a scaling round\<close>


type_synonym wscale_tail_out =
  "bool \<times> wscale_config_triple \<times> wscale_config_triple \<times> wscale_config_triple \<times> int list"

abbreviation "wscale_tail_out_assn TY \<equiv> bool1_assn \<times>\<^sub>a wscale_cfg_triple TY
  \<times>\<^sub>a wscale_cfg_triple TY \<times>\<^sub>a wscale_cfg_triple TY \<times>\<^sub>a mlab_assn TY"

definition wscale_round_tail :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> wb_exec_out
      \<Rightarrow> (wscale_tail_out,ecost) nrest" where
  "wscale_round_tail TY k N q x = (case x of (ok,ys,ws) \<Rightarrow> doN {
    ((s',t',e',cs'),bw',tbl',dims,cnst) \<leftarrow> wscale_release TY k ws;
    mop_free cs';
    q' \<leftarrow> MIf ok (wscale_price TY N ys q) (RETURN q);
    mop_free ys;
    RETURN (ok,(s',t',e'),bw',tbl',q') })"

sepref_register "wscale_round_tail TYPE('l::len2)"

sepref_def wscale_round_tail_impl is "uncurry3 (PR_CONST (wscale_round_tail TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d
    *\<^sub>a (wb_exec_out_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wscale_tail_out_assn TYPE('l)"
  unfolding PR_CONST_def wscale_round_tail_def by sepref



(* Source: ScaleNative/Scale_Round_Machine.thy *)


type_synonym wscale_round_sources = "int list \<times> nat list \<times> nat list"
type_synonym wscale_round_data =
  "wscale_config_triple \<times> wscale_config_triple \<times> wscale_config_triple \<times> int list"
type_synonym wscale_round_state = "nat \<times> bool \<times> wscale_round_data"
type_synonym wscale_round_fixed = "int \<times> int \<times> nat \<times> nat \<times> wscale_config_dims"

abbreviation "wscale_round_sources_assn l \<equiv> mlab_assn l \<times>\<^sub>a mnat_assn l \<times>\<^sub>a mnat_assn l"
abbreviation "wscale_round_data_assn l \<equiv> wscale_cfg_triple l \<times>\<^sub>a wscale_cfg_triple l
   \<times>\<^sub>a wscale_cfg_triple l \<times>\<^sub>a mlab_assn l"
abbreviation "wscale_round_state_assn l \<equiv> snat_assn' l \<times>\<^sub>a bool1_assn \<times>\<^sub>a wscale_round_data_assn l"
abbreviation "wscale_round_fixed_assn l \<equiv> sint_assn' l \<times>\<^sub>a sint_assn' l
   \<times>\<^sub>a snat_assn' l \<times>\<^sub>a snat_assn' l \<times>\<^sub>a wscale_cfg_dims l"

text \<open>A kept composite input must remain borrowed componentwise when
  the round already owns each array through its state or input.\<close>

definition wscale_round_prepare_flat ::
  "'l::len2 itself \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> wscale_params \<Rightarrow> nat \<Rightarrow> (nat \<times> bool \<times> int list,ecost) nrest" where
  "wscale_round_prepare_flat TY wl ef et q p m = wscale_round_prepare TY (wl,ef,et,q) p m"

definition wscale_round_prepare_flat_impl where
  "wscale_round_prepare_flat_impl wl ef et q p m = wscale_round_prepare_impl (wl,ef,et,q) p m"

lemmas [llvm_inline] = wscale_round_prepare_flat_impl_def

sepref_register "wscale_round_prepare_flat TYPE('l::len2)"

lemma wscale_round_prepare_flat_refine[sepref_fr_rules]:
  "(uncurry5 wscale_round_prepare_flat_impl,
    uncurry5 (PR_CONST (wscale_round_prepare_flat TYPE('l::len2))))
    \<in> (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
       *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
       *\<^sub>a (wscale_params_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l)"
  apply (rule hfrefI)
  unfolding to_hnr_prod_fst_snd keep_drop_sels hf_pres_fst PR_CONST_def
    wscale_round_prepare_flat_def wscale_round_prepare_flat_impl_def uncurry_def
  subgoal for c a
    using wscale_round_prepare_impl.refine[to_hnr, where
      a="(fst (fst (fst (fst (fst a)))), snd (fst (fst (fst (fst a)))), snd (fst (fst (fst a))), snd (fst (fst a)))"
      and ai="(fst (fst (fst (fst (fst c)))), snd (fst (fst (fst (fst c)))), snd (fst (fst (fst c))), snd (fst (fst c)))"
      and ba="snd (fst a)" and bia="snd (fst c)" and b="snd a" and bi="snd c"]
    unfolding APP_def PR_CONST_def to_hnr_prod_def hn_ctxt_def prod_assn_def
    by (simp only: case_prod_beta fst_conv snd_conv sep_conj_assoc)
  done

definition wscale_round_machine ::
  "'l::len2 itself \<Rightarrow> wscale_round_fixed \<Rightarrow> wscale_round_sources \<Rightarrow> wscale_round_state
    \<Rightarrow> (wscale_round_state,ecost) nrest" where
  "wscale_round_machine TY fixed input state = (case fixed of (a,cap,m,k,(r,L,b,N)) \<Rightarrow>
     case input of (wl,ef,et) \<Rightarrow> case state of (j,active,(s,t,e),bw,tbl,q) \<Rightarrow> doN {
       (j',valid,cs) \<leftarrow> wscale_round_prepare TY (wl,ef,et,q) (a,j,cap) m;
       MIf valid (doN {
          out \<leftarrow> wscale_band_round TY k (s,t,e,cs) bw tbl (r,L,b,N);
          (ok,fw',bw',tbl',q') \<leftarrow> wscale_round_tail TY k N q out;
          RETURN (j',ok,fw',bw',tbl',q') })
         (doN { mop_free cs; RETURN (j',False,(s,t,e),bw,tbl,q) }) })"

sepref_register "wscale_round_machine TYPE('l::len2)"

sepref_def wscale_round_machine_impl is "uncurry2 (PR_CONST (wscale_round_machine TYPE('l::len2)))"
  :: "(wscale_round_fixed_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_round_sources_assn TYPE('l))\<^sup>k
     *\<^sub>a (wscale_round_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wscale_round_state_assn TYPE('l)"
  unfolding PR_CONST_def wscale_round_machine_def wscale_round_prepare_flat_def[symmetric]
  by sepref

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wscale_round_prepare_flat_refine wscale_round_machine_impl.refine}) then
    writeln "The whole scaling-round LLVM refinement is oracle-free"
    else error "An oracle was used in the scaling-round LLVM refinement";
\<close>



(* Source: ScaleNative/Scale_Run_Machine.thy *)


definition wscale_run ::
  "'l::len2 itself \<Rightarrow> wscale_round_fixed \<Rightarrow> wscale_round_sources
    \<Rightarrow> wscale_round_state \<Rightarrow> (wscale_round_state,ecost) nrest" where
  "wscale_run TY fixed input = monadic_WHILEIT (\<lambda>_. True)
    (\<lambda>(j,b,d). doN {
       nz \<leftarrow> SPECc2 ''icmp_slt'' (<) (0::nat) j;
       SPECc2 ''and'' (\<and>) nz b })
    (wscale_round_machine TY fixed input)"

sepref_register "wscale_run TYPE('l::len2)"

sepref_def wscale_run_impl is "uncurry2 (PR_CONST (wscale_run TYPE('l::len2)))"
  :: "(wscale_round_fixed_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_round_sources_assn TYPE('l))\<^sup>k
     *\<^sub>a (wscale_round_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wscale_round_state_assn TYPE('l)"
  unfolding PR_CONST_def wscale_run_def
  apply (annot_snat_const "TYPE('l)")
  by sepref



(* Source: ScaleNative/Scale_Zero_Check.thy *)


definition scale_floor :: "nat \<Rightarrow> int" where
  "scale_floor sh = (if sh=0 then -2 else if sh=1 then -1 else 0)"

text \<open>Checking the lowest admissible integer avoids multiplying an
  input weight by a potentially large power of two.\<close>

lemma scale_floor_exact: "scale_floor sh \<le> x \<longleftrightarrow> 0 \<le> (2::int)^sh * x + 2"
proof (cases "sh=0")
  case True
  then show ?thesis by (simp add: scale_floor_def; linarith)
next
  case False
  note ne = False
  show ?thesis
  proof (cases "sh=1")
    case True
    then show ?thesis using ne unfolding scale_floor_def by (simp; linarith)
  next
    case False
    have sh: "2 \<le> sh" using ne False by presburger
    have P: "(2::int)^2 \<le> 2^sh" by (rule power_increasing[OF sh]) simp
    have A: "scale_floor sh = 0" unfolding scale_floor_def using ne False by simp
    show ?thesis unfolding A
    proof
      assume "0 \<le> x"
      then show "0 \<le> (2::int)^sh * x + 2"
        by (intro add_nonneg_nonneg mult_nonneg_nonneg) simp_all
    next
      assume R: "0 \<le> (2::int)^sh * x + 2"
      show "0 \<le> x"
      proof (rule ccontr)
        assume "\<not> 0 \<le> x"
        then have "x \<le> -1" by simp
        then have "(2::int)^sh * x \<le> 2^sh * (-1)" by (rule mult_left_mono) simp
        then show False using P R by (simp; linarith)
      qed
    qed
  qed
qed

definition wscale_floor :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (int,ecost) nrest" where
  "wscale_floor TY sh = doN {
    ASSERT ((-2::int) \<in> sints LENGTH('l));
    z \<leftarrow> SPECc2 ''icmp_eq'' (=) sh 0;
    MIf z (RETURN (-2::int)) (doN {
      u \<leftarrow> SPECc2 ''icmp_eq'' (=) sh 1;
      MIf u (RETURN (-1::int)) (RETURN (0::int)) }) }"

definition wscale_is_zero ::
  "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (bool,ecost) nrest" where
  "wscale_is_zero TY sh m raw = doN {
     lo \<leftarrow> wscale_floor TY sh; wscale_ge TY m raw lo }"

sepref_register "wscale_floor TYPE('l::len2)" "wscale_is_zero TYPE('l::len2)"

sepref_def wscale_floor_impl is "PR_CONST (wscale_floor TYPE('l::len2))"
  :: "(snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wscale_floor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wscale_is_zero_impl is "uncurry2 (PR_CONST (wscale_is_zero TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
       \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wscale_is_zero_def
  by sepref

definition Kscale_zero :: "(char list,nat) acost" where
  "Kscale_zero = cost ''icmp_eq'' 1 + (cost ''if'' 1 + 4 *m Kscale_ge)"

lemma Kscale_zero_parts:
  "cost ''icmp_eq'' 1 \<le> Kscale_zero" "cost ''if'' 1 \<le> Kscale_zero" "4 *m Kscale_ge \<le> Kscale_zero"
  unfolding Kscale_zero_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_zero: "wfR2 Kscale_zero"
  unfolding Kscale_zero_def by (simp add: wfR2_wscale_ge)

lemma wscale_floor_spec:
  assumes F: "(-2::int) \<in> sints LENGTH('l::len2)"
  shows "wscale_floor TYPE('l) sh \<le> SPECT
    (emb (\<lambda>r. r = scale_floor sh) (lift_acost (4 *m Kscale_zero)))"
proof -
  let ?K = Kscale_zero
  let ?P = "\<lambda>r. r = scale_floor sh"
  have second: "MIf (sh=1) (RETURNT (-1)) (RETURNT 0) \<le> SPECT (emb ?P (lift_acost ((0+1) *m ?K)))"
    if "sh \<noteq> 0"
    by (rule mif_K[OF _ _ Kscale_zero_parts(2)]; rule spec_retK; simp add: scale_floor_def that)
  have E: "(4::nat) = 1+((1+(0+1))+1)" by presburger
  show ?thesis unfolding wscale_floor_def E
    apply (rule spec_assertK[OF F])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_zero_parts(1)]], hypsubst)
    apply (rule mif_K[OF _ _ Kscale_zero_parts(2)])
     apply (rule spec_retK, simp add: scale_floor_def)
    apply (rule spec_bindK[OF specc2_K[OF Kscale_zero_parts(1)]], hypsubst)
    by (rule second)
qed

lemma wscale_is_zero_simr:
  assumes M: "m < max_snat LENGTH('l::len2)" and len: "length raw = m" and F: "(-2::int) \<in> sints LENGTH('l)"
  shows "simr (=) (5 *m Kscale_zero)
    (step (4 * m + n + 1) (list_all (\<lambda>x. 0 \<le> (2::int)^sh*x+2) raw))
    (wscale_is_zero TYPE('l) sh m raw)"
proof -
  let ?K = Kscale_zero
  let ?P = "\<lambda>r. r = list_all (\<lambda>x. 0 \<le> (2::int)^sh*x+2) raw"
  have G: "wscale_ge TYPE('l) m raw (scale_floor sh) \<le>
      SPECT (emb ?P (lift_acost ((m+1) *m (4 *m Kscale_ge))))"
    using wscale_ge_simr[OF M len, where lo="scale_floor sh"]
    by (simp add: simr_def tall_eq scale_floor_exact len)
  have charged: "(m+1) *m (4 *m Kscale_ge) \<le> (m+1) *m ?K"
    by (rule costmult_mono_right[OF Kscale_zero_parts(3)])
  have X: "wscale_is_zero TYPE('l) sh m raw \<le> SPECT
      (emb ?P (lift_acost ((4+(m+1)) *m ?K)))"
    unfolding wscale_is_zero_def
    by (rule spec_bindK[OF wscale_floor_spec[OF F]], hypsubst, rule spec_weaken[OF G charged])
  show ?thesis unfolding simr_def tick_simps costmult_assoc
    by (rule spec_moreK[OF X]) presburger
qed

lemmas wscale_is_zero_llvm =
  llvm_costed_refinement[OF wscale_is_zero_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_is_zero_simr[unfolded simr_def]]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms scale_floor_exact wscale_is_zero_simr wscale_is_zero_llvm})
  then writeln "Zero-potential check refinement is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: ScaleNative/Scale_Zero_CSR.thy *)


lemma scale_weights_arcs:
  assumes C: "csr n st to raw"
  shows "weights (arcs n st to raw) = raw"
proof -
  from C have S: "length st = Suc n" "st ! 0 = 0" "sorted st"
    "st ! n = length raw" unfolding csr_def by auto
  have W: "k \<le> n \<Longrightarrow> weights (arcs k st to raw) = map ((!) raw) [0..<st ! k]" for k
  proof (induction k)
    case 0
    then show ?case by (simp add: arcs_def S(2))
  next
    case (Suc k)
    have Z: "st ! k \<le> st ! Suc k"
      by (rule sorted_nth_mono[OF S(3)]) (use S(1) Suc.prems in simp_all)
    have U: "[0..<st ! Suc k] = [0..<st ! k] @ [st ! k..<st ! Suc k]"
      using upt_add_eq_append[of 0 "st ! k" "st ! Suc k - st ! k"] Z by simp
    have A: "arcs (Suc k) st to raw = arcs k st to raw @
        map (\<lambda>e. (k,to ! e,raw ! e)) [st ! k..<st ! Suc k]"
      by (simp add: arcs_def out_edges_def upt_Suc_append)
    have B: "map (snd \<circ> snd) (map (\<lambda>e. (k,to ! e,raw ! e)) [st ! k..<st ! Suc k])
      = map ((!) raw) [st ! k..<st ! Suc k]" by simp
    show ?case by (simp only: A U map_append Suc.IH[OF Suc_leD[OF Suc.prems]] B)
  qed
  show ?thesis unfolding W[OF order_refl] S(4) by (rule map_nth)
qed

context band_scaling_ram
begin

lemma wscale_zero_csr_simr:
  assumes M: "length raw < max_snat LENGTH('l::len2)" and F: "(-2::int) \<in> sints LENGTH('l)"
  shows "simr (=) (5 *m Kscale_zero) (tcheck_rows ((2::int)^sh) (st True) raw 0 N)
      (wscale_is_zero TYPE('l) sh (length raw) raw)"
proof -
  have W: "weights H.input = raw" by (rule scale_weights_arcs[OF H.rows])
  let ?p = "\<lambda>x. 0 \<le> (2::int)^sh * x + 2"
  have P: "list_all (\<lambda>(u,v,x). ?p x) H.input = list_all ?p (weights H.input)"
    by (auto simp: list_all_iff)
  have L: "length H.input = length raw" using arg_cong[OF W, of length] by (simp only: length_map)
  show ?thesis unfolding input_check[unfolded aE] P W L
    by (rule wscale_is_zero_simr[OF M refl F])
qed

lemmas wscale_zero_csr_llvm =
  llvm_costed_refinement[OF wscale_is_zero_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_zero_csr_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms scale_weights_arcs band_scaling_ram.wscale_zero_csr_llvm})
  then writeln "Zero-potential CSR bridge is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: ScaleNative/Scale_Start.thy *)


definition wscale_int :: "nat \<Rightarrow> (int,ecost) nrest" where
  "wscale_int n = RETURN (int n)"

lemma wscale_int_refine[sepref_fr_rules]:
  "(\<lambda>x. return x,wscale_int) \<in> (snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding wscale_int_def
  supply [simp] = in_br_conv snat_rel_def snat.rel_def sint_rel_def sint.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

definition wscale_start ::
  "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list
    \<Rightarrow> (int \<times> bool \<times> int list,ecost) nrest" where
  "wscale_start TY sh n m raw = doN {
    p \<leftarrow> wpub_pow2 TY sh; a \<leftarrow> wscale_int p;
    ok \<leftarrow> wscale_is_zero TY sh m raw;
    q \<leftarrow> mop_array_new (sint_assn' TY) (0::int) n;
    RETURN (a,ok,q) }"

sepref_register wscale_int "wscale_start TYPE('l::len2)"

sepref_def wscale_start_impl is "uncurry3 (PR_CONST (wscale_start TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (mlab_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wscale_start_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

definition Kscale_start :: "(char list,nat) acost" where
  "Kscale_start = cost ''shl'' 1 + (5 *m Kscale_zero + cost'_narray_new 1)"

lemma Kscale_start_parts:
  "cost ''shl'' 1 \<le> Kscale_start" "5 *m Kscale_zero \<le> Kscale_start" "cost'_narray_new 1 \<le> Kscale_start"
  unfolding Kscale_start_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_start: "wfR2 Kscale_start"
  unfolding Kscale_start_def by (simp add: wfR2_Kscale_zero wfR2_costmult)

context band_scaling_ram
begin

definition scale_start_counted :: "(int \<times> bool \<times> int list) tick" where
  "scale_start_counted = do {
    a \<leftarrow> step 1 ((2::int)^sh);
    ok \<leftarrow> tcheck_rows a (st True) raw 0 N;
    q \<leftarrow> step (N+1) (replicate N (0::int));
    tret (a,ok,q) }"

lemma wscale_start_simr:
  assumes P: "sh < LENGTH('l::len2)" "2^sh < max_snat LENGTH('l)"
    and N: "N < max_snat LENGTH('l)" and M: "length raw < max_snat LENGTH('l)"
    and SIGN: "(-2::int) \<in> sints LENGTH('l)"
  shows "simr (=) Kscale_start scale_start_counted (wscale_start TYPE('l) sh N (length raw) raw)"
proof -
  let ?K = Kscale_start
  let ?c = "tcheck_rows ((2::int)^sh) (st True) raw 0 N"
  have E: "wpub_pow2 TYPE('l) sh \<le> SPECT
      (emb (\<lambda>x. x = 2^sh) (lift_acost (1 *m ?K)))"
    unfolding wpub_pow2_def wpub_shift_one
    by (rule spec_assertK[OF conjI[OF P]])
       (rule specc2_K[OF Kscale_start_parts(1), of "(<<)" "1::nat" sh, unfolded wpub_shift_one])
  have Z: "wscale_is_zero TYPE('l) sh (length raw) raw \<le>
       SPECT (emb (\<lambda>z. z = tval ?c) (lift_acost (ttime ?c *m ?K)))"
    using simr_mono[OF wscale_zero_csr_simr[OF M SIGN] Kscale_start_parts(2)]
    unfolding simr_def .
  have Q: "mop_array_new (sint_assn' TYPE('l)) (0::int) N \<le> SPECT
      (emb (\<lambda>r. r = replicate N (0::int)) (lift_acost ((N+1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kscale_start_parts(3)]])
  have X: "wscale_start TYPE('l) sh N (length raw) raw \<le> SPECT
    (emb (\<lambda>r. r = ((2::int)^sh,tval ?c,replicate N (0::int)))
      (lift_acost ((1+(ttime ?c+((N+1)+0))) *m ?K)))"
    unfolding wscale_start_def wscale_int_def nres_bind_left_identity
    apply (rule spec_bindK[OF E], hypsubst)
    apply (rule spec_bindK[OF Z], hypsubst)
    apply (rule spec_bindK[OF Q], hypsubst)
    by (rule spec_retK) simp
  show ?thesis using X unfolding simr_def scale_start_counted_def tick_simps by simp
qed

lemmas wscale_start_llvm = llvm_costed_refinement[
  OF wscale_start_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wscale_start_simr[unfolded simr_def]]

lemma rresult_start_split:
  "tval rresult = tval (tbind scale_start_counted (\<lambda>(a,ok,q).
    if ok then tret (Some q) else do { j \<leftarrow> step 1 Jv; rrun j q }))"
  "ttime rresult = ttime (tbind scale_start_counted (\<lambda>(a,ok,q).
    if ok then tret (Some q) else do { j \<leftarrow> step 1 Jv; rrun j q }))"
  by (simp_all add: rresult_flat scale_start_counted_def tick_simps)

end



(* Source: ScaleNative/Scale_Result_Machine.thy *)


type_synonym wscale_result_fixed = "nat \<times> nat \<times> nat \<times> nat \<times> int \<times> wscale_config_dims"
type_synonym wscale_result_graph = "wscale_config_triple \<times> wscale_config_triple \<times> wscale_config_triple"
type_synonym wscale_result_out = "bool \<times> wscale_round_data"

abbreviation "wscale_result_fixed_assn l \<equiv> snat_assn' l \<times>\<^sub>a snat_assn' l
   \<times>\<^sub>a snat_assn' l \<times>\<^sub>a snat_assn' l \<times>\<^sub>a sint_assn' l \<times>\<^sub>a wscale_cfg_dims l"
abbreviation "wscale_result_graph_assn l \<equiv> wscale_cfg_triple l \<times>\<^sub>a wscale_cfg_triple l \<times>\<^sub>a wscale_cfg_triple l"
abbreviation "wscale_result_out_assn l \<equiv> bool1_assn \<times>\<^sub>a wscale_round_data_assn l"

definition wscale_result ::
  "'l::len2 itself \<Rightarrow> wscale_result_fixed \<Rightarrow> wscale_round_sources \<Rightarrow> int list
    \<Rightarrow> wscale_result_graph \<Rightarrow> (wscale_result_out,ecost) nrest" where
  "wscale_result TY fixed sources raw graph = (case fixed of (sh,m,k,J,cap,(r,L,b,N)) \<Rightarrow>
    case graph of (fw,bw,tbl) \<Rightarrow> doN {
      (a,zero,q) \<leftarrow> wscale_start TY sh N m raw;
      MIf zero (RETURN (True,fw,bw,tbl,q)) (doN {
         (jl,ok,out) \<leftarrow> wscale_run TY (a,cap,m,k,(r,L,b,N)) sources (J,True,fw,bw,tbl,q);
         RETURN (ok,out) }) })"

sepref_register "wscale_result TYPE('l::len2)"

sepref_def wscale_result_impl is "uncurry3 (PR_CONST (wscale_result TYPE('l::len2)))"
  :: "(wscale_result_fixed_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_round_sources_assn TYPE('l))\<^sup>k
     *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (wscale_result_graph_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wscale_result_out_assn TYPE('l)"
  unfolding PR_CONST_def wscale_result_def
  by sepref



(* Source: PublicFinal/Mikan_Machine.thy *)


definition wpub_mikan_core :: "'l::len2 itself \<Rightarrow> wpub_core_cb" where
  "wpub_mikan_core TY = wpub_core_run TY (wscale_result TY)"

definition wpub_mikan :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list
    \<Rightarrow> (wpub_result,ecost) nrest" where
  "wpub_mikan TY = wpub_entry TY (wpub_mikan_core TY)"

definition mikan_verified_impl where
  "mikan_verified_impl n m src es =
     wpub_entry_impl (wpub_core_run_impl wscale_result_impl) n m src es"

lemma wpub_mikan_core_refine:
  "(uncurry2 (wpub_core_run_impl wscale_result_impl), uncurry2 (PR_CONST (wpub_mikan_core TYPE('l::len2)))) \<in>
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (medge_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding wpub_mikan_core_def
  by (rule wpub_core_run_impl.refine[OF wscale_result_impl.refine])

lemma mikan_verified_refine:
  "(uncurry3 mikan_verified_impl, uncurry3 (PR_CONST (wpub_mikan TYPE('l::len2)))) \<in>
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wpub_arcs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wpub_result_assn TYPE('l)"
  unfolding wpub_mikan_def mikan_verified_impl_def
  by (rule wpub_entry_impl.refine[OF wpub_mikan_core_refine])

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wpub_mikan_core_refine mikan_verified_refine})
  then writeln "Concrete public machine composition is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: FrontWork/Public_Entry_Restore.thy *)


lemma wpub_restore_layout_simr:
  assumes z: "wpub_observe z = Some r" "fst z \<in> {1,2,3}"
    and n: "n < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)" "length mk = n" "length cid = n"
    and J: "\<And>v. fst z = 3 \<Longrightarrow> v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (fst (snd z))"
      "\<And>v. fst z = 3 \<Longrightarrow> v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length (snd (snd z))"
  shows "simr (wpub_entry_rel n) (5 *m Kpub_rest)
    (trestore n mk cid r) (wpub_restore TYPE('l) n mk cid z)"
proof -
  obtain tag src where Z: "z = (tag,src)" by (cases z)
  let ?P = "\<lambda>x. wpub_entry_rel n x (Some (rrestore n mk cid r))"
  let ?C = Kpub_rest
  let ?N = "11*n+3"
  let ?yes = "doN {
          ds \<leftarrow> wpub_restore_dist TYPE('l) n mk cid src;
          wpub_drop_dists TYPE('l) src;
          mop_free mk;
          mop_free cid;
          RETURN (tag,ds) }"
  let ?no = "doN { mop_free mk; mop_free cid; RETURN (tag,src) }"
  have F: "MIf (tag=3) ?yes ?no \<le> SPECT (emb ?P (lift_acost ((?N+1) *m ?C)))"
  proof (rule mif_K[OF _ _ Kpub_rest_parts(7)])
    assume t: "tag=3"
    have fz: "fst z = 3" using Z t by simp
    have D: "wpub_restore_dist TYPE('l) n mk cid src \<le> SPECT
        (emb (wpub_rest_inv mk cid src n n) (lift_acost (?N *m ?C)))"
      by (rule wpub_restore_dist_spec[OF n(1,3,4) J(1)[OF fz, unfolded Z snd_conv] J(2)[OF fz, unfolded Z snd_conv]])
    have R: "r = Distances (map (wpub_project src) [0..<length (fst src)])"
      using z(1) unfolding Z t wpub_observe_def prod.case by simp
    have properties: "?P (tag,ds)" if I: "wpub_rest_inv mk cid src n n ds" for ds
    proof -
      have L: "wpub_result_layout n (tag,ds)"
        using I unfolding t wpub_result_layout_def wpub_rest_inv_def fst_conv snd_conv by simp
      have S: "wpub_observe (tag,ds) = Some (rrestore n mk cid r)"
        unfolding t R by (rule wpub_restore_dist_observe[OF I J(1)[OF fz, unfolded Z snd_conv]])
      show ?thesis unfolding wpub_entry_rel_def using L S by blast
    qed
    have "?yes \<le> SPECT (emb ?P (lift_acost ((?N+0) *m ?C)))"
      unfolding wpub_drop_dists_ret mop_free_def nres_bind_left_identity
      by (rule spec_bindK[OF D], rule spec_retK[where n=0], rule properties)
    then show "?yes \<le> SPECT (emb ?P (lift_acost (?N *m ?C)))" by simp
  next
    assume t: "tag \<noteq> 3"
    have tags: "tag=1 \<or> tag=2" using z(2) unfolding Z fst_conv using t by auto
    have "?P (tag,src)" using z(1) tags unfolding Z wpub_entry_rel_def wpub_result_layout_def wpub_observe_def prod.case
      by (auto simp: rrestore_def)
    then show "?no \<le> SPECT (emb ?P (lift_acost (?N *m ?C)))"
      unfolding mop_free_def nres_bind_left_identity by (rule spec_retK)
  qed
  have c: "1 + ((?N+1)+0) \<le> (3*n+1)*5" by presburger
  show ?thesis unfolding simr_def Z wpub_restore_def prod.case trestore_eq tick_simps costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF n(2)])
     apply (rule spec_bindK[OF specc2_K[OF Kpub_rest_parts(6)]], hypsubst)
     apply (rule spec_bindK[OF F])
     apply (rule spec_retK[where n=0], assumption)
    by (rule c)
qed

lemma wpub_restore_layout_call_simr:
  assumes z: "wpub_core_rel (length ns) z r"
    and n: "n < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)" "length mk = n"
    and D: "distinct ns" and R: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and M: "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
  shows "simr (wpub_entry_rel n) (5 *m Kpub_rest)
    (trestore n mk (tval (tcid n ns)) r) (wpub_restore TYPE('l) n mk (tval (tcid n ns)) z)"
proof (rule wpub_restore_layout_simr[OF wpub_core_rel_shape(1,2)[OF z] n tpub_cid_len])
  fix v assume t: "fst z = 3" and v: "v < n" "mk ! v"
  show "tval (tcid n ns) ! v < length (fst (snd z))"
    unfolding wpub_core_rel_shape(3)[OF z t] by (rule tpub_cid_guard[OF D R M v])
next
  fix v assume t: "fst z = 3" and v: "v < n" "mk ! v"
  show "tval (tcid n ns) ! v < length (snd (snd z))"
    unfolding wpub_core_rel_shape(4)[OF z t] by (rule tpub_cid_guard[OF D R M v])
qed



(* Source: FrontWork/Public_Entry_Spec.thy *)
section \<open>Composing the public refinement with the compact core contract\<close>



definition Kpub_entry0 :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kpub_entry0 K = Kpub_input + (Kpub_prep + (Kpub_condense +
     (Kdown_free + (5 *m Kpub_rest + (K + (cost'_narray_new 1 + cost ''if'' 1))))))"

lemma Kpub_entry0_parts:
  "Kpub_input \<le> Kpub_entry0 K" "Kpub_prep \<le> Kpub_entry0 K" "Kpub_condense \<le> Kpub_entry0 K"
  "Kdown_free \<le> Kpub_entry0 K" "5 *m Kpub_rest \<le> Kpub_entry0 K" "K \<le> Kpub_entry0 K"
  "cost'_narray_new 1 \<le> Kpub_entry0 K" "cost ''if'' 1 \<le> Kpub_entry0 K"
  unfolding Kpub_entry0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kpub_entry :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kpub_entry K = 3 *m Kpub_entry0 K"

lemma wfR2_Kpub_entry:
  assumes "wfR2 K"
  shows "wfR2 (Kpub_entry K)"
  unfolding Kpub_entry_def Kpub_entry0_def
  using assms by (simp add: wfR2_costmult wfR2_Kpub_input wfR2_Kpub_prep wfR2_Kpub_condense
      wfR2_Kdown_free wfR2_Kpub_restore)

lemma wpub_rejected_spec:
  "wpub_rejected TYPE('l::len2) \<le> SPECT
    (emb (\<lambda>x. wpub_entry_rel n x None) (lift_acost (2 *m Kpub_entry0 K)))"
proof -
  let ?K = "Kpub_entry0 K"
  have Z0: "cost'_narray_new 0 \<le> (0+1) *m ?K" by (rule narray_new_K[OF Kpub_entry0_parts(7)])
  have C: "cost'_narray_new 0 \<le> 1 *m ?K"
    using Z0 by simp
  have M: "mop_array_new bool1_assn False 0 \<le> SPECT
     (emb (\<lambda>r. r = []) (lift_acost (1 *m ?K)))"
    by (rule spec_postK[OF spec_weaken[OF array_new_spec C]]) simp
  have Z: "wmsetup_labels TYPE('l) 0 \<le> SPECT
     (emb (\<lambda>r. r = []) (lift_acost (1 *m ?K)))"
    by (rule spec_postK[OF spec_weaken[OF wmsetup_labels_spec C]]) simp
  have Q: "wpub_entry_rel n (0,[],[]) None"
    by (simp add: wpub_entry_rel_def wpub_result_layout_def wpub_observe_def)
  have X: "wpub_rejected TYPE('l) \<le> SPECT
     (emb (\<lambda>x. wpub_entry_rel n x None) (lift_acost ((1+(1+0)) *m ?K)))"
    unfolding wpub_rejected_def
    by (rule spec_bindK[OF M], hypsubst, rule spec_bindK[OF Z], hypsubst, rule spec_retK[where n=0], rule Q)
  have E: "1+(1+0) = (2::nat)" by simp
  show ?thesis by (rule X[unfolded E])
qed

text \<open>The caller supplies only the full core's refinement on the compact
  graph produced by this input. The front end does not assume the core
  succeeds. Tags for cycle and overflow are restored unchanged.\<close>

lemma wpub_entry_valid_spec:
  assumes V: "valid_unbounded_input n A s" and m: "m = length A"
    and fit: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)"
    and H: "\<And>ns. unbounded_compaction n A s ns \<Longrightarrow>
       simr (wpub_core_rel (length ns)) K (rcore_answer (weighted_records A ns) (length ns))
          (core (length ns) (length (weighted_records A ns)) (weighted_records A ns))"
  shows "wpub_entry_valid TYPE('l) core n m s A \<le> SPECT
    (emb (\<lambda>x. wpub_entry_rel n x (tval (tpub_entry_valid n A s)))
      (lift_acost ((ttime (tpub_entry_valid n A s) + (n+1)) *m Kpub_entry0 K)))"
proof -
  let ?K = "Kpub_entry0 K"
  let ?T = "tpub_entry_valid n A s"
  let ?P = "tpub_prepare n A s"
  have n: "n < max_snat LENGTH('l)" using fit(1) by presburger
  obtain ns mk adj where p: "tval ?P = (ns,mk,adj)"
    and nc: "unbounded_compaction n A s ns" and dst: "distinct ns"
    and range: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
    and mk: "length mk = n" "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns"
    and adj: "length adj = n"
       "\<And>u. u < n \<Longrightarrow> adj ! u = map (\<lambda>(_,v,z). (v,z)) (filter (\<lambda>a. fst a = u) A)"
    by (rule tpub_prepare_ready[OF V]) blast
  let ?D = "tpub_condense n ns adj"
  obtain cid cs where d: "tval ?D = (cid,cs)" by (cases "tval ?D") auto
  have ci: "cid = tval (tcid n ns)"
    using arg_cong[OF d, of fst] unfolding tpub_condense_def by (simp only: tick_simps fst_conv)
  have cS: "fst (snd (tval ?D)) = weighted_records A ns"
    by (rule tpub_condense_core_ready(4)[OF nc dst range adj(2)]) (rule reflexive)?
  have C: "fst cs = weighted_records A ns" using cS unfolding d by simp
  let ?N = "length ns"
  let ?cs = "fst cs"
  let ?R = "rcore_answer ?cs ?N"
  let ?r = "tval ?R"
  let ?F = "trestore n mk cid ?r"
  note E = tpub_entry_valid_exact[OF p d refl]
  have P: "wpub_prepare TYPE('l) n m s A \<le> SPECT
      (emb (\<lambda>x. x = (ns,mk,map Some adj)) (lift_acost (ttime ?P *m ?K)))"
    using simr_mono[OF wpub_prepare_simr[OF V m fit(1)] Kpub_entry0_parts(2)]
    unfolding simr_def p wpub_prepare_rel_def prod.case .
  have D: "wpub_condense TYPE('l) n ns (map Some adj) \<le> SPECT
      (emb (\<lambda>x. x = (map Some adj,?N,cid,length ?cs,?cs)) (lift_acost (ttime ?D *m ?K)))"
    using simr_mono[OF wpub_condense_ready[OF V p fit(1)] Kpub_entry0_parts(3)]
    unfolding simr_def d fst_conv snd_conv .
  have G: "wdown_free TYPE('l) n (map Some adj) \<le> SPECT
      (emb (\<lambda>x. x = n) (lift_acost ((n+1) *m ?K)))"
    by (rule spec_weaken[OF wdown_free_spec[OF adj(1)[symmetric] n] costmult_mono_right[OF Kpub_entry0_parts(4)]])
  have R: "core ?N (length ?cs) ?cs \<le> SPECT
      (emb (\<lambda>x. wpub_core_rel ?N x ?r) (lift_acost (ttime ?R *m ?K)))"
    unfolding C by (rule simr_mono[OF H[OF nc] Kpub_entry0_parts(6), unfolded simr_def])
  have F: "wpub_restore TYPE('l) n mk cid z \<le> SPECT
      (emb (\<lambda>x. wpub_entry_rel n x (tval ?F)) (lift_acost (ttime ?F *m ?K)))"
    if "wpub_core_rel ?N z ?r" for z
    unfolding ci
    by (rule simr_mono[OF wpub_restore_layout_call_simr[OF that n fit(2) mk(1) dst range mk(2)]
        Kpub_entry0_parts(5), unfolded simr_def])
  have X: "wpub_entry_valid TYPE('l) core n m s A \<le> SPECT
      (emb (\<lambda>x. wpub_entry_rel n x (tval ?F))
        (lift_acost ((ttime ?P + (ttime ?D + (0 + ((n+1) + (ttime ?R + ttime ?F))))) *m ?K)))"
    unfolding wpub_entry_valid_def mop_free_def nres_bind_left_identity
    apply (rule spec_bindK[OF P], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF D], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF vforget_K])
    apply (rule spec_bindK[OF G])
    apply (rule spec_bindK[OF R])
    by (rule F)
  have units: "ttime ?P + (ttime ?D + (0 + ((n+1) + (ttime ?R + ttime ?F)))) =
      ttime ?T + (n+1)" unfolding E(2) by presburger
  show ?thesis by (rule X[unfolded E(1)[symmetric] units])
qed

lemma wpub_entry_simr_fit:
  assumes m: "m = length A"
    and fit: "2 * (length A + 2 * n) + 1 < max_snat LENGTH('l::len2)" "3 < max_snat LENGTH('l)"
    and H: "\<And>ns. unbounded_compaction n A s ns \<Longrightarrow>
       simr (wpub_core_rel (length ns)) K (rcore_answer (weighted_records A ns) (length ns))
          (core (length ns) (length (weighted_records A ns)) (weighted_records A ns))"
  shows "simr (wpub_entry_rel n) (Kpub_entry K) (rpublic n A s)
    (wpub_entry TYPE('l) core n m s A)"
proof -
  let ?K = "Kpub_entry0 K"
  let ?I = "tinput n A s"
  let ?B = "tpub_entry_valid n A s"
  let ?T = "tpub_entry n A s"
  let ?v = "valid_unbounded_input n A s"
  let ?q = "if ?v then ttime ?B + (n+1) else 2"
  let ?P = "\<lambda>x. wpub_entry_rel n x (tval ?T)"
  have mfit: "m < max_snat LENGTH('l)" using fit(1) unfolding m by presburger
  have VT: "tval ?I = ?v" by (simp only: tinput_eq tick_simps)
  have I: "wpub_input TYPE('l) n m s A \<le> SPECT
      (emb (\<lambda>x. x = ?v) (lift_acost (ttime ?I *m ?K)))"
    by (rule simr_mono[OF wpub_input_simr[OF m mfit, where n=n and s=s]
        Kpub_entry0_parts(1), unfolded simr_def VT])
  have branched: "MIf ?v (wpub_entry_valid TYPE('l) core n m s A) (wpub_rejected TYPE('l))
      \<le> SPECT (emb ?P (lift_acost ((?q+1) *m ?K)))"
  proof (rule mif_K[OF _ _ Kpub_entry0_parts(8)])
    assume v: ?v
    have eq: "tval ?T = tval ?B" unfolding tpub_entry_def tick_simps VT if_P[OF v] by (rule refl)
    show "wpub_entry_valid TYPE('l) core n m s A \<le> SPECT (emb ?P (lift_acost (?q *m ?K)))"
      unfolding if_P[OF v] eq
      by (rule wpub_entry_valid_spec[where core=core and K=K, OF v m fit]) (erule H)
  next
    assume v: "\<not> ?v"
    have eq: "tval ?T = None" unfolding tpub_entry_def tick_simps VT if_not_P[OF v] by (rule refl)
    show "wpub_rejected TYPE('l) \<le> SPECT (emb ?P (lift_acost (?q *m ?K)))"
      unfolding if_not_P[OF v] eq by (rule wpub_rejected_spec)
  qed
  have X: "wpub_entry TYPE('l) core n m s A \<le> SPECT
       (emb ?P (lift_acost ((ttime ?I + (?q+1)) *m ?K)))"
    unfolding wpub_entry_def by (rule spec_bindK[OF I], hypsubst, rule branched)
  have T: "ttime ?T = ttime ?I + (if ?v then ttime ?B else 0)"
    unfolding tpub_entry_def by (cases ?v; simp only: tick_simps VT if_True if_False)
  have i2: "2 \<le> ttime ?I" unfolding tinput_eq tick_simps by simp
  have C: "ttime ?I + (?q+1) \<le> ttime ?T * 3"
  proof (cases ?v)
    case True
    show ?thesis unfolding T if_P[OF True]
      using i2 tpub_entry_valid_dfs_charge[of n A s] by presburger
  next
    case False
    show ?thesis unfolding T if_not_P[OF False] using i2 by presburger
  qed
  show ?thesis unfolding simr_def Kpub_entry_def costmult_assoc tpub_entry_exact(1,2)[symmetric]
    by (rule spec_moreK[OF X C])
qed

lemma wpub_entry_simr:
  assumes m: "m = length A"
    and W: "2 ^ 62 * (n + length A + mag A + 2) ^ 4 < max_snat LENGTH('l::len2)"
    and H: "\<And>ns. unbounded_compaction n A s ns \<Longrightarrow>
       simr (wpub_core_rel (length ns)) K (rcore_answer (weighted_records A ns) (length ns))
          (core (length ns) (length (weighted_records A ns)) (weighted_records A ns))"
  shows "simr (wpub_entry_rel n) (Kpub_entry K) (rpublic n A s)
    (wpub_entry TYPE('l) core n m s A)"
  by (rule wpub_entry_simr_fit[where core=core and K=K, OF m tpub_entry_word_fit(1,4)[OF W]]) (erule H)

lemmas wpub_entry_fit_llvm =
  llvm_costed_refinement[OF wpub_entry_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_entry_simr_fit[unfolded simr_def]]

lemmas wpub_entry_llvm =
  llvm_costed_refinement[OF wpub_entry_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wpub_entry_simr[unfolded simr_def]]

lemma wpub_entry_public_result:
  assumes R: "wpub_entry_rel n x (tval (rpublic n A s))"
  shows "wpub_observe x = band_public n A s"
    "fst x = wpub_result_tag (band_public n A s)"
    "wpub_observe x = Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r"
    "fst x = 3 \<Longrightarrow> length (fst (snd x)) = n \<and> length (snd (snd x)) = n"
proof -
  have obs: "wpub_observe x = tval (rpublic n A s)" using R unfolding wpub_entry_rel_def by blast
  show "wpub_observe x = band_public n A s" unfolding obs by (rule rpublic_spec(1))
  show "fst x = wpub_result_tag (band_public n A s)"
    unfolding rpublic_spec(1)[symmetric] by (rule wpub_entry_rel_tag[OF R])
  show "wpub_observe x = Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r" unfolding obs by (rule rpublic_word_ram(2))
  show "fst x = 3 \<Longrightarrow> length (fst (snd x)) = n \<and> length (snd (snd x)) = n"
    using R unfolding wpub_entry_rel_def wpub_result_layout_def by blast
qed

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wpub_entry_llvm wpub_entry_fit_llvm wpub_entry_simr wpub_entry_public_result
    wpub_entry_rel_tag tpub_entry_exact tpub_entry_word_fit wfR2_Kpub_entry})
  then writeln "The public front-to-core interface is oracle-free"
  else error "Unexpected oracle in the public front-to-core interface";
\<close>



(* Source: CoreWork/Public_Core_Run.thy *)


definition wcore_scale_rel :: "wcore_scale_graph \<Rightarrow> wcore_scale_out \<Rightarrow> int list option \<Rightarrow> bool" where
  "wcore_scale_rel g x q \<longleftrightarrow> (case x of (ok,fw,bw,tbl,p) \<Rightarrow>
     (fw,bw,tbl)=g \<and> wpub_scale_opt_rel (ok,p) q)"

definition Kcore_cap :: "(char list,nat) acost" where
  "Kcore_cap = cost ''mul'' 1 + cost ''add'' 1"

definition Kcore_cont :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kcore_cont K = Kcore_cap + (K + Kpub_finish)"

definition Kpub_core_run :: "(char list,nat) acost \<Rightarrow> (char list,nat) acost" where
  "Kpub_core_run K = Kpub_core_init + 6 *m Kcore_cont K"

lemma wfR2_Kcore_cont: "wfR2 K \<Longrightarrow> wfR2 (Kcore_cont K)"
  unfolding Kcore_cont_def Kcore_cap_def by (simp add: wfR2_Kpub_finish)

lemma wfR2_Kpub_core_run: "wfR2 K \<Longrightarrow> wfR2 (Kpub_core_run K)"
  unfolding Kpub_core_run_def by (simp add: wfR2_Kpub_core_init wfR2_Kcore_cont wfR2_costmult)

lemma Kcore_cont_parts:
  "Kcore_cap \<le> Kcore_cont K" "K \<le> Kcore_cont K" "Kpub_finish \<le> Kcore_cont K"
  unfolding Kcore_cont_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wcore_run_cap_simr:
  assumes W: "4*N+4 < max_snat LENGTH('l::len2)"
  shows "simr (=) Kcore_cap (step 2 (4*int N+4)) (wcore_run_cap TYPE('l) N)"
proof -
  let ?K = Kcore_cap
  let ?M = "max_snat LENGTH('l)"
  have P: "4<?M \<and> 4*N<?M" using W by presburger
  have U: "cost ''mul'' 1 \<le> ?K" "cost ''add'' 1 \<le> ?K"
    unfolding Kcore_cap_def by (rule acost_le_add_nat, rule acost_le_add_left)
  have A: "wcore_add TYPE('l) (4*N) 4 \<le>
       SPECT (emb (\<lambda>r. r=4*N+4) (lift_acost (1 *m ?K)))"
    by (rule wcore_add_simr[OF W U(2), unfolded simr_def tick_simps])
  have X: "wcore_run_cap TYPE('l) N \<le>
      SPECT (emb (\<lambda>r. r=4*int N+4) (lift_acost ((1+(1+0)) *m ?K)))"
    unfolding wcore_run_cap_def
    apply (rule spec_assertK[OF P])
    apply (rule spec_bindK[OF specc2_K[OF U(1)]], hypsubst)
    apply (rule spec_bindK[OF A], hypsubst)
    unfolding Radix_W.wint_def
    by (rule spec_retK) simp
  have e: "1+(1+0)=(2::nat)" by simp
  show ?thesis unfolding simr_def tick_simps by (rule X[unfolded e])
qed

lemma wcore_free_sources_ret: "wcore_free_sources TY x = RETURN ()"
  unfolding wcore_free_sources_def mop_free_def nres_bind_left_identity by (cases x) auto

lemma wcore_free_fin_ret: "wcore_free_fin TY x = RETURN ()"
  unfolding wcore_free_fin_def mop_free_def nres_bind_left_identity by (cases x) auto

lemma wcore_free_triple_ret: "wcore_free_triple TY x = RETURN ()"
  unfolding wcore_free_triple_def mop_free_def nres_bind_left_identity by (cases x) auto

lemma wpub_finish_core_rel: "wpub_finish_rel N x y \<Longrightarrow> wpub_core_rel N x y"
  unfolding wpub_finish_rel_def wpub_core_rel_def wpub_entry_rel_def wpub_result_layout_def by auto

lemma wpub_after_init_simr:
  assumes W: "4*N+4 < max_snat LENGTH('l::len2)"
    and P: "1 \<le> ttime p"
    and S: "simr (wcore_scale_rel ((fs,fd,fi),bw,(lt,ms,bt))) K p
      (scale (sb,m,r,J,4*int N+4,(r,L,b,N)) (wl,ef,et) raw ((fs,fd,fi),bw,(lt,ms,bt)))"
    and F: "\<And>q. tval p = Some q \<Longrightarrow>
      wpub_finish_fit TYPE('l) M (N,m,sb,ch) (fs,fd,raw,Tl) q"
  shows "simr (wpub_core_rel N) (6 *m Kcore_cont K) (tbind p (tpub_finish N fs fd raw Tl sb ch))
    (wpub_after_init TYPE('l) scale N m
      ((ef,et,wl,(fs,fd,fi),bw,raw),(Wb,kw,ch,sb,J,r,lt,Tl),(ms,v,bt,L,b)))"
proof -
  let ?G = "tpub_finish N fs fd raw Tl sb ch"
  let ?A = "wpub_after_init TYPE('l) scale N m
      ((ef,et,wl,(fs,fd,fi),bw,raw),(Wb,kw,ch,sb,J,r,lt,Tl),(ms,v,bt,L,b))"
  let ?C = "Kcore_cont K"
  let ?p = "\<lambda>q. tbind (step 3 ()) (\<lambda>_. ?G q)"
  let ?T = "tbind (step 2 (4*int N+4)) (\<lambda>_. tbind p ?p)"
  let ?g = "((fs,fd,fi),bw,(lt,ms,bt))"
  let ?rel = "wpub_finish_rel N"
  note CAP = simr_mono[OF wcore_run_cap_simr[OF W] Kcore_cont_parts(1)]
  note SS = simr_mono[OF S Kcore_cont_parts(2)]
  have C: "simr ?rel ?C ?T ?A"
    unfolding wpub_after_init_def prod.case nres_bind_left_identity wcore_free_sources_ret wcore_free_fin_ret
      wcore_free_triple_ret mop_free_def f_nres_bind_right_identity
    apply (rule wfinish_bind[OF CAP])
    apply (simp only: tick_simps)
    apply (rule simr_bind[OF SS])
    subgoal premises XX for x
  proof -
    have X: "wcore_scale_rel ?g x (tval p)" by (rule XX)
    obtain ok fs' fd' fi' bw' tbl' q where xx: "x=(ok,(fs',fd',fi'),bw',tbl',q)" by (cases x) auto
    have eq: "fs'=fs" "fd'=fd" "fi'=fi" "bw'=bw" "tbl'=(lt,ms,bt)"
      using X unfolding wcore_scale_rel_def xx wpub_scale_opt_rel_def by simp_all
    have Q: "tval p = (if ok then Some q else None)"
      using X unfolding wcore_scale_rel_def xx wpub_scale_opt_rel_def by simp
    have V: "ok \<Longrightarrow> wpub_finish_fit TYPE('l) M (N,m,sb,ch) (fs,fd,raw,Tl) q"
      by (rule F) (simp only: Q if_True)
    have E: "ttime (?G (tval p))+3 = 3+ttime (?G (tval p))" by (rule add.commute)
    have A: "simr ?rel ?C (?p (tval p)) (wpub_core_finish TYPE('l) (N,m,sb,ch) (fs,fd,raw,Tl) ok q)"
      unfolding simr_def tick_simps
      by (rule spec_weaken[OF wpub_core_finish_spec[OF Q V, unfolded E]
            costmult_mono_right[OF Kcore_cont_parts(3)]])
    show ?thesis unfolding xx eq prod.case by (rule A)
  qed
    done
  have V: "tval ?T = tval (tbind p ?G)" by simp
  have L: "1\<le>t \<Longrightarrow> 2+(t+(3+u)) \<le> (t+u)*6" for t u :: nat by presburger
  have T: "ttime ?T \<le> ttime (tbind p ?G)*6" unfolding tick_simps by (rule L[OF P])
  have R: "simr ?rel (6 *m ?C) (tbind p ?G) ?A"
    unfolding simr_def costmult_assoc by (rule spec_moreK[OF C[unfolded simr_def V] T])
  show ?thesis by (rule simr_rel[OF R wpub_finish_core_rel])
qed

lemma wpub_core_run_simr:
  assumes I: "simr (=) Kpub_core_init (tpub_core_init cs N) (wpub_core_init TYPE('l::len2) N m cs)"
    and C: "simr (wpub_core_rel N) (6 *m Kcore_cont K)
       (tpub_core_finish N (tval (tpub_core_init cs N)))
       (wpub_after_init TYPE('l) scale N m (tval (tpub_core_init cs N)))"
  shows "simr (wpub_core_rel N) (Kpub_core_run K) (rcore_answer cs N) (wpub_core_run TYPE('l) scale N m cs)"
proof -
  have a: "Kpub_core_init \<le> Kpub_core_run K" unfolding Kpub_core_run_def by (rule acost_le_add_nat)
  have b: "6 *m Kcore_cont K \<le> Kpub_core_run K" unfolding Kpub_core_run_def by (rule acost_le_add_left)
  note I' = simr_mono[OF I a]
  note C' = simr_mono[OF C b]
  have R: "simr (wpub_core_rel N) (Kpub_core_run K)
       (tbind (tpub_core_init cs N) (tpub_core_finish N)) (wpub_core_run TYPE('l) scale N m cs)"
    unfolding wpub_core_run_def
    by (rule wfinish_bind[OF I']) (rule C')
  have v: "tval (rcore_answer cs N) = tval (tbind (tpub_core_init cs N) (tpub_core_finish N))"
    by (rule rcore_answer_from_init(1))
  have t: "ttime (rcore_answer cs N) = ttime (tbind (tpub_core_init cs N) (tpub_core_finish N))"
    by (rule rcore_answer_from_init(2))
  show ?thesis unfolding simr_def v t by (rule R[unfolded simr_def])
qed

lemmas wpub_core_run_llvm = llvm_costed_refinement[OF
  wpub_core_run_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wpub_core_run_simr[unfolded simr_def]]

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_after_init_simr wpub_core_run_simr wpub_core_run_llvm wfR2_Kpub_core_run})
    then writeln "Public core driver and typed Scale callback composition are oracle-free"
    else error "Core driver has oracle dependencies";
\<close>



(* Source: CoreWork/Public_Core_Budget.thy *)
section \<open>Explicit bounds for the compact scaling and finishing budgets\<close>



context unbounded_compaction
begin

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT by (rule compact_rows(1))

lemma rcore_compact_scale_locale:
  "band_scaling_ram rN rst rto rid (tails C) (targets C) rW rraw edgeweight rT rr rr rkw (level_table rr (2 ^ rkw))
    (btab_dp (Suc rvol)) rvol (weights C) (word_rows.masses rN rst) rvol (band_levels rvol) (band_bits rvol)
    S.H.G.saved (rH - S.H.G.saved) (bits rW + (rH - S.H.G.saved))"
proof (intro band_scaling_ram.intro[OF compact_rows(1)] nat_keys.intro band_scaling_ram_axioms.intro)
  show "0 < rr" by simp
  show "rkw \<le> rr * rr" using Suc_sqrt_power2_gt[of rkw] by (simp add: power2_eq_square)
  show "rN < 2 ^ rkw" by (rule less_two_power_bits)
  show "\<And>x. x \<le> rvol \<Longrightarrow> btab_dp (Suc rvol) ! x = bits x" using btab_dp[of "Suc rvol"] by simp
  show "S.volume \<le> rvol" using rvol by simp
  show "rr = Discrete.sqrt rkw + 1" "rr = Discrete.sqrt rkw + 1" by simp_all
  have "rkw \<le> bits S.volume" using n_le_vol rvol by (intro bits_mono) simp
  also have "\<dots> \<le> S.bandL" by (rule bits_le_levels)
  finally show "rkw \<le> S.bandL" .
  show "length (weights C) = length (tails C)" by simp
  show "\<And>i. i < length (tails C) \<Longrightarrow> weights C ! i = edgeweight (tails C ! i) (targets C ! i)"
  proof -
    fix i assume i: "i < length (tails C)"
    obtain u v z where c: "C ! i = (u, v, z)" by (cases "C ! i")
    have "(u, v, z) \<in> set C" using nth_mem[of i C] i c by simp
    then show "weights C ! i = edgeweight (tails C ! i) (targets C ! i)" using arc_rep c i by simp
  qed
qed (use rvol in simp_all)

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw "level_table rr (2 ^ rkw)"
    "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol "band_levels rvol" "band_bits rvol"
    S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
  by (rule rcore_compact_scale_locale)

text \<open>The public magnitude proof needs these bounds internally. Expose
  them also for the additional temporary fields in the LLVM refinement.\<close>

lemma rcore_compact_budgets:
  "R.Bsc \<le> 2331316494607000000 * rY ^ 4"
  "R.Bd \<le> 100 * rY ^ 4"
  "R.Bcore (2 ^ rH) \<le> 2 ^ 62 * rY ^ 4"
  "R.QJ \<le> 16 * rY ^ 3"
  "R.Sd \<le> 4 * rY ^ 2"
proof -
  define Y where "Y = rY"
  define y4 where "y4 = Y ^ 4"
  let ?M = "4611686018427387904 * Y ^ 4"
  have e62: "(2::nat) ^ 62 = 4611686018427387904" by simp
  have N0: "0 < rN" using ns by simp
  have Y1: "1 \<le> Y" unfolding Y_def by simp
  have Y2: "1 \<le> Y ^ 2" using Y1 by simp
  have Yy: "Y \<le> y4" unfolding y4_def using power_increasing[of 1 4 Y] Y1 by simp
  have y1: "1 \<le> y4" using Y1 Yy by linarith
  have pw: "a \<le> c * Y ^ i \<Longrightarrow> i \<le> 4 \<Longrightarrow> a \<le> c * y4" for a c i unfolding y4_def using pup[OF Y1] by blast
  have nY: "rN \<le> Y" "length C \<le> Y" "mag (weights C) \<le> Y" unfolding Y_def by simp_all
  have nN: "rN \<le> y4" using nY Yy by linarith
  have WY: "rW \<le> Y" unfolding Y_def by (rule rW_le)
  have Wp: "0 < rW" by (rule weight_extent(1))
  have kwN: "bits rN \<le> rN" by (rule bits_le)
  have p4: "2 ^ rH \<le> 4 * rN" by (rule bits_pow_le[OF N0])
  have p2: "2 ^ rkw \<le> 2 * rN" by (rule two_power_bits[OF N0])
  have rrb: "rr \<le> rH" using sqrt_le[of rkw] by simp
  have rrY: "rr \<le> Y" using rrb kwN nY(1) Y1 unfolding Y_def by simp
  have prr0: "2 ^ rr \<le> (2::nat) ^ rH" by (rule power_increasing[OF rrb]) simp
  have prr: "2 ^ rr \<le> 4 * rN" using prr0 p4 by linarith
  have vY: "rvol + 1 \<le> 2 * Y" using vol_le unfolding Y_def by simp
  have vS: "S.volume = rvol" by (rule rvol[symmetric])

  text \<open>The band divider.\<close>
  have Lb: "S.bandL = (2 ^ S.bandb) ^ 8" by (simp add: band_levels_def)
  have b1: "1 \<le> S.bandb" by (simp add: band_bits_def)
  note BC = band_consts[OF b1 Lb]
  have LY: "S.bandL \<le> 512 * Y ^ 1"
  proof -
    have l1: "S.bandL \<le> 256 * Suc (bits S.volume)" by (rule band_levels_le)
    have l2: "bits S.volume \<le> S.volume" by (rule bits_le)
    have l3: "bits S.volume + 1 \<le> 2 * Y" using l2 vY unfolding vS by linarith
    have "256 * Suc (bits S.volume) \<le> 512 * Y"
    proof -
      obtain x where x: "x = bits S.volume" by blast
      have "x + 1 \<le> 2 * Y" using l3 unfolding x .
      then have "256 * Suc x \<le> 512 * Y" by simp
      then show ?thesis unfolding x .
    qed
    then show ?thesis using l1 by simp
  qed
  have L2: "S.bandL * S.bandL \<le> 262144 * Y ^ 2" by (rule pmul[OF LY LY]) simp_all
  have L3: "S.bandL * (S.bandL * S.bandL) \<le> 134217728 * Y ^ 3" by (rule pmul[OF LY L2]) simp_all
  have LL: "S.bandL ^ 2 \<le> 262144 * Y ^ 2" using L2 by (simp add: power2_eq_square)
  have G: "R.bGs \<le> 8192 * Y ^ 1" using BC(1) LY by linarith
  have NN: "Suc R.bNs \<le> 2621441 * Y ^ 2" using BC(2) L2 Y2 by linarith
  have "R.bNs \<le> 2621440 * Y ^ 2" using BC(2) L2 by linarith
  then have NN0: "R.bNs \<le> 2621440 * y4" by (rule pw) simp
  have "band_divider.bS S.bandL S.bandb \<le> 85899345920 * Y ^ 3" using BC(3) L3 by linarith
  then have SS: "band_divider.bS S.bandL S.bandb \<le> 85899345920 * y4" by (rule pw) simp
  have "band_divider.bH S.bandL S.bandb \<le> 204800 * Y ^ 1" using BC(4) LY by linarith
  then have HH: "band_divider.bH S.bandL S.bandb \<le> 204800 * y4" by (rule pw) simp
  have "band_divider.hS S.bandL S.bandb \<le> 6710886400 * Y ^ 2" using BC(5) L2 by linarith
  then have hh: "band_divider.hS S.bandL S.bandb \<le> 6710886400 * y4" by (rule pw) simp

  text \<open>The terms of \<open>Bc\<close>.\<close>
  have f1: "Suc (rr * 2 ^ rr) \<le> 5 * y4"
  proof -
    have a: "rr \<le> 1 * Y ^ 1" "2 ^ rr \<le> 4 * Y ^ 1" using rrY prr nY by simp_all
    have "rr * 2 ^ rr \<le> 4 * Y ^ 2" by (rule pmul[OF a]) simp_all
    then have "rr * 2 ^ rr \<le> 4 * y4" using pw[of _ 4 2] by simp
    then show ?thesis using y1 by linarith
  qed
  have f2: "2 ^ rkw \<le> 2 * y4" using p2 nN by linarith
  have f3: "length (rto True) \<le> y4" "length (rto False) \<le> y4" using len_to[of True] len_to[of False] nY Yy by linarith+
  have f5: "4 * (rvol + 1) * (rvol + 1) \<le> 16 * y4"
  proof -
    have a: "4 * (rvol + 1) \<le> 8 * Y ^ 1" "rvol + 1 \<le> 2 * Y ^ 1" using vY by simp_all
    have "4 * (rvol + 1) * (rvol + 1) \<le> 16 * Y ^ 2" by (rule pmul[OF a]) simp_all
    then show ?thesis using pw[of _ 16 2] by simp
  qed
  have f6: "Suc rN * (4 * R.bGs * Suc R.bNs) \<le> 171798757376 * y4"
  proof -
    have a1: "Suc rN \<le> 2 * Y ^ 1" using nY Y1 by simp
    have a2: "4 * R.bGs \<le> 32768 * Y ^ 1" using G by linarith
    have a3: "4 * R.bGs * Suc R.bNs \<le> 85899378688 * Y ^ 3" by (rule pmul[OF a2 NN]) simp_all
    show ?thesis unfolding y4_def by (rule pmul[OF a1 a3]) simp_all
  qed
  have hBc: "R.Bc \<le> 17592186044416 * y4" unfolding R.Bc_def using f1 f2 f3 f5 f6 NN0 SS HH hh nN y1 by linarith

  text \<open>The band budgets.\<close>
  have hAb: "R.Ab \<le> 144607769285099520 * y4"
  proof -
    have c1: "3 * 2 ^ 25 * S.volume \<le> (3 * 2 ^ 25 * 2) * Y ^ 1" using vS vY by simp
    have c2: "3 * 2 ^ 25 * S.volume * S.bandL ^ 2 \<le> 52776558133248 * Y ^ 3" by (rule pmul[OF c1 LL]) simp_all
    have c3: "3 * 2 ^ 25 * S.volume * S.bandL ^ 2 \<le> 52776558133248 * y4" by (rule pw[OF c2]) simp
    show ?thesis unfolding R.Ab_def using c3 by linarith
  qed
  have hTb: "R.Tb \<le> 2313724308561593100 * y4" unfolding R.Tb_def distrib_left using hAb nN f2 y1 by linarith

  text \<open>The scaling loop and the decoding.\<close>
  have sh: "R.sh \<le> rH" by simp
  have psh0: "2 ^ R.sh \<le> (2::nat) ^ rH" by (rule power_increasing[OF sh]) simp
  have psh: "2 ^ R.sh \<le> 4 * Y ^ 1" using psh0 p4 nY by simp
  have pW: "2 ^ bits rW \<le> 2 * Y ^ 1" using two_power_bits[OF Wp] WY by simp
  have J: "2 ^ R.Sb.J \<le> 8 * Y ^ 2"
  proof -
    show ?thesis unfolding power_add R.shE by (rule pmul[OF pW psh]) simp_all
  qed
  have J4: "2 ^ R.Sb.J \<le> 8 * y4" by (rule pw[OF J]) simp
  have wsh: "mag (weights C) * 2 ^ R.sh \<le> 4 * y4"
  proof -
    have a: "mag (weights C) \<le> 1 * Y ^ 1" using nY by simp
    have b: "mag (weights C) * 2 ^ R.sh \<le> 4 * Y ^ 2" by (rule pmul[OF a psh]) simp_all
    show ?thesis by (rule pw[OF b]) simp
  qed
  have QJ: "2 * rN * 2 ^ R.Sb.J \<le> 16 * y4"
  proof -
    have a: "2 * rN \<le> 2 * Y ^ 1" using nY by simp
    have b: "2 * rN * 2 ^ R.Sb.J \<le> 16 * Y ^ 3" by (rule pmul[OF a J]) simp_all
    show ?thesis by (rule pw[OF b]) simp
  qed
  have hBsc: "R.Bsc \<le> 2331316494607000000 * y4" unfolding R.Bsc_def using hBc hTb J4 nN wsh QJ y1 by linarith
  have Sd: "rN * (R.Sd + 2) \<le> 6 * y4"
  proof -
    have r: "mag rraw \<le> 1 * Y ^ 1" using raw_mag nY by simp
    have a: "2 ^ R.sh * mag rraw \<le> 4 * Y ^ 2" by (rule pmul[OF psh r]) simp_all
    have b: "R.Sd + 2 \<le> 6 * Y ^ 2" using a Y2 unfolding R.Sd_def by linarith
    have c: "rN \<le> 1 * Y ^ 1" using nY by simp
    have d: "rN * (R.Sd + 2) \<le> 6 * Y ^ 3" by (rule pmul[OF c b]) simp_all
    show ?thesis by (rule pw[OF d]) simp
  qed
  have stm: "mag (rst True) \<le> y4" using st_mag[of True] nY Yy by linarith
  have hBd: "R.Bd \<le> 100 * y4" unfolding R.Bd_def R.QJ_def using Sd QJ nN stm y1 by linarith
  have MT: "2 ^ rH \<le> 4 * y4" using p4 nN by linarith
  have hcore: "R.Bcore (2 ^ rH) \<le> ?M" unfolding R.Bcore_def R.QJ_def y4_def[symmetric] using hBsc hBd QJ MT nN y1 by linarith

  show "R.Bsc \<le> 2331316494607000000 * rY ^ 4" using hBsc unfolding y4_def Y_def .
  show "R.Bd \<le> 100 * rY ^ 4" using hBd unfolding y4_def Y_def .
  show "R.Bcore (2 ^ rH) \<le> 2 ^ 62 * rY ^ 4" using hcore unfolding Y_def e62 .
  have two: "2 * rN \<le> 2 * Y ^ 1" using nY by simp
  show "R.QJ \<le> 16 * rY ^ 3" unfolding R.QJ_def Y_def[symmetric]
    by (rule pmul[OF two J]) simp_all
  have rm: "mag rraw \<le> 1 * Y ^ 1" using raw_mag nY by simp
  show "R.Sd \<le> 4 * rY ^ 2" unfolding R.Sd_def Y_def[symmetric]
    by (rule pmul[OF psh rm]) simp_all
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms unbounded_compaction.rcore_compact_budgets})
  then writeln "Compact scale and finish budget bounds are oracle-free"
  else error "Unexpected oracle in compact budget bounds";
\<close>



(* Source: FrontWork/Public_Core_Input_Bounds.thy *)


abbreviation "wpub_size n A \<equiv> n + length A + mag A + 2"
abbreviation "wpub_budget n A \<equiv> (2::nat)^62 * wpub_size n A ^ 4"


context unbounded_compaction
begin

lemma wpub_compact_input_sizes:
  "rN \<le> n" "length C \<le> length A" "rY \<le> wpub_size n A"
proof -
  let ?es = "erase_weights A"
  obtain seen ord where I: "dfs_inv ([],seen,ord)" by (rule dfs_final) blast
  have S: "set ns = set seen" using reached dfs_reachable(6)[OF I] by simp
  have view: "set ns \<subseteq> {..<n}" using I unfolding S dfs_inv_def prod.case by auto
  have "rN = card (set ns)" by (rule sym, rule distinct_card[OF ns(1)])
  also have "\<dots> \<le> card {..<n}" by (rule card_mono[OF _ view]) simp
  finally show N: "rN \<le> n" by simp
  let ?keys = "map (\<lambda>(u,v,w). (u,v)) (records ns)"
  let ?trans = "\<lambda>(u,v,w). (compact_id ns u,compact_id ns v)"
  let ?in = "map ?trans ?es"
  have subset: "set ?keys \<subseteq> set ?in"
  proof
    fix uv assume "uv \<in> set ?keys"
    then obtain i j w where rec: "(i,j,w) \<in> set (records ns)" "uv = (i,j)" by auto
    then obtain v where h: "i < length ns" "v \<in> set (heads (ns ! i))" "j = compact_id ns v"
      by (auto simp: record_iff)
    obtain a where A: "(ns ! i,v,a) \<in> set ?es" using h(2) unfolding head_iff by blast
    have "uv = ?trans (ns ! i,v,a)" unfolding rec(2) h(3) prod.case compact_id_nth[OF ns(1) h(1)] by (rule refl)
    then show "uv \<in> set ?in" using A by (simp only: set_map imageI)
  qed
  have "length C = length (records ns)" by (simp add: weighted_records_def)
  also have "\<dots> = card (set ?keys)" using distinct_card[OF record_keys[OF ns(1) reached]] by simp
  also have "\<dots> \<le> card (set ?in)" by (rule card_mono[OF _ subset]) simp
  also have "\<dots> \<le> length ?es" using card_length[of ?in] by simp
  finally show M: "length C \<le> length A" by (simp add: erase_weights_def)
  show "rY \<le> wpub_size n A" by (rule add_right_mono[OF add_mono[OF add_mono[OF N M] weights_mag]])
qed

end



(* Source: FrontWork/Public_Word_Envelope.thy *)
section \<open>Explicit word-width conditions for the public LLVM solver\<close>




text \<open>The counted magnitude theorem is quartic. We allow the LLVM
  Band premises to cube that envelope, including their additive slack.\<close>

definition wpub_wide :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> bool" where
  "wpub_wide TY n A \<longleftrightarrow> (2::nat)^189 * wpub_size n A ^ 12 < max_snat LENGTH('l)"

lemma wpub_wide_from_bits:
  assumes W: "190 + 12 * bits (wpub_size n A) \<le> LENGTH('l::len2)"
  shows "wpub_wide TYPE('l) n A"
proof -
  let ?x = "wpub_size n A"
  let ?b = "bits ?x"
  have X: "?x < (2::nat)^?b" by (rule less_two_power_bits)
  have b: "?x ^ 12 < ((2::nat)^?b) ^ 12"
    by (rule power_strict_mono[OF X]) simp_all
  have "(2::nat)^189 * ?x ^ 12 < 2^189 * (2^?b)^12"
    by (rule mult_strict_left_mono[OF b]) simp
  also have "\<dots> = 2^(189+12*?b)"
    by (simp only: power_mult[symmetric] power_add[symmetric] mult.commute)
  also have "\<dots> \<le> max_snat LENGTH('l)"
    unfolding max_snat_def by (rule power_increasing) (use W in presburger, simp)
  finally show ?thesis unfolding wpub_wide_def .
qed

lemma wpub_budget_linear:
  "512 * wpub_size n A \<le> wpub_budget n A"
proof -
  let ?x = "wpub_size n A"
  have x: "1 \<le> ?x" by simp
  have X: "?x^1 \<le> ?x^4" by (rule power_increasing[OF _ x]) simp
  have Q: "?x \<le> ?x^4" using X by simp
  show ?thesis by (rule mult_le_mono[OF _ Q]) simp_all
qed

lemma wpub_budget_cube:
  assumes W: "wpub_wide TYPE('l::len2) n A"
  shows "(wpub_budget n A + 8) * (wpub_budget n A + 8) * (wpub_budget n A + 8) < max_snat LENGTH('l)"
proof -
  let ?x = "wpub_size n A"
  let ?B = "wpub_budget n A"
  have x1: "1 \<le> ?x" by simp
  have hx: "512*1 \<le> 512 * ?x" by (rule mult_le_mono2[OF x1])
  have "8 \<le> (512*1::nat)" by simp
  then have big: "8 \<le> ?B" by (rule le_trans[OF _ le_trans[OF hx wpub_budget_linear]])
  have D: "?B + 8 \<le> 2 * ?B" unfolding mult_2 by (rule add_left_mono[OF big])
  have "(?B+8) * (?B+8) * (?B+8) \<le> (2*?B)*(2*?B)*(2*?B)"
    by (intro mult_le_mono D)
  also have "\<dots> = (2 * ?B)^3" by (simp add: power3_eq_cube)
  also have "\<dots> = (2^63 * ?x^4)^3" by (simp only: mult.assoc[symmetric]) simp
  also have "\<dots> = (2::nat)^189 * ?x^12" by (simp only: power_mult_distrib power_mult[symmetric]) simp
  also have "\<dots> < max_snat LENGTH('l)" using W unfolding wpub_wide_def .
  finally show ?thesis .
qed

lemma wpub_wide_linear:
  assumes "wpub_wide TYPE('l::len2) n A"
  shows "wpub_budget n A < max_snat LENGTH('l)"
proof -
  have A: "b \<le> 6 * b + 5" for b :: nat by presburger
  show ?thesis by (rule le_less_trans[OF A shape_cube_fit(1)[OF wpub_budget_cube[OF assms]]])
qed

context unbounded_compaction
begin

lemma wpub_compact_init_width:
  assumes W: "wpub_budget n A < max_snat LENGTH('l::len2)"
  shows "2 * (length C + 2 * rN) + 1 < max_snat LENGTH('l)"
    "rW < max_snat LENGTH('l)" "band_levels (rN + 2 * length C) < max_snat LENGTH('l)"
proof -
  let ?x = "wpub_size n A"
  let ?D = "rN + 2 * length C"
  let ?M = "max_snat LENGTH('l)"
  note C = wpub_compact_input_sizes
  have L: "512 * ?x < ?M" by (rule le_less_trans[OF wpub_budget_linear W])
  have rows: "2 * (length C + 2 * rN) + 1 \<le> 4 * ?x" using C(1,2) by presburger
  have four: "4 * ?x \<le> 512 * ?x" by (rule mult_le_mono1) simp
  show "2 * (length C + 2 * rN) + 1 < ?M" by (rule le_less_trans[OF le_trans[OF rows four] L])
  have one: "?x \<le> 512 * ?x" using mult_le_mono1[of "1::nat" 512 ?x] by simp
  show "rW < ?M" by (rule le_less_trans[OF le_trans[OF rW_le le_trans[OF C(3) one]] L])
  have D: "Suc (bits ?D) \<le> 2 * ?x" using C(1,2) bits_le[of ?D] by presburger
  have "band_levels ?D \<le> 256 * Suc (bits ?D)" by (rule band_levels_le)
  also have "\<dots> \<le> 256 * (2 * ?x)" by (rule mult_le_mono2[OF D])
  also have "\<dots> = 512 * ?x" by (simp only: mult.assoc[symmetric])
  also have "\<dots> < ?M" by (rule L)
  finally show "band_levels ?D < ?M" .
qed

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw "level_table rr (2 ^ rkw)"
    "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol "band_levels rvol" "band_bits rvol"
    S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
  by (rule rcore_compact_scale_locale)

lemma wpub_compact_linear_budgets:
  "R.Bsc \<le> wpub_budget n A" "R.Bcore (2^rH) \<le> wpub_budget n A"
proof -
  have Y: "rY ^ 4 \<le> wpub_size n A ^ 4" by (rule power_mono[OF wpub_compact_input_sizes(3)]) simp
  have b: "2331316494607000000 \<le> (2::nat)^62" by simp
  show "R.Bsc \<le> wpub_budget n A"
    by (rule le_trans[OF rcore_compact_budgets(1) mult_le_mono[OF b Y]]; simp)
  show "R.Bcore (2^rH) \<le> wpub_budget n A"
    by (rule le_trans[OF rcore_compact_budgets(3) mult_le_mono2[OF Y]])
qed

lemma wpub_compact_scale_fit:
  assumes W: "wpub_wide TYPE('l::len2) n A"
  shows "R.Bsc \<le> wpub_budget n A"
    "(wpub_budget n A+8)*(wpub_budget n A+8)*(wpub_budget n A+8) < max_snat LENGTH('l)"
    "R.Bcore (2^rH) \<le> wpub_budget n A" "wpub_budget n A < max_snat LENGTH('l)"
  by (rule wpub_compact_linear_budgets(1), rule wpub_budget_cube[OF W],
      rule wpub_compact_linear_budgets(2), rule wpub_wide_linear[OF W])

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wpub_wide_from_bits wpub_budget_cube
    unbounded_compaction.wpub_compact_init_width unbounded_compaction.wpub_compact_scale_fit})
  then writeln "Public executable word-width conditions are oracle-free"
  else error "Unexpected oracle in public word-width conditions";
\<close>



(* Source: ScaleNative/Scale_Loop_Model.thy *)


type_synonym scale_loop_state = "nat \<times> int list option"

definition scale_loop_cond :: "scale_loop_state \<Rightarrow> bool" where
  "scale_loop_cond s \<longleftrightarrow> 0 < fst s \<and> snd s \<noteq> None"

context band_scaling_ram
begin

text \<open>The machine loop reuses the shift multiplier. Its while
  condition spends the counted tick that reconstructed this multiplier
  in each recursive round. One final test remains, charged to the
  surrounding result initialization pass.\<close>

definition scale_round_rest :: "nat \<Rightarrow> int list \<Rightarrow> int list option tick" where
  "scale_round_rest j q = do {
     _ \<leftarrow> step 1 ((2::int)^j);
     cs \<leftarrow> step (12 * length ef + 1) (costs (Sb.capped j ((!) q)));
     ok \<leftarrow> tall 1 (\<lambda>z. -2 \<le> z) cs;
     if \<not> ok then tret None else do {
       b \<leftarrow> band_call cs;
       (case fst b of NegCycle \<Rightarrow> tret None
          | Return ys \<Rightarrow> step (3 * N + 1) (Some (map (\<lambda>v. 2 * q ! v + ys ! v) [0..<N]))) } }"

lemma rrun_round_rest:
  fixes j :: nat and q :: "int list"

  defines "p \<equiv> (do {
     _ \<leftarrow> step 1 ((2::int)^sh);
     res \<leftarrow> scale_round_rest j q;
     case res of None \<Rightarrow> tret None | Some x \<Rightarrow> rrun j x })"
  shows "tval (rrun (Suc j) q) = tval p" "ttime (rrun (Suc j) q) = ttime p"
  unfolding p_def
  by (simp only: rrun_Suc scale_round_rest_def tall_eq tick_simps capped_costs; simp add: costs_def split: mresult.split)+

definition scale_loop_step :: "scale_loop_state \<Rightarrow> scale_loop_state tick" where
  "scale_loop_step s = (case s of (j,q) \<Rightarrow> case q of
     None \<Rightarrow> tret (0,None)
     | Some u \<Rightarrow> tbind (scale_round_rest (j-1) u) (\<lambda>r. tret (j-1,r)))"

lemma scale_loop_run:
  "while_option scale_loop_cond (\<lambda>s. tval (scale_loop_step s)) (j,q) \<noteq> None"
proof (induction j arbitrary: q)
  case 0
  show ?case by (subst while_option_unfold) (simp add: scale_loop_cond_def)
next
  case (Suc j)
  show ?case
  proof (cases q)
    case None
    then show ?thesis by (subst while_option_unfold) (simp add: scale_loop_cond_def)
  next
    case (Some q')
    have Y: "scale_loop_cond (Suc j,Some q')" by (simp add: scale_loop_cond_def)
    have S: "tval (scale_loop_step (Suc j,Some q')) = (j,tval (scale_round_rest j q'))"
      by (simp add: scale_loop_step_def)
    show ?thesis unfolding Some
      apply (subst while_option_unfold)
      unfolding if_P[OF Y] S
      by (rule Suc.IH)
  qed
qed

lemma scale_loop_none:
  "tval (twhile 1 scale_loop_cond scale_loop_step (j,None)) = (j,None)"
  "ttime (twhile 1 scale_loop_cond scale_loop_step (j,None)) = 1"
  by (rule twhile_unfold(3,4)[OF scale_loop_run]; simp add: scale_loop_cond_def)+

lemma scale_loop_exact0:
  "snd (tval (twhile 1 scale_loop_cond scale_loop_step (j,Some q))) = tval (rrun j q) \<and>
   ttime (twhile 1 scale_loop_cond scale_loop_step (j,Some q)) = ttime (rrun j q) + 1"
proof (induction j arbitrary: q)
  case 0
  have n: "\<not> scale_loop_cond (0,Some q)" by (simp add: scale_loop_cond_def)
  show ?case unfolding twhile_unfold(3,4)[OF scale_loop_run n] rrun.simps(1) by simp
next
  case (Suc j)
  have Y: "scale_loop_cond (Suc j,Some q)" by (simp add: scale_loop_cond_def)
  let ?p = "scale_round_rest j q"
  have V: "tval (scale_loop_step (Suc j,Some q)) = (j,tval ?p)"
    by (simp add: scale_loop_step_def)
  have T: "ttime (scale_loop_step (Suc j,Some q)) = ttime ?p"
    by (simp add: scale_loop_step_def)
  note U = twhile_unfold(1,2)[OF scale_loop_run Y, where c=1]
  show ?case
    unfolding U V T rrun_round_rest
    by (cases "tval ?p"; simp only: tick_simps scale_loop_none option.case snd_conv
        Suc.IH[THEN conjunct1] Suc.IH[THEN conjunct2]; simp add: add.assoc)
qed

lemmas scale_loop_exact = scale_loop_exact0[THEN conjunct1] scale_loop_exact0[THEN conjunct2]

end



(* Source: ScaleNative/Scale_Loop_Control.thy *)


type_synonym 's wscale_loop_state = "nat \<times> bool \<times> 's"

definition wscale_loop_cond :: "'s wscale_loop_state \<Rightarrow> (bool,ecost) nrest" where
  "wscale_loop_cond s = (case s of (j,b,d) \<Rightarrow> doN {
    nz \<leftarrow> SPECc2 ''icmp_slt'' (<) (0::nat) j;
    SPECc2 ''and'' (\<and>) nz b })"

definition wscale_loop ::
  "('s wscale_loop_state \<Rightarrow> ('s wscale_loop_state,ecost) nrest)
    \<Rightarrow> 's wscale_loop_state \<Rightarrow> ('s wscale_loop_state,ecost) nrest" where
  "wscale_loop bodyfn = monadic_WHILEIT (\<lambda>_. True) wscale_loop_cond bodyfn"

definition wscale_loop_rel ::
  "(nat \<Rightarrow> int list \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> int list option \<Rightarrow> bool)
       \<Rightarrow> 's wscale_loop_state \<Rightarrow> scale_loop_state \<Rightarrow> bool" where
  "wscale_loop_rel I R t s \<longleftrightarrow> (case t of (j,b,d) \<Rightarrow> case s of (k,q) \<Rightarrow>
    j = k \<and> b = (q \<noteq> None) \<and> R d q \<and> (\<forall>u. q = Some u \<longrightarrow> I j u))"

definition Kscale_cond :: "(char list,nat) acost" where
  "Kscale_cond = cost ''icmp_slt'' 1 + cost ''and'' 1"

lemma wscale_loop_cond_spec:
  assumes R: "wscale_loop_rel I A t s"
  shows "wscale_loop_cond t \<le> SPECT
    [scale_loop_cond s \<mapsto> lift_acost Kscale_cond]"
proof -
  obtain i a x j q where D: "t = (i,a,x)" "s = (j,q)" by (cases t; cases s) auto
  from R D have E: "i = j" "a = (q \<noteq> None)" by (simp_all add: wscale_loop_rel_def)
  show ?thesis unfolding D E wscale_loop_cond_def scale_loop_cond_def prod.case
    fst_conv snd_conv Kscale_cond_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    by (auto intro!: emb_leI simp: lift_acost_propagate lift_acost_cost one_enat_def)
qed

context band_scaling_ram
begin

lemma wscale_loop_program_spec:
  assumes R: "wscale_loop_rel I A t (j,Some q)"
    and body: "\<And>u s. wscale_loop_rel I A u s \<Longrightarrow> scale_loop_cond s
          \<Longrightarrow> simr (wscale_loop_rel I A) K (scale_loop_step s) (bodyfn u)"
    and cost: "Kscale_cond + cost ''if'' 1 + cost ''call'' 1 \<le> 1 *m K"
  shows "wscale_loop bodyfn t \<le> SPECT
    (emb (\<lambda>(k,b,x). b=(tval (rrun j q) \<noteq> None) \<and> A x (tval (rrun j q)))
       (lift_acost ((ttime (rrun j q) + 1) *m K)))"
proof -
  let ?t = "twhile 1 scale_loop_cond scale_loop_step (j,Some q)"
  have L: "simr (wscale_loop_rel I A) K ?t (wscale_loop bodyfn t)"
    unfolding wscale_loop_def
    by (rule twhile_simrel[OF scale_loop_run R wscale_loop_cond_spec body cost])
  show ?thesis
  proof (rule spec_postK[OF L[unfolded simr_def scale_loop_exact(2)]])
    fix v assume V: "wscale_loop_rel I A v (tval ?t)"
    obtain k b x where D: "v = (k,b,x)" by (cases v) auto
    obtain j' z where F: "tval ?t = (j',z)" by (cases "tval ?t")
    have E: "z = tval (rrun j q)" using scale_loop_exact(1)[of j q] unfolding F snd_conv .
    show "(case v of (k,b,x) \<Rightarrow> b = (tval (rrun j q) \<noteq> None) \<and> A x (tval (rrun j q)))"
      using V unfolding D F wscale_loop_rel_def prod.case E by blast
  qed
qed

end



(* Source: ScaleNative/Scale_Run_Spec.thy *)


lemma wscale_run_eq:
  "wscale_run TY fixed input = wscale_loop (wscale_round_machine TY fixed input)"
  unfolding wscale_run_def wscale_loop_def wscale_loop_cond_def by (rule refl)

context band_scaling_ram
begin

lemma wscale_run_spec:
  assumes R: "wscale_loop_rel I A t (j,Some q)"
    and body: "\<And>u s. wscale_loop_rel I A u s \<Longrightarrow> scale_loop_cond s
          \<Longrightarrow> simr (wscale_loop_rel I A) K (scale_loop_step s)
                (wscale_round_machine TYPE('l::len2) fixed input u)"
    and cost: "Kscale_cond + cost ''if'' 1 + cost ''call'' 1 \<le> 1 *m K"
  shows "wscale_run TYPE('l) fixed input t \<le> SPECT
    (emb (\<lambda>(k,b,x). b=(tval (rrun j q) \<noteq> None) \<and> A x (tval (rrun j q)))
       (lift_acost ((ttime (rrun j q) + 1) *m K)))"
  unfolding wscale_run_eq by (rule wscale_loop_program_spec[OF R body cost])

lemmas wscale_run_llvm = llvm_costed_refinement[
  OF wscale_run_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wscale_run_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wscale_run_eq band_scaling_ram.wscale_run_llvm})
  then writeln "Scaling driver conditional round interface is oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: ScaleNative/Scale_Release.thy *)
section \<open>Time and ownership of Scale scratch release\<close>


abbreviation "wscale_full n a \<equiv> (length a = n \<and> None \<notin> set a)"

definition wscale_release_shape :: "nat \<Rightarrow> nat \<Rightarrow> wb_workspace \<Rightarrow> bool" where
  "wscale_release_shape N cap W \<longleftrightarrow> (case W of
    (cfg,(ua,wa,pa,qa,bk,lab,seen,(qb,hk,hv,hn),epoch),(mb,ix,mm,sq)) \<Rightarrow>
      wscale_full N bk \<and> wscale_full N mm \<and> wscale_full cap qb)"

lemma wscale_clear_at_spec:
  assumes i: "i < length rows" "rows ! i \<noteq> None"
    and D: "\<And>x. dropf x = RETURNT ()"
  shows "wscale_clear_at dropf i rows \<le> SPECT
     (emb (\<lambda>x. x = rows[i := None]) (lift_acost mop_array_nth_cost))"
  unfolding wscale_clear_at_def
  by (rule spec_bind[OF extract_spec[OF i], where C=0, simplified]) (simp add: D ret_spec)

lemma wscale_clear_spec:
  assumes R: "wscale_full n rows" and n: "n < max_snat LENGTH('l::len2)"
    and D: "\<And>x. dropf x = RETURNT ()"
  shows "wscale_clear TYPE('l) dropf n rows \<le> SPECT
    (emb (\<lambda>x. x = ()) (lift_acost ((n+1) *m Kdown_free)))"
proof -
  let ?I = "\<lambda>i r. r = replicate i None @ drop i rows"
  let ?K = Kdown_free
  have F: "wfor TYPE('l) 0 n (wscale_clear_at dropf) rows \<le> SPECT
    (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. mop_array_nth_cost"])
    show "?I 0 rows" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m ?K"
      unfolding Kdown_free_def costmult_one by (rule acost_le_add_right_trans[OF acost_le_refl])
    show "for_exit_cost \<le> ?K" unfolding Kdown_free_def by (rule acost_le_add_left)
  next
    fix i a assume i: "0 \<le> i" "i < n" and a: "?I i a"
    have j: "i < length rows" using i R by simp
    have occupied: "rows ! i \<in> set rows" by (rule nth_mem[OF j])
    have empty_slot: "None \<notin> set rows" using R by simp
    have good: "rows ! i \<noteq> None"
    proof (rule notI)
      assume E: "rows ! i = None"
      have "None \<in> set rows" by (rule occupied[unfolded E])
      then show False by (rule notE[OF empty_slot])
    qed
    note E = rnone_step[OF j]
    have b: "i < length a" "a ! i \<noteq> None" using a E j good by simp_all
    show "wscale_clear_at dropf i a \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wscale_clear_at_spec[OF b D]]) (simp only: a E)
  qed
  have E: "set (replicate n None @ drop n rows) \<subseteq> {None}" using R by (simp add: set_replicate_conv_if)
  have G: "wfor TYPE('l) 0 n (wscale_clear_at dropf) rows \<le> SPECT
    (emb (?I n) (lift_acost ((n+1) *m ?K)))"
    using F by (simp add: sum_list_triv)
  have H: "wscale_clear TYPE('l) dropf n rows \<le> SPECT
    (emb (\<lambda>x. x = ()) (lift_acost (((n+1)+0) *m ?K)))"
    unfolding wscale_clear_def
    apply (rule spec_bindK[OF G], hypsubst)
    by (rule oarray_free_K[OF E])
  show ?thesis by (rule H[unfolded add_0_right])
qed

definition Kscale_release :: "(char list,nat) acost" where
  "Kscale_release = Kscale_ws + Kdown_free"

lemma Kscale_release_parts:
  "Kscale_ws \<le> Kscale_release" "Kdown_free \<le> Kscale_release"
  unfolding Kscale_release_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_release: "wfR2 Kscale_release"
  unfolding Kscale_release_def by (simp add: wfR2_Kscale_ws wfR2_Kdown_free)

lemma wscale_release_spec:
  assumes cfg: "fst W = (gr,revgr,tbl,(r,L,b,N),defs)"
    and F: "N < max_snat LENGTH('l::len2)" "r < LENGTH('l)" "2^r < max_snat LENGTH('l)"
      "Suc (k * 2^r) < max_snat LENGTH('l)"
    and shape: "wscale_release_shape N (Suc (k * 2^r)) W"
  shows "wscale_release TYPE('l) k W \<le> SPECT
    (emb (\<lambda>r. r = fst W) (lift_acost ((2 * N + Suc (k * 2^r) + 6) *m Kscale_release)))"
proof -
  let ?K = Kscale_release
  let ?cap = "Suc (k * 2^r)"
  obtain ua wa pa qa bk lab seen qb hk hv hn ep mb ix mm sq
    where X: "W = ((gr,revgr,tbl,(r,L,b,N),defs),
      (ua,wa,pa,qa,bk,lab,seen,(qb,hk,hv,hn),ep), (mb,ix,mm,sq))" using cfg
    by (cases W) auto
  have C: "wscale_capacity TYPE('l) k r \<le> SPECT (emb (\<lambda>x. x = ?cap) (lift_acost (3 *m ?K)))"
    by (rule spec_weaken[OF wscale_capacity_spec[OF F(2-4)] costmult_mono_right[OF Kscale_release_parts(1)]])
  have Y: "wscale_full N bk" "wscale_full N mm" "wscale_full ?cap qb"
    using shape unfolding X wscale_release_shape_def prod.case by simp_all
  have A: "wscale_clear_vs TYPE('l) N a \<le> SPECT (emb (\<lambda>x. x = ()) (lift_acost ((N+1) *m ?K)))"
    if a: "wscale_full N a" for a
    unfolding wscale_clear_vs_def
    by (rule spec_weaken[OF wscale_clear_spec[OF a F(1) vforget_ret_flat]
      costmult_mono_right[OF Kscale_release_parts(2)]])
  have B: "wscale_clear_pairs TYPE('l) ?cap qb \<le> SPECT (emb (\<lambda>x. x = ()) (lift_acost ((?cap+1) *m ?K)))"
    unfolding wscale_clear_pairs_def
    by (rule spec_weaken[OF wscale_clear_spec[OF Y(3) F(4) wforget_ret]
      costmult_mono_right[OF Kscale_release_parts(2)]])
  have T: "wscale_release TYPE('l) k W \<le> SPECT
    (emb (\<lambda>r. r = fst W) (lift_acost ((3+((N+1)+((N+1)+((?cap+1)+0)))) *m ?K)))"
    unfolding X wscale_release_def prod.case fst_conv
    apply (rule spec_bindK[OF C], hypsubst)
    apply (rule spec_bindK[OF A[OF Y(1)]])
    apply (rule spec_bindK[OF A[OF Y(2)]])
    apply (rule spec_bindK[OF B])
    unfolding mop_free_def nres_bind_left_identity
    by (rule spec_retK, rule refl)
  have E: "3+((N+1)+((N+1)+((c+1)+0))) = 2 * N + c + 6" for c :: nat by arith
  show ?thesis by (rule T[unfolded E])
qed

context band_word_ram
begin

lemma wbws_rel_release_shape:
  assumes ok: "bws_ok P" and R: "wbws_rel K cfg P W"
  shows "wscale_release_shape N (Suc RK.K) W"
proof -
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  obtain ua wa pa qa bk ws mb ix mm sq where P: "P = ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)"
    by (cases P) auto
  obtain wm where M: "W = (cfg,(ua,wa,pa,qa,map Some bk,wm),mb,ix,wmarked mm,sq)" "wsr K wm ws"
    by (rule wbws_view[OF R[unfolded P]]) blast
  obtain lab seen l rows hp ep where S: "ws = (lab,seen,(l,rows,hp),ep)" by (cases ws) auto
  obtain la' se' qb hk hv hn ep' where U: "wm = (la',se',(qb,hk,hv,hn),ep')" by (cases wm) auto
  have ws: "R0.ws_ok ws" and n: "length bk = N" "length mm = N"
    using ok unfolding P bws_ok_def prod.case R0.rws_ok_def emptied_def by simp_all
  have K: "length rows = Suc RK.K"
    using ws unfolding S R0.ws_ok_def prod.case RK.rq_inv_def RK.bk_ok_def by simp
  have Q: "qb = map (Some \<circ> rev) rows" using M(2) unfolding U S wsr_def brel_def prod.case by simp
  show ?thesis unfolding wscale_release_shape_def M(1) U Q prod.case using n K by (auto simp: comp_def)
qed

lemma wscale_release_simr:
  assumes cfg: "fst W = wb_config_of"
    and N: "N < max_snat LENGTH('l::len2)" and C: "Suc RK.K < max_snat LENGTH('l)"
    and S: "wscale_release_shape N (Suc RK.K) W"
  shows "simr (\<lambda>x _. x = wb_config_of) Kscale_release bws_init (wscale_release TYPE('l) k W)"
proof -
  obtain gr rg tb d where E: "wb_config_of = (gr,rg,tb,(r,bL,bb,N),d)"
    unfolding wb_config_of_def Let_def by (metis)
  have F: "fst W = (gr,rg,tb,(r,bL,bb,N),d)" unfolding cfg E by (rule refl)
  have R: "wscale_release TYPE('l) k W \<le> SPECT
    (emb (\<lambda>x. x = fst W) (lift_acost ((2 * N + Suc RK.K + 6) *m Kscale_release)))"
    by (rule wscale_release_spec[OF F N wscale_radix_fit[OF C] C S])
  have L: "2 * n + Suc q + 6 \<le> 13 * n + q + 12" for n q :: nat
    unfolding Suc_eq_plus1 by arith
  show ?thesis unfolding simr_def bws_init(2)
    by (rule spec_moreK[OF R[unfolded cfg] L])
qed

lemmas wscale_release_llvm = llvm_costed_refinement[
  OF wscale_release_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_release_simr[unfolded simr_def]]

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wscale_release_spec wfR2_Kscale_release
      band_word_ram.wbws_rel_release_shape band_word_ram.wscale_release_llvm}) then
    writeln "Scale workspace release is oracle-free under the occupancy invariant"
    else error "An oracle was used in the Scale scratch release";
\<close>



(* Source: ScaleNative/Scale_Release_Band.thy *)
section \<open>Maintaining the three scratch-table ownership shapes through Band failures\<close>


definition wbws_fail_full :: "nat \<Rightarrow> nat \<Rightarrow> wb_config \<Rightarrow> wb_workspace \<Rightarrow> bool" where
  "wbws_fail_full n cap cfg w \<longleftrightarrow> wbws_fail cfg w \<and> wscale_release_shape n cap w"

definition wb_exec_rel_full where
  "wb_exec_rel_full n cap K cfg m p \<longleftrightarrow> (case (m,p) of ((ok,ls,W),(s,S)) \<Rightarrow>
    mround_result (ok,ls) = s \<and> (if ok then wbws_rel K cfg S W else wbws_fail_full n cap cfg W))"

definition wb_band_rel_full where
  "wb_band_rel_full n cap K cfg vs m p \<longleftrightarrow> fst m = vs \<and> wb_exec_rel_full n cap K cfg (snd m) p"

lemma wb_exec_rel_full_old:
  "wb_exec_rel_full n cap K cfg m p \<Longrightarrow> wb_exec_rel K cfg m p"
  unfolding wb_exec_rel_full_def wb_exec_rel_def
  by (auto simp: wbws_fail_full_def split: prod.splits if_splits)

lemma wbex_finish_bad_exact_full:
  assumes I: "wbws_fail_full n0 cap cfg w"
    and n: "length outs < max_snat LENGTH('l::len2)"
  shows "wbex_finish TYPE('l) Ps np (nk,length outs,bi,bo) (False,[],wb_outer_raw outs) w \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel_full n0 cap K cfg r (NegCycle,W))
      (lift_acost ((length outs + 3) *m Kbfinish)))"
proof -
  obtain gr rgr tb sc defs xw mw where w: "w = ((gr,rgr,tb,sc,defs),xw,mw)" by (cases w) auto
  have g: "(gr,rgr,tb,sc,defs) = cfg" using I unfolding w by (simp add: wbws_fail_full_def wbws_fail_def)
  have U: "wscale_release_shape n0 cap (cfg,xw,mw)" using I unfolding w g wbws_fail_full_def by blast
  let ?m = "length outs"
  let ?a = "?m + 1"
  let ?C = Kbfinish
  have D: "wouter_drop TYPE('l) ?m (wb_outer_raw outs) \<le> SPECT (emb (\<lambda>r. r = ?m) (lift_acost (?a *m ?C)))"
  proof -
    have l: "?m = length (map (\<lambda>z. (wbout_tag (fst z), snd z)) outs)" by simp
    note drop = wouter_drop_spec[OF l n]
    show ?thesis using spec_weaken[OF drop costmult_mono_right[OF Kbfinish_parts(3)]] by (simp add: map_map comp_def)
  qed
  have A: "wmsetup_labels TYPE('l) 0 \<le> SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m ?C)))"
    using spec_oneK[OF wmsetup_labels_spec[where n=0] Kbfinish_parts(4)] by simp
  let ?E = "\<lambda>r. wb_exec_rel_full n0 cap K cfg r (NegCycle,W)"
  have V: "wbex_finish TYPE('l) Ps np (nk,?m,bi,bo) (False,[],wb_outer_raw outs) w \<le>
    SPECT (emb ?E (lift_acost (((?a + (0+(1+0))) + 1) *m ?C)))"
    unfolding w wbex_finish_def prod.case
    apply (rule mif_K[OF _ _ Kbfinish_parts(5)], simp)
    apply (rule spec_bindK[OF D])
    apply (rule spec_bindK[OF oarray_free_K], simp)
    apply (rule spec_bindK[OF A], hypsubst)
    by (rule spec_retK[where n=0]) (simp add: wb_exec_rel_full_def wb_exec_rel_def wbws_fail_full_def wbws_fail_def mround_result_def g U)
  show ?thesis by (rule spec_moreK[OF V]) presburger
qed

lemma wbex_finish_bad_full:
  assumes I: "wbws_fail_full n0 cap cfg w"
    and n: "length outs < max_snat LENGTH('l::len2)" "length outs \<le> 2 * nk + 1"
  shows "wbex_finish TYPE('l) Ps np (nk,length outs,bi,bo) (False,[],wb_outer_raw outs) w \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel_full n0 cap K cfg r (NegCycle,W))
      (lift_acost ((4 * (nk+1)) *m Kbfinish)))"
  by (rule spec_moreK[OF wbex_finish_bad_exact_full[OF I n(1)]]) (use n(2) in presburger)

context band_word_ram
begin

theorem wbex_finish_good_full:
  assumes cfg: "fst cfg = (st True,to True,eid True,cst)"
    and Ps: "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
    and os: "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
       (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    and rs: "length rs = length ks"
      "\<forall>i<length ks. \<exists>ys. rs ! i = Return ys \<and>
         valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    and W: "bws_ok W" and R: "wbws_rel K cfg W xm"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
      "length outs < max_snat LENGTH('l)"
    and budget: "tok B W (ttime (rinner Ps ks bi outs bo rs W))"
  shows "wbex_finish TYPE('l) Ps (length Ps) (length ks,length outs,bi,bo)
       (True,cp_children_of (wbsk_children ks rs),wb_outer_raw outs) xm \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel_full N (Suc RK.K) K cfg r (tval (rinner Ps ks bi outs bo rs W)))
      (lift_acost ((4 * ttime (rinner Ps ks bi outs bo rs W)) *m Kbfinish)))"
proof -
  obtain ua wa pa qa bk ws mb ix mm sq where wd: "W = ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)"
    by (cases W) auto
  obtain wm where xm: "xm = (cfg,(ua,wa,pa,qa,map Some bk,wm),mb,ix,wmarked mm,sq)"
    and wm: "wsr K wm ws" using wbws_view[OF R[unfolded wd]] by blast
  obtain gr rgr tb sc defs where cd: "cfg = (gr,rgr,tb,sc,defs)" by (cases cfg) auto
  have gr: "gr = (st True,to True,eid True,cst)" using cfg by (simp add: cd)
  let ?C = Kbfinish
  let ?T = "rinner Ps ks bi outs bo rs W"
  let ?u = "ttime (tmark_none True outs mb)"
  let ?t = "ttime ?T"
  let ?srcs = "wbsk_children ks rs"
  let ?wr = "(ua,wa,pa,qa,map Some bk,wm)"
  let ?R = "\<lambda>r. wb_exec_rel_full N (Suc RK.K) K cfg r (tval ?T)"
  have rows: "length (snd z) < max_snat LENGTH('l)" if z: "z \<in> set outs" for z
  proof -
    have sub: "set (snd z) \<subseteq> {..<N}" using z os Ps(2) by blast
    have sort: "sorted_wrt (<) (snd z)" using z os by blast
    have dis: "distinct (snd z)" using sort by (simp add: strict_sorted_iff)
    have "length (snd z) = card (set (snd z))" using distinct_card[OF dis] by simp
    also have "\<dots> \<le> card {..<N}" by (rule card_mono[OF finite_lessThan sub])
    finally have "length (snd z) \<le> N" by simp
    then show ?thesis using fit(1,3) by linarith
  qed
  note F = spec_weaken[OF wflat_outer_simr[OF fit(4) rows, of True mb, unfolded simr_def]
    costmult_mono_right[OF Kbfinish_parts(1)]]
  have srcs: "?srcs = zip (map fst ks) (map ret_of rs)" by (rule wbsk_children_def)
  note S = spec_weaken[OF wb_inner_call_simr[OF Ps ks os rs srcs W[unfolded wd] fit(1-3) budget[unfolded wd],
    unfolded simr_def, folded wd] costmult_mono_right[OF Kbfinish_parts(2)]]
  have price: "1 \<le> ?u" "?u \<le> ?t"
    unfolding wd rinner_flat prod.case tmark_none_eq tick_simps by (presburger, presburger)
  have Wgood: "bws_ok (snd (tval ?T))" by (rule rinner_spec(2)[OF Ps ks os rs W])
  have post: "?R (ok,ls,(cfg,?wr,mw))"
    if good: "wb_router_result (ua,wa,pa,qa,bk,ws) (ok,ls,mw) (tval ?T)" for ok ls mw
  proof -
    have full: "wbws_rel K cfg (snd (tval ?T)) (cfg,?wr,mw)"
      using good wm by (cases mw; cases "tval ?T") (auto simp: wb_router_result_def wbws_rel_def split: prod.splits)
    have shape: "wscale_release_shape N (Suc RK.K) (cfg,?wr,mw)"
      by (rule wbws_rel_release_shape[OF Wgood full])
    show ?thesis using good full shape by (cases mw; cases "tval ?T")
      (auto simp: wb_router_result_def wb_exec_rel_full_def wbws_fail_full_def wbws_fail_def split: prod.splits)
  qed
  have V: "wbex_finish TYPE('l) Ps (length Ps) (length ks,length outs,bi,bo)
       (True,cp_children_of ?srcs,wb_outer_raw outs) xm \<le>
    SPECT (emb ?R (lift_acost (((?u+(?t+0))+1) *m ?C)))"
    unfolding xm wbex_finish_def cd prod.case gr
    apply (rule mif_K[OF _ _ Kbfinish_parts(5)])
     apply (rule spec_bindK[OF F], assumption)
     apply (hypsubst; simp only: prod.case)
     apply (rule spec_bindK[OF S])
    subgoal premises prems for unused y
    proof -
      obtain ok ls mw where y: "y = (ok,ls,mw)" by (cases y) auto
      show ?thesis unfolding y prod.case
        apply (rule spec_retK[where n=0])
        apply (rule post[unfolded cd gr])
        by (rule prems(2)[unfolded y])
    qed
    by simp
  show ?thesis by (rule spec_moreK[OF V]) (use price in presburger)
qed

lemma wb_execute_spec_full:
  assumes f: "0 < f" and C: "wfR2 C"
    and cfg: "fst cfg = (st True,to True,eid True,cst)"
    and Q0: "wbws_rel K cfg W m"
    and H: "wbsk_weighted (\<lambda>_. wbws_rel K cfg) (\<lambda>_. wbws_fail_full N (Suc RK.K) cfg)
      (rband f) H (\<lambda>i. wb_child_clock f ks W i *m C) ks W"
    and P: "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
    and outs: "\<forall>z\<in>set os. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
       (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and counts: "length ks < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)" "length os \<le> 2 * length ks + 1"
    and a: "a = tval (rsolve_kids (rband f) ks W)"
    and ready: "NegCycle \<notin> set (fst a) \<Longrightarrow> bws_ok (snd a)"
      "NegCycle \<notin> set (fst a) \<Longrightarrow> \<forall>i<length ks. \<exists>ys. fst a ! i = Return ys \<and>
         valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
      "NegCycle \<notin> set (fst a) \<Longrightarrow> tok B (snd a) (ttime (rinner Ps ks bi os bo (fst a) (snd a)))"
    and E: "E = rexec (rband f) (RNode Ps ks t bi os wd bo) W"
  shows "wb_execute TYPE('l) H Ps (length Ps)
       (length ks,length os,map Some ks,t,bi,wb_outer_raw os,wd,bo) m \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel_full N (Suc RK.K) K cfg r (tval E))
      (lift_acost (wb_child_clocks f ks W *m C + (ttime E - wb_child_clocks f ks W) *m Kbexec)))"
proof -
  let ?n = "length ks"
  let ?neg = "NegCycle \<in> set (fst a)"
  let ?inner = "rinner Ps ks bi os bo (fst a) (snd a)"
  let ?cc = "wb_child_clocks f ks W"
  let ?l = "sum_list (map (length \<circ> fst) ks)"
  let ?z = "if ?neg then 0 else ttime ?inner"
  let ?rest = "?l + 2 * ?n + 1 + ?z"
  let ?F = "if ?neg then ?n+1 else ttime ?inner"
  let ?out = "\<lambda>r. wb_exec_rel_full N (Suc RK.K) K cfg r (tval E)"
  have V: "tval E = (if ?neg then (NegCycle,snd a) else tval ?inner)"
    unfolding E a by (rule rexec_counted_split(1))
  have tE: "ttime E = ?cc + ?rest"
  proof -
    note Split = rexec_counted_split(2)[where solve="rband f" and ks=ks and W=W and
      Ps=Ps and t=t and bi=bi and outs=os and wd=wd and bo=bo]
    note Net = wb_child_net_sum[OF f, where ks=ks and W=W]
    show ?thesis unfolding E a Split Net[symmetric] by (simp add: algebra_simps mult_2)
  qed
  have Vfit: "length (fst k) < max_snat LENGTH('l)" if "k \<in> set ks" for k
  proof -
    have d: "distinct (fst k)" and p: "set (fst k) \<subseteq> {..<N}" using ks P(2) that
      by (auto simp: strict_sorted_iff)
    have "length (fst k) \<le> N" using card_mono[OF _ p] distinct_card[OF d] by simp
    then show ?thesis using fit by linarith
  qed

  have A: "wflat_children TYPE('l) ?n (map Some ks) \<le> SPECT
    (emb (\<lambda>r. r = (?n,wbsolve_rows ks)) (lift_acost ((?l+?n+1) *m Kflat_all)))"
    using wflat_children_spec[OF counts(1) Vfit] by (simp add: wflat_kid_of_def comp_def)
  let ?Q = "\<lambda>_ . wbws_rel K cfg"
  let ?G = "\<lambda>_ . wbws_fail_full N (Suc RK.K) cfg"
  let ?cr = "wbsk_auth_result ?Q ?G (rband f) ks W"
  let ?ci = "\<lambda>i. wb_child_clock f ks W i *m C"
  have WF: "wfR2 (?ci i)" for i by (rule wfR2_costmult[OF C])
  have I0: "?Q 0 W m" by (rule Q0)
  note WB = wbsolve_kids_weighted[where Q="?Q" and F="?G" and solve="rband f" and H=H and cost_at="?ci",
    OF refl counts(1) WF I0 H]
  have B: "wbsolve_kids TYPE('l) H ?n (wbsolve_rows ks) m \<le> SPECT
    (emb ?cr (lift_acost (?cc *m C + (8*?n+5) *m Kbsolve)))"
    using WB by (simp only: sum_list_costmult)
  have Finish: "wbex_finish TYPE('l) Ps (length Ps) (?n,length os,bi,bo) (ok,cs,wb_outer_raw os) w
     \<le> SPECT (emb ?out (lift_acost ((4*?F) *m Kbfinish)))"
    if q: "?cr (ok,cs,w)" for ok cs w
  proof (cases ok)
    case True
    have rr: "\<not> ?neg \<and> cs = cp_children_of (wbsk_children ks (fst a)) \<and> wbws_rel K cfg (snd a) w"
      using q True unfolding wbsk_auth_result_def prod.case Let_def a[symmetric] by simp
    have r: "\<not> ?neg" "cs = cp_children_of (wbsk_children ks (fst a))" "wbws_rel K cfg (snd a) w"
      using rr by blast+
    have len: "length (fst a) = length ks" unfolding a by (rule rsolve_kids_len)
    note F = wbex_finish_good_full[where bi=bi and bo=bo, OF cfg P ks outs len ready(2)[OF r(1)] ready(1)[OF r(1)]
      r(3) fit counts(2) ready(3)[OF r(1)]]
    show ?thesis using F by (simp only: True r(2) V if_not_P[OF r(1)])
  next
    case False
    have r: "?neg" "cs = []" "wbws_fail_full N (Suc RK.K) cfg w"
      using q False unfolding wbsk_auth_result_def prod.case Let_def a[symmetric] by auto
    note F = wbex_finish_bad_full[where K=K and W="snd a" and Ps=Ps and np="length Ps"
      and bi=bi and bo=bo, OF r(3) counts(2,3)]
    show ?thesis using F by (simp only: False r(2) V if_P[OF r(1)])
  qed
  have alg: "wb_execute TYPE('l) H Ps (length Ps)
       (?n,length os,map Some ks,t,bi,wb_outer_raw os,wd,bo) m \<le> SPECT (emb ?out
       (lift_acost ((?l+?n+1) *m Kflat_all + ((?cc *m C + (8*?n+5) *m Kbsolve) +
        (4*?F) *m Kbfinish))))"
    unfolding wb_execute_def prod.case
    apply (rule spec_bind[OF A], hypsubst, simp only: prod.case)
    apply (rule spec_bind[OF B], simp only: split_paired_all prod.case)
    by (rule Finish; assumption)
  have d: "ttime E - ?cc = ?rest" unfolding tE by simp
  have FF: "?F \<le> ?rest" by (cases ?neg) (simp_all add: algebra_simps)
  have Rest: "?l+2*?n+1 \<le> ?rest" by simp
  have L1: "?l+?n+1 \<le> ?rest" by (rule order_trans[OF _ Rest]) (simp add: mult_2)
  have Small: "8 * ?n + 5 \<le> (2 * ?n + 1) * 8" by presburger
  have More: "2 * ?n + 1 \<le> ?rest" by (rule order_trans[OF _ Rest]) simp
  have L2: "8*?n+5 \<le> ?rest * 8" by (rule order_trans[OF Small mult_le_mono1[OF More]])
  have L3: "4*?F \<le> ?rest * 4" using mult_le_mono1[OF FF, of 4] by (simp only: mult.commute[of 4 ?F])
  have D: "(?l+?n+1) *m Kflat_all + ((8*?n+5) *m Kbsolve + (4*?F) *m Kbfinish)
      \<le> ?rest *m Kbexec"
    unfolding Kbexec_def costmult_add_distrib costmult_assoc
    by (intro acost_add_mono_nat costmult_mono_left L1 L2 L3)
  have D': "(?l+?n+1) *m Kflat_all + ((?cc *m C + (8*?n+5) *m Kbsolve) + (4*?F) *m Kbfinish)
      \<le> ?cc *m C + ?rest *m Kbexec"
    using acost_add_mono_nat[OF acost_le_refl D, of "?cc *m C"] by (simp add: add_ac)
  show ?thesis unfolding d by (rule spec_weaken[OF alg D'])
qed

lemmas wb_execute_llvm =
  llvm_costed_refinement[OF wb_execute_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
    OF _ wb_execute_spec_full]

lemma wb_band_expanded_full:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and C: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
    and Pw: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> inc" "call_inv edges c (set vs) inc"
       "sum ((!) masses) (set vs) + inc < Suc f"
    and W: "bws_ok ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)" "bm B ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)"
    and T: "tok B ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)
       (ttime (rband (Suc f) vs inc ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)))"
    and R: "wsr RK.K wm ws"
    and HX: "tval (rbex_head vs inc mb ix) = ((potential_ops.GMore,d,ddScale),mb',ix')"
    and Ec: "E = rbex_exec f vs d ddScale (ua,wa,pa,qa,bk,ws) mb' ix' mm sq"
    and Tc: "wfR2 C0" "Kbexec \<le> C0"
    and IH: "\<And>Ks e W x. sorted_wrt (<) Ks \<Longrightarrow> set Ks \<subseteq> V \<Longrightarrow> 1 \<le> e \<Longrightarrow>
      call_inv edges c (set Ks) e \<Longrightarrow> sum ((!) masses) (set Ks) + e < f \<Longrightarrow>
      bws_ok W \<Longrightarrow> bm B W \<Longrightarrow> tok B W (ttime (rband f Ks e W)) \<Longrightarrow>
      wbws_rel RK.K wb_config_of W x \<Longrightarrow>
      rec (Ks,length Ks,e,x) \<le> SPECT (emb
          (\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of Ks r (tval (rband f Ks e W)))
          (lift_acost ((ttime (rband f Ks e W) - length Ks) *m C0)))"
  shows "(doN {
     (node,xw') \<leftarrow> wbshape_run TYPE('l) wb_config_of vs (length vs) d ddScale (ua,wa,pa,qa,map Some bk,wm);
     (ok,ls,W') \<leftarrow> wb_execute TYPE('l) (wbb_call rec) vs (length vs) node (wb_config_of,xw',mb',ix',wmarked mm,sq);
     RETURN (vs,ok,ls,W') }) \<le>
     SPECT (emb (\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs r (tval E))
      (lift_acost (ttime (rbex_shape vs d ddScale (ua,wa,pa,qa,bk,ws)) *m Kwbshape + ttime E *m C0)))"
proof -
  let ?xw = "(ua,wa,pa,qa,bk,ws)"
  let ?s = "rbex_shape vs d ddScale ?xw"
  let ?sol = "rband f"
  let ?E = "\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs r (tval E)"
  note D = rband_expand_shape_ready[OF HX Pw(1,2) W C T]
  interpret Rd: band_ram V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF D(4,5)])
  note SH = wbshape_run_simr[OF D(4,5) Pw(2,1) D(9) R D(10)[unfolded snd_conv] C wd bt ml
    D(12)[unfolded snd_conv D(6)]]
  have S: "wbshape_run TYPE('l) wb_config_of vs (length vs) d ddScale (ua,wa,pa,qa,map Some bk,wm) \<le> SPECT
        (emb (\<lambda>r. band_ram.shrel_full_sized RK.K vs r (tval ?s)) (lift_acost (ttime ?s *m Kwbshape)))"
    using SH unfolding simr_def D(6) .
  obtain nd xw where pair: "tval ?s = (nd,xw)" by (cases "tval ?s") blast
  obtain Ps ks t bi os dp bo where node: "nd = RNode Ps ks t bi os dp bo" by (cases nd) blast
  obtain va vb pa' qa' bk' ws' where ws: "xw = (va,vb,pa',qa',bk',ws')"
    by (cases xw rule: prod_cases6) blast
  note L = pair[unfolded node ws]
  let ?x1 = "(va,vb,pa',qa',bk',ws')"
  let ?W1 = "(?x1,mb',ix',mm,sq)"
  let ?k = "rsolve_kids ?sol ks ?W1"
  let ?f = "(\<lambda>Ks e. (2 * Q + 200) * ntsum nwork (band_calls c f (set Ks) e) + 4 -
                           50 * sum ((!) masses) (set Ks))"
  note K = rband_expand_children[OF HX Pw(1,2,4,5) W C T L]
  have f0: "0 < f" using Pw(3,5) by linarith
  have Ev: "E = rexec ?sol (RNode Ps ks t bi os dp bo) ?W1" unfolding Ec L by simp
  have B: "2 * N \<le> B" "length (to True) \<le> B" "6 * B + 5 < max_snat LENGTH('l)"
  proof -
    have "4 * N \<le> B" using C by (simp add: BC_def)
    then show "2 * N \<le> B" by linarith
    show "length (to True) \<le> B" using C by (simp add: BC_def)
    show "6 * B + 5 < max_snat LENGTH('l)" by (rule shape_cube_fit(1)[OF wd(1)])
  qed
  have Wfit: "2 * B + 1 < max_snat LENGTH('l)" using B(3) by linarith
  have Wcounts: "length ks < max_snat LENGTH('l)" "length os < max_snat LENGTH('l)"
    using K(9,10) D(2) B(1,3) by linarith+
  have cfg: "fst wb_config_of = (st True,to True,eid True,cst)" unfolding wb_config_of_def by (simp add: Let_def)

  have K0: "sorted_wrt (<) Ks" "set Ks \<subseteq> V" "1 \<le> e" "call_inv edges c (set Ks) e"
    "sum ((!) masses) (set Ks) + e < f" if "(Ks,e) \<in> set ks" for Ks e using K(6)[OF that] by blast+
  have KS: "fst (tval (?sol Ks e W')) = bsolve f (set Ks) e \<and>
      bws_ok (snd (tval (?sol Ks e W'))) \<and> ttime (?sol Ks e W') \<le> ?f Ks e"
    if z: "(Ks,e) \<in> set ks" "bws_ok W'" for Ks e W'
    using rband_counted_child_value[OF SQ K0[OF z(1)] z(2)] by blast
  have KV: "bws_ok (snd (tval (?sol Ks e W'))) \<and> mag (fst (tval (?sol Ks e W'))) \<le> 2 * N"
    if z: "(Ks,e) \<in> set ks" "bws_ok W'" for Ks e W'
    using rband_counted_child_value[OF SQ K0[OF z(1)] z(2)] by blast
  have Ans: "region_answer edges c (set Ks) Ks (bsolve f (set Ks) e)"
    if z: "(Ks,e) \<in> set ks" for Ks e by (rule rband_counted_child_answer[OF K0[OF z]])
  have KM: "tmag (?sol Ks e W') \<le> B \<and> bm B (snd (tval (?sol Ks e W'))) \<and>
       bep (snd (tval (?sol Ks e W'))) \<le> bep W' + ttime (?sol Ks e W')"
    if z: "(Ks,e) \<in> set ks" "bws_ok W'" "bm B W'" "tok B W' (ttime (?sol Ks e W'))" for Ks e W'
    by (rule rband_mag[OF SQ C K0[OF z(1)] z(2-4)])
  have Tk: "tok B ?W1 (ttime ?k)" by (rule rexec_counted_children_tok[OF K(14)])
  note Pb = wbsk_prefix_budget[where B=B and solve="?sol" and ks=ks and W="?W1",
    OF B(1) _ _ K(11,12) Tk]
  note Inner = rband_expand_inner[where A="bsolve f" and F="?f",
    OF B(1) _ _ _ _ K(11,12,14)]
  let ?a = "tval ?k"
  have In:
    "NegCycle \<notin> set (fst ?a) \<Longrightarrow> bws_ok (snd ?a)"
    "NegCycle \<notin> set (fst ?a) \<Longrightarrow> \<forall>i<length ks. \<exists>ys. fst ?a ! i = Return ys \<and>
      valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    "NegCycle \<notin> set (fst ?a) \<Longrightarrow> tok B (snd ?a) (ttime (rinner Ps ks bi os bo (fst ?a) (snd ?a)))"
    by (rule Inner(4,7,8); (rule KS Ans K0(2) KM | assumption)+)+
  let ?Q = "\<lambda>_ . wbws_rel RK.K wb_config_of"
  let ?G = "\<lambda>_ . wbws_fail_full N (Suc RK.K) wb_config_of"
  let ?ca = "\<lambda>i. wb_child_clock f ks ?W1 i *m C0"

  have H: "wbsk_weighted ?Q ?G ?sol (wbb_call rec) ?ca ks ?W1"
  proof (intro allI impI)
    fix i x assume i: "i < length ks"
      and "NegCycle \<notin> set (fst (wbsk_value ?sol ks ?W1 i))"
      and R': "wbws_rel RK.K wb_config_of (snd (wbsk_value ?sol ks ?W1 i)) x"
    let ?K = "fst (ks ! i)"
    let ?e = "snd (ks ! i)"
    let ?wk_pre = "snd (wbsk_value ?sol ks ?W1 i)"
    let ?a = "tval (wbsk_call ?sol ks ?W1 i)"
    have q: "(?K,?e) \<in> set ks" using i by simp
    have P0: "bws_ok ?wk_pre" "bm B ?wk_pre"
      by (rule Pb(1,2)[where i=i]; (rule KV KM; assumption))+
    have P1: "tok B ?wk_pre (ttime (wbsk_call ?sol ks ?W1 i))"
      by (rule Pb(5)[where i=i]; (rule KV KM i; assumption?))
    note I = IH[OF K0[OF q] P0 P1 R']
    have nx: "snd (wbsk_value ?sol ks ?W1 (Suc i)) = snd ?a" by (simp add: wbsk_value_suc[OF i])
    show "wbb_call rec ?K (length ?K) ?e x \<le> SPECT
       (emb (\<lambda>(vs',ok,ls,w'). vs' = ?K \<and> mround_result (ok,ls) = fst ?a \<and>
          (if ok then wbws_rel RK.K wb_config_of (snd (wbsk_value ?sol ks ?W1 (Suc i))) w'
            else wbws_fail_full N (Suc RK.K) wb_config_of w')) (lift_acost (?ca i)))"
      unfolding wbb_call_def nx
      by (rule spec_postK[OF I]) (auto simp: wb_band_rel_full_def wb_exec_rel_full_def wb_exec_rel_def split: prod.splits)
  qed
  have mass: "wb_child_clocks f ks ?W1 \<le> ttime E"
    using wb_child_net_sum[OF f0, of ks ?W1] unfolding Ev rexec_counted_split(2) by linarith
  have End: "wb_execute TYPE('l) (wbb_call rec) vs (length vs) node (wb_config_of,xw',mb',ix',wmarked mm,sq) \<le>
     SPECT (emb (\<lambda>r. wb_exec_rel_full N (Suc RK.K) RK.K wb_config_of r (tval E)) (lift_acost (ttime E *m C0)))"
    if Sh: "band_ram.shrel_full_sized RK.K vs (node,xw') (tval ?s)" for node xw'
  proof -
    obtain nk no nd mwa mua mp mq mk mw where M: "node = (nk,no,nd)" "xw' = (mua,mwa,mp,mq,mk,mw)"
      by (cases node; cases xw') auto
    note V = Rd.wb_band_shape_output[OF Sh[unfolded L M]]
    have N: "node = (length ks,length os,map Some ks,t,bi,wb_outer_raw os,dp,bo)"
      unfolding M V(2,3,5) ..
    have R1: "wbws_rel RK.K wb_config_of ?W1 (wb_config_of,xw',mb',ix',wmarked mm,sq)"
      unfolding M wbws_rel_def prod.case using V(6,7) by simp
    have n: "length os \<le> 2 * length ks + 1" using V(4) unfolding V(2,3) .
    have pv: "set vs \<subseteq> {..<N}" using Pw(2) by simp
    note Ex = wb_execute_spec_full[where f=f and C=C0 and K=RK.K and cfg=wb_config_of and W="?W1"
      and H="wbb_call rec" and ks=ks and Ps=vs and os=os
      and m="(wb_config_of,xw',mb',ix',wmarked mm,sq)" and a="?a" and E=E
      and B=B and t=t and wd=dp and bi=bi and bo=bo,
      OF f0 Tc(1) cfg R1 H Pw(1) pv K(7,8)[unfolded K(1)] B(1,2) Wfit
      Wcounts n refl In[unfolded K(1)] Ev[unfolded K(1)]]
    have B0: "(ttime E - wb_child_clocks f ks ?W1) *m Kbexec \<le> (ttime E - wb_child_clocks f ks ?W1) *m C0"
      by (rule costmult_mono_right[OF Tc(2)])
    have P: "wb_child_clocks f ks ?W1 *m C0 + (ttime E - wb_child_clocks f ks ?W1) *m Kbexec \<le> ttime E *m C0"
      using acost_add_mono_nat[OF acost_le_refl B0, of "wb_child_clocks f ks ?W1 *m C0"] mass
      by (simp add: costmult_add_left[symmetric])
    show ?thesis unfolding N using spec_weaken[OF Ex P] .
  qed

  have E': "(doN {
      (ok,ls,W') \<leftarrow> wb_execute TYPE('l) (wbb_call rec) vs (length vs) node
         (wb_config_of,xw',mb',ix',wmarked mm,sq);
      RETURN (vs,ok,ls,W') }) \<le> SPECT (emb ?E (lift_acost (ttime E *m C0)))"
    if Sh: "band_ram.shrel_full_sized RK.K vs (node,xw') (tval ?s)" for node xw'
  proof -
    have Z: "(doN {
        (ok,ls,W') \<leftarrow> wb_execute TYPE('l) (wbb_call rec) vs (length vs) node
           (wb_config_of,xw',mb',ix',wmarked mm,sq);
        RETURN (vs,ok,ls,W') }) \<le> SPECT (emb ?E (lift_acost ((ttime E + 0) *m C0)))"
      apply (rule spec_bindK[OF End[OF Sh], where b=0])
      apply (simp only: split_paired_all prod.case)
      by (rule spec_retK[where n=0]) (simp add: wb_band_rel_full_def)
    show ?thesis using Z by simp
  qed
  show ?thesis
    apply (rule spec_bind[OF S])
    apply (simp only: split_paired_all prod.case)
    by (rule E', assumption)
qed

theorem wb_band_net_spec_full:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
  shows "sorted_wrt (<) vs \<Longrightarrow> set vs \<subseteq> V \<Longrightarrow> 1 \<le> inc \<Longrightarrow> call_inv edges c (set vs) inc \<Longrightarrow>
    sum ((!) masses) (set vs) + inc < f \<Longrightarrow> bws_ok W \<Longrightarrow> bm B W \<Longrightarrow>
    tok B W (ttime (rband f vs inc W)) \<Longrightarrow> wbws_rel RK.K wb_config_of W x \<Longrightarrow>
    wb_band TYPE('l) (vs,length vs,inc,x) \<le> SPECT
      (emb (\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs r (tval (rband f vs inc W)))
       (lift_acost ((ttime (rband f vs inc W) - length vs) *m Kbband)))"
proof (induction f arbitrary: vs inc W x)
  case 0
  then show ?case by simp
next
  case (Suc f)
  note Ps = Suc.prems(1,2,3,4,5)
  obtain ua wa pa qa bk ws mb ix mm sq where Wd: "W = ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)" by (cases W) auto
  note Wb = Suc.prems(6,7)[unfolded Wd]
  note T = Suc.prems(8)[unfolded Wd]
  obtain wm where wx: "x = (wb_config_of,(ua,wa,pa,qa,map Some bk,wm),mb,ix,wmarked mm,sq)" "wsr RK.K wm ws"
    using wbws_view[OF Suc.prems(9)[unfolded Wd]] by blast
  obtain gr rgr tb sc defs where cfg: "wb_config_of = (gr,rgr,tb,sc,defs)" by (cases wb_config_of) auto
  have g: "gr = (st True,to True,eid True,cst)" using cfg unfolding wb_config_of_def by (simp add: Let_def)
  let ?xw = "(ua,wa,pa,qa,bk,ws)"
  let ?mx = "(ua,wa,pa,qa,map Some bk,wm)"
  let ?h = "rbex_head vs inc mb ix"
  let ?hn = "ttime ?h - length vs"
  let ?p = "rband (Suc f) vs inc W"
  let ?P = "\<lambda>r. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs r (tval ?p)"
  obtain g hd hdd hm hi where hd: "tval ?h = ((g,hd,hdd),hm,hi)" by (cases "tval ?h") auto
  let ?S = "rbex_shape vs hd hdd ?xw"
  let ?E = "rbex_exec f vs hd hdd ?xw hm hi mm sq"
  let ?Exp = "if g = potential_ops.GMore then ttime ?S *m Kwbshape + ttime ?E *m Kbband else 0"
  let ?A = "ttime ?h *m Kbhead"
  have F: "2 * B + 1 < max_snat LENGTH('l)" "64 < max_snat LENGTH('l)"
    using shape_cube_fit[OF wd(1)] by linarith+
  have dis: "distinct vs" using Ps(1) by (simp add: strict_sorted_iff)
  have HC: "wbhead TYPE('l) gr vs (length vs) inc mb ix \<le> SPECT
       (emb (\<lambda>r. wbhead_obs r = tval ?h) (lift_acost ?A))"
    using wbhead_band_simr[OF B dis Ps(2) Wb(1) F T] unfolding g simr_def .

  have X: "wb_band TYPE('l) (vs,length vs,inc,x) \<le> SPECT
       (emb ?P (lift_acost (?A + ?Exp + Kbrec_dispatch)))"
    unfolding wx(1)
  proof (rule wb_band_budget[OF cfg HC])
    fix tag ls d ddScale m i assume h: "wbhead_obs (tag,ls,d,ddScale,m,i) = tval ?h" and u: "1 < tag"
    have M: "tval ?h = ((potential_ops.GMore,d,ddScale),m,i)" using h wbhead_obs_expand[OF u, of ls d ddScale m i] by simp
    have enter: "g = potential_ops.GMore" "d = hd" "ddScale = hdd" "m = hm" "i = hi" using M hd by simp_all
    have V: "tval ?p = tval ?E"
      unfolding Wd by (rule rband_expand_split(1)[OF M[unfolded enter]])
    show "(doN {
        (nd,xw') \<leftarrow> wbshape_run TYPE('l) wb_config_of vs (length vs) d ddScale ?mx;
        (ok,ls',W') \<leftarrow> wb_execute TYPE('l) (wbb_call (wb_band TYPE('l))) vs (length vs) nd
          (wb_config_of,xw',m,i,wmarked mm,sq);
        RETURN (vs,ok,ls',W') }) \<le> SPECT (emb ?P (lift_acost ?Exp))"
      unfolding V enter
      apply (simp only: if_True refl)
      by (rule wb_band_expanded_full[OF SQ B wd bt ml Ps Wb T wx(2) M[unfolded enter] refl wfR2_Kbband Kbband_parts(3) Suc.IH])
  next
    fix tag ls d ddScale m i assume h: "wbhead_obs (tag,ls,d,ddScale,m,i) = tval ?h" and u: "\<not>1 < tag"
    have V: "tval ?p = (mround_result (tag=1,ls),?xw,m,i,mm,sq)"
      unfolding Wd by (rule wb_band_leaf(1)[OF h u])
    have S: "wscale_release_shape N (Suc RK.K) (wb_config_of,?mx,m,i,wmarked mm,sq)"
      using wbws_rel_release_shape[OF Suc.prems(6) Suc.prems(9)]
      unfolding wx(1) wscale_release_shape_def prod.case .
    show "?P (vs,tag=1,ls,wb_config_of,?mx,m,i,wmarked mm,sq)"
      unfolding V wb_band_rel_full_def wb_exec_rel_full_def wb_exec_rel_def wbws_rel_def wbws_fail_full_def wbws_fail_def prod.case
      using wx(2) S by simp
  qed
  have tg: "length vs \<le> ttime ?h" by (cases vs) (simp_all add: tband_head_def tick_simps)
  have t: "?hn + length vs = ttime ?h" using tg by simp
  have U: "?A + Kbrec_dispatch \<le> ?hn *m Kbband"
  proof -
    have A: "?A \<le> ?hn *m (2 *m Kbhead)"
      unfolding costmult_assoc mult.commute[of _ 2]
      by (rule costmult_mono_left[OF wb_head_net])
    have U1: "1 \<le> ?hn" using wb_head_local[of vs inc mb ix] by linarith
    have B: "Kbrec_dispatch \<le> ?hn *m Kbrec_dispatch"
      using costmult_mono_left[OF U1, of Kbrec_dispatch] by (simp only: costmult_one)
    have "?A + Kbrec_dispatch \<le> ?hn *m ((2 *m Kbhead) + Kbrec_dispatch)"
      unfolding costmult_add_distrib by (rule acost_add_mono_nat[OF A B])
    also have "\<dots> \<le> ?hn *m Kbband" by (rule costmult_mono_right[OF Kbband_parts(1)])
    finally show ?thesis .
  qed

  have Ltime: "ttime ?p = ttime ?h" if ng: "g \<noteq> potential_ops.GMore"
  proof (cases g rule: potential_ops.gres.exhaust)
    case 1
    have z: "wbhead_obs (0,[],hd,hdd,hm,hi) = tval ?h" using hd 1 by (simp add: wbhead_obs_def)
    show ?thesis unfolding Wd by (rule wb_band_leaf(2)[OF z]) simp
  next
    case (2 ls)
    have z: "wbhead_obs (1,ls,hd,hdd,hm,hi) = tval ?h" using hd 2 by (simp add: wbhead_obs_def)
    show ?thesis unfolding Wd by (rule wb_band_leaf(2)[OF z]) simp
  next
    case 3 then show ?thesis using ng by simp
  qed
  have Y: "?A + ?Exp + Kbrec_dispatch \<le> (ttime ?p - length vs) *m Kbband"
  proof (cases "g = potential_ops.GMore")
    case False
    show ?thesis unfolding if_not_P[OF False] Ltime[OF False] add_0_right by (rule U)
  next
    case True
    have H: "tval ?h = ((potential_ops.GMore,hd,hdd),hm,hi)" using hd True by simp
    have pt: "ttime ?p = ttime ?h + ttime ?S + ttime ?E"
      unfolding Wd by (rule rband_expand_split(2)[OF H])
    have p0: "ttime ?p = length vs + (?hn + ttime ?S + ttime ?E)" using pt t by linarith
    have time: "ttime ?p - length vs = ?hn + ttime ?S + ttime ?E" unfolding p0 by simp
    have V: "ttime ?S *m Kwbshape \<le> ttime ?S *m Kbband" by (rule costmult_mono_right[OF Kbband_parts(2)])
    have J: "(?A + Kbrec_dispatch) + ttime ?S *m Kwbshape + ttime ?E *m Kbband
        \<le> ?hn *m Kbband + ttime ?S *m Kbband + ttime ?E *m Kbband"
      by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF U V] acost_le_refl])
    show ?thesis unfolding time
      using J by (simp only: True if_True refl costmult_add_left add_ac)
  qed
  show ?case by (rule spec_weaken[OF X Y])
qed

theorem wb_band_simr_full:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
    and A: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> inc" "call_inv edges c (set vs) inc"
      "sum ((!) masses) (set vs) + inc < f" "bws_ok W" "bm B W" "tok B W (ttime (rband f vs inc W))"
      "wbws_rel RK.K wb_config_of W x"
  shows "simr (wb_band_rel_full N (Suc RK.K) RK.K wb_config_of vs) Kbband (rband f vs inc W) (wb_band TYPE('l) (vs,length vs,inc,x))"
  unfolding simr_def
  by (rule spec_moreK[OF wb_band_net_spec_full[OF SQ B wd bt ml A]]) simp

lemmas wb_band_llvm =
  llvm_costed_refinement[OF wb_band_refine[to_hnr, unfolded APP_def PR_CONST_def] wb_band_simr_full[unfolded simr_def]]

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms band_word_ram.wb_band_simr_full wb_exec_rel_full_old}) then
    writeln "Recursive Band preserves scratch ownership needed for release, without oracles"
    else error "An oracle was used in the strengthened recursive Band proof";
\<close>



(* Source: ScaleNative/Scale_Band_Release_Ready.thy *)


definition wscale_band_full_result where
  "wscale_band_full_result N C K cfg x p \<longleftrightarrow>
     wb_exec_rel K cfg x p \<and> wscale_release_shape N C (snd (snd x))"

context band_word_ram
begin

lemma wb_exec_rel_full_workspace:
  assumes R: "wb_exec_rel_full N (Suc RK.K) K cfg m p" and O: "bws_ok (snd p)"
  shows "wscale_band_full_result N (Suc RK.K) K cfg m p"
proof -
  obtain ok ls x where M: "m = (ok,ls,x)" by (cases m rule: prod_cases3)
  obtain rr w where P: "p = (rr,w)" by (cases p)
  have D: "if ok then wbws_rel K cfg w x else wbws_fail_full N (Suc RK.K) cfg x"
    using R unfolding wb_exec_rel_full_def M P prod.case by simp
  have S: "wscale_release_shape N (Suc RK.K) x"
    using D O unfolding P by (cases ok) (auto simp: wbws_fail_full_def intro: wbws_rel_release_shape)
  show ?thesis unfolding wscale_band_full_result_def
    using wb_exec_rel_full_old[OF R] S by (simp add: M)
qed

lemma bscale_workspace_ok:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)"
  shows "bws_ok (snd (tval rband_initial))"
proof -
  have so: "sorted_wrt (<) [0..<N]" by (simp add: sorted_wrt_upt)
  have sv: "set [0..<N] = V" by auto
  have inc: "1 \<le> 4 * N" using npos by simp
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have fuel: "sum ((!) masses) V + 4 * N < Suc (volume + 4 * N)"
    using mass_sum sum_list_distinct_conv_sum_set[of "[0..<N]" "(!) masses"] by (simp add: masses_def atLeast0LessThan)
  have vv: "volume = vo" unfolding ms by (rule vo)
  have C: "set [0..<N] \<subseteq> V" by (simp only: sv subset_refl)
  have I: "call_inv edges c (set [0..<N]) (4*N)" unfolding sv by (rule inv)
  have F: "sum ((!) masses) (set [0..<N]) + 4 * N < Suc (vo + 4 * N)"
    unfolding sv using fuel unfolding vv .
  show ?thesis using rband_spec[OF SQ so C inc I F bws_init(1)] by blast
qed

lemma wb_band_initial_simr_full:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
    and initial: "wbws_rel RK.K wb_config_of (tval bws_init) x"
  shows "simr (wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N]) Kbband rband_initial
    (wb_band TYPE('l) ([0..<N],N,4 * N,x))"
proof -
  interpret R0: band_ram V ms bL N st to eid cl edges c "(4 * N) div 64" "4 * N" "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at) (use npos in simp_all)
  have so: "sorted_wrt (<) [0..<N]" by (simp add: sorted_wrt_upt)
  have sv: "set [0..<N] = V" by auto
  have inc: "1 \<le> 4 * N" using npos by simp
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have fuel: "sum ((!) masses) V + 4 * N < Suc (volume + 4 * N)"
    using mass_sum sum_list_distinct_conv_sum_set[of "[0..<N]" "(!) masses"] by (simp add: masses_def atLeast0LessThan)
  have vv: "volume = vo" unfolding ms by (rule vo)
  have M0: "bm B (tval bws_init)" unfolding bws_init_val bm_def by (simp add: R0.wmag_def rq_empty_mag)
  have E0: "bep (tval bws_init) = 1" by (simp add: bws_init_val)
  have tx: "ttime bscale = (13 * N + k * 2^r + 12) + (N + 3) + ttime rband_initial"
    unfolding bscale_def tick_simps using bws_init(2) by (simp del: rband.simps)
  have T0: "tok B (tval bws_init) (ttime rband_initial)"
    using T tx E0 by simp
  have C: "set [0..<N] \<subseteq> V" by (simp only: sv subset_refl)
  have I: "call_inv edges c (set [0..<N]) (4*N)" unfolding sv by (rule inv)
  have F: "sum ((!) masses) (set [0..<N]) + 4 * N < Suc (vo + 4 * N)"
    unfolding sv using fuel unfolding vv .
  have H: "simr (wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N]) Kbband rband_initial
    (wb_band TYPE('l) ([0..<N],length [0..<N],4 * N,x))"
    by (rule wb_band_simr_full[OF SQ B W tab mass_len so C inc I F bws_init(1) M0 T0 initial])
  show ?thesis using H by simp
qed


lemma wscale_band_simr_full:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  shows "simr (wscale_band_full_result N (Suc RK.K) RK.K wb_config_of) Kscale_band bscale (wscale_band TYPE('l) k wb_config_of)"
proof -
  let ?K = Kscale_band and ?M = "max_snat LENGTH('l)" and ?P = "wscale_band_full_result N (Suc RK.K) RK.K wb_config_of"
  have b: "B < ?M" using fit_B[OF W] by linarith
  have D: "4 * N \<le> B" "Suc RK.K \<le> B" using wscale_BC_capacity[OF B] by blast+
  have F: "4 * N < ?M" "Suc RK.K < ?M" using le_less_trans[OF D(1) b] le_less_trans[OF D(2) b] by simp_all
  have nB: "N \<le> 4 * N" by simp
  have N: "N < ?M" by (rule le_less_trans[OF nB F(1)])
  have four: "4 \<le> 4 * N" using npos by simp
  have q: "4 < ?M \<and> 4 * N < ?M" by (rule conjI[OF le_less_trans[OF four F(1)] F(1)])
  have r: "2^r < ?M" by (rule wscale_radix_fit(2)[OF F(2)])
  note A = simr_mono[OF wscale_workspace_simr_fit[OF N F(2)] Kscale_band_parts(1), unfolded simr_def]
  have V: "wscale_vertices TYPE('l) N \<le> SPECT (emb (\<lambda>x. x = [0..<N])
      (lift_acost ((N+1) *m ?K)))"
    by (rule spec_weaken[OF wscale_vertices_spec[OF N] costmult_mono_right[OF Kscale_band_parts(3)]])
  have E: "wb_band TYPE('l) ([0..<N],N,4 * N,x) \<le>
      SPECT (emb (\<lambda>z. wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N] z (tval rband_initial))
       (lift_acost (ttime rband_initial *m ?K)))"
    if "wbws_rel RK.K wb_config_of (tval bws_init) x" for x
  proof -
    have E: "simr (wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N]) Kbband rband_initial
        (wb_band TYPE('l) ([0..<N],N,4 * N,x))"
      by (rule wb_band_initial_simr_full[OF SQ B W r T tab mass_len that])
    show ?thesis by (rule simr_mono[OF E Kscale_band_parts(2), unfolded simr_def])
  qed
  have finish: "(case z of (vs',ok,ls,W') \<Rightarrow> doN { mop_free vs'; RETURN (ok,ls,W') })
      \<le> SPECT (emb (\<lambda>x. ?P x (tval rband_initial)) (lift_acost (0 *m ?K)))"
    if z: "wb_band_rel_full N (Suc RK.K) RK.K wb_config_of [0..<N] z (tval rband_initial)" for z
  proof -
    obtain vs ok ls ws where Z: "z = (vs,ok,ls,ws)" by (cases z rule: prod_cases4)
    have H: "wb_exec_rel_full N (Suc RK.K) RK.K wb_config_of (ok,ls,ws) (tval rband_initial)"
      using z unfolding Z by (simp add: wb_band_rel_full_def)
    have R: "?P (ok,ls,ws) (tval rband_initial)"
      by (rule wb_exec_rel_full_workspace[OF H bscale_workspace_ok[OF SQ]])
    show ?thesis unfolding Z prod.case mop_free_def nres_bind_left_identity
      by (rule spec_retK, rule R)
  qed
  have X: "wscale_band TYPE('l) k wb_config_of \<le> SPECT (emb (\<lambda>x. ?P x (tval rband_initial))
      (lift_acost ((ttime bws_init + (1 + ((N+1) + (ttime rband_initial + 0)))) *m ?K)))"
    unfolding wscale_band_eq
    apply (rule spec_bindK[OF A])
    apply (rule spec_assertK[OF q])
    apply (rule spec_bindK[OF specc2_K[OF Kscale_band_parts(4)]], hypsubst)
    apply (rule spec_bindK[OF V], hypsubst)
    apply (rule spec_bindK[OF E], assumption)
    by (erule finish)
  have cost: "ttime bws_init + (1 + ((N+1) + (ttime rband_initial + 0))) \<le> ttime bscale"
    unfolding bscale_initial_eq(2) by simp
  show ?thesis unfolding simr_def bscale_initial_eq(1) by (rule spec_moreK[OF X cost])
qed

lemmas wscale_band_llvm_full =
  llvm_costed_refinement[OF wscale_band_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_band_simr_full[unfolded simr_def]]

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms band_word_ram.wscale_band_llvm_full band_word_ram.wb_exec_rel_full_workspace}) then
    writeln "The Scale Band result is ready for scratch release on both branches, without oracles"
    else error "An oracle was used in the Scale Band release bridge";
\<close>



(* Source: ScaleNative/Scale_Band_Round_Full.thy *)


context band_word_ram
begin

lemma wscale_band_round_simr_full:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and T: "16 * ttime bscale + mag cst + 5 * N + 5 \<le> B"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  shows "simr (wscale_band_full_result N (Suc RK.K) RK.K wb_config_of) Kscale_band_round bscale
    (wscale_band_round TYPE('l) k (st True,to True,eid True,cst)
      (st False,to False,eid False) (lt,ms,btab) (r,bL,bb,N))"
proof -
  have cost: "ttime bws_init \<le> ttime bscale" unfolding bscale_initial_eq(2) by simp
  have CFG: "wscale_config TYPE('l) (st True,to True,eid True,cst) (st False,to False,eid False)
      (lt,ms,btab) (r,bL,bb,N) \<le> SPECT
      (emb (\<lambda>x. x = wb_config_of) (lift_acost (ttime bscale *m Kscale_cfg)))"
    by (rule spec_moreK[OF wscale_config_charged[OF B W] cost])
  note EX = wscale_band_simr_full[OF SQ B W T tab mass_len, unfolded simr_def]
  show ?thesis unfolding simr_def wscale_band_round_def Kscale_band_round_def costmult_add_distrib
    by (rule spec_bind[OF CFG], hypsubst, rule EX)
qed

lemmas wscale_band_round_llvm_full =
  llvm_costed_refinement[OF wscale_band_round_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_band_round_simr_full[unfolded simr_def]]

end

context band_scaling_ram
begin

lemma wscale_round_accepted_simr_full:
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes ok: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4"
    and B: "Bc \<le> B" "Tb \<le> B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and tab: "Tm < length btab" and mass_len: "length ms = N"
  defines "cfg \<equiv> ((st True,to True,eid True,costs c),(st False,to False,eid False),
      (lt,ms,btab),(r,bL,bb,N),wscale_cfg_model bL bb)"
  shows "simr (wscale_band_full_result N (Suc RK.K) RK.K cfg) Kscale_band_round (band_call (costs c))
    (wscale_band_round TYPE('l) k (st True,to True,eid True,costs c)
      (st False,to False,eid False) (lt,ms,btab) (r,bL,bb,N))"
proof -
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm
    by (rule wscale_round_band_word[OF ok])
  note C = wscale_round_band_bounds[OF ok mc B]
  have E: "band_call (costs c) = Bw.bscale" unfolding band_call_def by (rule refl)
  have cfg': "cfg = Bw.wb_config_of"
    unfolding cfg_def Bw.wb_config_of_def wscale_cfg_model_def Let_def by (rule refl)
  show ?thesis unfolding E cfg'
    by (rule Bw.wscale_band_round_simr_full[OF C(2,1) W C(3)[unfolded E] tab mass_len])
qed

lemmas wscale_round_accepted_llvm_full =
  llvm_costed_refinement[OF wscale_band_round_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_round_accepted_simr_full[unfolded simr_def]]

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms band_word_ram.wscale_band_round_llvm_full
    band_scaling_ram.wscale_round_accepted_llvm_full}) then
    writeln "The accepted scaling round preserves releasable scratch ownership, without oracles"
    else error "An oracle was used in the accepted Scale Band ownership bridge";
\<close>



(* Source: ScaleNative/Scale_Round_Tail.thy *)


definition wscale_tail_price :: "nat \<Rightarrow> int list \<Rightarrow> mresult \<Rightarrow> int list" where
  "wscale_tail_price n q res = (case res of NegCycle \<Rightarrow> q
    | Return ys \<Rightarrow> map (\<lambda>i. 2 * q ! i + ys ! i) [0..<n])"

definition wscale_tail_cost :: "nat \<Rightarrow> mresult \<Rightarrow> nat" where
  "wscale_tail_cost n res = (case res of NegCycle \<Rightarrow> 0 | Return _ \<Rightarrow> 3 * n + 1)"

definition Kscale_tail_fixed :: "(char list,nat) acost" where
  "Kscale_tail_fixed = Kscale_release + cost ''if'' 1"

lemma wfR2_Kscale_tail_fixed: "wfR2 Kscale_tail_fixed"
  unfolding Kscale_tail_fixed_def by (simp add: wfR2_Kscale_release)

lemma wscale_tail_price_spec:
  assumes n: "n < max_snat LENGTH('l::len2)"
    and q: "length q = n" and ys: "ok \<Longrightarrow> length ys = n"
    and two: "ok \<Longrightarrow> (2::int) \<in> sints LENGTH('l)"
    and fit: "\<And>i. ok \<Longrightarrow> i < n \<Longrightarrow> 2 * q ! i \<in> sints LENGTH('l)"
      "\<And>i. ok \<Longrightarrow> i < n \<Longrightarrow> 2 * q ! i + ys ! i \<in> sints LENGTH('l)"
  shows "MIf ok (wscale_price TYPE('l) n ys q) (RETURNT q) \<le> SPECT
      (emb (\<lambda>r. r = wscale_tail_price n q (mround_result (ok,ys)))
       (lift_acost (cost ''if'' 1 + wscale_tail_cost n (mround_result (ok,ys)) *m (2 *m Kscale_price))))"
proof (rule wb_mif_spec)
  assume ok: ok
  have M: "simr (=) (2 *m Kscale_price)
     (step (3 * n + 1) (map (\<lambda>i. 2 * q ! i + ys ! i) [0..<n]))
     (wscale_price TYPE('l) n ys q)"
    by (rule wscale_price_simr[OF n q ys[OF ok] two[OF ok]]) (erule fit[OF ok])+
  show "wscale_price TYPE('l) n ys q \<le> SPECT
      (emb (\<lambda>r. r = wscale_tail_price n q (mround_result (ok,ys)))
       (lift_acost (wscale_tail_cost n (mround_result (ok,ys)) *m (2 *m Kscale_price))))"
    unfolding mround_result_def prod.case if_P[OF ok] wscale_tail_price_def wscale_tail_cost_def mresult.case
    using M unfolding simr_def tick_simps .
next
  assume no: "\<not>ok"
  show "RETURNT q \<le> SPECT (emb (\<lambda>r. r = wscale_tail_price n q (mround_result (ok,ys)))
       (lift_acost (wscale_tail_cost n (mround_result (ok,ys)) *m (2 *m Kscale_price))))"
    unfolding mround_result_def prod.case if_not_P[OF no] wscale_tail_price_def wscale_tail_cost_def mresult.case
    by (rule spec_retK) (rule refl)
qed

context band_scaling_ram
begin

lemma wscale_round_tail_spec:
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes low: "list_all (\<lambda>z. -2 \<le> z) (costs c)"
    and mc: "mag (costs c) \<le> 4 * N + 4"
    and B: "Bc \<le> B" "Tb \<le> B"
    and W: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)"
    and q: "length q = N" "mag q + 2*N \<le> 2*N * 2^(jm-Suc j)"
    and j: "Suc j \<le> jm" and F: "scale_frame jm < max_snat LENGTH('l)"
  defines "cfg \<equiv> ((st True,to True,eid True,costs c),(st False,to False,eid False),
       (lt,ms,btab),(r,bL,bb,N),wscale_cfg_model bL bb)"
  assumes result: "wscale_band_full_result N (Suc RK.K) RK.K cfg x (tval (band_call (costs c)))"
  shows "wscale_round_tail TYPE('l) k N q x \<le> SPECT
    (emb (\<lambda>r. r = (fst (tval (band_call (costs c))) \<noteq> NegCycle,(st True,to True,eid True),
        (st False,to False,eid False),(lt,ms,btab),wscale_tail_price N q (fst (tval (band_call (costs c))))))
     (lift_acost (ttime (band_call (costs c)) *m Kscale_tail_fixed +
       wscale_tail_cost N (fst (tval (band_call (costs c)))) *m (2 *m Kscale_price))))"
proof -
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm
    by (rule wscale_round_band_word[OF low])
  let ?b = "band_call (costs c)"
  let ?res = "fst (tval ?b)"
  let ?q = "wscale_tail_price N q ?res"
  let ?p = "wscale_tail_cost N ?res *m (2 *m Kscale_price)"
  let ?f = "cost ''if'' (1::nat)"
  let ?release = "ttime Bw.bws_init *m Kscale_release"
  let ?all = "\<lambda>r. r = (?res \<noteq> NegCycle,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),?q)"
  let ?M = "max_snat LENGTH('l)"
  have bE: "?b = Bw.bscale" unfolding band_call_def by (rule refl)
  have cfgE: "cfg = Bw.wb_config_of"
    unfolding cfg_def Bw.wb_config_of_def wscale_cfg_model_def Let_def by (rule refl)
  obtain ok ys ws where x: "x = (ok,ys,ws)" by (cases x rule: prod_cases3)
  have R: "wb_exec_rel RK.K cfg (ok,ys,ws) (tval ?b)" and S: "wscale_release_shape N (Suc RK.K) ws"
    using result unfolding wscale_band_full_result_def x snd_conv by simp_all
  note O = wb_exec_rel_view[OF R]
  have ok: "ok = (?res \<noteq> NegCycle)"
    unfolding O(1)[symmetric] mround_result_def prod.case by (cases ok) simp_all
  have y: "length ys = N" "mag ys \<le> 2 * N" if "ok"
  proof -
    have Y: "?res = Return ys" using O(1)[symmetric] unfolding mround_result_def prod.case if_P[OF that] .
    show "length ys = N" "mag ys \<le> 2 * N" by (rule wscale_round_band_result[OF low mc B Y])+
  qed
  have Bound: "Bw.BC B" by (rule wscale_round_band_bounds(1)[OF low mc B])
  have dims: "4 * N \<le> B" "Suc RK.K \<le> B" using Bw.wscale_BC_capacity[OF Bound] by simp_all
  have b: "B < ?M" using fit_B[OF W] by linarith
  have nn: "N \<le> 4 * N" by simp
  have N: "N < ?M" by (rule le_less_trans[OF le_trans[OF nn dims(1)] b])
  have cap: "Suc RK.K < ?M" by (rule le_less_trans[OF dims(2) b])
  note Bounds = wscale_round_price_bounds[OF q _ _ j F]
  have two: "(2::int) \<in> sints LENGTH('l)" if "ok"
    by (rule Bounds(1)[OF y(1)[OF that] y(2)[OF that]])
  have P: "2 * q ! i \<in> sints LENGTH('l)" "2 * q ! i + ys ! i \<in> sints LENGTH('l)"
    if "ok" "i<N" for i
    by (rule Bounds(2)[OF y(1)[OF that(1)] y(2)[OF that(1)] that(2)],
        rule Bounds(3)[OF y(1)[OF that(1)] y(2)[OF that(1)] that(2)])
  have U0: "MIf ok (wscale_price TYPE('l) N ys q) (RETURNT q) \<le> SPECT
      (emb (\<lambda>r. r = wscale_tail_price N q (mround_result (ok,ys)))
       (lift_acost (?f + wscale_tail_cost N (mround_result (ok,ys)) *m (2 *m Kscale_price))))"
  proof (rule wscale_tail_price_spec[OF N q(1)])
    show "ok \<Longrightarrow> length ys = N" by (rule y(1))
    show "ok \<Longrightarrow> (2::int) \<in> sints LENGTH('l)" by (rule two)
    show "ok \<Longrightarrow> i<N \<Longrightarrow> 2 * q ! i \<in> sints LENGTH('l)" for i by (rule P(1))
    show "ok \<Longrightarrow> i<N \<Longrightarrow> 2 * q ! i + ys ! i \<in> sints LENGTH('l)" for i by (rule P(2))
  qed
  note U = U0[unfolded O(1)]
  have G: "wscale_release TYPE('l) k ws \<le> SPECT (emb (\<lambda>r. r = cfg) (lift_acost ?release))"
    using Bw.wscale_release_simr[OF O(2)[unfolded cfgE] N cap S, unfolded simr_def cfgE[symmetric]] .
  have Z: "(doN { mop_free ys; RETURN (ok,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),q') })
      \<le> SPECT (emb ?all (lift_acost (0::(char list,nat) acost)))" if "q' = ?q" for q'
  proof -
    have z: "?all (ok,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),q')" using ok that by simp
    have R0: "RETURNT (ok,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),q')
        \<le> SPECT (emb ?all (lift_acost (0 *m Kscale_tail_fixed)))"
      by (rule spec_retK, rule z)
    show ?thesis unfolding mop_free_def nres_bind_left_identity by (rule R0[unfolded costmult_zero_left])
  qed
  have J: "(doN { q' \<leftarrow> MIf ok (wscale_price TYPE('l) N ys q) (RETURN q);
     mop_free ys; RETURN (ok,(st True,to True,eid True),(st False,to False,eid False),(lt,ms,btab),q') })
    \<le> SPECT (emb ?all (lift_acost ((?f + ?p) + 0)))" by (rule spec_bind[OF U Z])
  have X: "wscale_round_tail TYPE('l) k N q x \<le> SPECT
    (emb ?all (lift_acost (?release + (?f + ?p))))"
    unfolding wscale_round_tail_def x prod.case
    apply (rule spec_bind[OF G], hypsubst)
    apply (simp only: cfg_def prod.case mop_free_def nres_bind_left_identity)
    by (rule J[unfolded add_0_right mop_free_def nres_bind_left_identity])
  have t: "ttime Bw.bws_init \<le> ttime ?b" "1 \<le> ttime ?b"
    unfolding bE Bw.bscale_initial_eq(2) by simp_all
  have A: "?release \<le> ttime ?b *m Kscale_release" by (rule costmult_mono_left[OF t(1)])
  have I: "?f \<le> ttime ?b *m ?f" by (rule acost_le_scale[OF t(2)])
  have total: "?release + (?f + ?p) \<le> ttime ?b *m Kscale_tail_fixed + ?p"
    unfolding Kscale_tail_fixed_def costmult_add_distrib add.assoc[symmetric]
    by (rule acost_add_mono_nat[OF acost_add_mono_nat[OF A I] acost_le_refl])
  show ?thesis by (rule spec_weaken[OF X total])
qed

lemmas wscale_round_tail_llvm =
  llvm_costed_refinement[OF wscale_round_tail_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wscale_round_tail_spec]

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wscale_tail_price_spec wfR2_Kscale_tail_fixed
      band_scaling_ram.wscale_round_tail_spec band_scaling_ram.wscale_round_tail_llvm}) then
    writeln "The post-Band round continuation and signed-price branches are oracle-free"
    else error "An oracle was used in the scaling-round tail";
\<close>



(* Source: ScaleNative/Scale_Step_Model.thy *)


context band_scaling_ram
begin

lemma scale_round_prefix_val:
  "tval (scale_round_prefix j q) =
    (j,list_all (\<lambda>z. -2 \<le> z) (costs (Sb.capped j ((!) q))),costs (Sb.capped j ((!) q)))"
  unfolding scale_round_prefix_def tall_eq tick_simps by (rule refl)

lemma scale_round_prefix_time: "ttime (scale_round_prefix j q) = 13 * length ef + 3"
  unfolding scale_round_prefix_def tall_eq tick_simps costs_def
  by (simp add: algebra_simps)

abbreviation "scale_capped j q \<equiv> costs (Sb.capped j ((!) q))"
abbreviation "scale_accepted j q \<equiv> list_all (\<lambda>z. -2 \<le> z) (scale_capped j q)"
abbreviation "scale_band_answer j q \<equiv> fst (tval (band_call (scale_capped j q)))"

lemma scale_round_rest_result:
  "tval (scale_round_rest j q) =
    (if scale_accepted j q then case scale_band_answer j q of
          NegCycle \<Rightarrow> None | Return ys \<Rightarrow> Some (map (\<lambda>v. 2 * q ! v + ys ! v) [0..<N])
      else None)"
  unfolding scale_round_rest_def tall_eq tick_simps
  by (simp split: mresult.splits)

lemma scale_round_rest_time:
  "ttime (scale_round_rest j q) = ttime (scale_round_prefix j q)
     + (if scale_accepted j q then ttime (band_call (scale_capped j q)) +
          (case scale_band_answer j q of NegCycle \<Rightarrow> 0 | Return _ \<Rightarrow> 3*N+1)
        else 0)"
  unfolding scale_round_rest_def scale_round_prefix_def tall_eq tick_simps
  by (simp add: add.assoc split: mresult.splits)

lemma scale_loop_step_value:
  "tval (scale_loop_step (Suc j,Some q)) = (j,tval (scale_round_rest j q))"
  by (simp add: scale_loop_step_def)

lemma scale_loop_step_time:
  "ttime (scale_loop_step (Suc j,Some q)) = ttime (scale_round_rest j q)"
  by (simp add: scale_loop_step_def)

end



(* Source: ScaleNative/Scale_Round_Spec.thy *)


definition Kscale_round0 :: "(char list,nat) acost" where
  "Kscale_round0 = (Kscale_cond + cost ''if'' 1 + cost ''call'' 1)
    + (Kscale_prepare + (Kscale_band_round + (Kscale_tail_fixed + 2 *m Kscale_price)))"

lemma Kscale_round0_parts:
  "Kscale_cond + cost ''if'' 1 + cost ''call'' 1 \<le> Kscale_round0"
  "cost ''if'' 1 \<le> Kscale_round0"
  "Kscale_prepare \<le> Kscale_round0" "Kscale_band_round \<le> Kscale_round0"
  "Kscale_tail_fixed \<le> Kscale_round0" "2 *m Kscale_price \<le> Kscale_round0"
  unfolding Kscale_round0_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kscale_round0: "wfR2 Kscale_round0"
  unfolding Kscale_round0_def Kscale_cond_def
  by (simp add: wfR2_Kscale_prepare wfR2_Kscale_band_round wfR2_Kscale_tail_fixed wfR2_wscale_price)

definition Kscale_round :: "(char list,nat) acost" where
  "Kscale_round = 2 *m Kscale_round0"

lemma wfR2_Kscale_round: "wfR2 Kscale_round"
  unfolding Kscale_round_def by (rule wfR2_costmult[OF wfR2_Kscale_round0])

lemma Kscale_round_loop:
  "Kscale_cond + cost ''if'' 1 + cost ''call'' 1 \<le> 1 *m Kscale_round"
  unfolding costmult_one Kscale_round_def
  by (rule acost_le_trans_nat[OF Kscale_round0_parts(1) acost_le_scale]) simp

context band_scaling_ram
begin

abbreviation "scale_fwd \<equiv> (st True,to True,eid True)"
abbreviation "scale_bwd \<equiv> (st False,to False,eid False)"
abbreviation "scale_tbl \<equiv> (lt,ms,btab)"
abbreviation "scale_fixed \<equiv> ((2::int)^sh,4*int N+4,length ef,k,(r,bL,bb,N))"
abbreviation "scale_sources \<equiv> (wid,ef,et)"

definition scale_observe :: "wscale_round_data \<Rightarrow> int list option \<Rightarrow> bool" where
  "scale_observe d p \<longleftrightarrow> (case d of (fw,bw,tbl,q) \<Rightarrow>
    fw=scale_fwd \<and> bw=scale_bwd \<and> tbl=scale_tbl \<and> (\<forall>x. p=Some x \<longrightarrow> q=x))"

definition scale_live :: "nat \<Rightarrow> int list \<Rightarrow> bool" where
  "scale_live j q \<longleftrightarrow> j \<le> Jv \<and> length q = N \<and> mag q + 2*N \<le> 2*N * 2^(Jv-j)"

lemma wscale_round_machine_canonical_simr:
  assumes F: "scale_live (Suc j) q"
    and bud: "Bsc \<le> B" "B < max_snat LENGTH('l::len2)"
       "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)"
    and ar: "length ef < max_snat LENGTH('l)" "Tm < length btab" "length ms = N"
  shows "simr (wscale_loop_rel scale_live scale_observe) Kscale_round
    (scale_loop_step (Suc j,Some q))
    (wscale_round_machine TYPE('l) scale_fixed scale_sources (Suc j,True,scale_fwd,scale_bwd,scale_tbl,q))"
proof -
  let ?K = Kscale_round0
  let ?p = "scale_round_prefix j q"
  let ?t = "scale_round_rest j q"
  let ?cs = "scale_capped j q"
  let ?ok = "scale_accepted j q"
  let ?bd = "band_call ?cs"
  let ?res = "fst (tval ?bd)"
  let ?b = "ttime ?bd"
  let ?price = "wscale_tail_cost N ?res"
  let ?u = "if ?ok then ?b + (?b + ?price) else 0"
  let ?cfg = "((st True,to True,eid True,?cs),scale_bwd,scale_tbl,(r,bL,bb,N),wscale_cfg_model bL bb)"
  let ?P = "\<lambda>out. wscale_loop_rel scale_live scale_observe out (j,tval ?t)"
  have IV: "Suc j \<le> Jv" "length q = N" "mag q + 2*N \<le> 2*N * 2^(Jv-Suc j)"
    using F unfolding scale_live_def by blast+
  note D = wscale_round_budget[OF bud(1,2)]
  have j: "j < LENGTH('l)" by (rule D(5)) (use IV(1) in simp)
  have prep: "wscale_round_prepare TYPE('l) (wid,ef,et,q) ((2::int)^sh,Suc j,4*int N+4) (length ef)
    \<le> SPECT (emb (\<lambda>x. x = (j,?ok,?cs)) (lift_acost (ttime ?p *m ?K)))"
    using simr_mono[OF wscale_round_prepare_simr[OF IV(2,3) IV(1) j D(4) ar(1)]
      Kscale_round0_parts(3)]
    unfolding simr_def scale_round_prefix_val .

  have accepted:
    "(doN {
       out \<leftarrow> wscale_band_round TYPE('l) k (st True,to True,eid True,?cs) scale_bwd scale_tbl (r,bL,bb,N);
       (ok,fw,bw,tbl,q') \<leftarrow> wscale_round_tail TYPE('l) k N q out;
       RETURN (j,ok,fw,bw,tbl,q') })
      \<le> SPECT (emb ?P (lift_acost (?u *m ?K)))" if a: "?ok"
  proof -
    have h: "mag ?cs \<le> 4*N+4" by (rule wscale_round_capped_mag[OF a])
    let ?H = "\<lambda>x. wscale_band_full_result N (Suc RK.K) RK.K ?cfg x (tval ?bd)"
    have Bcall: "wscale_band_round TYPE('l) k (st True,to True,eid True,?cs) scale_bwd scale_tbl (r,bL,bb,N)
      \<le> SPECT (emb ?H (lift_acost (?b *m ?K)))"
      using simr_mono[OF wscale_round_accepted_simr_full[OF a h D(1,2) bud(3) ar(2,3)]
        Kscale_round0_parts(4)] unfolding simr_def .
    have tail: "wscale_round_tail TYPE('l) k N q x \<le> SPECT
      (emb (\<lambda>y. y = (?res \<noteq> NegCycle,scale_fwd,scale_bwd,scale_tbl,wscale_tail_price N q ?res))
        (lift_acost ((?b+?price) *m ?K)))" if H: "?H x" for x
      unfolding costmult_add_left
      by (rule spec_weaken[OF wscale_round_tail_spec[OF a h D(1,2) bud(3) IV(2,3,1) D(4) H]])
         (rule acost_add_mono_nat; rule costmult_mono_right[OF Kscale_round0_parts(5)] costmult_mono_right[OF Kscale_round0_parts(6)])
    have O: "?P (j,?res \<noteq> NegCycle,scale_fwd,scale_bwd,scale_tbl,wscale_tail_price N q ?res)"
    proof (cases ?res)
      case NegCycle
      then show ?thesis unfolding scale_round_rest_result if_P[OF a] wscale_loop_rel_def
        scale_observe_def wscale_tail_price_def by simp
    next
      case (Return ys)
      have yes: "length ys = N" "mag ys \<le> 2*N"
        by (rule wscale_round_band_result[OF a h D(1,2) Return])+
      have live: "scale_live j (map (\<lambda>i. 2 * q ! i + ys ! i) [0..<N])"
        unfolding scale_live_def
        using wscale_round_price_bounds(4)[OF IV(2,3) yes IV(1) D(4)] IV(1) by simp
      show ?thesis unfolding scale_round_rest_result if_P[OF a] wscale_loop_rel_def
        scale_observe_def wscale_tail_price_def Return using live by simp
    qed
    have eq: "?u = ?b + ((?b+?price)+0)" using a by simp
    show ?thesis unfolding eq
      apply (rule spec_bindK[OF Bcall])
      apply (rule spec_bindK[OF tail], assumption, hypsubst)
      by (simp only: prod.case) (rule spec_retK, rule O)
  qed
  have rej: "doN { mop_free ?cs; RETURN (j,False,scale_fwd,scale_bwd,scale_tbl,q) }
       \<le> SPECT (emb ?P (lift_acost (?u *m ?K)))" if a: "\<not> ?ok"
    unfolding if_not_P[OF a] mop_free_def nres_bind_left_identity
    by (rule spec_retK) (simp add: scale_round_rest_result a wscale_loop_rel_def scale_observe_def)
  have X: "wscale_round_machine TYPE('l) scale_fixed scale_sources (Suc j,True,scale_fwd,scale_bwd,scale_tbl,q)
     \<le> SPECT (emb ?P (lift_acost ((ttime ?p + (?u+1)) *m ?K)))"
    unfolding wscale_round_machine_def prod.case
    apply (rule spec_bindK[OF prep], hypsubst)
    by (simp only: prod.case) (rule mif_K[OF accepted rej Kscale_round0_parts(2)])
  have bound: "ttime ?p + (?u+1) \<le> ttime ?t * 2"
    unfolding scale_round_rest_time using scale_round_prefix_time[of j q]
    by (cases ?ok; cases ?res; simp add: wscale_tail_cost_def; presburger)
  show ?thesis unfolding simr_def Kscale_round_def costmult_assoc scale_loop_step_value scale_loop_step_time
    by (rule spec_moreK[OF X bound])
qed

lemma wscale_round_body_simr:
  assumes bud: "Bsc \<le> B" "B < max_snat LENGTH('l::len2)"
       "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)"
    and ar: "length ef < max_snat LENGTH('l)" "Tm < length btab" "length ms = N"
    and X: "wscale_loop_rel scale_live scale_observe t s" "scale_loop_cond s"
  shows "simr (wscale_loop_rel scale_live scale_observe) Kscale_round (scale_loop_step s)
    (wscale_round_machine TYPE('l) scale_fixed scale_sources t)"
proof -
  obtain i z where S: "s = (i,z)" by (cases s)
  from X(2) S obtain j q where E: "i = Suc j" "z = Some q"
    by (cases i; cases z; auto simp: scale_loop_cond_def)
  from X(1) S E have live: "scale_live (Suc j) q"
    by (auto simp: wscale_loop_rel_def split: prod.splits)
  have T: "t = (Suc j,True,scale_fwd,scale_bwd,scale_tbl,q)"
    using X(1) unfolding S E wscale_loop_rel_def scale_observe_def
    by (cases t; auto split: prod.splits)
  show ?thesis unfolding S E T by (rule wscale_round_machine_canonical_simr[OF live bud ar])
qed

end



(* Source: ScaleNative/Scale_Result_Spec.thy *)


definition Kscale_result0 :: "(char list,nat) acost" where
  "Kscale_result0 = cost ''if'' 1 + (Kscale_start + Kscale_round)"

lemma Kscale_result0_parts:
  "cost ''if'' 1 \<le> Kscale_result0"
  "Kscale_start \<le> Kscale_result0" "Kscale_round \<le> Kscale_result0"
  unfolding Kscale_result0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kscale_result :: "(char list,nat) acost" where
  "Kscale_result = 2 *m Kscale_result0"

lemma wfR2_Kscale_result: "wfR2 Kscale_result"
  unfolding Kscale_result_def Kscale_result0_def
  by (simp add: wfR2_Kscale_start wfR2_Kscale_round wfR2_costmult)

context band_scaling_ram
begin

abbreviation "scale_res_fixed \<equiv> (sh,length ef,k,Jv,4*int N+4,(r,bL,bb,N))"
abbreviation "scale_res_graph \<equiv> (scale_fwd,scale_bwd,scale_tbl)"

definition scale_result_relation :: "wscale_result_out \<Rightarrow> int list option \<Rightarrow> bool" where
  "scale_result_relation x p \<longleftrightarrow> fst x = (p \<noteq> None) \<and> scale_observe (snd x) p"

lemma scale_result_observe:
  "scale_result_relation (ok,fw,bw,tbl,q) p \<Longrightarrow>
   fw = scale_fwd \<and> bw = scale_bwd \<and> tbl = scale_tbl \<and> (if ok then p = Some q else p = None)"
  by (cases p; auto simp: scale_result_relation_def scale_observe_def)

lemma wscale_result_simr:
  assumes bud: "Bsc \<le> B" "B < max_snat LENGTH('l::len2)"
       "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l)"
    and ar: "length ef < max_snat LENGTH('l)" "Tm < length btab" "length ms = N"
    and align: "length raw = length ef"
  shows "simr scale_result_relation Kscale_result rresult
    (wscale_result TYPE('l) scale_res_fixed scale_sources raw scale_res_graph)"
proof -
  let ?K = Kscale_result0
  let ?q = "replicate N (0::int)"
  let ?v = "tval (tcheck_rows ((2::int)^sh) (st True) raw 0 N)"
  let ?rr = "rrun Jv ?q"
  let ?c = "if ?v then 0 else ttime ?rr+1"
  let ?P = "\<lambda>x. scale_result_relation x (tval rresult)"
  note D = wscale_round_budget[OF bud(1,2)]
  have shJ: "sh \<le> Jv" by (simp only: Jv[symmetric])
  have shift: "sh < LENGTH('l)" by (rule D(5)[OF shJ])
  have ps: "(2::nat)^sh \<le> 2^Jv" by (rule power_increasing[OF shJ]) simp
  have pow: "(2::nat)^sh < max_snat LENGTH('l)" using ps D(3) bud(2) by linarith
  have zsign: "(-2::int) \<in> sints LENGTH('l)"
    by (rule scale_mag_fits[OF _ D(4)]) simp
  have Mr: "length raw < max_snat LENGTH('l)" using align ar(1) by simp
  have START: "wscale_start TYPE('l) sh N (length ef) raw \<le> SPECT
      (emb (\<lambda>x. x = ((2::int)^sh,?v,?q)) (lift_acost (ttime scale_start_counted *m ?K)))"
    using simr_mono[OF wscale_start_simr[OF shift pow D(6) Mr zsign] Kscale_result0_parts(2)]
    unfolding simr_def scale_start_counted_def tick_simps align .

  have val: "tval rresult = (if ?v then Some ?q else tval ?rr)"
    by (simp only: rresult_start_split(1) scale_start_counted_def tick_simps prod.case; cases "?v"; simp)
  have time: "ttime rresult = ttime scale_start_counted + ?c"
    by (simp only: rresult_start_split(2) scale_start_counted_def tick_simps prod.case; cases "?v"; simp add: add.assoc add.commute)
  have P: "RETURNT (True,scale_fwd,scale_bwd,scale_tbl,?q) \<le> SPECT (emb ?P (lift_acost (?c *m ?K)))"
    if v: "?v"
    unfolding if_P[OF v]
    by (rule spec_retK) (simp add: scale_result_relation_def val v scale_observe_def)
  have Q: "(doN { (jl,ok,out) \<leftarrow> wscale_run TYPE('l) scale_fixed scale_sources
                   (Jv,True,scale_fwd,scale_bwd,scale_tbl,?q); RETURN (ok,out) })
        \<le> SPECT (emb ?P (lift_acost (?c *m ?K)))" if v: "\<not> ?v"
  proof -
    have initial: "wscale_loop_rel scale_live scale_observe (Jv,True,scale_fwd,scale_bwd,scale_tbl,?q)
        (Jv,Some ?q)"
      by (simp add: wscale_loop_rel_def scale_live_def scale_observe_def mag_rep_int0)
    let ?F = "\<lambda>(k,b,x). b=(tval ?rr \<noteq> None) \<and> scale_observe x (tval ?rr)"
    have U: "wscale_run TYPE('l) scale_fixed scale_sources (Jv,True,scale_fwd,scale_bwd,scale_tbl,?q)
         \<le> SPECT (emb ?F (lift_acost ((ttime ?rr+1) *m ?K)))"
      by (rule spec_weaken[OF wscale_run_spec[OF initial wscale_round_body_simr[OF bud ar] Kscale_round_loop]
            costmult_mono_right[OF Kscale_result0_parts(3)]])
    have c: "?c = (ttime ?rr+1)+0" using v by simp
    show ?thesis unfolding c
      apply (rule spec_bindK[OF U])
      subgoal for x
        by (cases x rule: prod_cases3) (simp only: prod.case, intro spec_retK, simp add: scale_result_relation_def val v)
      done
  qed
  have X: "wscale_result TYPE('l) scale_res_fixed scale_sources raw scale_res_graph
     \<le> SPECT (emb ?P (lift_acost ((ttime scale_start_counted+(?c+1)) *m ?K)))"
    unfolding wscale_result_def prod.case
    apply (rule spec_bindK[OF START], hypsubst)
    by (simp only: prod.case) (rule mif_K[OF P Q Kscale_result0_parts(1)])
  have base: "1 \<le> ttime scale_start_counted" unfolding scale_start_counted_def tick_simps by simp
  have arith: "1 \<le> x \<Longrightarrow> x+(y+1) \<le> (x+y)*2" for x y :: nat by presburger
  have step: "ttime scale_start_counted+(?c+1) \<le> ttime rresult * 2"
    unfolding time by (rule arith[OF base])
  show ?thesis unfolding simr_def Kscale_result_def costmult_assoc
    by (rule spec_moreK[OF X step])
qed

lemmas wscale_result_llvm =
  llvm_costed_refinement[OF wscale_result_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wscale_result_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms
    band_scaling_ram.wscale_start_llvm band_scaling_ram.wscale_round_body_simr
    band_scaling_ram.wscale_run_llvm band_scaling_ram.wscale_result_simr
    band_scaling_ram.wscale_result_llvm})
  then writeln "Full scaling LLVM refinement and time bound are oracle-free"
  else error "Unexpected oracle dependency"
\<close>



(* Source: CoreWork/Public_Core_Run_Concrete.thy *)


context band_scaling_ram
begin

lemma wcore_scale_result_rel:
  assumes "scale_result_relation x qo"
  shows "wcore_scale_rel scale_res_graph x qo"
proof -
  obtain ok fw bw tbl q where X: "x=(ok,fw,bw,tbl,q)" by (cases x) auto
  show ?thesis using scale_result_observe[OF assms[unfolded X]]
    unfolding wcore_scale_rel_def wpub_scale_opt_rel_def X prod.case by (cases ok) simp_all
qed

end

lemmas wpub_core_run_concrete_refine = wpub_core_run_impl.refine[OF wscale_result_impl.refine]

context unbounded_compaction
begin

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw "level_table rr (2 ^ rkw)"
    "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol "band_levels rvol" "band_bits rvol"
    S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
  by (rule rcore_compact_scale_locale)

lemma wpub_core_run_compact_simr:
  assumes W: "wpub_wide TYPE('l::len2) n A"
    and finish: "\<And>q. tval R.rresult = Some q \<Longrightarrow> wpub_finish_fit TYPE('l) (max R.Sd R.QJ)
      (rN,length C,rH-S.H.G.saved,S.H.G.saved) (rst True,rto True,rraw,map rT [0..<rN]) q"
  shows "simr (wpub_core_rel rN) (Kpub_core_run Kscale_result) (rcore_answer C rN)
     (wpub_core_run TYPE('l) (wscale_result TYPE('l)) rN (length C) C)"
proof -
  let ?M = "max_snat LENGTH('l)"
  let ?B = "wpub_budget n A"
  let ?sv = "S.H.G.saved"
  let ?sb = "rH-?sv"
  let ?J = "bits rW+?sb"
  let ?fw = "(rst True,rto True,rid True)"
  let ?bw = "(rst False,rto False,rid False)"
  let ?lt = "level_table rr (2^rkw)"
  let ?ms = "word_rows.masses rN rst"
  let ?bt = "btab_dp (Suc rvol)"
  let ?L = "band_levels rvol" and ?bb = "band_bits rvol"
  let ?Tl = "map rT [0..<rN]"
  let ?t = "tpub_core_init C rN"
  let ?u = "((tails C,targets C,weights C,?fw,?bw,rraw),
     (rW,rkw,?sv,?sb,?J,rr,?lt,?Tl),(?ms,rvol,?bt,?L,?bb))"
  let ?scale = "wscale_result TYPE('l)"
  let ?p = "R.rresult"
  let ?S = "wcore_scale_rel (?fw,?bw,(?lt,?ms,?bt))"
  let ?X = "wpub_size n A"
  note B = wpub_compact_scale_fit[OF W]
  note D = wpub_compact_init_width[OF B(4)]
  note I = wpub_core_init_compact_simr[OF D]
  have V: "tval ?t = ?u" by (rule tpub_core_init_compact_val[unfolded cert_saved])
  have n: "0<rN" using ns(2) by simp
  have len_fit: "length C < ?M"
  proof -
    let ?z = "length C+2*rN"
    have "length C \<le> ?z" by simp
    also have "\<dots> \<le> 2*?z" using mult_le_mono1[of "1::nat" 2 ?z] by simp
    also have "\<dots> \<le> 2*?z+1" by simp
    also have "\<dots> < ?M" by (rule D(1))
    finally show ?thesis .
  qed
  have E: "length (tails C) < ?M" using len_fit by simp
  have T: "rvol < length ?bt" using btab_dp[of "Suc rvol"] by simp
  have L: "length ?ms = rN" by (simp add: masses_kernel)
  have align: "length rraw = length (tails C)" using len_rid by simp
  have scale: "simr ?S Kscale_result ?p
      (?scale (?sb,length C,rr,?J,4*int rN+4,(rr,?L,?bb,rN))
        (weights C,tails C,targets C) rraw (?fw,?bw,(?lt,?ms,?bt)))"
    using simr_rel[OF R.wscale_result_simr[OF B(1,4,2) E T L align] R.wcore_scale_result_rel] by simp
  have cap0: "4*rN+4 \<le> 512*?X"
  proof -
    have X: "rN+1 \<le> ?X" using wpub_compact_input_sizes(1) by linarith
    have "4*rN+4 \<le> 4*?X"
      using mult_le_mono2[OF X, of "4::nat"] by (simp add: distrib_left)
    also have "\<dots> \<le> 512*?X" by (rule mult_le_mono1) simp
    finally show ?thesis .
  qed
  have cap: "4*rN+4 < ?M" by (rule le_less_trans[OF le_trans[OF cap0 wpub_budget_linear] B(4)])
  have F: "\<And>q. tval ?p = Some q \<Longrightarrow> wpub_finish_fit TYPE('l) (max R.Sd R.QJ)
      (rN,length C,?sb,?sv) (rst True,rto True,rraw,?Tl) q"
    by (rule finish)
  have st: "(\<lambda>out. if out then rst True else rst False) = rst" by (rule ext) auto
  have to: "(\<lambda>out. if out then rto True else rto False) = rto" by (rule ext) auto
  have eid: "(\<lambda>out. if out then rid True else rid False) = rid" by (rule ext) auto
  have C: "tpub_core_finish rN ?u = tbind ?p (tpub_finish rN (rst True) (rto True) rraw ?Tl ?sb ?sv)"
    unfolding tpub_core_finish_def prod.case fst_conv snd_conv st to eid by (rule R.rcore_after_scale)
  have A: "simr (wpub_core_rel rN) (6 *m Kcore_cont Kscale_result)
      (tpub_core_finish rN (tval ?t)) (wpub_after_init TYPE('l) ?scale rN (length C) (tval ?t))"
    unfolding V C
    by (rule wpub_after_init_simr[OF cap R.tpub_rresult_positive], rule scale, rule F, assumption)
  show ?thesis by (rule wpub_core_run_simr[OF I A])
qed

lemmas wpub_core_run_concrete_llvm =
  llvm_costed_refinement[OF wpub_core_run_concrete_refine[to_hnr, unfolded APP_def PR_CONST_def]
     wpub_core_run_compact_simr[unfolded simr_def]]

end

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms unbounded_compaction.wpub_core_run_compact_simr
       unbounded_compaction.wpub_core_run_concrete_llvm wfR2_Kscale_result})
    then writeln "The concrete compact core is oracle-free"
    else error "Unexpected oracle in concrete compact core";
\<close>



(* Source: CoreWork/Public_Core_Finish_Fit.thy *)
section \<open>Deriving all final Dijkstra and decoding word fits\<close>



context band_scaling_ram
begin

lemma wpub_finish_fit_from_budget:
  assumes Q: "tval rresult = Some q"
    and Tl: "length Tl = N" "\<forall>v<N. \<bar>Tl ! v\<bar> \<le> int MT"
    and B: "Bcore MT \<le> B" "B < max_snat LENGTH('l::len2)"
    and Dp: "(N + 4) * (max Sd QJ + 2) < max_snat LENGTH('l)"
      "2 * (length (to True) + 2) < max_snat LENGTH('l)"
  shows "wpub_finish_fit TYPE('l) (max Sd QJ) (N,length raw,sb,sv) (st True,to True,raw,Tl) q"
proof -
  have Bs: "Bsc \<le> B" using B(1) unfolding Bcore_def by linarith
  note RM = rresult_mag[OF Bs]
  obtain p where run: "fst (H.G.result band_tagged) = Some p" and qp: "q = price p"
    using rresult_spec(1) Q by (cases "fst (H.G.result band_tagged)") auto
  have lq: "length q = N" using qp by simp
  have mq: "mag q + 2 * N \<le> QJ" using RM(2)[OF Q] unfolding QJ_def .
  have nz: "0\<le>z" if edge: "(u,v,z)\<in>set(map (residue_graph.tilt p H.G.a) H.input)" for u v z
    by (rule H.G.final_lengths[where correct=band_tagged]; (rule band_sound | rule band_complete | fact run | fact edge | assumption)+)
  have pre: "nonnegative_csr N (st True) (to True) H.scaled (H.price p)"
  proof -
    have csr: "csr N (st True) (to True) H.scaled" using H.rows by (simp add: csr_def)
    have nonneg: "0\<le>red (to True) H.scaled (H.price p) u e" if "u<N" "e\<in>set(out_edges (st True) u)" for u e
    proof -
      have "(u,(to True)!e,red (to True) H.scaled (H.price p) u e)\<in>set(rarcs N (st True) (to True) H.scaled (H.price p))"
        unfolding in_rarcs using that by blast
      then show ?thesis unfolding H.heap_lengths by (rule nz)
    qed
    show ?thesis using nonneg csr H.G.src by (simp add: nonnegative_csr_def)
  qed
  let ?a = "(2::int) ^ sb"
  let ?g = "(2::int) ^ sv"
  let ?sc = "map ((*) ?a) raw"
  have pre': "nonnegative_csr N (st True) (to True) ?sc q" using pre qp aE by simp
  have ma: "mag ?a = 2^sh" by (rule mag_pow2_int)
  have S: "\<forall>e<length (to True). \<bar>?sc ! e\<bar> \<le> int Sd"
  proof (intro allI impI)
    fix e assume e: "e < length (to True)"
    then have er: "e < length raw" using length_raw by simp
    have r: "mag (raw ! e) \<le> mag raw" by (rule mag_list_elem) (use er in simp)
    have "mag (?sc ! e) = 2^sh * mag (raw ! e)" using er ma mag_mult_int[of ?a "raw ! e"] by simp
    also have "\<dots> \<le> Sd" unfolding Sd_def by (rule mult_le_mono2[OF r])
    finally have "mag (?sc ! e) \<le> Sd" .
    then show "\<bar>?sc ! e\<bar> \<le> int Sd" unfolding mag_int_le abs_le_iff by linarith
  qed
  have P: "\<forall>v<N. \<bar>q ! v\<bar> \<le> int QJ"
  proof (intro allI impI)
    fix v assume v: "v < N"
    have "mag (q ! v) \<le> mag q" by (rule mag_list_elem) (use v lq in simp)
    then have "mag (q ! v) \<le> QJ" using mq by linarith
    then show "\<bar>q ! v\<bar> \<le> int QJ" unfolding mag_int_le abs_le_iff by linarith
  qed
  have BD: "N * (Sd + 2) + 4 * QJ \<le> Bd" "N \<le> Bd" "mag (st True) \<le> Bd" unfolding Bd_def by simp_all
  note D = tdrun_mag[OF pre' S P BD]
  let ?s = "tval (tdrun N (st True) (to True) ?sc q)"
  obtain lab fin where dr: "drun N (st True) (to True) ?sc q = Some (lab, fin, [])"
    and inv: "dinv N (st True) (to True) ?sc q (lab, fin, [])" by (rule drun_final_unbounded[OF pre'])
  have sres: "?s = (lab, fin, [])" using tdrun_spec(1)[OF pre'] dr by simp
  have ll: "length lab = N" using dinv_facts(1)[OF inv] .
  have g4: "mag ?g \<le> 4 * N"
  proof -
    have "(2::nat) ^ sv \<le> 2 ^ H.G.H" by (rule power_increasing[OF saved_le[unfolded sv]]) simp
    moreover have "(2::nat) ^ H.G.H \<le> 4 * N" by (rule bits_pow_le[OF npos])
    ultimately show ?thesis unfolding mag_pow2_int by linarith
  qed
  have J: "2^sh \<le> Bsc"
  proof -
    have "(2::nat) ^ sh \<le> 2 ^ Sb.J" by (rule power_increasing) (use shE in simp_all)
    then show ?thesis unfolding Bsc_def by linarith
  qed
  have msc: "mag ?sc \<le> Sd"
  proof (rule mag_map_le)
    fix x assume x: "x \<in> set raw"
    have "mag x \<le> mag raw" by (rule mag_list_elem[OF x])
    then have m2: "2^sh * mag x \<le> Sd" unfolding Sd_def by (rule mult_le_mono2)
    show "mag (?a * x) \<le> Sd" unfolding mag_mult_int ma by (rule m2)
  qed
  have SdB: "Sd \<le> Bd"
  proof -
    have b: "Sd + 2 \<le> N * (Sd + 2)" using mult_le_mono1[of 1 N "Sd + 2"] npos by simp
    have a: "Sd \<le> N * (Sd + 2)" by (rule le_trans[OF le_add1 b])
    show ?thesis unfolding Bd_def by (rule le_trans[OF a]) simp
  qed
  let ?M = "max_snat LENGTH('l)"
  let ?C = "max Sd QJ"
  have signed: "z \<in> sints LENGTH('l)" if "mag (z::int) \<le> B" for z
    by (rule wsints) (use le_less_trans[OF that B(2)] in simp)
  have b0: "0 < length q" "0 < length Tl" using npos lq Tl(1) by simp_all
  have Sa: "(2::nat)^sb < ?M" by (rule le_less_trans[OF le_trans[OF J Bs] B(2)])
  have Sg: "(2::nat)^sv < ?M" using g4 B unfolding mag_pow2_int Bcore_def by linarith
  have shift: "e < LENGTH('l)" if "(2::nat)^e < ?M" for e
  proof -
    have "(2::nat)^e < 2^(LENGTH('l)-1)" using that unfolding max_snat_def .
    then have "e < LENGTH('l)-1" by simp
    then show ?thesis by presburger
  qed
  have shf: "sb < LENGTH('l)" "sv < LENGTH('l)" by (rule shift[OF Sa], rule shift[OF Sg])
  have DP: "wdpre TYPE('l) ?C N (st True) (to True) ?sc q"
    unfolding wdpre_def using pre' S P Dp by auto
  have sraw: "?a * z \<in> sints LENGTH('l)" if z: "z \<in> set raw" for z
  proof -
    have u: "mag z \<le> mag raw" by (rule mag_list_elem[OF z])
    have d: "mag (?a*z) \<le> Sd" unfolding mag_mult_int ma Sd_def by (rule mult_le_mono2[OF u])
    have Sdb: "Sd \<le> B" using SdB B(1) unfolding Bcore_def by linarith
    show ?thesis by (rule signed[OF le_trans[OF d Sdb]])
  qed
  have dec: "wfinish_decode_fit TYPE('l) (fst ?s,q,Tl) (sb,sv,?g,q!0,Tl!0) i"
    if i: "i<N" for i
  proof -
    let ?tr = "Tl ! i - Tl ! 0"
    let ?sum_lq = "fst ?s ! i + q ! i"
    let ?d = "?sum_lq - q ! 0"
    let ?y = "scale_div_pow2 ?d sb - ?tr"
    let ?x = "?g*scale_div_pow2 ?y sv"
    have u: "mag (Tl!i) \<le> MT" "mag (Tl!0) \<le> MT" by (rule mag_absI, use Tl(2) i npos in blast)+
    have v: "mag (q!i) \<le> QJ" "mag (q!0) \<le> QJ" by (rule mag_absI, use P i npos in blast)+
    have dl: "mag (fst ?s!i) \<le> Bd"
    proof -
      have "mag (lab!i) \<le> mag lab" by (rule mag_list_elem) (use i ll in simp)
      moreover have "mag lab \<le> Bd" using D(2) sres by simp
      ultimately show ?thesis using sres by simp
    qed
    have d0: "mag ?sum_lq \<le> Bd + QJ" by (rule le_trans[OF mag_add_le add_mono[OF dl v(1)]])
    have d: "mag ?d \<le> Bd + 2*QJ"
      unfolding mult_2 add.assoc[symmetric] by (rule le_trans[OF mag_diff_le add_mono[OF d0 v(2)]])
    have tr: "mag ?tr \<le> 2*MT" unfolding mult_2
      by (rule le_trans[OF mag_diff_le add_mono[OF u(1) u(2)]])
    have shr: "mag (scale_div_pow2 ?d sb) \<le> mag ?d"
      unfolding scale_div_pow2_def by (rule mag_div_int) simp
    have y: "mag ?y \<le> Bd + 2*QJ + 2*MT"
      using mag_diff_le[of "scale_div_pow2 ?d sb" ?tr] shr d tr by linarith
    have gg: "0 < ?g" by simp
    have xm: "mag ?x \<le> mag ?y + mag ?g"
      unfolding scale_div_pow2_def by (rule mag_mult_div_int[OF gg])
    have x: "mag ?x \<le> Bd + 2*QJ + 2*MT + 4*N" using xm y g4 by linarith
    have r: "mag (?tr+?x) \<le> Bd + 2*QJ + 4*MT + 4*N" using mag_add_le[of ?tr ?x] tr x by linarith
    have bounds: "mag ?sum_lq \<le> B" "mag ?d \<le> B" "mag ?tr \<le> B"
      "mag ?y \<le> B" "mag ?x \<le> B" "mag (?tr+?x) \<le> B"
      using B(1) d0 d tr y x r unfolding Bcore_def by linarith+
    have ix: "i < length (fst ?s)" "i < length q" "i < length Tl" using sres ll lq Tl(1) i by simp_all
    show ?thesis unfolding wfinish_decode_fit_def prod.case Let_def
      using ix shf signed[OF bounds(1)] signed[OF bounds(2)] signed[OF bounds(3)]
        signed[OF bounds(4)] signed[OF bounds(5)] signed[OF bounds(6)] by blast
  qed
  show ?thesis unfolding wpub_finish_fit_def prod.case Let_def
    using dec sraw DP b0 Sa Sg shf by blast
qed

end

ML_val \<open>writeln "Generic Dijkstra and decoder fit checked";\<close>

context unbounded_compaction
begin

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT
  by (rule compact_rows(1))

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw "level_table rr (2 ^ rkw)"
    "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol "band_levels rvol" "band_bits rvol"
    S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
  by (rule rcore_compact_scale_locale)

text \<open>With the tighter Dijkstra parameter \<open>max R.Sd R.QJ\<close>, the
  Dijkstra width and the decoder's intermediates fit under the original
  quartic envelope. This does not use the Band cube.\<close>

lemma wpub_compact_finish_fit:
  assumes W: "wpub_budget n A < max_snat LENGTH('l::len2)"
    and Q: "tval R.rresult = Some q"
  shows "wpub_finish_fit TYPE('l) (max R.Sd R.QJ)
    (rN,length C,rH - S.H.G.saved,S.H.G.saved) (rst True,rto True,rraw,map rT [0..<rN]) q"
proof -
  let ?Y = rY
  let ?X = "wpub_size n A"
  let ?B = "wpub_budget n A"
  let ?M = "max_snat LENGTH('l)"
  let ?C = "max R.Sd R.QJ"
  let ?Tl = "map rT [0..<rN]"
  have N: "0 < rN" using ns(2) by simp
  have MT: "R.Bcore (2^rH) \<le> ?B" by (rule wpub_compact_linear_budgets(2))
  have Y: "1 \<le> ?Y" by simp
  have Y3: "1 \<le> ?Y^3" by (rule one_le_power[OF Y])
  have Y23: "?Y^2 \<le> ?Y^3" by (rule power_increasing[OF _ Y]) simp
  have Sd: "4*?Y^2 \<le> 16*?Y^3" by (rule mult_le_mono[OF _ Y23]) simp_all
  have MC: "?C \<le> 16*?Y^3"
    by (rule max.boundedI[OF le_trans[OF rcore_compact_budgets(5) Sd] rcore_compact_budgets(4)])
  have nY: "rN \<le> ?Y" by simp
  have Y2: "2 \<le> ?Y" by simp
  have fY: "4 \<le> 2*?Y" using mult_le_mono2[OF Y2, of "2::nat"] by simp
  have k3: "u+2*u = 3*u" for u :: nat
  proof -
    have "(1+2)*u = 1*u + 2*u" by (rule distrib_right)
    then show ?thesis by simp
  qed
  have "rN+4 \<le> ?Y + 2*?Y" by (rule add_mono[OF nY fY])
  also have "\<dots> = 3*?Y^1" by (simp only: k3 power_one_right)
  finally have np: "rN+4 \<le> 3*?Y^1" .
  have tY: "2 \<le> 2*?Y^3" using mult_le_mono2[OF Y3, of "2::nat"] by simp
  have c18: "16+2 = (18::nat)" by simp
  have "?C+2 \<le> 16*?Y^3 + 2*?Y^3" by (rule add_mono[OF MC tY])
  also have "\<dots> = 18*?Y^3" by (simp only: distrib_right[symmetric] c18)
  finally have cp: "?C+2 \<le> 18*?Y^3" .
  have dp: "(rN+4)*(?C+2) \<le> 54*?Y^4" by (rule pmul[OF np cp]) simp_all
  have dy: "54*?Y^4 \<le> ?B"
    by (rule mult_le_mono[OF _ power_mono[OF wpub_compact_input_sizes(3)]]) simp_all
  have F: "(rN+4)*(?C+2) < ?M" by (rule le_less_trans[OF le_trans[OF dp dy] W])
  have tm: "length (rto True) \<le> length A" by (rule le_trans[OF len_to wpub_compact_input_sizes(2)])
  have ta: "length A + 2 \<le> ?X" by presburger
  have e: "2*(length (rto True)+2) \<le> 2*?X"
    by (rule mult_le_mono2[OF le_trans[OF add_right_mono[OF tm] ta]])
  have a: "2*?X \<le> 512*?X" by (rule mult_le_mono1) simp
  have E: "2*(length (rto True)+2) \<le> 512*?X" by (rule le_trans[OF e a])
  have G: "2*(length (rto True)+2) < ?M" by (rule le_less_trans[OF le_trans[OF E wpub_budget_linear] W])
  let ?es = "arcs rN (rst True) (rto True) rraw"
  let ?c = "tval (tcert rN rH ?es)"
  have CM: "mag ?c \<le> 2^rH" using tcert_mag[of rN rH ?es] by blast
  note Cc = tcert[OF cert_ends N, of rH]
  have T: "length ?Tl = rN" by simp
  have L: "\<forall>v<rN. \<bar>?Tl!v\<bar> \<le> int (2^rH)"
  proof (intro allI impI)
    fix v assume v: "v < rN"
    have m: "mag (snd (snd ?c)) \<le> 2^rH" by (rule mag_snd_le[OF mag_snd_le[OF CM]])
    have l: "v < length (snd (snd ?c))" using Cc(2) v by simp
    have mv: "mag (snd (snd ?c) ! v) \<le> 2^rH" by (rule mag_nth_le[OF m l])
    have eq: "snd (snd ?c) ! v = rT v" using Cc(3) v by blast
    have abs: "\<bar>rT v\<bar> \<le> int (2^rH)" using mv unfolding eq mag_int_le abs_le_iff by linarith
    show "\<bar>?Tl!v\<bar> \<le> int (2^rH)" using abs v by simp
  qed
  have len: "length rraw = length C" by (simp only: length_map len_rid)
  show ?thesis unfolding len[symmetric]
    by (rule R.wpub_finish_fit_from_budget[OF Q T L MT W F G])
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_scaling_ram.wpub_finish_fit_from_budget
    unbounded_compaction.wpub_compact_finish_fit})
  then writeln "Final Dijkstra and decoding fits are oracle-free"
  else error "Unexpected oracle in final Dijkstra and decoding fits";
\<close>



(* Source: PublicFinal/Mikan_Spec.thy *)


abbreviation "Kmikan \<equiv> Kpub_entry (Kpub_core_run Kscale_result)"

lemma wfR2_Kmikan: "wfR2 Kmikan"
  by (rule wfR2_Kpub_entry[OF wfR2_Kpub_core_run[OF wfR2_Kscale_result]])

theorem mikan_public_simr:
  assumes m: "m = length A"
    and wide: "wpub_wide TYPE('l::len2) n A"
  shows "simr (wpub_entry_rel n) Kmikan (rpublic n A s) (wpub_mikan TYPE('l) n m s A)"
proof -
  have B: "wpub_budget n A < max_snat LENGTH('l)" by (rule wpub_wide_linear[OF wide])
  have old: "2 ^ 62 * (n + length A + mag A + 2) ^ 4 < max_snat LENGTH('l)"
    by (rule B)
  show ?thesis unfolding wpub_mikan_def
  proof (rule wpub_entry_simr[OF m old])
    fix ns assume C: "unbounded_compaction n A s ns"
    interpret U: unbounded_compaction n A s ns by (rule C)
    show "simr (wpub_core_rel (length ns)) (Kpub_core_run Kscale_result)
      (rcore_answer (weighted_records A ns) (length ns))
      (wpub_mikan_core TYPE('l) (length ns) (length (weighted_records A ns)) (weighted_records A ns))"
      unfolding wpub_mikan_core_def
      by (rule U.wpub_core_run_compact_simr[OF wide]) (rule U.wpub_compact_finish_fit[OF B], assumption)
  qed
qed

lemmas mikan_public_llvm =
  llvm_costed_refinement[OF mikan_verified_refine[to_hnr, unfolded APP_def PR_CONST_def]
    mikan_public_simr[unfolded simr_def]]

lemma mikan_public_credit_bound:
  assumes I: "valid_unbounded_input n A s"
  shows "real (Sum_any (the_acost (ttime (rpublic n A s) *m Kmikan)))
    \<le> public_bound n (length A) (weight_bound A) * real (Sum_any (the_acost Kmikan))"
  unfolding sum_credits_mult of_nat_mult
  by (rule mult_right_mono[OF rpublic_word_ram(3)[OF I]]) simp

lemma mikan_public_observe:
  assumes P: "wpub_entry_rel n x (tval (rpublic n A s))"
  shows "wpub_observe x = band_public n A s"
    "fst x = wpub_result_tag (band_public n A s)"
    "wpub_observe x = Some r \<Longrightarrow> correct_unbounded_shortest_paths n A s r"
    "fst x = 3 \<Longrightarrow> length (fst (snd x)) = n \<and> length (snd (snd x)) = n"
  by (rule wpub_entry_public_result[OF P]; assumption)+

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms mikan_verified_refine mikan_public_simr mikan_public_llvm
     mikan_public_observe mikan_public_credit_bound wfR2_Kmikan})
  then writeln "The concrete public Mikan LLVM correctness and time refinement are oracle-free"
  else error "Unexpected oracle dependency in the concrete public solver"
\<close>



(* Source: FrontWork/Public_Word_1024.thy *)
section \<open>A fixed wide instantiation for ordinary 64-bit graph input\<close>


lemma wpub_wide_1024_of_bounds:
  fixes A :: "arc list"
  assumes n: "n \<le> (2::nat)^64" and m: "length A \<le> (2::nat)^64"
    and g: "mag A \<le> (2::nat)^64"
  shows "wpub_wide TYPE(1024) n A"
proof -
  have two: "(2::nat) \<le> 2^64" by simp
  have "wpub_size n A \<le> (2::nat)^64 + 2^64 + 2^64 + 2^64"
    by (intro add_mono n m g two)
  also have "\<dots> < (2::nat)^67" by simp
  finally have X: "wpub_size n A < (2::nat)^67" .
  have B: "bits (wpub_size n A) \<le> 67" by (rule bits_le_of_less[OF X])
  have "190 + 12 * bits (wpub_size n A) \<le> 190 + 12 * 67"
    by (rule add_left_mono[OF mult_le_mono2[OF B]])
  also have "\<dots> \<le> LENGTH(1024)" by simp
  finally show ?thesis by (rule wpub_wide_from_bits)
qed

lemma wpub_mag_int64_input:
  fixes A :: "arc list"
  assumes I: "valid_unbounded_input n A s" and n: "n \<le> (2::nat)^64"
    and z: "\<And>u v z. (u,v,z) \<in> set A \<Longrightarrow> fits_signed_64_bits z"
  shows "mag A \<le> (2::nat)^64"
proof (unfold mag_list_le, intro ballI)
  fix a assume a: "a \<in> set A"
  obtain u v w where E: "a = (u,v,w)" by (cases a rule: prod_cases3)
  have arc: "(u,v,w) \<in> set A" by (rule a[unfolded E])
  have U: "u < n" "v < n" using I arc by (auto simp: valid_unbounded_input_def list_all_iff)
  have uv: "u \<le> (2::nat)^64" "v \<le> (2::nat)^64"
    using le_trans[OF less_imp_le[OF U(1)] n] le_trans[OF less_imp_le[OF U(2)] n] by simp_all
  have Z: "\<bar>w\<bar> \<le> (2::int)^63"
    using z[OF arc] by (simp add: fits_signed_64_bits_def abs_le_iff)
  have "mag w \<le> (2::nat)^63"
    unfolding mag_simps(2) using nat_mono[OF Z] by simp
  also have "\<dots> \<le> (2::nat)^64" by simp
  finally show "mag a \<le> (2::nat)^64" unfolding E using uv by simp
qed

lemma wpub_wide_1024_of_int64:
  fixes A :: "arc list"
  assumes I: "valid_unbounded_input n A s"
    and n: "n \<le> (2::nat)^64" and m: "length A \<le> (2::nat)^64"
    and z: "\<And>u v z. (u,v,z) \<in> set A \<Longrightarrow> fits_signed_64_bits z"
  shows "wpub_wide TYPE(1024) n A"
  by (rule wpub_wide_1024_of_bounds[OF n m wpub_mag_int64_input[OF I n z]])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms wpub_wide_1024_of_bounds wpub_wide_1024_of_int64}) then
    writeln "The 1024-bit public width instantiation for int64 inputs is oracle-free"
    else error "Unexpected oracle in the fixed-wide public width instantiation";
\<close>



(* Source: PublicFinal/Mikan_1024.thy *)


lemma mikan_arc64_mag:
  fixes A :: "arc list"
  assumes W: "\<And>u v w. (u,v,w) \<in> set A \<Longrightarrow>
      u \<le> (2::nat)^64 \<and> v \<le> 2^64 \<and> fits_signed_64_bits w"
  shows "mag A \<le> (2::nat)^64"
proof (unfold mag_list_le, intro ballI)
  fix a assume a: "a \<in> set A"
  obtain u v w where E: "a = (u,v,w)" by (cases a rule: prod_cases3)
  have Z: "\<bar>w\<bar> \<le> (2::int)^63"
    using W[OF a[unfolded E]] by (simp add: fits_signed_64_bits_def abs_le_iff)
  have "mag w \<le> (2::nat)^63"
    unfolding mag_simps(2) using nat_mono[OF Z] by simp
  also have "\<dots> \<le> (2::nat)^64" by simp
  finally show "mag a \<le> (2::nat)^64" unfolding E using W[OF a[unfolded E]] by simp
qed

theorem mikan_public_1024_simr:
  assumes n: "n \<le> (2::nat)^64" and m: "m = length A" "m \<le> (2::nat)^64"
    and W: "\<And>u v w. (u,v,w) \<in> set A \<Longrightarrow>
      u \<le> (2::nat)^64 \<and> v \<le> 2^64 \<and> fits_signed_64_bits w"
  shows "simr (wpub_entry_rel n) Kmikan (rpublic n A src) (wpub_mikan TYPE(1024) n m src A)"
proof -
  have A: "length A \<le> (2::nat)^64" using m(2) unfolding m(1) .
  show ?thesis
    by (rule mikan_public_simr[OF m(1) wpub_wide_1024_of_bounds[OF n A mikan_arc64_mag[OF W]]])
qed

lemmas mikan_public_1024_llvm =
  llvm_costed_refinement[OF mikan_verified_refine[to_hnr, unfolded APP_def PR_CONST_def]
    mikan_public_1024_simr[unfolded simr_def]]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms mikan_public_1024_llvm})
  then writeln "The 1024-bit public solver refinement for 64-bit input is oracle-free"
  else error "Unexpected oracle dependency in the 1024-bit solver"
\<close>



(* Source: PublicFinal/Mikan_Export_Word.thy *)


text \<open>The right-associated aggregate expected by the LLVM caller.
  This adapter adds no operations to the monadic solver.\<close>

definition mikan_word_abi where
  "mikan_word_abi p = (case p of (n,m,src,es) \<Rightarrow> mikan_verified_impl n m src es)"

lemma mikan_word_abi_apply:
  "mikan_word_abi (n,m,src,es) = mikan_verified_impl n m src es"
  by (simp only: mikan_word_abi_def prod.case)



(* Source: PublicFinal/Mikan_Export_ABI.thy *)


lemmas mikan_export_llvm = mikan_public_1024_llvm[
  unfolded uncurry_def prod.case, folded mikan_word_abi_apply]

ML_val \<open>
  val thm = @{thm mikan_export_llvm};
  val (_, command) = dest_comb (fst (dest_comb (HOLogic.dest_Trueprop (Thm.concl_of thm))));
  val _ =
    (case strip_comb command of
      (Const (c, _), [_]) =>
        if c = @{const_name mikan_word_abi} andalso null (Thm_Deps.all_oracles [thm])
        then writeln "The concrete 1024-bit export ABI correctness and time theorem is oracle-free"
        else error "Unexpected command or oracle dependency in export ABI theorem"
    | _ => error "Unexpected command form in export ABI theorem");
\<close>



end
