section \<open>Building merge copy rows from solved children\<close>
theory Merge_Children
  imports Merge_Rounds
begin

type_synonym solved_child = "(nat \<times> nat) \<times> (nat list \<times> nat list)"
abbreviation "child_directory_assn \<equiv> eoarray_assn ((vid_assn \<times>\<^sub>a vid_assn) \<times>\<^sub>a copy_inputs_assn)"
abbreviation "copy_vectors_assn \<equiv> array_assn vid_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a array_assn vid_assn"

definition count_child where
  "count_child j = (\<lambda>(directory,k). doN {
     (((len,z),(verts,levels)),directory) \<leftarrow> mop_oarray_extract directory j;
     ASSERT (k+len<max_snat 64);
     k \<leftarrow> SPECc2 ''add'' (+) k len;
     directory \<leftarrow> mop_oarray_upd directory j ((len,z),(verts,levels));
     RETURN (directory,k)
   })"

definition emit_copy where
  "emit_copy idx verts levels z base0 j shift0 a = (\<lambda>(parents,colours,offs). doN {
     v \<leftarrow> mop_array_nth verts a;
     u \<leftarrow> mop_array_nth idx v;
     lv \<leftarrow> mop_array_nth levels a;
     ASSERT (lv\<le>z);
     debt \<leftarrow> SPECc2 ''sub'' (-) z lv;
     ASSERT (debt\<le> shift0);
     off0 \<leftarrow> SPECc2 ''sub'' (-) shift0 debt;
     ASSERT (base0+a<max_snat 64);
     i \<leftarrow> SPECc2 ''add'' (+) base0 a;
     parents \<leftarrow> mop_array_upd parents i u;
     colours \<leftarrow> mop_array_upd colours i j;
     offs \<leftarrow> mop_array_upd offs i off0;
     RETURN (parents,colours,offs)
   })"

definition emit_child where
  "emit_child idx j = (\<lambda>(directory,base0,vecs). doN {
     (((len,z),(verts,levels)),directory) \<leftarrow> mop_oarray_extract directory j;
     ASSERT (base0+len<max_snat 64);
     stop \<leftarrow> SPECc2 ''add'' (+) base0 len;
     ASSERT (stop+j<max_snat 64);
     t \<leftarrow> SPECc2 ''add'' (+) stop j;
     ASSERT (t+1<max_snat 64);
     h \<leftarrow> SPECc2 ''add'' (+) t 1;
     ASSERT (h+h<max_snat 64);
     shift0 \<leftarrow> SPECc2 ''add'' (+) h h;
     vecs \<leftarrow> for_loop 0 len (emit_copy idx verts levels z base0 j shift0) vecs;
     directory \<leftarrow> mop_oarray_upd directory j ((len,z),(verts,levels));
     RETURN (directory,stop,vecs)
   })"

definition child_bucket_count where
  "child_bucket_count n k m = doN {
     ASSERT (k+m<max_snat 64);
     p \<leftarrow> SPECc2 ''add'' (+) k m;
     ASSERT (n+p<max_snat 64);
     q \<leftarrow> SPECc2 ''add'' (+) n p;
     ASSERT (q+q<max_snat 64);
     d \<leftarrow> SPECc2 ''add'' (+) q q;
     ASSERT (d+1<max_snat 64);
     SPECc2 ''add'' (+) d 1
   }"

definition prepare_copies where
  "prepare_copies directory idx n m = doN {
     (directory,k) \<leftarrow> for_loop 0 m count_child (directory,0);
     parents \<leftarrow> mop_array_new vid_assn 0 k;
     colours \<leftarrow> mop_array_new vid_assn 0 k;
     offs \<leftarrow> mop_array_new vid_assn 0 k;
     (directory,_,parents,colours,offs) \<leftarrow> for_loop 0 m (emit_child idx) (directory,0,parents,colours,offs);
     b \<leftarrow> child_bucket_count n k m;
     rows \<leftarrow> build_rows n k parents colours;
     RETURN (directory,(k,b),(parents,offs),rows)
   }"

sepref_register mop_oarray_upd

sepref_def count_child_impl is "uncurry count_child"
  :: "vid_assn\<^sup>k *\<^sub>a (child_directory_assn \<times>\<^sub>a vid_assn)\<^sup>d \<rightarrow>\<^sub>a child_directory_assn \<times>\<^sub>a vid_assn"
  unfolding count_child_def by sepref

sepref_def emit_child_impl is "uncurry2 emit_child"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (child_directory_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a copy_vectors_assn)\<^sup>d
     \<rightarrow>\<^sub>a child_directory_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a copy_vectors_assn"
  unfolding emit_child_def emit_copy_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

sepref_register count_child emit_child

sepref_def prepare_copies_impl is "uncurry3 prepare_copies"
  :: "child_directory_assn\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a child_directory_assn \<times>\<^sub>a (vid_assn \<times>\<^sub>a vid_assn) \<times>\<^sub>a copy_inputs_assn \<times>\<^sub>a copy_vectors_assn"
  unfolding prepare_copies_def child_bucket_count_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

abbreviation "count_child_charge \<equiv> mop_array_nth_cost + Abstract_Cost.cost ''add'' (1::nat) + mop_array_upd_cost"
definition emit_copy_charge where
  "emit_copy_charge = mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost +
    Abstract_Cost.cost ''sub'' (2::nat) + Abstract_Cost.cost ''add'' 1 +
    mop_array_upd_cost + mop_array_upd_cost + mop_array_upd_cost"
definition emit_child_charge where
  "emit_child_charge len = mop_array_nth_cost + Abstract_Cost.cost ''add'' (4::nat) +
    row_loop_cost len emit_copy_charge + mop_array_upd_cost"

context merge_graph
begin

definition child_entry :: "nat list \<Rightarrow> nat \<Rightarrow> solved_child" where
  "child_entry zeros j = ((length (cvs j),zeros!j),
     (cvs j,map (\<lambda>y. nat (int (zeros!j)+y)) (cys j)))"

abbreviation "child_directory zeros \<equiv> map (\<lambda>j. Some (child_entry zeros j)) [0..<m]"
abbreviation "child_zeros zeros \<equiv> length zeros=m \<and> (\<forall>j<m. 2*length (cvs j)\<le>zeros!j)"

lemma prefix_copies_bound: "j\<le>m \<Longrightarrow> base j\<le>K"
  using base_le[of j m] len_orig by (cases "j=m") simp_all

lemma child_shift_formula: "shift j=int (2*(base (Suc j)+Suc j))"
  unfolding shift_def base_def by (induction j) (simp_all add: algebra_simps)

lemma child_bucket_formula: "nbk=1+2*(n+(K+m))"
proof -
  have s: "(\<Sum>i\<leftarrow>[0..<j]. 2*int(length (cvs i))+2)=int (2*(base j+j))" for j
    unfolding base_def by (induction j) (simp_all add: algebra_simps)
  show ?thesis unfolding nbk_def low_def floor_def total_shift_def s len_orig by (simp add: algebra_simps)
qed

lemma child_levels_repr:
  "2*n\<le>nbk-1" "label_levels ls=map (\<lambda>y. nat(int(nbk-1)+y)) ls"
proof -
  have low: "low\<le> -2*int n" using merge_low_le_floor unfolding floor_def .
  have eq: "int (nbk-1)=-low" using low unfolding nbk_def by linarith
  show "2*n\<le>nbk-1" using eq low by linarith
  show "label_levels ls=map (\<lambda>y. nat(int(nbk-1)+y)) ls" unfolding eq by (simp add: algebra_simps)
qed

definition copies_prefix where
  "copies_prefix p = (\<lambda>(parents,colours,offs). length parents=K \<and> length colours=K \<and> length offs=K \<and>
     (\<forall>i<p. parents!i=orig!i \<and> colours!i=col!i \<and> offs!i=nat(off!i)))"

lemma count_children:
  assumes cap: "nbk<max_snat 64"
  shows "for_loop 0 m count_child (child_directory zeros,0) \<le> SPECT (emb
    (\<lambda>s. s=(child_directory zeros,K)) (lift_acost (row_loop_cost m count_child_charge)))"
proof -
  let ?D="child_directory zeros" and ?I="\<lambda>j s. s=(child_directory zeros,base j)"
  have step: "count_child j s \<le> SPECT (emb (?I (Suc j)) (lift_acost count_child_charge))"
    if j: "j<m" and I: "?I j s" for j s
  proof -
    have k: "base j+length(cvs j)<max_snat 64" using prefix_copies_bound[OF Suc_leI[OF j]] j cap
      unfolding child_bucket_formula base_Suc by arith
    have e: "?D!j=Some(child_entry zeros j)" using j by simp
    have restore: "?D[j:=Some (child_entry zeros j)]=?D" using e by (metis list_update_id)
    show ?thesis unfolding I count_child_def prod.case mop_oarray_extract_def mop_oarray_upd_def
      mop_eo_extract_def mop_eo_set_def SPECc2_def Let_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using j e k restore by (simp_all add: emb'_def child_entry_def base_Suc lift_acost_cost lift_acost_propagate sym_cost_simps)
  qed
  have run: "for_loop 0 m count_child (?D,0) \<le> SPECT (emb (?I m) (lift_acost (row_loop_cost m count_child_charge)))"
    apply (rule row_loop_rule[where I="?I", OF _ _ _ step])
    subgoal using cap unfolding child_bucket_formula by arith
    subgoal by (simp add: base_def)
    by simp
  show ?thesis using run by (simp only: len_orig)
qed

lemma emit_child_copies:
  assumes j: "j<m" and Z: "child_zeros zeros" and cap: "nbk<max_snat 64"
    and init: "copies_prefix (base j) buffers"
  shows "for_loop 0 (length (cvs j)) (emit_copy index (cvs j)
     (map (\<lambda>y. nat(int(zeros!j)+y)) (cys j)) (zeros!j) (base j) j (nat (shift j))) buffers
    \<le> SPECT (emb (copies_prefix (base (Suc j))) (lift_acost (row_loop_cost (length (cvs j)) emit_copy_charge)))"
proof -
  let ?I="\<lambda>a bufs. copies_prefix (base j+a) bufs"
  let ?lv="map (\<lambda>y. nat(int(zeros!j)+y)) (cys j)"
  let ?len="length (cvs j)"
  have room: "base (Suc j)\<le>K" using prefix_copies_bound j by simp
  have size: "?len<max_snat 64" using room cap unfolding base_Suc child_bucket_formula by arith
  have step: "emit_copy index (cvs j) ?lv (zeros!j) (base j) j (nat (shift j)) a bufs
      \<le> SPECT (emb (?I (Suc a)) (lift_acost emit_copy_charge))" if a: "a<?len" and I: "?I a bufs" for a bufs
  proof -
    obtain parents colours offs where bufs: "bufs=(parents,colours,offs)" by (cases bufs)
    let ?i="base j+a" and ?v="cvs j!a" and ?z="zeros!j" and ?y="cys j!a"
    note pos=copy_at[OF j a]
    have idx: "?v<N" using nth_mem[OF a] ch[OF j] vsN by blast
    have al: "a<length (cys j)" using a ch[OF j] by simp
    have zero: "2*length(cvs j)\<le>?z" using Z j by blast
    have val_bound: "0\<le>int ?z+?y" "?y\<le>0" using zero cy[OF j a] by linarith+
    have sh: "0\<le> shift j+?y" "0\<le> shift j" using cy[OF j a] shift_pos[of j] by linarith+
    have debt: "?lv!a\<le>?z" "?z-?lv!a\<le>nat(shift j)" "nat(shift j)-(?z-?lv!a)=nat(off!?i)"
      using al val_bound sh pos(4) by (simp_all; linarith)+
    have p: "length parents=K" "length colours=K" "length offs=K"
      using I by (simp_all add: bufs copies_prefix_def)
    have fits: "?i<max_snat 64" using pos(1) cap child_bucket_formula by arith
    have inv: "?I (Suc a) (parents[?i:=index!?v],colours[?i:=j],offs[?i:=nat(off!?i)])"
      using I pos p by (auto simp: bufs copies_prefix_def nth_list_update less_Suc_eq)
    show ?thesis unfolding bufs emit_copy_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using idx_len idx a al fits p pos(1) debt inv
      by (simp_all add: emb'_def emit_copy_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed
  have loop: "for_loop 0 ?len (emit_copy index (cvs j) ?lv (zeros!j) (base j) j (nat(shift j))) buffers
     \<le> SPECT (emb (?I ?len) (lift_acost (row_loop_cost ?len emit_copy_charge)))"
    apply (rule row_loop_rule[where I="?I", OF size _ _ step]) using init by (simp_all add: emit_copy_charge_def)
  show ?thesis using loop by (simp only: base_Suc)
qed

abbreviation "child_build_cost j \<equiv> emit_child_charge (length(cvs j))"
abbreviation "all_children_cost \<equiv> sum_list (map (\<lambda>j. child_build_cost j+for_it_cost) [0..<m]) + for_exit_cost"

lemma emit_children_correct:
  assumes Z: "child_zeros zeros" and cap: "nbk<max_snat 64"
  defines "initial_bufs \<equiv> (replicate K 0,replicate K 0,replicate K 0)"
  shows "for_loop 0 m (emit_child index) (child_directory zeros,0,initial_bufs) \<le> SPECT (emb
     (\<lambda>s. s=(child_directory zeros,K,orig,col,map nat off)) (lift_acost all_children_cost))"
proof -
  let ?D="child_directory zeros"
  let ?I="\<lambda>j. (\<lambda>(dir,p,bufs). dir=?D \<and> p=base j \<and> copies_prefix p bufs)"
  have step: "emit_child index j state \<le> SPECT (emb (?I (Suc j)) (lift_acost (child_build_cost j)))"
    if j: "j<m" and I: "?I j state" for j state
  proof -
    obtain dir p bufs where s: "state=(dir,p,bufs)" by (cases state)
    have de: "dir=?D" and pe: "p=base j" and B: "copies_prefix (base j) bufs" using I by (auto simp: s)
    note emit=emit_child_copies[OF j Z cap B]
    have e: "?D ! j=Some (child_entry zeros j)" using j by simp
    have restore: "?D[j:=Some (child_entry zeros j)]=?D" using e by (metis list_update_id)
    let ?stop="base j+length(cvs j)"
    have bound: "base (Suc j)\<le>K" using j prefix_copies_bound by simp
    have fit: "?stop<max_snat 64" "?stop+j<max_snat 64" "?stop+j+1<max_snat 64"
      "(?stop+j+1)+(?stop+j+1)<max_snat 64"
      using cap j bound unfolding child_bucket_formula base_Suc by arith+
    have h: "(?stop+j+1)+(?stop+j+1)=nat(shift j)" by (simp add: child_shift_formula base_Suc algebra_simps)
    show ?thesis unfolding s de pe emit_child_def prod.case mop_oarray_extract_def mop_eo_extract_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply (simp_all add: j child_entry_def fit[simplified] h[simplified] prod.case)
      apply (rule gwp_use_spec[OF emit])
      subgoal premises out for vecs
        unfolding mop_oarray_upd_def mop_eo_set_def
        apply (refine_vcg \<open>-\<close>)
        using j restore out
        by (simp_all add: child_entry_def base_Suc emb'_def emit_child_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      using fit(4) h by simp
  qed
  have size: "m<max_snat 64" using cap child_bucket_formula by arith
  have start: "?I 0 (?D,0,initial_bufs)" by (simp add: initial_bufs_def base_def copies_prefix_def)
  have run: "for_loop 0 m (emit_child index) (?D,0,initial_bufs) \<le> SPECT (emb (?I m) (lift_acost all_children_cost))"
    apply (rule for_loop_rule[where C=child_build_cost and I="?I", OF _ size start])
    using step by (simp_all add: emit_child_charge_def emit_copy_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def wfR2_costmult)
  show ?thesis
  proof (rule order.trans[OF run SPECT_emb_mono])
    fix s assume "?I m s"
    obtain dir k parents colours offs where s: "s=(dir,k,parents,colours,offs)" by (cases s)
    then have facts: "dir=?D" "k=K" "length parents=K" "length colours=K" "length offs=K"
      "\<forall>i<K. parents!i=orig!i \<and> colours!i=col!i \<and> offs!i=nat(off!i)"
      using \<open>?I m s\<close> by (simp_all add: len_orig[symmetric] copies_prefix_def)
    have "parents=orig" "colours=col" "offs=map nat off"
      using facts len_col len_off by (intro nth_equalityI; auto simp: K_def)+
    then show "s=(?D,K,orig,col,map nat off)" using facts by (simp add: s)
  qed
qed

definition child_rows_result where
  "child_rows_result zeros = (\<lambda>(dir,(k,b),(parents,offs),st,ids,cs).
      dir=child_directory zeros \<and> k=K \<and> b=nbk \<and> parents=orig \<and> offs=map nat off \<and>
      length st=Suc n \<and> length ids=K \<and> length cs=K \<and>
      (\<forall>u<n. packed_row cs ids (st!u) (copies u) \<and> st!Suc u=st!u+length(copies u)))"

definition child_rows_budget where
  "child_rows_budget = row_loop_cost m count_child_charge + cost'_narray_new K + cost'_narray_new K +
    cost'_narray_new K + all_children_cost + Abstract_Cost.cost ''add'' 4 + build_rows_cost n K"

lemma child_buckets_correct:
  assumes cap: "nbk<max_snat 64"
  shows "child_bucket_count n K m \<le> SPECT (emb (\<lambda>x. x=nbk) (lift_acost (Abstract_Cost.cost ''add'' (4::nat))))"
proof -
  let ?q="n+(K+m)"
  have f: "K+m<max_snat 64" "?q<max_snat 64" "?q+?q<max_snat 64" "?q+?q+1<max_snat 64"
     using cap unfolding child_bucket_formula by arith+
  show ?thesis unfolding child_bucket_count_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using f by (simp_all add: child_bucket_formula emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps algebra_simps)
qed

theorem prepare_copies_correct:
  assumes zeros: "child_zeros zs" and room: "nbk<max_snat 64"
  shows "prepare_copies (child_directory zs) index n m \<le> SPECT (emb (child_rows_result zs) (lift_acost child_rows_budget))"
proof -
  have sizes: "Suc n<max_snat 64" "K<max_snat 64" using room unfolding child_bucket_formula by arith+
  note cnt=count_children[OF room, of zs]
  note emit=emit_children_correct[OF zeros room]
  note bounds=child_buckets_correct[OF room]
  note rows=build_copy_rows_correct[OF sizes]
  show ?thesis unfolding prepare_copies_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF cnt])
    subgoal premises C for p
      unfolding C prod.case mop_array_new_def mop_list_init_def
      apply (refine_vcg \<open>-\<close>)
      apply (rule gwp_use_spec[OF emit])
      subgoal premises E for st1
        unfolding E prod.case apply (rule gwp_bindT_I, rule gwp_use_spec[OF bounds])
        subgoal premises b for nb
          unfolding b apply (rule gwp_bindT_I, rule gwp_use_spec[OF rows])
          subgoal for rr
          proof -
            obtain starts ids cs where rr: "rr=(starts,ids,cs)" by (cases rr)
            assume P: "(case rr of (st,ids,cs) \<Rightarrow> length st=Suc n \<and> length ids=K \<and> length cs=K \<and>
              (\<forall>u<n. packed_row cs ids (st!u) (copies u) \<and> st!Suc u=st!u+length(copies u)))"
            show ?thesis unfolding rr prod.case
              apply (refine_vcg \<open>-\<close>)
              using P by (simp add: rr emb'_def child_rows_result_def child_rows_budget_def lift_acost_propagate add_ac)
          qed
          done
        done
      by (simp_all add: Autoref_Tagging.PROTECT_def)
    done
qed

lemmas prepare_copies_llvm = llvm_costed_refinement[OF prepare_copies_impl.refine[to_hnr, unfolded APP_def] prepare_copies_correct]

lemma child_rows_credits:
  "Sum_any (the_acost (child_rows_budget + Abstract_Cost.cost ''store'' 1)) =
    16*n + 52*K + 24 * m + 57"
proof -
  let ?work="\<lambda>j. sum_list (map (\<lambda>i. child_build_cost i+for_it_cost) [0..<j])"
  have unit_wf: "wfR2 (child_build_cost j+for_it_cost)" for j
    by (simp add: emit_child_charge_def emit_copy_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def wfR2_costmult)
  have wf: "wfR2 (?work j)" for j by (intro wfR2_sum_list) (auto intro: unit_wf)
  have unit: "Sum_any (the_acost (child_build_cost j+for_it_cost))=15+19*length(cvs j)" for j
    unfolding emit_child_charge_def emit_copy_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
        simp add: algebra_simps)
  have total: "Sum_any (the_acost (?work j))=15*j+19*base j" for j
  proof (induction j)
    case 0 then show ?case by (simp add: base_def zero_acost_def)
  next
    case (Suc j)
    have snoc: "?work (Suc j)=?work j+(child_build_cost j+for_it_cost)" by simp
    show ?case unfolding snoc sum_credits_add[OF wf unit_wf] Suc.IH unit base_Suc by arith
  qed
  have w: "wfR2 (build_rows_cost n K)" by (simp add: build_rows_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def wfR2_costmult)
  have rows: "Sum_any (the_acost (build_rows_cost n K))=16*n+30*K+31"
    using build_rows_credit_total[of n K] by (simp add: sum_credits_add w sum_credits_single)
  have fixed: "wfR2 (row_loop_cost m count_child_charge)" "wfR2 for_exit_cost"
    by (simp_all add: row_loop_cost_def for_it_cost_def for_exit_cost_def wfR2_costmult)
  show ?thesis unfolding child_rows_budget_def
    by (simp only: sum_credits_add sum_credits_single wfR2_costmult wfR2_add wfR2_cost fixed wf w rows total;
        unfold row_loop_cost_def for_it_cost_def for_exit_cost_def;
        simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
        simp add: len_orig[symmetric] algebra_simps)
qed

end

definition [llvm_code]: "prepare_copies_into directory idx n m out \<equiv> doM {
    r \<leftarrow> prepare_copies_impl directory idx n m;
    ll_store r out
  }"

lemmas (in merge_graph) prepare_copies_into_correct =
  store_refined_result[OF prepare_copies_llvm, folded prepare_copies_into_def]

declare prepare_copies_impl_def[llvm_inline] count_child_impl_def[llvm_inline] emit_child_impl_def[llvm_inline]

end
