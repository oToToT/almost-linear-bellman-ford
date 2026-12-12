section \<open>Construction of stable sparse rows on 64-bit arrays\<close>
theory Build_Rows
  imports Merge_Cursor "Mikan_Math.Stable_Rows"
begin

definition row_count_body where
  "row_count_body keys i counts = doN {
     u \<leftarrow> mop_array_nth keys i;
     c \<leftarrow> mop_array_nth counts u;
     ASSERT (c+1 < max_snat 64);
     c \<leftarrow> SPECc2 ''add'' (+) c 1;
     mop_array_upd counts u c
   }"

definition row_prefix_body where
  "row_prefix_body u = (\<lambda>(counts,st). doN {
     c \<leftarrow> mop_array_nth counts u;
     a \<leftarrow> mop_array_nth st u;
     ASSERT (a+c < max_snat 64);
     b \<leftarrow> SPECc2 ''add'' (+) a c;
     ASSERT (u+1 < max_snat 64);
     v \<leftarrow> SPECc2 ''add'' (+) u 1;
     st \<leftarrow> mop_array_upd st v b;
     counts \<leftarrow> mop_array_upd counts u a;
     RETURN (counts,st)
   })"

definition row_emit_body where
  "row_emit_body keys values i = (\<lambda>(cursors,ids,data). doN {
     u \<leftarrow> mop_array_nth keys i;
     p \<leftarrow> mop_array_nth cursors u;
     x \<leftarrow> mop_array_nth values i;
     ids \<leftarrow> mop_array_upd ids p i;
     data \<leftarrow> mop_array_upd data p x;
     ASSERT (p+1 < max_snat 64);
     q \<leftarrow> SPECc2 ''add'' (+) p 1;
     cursors \<leftarrow> mop_array_upd cursors u q;
     RETURN (cursors,ids,data)
   })"

definition build_rows where
  "build_rows n m keys values = doN {
     counts \<leftarrow> mop_array_new vid_assn 0 n;
     counts \<leftarrow> for_loop 0 m (row_count_body keys) counts;
     ASSERT (n+1 < max_snat 64);
     len \<leftarrow> SPECc2 ''add'' (+) n 1;
     st \<leftarrow> mop_array_new vid_assn 0 len;
     (cursors,st) \<leftarrow> for_loop 0 n row_prefix_body (counts,st);
     ids \<leftarrow> mop_array_new vid_assn 0 m;
     data \<leftarrow> mop_array_new vid_assn 0 m;
     (_,ids,data) \<leftarrow> for_loop 0 m (row_emit_body keys values) (cursors,ids,data);
     RETURN (st,ids,data)
   }"

abbreviation "count_charge \<equiv> mop_array_nth_cost + mop_array_nth_cost + mop_array_upd_cost + cost ''add'' (1::nat)"
abbreviation "prefix_charge \<equiv> count_charge + mop_array_upd_cost + cost ''add'' (1::nat)"
abbreviation "emit_charge \<equiv> count_charge + mop_array_nth_cost + mop_array_upd_cost + mop_array_upd_cost"
definition row_loop_cost where "row_loop_cost k c = k *m (c + for_it_cost) + for_exit_cost"

lemma row_loop_rule:
  fixes init :: "'s" and I :: "nat \<Rightarrow> 's \<Rightarrow> bool"
  assumes "k < max_snat 64" "I 0 init" "wfR2 c"
    "\<And>i s. i<k \<Longrightarrow> I i s \<Longrightarrow> body i s \<le> SPECT (emb (I (Suc i)) (lift_acost c))"
  shows "for_loop 0 k body init \<le> SPECT (emb (I k) (lift_acost (row_loop_cost k c)))"
  unfolding row_loop_cost_def using for_loop_rule[where C="\<lambda>_. c" and a=0 and b=k and I=I and body=body and s\<^sub>0=init]
  assms by (simp add: sum_list_const_costmult)

definition build_rows_cost where
  "build_rows_cost n m = cost'_narray_new n + row_loop_cost m count_charge
      + cost ''add'' 1 + cost'_narray_new (Suc n) + row_loop_cost n prefix_charge
      + cost'_narray_new m + cost'_narray_new m + row_loop_cost m emit_charge"

context row_layout
begin

definition counted where
  "counted i counts \<longleftrightarrow> length counts=n \<and> (\<forall>u<n. counts!u=length (prefix i u))"

definition prefixed where
  "prefixed i = (\<lambda>(cursors,st). length cursors=n \<and> length st=Suc n
      \<and> (\<forall>u<n. cursors!u = (if u<i then starts!u else length (prefix m u)))
      \<and> (\<forall>u\<le>i. st!u = starts!u))"

definition emitted where
  "emitted values i = (\<lambda>(cursors,ids,data). length cursors=n \<and> length ids=m \<and> length data=m
     \<and> (\<forall>u<n. cursors!u=starts!u + length (prefix i u))
     \<and> (\<forall>j<i. ids!(slot j)=j \<and> data!(slot j)=values!j))"

lemma count_loop:
  assumes room: "m < max_snat 64"
  shows "for_loop 0 m (row_count_body keys) (replicate n 0)
      \<le> SPECT (emb (counted m) (lift_acost (row_loop_cost m count_charge)))"
proof (rule row_loop_rule[where I=counted])
  show "counted 0 (replicate n 0)" by (simp add: counted_def prefix_def)
  fix i counts assume i: "i<m" and I: "counted i counts"
  have bounds: "keys!i < length counts" "counts!(keys!i) + 1 < max_snat 64"
    using key_range[OF i] room i I prefix_len[of i "keys!i"] by (auto simp: counted_def)
  have cursors: "counted (Suc i) (counts[keys!i := counts!(keys!i)+1])" using I key_range[OF i]
    by (auto simp: counted_def prefix_Suc nth_list_update)
  show "row_count_body keys i counts \<le> SPECT (emb (counted (Suc i)) (lift_acost count_charge))"
    unfolding row_count_body_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using bounds i cursors by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
qed (use room in auto)

lemma prefix_loop:
  assumes nr: "Suc n < max_snat 64" and mr: "m < max_snat 64" and C: "counted m counts"
  shows "for_loop 0 n row_prefix_body (counts,replicate (Suc n) 0)
     \<le> SPECT (emb (prefixed n) (lift_acost (row_loop_cost n prefix_charge)))"
proof (rule row_loop_rule[where I=prefixed])
  show "prefixed 0 (counts,replicate (Suc n) 0)" using C by (simp add: prefixed_def counted_def starts_zero)
  fix u s assume u: "u<n" and I: "prefixed u s"
  obtain a b where s: "s=(a,b)" by (cases s)
  have ab: "length a=n" "length b=Suc n" "a!u=length (prefix m u)" "b!u=starts!u"
    using I u by (auto simp: s prefixed_def)
  have v: "Suc u < max_snat 64" using nr u by simp
  have sum: "b!u + a!u = starts!Suc u" using ab starts_Suc[OF u] by simp
  have fit: "b!u + a!u < max_snat 64" using sum starts_bound[of "Suc u"] u mr by simp
  have hi: "Suc u < length b" using ab u by simp
  have cursors: "prefixed (Suc u) (a[u:=b!u],b[Suc u:=b!u + a!u])"
    using I u sum ab hi nth_list_update_eq[OF hi] by (auto simp: s prefixed_def nth_list_update less_Suc_eq le_Suc_eq)
  show "row_prefix_body u s \<le> SPECT (emb (prefixed (Suc u)) (lift_acost prefix_charge))"
    unfolding row_prefix_body_def s prod.case mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using ab(1,2) u fit v cursors by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
qed (use nr in auto)

lemma emit_loop:
  assumes mr: "m < max_snat 64" and vals: "length values=m" and P: "prefixed n (cursors,st)"
  shows "for_loop 0 m (row_emit_body keys values) (cursors,replicate m 0,replicate m 0)
    \<le> SPECT (emb (emitted values m) (lift_acost (row_loop_cost m emit_charge)))"
proof (rule row_loop_rule[where I="emitted values"])
  show "emitted values 0 (cursors,replicate m 0,replicate m 0)"
    using P by (simp add: prefixed_def emitted_def prefix_def)
  fix i s assume i: "i<m" and I: "emitted values i s"
  obtain a b d where s: "s=(a,b,d)" by (cases s)
  let ?u = "keys!i"
  let ?p = "a!?u"
  have p: "?p=slot i" using I key_range[OF i] by (simp add: s emitted_def slot_def)
  have len: "length a=n" "length b=m" "length d=m" using I by (simp_all add: s emitted_def)
  have ix: "?p<m" using p slot_spec(1)[OF i] by simp
  have old: "slot j \<noteq> slot i" if "j<i" for j
    using slot_spec(2)[of j] slot_spec(2)[OF i] that i by auto
  have step: "emitted values (Suc i) (a[?u:=?p+1],b[?p:=i],d[?p:=values!i])"
    using I i key_range[OF i] p ix old
    by (auto simp: emitted_def s less_Suc_eq nth_list_update prefix_Suc slot_def[symmetric]; blast)
  show "row_emit_body keys values i s \<le> SPECT (emb (emitted values (Suc i)) (lift_acost emit_charge))"
    unfolding row_emit_body_def s prod.case mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using key_range[OF i] len i vals ix mr step
    by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
qed (use mr in auto)

lemma emitted_result:
  assumes E: "emitted values m (a,ids,data)"
  shows "ids=flat" "data=map ((!) values) flat"
proof -
  have eq: "ids!p=flat!p \<and> data!p=values!(flat!p)" if p: "p<m" for p
    using E slot_inverse[OF p] by (auto simp: emitted_def dest!: spec[where x="flat!p"])
  show "ids=flat" "data=map ((!) values) flat" using E eq flat_len
    by (intro nth_equalityI; auto simp: emitted_def)+
qed

theorem build_rows_correct:
  assumes nr: "Suc n < max_snat 64" and mr: "m < max_snat 64" and vals: "length values=m"
  shows "build_rows n m keys values \<le> SPECT (emb (\<lambda>r. r=(starts,flat,map ((!) values) flat))
    (lift_acost (build_rows_cost n m)))"
  unfolding build_rows_def mop_array_new_def mop_list_init_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF count_loop[OF mr]])
  subgoal premises C for counts
    apply (refine_vcg \<open>-\<close>)
    subgoal
      unfolding Suc_eq_plus1[symmetric]
      apply (rule gwp_use_spec[OF prefix_loop[OF nr mr C(2)]])
      subgoal for result
      proof (cases result)
        case (Pair a st)
        assume "prefixed n result" then have P: "prefixed n (a,st)" by (simp add: Pair)
        have st: "st=starts" using P starts_len by (intro nth_equalityI) (auto simp: prefixed_def)
        show ?thesis
          unfolding Pair prod.case
          apply (refine_vcg \<open>-\<close>)
          apply (rule gwp_use_spec[OF emit_loop[OF mr vals P]])
          subgoal for z
          proof -
            obtain b ids data where z: "z=(b,ids,data)" by (cases z)
            assume "emitted values m z" then have E: "emitted values m (b,ids,data)" by (simp add: z)
            show ?thesis unfolding z prod.case
              apply (refine_vcg \<open>-\<close>)
              apply (rule emb_leI)
              subgoal using st emitted_result[OF E] by simp
              by (simp add: build_rows_cost_def lift_acost_propagate lift_acost_cost sym_cost_simps)
          qed
          by simp_all
      qed
      done
    using nr by simp_all
  by simp_all

end

sepref_def build_rows_impl is "uncurry3 build_rows"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k
      \<rightarrow>\<^sub>a array_assn vid_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a array_assn vid_assn"
  unfolding build_rows_def for_loop_def row_count_body_def row_prefix_body_def row_emit_body_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

lemmas (in row_layout) build_rows_impl_correct =
  llvm_costed_refinement[OF build_rows_impl.refine[to_hnr, unfolded APP_def] build_rows_correct]

definition [llvm_code]: "build_rows_into n m keys values out \<equiv> doM {
    r \<leftarrow> build_rows_impl n m keys values;
    ll_store r out
  }"

lemmas (in row_layout) build_rows_into_correct =
  store_refined_result[OF build_rows_impl_correct, folded build_rows_into_def]

lemma build_rows_credit_total:
  "Sum_any (the_acost (build_rows_cost n m + cost ''store'' 1)) = 16 * n + 30 * m + 32"
  unfolding build_rows_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost; simp add: algebra_simps)

context merge_graph
begin

theorem build_copy_rows_correct:
  assumes nr: "Suc n < max_snat 64" and kr: "K < max_snat 64"
  shows "build_rows n K orig col \<le> SPECT (emb (\<lambda>(st,ids,cs).
     length st = Suc n \<and> length ids = K \<and> length cs = K \<and>
     (\<forall>u<n. packed_row cs ids (st!u) (copies u) \<and> st!Suc u=st!u + length (copies u)))
     (lift_acost (build_rows_cost n K)))"
proof -
  interpret R: row_layout n orig by unfold_locales (use copy_vertex in \<open>auto simp: K_def\<close>)
  let ?ids = "concat R.rows"
  let ?cs = "map ((!) col) ?ids"
  have row: "R.rows!u = R.prefix K u" if "u<n" for u
    using R.prefix_full[OF that] by (simp add: K_def)
  have copies: "copies u = map (\<lambda>j. (col!j,j)) (R.rows!u)" if "u<n" for u
    using row[OF that] by (simp add: copies_def R.prefix_def)
  have rows: "packed_row ?cs ?ids (R.starts!u) (copies u) \<and>
     R.starts!Suc u = R.starts!u + length (copies u)" if u: "u<n" for u
  proof -
    have hi: "R.starts!Suc u = R.starts!u + length (R.rows!u)"
      using R.starts_Suc[OF u] R.prefix_full[OF u] by simp
    have room: "R.starts!u + length (R.rows!u) \<le> length ?ids"
      using hi R.starts_bound[of "Suc u"] u R.flat_len by simp
    have ix: "u < length R.rows" using u by (simp add: edge_rows_def)
    have entries: "?ids!(R.starts!u+j) = R.rows!u!j" if j: "j<length (R.rows!u)" for j
      using arg_cong[OF row_positions[OF ix], of "\<lambda>xs. xs!j"] by (simp add: out_edges_def hi j)
    show ?thesis unfolding packed_row_def copies[OF u]
      using room hi entries by auto
  qed
  have fit: "length orig < max_snat 64" "length col = length orig" using kr len_col by (simp_all add: K_def)
  note build = R.build_rows_correct[OF nr fit]
  show ?thesis unfolding K_def
    apply (rule order.trans[OF build SPECT_emb_mono])
    using rows R.starts_len R.flat_len by (auto simp: K_def)
qed

lemmas build_copy_rows_impl_correct =
  llvm_costed_refinement[OF build_rows_impl.refine[to_hnr, unfolded APP_def] build_copy_rows_correct]

lemmas build_copy_rows_into_correct =
  store_refined_result[OF build_copy_rows_impl_correct, folded build_rows_into_def]

end

subsection \<open>Forward and reverse adjacency for the compact solver\<close>

definition build_adjacency where
  "build_adjacency n m ef et = doN {
    fwd \<leftarrow> build_rows n m ef et;
    revrows \<leftarrow> build_rows n m et ef;
    RETURN (fwd,revrows)
  }"

theorem build_adjacency_correct:
  assumes n: "Suc n < max_snat 64" and m: "m < max_snat 64"
    and len: "length ef=m" "length et=m"
    and ends: "\<And>i. i<m \<Longrightarrow> ef!i<n" "\<And>i. i<m \<Longrightarrow> et!i<n"
  shows "build_adjacency n m ef et \<le> SPECT (emb (\<lambda>r. r=(packed_adjacency n ef et,packed_adjacency n et ef))
    (lift_acost (build_rows_cost n m + build_rows_cost n m)))"
proof -
  interpret F: row_layout n ef by unfold_locales (simp add: len ends)
  interpret B: row_layout n et by unfold_locales (simp add: len ends)
  note fwd = F.build_rows_correct[of et, unfolded len, OF n m refl]
  note revrows = B.build_rows_correct[of ef, unfolded len, OF n m refl]
  show ?thesis
    unfolding build_adjacency_def packed_adjacency_def Let_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF fwd])
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF revrows])
    apply (refine_vcg \<open>-\<close>)
    by (simp add: emb'_def lift_acost_propagate)
qed

abbreviation "adjacency_assn \<equiv> array_assn vid_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a array_assn vid_assn"

sepref_register build_rows

sepref_def build_adjacency_impl is "uncurry3 build_adjacency"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k
     \<rightarrow>\<^sub>a adjacency_assn \<times>\<^sub>a adjacency_assn"
  unfolding build_adjacency_def
  by sepref

lemmas build_adjacency_impl_correct =
  llvm_costed_refinement[OF build_adjacency_impl.refine[to_hnr, unfolded APP_def] build_adjacency_correct]

definition [llvm_code]: "build_adjacency_into n m ef et out \<equiv> doM {
    r \<leftarrow> build_adjacency_impl n m ef et;
    ll_store r out
  }"

lemmas build_adjacency_into_correct =
  store_refined_result[OF build_adjacency_impl_correct, folded build_adjacency_into_def]

lemma build_adjacency_credit_total:
  "Sum_any (the_acost (build_rows_cost n m + build_rows_cost n m + cost ''store'' 1)) = 32 * n + 60 * m + 63"
  unfolding build_rows_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost; simp add: algebra_simps)

declare build_rows_impl_def [llvm_inline] build_adjacency_impl_def [llvm_inline]

end
