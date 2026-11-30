section \<open>Finding an original vertex's outgoing edge range\<close>
theory Sparse_Row_Search
  imports Sparse_Index Bit_Length
begin

definition index_search_body where
  "index_search_body keys t = (\<lambda>(lo,hi). doN {
     ASSERT (lo \<le> hi);
     span \<leftarrow> SPECc2 ''sub'' (-) hi lo;
     half \<leftarrow> SPECc2 ''udiv'' (div) span 2;
     ASSERT (lo + half < max_snat 64);
     mid \<leftarrow> SPECc2 ''add'' (+) lo half;
     k \<leftarrow> mop_array_nth keys mid;
     small \<leftarrow> SPECc2 ''icmp_ult'' (<) k t;
     MIf small (doN {
       ASSERT (mid+1 < max_snat 64);
       j \<leftarrow> SPECc2 ''add'' (+) mid 1;
       RETURN (j,hi)
     }) (RETURN (lo,mid))
   })"

definition index_bound where
  "index_bound keys m t = doN {
    (lo,hi) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(lo,hi). SPECc2 ''icmp_slt'' (<) lo hi)
      (index_search_body keys t) (0,m);
    RETURN lo
  }"

abbreviation "index_cmp_charge \<equiv> Abstract_Cost.cost ''icmp_slt'' (1::nat)"
definition index_body_charge where
  "index_body_charge = Abstract_Cost.cost ''sub'' 1 + Abstract_Cost.cost ''udiv'' 1 + Abstract_Cost.cost ''add'' 2
      + mop_array_nth_cost + Abstract_Cost.cost ''icmp_ult'' 1 + Abstract_Cost.cost ''if'' (1::nat)"
abbreviation "bound_iter_charge \<equiv> index_cmp_charge + index_body_charge
      + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"
definition index_bound_cost where
  "index_bound_cost m = bit_length m *m bound_iter_charge + (index_cmp_charge + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1)"

definition cut_invariant :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "cut_invariant keys t lo hi \<longleftrightarrow> lo \<le> hi \<and> hi \<le> length keys
    \<and> (\<forall>i<lo. keys!i<t) \<and> (\<forall>i\<ge>hi. i<length keys \<longrightarrow> t\<le>keys!i)"

definition cut_at where
  "cut_at keys t = length (filter (\<lambda>k. k<t) keys)"

lemma cut_found:
  assumes I: "cut_invariant keys t i i"
  shows "cut_at keys t=i"
proof -
  have left: "keys!j<t" if "j<i" for j using I that unfolding cut_invariant_def by blast
  have right: "t\<le>keys!j" if "i\<le>j" "j<length keys" for j using I that unfolding cut_invariant_def by blast
  have eq: "(keys!j<t) = (j<i)" if "j<length keys" for j
    using left[of j] right[of j] that by arith
  have pre: "filter (\<lambda>k. k<t) keys = take i keys"
    by (rule filter_eligible_prefix) (simp add: eq)
  then show ?thesis using I by (simp add: cut_at_def cut_invariant_def)
qed

lemma half_bits:
  fixes remainder span :: nat assumes "0 < span" "remainder \<le> span div 2"
  shows "Suc (bit_length remainder) \<le> bit_length span"
proof -
  have "bit_length remainder \<le> bit_length (span div 2)" using assms(2) Discrete.log_le_iff[OF assms(2)]
    by (auto simp: bit_length_def)
  with bit_length_step[OF assms(1)] show ?thesis by simp
qed

lemma index_search_step:
  assumes order: "linorder_class.sorted keys" and room: "length keys < max_snat 64"
    and I: "cut_invariant keys t lo hi" and go: "lo<hi"
  shows "index_search_body keys t (lo,hi) \<le> SPECT (emb (\<lambda>(a,b). cut_invariant keys t a b
    \<and> Suc (bit_length (b-a)) \<le> bit_length (hi-lo)) (lift_acost index_body_charge))"
proof -
  let ?mid = "lo + (hi-lo) div 2"
  have sz: "hi \<le> length keys" using I by (simp add: cut_invariant_def)
  have mid: "lo \<le> ?mid" "?mid < hi" using go by arith+
  have ix: "?mid<length keys" "Suc ?mid<max_snat 64" using sz mid room by arith+
  have left: "keys!j \<le> keys!?mid" if "j\<le>?mid" for j
    by (rule sorted_nth_mono[OF order that ix(1)])
  have right: "keys!?mid \<le> keys!j" if "?mid\<le>j" "j<length keys" for j
    by (rule sorted_nth_mono[OF order that])
  have smaller: "cut_invariant keys t (Suc ?mid) hi" if "keys!?mid<t"
    using I mid unfolding cut_invariant_def
    by (intro conjI; (rule Suc_leI, fact)?) (auto simp only: less_Suc_eq_le intro: le_less_trans[OF left that])
  have larger: "cut_invariant keys t lo ?mid" if "t\<le>keys!?mid"
  proof -
    have upper: "\<forall>j\<ge>?mid. j<length keys \<longrightarrow> t\<le>keys!j"
      by (intro allI impI; rule order_trans[OF that right]; assumption)
    show ?thesis using I mid(1) less_imp_le[OF ix(1)] upper unfolding cut_invariant_def by blast
  qed
  have half: "Suc (bit_length (hi-Suc ?mid)) \<le> bit_length (hi-lo)"
     "Suc (bit_length (?mid-lo)) \<le> bit_length (hi-lo)"
    by (rule half_bits; use go in arith)+
  show ?thesis
    unfolding index_search_body_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises A
      apply (rule emb_leI)
      subgoal using smaller[OF A(4)] half(1) by simp
      by (simp add: index_body_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
    subgoal using ix(2) by simp
    subgoal premises A
      apply (rule emb_leI)
      subgoal using larger[OF linorder_not_less[THEN iffD1, OF A(4)]] half(2) by simp
      unfolding index_body_charge_def
      by (simp only: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def numeral_eq_enat)
    using ix go by simp_all
qed

lemma index_bound_correct:
  fixes keys :: "nat list"
  assumes size: "m=length keys" "m < max_snat 64" and order: "linorder_class.sorted keys"
  shows "index_bound keys m t \<le> SPECT (emb (\<lambda>i. i=cut_at keys t) (lift_acost (index_bound_cost m)))"
proof -
  let ?I = "\<lambda>(a,b). cut_invariant keys t a b"
  let ?g = "\<lambda>s::nat\<times>nat. fst s < snd s"
  let ?E = "\<lambda>s::nat\<times>nat. bit_length (snd s - fst s) *m bound_iter_charge"
  let ?test = "\<lambda>(lo,hi). SPECc2 ''icmp_slt'' (<) lo hi"
  have W: "monadic_WHILEIT (\<lambda>_. True) ?test (index_search_body keys t) (0,m)
    \<le> SPECT (emb (\<lambda>s. ?I s \<and> \<not>?g s) (lift_acost (?E (0,m)
      + (index_cmp_charge + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1))))"
  proof (rule NREST_Loops.while_rule[where B="\<lambda>_. index_body_charge"])
    show "?I (0,m)" using size by (simp add: cut_invariant_def)
    show "wfR2 (?E s)" for s by (simp add: wfR2_costmult index_body_charge_def)
    show "?test s \<le> SPECT [?g s \<mapsto> lift_acost index_cmp_charge]" for s
      by (cases s) (simp add: SPECc2_def lift_acost_cost one_enat_def)
    fix s assume I: "?I s" and go: "?g s"
    obtain a b where s: "s=(a,b)" by (cases s)
    note step = index_search_step[OF order size(2)[unfolded size(1)] I[unfolded s prod.case] go[unfolded s fst_conv snd_conv]]
    show "index_search_body keys t s \<le> SPECT (emb (\<lambda>s'. ?I s' \<and> ?E s' + bound_iter_charge \<le> ?E s) (lift_acost index_body_charge))"
      apply (rule order.trans[OF step[folded s] SPECT_emb_mono])
      by (auto simp: s costmult_Suc intro: costmult_mono_nat split: prod.splits)
  qed
  show ?thesis unfolding index_bound_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF W])
    subgoal for s
    proof -
      obtain a b where s: "s=(a,b)" by (cases s)
      assume "?I s \<and> \<not>?g s"
      then have I: "cut_invariant keys t a b" and stop: "\<not>a<b" by (simp_all add: s)
      have "a=b" using I stop by (simp add: cut_invariant_def)
      hence eq: "cut_at keys t=a" using I cut_found by blast
      show ?thesis by (auto simp: s eq index_bound_cost_def emb'_def intro!: gwp_RETURNT_I)
    qed
    done
qed

definition sparse_row where
  "sparse_row keys m u = doN {
     tail \<leftarrow> SPECc1 ''zext'' id u;
     ASSERT (tail * key_base < max_unat 128);
     low \<leftarrow> SPECc2 ''mul'' (*) tail (unat_const TYPE(128) key_base);
     count \<leftarrow> SPECc1 ''zext'' id m;
     ASSERT (low + count < max_unat 128);
     high \<leftarrow> SPECc2 ''add'' (+) low count;
     a \<leftarrow> index_bound keys m low;
     b \<leftarrow> index_bound keys m high;
     RETURN (a,b)
   }"

definition sparse_row_cost where "sparse_row_cost m = Abstract_Cost.cost ''zext'' 2 + Abstract_Cost.cost ''mul'' 1
   + Abstract_Cost.cost ''add'' 1 + index_bound_cost m + index_bound_cost m"

lemma between_cuts:
  fixes xs :: "nat list"
  assumes "linorder_class.sorted xs" "a\<le>b"
  shows "take (cut_at xs b-cut_at xs a) (drop (cut_at xs a) xs) =
    filter (\<lambda>k. a\<le>k \<and> k<b) xs"
  using assms
proof (induction xs)
  case Nil then show ?case by (simp add: cut_at_def)
next
  case (Cons x xs)
  have ord: "linorder_class.sorted xs" "\<forall>z\<in>set xs. x\<le>z" using Cons.prems by simp_all
  have empty: "filter (\<lambda>k. k<t) xs = []" if "t\<le>x" for t
    using ord that by (auto simp: filter_empty_conv)
  show ?case using Cons.IH[OF ord(1) Cons.prems(2)] Cons.prems(2)
    by (cases "x<a"; cases "x<b"; simp add: cut_at_def empty)
qed

lemma sparse_row_interval:
  fixes u :: nat
  assumes m: "m=length es" "m<max_snat 64"
  defines "keys \<equiv> sparse_index es"
  defines "a \<equiv> cut_at keys (u*key_base)" and "b \<equiv> cut_at keys (u*key_base+m)"
  shows "a\<le>b" "b\<le>m" "take (b-a) (drop a keys) = filter (\<lambda>k. key_tail k=u) keys"
proof -
  let ?lo = "u*key_base" and ?hi = "u*key_base+m"
  have len: "m=length keys" and ord: "linorder_class.sorted keys"
    using m by (simp_all add: keys_def sparse_index_def raw_index_def)
  have mr: "m<key_base" using m(2) by (simp add: max_snat_def)
  have match_key: "(?lo\<le>k \<and> k<?hi) = (key_tail k=u)" if "k\<in>set keys" for k
  proof -
    have mem: "k\<in>edge_index_key es ` {0..<length es}"
      using that by (simp add: keys_def sparse_index_def raw_index_def)
    obtain i where i: "i<m" "k = fst (es!i)*key_base+i"
      using mem by (auto simp: edge_index_key_def m(1))
    have "i<key_base" using i mr by simp
    then show ?thesis unfolding i(2) using i(1) mr by (simp; arith)
  qed
  show "a\<le>b" unfolding a_def b_def cut_at_def by (induction keys) auto
  show "b\<le>m" unfolding b_def cut_at_def len by (rule length_filter_le)
  have same: "filter (\<lambda>k. ?lo\<le>k \<and> k<?hi) keys = filter (\<lambda>k. key_tail k=u) keys"
    by (rule filter_cong[OF refl]) (rule match_key)
  show "take (b-a) (drop a keys) = filter (\<lambda>k. key_tail k=u) keys"
    using between_cuts[OF ord, of ?lo ?hi] same by (simp add: a_def b_def)
qed

theorem sparse_row_correct:
  assumes m: "m=length es" "m<max_snat 64" and u: "u<key_base"
  defines "keys \<equiv> sparse_index es"
  shows "sparse_row keys m u \<le> SPECT (emb (\<lambda>(a,b).
     a = cut_at keys (u*key_base) \<and> b = cut_at keys (u*key_base+m) \<and>
     a\<le>b \<and> b\<le>m \<and> take (b-a) (drop a keys) = filter (\<lambda>k. key_tail k=u) keys)
     (lift_acost (sparse_row_cost m)))"
proof -
  let ?lo = "u*key_base" and ?hi = "u*key_base+m"
  have len: "m=length keys" and ord: "linorder_class.sorted keys"
    using m by (simp_all add: keys_def sparse_index_def raw_index_def)
  have mr: "m<key_base" using m(2) by (simp add: max_snat_def)
  have bounds: "?lo<max_unat 128" "?hi<max_unat 128"
    using u mr unfolding max_unat_def by simp_all
  note bisect = index_bound_correct[OF len m(2) ord]
  show ?thesis unfolding sparse_row_def SPECc1_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF bisect])
    subgoal for a
      apply (rule gwp_bindT_I)
      apply (rule gwp_use_spec[OF bisect])
      apply (refine_vcg \<open>-\<close>)
      using sparse_row_interval[OF m, of u, folded keys_def]
      by (simp add: emb'_def sparse_row_cost_def lift_acost_propagate lift_acost_cost sym_cost_simps)
    using bounds by simp_all
qed

sepref_def index_bound_impl is "uncurry2 index_bound"
  :: "(array_assn index_key_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a index_key_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding index_bound_def index_search_body_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

sepref_register index_bound
sepref_def sparse_row_impl is "uncurry2 sparse_row"
  :: "(array_assn index_key_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
  unfolding sparse_row_def
  by sepref

lemmas sparse_row_llvm = llvm_costed_refinement[OF sparse_row_impl.refine[to_hnr, unfolded APP_def] sparse_row_correct]

declare index_bound_impl_def[llvm_inline] sparse_row_impl_def[llvm_inline]

definition [llvm_code]: "sparse_row_into keys m u out \<equiv> doM {
    r \<leftarrow> sparse_row_impl keys m u;
    ll_store r out
  }"

lemmas sparse_row_into_correct = store_refined_result[OF sparse_row_llvm, folded sparse_row_into_def]

theorem (in input_graph) sparse_row_public:
  assumes m: "length es < max_snat 64" and u: "u<key_base"
  defines "keys \<equiv> sparse_index es"
  shows "sparse_row keys (length es) u \<le> SPECT (emb (\<lambda>(a,b).
     a\<le>b \<and> b\<le>length es \<and>
     (let row=take (b-a) (drop a keys) in map (\<lambda>k. key_edge k) row =
         filter (\<lambda>i. fst (es!i)=u) [0..<length es] \<and>
       map (\<lambda>k. fst (snd (es!key_edge k))) row = heads u))
     (lift_acost (sparse_row_cost (length es))))"
proof -
  have room: "length es < key_base" using m by (simp add: max_snat_def)
  show ?thesis unfolding keys_def
    apply (rule order.trans[OF sparse_row_correct[OF refl m u] SPECT_emb_mono])
    using sparse_index_stable[OF room, of u] sparse_index_heads[OF room, of u]
    by (auto simp: Let_def split: prod.splits)
qed

lemmas (in input_graph) sparse_row_into_public = store_refined_result[OF
    llvm_costed_refinement[OF sparse_row_impl.refine[to_hnr, unfolded APP_def] sparse_row_public],
    folded sparse_row_into_def]


lemma sparse_row_credit_total:
  "Sum_any (the_acost (sparse_row_cost m + Abstract_Cost.cost ''store'' 1)) = 22 * bit_length m + 11"
  unfolding sparse_row_cost_def index_bound_cost_def index_body_charge_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

end
