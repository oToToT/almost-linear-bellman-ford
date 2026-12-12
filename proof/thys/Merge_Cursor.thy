section \<open>The ordered copy cursor for merge\<close>
theory Merge_Cursor
  imports Dijkstra "Mikan_Math.Merge_Copy_Work"
begin

text \<open>The two half-open intervals index source and destination copies in a single
  table of colours. For each source position we write the first ineligible destination
  position. An empty eligible prefix is represented by the beginning of the destination row.\<close>

definition ordered_interval :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "ordered_interval cs a b \<longleftrightarrow> (\<forall>i j. a \<le> i \<and> i \<le> j \<and> j < b \<longrightarrow> cs!i \<le> cs!j)"

definition copy_cut where
  "copy_cut cs a b colour j \<longleftrightarrow> a \<le> j \<and> j \<le> b \<and>
     (\<forall>h\<in>{a..<b}. (h < j) = (cs!h \<le> colour))"

type_synonym cursor_state = "nat \<times> nat \<times> nat list"

definition cursor_body :: "nat list \<Rightarrow> nat \<Rightarrow> cursor_state \<Rightarrow> (cursor_state,ecost) nrest" where
  "cursor_body cs b \<equiv> \<lambda>(i,j,out). doN {
    inside \<leftarrow> SPECc2 ''icmp_slt'' (<) j b;
    advance \<leftarrow> MIf inside (doN {
      x \<leftarrow> mop_array_nth cs i;
      y \<leftarrow> mop_array_nth cs j;
      SPECc2 ''icmp_sle'' (\<le>) y x
    }) (RETURN False);
    MIf advance (doN {
      ASSERT (j+1 < max_snat 64);
      j \<leftarrow> SPECc2 ''add'' (+) j 1;
      RETURN (i,j,out)
    }) (doN {
      out \<leftarrow> mop_array_upd out i j;
      ASSERT (i+1 < max_snat 64);
      i \<leftarrow> SPECc2 ''add'' (+) i 1;
      RETURN (i,j,out)
    })
  }"

definition merge_cursor where
  "merge_cursor cs sa se da de out = doN {
    (_,_,out) \<leftarrow> monadic_WHILEIT (\<lambda>_. True)
      (\<lambda>(i,j,out). SPECc2 ''icmp_slt'' (<) i se) (cursor_body cs de) (sa,da,out);
    RETURN out
  }"

definition cursor_guard_cost :: "(string,nat) acost" where "cursor_guard_cost = cost ''icmp_slt'' 1"
definition cursor_body_cost :: "(string,nat) acost" where
  "cursor_body_cost = cost ''icmp_slt'' 1 + cost ''if'' 2 + cost ''load'' 2 + cost ''ofs_ptr'' 3
    + cost ''icmp_sle'' 1 + cost ''store'' 1 + cost ''add'' 1"
definition cursor_iteration where
  "cursor_iteration = cursor_guard_cost + cursor_body_cost + cost ''if'' 1 + cost ''call'' 1"
definition cursor_cost where
  "cursor_cost n m = (n+m) *m cursor_iteration + (cursor_guard_cost + cost ''if'' 1 + cost ''call'' 1)"

lemma cursor_cost_total:
  "Sum_any (the_acost (cursor_cost n m)) = 14 * (n+m) + 3"
  unfolding cursor_cost_def cursor_iteration_def cursor_body_cost_def cursor_guard_cost_def
  by (simp only: sum_credits_add sum_credits_single sum_credits_mult wfR2_costmult wfR2_add wfR2_cost;
      simp add: mult.commute)

theorem (in merge_ctx) cursor_credits_region:
  "(\<Sum>(u,v,w)\<leftarrow>edges. Sum_any (the_acost (cursor_cost (length (copies u)) (length (copies v))))) =
   3 * length edges + 14 * (\<Sum>child\<leftarrow>children. \<Sum>x\<leftarrow>fst child. incident_count (index!x))"
proof -
  have each: "(\<Sum>(u,v,w)\<leftarrow>es. Sum_any (the_acost (cursor_cost (length (copies u)) (length (copies v))))) =
      3 * length es + 14 * (\<Sum>(u,v,w)\<leftarrow>es. length (copies u) + length (copies v))" for es :: "arc list"
    by (induction es) (auto simp: cursor_cost_total algebra_simps)
  show ?thesis by (subst each, subst cursor_advances_by_child) simp
qed

locale copy_rows =
  fixes cs :: "nat list" and sa se da de :: nat and initial :: "nat list"
  assumes src: "sa \<le> se" "se \<le> length cs" "se \<le> length initial" "se < max_snat 64"
    and dst: "da \<le> de" "de \<le> length cs" "de < max_snat 64"
    and order: "ordered_interval cs sa se" "ordered_interval cs da de"
begin

definition written where
  "written i out \<longleftrightarrow> length out = length initial \<and> (\<forall>r<length initial.
    if sa \<le> r \<and> r < i then copy_cut cs da de (cs!r) (out!r) else out!r = initial!r)"

definition cursor_inv :: "cursor_state \<Rightarrow> bool" where
  "cursor_inv = (\<lambda>(i,j,out). sa \<le> i \<and> i \<le> se \<and> da \<le> j \<and> j \<le> de \<and> written i out
    \<and> (\<forall>h\<in>{da..<j}. \<forall>r\<in>{i..<se}. cs!h \<le> cs!r))"

definition steps_left :: "cursor_state \<Rightarrow> nat" where
  "steps_left = (\<lambda>(i,j,out). (se-i) + (de-j))"

lemma advance_destination:
  assumes I: "cursor_inv (i,j,out)" and alive: "i < se" "j < de" "cs!j \<le> cs!i"
  shows "cursor_inv (i,Suc j,out)"
proof -
  have mono: "\<And>r. i \<le> r \<Longrightarrow> r < se \<Longrightarrow> cs!j \<le> cs!r"
    using I order(1) alive unfolding cursor_inv_def ordered_interval_def by (auto intro: order_trans)
  show ?thesis using I alive mono by (auto simp: cursor_inv_def less_Suc_eq)
qed

lemma advance_source:
  assumes I: "cursor_inv (i,j,out)" and alive: "i < se" and stop: "\<not>(j < de \<and> cs!j \<le> cs!i)"
  shows "cursor_inv (Suc i,j,out[i:=j])"
proof -
  have U: "\<And>h. j \<le> h \<Longrightarrow> h < de \<Longrightarrow> cs!i < cs!h"
    using I stop order(2) unfolding cursor_inv_def ordered_interval_def
    by (auto; metis le_less_trans not_less order_trans)
  have cut: "copy_cut cs da de (cs!i) j"
  proof -
    have J: "da \<le> j" "j \<le> de" and L: "\<forall>h\<in>{da..<j}. \<forall>r\<in>{i..<se}. cs!h \<le> cs!r"
      using I by (simp_all add: cursor_inv_def)
    have "(h<j) = (cs!h \<le> cs!i)" if "h \<in> {da..<de}" for h
    proof (cases "h<j")
      case True
      have h: "h\<in>{da..<j}" using True that by simp
      have r: "i\<in>{i..<se}" using alive by simp
      show ?thesis using True bspec[OF bspec[OF L h] r] by simp
    next
      case False
      have "cs!i < cs!h" using U[of h] that False by simp
      then show ?thesis using False by simp
    qed
    then show ?thesis using J unfolding copy_cut_def by blast
  qed
  have W: "written (Suc i) (out[i:=j])"
    using I cut alive src by (auto simp: written_def cursor_inv_def nth_list_update less_Suc_eq)
  show ?thesis using I alive W by (auto simp: cursor_inv_def)
qed

lemma cursor_body_spec:
  assumes I: "cursor_inv (i,j,out)" and live: "i < se"
  shows "cursor_body cs de (i,j,out) \<le> SPECT (emb (\<lambda>s. cursor_inv s \<and> Suc (steps_left s) = steps_left (i,j,out))
      (lift_acost cursor_body_cost))"
proof -
  have bounds: "i < length cs" "i < length out" "j \<le> de" "Suc i < max_snat 64"
    using I src live by (auto simp: cursor_inv_def written_def)
  have exhausted: "cursor_inv (Suc i,de,out[i:=de])" if "j=de"
    using advance_source[OF I live] that by simp
  show ?thesis
    unfolding cursor_body_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using bounds dst live
    apply (simp_all add: steps_left_def emb'_def cursor_body_cost_def lift_acost_propagate lift_acost_cost
      advance_destination[OF I live] advance_source[OF I live] exhausted split: if_splits)
    apply (sc_solve; simp add: one_enat_def numeral_eq_enat)+
    done
qed

theorem merge_cursor_correct:
  "merge_cursor cs sa se da de initial \<le> SPECT (emb (written se) (lift_acost (cursor_cost (se-sa) (de-da))))"
proof -
  let ?g = "\<lambda>s::cursor_state. fst s < se"
  let ?E = "\<lambda>s. steps_left s *m cursor_iteration"
  let ?test = "\<lambda>(i,j,out::nat list). SPECc2 ''icmp_slt'' (<) i se"
  let ?start = "(sa,da,initial)"
  have W: "monadic_WHILEIT (\<lambda>_. True) ?test (cursor_body cs de) ?start
    \<le> SPECT (emb (\<lambda>s. cursor_inv s \<and> \<not> ?g s)
       (lift_acost (?E ?start + (cursor_guard_cost + cost ''if'' 1 + cost ''call'' 1))))"
  proof (rule NREST_Loops.while_rule[where B = "\<lambda>_. cursor_body_cost"])
    show "cursor_inv ?start" using src dst by (auto simp: cursor_inv_def written_def)
    show "wfR2 (?E s)" for s
      by (simp add: wfR2_costmult cursor_iteration_def cursor_guard_cost_def cursor_body_cost_def)
    show "?test s \<le> SPECT [?g s \<mapsto> lift_acost cursor_guard_cost]" for s
      by (cases s) (simp add: SPECc2_def lift_acost_cost cursor_guard_cost_def one_enat_def)
    fix s assume I: "cursor_inv s" and g: "?g s"
    obtain i j out where eq: "s=(i,j,out)" by (cases s)
    have step: "cursor_body cs de s \<le> SPECT (emb (\<lambda>s'. cursor_inv s' \<and> Suc (steps_left s') = steps_left s)
       (lift_acost cursor_body_cost))" using I g by (simp add: eq cursor_body_spec)
    show "cursor_body cs de s \<le> SPECT (emb (\<lambda>s'. cursor_inv s' \<and> ?E s' +
       (cursor_guard_cost + cursor_body_cost + cost ''if'' 1 + cost ''call'' 1) \<le> ?E s)
       (lift_acost cursor_body_cost))"
      apply (rule order.trans[OF step SPECT_emb_mono])
      unfolding cursor_iteration_def[symmetric] costmult_Suc
      by (auto simp only: acost_le_refl)
  qed
  show ?thesis
    unfolding merge_cursor_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF W])
    subgoal for s
      apply (cases s)
      apply (simp only: prod.case fst_conv)
      apply (refine_vcg \<open>-\<close>)
      apply (rule emb_leI)
      subgoal by (auto simp: cursor_inv_def)
      by (simp add: steps_left_def cursor_cost_def)
    done
qed

end
subsection \<open>Identification of the selected copy\<close>

definition packed_row where
  "packed_row cs ids base row \<longleftrightarrow>
    base + length row \<le> length cs \<and> base + length row \<le> length ids \<and>
    (\<forall>k<length row. (cs!(base+k),ids!(base+k)) = row!k)"

lemma packed_row_ordered:
  assumes row: "packed_row cs ids a xs" and ord: "sorted (map fst xs)"
  shows "ordered_interval cs a (a + length xs)"
proof (unfold ordered_interval_def, intro allI impI)
  fix i j assume bounds: "a \<le> i \<and> i \<le> j \<and> j < a + length xs"
  have ii: "i-a < length xs" "a+(i-a)=i" and jj: "j-a < length xs" "a+(j-a)=j"
    using bounds by arith+
  have "map fst xs ! (i-a) \<le> map fst xs ! (j-a)"
    using bounds jj by (intro sorted_nth_mono[OF ord]) auto
  moreover have "fst (xs!(i-a)) = cs!i" "fst (xs!(j-a)) = cs!j"
    using row ii jj unfolding packed_row_def by (metis fst_conv)+
  ultimately show "cs!i \<le> cs!j" using ii jj by simp
qed

lemma filter_eligible_prefix:
  assumes "\<forall>h<length xs. P (xs!h) = (h<k)"
  shows "filter P xs = take k xs"
  using assms
proof (induction xs arbitrary: k)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  have head: "P a = (0 < k)" using Cons.prems[rule_format, of 0] by simp
  have rest: "P (xs!h) = (h < k-1)" if "h<length xs" for h
    using Cons.prems[rule_format, of "Suc h"] that by auto
  have ih: "filter P xs = take (k-1) xs" using Cons.IH rest by simp
  show ?case using head ih by (cases k) simp_all
qed

context merge_graph
begin

lemma copies_colour_order: "sorted (map fst (copies u))"
proof -
  let ?is = "filter (\<lambda>i. orig!i = u) [0..<K]"
  have sorted_ids: "sorted ?is" by (rule sorted_wrt_filter) simp
  have "sorted_wrt (\<lambda>i j. col!i \<le> col!j) ?is"
    by (rule sorted_wrt_mono_rel[OF _ sorted_ids]) (auto intro: col_mono)
  then show ?thesis by (simp add: copies_def sorted_map comp_def)
qed

lemma cursor_target:
  assumes row: "packed_row cs ids a (copies v)"
    and cut: "copy_cut cs a (a + length (copies v)) c j"
  shows "target v c = (if j = a then None else Some (ids!(j-1)))"
proof -
  let ?xs = "copies v"
  let ?k = "j-a"
  have bounds: "a \<le> j" "?k \<le> length ?xs" using cut by (auto simp: copy_cut_def)
  have elig: "(fst (?xs!h) \<le> c) = (h < ?k)" if "h<length ?xs" for h
  proof -
    have ix: "a+h\<in>{a..<a+length ?xs}" using that by simp
    have eq: "(cs!(a+h),ids!(a+h)) = ?xs!h" using row that unfolding packed_row_def by blast
    have "(a+h < j) = (cs!(a+h) \<le> c)" using cut ix unfolding copy_cut_def by blast
    then show ?thesis by (simp add: eq[symmetric]; arith)
  qed
  have prefix: "filter (\<lambda>(k,i). k \<le> c) ?xs = take ?k ?xs"
    by (rule filter_eligible_prefix) (simp add: elig case_prod_beta)
  show ?thesis
  proof (cases "j=a")
    case True then show ?thesis by (simp add: target_def prefix)
  next
    case False
    have k: "0 < ?k" "a + (?k-1) = j-1" "?k-1 < length ?xs" using False bounds by arith+
    have id: "snd (?xs!(?k-1)) = ids!(j-1)" using row k unfolding packed_row_def by (metis snd_conv)
    have last: "last (take ?k ?xs) = ?xs!(?k-1)"
      using bounds k by (simp add: last_conv_nth min_def)
    have ne: "take ?k ?xs \<noteq> []" using bounds k by auto
    show ?thesis unfolding target_def prefix Let_def
      by (simp only: if_not_P[OF ne] if_not_P[OF False] last id)
  qed
qed

theorem merge_edge_cursor:
  assumes src: "packed_row cs ids sa (copies u)" and dst: "packed_row cs ids da (copies v)"
    and room: "sa + length (copies u) \<le> length initial" "length cs < max_snat 64"
  defines "se \<equiv> sa + length (copies u)" and "de \<equiv> da + length (copies v)"
  shows "merge_cursor cs sa se da de initial \<le> SPECT (emb
    (\<lambda>out. copy_rows.written cs sa da de initial se out \<and> (\<forall>k<length (copies u).
       let j = out!(sa+k) in target v (fst (copies u ! k)) =
         (if j=da then None else Some (ids!(j-1)))))
    (lift_acost (cursor_cost (length (copies u)) (length (copies v)))))"
proof -
  interpret R: copy_rows cs sa se da de initial
    by unfold_locales (use src dst room packed_row_ordered[OF src copies_colour_order]
        packed_row_ordered[OF dst copies_colour_order] in \<open>auto simp: packed_row_def se_def de_def\<close>)
  have cost: "se-sa=length (copies u)" "de-da=length (copies v)" by (simp_all add: se_def de_def)
  show ?thesis
  proof (rule order.trans[OF R.merge_cursor_correct[unfolded cost] SPECT_emb_mono], intro conjI)
    fix out assume W: "R.written se out" then show "R.written se out" .
    show "\<forall>k<length (copies u). let j=out!(sa+k) in target v (fst (copies u!k)) =
           (if j=da then None else Some (ids!(j-1)))"
    proof (intro allI impI)
      fix k assume k: "k < length (copies u)"
      have eq: "(cs!(sa+k),ids!(sa+k)) = copies u ! k" using src k unfolding packed_row_def by blast
      have h: "sa+k < length initial" "sa+k < se" using k room by (auto simp: se_def)
      have "copy_cut cs da de (cs!(sa+k)) (out!(sa+k))"
        using W[unfolded R.written_def] h by (auto dest!: spec[where x="sa+k"])
      then show "let j=out!(sa+k) in target v (fst (copies u!k)) = (if j=da then None else Some (ids!(j-1)))"
        using cursor_target[OF dst, of "cs!(sa+k)" "out!(sa+k)"] by (simp add: eq[symmetric] de_def)
    qed
  qed
qed

end

sepref_def merge_cursor_impl is "uncurry5 merge_cursor"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn vid_assn"
  unfolding merge_cursor_def cursor_body_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

lemmas (in merge_graph) merge_cursor_impl_correct =
  llvm_costed_refinement[OF merge_cursor_impl.refine[to_hnr, unfolded APP_def] merge_edge_cursor]

export_llvm merge_cursor_impl is \<open>int64_t* mikan_merge_cursor(int64_t*,int64_t,int64_t,int64_t,int64_t,int64_t*)\<close>
  file "../generated/mikan_merge_cursor.ll"

end
