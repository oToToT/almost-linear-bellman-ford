section \<open>LLVM refinement of the Band recursion\<close>

theory Band_W
  imports Exec_W Mikan_RAM.Band_Mag Mikan_Verified.Credits
begin

subsection \<open>Marking the free outer targets\<close>

text \<open>The outer target table owns a flat vertex array in each occupied
  slot. The tag zero selects the targets of the inner merge. Tags \<open>Suc i\<close>
  designate targets already assigned a source, whose vertex arrays can
  be left untouched. Each slot is restored after use.\<close>

type_synonym wbout_entry = "nat \<times> nat \<times> nat list"
type_synonym wbout_table = "wbout_entry option list"
type_synonym wbmark_state = "wbout_table \<times> bool list"

definition wbout_tag :: "nat option \<Rightarrow> nat" where
  "wbout_tag a = (case a of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j)"

lemma wbout_tag_zero [simp]: "wbout_tag a = 0 \<longleftrightarrow> a = None"
  by (cases a) (simp_all add: wbout_tag_def)

lemma wbout_tag_some [simp]: "wbout_tag (Some j) = Suc j"
  by (simp add: wbout_tag_def)

lemma wbout_tag_fit:
  assumes B: "n < U" and I: "\<And>j. tag = Some j \<Longrightarrow> j < n"
  shows "wbout_tag tag < U"
proof (cases tag)
  case None then show ?thesis using B by (simp add: wbout_tag_def; linarith)
next
  case (Some j)
  then show ?thesis using I[OF Some] B by simp
qed

definition wbout_of :: "nat option \<times> nat list \<Rightarrow> wbout_entry" where
  "wbout_of z = (wbout_tag (fst z), length (snd z), snd z)"

abbreviation "wbout_rows outs \<equiv> map (Some \<circ> wbout_of) outs"
abbreviation "wbout_entry_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a array_assn (snat_assn' TY)"
abbreviation "wbout_assn TY \<equiv> eoarray_assn (wbout_entry_assn TY)"
abbreviation "wbmark_assn TY \<equiv> wbout_assn TY \<times>\<^sub>a array_assn bool1_assn"

definition wbmark_step :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wbmark_state
    \<Rightarrow> (wbmark_state, ecost) nrest" where
  "wbmark_step TY x i s = (case s of (rows, mb) \<Rightarrow> doN {
     (ent, rows) \<leftarrow> mop_oarray_extract rows i;
     (case ent of (tag, nv, vs) \<Rightarrow> doN {
       free \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 0;
       mb \<leftarrow> MIf free (wmp_mark TY vs nv x mb) (RETURN mb);
       rows \<leftarrow> mop_oarray_upd rows i (tag, nv, vs);
       RETURN (rows, mb) }) })"

definition wbmark_none :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wbout_table
    \<Rightarrow> bool list \<Rightarrow> (wbmark_state, ecost) nrest" where
  "wbmark_none TY x n rows mb = wfor TY 0 n (wbmark_step TY x) (rows, mb)"

sepref_register "wbmark_step TYPE('l::len2)" "wbmark_none TYPE('l::len2)"

sepref_def wbmark_step_impl is "uncurry2 (PR_CONST (wbmark_step TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k
       *\<^sub>a (wbmark_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbmark_assn TYPE('l)"
  unfolding PR_CONST_def wbmark_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wbmark_none_impl is "uncurry3 (PR_CONST (wbmark_none TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k
       *\<^sub>a (wbout_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a wbmark_assn TYPE('l)"
  unfolding PR_CONST_def wbmark_none_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kbmark :: "(char list, nat) acost" where
  "Kbmark = (blk_mp_mark + for_it_cost) + (for_exit_cost + (mop_array_nth_cost +
      (mop_array_upd_cost + (cost ''icmp_eq'' 1 + (cost ''if'' 1 + for_it_cost)))))"

lemma Kbmark_parts:
  "blk_mp_mark + for_it_cost \<le> Kbmark" "for_exit_cost \<le> Kbmark"
  "mop_array_nth_cost \<le> Kbmark" "mop_array_upd_cost \<le> Kbmark"
  "cost ''icmp_eq'' 1 \<le> Kbmark" "cost ''if'' 1 \<le> Kbmark" "for_it_cost \<le> Kbmark"
  unfolding Kbmark_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kbmark: "wfR2 Kbmark"
  unfolding Kbmark_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_blk_mp_mark)

lemma Kbmark_mark_budget: "blk_mp_mark + for_it_cost \<le> 2 *m Kbmark" "for_exit_cost \<le> 1 *m Kbmark"
  by (rule le_nK[OF Kbmark_parts(1)], simp) (simp only: costmult_one Kbmark_parts(2))

lemma Kbmark_loop: "a *m Kbmark + for_it_cost \<le> (a + 1) *m Kbmark"
  unfolding costmult_add_left costmult_one by (intro acost_add_mono_nat acost_le_refl Kbmark_parts)

lemma wbmark_step_spec:
  assumes i: "i < length outs"
    and f: "fst (outs ! i) = None \<Longrightarrow> length (snd (outs ! i)) < max_snat LENGTH('l::len2)"
    and V: "fst (outs ! i) = None \<Longrightarrow> \<forall>v\<in>set (snd (outs ! i)). v < length mb"
  shows "wbmark_step TYPE('l) x i (wbout_rows outs, mb) \<le> SPECT
    (emb (\<lambda>r. r = (wbout_rows outs, if fst (outs ! i) = None
      then fold (\<lambda>v a. a[v := x]) (snd (outs ! i)) mb else mb))
      (lift_acost ((2 * length (snd (outs ! i)) + 5) *m Kbmark)))"
proof -
  let ?z = "outs ! i"
  let ?tag = "wbout_tag (fst ?z)"
  let ?vs = "snd ?z"
  let ?n = "length ?vs"
  let ?ent = "(?tag, ?n, ?vs)"
  let ?rs = "wbout_rows outs"
  let ?out = "if fst ?z = None then fold (\<lambda>v a. a[v := x]) ?vs mb else mb"
  have I: "i < length ?rs" "?rs ! i \<noteq> None" using i by simp_all
  have E: "?rs ! i = Some ?ent" using i by (simp add: wbout_of_def)
  have X: "mop_oarray_extract ?rs i \<le> SPECT
    (emb (\<lambda>r. r = (?ent, ?rs[i := None])) (lift_acost (1 *m Kbmark)))"
    using extract_K[OF I Kbmark_parts(3)] by (simp only: E option.sel)
  have R: "(?rs[i := None])[i := Some ?ent] = ?rs"
    unfolding list_update_overwrite E[symmetric] by (rule list_update_id)
  have U: "mop_oarray_upd (?rs[i := None]) i ?ent \<le> SPECT
    (emb (\<lambda>r. r = ?rs) (lift_acost (1 *m Kbmark)))"
    using upd_K[where xs="?rs[i := None]" and i=i, OF _ _ Kbmark_parts(4), of ?ent] I(1) R by simp
  have M: "MIf (?tag = 0) (wmp_mark TYPE('l) ?vs ?n x mb) (RETURN mb) \<le> SPECT
     (emb (\<lambda>r. r = ?out) (lift_acost (((2 * ?n + 1) + 1) *m Kbmark)))"
  proof (rule mif_K[OF _ _ Kbmark_parts(6)])
    assume Z: "?tag = 0"
    have T: "fst ?z = None" using Z by simp
    show "wmp_mark TYPE('l) ?vs ?n x mb \<le> SPECT
       (emb (\<lambda>r. r = ?out) (lift_acost ((2 * ?n + 1) *m Kbmark)))"
      using wmp_mark_simr[OF refl f[OF T] V[OF T] Kbmark_mark_budget, of x]
      by (simp only: simr_def tick_simps T if_True simp_thms)
  next
    assume Z: "\<not> (?tag = 0)"
    have T: "fst ?z \<noteq> None" using Z by simp
    show "RETURN mb \<le> SPECT (emb (\<lambda>r. r = ?out) (lift_acost ((2 * ?n + 1) *m Kbmark)))"
      by (rule spec_retK) (simp only: T if_False)
  qed
  show ?thesis unfolding wbmark_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF specc2_K[OF Kbmark_parts(5)]], hypsubst)
     apply (rule spec_bindK[OF M], hypsubst)
     apply (rule spec_bindK[OF U], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by presburger
qed

definition Kbmark_total :: "(char list, nat) acost" where "Kbmark_total = 6 *m Kbmark"

lemma wfR2_Kbmark_total: "wfR2 Kbmark_total"
  unfolding Kbmark_total_def by (rule wfR2_costmult[OF wfR2_Kbmark])

context band_word_ram
begin

lemma wbmark_none_len:
  "length (mark_none x outs mb) = length mb"
  unfolding mark_none_def
  by (induction outs arbitrary: mb) (simp_all add: wmp_fold_set_len)

lemma wbmark_none_snoc:
  "mark_none x (outs @ [z]) mb =
     (if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) (mark_none x outs mb)
      else mark_none x outs mb)"
  by (simp add: mark_none_def)

lemma wbmark_none_spec:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
    and f: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> length (snd z) < max_snat LENGTH('l)"
    and V: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> \<forall>v\<in>set (snd z). v < length mb"
  shows "wbmark_none TYPE('l) x n (wbout_rows outs) mb \<le> SPECT
    (emb (\<lambda>r. r = (wbout_rows outs, mark_none x outs mb))
      (lift_acost ((2 * sum_list (map (length \<circ> snd) outs) + 6 * length outs + 1) *m Kbmark)))"
proof -
  let ?A = "\<lambda>i. mark_none x (take i outs) mb"
  let ?I = "\<lambda>i r. r = (wbout_rows outs, ?A i)"
  let ?len = "\<lambda>i. length (snd (outs ! i))"
  have W: "wfor TYPE('l) 0 n (wbmark_step TYPE('l) x) (wbout_rows outs, mb) \<le> SPECT
     (emb (?I n) (lift_acost ((sum_list (map (\<lambda>i. 2 * ?len i + 6) [0..<n]) + 1) *m Kbmark)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I="?I" and C="\<lambda>i. (2 * ?len i + 5) *m Kbmark"])
    show "?I 0 (wbout_rows outs, mb)" by (simp add: mark_none_def)
    show "wfR2 ((2 * ?len i + 5) *m Kbmark)" for i by (rule wfR2_costmult[OF wfR2_Kbmark])
    show "(2 * ?len i + 5) *m Kbmark + for_it_cost \<le> (2 * ?len i + 6) *m Kbmark" for i
      using Kbmark_loop[of "2 * ?len i + 5"] by (simp add: add_ac)
    show "for_exit_cost \<le> Kbmark" by (rule Kbmark_parts(2))
  next
    fix i r assume i: "0 \<le> i" "i < n" and R: "?I i r"
    have j: "i < length outs" using i(2) n(1) by simp
    have V': "fst (outs ! i) = None \<Longrightarrow> \<forall>v\<in>set (snd (outs ! i)). v < length (?A i)"
      unfolding wbmark_none_len by (rule V[OF nth_mem[OF j]])
    have N: "?A (Suc i) = (if fst (outs ! i) = None then fold (\<lambda>v a. a[v := x]) (snd (outs ! i)) (?A i) else ?A i)"
      unfolding take_Suc_conv_app_nth[OF j] by (rule wbmark_none_snoc)
    show "wbmark_step TYPE('l) x i r \<le> SPECT (emb (?I (Suc i)) (lift_acost ((2 * ?len i + 5) *m Kbmark)))"
      unfolding R N by (rule wbmark_step_spec[OF j]) (assumption | rule f[OF nth_mem[OF j]] V')+
  qed
  have M: "map (\<lambda>i. 2 * ?len i + 6) [0..<n] = map (\<lambda>z. 2 * length (snd z) + 6) outs"
    using n by (intro nth_equalityI) simp_all
  have L: "sum_list (map (\<lambda>z. 2 * length (snd z) + 6) outs) =
      2 * sum_list (map (length \<circ> snd) outs) + 6 * length outs"
    by (simp add: sum_list_addf sum_list_const_mult sum_list_triv comp_def)
  have E: "sum_list (map (\<lambda>i. 2 * ?len i + 6) [0..<n]) =
      2 * sum_list (map (length \<circ> snd) outs) + 6 * length outs"
    using arg_cong[OF M, of sum_list] L by (rule trans)
  show ?thesis unfolding wbmark_none_def n(1)
    using W[unfolded n(1)] by (simp only: E[unfolded n(1)] take_all[OF order_refl])
qed

lemma wbmark_none_simr:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
    and f: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> length (snd z) < max_snat LENGTH('l)"
    and V: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> \<forall>v\<in>set (snd z). v < length mb"
  shows "simr (\<lambda>r a. r = (wbout_rows outs, a)) Kbmark_total (tmark_none x outs mb)
      (wbmark_none TYPE('l) x n (wbout_rows outs) mb)"
  unfolding simr_def tmark_none_eq tick_simps Kbmark_total_def costmult_assoc
  apply (rule spec_moreK)
   apply (rule wbmark_none_spec[OF n])
    apply (erule (1) f)
   apply (erule (1) V)
  by presburger

lemma wbmark_none_restore:
  assumes V: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "mark_none False outs (mark_none True outs (replicate N False)) = replicate N False"
proof -
  have A: "\<forall>v<N. \<not> replicate N False ! v" by simp
  note B = mark_none_true[OF length_replicate A V]
  show ?thesis by (rule mark_none_false[OF B V])
qed

end

subsection \<open>Preparing the marked target regions for the inner restriction\<close>

type_synonym wtgi_row = "nat \<times> nat list"
type_synonym wtgi_out = "cp_children \<times> nat list \<times> wtarget_rows"

abbreviation "wtgi_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a wtarget_assn TY"

text \<open>Target vertex arrays have exact lengths. One scan counts the selected
  vertices and a second fills the reserved slots in input order. Each source
  record is borrowed while its target is prepared and returned to its slot.\<close>

definition wtgi_count_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow>
    nat \<Rightarrow> (nat, ecost) nrest" where
  "wtgi_count_at TY vs mb i c = doN {
     v \<leftarrow> mop_array_nth vs i;
     take \<leftarrow> mop_array_nth mb v;
     MIf take (doN { ASSERT (c+1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) c 1 }) (RETURN c) }"

definition wtgi_fill_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow>
    wtgi_row \<Rightarrow> (wtgi_row, ecost) nrest" where
  "wtgi_fill_at TY vs mb i p = (case p of (c,out) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth vs i;
     take \<leftarrow> mop_array_nth mb v;
     MIf take (doN {
       out \<leftarrow> mop_array_upd out c v;
       ASSERT (c+1 < max_snat LENGTH('l));
       c \<leftarrow> SPECc2 ''add'' (+) c 1;
       RETURN (c,out) }) (RETURN (c,out)) })"

definition wtgi_filter :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow>
    (wtgi_row, ecost) nrest" where
  "wtgi_filter TY vs mb n = doN {
     c \<leftarrow> wfor TY 0 n (wtgi_count_at TY vs mb) 0;
     out \<leftarrow> mop_array_new (snat_assn' TY) 0 c;
     wfor TY 0 n (wtgi_fill_at TY vs mb) (0,out) }"

definition wtgi_at :: "'l::len2 itself \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> wtgi_out \<Rightarrow>
    (wtgi_out, ecost) nrest" where
  "wtgi_at TY mb j t = (case t of (cs,ids,rows) \<Rightarrow> doN {
     ((n,vs,ys),cs) \<leftarrow> mop_oarray_extract cs j;
     target \<leftarrow> wtgi_filter TY vs mb n;
     cs \<leftarrow> mop_oarray_upd cs j (n,vs,ys);
     ids \<leftarrow> mop_array_upd ids j j;
     rows \<leftarrow> mop_oarray_upd rows j target;
     RETURN (cs,ids,rows) })"

definition wtgi :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> bool list \<Rightarrow>
    (wtgi_out, ecost) nrest" where
  "wtgi TY m cs mb = doN {
     ids \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     rows \<leftarrow> mop_oarray_new m;
     wfor TY 0 m (wtgi_at TY mb) (cs,ids,rows) }"

sepref_register "wtgi_count_at TYPE('l::len2)" "wtgi_fill_at TYPE('l::len2)"
  "wtgi_filter TYPE('l::len2)" "wtgi_at TYPE('l::len2)" "wtgi TYPE('l::len2)"

sepref_def wtgi_count_at_impl is "uncurry3 (PR_CONST (wtgi_count_at TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wtgi_count_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wtgi_fill_at_impl is "uncurry3 (PR_CONST (wtgi_fill_at TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wtarget_row_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wtarget_row_assn TYPE('l)"
  unfolding PR_CONST_def wtgi_fill_at_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wtgi_filter_impl is "uncurry2 (PR_CONST (wtgi_filter TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wtarget_row_assn TYPE('l)"
  unfolding PR_CONST_def wtgi_filter_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wtgi_at_impl is "uncurry2 (PR_CONST (wtgi_at TYPE('l::len2)))"
  :: "(array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k
    *\<^sub>a (wtgi_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wtgi_assn TYPE('l)"
  unfolding PR_CONST_def wtgi_at_def by sepref

sepref_def wtgi_impl is "uncurry2 (PR_CONST (wtgi TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d
    *\<^sub>a (array_assn bool1_assn)\<^sup>k \<rightarrow>\<^sub>a wtgi_assn TYPE('l)"
  unfolding PR_CONST_def wtgi_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>Band Targets Spec\<close>

definition Ktgi0 :: "(char list, nat) acost" where
  "Ktgi0 = mop_array_nth_cost + (mop_array_upd_cost + (cost ''add'' 1 + (cost ''if'' 1 +
    (for_it_cost + (for_exit_cost + cost'_narray_new 1)))))"

lemma Ktgi0_parts:
  "mop_array_nth_cost \<le> Ktgi0" "mop_array_upd_cost \<le> Ktgi0" "cost ''add'' 1 \<le> Ktgi0"
  "cost ''if'' 1 \<le> Ktgi0" "for_it_cost \<le> Ktgi0" "for_exit_cost \<le> Ktgi0"
  "cost'_narray_new 1 \<le> Ktgi0"
  unfolding Ktgi0_def by kh_le+

lemma wfR2_Ktgi0: "wfR2 Ktgi0"
  unfolding Ktgi0_def for_it_cost_def for_exit_cost_def by simp

lemma wtgi_loop_cost:
  "a *m Ktgi0 + for_it_cost \<le> (a + 1) *m Ktgi0"
  unfolding costmult_add_left costmult_one
  by (rule acost_add_mono_nat[OF acost_le_refl Ktgi0_parts(5)])

lemma wtgi_count_at_spec:
  assumes i: "i < length vs" and v: "vs ! i < length mb"
    and fit: "c+1 < max_snat LENGTH('l::len2)"
  shows "wtgi_count_at TYPE('l) vs mb i c \<le> SPECT
    (emb (\<lambda>r. r = (if mb ! (vs ! i) then c+1 else c)) (lift_acost (4 *m Ktgi0)))"
proof -
  let ?g = "mb ! (vs ! i)"
  let ?P = "\<lambda>r. r = (if ?g then c+1 else c)"
  note K = Ktgi0_parts
  have B: "MIf ?g (doN { ASSERT (c+1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) c 1 }) (RETURN c)
      \<le> SPECT (emb ?P (lift_acost ((1 + 1) *m Ktgi0)))"
  proof (rule mif_K[OF _ _ K(4)])
    assume G: ?g
    show "doN { ASSERT (c+1 < max_snat LENGTH('l)); SPECc2 ''add'' (+) c 1 }
        \<le> SPECT (emb ?P (lift_acost (1 *m Ktgi0)))"
      by (rule spec_assertK[OF fit], rule spec_postK[OF specc2_K[OF K(3)]]) (simp add: G)
  next
    assume "\<not> ?g"
    then show "RETURN c \<le> SPECT (emb ?P (lift_acost (1 *m Ktgi0)))" by (intro spec_retK) simp
  qed
  have E: "1 + (1 + (1 + 1)) = (4::nat)" by simp
  show ?thesis unfolding wtgi_count_at_def E[symmetric]
    apply (rule spec_bindK[OF nth_K[OF i K(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF v K(1)]], hypsubst)
    by (rule B)
qed

lemma wtgi_fill_at_spec:
  assumes i: "i < length vs" and v: "vs ! i < length mb"
    and fit: "c+1 < max_snat LENGTH('l::len2)" and upd: "mb ! (vs ! i) \<Longrightarrow> c < length out"
  shows "wtgi_fill_at TYPE('l) vs mb i (c,out) \<le> SPECT
    (emb (\<lambda>r. r = (if mb ! (vs ! i) then (c+1, out[c:=vs ! i]) else (c,out))) (lift_acost (5 *m Ktgi0)))"
proof -
  let ?g = "mb ! (vs ! i)"
  let ?v = "vs ! i"
  let ?P = "\<lambda>r. r = (if ?g then (c+1,out[c:=?v]) else (c,out))"
  let ?F = "doN { out \<leftarrow> mop_array_upd out c ?v;
     ASSERT (c+1 < max_snat LENGTH('l)); c \<leftarrow> SPECc2 ''add'' (+) c 1; RETURN (c,out) }"
  note K = Ktgi0_parts
  have B: "MIf ?g ?F (RETURN (c,out)) \<le> SPECT (emb ?P (lift_acost ((2 + 1) *m Ktgi0)))"
  proof (rule mif_K[OF _ _ K(4)])
    assume G: ?g
    note U = spec_oneK[OF array_upd_spec[OF upd[OF G]] K(2), of ?v]
    have E: "1 + (1 + 0) = (2::nat)" by simp
    show "?F \<le> SPECT (emb ?P (lift_acost (2 *m Ktgi0)))"
      unfolding E[symmetric]
      apply (rule spec_bindK[OF U], hypsubst)
      apply (rule spec_assertK[OF fit])
      apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
      by (rule spec_retK[where n=0]) (simp add: G)
  next
    assume "\<not> ?g"
    then show "RETURN (c,out) \<le> SPECT (emb ?P (lift_acost (2 *m Ktgi0)))" by (intro spec_retK) simp
  qed
  have E: "1 + (1 + (2 + 1)) = (5::nat)" by simp
  show ?thesis unfolding wtgi_fill_at_def prod.case E[symmetric]
    apply (rule spec_bindK[OF nth_K[OF i K(1)]], hypsubst)
    apply (rule spec_bindK[OF nth_K[OF v K(1)]], hypsubst)
    by (rule B)
qed


lemma wtgi_filter_prefix:
  "i < length vs \<Longrightarrow> filter P (take (Suc i) vs) =
    (if P (vs ! i) then filter P (take i vs) @ [vs ! i] else filter P (take i vs))"
  by (simp add: take_Suc_conv_app_nth)

lemma wtgi_filter_take_len:
  "length (filter P (take i vs)) \<le> length (filter P vs)"
proof -
  have E: "filter P (take i vs) @ filter P (drop i vs) = filter P vs"
    by (simp flip: filter_append)
  show ?thesis unfolding E[symmetric] length_append by simp
qed

lemma wtgi_count_for:
  assumes fit: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set vs. v < length mb"
  shows "wfor TYPE('l) 0 n (wtgi_count_at TYPE('l) vs mb) 0 \<le> SPECT (emb
    (\<lambda>r. r = length (filter (\<lambda>v. mb ! v) vs)) (lift_acost ((5*n+1) *m Ktgi0)))"
proof -
  let ?P = "\<lambda>i c. c = length (filter (\<lambda>v. mb ! v) (take i vs))"
  have W: "wfor TYPE('l) 0 n (wtgi_count_at TYPE('l) vs mb) 0 \<le> SPECT (emb (?P n)
     (lift_acost ((sum_list (map (\<lambda>_. 5::nat) [0..<n]) + 1) *m Ktgi0)))"
  proof (rule wfor_nrule[OF zero_le fit(2), where I="?P" and C = "\<lambda>_. 4 *m Ktgi0"])
    show "?P 0 0" by simp
    show "wfR2 (4 *m Ktgi0)" by (rule wfR2_costmult[OF wfR2_Ktgi0])
    show "4 *m Ktgi0 + for_it_cost \<le> 5 *m Ktgi0" using wtgi_loop_cost[of 4] by simp
    show "for_exit_cost \<le> Ktgi0" by (rule Ktgi0_parts(6))
  next
    fix i c assume i: "0 \<le> i" "i < n" and c: "?P i c"
    have j: "i < length vs" using i fit by simp
    have v: "vs ! i < length mb" using j V by simp
    have d: "c \<le> i" unfolding c
      by (rule le_trans[OF length_filter_le]) simp
    have size: "c+1 < max_snat LENGTH('l)" using i fit d by linarith
    show "wtgi_count_at TYPE('l) vs mb i c \<le> SPECT (emb (?P (Suc i)) (lift_acost (4 *m Ktgi0)))"
      using wtgi_count_at_spec[OF j v size] unfolding c wtgi_filter_prefix[OF j]
      by (cases "mb ! (vs ! i)") simp_all
  qed
  show ?thesis using W by (simp add: fit(1) sum_list_triv mult.commute)
qed

lemma wtgi_fill_for:
  assumes fit: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set vs. v < length mb"
  defines "xs \<equiv> filter (\<lambda>v. mb ! v) vs"
  shows "wfor TYPE('l) 0 n (wtgi_fill_at TYPE('l) vs mb) (0,replicate (length xs) 0) \<le> SPECT
    (emb (\<lambda>r. r = (length xs,xs)) (lift_acost ((6*n+1) *m Ktgi0)))"
proof -
  let ?f = "\<lambda>i. filter (\<lambda>v. mb ! v) (take i vs)"
  let ?n = "length xs"
  let ?out = "\<lambda>i. ?f i @ replicate (?n - length (?f i)) 0"
  let ?P = "\<lambda>i p. p = (length (?f i), ?out i)"
  have W: "wfor TYPE('l) 0 n (wtgi_fill_at TYPE('l) vs mb) (0,replicate ?n 0) \<le> SPECT
      (emb (?P n) (lift_acost ((sum_list (map (\<lambda>_. 6::nat) [0..<n])+1) *m Ktgi0)))"
  proof (rule wfor_nrule[OF zero_le fit(2), where I="?P" and C = "\<lambda>_. 5 *m Ktgi0"])
    show "?P 0 (0,replicate ?n 0)" by simp
    show "wfR2 (5 *m Ktgi0)" by (rule wfR2_costmult[OF wfR2_Ktgi0])
    show "5 *m Ktgi0 + for_it_cost \<le> 6 *m Ktgi0" using wtgi_loop_cost[of 5] by simp
    show "for_exit_cost \<le> Ktgi0" by (rule Ktgi0_parts(6))
  next
    fix i p assume i: "0 \<le> i" "i < n" and p: "?P i p"
    let ?g = "mb ! (vs ! i)"
    let ?c = "length (?f i)"
    have j: "i < length vs" using i fit by simp
    have v: "vs ! i < length mb" using j V by simp
    have d: "?c \<le> i" by (rule le_trans[OF length_filter_le]) simp
    have C: "?c+1 < max_snat LENGTH('l)" using i fit d by linarith
    note step = wtgi_filter_prefix[OF j, of "\<lambda>v. mb ! v"]
    have L: "length (?f (Suc i)) \<le> ?n" unfolding xs_def by (rule wtgi_filter_take_len)
    have N: "?c < length (?out i)" if G: ?g
      using L unfolding step using G by simp
    have U: "(?out i)[?c := vs ! i] = ?out (Suc i)" if G: ?g
    proof -
      have L': "?c < ?n" using L G unfolding step by simp
      have eq: "?n - ?c = Suc (?n - Suc ?c)" using L' by simp
      show ?thesis unfolding eq step using G
        by (simp add: list_update_length)
    qed
    show "wtgi_fill_at TYPE('l) vs mb i p \<le> SPECT (emb (?P (Suc i)) (lift_acost (5 *m Ktgi0)))"
      unfolding p
      apply (rule spec_postK[OF wtgi_fill_at_spec[OF j v C N]])
      by (cases ?g) (simp_all add: U step)
  qed
  show ?thesis using W by (simp add: fit(1) xs_def sum_list_triv mult.commute)
qed

lemma wtgi_filter_spec:
  assumes fit: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set vs. v < length mb"
  defines "xs \<equiv> filter (\<lambda>v. mb ! v) vs"
  shows "wtgi_filter TYPE('l) vs mb n \<le> SPECT (emb (\<lambda>r. r = (length xs,xs))
    (lift_acost ((12*n+3) *m Ktgi0)))"
proof -
  note C = wtgi_count_for[OF fit V, folded xs_def]
  note F = wtgi_fill_for[OF fit V, folded xs_def]
  have l: "length xs \<le> n" unfolding xs_def fit(1) by (rule length_filter_le)
  have N: "mop_array_new (snat_assn' TYPE('l)) (0::nat) (length xs)
    \<le> SPECT (emb (\<lambda>r. r = replicate (length xs) 0) (lift_acost ((n+1)*m Ktgi0)))"
    by (rule spec_weaken[OF array_new_spec acost_le_trans_nat[OF narray_new_K[OF Ktgi0_parts(7)]
      costmult_mono_left]]) (use l in simp)
  have e: "(5*n+1)+((n+1)+(6*n+1)) = (12*n+3::nat)" for n by presburger
  show ?thesis unfolding wtgi_filter_def e[symmetric, of n]
    apply (rule spec_bindK[OF C], hypsubst)
    apply (rule spec_bindK[OF N], hypsubst)
    by (rule F)
qed


definition Ktgi_filter :: "(char list, nat) acost" where "Ktgi_filter = 12 *m Ktgi0"

lemma wfR2_Ktgi_filter: "wfR2 Ktgi_filter"
  unfolding Ktgi_filter_def by (rule wfR2_costmult[OF wfR2_Ktgi0])

lemma wtgi_filter_tfilt_simr:
  assumes fit: "n = length vs" "n < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set vs. v < length mb"
  shows "simr (\<lambda>x y. x = (length y,y)) Ktgi_filter (tfilt (\<lambda>v. mb ! v) vs) (wtgi_filter TYPE('l) vs mb n)"
proof -
  have B: "12*n+3 \<le> (length vs+1)*12" using fit(1) by presburger
  show ?thesis unfolding simr_def tfilt_eq tick_simps Ktgi_filter_def costmult_assoc
    by (rule spec_weaken[OF wtgi_filter_spec[OF fit V] costmult_mono_left[OF B]])
qed

lemmas wtgi_filter_tfilt_llvm =
  llvm_costed_refinement[OF wtgi_filter_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wtgi_filter_tfilt_simr[unfolded simr_def]]

lemma wtgi_at_spec:
  assumes j: "j < length cs" "cs ! j = Some (cp_child_of child)" "j < length ids"
      "j < length rows" "rows ! j = None"
    and n: "length (fst child) < max_snat LENGTH('l::len2)"
    and V: "\<forall>v\<in>set (fst child). v < length mb"
  defines "vs \<equiv> filter (\<lambda>v. mb ! v) (fst child)"
  shows "wtgi_at TYPE('l) mb j (cs,ids,rows) \<le> SPECT
    (emb (\<lambda>r. r = (cs, ids[j:=j], rows[j:=Some (length vs,vs)]))
      (lift_acost ((12*length (fst child)+7) *m Ktgi0)))"
proof -
  let ?z = "cp_child_of child"
  let ?cs = "cs[j:=None]"
  let ?n = "length (fst child)"
  note K = Ktgi0_parts
  note GET = spec_oneK[OF cp_extract_spec[OF j(1,2)] K(1), unfolded cp_child_of_def]
  have cj: "j < length ?cs" "?cs ! j = None" using j by simp_all
  have restore: "?cs[j := Some ?z] = cs"
    by (simp only: list_update_overwrite j(2)[symmetric] list_update_id)
  note PUT = upd_K[OF cj K(2), of ?z, unfolded restore cp_child_of_def]
  note F = wtgi_filter_spec[OF refl n V, folded vs_def]
  note U = spec_oneK[OF array_upd_spec[OF j(3)] K(2), of j]
  have e: "1 + ((12*d+3) + (1 + (1 + (1 + 0)))) = (12*d+7::nat)" for d by presburger
  show ?thesis unfolding wtgi_at_def prod.case e[symmetric, of ?n]
    apply (rule spec_bindK[OF GET], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF F], hypsubst)
    apply (rule spec_bindK[OF PUT], hypsubst)
    apply (rule spec_bindK[OF U], hypsubst)
    apply (rule spec_bindK[OF upd_K[OF j(4,5) K(2)]], hypsubst)
    by (rule spec_retK[where n=0]) (simp only: restore[unfolded cp_child_of_def])
qed

lemma wtgi_update_prefix:
  assumes i: "i < length xs"
  shows "(take i xs @ replicate (length xs - i) d)[i := xs ! i] =
       take (Suc i) xs @ replicate (length xs - Suc i) d"
proof -
  have E: "length xs - i = Suc (length xs - Suc i)" using i by simp
  have L: "length (take i xs) = i" using i by simp
  show ?thesis unfolding E take_Suc_conv_app_nth[OF i] replicate_Suc
    using list_update_length[of "take i xs" d "replicate (length xs - Suc i) d" "xs ! i"] L by simp
qed

definition Ktgi :: "(char list, nat) acost" where "Ktgi = 6 *m Ktgi0"

lemma wfR2_Ktgi: "wfR2 Ktgi"
  unfolding Ktgi_def by (rule wfR2_costmult[OF wfR2_Ktgi0])

context band_word_ram
begin

lemma wtgi_spec:
  assumes m: "m = length srcs" "m < max_snat LENGTH('l::len2)"
    and row: "\<And>z. z \<in> set srcs \<Longrightarrow> length (fst z) < max_snat LENGTH('l)"
      "\<And>z. z \<in> set srcs \<Longrightarrow> \<forall>v\<in>set (fst z). v < length mb"
  shows "wtgi TYPE('l) m (cp_children_of srcs) mb \<le> SPECT
    (emb (\<lambda>r. r = (cp_children_of srcs, map fst (tval (ttgi srcs mb 0)), wtarget_rows (tval (ttgi srcs mb 0))))
      (lift_acost (ttime (ttgi srcs mb 0) *m Ktgi)))"
proof -
  let ?t = "ttgi srcs mb 0"
  let ?cs = "cp_children_of srcs"
  let ?tg = "tval ?t"
  let ?ids = "[0..<m]"
  let ?rows = "wtarget_rows ?tg"
  let ?A = "\<lambda>i. take i ?ids @ replicate (m-i) 0"
  let ?R = "\<lambda>i. take i ?rows @ replicate (m-i) None"
  let ?I = "\<lambda>i t. t = (?cs,?A i,?R i)"
  let ?c = "\<lambda>i. 12 * length (fst (srcs ! i))"
  have ids: "length ?ids = m" by simp
  have tg: "length ?tg = m" by (simp add: ttgi_eq m(1))
  have rows: "length ?rows = m" using tg by simp
  have ID: "map fst ?tg = ?ids"
    by (simp add: ttgi_eq m(1) map_map comp_def)
  have ALL: "wfor TYPE('l) 0 m (wtgi_at TYPE('l) mb) (?cs,replicate m 0,replicate m None) \<le> SPECT
    (emb (?I m) (lift_acost ((sum_list (map (\<lambda>i. ?c i+8) [0..<m])+1) *m Ktgi0)))"
  proof (rule wfor_nrule[OF zero_le m(2), where I="?I" and C = "\<lambda>i. (?c i+7) *m Ktgi0"])
    show "?I 0 (?cs,replicate m 0,replicate m None)" by simp
    show "wfR2 ((?c i+7) *m Ktgi0)" for i by (rule wfR2_costmult[OF wfR2_Ktgi0])
    have e: "(d+7)+1 = (d+8::nat)" for d by presburger
    show "(?c i+7) *m Ktgi0 + for_it_cost \<le> (?c i+8) *m Ktgi0" for i
      using wtgi_loop_cost[of "?c i+7"] unfolding e .
    show "for_exit_cost \<le> Ktgi0" by (rule Ktgi0_parts(6))
  next
    fix i t assume i: "0 \<le> i" "i < m" and t: "?I i t"
    let ?z = "srcs ! i"
    let ?vs = "filter (\<lambda>v. mb ! v) (fst ?z)"
    have j: "i < length srcs" using i m by simp
    have Z: "?z \<in> set srcs" using j by simp
    have V: "i < length ?cs" "?cs ! i = Some (cp_child_of ?z)"
      "i < length (?A i)" "i < length (?R i)" "?R i ! i = None"
      using i j ids rows by (simp_all add: nth_append)
    have ix: "i < length ?ids" "i < length ?rows" using ids rows i by simp_all
    have a: "?ids ! i = i" using i by simp
    have b: "?rows ! i = Some (length ?vs,?vs)" using j i m by (simp add: ttgi_eq)
    have A: "(?A i)[i:=i] = ?A (Suc i)" using wtgi_update_prefix[OF ix(1), of 0] unfolding ids a .
    have R: "(?R i)[i:=Some (length ?vs,?vs)] = ?R (Suc i)"
      using wtgi_update_prefix[OF ix(2), of None] unfolding rows b .
    show "wtgi_at TYPE('l) mb i t \<le> SPECT (emb (?I (Suc i)) (lift_acost ((?c i+7) *m Ktgi0)))"
      using wtgi_at_spec[OF V row(1,2)[OF Z]] unfolding t A R .
  qed
  have DA: "?A m = map fst ?tg" using ids by (simp add: ID)
  have DR: "?R m = ?rows" using rows by simp
  have W: "wfor TYPE('l) 0 m (wtgi_at TYPE('l) mb) (?cs,replicate m 0,replicate m None) \<le> SPECT
    (emb (\<lambda>r. r = (?cs, map fst ?tg, ?rows))
      (lift_acost ((sum_list (map (\<lambda>i. ?c i+8) [0..<m])+1) *m Ktgi0)))"
    using ALL unfolding DA DR .
  note B = narray_new_K[OF Ktgi0_parts(7), of m]
  note A = spec_weaken[OF array_new_spec B, of "snat_assn' TYPE('l)" 0]
  note R = spec_weaken[OF oarray_new_spec B]
  have cost: "sum_list (map (\<lambda>i. ?c i+8) [0..<m]) = 12 * sum_list (map (length \<circ> fst) srcs) + 8 * m"
  proof -
    have C: "sum_list (map (\<lambda>x. 12 * length (fst x) + 8) xs) =
       12 * sum_list (map (length \<circ> fst) xs) + 8 * length xs" for xs
      by (induction xs) (simp_all add: algebra_simps)
    show ?thesis using C[of srcs]
      unfolding m(1) sum_upt_nth[of "\<lambda>x. 12 * length (fst x) + 8" srcs] .
  qed
  have time: "ttime ?t = 2 * sum_list (map (length \<circ> fst) srcs) + 4 * m + 1"
    unfolding ttgi_eq tick_simps
    by (simp only: m(1) sum_upt_nth[of "length \<circ> fst" srcs, unfolded comp_apply] diff_zero comp_def)
  have bound: "(m+1) + ((m+1) + (12*S + 8 * m + 1)) \<le> (2*S + 4 * m + 1)*6" for m S :: nat by presburger
  show ?thesis unfolding wtgi_def Ktgi_def costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF R], hypsubst)
     apply (rule W)
    unfolding time cost by (rule bound)
qed

lemma wtgi_simr:
  assumes "m = length srcs" "m < max_snat LENGTH('l::len2)"
    "\<And>z. z \<in> set srcs \<Longrightarrow> length (fst z) < max_snat LENGTH('l)"
    "\<And>z. z \<in> set srcs \<Longrightarrow> \<forall>v\<in>set (fst z). v < length mb"
  shows "simr (\<lambda>x y. x = (cp_children_of srcs, map fst y, wtarget_rows y)) Ktgi
    (ttgi srcs mb 0) (wtgi TYPE('l) m (cp_children_of srcs) mb)"
  unfolding simr_def by (rule wtgi_spec[OF assms])

lemma wtgi_srcs_simr:
  assumes m: "m = length srcs" "m < max_snat LENGTH('l::len2)"
    and N: "length mb = N" "N < max_snat LENGTH('l)"
    and V: "\<forall>z\<in>set srcs. src_ok N z"
  shows "simr (\<lambda>x y. x = (cp_children_of srcs, map fst y, wtarget_rows y)) Ktgi
    (ttgi srcs mb 0) (wtgi TYPE('l) m (cp_children_of srcs) mb)"
proof (rule wtgi_simr[OF m])
  fix z assume "z \<in> set srcs"
  then have z: "src_ok N z" using V by blast
  show "length (fst z) < max_snat LENGTH('l)" by (rule le_less_trans[OF src_len[OF z] N(2)])
  show "\<forall>v\<in>set (fst z). v < length mb" using z N(1) by (auto simp: src_ok_def)
qed

lemma wtgi_target_valid:
  assumes D: "\<forall>z\<in>set srcs. distinct (fst z)"
  shows "\<forall>t\<in>set (tval (ttgi srcs mb 0)). fst t < length srcs \<and> distinct (snd t) \<and>
      set (snd t) \<subseteq> set (fst (srcs ! fst t))"
proof
  fix t assume "t \<in> set (tval (ttgi srcs mb 0))"
  then obtain i where i: "i < length srcs" "t = (i, filter (\<lambda>v. mb ! v) (fst (srcs ! i)))"
    by (auto simp: ttgi_eq)
  have "distinct (fst (srcs ! i))" using i(1) D by simp
  then show "fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    using i by simp
qed

lemmas wtgi_llvm = llvm_costed_refinement[OF wtgi_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wtgi_spec]

end

subsection \<open>Preparing an inner Band restriction\<close>

type_synonym wbinprep_out =
  "cp_children \<times> wbout_table \<times> bool list \<times> wtgi_row \<times> nat list \<times> wtarget_rows"

abbreviation "wbinprep_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a wbout_assn TY \<times>\<^sub>a array_assn bool1_assn
    \<times>\<^sub>a wtarget_row_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a wtarget_assn TY"

definition wbinprep :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> cp_children \<Rightarrow> wbout_table \<Rightarrow> bool list \<Rightarrow> (wbinprep_out, ecost) nrest" where
  "wbinprep TY Ps np m no cs os mb = doN {
     (os,mb) \<leftarrow> wbmark_none TY True no os mb;
     u \<leftarrow> wtgi_filter TY Ps mb np;
     (cs,ids,tg) \<leftarrow> wtgi TY m cs mb;
     (os,mb) \<leftarrow> wbmark_none TY False no os mb;
     RETURN (cs,os,mb,u,ids,tg) }"

sepref_register "wbinprep TYPE('l::len2)"

sepref_def wbinprep_impl is "uncurry6 (PR_CONST (wbinprep TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (wbout_assn TYPE('l))\<^sup>d
    *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a wbinprep_assn TYPE('l)"
  unfolding PR_CONST_def wbinprep_def by sepref

definition Kbinprep :: "(char list, nat) acost" where
  "Kbinprep = Kbmark_total + (Ktgi_filter + Ktgi)"

lemma Kbinprep_parts:
  "Kbmark_total \<le> Kbinprep" "Ktgi_filter \<le> Kbinprep" "Ktgi \<le> Kbinprep"
  unfolding Kbinprep_def by kh_le+

lemma wfR2_Kbinprep: "wfR2 Kbinprep"
  unfolding Kbinprep_def by (simp add: wfR2_Kbmark_total wfR2_Ktgi_filter wfR2_Ktgi)

type_synonym binprep_out = "nat list \<times> (nat \<times> nat list) list \<times> bool list"

definition binprep_encode :: "(nat list \<times> int list) list \<Rightarrow> (nat option \<times> nat list) list
    \<Rightarrow> binprep_out \<Rightarrow> wbinprep_out" where
  "binprep_encode srcs outs r = (case r of (Us,tgi,mb2) \<Rightarrow>
     (cp_children_of srcs,wbout_rows outs,mb2,(length Us,Us),map fst tgi,wtarget_rows tgi))"

context band_word_ram
begin

definition tinner_prepare :: "nat list \<Rightarrow> (nat list \<times> int list) list \<Rightarrow>
   (nat option \<times> nat list) list \<Rightarrow> bool list \<Rightarrow> binprep_out tick" where
  "tinner_prepare Ps srcs outs mb = do {
     mb1 \<leftarrow> tmark_none True outs mb;
     Us \<leftarrow> tfilt (\<lambda>v. mb1 ! v) Ps;
     tg \<leftarrow> ttgi srcs mb1 0;
     mb2 \<leftarrow> tmark_none False outs mb1;
     tret (Us,tg,mb2) }"

lemma tinner_prepare_parts:
  "tval (tinner_prepare Ps srcs outs mb) =
    (filter (\<lambda>v. mark_none True outs mb ! v) Ps,
     tval (ttgi srcs (mark_none True outs mb) 0),
     mark_none False outs (mark_none True outs mb))"
  "ttime (tinner_prepare Ps srcs outs mb) =
    ttime (tmark_none True outs mb) +
    (ttime (tfilt (\<lambda>v. mark_none True outs mb ! v) Ps) +
    (ttime (ttgi srcs (mark_none True outs mb) 0) +
    (ttime (tmark_none False outs (mark_none True outs mb)) + 0)))"
proof -
  have M: "tval (tmark_none x outs a) = mark_none x outs a" for x a
    by (simp only: tmark_none_eq tick_simps)
  have F: "tval (tfilt P Ps) = filter P Ps" for P by (simp only: tfilt_eq tick_simps)
  show "tval (tinner_prepare Ps srcs outs mb) =
    (filter (\<lambda>v. mark_none True outs mb ! v) Ps,
     tval (ttgi srcs (mark_none True outs mb) 0),
     mark_none False outs (mark_none True outs mb))"
    "ttime (tinner_prepare Ps srcs outs mb) =
    ttime (tmark_none True outs mb) +
    (ttime (tfilt (\<lambda>v. mark_none True outs mb ! v) Ps) +
    (ttime (ttgi srcs (mark_none True outs mb) 0) +
    (ttime (tmark_none False outs (mark_none True outs mb)) + 0)))"
    unfolding tinner_prepare_def by (simp_all only: tick_simps M F)
qed

lemma tinner_prepare_bind:
  fixes F :: "nat list \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> bool list \<Rightarrow> 'a tick"
  shows "do {
     (Us,tg,mb2) \<leftarrow> tinner_prepare Ps srcs outs mb;
     F Us tg mb2 } =
   do {
     mb1 \<leftarrow> tmark_none True outs mb;
     Us \<leftarrow> tfilt (\<lambda>v. mb1 ! v) Ps;
     tg \<leftarrow> ttgi srcs mb1 0;
     mb2 \<leftarrow> tmark_none False outs mb1;
     F Us tg mb2 }"
  unfolding tinner_prepare_def
  by (rule tick_eqI) (simp_all add: tmark_none_eq tfilt_eq ttgi_eq max.assoc max.left_commute max.commute)

lemma wbinprep_simr:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" "\<forall>v\<in>set Ps. v < length mb"
    and m: "m = length srcs" "m < max_snat LENGTH('l)"
    and src: "\<And>z. z \<in> set srcs \<Longrightarrow> length (fst z) < max_snat LENGTH('l)"
      "\<And>z. z \<in> set srcs \<Longrightarrow> \<forall>v\<in>set (fst z). v < length mb"
    and no: "no = length outs" "no < max_snat LENGTH('l)"
    and out: "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> length (snd z) < max_snat LENGTH('l)"
      "\<And>z. z \<in> set outs \<Longrightarrow> fst z = None \<Longrightarrow> \<forall>v\<in>set (snd z). v < length mb"
  shows "simr (\<lambda>x y. x = binprep_encode srcs outs y) Kbinprep
    (tinner_prepare Ps srcs outs mb)
    (wbinprep TYPE('l) Ps np m no (cp_children_of srcs) (wbout_rows outs) mb)"
proof -
  let ?cs = "cp_children_of srcs"
  let ?os = "wbout_rows outs"
  let ?mb1 = "mark_none True outs mb"
  let ?mb2 = "mark_none False outs ?mb1"
  let ?Us = "filter (\<lambda>v. ?mb1 ! v) Ps"
  let ?tg = "tval (ttgi srcs ?mb1 0)"
  note K = Kbinprep_parts
  have Mv: "tval (tmark_none True outs mb) = ?mb1" "tval (tmark_none False outs ?mb1) = ?mb2"
    by (simp_all only: tmark_none_eq tick_simps)
  have fv: "tval (tfilt (\<lambda>v. ?mb1 ! v) Ps) = ?Us" by (simp only: tfilt_eq tick_simps)
  have l: "length ?mb1 = length mb" by (rule wbmark_none_len)
  have M1: "wbmark_none TYPE('l) True no ?os mb \<le> SPECT (emb
      (\<lambda>r. r = (?os,?mb1)) (lift_acost (ttime (tmark_none True outs mb) *m Kbinprep)))"
    using spec_weaken[OF wbmark_none_simr[OF no out, unfolded simr_def] costmult_mono_right[OF K(1)], of True]
    unfolding Mv(1) .
  have F: "wtgi_filter TYPE('l) Ps ?mb1 np \<le> SPECT (emb
      (\<lambda>r. r = (length ?Us,?Us)) (lift_acost (ttime (tfilt (\<lambda>v. ?mb1 ! v) Ps) *m Kbinprep)))"
    using spec_weaken[OF wtgi_filter_tfilt_simr[OF np(1,2) np(3)[folded l], unfolded simr_def]
      costmult_mono_right[OF K(2)]] unfolding fv .
  have T: "wtgi TYPE('l) m ?cs ?mb1 \<le> SPECT (emb (\<lambda>r. r = (?cs,map fst ?tg,wtarget_rows ?tg))
      (lift_acost (ttime (ttgi srcs ?mb1 0) *m Kbinprep)))"
    by (rule spec_weaken[OF wtgi_spec[OF m src(1) src(2)[folded l]] costmult_mono_right[OF K(3)]])
  have M2: "wbmark_none TYPE('l) False no ?os ?mb1 \<le> SPECT (emb
      (\<lambda>r. r = (?os,?mb2)) (lift_acost (ttime (tmark_none False outs ?mb1) *m Kbinprep)))"
    using spec_weaken[OF wbmark_none_simr[OF no out(1) out(2)[folded l], unfolded simr_def]
      costmult_mono_right[OF K(1)], of False] unfolding Mv(2) .
  show ?thesis unfolding simr_def tinner_prepare_parts binprep_encode_def prod.case wbinprep_def
    apply (rule spec_bindK[OF M1], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF F], hypsubst)
    apply (rule spec_bindK[OF T], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF M2], hypsubst)
    apply (simp only: prod.case)
    by (rule spec_retK[where n=0]) (rule refl)
qed

lemmas wbinprep_llvm =
  llvm_costed_refinement[OF wbinprep_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wbinprep_simr[unfolded simr_def]]

lemma tinner_prepare_union:
  assumes P: "set Ps \<subseteq> {..<N}"
    and S: "\<forall>z\<in>set srcs. set (fst z) \<subseteq> {..<N}"
    and O: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "tval (tinner_prepare Ps srcs outs (replicate N False)) =
    (filter (\<lambda>v. v \<in> none_union outs) Ps,
     map (\<lambda>j. (j, filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! j)))) [0..<length srcs],
     replicate N False)"
proof -
  let ?mb1 = "mark_none True outs (replicate N False)"
  have zero: "\<forall>v<N. \<not> replicate N False ! v" by simp
  note mark = mark_none_true[OF length_replicate zero O]
  have Ps: "filter (\<lambda>v. ?mb1 ! v) Ps = filter (\<lambda>v. v \<in> none_union outs) Ps"
    by (rule filter_cong[OF refl]) (use mark(2) P in auto)
  have form: "tval (ttgi srcs ?mb1 0) =
     map (\<lambda>j. (j, filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! j)))) [0..<length srcs]"
    unfolding ttgi_eq tick_simps
  proof (rule map_cong[OF refl])
    fix i assume I: "i \<in> set [0..<length srcs]"
    have j: "i < length srcs" using I by simp
    have V: "set (fst (srcs ! i)) \<subseteq> {..<N}" using S nth_mem[OF j] by blast
    have F: "filter (\<lambda>v. ?mb1 ! v) (fst (srcs ! i)) =
      filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! i))"
      by (rule filter_cong[OF refl]) (use V mark(2) in auto)
    show "(i, filter (\<lambda>v. ?mb1 ! v) (fst (srcs ! i))) =
       (i, filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! i)))" unfolding F ..
  qed
  show ?thesis unfolding tinner_prepare_parts Ps form wbmark_none_restore[OF O] ..
qed

lemma rinner_with_prepare:
  "rinner Ps ks bi outs bo rs W = (case W of (xw, mb, ix, mm, sq) \<Rightarrow> do {
     srcs \<leftarrow> tupt 1 (\<lambda>i. (fst (ks ! i), ret_of (rs ! i))) 0 (length ks);
     (Us,tgi,mb2) \<leftarrow> tinner_prepare Ps srcs outs mb;
     ri \<leftarrow> rmany srcs tgi mm sq;
     ru \<leftarrow> rcomb Us (fst ri) bi mb2 ix;
     (case fst ru of NegCycle \<Rightarrow> tret (NegCycle, (xw, fst (snd ru), snd (snd ru), fst (snd ri), snd (snd ri)))
      | Return yu \<Rightarrow> router Ps (length srcs) outs bo srcs Us yu (xw, fst (snd ru), snd (snd ru), fst (snd ri), snd (snd ri))) })"
  by (simp only: rinner_flat tinner_prepare_bind)

lemma wbinprep_blank_spec:
  assumes size: "np = length Ps" "m = length srcs" "no = length outs"
    and fit: "N < max_snat LENGTH('l::len2)" "m < max_snat LENGTH('l)" "no < max_snat LENGTH('l)"
    and ps: "distinct Ps" "set Ps \<subseteq> {..<N}"
    and src: "\<forall>z\<in>set srcs. src_ok N z"
    and out: "\<forall>z\<in>set outs. distinct (snd z) \<and> set (snd z) \<subseteq> {..<N}"
  shows "wbinprep TYPE('l) Ps np m no (cp_children_of srcs) (wbout_rows outs) (replicate N False)
    \<le> SPECT (emb (\<lambda>r. r = binprep_encode srcs outs
      (filter (\<lambda>v. v \<in> none_union outs) Ps,
       map (\<lambda>j. (j, filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! j)))) [0..<length srcs],
       replicate N False))
      (lift_acost (ttime (tinner_prepare Ps srcs outs (replicate N False)) *m Kbinprep)))"
proof -
  have np: "np < max_snat LENGTH('l)" unfolding size(1)
    by (rule le_less_trans[OF len_le_N[OF ps] fit(1)])
  have pv: "\<forall>v\<in>set Ps. v < length (replicate N False)" using ps by auto
  have src_v: "set (fst z) \<subseteq> {..<N}" if "z \<in> set srcs" for z
    using src that by (auto simp: src_ok_def)
  have src_n: "length (fst z) < max_snat LENGTH('l)" if "z \<in> set srcs" for z
  proof -
    have Z: "src_ok N z" using src that by blast
    show ?thesis by (rule le_less_trans[OF src_len[OF Z] fit(1)])
  qed
  have sv: "\<forall>v\<in>set (fst z). v < length (replicate N False)" if "z \<in> set srcs" for z
    using src_v[OF that] by auto
  have out_n: "length (snd z) < max_snat LENGTH('l)" if "z \<in> set outs" "fst z = None" for z
  proof -
    have Z: "distinct (snd z)" "set (snd z) \<subseteq> {..<N}" using out that by auto
    show ?thesis by (rule le_less_trans[OF len_le_N[OF Z] fit(1)])
  qed
  have ov: "\<forall>v\<in>set (snd z). v < length (replicate N False)" if "z \<in> set outs" "fst z = None" for z
    using out that by auto
  have src': "\<forall>z\<in>set srcs. set (fst z) \<subseteq> {..<N}" using src_v by blast
  have out': "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}" using out by blast
  note S = wbinprep_simr[OF size(1) np pv size(2) fit(2) src_n sv size(3) fit(3) out_n ov]
  show ?thesis using S unfolding simr_def tinner_prepare_union[OF ps(2) src' out'] .
qed

lemma tinner_prepare_target_valid:
  fixes Ps :: "nat list" and outs :: "(nat option \<times> nat list) list" and mb :: "bool list"
  assumes src: "\<forall>z\<in>set srcs. src_ok N z"
  defines "tg \<equiv> fst (snd (tval (tinner_prepare Ps srcs outs mb)))"
  shows "length tg = length srcs"
    "\<forall>t\<in>set tg. fst t < length srcs \<and> distinct (snd t) \<and>
        set (snd t) \<subseteq> set (fst (srcs ! fst t))"
proof -
  have E: "tg = tval (ttgi srcs (mark_none True outs mb) 0)"
    by (simp only: tg_def tinner_prepare_parts fst_conv snd_conv)
  show "length tg = length srcs" unfolding E ttgi_eq tick_simps by simp
  have D: "\<forall>z\<in>set srcs. distinct (fst z)" using src by (simp add: src_ok_def)
  show "\<forall>t\<in>set tg. fst t < length srcs \<and> distinct (snd t) \<and>
        set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    unfolding E by (rule wtgi_target_valid[OF D])
qed

end

subsection \<open>Combining with the retained child-table length\<close>

text \<open>The owned child table is returned for later reclamation. The
  empty-region path preserves the original table and its size. Otherwise,
  the retained count computed by the compaction pass accompanies the
  compacted table. No size is recovered from the pointer representation.\<close>

type_synonym wb_sized_combined = "nat \<times> wex_combined"
abbreviation "wb_sized_combined_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a wex_combined_assn TY"

abbreviation "wb_kept_children vs ks \<equiv> if vs = ([]::nat list) then ks else tval (tkids ks)"

definition wb_combine_sized :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> (wb_sized_combined, ecost) nrest" where
  "wb_combine_sized TY gr vs n nchildren b cs mb ix = doN {
     emp \<leftarrow> SPECc2 ''icmp_eq'' (=) n 0;
     MIf emp
       (doN { l \<leftarrow> wmsetup_labels TY 0; RETURN (nchildren,cs,mb,ix,True,l) })
       (doN {
          ix \<leftarrow> wix_region TY vs n ix;
          (nc,K,cs) \<leftarrow> wkids TY nchildren cs;
          (cs,mb,ok,l) \<leftarrow> wmmerge TY gr vs ix n nc K b cs mb;
          ix \<leftarrow> wix_reset TY vs n ix;
          RETURN (nc,cs,mb,ix,ok,l) }) }"

sepref_register "wb_combine_sized TYPE('l::len2)"

sepref_def wb_combine_sized_impl is "uncurry7 (PR_CONST (wb_combine_sized TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (mnat_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wb_sized_combined_assn TYPE('l)"
  unfolding PR_CONST_def wb_combine_sized_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

context signed_rows
begin

theorem wb_combine_sized_simr:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and kids: "\<forall>z\<in>set ks. valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
    and blank: "length mb = N" "\<forall>u<N. \<not> mb ! u" "length ix = N"
    and width: "N < max_snat LENGTH('l::len2)" "length to \<le> B" "2 * B + 1 < max_snat LENGTH('l)"
    and sized: "vs \<noteq> [] \<Longrightarrow> mag cst + 5 * N + 16 * ttime (rcombine vs ks b mb ix) + 4 \<le> B"
  shows "simr (\<lambda>r s. wex_combined_result (snd r) = s \<and>
      fst r = length (wb_kept_children vs ks) \<and> fst (snd r) = cp_children_of (wb_kept_children vs ks)) (3 *m Kex_combine)
    (rcombine vs ks b mb ix)
    (wb_combine_sized TYPE('l) (st,to,eid,cst) vs (length vs) (length ks) b (cp_children_of ks) mb ix)"
proof (rule simrI)
  let ?n = "length vs"
  let ?nc = "length ks"
  let ?empty = "vs = []"
  let ?r = "rcombine vs ks b mb ix"
  let ?C = Kex_combine
  let ?P = "\<lambda>x. wex_combined_result (snd x) = tval ?r \<and>
          fst x = length (wb_kept_children vs ks) \<and> fst (snd x) = cp_children_of (wb_kept_children vs ks)"
  let ?e = "doN { l \<leftarrow> wmsetup_labels TYPE('l) 0; RETURN (?nc,cp_children_of ks,mb,ix,True,l) }"
  let ?u = "doN {
          a \<leftarrow> wix_region TYPE('l) vs ?n ix;
          (nc,K,cs) \<leftarrow> wkids TYPE('l) ?nc (cp_children_of ks);
          (cs,mb1,ok,l) \<leftarrow> wmmerge TYPE('l) (st,to,eid,cst) vs a ?n nc K b cs mb;
          a \<leftarrow> wix_reset TYPE('l) vs ?n a;
          RETURN (nc,cs,mb1,a,ok,l) }"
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
          RETURN (M.m,cs,mb1,a,ok,l) }) \<le>
       SPECT (emb ?P (lift_acost ((ttime (tix_reset vs ?i1) + 0) *m ?C)))"
      if R: "fst x = cp_children_of ?ks \<and> fst (snd x) = snd (tval ?mr) \<and> wmo_result x = fst (tval ?mr)" for x
    proof -
      obtain cs a ok lab where X: "x = (cs,a,ok,lab)" by (cases x) auto
      show ?thesis unfolding X prod.case
        apply (rule spec_bindK[OF IX2], hypsubst)
        apply (rule spec_retK[where n=0])
        using ne R unfolding X O wex_combined_result_def wmo_result_def M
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
  show "wb_combine_sized TYPE('l) (st,to,eid,cst) vs ?n ?nc b (cp_children_of ks) mb ix \<le>
      SPECT (emb ?P (lift_acost ((1 + (?cnt + 1)) *m ?C)))"
    unfolding wb_combine_sized_def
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

lemmas wb_combine_sized_llvm =
  llvm_costed_refinement[OF wb_combine_sized_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
    OF wb_combine_sized_simr[unfolded simr_def]]

end

lemma wb_kept_children_le:
  "length (wb_kept_children vs ks) \<le> length ks"
  using length_filter_le[of "\<lambda>z. fst z \<noteq> []" ks] by (simp add: tkids_eq tick_simps)

definition wb_free_child :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<times> nat
    \<Rightarrow> (cp_children \<times> nat, ecost) nrest" where
  "wb_free_child TY i s = (case s of (cs,dummy) \<Rightarrow> doN {
     (ent,cs) \<leftarrow> mop_oarray_extract cs i;
     (case ent of (_,vs,ls) \<Rightarrow> doN {
       mop_free vs;
       mop_free ls;
       RETURN (cs,dummy) }) })"

definition wb_free_children :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> (unit, ecost) nrest" where
  "wb_free_children TY n cs = doN {
      (cs,_) \<leftarrow> wfor TY 0 n (wb_free_child TY) (cs,0);
      mop_oarray_free cs }"

sepref_register "wb_free_child TYPE('l::len2)" "wb_free_children TYPE('l::len2)"

sepref_def wb_free_child_impl is "uncurry (PR_CONST (wb_free_child TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a cpcs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wb_free_child_def by sepref

sepref_def wb_free_children_impl is "uncurry (PR_CONST (wb_free_children TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wb_free_children_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kbcfree :: "(char list, nat) acost" where
  "Kbcfree = mop_array_nth_cost + (for_it_cost + for_exit_cost)"

lemma Kbcfree_parts:
  "mop_array_nth_cost \<le> Kbcfree" "for_it_cost \<le> Kbcfree" "for_exit_cost \<le> Kbcfree"
  unfolding Kbcfree_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kbcfree: "wfR2 Kbcfree"
  unfolding Kbcfree_def for_it_cost_def for_exit_cost_def by simp

lemma wb_free_child_spec:
  assumes i: "i < length cs" "cs ! i \<noteq> None"
  shows "wb_free_child TYPE('l::len2) i (cs,dummy) \<le> SPECT
    (emb (\<lambda>r. r = (cs[i := None],dummy)) (lift_acost (1 *m Kbcfree)))"
proof -
  obtain n vs ls where Z: "the (cs ! i) = (n,vs,ls)" by (cases "the (cs ! i)") auto
  have X: "mop_oarray_extract cs i \<le> SPECT (emb (\<lambda>r. r = ((n,vs,ls),cs[i := None])) (lift_acost (1 *m Kbcfree)))"
    using extract_K[OF i Kbcfree_parts(1)] unfolding Z .
  show ?thesis unfolding wb_free_child_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case mop_free_def nres_bind_left_identity)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemma wb_free_children_spec:
  assumes n: "n = length cs" "n < max_snat LENGTH('l::len2)"
    and present: "\<And>i. i < n \<Longrightarrow> cs ! i \<noteq> None"
  shows "wb_free_children TYPE('l) n cs \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost ((2 * n + 1) *m Kbcfree)))"
proof -
  let ?I = "\<lambda>i r. r = (replicate i None @ drop i cs, 0::nat)"
  have W: "wfor TYPE('l) 0 n (wb_free_child TYPE('l)) (cs,0) \<le> SPECT
       (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 2) [0..<n]) + 1) *m Kbcfree)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I="?I" and C="\<lambda>_. 1 *m Kbcfree"])
    show "?I 0 (cs,0)" by simp
    show "wfR2 (1 *m Kbcfree)" by (rule wfR2_costmult[OF wfR2_Kbcfree])
    have P: "(1 *m Kbcfree) + for_it_cost \<le> (1 *m Kbcfree) + (1 *m Kbcfree)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kbcfree_parts(2))
    have D: "(1 + 1::nat) = 2" by simp
    have E: "1 *m Kbcfree + 1 *m Kbcfree = 2 *m Kbcfree"
      using costmult_add_left[of 1 1 Kbcfree] unfolding D by (rule sym)
    show "1 *m Kbcfree + for_it_cost \<le> 2 *m Kbcfree" using P unfolding E .
    show "for_exit_cost \<le> Kbcfree" by (rule Kbcfree_parts(3))
  next
    fix i r assume i: "0 \<le> i" "i < n" and R: "?I i r"
    have j: "i < length cs" using i(2) n(1) by simp
    note O = rnone_step[OF j]
    have I: "i < length (replicate i None @ drop i cs)" "(replicate i None @ drop i cs) ! i \<noteq> None"
      using O(1,2) j present[OF i(2)] by simp_all
    show "wb_free_child TYPE('l) i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (1 *m Kbcfree)))"
      using wb_free_child_spec[OF I, of 0] unfolding R O(3) .
  qed
  have A: "wfor TYPE('l) 0 n (wb_free_child TYPE('l)) (cs,0) \<le> SPECT
       (emb (\<lambda>r. r = (replicate n None, 0::nat)) (lift_acost ((2 * n + 1) *m Kbcfree)))"
    using W n(1) by (simp add: sum_list_triv mult.commute)
  have F: "mop_oarray_free (replicate n (None :: cp_child option)) \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m Kbcfree)))"
    by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  show ?thesis unfolding wb_free_children_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (simp only: prod.case)
     apply (rule F)
    by simp
qed

lemma wb_free_children_full:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
  shows "wb_free_children TYPE('l) n (cp_children_of ks) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost ((2 * n + 1) *m Kbcfree)))"
  by (rule wb_free_children_spec) (use n in simp_all)

subsection \<open>Running the Band inner merge up to its decision\<close>

type_synonym wbi_ws = "bool list \<times> nat list \<times> nat list option list \<times> int list"
type_synonym wbi_out = "bool \<times> int list \<times> wbi_ws"
type_synonym wbi_mid = "cp_children \<times> wbout_table \<times> wtgi_row \<times> wbi_out"

abbreviation "wbi_ws_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a cpint_assn TY"
abbreviation "wbi_out_assn TY \<equiv> bool1_assn \<times>\<^sub>a cpint_assn TY \<times>\<^sub>a wbi_ws_assn TY"
abbreviation "wbi_mid_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a wbout_assn TY \<times>\<^sub>a wtarget_row_assn TY \<times>\<^sub>a wbi_out_assn TY"

definition wbi_exec :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> cp_children \<times> wbout_table
    \<Rightarrow> wbi_ws \<Rightarrow> (wbi_mid,ecost) nrest" where
  "wbi_exec TY gr Ps np m no bi z W = (case (z,W) of ((cs,outs),(mb,ix,mm,sq)) \<Rightarrow> doN {
     (cs,outs,mb,(nu,Us),ids,tg) \<leftarrow> wbinprep TY Ps np m no cs outs mb;
     (cs,ks,mm,sq) \<leftarrow> wmany TY m m (cs,ids,tg,mm,sq);
     (nc,ks,mb,ix,ok,l) \<leftarrow> wb_combine_sized TY gr Us nu m bi ks mb ix;
     wb_free_children TY nc ks;
     RETURN (cs,outs,(nu,Us),(ok,l,mb,ix,mm,sq)) })"

definition wbi_free_outer_at :: "nat \<Rightarrow> wbout_table \<times> nat \<Rightarrow> (wbout_table \<times> nat,ecost) nrest" where
  "wbi_free_outer_at i x = (case x of (rows,dummy) \<Rightarrow> doN {
     ((_,_,vs), rows) \<leftarrow> mop_oarray_extract rows i;
     mop_free vs;
     RETURN (rows,dummy) })"

definition wbi_free_outer :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wbout_table \<Rightarrow> (unit,ecost) nrest" where
  "wbi_free_outer TY n rows = doN {
     (rows,dummy) \<leftarrow> wfor TY 0 n wbi_free_outer_at (rows,0);
     mop_oarray_free rows }"

sepref_register "wbi_exec TYPE('l::len2)" wbi_free_outer_at "wbi_free_outer TYPE('l::len2)"

sepref_def wbi_exec_impl is "uncurry7 (PR_CONST (wbi_exec TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (cpcs_assn TYPE('l) \<times>\<^sub>a wbout_assn TYPE('l))\<^sup>d
    *\<^sub>a (wbi_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbi_mid_assn TYPE('l)"
  unfolding PR_CONST_def wbi_exec_def by sepref

sepref_def wbi_free_outer_at_impl is "uncurry wbi_free_outer_at"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wbout_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a wbout_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding wbi_free_outer_at_def by sepref

sepref_def wbi_free_outer_impl is "uncurry (PR_CONST (wbi_free_outer TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wbout_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wbi_free_outer_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition wbi_mid_rel :: "(nat list \<times> int list) list \<Rightarrow> (nat option \<times> nat list) list \<Rightarrow>
    wbi_mid \<Rightarrow> (nat list \<times> mresult \<times> bool list \<times> nat list \<times> nat list list \<times> int list) \<Rightarrow> bool" where
  "wbi_mid_rel srcs outs r x \<longleftrightarrow> (case (r,x) of
      ((cs,os,(nu,us),(ok,l,mb,ix,mm,sq)), (Us,res,M,I,Ms,S)) \<Rightarrow>
      cs = cp_children_of srcs \<and> os = wbout_rows outs \<and> nu = length Us \<and> us = Us
        \<and> mround_result (ok,l) = res \<and> mb = M \<and> ix = I \<and> mm = wmarked Ms \<and> sq = S)"

subsection \<open>The counted outer router's intermediate contracts\<close>

context band_word_ram
begin

lemma router_word_inputs:
  assumes srcs: "\<forall>z\<in>set srcs. good_src z" and U: "good_src (Us,yu)"
    and Ps: "distinct Ps" "set Ps \<subseteq> {..<N}"
    and outs: "\<forall>z\<in>set outs. out_ok Ps srcs Us z"
    and W: "bws_ok W" "W = (xw,mb,ix,mm,sq)"
    and S_def: "S = srcs @ [(Us,yu)]"
    and tg_def: "tg = map (\<lambda>z. (case fst z of None \<Rightarrow> length srcs | Some i \<Rightarrow> i,snd z)) outs"
    and rm_def: "rm = rmany S tg mm sq"
    and ro_def: "ro = fst (tval rm)"
    and rc_def: "rc = rcomb Ps ro bo mb ix"
    and x_def: "x = router Ps (length srcs) outs bo srcs Us yu W"
  shows rwi_blank: "mb = replicate N False" "ix = replicate N 0" "mm = replicate N []" "length sq = N"
    and rwi_src: "\<forall>z\<in>set S. src_ok N z"
    and rwi_tg: "\<forall>t\<in>set tg. fst t < length S \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (S ! fst t))"
    and rwi_ks: "\<forall>z\<in>set ro. valid_region edges c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set Ps"
    and rwi_nks: "length ro = length outs"
    and rwi_clock: "ttime x = (2 * length outs + 1) + 1 + ttime rm + ttime rc"
    and rwi_nsrc: "length S \<le> ttime rm"
    and rwi_value: "tval x = (fst (tval rc),xw,fst (snd (tval rc)),snd (snd (tval rc)),fst (snd (tval rm)),snd (snd (tval rm)))"
proof -
  show w: "mb = replicate N False" "ix = replicate N 0" "mm = replicate N []" "length sq = N"
    using W by (simp_all add: bws_ok_def)
  show gS: "\<forall>z\<in>set S. src_ok N z" using srcs U by (auto simp: S_def good_src_def)
  let ?src = "\<lambda>z. case fst z of None \<Rightarrow> (Us,yu) | Some i \<Rightarrow> srcs ! i"
  let ?f = "\<lambda>z. (case fst z of None \<Rightarrow> length srcs | Some i \<Rightarrow> i,snd z)"
  have o: "out_ok Ps srcs Us z" if "z \<in> set outs" for z using that outs by blast
  have c: "fst (?f z) < length S" "S ! fst (?f z) = ?src z"
    "distinct (snd z)" "set (snd z) \<subseteq> set (fst (?src z))" "set (snd z) \<subseteq> set Ps"
    if z: "z \<in> set outs" for z
    using o[OF z] by (cases "fst z"; auto simp: out_ok_def nth_append S_def)+
  show gt: "\<forall>t\<in>set tg. fst t < length S \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (S ! fst t))"
    using c unfolding tg_def by force
  note M = rmany_spec[OF gS gt w(4)]
  have rv: "ro = map (\<lambda>z. restrict_to (?src z) (snd z)) outs"
  proof -
    have "ro = map (\<lambda>t. restrict_to (S ! fst t) (snd t)) tg"
      unfolding ro_def rm_def w(3) by (rule M(1))
    also have "\<dots> = map (\<lambda>z. restrict_to (?src z) (snd z)) outs"
      unfolding tg_def map_map comp_def
    proof (rule map_cong[OF refl])
      fix z assume z: "z \<in> set outs"
      have "restrict_to (S ! fst (?f z)) (snd z) = restrict_to (?src z) (snd z)"
        unfolding c(2)[OF z] ..
      then show "restrict_to (S ! fst (?f z)) (snd (?f z)) = restrict_to (?src z) (snd z)"
        by (simp only: snd_conv)
    qed
    finally show ?thesis .
  qed
  have kv: "valid_region edges c (set (snd z)) (snd z) (snd (restrict_to (?src z) (snd z)))"
    if z: "z \<in> set outs" for z
  proof -
    have v: "valid_region edges c (set (fst (?src z))) (fst (?src z)) (snd (?src z))"
      using o[OF z] U srcs by (cases "fst z") (auto simp: out_ok_def good_src_def)
    show ?thesis
      by (rule restrict_valid[OF v c(3,4)[OF z] low, unfolded prod.collapse])
  qed
  show "\<forall>z\<in>set ro. valid_region edges c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set Ps"
    unfolding rv using kv c(5) by (auto simp: restrict_to_def)
  show "length ro = length outs" unfolding rv by simp
  show "ttime x = (2 * length outs + 1) + 1 + ttime rm + ttime rc"
    unfolding x_def router_def W(2) S_def tg_def rm_def ro_def rc_def by simp
  show "length S \<le> ttime rm" by (simp add: rm_def rmany_def)
  show "tval x = (fst (tval rc),xw,fst (snd (tval rc)),snd (snd (tval rc)),fst (snd (tval rm)),snd (snd (tval rm)))"
    unfolding x_def router_def W(2) S_def tg_def rm_def ro_def rc_def by simp
qed

end

subsection \<open>Transferring the outer target records to restriction\<close>

text \<open>The outer pass removes the tags from the owned vertex rows and
  collects their decoded source IDs in a flat array. In each step the
  vertex array is moved into the new table, so no vertex list is copied.
  Zero chooses the appended source; a nonzero tag is decremented.\<close>

type_synonym wbtgo_state = "wbout_table \<times> nat list \<times> wtarget_rows"

abbreviation "wbtgo_assn TY \<equiv> array_assn (snat_assn' TY) \<times>\<^sub>a wtarget_assn TY"
abbreviation "wbtgo_state_assn TY \<equiv> wbout_assn TY \<times>\<^sub>a wbtgo_assn TY"

abbreviation "bout_target m z \<equiv> (case fst z of None \<Rightarrow> m | Some i \<Rightarrow> i, snd z)"

definition wbtgo_decode :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wbtgo_decode TY m tag = doN {
     zero \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 0;
     MIf zero (RETURN m)
       (doN { ASSERT (1 \<le> tag); SPECc2 ''sub'' (-) tag 1 }) }"

definition wbtgo_step :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wbtgo_state
    \<Rightarrow> (wbtgo_state, ecost) nrest" where
  "wbtgo_step TY m i s = (case s of (os, ids, rows) \<Rightarrow> doN {
     (ent, os) \<leftarrow> mop_oarray_extract os i;
     (case ent of (tag, nv, vs) \<Rightarrow> doN {
        id \<leftarrow> wbtgo_decode TY m tag;
        ids \<leftarrow> mop_array_upd ids i id;
        rows \<leftarrow> mop_oarray_upd rows i (nv, vs);
        RETURN (os, ids, rows) }) })"

definition wbtgo :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wbout_table
    \<Rightarrow> (nat list \<times> wtarget_rows, ecost) nrest" where
  "wbtgo TY m n os = doN {
     ids \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     rows \<leftarrow> mop_oarray_new n;
     (os, ids, rows) \<leftarrow> wfor TY 0 n (wbtgo_step TY m) (os, ids, rows);
     mop_oarray_free os;
     RETURN (ids, rows) }"

sepref_register "wbtgo_decode TYPE('l::len2)" "wbtgo_step TYPE('l::len2)" "wbtgo TYPE('l::len2)"

sepref_def wbtgo_decode_impl is "uncurry (PR_CONST (wbtgo_decode TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wbtgo_decode_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wbtgo_step_impl is "uncurry2 (PR_CONST (wbtgo_step TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (wbtgo_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbtgo_state_assn TYPE('l)"
  unfolding PR_CONST_def wbtgo_step_def
  by sepref

sepref_def wbtgo_impl is "uncurry2 (PR_CONST (wbtgo TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
       *\<^sub>a (wbout_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbtgo_assn TYPE('l)"
  unfolding PR_CONST_def wbtgo_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kbtgo :: "(char list, nat) acost" where
  "Kbtgo = cost ''icmp_eq'' 1 + (cost ''sub'' 1 + (cost ''if'' 1 + (mop_array_nth_cost +
      (mop_array_upd_cost + (cost'_narray_new 1 + (for_it_cost + for_exit_cost))))))"

lemma Kbtgo_parts:
  "cost ''icmp_eq'' 1 \<le> Kbtgo" "cost ''sub'' 1 \<le> Kbtgo" "cost ''if'' 1 \<le> Kbtgo"
  "mop_array_nth_cost \<le> Kbtgo" "mop_array_upd_cost \<le> Kbtgo"
  "cost'_narray_new 1 \<le> Kbtgo" "for_it_cost \<le> Kbtgo" "for_exit_cost \<le> Kbtgo"
  unfolding Kbtgo_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kbtgo: "wfR2 Kbtgo"
  unfolding Kbtgo_def for_it_cost_def for_exit_cost_def by simp

lemma Kbtgo_loop: "a *m Kbtgo + for_it_cost \<le> (a + 1) *m Kbtgo"
  unfolding costmult_add_left costmult_one by (intro acost_add_mono_nat acost_le_refl Kbtgo_parts)

lemma wbtgo_decode_spec:
  "wbtgo_decode TYPE('l::len2) m (wbout_tag a) \<le> SPECT
     (emb (\<lambda>r. r = (case a of None \<Rightarrow> m | Some i \<Rightarrow> i)) (lift_acost (3 *m Kbtgo)))"
proof -
  let ?T = "wbout_tag a"
  let ?q = "\<lambda>r. r = (case a of None \<Rightarrow> m | Some i \<Rightarrow> i)"
  have M: "MIf (?T = 0) (RETURN m) (doN { ASSERT (1 \<le> ?T); SPECc2 ''sub'' (-) ?T 1 })
     \<le> SPECT (emb ?q (lift_acost ((1 + 1) *m Kbtgo)))"
  proof (rule mif_K[OF _ _ Kbtgo_parts(3)])
    assume Z: "?T = 0"
    have A: "a = None" using Z by simp
    show "RETURN m \<le> SPECT (emb ?q (lift_acost (1 *m Kbtgo)))"
      by (rule spec_retK) (simp only: A option.case)
  next
    assume Z: "\<not> (?T = 0)"
    obtain j where A: "a = Some j" using Z by (cases a) auto
    have P: "1 \<le> ?T" by (simp add: A)
    show "doN { ASSERT (1 \<le> ?T); SPECc2 ''sub'' (-) ?T 1 } \<le> SPECT (emb ?q (lift_acost (1 *m Kbtgo)))"
      apply (rule spec_assertK[OF P])
      apply (rule spec_postK[OF specc2_K[OF Kbtgo_parts(2)]])
      by (simp add: A)
  qed
  show ?thesis unfolding wbtgo_decode_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF Kbtgo_parts(1)]], hypsubst)
     apply (rule M)
    by simp
qed

lemma wbtgo_step_spec:
  assumes i: "i < length os" "os ! i = Some (wbout_of z)"
    and s: "i < length ids" and r: "i < length rows" "rows ! i = None"
  shows "wbtgo_step TYPE('l::len2) m i (os,ids,rows) \<le> SPECT
    (emb (\<lambda>b. b = (os[i := None], ids[i := fst (bout_target m z)],
        rows[i := Some (length (snd z), snd z)])) (lift_acost (6 *m Kbtgo)))"
proof -
  let ?id = "fst (bout_target m z)"
  let ?ent = "(wbout_tag (fst z), length (snd z), snd z)"
  let ?vs = "(length (snd z), snd z)"
  have E: "os ! i = Some ?ent" using i(2) by (simp only: wbout_of_def)
  have X: "mop_oarray_extract os i \<le> SPECT
    (emb (\<lambda>b. b = (?ent, os[i := None])) (lift_acost (1 *m Kbtgo)))"
    using extract_K[OF i(1) _ Kbtgo_parts(4)] by (simp only: E option.distinct option.sel simp_thms)
  have D: "wbtgo_decode TYPE('l) m (wbout_tag (fst z)) \<le> SPECT
    (emb (\<lambda>x. x = ?id) (lift_acost (3 *m Kbtgo)))"
    using wbtgo_decode_spec[of m "fst z"] by (simp only: fst_conv)
  have A: "mop_array_upd ids i ?id \<le> SPECT (emb (\<lambda>x. x = ids[i := ?id]) (lift_acost (1 *m Kbtgo)))"
    by (rule spec_oneK[OF array_upd_spec[OF s] Kbtgo_parts(5)])
  have U: "mop_oarray_upd rows i ?vs \<le> SPECT (emb (\<lambda>x. x = rows[i := Some ?vs]) (lift_acost (1 *m Kbtgo)))"
    by (rule upd_K[OF r Kbtgo_parts(5)])
  show ?thesis unfolding wbtgo_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF D], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF U], hypsubst)
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemma wbtgo_fill_one:
  assumes i: "i < length xs"
  shows "(map f (take i xs) @ replicate (length xs - i) d)[i := f (xs ! i)] =
     map f (take (Suc i) xs) @ replicate (length xs - Suc i) d"
proof -
  have A: "length (map f (take i xs)) = i" using i by simp
  have B: "length xs - i = Suc (length xs - Suc i)" using i by simp
  have C: "take (Suc i) xs = take i xs @ [xs ! i]" by (rule take_Suc_conv_app_nth[OF i])
  show ?thesis using list_update_length[of "map f (take i xs)" d "replicate (length xs - Suc i) d" "f (xs ! i)"]
    by (simp only: A B C replicate_Suc list.map map_append append_assoc) simp
qed

lemma wbtgo_loop_spec:
  assumes f: "length outs < max_snat LENGTH('l::len2)"
  shows "wfor TYPE('l) 0 (length outs) (wbtgo_step TYPE('l) m)
     (wbout_rows outs, replicate (length outs) 0, replicate (length outs) None) \<le> SPECT
    (emb (\<lambda>r. r = (replicate (length outs) None, map fst (map (bout_target m) outs), wtarget_rows (map (bout_target m) outs)))
      (lift_acost ((7 * length outs + 1) *m Kbtgo)))"
proof -
  let ?n = "length outs"
  let ?os = "wbout_rows outs"
  let ?F = "\<lambda>z. fst (bout_target m z)"
  let ?G = "\<lambda>z. Some (length (snd z), snd z)"
  let ?O = "\<lambda>i. replicate i None @ drop i ?os"
  let ?A = "\<lambda>i. map ?F (take i outs) @ replicate (?n - i) (0::nat)"
  let ?R = "\<lambda>i. map ?G (take i outs) @ replicate (?n - i) None"
  let ?I = "\<lambda>i s. s = (?O i, ?A i, ?R i)"
  have L: "wfor TYPE('l) 0 ?n (wbtgo_step TYPE('l) m)
     (?os, replicate ?n 0, replicate ?n None) \<le> SPECT
      (emb (?I ?n) (lift_acost ((sum_list (map (\<lambda>_. 7) [0..<?n]) + 1) *m Kbtgo)))"
  proof (rule wfor_nrule[OF zero_le f, where I="?I" and C="\<lambda>_. 6 *m Kbtgo"])
    show "?I 0 (?os, replicate ?n 0, replicate ?n None)" by simp
    show "wfR2 (6 *m Kbtgo)" by (rule wfR2_costmult[OF wfR2_Kbtgo])
    show "6 *m Kbtgo + for_it_cost \<le> 7 *m Kbtgo" using Kbtgo_loop[of 6] by simp
    show "for_exit_cost \<le> Kbtgo" by (rule Kbtgo_parts(8))
  next
    fix i s assume j: "0 \<le> i" "i < ?n" and S: "?I i s"
    let ?z = "outs ! i"
    have io: "i < length ?os" using j by simp
    note O = rnone_step[OF io]
    have L: "i < length (?O i)" "?O i ! i = Some (wbout_of ?z)" using O(1,2) j by simp_all
    have A: "i < length (?A i)" "i < length (?R i)" using j by simp_all
    have R: "?R i ! i = None" using j by (simp add: nth_append)
    have An: "(?A i)[i := ?F ?z] = ?A (Suc i)" by (rule wbtgo_fill_one[OF j(2)])
    have Rn: "(?R i)[i := ?G ?z] = ?R (Suc i)" by (rule wbtgo_fill_one[OF j(2)])
    show "wbtgo_step TYPE('l) m i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (6 *m Kbtgo)))"
      using wbtgo_step_spec[OF L A R, of m] unfolding S O(3) An Rn .
  qed
  show ?thesis using L by (simp add: sum_list_triv mult.commute comp_def)
qed

definition Kbtgo_total :: "(char list, nat) acost" where "Kbtgo_total = 5 *m Kbtgo"

lemma wfR2_Kbtgo_total: "wfR2 Kbtgo_total"
  unfolding Kbtgo_total_def by (rule wfR2_costmult[OF wfR2_Kbtgo])

lemma wbtgo_spec:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
  shows "wbtgo TYPE('l) m n (wbout_rows outs) \<le> SPECT
    (emb (\<lambda>r. r = (map fst (map (bout_target m) outs), wtarget_rows (map (bout_target m) outs)))
      (lift_acost ((2 * n + 1) *m Kbtgo_total)))"
proof -
  have A: "mop_array_new (snat_assn' TYPE('l)) 0 n \<le> SPECT
    (emb (\<lambda>r. r = replicate n 0) (lift_acost ((n + 1) *m Kbtgo)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kbtgo_parts(6)]])
  have B: "mop_oarray_new n \<le> SPECT
    (emb (\<lambda>r. r = replicate n (None :: (nat \<times> nat list) option)) (lift_acost ((n + 1) *m Kbtgo)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kbtgo_parts(6)]])
  have F: "mop_oarray_free (replicate n (None :: wbout_entry option)) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost (0 *m Kbtgo)))"
    by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  note L = wbtgo_loop_spec[OF n(2)[unfolded n(1)], of m]
  show ?thesis
    unfolding wbtgo_def Kbtgo_total_def costmult_assoc n(1)
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A[unfolded n(1)]], hypsubst)
     apply (rule spec_bindK[OF B[unfolded n(1)]], hypsubst)
     apply (rule spec_bindK[OF L], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF F[unfolded n(1)]])
     apply (rule spec_retK[where n=0], rule refl)
    by presburger
qed

lemma wbtgo_simr:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>r tg. r = (map fst tg, wtarget_rows tg)) Kbtgo_total (tmap 1 (bout_target m) outs)
    (wbtgo TYPE('l) m n (wbout_rows outs))"
  unfolding simr_def tmap_eq tick_simps n(1)[symmetric]
  using wbtgo_spec[OF n, of m] by (simp add: mult_2)

subsection \<open>Appending the inner piece for the outer restrictions\<close>

text \<open>The last source is the inner piece and its labels. Move existing
  child records into the enlarged table without copying any vertex or
  label array. The counted router can pay for the header scan from the
  per-source work of the subsequent sort.\<close>

definition wbsource_move :: "nat \<Rightarrow> cp_children \<times> cp_children
  \<Rightarrow> (cp_children \<times> cp_children,ecost) nrest" where
  "wbsource_move i z = (case z of (src,dst) \<Rightarrow> doN {
      (ent,src) \<leftarrow> mop_oarray_extract src i;
      dst \<leftarrow> mop_oarray_upd dst i ent;
      RETURN (src,dst) })"

definition wbsource_append :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> cp_child
  \<Rightarrow> (cp_children \<times> nat,ecost) nrest" where
  "wbsource_append TY n cs z = doN {
     ASSERT (n + 1 < max_snat LENGTH('l));
     m \<leftarrow> SPECc2 ''add'' (+) n 1;
     dst \<leftarrow> mop_oarray_new m;
     (cs,dst) \<leftarrow> wfor TY 0 n wbsource_move (cs,dst);
     mop_oarray_free cs;
     dst \<leftarrow> mop_oarray_upd dst n z;
     RETURN (dst,m) }"

sepref_register wbsource_move "wbsource_append TYPE('l::len2)"

sepref_def wbsource_move_impl is "uncurry wbsource_move"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l) \<times>\<^sub>a cpcs_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a cpcs_assn TYPE('l) \<times>\<^sub>a cpcs_assn TYPE('l)"
  unfolding wbsource_move_def by sepref

sepref_def wbsource_append_impl is "uncurry2 (PR_CONST (wbsource_append TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a (cpc_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a cpcs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wbsource_append_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kbsrc :: "(char list, nat) acost" where
  "Kbsrc = mop_array_nth_cost + (mop_array_upd_cost + (for_it_cost +
     (for_exit_cost + (cost'_narray_new 1 + cost ''add'' 1))))"

lemma Kbsrc_parts:
  "mop_array_nth_cost \<le> Kbsrc" "mop_array_upd_cost \<le> Kbsrc"
  "for_it_cost \<le> Kbsrc" "for_exit_cost \<le> Kbsrc"
  "cost'_narray_new 1 \<le> Kbsrc" "cost ''add'' 1 \<le> Kbsrc"
  unfolding Kbsrc_def by kh_le+

lemma wfR2_Kbsrc: "wfR2 Kbsrc"
  unfolding Kbsrc_def for_it_cost_def for_exit_cost_def by simp

lemma wbsource_move_spec:
  assumes i: "i < length src" "src ! i = Some ent" "i < length dst" "dst ! i = None"
  shows "wbsource_move i (src,dst) \<le> SPECT
    (emb (\<lambda>x. x = (src[i := None],dst[i := Some ent])) (lift_acost (2 *m Kbsrc)))"
proof -
  have A: "mop_oarray_extract src i \<le>
    SPECT (emb (\<lambda>x. x = (ent,src[i := None])) (lift_acost (1 *m Kbsrc)))"
    using extract_K[OF i(1) _ Kbsrc_parts(1)] i(2) by simp
  have t: "(1 + (1 + 0)) = (2::nat)" by simp
  show ?thesis unfolding wbsource_move_def prod.case t[symmetric]
    apply (rule spec_bindK[OF A], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF upd_K[OF i(3,4) Kbsrc_parts(2)]], hypsubst)
    by (rule spec_retK[where n=0]) simp
qed

lemma wbsource_append_spec:
  assumes n: "n = length srcs" "Suc n < max_snat LENGTH('l::len2)"
  shows "wbsource_append TYPE('l) n (cp_children_of srcs) (cp_child_of z) \<le> SPECT
    (emb (\<lambda>x. x = (cp_children_of (srcs @ [z]),Suc n)) (lift_acost ((5 * Suc n) *m Kbsrc)))"
proof -
  let ?C = Kbsrc
  let ?old = "cp_children_of srcs"
  let ?new = "replicate (Suc n) (None :: cp_child option)"
  let ?J = "\<lambda>i. take i ?old @ replicate (Suc n-i) None"
  let ?R = "\<lambda>i. replicate i None @ drop i ?old"
  let ?I = "\<lambda>i x. x = (?R i,?J i)"
  let ?E = "\<lambda>x. x = (cp_children_of (srcs @ [z]),Suc n)"
  have h: "n < max_snat LENGTH('l)" using n(2) by simp
  have W: "wfor TYPE('l) 0 n wbsource_move (?old,?new) \<le> SPECT
    (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 3::nat) [0..<n]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le h, where I="?I" and C="\<lambda>_. 2 *m ?C"])
    show "?I 0 (?old,?new)" by simp
    show "wfR2 (2 *m ?C)" by (rule wfR2_costmult[OF wfR2_Kbsrc])
    show "for_exit_cost \<le> ?C" by (rule Kbsrc_parts(4))
    have B: "for_it_cost \<le> 1 *m ?C" using Kbsrc_parts(3) by (simp only: costmult_one)
    have E: "2 *m ?C + 1 *m ?C = (2 + 1) *m ?C" by (rule costmult_add_left[symmetric])
    show "2 *m ?C + for_it_cost \<le> 3 *m ?C" using acost_add_mono_nat[OF acost_le_refl B, of "2 *m ?C"] E by simp
  next
    fix i x assume i: "0 \<le> i" "i < n" and X: "?I i x"
    have l: "i < length ?old" using n(1) i by simp
    note R = rnone_step[OF l]
    have a: "i < length (?R i)" "?R i ! i = Some (cp_child_of (srcs ! i))" using R l by simp_all
    have e: "Suc n-i = Suc (n-i)" using i by simp
    have j: "i < length (?J i)" "?J i ! i = None" using l unfolding e by (simp_all add: nth_append)
    have J: "(?J i)[i := Some (cp_child_of (srcs ! i))] = ?J (Suc i)"
      unfolding e replicate_Suc
      using l i by (simp add: take_Suc_conv_app_nth list_update_append)
    show "wbsource_move i x \<le> SPECT (emb (?I (Suc i)) (lift_acost (2 *m ?C)))"
      unfolding X using wbsource_move_spec[OF a j] unfolding R(3) J .
  qed
  have R: "?R n = replicate n None" "?J n = ?old @ [None]" using n(1) by simp_all
  have F: "mop_oarray_free (?R n) \<le> SPECT (emb (\<lambda>x. x = ()) (lift_acost (0 *m ?C)))"
    unfolding R(1) by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  have i: "n < length (?J n)" "?J n ! n = None" using n(1) unfolding R(2) by (simp_all add: nth_append)
  have O: "(?J n)[n := Some (cp_child_of z)] = cp_children_of (srcs @ [z])"
    using n(1) unfolding R(2) by (simp add: list_update_append)
  have A: "mop_oarray_new (Suc n) \<le> SPECT (emb (\<lambda>x. x = ?new) (lift_acost ((Suc n + 1) *m ?C)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kbsrc_parts(5)]])
  have S: "SPECc2 ''add'' (+) n 1 \<le> SPECT (emb (\<lambda>x. x = Suc n) (lift_acost (1 *m ?C)))"
    using specc2_K[OF Kbsrc_parts(6), where f="(+)" and a=n and b=1] by simp
  have B: "wfor TYPE('l) 0 n wbsource_move (?old,?new) \<le>
      SPECT (emb (?I n) (lift_acost ((n * 3 + 1) *m ?C)))"
    using W by (simp add: sum_list_triv)
  show ?thesis unfolding wbsource_append_def
    apply (rule spec_moreK)
     apply (rule spec_assertK, use n(2) in simp)
     apply (rule spec_bindK[OF S], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF B], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF F])
     apply (rule spec_bindK[OF upd_K[OF i Kbsrc_parts(2)]], hypsubst)
     apply (rule spec_retK[where n=0])
     apply (simp only: O)
    by presburger
qed

lemmas wbsource_append_llvm = llvm_costed_refinement[OF wbsource_append_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wbsource_append_spec]

subsection \<open>Executing the outer band router\<close>

type_synonym wb_router_ws = "bool list \<times> nat list \<times> nat list option list \<times> int list"
type_synonym wb_router_out = "bool \<times> int list \<times> wb_router_ws"

abbreviation "wb_router_ws_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a bk_assn TY \<times>\<^sub>a cpint_assn TY"
abbreviation "wb_router_out_assn TY \<equiv> bool1_assn \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a wb_router_ws_assn TY"

definition wb_router :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
  \<Rightarrow> wbout_table \<times> cp_children \<times> cp_child \<Rightarrow> wb_router_ws \<Rightarrow> (wb_router_out,ecost) nrest" where
  "wb_router TY gr vs n m nt b z W = (case (z,W) of ((outs,cs,zlast),(mb,ix,mm,sq)) \<Rightarrow> doN {
    (ids,tg) \<leftarrow> wbtgo TY m nt outs;
    (cs,ns) \<leftarrow> wbsource_append TY m cs zlast;
    (cs,ks,mm,sq) \<leftarrow> wmany TY ns nt (cs,ids,tg,mm,sq);
    wb_free_children TY ns cs;
    (nc,ks,mb,ix,ok,l) \<leftarrow> wb_combine_sized TY gr vs n nt b ks mb ix;
    wb_free_children TY nc ks;
    RETURN (ok,l,mb,ix,mm,sq) })"

definition wb_router_result :: "'s \<Rightarrow> wb_router_out \<Rightarrow>
    mresult \<times> ('s \<times> bool list \<times> nat list \<times> nat list list \<times> int list) \<Rightarrow> bool" where
  "wb_router_result xw r p \<longleftrightarrow> (case (r,p) of
    ((ok,l,mb,ix,mm,sq),(res,xw',mb',ix',mm',sq')) \<Rightarrow>
     mround_result (ok,l) = res \<and> xw = xw' \<and> mb = mb' \<and> ix = ix' \<and> mm = wmarked mm' \<and> sq = sq')"

sepref_register "wb_router TYPE('l::len2)"

sepref_def wb_router_impl is "uncurry7 (PR_CONST (wb_router TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
        *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
        *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
        *\<^sub>a (wbout_assn TYPE('l) \<times>\<^sub>a cpcs_assn TYPE('l) \<times>\<^sub>a cpc_assn TYPE('l))\<^sup>d
        *\<^sub>a (wb_router_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_router_out_assn TYPE('l)"
  unfolding PR_CONST_def wb_router_def by sepref

definition Kbrouter :: "(char list, nat) acost" where
  "Kbrouter = (Kbtgo_total + Kbcfree) + ((5 *m Kbsrc) + (Kwmany + (3 *m Kbcfree))) + (3 *m Kex_combine)"

lemma Kbrouter_parts:
  "Kbtgo_total + Kbcfree \<le> Kbrouter"
  "(5 *m Kbsrc) + (Kwmany + (3 *m Kbcfree)) \<le> Kbrouter"
  "3 *m Kex_combine \<le> Kbrouter"
  unfolding Kbrouter_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kex_combine: "wfR2 Kex_combine"
  unfolding Kex_combine_def
  by (simp add: wfR2_Kmerge_word wfR2_Kix wfR2_Kkids_total)


lemma wfR2_Kbrouter: "wfR2 Kbrouter"
  unfolding Kbrouter_def by (simp add: wfR2_Kbtgo_total wfR2_Kbcfree wfR2_Kbsrc wfR2_Kwmany wfR2_Kex_combine wfR2_costmult)

lemma Kbrouter_atoms:
  "Kbtgo_total \<le> Kbrouter" "Kbcfree \<le> Kbrouter"
  "5 *m Kbsrc \<le> Kbrouter" "Kwmany \<le> Kbrouter" "3 *m Kbcfree \<le> Kbrouter"
  unfolding Kbrouter_def
  by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

subsection \<open>The complete inner Band merge\<close>

definition wbi_finish :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wbi_mid \<Rightarrow> (wbi_out,ecost) nrest" where
  "wbi_finish TY gr Ps np m no bo r = (case r of (cs,outs,(nu,Us),(ok,l,W)) \<Rightarrow>
     MIf ok (wb_router TY gr Ps np m no bo (outs,cs,(nu,Us,l)) W)
       (doN { wb_free_children TY m cs; wbi_free_outer TY no outs; mop_free Us; RETURN (False,l,W) }))"

definition wb_inner :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> cp_children \<times> wbout_table \<Rightarrow> wbi_ws \<Rightarrow> (wbi_out,ecost) nrest" where
  "wb_inner TY gr Ps np m no bi bo z W = doN {
     mid \<leftarrow> wbi_exec TY gr Ps np m no bi z W;
     wbi_finish TY gr Ps np m no bo mid }"

sepref_register "wbi_finish TYPE('l::len2)" "wb_inner TYPE('l::len2)"

sepref_def wbi_finish_impl is "uncurry6 (PR_CONST (wbi_finish TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (wbi_mid_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbi_out_assn TYPE('l)"
  unfolding PR_CONST_def wbi_finish_def by sepref

sepref_def wb_inner_impl is "uncurry8 (PR_CONST (wb_inner TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (cpcs_assn TYPE('l) \<times>\<^sub>a wbout_assn TYPE('l))\<^sup>d
    *\<^sub>a (wbi_ws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbi_out_assn TYPE('l)"
  unfolding PR_CONST_def wb_inner_def by sepref

subsection \<open>The counted inner restriction and combine stage\<close>

type_synonym bin_mid = "nat list \<times> mresult \<times> bool list \<times> nat list \<times> nat list list \<times> int list"

context band_word_ram
begin

abbreviation "bin_U Ps outs \<equiv> filter (\<lambda>v. v \<in> none_union outs) Ps"
abbreviation "bin_T srcs outs \<equiv> map
  (\<lambda>j. (j, filter (\<lambda>v. v \<in> none_union outs) (fst (srcs ! j)))) [0..<length srcs]"
abbreviation "bin_R srcs outs sq \<equiv> rmany srcs (bin_T srcs outs) (replicate N []) sq"
abbreviation "bin_C Ps srcs outs bi sq \<equiv>
  rcomb (bin_U Ps outs) (fst (tval (bin_R srcs outs sq))) bi (replicate N False) (replicate N 0)"

definition tinner_exec :: "nat list \<Rightarrow> (nat list \<times> int list) list \<Rightarrow> (nat option \<times> nat list) list \<Rightarrow> nat
   \<Rightarrow> int list \<Rightarrow> bin_mid tick" where
  "tinner_exec Ps srcs outs bi sq = do {
      (Us,tg,mb2) \<leftarrow> tinner_prepare Ps srcs outs (replicate N False);
      ri \<leftarrow> rmany srcs tg (replicate N []) sq;
      ru \<leftarrow> rcomb Us (fst ri) bi mb2 (replicate N 0);
      tret (Us,fst ru,fst (snd ru),snd (snd ru),fst (snd ri),snd (snd ri)) }"

lemma tinner_exec_parts:
  assumes P: "set Ps \<subseteq> {..<N}"
    and S: "\<forall>z\<in>set srcs. set (fst z) \<subseteq> {..<N}"
    and O: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "tval (tinner_exec Ps srcs outs bi sq) =
    (bin_U Ps outs, fst (tval (bin_C Ps srcs outs bi sq)), fst (snd (tval (bin_C Ps srcs outs bi sq))),
     snd (snd (tval (bin_C Ps srcs outs bi sq))), fst (snd (tval (bin_R srcs outs sq))),
     snd (snd (tval (bin_R srcs outs sq))))"
   "ttime (tinner_exec Ps srcs outs bi sq) =
      ttime (tinner_prepare Ps srcs outs (replicate N False)) +
        (ttime (bin_R srcs outs sq) + (ttime (bin_C Ps srcs outs bi sq) + 0))"
  unfolding tinner_exec_def by (simp_all only: tick_simps tinner_prepare_union[OF P S O] prod.case)

lemma inner_word_inputs:
  assumes Ps: "distinct Ps" "set Ps \<subseteq> {..<N}"
    and srcs: "\<forall>z\<in>set srcs. good_src z \<and> set (fst z) \<subseteq> set Ps"
    and outs: "\<forall>z\<in>set outs. distinct (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
        (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length srcs \<and> set (snd z) \<subseteq> set (fst (srcs ! i)))"
    and sq: "length sq = N"
  shows inner_input_src: "\<forall>z\<in>set srcs. src_ok N z"
    and inner_input_srV: "\<forall>z\<in>set srcs. set (fst z) \<subseteq> {..<N}"
    and inner_input_ouV: "\<forall>z\<in>set outs. distinct (snd z) \<and> set (snd z) \<subseteq> {..<N}"
    and inner_input_tgs: "\<forall>t\<in>set (bin_T srcs outs). fst t < length srcs \<and> distinct (snd t) \<and>
        set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    and inner_input_Us: "distinct (bin_U Ps outs)" "set (bin_U Ps outs) \<subseteq> {..<N}"
    and inner_input_kids: "\<forall>z\<in>set (fst (tval (bin_R srcs outs sq))).
      valid_region edges c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set (bin_U Ps outs)"
    and inner_input_klen: "length (fst (tval (bin_R srcs outs sq))) = length srcs"
    and inner_input_mm: "fst (snd (tval (bin_R srcs outs sq))) = replicate N []"
    and inner_input_sq: "length (snd (snd (tval (bin_R srcs outs sq)))) = N"
    and inner_input_blank: "fst (snd (tval (bin_C Ps srcs outs bi sq))) = replicate N False"
      "snd (snd (tval (bin_C Ps srcs outs bi sq))) = replicate N 0"
    and inner_input_good: "\<And>yu. fst (tval (bin_C Ps srcs outs bi sq)) = Return yu \<Longrightarrow> good_src (bin_U Ps outs,yu)"
    and inner_input_outs: "\<forall>z\<in>set outs. out_ok Ps srcs (bin_U Ps outs) z"
proof -
  let ?U = "bin_U Ps outs"
  let ?tg = "bin_T srcs outs"
  let ?ri = "bin_R srcs outs sq"
  let ?ks = "fst (tval ?ri)"
  let ?ru = "bin_C Ps srcs outs bi sq"
  show S: "\<forall>z\<in>set srcs. src_ok N z" using srcs by (simp add: good_src_def)
  show SV: "\<forall>z\<in>set srcs. set (fst z) \<subseteq> {..<N}" using srcs Ps(2) by blast
  show "\<forall>z\<in>set outs. distinct (snd z) \<and> set (snd z) \<subseteq> {..<N}" using outs Ps(2) by blast
  have su: "none_union outs \<subseteq> set Ps" using outs unfolding none_union_def by auto
  have U: "set ?U = none_union outs" using su by auto
  show T: "\<forall>t\<in>set ?tg. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    using S by (auto simp: src_ok_def)
  show u: "distinct ?U" "set ?U \<subseteq> {..<N}" using Ps by auto
  note R = rmany_spec[OF S T sq]
  have K: "?ks = map (\<lambda>t. restrict_to (srcs ! fst t) (snd t)) ?tg" by (rule R(1))
  show "length ?ks = length srcs" unfolding K by simp
  show "fst (snd (tval ?ri)) = replicate N []" by (rule R(2))
  show "length (snd (snd (tval ?ri))) = N" by (rule R(3))
  show V: "\<forall>z\<in>set ?ks. valid_region edges c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set ?U"
  proof
    fix z assume Z: "z \<in> set ?ks"
    have E: "z \<in> (\<lambda>t. restrict_to (srcs ! fst t) (snd t)) ` set ?tg"
      using Z unfolding K set_map .
    then obtain t where t: "t \<in> set ?tg" "z = restrict_to (srcs ! fst t) (snd t)" by (elim imageE) blast
    have g: "fst t < length srcs" "distinct (snd t)" "set (snd t) \<subseteq> set (fst (srcs ! fst t))"
      using T t by blast+
    have sub: "set (snd t) \<subseteq> set ?U" using t(1) unfolding U by auto
    have valid: "valid_region edges c (set (fst (srcs ! fst t))) (fst (srcs ! fst t)) (snd (srcs ! fst t))"
      using srcs nth_mem[OF g(1)] unfolding good_src_def by blast
    show "valid_region edges c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set ?U"
      using restrict_valid[OF valid g(2,3) low, unfolded prod.collapse] sub t(2)
      by (simp add: restrict_to_def)
  qed
  note C = Bs.rows.rcombine_spec[OF u V, of bi]
  show "fst (snd (tval ?ru)) = replicate N False" "snd (snd (tval ?ru)) = replicate N 0" using C by simp_all
  show "good_src (?U,yu)" if "fst (tval ?ru) = Return yu" for yu
    by (rule valid_src[OF Bs.rows.combine_valid[OF u V] u(2)]) (use C that in simp)
  show "\<forall>z\<in>set outs. out_ok Ps srcs ?U z"
  proof (intro ballI)
    fix z assume z: "z \<in> set outs"
    note O = outs[rule_format, OF z]
    have F: "set (snd z) \<subseteq> none_union outs" if "fst z = None"
      using z that unfolding none_union_def by auto
    show "out_ok Ps srcs ?U z"
      unfolding out_ok_def U using O F by (cases "fst z") simp_all
  qed
qed

definition tinner_finish where
  "tinner_finish Ps srcs outs bo xw p =
    (case p :: bin_mid of (Us,res,mb,ix,mm,sq) \<Rightarrow>
     case res of NegCycle \<Rightarrow> tret (NegCycle, (xw,mb,ix,mm,sq))
      | Return yu \<Rightarrow> router Ps (length srcs) outs bo srcs Us yu (xw,mb,ix,mm,sq))"

lemma rinner_exec_parts:
  assumes len: "length rs = length ks"
    and srcs: "srcs = zip (map fst ks) (map ret_of rs)"
    and W_def: "W = (xw, replicate N False, replicate N 0, replicate N [], sq)"
  shows "tval (rinner Ps ks bi outs bo rs W) =
      tval (tinner_finish Ps srcs outs bo xw (tval (tinner_exec Ps srcs outs bi sq)))"
   "ttime (rinner Ps ks bi outs bo rs W) = (2 * length ks + 1) +
      (ttime (tinner_exec Ps srcs outs bi sq) +
        ttime (tinner_finish Ps srcs outs bo xw (tval (tinner_exec Ps srcs outs bi sq))))"
proof -
  let ?z = "tupt 1 (\<lambda>i. (fst (ks ! i), ret_of (rs ! i))) 0 (length ks)"
  have z: "map (\<lambda>i. (fst (ks ! i), ret_of (rs ! i))) [0..<length ks] = srcs"
    unfolding srcs using len by (intro nth_equalityI) auto
  have Z: "tval ?z = srcs" "ttime ?z = 2 * length ks + 1"
    by (simp_all add: tupt_eq z mult_2)
  obtain U tg M where P: "tval (tinner_prepare Ps srcs outs (replicate N False)) = (U,tg,M)"
    by (cases "tval (tinner_prepare Ps srcs outs (replicate N False))") (auto split: prod.splits)
  obtain kr mm' sq' where R: "tval (rmany srcs tg (replicate N []) sq) = (kr,mm',sq')"
    by (cases "tval (rmany srcs tg (replicate N []) sq)") (auto split: prod.splits)
  obtain res mb' ix' where C: "tval (rcomb U kr bi M (replicate N 0)) = (res,mb',ix')"
    by (cases "tval (rcomb U kr bi M (replicate N 0))") (auto split: prod.splits)
  show "tval (rinner Ps ks bi outs bo rs W) =
      tval (tinner_finish Ps srcs outs bo xw (tval (tinner_exec Ps srcs outs bi sq)))"
   "ttime (rinner Ps ks bi outs bo rs W) = (2 * length ks + 1) +
      (ttime (tinner_exec Ps srcs outs bi sq) +
        ttime (tinner_finish Ps srcs outs bo xw (tval (tinner_exec Ps srcs outs bi sq))))"
    unfolding W_def rinner_with_prepare tinner_exec_def tinner_finish_def
    by (simp_all only: prod.case fst_conv snd_conv tick_simps Z P R C add_0_right add.assoc)
qed

lemma tinner_exec_counts:
  assumes P: "set Ps \<subseteq> {..<N}"
    and S: "\<forall>z\<in>set srcs. set (fst z) \<subseteq> {..<N}"
    and O: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "length srcs + 1 \<le> ttime (tinner_exec Ps srcs outs bi sq)"
    "length outs + 1 \<le> ttime (tinner_exec Ps srcs outs bi sq)"
    "ttime (bin_C Ps srcs outs bi sq) \<le> ttime (tinner_exec Ps srcs outs bi sq)"
proof -
  have C: "length srcs + 1 \<le> ttime (bin_R srcs outs sq)"
    by (simp add: rmany_def)
  have O': "length outs + 1 \<le> ttime (tinner_prepare Ps srcs outs (replicate N False))"
    unfolding tinner_prepare_parts(2)
    by (simp add: tmark_none_eq)
  show "length srcs + 1 \<le> ttime (tinner_exec Ps srcs outs bi sq)"
    "length outs + 1 \<le> ttime (tinner_exec Ps srcs outs bi sq)"
    "ttime (bin_C Ps srcs outs bi sq) \<le> ttime (tinner_exec Ps srcs outs bi sq)"
    unfolding tinner_exec_parts(2)[OF P S O] using C O' by linarith+
qed

end

subsection \<open>Band Inner Exec Spec\<close>

lemma wbi_free_outer_at_spec:
  assumes i: "i < length rows" "rows ! i = Some ent"
  shows "wbi_free_outer_at i (rows,dummy) \<le> SPECT (emb (\<lambda>r. r = (rows[i:=None],dummy))
     (lift_acost mop_array_nth_cost))"
proof -
  obtain a b vs where E: "ent = (a,b,vs)" by (cases ent) auto
  show ?thesis unfolding wbi_free_outer_at_def prod.case
    apply (subst add_0_right[symmetric, of mop_array_nth_cost])
    apply (rule spec_bind[OF cp_extract_spec[OF i]], hypsubst)
    using E by (simp add: mop_free_def ret_spec)
qed

lemma wbi_free_outer_spec:
  assumes n: "n = length outs" "n < max_snat LENGTH('l::len2)"
  shows "wbi_free_outer TYPE('l) n (wbout_rows outs) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost ((2 * n + 1) *m Kbcfree)))"
proof -
  let ?xs = "wbout_rows outs"
  let ?I = "\<lambda>i x. x = (replicate i None @ drop i ?xs,0::nat)"
  let ?K = Kbcfree
  have W: "wfor TYPE('l) 0 n wbi_free_outer_at (?xs,0) \<le> SPECT
     (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 2::nat) [0..<n])+1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I="?I" and C="\<lambda>_. mop_array_nth_cost"])
    show "?I 0 (?xs,0)" by simp
    show "wfR2 mop_array_nth_cost" by simp
    have A: "mop_array_nth_cost + for_it_cost \<le> 1 *m ?K + 1 *m ?K"
      unfolding costmult_one by (rule acost_add_mono_nat[OF Kbcfree_parts(1,2)])
    have D: "(1 + 1::nat) = 2" by simp
    have E: "1 *m Kbcfree + 1 *m Kbcfree = 2 *m Kbcfree"
      using costmult_add_left[of 1 1 Kbcfree] unfolding D by (rule sym)
    show "mop_array_nth_cost + for_it_cost \<le> 2 *m ?K"
      using A unfolding E .
    show "for_exit_cost \<le> ?K" by (rule Kbcfree_parts(3))
  next
    fix i x assume i: "0 \<le> i" "i < n" and X: "?I i x"
    have il: "i < length ?xs" using i n by simp
    note E = rnone_step[OF il]
    have ni: "i < length (replicate i None @ drop i ?xs)" using E il by simp
    have some: "(replicate i None @ drop i ?xs) ! i = Some (wbout_of (outs ! i))" using E il by simp
    show "wbi_free_outer_at i x \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_nth_cost))"
      using wbi_free_outer_at_spec[OF ni some, of 0] unfolding X E(3) .
  qed
  have R: "wfor TYPE('l) 0 n wbi_free_outer_at (?xs,0) \<le> SPECT
     (emb (\<lambda>r. r = (replicate n None,0::nat)) (lift_acost ((2*n+1) *m ?K)))"
    using W n(1) by (simp add: sum_list_triv mult.commute)
  have free: "set (replicate n None) \<subseteq> {None}" by (simp add: set_replicate_conv_if)
  have Z: "mop_oarray_free (replicate n None) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost (0 *m ?K)))" by (rule oarray_free_K[OF free])
  show ?thesis unfolding wbi_free_outer_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF R], hypsubst)
     apply (simp only: prod.case)
     apply (rule Z)
    by simp
qed

definition Kbiexec0 :: "(char list, nat) acost" where
  "Kbiexec0 = Kbinprep + (Kwmany + ((3 *m Kex_combine) + (3 *m Kbcfree)))"

lemma Kbiexec0_parts:
  "Kbinprep \<le> Kbiexec0" "Kwmany \<le> Kbiexec0"
  "3 *m Kex_combine \<le> Kbiexec0" "3 *m Kbcfree \<le> Kbiexec0"
  unfolding Kbiexec0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kbiexec :: "(char list, nat) acost" where "Kbiexec = 2 *m Kbiexec0"

context band_word_ram
begin

lemma wbi_exec_simr:
  assumes Ps: "distinct Ps" "set Ps \<subseteq> {..<N}"
    and srcs: "\<forall>z\<in>set srcs. good_src z \<and> set (fst z) \<subseteq> set Ps"
    and outs: "\<forall>z\<in>set outs. distinct (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length srcs \<and> set (snd z) \<subseteq> set (fst (srcs ! i)))"
    and sq: "length sq = N"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and budget: "tok B (xw, replicate N False, replicate N 0, replicate N [], sq) (ttime (tinner_exec Ps srcs outs bi sq))"
  shows "simr (wbi_mid_rel srcs outs) Kbiexec (tinner_exec Ps srcs outs bi sq)
    (wbi_exec TYPE('l) (st True,to True,eid True,cst) Ps (length Ps) (length srcs) (length outs) bi
      (cp_children_of srcs,wbout_rows outs) (replicate N False,replicate N 0,wmarked (replicate N []),sq))"
proof -
  let ?np = "length Ps"
  let ?m = "length srcs"
  let ?no = "length outs"
  let ?W = "(replicate N False,replicate N 0,wmarked (replicate N []),sq)"
  let ?gr = "(st True,to True,eid True,cst)"
  let ?U = "bin_U Ps outs"
  let ?tg = "bin_T srcs outs"
  let ?tp = "tinner_prepare Ps srcs outs (replicate N False)"
  let ?ri = "bin_R srcs outs sq"
  let ?ru = "bin_C Ps srcs outs bi sq"
  let ?ks = "fst (tval ?ri)"
  let ?keep = "wb_kept_children ?U ?ks"
  let ?ms = "wmarked (fst (snd (tval ?ri)))"
  let ?ls = "snd (snd (tval ?ri))"
  let ?ti = "tinner_exec Ps srcs outs bi sq"
  note M = inner_word_inputs[OF Ps srcs outs sq]
  have outV: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}" using M(3) by blast
  note I = tinner_exec_parts[OF Ps(2) M(2) outV]
  have T: "?m + 1 \<le> ttime ?ti" "?no + 1 \<le> ttime ?ti" "ttime ?ru \<le> ttime ?ti"
    by (rule tinner_exec_counts[OF Ps(2) M(2) outV])+
  note C = Kbiexec0_parts
  have clock: "ttime ?ti \<le> B" using budget by linarith
  have widths: "2 * ?m + 1 < max_snat LENGTH('l)" "?m < max_snat LENGTH('l)" "?no < max_snat LENGTH('l)"
    "N < max_snat LENGTH('l)" "2 * N + 1 < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
    using T clock fit budget by linarith+
  have cut: "mag cst + 5 * N + 16 * ttime ?ru + 4 \<le> B" using T(3) budget by linarith
  have U: "wbinprep TYPE('l) Ps ?np ?m ?no (cp_children_of srcs) (wbout_rows outs) (replicate N False)
    \<le> SPECT (emb (\<lambda>r. r = (cp_children_of srcs,wbout_rows outs,replicate N False,
      (length ?U,?U),map fst ?tg,wtarget_rows ?tg)) (lift_acost (ttime ?tp *m Kbiexec0)))"
    using spec_weaken[OF wbinprep_blank_spec[OF refl refl refl widths(4,2,3) Ps M(1,3)]
      costmult_mono_right[OF C(1)]] by (simp only: binprep_encode_def prod.case)
  have l: "?m = length ?tg" by simp
  have R: "wmany TYPE('l) ?m ?m (cp_children_of srcs,map fst ?tg,wtarget_rows ?tg,wmarked (replicate N []),sq)
    \<le> SPECT (emb (\<lambda>r. r = (cp_children_of srcs,cp_children_of ?ks,?ms,?ls))
      (lift_acost (ttime ?ri *m Kbiexec0)))"
    using simr_mono[OF wmany_simr[OF M(1,4) sq refl widths(2) l widths(1,5,6)] C(2)]
    unfolding simr_def .
  let ?E = "\<lambda>r. wex_combined_result (snd r) = tval ?ru \<and> fst r = length ?keep \<and>
       fst (snd r) = cp_children_of ?keep"
  have blank: "length (replicate N False) = N" "\<forall>u<N. \<not> replicate N False ! u"
    "length (replicate N (0::nat)) = N" by simp_all
  have B: "wb_combine_sized TYPE('l) ?gr ?U (length ?U) ?m bi (cp_children_of ?ks) (replicate N False) (replicate N 0)
    \<le> SPECT (emb ?E (lift_acost (ttime ?ru *m Kbiexec0)))"
    using simr_mono[OF Bs.rows.wb_combine_sized_simr[OF M(5,6,7) blank widths(4) fit(2,3), of bi] C(3)] cut
    unfolding simr_def M(8) by simp
  have keep: "length ?keep \<le> ?m" using wb_kept_children_le[of ?U ?ks] unfolding M(8) .
  have nfit: "length ?keep < max_snat LENGTH('l)" by (rule le_less_trans[OF keep widths(2)])
  have rc: "?m + 1 \<le> ttime ?ri" by (simp add: rmany_def)
  have fc: "2 * length ?keep + 1 \<le> ttime ?ri * 3" using keep rc by linarith
  have bound: "(2 * length ?keep + 1) *m Kbcfree \<le> ttime ?ri *m Kbiexec0"
  proof -
    have "(2 * length ?keep + 1) *m Kbcfree \<le> (ttime ?ri * 3) *m Kbcfree"
      by (rule costmult_mono_left[OF fc])
    also have "\<dots> = ttime ?ri *m (3 *m Kbcfree)" by (rule costmult_assoc[symmetric])
    also have "\<dots> \<le> ttime ?ri *m Kbiexec0" by (rule costmult_mono_right[OF C(4)])
    finally show ?thesis .
  qed
  have F: "wb_free_children TYPE('l) (length ?keep) (cp_children_of ?keep) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost (ttime ?ri *m Kbiexec0)))"
    by (rule spec_weaken[OF wb_free_children_full[OF refl nfit] bound])
  have Tail: "(case v of (nc,ks,mb,ix,ok,l) \<Rightarrow> doN {
    wb_free_children TYPE('l) nc ks;
    RETURN (cp_children_of srcs,wbout_rows outs,(length ?U,?U),(ok,l,mb,ix,?ms,?ls)) })
    \<le> SPECT (emb (\<lambda>r. wbi_mid_rel srcs outs r (tval ?ti)) (lift_acost ((ttime ?ri + 0) *m Kbiexec0)))"
    if EV: "?E v" for v
  proof -
    obtain nc ks mb ix ok l where v: "v = (nc,ks,mb,ix,ok,l)" by (cases v) (auto split: prod.splits)
    have inv: "nc = length ?keep" "ks = cp_children_of ?keep"
      "(mround_result (ok,l),mb,ix) = tval ?ru"
      using EV unfolding v wex_combined_result_def prod.case fst_conv snd_conv by simp_all
    show ?thesis unfolding v prod.case inv(1,2)
      apply (rule spec_bindK[OF F])
      apply (rule spec_retK[where n=0])
      using inv(3) unfolding wbi_mid_rel_def prod.case I(1)
      by (simp add: prod_eq_iff)
  qed
  have G: "wbi_exec TYPE('l) ?gr Ps ?np ?m ?no bi (cp_children_of srcs,wbout_rows outs) ?W
    \<le> SPECT (emb (\<lambda>r. wbi_mid_rel srcs outs r (tval ?ti))
      (lift_acost ((ttime ?tp + (ttime ?ri + (ttime ?ru + (ttime ?ri + 0)))) *m Kbiexec0)))"
    unfolding wbi_exec_def prod.case
    apply (rule spec_bindK[OF U], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF R], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bindK[OF B])
    by (rule Tail)
  have ar: "a + (b + (c + (b + 0))) \<le> (a + (b + (c + 0))) * 2" for a b c :: nat by presburger
  show ?thesis unfolding simr_def Kbiexec_def costmult_assoc I(2)
    by (rule spec_weaken[OF G costmult_mono_left[OF ar]])
qed

lemmas wbi_exec_llvm =
  llvm_costed_refinement[OF wbi_exec_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wbi_exec_simr[unfolded simr_def]]

end

subsection \<open>Band Router Spec\<close>

lemma wb_router_projections:
  "(a,b,c) = x \<Longrightarrow> a = fst x \<and> b = fst (snd x) \<and> c = snd (snd x)"
proof -
  assume e: "(a,b,c) = x"
  show ?thesis unfolding e[symmetric] by simp
qed

context band_word_ram
begin

theorem wb_router_simr:
  assumes srcs: "\<forall>z\<in>set srcs. good_src z" and U: "good_src (Us,yu)"
    and Ps: "distinct Ps" "set Ps \<subseteq> {..<N}"
    and outs: "\<forall>z\<in>set outs. out_ok Ps srcs Us z"
    and W: "bws_ok (xw,mb,ix,mm,sq)"
    and V: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and budget: "tok B (xw,mb,ix,mm,sq)
           (ttime (router Ps (length srcs) outs bo srcs Us yu (xw,mb,ix,mm,sq)))"
  shows "simr (wb_router_result xw) (3 *m Kbrouter)
    (router Ps (length srcs) outs bo srcs Us yu (xw,mb,ix,mm,sq))
    (wb_router TYPE('l) (st True,to True,eid True,cst) Ps (length Ps) (length srcs) (length outs) bo
       (wbout_rows outs,cp_children_of srcs,cp_child_of (Us,yu)) (mb,ix,wmarked mm,sq))"
proof -
  let ?C = Kbrouter
  let ?W = "(xw,mb,ix,mm,sq)"
  let ?n = "length outs"
  let ?a = "2 * ?n + 1"
  let ?m = "length srcs"
  let ?src = "srcs @ [(Us,yu)]"
  let ?ns = "length ?src"
  let ?tg = "map (bout_target ?m) outs"
  let ?rm = "rmany ?src ?tg mm sq"
  let ?kids = "fst (tval ?rm)"
  let ?rc = "rcomb Ps ?kids bo mb ix"
  let ?x = "router Ps ?m outs bo srcs Us yu ?W"
  let ?out = "wb_kept_children Ps ?kids"
  let ?E = "\<lambda>r. wb_router_result xw r (tval ?x)"
  note M = router_word_inputs[where bo=bo, OF srcs U Ps outs W refl refl refl refl refl refl refl]
  have Bt: "ttime ?x \<le> B" using budget by simp
  have tns: "?ns \<le> ttime ?rm" by (rule M(10))
  have timex: "ttime ?x = ?a + 1 + ttime ?rm + ttime ?rc" by (rule M(9))
  have aB: "?a \<le> B" and nsB: "?ns \<le> B" using timex Bt tns by linarith+
  have B2: "2 \<le> B" using timex Bt by linarith
  have width: "?a < max_snat LENGTH('l)" "?ns < max_snat LENGTH('l)"
     "?n < max_snat LENGTH('l)" "N < max_snat LENGTH('l)" "2 * N + 1 < max_snat LENGTH('l)"
     "2 < max_snat LENGTH('l)"
    using aB nsB B2 V by linarith+
  have cut: "mag cst + 5 * N + 16 * ttime ?rc + 4 \<le> B" using budget timex by linarith
  have D: "wb_combine_sized TYPE('l) (st True,to True,eid True,cst) Ps (length Ps) ?n bo (cp_children_of ?kids) mb ix
     \<le> SPECT (emb (\<lambda>r. wex_combined_result (snd r) = tval ?rc \<and>
         fst r = length ?out \<and> fst (snd r) = cp_children_of ?out) (lift_acost (ttime ?rc *m ?C)))"
  proof -
    have blank: "length mb = N" "\<forall>u<N. \<not> mb ! u" "length ix = N"
      using M(1-3) by simp_all
    note C = Bs.rows.wb_combine_sized_simr[OF Ps M(7) blank width(4) V(2,3), of bo]
    show ?thesis using simr_mono[OF C Kbrouter_parts(3)] cut M(8) unfolding simr_def by simp
  qed
  have G: "wbtgo TYPE('l) ?m ?n (wbout_rows outs) \<le> SPECT
    (emb (\<lambda>r. r = (map fst ?tg,wtarget_rows ?tg)) (lift_acost (?a *m ?C)))"
    using simr_mono[OF wbtgo_simr[OF refl width(3), of ?m] Kbrouter_atoms(1)]
    unfolding simr_def tmap_eq by (simp add: mult_2)


  have A: "wbsource_append TYPE('l) ?m (cp_children_of srcs) (cp_child_of (Us,yu)) \<le> SPECT
    (emb (\<lambda>r. r = (cp_children_of ?src,?ns)) (lift_acost (ttime ?rm *m ?C)))"
  proof -
    have m: "Suc ?m < max_snat LENGTH('l)" using width(2) by simp
    note P = wbsource_append_spec[OF refl m, of "(Us,yu)"]
    have e: "5 * Suc ?m = ?ns * 5" by simp
    have "?ns *m (5 *m Kbsrc) \<le> ttime ?rm *m (5 *m Kbsrc)" by (rule costmult_mono_left[OF tns])
    also have "\<dots> \<le> ttime ?rm *m ?C" by (rule costmult_mono_right[OF Kbrouter_atoms(3)])
    finally have Q: "(5 * Suc ?m) *m Kbsrc \<le> ttime ?rm *m ?C" unfolding e costmult_assoc .
    show ?thesis using spec_weaken[OF P Q] by simp
  qed
  have B: "wmany TYPE('l) ?ns ?n (cp_children_of ?src,map fst ?tg,wtarget_rows ?tg,wmarked mm,sq) \<le> SPECT
    (emb (\<lambda>r. r = (cp_children_of ?src,cp_children_of ?kids,wmarked (fst (snd (tval ?rm))),snd (snd (tval ?rm)))) (lift_acost (ttime ?rm *m ?C)))"
  proof -
    have n: "?n = length ?tg" by simp
    show ?thesis using simr_mono[OF wmany_simr[OF M(5,6,4) refl width(2) n width(1,5,6)] Kbrouter_atoms(4)]
      unfolding simr_def M(3) .
  qed
  have F: "wb_free_children TYPE('l) ?ns (cp_children_of ?src) \<le> SPECT
     (emb (\<lambda>r. r = ()) (lift_acost (ttime ?rm *m ?C)))"
  proof -
    have ns1: "1 \<le> ?ns" by simp
    have c: "2 * ?ns + 1 \<le> 3 * ttime ?rm" using tns ns1 by linarith
    have "(2 * ?ns + 1) *m Kbcfree \<le> (3 * ttime ?rm) *m Kbcfree" by (rule costmult_mono_left[OF c])
    also have "\<dots> \<le> ttime ?rm *m ?C"
      unfolding mult.commute[of 3] costmult_assoc[symmetric] by (rule costmult_mono_right[OF Kbrouter_atoms(5)])
    finally show ?thesis by (rule spec_weaken[OF wb_free_children_full[OF refl width(2)]])
  qed
  have R: "wb_free_children TYPE('l) (length ?out) (cp_children_of ?out) \<le> SPECT
     (emb (\<lambda>r. r = ()) (lift_acost (?a *m ?C)))"
  proof -
    have O: "length ?out \<le> ?n" using wb_kept_children_le[of Ps ?kids] unfolding M(8) .
    have q: "length ?out < max_snat LENGTH('l)" using O width(3) by linarith
    have "(2 * length ?out + 1) *m Kbcfree \<le> ?a *m Kbcfree"
      by (rule costmult_mono_left) (use O in simp)
    also have "\<dots> \<le> ?a *m ?C" by (rule costmult_mono_right[OF Kbrouter_atoms(2)])
    finally show ?thesis by (rule spec_weaken[OF wb_free_children_full[OF refl q]])
  qed
  let ?k = "?a + (ttime ?rm + (ttime ?rm + (ttime ?rm + (ttime ?rc + (?a + 0)))))"
  have Z: "?k \<le> 3 * ttime ?x" unfolding timex by presburger
  have alg: "wb_router TYPE('l) (st True,to True,eid True,cst) Ps (length Ps) ?m ?n bo
      (wbout_rows outs,cp_children_of srcs,cp_child_of (Us,yu)) (mb,ix,wmarked mm,sq) \<le> SPECT (emb ?E (lift_acost (?k *m ?C)))"
    unfolding wb_router_def prod.case
    apply (rule spec_bindK[OF G], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF A], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF B], hypsubst, simp only: prod.case)
    apply (rule spec_bindK[OF F])
    apply (rule spec_bindK[OF D])
    apply (simp only: split_paired_all prod.case fst_conv snd_conv wex_combined_result_def)
    apply clarify
    apply (rule spec_bindK[OF R])
    by (rule spec_retK[where n=0]) (simp add: wb_router_result_def M(11) case_prod_unfold; erule wb_router_projections)
  show ?thesis unfolding simr_def
    using spec_moreK[OF alg Z] by (simp only: costmult_assoc mult.commute)
qed

lemmas wb_router_llvm =
  llvm_costed_refinement[OF wb_router_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
    OF wb_router_simr[unfolded simr_def]]

end

subsection \<open>Band Inner Spec\<close>

definition Kbinner0 :: "(char list, nat) acost" where
  "Kbinner0 = Kbiexec + ((3 *m Kbcfree) + ((3 *m Kbrouter) + cost ''if'' 1))"

lemma Kbinner0_parts:
  "Kbiexec \<le> Kbinner0" "3 *m Kbcfree \<le> Kbinner0"
  "3 *m Kbrouter \<le> Kbinner0" "cost ''if'' 1 \<le> Kbinner0"
  unfolding Kbinner0_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

definition Kbinner :: "(char list, nat) acost" where "Kbinner = 4 *m Kbinner0"

lemma wfR2_Kbinner: "wfR2 Kbinner"
  unfolding Kbinner_def Kbinner0_def Kbiexec_def Kbiexec0_def
  by (simp add: wfR2_costmult wfR2_Kbinprep wfR2_Kwmany wfR2_Kex_combine wfR2_Kbcfree wfR2_Kbrouter)

lemma wbi_release_scale:
  assumes F: "f \<le> SPECT (emb P (lift_acost ((2*n+1) *m Kbcfree)))"
    and n: "n+1 \<le> u"
  shows "f \<le> SPECT (emb P (lift_acost (u *m Kbinner0)))"
proof (rule spec_weaken[OF F])
  have c: "2*n+1 \<le> u*3" using n by linarith
  have "(2*n+1) *m Kbcfree \<le> (u*3) *m Kbcfree" by (rule costmult_mono_left[OF c])
  also have "\<dots> = u *m (3 *m Kbcfree)" by (rule costmult_assoc[symmetric])
  also have "\<dots> \<le> u *m Kbinner0" by (rule costmult_mono_right[OF Kbinner0_parts(2)])
  finally show "(2*n+1) *m Kbcfree \<le> u *m Kbinner0" .
qed

context band_word_ram
begin

lemma wbi_finish_spec:
  assumes state: "wbi_mid_rel srcs outs d (Us,res,mb,ix,mm,sq)"
    and n: "length srcs < max_snat LENGTH('l::len2)" "length outs < max_snat LENGTH('l)"
    and u: "length srcs + 1 \<le> u" "length outs + 1 \<le> u"
    and route: "\<And>yu. res = Return yu \<Longrightarrow>
       simr (wb_router_result xw) (3 *m Kbrouter)
        (router Ps (length srcs) outs bo srcs Us yu (xw,mb,ix,mm,sq))
        (wb_router TYPE('l) (st True,to True,eid True,cst) Ps (length Ps) (length srcs) (length outs) bo
          (wbout_rows outs,cp_children_of srcs,cp_child_of (Us,yu)) (mb,ix,wmarked mm,sq))"
  shows "wbi_finish TYPE('l) (st True,to True,eid True,cst) Ps (length Ps) (length srcs) (length outs) bo d
    \<le> SPECT (emb (\<lambda>r. wb_router_result xw r
      (tval (tinner_finish Ps srcs outs bo xw (Us,res,mb,ix,mm,sq))))
       (lift_acost (((ttime (tinner_finish Ps srcs outs bo xw (Us,res,mb,ix,mm,sq)) + (u+u)) + 1) *m Kbinner0)))"
proof -
  obtain ok l where E:
    "d = (cp_children_of srcs,wbout_rows outs,(length Us,Us),(ok,l,mb,ix,wmarked mm,sq))"
    "res = mround_result (ok,l)"
    using state unfolding wbi_mid_rel_def
    by (cases d) (auto split: prod.splits)
  let ?W = "(xw,mb,ix,mm,sq)"
  let ?x = "tinner_finish Ps srcs outs bo xw (Us,res,mb,ix,mm,sq)"
  let ?P = "\<lambda>r. wb_router_result xw r (tval ?x)"
  let ?rr = "wb_router TYPE('l) (st True,to True,eid True,cst) Ps (length Ps) (length srcs) (length outs) bo
           (wbout_rows outs,cp_children_of srcs,(length Us,Us,l)) (mb,ix,wmarked mm,sq)"
  let ?ff = "doN { wb_free_children TYPE('l) (length srcs) (cp_children_of srcs);
        wbi_free_outer TYPE('l) (length outs) (wbout_rows outs);
        mop_free Us; RETURN (False,l,mb,ix,wmarked mm,sq) }"
  show ?thesis unfolding wbi_finish_def E(1) prod.case
  proof (rule mif_K[OF _ _ Kbinner0_parts(4)])
    assume ok
    then have R: "res = Return l" unfolding E(2) mround_result_def by simp
    have X: "?x = router Ps (length srcs) outs bo srcs Us l ?W"
      unfolding tinner_finish_def prod.case R by simp
    have "?rr \<le> SPECT (emb ?P (lift_acost (ttime ?x *m Kbinner0)))"
      using simr_mono[OF route[OF R] Kbinner0_parts(3)]
      unfolding X simr_def cp_child_of_def prod.case fst_conv snd_conv .
    then show "?rr \<le> SPECT (emb ?P (lift_acost ((ttime ?x + (u+u)) *m Kbinner0)))"
      by (rule spec_weaken) (rule costmult_mono_left, simp)
  next
    assume "\<not> ok"
    then have R: "res = NegCycle" unfolding E(2) mround_result_def by simp
    have X: "?x = tret (NegCycle,?W)" unfolding tinner_finish_def prod.case R by simp
    have S: "wb_free_children TYPE('l) (length srcs) (cp_children_of srcs)
      \<le> SPECT (emb (\<lambda>r. r=()) (lift_acost (u *m Kbinner0)))"
      by (rule wbi_release_scale[OF wb_free_children_full[OF refl n(1)] u(1)])
    have O: "wbi_free_outer TYPE('l) (length outs) (wbout_rows outs)
      \<le> SPECT (emb (\<lambda>r. r=()) (lift_acost (u *m Kbinner0)))"
      by (rule wbi_release_scale[OF wbi_free_outer_spec[OF refl n(2)] u(2)])
    have "?ff \<le> SPECT (emb ?P (lift_acost ((u+(u+0)) *m Kbinner0)))"
      unfolding mop_free_def nres_bind_left_identity
      apply (rule spec_bindK[OF S])
      apply (rule spec_bindK[OF O])
      apply (rule spec_retK[where n=0])
      by (simp add: X wb_router_result_def mround_result_def)
    then show "?ff \<le> SPECT (emb ?P (lift_acost ((ttime ?x + (u+u)) *m Kbinner0)))"
      unfolding X by simp
  qed
qed

theorem wb_inner_simr:
  assumes Ps: "distinct Ps" "set Ps \<subseteq> {..<N}"
    and len: "length rs = length ks"
    and srcs: "srcs = zip (map fst ks) (map ret_of rs)"
    and good: "\<forall>z\<in>set srcs. good_src z \<and> set (fst z) \<subseteq> set Ps"
    and outs: "\<forall>z\<in>set outs. distinct (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
        (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length srcs \<and> set (snd z) \<subseteq> set (fst (srcs ! i)))"
    and W: "bws_ok (xw,mb,ix,mm,sq)"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and budget: "tok B (xw,mb,ix,mm,sq) (ttime (rinner Ps ks bi outs bo rs (xw,mb,ix,mm,sq)))"
  shows "simr (wb_router_result xw) Kbinner (rinner Ps ks bi outs bo rs (xw,mb,ix,mm,sq))
    (wb_inner TYPE('l) (st True,to True,eid True,cst) Ps (length Ps) (length srcs) (length outs) bi bo
      (cp_children_of srcs,wbout_rows outs) (mb,ix,wmarked mm,sq))"
proof -
  let ?W = "(xw,mb,ix,mm,sq)"
  let ?bW = "(xw,replicate N False,replicate N 0,replicate N [],sq)"
  let ?ti = "tinner_exec Ps srcs outs bi sq"
  let ?x = "tinner_finish Ps srcs outs bo xw (tval ?ti)"
  let ?a = "rinner Ps ks bi outs bo rs ?W"
  let ?u = "ttime ?ti"
  let ?U = "bin_U Ps outs"
  let ?C = "tval (bin_C Ps srcs outs bi sq)"
  let ?R = "tval (bin_R srcs outs sq)"
  let ?rs = "fst ?C"
  let ?mb = "fst (snd ?C)"
  let ?ix = "snd (snd ?C)"
  let ?mm = "fst (snd ?R)"
  let ?sq = "snd (snd ?R)"
  let ?W1 = "(xw,?mb,?ix,?mm,?sq)"
  let ?P = "\<lambda>r. wb_router_result xw r (tval ?a)"
  let ?Q = "\<lambda>r. wbi_mid_rel srcs outs r (tval ?ti)"
  let ?gr = "(st True,to True,eid True,cst)"
  let ?m = "length srcs"
  let ?no = "length outs"
  let ?np = "length Ps"
  have w: "band_ram.rws_ok N r k w xw" "mb = replicate N False" "ix = replicate N 0"
    "mm = replicate N []" "length sq = N" using W by (simp_all add: bws_ok_def)
  have Bl: "?W = ?bW" by (simp only: w(2,3,4))
  note M = inner_word_inputs[OF Ps good outs w(5)]
  have O: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}" using M(3) by blast
  have I: "tval ?ti = (?U,?rs,?mb,?ix,?mm,?sq)"
    by (rule tinner_exec_parts(1)[OF Ps(2) M(2) O])
  note A = rinner_exec_parts[OF len srcs Bl, where Ps=Ps and bi=bi and bo=bo and outs=outs]
  note T = tinner_exec_counts[OF Ps(2) M(2) O, where bi=bi and sq=sq]
  have time: "ttime ?a = (2 * length ks + 1) + (?u + ttime ?x)" by (rule A(2))
  have clock: "?u \<le> B" using budget time by linarith
  have n: "?m < max_snat LENGTH('l)" "?no < max_snat LENGTH('l)"
    using fit(3) T(1,2) clock by linarith+
  have pt: "tok B ?bW ?u" using budget time unfolding Bl by linarith
  have W1: "bws_ok ?W1" using w(1) M(9,10) M(11,12)[where bi=bi]
    by (simp add: bws_ok_def)
  have G: "\<forall>z\<in>set srcs. good_src z" using good by blast
  have route: "simr (wb_router_result xw) (3 *m Kbrouter)
    (router Ps ?m outs bo srcs ?U yu ?W1)
    (wb_router TYPE('l) ?gr Ps ?np ?m ?no bo
       (wbout_rows outs,cp_children_of srcs,cp_child_of (?U,yu)) (?mb,?ix,wmarked ?mm,?sq))"
    if Y: "?rs = Return yu" for yu
  proof -
    have R: "?x = router Ps ?m outs bo srcs ?U yu ?W1"
      unfolding I tinner_finish_def prod.case Y by simp
    have "bep ?W1 = bep ?W" by simp
    then have rt: "tok B ?W1 (ttime (router Ps ?m outs bo srcs ?U yu ?W1))"
      unfolding R[symmetric] using budget time by linarith
    show ?thesis by (rule wb_router_simr[OF G M(13)[OF Y] Ps M(14) W1 fit rt])
  qed
  have finish: "wbi_finish TYPE('l) ?gr Ps ?np ?m ?no bo v \<le> SPECT (emb ?P
     (lift_acost (((ttime ?x + (?u+?u)) +1) *m Kbinner0)))"
    if q: "?Q v" for v
    using wbi_finish_spec[OF q[unfolded I] n T(1,2) route]
    unfolding A(1) I .
  have prefix: "wbi_exec TYPE('l) ?gr Ps ?np ?m ?no bi (cp_children_of srcs,wbout_rows outs)
       (mb,ix,wmarked mm,sq) \<le> SPECT (emb ?Q (lift_acost (?u *m Kbinner0)))"
    using simr_mono[OF wbi_exec_simr[OF Ps good outs w(5) fit pt] Kbinner0_parts(1)]
    unfolding simr_def w(2,3,4) .
  have all: "wb_inner TYPE('l) ?gr Ps ?np ?m ?no bi bo (cp_children_of srcs,wbout_rows outs)
    (mb,ix,wmarked mm,sq) \<le> SPECT (emb ?P (lift_acost ((?u + ((ttime ?x + (?u+?u)) +1)) *m Kbinner0)))"
    unfolding wb_inner_def by (rule spec_bindK[OF prefix finish])
  have ar: "?u + ((ttime ?x + (?u+?u)) +1) \<le> ttime ?a * 4"
    unfolding time by presburger
  show ?thesis unfolding simr_def Kbinner_def costmult_assoc
    by (rule spec_weaken[OF all costmult_mono_left[OF ar]])
qed

lemmas wb_inner_llvm =
  llvm_costed_refinement[OF wb_inner_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wb_inner_simr[unfolded simr_def]]

end

subsection \<open>Calling the inner merge from the successful child solver\<close>

context band_word_ram
begin

theorem wb_inner_call_simr:
  assumes Ps: "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
    and outs: "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
        (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    and rs: "length rs = length ks"
      "\<forall>i<length ks. \<exists>ys. rs ! i = Return ys \<and>
        valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    and srcs: "srcs = zip (map fst ks) (map ret_of rs)"
    and W: "bws_ok (xw,mb,ix,mm,sq)"
    and fit: "2 * N \<le> B" "length (to True) \<le> B" "2 * B + 1 < max_snat LENGTH('l::len2)"
    and budget: "tok B (xw,mb,ix,mm,sq) (ttime (rinner Ps ks bi outs bo rs (xw,mb,ix,mm,sq)))"
  shows "simr (wb_router_result xw) Kbinner (rinner Ps ks bi outs bo rs (xw,mb,ix,mm,sq))
    (wb_inner TYPE('l) (st True,to True,eid True,cst) Ps (length Ps) (length ks) (length outs) bi bo
      (cp_children_of srcs,wbout_rows outs) (mb,ix,wmarked mm,sq))"
proof -
  have d: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have L: "length srcs = length ks" using rs(1) unfolding srcs by simp
  have Z: "srcs ! i = (fst (ks ! i), ret_of (rs ! i))" if "i < length ks" for i
    using that rs(1) unfolding srcs by simp
  have G: "\<forall>z\<in>set srcs. good_src z \<and> set (fst z) \<subseteq> set Ps"
  proof
    fix z assume "z \<in> set srcs"
    then obtain i where i: "i < length ks" "z = srcs ! i"
      unfolding in_set_conv_nth L by blast
    have P: "set (fst (ks ! i)) \<subseteq> set Ps" using ks nth_mem[OF i(1)] by blast
    have N: "set (fst (ks ! i)) \<subseteq> {..<N}" by (rule subset_trans[OF P Ps(2)])
    obtain ys where y: "rs ! i = Return ys" "valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
      using rs(2) i(1) by blast
    show "good_src z \<and> set (fst z) \<subseteq> set Ps"
      using valid_src[OF y(2) N] P unfolding i(2) Z[OF i(1)] y(1) by simp
  qed
  have O: "\<forall>z\<in>set outs. distinct (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
    (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length srcs \<and> set (snd z) \<subseteq> set (fst (srcs ! i)))"
  proof
    fix z assume z: "z \<in> set outs"
    then have A: "sorted_wrt (<) (snd z)" "set (snd z) \<subseteq> set Ps"
      "(case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
      using outs by blast+
    then show "distinct (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length srcs \<and> set (snd z) \<subseteq> set (fst (srcs ! i)))"
      by (cases "fst z") (auto simp: L Z strict_sorted_iff)
  qed
  show ?thesis using wb_inner_simr[OF d Ps(2) rs(1) srcs G O W fit budget] unfolding L .
qed

lemmas wb_inner_call_llvm =
  llvm_costed_refinement[OF wb_inner_impl.refine[to_hnr, unfolded APP_def PR_CONST_def]
    wb_inner_call_simr[unfolded simr_def]]

end

subsection \<open>Solving the children of a Band node\<close>

text \<open>The callback consumes the child's vertex array, then returns the
  same vertices together with their labels and the workspace. A successful row is moved to the result
  table, without copying the vertex array. After the first negative-cycle
  result, no more callbacks run. The remaining child arrays and any
  already completed results are reclaimed.\<close>

type_synonym wbsolve_kid_rows = "(nat \<times> nat list \<times> nat) option list"
type_synonym 'w wbsolve_callback = "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'w
    \<Rightarrow> (nat list \<times> bool \<times> int list \<times> 'w, ecost) nrest"
type_synonym 'w wbsolve_kid_state = "bool \<times> nat \<times> wbsolve_kid_rows \<times> cp_children \<times> 'w"

abbreviation "wbsolve_rows ks \<equiv> map (\<lambda>z. Some (length (fst z), fst z, snd z)) ks"
abbreviation "wbsolve_rows_assn TY \<equiv> eoarray_assn (snat_assn' TY \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a snat_assn' TY)"
abbreviation "wbsolve_state_assn TY A \<equiv> bool1_assn \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a
   wbsolve_rows_assn TY \<times>\<^sub>a cpcs_assn TY \<times>\<^sub>a A"
abbreviation "wbsolve_out_assn TY A \<equiv> bool1_assn \<times>\<^sub>a cpcs_assn TY \<times>\<^sub>a A"

definition wbsolve_kid_step :: "'l::len2 itself \<Rightarrow> 'w wbsolve_callback \<Rightarrow> nat \<Rightarrow> 'w wbsolve_kid_state
    \<Rightarrow> ('w wbsolve_kid_state, ecost) nrest" where
  "wbsolve_kid_step TY H i s = (case s of (active, fail_idx, todo, out, W) \<Rightarrow> doN {
    (ent, todo) \<leftarrow> mop_oarray_extract todo i;
    (case ent of (n, vs, e) \<Rightarrow> MIf active
       (doN { (vs', ok, ls, W) \<leftarrow> H vs n e W;
              MIf ok
                (doN { out \<leftarrow> mop_oarray_upd out i (n, vs', ls);
                       RETURN (True, fail_idx, todo, out, W) })
                (doN { mop_free ls; mop_free vs'; RETURN (False, i, todo, out, W) }) })
       (doN { mop_free vs; RETURN (False, fail_idx, todo, out, W) })) })"

definition wbsolve_kids :: "'l::len2 itself \<Rightarrow> 'w wbsolve_callback \<Rightarrow> nat \<Rightarrow> wbsolve_kid_rows \<Rightarrow> 'w
    \<Rightarrow> (bool \<times> cp_children \<times> 'w, ecost) nrest" where
  "wbsolve_kids TY H n todo W = doN {
     out \<leftarrow> mop_oarray_new n;
     (ok, fail_idx, todo, out, W) \<leftarrow> wfor TY 0 n (wbsolve_kid_step TY H) (True, 0, todo, out, W);
     mop_oarray_free todo;
     MIf ok (RETURN (True, out, W))
       (doN { wb_free_children TY fail_idx out;
              empty \<leftarrow> mop_oarray_new 0;
              RETURN (False, empty, W) }) }"

definition Kbsolve :: "(char list, nat) acost" where
  "Kbsolve = Kbcfree + (cost'_narray_new 1 + (cost ''if'' 1 + (mop_array_upd_cost + mop_array_nth_cost)))"

lemma Kbsolve_parts:
  "Kbcfree \<le> Kbsolve" "cost'_narray_new 1 \<le> Kbsolve" "cost ''if'' 1 \<le> Kbsolve"
  "mop_array_upd_cost \<le> Kbsolve" "mop_array_nth_cost \<le> Kbsolve"
  unfolding Kbsolve_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma Kbsolve_loop_parts: "for_it_cost \<le> Kbsolve" "for_exit_cost \<le> Kbsolve"
  by (rule acost_le_trans_nat[OF Kbcfree_parts(2) Kbsolve_parts(1)],
      rule acost_le_trans_nat[OF Kbcfree_parts(3) Kbsolve_parts(1)])

lemma wfR2_Kbsolve: "wfR2 Kbsolve"
  unfolding Kbsolve_def by (simp add: wfR2_Kbcfree)

lemma wb_free_children_padded:
  assumes n: "n < max_snat LENGTH('l::len2)" and P: "length xs = n"
  shows "wb_free_children TYPE('l) n (cp_children_of xs @ replicate p None) \<le> SPECT
     (emb (\<lambda>r. r = ()) (lift_acost ((2 * n + 1) *m Kbcfree)))"
proof -
  let ?cs = "cp_children_of xs @ replicate p None"
  let ?I = "\<lambda>i r. r = (replicate i None @ drop i ?cs, 0::nat)"
  have A: "wfor TYPE('l) 0 n (wb_free_child TYPE('l)) (?cs,0) \<le> SPECT
       (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 2) [0..<n]) + 1) *m Kbcfree)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>_. 1 *m Kbcfree"])
    show "?I 0 (?cs,0)" by simp
    show "wfR2 (1 *m Kbcfree)" by (rule wfR2_costmult[OF wfR2_Kbcfree])
    have P: "(1 *m Kbcfree) + for_it_cost \<le> (1 *m Kbcfree) + (1 *m Kbcfree)"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one Kbcfree_parts(2))
    have D: "(1 + 1::nat) = 2" by simp
    have E: "(1 *m Kbcfree) + (1 *m Kbcfree) = 2 *m Kbcfree"
      using costmult_add_left[of 1 1 Kbcfree] unfolding D by (rule sym)
    show "1 *m Kbcfree + for_it_cost \<le> 2 *m Kbcfree" using P unfolding E .
    show "for_exit_cost \<le> Kbcfree" by (rule Kbcfree_parts(3))
  next
    fix i r assume i: "0 \<le> i" "i < n" and R: "?I i r"
    have j: "i < length ?cs" using i(2) P by simp
    note O = rnone_step[OF j]
    have I: "i < length (replicate i None @ drop i ?cs)"
      "(replicate i None @ drop i ?cs) ! i \<noteq> None" using O(1,2) j i(2) P by (simp_all add: nth_append)
    show "wb_free_child TYPE('l) i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (1 *m Kbcfree)))"
      using wb_free_child_spec[OF I, of 0] unfolding R O(3) .
  qed
  have E: "replicate n None @ drop n ?cs = replicate (n+p) (None :: cp_child option)"
    using P by (simp add: replicate_add)
  have W: "wfor TYPE('l) 0 n (wb_free_child TYPE('l)) (?cs,0) \<le> SPECT
       (emb (?I n) (lift_acost ((2*n+1) *m Kbcfree)))"
    using A by (simp add: sum_list_triv mult.commute)
  have F: "mop_oarray_free (replicate (n+p) (None :: cp_child option)) \<le> SPECT
    (emb (\<lambda>r. r = ()) (lift_acost (0 *m Kbcfree)))"
    by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  show ?thesis unfolding wb_free_children_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF W], hypsubst, simp only: prod.case E)
     apply (rule F)
    by simp
qed


lemma wbsolve_kid_inactive:
  assumes i: "i < length todo" "todo ! i = Some (n,vs,e)"
    and K: "Kbsolve \<le> C"
  shows "wbsolve_kid_step TYPE('l::len2) H i (False,k,todo,out,W) \<le> SPECT
    (emb (\<lambda>r. r = (False,k,todo[i := None],out,W)) (lift_acost ((a + 4) *m C)))"
proof -
  note K' = acost_le_trans_nat[OF Kbsolve_parts(3) K] acost_le_trans_nat[OF Kbsolve_parts(5) K]
  let ?Q = "\<lambda>r. r = (False,k,todo[i := None],out,W)"
  let ?E = "bindT (H vs n e W) (\<lambda>(vs',ok,ls,W').
       MIf ok (doN { out' \<leftarrow> mop_oarray_upd out i (n,vs',ls); RETURN (True,k,todo[i := None],out',W') })
         (doN { mop_free ls; mop_free vs'; RETURN (False,i,todo[i := None],out,W') }))"
  let ?F = "doN { mop_free vs; RETURN (False,k,todo[i := None],out,W) }"
  have X: "mop_oarray_extract todo i \<le> SPECT
     (emb (\<lambda>r. r = ((n,vs,e),todo[i := None])) (lift_acost (1 *m C)))"
    using extract_K[OF i(1) _ K'(2)] by (simp only: i(2) option.distinct option.sel simp_thms)
  have M: "MIf False ?E ?F \<le> SPECT (emb ?Q (lift_acost ((0+1) *m C)))"
    by (rule mif_K[OF _ _ K'(1)], simp) (simp only: mop_free_def nres_bind_left_identity; rule spec_retK, rule refl)
  show ?thesis unfolding wbsolve_kid_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case)
     apply (rule M)
    by simp
qed

definition wbsolve_after :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> wbsolve_kid_rows
    \<Rightarrow> cp_children \<Rightarrow> mresult \<Rightarrow> 'w \<Rightarrow> 'w wbsolve_kid_state" where
  "wbsolve_after i k n vs todo out a W = (case a of
      Return ls \<Rightarrow> (True, k, todo[i := None], out[i := Some (n,vs,ls)], W)
    | NegCycle \<Rightarrow> (False, i, todo[i := None], out, W))"

lemma wbsolve_kid_active:
  assumes i: "i < length todo" "todo ! i = Some (n,vs,e)"
    and out: "i < length out" "out ! i = None"
    and K: "Kbsolve \<le> C"
    and H: "H vs n e W \<le> SPECT
        (emb (\<lambda>(vs',ok,ls,W'). vs' = vs \<and> mround_result (ok,ls) = a \<and> P W') (lift_acost (t *m C)))"
  shows "wbsolve_kid_step TYPE('l::len2) H i (True,k,todo,out,W) \<le> SPECT
    (emb (\<lambda>r. \<exists>W'. P W' \<and> r = wbsolve_after i k n vs todo out a W')
      (lift_acost ((t + 4) *m C)))"
proof -
  note K' = acost_le_trans_nat[OF Kbsolve_parts(3) K] acost_le_trans_nat[OF Kbsolve_parts(4) K]
    acost_le_trans_nat[OF Kbsolve_parts(5) K]
  let ?Q = "\<lambda>r. \<exists>W'. P W' \<and> r = wbsolve_after i k n vs todo out a W'"
  let ?L = "\<lambda>vs' ls W'. doN { out' \<leftarrow> mop_oarray_upd out i (n,vs',ls);
                       RETURN (True,k,todo[i := None],out',W') }"
  let ?F = "\<lambda>vs' ls W'. doN { mop_free ls; mop_free vs'; RETURN (False,i,todo[i := None],out,W') }"
  let ?E = "bindT (H vs n e W) (\<lambda>(vs',ok,ls,W'). MIf ok (?L vs' ls W') (?F vs' ls W'))"
  let ?S = "doN { mop_free vs; RETURN (False,k,todo[i := None],out,W) }"
  have X: "mop_oarray_extract todo i \<le> SPECT
     (emb (\<lambda>r. r = ((n,vs,e),todo[i := None])) (lift_acost (1 *m C)))"
    using extract_K[OF i(1) _ K'(3)] by (simp only: i(2) option.distinct option.sel simp_thms)
  have M: "MIf ok (?L vs ls W') (?F vs ls W') \<le> SPECT (emb ?Q (lift_acost ((1+1) *m C)))"
    if R: "mround_result (ok,ls) = a" and P: "P W'" for ok ls W'
  proof (rule mif_K[OF _ _ K'(1)])
    assume O: ok
    have A: "a = Return ls" using R O by (simp add: mround_result_def)
    have U: "mop_oarray_upd out i (n,vs,ls) \<le> SPECT
        (emb (\<lambda>x. x = out[i := Some (n,vs,ls)]) (lift_acost (1 *m C)))"
      by (rule upd_K[OF out K'(2)])
    show "?L vs ls W' \<le> SPECT (emb ?Q (lift_acost (1 *m C)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF U], hypsubst)
       apply (rule spec_retK[where n=0])
       apply (intro exI[where x="W'"])
      using A P by (simp_all add: wbsolve_after_def)
  next
    assume "\<not> ok"
    then have A: "a = NegCycle" using R by (simp add: mround_result_def)
    show "?F vs ls W' \<le> SPECT (emb ?Q (lift_acost (1 *m C)))"
      unfolding mop_free_def nres_bind_left_identity
      by (rule spec_retK, intro exI[where x="W'"]) (simp add: A P wbsolve_after_def)
  qed
  have B: "?E \<le> SPECT (emb ?Q (lift_acost ((t+(1+1)) *m C)))"
  proof (rule spec_bindK[OF H])
    fix r assume R: "(case r of (vs',ok,ls,W') \<Rightarrow> vs' = vs \<and> mround_result (ok,ls) = a \<and> P W')"
    obtain vs' ok ls W' where A: "r = (vs',ok,ls,W')" by (cases r) auto
    have V: "vs' = vs" using R unfolding A prod.case by simp
    show "(case r of (vs',ok,ls,W') \<Rightarrow> MIf ok (?L vs' ls W') (?F vs' ls W')) \<le>
       SPECT (emb ?Q (lift_acost ((1+1) *m C)))"
      unfolding A prod.case V by (rule M) (use R in \<open>simp_all add: A\<close>)
  qed
  have D: "MIf True ?E ?S \<le> SPECT (emb ?Q (lift_acost (((t+(1+1))+1) *m C)))"
    by (rule mif_K[OF _ _ K'(1)]) (simp_all only: simp_thms B)
  show ?thesis unfolding wbsolve_kid_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst)
     apply (simp only: prod.case)
     apply (rule D)
    by presburger
qed

lemma wbsolve_zip_snoc:
  "length xs = length ys \<Longrightarrow> zip (xs @ [x]) (ys @ [y]) = zip xs ys @ [(x,y)]"
  by (induction xs arbitrary: ys) (case_tac ys; simp_all)+
context band_word_ram
begin

lemma rsolve_kids_snoc:
  shows "tval (rsolve_kids solve (ks @ [z]) W) =
    (fst (tval (rsolve_kids solve ks W)) @ [fst (tval (solve (fst z) (snd z) (snd (tval (rsolve_kids solve ks W)))))],
     snd (tval (solve (fst z) (snd z) (snd (tval (rsolve_kids solve ks W))))))"
    "ttime (rsolve_kids solve (ks @ [z]) W) = ttime (rsolve_kids solve ks W)
      + ttime (solve (fst z) (snd z) (snd (tval (rsolve_kids solve ks W)))) + 1"
  by (induction ks arbitrary: W) (simp_all add: add_ac)

abbreviation "wbsk_run solve ks W i \<equiv> rsolve_kids solve (take i ks) W"
abbreviation "wbsk_value solve ks W i \<equiv> tval (wbsk_run solve ks W i)"
abbreviation "wbsk_call solve ks W i \<equiv> solve (fst (ks ! i)) (snd (ks ! i)) (snd (wbsk_value solve ks W i))"

definition wbsk_children :: "(nat list \<times> nat) list \<Rightarrow> mresult list \<Rightarrow> (nat list \<times> int list) list" where
  "wbsk_children ks rs = zip (map fst ks) (map ret_of rs)"

lemma wbsk_value_suc:
  "i < length ks \<Longrightarrow>
    wbsk_value solve ks W (Suc i) =
      (fst (wbsk_value solve ks W i) @ [fst (tval (wbsk_call solve ks W i))],
       snd (tval (wbsk_call solve ks W i)))"
  by (simp only: take_Suc_conv_app_nth rsolve_kids_snoc)

lemma wbsk_children_length [simp]:
  "length (wbsk_children (take i ks) (fst (wbsk_value solve ks W i))) = length (take i ks)"
  by (simp add: wbsk_children_def rsolve_kids_len)

lemma wbsk_children_snoc:
  assumes i: "i < length ks"
  shows "wbsk_children (take (Suc i) ks) (fst (wbsk_value solve ks W (Suc i))) =
     wbsk_children (take i ks) (fst (wbsk_value solve ks W i)) @
       [(fst (ks ! i), ret_of (fst (tval (wbsk_call solve ks W i))))]"
  apply (simp only: wbsk_value_suc[OF i] fst_conv)
  unfolding take_Suc_conv_app_nth[OF i] wbsk_children_def
  by (simp only: map_append list.map, rule wbsolve_zip_snoc) (simp add: rsolve_kids_len)

lemma wbsk_time_prefix:
  assumes "i \<le> length ks"
  shows "sum_list (map (\<lambda>j. ttime (wbsk_call solve ks W j) + 5) [0..<i]) = ttime (wbsk_run solve ks W i) + 4*i"
  using assms
proof (induction i)
  case 0 then show ?case by simp
next
  case (Suc i)
  have i: "i < length ks" using Suc.prems by simp
  have A: "ttime (wbsk_run solve ks W (Suc i)) =
      ttime (wbsk_run solve ks W i) + ttime (wbsk_call solve ks W i) + 1"
    unfolding take_Suc_conv_app_nth[OF i] by (rule rsolve_kids_snoc(2))
  show ?case using Suc.IH[OF less_imp_le[OF i]] A by (simp add: algebra_simps)
qed

lemma wbsk_time_length:
  "length ks \<le> ttime (rsolve_kids solve ks W)"
proof (induction ks arbitrary: W)
  case Nil then show ?case by simp
next
  case (Cons z zs)
  note I = Cons.IH[of "snd (tval (solve (fst z) (snd z) W))"]
  show ?case using add_le_mono[OF zero_le I, of "ttime (solve (fst z) (snd z) W)"] by simp
qed

lemma wbsk_value_append:
  "fst (tval (rsolve_kids solve (xs @ ys) W)) =
     fst (tval (rsolve_kids solve xs W)) @ fst (tval (rsolve_kids solve ys (snd (tval (rsolve_kids solve xs W)))))"
  by (induction xs arbitrary: W) simp_all

lemma wbsk_has_failure:
  assumes "NegCycle \<in> set (fst (wbsk_value solve ks W n))"
  shows "NegCycle \<in> set (fst (tval (rsolve_kids solve ks W)))"
proof -
  have "NegCycle \<in> set (fst (tval (rsolve_kids solve (take n ks @ drop n ks) W)))"
    using assms by (simp only: wbsk_value_append set_append Un_iff) blast
  then show ?thesis unfolding append_take_drop_id .
qed

definition wbsk_inv :: "(bws \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    (nat list \<Rightarrow> nat \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick) \<Rightarrow>
    (nat list \<times> nat) list \<Rightarrow> bws \<Rightarrow> nat \<Rightarrow> 'w wbsolve_kid_state \<Rightarrow> bool" where
  "wbsk_inv R solve ks W i s \<longleftrightarrow> (case s of (ok, fail_idx, todo, out, wm) \<Rightarrow>
    let q = (if ok then i else fail_idx);
        r0 = wbsk_value solve ks W q;
        r1 = wbsk_value solve ks W (if ok then i else Suc q)
    in todo = replicate i None @ drop i (wbsolve_rows ks) \<and>
       (\<not> ok \<longrightarrow> q < i \<and> NegCycle \<in> set (fst r1)) \<and>
       NegCycle \<notin> set (fst r0) \<and>
       out = cp_children_of (wbsk_children (take q ks) (fst r0)) @ replicate (length ks - q) None \<and>
       R (snd r1) wm)"

abbreviation "wbsk_correct R solve H C ks \<equiv> \<forall>z\<in>set ks. \<forall>W wm. R W wm \<longrightarrow>
       H (fst z) (length (fst z)) (snd z) wm \<le> SPECT
         (emb (\<lambda>(vs',ok,ls,w'). vs' = fst z \<and> mround_result (ok,ls) = fst (tval (solve (fst z) (snd z) W))
              \<and> R (snd (tval (solve (fst z) (snd z) W))) w')
           (lift_acost (ttime (solve (fst z) (snd z) W) *m C)))"

lemma wbsk_step_spec:
  assumes i: "i < length ks" and C: "Kbsolve \<le> C"
    and R: "wbsk_inv R solve ks W i s" and H: "wbsk_correct R solve H C ks"
  shows "wbsolve_kid_step TYPE('l::len2) H i s \<le> SPECT
    (emb (wbsk_inv R solve ks W (Suc i)) (lift_acost ((ttime (wbsk_call solve ks W i) + 4) *m C)))"
proof -
  obtain active f todo out wm where S: "s = (active,f,todo,out,wm)" by (cases s) auto
  let ?n = "length ks"
  let ?z = "ks ! i"
  let ?vs = "fst ?z"
  let ?e = "snd ?z"
  let ?entry = "(length ?vs,?vs,?e)"
  let ?P = "wbsk_value solve ks W"
  let ?O = "\<lambda>q. cp_children_of (wbsk_children (take q ks) (fst (?P q))) @ replicate (?n-q) None"
  let ?todo = "\<lambda>j. replicate j None @ drop j (wbsolve_rows ks)"
  let ?call = "wbsk_call solve ks W i"
  let ?a = "fst (tval ?call)"
  let ?C = "(ttime ?call + 4) *m C"
  have D: "todo = ?todo i" using R unfolding S wbsk_inv_def prod.case Let_def by simp
  have il: "i < length (wbsolve_rows ks)" using i by simp
  note T = rnone_step[OF il]
  have I: "i < length todo" "todo ! i = Some ?entry" unfolding D using i T(1,2) by simp_all
  have todo': "todo[i := None] = ?todo (Suc i)" unfolding D by (rule T(3))
  show ?thesis
  proof (cases active)
    case False
    have X: "wbsolve_kid_step TYPE('l) H i (False,f,todo,out,wm) \<le> SPECT
       (emb (\<lambda>r. r = (False,f,todo[i := None],out,wm)) (lift_acost ?C))"
      by (rule wbsolve_kid_inactive[OF I C])
    have Y: "wbsk_inv R solve ks W (Suc i) (False,f,todo[i := None],out,wm)"
      unfolding todo' using R by (simp add: S False wbsk_inv_def Let_def)
    show ?thesis
      apply (simp only: S False)
      by (rule spec_postK[OF X]) (use Y in simp)
  next
    case True
    have O: "out = ?O i" using R unfolding S wbsk_inv_def prod.case Let_def by (simp add: True)
    have NW: "R (snd (?P i)) wm" using R unfolding S wbsk_inv_def prod.case Let_def by (simp add: True)
    have NR: "NegCycle \<notin> set (fst (?P i))"
      using R unfolding S wbsk_inv_def prod.case Let_def by (simp add: True)
    have J: "i < length out" "out ! i = None" using i unfolding O by (simp_all add: nth_append)
    have Call: "H ?vs (length ?vs) ?e wm \<le> SPECT
       (emb (\<lambda>(vs',ok,ls,w'). vs' = ?vs \<and> mround_result (ok,ls) = ?a \<and> R (snd (tval ?call)) w')
         (lift_acost (ttime ?call *m C)))"
      using H nth_mem[OF i] NW by blast
    have X: "wbsolve_kid_step TYPE('l) H i (True,f,todo,out,wm) \<le> SPECT
      (emb (\<lambda>r. \<exists>w'. R (snd (tval ?call)) w' \<and>
            r = wbsolve_after i f (length ?vs) ?vs todo out ?a w') (lift_acost ?C))"
      by (rule wbsolve_kid_active[OF I J C]) (rule Call)
    have Y: "wbsk_inv R solve ks W (Suc i) (wbsolve_after i f (length ?vs) ?vs todo out ?a w')"
      if R': "R (snd (tval ?call)) w'" for w'
    proof -
      have Wnext: "R (snd (?P (Suc i))) w'" using R' by (simp only: wbsk_value_suc[OF i] snd_conv)
      show ?thesis
      proof (cases ?a)
        case NegCycle
        have E: "NegCycle \<in> set (fst (?P (Suc i)))" by (simp add: wbsk_value_suc[OF i] NegCycle)
        show ?thesis using todo' NR O Wnext E
          unfolding NegCycle wbsolve_after_def mresult.case wbsk_inv_def prod.case Let_def by simp
      next
        case (Return ls)
        have E: "NegCycle \<notin> set (fst (?P (Suc i)))"
          using NR by (simp add: wbsk_value_suc[OF i] Return)
        let ?prefix = "cp_children_of (wbsk_children (take i ks) (fst (?P i)))"
        let ?row = "Some (length ?vs,?vs,ls)"
        have L: "length ?prefix = i" using i by simp
        have d: "?n-i = Suc (?n - Suc i)" using i by simp
        have A: "out[i := ?row] = ?prefix @ ?row # replicate (?n - Suc i) None"
          unfolding O d replicate_Suc
          using list_update_length[of ?prefix None "replicate (?n - Suc i) None" ?row] L by simp
        have B: "?O (Suc i) = ?prefix @ ?row # replicate (?n - Suc i) None"
          unfolding wbsk_children_snoc[OF i] Return ret_of.simps
          by (simp add: comp_def cp_child_of_def)
        have U: "out[i := ?row] = ?O (Suc i)" using A B by simp
        show ?thesis using todo' U E Wnext
          unfolding Return wbsolve_after_def mresult.case wbsk_inv_def prod.case Let_def by simp
      qed
    qed
    show ?thesis
      apply (simp only: S True)
      by (rule spec_postK[OF X]) (use Y in blast)
  qed
qed

lemma wbsk_loop_spec:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
    and wf: "wfR2 C" and K: "Kbsolve \<le> C" and R: "R W wm"
    and H: "wbsk_correct R solve H C ks"
  shows "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H) (True, 0, wbsolve_rows ks, replicate n None, wm) \<le>
    SPECT (emb (wbsk_inv R solve ks W n) (lift_acost ((ttime (rsolve_kids solve ks W) + 4*n + 1) *m C)))"
proof -
  let ?I = "wbsk_inv R solve ks W"
  let ?t = "\<lambda>i. ttime (wbsk_call solve ks W i)"
  have E: "for_it_cost \<le> C" "for_exit_cost \<le> C"
    by (rule acost_le_trans_nat[OF Kbsolve_loop_parts(1) K],
        rule acost_le_trans_nat[OF Kbsolve_loop_parts(2) K])
  have L: "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H) (True, 0, wbsolve_rows ks, replicate n None, wm) \<le>
    SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>i. ?t i + 5) [0..<n]) + 1) *m C)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I="?I" and C="\<lambda>i. (?t i + 4) *m C"])
    show "?I 0 (True, 0, wbsolve_rows ks, replicate n None, wm)"
      using R n(1) by (simp add: wbsk_inv_def wbsk_children_def)
    show "wfR2 ((?t i + 4) *m C)" for i by (rule wfR2_costmult[OF wf])
    show "for_exit_cost \<le> C" by (rule E(2))
    show "(?t i + 4) *m C + for_it_cost \<le> (?t i + 5) *m C" for i
    proof -
      have D: "(?t i + 4) *m C + for_it_cost \<le> (?t i + 4) *m C + 1 *m C"
        by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one E(1))
      then show ?thesis unfolding costmult_add_left[symmetric] by (simp add: add_ac)
    qed
  next
    fix i s assume i: "0 \<le> i" "i < n" and I: "?I i s"
    have j: "i < length ks" using i(2) n(1) by simp
    show "wbsolve_kid_step TYPE('l) H i s \<le> SPECT
         (emb (?I (Suc i)) (lift_acost ((?t i + 4) *m C)))"
      by (rule wbsk_step_spec[OF j K I]) (rule H)
  qed
  have price: "sum_list (map (\<lambda>i. ?t i + 5) [0..<n]) =
      ttime (rsolve_kids solve ks W) + 4*n"
    using wbsk_time_prefix[of n ks solve W] unfolding n(1) by simp
  show ?thesis using L unfolding price .
qed

definition wbsk_result :: "(bws \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    (nat list \<Rightarrow> nat \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick) \<Rightarrow>
    (nat list \<times> nat) list \<Rightarrow> bws \<Rightarrow> bool \<times> cp_children \<times> 'w \<Rightarrow> bool" where
  "wbsk_result R solve ks W s \<longleftrightarrow> (case s of (ok, out, wm) \<Rightarrow>
    let a = tval (rsolve_kids solve ks W) in
    if ok then NegCycle \<notin> set (fst a) \<and> out = cp_children_of (wbsk_children ks (fst a))
                  \<and> R (snd a) wm
    else NegCycle \<in> set (fst a) \<and> out = [] \<and>
       (\<exists>j<length ks. NegCycle \<in> set (fst (wbsk_value solve ks W (Suc j)))
             \<and> R (snd (wbsk_value solve ks W (Suc j))) wm))"

lemma wbsk_finish_spec:
  assumes n: "length ks < max_snat LENGTH('l::len2)" and K: "Kbsolve \<le> C"
    and I: "wbsk_inv R solve ks W (length ks) (ok,f,todo,out,wm)"
  shows "(doN { mop_oarray_free todo;
     MIf ok (RETURN (True,out,wm))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) }) })
      \<le> SPECT (emb (wbsk_result R solve ks W) (lift_acost ((2 * length ks + 3) *m C)))"
proof -
  let ?P = "wbsk_result R solve ks W"
  let ?n = "length ks"
  let ?M = "MIf ok (RETURN (True,out,wm))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) })"
  let ?v = "wbsk_value solve ks W"
  have O: "todo = replicate ?n None" using I by (simp add: wbsk_inv_def Let_def)
  have U: "mop_oarray_free todo \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m C)))"
    unfolding O by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  have N: "mop_oarray_new 0 \<le> SPECT (emb (\<lambda>r. r = ([]::cp_children)) (lift_acost (1 *m C)))"
  proof -
    have B: "cost'_narray_new 1 \<le> C" by (rule acost_le_trans_nat[OF Kbsolve_parts(2) K])
    have A: "mop_oarray_new 0 \<le> SPECT
      (emb (\<lambda>r. r = replicate 0 (None::cp_child option)) (lift_acost ((0 + 1) *m C)))"
      by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF B]])
    show ?thesis using A by simp
  qed
  have Q: "?M \<le> SPECT (emb ?P (lift_acost (((2 * ?n + 2) + 1) *m C)))"
  proof (rule mif_K[OF _ _ acost_le_trans_nat[OF Kbsolve_parts(3) K]])
    assume T: ok
    have P: "?P (True,out,wm)" using I T by (simp add: wbsk_inv_def wbsk_result_def Let_def)
    show "RETURN (True,out,wm) \<le> SPECT (emb ?P (lift_acost ((2 * ?n + 2) *m C)))"
      by (rule spec_retK) (rule P)
  next
    assume T: "\<not> ok"
    let ?ks' = "wbsk_children (take f ks) (fst (?v f))"
    have f: "f < ?n" and out: "out = cp_children_of ?ks' @ replicate (?n - f) None"
      and Neg: "NegCycle \<in> set (fst (?v (Suc f)))" and R': "R (snd (?v (Suc f))) wm"
      using I T by (simp_all add: wbsk_inv_def Let_def)
    have Neg': "NegCycle \<in> set (fst (tval (rsolve_kids solve ks W)))" by (rule wbsk_has_failure[OF Neg])
    have ff: "f < max_snat LENGTH('l)" by (rule less_trans[OF f n])
    have L: "length ?ks' = f" using f by simp
    have F: "wb_free_children TYPE('l) f out \<le> SPECT
       (emb (\<lambda>r. r = ()) (lift_acost ((2*f+1) *m C)))"
      unfolding out by (rule spec_weaken[OF wb_free_children_padded[OF ff L]
        costmult_mono_right[OF acost_le_trans_nat[OF Kbsolve_parts(1) K]]])
    have P: "?P (False,[],wm)"
      unfolding wbsk_result_def prod.case Let_def if_False
      by (simp only: prod.case Let_def if_False simp_thms; intro conjI exI[where x=f] Neg' Neg R' f)
    show "doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) }
       \<le> SPECT (emb ?P (lift_acost ((2 * ?n + 2) *m C)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF F])
       apply (rule spec_bindK[OF N], hypsubst)
       apply (rule spec_retK[where n=0], rule P)
      using f by presburger
  qed
  show ?thesis
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF U])
     apply (rule Q)
    by presburger
qed

theorem wbsolve_kids_spec:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
    and wf: "wfR2 C" and K: "Kbsolve \<le> C" and R: "R W wm"
    and H: "wbsk_correct R solve H C ks"
  shows "wbsolve_kids TYPE('l) H n (wbsolve_rows ks) wm \<le> SPECT
    (emb (wbsk_result R solve ks W) (lift_acost ((ttime (rsolve_kids solve ks W) + 7*n + 5) *m C)))"
proof -
  let ?P = "wbsk_result R solve ks W"
  let ?I = "wbsk_inv R solve ks W"
  let ?t = "ttime (rsolve_kids solve ks W)"
  have N: "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n (None::cp_child option))
    (lift_acost ((n+1) *m C)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF acost_le_trans_nat[OF Kbsolve_parts(2) K]]])
  have L: "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H) (True, 0, wbsolve_rows ks, replicate n None, wm) \<le>
    SPECT (emb (?I n) (lift_acost ((?t + 4*n + 1) *m C)))"
    by (rule wbsk_loop_spec[OF n wf K]) (rule R H)+
  have F: "(case s of (ok,f,todo,out,wm) \<Rightarrow> doN { mop_oarray_free todo;
       MIf ok (RETURN (True,out,wm))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) }) })
        \<le> SPECT (emb ?P (lift_acost ((2 * n + 3) *m C)))"
    if IS: "?I n s" for s
  proof -
    obtain ok f todo out w' where S: "s = (ok,f,todo,out,w')" by (cases s) auto
    show ?thesis unfolding S prod.case n(1)
      by (rule wbsk_finish_spec[OF n(2)[unfolded n(1)] K IS[unfolded S n(1)]])
  qed
  show ?thesis unfolding wbsolve_kids_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_bindK[OF L], rule F, assumption)
    by presburger
qed

end

subsection \<open>The LLVM child loop with a supplied recursive call\<close>

context
  fixes H :: "'w wbsolve_callback" and HI
  fixes A :: "'w \<Rightarrow> 'wi::llvm_rep \<Rightarrow> assn"
  assumes H_rule [sepref_fr_rules]:
    "(uncurry3 HI, uncurry3 (PR_CONST H)) \<in>
      (mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a A\<^sup>d \<rightarrow>\<^sub>a
      mnat_assn TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l) \<times>\<^sub>a A"
begin

sepref_register "PR_CONST H" "wbsolve_kid_step TYPE('l::len2) H"

sepref_def wbsolve_kid_step_impl is "uncurry (PR_CONST (wbsolve_kid_step TYPE('l::len2) H))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wbsolve_state_assn TYPE('l) A)\<^sup>d \<rightarrow>\<^sub>a wbsolve_state_assn TYPE('l) A"
  unfolding PR_CONST_def wbsolve_kid_step_def
  apply (subst PR_CONST_def[of H, symmetric])
  by sepref

sepref_def wbsolve_kids_impl is "uncurry2 (PR_CONST (wbsolve_kids TYPE('l::len2) H))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wbsolve_rows_assn TYPE('l))\<^sup>d *\<^sub>a A\<^sup>d \<rightarrow>\<^sub>a wbsolve_out_assn TYPE('l) A"
  unfolding PR_CONST_def wbsolve_kids_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

end

subsection \<open>Flattening growable region rows\<close>

type_synonym wflat_vertices = "nat \<times> nat list"

abbreviation "wflat_vertices_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a array_assn (snat_assn' TY)"

definition wvs_flat_copy :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (wflat_vertices, ecost) nrest" where
  "wvs_flat_copy TY vs = doN {
    n \<leftarrow> mop_dlen vs;
    out \<leftarrow> nmap TY (snat_assn' TY) 0 n (mop_dnth vs);
    RETURN (n,out) }"

definition wvs_flat_take :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (wflat_vertices, ecost) nrest" where
  "wvs_flat_take TY vs = doN { out \<leftarrow> wvs_flat_copy TY vs; vforget vs; RETURN out }"

sepref_register "wvs_flat_copy TYPE('l::len2)" "wvs_flat_take TYPE('l::len2)"

sepref_def wvs_flat_copy_impl is "PR_CONST (wvs_flat_copy TYPE('l::len2))"
  :: "(vs_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wflat_vertices_assn TYPE('l)"
  unfolding PR_CONST_def wvs_flat_copy_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wvs_flat_take_impl is "PR_CONST (wvs_flat_take TYPE('l::len2))"
  :: "(vs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wflat_vertices_assn TYPE('l)"
  unfolding PR_CONST_def wvs_flat_take_def
  by sepref

text \<open>The copy allocates exactly the logical length. The unused capacity of
the growable source is neither read nor carried into the flat assertion.\<close>

definition Kflat_copy :: "(char list, nat) acost" where
  "Kflat_copy = (mop_array_nth_cost + mop_array_upd_cost + for_it_cost) + (cost'_narray_new 1 + for_exit_cost)"

lemma wfR2_Kflat_copy: "wfR2 Kflat_copy"
  unfolding Kflat_copy_def for_it_cost_def for_exit_cost_def by simp

lemma Kflat_copy_loop:
  "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kflat_copy"
  unfolding costmult_one Kflat_copy_def by (rule acost_le_add_right_trans[OF acost_le_refl])

lemma Kflat_copy_alloc:
  "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m Kflat_copy"
proof -
  have D: "for_exit_cost \<le> (n + 1) *m for_exit_cost"
    using costmult_mono_left[of 1 "n+1" for_exit_cost] by (simp add: costmult_one)
  have "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m cost'_narray_new 1 + (n + 1) *m for_exit_cost"
    by (rule acost_add_mono_nat[OF narray_new_K[OF acost_le_refl] D])
  also have "\<dots> = (n + 1) *m (cost'_narray_new 1 + for_exit_cost)"
    by (rule costmult_add_distrib[symmetric])
  also have "\<dots> \<le> (n + 1) *m Kflat_copy"
    unfolding Kflat_copy_def by (rule costmult_mono_right[OF acost_le_add_left])
  finally show ?thesis .
qed

lemma wvs_flat_copy_spec:
  assumes n: "length vs < max_snat LENGTH('l::len2)"
  shows "wvs_flat_copy TYPE('l) vs \<le> SPECT
    (emb (\<lambda>r. r = (length vs,vs)) (lift_acost ((2 * length vs + 1) *m Kflat_copy)))"
proof -
  have M: "sim Kflat_copy (tmap 1 id vs) (nmap TYPE('l) (snat_assn' TYPE('l)) 0 (length vs) (mop_dnth vs))"
  proof (rule tmap_sim[OF refl n, where B=mop_array_nth_cost])
    show "mop_dnth vs i \<le> SPECT (emb (\<lambda>r. r = id (vs ! i)) (lift_acost mop_array_nth_cost))"
      if "i < length vs" for i using Radix_W.dnth_spec[OF that] by (simp only: id_apply)
    show "wfR2 mop_array_nth_cost" by simp
    show "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kflat_copy" by (rule Kflat_copy_loop)
    show "cost'_narray_new (length vs) + for_exit_cost \<le> (length vs + 1) *m Kflat_copy" by (rule Kflat_copy_alloc)
  qed
  have F: "nmap TYPE('l) (snat_assn' TYPE('l)) 0 (length vs) (mop_dnth vs) \<le>
    SPECT (emb (\<lambda>r. r = vs) (lift_acost ((2 * length vs + 1) *m Kflat_copy)))"
    using M unfolding sim_def tmap_eq tick_simps by (simp add: mult_2)
  show ?thesis unfolding wvs_flat_copy_def mop_dlen_bind
    apply (subst add.right_neutral[symmetric, of "(2 * length vs + 1) *m Kflat_copy"])
    apply (rule spec_bind[OF F], hypsubst)
    by (rule ret_spec)
qed

lemma vforget_ret_flat: "vforget xs = RETURNT ()"
  unfolding vforget_def RETURNT_def by (auto simp: emb'_def fun_eq_iff)

definition Kflat_row :: "(char list, nat) acost" where "Kflat_row = 2 *m Kflat_copy"

lemma wfR2_Kflat_row: "wfR2 Kflat_row"
  unfolding Kflat_row_def by (rule wfR2_costmult[OF wfR2_Kflat_copy])

lemma wvs_flat_take_simr:
  assumes n: "length vs < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>r n. r = (n,vs)) Kflat_row (tlen vs) (wvs_flat_take TYPE('l) vs)"
proof -
  have C: "(2 * length vs + 1) *m Kflat_copy \<le> ttime (tlen vs) *m Kflat_row"
    unfolding Kflat_row_def costmult_assoc tlen_eq tick_simps
    by (rule costmult_mono_left) presburger
  note W = spec_weaken[OF wvs_flat_copy_spec[OF n] C]
  show ?thesis unfolding simr_def wvs_flat_take_def vforget_ret_flat nres_bind_left_identity
    using W by simp
qed

lemma wvs_flat_take_spec:
  "length vs < max_snat LENGTH('l::len2) \<Longrightarrow> wvs_flat_take TYPE('l) vs \<le>
    SPECT (emb (\<lambda>r. r = (length vs,vs)) (lift_acost ((length vs + 1) *m Kflat_row)))"
  using wvs_flat_take_simr unfolding simr_def tlen_eq tick_simps by blast

lemmas wvs_flat_take_llvm = llvm_costed_refinement[
  OF wvs_flat_take_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wvs_flat_take_simr[unfolded simr_def]]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wvs_flat_take_simr wvs_flat_take_llvm}) then ()
  else error "The charged growable-to-flat copy depends on an oracle"
\<close>

subsection \<open>Flat tables for the child and outer passes\<close>

type_synonym ('a,'b) wflat_table_state = "nat \<times> 'a option list \<times> 'b option list"

definition wflat_table_step :: "('a \<Rightarrow> ('b, ecost) nrest) \<Rightarrow> nat \<Rightarrow> ('a,'b) wflat_table_state
    \<Rightarrow> (('a,'b) wflat_table_state, ecost) nrest" where
  "wflat_table_step F i s = (case s of (dummy,xs,ys) \<Rightarrow> doN {
    (row,xs) \<leftarrow> mop_oarray_extract xs i;
    flat \<leftarrow> F row;
    ys \<leftarrow> mop_oarray_upd ys i flat;
    RETURN (dummy,xs,ys) })"

definition wflat_table :: "'l::len2 itself \<Rightarrow> ('a \<Rightarrow> ('b, ecost) nrest) \<Rightarrow> nat \<Rightarrow> 'a option list
    \<Rightarrow> (nat \<times> 'b option list, ecost) nrest" where
  "wflat_table TY F n xs = doN {
    ys \<leftarrow> mop_oarray_new n;
    (_,xs,ys) \<leftarrow> wfor TY 0 n (wflat_table_step F) (0,xs,ys);
    mop_oarray_free xs;
    RETURN (n,ys) }"

type_synonym wflat_kid = "nat \<times> nat list \<times> nat"
type_synonym wflat_kid_table = "wflat_kid option list"

abbreviation "wflat_kid_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a array_assn (snat_assn' TY) \<times>\<^sub>a snat_assn' TY"

definition wflat_kid_of :: "(nat list \<times> nat) \<Rightarrow> wflat_kid" where
  "wflat_kid_of row = (length (fst row), fst row, snd row)"

definition wflat_children_row :: "'l::len2 itself \<Rightarrow> (nat list \<times> nat) \<Rightarrow> (wflat_kid,ecost) nrest" where
  "wflat_children_row TY row = (case row of (vs,e) \<Rightarrow> doN {
    (n,flat) \<leftarrow> wvs_flat_take TY vs;
    RETURN (n,flat,e) })"

definition wflat_outer_row :: "'l::len2 itself \<Rightarrow> (nat \<times> nat list) \<Rightarrow> (wbout_entry,ecost) nrest" where
  "wflat_outer_row TY row = (case row of (tag,vs) \<Rightarrow> doN {
    (n,flat) \<leftarrow> wvs_flat_take TY vs;
    RETURN (tag,n,flat) })"

definition wflat_children :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list \<times> nat) option list
    \<Rightarrow> (nat \<times> wflat_kid_table,ecost) nrest" where
  "wflat_children TY n xs = wflat_table TY (wflat_children_row TY) n xs"

definition wflat_outer :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list) option list
    \<Rightarrow> (nat \<times> wbout_table,ecost) nrest" where
  "wflat_outer TY n xs = wflat_table TY (wflat_outer_row TY) n xs"

sepref_register "wflat_children_row TYPE('l::len2)" "wflat_outer_row TYPE('l::len2)"
  "wflat_children TYPE('l::len2)" "wflat_outer TYPE('l::len2)"

sepref_def wflat_children_row_impl is "PR_CONST (wflat_children_row TYPE('l::len2))"
  :: "(vs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wflat_kid_assn TYPE('l)"
  unfolding PR_CONST_def wflat_children_row_def by sepref

sepref_def wflat_outer_row_impl is "PR_CONST (wflat_outer_row TYPE('l::len2))"
  :: "(snat_assn' TYPE('l) \<times>\<^sub>a vs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbout_entry_assn TYPE('l)"
  unfolding PR_CONST_def wflat_outer_row_def by sepref

sepref_def wflat_children_impl is "uncurry (PR_CONST (wflat_children TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (eoarray_assn (vs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wflat_kid_assn TYPE('l))"
  unfolding PR_CONST_def wflat_children_def wflat_table_def wflat_table_step_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wflat_outer_impl is "uncurry (PR_CONST (wflat_outer TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (eoarray_assn (snat_assn' TYPE('l) \<times>\<^sub>a vs_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a wbout_assn TYPE('l)"
  unfolding PR_CONST_def wflat_outer_def wflat_table_def wflat_table_step_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kflat_table :: "(char list, nat) acost" where
  "Kflat_table = Kflat_row + (mop_array_nth_cost + (mop_array_upd_cost + (for_it_cost +
    (for_exit_cost + cost'_narray_new 1))))"

lemma Kflat_table_parts:
  "Kflat_row \<le> Kflat_table" "mop_array_nth_cost \<le> Kflat_table" "mop_array_upd_cost \<le> Kflat_table"
  "for_it_cost \<le> Kflat_table" "for_exit_cost \<le> Kflat_table" "cost'_narray_new 1 \<le> Kflat_table"
  unfolding Kflat_table_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kflat_table: "wfR2 Kflat_table"
  unfolding Kflat_table_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_Kflat_row)

lemma wflat_table_step_spec:
  assumes i: "i < length xs" "xs ! i \<noteq> None" "i < length ys" "ys ! i = None"
    and F: "F (the (xs ! i)) \<le> SPECT (emb (\<lambda>r. r = g) (lift_acost ((d + 1) *m Kflat_row)))"
  shows "wflat_table_step F i (a,xs,ys) \<le> SPECT
    (emb (\<lambda>r. r = (a,xs[i := None],ys[i := Some g])) (lift_acost ((d + 3) *m Kflat_table)))"
proof -
  note K = Kflat_table_parts
  note G = spec_weaken[OF F costmult_mono_right[OF K(1)]]
  show ?thesis unfolding wflat_table_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF extract_K[OF i(1,2) K(2)]], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF G], hypsubst)
     apply (rule spec_bindK[OF upd_K[OF i(3,4) K(3)]], hypsubst)
     apply (rule spec_retK[where n=0])
    by simp_all
qed

definition Kflat_all :: "(char list, nat) acost" where "Kflat_all = 5 *m Kflat_table"

lemma wfR2_Kflat_all: "wfR2 Kflat_all"
  unfolding Kflat_all_def by (rule wfR2_costmult[OF wfR2_Kflat_table])

lemma wflat_table_spec:
  fixes rows :: "'a list" and F :: "'a \<Rightarrow> ('b,ecost) nrest"
  assumes n: "length rows < max_snat LENGTH('l::len2)"
    and F: "\<And>x. x \<in> set rows \<Longrightarrow> F x \<le> SPECT (emb (\<lambda>r. r = g x) (lift_acost ((sz x + 1) *m Kflat_row)))"
  shows "wflat_table TYPE('l) F (length rows) (map Some rows) \<le> SPECT (emb
      (\<lambda>r. r = (length rows,map (Some \<circ> g) rows))
      (lift_acost ((sum_list (map sz rows) + length rows + 1) *m Kflat_all)))"
proof -
  let ?n = "length rows"
  let ?K = Kflat_table
  let ?xs = "map Some rows"
  let ?X = "\<lambda>i. replicate i None @ drop i ?xs"
  let ?Y = "\<lambda>i. map (Some \<circ> g) (take i rows) @ replicate (?n - i) None"
  let ?I = "\<lambda>i s. s = (0::nat,?X i,?Y i)"
  let ?fee = "\<lambda>i. sz (rows ! i) + 4"
  note K = Kflat_table_parts
  have W: "wfor TYPE('l) 0 ?n (wflat_table_step F) (0,?xs,replicate ?n None) \<le>
     SPECT (emb (?I ?n) (lift_acost ((sum_list (map ?fee [0..<?n]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le n, where I="?I" and C="\<lambda>i. (sz (rows ! i) + 3) *m ?K"])
    show "?I 0 (0,?xs,replicate ?n None)" by simp
    show "wfR2 ((sz (rows ! i) + 3) *m ?K)" for i by (rule wfR2_costmult[OF wfR2_Kflat_table])
    show "for_exit_cost \<le> ?K" by (rule K(5))
    show "(sz (rows ! i) + 3) *m ?K + for_it_cost \<le> ?fee i *m ?K"
      if "0 \<le> i" "i < ?n" for i
    proof -
      have "(sz (rows ! i) + 3) *m ?K + for_it_cost \<le> (sz (rows ! i) + 3) *m ?K + 1 *m ?K"
        by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one K(4))
      moreover have "(sz (rows ! i) + 3) + 1 = ?fee i" by presburger
      ultimately show ?thesis by (simp only: costmult_add_left[symmetric])
    qed
  next
    fix i s assume i: "0 \<le> i" "i < ?n" and S: "?I i s"
    have j: "i < length ?xs" using i(2) by simp
    note X = rnone_step[OF j]
    have I: "i < length (?X i)" "?X i ! i \<noteq> None"
      using X i(2) by simp_all
    have Y: "i < length (?Y i)" "?Y i ! i = None"
      using i(2) by (simp_all add: nth_append)
    have A: "(?Y i)[i := Some (g (rows ! i))] = ?Y (Suc i)"
    proof -
      have E: "replicate (?n - i) None = None # replicate (?n - Suc i) None"
        using i(2) by (cases "?n - i") simp_all
      show ?thesis
        unfolding E take_Suc_conv_app_nth[OF i(2)]
        using i(2) by (simp add: list_update_append)
    qed
    have G: "F (the (?X i ! i)) \<le> SPECT
        (emb (\<lambda>r. r = g (rows ! i)) (lift_acost ((sz (rows ! i) + 1) *m Kflat_row)))"
      using F[OF nth_mem[OF i(2)]] X i(2) by simp
    note step = wflat_table_step_spec[where F=F and d="sz (rows ! i)" and g="g (rows ! i)" and a=0, OF I Y G]
    show "wflat_table_step F i s \<le> SPECT (emb (?I (Suc i)) (lift_acost ((sz (rows ! i) + 3) *m ?K)))"
      unfolding S by (rule spec_postK[OF step]) (simp only: X(3) A)
  qed
  have map_fee: "map ?fee [0..<?n] = map (\<lambda>x. sz x + 4) rows"
  proof -
    have "map ?fee [0..<?n] = map (\<lambda>x. sz x + 4) (map ((!) rows) [0..<?n])"
      by (simp only: map_map comp_def)
    also have "\<dots> = map (\<lambda>x. sz x + 4) rows" by (simp only: map_nth)
    finally show ?thesis .
  qed
  have sum_fee: "sum_list (map (\<lambda>x. sz x + 4) rows) = sum_list (map sz rows) + 4 * ?n"
    by (induction rows) (simp_all add: algebra_simps)
  note W' = W[unfolded map_fee sum_fee]
  have A: "mop_oarray_new ?n \<le> SPECT (emb (\<lambda>r. r = replicate ?n None) (lift_acost ((?n + 1) *m ?K)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF K(6)]])
  have empty: "set (?X ?n) \<subseteq> {None}" by (simp add: set_replicate_conv_if)
  have out: "?Y ?n = map (Some \<circ> g) rows" by simp
  have price: "m + 1 + (s + 4 * m + 1 + (0 + 0)) \<le> (s + m + 1) * 5" for m s :: nat by presburger
  show ?thesis unfolding wflat_table_def Kflat_all_def costmult_assoc
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF W'], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF empty]])
     apply (rule spec_retK[where n=0])
     apply (simp only: out)
    by (rule price)
qed

lemma wflat_children_row_spec:
  assumes fit: "length (fst x) < max_snat LENGTH('l::len2)"
  shows "wflat_children_row TYPE('l) x \<le> SPECT (emb (\<lambda>r. r = wflat_kid_of x)
      (lift_acost ((length (fst x) + 1) *m Kflat_row)))"
proof -
  obtain vs e where x: "x = (vs,e)" by (cases x)
  have n: "length vs < max_snat LENGTH('l)" using fit unfolding x by simp
  show ?thesis unfolding x wflat_children_row_def wflat_kid_of_def prod.case fst_conv snd_conv
    apply (subst add.right_neutral[symmetric, of "(length vs + 1) *m Kflat_row"])
    apply (rule spec_bind[OF wvs_flat_take_spec[OF n]], hypsubst, simp only: prod.case)
    by (rule ret_spec)
qed

lemma wflat_outer_row_spec:
  assumes fit: "length (snd x) < max_snat LENGTH('l::len2)"
  shows "wflat_outer_row TYPE('l) x \<le> SPECT (emb (\<lambda>r. r = (fst x,length (snd x),snd x))
      (lift_acost ((length (snd x) + 1) *m Kflat_row)))"
proof -
  obtain tag vs where x: "x = (tag,vs)" by (cases x)
  have n: "length vs < max_snat LENGTH('l)" using fit unfolding x by simp
  show ?thesis unfolding x wflat_outer_row_def prod.case fst_conv snd_conv
    apply (subst add.right_neutral[symmetric, of "(length vs + 1) *m Kflat_row"])
    apply (rule spec_bind[OF wvs_flat_take_spec[OF n]], hypsubst, simp only: prod.case)
    by (rule ret_spec)
qed

lemma wflat_children_spec:
  assumes n: "length ks < max_snat LENGTH('l::len2)"
    and rows: "\<And>x. x \<in> set ks \<Longrightarrow> length (fst x) < max_snat LENGTH('l)"
  shows "wflat_children TYPE('l) (length ks) (map Some ks) \<le> SPECT (emb
      (\<lambda>r. r = (length ks,map (Some \<circ> wflat_kid_of) ks))
      (lift_acost ((sum_list (map (length \<circ> fst) ks) + length ks + 1) *m Kflat_all)))"
  unfolding wflat_children_def
  by (rule wflat_table_spec[OF n, where sz="length \<circ> fst"])
    (simp only: comp_apply, rule wflat_children_row_spec[OF rows], assumption)

lemma wflat_outer_spec:
  assumes n: "length os < max_snat LENGTH('l::len2)"
    and rows: "\<And>x. x \<in> set os \<Longrightarrow> length (snd x) < max_snat LENGTH('l)"
  shows "wflat_outer TYPE('l) (length os) (map (\<lambda>z. Some (wbout_tag (fst z),snd z)) os) \<le> SPECT (emb
      (\<lambda>r. r = (length os,wbout_rows os))
      (lift_acost ((sum_list (map (length \<circ> snd) os) + length os + 1) *m Kflat_all)))"
proof -
  let ?xs = "map (\<lambda>z. (wbout_tag (fst z),snd z)) os"
  have N: "length ?xs < max_snat LENGTH('l)" using n by simp
  have V: "length (snd x) < max_snat LENGTH('l)" if "x \<in> set ?xs" for x
    using that rows by auto
  have T: "wflat_table TYPE('l) (wflat_outer_row TYPE('l)) (length ?xs) (map Some ?xs) \<le> SPECT (emb
     (\<lambda>r. r = (length ?xs,map (Some \<circ> (\<lambda>x. (fst x,length (snd x),snd x))) ?xs))
     (lift_acost ((sum_list (map (\<lambda>x. length (snd x)) ?xs) + length ?xs + 1) *m Kflat_all)))"
    by (rule wflat_table_spec[OF N]) (rule wflat_outer_row_spec[OF V], assumption)
  show ?thesis unfolding wflat_outer_def using T by (simp add: map_map comp_def wbout_of_def)
qed

context band_word_ram
begin

lemma wflat_outer_simr:
  assumes n: "length os < max_snat LENGTH('l::len2)"
    and rows: "\<And>x. x \<in> set os \<Longrightarrow> length (snd x) < max_snat LENGTH('l)"
  shows "simr (\<lambda>r _. r = (length os,wbout_rows os)) Kflat_all (tmark_none b os mb)
    (wflat_outer TYPE('l) (length os) (map (\<lambda>z. Some (wbout_tag (fst z),snd z)) os))"
  unfolding simr_def tmark_none_eq tick_simps by (rule wflat_outer_spec[OF n rows])

lemma wflat_children_simr:
  assumes n: "length ks < max_snat LENGTH('l::len2)"
    and rows: "\<And>x. x \<in> set ks \<Longrightarrow> length (fst x) < max_snat LENGTH('l)"
    and geo: "map fst srcs = map fst ks"
  shows "simr (\<lambda>r _. r = (length ks,map (Some \<circ> wflat_kid_of) ks)) Kflat_all (ttgi srcs mb 0)
    (wflat_children TYPE('l) (length ks) (map Some ks))"
proof -
  have a: "length srcs = length ks" using arg_cong[OF geo, of length] by simp
  have b: "map (length \<circ> fst) srcs = map (length \<circ> fst) ks" using arg_cong[OF geo, of "map length"] by (simp add: map_map)
  have "ttime (ttgi srcs mb 0) = 2 * sum_list (map (length \<circ> fst) srcs) + 4 * length srcs + 1"
    unfolding ttgi_eq tick_simps
    by (simp only: sum_upt_nth[of "length \<circ> fst" srcs, unfolded comp_apply] diff_zero comp_def)
  then have t: "ttime (ttgi srcs mb 0) = 2 * sum_list (map (length \<circ> fst) ks) + 4 * length ks + 1"
    by (simp only: a b)
  have le: "sum_list (map (length \<circ> fst) ks) + length ks + 1 \<le> ttime (ttgi srcs mb 0)"
    unfolding t by presburger
  show ?thesis unfolding simr_def
    by (rule spec_weaken[OF wflat_children_spec[OF n rows] costmult_mono_left[OF le]])
qed

lemmas wflat_outer_llvm = llvm_costed_refinement[
  OF wflat_outer_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wflat_outer_simr[unfolded simr_def]]

lemmas wflat_children_llvm = llvm_costed_refinement[
  OF wflat_children_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wflat_children_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.wflat_outer_llvm band_word_ram.wflat_children_llvm}) then ()
  else error "The Band table-flattening refinements depend on an oracle"
\<close>

subsection \<open>Reclaiming an unneeded outer layout\<close>

type_synonym wouter_dynamic = "(nat \<times> nat list) option list"

abbreviation "wouter_dynamic_assn TY \<equiv> eoarray_assn (snat_assn' TY \<times>\<^sub>a vs_assn TY)"

definition wouter_drop_body :: "nat \<Rightarrow> wouter_dynamic \<Rightarrow> (wouter_dynamic,ecost) nrest" where
  "wouter_drop_body i rows = doN {
    ((tag,vs),rows) \<leftarrow> mop_oarray_extract rows i;
    vforget vs;
    RETURN rows }"

definition wouter_drop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wouter_dynamic \<Rightarrow> (nat,ecost) nrest" where
  "wouter_drop TY n rows = doN {
    rows \<leftarrow> wfor TY 0 n wouter_drop_body rows;
    mop_oarray_free rows;
    RETURN n }"

sepref_register "wouter_drop TYPE('l::len2)"

sepref_def wouter_drop_impl is "uncurry (PR_CONST (wouter_drop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wouter_dynamic_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wouter_drop_def wouter_drop_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wouter_drop_body_spec:
  assumes i: "i < length rows" "rows ! i \<noteq> None"
  shows "wouter_drop_body i rows \<le> SPECT (emb (\<lambda>r. r = rows[i := None]) (lift_acost mop_array_nth_cost))"
  unfolding wouter_drop_body_def
  by (rule spec_bind[OF extract_spec[OF i], where C = 0, simplified])
    (simp add: split_beta vforget_ret_flat ret_spec)

definition Kouter_drop :: "(char list,nat) acost" where
  "Kouter_drop = (mop_array_nth_cost + for_it_cost) + for_exit_cost"

lemma wfR2_Kouter_drop: "wfR2 Kouter_drop"
  unfolding Kouter_drop_def for_it_cost_def for_exit_cost_def by simp

lemma wouter_drop_spec:
  assumes n: "n = length rows" "n < max_snat LENGTH('l::len2)"
  shows "wouter_drop TYPE('l) n (map Some rows) \<le> SPECT
    (emb (\<lambda>r. r = n) (lift_acost ((n+1) *m Kouter_drop)))"
proof -
  let ?rows = "map Some rows"
  let ?I = "\<lambda>j xs. xs = replicate j None @ drop j ?rows"
  let ?C = Kouter_drop
  have L: "wfor TYPE('l) 0 n wouter_drop_body ?rows \<le> SPECT
      (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m ?C)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I="?I" and C="\<lambda>_. mop_array_nth_cost"])
    show "?I 0 ?rows" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m ?C"
      unfolding Kouter_drop_def costmult_one by (rule acost_le_add_right_trans[OF acost_le_refl])
    show "for_exit_cost \<le> ?C" unfolding Kouter_drop_def by (rule acost_le_add_left)
  next
    fix j xs assume j: "0 \<le> j" "j < n" and xs: "?I j xs"
    have i: "j < length ?rows" using j n by simp
    note E = rnone_step[OF i]
    have P: "j < length xs" "xs ! j \<noteq> None" using xs E i by simp_all
    show "wouter_drop_body j xs \<le> SPECT (emb (?I (Suc j)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wouter_drop_body_spec[OF P]]) (simp only: xs E)
  qed
  have F: "set (replicate n None @ drop n ?rows) \<subseteq> {None}" using n by (simp add: set_replicate_conv_if)
  have B: "wfor TYPE('l) 0 n wouter_drop_body ?rows \<le> SPECT (emb (?I n) (lift_acost ((n+1) *m ?C)))"
    using L by (simp add: sum_list_triv)
  show ?thesis unfolding wouter_drop_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF B], hypsubst)
     apply (rule spec_bindK[OF oarray_free_K[OF F]])
     apply (rule spec_retK[where n=0], rule refl)
    by simp
qed

lemma wouter_drop_scan_simr:
  assumes n: "n = length rows" "n < max_snat LENGTH('l::len2)"
    and count: "n \<le> 2 * m + 1"
  shows "simr (\<lambda>r _. r = n) (2 *m Kouter_drop) (texr 1 P 0 m) (wouter_drop TYPE('l) n (map Some rows))"
proof (rule simrI[OF wouter_drop_spec[OF n]])
  show "(n+1) *m Kouter_drop \<le> ttime (texr 1 P 0 m) *m (2 *m Kouter_drop)"
    unfolding texr_eq tick_simps costmult_assoc
    by (rule costmult_mono_left) (use count in presburger)
qed

lemmas wouter_drop_llvm = llvm_costed_refinement[
  OF wouter_drop_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wouter_drop_scan_simr[unfolded simr_def]]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wouter_drop_llvm wouter_drop_scan_simr}) then ()
  else error "The failure-branch disposal depends on an oracle"
\<close>

subsection \<open>Workspace for the Band recursion\<close>

text \<open>The graph and layout parameters are read-only, but travel as part of
  the owned workspace so the recursive call needs no hidden heap frame.
  The forward CSR holds the shared edge-cost array.\<close>

type_synonym wb_config = "wmp_csr \<times> (nat list \<times> nat list \<times> nat list)
  \<times> (nat list \<times> nat list \<times> nat list) \<times> (nat \<times> nat \<times> nat \<times> nat)
  \<times> (nat \<times> nat \<times> nat \<times> nat \<times> nat)"

abbreviation "wbcw TY \<equiv> snat_assn' TY"
abbreviation "wbcv TY \<equiv> mnat_assn TY"

abbreviation "wb_config_assn TY \<equiv> wmp_csr_assn TY
  \<times>\<^sub>a (wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY)
  \<times>\<^sub>a (wbcv TY \<times>\<^sub>a wbcv TY \<times>\<^sub>a wbcv TY)
  \<times>\<^sub>a (wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY)
  \<times>\<^sub>a (wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY)"

type_synonym wb_workspace = "wb_config \<times> wrws \<times> wb_router_ws"
abbreviation "wb_workspace_assn TY \<equiv> wb_config_assn TY \<times>\<^sub>a wrws_assn TY \<times>\<^sub>a wb_router_ws_assn TY"
type_synonym wb_exec_node = "nat \<times> nat \<times> wnode"
abbreviation "wb_exec_node_assn TY \<equiv> wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wnode_assn TY"
type_synonym wb_exec_out = "bool \<times> int list \<times> wb_workspace"
abbreviation "wb_exec_out_assn TY \<equiv> bool1_assn \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a wb_workspace_assn TY"

subsection \<open>Band Rec Adapter\<close>

type_synonym wbb_in = "nat list \<times> nat \<times> nat \<times> wb_workspace"
type_synonym wbb_out = "nat list \<times> wb_exec_out"
abbreviation "wbb_in_assn TY \<equiv> mnat_assn TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wbcw TY \<times>\<^sub>a wb_workspace_assn TY"
abbreviation "wbb_out_assn TY \<equiv> mnat_assn TY \<times>\<^sub>a wb_exec_out_assn TY"

definition wbb_call :: "(wbb_in \<Rightarrow> (wbb_out,ecost) nrest) \<Rightarrow> wb_workspace wbsolve_callback" where
  "wbb_call f vs n inc W = f (vs,n,inc,W)"

subsection \<open>Ownership-table occupancy of the band layout\<close>

definition wnode_full :: "wnode \<Rightarrow> bool" where
  "wnode_full nd \<longleftrightarrow> (case nd of (ks,t,bi,os,w,bo) \<Rightarrow> None \<notin> set ks \<and> None \<notin> set os)"

lemma wnode_full_slot:
  assumes "wnode_full (ks,t,bi,os,w,bo)"
  shows "i < length ks \<Longrightarrow> ks ! i \<noteq> None" "j < length os \<Longrightarrow> os ! j \<noteq> None"
  using assms unfolding wnode_full_def prod.case by (metis nth_mem)+

lemma wnode_full_tables:
  assumes "wnode_full (ks,t,bi,os,w,bo)"
  shows "ks = map (Some \<circ> the) ks" "os = map (Some \<circ> the) os"
proof -
  have M: "xs = map (Some \<circ> the) xs" if "None \<notin> set xs" for xs :: "'a option list"
  proof (rule sym, rule map_idI)
    fix x :: "'a option" assume X: "x \<in> set xs"
    have N: "x \<noteq> None"
    proof
      assume "x = None"
      then have "None \<in> set xs" using X by simp
      with that show False by contradiction
    qed
    show "(Some \<circ> the) x = x" using N by (cases x) simp_all
  qed
  show "ks = map (Some \<circ> the) ks" "os = map (Some \<circ> the) os"
    using assms unfolding wnode_full_def prod.case by (blast intro: M)+
qed

lemma wnab_full_recover:
  assumes full: "wnode_full nd" and decode: "wnab Ps nd = RNode Ps ks t bi os w bo"
  shows "nd = (map Some ks,t,bi,map (\<lambda>(z,vs). Some ((case z of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j),vs)) os,w,bo)"
proof -
  obtain ks' t' bi' os' w' bo' where N: "nd = (ks',t',bi',os',w',bo')" by (rule split6)
  note K = wnode_full_tables[OF full[unfolded N]]
  have D: "map the ks' = ks" "t' = t" "bi' = bi" "w' = w" "bo' = bo"
    "map (\<lambda>z. (tagab (fst (the z)), snd (the z))) os' = os"
    using decode unfolding N wnab_def prod.case by simp_all
  have tag: "(case tagab c of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j) = c" for c
    by (cases c) (simp_all add: tagab_def)
  have K': "ks' = map Some ks" unfolding D(1)[symmetric] map_map by (rule K(1))
  have "map (\<lambda>(z,vs). Some ((case z of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j),vs)) os = map (Some \<circ> the) os'"
    unfolding D(6)[symmetric] by (simp add: map_map comp_def tag)
  then show ?thesis unfolding N using K(2) K' D(2-5) by simp
qed

lemma wnode_full_simr:
  assumes A: "512 < max_snat LENGTH('l::len2)" "128 * hs < max_snat LENGTH('l)" "512 * h < max_snat LENGTH('l)"
    "D div hs + 1 < max_snat LENGTH('l)" and K: "blk_nd \<le> K"
  shows "simr (\<lambda>nd rn. rn = wnab Ps nd \<and> wnode_full nd) K (step 1 (RNode Ps [(k1, d), (k2, d div 2), (k3, d)] (Suc (D div hs)) (128 * hs)
        [(Some 0, o1), (None, o2), (Some 1, o3), (None, o4), (Some 2, k3)] hw (512 * h)))
      (wnode TYPE('l) D d h hs hw k1 k2 k3 o1 o2 o3 o4 k3)"
proof (rule simr_step)
  show "wnode TYPE('l) D d h hs hw k1 k2 k3 o1 o2 o3 o4 k3 \<le> SPECT (emb (\<lambda>r. RNode Ps [(k1, d), (k2, d div 2), (k3, d)]
      (Suc (D div hs)) (128 * hs) [(Some 0, o1), (None, o2), (Some 1, o3), (None, o4), (Some 2, k3)] hw (512 * h) = wnab Ps r \<and> wnode_full r)
      (lift_acost blk_nd))"
    by (rule emb_pred_mono[OF wnode_spec[OF A]]) (simp add: wnab_def tagab_def wnode_full_def)
  show "blk_nd \<le> 1 *m K" using K by simp
qed

lemma whsets_full_simr:
  fixes K :: "(char list, nat) acost"
  assumes P: "ps = map hrec pts" "qs = map hrec qts"
    and V: "\<forall>x\<in>set pts. snd x < length mass" "\<forall>x\<in>set qts. snd x < length mass"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" "length qs \<le> B" "vol_pts mass qs \<le> B" "B < max_snat LENGTH('l::len2)"
    and F: "D * (hs + hs) < max_snat LENGTH('l)" "hs + hs < max_snat LENGTH('l)" "512 < max_snat LENGTH('l)"
      "4 * g < max_snat LENGTH('l)" "128 * hs < max_snat LENGTH('l)" "512 * h < max_snat LENGTH('l)"
    and hs: "hs = 4 * g * h" and g1: "1 \<le> g" and h1: "1 \<le> h"
    and pa: "\<forall>x\<in>set pts. snd x < length pa" and qa: "\<forall>x\<in>set qts. snd x < length qa"
    and np: "np = length Ps" "np + np + 1 < max_snat LENGTH('l)" and VP: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa"
    and K: "Ka \<le> K" "blk_gr \<le> K" "blk_gh \<le> K" "blk_gc + cost ''if'' 1 + cost ''call'' 1 \<le> K" "blk_k0 \<le> K"
      "blk_k1 \<le> K" "cost ''if'' 1 \<le> K" "blk_pw + for_it_cost \<le> K" "blk_pc + for_it_cost \<le> K" "for_exit_cost \<le> K"
      "blk_rd \<le> K" "blk_sl \<le> K" "blk_fb + for_it_cost \<le> K" "cost'_narray_new 0 + for_exit_cost \<le> K" "blk_nd \<le> K"
    and wfK: "wfR2 K"
  shows "simr (\<lambda>r v. v = hab Ps r \<and> wnode_full (fst r)) (K + cost ''if'' 1) (ghsets mass Ps D d g h hs T ps qs pa qa)
    (whsets TYPE('l) mass D d g h hs Ps np T pts qts pa qa)"
proof -
  let ?K = "K + cost ''if'' 1"
  have up: "simr R K p q \<Longrightarrow> simr R ?K p q" for R and p :: "'x tick" and q by (erule simr_mono) (rule K_le_if)
  have hs4: "4 \<le> hs" "4 * g \<le> hs" "4 * h \<le> hs" "0 < hs" using g1 h1 hs by simp_all
  have F4: "4 < max_snat LENGTH('l)" using F(3) by linarith
  have DD: "D + D + D \<le> D * (hs + hs)"
  proof -
    have "D * 3 \<le> D * (hs + hs)" by (rule mult_le_mono2) (use hs4(1) in linarith)
    moreover have "D + D + D = D * 3" by simp
    ultimately show ?thesis by linarith
  qed
  have lp: "length pts < max_snat LENGTH('l)" "length qts < max_snat LENGTH('l)" using B P by simp_all
  note PK = wpick_simr[OF P(1) V(1) B(1,2,5) F(1,2) F4 F(4) hs g1 K(1-7) wfK]
  note QK = wpick_simr[OF P(2) V(2) B(3,4,5) F(1,2) F4 F(4) hs g1 K(1-7) wfK]
  have K4: "blk_pw + for_it_cost \<le> 4 *m K" "blk_pc + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K"
    using le_nK[OF K(8), of 4] le_nK[OF K(9), of 4] K(10) by simp_all
  have RD: "simr (=) K (step 9 (D div (4 * h), hvr D hs i, hvr D hs (Suc i), hvr D hs i + D div (4 * h), hvr D hs i - D div (4 * h),
      hvr D hs j, hvr D hs (Suc j), hvr D hs j + D div (4 * h), hvr D hs j - D div (4 * h))) (wrads TYPE('l) D h hs i j)"
    if i: "i < hs" and j: "j < hs" for i j
  proof (rule simr_step[where R = "(=)", OF wrads_spec])
    have di: "D * (hs + Suc i) \<le> D * (hs + hs)" "D * (hs + Suc j) \<le> D * (hs + hs)" using i j by (intro mult_le_mono2; simp)+
    have hv: "hvr D hs i \<le> 2 * D" "hvr D hs j \<le> 2 * D" using i j hs4(4) by (intro hvr_le; simp)+
    have dv: "D div (4 * h) \<le> D" by simp
    show "4 * h < max_snat LENGTH('l)" "Suc i < max_snat LENGTH('l)" "Suc j < max_snat LENGTH('l)"
      "hs + Suc i < max_snat LENGTH('l)" "hs + Suc j < max_snat LENGTH('l)" using i j hs4 F(2) by linarith+
    show "D * (hs + Suc i) < max_snat LENGTH('l)" "D * (hs + Suc j) < max_snat LENGTH('l)" using di F(1) by linarith+
    show "hvr D hs i + D div (4 * h) < max_snat LENGTH('l)" "hvr D hs j + D div (4 * h) < max_snat LENGTH('l)"
      using hv dv DD F(1) by linarith+
    show "4 < max_snat LENGTH('l)" by (rule F4)
    show "blk_rd \<le> 9 *m K" by (rule le_nK[OF K(11)]) simp
  qed
  have SAp: "simr (=) K (adv mass ps r (0, 0)) (wadv TYPE('l) mass pts r (0, 0))" for r
    by (rule simr_mono[OF wadv0_simr[OF P(1) V(1) B(1,2,5)] K(1)])
  have SAq: "simr (=) K (adv mass qs r (0, 0)) (wadv TYPE('l) mass qts r (0, 0))" for r
    by (rule simr_mono[OF wadv0_simr[OF P(2) V(2) B(3,4,5)] K(1)])
  have SL: "simr (=) K (step 4 (if hw \<le> r then c else 0)) (wsel hw r c)" for hw r c
    by (rule simr_step[where R = "(=)", OF wsel_spec]) (rule le_nK[OF K(12)], simp)
  let ?pa = "posw ps (length ps) pa" and ?qa = "posw qs (length qs) qa"
  have VP1: "\<forall>v\<in>set Ps. v < length ?pa \<and> v < length ?qa" using VP by simp
  have npm: "np < max_snat LENGTH('l)" using np(2) by linarith
  have KF: "cost'_narray_new 0 + for_exit_cost \<le> 1 *m K" using K(14) by simp
  have FL: "simr (=) K (step (n * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    if n: "1 \<le> n" for n wx a b wy c e
    by (rule wfilt_simr[OF np(1) npm VP1 np(2) refl le_nK[OF K(13) n] KF])
  have FL8: "simr (=) K (step (8 * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    for wx a b wy c e by (rule FL) simp
  have FL12: "simr (=) K (step (12 * length Ps + 1) (hfilt wx a b wy c e ?pa ?qa Ps)) (wfilt TYPE('l) Ps np ?pa ?qa wx a b wy c e)"
    for wx a b wy c e by (rule FL) simp
  have FL2: "simr (\<lambda>y k. y = (k, k)) K (step (8 * length Ps + 2) (hfilt wx a b wy c e ?pa ?qa Ps))
      (wfilt2 TYPE('l) Ps np ?pa ?qa wx a b wy c e)" for wx a b wy c e
    by (rule wfilt2_simr[OF np(1) npm VP1 np(2) refl _ KF]) (rule le_nK[OF K(13)], simp)
  have WPp: "simr (=) K (rposw ps pa) (wposw TYPE('l) pts pa)" by (rule wposw_simr[OF P(1) pa lp(1) K4(1,3)])
  have WPq: "simr (=) K (rposw qs qa) (wposw TYPE('l) qts qa)" by (rule wposw_simr[OF P(2) qa lp(2) K4(1,3)])
  have pa1: "\<forall>x\<in>set pts. snd x < length ?pa" "\<forall>x\<in>set qts. snd x < length ?qa" using pa qa by simp_all
  have WCp: "simr (=) K (rposc ps ?pa) (wposc TYPE('l) pts ?pa)" by (rule wposc_simr[OF P(1) pa1(1) lp(1) K4(2,3)])
  have WCq: "simr (=) K (rposc qs ?qa) (wposc TYPE('l) qts ?qa)" by (rule wposc_simr[OF P(2) pa1(2) lp(2) K4(2,3)])
  have Dh: "D div hs + 1 < max_snat LENGTH('l)"
  proof -
    have "D div hs \<le> D" by simp
    then show ?thesis using DD F(1) F4 by linarith
  qed
  note ND = wnode_full_simr[OF F(3,5,6) Dh K(15)]
  note GL = gpick_lt[OF g1 h1 hs]
  show ?thesis
    unfolding ghsets_def whsets_def
    apply (rule simr_bind[OF PK[of T]])
    apply hypsubst
    apply (rule simr_bind[OF QK[of T]])
    apply hypsubst
    apply (rule simr_bind[OF up[OF WPp]])
    apply hypsubst
    apply (rule simr_bind[OF up[OF WPq]])
    apply hypsubst
    apply (simp only: tval_rposw)
    apply (rule simr_bind[OF up[OF RD[OF GL GL]]])
    apply (simp only: tick_simps)
    apply hypsubst
    apply (simp only: prod.case)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAp]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SAq]], simp only: adv0(1), hypsubst, simp only: prod.case fst_conv snd_conv)
    apply (rule simr_bind[OF up[OF SL]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF SL]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL2]], simp only: tick_simps, hypsubst, simp only: prod.case)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL12]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF FL8]], simp only: tick_simps, hypsubst)
    apply (rule simr_bind[OF up[OF WCp]], hypsubst)
    apply (rule simr_bind[OF up[OF WCq]], hypsubst)
    apply (simp only: tval_rposc)
    apply (rule simr_bind[OF up[OF ND]])
    apply (simp only: tick_simps)
    apply (rule simr_ret)
    by (simp add: hab_def)
qed

context band_ram
begin

definition hvrel_full where
  "hvrel_full K Ps x y \<longleftrightarrow> hvrel K Ps x y \<and> wnode_full (fst x)"

definition shrel_full where
  "shrel_full K Ps x y \<longleftrightarrow> shrel K Ps x y \<and> wnode_full (fst x)"

theorem wheavy_full_simr:
  fixes ws :: wstate and wsm :: wws
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ua: "cleared ua" and pa: "zeroed pa" and qa: "zeroed qa" and ws: "ws_ok ws" and R0: "wsr RK.K wsm ws"
    and C: "bconst B" and tB: "ep ws + ttime (rheavy Ps s ua pa qa ws) \<le> B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and ml: "length mass = N" and np: "np = length Ps"
  shows "simr (hvrel_full RK.K Ps) Kh (rheavy Ps s ua pa qa ws)
    (wheavy TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass D d B.bG B.bH B.hS
      Ps np s ua pa qa wsm)"
proof -
  obtain lab seen q t where e: "ws = (lab, seen, q, t)" by (cases ws)
  obtain qm where em: "wsm = (lab, seen, qm, t)" and bq: "brel (Suc RK.K) qm (snd q)"
    using R0 by (cases wsm) (auto simp: e wsr_def)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t" "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}"
    "fst q = 0" using ws e by (simp_all add: ws_ok_def)
  note F = bconst_facts[OF C] and BMg = band_mags[OF C] and CF = cube_fit[OF fit(1)]
  have BM: "B < max_snat LENGTH('l)" using CF(1) by linarith
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have lP: "length Ps \<le> N"
  proof -
    have "length Ps = card P" using distinct_card[OF dis] Ps(2) by simp
    also have "\<dots> \<le> card {..<N}" by (rule card_mono[OF finite_lessThan PN])
    finally show ?thesis by simp
  qed
  have PsN: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  have TT: "sum_list (map ((!) mass) Ps) = G.vol P"
    using sum_list_distinct_conv_sum_set[OF dis] Ps(2) by (simp add: G.vol_def)
  let ?T = "G.vol P"
  have TV: "?T \<le> Tm" using G.vol_mono[OF P subset_refl] Tm by linarith
  have TB: "?T \<le> B" using TV F(13) by linarith
  have npB: "np \<le> B" using np lP F(3) by linarith
  have npm: "np < max_snat LENGTH('l)" "np + np + 1 < max_snat LENGTH('l)" using npB CF(3) by linarith+
  have u0: "length ua = N" "\<forall>v<N. \<not> ua ! v" using ua by (simp_all add: cleared_def)
  have pq: "length pa = N" "length qa = N" using pa qa by (simp_all add: zeroed_def)
  let ?ua1 = "fold (\<lambda>v a. a[v := True]) Ps ua"
  note M1 = fold_mark[OF u0(1) PsN, of True]
  have m1: "marked ?ua1 = P" using M1 u0(2) PN Ps(2) by (auto simp: marked_def)
  have l1: "length ?ua1 = N" using M1 by simp
  have t2: "2 \<le> ttime (rheavy Ps s ua pa qa ws)" unfolding rheavy_def e prod.case tick_simps by linarith
  have tB2: "Suc (Suc t) \<le> B" using tB t2 e by simp
  have okU: "(\<lambda>v. v < N \<and> ?ua1 ! v) = (\<lambda>v. v \<in> P)" using m1 by (auto simp: marked_def)
  interpret S1: search_ram N "st True" "to True" "eid True" cst "\<lambda>v. v < N \<and> ?ua1 ! v" mass s "int (2*D)" t r k w ltb
    unfolding okU by (rule ram_search[OF P s])
  have SC1: "S1.sconst B" using C tB2 unfolding S1.sconst_def bconst_def nat_int by simp
  have ok1: "\<forall>u<N. (u < N \<and> ?ua1 ! u) \<longleftrightarrow> ?ua1 ! u" by simp
  note S1W = S1.wsearch_simr[OF w0(1,2,3) w0(4,5,6) bq TB l1 ok1 ml SC1 CF(3) fit(2)]
  obtain la1 se1 q1 ps1 inc1 where r1: "tval (S1.rsearch ?T lab seen q) = (la1, se1, q1, ps1, inc1)"
    by (cases "tval (S1.rsearch ?T lab seen q)") auto
  have rs1: "tval (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D)) t r ltb
      ?T lab seen q) = (la1, se1, q1, ps1, inc1)" using r1 by simp
  note A = side_search[OF P subset_refl s m1 refl w0, of True ?T]
  have A1: "length la1 = N" "length se1 = N" "\<forall>v<N. se1 ! v \<le> t" "RK.rq_inv q1" "RK.recs (fst (snd q1)) = {#}"
    "fst q1 = 0" "length ps1 \<le> ?T" "set (map snd ps1) \<subseteq> P" "vol_pts mass ps1 \<le> ?T"
    using A(2-7) A(10) A(12) A(13) unfolding rs1 by simp_all
  have m1': "\<forall>v<N. se1 ! v < Suc t" using A1(3) by (simp add: le_imp_less_Suc)
  interpret S2: search_ram N "st False" "to False" "eid False" cst "\<lambda>v. v < N \<and> ?ua1 ! v" mass s "int (2*D)" "Suc t"
    r k w ltb
    unfolding okU by (rule ram_search[OF P s])
  have SC2: "S2.sconst B" using C tB2 unfolding S2.sconst_def bconst_def nat_int by simp
  note S2W = S2.wsearch_simr[OF A1(1,2) m1' A1(4,5,6) _ TB l1 ok1 ml SC2 CF(3) fit(2)]
  obtain la2 se2 q2 ps2 inc2 where r2: "tval (S2.rsearch ?T la1 se1 q1) = (la2, se2, q2, ps2, inc2)"
    by (cases "tval (S2.rsearch ?T la1 se1 q1)") auto
  have rs2: "tval (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D))
      (Suc t) r ltb ?T la1 se1 q1) = (la2, se2, q2, ps2, inc2)" using r2 by simp
  note A2 = side_search[OF P subset_refl s m1 refl A1(1,2) m1' A1(4,5,6), of False ?T]
  have B2: "length ps2 \<le> ?T" "set (map snd ps2) \<subseteq> P" "vol_pts mass ps2 \<le> ?T"
    using A2(10) A2(12) A2(13) unfolding rs2 by simp_all
  have g1: "1 \<le> B.bG" "1 \<le> B.bH" using B.params_pos by simp_all
  have hs: "B.hS = 4 * B.bG * B.bH" by (simp add: B.hS_def)
  have hsB: "B.hS + B.hS \<le> B" "D \<le> B" using F(1,6) by linarith+
  have HF: "D * (B.hS + B.hS) < max_snat LENGTH('l)" "B.hS + B.hS < max_snat LENGTH('l)" "512 < max_snat LENGTH('l)"
    "4 * B.bG < max_snat LENGTH('l)" "128 * B.hS < max_snat LENGTH('l)" "512 * B.bH < max_snat LENGTH('l)"
  proof -
    show "D * (B.hS + B.hS) < max_snat LENGTH('l)" by (rule CF(2)[OF hsB(2) hsB(1)])
    have "4 * B.bG * 1 \<le> 4 * B.bG * B.bH" using g1 by (intro mult_le_mono2) simp
    then have "4 * B.bG \<le> B.hS" using hs by simp
    then show "4 * B.bG < max_snat LENGTH('l)" "B.hS + B.hS < max_snat LENGTH('l)" using hsB BM by linarith+
    have "512 * 1 \<le> 512 * B.bH" using g1 by (intro mult_le_mono2) simp
    then show "512 < max_snat LENGTH('l)" using F(8) BM by linarith
    show "128 * B.hS < max_snat LENGTH('l)" "512 * B.bH < max_snat LENGTH('l)" using F(6,8) BM by linarith+
  qed
  have VP: "\<forall>v\<in>set Ps. v < length pa \<and> v < length qa" using PsN pq by auto
  have HS: "simr (\<lambda>r v. v = hab Ps r \<and> wnode_full (fst r)) Kh (rhsets Ps ?T (map hrec p1) (map hrec p2) pa qa)
      (whsets TYPE('l) mass D d B.bG B.bH B.hS Ps np ?T p1 p2 pa qa)"
    if p1: "ps1 = map hrec p1" and p2: "ps2 = map hrec p2" for p1 p2
  proof -
    have sn: "\<forall>x\<in>set p1. snd x < N" "\<forall>x\<in>set p2. snd x < N"
    proof -
      have "snd x \<in> set (map snd ps1)" if "x \<in> set p1" for x using that p1 by (force simp: hrec_def)
      then show "\<forall>x\<in>set p1. snd x < N" using A1(8) PN by blast
      have "snd x \<in> set (map snd ps2)" if "x \<in> set p2" for x using that p2 by (force simp: hrec_def)
      then show "\<forall>x\<in>set p2. snd x < N" using B2(2) PN by blast
    qed
    have V: "\<forall>x\<in>set p1. snd x < length mass" "\<forall>x\<in>set p2. snd x < length mass"
      "\<forall>x\<in>set p1. snd x < length pa" "\<forall>x\<in>set p2. snd x < length qa" using sn ml pq by simp_all
    have Bs: "length (map hrec p1) \<le> B" "vol_pts mass (map hrec p1) \<le> B" "length (map hrec p2) \<le> B"
      "vol_pts mass (map hrec p2) \<le> B" using A1(7,9) B2(1,3) TB unfolding p1 p2 by linarith+
    note W = whsets_full_simr[OF refl refl V(1,2) Bs BM HF hs g1 V(3,4) np npm(2) VP Khs_parts wfR2_Khs]
    show ?thesis by (rule simr_mono[OF simr_slower[OF W rhsets_ghsets(1) rhsets_ghsets(2)] Kh_parts(2)])
  qed
  have Kn: "blk_sb + for_it_cost \<le> 2 *m Kh" "blk_mk + for_it_cost \<le> 3 *m Kh" "for_exit_cost \<le> 1 *m Kh"
    using le_nK[OF Kh_parts(3), of 2] le_nK[OF Kh_parts(4), of 3] Kh_parts(5) by simp_all
  have Vm: "\<forall>v\<in>set Ps. v < length mass" "\<forall>v\<in>set Ps. v < length ua" "\<forall>v\<in>set Ps. v < length ?ua1"
    using PsN ml u0(1) l1 by auto
  have SS: "sum_list (map ((!) mass) Ps) < max_snat LENGTH('l)" using TT TB BM by linarith
  note SM = wsum_simr[OF np npm(1) Vm(1) SS Kn(1,3)]
  note MK = wmark_simr[OF np npm(1) Vm(2) Kn(2,3), of True]
  have UN: "simr (=) Kh (step (3 * length Ps + 1) (fold (\<lambda>v a. a[v := False]) Ps ?ua1)) (wunmk TYPE('l) Ps np p1 p2 ?ua1)"
    for p1 p2 unfolding wunmk_eq by (rule wmark_simr[OF np npm(1) Vm(3) Kn(2,3)])
  have two: "2 < max_snat LENGTH('l)" "2 * D < max_snat LENGTH('l)" using F(1) CF(1) BM by linarith+
  note CD = wcd_simr[OF two Kh_parts(6)]
  have tt: "t + 1 < max_snat LENGTH('l)" "Suc t + 1 < max_snat LENGTH('l)" using tB2 BM by linarith+
  note SU1 = wsuc_simr[OF tt(1) Kh_parts(7)] and SU2 = wsuc_simr[OF tt(2) Kh_parts(7)]
  show ?thesis
    unfolding rheavy_def wheavy_def e em prod.case
    apply (rule simr_bind_eq[OF SM])
    apply (simp only: tick_simps TT)
    apply (rule simr_bind_eq[OF MK])
    apply (simp only: tick_simps)
    apply (rule simr_bind_eq[OF CD])
    apply (simp only: tick_simps)
    apply (rule simr_bind_rel6[OF simr_mono[OF S1W Kh_parts(1)] r1,
          where Q = "\<lambda>c d e f. brel (Suc RK.K) c (snd q1) \<and> ps1 = map hrec d"])
    subgoal by (simp add: S1.wsrel_def)
    apply (elim conjE)
    apply (simp only: fst_conv snd_conv prod.case)
    apply (rule simr_bind_eq[OF SU1])
    apply (simp only: tick_simps)
    apply (rule simr_bind_rel6[OF simr_mono[OF S2W Kh_parts(1)] r2,
          where Q = "\<lambda>c d e f. brel (Suc RK.K) c (snd q2) \<and> ps2 = map hrec d"])
    apply assumption
    subgoal by (simp add: S2.wsrel_def)
    apply (elim conjE)
    apply (simp only: fst_conv snd_conv prod.case)
    apply (rule simr_bind[OF HS], assumption, assumption)
    apply (simp only: split_paired_all hab_def prod.case)
    apply (simp only: fst_conv snd_conv prod.case)
    apply (rule simr_bind_eq[OF UN])
    apply (simp only: tick_simps)
    apply (rule simr_bind_eq[OF SU2])
    apply (simp only: tick_simps)
    apply (rule simr_ret)
    by (simp add: hvrel_full_def hvrel_def wsr_def)
qed

lemma wside_full_spec:
  assumes nc: "nc \<le> length cs" and S: "\<forall>q<nc. cs ! q \<noteq> None"
    and Nn: "\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None"
    and G: "\<forall>z \<in> set (czs nc cs). rgood P z" and Ps: "distinct Ps" "set Ps = P"
    and PN: "P \<subseteq> {..<N}" and bk: "emptied N bk" and np: "np = length Ps"
    and f: "6 * nc + 5 < max_snat LENGTH('l::len2)" "np + np + 1 < max_snat LENGTH('l)"
      "\<forall>q<nc. length (fst (snd (the (cs ! q)))) < max_snat LENGTH('l)"
      "128 < max_snat LENGTH('l)" "512 < max_snat LENGTH('l)"
      "128 * B.bS < max_snat LENGTH('l)" "512 * B.bN < max_snat LENGTH('l)"
      "D div B.bS + 1 < max_snat LENGTH('l)"
  shows "wside TYPE('l) D d B.bS B.lw B.bN Ps np sd nc cs R R (map Some bk) \<le> SPECT (emb
    (\<lambda>(nd, bk'). let (rn, _, _, _, _, bs, _) = tval (rside Ps sd (czs nc cs) R (ua, wa, pa, qa, bk, ws))
      in rn = wnab Ps nd \<and> bk' = map Some bs \<and> wnode_full nd)
    (lift_acost ((2 * ttime (rside Ps sd (czs nc cs) R (ua, wa, pa, qa, bk, ws))) *m Kshape0)))"
proof -
  let ?zs = "czs nc cs"
  let ?L = "concat (map cut3 ?zs)"
  let ?b = "dist_mk 0 ?L bk"
  let ?o = "replicate (3 * nc) [] :: nat list list"
  let ?out = "dout_fw Ps ?b ?o"
  let ?bs = "fold (\<lambda>v a. a[v := []]) Ps ?b"
  let ?p = "rside Ps sd ?zs R (ua, wa, pa, qa, bk, ws)"
  let ?K = Kshape0
  note K = Kshape0_parts
  have L: "length ?L = 3 * nc" by (simp only: len_cut3 length_map length_take min.absorb2[OF nc])
  have b0: "length bk = N" "\<forall>v<length bk. bk ! v = []" using bk by (simp_all add: emptied_def)
  have Pn: "P \<subseteq> {..<length bk}" using PN b0 by simp
  have VL: "\<forall>l\<in>set ?L. distinct l \<and> set l \<subseteq> {..<length bk}"
    using G cut3_good(1) Pn by fastforce
  have vb: "?b ! v = filter (\<lambda>i. v \<in> set (?L ! i)) [0..<3*nc]" if "v < length bk" for v
    using dist_mk_spec[OF VL that, of 0] b0(2) that L by simp
  have W: "\<forall>v\<in>set Ps. v < length ?b \<and> distinct (?b ! v) \<and> set (?b ! v) \<subseteq> {..<3*nc}
      \<and> length (?b ! v) < max_snat LENGTH('l)"
  proof (intro ballI)
    fix v assume "v \<in> set Ps"
    then have v: "v < length bk" using Ps Pn by auto
    have "length (filter (\<lambda>i. v \<in> set (?L ! i)) [0..<3*nc]) \<le> 3 * nc" by (rule order_trans[OF length_filter_le]) simp
    then show "v < length ?b \<and> distinct (?b ! v) \<and> set (?b ! v) \<subseteq> {..<3*nc}
      \<and> length (?b ! v) < max_snat LENGTH('l)"
      using v f(1) unfolding vb[OF v] by (auto simp: dist_mk_length; linarith)
  qed
  have out: "?out = dist_out ?b Ps ?o" by (rule dout_fw_out) (use W in blast)
  have dd: "tval (distribute Ps ?L bk) = (?out, ?bs)" by (simp only: distribute_def tick_simps L out)
  have lo: "length ?out = 3 * nc" by simp
  have lt: "length (trip ?out) = nc" by (simp add: trip_len)
  let ?ks = "map Some (ksF sd (trip ?out) R d)"
  let ?os = "map Some (osF sd (trip ?out) R)"
  let ?node = "(?ks, D div B.bS + 1, 128 * B.bS, ?os, B.lw, 512 * B.bN)"
  have V: "tval ?p = (wnab Ps ?node, (ua, wa, pa, qa, ?bs, ws))"
    unfolding rside_band_def prod.case
    apply (simp only: tick_simps dd fst_conv snd_conv)
    by (simp add: wnab_def ksF_def osF_def comp_def split_def)
  let ?a = "sum_list (map length ?L)"
  let ?bcount = "sum_list (map (\<lambda>v. length (?b ! v)) Ps)"
  have lz: "length ?zs = nc" using nc by simp
  have t: "ttime ?p = 6 * ?a + 4 * ?bcount + 6 * length Ps + 24 * nc + 20"
    unfolding rside_band_def prod.case
    apply (simp only: tick_simps dd fst_conv snd_conv lo lt)
    apply (simp only: distribute_def tick_simps L lz)
    by (simp add: algebra_simps; linarith)
  have bnd: "?a + ?bcount + 23 * nc + 10 * length Ps + 21 \<le> 2 * ttime ?p"
    unfolding t by (simp add: algebra_simps; linarith)
  have fa: "3 * nc < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and> 128 < max_snat LENGTH('l)
    \<and> 512 < max_snat LENGTH('l) \<and> 128 * B.bS < max_snat LENGTH('l) \<and> 512 * B.bN < max_snat LENGTH('l)"
    using f by (intro conjI; linarith)
  have fn: "3 * nc + 2 < max_snat LENGTH('l)" "2 * nc + 2 < max_snat LENGTH('l)"
    using f(1) by linarith+
  have fl: "np < max_snat LENGTH('l)" "3 * nc < max_snat LENGTH('l)" using f by linarith+
  note MK = wdmk_spec[OF nc S Nn G Pn b0(2) f(1,3) K(1,2,3,4,5,6) wfR2_Kshape0]
  note DI = wdist_spec[OF np fl W f(2) K(1,2,5,7,8,9,10) wfR2_Kshape0]
  note ND = wsnode_spec[OF lo fn K(4,6,13,7,10,11,12,2), of sd d R]
  show ?thesis
    unfolding wside_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF MK], hypsubst)
     apply (rule spec_assertK[OF fa])
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_bindK[OF DI], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF ND], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF spec_oneK[OF wdivz_spec K(14)]], hypsubst)
     apply (rule spec_assertK[OF f(8)])
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_retK[where n = 0])
     apply (simp add: V wnode_full_def)
    using bnd np by linarith
qed

lemma wshape_tail_full_spec:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and np: "np = length Ps"
    and arr: "length ua = N" "length wa = N" "marked ua \<subseteq> P" "marked wa \<subseteq> P"
    and ws: "ws_ok ws" "wsr RK.K wm ws" and ini: "zeroed pa" "zeroed qa" "emptied N bk"
    and cut: "nc \<le> length cs" "nc \<le> np" "\<forall>q<nc. cs ! q \<noteq> None"
      "\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None"
    and mo: "collect_more P al np P P (rcab fk sc cs nc)" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and ml: "length mass = N"
    and bud: "ep ws + ttime (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws)) \<le> B"
  shows "wshape_tail TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
    cst mass D d B.bG B.bH B.hS B.bS B.lw B.bN Ps np pa qa (map Some bk) (fk, sc, cs, nc, ua, wa, wm)
    \<le> SPECT (emb
      (\<lambda>x. shrel_full RK.K Ps x (tval (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws))))
      (lift_acost ((8 * np + 12 + 2 * ttime (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws))) *m Kshape_base)))"
proof -
  let ?K = Kshape_base
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF Kshape_base_parts(1)]
  let ?u = "fold (\<lambda>v a. a[v := False]) Ps ua" and ?w = "fold (\<lambda>v a. a[v := False]) Ps wa"
  let ?p = "rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws)"
  let ?post = "\<lambda>x. shrel_full RK.K Ps x (tval ?p)"
  let ?R = "filter ((!) (if fk = 3 then ua else wa)) Ps"
  let ?b = "8 * np + 8 + 2 * ttime ?p"
  let ?hv = "wheavy TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
                cst mass D d B.bG B.bH B.hS Ps np sc ?u pa qa wm"
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have vb: "\<forall>v\<in>set Ps. v < N" using PN Ps by auto
  have nb: "np \<le> B"
  proof -
    have "np = card P" using np Ps(2) distinct_card[OF dis] by simp
    also have "\<dots> \<le> card {..<N}" by (rule card_mono[OF finite_lessThan PN])
    finally show ?thesis using bconst_facts(3)[OF C] by simp
  qed
  note F = bconst_facts[OF C] and CF = shape_cube_fit[OF fit(1)]
  have npm: "np < max_snat LENGTH('l)" "np + np + 1 < max_snat LENGTH('l)"
    using nb CF(1) by linarith+
  have bl: "\<forall>v\<in>set Ps. v < length ua" "\<forall>v\<in>set Ps. v < length wa"
    using vb arr by simp_all
  have Pn: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  have clr: "cleared (fold (\<lambda>v a. a[v := False]) Ps a)" if "length a = N" "marked a \<subseteq> P" for a
  proof -
    note M = fold_mark[OF that(1) Pn, of False]
    have "\<not> fold (\<lambda>v a. a[v := False]) Ps a ! u" if "u < N" for u
      using M that \<open>marked a \<subseteq> P\<close> Ps(2) by (auto simp: marked_def)
    then show ?thesis using M by (simp add: cleared_def)
  qed
  have U: "cleared ?u" "cleared ?w" by (rule clr[OF arr(1,3)], rule clr[OF arr(2,4)])
  note MK = wmark_simr[OF np npm(1), unfolded simr_def tick_simps]
  have cm: "blk_mk + for_it_cost \<le> 3 *m ?K" by (rule le_nK[OF K(18)]) simp
  have ex: "for_exit_cost \<le> 1 *m ?K" using K(2) by (simp add: costmult_one)
  note UM = MK[OF bl(1) cm ex, of False]
  note WM = MK[OF bl(2) cm ex, of False]
  have as: "3 < max_snat LENGTH('l) \<and> 4 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l)"
    using CF(2) by (intro conjI; linarith)
  have side:
    "doN {
          R1 \<leftarrow> MIf (fk = 3) (wbfilt TYPE('l) Ps np ua) (wbfilt TYPE('l) Ps np wa);
          R2 \<leftarrow> MIf (fk = 3) (wbfilt TYPE('l) Ps np ua) (wbfilt TYPE('l) Ps np wa);
          u \<leftarrow> wmark TYPE('l) Ps np False ua;
          w \<leftarrow> wmark TYPE('l) Ps np False wa;
          (nd, bs) \<leftarrow> wside TYPE('l) D d B.bS B.lw B.bN Ps np (fk = 3) nc cs R1 R2 (map Some bk);
          RETURN (nd, (u, w, pa, qa, bs, wm)) }
      \<le> SPECT (emb ?post (lift_acost (?b *m ?K)))"
    if side: "fk = 3 \<or> fk = 4"
  proof -
    have c: "rcab fk sc cs nc = Some (RSide (fk = 3) (czs nc cs))"
      using side by (auto simp: rcab_def)
    have G: "\<forall>x\<in>set (czs nc cs). rgood P x"
      using mo unfolding c collect_more_def by simp
    have f: "6 * nc + 5 < max_snat LENGTH('l)" using cut(2) nb CF(1) by linarith
    have fpts: "\<forall>q<nc. length (fst (snd (the (cs ! q)))) < max_snat LENGTH('l)"
    proof (intro allI impI)
      fix q assume q: "q < nc"
      have iq: "q < length (take nc cs)" using q cut(1) by simp
      have "cutab (the (cs ! q)) \<in> set (czs nc cs)" using nth_mem[OF iq] q by force
      then have g: "rgood P (cutab (the (cs ! q)))" using G by blast
      let ?pts = "fst (snd (the (cs ! q)))"
      note H = rgood_cutab[OF g]
      have "length ?pts = card (set (map snd ?pts))" using distinct_card[OF H(1)] by simp
      also have "\<dots> \<le> card {..<N}" by (rule card_mono[OF finite_lessThan]) (use H(2) PN in auto)
      finally show "length ?pts < max_snat LENGTH('l)" using F(3) CF(1) by simp
    qed
    have f2: "128 < max_snat LENGTH('l)" "128 * B.bS < max_snat LENGTH('l)" "512 * B.bN < max_snat LENGTH('l)"
      "D div B.bS + 1 < max_snat LENGTH('l)" using CF F(9,10,12) by linarith+
    have pe: "?p = rside Ps (fk = 3) (czs nc cs) ?R (?u, ?w, pa, qa, bk, ws)"
      by (simp add: rshape_end_def c Let_def)
    note S = wside_full_spec[OF cut(1,3,4) G dis Ps(2) PN ini(3) np f npm(2) fpts f2(1) CF(2) f2(2,3,4),
        of "fk = 3" ?R ?u ?w pa qa ws, folded pe]
    have cp: "u = ?u \<and> w0 = ?w \<and> p = pa \<and> q = qa \<and> wsr RK.K wm ws0"
      if "tval ?p = (nd, u, w0, p, q, bs, ws0)" for nd u w0 p q bs ws0
      using that ws(2) unfolding pe rside_band_def by simp
    have BF: "MIf (fk = 3) (wbfilt TYPE('l) Ps np ua) (wbfilt TYPE('l) Ps np wa)
        \<le> SPECT (emb (\<lambda>x. x = ?R) (lift_acost (((np + 2) + 1) *m ?K)))"
    proof (rule mif_K[OF _ _ K(13)])
      assume h: "fk = 3"
      show "wbfilt TYPE('l) Ps np ua \<le> SPECT (emb (\<lambda>x. x = ?R) (lift_acost ((np + 2) *m ?K)))"
        using wbfilt_spec[OF np npm(1) bl(1) npm(2) K(15,2,8)] h by simp
    next
      assume h: "fk \<noteq> 3"
      show "wbfilt TYPE('l) Ps np wa \<le> SPECT (emb (\<lambda>x. x = ?R) (lift_acost ((np + 2) *m ?K)))"
        using wbfilt_spec[OF np npm(1) bl(2) npm(2) K(15,2,8)] h by simp
    qed
    show ?thesis
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF BF], hypsubst)
       apply (rule spec_bindK[OF BF], hypsubst)
       apply (rule spec_bindK[OF UM], hypsubst)
       apply (rule spec_bindK[OF WM], hypsubst)
       apply (rule spec_bindK[OF spec_weaken[OF S costmult_mono_right[OF Kshape_base_parts(1)]]])
       apply (simp only: split_paired_all prod.case)
       apply (rule spec_retK[where n = 0])
       apply (cases "tval ?p")
       apply (auto simp: shrel_full_def shrel_def Let_def split_beta dest!: cp)[1]
      using np by linarith
  qed
  have non:
    "doN {
          u \<leftarrow> wmark TYPE('l) Ps np False ua;
          w \<leftarrow> wmark TYPE('l) Ps np False wa;
          _ \<leftarrow> wfcuts TYPE('l) nc cs;
          hv \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 2;
          MIf hv
            (doN { (nd, u, p, q, ww) \<leftarrow>
               wheavy TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
                  cst mass D d B.bG B.bH B.hS Ps np sc u pa qa wm;
               RETURN (nd, (u, w, p, q, map Some bk, ww)) })
            (doN { nd \<leftarrow> wenode TYPE('l); RETURN (nd, (u, w, pa, qa, map Some bk, wm)) }) }
      \<le> SPECT (emb ?post (lift_acost (?b *m ?K)))"
    if non: "\<not> (fk = 3 \<or> fk = 4)"
  proof -
    have br: "MIf (fk = 2)
            (doN { (nd, u, p, q, ww) \<leftarrow> ?hv; RETURN (nd, (u, ?w, p, q, map Some bk, ww)) })
            (doN { nd \<leftarrow> wenode TYPE('l); RETURN (nd, (?u, ?w, pa, qa, map Some bk, wm)) })
        \<le> SPECT (emb ?post (lift_acost (((ttime ?p + 2) + 1) *m ?K)))"
    proof (rule mif_K[OF _ _ K(13)])
      assume fk: "fk = 2"
      let ?h = "rheavy Ps sc ?u pa qa ws"
      have c: "rcab fk sc cs nc = Some (RCenter sc)" using fk by (simp add: rcab_def)
      have sc: "sc \<in> P" using mo unfolding c by (simp add: collect_more_def)
      have pe: "ttime ?p = ttime ?h" using c by (simp add: rshape_end_def Let_def split_beta)
      have B: "ep ws + ttime ?h \<le> B" using bud pe by simp
      note H = wheavy_full_simr[OF P sc Ps U(1) ini(1,2) ws(1,2) C B fit ml np]
      show "doN { (nd, u, p, q, ww) \<leftarrow> ?hv; RETURN (nd, (u, ?w, p, q, map Some bk, ww)) }
          \<le> SPECT (emb ?post (lift_acost ((ttime ?p + 2) *m ?K)))"
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF simr_mono[OF H Kshape_base_parts(3), unfolded simr_def]])
         apply (simp only: split_paired_all prod.case)
         apply (rule spec_retK[where n = 0])
         apply (cases "tval ?h")
         apply (simp add: hvrel_full_def hvrel_def shrel_full_def shrel_def rshape_end_def c Let_def split_beta)
        by (simp add: pe)
    next
      assume fk: "fk \<noteq> 2"
      have c: "rcab fk sc cs nc = None" using non fk by (simp add: rcab_def)
      show "doN { nd \<leftarrow> wenode TYPE('l); RETURN (nd, (?u, ?w, pa, qa, map Some bk, wm)) }
        \<le> SPECT (emb ?post (lift_acost ((ttime ?p + 2) *m ?K)))"
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF wenode_spec[OF K(8)]], hypsubst)
         apply (rule spec_retK[where n = 0])
         apply (simp add: rshape_end_def c Let_def shrel_full_def shrel_def wnab_def wnode_full_def ws(2))
        by simp
    qed
    have km: "nc < max_snat LENGTH('l)" using cut(2) npm by linarith
    show ?thesis
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF UM], hypsubst)
       apply (rule spec_bindK[OF WM], hypsubst)
       apply (rule spec_bindK[OF wfcuts_spec[OF cut(1) km cut(3,4) K(16,2)]])
       apply (rule spec_bindK[OF specc2_K[OF K(19)]], hypsubst)
       apply (rule br)
      using cut(2) np by linarith
  qed
  have price: "1 + (1 + (1 + (x + 8 + y + 1))) = x + 12 + y" for x y :: nat
    by presburger
  show ?thesis unfolding wshape_tail_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF as])
     apply (rule spec_bindK[OF specc2_K[OF K(19)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(19)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(20)]], hypsubst)
     apply (rule mif_K[OF side non K(13)])
    by (assumption+, subst price[of "8 * np" "2 * ttime ?p"], rule order_refl)
qed

theorem wshape_full_simr:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ok: "rws_ok (ua, wa, pa, qa, bk, ws)" and wsm: "wsr RK.K wm ws"
    and wm: "wmag B ws" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and bud: "ep ws + ttime (rshape Ps (ua, wa, pa, qa, bk, ws)) \<le> B"
  shows "simr (shrel_full RK.K Ps) Kshape (rshape Ps (ua, wa, pa, qa, bk, ws))
    (wshape TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
      cst mass btab L b D d B.bG B.bH B.hS B.bS B.lw B.bN N Ps (length Ps)
      (ua, wa, pa, qa, map Some bk, wm))"
proof -
  let ?np = "length Ps" and ?K = Kshape_base
  let ?p = "rshape Ps (ua, wa, pa, qa, bk, ws)"
  let ?T = "G.vol P"
  let ?u = "fold (\<lambda>v a. a[v := True]) Ps ua" and ?w = "fold (\<lambda>v a. a[v := True]) Ps wa"
  let ?c = "rcollect ?T Ps ?u ?w ?T ?T ws"
  let ?y = "tval ?c"
  define ws2 where "ws2 = snd (snd (snd ?y))"
  let ?ws2 = ws2
  let ?z = "rshape_end Ps pa qa bk ?y"
  let ?post = "\<lambda>r. shrel_full RK.K Ps r (tval ?p)"
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF Kshape_base_parts(1)]
  have w0: "cleared ua" "cleared wa" "zeroed pa" "zeroed qa" "emptied N bk" "ws_ok ws"
    using ok by (simp_all add: rws_ok_def)
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have PsN: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have TT: "sum_list (map ((!) mass) Ps) = ?T"
    using sum_list_distinct_conv_sum_set[OF dis] Ps(2) by (simp add: G.vol_def)
  have lP: "?np \<le> ?T" using card_le_vol[OF PN] distinct_card[OF dis] Ps(2) by simp
  have TV: "?T \<le> Tm" using G.vol_mono[OF P subset_refl] Tm by linarith
  note F = bconst_facts[OF C] and CF = shape_cube_fit[OF fit(1)]
  have nb: "?np \<le> B" using lP TV F(13) by linarith
  have npm: "?np < max_snat LENGTH('l)" "?T < max_snat LENGTH('l)" using nb TV F(13) CF(1) by linarith+
  have u0: "length ua = N" "\<forall>v<N. \<not> ua ! v" "length wa = N" "\<forall>v<N. \<not> wa ! v"
    using w0(1,2) by (simp_all add: cleared_def)
  note MU = fold_mark[OF u0(1) PsN, of True] and MW = fold_mark[OF u0(3) PsN, of True]
  have mu: "marked ?u = P" "marked ?w = P" using MU MW u0 PN Ps(2) by (auto simp: marked_def)
  note CO = rcollect_spec[OF P refl subset_refl subset_refl conjunct1[OF MU] conjunct1[OF MW] mu refl refl w0(6), of Ps,
      unfolded collect_ok_def]
  have al: "length (fst (snd ?y)) = N" "length (fst (snd (snd ?y))) = N"
    "marked (fst (snd ?y)) \<subseteq> P" "marked (fst (snd (snd ?y))) \<subseteq> P" "ws_ok (?ws2)"
    "collect_more P (band_allowance P Ps P P) ?np P P (fst ?y)" unfolding ws2_def using CO by blast+
  have vp: "tval ?p = tval ?z"
    and tp: "ttime ?p = 17 * ?np + 6 + ttime ?c + ttime ?z"
    using rshape_end_split[OF TT[symmetric] refl refl refl, where pa=pa and qa=qa and bk=bk and ws=ws] by simp_all
  have b0: "ep ws + ttime ?c + ?np + 2 \<le> B" and bc: "ep ws + ttime ?c \<le> B"
    using bud tp by linarith+
  have ep: "ep (?ws2) \<le> ep ws + ttime ?c"
    unfolding ws2_def using rcollect_mag[OF P refl C subset_refl subset_refl conjunct1[OF MU] conjunct1[OF MW] mu refl refl w0(6) wm bc] by blast
  have b1: "ep (?ws2) + ttime ?z \<le> B" using ep bud tp by linarith
  have sm: "blk_sb + for_it_cost \<le> 2 *m ?K" and mk: "blk_mk + for_it_cost \<le> 3 *m ?K"
    by (rule le_nK[OF K(17)], simp, rule le_nK[OF K(18)], simp)
  have exit: "for_exit_cost \<le> 1 *m ?K" using K(2) by (simp add: costmult_one)
  have ia: "\<forall>v\<in>set Ps. v < length mass" "\<forall>v\<in>set Ps. v < length ua" "\<forall>v\<in>set Ps. v < length wa"
    using ml u0 PsN by auto
  note SUM = wsum_simr[OF refl npm(1) ia(1) npm(2)[folded TT] sm exit, unfolded simr_def tick_simps TT]
  note UM = wmark_simr[OF refl npm(1) ia(2) mk exit, of True, unfolded simr_def tick_simps]
  note WM = wmark_simr[OF refl npm(1) ia(3) mk exit, of True, unfolded simr_def tick_simps]
  have A: "mop_oarray_new ?np \<le> SPECT (emb (\<lambda>r. r = replicate ?np None) (lift_acost ((?np + 1) *m ?K)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF K(10)]])
  have cuts: "\<forall>q<length (replicate ?np None). replicate ?np None ! q = None" by simp
  have sub: "marked ?u \<subseteq> P" "marked ?w \<subseteq> P" using mu by simp_all
  have vol: "?T = G.vol (marked ?u)" "?T = G.vol (marked ?w)" using mu by simp_all
  have cl: "?np \<le> length (replicate ?np None)" "length (replicate ?np None) \<le> B" using nb by simp_all
  note W = wcollect_spec_count[OF P sub conjunct1[OF MU] conjunct1[OF MW]
    vol w0(6) wsm refl C fit bt ml refl refl cl cuts b0]
  note COL = spec_weaken[OF W costmult_mono_right[OF Kshape_base_parts(2)]]
  have chain_arith:
    "2 * n + 1 + (3 * n + 1 + (3 * n + 1 + (n + 1 +
       (c + 2 * n + 3 + (8 * n + 12 + 2 * z))))) = 19 * n + 19 + c + 2 * z"
    for n c z :: nat by presburger
  have price_arith:
    "19 * n + 19 + c + 2 * z \<le> (17 * n + 6 + c + z) * 4"
    for n c z :: nat by presburger
  have price: "(19 * ?np + 19 + ttime ?c + 2 * ttime ?z) *m ?K \<le> ttime ?p *m Kshape"
    unfolding Kshape_def costmult_assoc tp
    by (rule costmult_mono_left[OF price_arith])
  show ?thesis
    unfolding wshape_split
    apply (rule simrI[OF _ price])
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF SUM], hypsubst)
     apply (rule spec_bindK[OF UM], hypsubst)
     apply (rule spec_bindK[OF WM], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF COL[folded ws2_def], where b = "8 * ?np + 12 + 2 * ttime ?z"])

    subgoal premises ax for unused1 unused2 unused3 unused4 x
    proof -
      obtain fk sc cs nc uc wc mc where xx: "x = (fk, sc, cs, nc, uc, wc, mc)"
        by (metis prod.exhaust)
      have a: "?y = (rcab fk sc cs nc, uc, wc, ?ws2) \<and> wsr RK.K mc (?ws2) \<and>
        nc \<le> ?np \<and> nc \<le> length cs \<and> length cs \<le> B \<and> (\<forall>q<nc. cs ! q \<noteq> None) \<and>
           (\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None)"
        using ax unfolding xx prod.case by assumption
      have yy: "?y = (rcab fk sc cs nc, uc, wc, ?ws2)" using a by blast
      have lu: "length uc = N" "length wc = N" "marked uc \<subseteq> P" "marked wc \<subseteq> P"
        using al(1-4) by (simp_all only: yy[THEN arg_cong[where f=fst]] fst_conv yy[THEN arg_cong[where f="fst \<circ> snd"], simplified] yy[THEN arg_cong[where f="fst \<circ> snd \<circ> snd"], simplified])
      have mo: "collect_more P (band_allowance P Ps P P) ?np P P (rcab fk sc cs nc)" using al(6) yy by (metis fst_conv)
      have ss: "wsr RK.K mc (?ws2)" "nc \<le> length cs" "nc \<le> ?np" "\<forall>q<nc. cs ! q \<noteq> None"
        "\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None" using a by blast+
      note T = wshape_tail_full_spec[OF P Ps refl lu al(5) ss(1) w0(3,4,5) ss(2-5) mo C fit ml b1[unfolded yy]]
      show ?thesis unfolding xx using T vp yy by simp
    qed
    by (subst chain_arith, rule order_refl)
qed

lemma shrel_full_forget: "shrel_full K Ps x y \<Longrightarrow> shrel K Ps x y"
  unfolding shrel_full_def by simp

lemmas wshape_full_llvm = llvm_costed_refinement[
  OF wshape_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wshape_full_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wnab_full_recover band_ram.wheavy_full_simr
      band_ram.wshape_full_simr band_ram.wshape_full_llvm}) then ()
  else error "The full Shape ownership proofs depend on an oracle"
\<close>

subsection \<open>The runtime lengths of the two layout tables\<close>

definition wnode_cards :: "wnode \<Rightarrow> nat \<times> nat" where
  "wnode_cards nd = (case nd of (ks,t,bi,os,w,bo) \<Rightarrow> (length ks,length os))"

fun rnode_cards :: "rnode \<Rightarrow> nat \<times> nat" where
  "rnode_cards (RNode Ps ks t bi os w bo) = (length ks,length os)"

lemma rnode_cards_wnab [simp]: "rnode_cards (wnab Ps nd) = wnode_cards nd"
  by (cases nd rule: prod_cases6) (simp add: wnab_def wnode_cards_def)

definition shape_cards :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "shape_cards fk nc = (if fk = 2 then (3,5) else if fk = 3 \<or> fk = 4 then (nc+1,2*nc+1) else (0,0))"

lemma shape_cards_ratio:
  "snd (shape_cards fk nc) \<le> 2 * fst (shape_cards fk nc) + 1"
  by (auto simp: shape_cards_def split: if_splits; presburger)

lemma dist_out_cards [simp]: "length (dist_out bk Ps os) = length os"
proof -
  have F: "length (fold (\<lambda>i a. a[i := v # a ! i]) js a) = length a" for v js a
    by (induction js arbitrary: a) simp_all
  show ?thesis by (induction Ps) (simp_all add: dist_out_def F)
qed

context band_ram
begin

lemma shrel_full_cards:
  "shrel_full RK.K Ps x y \<Longrightarrow> wnode_cards (fst x) = rnode_cards (fst y)"
  by (cases x; cases y) (simp add: shrel_full_def shrel_def split_beta)

lemma rhsets_cards [simp]: "rnode_cards (fst (tval (rhsets Ps T ps qs pa qa))) = (3,5)"
  unfolding rhsets_ghsets(1) ghsets_def by (simp only: prod.case tick_simps rnode_cards.simps, simp)

lemma rheavy_cards [simp]: "rnode_cards (fst (tval (rheavy Ps s u pa qa ws))) = (3,5)"
  unfolding rheavy_def by (cases ws rule: prod_cases4) (simp add: rhsets_cards)

lemma rside_cards [simp]: "rnode_cards (fst (tval (rside Ps sd zs R (u,v,pa,qa,bk,ws)))) = (length zs + 1,2 * length zs + 1)"
proof -
  let ?o = "fst (tval (distribute Ps (concat (map cut3 zs)) bk))"
  have n: "length (trip ?o) = length zs"
    by (simp add: distribute_def trip_len len_cut3)
  have k: "length (rkids sd (trip ?o) R) = length zs + 1"
    using ksF_len[of sd "trip ?o" R d] n by (simp add: ksF_def)
  have o: "length (routs sd (trip ?o) R) = 2 * length zs + 1"
    using osF_len[of sd "trip ?o" R] n by (simp add: osF_def)
  show ?thesis unfolding rside_band_def by (simp only: tick_simps fst_conv rnode_cards.simps length_map k o)
qed

lemma rshape_end_cards:
  "nc \<le> length cs \<Longrightarrow>
    rnode_cards (fst (tval (rshape_end Ps pa qa bk (rcab fk sc cs nc,u,v,ws)))) = shape_cards fk nc"
  unfolding rshape_end_def rcab_def shape_cards_def
  by (auto simp: Let_def split_beta split: if_splits)

end

subsection \<open>Retaining table lengths from the layout branch\<close>

definition wshape_count_words :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat,ecost) nrest" where
  "wshape_count_words TY fk nc = doN {
    ASSERT (5 < max_snat LENGTH('l) \<and> 2*nc+1 < max_snat LENGTH('l));
    hv \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 2;
    MIf hv (RETURN (3,5)) (doN {
      a \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 3;
      b \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 4;
      side \<leftarrow> SPECc2 ''or'' (\<or>) a b;
      MIf side (doN {
        k \<leftarrow> SPECc2 ''add'' (+) nc 1;
        m \<leftarrow> SPECc2 ''mul'' (*) 2 nc;
        no \<leftarrow> SPECc2 ''add'' (+) m 1;
        RETURN (k,no) }) (RETURN (0,0)) }) }"

sepref_register "wshape_count_words TYPE('l::len2)"

sepref_def wshape_count_words_impl is "uncurry (PR_CONST (wshape_count_words TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wshape_count_words_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wshape_count_words_spec:
  assumes fit: "5 < max_snat LENGTH('l::len2)" "2*nc+1 < max_snat LENGTH('l)"
  shows "wshape_count_words TYPE('l) fk nc \<le> SPECT
    (emb (\<lambda>r. r = shape_cards fk nc) (lift_acost (9 *m Kshape_base)))"
proof -
  let ?C = Kshape_base
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF Kshape_base_parts(1)]
  note Eq = K(19) and Or = K(20)
  let ?P = "\<lambda>r. r = shape_cards fk nc"
  let ?S = "doN { k \<leftarrow> SPECc2 ''add'' (+) nc 1; m \<leftarrow> SPECc2 ''mul'' (*) 2 nc;
    no \<leftarrow> SPECc2 ''add'' (+) m 1; RETURN (k,no) }"
  have S: "MIf (fk = 3 \<or> fk = 4) ?S (RETURN (0,0)) \<le>
    SPECT (emb ?P (lift_acost ((3 + 1) *m ?C)))" if F: "fk \<noteq> 2"
  proof (rule mif_K[OF _ _ K(13)])
    assume S: "fk = 3 \<or> fk = 4"
    show "?S \<le> SPECT (emb ?P (lift_acost (3 *m ?C)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
       apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
       apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
       apply (rule spec_retK[where n=0])
      using F S by (simp_all add: shape_cards_def)
  next
    assume S: "\<not> (fk = 3 \<or> fk = 4)"
    show "RETURN (0,0) \<le> SPECT (emb ?P (lift_acost (3 *m ?C)))"
      by (rule spec_retK) (use F S in \<open>simp add: shape_cards_def\<close>)
  qed
  let ?N = "doN { a \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 3; b \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 4;
    side \<leftarrow> SPECc2 ''or'' (\<or>) a b; MIf side ?S (RETURN (0,0)) }"
  have H: "MIf (fk = 2) (RETURN (3,5)) ?N \<le> SPECT (emb ?P (lift_acost ((7 + 1) *m ?C)))"
  proof (rule mif_K[OF _ _ K(13)])
    assume F: "fk = 2"
    show "RETURN (3,5) \<le> SPECT (emb ?P (lift_acost (7 *m ?C)))"
      by (rule spec_retK) (simp add: shape_cards_def F)
  next
    assume F: "fk \<noteq> 2"
    show "?N \<le> SPECT (emb ?P (lift_acost (7 *m ?C)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF specc2_K[OF Eq]], hypsubst)
       apply (rule spec_bindK[OF specc2_K[OF Eq]], hypsubst)
       apply (rule spec_bindK[OF specc2_K[OF Or]], hypsubst)
       apply (rule S[OF F])
      by simp
  qed
  show ?thesis unfolding wshape_count_words_def
    apply (rule spec_assertK[OF conjI[OF fit]])
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF Eq]], hypsubst)
     apply (rule H)
    by simp
qed

subsection \<open>Shape Tail Machine\<close>

abbreviation "uncurry23_shape f \<equiv> uncurry (uncurry (uncurry21 f))"

sepref_register "wshape_tail TYPE('l::len2)"

sepref_def wshape_tail_impl is "uncurry23_shape (PR_CONST (wshape_tail TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d
      *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l)) \<times>\<^sub>a snat_assn' TYPE('l)
          \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a wws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wshape_tail_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>A layout with explicit ownership-table lengths\<close>

type_synonym wsized_node = "nat \<times> nat \<times> wnode"

abbreviation "wsized_node_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a wnode_assn TY"

definition wshape_tail_sized where
  "wshape_tail_sized TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS lw bN Ps np pa qa bk x =
    (case x of (fk,sc,cs,k,ua,wa,wm) \<Rightarrow> doN {
      (nk,no) \<leftarrow> wshape_count_words TY fk k;
      (nd,ws) \<leftarrow> wshape_tail TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS lw bN Ps np pa qa bk
        (fk,sc,cs,k,ua,wa,wm);
      RETURN ((nk,no,nd),ws) })"
  for TY :: "'l::len2 itself"

definition wshape_sized :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wrws \<Rightarrow> (wsized_node \<times> wrws, ecost) nrest" where
  "wshape_sized TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D d g h hs bS lw bN n Ps np x =
   (case x of (ua, wa, pa, qa, bk, ws) \<Rightarrow> doN {
     T \<leftarrow> wsum TY mass Ps np;
     ua \<leftarrow> wmark TY Ps np True ua;
     wa \<leftarrow> wmark TY Ps np True wa;
     cs \<leftarrow> mop_oarray_new np;
     (fk, sc, cs, k, ua, wa, ws) \<leftarrow> wcollect TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np (ua, wa, T, T, ws, cs);
     wshape_tail_sized TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS lw bN Ps np pa qa bk
       (fk,sc,cs,k,ua,wa,ws) })"

sepref_register "wshape_sized TYPE('l::len2)"


sepref_register "wshape_tail_sized TYPE('l::len2)"

sepref_def wshape_tail_sized_impl is "uncurry23_shape (PR_CONST (wshape_tail_sized TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d
      *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l)) \<times>\<^sub>a snat_assn' TYPE('l)
          \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a wws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wshape_tail_sized_def
  by sepref

sepref_def wshape_sized_impl is "uncurry24 (PR_CONST (wshape_sized TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wrws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wsized_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wshape_sized_def
  by sepref

lemma wshape_sized_split:
"wshape_sized TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D d g h hs bS lw bN n Ps np (ua, wa, pa, qa, bk, ws) = doN {
     T \<leftarrow> wsum TY mass Ps np;
     ua \<leftarrow> wmark TY Ps np True ua;
     wa \<leftarrow> wmark TY Ps np True wa;
     cs \<leftarrow> mop_oarray_new np;
     x \<leftarrow> wcollect TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np (ua, wa, T, T, ws, cs);
     wshape_tail_sized TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS lw bN Ps np pa qa bk x }"
  unfolding wshape_sized_def wshape_tail_sized_def prod.case by (rule refl)

definition Kshape_sized :: "(char list,nat) acost" where "Kshape_sized = 5 *m Kshape_base"

context band_ram
begin

definition shrel_full_sized where
  "shrel_full_sized K Ps x y \<longleftrightarrow> (case x of ((nk,no,nd),ws) \<Rightarrow>
    shrel_full K Ps (nd,ws) y \<and> (nk,no) = wnode_cards nd \<and> no \<le> 2*nk+1)"

lemma shrel_full_sized_view:
  assumes H: "shrel_full_sized K Ps ((nk,no,nd),(mua,mwa,mpa,mqa,mbk,mws))
    (RNode Ps' ks t bi os w bo,(ua,wa,pa,qa,bk,ws))"
  shows "Ps' = Ps" "nk = length ks" "no = length os" "no \<le> 2*nk+1"
    "nd = (map Some ks,t,bi,map (\<lambda>(z,vs). Some ((case z of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j),vs)) os,w,bo)"
    "(mua,mwa,mpa,mqa,mbk) = (ua,wa,pa,qa,map Some bk)" "wsr K mws ws"
proof -
  note A = H[unfolded shrel_full_sized_def shrel_full_def shrel_def prod.case fst_conv]
  have D: "wnab Ps nd = RNode Ps' ks t bi os w bo" using A by simp
  show p: "Ps' = Ps" using D by (cases nd rule: prod_cases6) (simp add: wnab_def)
  have F: "wnode_full nd" using A by simp
  show N: "nd = (map Some ks,t,bi,map (\<lambda>(z,vs). Some ((case z of None \<Rightarrow> 0 | Some j \<Rightarrow> Suc j),vs)) os,w,bo)"
    by (rule wnab_full_recover[OF F D[unfolded p]])
  show "nk = length ks" "no = length os" "no \<le> 2*nk+1"
    using A unfolding N by (simp_all add: wnode_cards_def)
  show "(mua,mwa,mpa,mqa,mbk) = (ua,wa,pa,qa,map Some bk)" "wsr K mws ws" using A by simp_all
qed

lemma wshape_tail_sized_spec:
assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and np: "np = length Ps"
    and arr: "length ua = N" "length wa = N" "marked ua \<subseteq> P" "marked wa \<subseteq> P"
    and ws: "ws_ok ws" "wsr RK.K wm ws" and ini: "zeroed pa" "zeroed qa" "emptied N bk"
    and cut: "nc \<le> length cs" "nc \<le> np" "\<forall>q<nc. cs ! q \<noteq> None"
      "\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None"
    and mo: "collect_more P al np P P (rcab fk sc cs nc)" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and ml: "length mass = N"
    and bud: "ep ws + ttime (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws)) \<le> B"
  shows "wshape_tail_sized TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
    cst mass D d B.bG B.bH B.hS B.bS B.lw B.bN Ps np pa qa (map Some bk) (fk, sc, cs, nc, ua, wa, wm)
    \<le> SPECT (emb
      (\<lambda>x. shrel_full_sized RK.K Ps x (tval (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws))))
      (lift_acost ((9 + (8 * np + 12 + 2 * ttime (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws)))) *m Kshape_base)))"
proof -
  let ?p = "rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws)"
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have "np = card P" using np Ps(2) distinct_card[OF dis] by simp
  also have "\<dots> \<le> card {..<N}" by (rule card_mono[OF finite_lessThan PN])
  finally have n: "np \<le> N" by simp
  have nb: "N \<le> B" using bconst_facts(3)[OF C] .
  have cfit: "5 < max_snat LENGTH('l)" "2*nc+1 < max_snat LENGTH('l)"
    using shape_cube_fit[OF fit(1)] cut(2) n nb by linarith+
  note W = wshape_tail_full_spec[OF P Ps np arr ws ini cut mo C fit ml bud]
  have rc: "rnode_cards (fst (tval ?p)) = shape_cards fk nc" by (rule rshape_end_cards[OF cut(1)])
  let ?F = "wshape_tail TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
    cst mass D d B.bG B.bH B.hS B.bS B.lw B.bN Ps np pa qa (map Some bk) (fk,sc,cs,nc,ua,wa,wm)"
  let ?z = "shape_cards fk nc"
  let ?b = "8 * np + 12 + 2 * ttime ?p"
  let ?P = "\<lambda>x. shrel_full_sized RK.K Ps x (tval ?p)"
  have Cont: "doN { (nd,w) \<leftarrow> ?F; RETURN ((fst ?z,snd ?z,nd),w) } \<le>
      SPECT (emb ?P (lift_acost (?b *m Kshape_base)))"
    apply (rule spec_moreK, rule spec_bindK[OF W, where b=0])
    subgoal for y
    proof -
      assume Y: "shrel_full RK.K Ps y (tval ?p)"
      obtain nd ww where yy: "y = (nd,ww)" by (cases y)
      have c: "shape_cards fk nc = wnode_cards nd" using shrel_full_cards[OF Y] rc unfolding yy by simp
      have Q: "shrel_full_sized RK.K Ps ((fst ?z,snd ?z,nd),ww) (tval ?p)"
        using Y[unfolded yy] c shape_cards_ratio[of fk nc]
        by (simp add: shrel_full_sized_def)
      show "(case y of (nd,w) \<Rightarrow> RETURN ((fst ?z,snd ?z,nd),w)) \<le>
        SPECT (emb ?P (lift_acost (0 *m Kshape_base)))" unfolding yy prod.case
        by (rule spec_retK, rule Q)
    qed
    by simp
  show ?thesis unfolding wshape_tail_sized_def prod.case
  proof (rule spec_bindK[OF wshape_count_words_spec[OF cfit]])
    fix z assume z: "z = ?z"
    show "(case z of (nk,no) \<Rightarrow> doN { (nd,w) \<leftarrow> ?F; RETURN ((nk,no,nd),w) }) \<le>
      SPECT (emb ?P (lift_acost (?b *m Kshape_base)))"
      unfolding z split_beta by (rule Cont[unfolded split_beta])
  qed
qed

theorem wshape_sized_simr:
assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ok: "rws_ok (ua, wa, pa, qa, bk, ws)" and wsm: "wsr RK.K wm ws"
    and wm: "wmag B ws" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and bud: "ep ws + ttime (rshape Ps (ua, wa, pa, qa, bk, ws)) \<le> B"
  shows "simr (shrel_full_sized RK.K Ps) Kshape_sized (rshape Ps (ua, wa, pa, qa, bk, ws))
    (wshape_sized TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False)
      cst mass btab L b D d B.bG B.bH B.hS B.bS B.lw B.bN N Ps (length Ps)
      (ua, wa, pa, qa, map Some bk, wm))"
proof -
  let ?np = "length Ps" and ?K = Kshape_base
  let ?p = "rshape Ps (ua, wa, pa, qa, bk, ws)"
  let ?T = "G.vol P"
  let ?u = "fold (\<lambda>v a. a[v := True]) Ps ua" and ?w = "fold (\<lambda>v a. a[v := True]) Ps wa"
  let ?c = "rcollect ?T Ps ?u ?w ?T ?T ws"
  let ?y = "tval ?c"
  define ws2 where "ws2 = snd (snd (snd ?y))"
  let ?ws2 = ws2
  let ?z = "rshape_end Ps pa qa bk ?y"
  let ?post = "\<lambda>r. shrel_full_sized RK.K Ps r (tval ?p)"
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF Kshape_base_parts(1)]
  have w0: "cleared ua" "cleared wa" "zeroed pa" "zeroed qa" "emptied N bk" "ws_ok ws"
    using ok by (simp_all add: rws_ok_def)
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have PsN: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have TT: "sum_list (map ((!) mass) Ps) = ?T"
    using sum_list_distinct_conv_sum_set[OF dis] Ps(2) by (simp add: G.vol_def)
  have lP: "?np \<le> ?T" using card_le_vol[OF PN] distinct_card[OF dis] Ps(2) by simp
  have TV: "?T \<le> Tm" using G.vol_mono[OF P subset_refl] Tm by linarith
  note F = bconst_facts[OF C] and CF = shape_cube_fit[OF fit(1)]
  have nb: "?np \<le> B" using lP TV F(13) by linarith
  have npm: "?np < max_snat LENGTH('l)" "?T < max_snat LENGTH('l)" using nb TV F(13) CF(1) by linarith+
  have u0: "length ua = N" "\<forall>v<N. \<not> ua ! v" "length wa = N" "\<forall>v<N. \<not> wa ! v"
    using w0(1,2) by (simp_all add: cleared_def)
  note MU = fold_mark[OF u0(1) PsN, of True] and MW = fold_mark[OF u0(3) PsN, of True]
  have mu: "marked ?u = P" "marked ?w = P" using MU MW u0 PN Ps(2) by (auto simp: marked_def)
  note CO = rcollect_spec[OF P refl subset_refl subset_refl conjunct1[OF MU] conjunct1[OF MW] mu refl refl w0(6), of Ps,
      unfolded collect_ok_def]
  have al: "length (fst (snd ?y)) = N" "length (fst (snd (snd ?y))) = N"
    "marked (fst (snd ?y)) \<subseteq> P" "marked (fst (snd (snd ?y))) \<subseteq> P" "ws_ok (?ws2)"
    "collect_more P (band_allowance P Ps P P) ?np P P (fst ?y)" unfolding ws2_def using CO by blast+
  have vp: "tval ?p = tval ?z"
    and tp: "ttime ?p = 17 * ?np + 6 + ttime ?c + ttime ?z"
    using rshape_end_split[OF TT[symmetric] refl refl refl, where pa=pa and qa=qa and bk=bk and ws=ws] by simp_all
  have b0: "ep ws + ttime ?c + ?np + 2 \<le> B" and bc: "ep ws + ttime ?c \<le> B"
    using bud tp by linarith+
  have ep: "ep (?ws2) \<le> ep ws + ttime ?c"
    unfolding ws2_def using rcollect_mag[OF P refl C subset_refl subset_refl conjunct1[OF MU] conjunct1[OF MW] mu refl refl w0(6) wm bc] by blast
  have b1: "ep (?ws2) + ttime ?z \<le> B" using ep bud tp by linarith
  have sm: "blk_sb + for_it_cost \<le> 2 *m ?K" and mk: "blk_mk + for_it_cost \<le> 3 *m ?K"
    by (rule le_nK[OF K(17)], simp, rule le_nK[OF K(18)], simp)
  have exit: "for_exit_cost \<le> 1 *m ?K" using K(2) by (simp add: costmult_one)
  have ia: "\<forall>v\<in>set Ps. v < length mass" "\<forall>v\<in>set Ps. v < length ua" "\<forall>v\<in>set Ps. v < length wa"
    using ml u0 PsN by auto
  note SUM = wsum_simr[OF refl npm(1) ia(1) npm(2)[folded TT] sm exit, unfolded simr_def tick_simps TT]
  note UM = wmark_simr[OF refl npm(1) ia(2) mk exit, of True, unfolded simr_def tick_simps]
  note WM = wmark_simr[OF refl npm(1) ia(3) mk exit, of True, unfolded simr_def tick_simps]
  have A: "mop_oarray_new ?np \<le> SPECT (emb (\<lambda>r. r = replicate ?np None) (lift_acost ((?np + 1) *m ?K)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF K(10)]])
  have cuts: "\<forall>q<length (replicate ?np None). replicate ?np None ! q = None" by simp
  have sub: "marked ?u \<subseteq> P" "marked ?w \<subseteq> P" using mu by simp_all
  have vol: "?T = G.vol (marked ?u)" "?T = G.vol (marked ?w)" using mu by simp_all
  have cl: "?np \<le> length (replicate ?np None)" "length (replicate ?np None) \<le> B" using nb by simp_all
  note W = wcollect_spec_count[OF P sub conjunct1[OF MU] conjunct1[OF MW]
    vol w0(6) wsm refl C fit bt ml refl refl cl cuts b0]
  note COL = spec_weaken[OF W costmult_mono_right[OF Kshape_base_parts(2)]]
  have chain_arith:
    "2 * n + 1 + (3 * n + 1 + (3 * n + 1 + (n + 1 +
       (c + 2 * n + 3 + (9 + (8 * n + 12 + 2 * z)))))) = 19 * n + 28 + c + 2 * z"
    for n c z :: nat by presburger
  have price_arith:
    "19 * n + 28 + c + 2 * z \<le> (17 * n + 6 + c + z) * 5"
    for n c z :: nat by presburger
  have price: "(19 * ?np + 28 + ttime ?c + 2 * ttime ?z) *m ?K \<le> ttime ?p *m Kshape_sized"
    unfolding Kshape_sized_def costmult_assoc tp
    by (rule costmult_mono_left[OF price_arith])
  show ?thesis
    unfolding wshape_sized_split
    apply (rule simrI[OF _ price])
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF SUM], hypsubst)
     apply (rule spec_bindK[OF UM], hypsubst)
     apply (rule spec_bindK[OF WM], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF COL[folded ws2_def], where b = "9 + (8 * ?np + 12 + 2 * ttime ?z)"])

    subgoal premises ax for unused1 unused2 unused3 unused4 x
    proof -
      obtain fk sc cs nc uc wc mc where xx: "x = (fk, sc, cs, nc, uc, wc, mc)"
        by (metis prod.exhaust)
      have a: "?y = (rcab fk sc cs nc, uc, wc, ?ws2) \<and> wsr RK.K mc (?ws2) \<and>
        nc \<le> ?np \<and> nc \<le> length cs \<and> length cs \<le> B \<and> (\<forall>q<nc. cs ! q \<noteq> None) \<and>
           (\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None)"
        using ax unfolding xx prod.case by assumption
      have yy: "?y = (rcab fk sc cs nc, uc, wc, ?ws2)" using a by blast
      have lu: "length uc = N" "length wc = N" "marked uc \<subseteq> P" "marked wc \<subseteq> P"
        using al(1-4) by (simp_all only: yy[THEN arg_cong[where f=fst]] fst_conv yy[THEN arg_cong[where f="fst \<circ> snd"], simplified] yy[THEN arg_cong[where f="fst \<circ> snd \<circ> snd"], simplified])
      have mo: "collect_more P (band_allowance P Ps P P) ?np P P (rcab fk sc cs nc)" using al(6) yy by (metis fst_conv)
      have ss: "wsr RK.K mc (?ws2)" "nc \<le> length cs" "nc \<le> ?np" "\<forall>q<nc. cs ! q \<noteq> None"
        "\<forall>q. nc \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None" using a by blast+
      note T = wshape_tail_sized_spec[OF P Ps refl lu al(5) ss(1) w0(3,4,5) ss(2-5) mo C fit ml b1[unfolded yy]]
      show ?thesis unfolding xx using T vp yy by simp
    qed
    by (subst chain_arith, rule order_refl)
qed

lemmas wshape_sized_llvm = llvm_costed_refinement[
  OF wshape_sized_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wshape_sized_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.shrel_full_sized_view
      band_ram.wshape_sized_simr band_ram.wshape_sized_llvm}) then ()
  else error "The sized Shape refinement depends on an oracle"
\<close>

subsection \<open>Running the sized layout with the recursive configuration\<close>

definition wbshape_lw :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "wbshape_lw TY dd bn = doN {
    ASSERT (4 < max_snat LENGTH('l) \<and> 4 * bn < max_snat LENGTH('l) \<and> 0 < bn);
    den \<leftarrow> SPECc2 ''mul'' (*) 4 bn;
    ASSERT (den \<noteq> 0);
    SPECc2 ''udiv'' (div) dd den }"

definition wbshape_run :: "'l::len2 itself \<Rightarrow> wb_config \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wrws \<Rightarrow> (wb_exec_node \<times> wrws,ecost) nrest" where
  "wbshape_run TY cfg vs n d dd xw =
    (case cfg of ((st1,to1,eid1,cst),(st2,to2,eid2),(lt,ms,btab),(r,L,b,N),(g,h,hs,bS,bN)) \<Rightarrow> doN {
      lw \<leftarrow> wbshape_lw TY dd bN;
      wshape_sized TY r lt st1 to1 eid1 st2 to2 eid2 cst ms btab L b dd d g h hs bS lw bN N vs n xw })"

sepref_register "wbshape_lw TYPE('l::len2)" "wbshape_run TYPE('l::len2)"

sepref_def wbshape_lw_impl is "uncurry (PR_CONST (wbshape_lw TYPE('l::len2)))"
  :: "(wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wbcw TYPE('l)"
  unfolding PR_CONST_def wbshape_lw_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wbshape_run_impl is "uncurry5 (PR_CONST (wbshape_run TYPE('l::len2)))"
  :: "(wb_config_assn TYPE('l))\<^sup>k *\<^sub>a (wbcv TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wrws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_exec_node_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wbshape_run_def
  by sepref

definition Kwbshape_lw :: "(char list,nat) acost" where
  "Kwbshape_lw = cost ''mul'' 1 + cost ''udiv'' 1"

lemma wbshape_lw_spec:
  assumes n: "4 < max_snat LENGTH('l::len2)" "4 * bn < max_snat LENGTH('l)" "0 < bn"
  shows "wbshape_lw TYPE('l) dd bn \<le> SPECT
    (emb (\<lambda>r. r = dd div (4 * bn)) (lift_acost Kwbshape_lw))"
  unfolding wbshape_lw_def Kwbshape_lw_def
  apply (rule spec_assertK[OF conjI[OF n(1) conjI[OF n(2,3)]]])
  apply (rule spec_bind[OF specc2_spec], hypsubst)
  apply (rule spec_assertK)
   using n(3) apply simp
  by (rule specc2_spec)

definition Kwbshape :: "(char list,nat) acost" where "Kwbshape = Kwbshape_lw + Kshape_sized"

lemma wfR2_Kwbshape: "wfR2 Kwbshape"
proof -
  have s: "wfR2 Ks"
    unfolding Ks_def blk_fresh_def blk_short_def blk_settle_def blk_cond_def blk_dcond_def blk_init_def
      for_it_cost_def for_exit_cost_def dpush_acost_def Kdyn_def
    by (simp add: wfR2_Kx wfR2_costmult)
  have t: "wfR2 Kt"
    unfolding Kt_def Reader_W.Kd_def Reader_W.Kc_def blk_cst_def blk_dc_def blk_db_def blk_tr_def blk_ds_def
    by (simp add: s wfR2_Kp)
  have w: "wfR2 Kw"
    unfolding Kw_def Kcl_def Collect_W.blk_cb_def Collect_W.blk_cut_def Collect_W.blk_hv_def
      blk_cc_def Ku_def for_it_cost_def for_exit_cost_def
    by (simp add: t wfR2_blk_kb wfR2_blk_um)
  have h: "wfR2 Kh"
    unfolding Kh_def for_it_cost_def for_exit_cost_def
    by (simp add: s wfR2_Khs wfR2_blk_sb wfR2_blk_mk)
  show ?thesis unfolding Kwbshape_def Kwbshape_lw_def Kshape_sized_def Kshape_base_def
    by (simp add: wfR2_Kshape0 w h wfR2_costmult)
qed

context band_word_ram
begin

text \<open>Only the light width depends on the local diameter. The five
other shape parameters are computed from the common scale and its bit
parameter, so the recursive calls can all share this configuration.\<close>

definition wb_config_of :: wb_config where
  "wb_config_of = (let g = 2^(2*bb+4); h = bhf bL g; bn = bnk bL bb g (2^(7*bb)) in
    ((st True,to True,eid True,cst),(st False,to False,eid False),(lt,ms,btab),
      (r,bL,bb,N),(g,h,4*g*h,4*g*bn,bn)))"

abbreviation "wb_shape_counted d vs xw \<equiv>
  band_ram.rshape ms bL N st to eid cl (d div 64) d bb r lt btab vs xw"

lemma wb_config_at:
  assumes d: "2 \<le> d" "d \<le> 4 * N"
  shows "wb_config_of = ((st True,to True,eid True,cst),(st False,to False,eid False),(lt,ms,btab),
      (r,bL,bb,N),(band_divider.bG bb,band_divider.bH bL bb,band_divider.hS bL bb,
      band_divider.bS bL bb,band_divider.bN bL bb))"
proof -
  interpret Rd: band_ram V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF d])
  show ?thesis unfolding wb_config_of_def Let_def by (simp only: Rd.band_flat)
qed

theorem wbshape_run_simr:
  assumes d: "2 \<le> d" "d \<le> 4 * N"
    and P: "set vs \<subseteq> V" "sorted_wrt (<) vs"
    and ok: "band_ram.rws_ok N r k w (ua,wa,pa,qa,bk,ws)" and m: "wsr RK.K wm ws"
    and W: "band_ram.wmag B ws" and C: "BC B"
    and fit: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
    and bud: "band_ram.ep ws + ttime (wb_shape_counted d vs (ua,wa,pa,qa,bk,ws)) \<le> B"
  shows "simr (band_ram.shrel_full_sized RK.K vs) Kwbshape
    (wb_shape_counted d vs (ua,wa,pa,qa,bk,ws))
    (wbshape_run TYPE('l) wb_config_of vs (length vs) d (d div 64) (ua,wa,pa,qa,map Some bk,wm))"
proof -
  interpret Rd: band_ram V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF d])
  let ?T = "wb_shape_counted d vs (ua,wa,pa,qa,bk,ws)"
  have cb: "Rd.bconst B" using C d by (simp add: BC_def)
  have pos: "0 < Rd.B.bN" by (rule Rd.B.params_pos(2))
  have cap: "4 < max_snat LENGTH('l)" "4 * Rd.B.bN < max_snat LENGTH('l)"
    using shape_cube_fit[OF fit(1)] Rd.bconst_facts(12)[OF cb] by linarith+
  note L = wbshape_lw_spec[OF cap pos, of "d div 64", folded Rd.B.lw_def]
  note S = Rd.wshape_sized_simr[OF P refl ok m W cb fit bt ml bud, unfolded simr_def]
  have price: "1 \<le> ttime ?T"
    unfolding Rd.rshape_def prod.case tick_simps by simp
  have C': "Kwbshape_lw \<le> ttime ?T *m Kwbshape_lw"
    using costmult_mono_left[OF price, of Kwbshape_lw] by (simp only: costmult_one)
  show ?thesis
  proof (rule simrI[where C = "Kwbshape_lw + ttime ?T *m Kshape_sized"])
    show "wbshape_run TYPE('l) wb_config_of vs (length vs) d (d div 64) (ua,wa,pa,qa,map Some bk,wm)
      \<le> SPECT (emb (\<lambda>r. band_ram.shrel_full_sized RK.K vs r (tval ?T))
        (lift_acost (Kwbshape_lw + ttime ?T *m Kshape_sized)))"
      unfolding wbshape_run_def wb_config_at[OF d] prod.case
      apply (rule spec_bind[OF L], hypsubst)
      by (rule S)
    show "Kwbshape_lw + ttime ?T *m Kshape_sized \<le> ttime ?T *m Kwbshape"
      unfolding Kwbshape_def costmult_add_distrib by (rule acost_add_mono_nat[OF C' acost_le_refl])
  qed
qed

lemmas wbshape_run_llvm = llvm_costed_refinement[
  OF wbshape_run_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wbshape_run_simr[unfolded simr_def]]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wfR2_Kwbshape band_word_ram.wbshape_run_simr band_word_ram.wbshape_run_llvm}) then ()
  else error "The recursive Band layout depends on an oracle"
\<close>

subsection \<open>Executing the child loop and the two band merges\<close>

definition wbex_finish :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat)
  \<Rightarrow> (bool \<times> cp_children \<times> (nat \<times> nat list) option list) \<Rightarrow> wb_workspace
  \<Rightarrow> (wb_exec_out,ecost) nrest" where
  "wbex_finish TY Ps np dims z W = (case (dims,z,W) of ((nk,no,bi,bo),(ok,cs,outs),((gr,rgr,tb,sc,defs),xw,mw)) \<Rightarrow>
    MIf ok
      (doN {
         (_,outs) \<leftarrow> wflat_outer TY no outs;
         (ok,ls,mw) \<leftarrow> wb_inner TY gr Ps np nk no bi bo (cs,outs) mw;
         RETURN (ok,ls,((gr,rgr,tb,sc,defs),xw,mw)) })
      (doN {
         _ \<leftarrow> wouter_drop TY no outs;
         mop_oarray_free cs;
         ls \<leftarrow> wmsetup_labels TY 0;
         RETURN (False,ls,((gr,rgr,tb,sc,defs),xw,mw)) }))"

definition wb_execute :: "'l::len2 itself \<Rightarrow> wb_workspace wbsolve_callback \<Rightarrow> nat list
  \<Rightarrow> nat \<Rightarrow> wb_exec_node \<Rightarrow> wb_workspace \<Rightarrow> (wb_exec_out,ecost) nrest" where
  "wb_execute TY H Ps np nd W = (case nd of (nk,no,ks,t,bi,outs,wd,bo) \<Rightarrow> doN {
     (_,todo) \<leftarrow> wflat_children TY nk ks;
     (ok,cs,W) \<leftarrow> wbsolve_kids TY H nk todo W;
     wbex_finish TY Ps np (nk,no,bi,bo) (ok,cs,outs) W })"

sepref_register "wbex_finish TYPE('l::len2)"

sepref_def wbex_finish_impl is "uncurry4 (PR_CONST (wbex_finish TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
     *\<^sub>a (wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l) \<times>\<^sub>a wbcw TYPE('l))\<^sup>k
     *\<^sub>a (bool1_assn \<times>\<^sub>a cpcs_assn TYPE('l) \<times>\<^sub>a eoarray_assn (wbcw TYPE('l) \<times>\<^sub>a vs_assn TYPE('l)))\<^sup>d
     *\<^sub>a (wb_workspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_exec_out_assn TYPE('l)"
  unfolding PR_CONST_def wbex_finish_def fst_conv
  apply (annot_snat_const "TYPE('l)")
  by sepref


context
  fixes H :: "wb_workspace wbsolve_callback" and HI
  assumes H_rule [sepref_fr_rules]:
    "(uncurry3 HI, uncurry3 (PR_CONST H)) \<in>
      (mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
      *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wb_workspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a
      mnat_assn TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l) \<times>\<^sub>a wb_workspace_assn TYPE('l)"
begin

lemmas wb_execute_kids_refine[sepref_fr_rules] = wbsolve_kids_impl.refine[OF H_rule]

sepref_register "wb_execute TYPE('l::len2) H" "wbsolve_kids TYPE('l::len2) H"

sepref_def wb_execute_impl is "uncurry3 (PR_CONST (wb_execute TYPE('l::len2) H))"
  :: "(mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wb_exec_node_assn TYPE('l))\<^sup>d
     *\<^sub>a (wb_workspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wb_exec_out_assn TYPE('l)"
  unfolding PR_CONST_def wb_execute_def by sepref

end

subsection \<open>Band Rec Relation\<close>

definition wbws_rel :: "nat \<Rightarrow> wb_config \<Rightarrow> band_word_ram.bws \<Rightarrow> wb_workspace \<Rightarrow> bool" where
  "wbws_rel K c W m \<longleftrightarrow> (case (W,m) of
     (((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq),(cfg,(mu,mv,mp,mq,mk,ms),mb',ix',mm',sq'))
      \<Rightarrow> cfg = c \<and> (mu,mv,mp,mq,mk) = (ua,wa,pa,qa,map Some bk) \<and> wsr K ms ws
        \<and> (mb',ix',mm',sq') = (mb,ix,wmarked mm,sq))"

definition wbws_fail :: "wb_config \<Rightarrow> wb_workspace \<Rightarrow> bool" where
  "wbws_fail cfg W \<longleftrightarrow> fst W = cfg"

definition wb_exec_rel :: "nat \<Rightarrow> wb_config \<Rightarrow> wb_exec_out \<Rightarrow> mresult \<times> band_word_ram.bws \<Rightarrow> bool" where
  "wb_exec_rel K cfg r x \<longleftrightarrow> (case (r,x) of ((ok,ls,W),(s,S)) \<Rightarrow>
     mround_result (ok,ls) = s \<and> (if ok then wbws_rel K cfg S W else wbws_fail cfg W))"

lemma wbws_rel_fail: "wbws_rel K cfg W m \<Longrightarrow> wbws_fail cfg m"
  by (cases W; cases m) (auto simp: wbws_rel_def wbws_fail_def split: prod.splits)

lemma wbws_view:
  assumes "wbws_rel K cfg ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq) m"
  obtains wm where "m = (cfg,(ua,wa,pa,qa,map Some bk,wm),mb,ix,wmarked mm,sq)" "wsr K wm ws"
  using assms by (cases m) (auto simp: wbws_rel_def split: prod.splits)

subsection \<open>Band Exec Finish\<close>

definition Kbfinish :: "(char list,nat) acost" where
  "Kbfinish = Kflat_all + (Kbinner + (Kouter_drop + (cost'_narray_new 0 + cost ''if'' 1)))"

lemma Kbfinish_parts:
  "Kflat_all \<le> Kbfinish" "Kbinner \<le> Kbfinish" "Kouter_drop \<le> Kbfinish"
  "cost'_narray_new 0 \<le> Kbfinish" "cost ''if'' 1 \<le> Kbfinish"
  unfolding Kbfinish_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kbfinish: "wfR2 Kbfinish"
  unfolding Kbfinish_def by (simp add: wfR2_Kflat_all wfR2_Kbinner wfR2_Kouter_drop)

abbreviation "wb_outer_raw os \<equiv> map (\<lambda>z. Some (wbout_tag (fst z),snd z)) os"


lemma wbex_finish_bad_exact:
  assumes I: "wbws_fail cfg w"
    and n: "length outs < max_snat LENGTH('l::len2)"
  shows "wbex_finish TYPE('l) Ps np (nk,length outs,bi,bo) (False,[],wb_outer_raw outs) w \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel K cfg r (NegCycle,W))
      (lift_acost ((length outs + 3) *m Kbfinish)))"
proof -
  obtain gr rgr tb sc defs xw mw where w: "w = ((gr,rgr,tb,sc,defs),xw,mw)" by (cases w) auto
  have g: "(gr,rgr,tb,sc,defs) = cfg" using I unfolding w by (simp add: wbws_fail_def)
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
  let ?E = "\<lambda>r. wb_exec_rel K cfg r (NegCycle,W)"
  have V: "wbex_finish TYPE('l) Ps np (nk,?m,bi,bo) (False,[],wb_outer_raw outs) w \<le>
    SPECT (emb ?E (lift_acost (((?a + (0+(1+0))) + 1) *m ?C)))"
    unfolding w wbex_finish_def prod.case
    apply (rule mif_K[OF _ _ Kbfinish_parts(5)], simp)
    apply (rule spec_bindK[OF D])
    apply (rule spec_bindK[OF oarray_free_K], simp)
    apply (rule spec_bindK[OF A], hypsubst)
    by (rule spec_retK[where n=0]) (simp add: wb_exec_rel_def wbws_fail_def mround_result_def g)
  show ?thesis by (rule spec_moreK[OF V]) presburger
qed

lemma wbex_finish_bad:
  assumes I: "wbws_fail cfg w"
    and n: "length outs < max_snat LENGTH('l::len2)" "length outs \<le> 2 * nk + 1"
  shows "wbex_finish TYPE('l) Ps np (nk,length outs,bi,bo) (False,[],wb_outer_raw outs) w \<le>
    SPECT (emb (\<lambda>r. wb_exec_rel K cfg r (NegCycle,W))
      (lift_acost ((4 * (nk+1)) *m Kbfinish)))"
  by (rule spec_moreK[OF wbex_finish_bad_exact[OF I n(1)]]) (use n(2) in presburger)

context band_word_ram
begin

theorem wbex_finish_good:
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
    SPECT (emb (\<lambda>r. wb_exec_rel K cfg r (tval (rinner Ps ks bi outs bo rs W)))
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
  let ?R = "\<lambda>r. wb_exec_rel K cfg r (tval ?T)"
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
  have post: "?R (ok,ls,(cfg,?wr,mw))" if "wb_router_result (ua,wa,pa,qa,bk,ws) (ok,ls,mw) (tval ?T)" for ok ls mw
    using that wm by (cases mw; cases "tval ?T")
      (auto simp: wb_router_result_def wb_exec_rel_def wbws_rel_def wbws_fail_def split: prod.splits)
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

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wbex_finish_bad_exact wbex_finish_bad band_word_ram.wbex_finish_good}) then ()
  else error "The Band finish proofs depend on an oracle"
\<close>

subsection \<open>Authorized callbacks for the Band child loop\<close>

context band_word_ram
begin

definition wbsk_auth_inv :: "(nat \<Rightarrow> bws \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    (nat list \<Rightarrow> nat \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick) \<Rightarrow>
    (nat list \<times> nat) list \<Rightarrow> bws \<Rightarrow> nat \<Rightarrow> 'w wbsolve_kid_state \<Rightarrow> bool" where
  "wbsk_auth_inv Q F solve ks W i s \<longleftrightarrow> (case s of (ok, fail_idx, todo, out, wm) \<Rightarrow>
    let q = (if ok then i else fail_idx);
        r0 = wbsk_value solve ks W q
    in todo = replicate i None @ drop i (wbsolve_rows ks) \<and>
       (\<not> ok \<longrightarrow> q < i \<and> fst (tval (wbsk_call solve ks W q)) = NegCycle) \<and>
       NegCycle \<notin> set (fst r0) \<and>
       out = cp_children_of (wbsk_children (take q ks) (fst r0)) @ replicate (length ks - q) None \<and>
       (if ok then Q i (snd r0) wm else F q wm))"

text \<open>The callback is authorized only on a live counted prefix. The indexed
  assertion can include both an exact workspace relation and the epoch budget
  available to the next recursive call. If a child fails, the machine
  retains only a caller-supplied predicate on its owned workspace.\<close>

abbreviation "wbsk_auth_correct Q F solve H C ks W \<equiv>
    \<forall>i<length ks. \<forall>wm. NegCycle \<notin> set (fst (wbsk_value solve ks W i)) \<longrightarrow>
      Q i (snd (wbsk_value solve ks W i)) wm \<longrightarrow>
       H (fst (ks ! i)) (length (fst (ks ! i))) (snd (ks ! i)) wm \<le> SPECT
         (emb (\<lambda>(vs',ok,ls,w'). vs' = fst (ks ! i) \<and> mround_result (ok,ls) = fst (tval (wbsk_call solve ks W i))
              \<and> (if ok then Q (Suc i) (snd (wbsk_value solve ks W (Suc i))) w' else F i w'))
           (lift_acost (ttime (wbsk_call solve ks W i) *m C)))"

lemma wbsk_auth_step_spec:
  assumes i: "i < length ks" and C: "Kbsolve \<le> C"
    and R: "wbsk_auth_inv Q F solve ks W i s" and H: "wbsk_auth_correct Q F solve H C ks W"
  shows "wbsolve_kid_step TYPE('l::len2) H i s \<le> SPECT
    (emb (wbsk_auth_inv Q F solve ks W (Suc i)) (lift_acost ((ttime (wbsk_call solve ks W i) + 4) *m C)))"
proof -
  obtain active f todo out wm where S: "s = (active,f,todo,out,wm)" by (cases s) auto
  let ?n = "length ks"
  let ?z = "ks ! i"
  let ?vs = "fst ?z"
  let ?e = "snd ?z"
  let ?entry = "(length ?vs,?vs,?e)"
  let ?P = "wbsk_value solve ks W"
  let ?O = "\<lambda>q. cp_children_of (wbsk_children (take q ks) (fst (?P q))) @ replicate (?n-q) None"
  let ?todo = "\<lambda>j. replicate j None @ drop j (wbsolve_rows ks)"
  let ?call = "wbsk_call solve ks W i"
  let ?a = "fst (tval ?call)"
  let ?C = "(ttime ?call + 4) *m C"
  have D: "todo = ?todo i" using R unfolding S wbsk_auth_inv_def prod.case Let_def by simp
  have il: "i < length (wbsolve_rows ks)" using i by simp
  note T = rnone_step[OF il]
  have I: "i < length todo" "todo ! i = Some ?entry" unfolding D using i T(1,2) by simp_all
  have todo': "todo[i := None] = ?todo (Suc i)" unfolding D by (rule T(3))
  show ?thesis
  proof (cases active)
    case False
    have X: "wbsolve_kid_step TYPE('l) H i (False,f,todo,out,wm) \<le> SPECT
       (emb (\<lambda>r. r = (False,f,todo[i := None],out,wm)) (lift_acost ?C))"
      by (rule wbsolve_kid_inactive[OF I C])
    have Y: "wbsk_auth_inv Q F solve ks W (Suc i) (False,f,todo[i := None],out,wm)"
      unfolding todo' using R by (simp add: S False wbsk_auth_inv_def Let_def)
    show ?thesis
      apply (simp only: S False)
      by (rule spec_postK[OF X]) (use Y in simp)
  next
    case True
    have O: "out = ?O i" using R unfolding S wbsk_auth_inv_def prod.case Let_def by (simp add: True)
    have NW: "Q i (snd (?P i)) wm" using R unfolding S wbsk_auth_inv_def prod.case Let_def by (simp add: True)
    have NR: "NegCycle \<notin> set (fst (?P i))"
      using R unfolding S wbsk_auth_inv_def prod.case Let_def by (simp add: True)
    have J: "i < length out" "out ! i = None" using i unfolding O by (simp_all add: nth_append)
    let ?live = "Q (Suc i) (snd (?P (Suc i)))"
    let ?post = "\<lambda>w'. if ?a = NegCycle then F i w' else ?live w'"
    have Call0: "H ?vs (length ?vs) ?e wm \<le> SPECT
       (emb (\<lambda>(vs',ok,ls,w'). vs' = ?vs \<and> mround_result (ok,ls) = ?a \<and> (if ok then ?live w' else F i w'))
         (lift_acost (ttime ?call *m C)))"
      using H i NW NR by blast
    have Call: "H ?vs (length ?vs) ?e wm \<le> SPECT
       (emb (\<lambda>(vs',ok,ls,w'). vs' = ?vs \<and> mround_result (ok,ls) = ?a \<and> ?post w')
         (lift_acost (ttime ?call *m C)))"
      by (rule spec_postK[OF Call0]) (auto simp: mround_result_def split: if_splits)
    have X: "wbsolve_kid_step TYPE('l) H i (True,f,todo,out,wm) \<le> SPECT
      (emb (\<lambda>r. \<exists>w'. ?post w' \<and>
            r = wbsolve_after i f (length ?vs) ?vs todo out ?a w') (lift_acost ?C))"
      by (rule wbsolve_kid_active[OF I J C]) (rule Call)
    have Y: "wbsk_auth_inv Q F solve ks W (Suc i) (wbsolve_after i f (length ?vs) ?vs todo out ?a w')"
      if R': "?post w'" for w'
    proof -
      show ?thesis
      proof (cases ?a)
        case NegCycle
        show ?thesis unfolding NegCycle wbsolve_after_def mresult.case
          using todo' NR O R' NegCycle by (simp add: wbsk_auth_inv_def Let_def)
      next
        case (Return ls)
        have E: "NegCycle \<notin> set (fst (?P (Suc i)))"
          using NR by (simp add: wbsk_value_suc[OF i] Return)
        let ?prefix = "cp_children_of (wbsk_children (take i ks) (fst (?P i)))"
        let ?row = "Some (length ?vs,?vs,ls)"
        have L: "length ?prefix = i" using i by simp
        have d: "?n-i = Suc (?n - Suc i)" using i by simp
        have A: "out[i := ?row] = ?prefix @ ?row # replicate (?n - Suc i) None"
          unfolding O d replicate_Suc
          using list_update_length[of ?prefix None "replicate (?n - Suc i) None" ?row] L by simp
        have B: "?O (Suc i) = ?prefix @ ?row # replicate (?n - Suc i) None"
          unfolding wbsk_children_snoc[OF i] Return ret_of.simps
          by (simp add: comp_def cp_child_of_def)
        have U: "out[i := ?row] = ?O (Suc i)" using A B by simp
        show ?thesis using todo' U E R'
          unfolding Return wbsolve_after_def mresult.case wbsk_auth_inv_def prod.case Let_def by simp
      qed
    qed
    show ?thesis
      apply (simp only: S True)
      by (rule spec_postK[OF X]) (use Y in blast)
  qed
qed

lemma wbsk_auth_loop_spec:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
    and wf: "wfR2 C" and K: "Kbsolve \<le> C" and R: "Q 0 W wm"
    and H: "wbsk_auth_correct Q F solve H C ks W"
  shows "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H) (True, 0, wbsolve_rows ks, replicate n None, wm) \<le>
    SPECT (emb (wbsk_auth_inv Q F solve ks W n) (lift_acost ((ttime (rsolve_kids solve ks W) + 4*n + 1) *m C)))"
proof -
  let ?I = "wbsk_auth_inv Q F solve ks W"
  let ?t = "\<lambda>i. ttime (wbsk_call solve ks W i)"
  have E: "for_it_cost \<le> C" "for_exit_cost \<le> C"
    by (rule acost_le_trans_nat[OF Kbsolve_loop_parts(1) K],
        rule acost_le_trans_nat[OF Kbsolve_loop_parts(2) K])
  have L: "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H) (True, 0, wbsolve_rows ks, replicate n None, wm) \<le>
    SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>i. ?t i + 5) [0..<n]) + 1) *m C)))"
  proof (rule wfor_nrule[OF zero_le n(2), where I="?I" and C="\<lambda>i. (?t i + 4) *m C"])
    show "?I 0 (True, 0, wbsolve_rows ks, replicate n None, wm)"
      using R n(1) by (simp add: wbsk_auth_inv_def wbsk_children_def)
    show "wfR2 ((?t i + 4) *m C)" for i by (rule wfR2_costmult[OF wf])
    show "for_exit_cost \<le> C" by (rule E(2))
    show "(?t i + 4) *m C + for_it_cost \<le> (?t i + 5) *m C" for i
    proof -
      have D: "(?t i + 4) *m C + for_it_cost \<le> (?t i + 4) *m C + 1 *m C"
        by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one E(1))
      then show ?thesis unfolding costmult_add_left[symmetric] by (simp add: add_ac)
    qed
  next
    fix i s assume i: "0 \<le> i" "i < n" and I: "?I i s"
    have j: "i < length ks" using i(2) n(1) by simp
    show "wbsolve_kid_step TYPE('l) H i s \<le> SPECT
         (emb (?I (Suc i)) (lift_acost ((?t i + 4) *m C)))"
      by (rule wbsk_auth_step_spec[OF j K I]) (rule H)
  qed
  have price: "sum_list (map (\<lambda>i. ?t i + 5) [0..<n]) =
      ttime (rsolve_kids solve ks W) + 4*n"
    using wbsk_time_prefix[of n ks solve W] unfolding n(1) by simp
  show ?thesis using L unfolding price .
qed

definition wbsk_auth_result :: "(nat \<Rightarrow> bws \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow>
    (nat list \<Rightarrow> nat \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick) \<Rightarrow>
    (nat list \<times> nat) list \<Rightarrow> bws \<Rightarrow> bool \<times> cp_children \<times> 'w \<Rightarrow> bool" where
  "wbsk_auth_result Q F solve ks W s \<longleftrightarrow> (case s of (ok, out, wm) \<Rightarrow>
    let a = tval (rsolve_kids solve ks W) in
    if ok then NegCycle \<notin> set (fst a) \<and> out = cp_children_of (wbsk_children ks (fst a))
                  \<and> Q (length ks) (snd a) wm
    else NegCycle \<in> set (fst a) \<and> out = [] \<and>
       (\<exists>j<length ks. NegCycle \<notin> set (fst (wbsk_value solve ks W j)) \<and>
             fst (tval (wbsk_call solve ks W j)) = NegCycle \<and> F j wm))"

lemma wbsk_auth_finish_spec:
  assumes n: "length ks < max_snat LENGTH('l::len2)" and K: "Kbsolve \<le> C"
    and I: "wbsk_auth_inv Q F solve ks W (length ks) (ok,f,todo,out,wm)"
  shows "(doN { mop_oarray_free todo;
     MIf ok (RETURN (True,out,wm))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) }) })
      \<le> SPECT (emb (wbsk_auth_result Q F solve ks W) (lift_acost ((2 * length ks + 3) *m C)))"
proof -
  let ?P = "wbsk_auth_result Q F solve ks W"
  let ?n = "length ks"
  let ?M = "MIf ok (RETURN (True,out,wm))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) })"
  let ?v = "wbsk_value solve ks W"
  have O: "todo = replicate ?n None" using I by (simp add: wbsk_auth_inv_def Let_def)
  have U: "mop_oarray_free todo \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m C)))"
    unfolding O by (rule oarray_free_K) (simp add: set_replicate_conv_if)
  have N: "mop_oarray_new 0 \<le> SPECT (emb (\<lambda>r. r = ([]::cp_children)) (lift_acost (1 *m C)))"
  proof -
    have B: "cost'_narray_new 1 \<le> C" by (rule acost_le_trans_nat[OF Kbsolve_parts(2) K])
    have A: "mop_oarray_new 0 \<le> SPECT
      (emb (\<lambda>r. r = replicate 0 (None::cp_child option)) (lift_acost ((0 + 1) *m C)))"
      by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF B]])
    show ?thesis using A by simp
  qed
  have Q: "?M \<le> SPECT (emb ?P (lift_acost (((2 * ?n + 2) + 1) *m C)))"
  proof (rule mif_K[OF _ _ acost_le_trans_nat[OF Kbsolve_parts(3) K]])
    assume T: ok
    have P: "?P (True,out,wm)" using I T by (simp add: wbsk_auth_inv_def wbsk_auth_result_def Let_def)
    show "RETURN (True,out,wm) \<le> SPECT (emb ?P (lift_acost ((2 * ?n + 2) *m C)))"
      by (rule spec_retK) (rule P)
  next
    assume T: "\<not> ok"
    let ?ks' = "wbsk_children (take f ks) (fst (?v f))"
    have f: "f < ?n" and out: "out = cp_children_of ?ks' @ replicate (?n - f) None"
      and Neg: "fst (tval (wbsk_call solve ks W f)) = NegCycle"
      and First: "NegCycle \<notin> set (fst (?v f))" and R': "F f wm"
      using I T by (simp_all add: wbsk_auth_inv_def Let_def)
    have Prefix: "NegCycle \<in> set (fst (?v (Suc f)))"
      by (simp add: wbsk_value_suc[OF f] Neg)
    have Neg': "NegCycle \<in> set (fst (tval (rsolve_kids solve ks W)))" by (rule wbsk_has_failure[OF Prefix])
    have ff: "f < max_snat LENGTH('l)" by (rule less_trans[OF f n])
    have L: "length ?ks' = f" using f by simp
    have Free: "wb_free_children TYPE('l) f out \<le> SPECT
       (emb (\<lambda>r. r = ()) (lift_acost ((2*f+1) *m C)))"
      unfolding out by (rule spec_weaken[OF wb_free_children_padded[OF ff L]
        costmult_mono_right[OF acost_le_trans_nat[OF Kbsolve_parts(1) K]]])
    have P: "?P (False,[],wm)"
      unfolding wbsk_auth_result_def prod.case Let_def if_False
      by (simp only: prod.case Let_def if_False simp_thms; intro conjI exI[where x=f] Neg' Neg First R' f)
    show "doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) }
       \<le> SPECT (emb ?P (lift_acost ((2 * ?n + 2) *m C)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF Free])
       apply (rule spec_bindK[OF N], hypsubst)
       apply (rule spec_retK[where n=0], rule P)
      using f by presburger
  qed
  show ?thesis
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF U])
     apply (rule Q)
    by presburger
qed

theorem wbsolve_kids_authorized:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
    and wf: "wfR2 C" and K: "Kbsolve \<le> C" and R: "Q 0 W wm"
    and H: "wbsk_auth_correct Q F solve H C ks W"
  shows "wbsolve_kids TYPE('l) H n (wbsolve_rows ks) wm \<le> SPECT
    (emb (wbsk_auth_result Q F solve ks W) (lift_acost ((ttime (rsolve_kids solve ks W) + 7*n + 5) *m C)))"
proof -
  let ?P = "wbsk_auth_result Q F solve ks W"
  let ?I = "wbsk_auth_inv Q F solve ks W"
  let ?t = "ttime (rsolve_kids solve ks W)"
  have N: "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n (None::cp_child option))
    (lift_acost ((n+1) *m C)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF acost_le_trans_nat[OF Kbsolve_parts(2) K]]])
  have L: "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H) (True, 0, wbsolve_rows ks, replicate n None, wm) \<le>
    SPECT (emb (?I n) (lift_acost ((?t + 4*n + 1) *m C)))"
    by (rule wbsk_auth_loop_spec[OF n wf K]) (rule R H)+
  have Finish: "(case s of (ok,f,todo,out,wm) \<Rightarrow> doN { mop_oarray_free todo;
       MIf ok (RETURN (True,out,wm))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,wm) }) })
        \<le> SPECT (emb ?P (lift_acost ((2 * n + 3) *m C)))"
    if IS: "?I n s" for s
  proof -
    obtain ok f todo out w' where S: "s = (ok,f,todo,out,w')" by (cases s) auto
    show ?thesis unfolding S prod.case n(1)
      by (rule wbsk_auth_finish_spec[OF n(2)[unfolded n(1)] K IS[unfolded S n(1)]])
  qed
  show ?thesis unfolding wbsolve_kids_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_bindK[OF L], rule Finish, assumption)
    by presburger
qed


end

context band_word_ram
begin

lemma wbsk_time_append:
  "ttime (rsolve_kids solve (xs @ ys) W) =
   ttime (rsolve_kids solve xs W) + ttime (rsolve_kids solve ys (snd (tval (rsolve_kids solve xs W))))"
  by (induction xs arbitrary: W) (simp_all add: add_ac)

lemma wbsk_time_split:
  "ttime (rsolve_kids solve ks W) = ttime (wbsk_run solve ks W i) +
     ttime (rsolve_kids solve (drop i ks) (snd (wbsk_value solve ks W i)))"
  using wbsk_time_append[of solve "take i ks" "drop i ks" W] by simp

text \<open>At each counted prefix the remaining children still fit the epoch
  budget. In particular, the next callback can use its own counted time to
  discharge the recursive call's word-width premise.\<close>

lemma wbsk_prefix_budget:
  assumes B: "2 * N \<le> B"
    and KV: "\<And>v e W. (v,e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow>
      bws_ok (snd (tval (solve v e W))) \<and> mag (fst (tval (solve v e W))) \<le> 2 * N"
    and KM: "\<And>v e W. (v,e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow> bm B W \<Longrightarrow>
      tok B W (ttime (solve v e W)) \<Longrightarrow>
      tmag (solve v e W) \<le> B \<and> bm B (snd (tval (solve v e W))) \<and>
      bep (snd (tval (solve v e W))) \<le> bep W + ttime (solve v e W)"
    and W: "bws_ok W" "bm B W" and T: "tok B W (ttime (rsolve_kids solve ks W))"
  shows "bws_ok (snd (wbsk_value solve ks W i))"
    "bm B (snd (wbsk_value solve ks W i))"
    "bep (snd (wbsk_value solve ks W i)) \<le> bep W + ttime (wbsk_run solve ks W i)"
    "tok B (snd (wbsk_value solve ks W i))
       (ttime (rsolve_kids solve (drop i ks) (snd (wbsk_value solve ks W i))))"
    "i < length ks \<Longrightarrow> tok B (snd (wbsk_value solve ks W i)) (ttime (wbsk_call solve ks W i))"
proof -
  let ?p = "wbsk_run solve ks W i"
  let ?w = "snd (tval ?p)"
  let ?r = "rsolve_kids solve (drop i ks) ?w"
  have S: "ttime (rsolve_kids solve ks W) = ttime ?p + ttime ?r" by (rule wbsk_time_split)
  have L: "tok B W (ttime ?p)" using T S by linarith
  have M: "tmag ?p \<le> B \<and> mag (fst (tval ?p)) \<le> 2 * N \<and>
    bm B ?w \<and> bep ?w \<le> bep W + ttime ?p \<and> bws_ok ?w"
  proof (rule rsolve_kids_mag[OF B _ _ W L])
    show "\<forall>v e W. (v,e) \<in> set (take i ks) \<longrightarrow> bws_ok W \<longrightarrow>
      bws_ok (snd (tval (solve v e W))) \<and> mag (fst (tval (solve v e W))) \<le> 2 * N"
      by (intro allI impI, rule KV, erule subsetD[OF set_take_subset], assumption)
    show "\<forall>v e W. (v,e) \<in> set (take i ks) \<longrightarrow> bws_ok W \<longrightarrow> bm B W \<longrightarrow>
      tok B W (ttime (solve v e W)) \<longrightarrow>
      tmag (solve v e W) \<le> B \<and> bm B (snd (tval (solve v e W))) \<and>
      bep (snd (tval (solve v e W))) \<le> bep W + ttime (solve v e W)"
      by (intro allI impI, rule KM, erule subsetD[OF set_take_subset], assumption+)
  qed
  show "bws_ok ?w" "bm B ?w" "bep ?w \<le> bep W + ttime ?p" using M by blast+
  have Tok: "tok B ?w (ttime ?r)" using T S \<open>bep ?w \<le> bep W + ttime ?p\<close> by linarith
  then show "tok B ?w (ttime ?r)" .
  assume I: "i < length ks"
  have "ttime (wbsk_call solve ks W i) \<le> ttime ?r"
    unfolding Cons_nth_drop_Suc[OF I, symmetric] by simp
  then show "tok B ?w (ttime (wbsk_call solve ks W i))" using Tok by linarith
qed

lemmas wbsolve_kids_authorized_llvm =
  llvm_costed_refinement[OF wbsolve_kids_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
    OF _ wbsolve_kids_authorized]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.wbsolve_kids_authorized
       band_word_ram.wbsk_prefix_budget band_word_ram.wbsolve_kids_authorized_llvm}) then ()
  else error "The authorized Band child loop depends on an oracle"
\<close>

subsection \<open>Separating callback costs from the Band child-loop overhead\<close>

lemma wbsk_mif_extra_true:
  assumes H: "a \<le> SPECT (emb P (lift_acost T))" and K: "cost ''if'' 1 \<le> K"
  shows "MIf True a b \<le> SPECT (emb P (lift_acost (T + 1 *m K)))"
proof -
  have M: "MIf True a b \<le> SPECT (emb P (lift_acost (cost ''if'' 1 + T)))"
    unfolding MIf_def if_True lift_acost_propagate lift_acost_cost consume_emb[symmetric] one_enat_def
    by (rule consume_mono_ecost[OF order_refl H])
  show ?thesis
    by (rule spec_weaken[OF M]) (simp only: costmult_one add.commute[of T]; rule acost_add_mono_nat[OF K acost_le_refl])
qed


lemma wbsolve_kid_active_weighted:
  assumes i: "i < length todo" "todo ! i = Some (n,vs,e)"
    and out: "i < length out" "out ! i = None"
    and K: "Kbsolve \<le> C"
    and H: "H vs n e W \<le> SPECT
        (emb (\<lambda>(vs',ok,ls,W'). vs' = vs \<and> mround_result (ok,ls) = a \<and> P W') (lift_acost T))"
  shows "wbsolve_kid_step TYPE('l::len2) H i (True,k,todo,out,W) \<le> SPECT
    (emb (\<lambda>r. \<exists>W'. P W' \<and> r = wbsolve_after i k n vs todo out a W')
      (lift_acost (T + 4 *m C)))"
proof -
  note K' = acost_le_trans_nat[OF Kbsolve_parts(3) K] acost_le_trans_nat[OF Kbsolve_parts(4) K]
    acost_le_trans_nat[OF Kbsolve_parts(5) K]
  let ?Q = "\<lambda>r. \<exists>W'. P W' \<and> r = wbsolve_after i k n vs todo out a W'"
  let ?L = "\<lambda>vs' ls W'. doN { out' \<leftarrow> mop_oarray_upd out i (n,vs',ls);
                       RETURN (True,k,todo[i := None],out',W') }"
  let ?F = "\<lambda>vs' ls W'. doN { mop_free ls; mop_free vs'; RETURN (False,i,todo[i := None],out,W') }"
  let ?E = "bindT (H vs n e W) (\<lambda>(vs',ok,ls,W'). MIf ok (?L vs' ls W') (?F vs' ls W'))"
  let ?S = "doN { mop_free vs; RETURN (False,k,todo[i := None],out,W) }"
  have X: "mop_oarray_extract todo i \<le> SPECT
     (emb (\<lambda>r. r = ((n,vs,e),todo[i := None])) (lift_acost (1 *m C)))"
    using extract_K[OF i(1) _ K'(3)] by (simp only: i(2) option.distinct option.sel simp_thms)
  have M: "MIf ok (?L vs ls W') (?F vs ls W') \<le> SPECT (emb ?Q (lift_acost ((1+1) *m C)))"
    if R: "mround_result (ok,ls) = a" and P: "P W'" for ok ls W'
  proof (rule mif_K[OF _ _ K'(1)])
    assume O: ok
    have A: "a = Return ls" using R O by (simp add: mround_result_def)
    have U: "mop_oarray_upd out i (n,vs,ls) \<le> SPECT
        (emb (\<lambda>x. x = out[i := Some (n,vs,ls)]) (lift_acost (1 *m C)))"
      by (rule upd_K[OF out K'(2)])
    show "?L vs ls W' \<le> SPECT (emb ?Q (lift_acost (1 *m C)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF U], hypsubst)
       apply (rule spec_retK[where n=0])
       apply (intro exI[where x="W'"])
      using A P by (simp_all add: wbsolve_after_def)
  next
    assume "\<not> ok"
    then have A: "a = NegCycle" using R by (simp add: mround_result_def)
    show "?F vs ls W' \<le> SPECT (emb ?Q (lift_acost (1 *m C)))"
      unfolding mop_free_def nres_bind_left_identity
      by (rule spec_retK, intro exI[where x="W'"]) (simp add: A P wbsolve_after_def)
  qed
  have B: "?E \<le> SPECT (emb ?Q (lift_acost (T + (1+1) *m C)))"
  proof (rule spec_bind[OF H])
    fix r assume R: "(case r of (vs',ok,ls,W') \<Rightarrow> vs' = vs \<and> mround_result (ok,ls) = a \<and> P W')"
    obtain vs' ok ls W' where A: "r = (vs',ok,ls,W')" by (cases r) auto
    have V: "vs' = vs" using R unfolding A prod.case by simp
    show "(case r of (vs',ok,ls,W') \<Rightarrow> MIf ok (?L vs' ls W') (?F vs' ls W')) \<le>
       SPECT (emb ?Q (lift_acost ((1+1) *m C)))"
      unfolding A prod.case V by (rule M) (use R in \<open>simp_all add: A\<close>)
  qed

  have D: "MIf True ?E ?S \<le> SPECT (emb ?Q (lift_acost ((T + (1+1) *m C) + 1 *m C)))"
    by (rule wbsk_mif_extra_true[OF B K'(1)])
  have P: "wbsolve_kid_step TYPE('l) H i (True,k,todo,out,W) \<le> SPECT
      (emb ?Q (lift_acost (1 *m C + ((T + (1+1) *m C) + 1 *m C))))"
    unfolding wbsolve_kid_step_def prod.case
    apply (rule spec_bind[OF X], hypsubst)
    apply (simp only: prod.case)
    by (rule D)
  have eq: "(4::nat) = 1 + ((1+1)+1)" by simp
  show ?thesis using P by (simp only: eq costmult_add_left add.assoc add.left_commute)
qed


context band_word_ram
begin

abbreviation "wbsk_weighted Q F solve H cost_at ks W \<equiv>
    \<forall>i<length ks. \<forall>wm. NegCycle \<notin> set (fst (wbsk_value solve ks W i)) \<longrightarrow>
      Q i (snd (wbsk_value solve ks W i)) wm \<longrightarrow>
       H (fst (ks ! i)) (length (fst (ks ! i))) (snd (ks ! i)) wm \<le> SPECT
         (emb (\<lambda>(vs',ok,ls,w'). vs' = fst (ks ! i) \<and> mround_result (ok,ls) = fst (tval (wbsk_call solve ks W i))
              \<and> (if ok then Q (Suc i) (snd (wbsk_value solve ks W (Suc i))) w' else F i w'))
           (lift_acost (cost_at i)))"

lemma wbsk_weighted_step_spec:
  assumes i: "i < length ks" and C: "Kbsolve \<le> C"
    and R: "wbsk_auth_inv Q F solve ks W i s" and H: "wbsk_weighted Q F solve H cost_at ks W"
  shows "wbsolve_kid_step TYPE('l::len2) H i s \<le> SPECT
    (emb (wbsk_auth_inv Q F solve ks W (Suc i)) (lift_acost (cost_at i + 4 *m C)))"
proof -
  obtain active f todo out wm where S: "s = (active,f,todo,out,wm)" by (cases s) auto
  let ?n = "length ks"
  let ?z = "ks ! i"
  let ?vs = "fst ?z"
  let ?e = "snd ?z"
  let ?entry = "(length ?vs,?vs,?e)"
  let ?P = "wbsk_value solve ks W"
  let ?O = "\<lambda>q. cp_children_of (wbsk_children (take q ks) (fst (?P q))) @ replicate (?n-q) None"
  let ?todo = "\<lambda>j. replicate j None @ drop j (wbsolve_rows ks)"
  let ?call = "wbsk_call solve ks W i"
  let ?a = "fst (tval ?call)"
  let ?C = "cost_at i + 4 *m C"
  have D: "todo = ?todo i" using R unfolding S wbsk_auth_inv_def prod.case Let_def by simp
  have il: "i < length (wbsolve_rows ks)" using i by simp
  note T = rnone_step[OF il]
  have I: "i < length todo" "todo ! i = Some ?entry" unfolding D using i T(1,2) by simp_all
  have todo': "todo[i := None] = ?todo (Suc i)" unfolding D by (rule T(3))
  show ?thesis
  proof (cases active)
    case False
    have X: "wbsolve_kid_step TYPE('l) H i (False,f,todo,out,wm) \<le> SPECT
       (emb (\<lambda>r. r = (False,f,todo[i := None],out,wm)) (lift_acost ?C))"
      by (rule spec_weaken[OF wbsolve_kid_inactive[OF I C, where a=0]]) (simp add: acost_le_add_left)
    have Y: "wbsk_auth_inv Q F solve ks W (Suc i) (False,f,todo[i := None],out,wm)"
      unfolding todo' using R by (simp add: S False wbsk_auth_inv_def Let_def)
    show ?thesis
      apply (simp only: S False)
      by (rule spec_postK[OF X]) (use Y in simp)
  next
    case True
    have O: "out = ?O i" using R unfolding S wbsk_auth_inv_def prod.case Let_def by (simp add: True)
    have NW: "Q i (snd (?P i)) wm" using R unfolding S wbsk_auth_inv_def prod.case Let_def by (simp add: True)
    have NR: "NegCycle \<notin> set (fst (?P i))"
      using R unfolding S wbsk_auth_inv_def prod.case Let_def by (simp add: True)
    have J: "i < length out" "out ! i = None" using i unfolding O by (simp_all add: nth_append)
    let ?live = "Q (Suc i) (snd (?P (Suc i)))"
    let ?post = "\<lambda>w'. if ?a = NegCycle then F i w' else ?live w'"
    have Call0: "H ?vs (length ?vs) ?e wm \<le> SPECT
       (emb (\<lambda>(vs',ok,ls,w'). vs' = ?vs \<and> mround_result (ok,ls) = ?a \<and> (if ok then ?live w' else F i w'))
         (lift_acost (cost_at i)))"
      using H i NW NR by blast
    have Call: "H ?vs (length ?vs) ?e wm \<le> SPECT
       (emb (\<lambda>(vs',ok,ls,w'). vs' = ?vs \<and> mround_result (ok,ls) = ?a \<and> ?post w')
         (lift_acost (cost_at i)))"
      by (rule spec_postK[OF Call0]) (auto simp: mround_result_def split: if_splits)
    have X: "wbsolve_kid_step TYPE('l) H i (True,f,todo,out,wm) \<le> SPECT
      (emb (\<lambda>r. \<exists>w'. ?post w' \<and>
            r = wbsolve_after i f (length ?vs) ?vs todo out ?a w') (lift_acost ?C))"
      by (rule wbsolve_kid_active_weighted[OF I J C]) (rule Call)
    have Y: "wbsk_auth_inv Q F solve ks W (Suc i) (wbsolve_after i f (length ?vs) ?vs todo out ?a w')"
      if R': "?post w'" for w'
    proof -
      show ?thesis
      proof (cases ?a)
        case NegCycle
        show ?thesis unfolding NegCycle wbsolve_after_def mresult.case
          using todo' NR O R' NegCycle by (simp add: wbsk_auth_inv_def Let_def)
      next
        case (Return ls)
        have E: "NegCycle \<notin> set (fst (?P (Suc i)))"
          using NR by (simp add: wbsk_value_suc[OF i] Return)
        let ?prefix = "cp_children_of (wbsk_children (take i ks) (fst (?P i)))"
        let ?row = "Some (length ?vs,?vs,ls)"
        have L: "length ?prefix = i" using i by simp
        have d: "?n-i = Suc (?n - Suc i)" using i by simp
        have A: "out[i := ?row] = ?prefix @ ?row # replicate (?n - Suc i) None"
          unfolding O d replicate_Suc
          using list_update_length[of ?prefix None "replicate (?n - Suc i) None" ?row] L by simp
        have B: "?O (Suc i) = ?prefix @ ?row # replicate (?n - Suc i) None"
          unfolding wbsk_children_snoc[OF i] Return ret_of.simps
          by (simp add: comp_def cp_child_of_def)
        have U: "out[i := ?row] = ?O (Suc i)" using A B by simp
        show ?thesis using todo' U E R'
          unfolding Return wbsolve_after_def mresult.case wbsk_auth_inv_def prod.case Let_def by simp
      qed
    qed
    show ?thesis
      apply (simp only: S True)
      by (rule spec_postK[OF X]) (use Y in blast)
  qed
qed

lemma wbsk_weighted_loop_spec:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
    and wf: "\<And>i. wfR2 (cost_at i)" "wfR2 C" and K: "Kbsolve \<le> C"
    and R: "Q 0 W wm" and H: "wbsk_weighted Q F solve H cost_at ks W"
  shows "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H)
      (True,0,wbsolve_rows ks,replicate n None,wm) \<le> SPECT
    (emb (wbsk_auth_inv Q F solve ks W n) (lift_acost
      (sum_list (map cost_at [0..<n]) + (5*n+1) *m C)))"
proof -
  let ?I = "wbsk_auth_inv Q F solve ks W"
  let ?step = "\<lambda>i. cost_at i + 4 *m C"
  have E: "for_it_cost \<le> C" "for_exit_cost \<le> C"
    by (rule acost_le_trans_nat[OF Kbsolve_loop_parts(1) K],
        rule acost_le_trans_nat[OF Kbsolve_loop_parts(2) K])
  have L: "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H)
      (True,0,wbsolve_rows ks,replicate n None,wm) \<le> SPECT
    (emb (?I n) (lift_acost (sum_list (map (\<lambda>i. ?step i + for_it_cost) [0..<n]) + for_exit_cost)))"
  proof (rule wfor_rule[OF zero_le n(2), where I="?I" and C="?step"])
    show "?I 0 (True,0,wbsolve_rows ks,replicate n None,wm)"
      using R n(1) by (simp add: wbsk_auth_inv_def wbsk_children_def)
    show "wfR2 (?step i)" for i using wf(1)[of i] wf(2) by (simp add: wfR2_costmult)
    fix i s assume "0 \<le> i" and i: "i < n" and I: "?I i s"
    have j: "i < length ks" using i unfolding n(1) .
    show "wbsolve_kid_step TYPE('l) H i s \<le> SPECT (emb (?I (Suc i)) (lift_acost (?step i)))"
      by (rule wbsk_weighted_step_spec[where cost_at=cost_at and H=H, OF j K I H])
  qed
  have s: "?step i + for_it_cost \<le> cost_at i + 5 *m C" for i
  proof -
    have "?step i + for_it_cost \<le> ?step i + 1 *m C"
      by (rule acost_add_mono_nat[OF acost_le_refl]) (simp only: costmult_one E(1))
    also have "\<dots> = cost_at i + 5 *m C"
      by (simp only: add.assoc costmult_add_left[symmetric]) simp
    finally show ?thesis .
  qed
  have eq: "sum_list (map (\<lambda>i. cost_at i + 5 *m C) xs) =
      sum_list (map cost_at xs) + length xs *m (5 *m C)" for xs
  proof (induction xs)
    case Nil show ?case by simp
  next
    case (Cons x xs)
    let ?K = "5 *m C"
    have S: "Suc (length xs) *m ?K = length xs *m ?K + ?K"
      using costmult_add_left[of "length xs" 1 ?K] by (simp only: costmult_one Suc_eq_plus1)
    show ?case by (simp add: Cons.IH S add_ac)
  qed
  have e: "(5*n+1) *m C = n *m (5 *m C) + C"
    unfolding costmult_add_left costmult_assoc costmult_one by (simp only: mult.commute[of 5 n])
  have Price: "sum_list (map (\<lambda>i. ?step i + for_it_cost) [0..<n]) + for_exit_cost \<le>
      sum_list (map (\<lambda>i. cost_at i + 5 *m C) [0..<n]) + C"
    by (intro acost_add_mono_nat sum_list_acost_mono E(2) s)
  have Eq: "sum_list (map (\<lambda>i. cost_at i + 5 *m C) [0..<n]) + C =
      sum_list (map cost_at [0..<n]) + (5*n+1) *m C"
    unfolding e eq[of "[0..<n]"] by (simp add: add.assoc)
  show ?thesis by (rule spec_weaken[OF L Price[unfolded Eq]])
qed


theorem wbsolve_kids_weighted:
  assumes n: "n = length ks" "n < max_snat LENGTH('l::len2)"
    and wf: "\<And>i. wfR2 (cost_at i)" and R: "Q 0 W wm"
    and H: "wbsk_weighted Q F solve H cost_at ks W"
  shows "wbsolve_kids TYPE('l) H n (wbsolve_rows ks) wm \<le> SPECT
    (emb (wbsk_auth_result Q F solve ks W)
      (lift_acost (sum_list (map cost_at [0..<n]) + (8*n+5) *m Kbsolve)))"
proof -
  let ?P = "wbsk_auth_result Q F solve ks W"
  let ?I = "wbsk_auth_inv Q F solve ks W"
  let ?C = Kbsolve
  let ?t = "sum_list (map cost_at [0..<n])"
  have N: "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n (None::cp_child option))
    (lift_acost ((n+1) *m ?C)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kbsolve_parts(2)]])
  have L: "wfor TYPE('l) 0 n (wbsolve_kid_step TYPE('l) H)
        (True,0,wbsolve_rows ks,replicate n None,wm) \<le> SPECT
    (emb (?I n) (lift_acost (?t + (5*n+1) *m ?C)))"
    by (rule wbsk_weighted_loop_spec[where cost_at=cost_at and H=H, OF n wf wfR2_Kbsolve acost_le_refl R H])
  have Finish: "(case s of (ok,f,todo,out,w') \<Rightarrow> doN { mop_oarray_free todo;
       MIf ok (RETURN (True,out,w'))
       (doN { wb_free_children TYPE('l) f out; empty \<leftarrow> mop_oarray_new 0; RETURN (False,empty,w') }) })
        \<le> SPECT (emb ?P (lift_acost ((2*n+3) *m ?C)))"
    if IS: "?I n s" for s
  proof -
    obtain ok f todo out w' where S: "s = (ok,f,todo,out,w')" by (cases s) auto
    show ?thesis unfolding S prod.case n(1)
      by (rule wbsk_auth_finish_spec[OF n(2)[unfolded n(1)] acost_le_refl IS[unfolded S n(1)]])
  qed
  have V: "wbsolve_kids TYPE('l) H n (wbsolve_rows ks) wm \<le> SPECT
    (emb ?P (lift_acost ((n+1) *m ?C + ((?t + (5*n+1) *m ?C) + (2*n+3) *m ?C))))"
    unfolding wbsolve_kids_def
    apply (rule spec_bind[OF N], hypsubst)
    by (rule spec_bind[OF L], rule Finish, assumption)
  have e: "8*n+5 = (n+1) + ((5*n+1) + (2*n+3))" by presburger
  show ?thesis using V unfolding e costmult_add_left by (simp only: add_ac)
qed

text \<open>The weighted callback bill does not include the counted child
  loop's one tick per row. The two equalities below recover the counted
  child times and a separate flattening allowance based on vertex counts.\<close>

lemma wbsk_child_time_sum:
  "sum_list (map (\<lambda>i. ttime (wbsk_call solve ks W i)) [0..<length ks]) + length ks = ttime (rsolve_kids solve ks W)"
proof -
  let ?t = "\<lambda>i. ttime (wbsk_call solve ks W i)"
  have S: "sum_list (map (\<lambda>i. ?t i + 5) xs) = sum_list (map ?t xs) + 5 * length xs" for xs
    by (induction xs) (simp_all add: algebra_simps)
  note P = wbsk_time_prefix[OF le_refl, where ks=ks and solve=solve and W=W]
  show ?thesis using P by (simp add: S)
qed

lemma wbsk_child_vertices_sum:
  "sum_list (map (\<lambda>i. length (fst (ks ! i))) [0..<length ks]) = sum_list (map (length \<circ> fst) ks)"
  using map_upt_nth[where f="\<lambda>x. length (fst x)" and xs=ks]
  by (simp only: comp_def)

lemmas wbsolve_kids_weighted_llvm =
  llvm_costed_refinement[OF wbsolve_kids_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
    OF _ wbsolve_kids_weighted]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.wbsolve_kids_weighted
       band_word_ram.wbsolve_kids_weighted_llvm band_word_ram.wbsk_child_time_sum
       band_word_ram.wbsk_child_vertices_sum}) then ()
  else error "The weighted Band child loop depends on an oracle"
\<close>

subsection \<open>Dispatching one band call\<close>

text \<open>The caller already knows the vertex count. The result tag is zero
  for a negative cycle, one for completed labels, and two for a call that
  needs a layout. Even the negative and layout outcomes own a label array
  so that they have the same LLVM return type.\<close>

type_synonym wbhead = "nat \<times> int list \<times> nat \<times> nat \<times> bool list \<times> nat list"
abbreviation "wbhead_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a mlab_assn TY \<times>\<^sub>a snat_assn' TY
  \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a mnat_assn TY"

definition wbhead_class :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wgs_trial_out \<Rightarrow> (wbhead,ecost) nrest" where
  "wbhead_class TY n d tr = (case tr of ((bad,ok,ls),mb,ix) \<Rightarrow> doN {
    ASSERT (64 < max_snat LENGTH('l));
    MIf bad (RETURN (0,ls,0,0,mb,ix))
      (MIf ok (RETURN (1,ls,0,0,mb,ix))
        (doN {
          a \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) n 16;
          b \<leftarrow> SPECc2 ''icmp_slt'' (<) d 2;
          bad \<leftarrow> SPECc2 ''or'' (\<or>) a b;
          MIf bad (RETURN (0,ls,0,0,mb,ix))
            (doN { dd \<leftarrow> SPECc2 ''udiv'' (div) d 64; RETURN (2,ls,d,dd,mb,ix) }) })) })"

definition wbhead :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat
  \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> (wbhead,ecost) nrest" where
  "wbhead TY gr vs n inc mb ix = doN {
      ASSERT (64 < max_snat LENGTH('l) \<and> 4 * n < max_snat LENGTH('l));
      empty \<leftarrow> SPECc2 ''icmp_eq'' (=) n 0;
      MIf empty
        (doN { ls \<leftarrow> wmsetup_labels TY 0; RETURN (1,ls,0,0,mb,ix) })
        (doN {
          cap \<leftarrow> SPECc2 ''mul'' (*) 4 n;
          d \<leftarrow> wmin TY inc cap;
          tr \<leftarrow> wgs_trial TY gr vs n mb ix;
          wbhead_class TY n d tr }) }"

sepref_register "wbhead_class TYPE('l::len2)" "wbhead TYPE('l::len2)"

sepref_def wbhead_class_impl is "uncurry2 (PR_CONST (wbhead_class TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (wgs_trial_out_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbhead_assn TYPE('l)"
  unfolding PR_CONST_def wbhead_class_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wbhead_impl is "uncurry5 (PR_CONST (wbhead TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
     *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
     *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (mnat_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbhead_assn TYPE('l)"
  unfolding PR_CONST_def wbhead_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>Relating the band dispatcher to its counted prefix\<close>

definition wbhead_obs :: "wbhead \<Rightarrow> (potential_ops.gres \<times> nat \<times> nat) \<times> bool list \<times> nat list" where
  "wbhead_obs r = (case r of (tag,ls,d,dd,mb,ix) \<Rightarrow>
    ((if tag=0 then potential_ops.GNeg else if tag=1 then potential_ops.GDone ls else potential_ops.GMore,d,dd),mb,ix))"

definition tband_head_result :: "nat \<Rightarrow> nat \<Rightarrow> potential_ops.gres \<times> bool list \<times> nat list
    \<Rightarrow> ((potential_ops.gres \<times> nat \<times> nat) \<times> bool list \<times> nat list) tick" where
  "tband_head_result n d r = (case r of (g,mb,ix) \<Rightarrow>
    case g of potential_ops.GNeg \<Rightarrow> tret ((g,0,0),mb,ix)
    | potential_ops.GDone ls \<Rightarrow> tret ((g,0,0),mb,ix)
    | potential_ops.GMore \<Rightarrow>
       (if n \<le> 16 \<or> d < 2 then tret ((potential_ops.GNeg,0,0),mb,ix)
        else step 1 ((g,d,d div 64),mb,ix)))"

definition tband_head :: "wmp_csr \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list
    \<Rightarrow> ((potential_ops.gres \<times> nat \<times> nat) \<times> bool list \<times> nat list) tick" where
  "tband_head gr vs inc mb ix = (case gr of (st,to,eid,cst) \<Rightarrow> do {
    n \<leftarrow> tlen vs;
    d \<leftarrow> step 3 (min inc (4 * n));
    if n = 0 then tret ((potential_ops.GDone [],0,0),mb,ix)
    else do { tr \<leftarrow> rtrial st to eid cst vs mb ix; tband_head_result n d tr } })"

definition Kbhead_class :: "(char list,nat) acost" where
  "Kbhead_class = cost ''if'' 3 + cost ''icmp_sle'' 1 + cost ''icmp_slt'' 1 + cost ''or'' 1 + cost ''udiv'' 1"

lemma wfR2_Kbhead_class: "wfR2 Kbhead_class"
  unfolding Kbhead_class_def by simp

lemma wbhead_class_spec:
  "64 < max_snat LENGTH('l::len2) \<Longrightarrow>
    wbhead_class TYPE('l) n d tr \<le> SPECT
      (emb (\<lambda>r. wbhead_obs r = tval (tband_head_result n d (wgs_trial_observe tr))) (lift_acost Kbhead_class))"
proof -
  assume wd: "64 < max_snat LENGTH('l)"
  obtain bad ok ls mb ix where tr: "tr = ((bad,ok,ls),mb,ix)" by (cases tr) auto
  show ?thesis using wd
  unfolding tr wbhead_class_def wbhead_obs_def tband_head_result_def wgs_trial_observe_def wgs_run_observe_def SPECc2_def
  apply (simp only: prod.case)
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by ((rule emb_leI, (simp add: tick_simps potential_ops.gres.case; fail), (unfold Kbhead_class_def lift_acost_propagate lift_acost_cost)?, sc_solve,
    (simp add: sym_cost_simps lift_acost_zero)?) | simp)+
qed

definition Kbhead :: "(char list,nat) acost" where
  "Kbhead = Kbhead_class + (Kgs_trial_total + (blk_wm + (cost ''icmp_eq'' 1 +
     (cost ''if'' 1 + (cost ''mul'' 1 + cost'_narray_new 0)))))"

lemma Kbhead_parts:
  "Kbhead_class \<le> Kbhead" "Kgs_trial_total \<le> Kbhead" "blk_wm \<le> Kbhead"
  "cost ''icmp_eq'' 1 \<le> Kbhead" "cost ''if'' 1 \<le> Kbhead"
  "cost ''mul'' 1 \<le> Kbhead" "cost'_narray_new 0 \<le> Kbhead"
  unfolding Kbhead_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kbhead: "wfR2 Kbhead"
  unfolding Kbhead_def blk_wm_def by (simp add: wfR2_Kbhead_class wfR2_Kgs_trial_total)

context signed_rows
begin

theorem wbhead_simr:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and blank: "length mb = N" "\<forall>v<N. \<not> mb ! v" "length ix = N"
    and wd: "N < max_snat LENGTH('l::len2)" "2 * length to + 1 < max_snat LENGTH('l)"
      "64 < max_snat LENGTH('l)" "2 * length vs + mag cst < max_snat LENGTH('l)"
      "4 * length vs < max_snat LENGTH('l)"
  shows "simr (\<lambda>r s. wbhead_obs r = s) Kbhead
    (tband_head (st,to,eid,cst) vs inc mb ix)
    (wbhead TYPE('l) (st,to,eid,cst) vs (length vs) inc mb ix)"
proof -
  let ?C = Kbhead
  let ?n = "length vs"
  let ?cap = "4 * ?n"
  let ?d = "min inc ?cap"
  let ?tr = "rtrial st to eid cst vs mb ix"
  let ?hd = "tband_head (st,to,eid,cst) vs inc mb ix"
  let ?E = "\<lambda>r. wbhead_obs r = tval ?hd"
  let ?p = "if ?n = 0 then 1 else 1 + (1 + (ttime ?tr + 1))"
  have S: "wbhead_class TYPE('l) ?n ?d tr \<le> SPECT (emb
      (\<lambda>r. wbhead_obs r = tval (tband_head_result ?n ?d (wgs_trial_observe tr))) (lift_acost (1 *m ?C)))" for tr
    by (rule spec_oneK[OF wbhead_class_spec[OF wd(3)] Kbhead_parts(1)])
  have w16: "16 < max_snat LENGTH('l)" using wd(3) by linarith
  have T: "wgs_trial TYPE('l) (st,to,eid,cst) vs ?n mb ix \<le> SPECT (emb
      (\<lambda>r. wgs_trial_observe r = tval ?tr) (lift_acost (ttime ?tr *m ?C)))"
    using simr_mono[OF wgs_trial_simr[OF vs blank wd(1,2) w16 wd(4)] Kbhead_parts(2)]
    unfolding simr_def .
  have emp: "doN { ls \<leftarrow> wmsetup_labels TYPE('l) 0; RETURN (1,ls,0,0,mb,ix) }
     \<le> SPECT (emb ?E (lift_acost (?p *m ?C)))" if empty: "?n = 0"
  proof -
    have a: "wmsetup_labels TYPE('l) 0 \<le> SPECT (emb (\<lambda>x. x = []) (lift_acost (1 *m ?C)))"
      using spec_oneK[OF wmsetup_labels_spec[where n=0] Kbhead_parts(7)] by simp
    have H: "doN { ls \<leftarrow> wmsetup_labels TYPE('l) 0; RETURN (1,ls,0,0,mb,ix) }
      \<le> SPECT (emb ?E (lift_acost ((1+0) *m ?C)))"
      apply (rule spec_bindK[OF a], hypsubst, rule spec_retK[where n=0])
      using empty by (simp add: tband_head_def wbhead_obs_def tick_simps)
    show ?thesis using H empty by simp
  qed


  have nz: "doN { cap \<leftarrow> SPECc2 ''mul'' (*) 4 ?n; d \<leftarrow> wmin TYPE('l) inc cap;
                   tr \<leftarrow> wgs_trial TYPE('l) (st,to,eid,cst) vs ?n mb ix;
                   wbhead_class TYPE('l) ?n d tr }
     \<le> SPECT (emb ?E (lift_acost (?p *m ?C)))" if ne: "?n \<noteq> 0"
  proof -
    have E: "tval ?hd = tval (tband_head_result ?n ?d (tval ?tr))"
      using ne by (simp add: tband_head_def tick_simps)
    show ?thesis unfolding if_not_P[OF ne]
      apply (rule spec_bindK[OF specc2_K[OF Kbhead_parts(6)]], hypsubst)
      apply (rule spec_bindK[OF wmin_K[OF Kbhead_parts(3)]], hypsubst)
      apply (rule spec_bindK[OF T])
      by (rule spec_postK[OF S]) (simp add: E)
  qed
  have A: "wbhead TYPE('l) (st,to,eid,cst) vs ?n inc mb ix \<le>
     SPECT (emb ?E (lift_acost ((1 + (?p + 1)) *m ?C)))"
    unfolding wbhead_def
    apply (rule spec_assertK, use wd(3,5) in simp)
    apply (rule spec_bindK[OF specc2_K[OF Kbhead_parts(4)]], hypsubst)
    by (rule mif_K[OF emp nz Kbhead_parts(5)])
  have price: "1 + (?p + 1) \<le> ttime ?hd"
    by (cases vs) (simp_all add: tband_head_def tick_simps)
  show ?thesis unfolding simr_def by (rule spec_moreK[OF A price])
qed

lemmas wbhead_llvm =
  llvm_costed_refinement[OF wbhead_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
    OF wbhead_simr[unfolded simr_def]]

end

context band_word_ram
begin

lemma rband_head_split:
  fixes q :: "(mresult \<times> bws) tick"
  assumes h: "h = tband_head (st True,to True,eid True,cst) vs inc mb ix"
    and p: "p = rband (Suc f) vs inc (xw,mb,ix,mm,sq)"
    and q: "q = (do {
    hd \<leftarrow> h;
    (case hd of ((g,d,dd),mb',ix') \<Rightarrow>
      (case g of
        potential_ops.GNeg \<Rightarrow> tret (NegCycle,(xw,mb',ix',mm,sq))
      | potential_ops.GDone ls \<Rightarrow> tret (Return ls,(xw,mb',ix',mm,sq))
      | potential_ops.GMore \<Rightarrow> do {
          sh \<leftarrow> band_ram.rshape ms bL N st to eid cl dd d bb r lt btab vs xw;
          rexec (rband f) (fst sh) (snd sh,mb',ix',mm,sq) })) })"
  shows "tval p = tval q" "ttime p = ttime q"
proof -
  let ?tr = "rtrial (st True) (to True) (eid True) cst vs mb ix"
  obtain g mb' ix' where v: "tval ?tr = (g,mb',ix')" by (cases "tval ?tr") auto
  show "tval p = tval q" "ttime p = ttime q"
    unfolding p q h rband.simps tband_head_def prod.case
    by (cases g; simp add: tband_head_result_def potential_ops.gres.case tick_simps v)+
qed

lemma wbhead_band_simr:
  assumes C: "BC B" and vs: "distinct vs" "set vs \<subseteq> V"
    and W: "bws_ok (xw,mb,ix,mm,sq)"
    and wd: "2 * B + 1 < max_snat LENGTH('l::len2)" "64 < max_snat LENGTH('l)"
    and budget: "tok B (xw,mb,ix,mm,sq) t"
  shows "simr (\<lambda>r s. wbhead_obs r = s) Kbhead
    (tband_head (st True,to True,eid True,cst) vs inc mb ix)
    (wbhead TYPE('l) (st True,to True,eid True,cst) vs (length vs) inc mb ix)"
proof -
  have vN: "set vs \<subseteq> {..<N}" using vs(2) by simp
  have nN: "length vs \<le> N" using card_mono[OF _ vN] distinct_card[OF vs(1)] by simp
  have B: "4 * N \<le> B" "length (to True) \<le> B" using C by (simp_all add: BC_def)
  have H: "N < max_snat LENGTH('l)" "2 * length (to True) + 1 < max_snat LENGTH('l)"
    "2 * length vs + mag cst < max_snat LENGTH('l)" "4 * length vs < max_snat LENGTH('l)"
    using nN B wd(1) budget by linarith+
  have w: "mb = replicate N False" "ix = replicate N 0" using W by (simp_all add: bws_ok_def)
  have blank: "length mb = N" "\<forall>u<N. \<not> mb ! u" "length ix = N" using w by simp_all
  show ?thesis by (rule Bs.rows.wbhead_simr[OF vs(1) vN blank H(1,2) wd(2) H(3,4)])
qed


end

subsection \<open>Band Head Model\<close>

lemma tband_head_expand:
  assumes r: "tval (tband_head gr vs inc mb ix) = ((potential_ops.GMore,d,dd),mb',ix')"
  shows "16 < length vs" "d = min inc (4 * length vs)" "2 \<le> d" "dd = d div 64"
proof -
  obtain st to eid cst where gr: "gr = (st,to,eid,cst)" by (cases gr) auto
  let ?tr = "rtrial st to eid cst vs mb ix"
  obtain g m i where v: "tval ?tr = (g,m,i)" by (cases "tval ?tr") auto
  have "tval (tband_head gr vs inc mb ix) =
      (if vs = [] then ((potential_ops.GDone [],0,0),mb,ix)
       else tval (tband_head_result (length vs) (min inc (4 * length vs)) (g,m,i)))"
    unfolding gr tband_head_def prod.case by (simp add: v)
  then have x: "(if vs = [] then ((potential_ops.GDone [],0,0),mb,ix)
       else tval (tband_head_result (length vs) (min inc (4 * length vs)) (g,m,i))) =
       ((potential_ops.GMore,d,dd),mb',ix')" using r by simp
  have H: "16 < length vs \<and> d = min inc (4 * length vs) \<and> 2 \<le> d \<and> dd = d div 64"
    using x by (cases g rule: potential_ops.gres.exhaust; auto simp: tband_head_result_def potential_ops.gres.case
        potential_ops.gres.distinct split: if_splits)
  then show "16 < length vs" "d = min inc (4 * length vs)" "2 \<le> d" "dd = d div 64" by auto
qed

subsection \<open>Reserving the counted vertex charges for flattening\<close>

context band_word_ram
begin

abbreviation "wb_child_clock f ks W i \<equiv> ttime (wbsk_call (rband f) ks W i) - length (fst (ks ! i))"
abbreviation "wb_child_clocks f ks W \<equiv> sum_list (map (wb_child_clock f ks W) [0..<length ks])"

lemma wb_rband_clock_ge: "0 < f \<Longrightarrow> length vs \<le> ttime (rband f vs inc W)"
proof -
  assume "0 < f"
  then obtain u where f: "f = Suc u" by (auto simp: gr0_conv_Suc)
  obtain xw mb ix mm sq where W: "W = (xw,mb,ix,mm,sq)" by (cases W) auto
  show ?thesis unfolding f W rband.simps(2) prod.case tick_simps by simp
qed

lemma wb_child_net_sum:
  assumes "0 < f"
  shows "wb_child_clocks f ks W + (sum_list (map (length \<circ> fst) ks) + length ks) =
       ttime (rsolve_kids (rband f) ks W)"
proof -
  let ?is = "[0..<length ks]"
  let ?l = "\<lambda>i. length (fst (ks ! i))"
  let ?t = "\<lambda>i. ttime (wbsk_call (rband f) ks W i)"
  have eq: "wb_child_clock f ks W i + ?l i = ?t i" for i
    using wb_rband_clock_ge[OF assms, of "fst (ks ! i)" "snd (ks ! i)" "snd (wbsk_value (rband f) ks W i)"] by simp
  have Clock: "wb_child_clocks f ks W + sum_list (map ?l ?is) = sum_list (map ?t ?is)"
    by (simp only: sum_list_addf[symmetric] eq)
  note T = wbsk_child_time_sum[where ks=ks and solve="rband f" and W=W]
  show ?thesis unfolding wbsk_child_vertices_sum[symmetric] add.assoc[symmetric] Clock using T .
qed

lemma wb_head_net:
  "ttime (tband_head (st True,to True,eid True,cst) vs inc mb ix)
       \<le> 2 * (ttime (tband_head (st True,to True,eid True,cst) vs inc mb ix) - length vs)"
proof -
  let ?h = "ttime (tband_head (st True,to True,eid True,cst) vs inc mb ix)"
  have "2 * length vs \<le> ?h"
    by (cases vs) (simp_all add: tband_head_def rtrial_flat tick_simps)
  then show ?thesis by presburger
qed

lemma wb_head_local:
  "4 \<le> ttime (tband_head (st True,to True,eid True,cst) vs inc mb ix) - length vs"
  by (cases vs) (simp_all add: tband_head_def tick_simps)

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.wb_child_net_sum
       band_word_ram.wb_head_net band_word_ram.wb_head_local}) then ()
  else error "The Band execution clock identities depend on an oracle"
\<close>

subsection \<open>Counted prerequisites for expanding a Band node\<close>

context band_word_ram
begin

abbreviation "rbex_head vs inc mb ix \<equiv> tband_head (st True,to True,eid True,cst) vs inc mb ix"
abbreviation "rbex_shape vs d dd xw \<equiv> band_ram.rshape ms bL N st to eid cl dd d bb r lt btab vs xw"
abbreviation "rbex_exec f vs d dd xw mb' ix' mm sq \<equiv>
  rexec (rband f) (fst (tval (rbex_shape vs d dd xw))) (snd (tval (rbex_shape vs d dd xw)),mb',ix',mm,sq)"

text \<open>The charged head includes the diameter division. With a GMore
  result, the remainder consists exactly of Shape and the node execution.\<close>

lemma rband_expand_split:
  assumes H: "tval (rbex_head vs inc mb ix) = ((potential_ops.GMore,d,dd),mb',ix')"
  shows "tval (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) = tval (rbex_exec f vs d dd xw mb' ix' mm sq)"
    "ttime (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) =
      ttime (rbex_head vs inc mb ix) + ttime (rbex_shape vs d dd xw) + ttime (rbex_exec f vs d dd xw mb' ix' mm sq)"
proof -
  let ?q = "do {
    hd \<leftarrow> rbex_head vs inc mb ix;
    (case hd of ((g,d,dd),m,i) \<Rightarrow>
      (case g of
        potential_ops.GNeg \<Rightarrow> tret (NegCycle,(xw,m,i,mm,sq))
      | potential_ops.GDone ls \<Rightarrow> tret (Return ls,(xw,m,i,mm,sq))
      | potential_ops.GMore \<Rightarrow> do {
          a \<leftarrow> rbex_shape vs d dd xw;
          rexec (rband f) (fst a) (snd a,m,i,mm,sq) })) }"
  note E = rband_head_split[where q="?q", OF refl refl refl]
  show "tval (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) = tval (rbex_exec f vs d dd xw mb' ix' mm sq)"
    using E(1) by (simp only: tick_simps H prod.case potential_ops.gres.case)
  show "ttime (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) =
      ttime (rbex_head vs inc mb ix) + ttime (rbex_shape vs d dd xw) + ttime (rbex_exec f vs d dd xw mb' ix' mm sq)"
    using E(2)
    by (simp only: tick_simps H prod.case potential_ops.gres.case add.assoc)
qed

lemma rband_expand_head_clean:
  assumes H: "tval (rbex_head vs inc mb ix) = ((potential_ops.GMore,d,dd),mb',ix')"
    and vs: "sorted_wrt (<) vs" "set vs \<subseteq> V"
    and W: "bws_ok (xw,mb,ix,mm,sq)"
  shows "mb' = mb" "ix' = ix"
proof -
  have dis: "distinct vs" using vs(1) by (simp add: strict_sorted_iff)
  have vN: "set vs \<subseteq> {..<N}" using vs(2) by simp
  have W0: "mb = replicate N False" "ix = replicate N 0" using W by (simp_all add: bws_ok_def)
  have TR: "tval (rtrial (st True) (to True) (eid True) cst vs mb ix) =
        (trial_region N (st True) (to True) (eid True) cst vs,mb,ix)"
    unfolding W0 by (rule rtrial_spec(1)[OF csr(1)[of True] csr(2)[of True] csr(3)[of True] _ dis vN])
      (use csr(5) in blast)
  have ne: "vs \<noteq> []" using tband_head_expand(1)[OF H] by auto
  have Head: "tval (rbex_head vs inc mb ix) =
      tval (tband_head_result (length vs) (min inc (4 * length vs))
              (trial_region N (st True) (to True) (eid True) cst vs,mb,ix))"
    unfolding tband_head_def prod.case by (simp add: ne TR)
  have "(mb',ix') = (mb,ix)" using H[unfolded Head]
    by (cases "trial_region N (st True) (to True) (eid True) cst vs"
          rule: potential_ops.gres.exhaust;
        auto simp: tband_head_result_def potential_ops.gres.case potential_ops.gres.distinct split: if_splits)
  then show "mb' = mb" "ix' = ix" by simp_all
qed

lemma rband_expand_shape_ready:
  assumes H: "tval (rbex_head vs inc mb ix) = ((potential_ops.GMore,d,dd),mb',ix')"
    and vs: "sorted_wrt (<) vs" "set vs \<subseteq> V"
    and W: "bws_ok (xw,mb,ix,mm,sq)" "bm B (xw,mb,ix,mm,sq)"
    and C: "BC B" and T: "tok B (xw,mb,ix,mm,sq) (ttime (rband (Suc f) vs inc (xw,mb,ix,mm,sq)))"
  shows "16 < length vs" "length vs \<le> N"
    "d = min inc (4 * length vs)" "2 \<le> d" "d \<le> 4 * N" "dd = d div 64"
    "mb' = replicate N False" "ix' = replicate N 0"
    "band_ram.rws_ok N r k w xw" "band_ram.wmag B (band_ram.xws xw)"
    "band_ram.bconst bL N to cl dd d bb r k w Tm B"
    "band_ram.ep (band_ram.xws xw) + ttime (rbex_shape vs d dd xw) \<le> B"
proof -
  note D = tband_head_expand[OF H]
  note E = rband_expand_split[OF H, where f=f and xw=xw and mm=mm and sq=sq]
  show "16 < length vs" "d = min inc (4 * length vs)" "2 \<le> d" "dd = d div 64" by (fact D)+
  have dis: "distinct vs" using vs(1) by (simp add: strict_sorted_iff)
  have vN: "set vs \<subseteq> {..<N}" using vs(2) by simp
  have nN: "length vs \<le> N" using card_mono[OF _ vN] distinct_card[OF dis] by simp
  show "length vs \<le> N" by fact
  show dN: "d \<le> 4 * N" using D(2) nN by linarith
  show "mb' = replicate N False" "ix' = replicate N 0"
    using rband_expand_head_clean[OF H vs W(1)] W(1) by (simp_all add: bws_ok_def)
  show "band_ram.rws_ok N r k w xw" "band_ram.wmag B (band_ram.xws xw)"
    using W by (simp_all add: bws_ok_def bm_def)
  show "band_ram.bconst bL N to cl dd d bb r k w Tm B" using C D(3,4) dN by (simp add: BC_def)
  have Ep: "band_ram.ep (band_ram.xws xw) = bep (xw,mb,ix,mm,sq)" by simp
  show "band_ram.ep (band_ram.xws xw) + ttime (rbex_shape vs d dd xw) \<le> B"
    using T E(2) Ep by linarith
qed

text \<open>The Shape result supplies the lawful geometry and decreases the
  fuel for every child. Its epoch growth is charged before passing the
  remaining budget to node execution.\<close>

theorem rband_expand_children:
  assumes H: "tval (rbex_head vs inc mb ix) = ((potential_ops.GMore,d,dd),mb',ix')"
    and vs: "sorted_wrt (<) vs" "set vs \<subseteq> V"
    and I: "call_inv edges c (set vs) inc" and F: "sum ((!) masses) (set vs) + inc < Suc f"
    and W: "bws_ok (xw,mb,ix,mm,sq)" "bm B (xw,mb,ix,mm,sq)"
    and C: "BC B" and T: "tok B (xw,mb,ix,mm,sq) (ttime (rband (Suc f) vs inc (xw,mb,ix,mm,sq)))"
    and S: "tval (rbex_shape vs d dd xw) = (RNode Ps ks t bi outs wd bo,xw')"
  shows "Ps = vs" "nsorted (RNode Ps ks t bi outs wd bo)"
    "nabs (RNode Ps ks t bi outs wd bo) = band_shape_at c (set vs) d"
    "band_lawful edges c d (nabs (RNode Ps ks t bi outs wd bo))"
    "\<Union>(set (map (set \<circ> fst) ks)) = set Ps"
    "\<And>Ks e. (Ks,e) \<in> set ks \<Longrightarrow> sorted_wrt (<) Ks \<and> set Ks \<subseteq> set Ps \<and> set Ks \<subseteq> V \<and>
        1 \<le> e \<and> call_inv edges c (set Ks) e \<and> sum ((!) masses) (set Ks) + e < f"
    "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
    "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
       (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    "length ks \<le> length vs + 3" "length outs \<le> 2 * length vs + 5"
    "bws_ok (xw',mb',ix',mm,sq)" "bm B (xw',mb',ix',mm,sq)"
    "bep (xw',mb',ix',mm,sq) \<le> bep (xw,mb,ix,mm,sq) + ttime (rbex_shape vs d dd xw)"
    "tok B (xw',mb',ix',mm,sq) (ttime (rexec (rband f) (RNode Ps ks t bi outs wd bo) (xw',mb',ix',mm,sq)))"
    "tval (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) =
       tval (rexec (rband f) (RNode Ps ks t bi outs wd bo) (xw',mb',ix',mm,sq))"
    "ttime (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) = ttime (rbex_head vs inc mb ix) +
       ttime (rbex_shape vs d dd xw) + ttime (rexec (rband f) (RNode Ps ks t bi outs wd bo) (xw',mb',ix',mm,sq))"
proof -
  note D = rband_expand_shape_ready[OF H vs W C T]
  note RS = rshape_at[OF D(4,5) vs(2,1) D(9)]
  note E = rband_expand_split[OF H, where f=f and xw=xw and mm=mm and sq=sq]
  let ?sh = "rbex_shape vs d dd xw"
  let ?nd = "RNode Ps ks t bi outs wd bo"
  let ?ex = "rexec (rband f) ?nd (xw',mb',ix',mm,sq)"
  let ?ksA = "map (\<lambda>(l,e). (set l,e)) ks"
  let ?outsA = "map (\<lambda>(q,l). (q,set l)) outs"
  let ?X = "set vs"
  let ?v = "sum ((!) masses) ?X"
  have dis: "distinct vs" using vs(1) by (simp add: strict_sorted_iff)
  have cv: "card ?X = length vs" by (rule distinct_card[OF dis])
  have XX: "?X \<noteq> {}" using D(1) by auto
  have dX: "d \<le> 4 * card ?X" unfolding D(3) cv by simp
  have Id: "call_inv edges c ?X d" using call_inv_clip[OF I] unfolding D(3) cv .
  note L = band_layout[OF low vs(2) XX Id D(4) dX]
  show NB: "nabs ?nd = band_shape_at c ?X d" using RS(1) S D(6) by simp
  show ND: "nsorted ?nd" using RS(2) S D(6) by simp
  show Law: "band_lawful edges c d (nabs ?nd)" using L NB by simp
  have Dom: "set Ps = ?X"
  proof -
    have "node_domain (nabs ?nd) = set Ps" by (simp add: nabs_def)
    moreover have "node_domain (band_shape_at c ?X d) = ?X" using L by blast
    ultimately show ?thesis using NB by simp
  qed
  have So: "sorted_wrt (<) Ps" using ND by (simp add: nsorted_def)
  have A: "sorted_list_of_set (set Ps) = Ps" by (rule sorted_set_eq[OF So])
  have A': "sorted_list_of_set (set vs) = Ps" using A unfolding Dom .
  show PV: "Ps = vs" by (rule trans[OF A'[symmetric] sorted_set_eq[OF vs(1)]])
  have KA: "node_kids (band_shape_at c ?X d) = ?ksA" by (simp add: NB[symmetric] nabs_def)
  have OA: "node_outer (band_shape_at c ?X d) = ?outsA" by (simp add: NB[symmetric] nabs_def)
  have Lk: "\<forall>(A,e)\<in>set ?ksA. call_inv edges c A e \<and> A \<subseteq> ?X \<and> 1 \<le> e \<and>
        sum ((!) masses) A + e < ?v + d" using L unfolding KA by blast
  have Kid: "sorted_wrt (<) Ks \<and> set Ks \<subseteq> set Ps \<and> set Ks \<subseteq> V \<and>
        1 \<le> e \<and> call_inv edges c (set Ks) e \<and> sum ((!) masses) (set Ks) + e < f"
    if m: "(Ks,e) \<in> set ks" for Ks e
  proof -
    have M: "(set Ks,e) \<in> set ?ksA" using m by force
    have K: "call_inv edges c (set Ks) e \<and> set Ks \<subseteq> ?X \<and> 1 \<le> e \<and>
          sum ((!) masses) (set Ks) + e < ?v + d" using bspec[OF Lk M] by simp
    have SK: "sorted_wrt (<) Ks" using ND m by (auto simp: nsorted_def)
    have "d \<le> inc" unfolding D(3) by simp
    then show ?thesis using K SK vs(2) F Dom by auto
  qed
  show "\<And>Ks e. (Ks,e) \<in> set ks \<Longrightarrow> sorted_wrt (<) Ks \<and> set Ks \<subseteq> set Ps \<and> set Ks \<subseteq> V \<and>
        1 \<le> e \<and> call_inv edges c (set Ks) e \<and> sum ((!) masses) (set Ks) + e < f" by (rule Kid)
  show "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps" using Kid by force
  have NAbs: "nabs ?nd = Band_Node (set Ps) ?ksA t bi ?outsA wd bo" by (simp add: nabs_def)
  have Pad: "padded_refinement edges c t (set Ps) (map fst ?ksA)"
    using Law unfolding NAbs band_lawful_def band_node.case by blast
  show "\<Union>(set (map (set \<circ> fst) ks)) = set Ps"
    using refinement_union[OF Pad] by (simp add: comp_def case_prod_unfold)
  show "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
     (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
  proof
    fix z assume Z: "z \<in> set outs"
    have M: "(fst z,set (snd z)) \<in> set ?outsA" using Z by (auto simp: case_prod_unfold)
    have Sub: "set (snd z) \<subseteq> set Ps" by (rule lawful_outs[OF Law[unfolded NAbs] M])
    have Sort: "sorted_wrt (<) (snd z)" using ND Z by (simp add: nsorted_def)
    have Sel: "case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i))"
    proof (cases "fst z")
      case (Some i)
      have M': "(Some i,set (snd z)) \<in> set ?outsA" using M Some by simp
      have H: "i < length ?ksA \<and> set (snd z) \<subseteq> fst (?ksA ! i)"
        by (rule lawful_src[OF Law[unfolded NAbs] M'])
      have i: "i < length ks" using H by simp
      have "fst (?ksA ! i) = set (fst (ks ! i))" using i by (simp add: case_prod_unfold)
      then show ?thesis using H Some i by simp
    qed simp
    show "sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
       (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
      using Sort Sub Sel by blast
  qed
  show "length ks \<le> length vs + 3" "length outs \<le> 2 * length vs + 5"
    using RS(5,6) KA OA by simp_all
  interpret Rd: band_ram V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF D(4,5)])
  note SM = Rd.rshape_mag[OF vs(2,1) refl D(9,10) D(11,12)[unfolded D(6)]]
  show "bws_ok (xw',mb',ix',mm,sq)" using RS(3) S D(6,7,8) W(1) by (simp add: bws_ok_def)
  show "bm B (xw',mb',ix',mm,sq)" using SM(3) S D(6) W(2) by (simp add: bm_def)
  show Ep: "bep (xw',mb',ix',mm,sq) \<le> bep (xw,mb,ix,mm,sq) + ttime ?sh"
    using SM(4) S D(6) by simp
  show "tval (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) = tval ?ex" using E(1) S by simp
  show Time: "ttime (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) =
      ttime (rbex_head vs inc mb ix) + ttime ?sh + ttime ?ex" using E(2) S by simp
  show "tok B (xw',mb',ix',mm,sq) (ttime ?ex)" using Time T Ep by linarith
qed

lemma rband_counted_child_answer:
  fixes Ks :: "nat list"
  assumes K: "sorted_wrt (<) Ks" "set Ks \<subseteq> V" "1 \<le> e"
    "call_inv edges c (set Ks) e" "sum ((!) masses) (set Ks) + e < f"
  shows "region_answer edges c (set Ks) Ks (bsolve f (set Ks) e)"
proof -
  have A: "region_answer edges c (set Ks) (sorted_list_of_set (set Ks)) (Bs.run_bands f (set Ks) e)"
    by (rule Bs.band_region_answer) (use K in \<open>auto simp: recursion.vol_def[OF band_recursion]\<close>)
  show ?thesis using A unfolding sorted_set_eq[OF K(1)] .
qed

lemma rband_counted_child_value:
  fixes Ks :: "nat list"
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)"
    and K: "sorted_wrt (<) Ks" "set Ks \<subseteq> V" "1 \<le> e"
      "call_inv edges c (set Ks) e" "sum ((!) masses) (set Ks) + e < f"
    and W: "bws_ok W"
  shows "fst (tval (rband f Ks e W)) = bsolve f (set Ks) e"
    "bws_ok (snd (tval (rband f Ks e W)))"
    "mag (fst (tval (rband f Ks e W))) \<le> 2*N"
    "ttime (rband f Ks e W) \<le> (2 * Q + 200) * ntsum nwork (band_calls c f (set Ks) e) + 4 - 50 * sum ((!) masses) (set Ks)"
proof -
  note V = rband_spec[OF SQ K W]
  show A: "fst (tval (rband f Ks e W)) = bsolve f (set Ks) e"
    and "bws_ok (snd (tval (rband f Ks e W)))" using V by blast+
  show "mag (fst (tval (rband f Ks e W))) \<le> 2*N" unfolding A
    by (rule ans_mag[OF rband_counted_child_answer[OF K]]) (use K(2) in simp)
  show "ttime (rband f Ks e W) \<le> (2 * Q + 200) * ntsum nwork (band_calls c f (set Ks) e) + 4 - 50 * sum ((!) masses) (set Ks)"
    using V by (blast intro: le_sub_nat)
qed

abbreviation "rbex_kvalue solve ks W \<equiv> tval (rsolve_kids solve ks W)"
abbreviation "rbex_inner solve Ps ks bi outs bo W \<equiv> rinner Ps ks bi outs bo (fst (rbex_kvalue solve ks W)) (snd (rbex_kvalue solve ks W))"

lemma rexec_counted_split:
  shows "tval (rexec solve (RNode Ps ks t bi outs wd bo) W) =
     (if NegCycle \<in> set (fst (rbex_kvalue solve ks W)) then (NegCycle,snd (rbex_kvalue solve ks W))
      else tval (rbex_inner solve Ps ks bi outs bo W))"
    "ttime (rexec solve (RNode Ps ks t bi outs wd bo) W) =
     ttime (rsolve_kids solve ks W) + (length ks + 1) +
       (if NegCycle \<in> set (fst (rbex_kvalue solve ks W)) then 0 else ttime (rbex_inner solve Ps ks bi outs bo W))"
  unfolding rexec_def rnode.case by (simp_all add: add.assoc)

lemma rexec_counted_children_tok:
  assumes T: "tok B W (ttime (rexec solve (RNode Ps ks t bi outs wd bo) W))"
  shows "tok B W (ttime (rsolve_kids solve ks W))"
proof -
  have "ttime (rsolve_kids solve ks W) \<le> ttime (rexec solve (RNode Ps ks t bi outs wd bo) W)"
    unfolding rexec_counted_split(2) by simp
  then show ?thesis using T by linarith
qed

text \<open>The counted child run supplies exact successful rows and the
  next epoch budget. In the negative branch the caller can stop after the
  children, without requiring the inner stage.\<close>

theorem rband_expand_inner:
  fixes A :: "nat set \<Rightarrow> nat \<Rightarrow> mresult" and F :: "nat list \<Rightarrow> nat \<Rightarrow> nat"
  assumes B: "2 * N \<le> B"
    and K: "\<And>Ks e W. (Ks,e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow>
       fst (tval (solve Ks e W)) = A (set Ks) e \<and> bws_ok (snd (tval (solve Ks e W))) \<and> ttime (solve Ks e W) \<le> F Ks e"
    and Ans: "\<And>Ks e. (Ks,e) \<in> set ks \<Longrightarrow> region_answer edges c (set Ks) Ks (A (set Ks) e)"
    and Dom: "\<And>Ks e. (Ks,e) \<in> set ks \<Longrightarrow> set Ks \<subseteq> V"
    and KM: "\<And>Ks e W. (Ks,e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow> bm B W \<Longrightarrow>
       tok B W (ttime (solve Ks e W)) \<Longrightarrow> tmag (solve Ks e W) \<le> B \<and>
       bm B (snd (tval (solve Ks e W))) \<and> bep (snd (tval (solve Ks e W))) \<le> bep W + ttime (solve Ks e W)"
    and W: "bws_ok W" "bm B W" and T: "tok B W (ttime (rexec solve (RNode Ps ks t bi outs wd bo) W))"
  shows "tok B W (ttime (rsolve_kids solve ks W))"
    "fst (rbex_kvalue solve ks W) = map (\<lambda>(Ks,e). A (set Ks) e) ks"
    "length (fst (rbex_kvalue solve ks W)) = length ks"
    "bws_ok (snd (rbex_kvalue solve ks W))" "bm B (snd (rbex_kvalue solve ks W))"
    "bep (snd (rbex_kvalue solve ks W)) \<le> bep W + ttime (rsolve_kids solve ks W)"
    "NegCycle \<notin> set (fst (rbex_kvalue solve ks W)) \<Longrightarrow>
       \<forall>i<length ks. \<exists>ys. fst (rbex_kvalue solve ks W) ! i = Return ys \<and>
         valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    "NegCycle \<notin> set (fst (rbex_kvalue solve ks W)) \<Longrightarrow>
       tok B (snd (rbex_kvalue solve ks W)) (ttime (rbex_inner solve Ps ks bi outs bo W))"
proof -
  let ?k = "rsolve_kids solve ks W"
  let ?a = "tval ?k"
  let ?in = "rbex_inner solve Ps ks bi outs bo W"
  show Tk: "tok B W (ttime ?k)" by (rule rexec_counted_children_tok[OF T])
  note KS = rsolve_kids_spec[where solve=solve and ks=ks and S=A and F=F, OF K W(1)]
  show R: "fst ?a = map (\<lambda>(Ks,e). A (set Ks) e) ks" and "bws_ok (snd ?a)" using KS by blast+
  show Len: "length (fst ?a) = length ks" by (simp only: R length_map)
  have KV: "bws_ok (snd (tval (solve Ks e W'))) \<and> mag (fst (tval (solve Ks e W'))) \<le> 2 * N"
    if m: "(Ks,e) \<in> set ks" and W': "bws_ok W'" for Ks e W'
  proof -
    have "mag (A (set Ks) e) \<le> 2 * N" by (rule ans_mag[OF Ans[OF m]]) (use Dom[OF m] in simp)
    then show ?thesis using K[OF m W'] by simp
  qed
  have VK: "\<forall>Ks e W. (Ks,e) \<in> set ks \<longrightarrow> bws_ok W \<longrightarrow>
       bws_ok (snd (tval (solve Ks e W))) \<and> mag (fst (tval (solve Ks e W))) \<le> 2 * N"
    using KV by blast
  have MK: "\<forall>Ks e W. (Ks,e) \<in> set ks \<longrightarrow> bws_ok W \<longrightarrow> bm B W \<longrightarrow>
       tok B W (ttime (solve Ks e W)) \<longrightarrow> tmag (solve Ks e W) \<le> B \<and>
       bm B (snd (tval (solve Ks e W))) \<and> bep (snd (tval (solve Ks e W))) \<le> bep W + ttime (solve Ks e W)"
    using KM by blast
  note M = rsolve_kids_mag[OF B VK MK W Tk]
  show "bm B (snd ?a)" and Ep: "bep (snd ?a) \<le> bep W + ttime ?k" using M by blast+
  show "\<forall>i<length ks. \<exists>ys. fst ?a ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    if No: "NegCycle \<notin> set (fst ?a)"
  proof (intro allI impI)
    fix i assume i: "i < length ks"
    have m: "(fst (ks ! i), snd (ks ! i)) \<in> set ks" using i by simp
    have e: "fst ?a ! i = A (set (fst (ks ! i))) (snd (ks ! i))" using i R by (simp add: case_prod_unfold)
    have "fst ?a ! i \<in> set (fst ?a)" using i Len by simp
    then have "fst ?a ! i \<noteq> NegCycle" using No by auto
    then obtain ys where ys: "fst ?a ! i = Return ys" by (cases "fst ?a ! i") auto
    show "\<exists>ys. fst ?a ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
      using Ans[OF m] ys e by (simp add: region_answer_def)
  qed
  show "tok B (snd ?a) (ttime ?in)" if No: "NegCycle \<notin> set (fst ?a)"
  proof -
    have Time: "ttime (rexec solve (RNode Ps ks t bi outs wd bo) W) = ttime ?k + (length ks + 1) + ttime ?in"
      by (simp only: rexec_counted_split(2) if_not_P[OF No])
    show ?thesis using T Time Ep by linarith
  qed
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.rband_expand_split
    band_word_ram.rband_expand_shape_ready band_word_ram.rband_expand_children
    band_word_ram.rband_counted_child_answer band_word_ram.rband_counted_child_value
    band_word_ram.rexec_counted_split band_word_ram.rexec_counted_children_tok
    band_word_ram.rband_expand_inner}) then ()
  else error "The counted Band expansion facts depend on an oracle"
\<close>

subsection \<open>Composing the weighted child loop and the Band node finish\<close>

definition Kbexec :: "(char list,nat) acost" where
  "Kbexec = Kflat_all + ((8 *m Kbsolve) + (4 *m Kbfinish))"

lemma wfR2_Kbexec: "wfR2 Kbexec"
  unfolding Kbexec_def by (simp add: wfR2_Kflat_all wfR2_Kbsolve wfR2_Kbfinish wfR2_costmult)

context band_word_ram
begin

lemma wb_execute_spec:
  assumes f: "0 < f" and C: "wfR2 C"
    and cfg: "fst cfg = (st True,to True,eid True,cst)"
    and Q0: "wbws_rel K cfg W m"
    and H: "wbsk_weighted (\<lambda>_. wbws_rel K cfg) (\<lambda>_. wbws_fail cfg)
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
    SPECT (emb (\<lambda>r. wb_exec_rel K cfg r (tval E))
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
  let ?out = "\<lambda>r. wb_exec_rel K cfg r (tval E)"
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
  let ?G = "\<lambda>_ . wbws_fail cfg"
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
    note F = wbex_finish_good[where bi=bi and bo=bo, OF cfg P ks outs len ready(2)[OF r(1)] ready(1)[OF r(1)]
      r(3) fit counts(2) ready(3)[OF r(1)]]
    show ?thesis using F by (simp only: True r(2) V if_not_P[OF r(1)])
  next
    case False
    have r: "?neg" "cs = []" "wbws_fail cfg w"
      using q False unfolding wbsk_auth_result_def prod.case Let_def a[symmetric] by auto
    note F = wbex_finish_bad[where K=K and W="snd a" and Ps=Ps and np="length Ps"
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
    OF _ wb_execute_spec]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_word_ram.wb_execute_spec band_word_ram.wb_execute_llvm}) then ()
  else error "The weighted Band node execution depends on an oracle"
\<close>

subsection \<open>Band Rec Leaf\<close>

definition wb_band_rel :: "nat \<Rightarrow> wb_config \<Rightarrow> nat list \<Rightarrow> (nat list \<times> wb_exec_out)
  \<Rightarrow> (mresult \<times> band_word_ram.bws) \<Rightarrow> bool" where
  "wb_band_rel K cfg vs r p \<longleftrightarrow> fst r = vs \<and> wb_exec_rel K cfg (snd r) p"

lemma wbhead_obs_expand:
  assumes "1 < tag"
  shows "wbhead_obs (tag,ls,d,dd,mb,ix) = ((potential_ops.GMore,d,dd),mb,ix)"
  using assms by (auto simp: wbhead_obs_def)

context band_word_ram
begin

lemma wb_band_leaf:
  assumes H: "wbhead_obs (tag,ls,d,dd,m,i) = tval (rbex_head vs inc mb ix)" and tag: "\<not>1 < tag"
  shows "tval (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) = (mround_result (tag=1,ls),xw,m,i,mm,sq)"
    "ttime (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) = ttime (rbex_head vs inc mb ix)"
proof -
  let ?q = "do {
    hd \<leftarrow> rbex_head vs inc mb ix;
    (case hd of ((g,d,dd),m,i) \<Rightarrow>
      (case g of
        potential_ops.GNeg \<Rightarrow> tret (NegCycle,(xw,m,i,mm,sq))
      | potential_ops.GDone ls \<Rightarrow> tret (Return ls,(xw,m,i,mm,sq))
      | potential_ops.GMore \<Rightarrow> do {
          sh \<leftarrow> rbex_shape vs d dd xw;
          rexec (rband f) (fst sh) (snd sh,m,i,mm,sq) })) }"
  note r = rband_head_split[where q="?q", OF refl refl refl]
  have D: "tag = 0 \<or> tag = 1" using tag by (cases tag) auto
  have VT: "tval ?q = (mround_result (tag=1,ls),xw,m,i,mm,sq) \<and>
            ttime ?q = ttime (rbex_head vs inc mb ix)"
  proof (cases "tag = 0")
    case True
    have H0: "tval (rbex_head vs inc mb ix) = ((potential_ops.GNeg,d,dd),m,i)"
      using H True by (simp add: wbhead_obs_def)
    have v: "tval ?q = (NegCycle,xw,m,i,mm,sq)"
      by (simp only: tick_simps H0 prod.case potential_ops.gres.case)
    have t: "ttime ?q = ttime (rbex_head vs inc mb ix)"
      by (simp only: tick_simps H0 prod.case potential_ops.gres.case add_0)
    show ?thesis using v t True by (simp add: mround_result_def)
  next
    case False
    then have one: "tag = 1" using D by simp
    have H1: "tval (rbex_head vs inc mb ix) = ((potential_ops.GDone ls,d,dd),m,i)"
      using H one by (simp add: wbhead_obs_def)
    have v: "tval ?q = (Return ls,xw,m,i,mm,sq)"
      by (simp only: tick_simps H1 prod.case potential_ops.gres.case)
    have t: "ttime ?q = ttime (rbex_head vs inc mb ix)"
      by (simp only: tick_simps H1 prod.case potential_ops.gres.case add_0)
    show ?thesis using v t one by (simp add: mround_result_def)
  qed
  show "tval (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) = (mround_result (tag=1,ls),xw,m,i,mm,sq)"
    by (rule r(1)[THEN trans, OF conjunct1[OF VT]])
  show "ttime (rband (Suc f) vs inc (xw,mb,ix,mm,sq)) = ttime (rbex_head vs inc mb ix)"
    by (rule r(2)[THEN trans, OF conjunct2[OF VT]])
qed

end

subsection \<open>Correctness and time budget for an expanded Band call\<close>

context band_ram
begin

text \<open>The region's window width is independent of the machine-width parameter w.\<close>

lemma wb_band_shape_output:
  assumes H: "shrel_full_sized K Ps ((nk,no,nd),(mua,mwa,mpa,mqa,mbk,mws))
    (RNode Ps' ks t bi os wd bo,(ua,wa,pa,qa,bk,ws))"
  shows "Ps' = Ps" "nk = length ks" "no = length os" "no \<le> 2*nk+1"
    "nd = (map Some ks,t,bi,wb_outer_raw os,wd,bo)"
    "(mua,mwa,mpa,mqa,mbk) = (ua,wa,pa,qa,map Some bk)" "wsr K mws ws"
proof -
  note A = H[unfolded shrel_full_sized_def shrel_full_def shrel_def prod.case fst_conv]
  have D: "wnab Ps nd = RNode Ps' ks t bi os wd bo" using A by simp
  show p: "Ps' = Ps" using D by (cases nd rule: prod_cases6) (simp add: wnab_def)
  have F: "wnode_full nd" using A by simp
  show N: "nd = (map Some ks,t,bi,wb_outer_raw os,wd,bo)"
    using wnab_full_recover[OF F D[unfolded p]] by (simp add: wbout_tag_def case_prod_unfold)
  show "nk = length ks" "no = length os" "no \<le> 2*nk+1"
    using A unfolding N by (simp_all add: wnode_cards_def)
  show "(mua,mwa,mpa,mqa,mbk) = (ua,wa,pa,qa,map Some bk)" "wsr K mws ws" using A by simp_all
qed

end

context band_word_ram
begin

lemma wb_band_expanded:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and C: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
    and Pw: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> inc" "call_inv edges c (set vs) inc"
       "sum ((!) masses) (set vs) + inc < Suc f"
    and W: "bws_ok ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)" "bm B ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)"
    and T: "tok B ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)
       (ttime (rband (Suc f) vs inc ((ua,wa,pa,qa,bk,ws),mb,ix,mm,sq)))"
    and R: "wsr RK.K wm ws"
    and HX: "tval (rbex_head vs inc mb ix) = ((potential_ops.GMore,d,dd),mb',ix')"
    and Ec: "E = rbex_exec f vs d dd (ua,wa,pa,qa,bk,ws) mb' ix' mm sq"
    and Tc: "wfR2 C0" "Kbexec \<le> C0"
    and IH: "\<And>Ks e W x. sorted_wrt (<) Ks \<Longrightarrow> set Ks \<subseteq> V \<Longrightarrow> 1 \<le> e \<Longrightarrow>
      call_inv edges c (set Ks) e \<Longrightarrow> sum ((!) masses) (set Ks) + e < f \<Longrightarrow>
      bws_ok W \<Longrightarrow> bm B W \<Longrightarrow> tok B W (ttime (rband f Ks e W)) \<Longrightarrow>
      wbws_rel RK.K wb_config_of W x \<Longrightarrow>
      rec (Ks,length Ks,e,x) \<le> SPECT (emb
          (\<lambda>r. wb_band_rel RK.K wb_config_of Ks r (tval (rband f Ks e W)))
          (lift_acost ((ttime (rband f Ks e W) - length Ks) *m C0)))"
  shows "(doN {
     (node,xw') \<leftarrow> wbshape_run TYPE('l) wb_config_of vs (length vs) d dd (ua,wa,pa,qa,map Some bk,wm);
     (ok,ls,W') \<leftarrow> wb_execute TYPE('l) (wbb_call rec) vs (length vs) node (wb_config_of,xw',mb',ix',wmarked mm,sq);
     RETURN (vs,ok,ls,W') }) \<le>
     SPECT (emb (\<lambda>r. wb_band_rel RK.K wb_config_of vs r (tval E))
      (lift_acost (ttime (rbex_shape vs d dd (ua,wa,pa,qa,bk,ws)) *m Kwbshape + ttime E *m C0)))"
proof -
  let ?xw = "(ua,wa,pa,qa,bk,ws)"
  let ?s = "rbex_shape vs d dd ?xw"
  let ?sol = "rband f"
  let ?E = "\<lambda>r. wb_band_rel RK.K wb_config_of vs r (tval E)"
  note D = rband_expand_shape_ready[OF HX Pw(1,2) W C T]
  interpret Rd: band_ram V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF D(4,5)])
  note SH = wbshape_run_simr[OF D(4,5) Pw(2,1) D(9) R D(10)[unfolded snd_conv] C wd bt ml
    D(12)[unfolded snd_conv D(6)]]
  have S: "wbshape_run TYPE('l) wb_config_of vs (length vs) d dd (ua,wa,pa,qa,map Some bk,wm) \<le> SPECT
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
  let ?G = "\<lambda>_ . wbws_fail wb_config_of"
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
            else wbws_fail wb_config_of w')) (lift_acost (?ca i)))"
      unfolding wbb_call_def nx
      by (rule spec_postK[OF I]) (auto simp: wb_band_rel_def wb_exec_rel_def split: prod.splits)
  qed
  have mass: "wb_child_clocks f ks ?W1 \<le> ttime E"
    using wb_child_net_sum[OF f0, of ks ?W1] unfolding Ev rexec_counted_split(2) by linarith
  have End: "wb_execute TYPE('l) (wbb_call rec) vs (length vs) node (wb_config_of,xw',mb',ix',wmarked mm,sq) \<le>
     SPECT (emb (\<lambda>r. wb_exec_rel RK.K wb_config_of r (tval E)) (lift_acost (ttime E *m C0)))"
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
    note Ex = wb_execute_spec[where f=f and C=C0 and K=RK.K and cfg=wb_config_of and W="?W1"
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
      by (rule spec_retK[where n=0]) (simp add: wb_band_rel_def)
    show ?thesis using Z by simp
  qed
  show ?thesis
    apply (rule spec_bind[OF S])
    apply (simp only: split_paired_all prod.case)
    by (rule E', assumption)
qed

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_ram.wb_band_shape_output wbhead_obs_expand
      band_word_ram.wb_band_leaf band_word_ram.wb_band_expanded}) then ()
  else error "The recursive Band expansion proof depends on an oracle"
\<close>

subsection \<open>LLVM Band recursion\<close>

definition wbhead_config where
  "wbhead_config TY cfg vs n inc mb ix = (case cfg of (gr,rgr,tb,sc,defs) \<Rightarrow>
     wbhead TY gr vs n inc mb ix)"
  for TY :: "'l::len2 itself" and cfg :: wb_config

sepref_register "wbhead_config TYPE('l::len2)"

sepref_def wbhead_config_impl is "uncurry5 (PR_CONST (wbhead_config TYPE('l::len2)))"
  :: "(wb_config_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (wbcw TYPE('l))\<^sup>k
     *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (mnat_assn TYPE('l))\<^sup>d
     \<rightarrow>\<^sub>a wbhead_assn TYPE('l)"
  unfolding PR_CONST_def wbhead_config_def by sepref

definition wbb_body :: "'l::len2 itself \<Rightarrow> (wbb_in \<Rightarrow> (wbb_out,ecost) nrest) \<Rightarrow> wbb_in
    \<Rightarrow> (wbb_out,ecost) nrest" where
  "wbb_body TY rec a = (case a of (vs,n,inc,cfg,xw,mb,ix,mm,sq) \<Rightarrow> doN {
     (tag,ls,d,dd,mb,ix) \<leftarrow> wbhead_config TY cfg vs n inc mb ix;
     expand \<leftarrow> SPECc2 ''icmp_slt'' (<) 1 tag;
     MIf expand
       (doN {
          mop_free ls;
          (nd,xw) \<leftarrow> wbshape_run TY cfg vs n d dd xw;
          (ok,ls,W) \<leftarrow> wb_execute TY (wbb_call rec) vs n nd (cfg,xw,mb,ix,mm,sq);
          RETURN (vs,ok,ls,W) })
       (doN {
          ok \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 1;
          RETURN (vs,ok,ls,(cfg,xw,mb,ix,mm,sq)) }) })"

context
  fixes f :: "wbb_in \<Rightarrow> (wbb_out,ecost) nrest" and fi
  assumes F [sepref_fr_rules]: "(fi, PR_CONST f) \<in>
    (wbb_in_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a wbb_out_assn TYPE('l)"
begin

sepref_register "PR_CONST f" "wbb_call f"

sepref_def wbb_call_impl is "uncurry3 (PR_CONST (wbb_call f))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>d *\<^sub>a (wbcw TYPE('l))\<^sup>k
    *\<^sub>a (wbcw TYPE('l))\<^sup>k *\<^sub>a (wb_workspace_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wbb_out_assn TYPE('l)"
  unfolding PR_CONST_def wbb_call_def
  apply (subst PR_CONST_def[of f, symmetric])
  by sepref

lemmas wbb_execute_refine[sepref_fr_rules] =
  wb_execute_impl.refine[OF wbb_call_impl.refine]

sepref_register "wbb_body TYPE('l::len2) f"
sepref_register wb_execute_rec: "wb_execute TYPE('l::len2) (wbb_call f)"

sepref_def wbb_body_impl is "PR_CONST (wbb_body TYPE('l::len2) f)"
  :: "(wbb_in_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a wbb_out_assn TYPE('l)"
  unfolding PR_CONST_def wbb_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

end

subsection \<open>Band Rec Backend\<close>

text \<open>Use the unconditional defining equations already installed by
  Sepref, rather than specializing a refinement assumption in the
  monotonicity proof.\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of lthy
    fun expose (name, binding) ctxt =
      let
        val d = Thm.axiom thy (name ^ "_def_raw")
        val (lhs, _) = Logic.dest_equals (Thm.prop_of d)
        val (c, _) = Term.dest_Const (Term.head_of lhs)
        val _ = if c = name then () else error "Not a defining equation"
      in snd (Local_Theory.note ((binding, []), [d]) ctxt) end
  in fold expose [(@{const_name wbb_body_impl}, @{binding wbb_body_impl_raw}),
       (@{const_name wb_execute_impl}, @{binding wb_execute_impl_raw}),
       (@{const_name wbsolve_kids_impl}, @{binding wbb_kids_impl_raw}),
       (@{const_name wbsolve_kid_step_impl}, @{binding wbb_kid_step_impl_raw}),
       (@{const_name wbb_call_impl}, @{binding wbb_call_impl_raw})] lthy end\<close>

lemma wbb_execute_impl_mono[partial_function_mono]:
  "M_mono (\<lambda>rec. wb_execute_impl (wbb_call_impl rec) p n nd w)"
  unfolding wb_execute_impl_raw wbb_kids_impl_raw wbb_kid_step_impl_raw wbb_call_impl_raw
  by (simp only: split_beta; pf_mono_prover)

lemma wbb_body_impl_mono:
  "M.mono_body (\<lambda>rec. wbb_body_impl rec x)"
  unfolding wbb_body_impl_raw
  by (simp only: split_beta; pf_mono_prover)

ML_val \<open>writeln "Checked Band LLVM-body monotonicity"\<close>

lemma wbb_body_mono: "mono2 (wbb_body TYPE('l::len2))"
  unfolding wbb_body_def wb_execute_def wbsolve_kids_def wbsolve_kid_step_def wbb_call_def wfor_def
  apply (simp only: split_beta)
  by refine_mono

ML_val \<open>writeln "Checked Band NREST-body monotonicity"\<close>

definition wb_band :: "'l::len2 itself \<Rightarrow> wbb_in \<Rightarrow> (wbb_out,ecost) nrest" where
  "wb_band TY = RECT' (wbb_body TY)"

definition wb_band_impl where
  "wb_band_impl x = (ll_call (REC' wbb_body_impl x) :: _ llM)"

lemma wb_band_unfold:
  "wb_band TYPE('l::len2) x = consume (wbb_body TYPE('l) (wb_band TYPE('l)) x) (cost ''call'' 1)"
  unfolding wb_band_def by (rule RECT'_unfold[OF wbb_body_mono])

lemma wb_band_hnr:
  fixes AI AO
  defines "AI \<equiv> wbb_in_assn TYPE('l::len2)" and "AO \<equiv> wbb_out_assn TYPE('l)"
  shows "hn_refine (hn_ctxt AI ax px) (wb_band_impl px)
      (hn_invalid AI ax px) AO (wb_band TYPE('l) ax)"
proof -
  have P: "hn_refine (hn_ctxt AI ax px ** \<box>) (ll_call (REC' wbb_body_impl px) :: _ llM)
      (hn_invalid AI ax px) AO (RECT' (wbb_body TYPE('l)) ax)"
  proof (rule hnr_RECT_aux[where cB="wbb_body_impl :: (_ \<Rightarrow> _ llM) \<Rightarrow> _ \<Rightarrow> _ llM" and F="\<box>" and Rx=AI and Ry=AO and F'="hn_invalid AI"])
    fix cf :: "_ \<Rightarrow> _ llM" and af ax px
    assume Rec: "\<And>x y. hn_refine (hn_ctxt AI x y ** \<box>) (cf y) (hn_invalid AI x y) AO (af x)"
    have Rec0: "\<And>x y. hn_refine (hn_ctxt AI x y) (cf y) (hn_invalid AI x y) AO (af x)"
      using Rec by (simp only: sep_conj_empty)
    have H: "(cf, PR_CONST af) \<in> AI\<^sup>d \<rightarrow>\<^sub>a AO"
      by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule Rec0[unfolded hn_ctxt_def])
    have Body: "hn_refine (hn_ctxt AI ax px) (wbb_body_impl cf px)
       (hn_invalid AI ax px) AO (wbb_body TYPE('l) af ax)"
      using wbb_body_impl.refine[OF H[unfolded AI_def AO_def], to_hnr, unfolded APP_def PR_CONST_def]
      unfolding AI_def AO_def .
    show "hn_refine (hn_ctxt AI ax px ** \<box>) (wbb_body_impl cf px)
        (hn_invalid AI ax px) AO (wbb_body TYPE('l) af ax)"
      using Body by (simp only: sep_conj_empty)
  next
    show "\<And>x. M.mono_body (\<lambda>f. wbb_body_impl f x)" by (rule wbb_body_impl_mono)
  qed
  show ?thesis unfolding wb_band_def wb_band_impl_def using P by (simp only: sep_conj_empty)
qed

lemma wb_band_refine:
  "(wb_band_impl, PR_CONST (wb_band TYPE('l::len2))) \<in>
    (wbb_in_assn TYPE('l) )\<^sup>d \<rightarrow>\<^sub>a wbb_out_assn TYPE('l)"
  by (rule hfrefI) (simp only: keep_drop_sels PR_CONST_def; rule wb_band_hnr[unfolded hn_ctxt_def])

subsection \<open>Band Rec Proof Rules\<close>

lemma wb_mif_spec:
  assumes "b \<Longrightarrow> l \<le> SPECT (emb P (lift_acost A))"
    "\<not>b \<Longrightarrow> r \<le> SPECT (emb P (lift_acost A))"
  shows "MIf b l r \<le> SPECT (emb P (lift_acost (cost ''if'' 1 + A)))"
proof -
  have "(if b then l else r) \<le> SPECT (emb P (lift_acost A))" using assms by (cases b) simp_all
  then show ?thesis unfolding MIf_def lift_acost_propagate lift_acost_cost
      consume_emb[symmetric] one_enat_def by (rule consume_mono_ecost[OF order_refl])
qed

definition Kbrec_dispatch :: "(char list,nat) acost" where
  "Kbrec_dispatch = cost ''call'' 1 + (cost ''icmp_slt'' 1 + (cost ''if'' 1 + cost ''icmp_eq'' 1))"

lemma wfR2_Kbrec_dispatch: "wfR2 Kbrec_dispatch" by (simp add: Kbrec_dispatch_def)

lemma wb_band_budget:
  assumes cfg: "cfg = (gr,rgr,tb,sc,defs)"
    and H: "wbhead TYPE('l::len2) gr vs n inc mb ix \<le> SPECT
        (emb (\<lambda>r. wbhead_obs r = h) (lift_acost A))"
    and expand: "\<And>tag ls d dd m i. wbhead_obs (tag,ls,d,dd,m,i) = h \<Longrightarrow> 1 < tag \<Longrightarrow>
       (doN { (nd,xw') \<leftarrow> wbshape_run TYPE('l::len2) cfg vs n d dd xw;
          (ok,ls',W) \<leftarrow> wb_execute TYPE('l::len2) (wbb_call (wb_band TYPE('l::len2))) vs n nd (cfg,xw',m,i,mm,sq);
          RETURN (vs,ok,ls',W) }) \<le> SPECT (emb P (lift_acost E))"
    and leaf: "\<And>tag ls d dd m i. wbhead_obs (tag,ls,d,dd,m,i) = h \<Longrightarrow> \<not>1 < tag \<Longrightarrow>
       P (vs,tag=1,ls,cfg,xw,m,i,mm,sq)"
  shows "wb_band TYPE('l::len2) (vs,n,inc,cfg,xw,mb,ix,mm,sq) \<le>
    SPECT (emb P (lift_acost (A + E + Kbrec_dispatch)))"
proof -
  let ?c = "cost ''icmp_eq'' 1"
  let ?d = "cost ''icmp_slt'' 1"
  let ?j = "cost ''if'' 1"
  have Z: "0 \<le> E"
    by (cases E) (simp add: zero_acost_def less_eq_acost_def)
  have T: "(doN {
      more \<leftarrow> SPECc2 ''icmp_slt'' (<) 1 tag;
      MIf more
        (doN { mop_free ls; (nd,xw') \<leftarrow> wbshape_run TYPE('l::len2) cfg vs n d dd xw;
          (ok,ls',W) \<leftarrow> wb_execute TYPE('l::len2) (wbb_call (wb_band TYPE('l::len2))) vs n nd (cfg,xw',m,i,mm,sq);
          RETURN (vs,ok,ls',W) })
        (doN { ok \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 1; RETURN (vs,ok,ls,cfg,xw,m,i,mm,sq) }) })
      \<le> SPECT (emb P (lift_acost (?d + (?j + (E + ?c)))))"
    if O: "wbhead_obs (tag,ls,d,dd,m,i) = h" for tag ls d dd m i
  proof (rule spec_bind[OF specc2_spec], hypsubst, rule wb_mif_spec)
    assume more: "1 < tag"
    have slack: "E \<le> E + ?c" by (cases E; cases "?c :: (char list,nat) acost") (simp add: less_eq_acost_def plus_acost_alt)
    show "(doN { mop_free ls; (nd,xw') \<leftarrow> wbshape_run TYPE('l::len2) cfg vs n d dd xw;
          (ok,ls',W) \<leftarrow> wb_execute TYPE('l::len2) (wbb_call (wb_band TYPE('l::len2))) vs n nd (cfg,xw',m,i,mm,sq);
          RETURN (vs,ok,ls',W) }) \<le> SPECT (emb P (lift_acost (E + ?c)))"
      unfolding mop_free_def nres_bind_left_identity
      by (rule spec_weaken[OF expand[OF O more] slack])
  next
    assume no: "\<not>1 < tag"
    have V: "(doN { ok \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 1; RETURN (vs,ok,ls,cfg,xw,m,i,mm,sq) }) \<le>
        SPECT (emb P (lift_acost (?c + 0)))"
      apply (rule spec_bind[OF specc2_spec], hypsubst)
      by (rule spec_retK[where n=0, simplified]) (rule leaf[OF O no])
    have "?c + 0 \<le> E + ?c" using acost_add_mono_nat[OF Z acost_le_refl, of ?c] by simp
    then show "(doN { ok \<leftarrow> SPECc2 ''icmp_eq'' (=) tag 1; RETURN (vs,ok,ls,cfg,xw,m,i,mm,sq) }) \<le>
      SPECT (emb P (lift_acost (E + ?c)))" by (rule spec_weaken[OF V])
  qed
  have body: "wbb_body TYPE('l::len2) (wb_band TYPE('l::len2)) (vs,n,inc,cfg,xw,mb,ix,mm,sq) \<le>
    SPECT (emb P (lift_acost (A + (?d + (?j + (E + ?c))))))"
    unfolding cfg wbb_body_def wbhead_config_def prod.case
    apply (rule spec_bind[OF H], simp only: split_paired_all prod.case)
    by (rule T[unfolded cfg]; assumption)
  let ?T = "A + (?d + (?j + (E + ?c)))"
  let ?alg = "wbb_body TYPE('l) (wb_band TYPE('l)) (vs,n,inc,cfg,xw,mb,ix,mm,sq)"
  let ?k = "cost ''call'' (1::nat)"
  have consume: "NREST.consume ?alg (cost ''call'' 1) \<le> SPECT (emb P (lift_acost (?k + ?T)))"
    unfolding lift_acost_propagate lift_acost_cost one_enat_def
    by (subst consume_emb[symmetric]) (rule consume_mono_ecost[OF order_refl body[unfolded lift_acost_propagate lift_acost_cost one_enat_def]])
  have pay: "?k + ?T = A + E + Kbrec_dispatch" unfolding Kbrec_dispatch_def by (simp only: add_ac)
  show ?thesis
    using consume unfolding pay
    by (subst wb_band_unfold) assumption
qed

subsection \<open>Refinement of the full Band recursion\<close>

definition Kbband :: "(char list,nat) acost" where
  "Kbband = ((2 *m Kbhead) + Kbrec_dispatch) + (Kwbshape + Kbexec)"

lemma Kbband_parts:
  "(2 *m Kbhead) + Kbrec_dispatch \<le> Kbband" "Kwbshape \<le> Kbband" "Kbexec \<le> Kbband"
  unfolding Kbband_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)+

lemma wfR2_Kbband: "wfR2 Kbband"
  unfolding Kbband_def by (simp add: wfR2_Kbhead wfR2_Kbrec_dispatch wfR2_Kwbshape wfR2_Kbexec wfR2_costmult)

context band_word_ram
begin

text \<open>Reserve the vertex-count part of each call's clock for the linear
   flattening of its input by its parent. The induction uses the remaining
   clock. The root does not need to spend the reserve.\<close>

theorem wb_band_net_spec:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
  shows "sorted_wrt (<) vs \<Longrightarrow> set vs \<subseteq> V \<Longrightarrow> 1 \<le> inc \<Longrightarrow> call_inv edges c (set vs) inc \<Longrightarrow>
    sum ((!) masses) (set vs) + inc < f \<Longrightarrow> bws_ok W \<Longrightarrow> bm B W \<Longrightarrow>
    tok B W (ttime (rband f vs inc W)) \<Longrightarrow> wbws_rel RK.K wb_config_of W x \<Longrightarrow>
    wb_band TYPE('l) (vs,length vs,inc,x) \<le> SPECT
      (emb (\<lambda>r. wb_band_rel RK.K wb_config_of vs r (tval (rband f vs inc W)))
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
  let ?P = "\<lambda>r. wb_band_rel RK.K wb_config_of vs r (tval ?p)"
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
    fix tag ls d dd m i assume h: "wbhead_obs (tag,ls,d,dd,m,i) = tval ?h" and u: "1 < tag"
    have M: "tval ?h = ((potential_ops.GMore,d,dd),m,i)" using h wbhead_obs_expand[OF u, of ls d dd m i] by simp
    have enter: "g = potential_ops.GMore" "d = hd" "dd = hdd" "m = hm" "i = hi" using M hd by simp_all
    have V: "tval ?p = tval ?E"
      unfolding Wd by (rule rband_expand_split(1)[OF M[unfolded enter]])
    show "(doN {
        (nd,xw') \<leftarrow> wbshape_run TYPE('l) wb_config_of vs (length vs) d dd ?mx;
        (ok,ls',W') \<leftarrow> wb_execute TYPE('l) (wbb_call (wb_band TYPE('l))) vs (length vs) nd
          (wb_config_of,xw',m,i,wmarked mm,sq);
        RETURN (vs,ok,ls',W') }) \<le> SPECT (emb ?P (lift_acost ?Exp))"
      unfolding V enter
      apply (simp only: if_True refl)
      by (rule wb_band_expanded[OF SQ B wd bt ml Ps Wb T wx(2) M[unfolded enter] refl wfR2_Kbband Kbband_parts(3) Suc.IH])
  next
    fix tag ls d dd m i assume h: "wbhead_obs (tag,ls,d,dd,m,i) = tval ?h" and u: "\<not>1 < tag"
    have V: "tval ?p = (mround_result (tag=1,ls),?xw,m,i,mm,sq)"
      unfolding Wd by (rule wb_band_leaf(1)[OF h u])
    show "?P (vs,tag=1,ls,wb_config_of,?mx,m,i,wmarked mm,sq)"
      unfolding V wb_band_rel_def wb_exec_rel_def wbws_rel_def wbws_fail_def prod.case
      using wx(2) by simp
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

theorem wb_band_simr:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)" and B: "BC B"
    and wd: "(B+8)*(B+8)*(B+8) < max_snat LENGTH('l::len2)" "2^r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length ms = N"
    and A: "sorted_wrt (<) vs" "set vs \<subseteq> V" "1 \<le> inc" "call_inv edges c (set vs) inc"
      "sum ((!) masses) (set vs) + inc < f" "bws_ok W" "bm B W" "tok B W (ttime (rband f vs inc W))"
      "wbws_rel RK.K wb_config_of W x"
  shows "simr (wb_band_rel RK.K wb_config_of vs) Kbband (rband f vs inc W) (wb_band TYPE('l) (vs,length vs,inc,x))"
  unfolding simr_def
  by (rule spec_moreK[OF wb_band_net_spec[OF SQ B wd bt ml A]]) simp

lemmas wb_band_llvm =
  llvm_costed_refinement[OF wb_band_refine[to_hnr, unfolded APP_def PR_CONST_def] wb_band_simr[unfolded simr_def]]

end

subsection \<open>Band Rec Audit\<close>

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms
    wb_band_refine band_word_ram.wb_band_expanded band_word_ram.wb_band_net_spec
    band_word_ram.wb_band_simr band_word_ram.wb_band_llvm})
  then writeln "Band recursion: LLVM refinement and time bound are oracle-free"
  else error "Unexpected oracle dependency in Band recursion"
\<close>

end
