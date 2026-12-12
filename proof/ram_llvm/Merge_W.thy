section \<open>LLVM refinement of merge\<close>

theory Merge_W
  imports Shape_W Mikan_RAM.Merge_Mag
begin

text \<open>The counted merge is refined in three parts: constructing the copy and edge
  tables, closing and sweeping the labels, and reclaiming temporary storage while
  clearing the mark workspace. The machine keeps the input child table. A boolean
  distinguishes a successful result from a negative-cycle result; only success
  exposes the corresponding label array. The main simulation \<open>wmmerge_simr\<close>
  charges a fixed cost vector per counted step. The LLVM triples \<open>wmmerge_llvm\<close>
  and \<open>wmmerge_bound_llvm\<close> give respectively that simulation and the closed
  bound from the counted merge, subject to the stated word-size premises.\<close>

subsection \<open>Latest-copy registration on the word machine\<close>

text \<open>The latest-copy table uses zero for an unregistered vertex and the successor
  of a copy index otherwise. A registration reads one original vertex and overwrites
  its slot. The loop's final test is charged separately, including on an empty range.\<close>

fun copy_code :: "nat option \<Rightarrow> nat" where
  "copy_code None = 0"
| "copy_code (Some i) = Suc i"

definition wreg_body :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wreg_body TY og j lt = doN {
     v \<leftarrow> mop_array_nth og j;
     ASSERT (j + 1 < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''add'' (+) j 1;
     mop_array_upd lt v t }"

definition wreg_prog :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list
    \<Rightarrow> (nat list, ecost) nrest" where
  "wreg_prog TY og lo hi lt = wfor TY lo hi (wreg_body TY og) lt"

sepref_register "wreg_body TYPE('l::len2)" "wreg_prog TYPE('l::len2)"

sepref_def wreg_body_impl is "uncurry2 (PR_CONST (wreg_body TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d \<rightarrow>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wreg_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wreg_prog_impl is "uncurry3 (PR_CONST (wreg_prog TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a array_assn (snat_assn' TYPE('l))"
  unfolding PR_CONST_def wreg_prog_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition blk_reg :: "(char list, nat) acost" where
  "blk_reg = mop_array_nth_cost + cost ''add'' 1 + mop_array_upd_cost"

lemma wfR2_blk_reg: "wfR2 blk_reg" unfolding blk_reg_def by simp

lemma wreg_body_spec:
  assumes j: "j < length og" "og ! j < length lt" and f: "Suc j < max_snat LENGTH('l::len2)"
  shows "wreg_body TYPE('l) og j lt \<le> SPECT (emb (\<lambda>r. r = lt[og ! j := Suc j]) (lift_acost blk_reg))"
  unfolding wreg_body_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_reg_def lift_acost_propagate lift_acost_cost)?, sc_solve,
     (simp add: sym_cost_simps lift_acost_zero)?) | (use j f in simp; fail))+
  done

lemma reg_model_length:
  "length (fold (\<lambda>j l. l[og ! j := Some j]) js lt) = length lt"
  by (induction js arbitrary: lt) simp_all

lemma wreg_prog_spec:
  assumes ab: "lo \<le> hi" "hi < max_snat LENGTH('l::len2)" "hi \<le> length og"
    and v: "\<forall>j\<in>set [lo..<hi]. og ! j < length lt"
  shows "wreg_prog TYPE('l) og lo hi (map copy_code lt) \<le> SPECT (emb
      (\<lambda>r. r = map copy_code (fold (\<lambda>j l. l[og ! j := Some j]) [lo..<hi] lt))
      (lift_acost ((hi - lo) *m (blk_reg + for_it_cost) + for_exit_cost)))"
proof -
  let ?f = "\<lambda>j l. l[og ! j := Some j]"
  let ?I = "\<lambda>i r. r = map copy_code (fold ?f [lo..<i] lt)"
  have W: "wfor TYPE('l) lo hi (wreg_body TYPE('l) og) (map copy_code lt) \<le> SPECT (emb (?I hi)
    (lift_acost (sum_list (map (\<lambda>_. blk_reg + for_it_cost) [lo..<hi]) + for_exit_cost)))"
  proof (rule wfor_rule[OF ab(1,2), where I = ?I and C = "\<lambda>_. blk_reg"])
    show "?I lo (map copy_code lt)" by simp
    show "wfR2 blk_reg" by (rule wfR2_blk_reg)
  next
    fix i r assume i: "lo \<le> i" "i < hi" and r: "?I i r"
    have h: "i < length og" "og ! i < length r" "Suc i < max_snat LENGTH('l)"
      using r i ab v by (simp_all add: reg_model_length)
    have F: "map copy_code (fold ?f [lo..<Suc i] lt) = r[og ! i := Suc i]"
      using r i by (simp add: upt_Suc_append map_update)
    show "wreg_body TYPE('l) og i r \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_reg))"
      unfolding F by (rule wreg_body_spec[OF h])
  qed
  show ?thesis using W by (simp add: wreg_prog_def sum_list_const_acost)
qed

context merge_graph
begin

lemma wreg_dreg:
  assumes ab: "lo \<le> hi" "hi < max_snat LENGTH('l::len2)" "hi \<le> length og"
    and v: "\<forall>j\<in>set [lo..<hi]. og ! j < length lt"
  shows "wreg_prog TYPE('l) og lo hi (map copy_code lt) \<le> SPECT
    (emb (\<lambda>r. r = map copy_code (tval (dreg og lo hi lt)))
      (lift_acost ((hi - lo) *m (blk_reg + for_it_cost) + for_exit_cost)))"
proof -
  have R: "reg og = (\<lambda>j l. l[og ! j := Some j])"
    by (rule ext)+ (simp add: reg_def)
  show ?thesis using wreg_prog_spec[OF ab v] dreg_run[of og lo hi lt] by (simp add: R)
qed

definition Kreg :: "(char list, nat) acost" where
  "Kreg = (blk_reg + for_it_cost) + for_exit_cost"

lemma wreg_dreg_bound:
  assumes ab: "lo \<le> hi" "hi < max_snat LENGTH('l::len2)" "hi \<le> length og"
    and v: "\<forall>j\<in>set [lo..<hi]. og ! j < length lt"
  shows "wreg_prog TYPE('l) og lo hi (map copy_code lt) \<le> SPECT
    (emb (\<lambda>r. r = map copy_code (tval (dreg og lo hi lt)))
      (lift_acost ((ttime (dreg og lo hi lt) + 1) *m Kreg)))"
proof -
  have a: "blk_reg + for_it_cost \<le> 1 *m Kreg" and b: "for_exit_cost \<le> 1 *m Kreg"
    unfolding Kreg_def by (simp_all add: acost_le_add_left acost_le_add_nat acost_le_refl)
  have first: "(hi - lo) *m (blk_reg + for_it_cost) + for_exit_cost \<le> ((hi - lo) + 1) *m Kreg"
    using linear_cost[OF a b, of "hi - lo"] by simp
  have second: "((hi - lo) + 1) *m Kreg \<le> (ttime (dreg og lo hi lt) + 1) *m Kreg"
    by (rule costmult_mono_left) (use dreg_run[of og lo hi lt] in simp)
  show ?thesis by (rule spec_weaken[OF wreg_dreg[OF ab v] acost_le_trans_nat[OF first second]])
qed

lemma wfR2_Kreg: "wfR2 Kreg"
  unfolding Kreg_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_blk_reg)

lemmas wreg_llvm = llvm_costed_refinement[OF wreg_prog_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wreg_dreg_bound]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wreg_llvm wreg_dreg_bound}) then ()
  else error "Latest-copy registration depends on an oracle"
\<close>

end

subsection \<open>Taking a vertex from a Dial bucket\<close>

text \<open>The word machine stores each bucket as a growable array with the top at its
  end. A take temporarily extracts ownership of the array, trims the last entry
  if present, and restores ownership to the original slot.\<close>

definition wdial_take :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list option list
    \<Rightarrow> (nat list option list \<times> bool \<times> nat, ecost) nrest" where
  "wdial_take TY i bk = doN {
     (xs, bk) \<leftarrow> mop_oarray_extract bk i;
     n \<leftarrow> mop_dlen xs;
     empty \<leftarrow> SPECc2 ''icmp_eq'' (=) n 0;
     (xs, got, v) \<leftarrow> MIf empty (RETURN (xs, False, 0))
       (doN { v \<leftarrow> mop_dlast xs; rest \<leftarrow> mop_dpop xs; RETURN (rest, True, v) });
     bk \<leftarrow> mop_oarray_upd bk i xs;
     RETURN (bk, got, v) }"

sepref_register "wdial_take TYPE('l::len2)"

sepref_def wdial_take_impl is "uncurry (PR_CONST (wdial_take TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wdial_take_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Ktake :: "(char list, nat) acost" where
  "Ktake = mop_array_nth_cost + (mop_array_upd_cost + (cost ''icmp_eq'' 1 +
    (cost ''if'' 1 + ((cost ''sub'' 1 + mop_array_nth_cost) + cost ''sub'' 1))))"

lemma Ktake_parts:
  "mop_array_nth_cost \<le> Ktake" "mop_array_upd_cost \<le> Ktake"
  "cost ''icmp_eq'' 1 \<le> Ktake" "cost ''if'' 1 \<le> Ktake"
  "cost ''sub'' 1 + mop_array_nth_cost \<le> Ktake" "cost ''sub'' 1 \<le> Ktake"
  unfolding Ktake_def by kh_le+

lemma wdial_take_spec:
  assumes i: "i < length bk"
  shows "wdial_take TYPE('l::len2) i (map Some bk) \<le> SPECT
    (emb (\<lambda>r. r = (if bk ! i = [] then (map Some bk, False, 0)
                else (map Some (bk[i := butlast (bk ! i)]), True, last (bk ! i))))
      (lift_acost (6 *m Ktake)))"
proof -
  let ?b = "map Some bk"
  let ?xs = "bk ! i"
  let ?Y = "\<lambda>r. r = (if ?xs = [] then (?xs, False, 0) else (butlast ?xs, True, last ?xs))"
  note K = Ktake_parts
  have I: "i < length ?b" "?b ! i \<noteq> None" using i by simp_all
  have X: "mop_oarray_extract ?b i \<le> SPECT
    (emb (\<lambda>r. r = (?xs, ?b[i := None])) (lift_acost (1 *m Ktake)))"
    using extract_K[OF I K(1)] i by simp
  have Y: "MIf (length ?xs = 0) (RETURN (?xs, False, 0))
        (doN { v \<leftarrow> mop_dlast ?xs; rest \<leftarrow> mop_dpop ?xs; RETURN (rest, True, v) })
     \<le> SPECT (emb ?Y (lift_acost ((2 + 1) *m Ktake)))"
  proof (rule mif_K[OF _ _ K(4)])
    assume "length ?xs = 0"
    then show "RETURN (?xs, False, 0) \<le> SPECT (emb ?Y (lift_acost (2 *m Ktake)))"
      by (intro spec_retK) simp
  next
    assume "length ?xs \<noteq> 0"
    then have ne: "?xs \<noteq> []" by simp
    have P: "mop_dpop ?xs \<le> SPECT (emb (\<lambda>r. r = butlast ?xs) (lift_acost (1 *m Ktake)))"
      by (rule spec_oneK[OF _ K(6)]) (simp add: mop_dpop_def ne)
    have L: "mop_dlast ?xs \<le> SPECT (emb (\<lambda>r. r = last ?xs) (lift_acost (1 *m Ktake)))"
      by (rule spec_oneK[OF _ K(5)]) (simp add: mop_dlast_def ne)
    show "doN { v \<leftarrow> mop_dlast ?xs; rest \<leftarrow> mop_dpop ?xs; RETURN (rest, True, v) }
       \<le> SPECT (emb ?Y (lift_acost (2 *m Ktake)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF L], hypsubst, rule spec_bindK[OF P], hypsubst)
       apply (rule spec_retK[where n = 0])
      using ne by simp_all
  qed
  have live: "i < length (?b[i := None])" "(?b[i := None]) ! i = None" using I by simp_all
  have keep: "?b[i := Some ?xs] = ?b" using some_back[OF i] by simp
  show ?thesis
    unfolding wdial_take_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X], hypsubst, simp only: prod.case)
     apply (rule spec_bindK[OF dlen_K], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF Y], hypsubst)
     apply (simp only: split_beta)
     apply (rule spec_bindK[OF upd_K[OF live K(2)]], hypsubst)
     apply (rule spec_retK[where n = 0])
     apply (cases "?xs = []")
    using keep by (simp_all add: map_update)
qed

lemma wdial_take_stack:
  assumes i: "i < length bk"
  shows "wdial_take TYPE('l::len2) i (map (Some \<circ> rev) bk) \<le> SPECT
    (emb (\<lambda>r. r = (if bk ! i = [] then (map (Some \<circ> rev) bk, False, 0)
        else (map (Some \<circ> rev) (bk[i := tl (bk ! i)]), True, hd (bk ! i))))
      (lift_acost (6 *m Ktake)))"
proof -
  note S = wdial_take_spec[of i "map rev bk", unfolded length_map, OF i]
  have H: "last (rev (bk ! i)) = hd (bk ! i)" "butlast (rev (bk ! i)) = rev (tl (bk ! i))"
    if "bk ! i \<noteq> []"
    using that by (cases "bk ! i"; simp_all)+
  show ?thesis
    by (rule spec_postK[OF S[unfolded map_map]]) (simp add: i H map_update)
qed


lemmas wdial_take_llvm = llvm_costed_refinement[OF wdial_take_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wdial_take_stack]

subsection \<open>Relaxing one down arc\<close>

definition wdial_relax :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<times> int
    \<Rightarrow> int list \<times> nat list option list \<Rightarrow> (int list \<times> nat list option list, ecost) nrest" where
  "wdial_relax TY low lev p x = (case (p, x) of ((v, l), (key, bk)) \<Rightarrow> doN {
     ASSERT (lev + l \<in> sints LENGTH('l));
     cand \<leftarrow> SPECc2 ''add'' (+) lev l;
     old \<leftarrow> mop_array_nth key v;
     go \<leftarrow> SPECc2 ''icmp_slt'' (<) cand old;
     MIf go (doN {
       ASSERT (0 \<le> cand - low \<and> cand - low \<in> sints LENGTH('l));
       delt \<leftarrow> SPECc2 ''sub'' (-) cand low;
       j \<leftarrow> Search_W.wnat delt;
       key \<leftarrow> mop_array_upd key v cand;
       (bk, _) \<leftarrow> wbpush TY j v bk;
       RETURN (key, bk) }) (RETURN (key, bk)) })"

sepref_register "wdial_relax TYPE('l::len2)"

sepref_def wdial_relax_impl is "uncurry3 (PR_CONST (wdial_relax TYPE('l::len2)))"
  :: "(sint_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)) \<times>\<^sub>a bk_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a array_assn (sint_assn' TYPE('l)) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdial_relax_def wbpush_def
  by sepref

definition Krelax :: "(char list, nat) acost" where
  "Krelax = cost ''add'' 1 + (mop_array_nth_cost + (cost ''icmp_slt'' 1 + (cost ''if'' 1 +
    (cost ''sub'' 1 + (mop_array_upd_cost + blk_bp)))))"

lemma Krelax_parts:
  "cost ''add'' 1 \<le> Krelax" "mop_array_nth_cost \<le> Krelax"
  "cost ''icmp_slt'' 1 \<le> Krelax" "cost ''if'' 1 \<le> Krelax"
  "cost ''sub'' 1 \<le> Krelax" "mop_array_upd_cost \<le> Krelax" "blk_bp \<le> Krelax"
  unfolding Krelax_def by kh_le+

lemma wnat_zero_spec:
  "Search_W.wnat x \<le> SPECT (emb (\<lambda>r. r = nat x) (lift_acost (0 *m K)))"
  unfolding Search_W.wnat_def by (rule spec_retK, rule refl)

lemma wdial_relax_spec:
  assumes v: "v < length key" and ad: "lev + l \<in> sints LENGTH('l::len2)"
    and branch: "lev + l < key ! v \<Longrightarrow> 0 \<le> lev + l - low \<and> lev + l - low \<in> sints LENGTH('l)"
    and j: "lev + l < key ! v \<Longrightarrow> nat (lev + l - low) < length bk"
    and f: "lev + l < key ! v \<Longrightarrow>
      length (bk ! nat (lev + l - low)) + length (bk ! nat (lev + l - low)) + 1 < max_snat LENGTH('l)"
  shows "wdial_relax TYPE('l) low lev (v, l) (key, map Some bk) \<le> SPECT
    (emb (\<lambda>r. r = (if lev + l < key ! v then
      (key[v := lev + l], map Some (bk[nat (lev + l - low) := bk ! nat (lev + l - low) @ [v]]))
      else (key, map Some bk))) (lift_acost (7 *m Krelax)))"
proof -
  let ?z = "lev + l"
  let ?j = "nat (?z - low)"
  let ?t = "?z < key ! v"
  let ?R = "\<lambda>r. r = (if ?t then
     (key[v := ?z], map Some (bk[?j := bk ! ?j @ [v]])) else (key, map Some bk))"
  note K = Krelax_parts
  have B: "MIf ?t (doN {
      ASSERT (0 \<le> ?z - low \<and> ?z - low \<in> sints LENGTH('l));
      delt \<leftarrow> SPECc2 ''sub'' (-) ?z low;
      j \<leftarrow> Search_W.wnat delt;
      key \<leftarrow> mop_array_upd key v ?z;
      (bk, _) \<leftarrow> wbpush TYPE('l) j v (map Some bk);
      RETURN (key, bk) }) (RETURN (key, map Some bk))
    \<le> SPECT (emb ?R (lift_acost ((3 + 1) *m Krelax)))"
  proof (rule mif_K[OF _ _ K(4)])
    assume t: ?t
    have U: "mop_array_upd key v ?z \<le> SPECT
      (emb (\<lambda>r. r = key[v := ?z]) (lift_acost (1 *m Krelax)))"
      by (rule spec_oneK[OF array_upd_spec[OF v] K(6)])
    have P: "wbpush TYPE('l) ?j v (map Some bk) \<le> SPECT
      (emb (\<lambda>r. r = (map Some (bk[?j := bk ! ?j @ [v]]), ?j)) (lift_acost (1 *m Krelax)))"
      by (rule spec_oneK[OF wbpush_spec[OF j[OF t] f[OF t]] K(7)])
    show "doN {
      ASSERT (0 \<le> ?z - low \<and> ?z - low \<in> sints LENGTH('l));
      delt \<leftarrow> SPECc2 ''sub'' (-) ?z low;
      j \<leftarrow> Search_W.wnat delt;
      key \<leftarrow> mop_array_upd key v ?z;
      (bk, _) \<leftarrow> wbpush TYPE('l) j v (map Some bk);
      RETURN (key, bk) } \<le> SPECT (emb ?R (lift_acost (3 *m Krelax)))"
      apply (rule spec_moreK)
       apply (rule spec_assertK[OF branch[OF t]])
       apply (rule spec_bindK[OF specc2_K[OF K(5)]], hypsubst)
       apply (rule spec_bindK[OF wnat_zero_spec], hypsubst)
       apply (rule spec_bindK[OF U], hypsubst)
       apply (rule spec_bindK[OF P], hypsubst, simp only: prod.case)
       apply (rule spec_retK[where n = 0])
      using t by simp_all
  next
    assume "\<not> ?t"
    then show "RETURN (key, map Some bk) \<le> SPECT (emb ?R (lift_acost (3 *m Krelax)))"
      by (intro spec_retK) simp
  qed
  show ?thesis unfolding wdial_relax_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF ad])
     apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF v K(2)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(3)]], hypsubst)
     apply (rule B)
    by simp
qed


context dial
begin

lemma wdial_relax_stack:
  assumes v: "v < length key" and ad: "lev + l \<in> sints LENGTH('l::len2)"
    and branch: "lev + l < key ! v \<Longrightarrow> 0 \<le> lev + l - low \<and> lev + l - low \<in> sints LENGTH('l)"
    and j: "lev + l < key ! v \<Longrightarrow> bucket_of (lev + l) < length bk"
    and f: "lev + l < key ! v \<Longrightarrow>
      length (bk ! bucket_of (lev + l)) + length (bk ! bucket_of (lev + l)) + 1 < max_snat LENGTH('l)"
  shows "wdial_relax TYPE('l) low lev (v, l) (key, map (Some \<circ> rev) bk) \<le> SPECT
    (emb (\<lambda>r. r = (case relax_st lev (v, l) (key, bk) of (ys, bs) \<Rightarrow> (ys, map (Some \<circ> rev) bs)))
      (lift_acost (7 *m Krelax)))"
proof -
  have j': "lev + l < key ! v \<Longrightarrow> nat (lev + l - low) < length (map rev bk)"
    using j by (simp add: bucket_of_def)
  have f': "lev + l < key ! v \<Longrightarrow>
    length (map rev bk ! nat (lev + l - low)) + length (map rev bk ! nat (lev + l - low)) + 1 < max_snat LENGTH('l)"
    using j f by (simp add: bucket_of_def)
  note S = wdial_relax_spec[OF v ad branch j' f', unfolded map_map]
  let ?i = "nat (lev + l - low)"
  have R: "relax_st lev (v, l) (key, bk) =
      (if lev + l < key ! v then (key[v := lev + l], bk[?i := v # bk ! ?i]) else (key, bk))"
    by (simp only: relax_st_def bucket_of_def prod.case)
  have P: "map (Some \<circ> rev) (bk[?i := v # bk ! ?i]) =
      map Some ((map rev bk)[?i := (map rev bk) ! ?i @ [v]])"
    using arg_cong[OF push_rev[where xs=bk and b="?i" and v=v], where f="map Some"] by (simp only: map_map)
  have V: "(case relax_st lev (v, l) (key, bk) of (ys, bs) \<Rightarrow> (ys, map (Some \<circ> rev) bs)) =
    (if lev + l < key ! v then
       (key[v := lev + l], map Some ((map rev bk)[?i := (map rev bk) ! ?i @ [v]]))
     else (key, map (Some \<circ> rev) bk))"
    unfolding R by (cases "lev + l < key ! v") (simp_all only: if_True if_False prod.case P)
  show ?thesis by (rule spec_postK[OF S], assumption+, erule trans[OF _ V[symmetric]])
qed

lemmas wdial_relax_llvm = llvm_costed_refinement[OF wdial_relax_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wdial_relax_stack]

end

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wdial_take_llvm dial.wdial_relax_llvm}) then ()
  else error "A Dial bucket theorem depends on an oracle"
\<close>

subsection \<open>Scanning the down arcs of a copy\<close>

type_synonym 'l darcv = "('l word \<times> 'l word) ptr \<times> 'l word \<times> 'l word"

abbreviation darc_assn :: "'l::len2 itself \<Rightarrow> (nat \<times> int) list \<Rightarrow> 'l darcv \<Rightarrow> assn"
  where "darc_assn TY \<equiv> dyn_assn (snat_assn' TY \<times>\<^sub>a sint_assn' TY)"

lemma is_init_darc[sepref_gen_algo_rules]:
  "GEN_ALGO (0::nat, 0::int) (is_init (snat_assn' TYPE('l::len2) \<times>\<^sub>a sint_assn' TYPE('l)))"
  using is_init_prod[OF is_init_snat[where 'a='l] is_init_sint[where 'a='l]] by simp

lemmas [sepref_fr_rules] = dnth_hfref[OF is_init_darc] dlen_hfref[OF is_init_darc]

type_synonym wdial_pair = "int list \<times> nat list option list"

abbreviation wdial_pair_assn :: "'l::len2 itself \<Rightarrow> wdial_pair \<Rightarrow> _ \<Rightarrow> assn" where
  "wdial_pair_assn TY \<equiv> array_assn (sint_assn' TY) \<times>\<^sub>a bk_assn TY"

definition wdial_row_body :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (nat \<times> int) list
    \<Rightarrow> nat \<Rightarrow> wdial_pair \<Rightarrow> (wdial_pair, ecost) nrest" where
  "wdial_row_body TY low lev row i x = doN {
     arc \<leftarrow> mop_dnth row i;
     wdial_relax TY low lev arc x }"

definition wdial_row :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (nat \<times> int) list
    \<Rightarrow> wdial_pair \<Rightarrow> (wdial_pair, ecost) nrest" where
  "wdial_row TY low lev row x = doN {
     n \<leftarrow> mop_dlen row;
     wfor TY 0 n (wdial_row_body TY low lev row) x }"

sepref_register "wdial_row_body TYPE('l::len2)" "wdial_row TYPE('l::len2)"

sepref_def wdial_row_body_impl is "uncurry4 (PR_CONST (wdial_row_body TYPE('l::len2)))"
  :: "(sint_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (darc_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wdial_pair_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wdial_pair_assn TYPE('l)"
  unfolding PR_CONST_def wdial_row_body_def by sepref

sepref_def wdial_row_impl is "uncurry3 (PR_CONST (wdial_row TYPE('l::len2)))"
  :: "(sint_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (darc_assn TYPE('l))\<^sup>k
      *\<^sub>a (wdial_pair_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wdial_pair_assn TYPE('l)"
  unfolding PR_CONST_def wdial_row_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition wdial_encode :: "int list \<times> nat list list \<Rightarrow> wdial_pair" where
  "wdial_encode p = (fst p, map (Some \<circ> rev) (snd p))"

definition Krrow :: "(char list, nat) acost" where
  "Krrow = mop_array_nth_cost + 7 *m Krelax"

lemma wfR2_Krrow: "wfR2 Krrow"
  unfolding Krrow_def Krelax_def blk_bp_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

context dial
begin

definition wdial_relax_fit :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> nat \<times> int \<Rightarrow> int list \<times> nat list list \<Rightarrow> bool" where
  "wdial_relax_fit TY lev arc p \<longleftrightarrow> (case arc of (v, l) \<Rightarrow> case p of (key, bk) \<Rightarrow>
     v < length key \<and> lev + l \<in> sints LENGTH('l) \<and>
       (lev + l < key ! v \<longrightarrow>
         0 \<le> lev + l - low \<and> lev + l - low \<in> sints LENGTH('l) \<and>
         bucket_of (lev + l) < length bk \<and>
         length (bk ! bucket_of (lev + l)) + length (bk ! bucket_of (lev + l)) + 1 < max_snat LENGTH('l)))"

lemma wdial_relax_encode:
  assumes "wdial_relax_fit TYPE('l::len2) lev a p"
  shows "wdial_relax TYPE('l) low lev a (wdial_encode p) \<le>
    SPECT (emb (\<lambda>x. x = wdial_encode (relax_st lev a p)) (lift_acost (7 *m Krelax)))"
proof -
  obtain v l where al: "a = (v, l)" by (cases a)
  obtain key bk where p: "p = (key, bk)" by (cases p)
  have F: "v < length key" "lev + l \<in> sints LENGTH('l)"
    "lev + l < key ! v \<Longrightarrow> 0 \<le> lev + l - low \<and> lev + l - low \<in> sints LENGTH('l)"
    "lev + l < key ! v \<Longrightarrow> bucket_of (lev + l) < length bk"
    "lev + l < key ! v \<Longrightarrow>
       length (bk ! bucket_of (lev + l)) + length (bk ! bucket_of (lev + l)) + 1 < max_snat LENGTH('l)"
    using assms unfolding al p wdial_relax_fit_def by auto
  show ?thesis unfolding al p wdial_encode_def
    using wdial_relax_stack[OF F] by (simp add: split_beta)
qed

lemma wdial_row_spec:
  assumes n: "length row < max_snat LENGTH('l::len2)"
    and fit: "\<And>i. i < length row \<Longrightarrow>
       wdial_relax_fit TYPE('l) lev (row ! i) (fold (relax_st lev) (take i row) s)"
  shows "wdial_row TYPE('l) low lev row (wdial_encode s) \<le> SPECT
    (emb (\<lambda>r. r = wdial_encode (fold (relax_st lev) row s))
      (lift_acost (length row *m (Krrow + for_it_cost) + for_exit_cost)))"
proof -
  let ?I = "\<lambda>i x. x = wdial_encode (fold (relax_st lev) (take i row) s)"
  have W: "wfor TYPE('l) 0 (length row) (wdial_row_body TYPE('l) low lev row) (wdial_encode s) \<le>
    SPECT (emb (?I (length row)) (lift_acost (sum_list (map (\<lambda>_. Krrow + for_it_cost) [0..<length row]) + for_exit_cost)))"
  proof (rule wfor_rule[OF zero_le n, where I = ?I and C = "\<lambda>_. Krrow"])
    show "?I 0 (wdial_encode s)" by simp
    show "wfR2 Krrow" by (rule wfR2_Krrow)
  next
    fix i x assume i: "0 \<le> i" "i < length row" and x: "?I i x"
    have S: "wdial_relax TYPE('l) low lev (row ! i) x \<le>
      SPECT (emb (?I (Suc i)) (lift_acost (7 *m Krelax)))"
      using wdial_relax_encode[OF fit[OF i(2)]] unfolding x by (simp add: take_Suc_conv_app_nth i(2))
    show "wdial_row_body TYPE('l) low lev row i x \<le> SPECT (emb (?I (Suc i)) (lift_acost Krrow))"
      unfolding wdial_row_body_def Krrow_def
      by (rule spec_bind[OF Radix_W.dnth_spec[OF i(2)]]) (simp add: S)
  qed
  show ?thesis unfolding wdial_row_def mop_dlen_bind using W by (simp add: sum_list_const_acost)
qed

lemmas wdial_row_llvm = llvm_costed_refinement[OF wdial_row_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wdial_row_spec]

end

subsection \<open>Building the down rows of the merge graph\<close>

text \<open>The scans visit CSR entries in increasing order and append matching arcs,
  so the order within each row is the same as in the counted backward pass.
  The outer loop receives cumulative child offsets from copy construction.\<close>

type_synonym wd_graph = "nat list \<times> nat list \<times> nat list \<times> int list \<times> nat list \<times> nat list \<times> bool list \<times> nat list \<times> int list"
type_synonym wd_rows = "(nat \<times> int) list option list"
type_synonym wd_build = "nat list \<times> wd_rows \<times> nat"

abbreviation "wd_nat TY \<equiv> array_assn (snat_assn' TY)"
abbreviation "wd_int TY \<equiv> array_assn (sint_assn' TY)"
abbreviation "wd_graph_assn TY \<equiv> wd_nat TY \<times>\<^sub>a wd_nat TY \<times>\<^sub>a wd_nat TY \<times>\<^sub>a wd_int TY \<times>\<^sub>a wd_nat TY
    \<times>\<^sub>a wd_nat TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a wd_nat TY \<times>\<^sub>a wd_int TY"
abbreviation "wd_rows_assn TY \<equiv> eoarray_assn (darc_assn TY)"
abbreviation "wd_slot_assn TY \<equiv> wd_rows_assn TY \<times>\<^sub>a snat_assn' TY"
abbreviation "wd_build_assn TY \<equiv> wd_nat TY \<times>\<^sub>a wd_rows_assn TY \<times>\<^sub>a snat_assn' TY"

definition wdown_emit :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int) list \<Rightarrow> ((nat \<times> int) list, ecost) nrest" where
  "wdown_emit TY eid cst ofs oi e code out = doN {
     absent \<leftarrow> SPECc2 ''icmp_eq'' (=) code 0;
     MIf absent (RETURN out) (doN {
       t \<leftarrow> SPECc2 ''sub'' (-) code 1;
       j \<leftarrow> mop_array_nth eid e;
       w \<leftarrow> mop_array_nth cst j;
       ot \<leftarrow> mop_array_nth ofs t;
       ASSERT (w + oi \<in> sints LENGTH('l) \<and> w + oi - ot \<in> sints LENGTH('l)
           \<and> length out + length out + 1 < max_snat LENGTH('l));
       wi \<leftarrow> SPECc2 ''add'' (+) w oi;
       wt \<leftarrow> SPECc2 ''sub'' (-) wi ot;
       mop_dpush out (t, wt) }) }"

definition wdown_edge :: "'l::len2 itself \<Rightarrow> wd_graph \<Rightarrow> nat list \<Rightarrow> int
    \<Rightarrow> nat \<Rightarrow> (nat \<times> int) list \<Rightarrow> ((nat \<times> int) list, ecost) nrest" where
  "wdown_edge TY g tags oi e out = (case g of (st, to, eid, cst, vs, ix, mb, og, ofs) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth to e;
     keep \<leftarrow> mop_array_nth mb v;
     MIf keep (doN {
       u \<leftarrow> mop_array_nth ix v;
       code \<leftarrow> mop_array_nth tags u;
       wdown_emit TY eid cst ofs oi e code out }) (RETURN out) })"

definition wdown_bounds :: "'l::len2 itself \<Rightarrow> wd_graph \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> int, ecost) nrest" where
  "wdown_bounds TY g i = (case g of (st, to, eid, cst, vs, ix, mb, og, ofs) \<Rightarrow> doN {
     u \<leftarrow> mop_array_nth og i;
     v \<leftarrow> mop_array_nth vs u;
     ASSERT (v + 1 < max_snat LENGTH('l));
     v1 \<leftarrow> SPECc2 ''add'' (+) v 1;
     b \<leftarrow> mop_array_nth st v;
     e \<leftarrow> mop_array_nth st v1;
     oi \<leftarrow> mop_array_nth ofs i;
     RETURN (b, e, oi) })"

definition wdown_row :: "'l::len2 itself \<Rightarrow> wd_graph \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> ((nat \<times> int) list, ecost) nrest" where
  "wdown_row TY g tags i = doN {
     (b, e, oi) \<leftarrow> wdown_bounds TY g i;
     out \<leftarrow> mop_dempty (snat_assn' TY \<times>\<^sub>a sint_assn' TY) TY;
     wfor TY b e (wdown_edge TY g tags oi) out }"

definition wdown_put :: "'l::len2 itself \<Rightarrow> wd_graph \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> wd_rows \<times> nat \<Rightarrow> (wd_rows \<times> nat, ecost) nrest" where
  "wdown_put TY g tags i x = (case x of (rows, d) \<Rightarrow> doN {
     row \<leftarrow> wdown_row TY g tags i;
     rows \<leftarrow> mop_oarray_upd rows i row;
     RETURN (rows, d) })"

definition wdown_reg :: "'l::len2 itself \<Rightarrow> wd_graph \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wdown_reg TY g b e tags = (case g of (st, to, eid, cst, vs, ix, mb, og, ofs) \<Rightarrow>
    wreg_prog TY og b e tags)"

definition wdown_child :: "'l::len2 itself \<Rightarrow> wd_graph \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wd_build \<Rightarrow> (wd_build, ecost) nrest" where
  "wdown_child TY g ends j x = (case x of (tags, rows, b) \<Rightarrow> doN {
     e \<leftarrow> mop_array_nth ends j;
     tags \<leftarrow> wdown_reg TY g b e tags;
     (rows, _) \<leftarrow> wfor TY b e (wdown_put TY g tags) (rows, 0);
     RETURN (tags, rows, e) })"

definition wdown :: "'l::len2 itself \<Rightarrow> wd_graph \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (wd_rows, ecost) nrest" where
  "wdown TY g ends n m K = doN {
     tags \<leftarrow> mop_array_new (snat_assn' TY) 0 n;
     rows \<leftarrow> mop_oarray_new K;
     (_, rows, _) \<leftarrow> wfor TY 0 m (wdown_child TY g ends) (tags, rows, 0);
     RETURN rows }"

sepref_register "wdown_emit TYPE('l::len2)" "wdown_edge TYPE('l::len2)" "wdown_row TYPE('l::len2)" "wdown_put TYPE('l::len2)"
  "wdown_child TYPE('l::len2)" "wdown TYPE('l::len2)" "wdown_bounds TYPE('l::len2)" "wdown_reg TYPE('l::len2)"

sepref_def wdown_emit_impl is "uncurry6 (PR_CONST (wdown_emit TYPE('l::len2)))"
  :: "(wd_nat TYPE('l::len2))\<^sup>k *\<^sub>a (wd_int TYPE('l))\<^sup>k *\<^sub>a (wd_int TYPE('l))\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (darc_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a darc_assn TYPE('l)"
  unfolding PR_CONST_def wdown_emit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wdown_edge_impl is "uncurry4 (PR_CONST (wdown_edge TYPE('l::len2)))"
  :: "(wd_graph_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wd_nat TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (darc_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a darc_assn TYPE('l)"
  unfolding PR_CONST_def wdown_edge_def by sepref

sepref_def wdown_bounds_impl is "uncurry (PR_CONST (wdown_bounds TYPE('l::len2)))"
  :: "(wd_graph_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wdown_bounds_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wdown_row_impl is "uncurry2 (PR_CONST (wdown_row TYPE('l::len2)))"
  :: "(wd_graph_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wd_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a darc_assn TYPE('l)"
  unfolding PR_CONST_def wdown_row_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wdown_put_impl is "uncurry3 (PR_CONST (wdown_put TYPE('l::len2)))"
  :: "(wd_graph_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wd_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wd_slot_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wd_slot_assn TYPE('l)"
  unfolding PR_CONST_def wdown_put_def by sepref

sepref_def wdown_reg_impl is "uncurry3 (PR_CONST (wdown_reg TYPE('l::len2)))"
  :: "(wd_graph_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wd_nat TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wd_nat TYPE('l)"
  unfolding PR_CONST_def wdown_reg_def by sepref

sepref_def wdown_child_impl is "uncurry3 (PR_CONST (wdown_child TYPE('l::len2)))"
  :: "(wd_graph_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wd_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wd_build_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wd_build_assn TYPE('l)"
  unfolding PR_CONST_def wdown_child_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wdown_impl is "uncurry4 (PR_CONST (wdown TYPE('l::len2)))"
  :: "(wd_graph_assn TYPE('l::len2))\<^sup>k *\<^sub>a (wd_nat TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wd_rows_assn TYPE('l)"
  unfolding PR_CONST_def wdown_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>Bounds on the machine blocks\<close>

definition Kdown0 :: "(char list, nat) acost" where
  "Kdown0 = mop_array_nth_cost + (mop_array_upd_cost + (cost ''icmp_eq'' 1 + (cost ''if'' 1 +
    (cost ''add'' 1 + (cost ''sub'' 1 + (dpush_acost + (cost'_narray_new 0 + (cost'_narray_new 1 +
    (for_exit_cost + (for_it_cost + (blk_reg + for_it_cost)))))))))))"

lemma wd_le_left: "(A :: ('a, nat) acost) \<le> B \<Longrightarrow> A \<le> C + B"
  by (rule acost_le_trans_nat[OF _ acost_le_add_left])

lemma wd_le_right: "(A :: ('a, nat) acost) \<le> B \<Longrightarrow> A \<le> B + C"
  by (subst add.commute, rule wd_le_left)

method wd_le = ((rule acost_le_refl | rule wd_le_right[OF acost_le_refl] | rule wd_le_left)+)

lemma Kdown_parts:
  "mop_array_nth_cost \<le> Kdown0" "mop_array_upd_cost \<le> Kdown0"
  "cost ''icmp_eq'' 1 \<le> Kdown0" "cost ''if'' 1 \<le> Kdown0"
  "cost ''add'' 1 \<le> Kdown0" "cost ''sub'' 1 \<le> Kdown0" "dpush_acost \<le> Kdown0"
  "cost'_narray_new 0 \<le> Kdown0" "cost'_narray_new 1 \<le> Kdown0"
  "for_exit_cost \<le> Kdown0" "for_it_cost \<le> Kdown0" "blk_reg + for_it_cost \<le> Kdown0"
  unfolding Kdown0_def by wd_le+

lemma wfR2_Kdown0: "wfR2 Kdown0"
  unfolding Kdown0_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult wfR2_blk_reg)

lemma wd_add_it: "n *m Kdown0 + for_it_cost \<le> (n + 1) *m Kdown0"
proof -
  have "n *m Kdown0 + for_it_cost \<le> n *m Kdown0 + 1 *m Kdown0"
    by (intro acost_add_mono_nat acost_le_refl) (simp only: costmult_one Kdown_parts(11))
  then show ?thesis by (simp only: costmult_add_left)
qed

subsection \<open>One arc and one CSR row\<close>

definition wd_arc :: "nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat option \<Rightarrow> (nat \<times> int) list" where
  "wd_arc eid cst ofs oi e t = (case t of None \<Rightarrow> [] | Some j \<Rightarrow> [(j, cst ! (eid ! e) + oi - ofs ! j)])"

definition wd_emit_fit :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat option \<Rightarrow> bool" where
  "wd_emit_fit TY eid cst ofs oi e z \<longleftrightarrow>
    (\<forall>t. z = Some t \<longrightarrow> e < length eid \<and> eid ! e < length cst \<and> t < length ofs \<and>
      cst ! (eid ! e) + oi \<in> sints LENGTH('l) \<and> cst ! (eid ! e) + oi - ofs ! t \<in> sints LENGTH('l))"

lemma wdown_emit_spec:
  assumes F: "wd_emit_fit TYPE('l::len2) eid cst ofs oi e z"
    and f: "length out + length out + 1 < max_snat LENGTH('l)"
  shows "wdown_emit TYPE('l) eid cst ofs oi e (copy_code z) out \<le> SPECT
    (emb (\<lambda>r. r = out @ wd_arc eid cst ofs oi e z) (lift_acost (9 *m Kdown0)))"
proof -
  let ?K = Kdown0
  let ?Q = "\<lambda>r. r = out @ wd_arc eid cst ofs oi e z"
  let ?b = "doN {
       t \<leftarrow> SPECc2 ''sub'' (-) (copy_code z) 1;
       j \<leftarrow> mop_array_nth eid e;
       w \<leftarrow> mop_array_nth cst j;
       ot \<leftarrow> mop_array_nth ofs t;
       ASSERT (w + oi \<in> sints LENGTH('l) \<and> w + oi - ot \<in> sints LENGTH('l)
           \<and> length out + length out + 1 < max_snat LENGTH('l));
       wi \<leftarrow> SPECc2 ''add'' (+) w oi;
       wt \<leftarrow> SPECc2 ''sub'' (-) wi ot;
       mop_dpush out (t, wt) }"
  have B: "MIf (copy_code z = 0) (RETURN out) ?b \<le> SPECT (emb ?Q (lift_acost ((7 + 1) *m ?K)))"
  proof (rule mif_K[OF _ _ Kdown_parts(4)])
    assume "copy_code z = 0"
    then have "z = None" by (cases z) simp_all
    then show "RETURNT out \<le> SPECT (emb ?Q (lift_acost (7 *m ?K)))"
      by (intro spec_retK) (simp add: wd_arc_def)
  next
    assume "copy_code z \<noteq> 0"
    then obtain t where z: "z = Some t" by (cases z) auto
    have A: "e < length eid" "eid ! e < length cst" "t < length ofs"
      "cst ! (eid ! e) + oi \<in> sints LENGTH('l) \<and> cst ! (eid ! e) + oi - ofs ! t \<in> sints LENGTH('l)
        \<and> length out + length out + 1 < max_snat LENGTH('l)"
      using F z f unfolding wd_emit_fit_def by auto
    have P: "mop_dpush out (t, cst ! (eid ! e) + oi - ofs ! t) \<le> SPECT (emb ?Q (lift_acost (1 *m ?K)))"
      unfolding mop_dpush_def z wd_arc_def option.case
      by (rule spec_oneK[where C = dpush_acost]) (rule order_refl, rule Kdown_parts(7))
    show "?b \<le> SPECT (emb ?Q (lift_acost (7 *m ?K)))"
      unfolding z copy_code.simps
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF specc2_K[OF Kdown_parts(6)]], hypsubst)
       apply (simp only: diff_Suc_1)
       apply (rule spec_bindK[OF nth_K[OF A(1) Kdown_parts(1)]], hypsubst)
       apply (rule spec_bindK[OF nth_K[OF A(2) Kdown_parts(1)]], hypsubst)
       apply (rule spec_bindK[OF nth_K[OF A(3) Kdown_parts(1)]], hypsubst)
       apply (rule spec_assertK[OF A(4)])
       apply (rule spec_bindK[OF specc2_K[OF Kdown_parts(5)]], hypsubst)
       apply (rule spec_bindK[OF specc2_K[OF Kdown_parts(6)]], hypsubst)
       apply (rule P[unfolded z])
      by simp
  qed
  show ?thesis unfolding wdown_emit_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF specc2_K[OF Kdown_parts(3)]], hypsubst)
     apply (rule B)
    by simp
qed

definition wd_edge_model where
  "wd_edge_model to eid cst ix mb ofs lt oi e =
    (if mb ! (to ! e) then wd_arc eid cst ofs oi e (lt ! (ix ! (to ! e))) else [])"

definition wd_edge_fit :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list
    \<Rightarrow> bool list \<Rightarrow> int list \<Rightarrow> nat option list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> bool" where
  "wd_edge_fit TY to eid cst ix mb ofs lt oi e \<longleftrightarrow>
    e < length to \<and> to ! e < length mb \<and> (mb ! (to ! e) \<longrightarrow>
      to ! e < length ix \<and> ix ! (to ! e) < length lt \<and>
      wd_emit_fit TY eid cst ofs oi e (lt ! (ix ! (to ! e))))"

lemma wdown_edge_spec:
  assumes F: "wd_edge_fit TYPE('l::len2) to eid cst ix mb ofs lt oi e"
    and f: "length out + length out + 1 < max_snat LENGTH('l)"
  shows "wdown_edge TYPE('l) (st, to, eid, cst, vs, ix, mb, og, ofs) (map copy_code lt) oi e out \<le> SPECT
    (emb (\<lambda>r. r = out @ wd_edge_model to eid cst ix mb ofs lt oi e) (lift_acost (14 *m Kdown0)))"
proof -
  let ?K = Kdown0
  let ?v = "to ! e"
  let ?u = "ix ! ?v"
  let ?Q = "\<lambda>r. r = out @ wd_edge_model to eid cst ix mb ofs lt oi e"
  let ?body = "doN { u \<leftarrow> mop_array_nth ix ?v; code \<leftarrow> mop_array_nth (map copy_code lt) u;
        wdown_emit TYPE('l) eid cst ofs oi e code out }"
  have A: "e < length to" "?v < length mb" using F unfolding wd_edge_fit_def by auto
  have B: "MIf (mb ! ?v) ?body (RETURN out) \<le> SPECT (emb ?Q (lift_acost ((11 + 1) *m ?K)))"
  proof (rule mif_K[OF _ _ Kdown_parts(4)])
    assume b: "mb ! ?v"
    have H: "?v < length ix" "?u < length lt" "wd_emit_fit TYPE('l) eid cst ofs oi e (lt ! ?u)"
      using F b unfolding wd_edge_fit_def by auto
    have h: "?u < length (map copy_code lt)" using H by simp
    show "?body \<le> SPECT (emb ?Q (lift_acost (11 *m ?K)))"
      unfolding wd_edge_model_def b if_True
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF nth_K[OF H(1) Kdown_parts(1)]], hypsubst)
       apply (rule spec_bindK[OF nth_K[OF h Kdown_parts(1)]], hypsubst)
       apply (simp only: nth_map[OF H(2)])
       apply (rule spec_postK[OF wdown_emit_spec[OF H(3) f]])
       apply (simp add: b)
      by simp
  next
    assume b: "\<not> mb ! ?v"
    show "RETURNT out \<le> SPECT (emb ?Q (lift_acost (11 *m ?K)))"
      by (intro spec_retK) (simp add: b wd_edge_model_def)
  qed
  show ?thesis unfolding wdown_edge_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF A(1) Kdown_parts(1)]], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF A(2) Kdown_parts(1)]], hypsubst)
     apply (rule B)
    by simp
qed

lemma wd_edge_model_length: "length (wd_edge_model to eid cst ix mb ofs lt oi e) \<le> 1"
  by (simp add: wd_edge_model_def wd_arc_def split: option.split)

lemma wd_edge_concat_length: "length (concat (map (wd_edge_model to eid cst ix mb ofs lt oi) xs)) \<le> length xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons e xs)
  show ?case using Cons.IH wd_edge_model_length[of to eid cst ix mb ofs lt oi e] by simp
qed

lemma wdown_scan_spec:
  assumes b: "lo \<le> hi" "hi < max_snat LENGTH('l::len2)"
    and F: "\<And>e. lo \<le> e \<Longrightarrow> e < hi \<Longrightarrow> wd_edge_fit TYPE('l) to eid cst ix mb ofs lt oi e"
    and f: "(hi - lo) + (hi - lo) + 1 < max_snat LENGTH('l)"
  shows "wfor TYPE('l) lo hi (wdown_edge TYPE('l) (st, to, eid, cst, vs, ix, mb, og, ofs) (map copy_code lt) oi) [] \<le>
    SPECT (emb (\<lambda>r. r = concat (map (wd_edge_model to eid cst ix mb ofs lt oi) [lo..<hi]))
      (lift_acost ((15 * (hi - lo) + 1) *m Kdown0)))"
proof -
  let ?arc = "wd_edge_model to eid cst ix mb ofs lt oi"
  let ?I = "\<lambda>i r. r = concat (map ?arc [lo..<i])"
  let ?g = "wdown_edge TYPE('l) (st, to, eid, cst, vs, ix, mb, og, ofs) (map copy_code lt) oi"
  have B: "wfor TYPE('l) lo hi ?g [] \<le> SPECT (emb (?I hi)
    (lift_acost ((sum_list (map (\<lambda>_. 15) [lo..<hi]) + 1) *m Kdown0)))"
  proof (rule wfor_nrule[OF b, where C = "\<lambda>_. 14 *m Kdown0"])
    show "?I lo []" by simp
    show "wfR2 (14 *m Kdown0)" for i using wfR2_Kdown0 by (rule wfR2_costmult)
    show "14 *m Kdown0 + for_it_cost \<le> 15 *m Kdown0" for i using wd_add_it[of 14] by simp
    show "for_exit_cost \<le> Kdown0" by (rule Kdown_parts(10))
  next
    fix e r assume e: "lo \<le> e" "e < hi" and r: "?I e r"
    have le: "length r \<le> hi - lo" using wd_edge_concat_length[of to eid cst ix mb ofs lt oi "[lo..<e]"] r e by simp
    have g: "length r + length r + 1 < max_snat LENGTH('l)" using le f by linarith
    show "?g e r \<le> SPECT (emb (?I (Suc e)) (lift_acost (14 *m Kdown0)))"
      using wdown_edge_spec[OF F[OF e] g, of st vs og]
      by (simp only: upt_Suc_append[OF e(1)] map_append concat_append list.map concat.simps append_Nil2 r)
  qed
  show ?thesis using B by (simp add: sum_list_triv mult.commute)
qed

lemma wd_concat_if:
  "concat (map (\<lambda>i. if f i then g i else []) xs) = concat (map g (filter f xs))"
  by (induction xs) simp_all

context merge_graph
begin

lemma wd_row_model:
  "concat (map (wd_edge_model to eid cst index mb ofs lt (ofs ! i))
    [st ! (vs ! (og ! i))..<st ! Suc (vs ! (og ! i))]) = arcs_lt og ofs mb lt i"
  unfolding wd_edge_model_def arcs_lt_def wd_arc_def redges_def out_edges_def
  by (simp add: wd_concat_if)

lemma wdown_row_spec:
  assumes V: "v = vs ! (og ! i)" and R: "i < length og" "og ! i < length vs" "Suc v < length st" "i < length ofs"
    and b: "st ! v \<le> st ! Suc v" "st ! Suc v < max_snat LENGTH('l::len2)"
    and v: "Suc v < max_snat LENGTH('l)"
    and F: "\<And>e. st ! v \<le> e \<Longrightarrow> e < st ! Suc v \<Longrightarrow>
        wd_edge_fit TYPE('l) to eid cst index mb ofs lt (ofs ! i) e"
    and f: "deg st v + deg st v + 1 < max_snat LENGTH('l)"
  shows "wdown_row TYPE('l) (st, to, eid, cst, vs, index, mb, og, ofs) (map copy_code lt) i \<le> SPECT
    (emb (\<lambda>r. r = arcs_lt og ofs mb lt i) (lift_acost ((15 * deg st v + 8) *m Kdown0)))"
proof -
  let ?K = Kdown0
  have vv: "v < length st" using R(3) by simp
  have vsuc: "v + 1 = Suc v" by simp
  have push: "(st ! Suc v - st ! v) + (st ! Suc v - st ! v) + 1 < max_snat LENGTH('l)"
    using f by (simp only: deg_def out_edges_def length_upt)
  have A: "mop_dempty (snat_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l)) TYPE('l) \<le>
    SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m ?K)))"
    unfolding mop_dempty_def by (rule spec_oneK[OF order_refl Kdown_parts(8)])
  note SC = wdown_scan_spec[OF b F push, of st vs og]
  have S: "wfor TYPE('l) (st ! v) (st ! Suc v)
      (wdown_edge TYPE('l) (st, to, eid, cst, vs, index, mb, og, ofs) (map copy_code lt) (ofs ! i)) [] \<le>
      SPECT (emb (\<lambda>r. r = arcs_lt og ofs mb lt i) (lift_acost ((15 * deg st v + 1) *m ?K)))"
    using SC unfolding V by (simp only: wd_row_model deg_def out_edges_def length_upt)
  have B: "wdown_bounds TYPE('l) (st, to, eid, cst, vs, index, mb, og, ofs) i \<le>
    SPECT (emb (\<lambda>r. r = (st ! v, st ! Suc v, ofs ! i)) (lift_acost (6 *m ?K)))"
    unfolding wdown_bounds_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF R(1) Kdown_parts(1)]], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF R(2) Kdown_parts(1)]], hypsubst)
     apply (fold V)
     apply (rule spec_assertK[where \<phi> = "v + 1 < max_snat LENGTH('l)"], use v in simp)
     apply (rule spec_bindK[OF specc2_K[OF Kdown_parts(5)]], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF vv Kdown_parts(1)]], hypsubst)
     apply (simp only: vsuc)
     apply (rule spec_bindK[OF nth_K[OF R(3) Kdown_parts(1)]], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF R(4) Kdown_parts(1)]], hypsubst)
     apply (rule spec_retK[where n = 0], rule refl)
    by simp
  show ?thesis unfolding wdown_row_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF B], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule S)
    by presburger
qed

subsection \<open>Bounds for rows of the merge graph\<close>

abbreviation wd_degree where "wd_degree i \<equiv> deg st (vs ! (orig ! i))"
abbreviation wd_latest where "wd_latest j \<equiv> fold (reg orig) [0..<base j] (replicate n None)"
abbreviation wd_ends where "wd_ends \<equiv> map (\<lambda>j. base (Suc j)) [0..<m]"
abbreviation wd_g where "wd_g mb \<equiv> (st, to, eid, cst, vs, index, mb, orig, off)"

lemma wd_cost_sints:
  assumes e: "e < length to" and i: "i < K" and t: "t < K"
    and f: "mag cst + 4 * K + 4 * m < max_snat LENGTH('l::len2)"
  shows "cst ! (eid ! e) + off ! i \<in> sints LENGTH('l)"
    "cst ! (eid ! e) + off ! i - off ! t \<in> sints LENGTH('l)"
proof -
  have el: "eid ! e < length cst" using heads[OF e] by simp
  have mc: "mag (cst ! (eid ! e)) \<le> mag cst" by (rule mag_list_elem[OF nth_mem[OF el]])
  have il: "i < length off" and tl: "t < length off" using len_off i t by simp_all
  have oi: "mag (off ! i) \<le> 2 * K + 2 * m" by (rule mag_nth_le[OF off_mag il])
  have ot: "mag (off ! t) \<le> 2 * K + 2 * m" by (rule mag_nth_le[OF off_mag tl])
  let ?x = "cst ! (eid ! e) + off ! i"
  have x: "mag ?x \<le> mag cst + 2 * K + 2 * m" using mag_add_le[of "cst ! (eid ! e)" "off ! i"] mc oi by linarith
  have y: "mag (?x - off ! t) \<le> mag cst + 4 * K + 4 * m" using mag_diff_le[of ?x "off ! t"] x ot by linarith
  have z: "mag ?x < max_snat LENGTH('l)" "mag (?x - off ! t) < max_snat LENGTH('l)"
    using x y f by linarith+
  have a: "\<bar>?x\<bar> < int (max_snat LENGTH('l))"
    "\<bar>?x - off ! t\<bar> < int (max_snat LENGTH('l))"
    using z by (simp_all add: nat_less_iff)
  show "?x \<in> sints LENGTH('l)" "?x - off ! t \<in> sints LENGTH('l)"
    by (rule wsints[OF a(1)], rule wsints[OF a(2)])
qed

lemma wdown_row_orig:
  assumes M: "marks mb" and j: "j < m" and i: "base j \<le> i" "i < base (Suc j)"
    and fit: "N < max_snat LENGTH('l::len2)" "2 * length to + 1 < max_snat LENGTH('l)"
      "mag cst + 4 * K + 4 * m < max_snat LENGTH('l)"
  shows "wdown_row TYPE('l) (wd_g mb) (map copy_code (wd_latest (Suc j))) i \<le> SPECT
    (emb (\<lambda>r. r = arcs_of i) (lift_acost ((15 * wd_degree i + 8) *m Kdown0)))"
proof -
  let ?u = "orig ! i"
  let ?v = "vs ! ?u"
  let ?l = "wd_latest (Suc j)"
  have Kb: "base (Suc j) \<le> K" using base_mono[of "Suc j" m] j base_K by simp
  have ik: "i < K" using i Kb by linarith
  have u: "?u < n" using copy_vertex[OF ik] by blast
  have ulen: "?u < length vs" using u by (simp add: n_def)
  have V: "?v < N" using vsN nth_mem[OF ulen] by auto
  have R: "i < length orig" "?u < length vs" "Suc ?v < length st" "i < length off"
    using ik u V csr(1) len_off by (simp_all add: K_def n_def)
  have dlo: "st ! ?v \<le> st ! Suc ?v" by (intro sorted_nth_mono[OF csr(2)]) (use V csr in simp_all)
  have "st ! Suc ?v \<le> st ! N" by (rule sorted_nth_mono[OF csr(2)]) (use V csr(1) in simp_all)
  then have dhi: "st ! Suc ?v \<le> length to" unfolding csr(3) .
  have b: "st ! Suc ?v < max_snat LENGTH('l)" "Suc ?v < max_snat LENGTH('l)"
    using dhi V fit(1,2) by linarith+
  have dl: "wd_degree i \<le> length to" unfolding deg_def out_edges_def length_upt by (rule order_trans[OF diff_le_self dhi])
  have ff: "wd_degree i + wd_degree i + 1 < max_snat LENGTH('l)" using dl fit(2) by linarith
  have el: "wd_edge_fit TYPE('l) to eid cst index mb off ?l (off ! i) e"
    if e: "st ! ?v \<le> e" "e < st ! Suc ?v" for e
  proof -
    have ht: "e < length to" using e dhi by linarith
    have h: "to ! e < N" "eid ! e < length cst" using heads[OF ht] by auto
    have mb: "length mb = N" using M unfolding marks_def by simp
    have f: "to ! e < length index \<and> index ! (to ! e) < length ?l \<and>
      wd_emit_fit TYPE('l) eid cst off (off ! i) e (?l ! (index ! (to ! e)))"
      if keep: "mb ! (to ! e)"
    proof -
      have uv: "index ! (to ! e) < n" using vs_index h(1) keep M by (auto simp: marks_def)
      have l: "length ?l = n" using reg_fold[OF Kb] by blast
      have T: "?l ! (index ! (to ! e)) = target (index ! (to ! e)) j"
        using reg_fold[OF Kb] uv target_latest[OF j] by simp
      have act: "wd_emit_fit TYPE('l) eid cst off (off ! i) e (?l ! (index ! (to ! e)))"
      proof (unfold wd_emit_fit_def, intro allI impI)
        fix t assume "?l ! (index ! (to ! e)) = Some t"
        then have t: "t < K" using target_some(1) unfolding T by blast
        show "e < length eid \<and> eid ! e < length cst \<and> t < length off \<and>
              cst ! (eid ! e) + off ! i \<in> sints LENGTH('l) \<and>
              cst ! (eid ! e) + off ! i - off ! t \<in> sints LENGTH('l)"
          using ht h(2) len_off t csr(4) wd_cost_sints[OF ht ik t fit(3)] by simp
      qed
      show ?thesis using h(1) idx_len uv l act by simp
    qed
    show ?thesis using ht h(1) mb f unfolding wd_edge_fit_def by simp
  qed
  show ?thesis
    using wdown_row_spec[OF refl R dlo b el ff] arcs_lt_eq[OF M j i]
    by simp
qed

definition wd_filled where
  "wd_filled i = map Some (map arcs_of [0..<i]) @ replicate (K - i) None"

lemma wd_filled_length [simp]: "i \<le> K \<Longrightarrow> length (wd_filled i) = K"
  by (simp add: wd_filled_def)

lemma wd_filled_step:
  assumes i: "i < K"
  shows "wd_filled i ! i = None" "(wd_filled i)[i := Some (arcs_of i)] = wd_filled (Suc i)"
proof -
  have r: "K - i = Suc (K - Suc i)" using i by simp
  show "wd_filled i ! i = None" unfolding wd_filled_def r by (simp add: nth_append)
  show "(wd_filled i)[i := Some (arcs_of i)] = wd_filled (Suc i)"
    unfolding wd_filled_def r by (simp add: list_update_append)
qed

lemma wdown_put_orig:
  assumes M: "marks mb" and j: "j < m" and i: "base j \<le> i" "i < base (Suc j)"
    and fit: "N < max_snat LENGTH('l::len2)" "2 * length to + 1 < max_snat LENGTH('l)"
      "mag cst + 4 * K + 4 * m < max_snat LENGTH('l)"
  shows "wdown_put TYPE('l) (wd_g mb) (map copy_code (wd_latest (Suc j))) i (wd_filled i, d)
    \<le> SPECT (emb (\<lambda>r. r = (wd_filled (Suc i), d)) (lift_acost ((15 * wd_degree i + 9) *m Kdown0)))"
proof -
  have Kb: "base (Suc j) \<le> K" using base_mono[of "Suc j" m] j base_K by simp
  have ik: "i < K" using i Kb by linarith
  have ir: "i < length (wd_filled i)" using ik by simp
  show ?thesis unfolding wdown_put_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wdown_row_orig[OF M j i fit]], hypsubst)
     apply (rule spec_bindK[OF upd_K[OF ir wd_filled_step(1)[OF ik] Kdown_parts(2)]], hypsubst)
     apply (rule spec_retK[where n = 0])
     apply (simp only: wd_filled_step(2)[OF ik])
    by simp
qed

lemma wdown_fill_child:
  assumes M: "marks mb" and j: "j < m"
    and fit: "N < max_snat LENGTH('l::len2)" "2 * length to + 1 < max_snat LENGTH('l)"
      "mag cst + 4 * K + 4 * m < max_snat LENGTH('l)" "K < max_snat LENGTH('l)"
  shows "wfor TYPE('l) (base j) (base (Suc j))
      (wdown_put TYPE('l) (wd_g mb) (map copy_code (wd_latest (Suc j)))) (wd_filled (base j), d)
    \<le> SPECT (emb (\<lambda>r. r = (wd_filled (base (Suc j)), d))
      (lift_acost ((sum_list (map (\<lambda>i. 15 * wd_degree i + 10) [base j..<base (Suc j)]) + 1) *m Kdown0)))"
proof -
  have b: "base j \<le> base (Suc j)" by (rule base_mono) simp
  have h: "base (Suc j) < max_snat LENGTH('l)" using base_mono[of "Suc j" m] j base_K fit(4) by linarith
  show ?thesis
  proof (rule wfor_nrule[OF b h, where I = "\<lambda>i r. r = (wd_filled i, d)" and C = "\<lambda>i. (15 * wd_degree i + 9) *m Kdown0"])
    show "(wd_filled (base j), d) = (wd_filled (base j), d)" by (rule refl)
    show "wfR2 ((15 * wd_degree i + 9) *m Kdown0)" for i using wfR2_Kdown0 by (rule wfR2_costmult)
    show "(15 * wd_degree i + 9) *m Kdown0 + for_it_cost \<le> (15 * wd_degree i + 10) *m Kdown0" for i
      using wd_add_it[of "15 * wd_degree i + 9"] by (simp add: add_ac)
    show "for_exit_cost \<le> Kdown0" by (rule Kdown_parts(10))
  next
    fix i r assume i: "base j \<le> i" "i < base (Suc j)" and r: "r = (wd_filled i, d)"
    show "wdown_put TYPE('l) (wd_g mb) (map copy_code (wd_latest (Suc j))) i r \<le>
        SPECT (emb (\<lambda>r. r = (wd_filled (Suc i), d)) (lift_acost ((15 * wd_degree i + 9) *m Kdown0)))"
      unfolding r by (rule wdown_put_orig[OF M j i fit(1-3)])
  qed
qed

subsection \<open>Registration and rows per child\<close>

lemma wd_upt_base:
  "[0..<base (Suc j)] = [0..<base j] @ [base j..<base (Suc j)]"
proof -
  have b: "base j \<le> base (Suc j)" by (rule base_mono) simp
  show ?thesis using upt_add_eq_append[of 0 "base j" "base (Suc j) - base j"] b by simp
qed

abbreviation wd_size_cost where
  "wd_size_cost j \<equiv> sum_list (map (\<lambda>i. 15 * wd_degree i + 11) [base j..<base (Suc j)])"

lemma wdown_child_orig:
  assumes M: "marks mb" and j: "j < m"
    and fit: "N < max_snat LENGTH('l::len2)" "2 * length to + 1 < max_snat LENGTH('l)"
      "mag cst + 4 * K + 4 * m < max_snat LENGTH('l)" "K < max_snat LENGTH('l)"
  shows "wdown_child TYPE('l) (wd_g mb) wd_ends j
        (map copy_code (wd_latest j), wd_filled (base j), base j) \<le> SPECT
      (emb (\<lambda>r. r = (map copy_code (wd_latest (Suc j)), wd_filled (base (Suc j)), base (Suc j)))
        (lift_acost ((wd_size_cost j + 3) *m Kdown0)))"
proof -
  let ?K = Kdown0
  let ?b = "base j" and ?e = "base (Suc j)"
  let ?T = "wd_latest j" and ?U = "wd_latest (Suc j)"
  have ends: "j < length wd_ends" by (simp add: j)
  have endj: "wd_ends ! j = ?e" using j by simp
  have bl: "?b \<le> ?e" by (rule base_mono) simp
  have ek: "?e \<le> K" using base_mono[of "Suc j" m] j base_K by simp
  have em: "?e < max_snat LENGTH('l)" using ek fit by linarith
  have eo: "?e \<le> length orig" using ek by (simp add: K_def)
  have tlen: "length ?T = n" using reg_fold[OF order_trans[OF bl ek]] by blast
  have bon: "\<forall>q \<in> set [?b..<?e]. orig ! q < length ?T"
    using copy_vertex ek unfolding tlen by auto
  have F: "fold (\<lambda>q t. t[orig ! q := Some q]) [?b..<?e] ?T = ?U"
    by (simp only: wd_upt_base[of j] fold_append comp_apply reg_def[symmetric])
  have c: "blk_reg + for_it_cost \<le> 1 *m ?K" "for_exit_cost \<le> 1 *m ?K"
    unfolding costmult_one by (rule Kdown_parts(12), rule Kdown_parts(10))
  have C: "(?e - ?b) *m (blk_reg + for_it_cost) + for_exit_cost \<le> ((?e - ?b) + 1) *m ?K"
    using linear_cost[OF c, of "?e - ?b"] by simp
  have Reg: "wdown_reg TYPE('l) (wd_g mb) ?b ?e (map copy_code ?T) \<le> SPECT
       (emb (\<lambda>t. t = map copy_code ?U) (lift_acost ((?e - ?b + 1) *m ?K)))"
    unfolding wdown_reg_def prod.case
    using spec_weaken[OF wreg_prog_spec[OF bl em eo bon] C] by (simp only: F)
  have cnt: "sum_list (map (\<lambda>i. 15 * wd_degree i + 11) xs) =
      sum_list (map (\<lambda>i. 15 * wd_degree i + 10) xs) + length xs" for xs
    by (induction xs) (simp_all add: add_ac)
  show ?thesis unfolding wdown_child_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF ends Kdown_parts(1)]], hypsubst)
     apply (simp only: endj)
     apply (rule spec_bindK[OF Reg], hypsubst)
     apply (rule spec_bindK[OF wdown_fill_child[OF M j fit, of "0::nat"]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_retK[where n = 0], rule refl)
    unfolding cnt by (simp add: add_ac)
qed

lemma wd_width_sum:
  "sum_list (map (\<lambda>j. sum_list (map A [base j..<base (Suc j)])) [0..<p]) =
     sum_list (map A [0..<base p])"
proof (induction p)
  case 0 then show ?case by (simp add: base_def)
next
  case (Suc p)
  have "sum_list (map (\<lambda>j. sum_list (map A [base j..<base (Suc j)])) [0..<Suc p]) =
      sum_list (map A [0..<base p]) + sum_list (map A [base p..<base (Suc p)])"
    by (simp only: upt_Suc_append[OF zero_le] map_append list.map sum_list_append sum_list.Cons sum_list.Nil add_0_right Suc.IH)
  then show ?case by (simp only: wd_upt_base[of p] map_append sum_list_append)
qed

lemma wd_cost_sum:
  "sum_list (map (\<lambda>j. wd_size_cost j + 4) [0..<m]) =
     15 * sum_list (map wd_degree [0..<K]) + 11 * K + 4 * m"
proof -
  have t: "sum_list (map (\<lambda>i. 15 * wd_degree i + 11) xs) =
    15 * sum_list (map wd_degree xs) + 11 * length xs" for xs
    by (induction xs) (simp_all add: algebra_simps)
  have "sum_list (map (\<lambda>j. wd_size_cost j + 4) [0..<m]) =
      sum_list (map (\<lambda>j. wd_size_cost j) [0..<m]) + sum_list (map (\<lambda>_. 4) [0..<m])"
    by (subst sum_list_addf, rule refl)
  also have "\<dots> = sum_list (map (\<lambda>i. 15 * wd_degree i + 11) [0..<K]) + 4 * m"
    by (simp only: wd_width_sum base_K sum_list_triv length_upt diff_zero mult.commute of_nat_id)
  finally show ?thesis by (simp only: t length_upt diff_zero)
qed

definition Kdown :: "(char list, nat) acost" where "Kdown = 2 *m Kdown0"

lemma wfR2_Kdown: "wfR2 Kdown"
  unfolding Kdown_def using wfR2_Kdown0 by (rule wfR2_costmult)

lemma wdown_spec:
  assumes M: "marks mb"
    and fit: "N < max_snat LENGTH('l::len2)" "2 * length to + 1 < max_snat LENGTH('l)"
      "mag cst + 4 * K + 4 * m < max_snat LENGTH('l)" "K < max_snat LENGTH('l)" "m < max_snat LENGTH('l)"
  shows "wdown TYPE('l) (wd_g mb) wd_ends n m K \<le> SPECT
      (emb (\<lambda>r. r = map Some (tval (tdown orig off mb)))
        (lift_acost (ttime (tdown orig off mb) *m Kdown)))"
proof -
  let ?K = Kdown0
  let ?C = "\<lambda>j. (wd_size_cost j + 3) *m ?K"
  let ?I = "\<lambda>j r. r = (map copy_code (wd_latest j), wd_filled (base j), base j)"
  let ?p = "tdown orig off mb"
  have init: "?I 0 (replicate n 0, replicate K None, 0)"
    by (simp add: wd_filled_def base_def map_replicate)
  have W: "wfor TYPE('l) 0 m (wdown_child TYPE('l) (wd_g mb) wd_ends)
        (replicate n 0, replicate K None, 0) \<le> SPECT
      (emb (?I m) (lift_acost ((sum_list (map (\<lambda>j. wd_size_cost j + 4) [0..<m]) + 1) *m ?K)))"
  proof (rule wfor_nrule[OF zero_le fit(5), where C = ?C and I = ?I])
    show "?I 0 (replicate n 0, replicate K None, 0)" by (rule init)
    show "wfR2 (?C j)" for j using wfR2_Kdown0 by (rule wfR2_costmult)
    show "?C j + for_it_cost \<le> (wd_size_cost j + 4) *m ?K" for j
      using wd_add_it[of "wd_size_cost j + 3"] by (simp add: add_ac)
    show "for_exit_cost \<le> ?K" by (rule Kdown_parts(10))
  next
    fix j r assume j: "0 \<le> j" "j < m" and r: "?I j r"
    show "wdown_child TYPE('l) (wd_g mb) wd_ends j r \<le> SPECT (emb (?I (Suc j)) (lift_acost (?C j)))"
      unfolding r by (rule wdown_child_orig[OF M j(2) fit(1-4)])
  qed
  have end_rel: "wd_filled (base m) = map Some (tval ?p)"
    unfolding wd_filled_def base_K down_def[symmetric] tdown_parts(1) down_lt_eq[OF M] by simp
  have A: "mop_array_new (snat_assn' TYPE('l)) 0 n \<le> SPECT
    (emb (\<lambda>r. r = replicate n 0) (lift_acost ((n + 1) *m ?K)))"
    by (rule spec_weaken[OF array_new_spec narray_new_K[OF Kdown_parts(9)]])
  have B: "mop_oarray_new K \<le> SPECT (emb (\<lambda>r. r = replicate K None) (lift_acost ((K + 1) *m ?K)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF Kdown_parts(9)]])
  have L: "wdown TYPE('l) (wd_g mb) wd_ends n m K \<le> SPECT
    (emb (\<lambda>r. r = map Some (tval ?p))
      (lift_acost ((n + 12 * K + 15 * sum_list (map wd_degree [0..<K]) + 4 * m + 3) *m ?K)))"
    unfolding wdown_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF B], hypsubst)
     apply (rule spec_bindK[OF W], hypsubst)
     apply (simp only: prod.case end_rel)
     apply (rule spec_retK[where n = 0], rule refl)
    unfolding wd_cost_sum by (simp add: algebra_simps; linarith)
  have ar: "v + 12 * k + 15 * d + 4 * p + 3 \<le> (v + 2 * p + 8 * (k + d) + 2) * 2"
    for v k d p :: nat by (simp add: algebra_simps; linarith)
  have C: "(n + 12 * K + 15 * sum_list (map wd_degree [0..<K]) + 4 * m + 3) *m ?K \<le> ttime ?p *m Kdown"
    unfolding Kdown_def costmult_assoc
    by (rule costmult_mono_left) (simp only: tdown_parts(2); rule ar)
  show ?thesis by (rule spec_weaken[OF L C])
qed

lemmas wdown_llvm = llvm_costed_refinement[OF wdown_impl.refine[to_hnr, unfolded APP_def PR_CONST_def], OF wdown_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wdown_llvm wdown_spec}) then ()
  else error "The down-row refinement depends on an oracle"
\<close>

end

subsection \<open>Reclaiming the down rows of the merge graph\<close>

text \<open>Extracting a row clears its ownership slot. The row's array is
  reclaimed by the growable-array free operation. Once all slots are clear,
  the builder's outer array can also be reclaimed.\<close>

definition darc_forget :: "(nat \<times> int) list \<Rightarrow> (unit, ecost) nrest" where
  "darc_forget x = SPECT (emb (\<lambda>r. r = ()) 0)"

lemma darc_forget_hfref: "(dfree_impl, darc_forget) \<in> (darc_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
proof -
  have F: "llvm_htriple (darc_assn TYPE('l) xs si) (dfree_impl si) (\<lambda>_. \<box>)" for xs si
    by (rule MK_FREED[OF dyn_free[OF is_init_darc]])
  have T: "llvm_htriple ($0 ** hn_ctxt (darc_assn TYPE('l)) xs si) (dfree_impl si)
      (\<lambda>r. (EXS x. \<up>(x = ()) ** unit_assn x r) ** hn_invalid (darc_assn TYPE('l)) xs si)" for xs si
  proof (rule htriple_pure_preI)
    assume "pure_part ($0 ** hn_ctxt (darc_assn TYPE('l)) xs si)"
    then have pb: "pure_part (darc_assn TYPE('l) xs si)" unfolding hn_ctxt_def using pure_part_split_conj by blast
    show ?thesis
      apply (rule htriple_ent_pre[OF _ htriple_ent_post[OF _ F[of xs si]]])
      subgoal unfolding hn_ctxt_def dollar_zero by (simp add: sep_algebra_simps)
      subgoal for r using pb unfolding invalid_assn_def hn_ctxt_def
        by (auto simp: entails_def sep_algebra_simps pure_def)
      done
  qed
  show ?thesis
    apply (rule hfrefI)
    apply (simp only: keep_drop_sels darc_forget_def)
    by (rule hnr_of_htriple[OF T, unfolded hn_ctxt_def])
qed

lemmas [sepref_fr_rules] = darc_forget_hfref

definition wdown_free_body :: "nat \<Rightarrow> wd_rows \<Rightarrow> (wd_rows, ecost) nrest" where
  "wdown_free_body i rows = doN {
     (row, rows) \<leftarrow> mop_oarray_extract rows i;
     darc_forget row;
     RETURN rows }"

definition wdown_free :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wd_rows \<Rightarrow> (nat, ecost) nrest" where
  "wdown_free TY n rows = doN {
    rows \<leftarrow> wfor TY 0 n wdown_free_body rows;
    mop_oarray_free rows;
    RETURN n }"

sepref_register "wdown_free TYPE('l::len2)"

sepref_def wdown_free_impl is "uncurry (PR_CONST (wdown_free TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wd_rows_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wdown_free_def wdown_free_body_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma darc_forget_ret: "darc_forget x = RETURNT ()"
  unfolding darc_forget_def RETURNT_def by (auto simp: emb'_def fun_eq_iff)

lemma wdown_free_body_spec:
  assumes i: "i < length rows" "rows ! i \<noteq> None"
  shows "wdown_free_body i rows \<le> SPECT (emb (\<lambda>r. r = rows[i := None]) (lift_acost mop_array_nth_cost))"
  unfolding wdown_free_body_def
  by (rule spec_bind[OF extract_spec[OF i], where C = 0, simplified])
     (simp add: darc_forget_ret ret_spec)

definition Kdown_free :: "(char list, nat) acost" where
  "Kdown_free = (mop_array_nth_cost + for_it_cost) + for_exit_cost"

lemma wfR2_Kdown_free: "wfR2 Kdown_free"
  unfolding Kdown_free_def for_it_cost_def for_exit_cost_def by simp

lemma wdown_free_spec:
  assumes n: "n = length rows" "n < max_snat LENGTH('l::len2)"
  shows "wdown_free TYPE('l) n (map Some rows) \<le> SPECT
      (emb (\<lambda>r. r = n) (lift_acost ((n + 1) *m Kdown_free)))"
proof -
  let ?xs = "map Some rows"
  let ?I = "\<lambda>i r. r = replicate i None @ drop i ?xs"
  let ?K = Kdown_free
  have W: "wfor TYPE('l) 0 n wdown_free_body ?xs \<le> SPECT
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
    show "wdown_free_body i r \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wdown_free_body_spec[OF a]]) (simp only: r E)
  qed
  have empty: "set (replicate n None @ drop n ?xs) \<subseteq> {None}" using n by (simp add: set_replicate_conv_if)
  have F: "wfor TYPE('l) 0 n wdown_free_body ?xs \<le> SPECT
    (emb (?I n) (lift_acost ((n + 1) *m ?K)))"
    using W by (simp add: sum_list_triv)
  show ?thesis unfolding wdown_free_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF F], hypsubst)
     apply (rule spec_bindK[OF oarray_free_K[OF empty]])
     apply (rule spec_retK[where n = 0], rule refl)
    by simp
qed

lemmas wdown_free_llvm = llvm_costed_refinement[OF wdown_free_impl.refine[to_hnr, unfolded APP_def PR_CONST_def],
  OF wdown_free_spec]

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms wdown_free_llvm wdown_free_spec}) then ()
  else error "The down-row reclamation depends on an oracle"
\<close>

subsection \<open>Building the initial Dial buckets\<close>

text \<open>As in the other Dial passes, each machine bucket is a growable array
  with its top at the end. We compare it to the counted bucket stack after
  reversing each bucket. Allocation and all pushes are one component:
  the allocation's positive charge pays for the loop exit even when there
  are no copies.\<close>

definition wdial_push0 :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> nat
    \<Rightarrow> nat list option list \<Rightarrow> (nat list option list, ecost) nrest" where
  "wdial_push0 TY key lo v bk = doN {
    kv \<leftarrow> mop_array_nth key v;
    ASSERT (0 \<le> kv - lo \<and> kv - lo \<in> sints LENGTH('l));
    d \<leftarrow> SPECc2 ''sub'' (-) kv lo;
    j \<leftarrow> Search_W.wnat d;
    (bk, _) \<leftarrow> wbpush TY j v bk;
    RETURN bk }"

definition wdial_init :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (nat list option list, ecost) nrest" where
  "wdial_init TY key lo nc nbu = doN {
    b \<leftarrow> wonew TY nbu;
    wfor TY 0 nc (wdial_push0 TY key lo) b }"

sepref_register "wdial_init TYPE('l::len2)" "wdial_push0 TYPE('l::len2)"

sepref_def wdial_push0_impl is "uncurry3 (PR_CONST (wdial_push0 TYPE('l::len2)))"
  :: "(array_assn (sint_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdial_push0_def wbpush_def
  by sepref

sepref_def wdial_init_impl is "uncurry3 (PR_CONST (wdial_init TYPE('l::len2)))"
  :: "(array_assn (sint_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdial_init_def wonew_def wonb_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kdial_init :: "(char list, nat) acost" where
  "Kdial_init = mop_array_nth_cost + (cost ''sub'' 1 + (blk_bp +
    ((blk_on + for_it_cost) + (for_it_cost + (for_exit_cost + cost'_narray_new 1)))))"

lemma Kdial_init_parts:
  "mop_array_nth_cost \<le> Kdial_init" "cost ''sub'' 1 \<le> Kdial_init" "blk_bp \<le> Kdial_init"
  "blk_on + for_it_cost \<le> Kdial_init" "for_it_cost \<le> Kdial_init" "for_exit_cost \<le> Kdial_init"
  "cost'_narray_new 1 \<le> Kdial_init"
  unfolding Kdial_init_def by kh_le+

lemma wfR2_Kdial_init: "wfR2 Kdial_init"
  unfolding Kdial_init_def blk_bp_def blk_on_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wdial_push0_spec:
  assumes v: "v < length key"
    and fit: "0 \<le> key ! v - lo \<and> key ! v - lo \<in> sints LENGTH('l::len2)"
    and j: "nat (key ! v - lo) < length bk"
    and cap: "2 * length (bk ! nat (key ! v - lo)) + 1 < max_snat LENGTH('l)"
  shows "wdial_push0 TYPE('l) key lo v (map Some bk) \<le> SPECT
    (emb (\<lambda>r. r = map Some (bk[nat (key ! v - lo) := bk ! nat (key ! v - lo) @ [v]]))
      (lift_acost (3 *m Kdial_init)))"
proof -
  let ?j = "nat (key ! v - lo)"
  let ?K = Kdial_init
  note K = Kdial_init_parts
  have B: "wbpush TYPE('l) ?j v (map Some bk) \<le> SPECT
    (emb (\<lambda>r. r = (map Some (bk[?j := bk ! ?j @ [v]]), ?j)) (lift_acost (1 *m ?K)))"
    by (rule spec_oneK[OF wbpush_spec[OF j] K(3)]) (use cap in simp)
  have Z: "Search_W.wnat x \<le> SPECT (emb (\<lambda>r. r = nat x) (lift_acost (0 *m ?K)))" for x
    unfolding Search_W.wnat_def by (rule spec_retK) simp
  show ?thesis unfolding wdial_push0_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF v K(1)]], hypsubst)
     apply (rule spec_assertK[OF fit])
     apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
     apply (rule spec_bindK[OF Z], hypsubst)
     apply (rule spec_bindK[OF B], hypsubst, simp only: prod.case)
     apply (rule spec_retK[where n = 0])
    by simp_all
qed

context dial
begin

lemma wdial_initial_simr:
  assumes nb: "nb < max_snat LENGTH('l::len2)" and K: "2 * K + 1 < max_snat LENGTH('l)"
  shows "simr (\<lambda>t b. t = map (Some \<circ> rev) b) (3 *m Kdial_init)
     (do { b0 \<leftarrow> step (nb + 1) (replicate nb []); bk_init 0 b0 })
     (wdial_init TYPE('l) key0 low K nb)"
proof -
  let ?J = Kdial_init
  let ?z = "replicate nb ([] :: nat list)"
  let ?p = "do { b0 \<leftarrow> step (nb + 1) ?z; bk_init 0 b0 }"
  let ?f = push0
  let ?xs = "\<lambda>i. fold ?f [0..<i] ?z"
  let ?I = "\<lambda>i bk. bk = map Some (?xs i)"
  note JC = Kdial_init_parts
  have lk: "K < max_snat LENGTH('l)" using K by simp
  have len: "length (fold ?f vs s) = length s" for vs s
    by (induction vs arbitrary: s) (simp_all add: push0_def)
  have caps: "length (?xs i ! j) \<le> i" if "j < nb" for i j
    using that
  proof (induction i)
    case 0 then show ?case by simp
  next
    case (Suc i)
    let ?b = "bucket_of (key0 ! i)"
    have l: "length (?xs i) = nb" by (simp add: len)
    have "(fold ?f [0..<Suc i] ?z) ! j =
       (if j = ?b then ?xs i ! j @ [i] else ?xs i ! j)"
      using Suc.prems l by (simp add: push0_def nth_list_update)
    then show ?case using Suc.IH[OF Suc.prems] by (cases "j = ?b") simp_all
  qed
  have it: "3 *m ?J + for_it_cost \<le> 4 *m ?J"
  proof -
    have "3 *m ?J + for_it_cost \<le> 3 *m ?J + 1 *m ?J"
      by (intro acost_add_mono_nat acost_le_refl) (use JC(5) in simp)
    also have "\<dots> = (3 + 1) *m ?J" by (rule costmult_add_left[symmetric])
    finally show ?thesis by simp
  qed
  have W: "wfor TYPE('l) 0 K (wdial_push0 TYPE('l) key0 low) (map Some ?z)
     \<le> SPECT (emb (?I K) (lift_acost ((sum_list (map (\<lambda>_ . 4) [0..<K]) + 1) *m ?J)))"
  proof (rule wfor_nrule[OF zero_le lk, where I = "?I" and C = "\<lambda>_. 3 *m ?J"])
    show "?I 0 (map Some ?z)" by simp
    show "wfR2 (3 *m ?J)" by (rule wfR2_costmult[OF wfR2_Kdial_init])
    show "3 *m ?J + for_it_cost \<le> 4 *m ?J" by (rule it)
    show "for_exit_cost \<le> ?J" by (rule JC(6))
  next
    fix i bk assume i: "0 \<le> i" "i < K" and R: "?I i bk"
    let ?j = "bucket_of (key0 ! i)"
    have il: "i < length key0" using i by (simp add: key0_len)
    have rg: "0 \<le> key0 ! i - low" "key0 ! i - low < int nb"
      using key0_rng[OF i(2)] by linarith+
    have ad: "0 \<le> key0 ! i - low \<and> key0 ! i - low \<in> sints LENGTH('l)"
    proof -
      have nbi: "int nb < int (max_snat LENGTH('l))" using nb by simp
      have "\<bar>key0 ! i - low\<bar> < int (max_snat LENGTH('l))" using rg nbi by (simp add: abs_less_iff; linarith)
      then show ?thesis using rg(1) wsints[where 'l='l] by auto
    qed
    have jb: "?j < nb" using rg by (simp add: bucket_of_def)
    have jl: "nat (key0 ! i - low) < length (?xs i)" using jb by (simp add: bucket_of_def len)
    have ft: "2 * length (?xs i ! nat (key0 ! i - low)) + 1 < max_snat LENGTH('l)"
      using caps[OF jb, of i] i K unfolding bucket_of_def by linarith
    show "wdial_push0 TYPE('l) key0 low i bk
        \<le> SPECT (emb (?I (Suc i)) (lift_acost (3 *m ?J)))"
      unfolding R
      by (rule spec_postK[OF wdial_push0_spec[OF il ad jl ft]]) (simp add: push0_def bucket_of_def)
  qed
  have A: "wonew TYPE('l) nb \<le> SPECT (emb (\<lambda>r. r = map Some ?z) (lift_acost ((2 * nb + 2) *m ?J)))"
    by (rule wonew_spec[OF nb JC(4,6,7)])
  have Tval: "tval ?p = buckets0_st" by (simp add: bk_init_eq buckets0_st_def)
  have R: "map (Some \<circ> rev) (tval ?p) = map Some (?xs K)"
    unfolding Tval map_map[symmetric] buckets0_st_rev buckets0_alt by (rule refl)
  have T: "ttime ?p = nb + 1 + 3 * K" by (simp add: bk_init_eq)
  have V: "wdial_init TYPE('l) key0 low K nb \<le>
       SPECT (emb (\<lambda>r. r = map (Some \<circ> rev) (tval ?p)) (lift_acost ((2 * nb + 4 * K + 3) *m ?J)))"
    unfolding wdial_init_def R
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst, rule W)
    by (simp add: sum_list_triv; linarith)
  show ?thesis
    unfolding simr_def
    apply (rule spec_weaken[OF V])
    unfolding T costmult_assoc
    apply (rule costmult_mono_left)
    by (simp add: algebra_simps; linarith)
qed

lemma wdial_initial_buckets0:
  assumes "nb < max_snat LENGTH('l::len2)" "2 * K + 1 < max_snat LENGTH('l)"
  shows "wdial_init TYPE('l) key0 low K nb \<le> SPECT
    (emb (\<lambda>r. r = map Some buckets0) (lift_acost ((nb + 1 + 3 * K) *m (3 *m Kdial_init))))"
proof -
  let ?p = "do { b0 \<leftarrow> step (nb + 1) (replicate nb []); bk_init 0 b0 }"
  have Tval: "tval ?p = buckets0_st" by (simp add: bk_init_eq buckets0_st_def)
  have R: "map (Some \<circ> rev) (tval ?p) = map Some buckets0"
    unfolding Tval map_map[symmetric] buckets0_st_rev by (rule refl)
  have T: "ttime ?p = nb + 1 + 3 * K" by (simp add: bk_init_eq)
  show ?thesis using wdial_initial_simr[OF assms] unfolding simr_def R T .
qed

end

subsection \<open>Width bounds for a Dial round\<close>

context dial
begin

lemma rinv_after_live_pop:
  assumes I: "dinv (key, bk, i)" and i: "i < nb"
    and ne: "bk ! i \<noteq> []" and eq: "key ! last (bk ! i) = low + int i"
  shows "rinv i (last (bk ! i)) [] (key, bk[i := butlast (bk ! i)])"
proof -
  have I': "length key = K" "length bk = nb" "\<forall>j<nb. \<forall>v \<in> set (bk ! j). v < K"
    "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v"
    "\<forall>v<K. processed key bk i v \<longrightarrow> relaxed key v"
    "\<forall>v<K. \<not> processed key bk i v \<longrightarrow> v \<in> set (bk ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
    "\<forall>j<nb. \<forall>v \<in> set (bk ! j). key ! v \<le> low + int j" "\<forall>j<nb. distinct (bk ! j)"
    using I unfolding dinv_def by auto
  define u where "u = last (bk ! i)"
  define bk1 where "bk1 = bk[i := butlast (bk ! i)]"
  define lev where "lev = low + int i"
  have uin: "u \<in> set (bk ! i)" using ne by (simp add: u_def)
  have uK: "u < K" using I'(3) i uin by auto
  have ul: "key ! u \<le> lev" using I'(7) i uin by (auto simp: lev_def)
  have b1i: "bk1 ! i = butlast (bk ! i)" using i I'(2) by (simp add: bk1_def)
  have b1j: "bk1 ! j = bk ! j" if "j \<noteq> i" for j using that by (simp add: bk1_def)
  have unot: "u \<notin> set (bk1 ! i)" using last_notin_butlast[OF _ ne] I'(8) i by (simp add: b1i u_def)
  have keep: "v \<in> set (bk1 ! i) \<longleftrightarrow> v \<in> set (bk ! i)" if "v \<noteq> u" for v
    using butlast_mem[of "bk ! i" v] in_set_butlastD[of v "bk ! i"] I'(8) i that by (auto simp: b1i u_def)
  have b1: "length bk1 = nb" "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). v < K" "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). key ! v \<le> low + int j"
    "\<forall>j<nb. distinct (bk1 ! j)"
    using I'(2,3,7,8) i by (auto simp: bk1_def nth_list_update dest: in_set_butlastD intro: distinct_butlast)
  have pr: "processed key bk1 i v \<longleftrightarrow> processed key bk i v" if "v \<noteq> u" for v
    using keep[OF that] by (simp add: processed_def)
  have unp: "\<not> processed key bk1 i v \<Longrightarrow> v \<in> set (bk1 ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
    if "v < K" "v \<noteq> u" for v
  proof -
    assume np: "\<not> processed key bk1 i v"
    then have m: "v \<in> set (bk ! bucket_of (key ! v))" "i \<le> bucket_of (key ! v)" using pr[OF that(2)] I'(6) that(1) by blast+
    show ?thesis
    proof (cases "bucket_of (key ! v) = i")
      case True then show ?thesis using m keep[OF that(2)] by simp
    next
      case False then show ?thesis using m b1j by simp
    qed
  qed
  have live: "key ! u = lev" using eq unfolding u_def lev_def .
  have R0: "rinv i u [] (key, bk1)"
    unfolding rinv_def prod.case
  proof (intro conjI)
    show "length key = K" "length bk1 = nb" "i < nb" using I'(1) b1(1) i by simp_all
    show "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). v < K" by (rule b1(2))
    show "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v" by (rule I'(4))
    show "u < K" "key ! u = low + int i" "u \<notin> set (bk1 ! i)" using uK live unot by (simp_all add: lev_def)
    show "\<forall>v<K. v \<noteq> u \<longrightarrow> processed key bk1 i v \<longrightarrow> relaxed key v" using I'(5) pr by blast
    show "\<forall>v<K. \<not> processed key bk1 i v \<longrightarrow> v \<in> set (bk1 ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
    proof (intro allI impI)
      fix v assume v: "v < K" "\<not> processed key bk1 i v"
      have "v \<noteq> u" using v(2) live unot by (auto simp: processed_def lev_def)
      then show "v \<in> set (bk1 ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)" using unp v by blast
    qed
    show "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). key ! v \<le> low + int j" by (rule b1(3))
    show "\<forall>j<nb. distinct (bk1 ! j)" by (rule b1(4))
  qed simp_all

  show ?thesis using R0 by (simp only: u_def bk1_def)
qed

lemma rinv_heads_after_live_pop:
  assumes I: "dinv (stk (key, bk, i))" and i: "i < nb"
    and ne: "bk ! i \<noteq> []" and eq: "key ! hd (bk ! i) = low + int i"
  shows "rinv i (hd (bk ! i)) [] (key, map rev (bk[i := tl (bk ! i)]))"
proof -
  have I': "dinv (key, map rev bk, i)" using I by (simp add: stk_def)
  have j: "i < length bk" using I' i by (simp add: dinv_def)
  have at: "map rev bk ! i = rev (bk ! i)" using j by simp
  have top: "last (map rev bk ! i) = hd (bk ! i)" unfolding at using ne by (simp add: last_rev)
  have pop: "(map rev bk)[i := butlast (map rev bk ! i)] = map rev (bk[i := tl (bk ! i)])"
    unfolding at by (simp add: map_update butlast_rev)
  have "map rev bk ! i \<noteq> []" using ne at by simp
  then show ?thesis using rinv_after_live_pop[OF I' i] eq
    unfolding top pop by blast
qed

lemma rinv_forward_prefix:
  fixes j u :: nat and prefix :: "(nat \<times> int) list" and res :: "int list \<times> nat list list"
  assumes I: "dinv (stk (key, bk, i))" and i: "i < nb"
    and ne: "bk ! i \<noteq> []" and eq: "key ! hd (bk ! i) = low + int i"
  defines "u \<equiv> hd (bk ! i)" and "prefix \<equiv> take j (down ! u)"
    and "res \<equiv> fold (relax_st (low + int i)) prefix (key, bk[i := tl (bk ! i)])"
  shows "rinv i u prefix (fst res, map rev (snd res))"
proof -
  have R0: "rinv i u [] (key, map rev (bk[i := tl (bk ! i)]))"
    unfolding u_def by (rule rinv_heads_after_live_pop[OF I i ne eq])
  have sub: "set prefix \<subseteq> set (down ! u)" unfolding prefix_def by (rule set_take_subset)
  have R: "rinv i u prefix
    (fold (relax_arc (low + int i)) prefix (key, map rev (bk[i := tl (bk ! i)])))"
    using fold_relax_rinv[OF R0 sub] by simp
  then show ?thesis using fold_relax_st[of "low + int i" prefix key "bk[i := tl (bk ! i)]"]
    unfolding res_def by (simp add: case_prod_beta)
qed

lemma rinv_bucket_length:
  fixes prefix :: "(nat \<times> int) list"
  assumes I: "rinv i u prefix (ky, map rev bs)" and j: "j < length bs"
  shows "length (bs ! j) \<le> K"
proof -
  have b: "length bs = nb" "\<forall>x<nb. \<forall>v \<in> set (bs ! x). v < K" "\<forall>x<nb. distinct (bs ! x)"
    using I unfolding rinv_def prod.case by auto
  have d: "distinct (bs ! j)" and sub: "set (bs ! j) \<subseteq> {..<K}" using b j by auto
  have "card (set (bs ! j)) \<le> card {..<K}" by (rule card_mono[OF finite_lessThan sub])
  then show ?thesis by (simp add: distinct_card[OF d])
qed


text \<open>Every physical bucket is short because the Dial invariant keeps each
bucket distinct, even though a copy can have obsolete entries in other
buckets. This bound applies to prefixes of a row as well as whole rounds.\<close>

lemma dial_prefix_bounds:
  fixes prefix :: "(nat \<times> int) list"
  assumes I: "rinv i u prefix (key, map rev bk)" and a: "(v, l) \<in> set (down ! u)"
    and B: "nat \<bar>low\<bar> + nb \<le> B" "mag down \<le> B"
  shows "v < length key"
    "\<bar>low + int i + l\<bar> \<le> int (2 * B)"
    "low + int i + l < key ! v \<Longrightarrow> 0 \<le> low + int i + l - low"
    "low + int i + l < key ! v \<Longrightarrow> nat (low + int i + l - low) < length bk"
    "low + int i + l < key ! v \<Longrightarrow> length (bk ! nat (low + int i + l - low)) \<le> K"
proof -
  have I': "length key = K" "length bk = nb" "i < nb" "u < K"
      "\<forall>w<K. key ! w \<le> key0 ! w" using I unfolding rinv_def prod.case by auto
  have vl: "v < K" "0 \<le> l" using arcs_ok[OF I'(4) a] by auto
  show "v < length key" using vl I'(1) by simp
  have al: "mag (v,l) \<le> B"
    by (rule le_trans[OF mag_list_elem[OF a] mag_nth_le[OF B(2)]]) (simp add: down_len I'(4))
  have lB: "l \<le> int B" using al by (simp only: mag_prod_def max.bounded_iff snd_conv mag_int_le)
  have m: "\<bar>low\<bar> + int nb \<le> int B" using of_nat_mono[OF B(1), where 'a=int] by simp
  show "\<bar>low + int i + l\<bar> \<le> int (2 * B)"
    using m I'(3) vl(2) lB by (simp add: abs_le_iff; linarith)
  show "low + int i + l < key ! v \<Longrightarrow> 0 \<le> low + int i + l - low" using vl by simp
  have lb: "low \<le> low + int i + l" using vl by simp
  have kU: "key ! v < low + int nb" using I'(5) vl(1) key0_rng[OF vl(1)] by fastforce
  assume less: "low + int i + l < key ! v"
  have j: "nat (low + int i + l - low) < length bk"
    using bucket_of_lt[OF lb less_trans[OF less kU]] unfolding bucket_of_def I'(2) .
  then show "nat (low + int i + l - low) < length bk" .
  show "length (bk ! nat (low + int i + l - low)) \<le> K" by (rule rinv_bucket_length[OF I j])
qed

lemma dial_round_coordinates:
  assumes I: "dinv (stk (key, bk, i))" and i: "i < nb"
    and B: "nat \<bar>low\<bar> + nb \<le> B"
  shows "i < length bk" "Suc i \<le> B" "\<bar>low + int i\<bar> \<le> int B"
    "bk ! i \<noteq> [] \<Longrightarrow> hd (bk ! i) < K"
    "length key = K"
proof -
  have D: "length key = K" "length bk = nb"
    "\<forall>j<nb. \<forall>v \<in> set ((map rev bk) ! j). v < K"
    using I unfolding stk_def dinv_def by auto
  show "i < length bk" using D(2) i by simp
  show "Suc i \<le> B" using B i by linarith
  have H: "\<bar>low\<bar> + int nb \<le> int B" using of_nat_mono[OF B, where 'a=int] by simp
  show "\<bar>low + int i\<bar> \<le> int B" using H i by (simp add: abs_le_iff; linarith)
  show "length key = K" by (rule D(1))
  assume ne: "bk ! i \<noteq> []"
  have "hd (bk ! i) \<in> set ((map rev bk) ! i)" using D(2) i ne by (simp add: hd_in_set)
  then show "hd (bk ! i) < K" using D(3) i by blast
qed

lemma dial_while_invariant:
  "dinv (stk (key0, buckets0_st, 0))"
  using dinit by (simp add: stk_def buckets0_st_rev)

lemma dial_while_terminates:
  "while_option (\<lambda>(key,bk,i). i < nb) (\<lambda>s. tval (dbody s)) (key0, buckets0_st, 0) \<noteq> None"
proof -
  let ?b = "\<lambda>(key,bk,i). i < nb"
  let ?P = "\<lambda>s. dinv (stk s)"
  let ?f = "\<lambda>s. tval (dbody s)"
  have step: "\<And>s. ?P s \<Longrightarrow> ?b s \<Longrightarrow> ?P (?f s)"
    using dstep_st_ok unfolding dbody_val by blast
  have wf: "wf {(q,p). (?P p \<and> ?b p) \<and> q = ?f p}"
    apply (rule wf_subset[OF wf_measure[of "\<lambda>s. dmeasure (stk s)"]])
    using dstep_st_ok unfolding dbody_val by auto
  show ?thesis using wf_while_option_Some[OF wf, of "(key0,buckets0_st,0)"]
    dial_while_invariant step by blast
qed

end

subsection \<open>One round of the Dial closure\<close>

text \<open>After a bucket take, an empty slot advances the cursor. A present
  entry whose key has changed is discarded. Only a live entry borrows a
  down row, runs the relaxation pass, and restores the row to its slot.\<close>

type_synonym wdial_full =
  "int list \<times> nat list option list \<times> nat \<times> (nat \<times> int) list option list"

abbreviation wdial_full_assn :: "'l::len2 itself \<Rightarrow> wdial_full \<Rightarrow> _ \<Rightarrow> assn" where
  "wdial_full_assn TY \<equiv> array_assn (sint_assn' TY) \<times>\<^sub>a bk_assn TY \<times>\<^sub>a snat_assn' TY
    \<times>\<^sub>a eoarray_assn (darc_assn TY)"

definition wdial_step :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> wdial_full \<Rightarrow> (wdial_full, ecost) nrest" where
  "wdial_step TY low x = (case x of (key, bk, i, down) \<Rightarrow> doN {
     (bk, got, u) \<leftarrow> wdial_take TY i bk;
     MIf got
       (doN {
         si \<leftarrow> Trial_W.wint i;
         ASSERT (low + si \<in> sints LENGTH('l));
         lev \<leftarrow> SPECc2 ''add'' (+) low si;
         ku \<leftarrow> mop_array_nth key u;
         live \<leftarrow> SPECc2 ''icmp_eq'' (=) lev ku;
         MIf live
           (doN {
              (row, down) \<leftarrow> mop_oarray_extract down u;
              (key, bk) \<leftarrow> wdial_row TY low lev row (key, bk);
              down \<leftarrow> mop_oarray_upd down u row;
              RETURN (key, bk, i, down) })
           (RETURN (key, bk, i, down)) })
       (doN {
         ASSERT (i + 1 < max_snat LENGTH('l));
         i \<leftarrow> SPECc2 ''add'' (+) i 1;
         RETURN (key, bk, i, down) }) })"

sepref_register "wdial_step TYPE('l::len2)"

sepref_def wdial_step_impl is "uncurry (PR_CONST (wdial_step TYPE('l::len2)))"
  :: "(sint_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wdial_full_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wdial_full_assn TYPE('l)"
  unfolding PR_CONST_def wdial_step_def
  apply (annot_snat_const "TYPE('l)")
  by sepref


definition Kround :: "(char list, nat) acost" where
  "Kround = Ktake + ((Krrow + for_it_cost) + (for_exit_cost + (cost ''add'' 1 +
    (cost ''if'' 1 + (cost ''icmp_eq'' 1 + (mop_array_nth_cost + mop_array_upd_cost))))))"

lemma Kround_parts:
  "Ktake \<le> Kround" "Krrow + for_it_cost \<le> Kround" "for_exit_cost \<le> Kround"
  "cost ''add'' 1 \<le> Kround" "cost ''if'' 1 \<le> Kround" "cost ''icmp_eq'' 1 \<le> Kround"
  "mop_array_nth_cost \<le> Kround" "mop_array_upd_cost \<le> Kround"
  unfolding Kround_def by kh_le+

context dial
begin

definition wdial_state_encode :: "dial_state \<Rightarrow> wdial_full" where
  "wdial_state_encode s = (case s of (key, bk, i) \<Rightarrow> (key, map (Some \<circ> rev) bk, i, map Some down))"

definition wdial_step_fit :: "'l::len2 itself \<Rightarrow> dial_state \<Rightarrow> bool" where
  "wdial_step_fit TY s \<longleftrightarrow> (case s of (key, bk, i) \<Rightarrow>
     i < length bk \<and> (if bk ! i = [] then i + 1 < max_snat LENGTH('l)
     else let u = hd (bk ! i); lev = low + int i; tail = bk[i := tl (bk ! i)] in
       u < length key \<and> lev \<in> sints LENGTH('l) \<and>
       (key ! u = lev \<longrightarrow> u < length down \<and> length (down ! u) < max_snat LENGTH('l) \<and>
         (\<forall>j<length (down ! u).
             wdial_relax_fit TY lev (down ! u ! j) (fold (relax_st lev) (take j (down ! u)) (key, tail))))))"

lemma wdial_body_count:
  "ttime (dbody (key, bk, i)) =
    (if bk ! i \<noteq> [] \<and> key ! hd (bk ! i) = low + int i
       then 8 + 8 * length (down ! hd (bk ! i)) else 8)"
  by (cases "bk ! i = []")
     (simp_all add: dbody_def tfoldl_parts split: if_splits)

lemma wdial_body_value:
  "tval (dbody (key,bk,i)) =
    (if bk ! i = [] then (key,bk,Suc i) else
       let u = hd (bk ! i); lev = low + int i; tail = bk[i := tl (bk ! i)] in
       if key ! u = lev then
         (case fold (relax_st lev) (down ! u) (key,tail) of (ys,bs) \<Rightarrow> (ys,bs,i))
       else (key,tail,i))"
  unfolding dbody_val dstep_st_def
  by (simp add: Let_def split: if_splits)


lemma wdial_row_Kround:
  assumes n: "length row < max_snat LENGTH('l::len2)"
    and fit: "\<And>i. i < length row \<Longrightarrow>
       wdial_relax_fit TYPE('l) lev (row ! i) (fold (relax_st lev) (take i row) s)"
  shows "wdial_row TYPE('l) low lev row (wdial_encode s) \<le> SPECT
    (emb (\<lambda>r. r = wdial_encode (fold (relax_st lev) row s))
      (lift_acost ((length row + 1) *m Kround)))"
proof -
  have a: "Krrow + for_it_cost \<le> 1 *m Kround" "for_exit_cost \<le> 1 *m Kround"
    using Kround_parts(2,3) by (simp_all add: costmult_one)
  have b: "length row *m (Krrow + for_it_cost) + for_exit_cost \<le> (length row + 1) *m Kround"
    using linear_cost[OF a, of "length row"] by simp
  show ?thesis by (rule spec_weaken[OF wdial_row_spec[OF n fit] b])
qed

definition wdial_active_count :: "dial_state \<Rightarrow> nat" where
  "wdial_active_count s = (case s of (key, bk, i) \<Rightarrow>
     if bk ! i \<noteq> [] \<and> key ! hd (bk ! i) = low + int i then length (down ! hd (bk ! i)) else 0)"

lemma wdial_budget:
  "14 + wdial_active_count s \<le> 2 * ttime (dbody s)"
proof -
  obtain key bk i where s: "s = (key, bk, i)" by (cases s) auto
  show ?thesis unfolding s wdial_active_count_def prod.case wdial_body_count
    apply (cases "bk ! i \<noteq> [] \<and> key ! hd (bk ! i) = low + int i")
     apply (simp_all only: if_True if_False)
    by (simp_all add: algebra_simps)
qed


lemma wdial_step_empty:
  assumes i: "i < length bk" and e: "bk ! i = []"
    and f: "i + 1 < max_snat LENGTH('l::len2)"
  shows "wdial_step TYPE('l) low (wdial_state_encode (key, bk, i)) \<le>
    SPECT (emb (\<lambda>x. x = wdial_state_encode (tval (dbody (key, bk, i)))) (lift_acost (8 *m Kround)))"
proof -
  let ?b = "map (Some \<circ> rev) bk"
  let ?d = "map Some down"
  let ?Y = "\<lambda>x. x = (key, ?b, Suc i, ?d)"
  note T = spec_weaken[OF wdial_take_stack[OF i] costmult_mono_right[OF Kround_parts(1)]]
  have T': "wdial_take TYPE('l) i ?b \<le> SPECT (emb (\<lambda>x. x = (?b, False, 0)) (lift_acost (6 *m Kround)))"
    using T e by simp
  have E: "doN {
      ASSERT (i + 1 < max_snat LENGTH('l));
      n \<leftarrow> SPECc2 ''add'' (+) i 1;
      RETURN (key, ?b, n, ?d) } \<le> SPECT (emb ?Y (lift_acost ((1 + 0) *m Kround)))"
    apply (rule spec_assertK[OF f])
    apply (rule spec_bindK[OF specc2_K[OF Kround_parts(4)]], hypsubst)
    by (rule spec_retK[where n = 0]) simp
  have M: "MIf False q (doN {
      ASSERT (i + 1 < max_snat LENGTH('l));
      n \<leftarrow> SPECc2 ''add'' (+) i 1;
      RETURN (key, ?b, n, ?d) }) \<le> SPECT (emb ?Y (lift_acost (((1 + 0) + 1) *m Kround)))" for q
    by (rule mif_K[OF _ _ Kround_parts(5)]) (use E in simp_all)
  have B: "wdial_state_encode (tval (dbody (key, bk, i))) = (key, ?b, Suc i, ?d)"
    using e by (simp add: wdial_body_value wdial_state_encode_def)
  have A: "wdial_state_encode (key, bk, i) = (key, ?b, i, ?d)"
    by (simp add: wdial_state_encode_def)
  show ?thesis unfolding A B wdial_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF T'], hypsubst)
     apply (simp only: prod.case)
     apply (rule M)
    by simp
qed

lemma wdial_step_nonempty:
  assumes fit: "wdial_step_fit TYPE('l::len2) (key, bk, i)" and ne: "bk ! i \<noteq> []"
  shows "wdial_step TYPE('l) low (wdial_state_encode (key, bk, i)) \<le>
    SPECT (emb (\<lambda>x. x = wdial_state_encode (tval (dbody (key, bk, i))))
      (lift_acost ((14 + wdial_active_count (key, bk, i)) *m Kround)))"
proof -
  let ?u = "hd (bk ! i)"
  let ?lev = "low + int i"
  let ?tail = "bk[i := tl (bk ! i)]"
  let ?bs = "map (Some \<circ> rev) ?tail"
  let ?ds = "map Some down"
  let ?as = "down ! ?u"
  let ?live = "key ! ?u = ?lev"
  let ?Y = "\<lambda>x. x = wdial_state_encode (tval (dbody (key,bk,i)))"
  let ?n = "if ?live then length ?as else 0"
  have F: "i < length bk" "?u < length key" "?lev \<in> sints LENGTH('l)"
    "?live \<Longrightarrow> ?u < length down" "?live \<Longrightarrow> length ?as < max_snat LENGTH('l)"
    using fit ne unfolding wdial_step_fit_def by (simp_all add: Let_def)
  have rf: "\<And>j. ?live \<Longrightarrow> j < length ?as \<Longrightarrow>
    wdial_relax_fit TYPE('l) ?lev (?as ! j) (fold (relax_st ?lev) (take j ?as) (key, ?tail))"
    using fit ne unfolding wdial_step_fit_def by (auto simp: Let_def)
  note Tp = spec_weaken[OF wdial_take_stack[OF F(1)] costmult_mono_right[OF Kround_parts(1)]]
  have T: "wdial_take TYPE('l) i (map (Some \<circ> rev) bk) \<le>
    SPECT (emb (\<lambda>x. x = (?bs, True, ?u)) (lift_acost (6 *m Kround)))"
    using Tp ne by simp
  have LI: "(?lev = key ! ?u) = ?live" by auto
  let ?ds' = "?ds[?u := None]"
  let ?L = "doN { (row, ds) \<leftarrow> mop_oarray_extract ?ds ?u;
      (ks, bs) \<leftarrow> wdial_row TYPE('l) low ?lev row (key, ?bs);
      ds \<leftarrow> mop_oarray_upd ds ?u row;
      RETURN (ks, bs, i, ds) }"
  have live: "?live \<Longrightarrow> ?L \<le> SPECT (emb ?Y (lift_acost ((3 + ?n) *m Kround)))"
  proof -
    assume a: ?live
    have u: "?u < length ?ds" using F(4)[OF a] by simp
    have some: "?ds ! ?u = Some ?as" using u by simp
    have none: "?u < length ?ds'" "?ds' ! ?u = None" using u by simp_all
    have upd: "?ds'[?u := Some ?as] = ?ds" by (rule some_back[OF F(4)[OF a]])
    have X: "mop_oarray_extract ?ds ?u \<le>
       SPECT (emb (\<lambda>x. x = (?as, ?ds')) (lift_acost (1 *m Kround)))"
      using extract_K[OF u _ Kround_parts(7)] some by simp
    have R: "wdial_row TYPE('l) low ?lev ?as (key, ?bs) \<le>
       SPECT (emb (\<lambda>r. r = wdial_encode (fold (relax_st ?lev) ?as (key, ?tail)))
        (lift_acost ((length ?as + 1) *m Kround)))"
      using wdial_row_Kround[where s = "(key, ?tail)", OF F(5)[OF a] rf[OF a]]
      by (simp only: wdial_encode_def fst_conv snd_conv)
    obtain ks bs where frac: "fold (relax_st ?lev) ?as (key, ?tail) = (ks, bs)" by (cases "fold (relax_st ?lev) ?as (key, ?tail)")
    have R': "wdial_row TYPE('l) low ?lev ?as (key, ?bs) \<le>
      SPECT (emb (\<lambda>r. r = (ks, map (Some \<circ> rev) bs)) (lift_acost ((length ?as + 1) *m Kround)))"
      using R by (simp only: frac wdial_encode_def fst_conv snd_conv)
    have Y: "?Y (ks, map (Some \<circ> rev) bs, i, ?ds)"
      using a ne frac by (simp add: wdial_body_value wdial_state_encode_def Let_def)
    show "?L \<le> SPECT (emb ?Y (lift_acost ((3 + ?n) *m Kround)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF X], hypsubst, simp only: prod.case)
       apply (rule spec_bindK[OF R'], hypsubst, simp only: prod.case)
       apply (rule spec_bindK[OF upd_K[OF none Kround_parts(8)]], hypsubst)
       apply (rule spec_retK[where n=0])
      using upd Y a by simp_all
  qed
  have stale: "\<not> ?live \<Longrightarrow> RETURN (key, ?bs, i, ?ds) \<le>
    SPECT (emb ?Y (lift_acost ((3 + ?n) *m Kround)))"
    by (rule spec_retK) (simp add: ne wdial_body_value wdial_state_encode_def Let_def)
  have live_if: "MIf (?lev = key ! ?u) ?L (RETURN (key, ?bs, i, ?ds)) \<le>
    SPECT (emb ?Y (lift_acost (((3 + ?n) + 1) *m Kround)))"
    unfolding LI by (rule mif_K[OF live stale Kround_parts(5)])
  have V: "Trial_W.wint i \<le> SPECT (emb (\<lambda>x. x = int i) (lift_acost (0 *m Kround)))"
    unfolding Trial_W.wint_def by (rule spec_retK) simp
  have A: "mop_array_nth key ?u \<le> SPECT (emb (\<lambda>x. x = key ! ?u) (lift_acost (1 *m Kround)))"
    by (rule nth_K[OF F(2) Kround_parts(7)])
  let ?branch = "doN { si \<leftarrow> Trial_W.wint i;
      ASSERT (low + si \<in> sints LENGTH('l));
      lev \<leftarrow> SPECc2 ''add'' (+) low si;
      ku \<leftarrow> mop_array_nth key ?u;
      live \<leftarrow> SPECc2 ''icmp_eq'' (=) lev ku;
      MIf live
        (doN { (row, down) \<leftarrow> mop_oarray_extract ?ds ?u;
           (key, bk) \<leftarrow> wdial_row TYPE('l) low lev row (key, ?bs);
           down \<leftarrow> mop_oarray_upd down ?u row;
           RETURN (key, bk, i, down) })
        (RETURN (key, ?bs, i, ?ds)) }"
  have G: "?branch \<le> SPECT (emb ?Y (lift_acost ((7 + ?n) *m Kround)))"
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF V], hypsubst)
     apply (rule spec_assertK[OF F(3)])
     apply (rule spec_bindK[OF specc2_K[OF Kround_parts(4)]], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF Kround_parts(6)]], hypsubst)
     apply (rule live_if)
    by simp
  have H: "MIf True ?branch q \<le> SPECT (emb ?Y (lift_acost (((7 + ?n) + 1) *m Kround)))" for q
    by (rule mif_K[OF _ _ Kround_parts(5)]) (use G in simp_all)
  have S: "wdial_state_encode (key, bk, i) = (key, map (Some \<circ> rev) bk, i, ?ds)"
    by (simp add: wdial_state_encode_def)
  show ?thesis unfolding S wdial_step_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF T], hypsubst, simp only: prod.case)
     apply (rule H)
    using ne by (simp add: wdial_active_count_def)
qed

lemma wdial_step_spec:
  assumes "wdial_step_fit TYPE('l::len2) s"
  shows "simr (\<lambda>x z. x = wdial_state_encode z) (2 *m Kround) (dbody s)
    (wdial_step TYPE('l) low (wdial_state_encode s))"
proof -
  obtain key bk i where E: "s = (key,bk,i)" by (cases s) auto
  have W: "wdial_step TYPE('l) low (wdial_state_encode s) \<le>
    SPECT (emb (\<lambda>x. x = wdial_state_encode (tval (dbody s)))
      (lift_acost ((14 + wdial_active_count s) *m Kround)))"
  proof (cases "bk ! i = []")
    case True
    then have F: "i < length bk" "i + 1 < max_snat LENGTH('l)"
      using assms unfolding E wdial_step_fit_def by simp_all
    show ?thesis unfolding E
      by (rule spec_moreK[OF wdial_step_empty[OF F(1) True F(2)]]) simp
  next
    case False then show ?thesis unfolding E by (rule wdial_step_nonempty[OF assms[unfolded E]])
  qed
  show ?thesis unfolding simr_def costmult_assoc
    apply (rule spec_moreK[OF W])
    using wdial_budget[of s] by (simp only: mult.commute)
qed

lemma wdial_step_width:
  assumes I: "dinv (stk s)" and g: "(case s of (key,bk,i) \<Rightarrow> i < nb)"
    and B: "nat \<bar>low\<bar> + nb \<le> B" "K \<le> B" "mag down \<le> B"
      "\<And>u. u < K \<Longrightarrow> length (down ! u) \<le> B"
    and W: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "wdial_step_fit TYPE('l) s"
proof -
  obtain key bk i where E: "s = (key,bk,i)" by (cases s) auto
  have il: "i < nb" using g unfolding E by simp
  have C: "i < length bk" "Suc i \<le> B" "\<bar>low + int i\<bar> \<le> int B"
    "bk ! i \<noteq> [] \<Longrightarrow> hd (bk ! i) < K" "length key = K"
    using dial_round_coordinates[OF I[unfolded E] il B(1)] by simp_all
  have BW: "B < max_snat LENGTH('l)" using W by linarith
  have BW2: "int (2 * B) < int (max_snat LENGTH('l))" using W by simp
  have IW: "i + 1 < max_snat LENGTH('l)" using C(2) BW by linarith
  have LW: "low + int i \<in> sints LENGTH('l)"
    by (rule wsints) (use C(3) BW in simp)
  show ?thesis unfolding E wdial_step_fit_def prod.case
    apply (rule conjI, rule C(1))
  proof (split if_split; intro conjI impI)
    show "bk ! i = [] \<Longrightarrow> i + 1 < max_snat LENGTH('l)" using IW .
  next
    assume ne: "bk ! i \<noteq> []"
    let ?u = "hd (bk ! i)"
    let ?lev = "low + int i"
    let ?bs = "bk[i := tl (bk ! i)]"
    have u: "?u < K" by (rule C(4)[OF ne])
    have u' : "?u < length key" "?u < length down" using u C(5) down_len by simp_all
    have dl: "length (down ! ?u) < max_snat LENGTH('l)" by (rule le_less_trans[OF B(4)[OF u] BW])
    have row: "wdial_relax_fit TYPE('l) ?lev (down ! ?u ! j)
        (fold (relax_st ?lev) (take j (down ! ?u)) (key, ?bs))"
      if live: "key ! ?u = ?lev" and j: "j < length (down ! ?u)" for j
    proof -
      let ?p = "take j (down ! ?u)"
      let ?res = "fold (relax_st ?lev) ?p (key, ?bs)"
      obtain ky bs where R: "?res = (ky,bs)" by (cases ?res)
      obtain v l where a: "down ! ?u ! j = (v,l)" by (cases "down ! ?u ! j")
      have ar: "(v,l) \<in> set (down ! ?u)" using nth_mem[OF j] by (simp only: a)
      have RI: "rinv i ?u ?p (ky, map rev bs)"
        using rinv_forward_prefix[OF I[unfolded E] il ne live, of j] by (simp only: R fst_conv snd_conv)
      note P = dial_prefix_bounds[OF RI ar B(1,3)]
      have sw: "?lev + l \<in> sints LENGTH('l)" by (rule wsints[OF le_less_trans[OF P(2) BW2]])
      have diff: "?lev + l - low \<in> sints LENGTH('l)" if less: "?lev + l < ky ! v"
      proof -
        have lb: "0 \<le> ?lev + l - low" by (rule P(3)[OF less])
        have n: "length bs = nb" using RI unfolding rinv_def by simp
        have d: "nat (?lev + l - low) < length bs" by (rule P(4)[OF less])
        have "length bs \<le> B" using n B(1) by simp
        then have bw: "nat (?lev + l - low) < max_snat LENGTH('l)" using d BW by linarith
        show ?thesis
        proof (rule wsints)
          show "\<bar>?lev + l - low\<bar> < int (max_snat LENGTH('l))"
            using of_nat_mono[OF less_imp_le[OF bw], where 'a=int] bw lb by simp
        qed
      qed
      have bl: "length (bs ! nat (?lev + l - low)) + length (bs ! nat (?lev + l - low)) + 1
         < max_snat LENGTH('l)" if "?lev + l < ky ! v"
        using P(5)[OF that] B(2) W by linarith
      show ?thesis unfolding a R wdial_relax_fit_def prod.case bucket_of_def
        using P(1,3,4) sw diff bl by blast
    qed
    show "let u = ?u; lev = ?lev; tail = ?bs in
      u < length key \<and> lev \<in> sints LENGTH('l) \<and>
      (key ! u = lev \<longrightarrow> u < length down \<and> length (down ! u) < max_snat LENGTH('l) \<and>
      (\<forall>j<length (down ! u). wdial_relax_fit TYPE('l) lev (down ! u ! j)
        (fold (relax_st lev) (take j (down ! u)) (key,tail))))"
      using u' LW dl row by (auto simp: Let_def)
  qed
qed

end

subsection \<open>The complete Dial pass\<close>

definition wdial_guard :: "nat \<Rightarrow> wdial_full \<Rightarrow> (bool, ecost) nrest" where
  "wdial_guard nb x = (case x of (key,bk,i,down) \<Rightarrow> SPECc2 ''icmp_slt'' (<) i nb)"

definition wdial_loop :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> wdial_full \<Rightarrow> (wdial_full, ecost) nrest" where
  "wdial_loop TY low nb x = monadic_WHILEIT (\<lambda>_. True) (wdial_guard nb) (wdial_step TY low) x"

definition wdial_dispose_body :: "nat \<Rightarrow> nat list option list \<times> nat
    \<Rightarrow> (nat list option list \<times> nat, ecost) nrest" where
  "wdial_dispose_body i x = (case x of (bs,dummy) \<Rightarrow> doN {
     (b,bs) \<leftarrow> mop_oarray_extract bs i;
     vforget b;
     RETURN (bs,dummy) })"

definition wdial_dispose :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (unit, ecost) nrest" where
  "wdial_dispose TY nb bs = doN {
     (bs, dummy) \<leftarrow> wfor TY 0 nb wdial_dispose_body (bs,0);
     mop_oarray_free bs }"

definition wdial_run :: "'l::len2 itself \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list
    \<Rightarrow> (nat \<times> int) list option list \<Rightarrow> (int list \<times> (nat \<times> int) list option list, ecost) nrest" where
  "wdial_run TY low nc nb key down = doN {
     bk \<leftarrow> wdial_init TY key low nc nb;
     (key,bk,i,down) \<leftarrow> wdial_loop TY low nb (key,bk,0,down);
     wdial_dispose TY nb bk;
     RETURN (key,down) }"

sepref_register wdial_guard wdial_dispose_body
sepref_register "wdial_loop TYPE('l::len2)" "wdial_dispose TYPE('l::len2)" "wdial_run TYPE('l::len2)"

sepref_def wdial_guard_impl is "uncurry wdial_guard"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wdial_full_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wdial_guard_def by sepref

sepref_def wdial_loop_impl is "uncurry2 (PR_CONST (wdial_loop TYPE('l::len2)))"
  :: "(sint_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wdial_full_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wdial_full_assn TYPE('l)"
  unfolding PR_CONST_def wdial_loop_def by sepref

sepref_def wdial_dispose_body_impl is "uncurry wdial_dispose_body"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (bk_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding wdial_dispose_body_def by sepref

sepref_def wdial_dispose_impl is "uncurry (PR_CONST (wdial_dispose TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
  unfolding PR_CONST_def wdial_dispose_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wdial_run_impl is "uncurry4 (PR_CONST (wdial_run TYPE('l::len2)))"
  :: "(sint_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>d *\<^sub>a (eoarray_assn (darc_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a array_assn (sint_assn' TYPE('l)) \<times>\<^sub>a eoarray_assn (darc_assn TYPE('l))"
  unfolding PR_CONST_def wdial_run_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kdispose :: "(char list, nat) acost" where
  "Kdispose = (mop_array_nth_cost + for_it_cost) + for_exit_cost"

lemma wfR2_Kdispose: "wfR2 Kdispose"
  unfolding Kdispose_def for_it_cost_def for_exit_cost_def by simp

lemma wdial_dispose_spec:
  assumes nb: "nb < max_snat LENGTH('l::len2)" "nb = length bs"
  shows "wdial_dispose TYPE('l) nb (map Some bs)
    \<le> SPECT (emb (\<lambda>_. True) (lift_acost ((nb + 1) *m Kdispose)))"
proof -
  let ?b = "map Some bs"
  let ?I = "\<lambda>i x. x = (replicate i None @ drop i ?b, 0::nat)"
  have C: "mop_array_nth_cost + for_it_cost \<le> Kdispose" "for_exit_cost \<le> Kdispose"
    unfolding Kdispose_def by kh_le+
  have W: "wfor TYPE('l) 0 nb wdial_dispose_body (?b,0) \<le>
    SPECT (emb (?I nb) (lift_acost ((sum_list (map (\<lambda>_. 1::nat) [0..<nb]) + 1) *m Kdispose)))"
  proof (rule wfor_nrule[OF zero_le nb(1), where I = ?I and C = "\<lambda>_. mop_array_nth_cost"])
    show "?I 0 (?b,0)" by simp
    show "wfR2 mop_array_nth_cost" by simp
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m Kdispose" by (simp add: C(1) costmult_one)
    show "for_exit_cost \<le> Kdispose" by (rule C(2))
  next
    fix i x assume i: "0 \<le> i" "i < nb" and x: "?I i x"
    let ?bi = "replicate i None @ drop i ?b"
    have j: "i < length ?b" using i nb by simp
    note D = rnone_step[OF j]
    have IL: "i < length ?bi" using D j by simp
    have N: "?bi ! i \<noteq> None" using D(1) j by simp
    have X: "mop_oarray_extract ?bi i \<le>
      SPECT (emb (\<lambda>r. r = (the (?bi ! i), ?bi[i := None])) (lift_acost (1 *m mop_array_nth_cost)))"
      by (rule extract_K[OF IL N acost_le_refl])
    have S: "wdial_dispose_body i x \<le> SPECT (emb (?I (Suc i)) (lift_acost ((1 + (0 + 0)) *m mop_array_nth_cost)))"
      unfolding wdial_dispose_body_def x prod.case
      apply (rule spec_bindK[OF X], hypsubst, simp only: prod.case)
      apply (rule spec_bindK[OF vforget_K])
      apply (rule spec_retK[where n = 0])
      by (simp only: D(3))
    show "wdial_dispose_body i x \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_nth_cost))"
      using S by (simp add: costmult_one)
  qed
  have W': "wfor TYPE('l) 0 nb wdial_dispose_body (?b,0) \<le>
    SPECT (emb (?I nb) (lift_acost ((nb + 1) *m Kdispose)))"
    using W by (simp add: sum_list_triv)
  show ?thesis unfolding wdial_dispose_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF W'], hypsubst, simp only: prod.case)
     apply (rule spec_postK[OF oarray_free_K])
    using nb by (auto simp: set_replicate)
qed

definition Kdial_loop :: "(char list, nat) acost" where
  "Kdial_loop = 2 *m Kround + (cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1)"

lemma wfR2_Kdial_loop: "wfR2 Kdial_loop"
  unfolding Kdial_loop_def Kround_def Ktake_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_Krrow wfR2_costmult)

definition Kdial :: "(char list, nat) acost" where
  "Kdial = Kdial_loop + (3 *m Kdial_init + Kdispose)"

context dial
begin

definition wdial_decode :: "wdial_full \<Rightarrow> dial_state" where
  "wdial_decode x = (case x of (key,bk,i,down) \<Rightarrow> (key, map (rev \<circ> the) bk, i))"

lemma wdial_codec [simp]: "wdial_decode (wdial_state_encode s) = s"
  by (cases s) (simp add: wdial_decode_def wdial_state_encode_def map_map comp_def)

lemma wdial_loop_spec:
  assumes B: "nat \<bar>low\<bar> + nb \<le> B" "K \<le> B" "mag down \<le> B"
    "\<And>u. u < K \<Longrightarrow> length (down ! u) \<le> B"
    and W: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>x s. x = wdial_state_encode s \<and> dinv (stk s)) Kdial_loop
     (twhile 1 (\<lambda>(key,bs,i). i < nb) dbody (key0,buckets0_st,0))
     (wdial_loop TYPE('l) low nb (wdial_state_encode (key0,buckets0_st,0)))"
proof -
  let ?I = "\<lambda>x. x = wdial_state_encode (wdial_decode x) \<and> dinv (stk (wdial_decode x))"
  let ?b = "\<lambda>(key,bs,i). i < nb"
  let ?s = "(key0,buckets0_st,0)"
  have G: "wdial_guard nb x \<le> SPECT [?b (wdial_decode x) \<mapsto> lift_acost (cost ''icmp_slt'' 1)]" for x
    by (cases x) (simp add: wdial_guard_def wdial_decode_def SPECc2_def lift_acost_cost one_enat_def)
  have P: "simr (\<lambda>x s. s = wdial_decode x \<and> ?I x) Kdial_loop
      (twhile 1 ?b dbody (wdial_decode (wdial_state_encode ?s)))
      (wdial_loop TYPE('l) low nb (wdial_state_encode ?s))"
    unfolding wdial_loop_def
  proof (rule twhile_simr[where Cc = "cost ''icmp_slt'' 1"])
    show "while_option ?b (\<lambda>s. tval (dbody s)) (wdial_decode (wdial_state_encode ?s)) \<noteq> None"
      using dial_while_terminates by simp
    show "?I (wdial_state_encode ?s)" using dial_while_invariant by simp
    show "wfR2 Kdial_loop" by (rule wfR2_Kdial_loop)
    show "wdial_guard nb t \<le> SPECT [?b (wdial_decode t) \<mapsto> lift_acost (cost ''icmp_slt'' 1)]" if "?I t" for t
      by (rule G)
  next
    fix t assume I: "?I t" and b: "?b (wdial_decode t)"
    let ?s = "wdial_decode t"
    have t: "t = wdial_state_encode ?s" and dinv: "dinv (stk ?s)" using I by blast+
    have fits: "wdial_step_fit TYPE('l) ?s" by (rule wdial_step_width[OF dinv b B W])
    have step: "simr (\<lambda>x s. x = wdial_state_encode s) (2 *m Kround) (dbody ?s) (wdial_step TYPE('l) low t)"
      by (subst t, rule wdial_step_spec[OF fits])
    have J: "dinv (stk (tval (dbody ?s)))" using dstep_st_ok[OF dinv b] by (simp add: dbody_val)
    show "simr (\<lambda>x s. s = wdial_decode x \<and> ?I x) Kdial_loop (dbody ?s) (wdial_step TYPE('l) low t)"
      apply (rule simr_rel[OF simr_mono[OF step]])
       apply (unfold Kdial_loop_def, kh_le)
      using J by simp
  next
    show "cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> 1 *m Kdial_loop"
      unfolding Kdial_loop_def costmult_one by (simp add: add.assoc; kh_le)
  qed
  show ?thesis
    apply (rule simr_rel[OF P[unfolded wdial_codec]])
    by auto
qed

lemma wdial_run_spec:
  assumes B: "nat \<bar>low\<bar> + nb \<le> B" "K \<le> B" "mag down \<le> B"
    "\<And>u. u < K \<Longrightarrow> length (down ! u) \<le> B"
    and W: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>x s. x = (fst s, map Some down) \<and> dinv (stk s)) (2 *m Kdial)
     dial_ram (wdial_run TYPE('l) low K nb key0 (map Some down))"
proof (rule simrI)
  let ?b = "\<lambda>(key,bs,i). i < nb"
  let ?t = "twhile 1 ?b dbody (key0,buckets0_st,0)"
  let ?a = "nb + 3 * K + 1"
  let ?m = "ttime ?t"
  let ?I = "\<lambda>x. x = (fst (tval dial_ram), map Some down) \<and> dinv (stk (tval dial_ram))"
  have nb: "nb < max_snat LENGTH('l)" using B(1) W by linarith
  have k: "2 * K + 1 < max_snat LENGTH('l)" using B(2) W by linarith
  have val: "tval dial_ram = tval ?t" by (simp add: dial_ram_def)
  have i0: "wdial_state_encode (key0,buckets0_st,0) = (key0,map Some buckets0,0,map Some down)"
    by (simp only: wdial_state_encode_def prod.case map_map[symmetric] buckets0_st_rev)
  have c: "3 *m Kdial_init \<le> Kdial" "Kdial_loop \<le> Kdial" "Kdispose \<le> Kdial"
    unfolding Kdial_def by kh_le+
  have A: "wdial_init TYPE('l) key0 low K nb \<le>
    SPECT (emb (\<lambda>x. x = map Some buckets0) (lift_acost (?a *m Kdial)))"
    using spec_weaken[OF wdial_initial_buckets0[OF nb k] costmult_mono_right[OF c(1)]]
    by (simp add: add_ac)
  have L: "wdial_loop TYPE('l) low nb (key0,map Some buckets0,0,map Some down) \<le>
    SPECT (emb (\<lambda>x. x = wdial_state_encode (tval ?t) \<and> dinv (stk (tval ?t)))
      (lift_acost (?m *m Kdial)))"
    using simr_mono[OF wdial_loop_spec[OF B W] c(2)] unfolding simr_def i0 .
  obtain ys bs i where e: "tval ?t = (ys,bs,i)" by (cases "tval ?t") auto
  have R: "doN { wdial_dispose TYPE('l) nb (map (Some \<circ> rev) bs); RETURN (ys,map Some down) }
      \<le> SPECT (emb ?I (lift_acost (((nb + 1) + 0) *m Kdial)))" if inv: "dinv (stk (ys,bs,i))"
  proof -
    have len: "nb = length (map rev bs)" using inv unfolding stk_def dinv_def by simp
    have S: "wdial_dispose TYPE('l) nb (map (Some \<circ> rev) bs) \<le>
      SPECT (emb (\<lambda>_. True) (lift_acost ((nb + 1) *m Kdial)))"
      using spec_weaken[OF wdial_dispose_spec[OF nb len] costmult_mono_right[OF c(3)]] unfolding map_map .
    show ?thesis
      apply (rule spec_bindK[OF S], rule spec_retK[where n=0])
      using inv unfolding val e by simp
  qed
  show "wdial_run TYPE('l) low K nb key0 (map Some down) \<le>
    SPECT (emb ?I (lift_acost ((?a + (?m + ((nb + 1) + 0))) *m Kdial)))"
    unfolding wdial_run_def
    apply (rule spec_bindK[OF A], hypsubst)
    apply (rule spec_bindK[OF L], elim conjE, hypsubst)
    unfolding e wdial_state_encode_def prod.case
    by (rule R)
  show "(?a + (?m + ((nb + 1) + 0))) *m Kdial \<le> ttime dial_ram *m (2 *m Kdial)"
    unfolding costmult_assoc dial_ram_def
    by (rule costmult_mono_left) (simp; linarith)
qed

end

subsection \<open>Signed label passes of the merge\<close>

text \<open>These passes keep the labels in signed-word arrays. Taking a minimum
  changes the destination array in place. The sweep keeps its source labels
  separate from the destination, so a newly lowered label is never used as
  an input to the same sweep.\<close>

abbreviation "mlab_assn TY \<equiv> array_assn (sint_assn' TY)"
abbreviation "mnat_assn TY \<equiv> array_assn (snat_assn' TY)"
type_synonym 'l medges = "('l word \<times> 'l word \<times> 'l word) ptr \<times> 'l word \<times> 'l word"

abbreviation medge_assn :: "'l::len2 itself \<Rightarrow> (nat \<times> nat \<times> int) list \<Rightarrow> 'l medges \<Rightarrow> assn" where
  "medge_assn TY \<equiv> dyn_assn (snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a sint_assn' TY)"

lemma is_init_medge[sepref_gen_algo_rules]:
  "GEN_ALGO (0::nat, 0::nat, 0::int)
    (is_init (snat_assn' TYPE('l::len2) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l)))"
  using is_init_prod[OF is_init_snat[where 'a='l] is_init_prod[OF is_init_snat[where 'a='l] is_init_sint[where 'a='l]]]
  by simp

lemma is_init_medge_rel[sepref_gen_algo_rules]:
  "GEN_ALGO (0::nat, 0::nat, 0::int)
    (is_init (pure ((snat_rel :: ('l::len2 word \<times> nat) set) \<times>\<^sub>r
                  (snat_rel :: ('l word \<times> nat) set) \<times>\<^sub>r (sint_rel :: ('l word \<times> int) set))))"
  using is_init_pure_prod[OF is_init_snat[where 'a='l]
    is_init_pure_prod[OF is_init_snat[where 'a='l] is_init_sint[where 'a='l]]]
  by simp

lemmas [sepref_fr_rules] = dnth_hfref[OF is_init_medge] dlen_hfref[OF is_init_medge]

definition wmmin_upd :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int list, ecost) nrest" where
  "wmmin_upd TY r u a b = doN {
    ASSERT (a + b \<in> sints LENGTH('l));
    x \<leftarrow> SPECc2 ''add'' (+) a b;
    old \<leftarrow> mop_array_nth r u;
    better \<leftarrow> SPECc2 ''icmp_slt'' (<) x old;
    v \<leftarrow> MIf better (RETURN x) (RETURN old);
    mop_array_upd r u v }"

definition wmcmin_body :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "wmcmin_body TY og ofs key i r = doN {
    u \<leftarrow> mop_array_nth og i;
    a \<leftarrow> mop_array_nth key i;
    b \<leftarrow> mop_array_nth ofs i;
    wmmin_upd TY r u a b }"

definition wmcmin :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "wmcmin TY og ofs key nc r = wfor TY 0 nc (wmcmin_body TY og ofs key) r"

definition wmsweep_body :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> (nat \<times> nat \<times> int) list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "wmsweep_body TY l0 es i nx = doN {
    (u, v, w) \<leftarrow> mop_dnth es i;
    a \<leftarrow> mop_array_nth l0 u;
    wmmin_upd TY nx v a w }"

definition wmsweep :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> (nat \<times> nat \<times> int) list \<Rightarrow> int list \<Rightarrow> (int list, ecost) nrest" where
  "wmsweep TY l0 es nx = doN {
    ne \<leftarrow> mop_dlen es;
    wfor TY 0 ne (wmsweep_body TY l0 es) nx }"

definition wmbl_body :: "int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (bool, ecost) nrest" where
  "wmbl_body l fl i bad = doN {
    x \<leftarrow> mop_array_nth l i;
    lt \<leftarrow> SPECc2 ''icmp_slt'' (<) x fl;
    SPECc2 ''or'' (\<or>) bad lt }"

definition wmbelow :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "wmbelow TY l fl n = wfor TY 0 n (wmbl_body l fl) False"

definition wmeq_body :: "int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (bool, ecost) nrest" where
  "wmeq_body xs ys i eq = doN {
    x \<leftarrow> mop_array_nth xs i;
    y \<leftarrow> mop_array_nth ys i;
    same \<leftarrow> SPECc2 ''icmp_eq'' (=) x y;
    SPECc2 ''and'' (\<and>) eq same }"

definition wmequal :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "wmequal TY xs ys nx ny = doN {
    same \<leftarrow> SPECc2 ''icmp_eq'' (=) nx ny;
    MIf same (wfor TY 0 ny (wmeq_body xs ys) True) (RETURN False) }"

sepref_register "wmmin_upd TYPE('l::len2)" "wmcmin_body TYPE('l::len2)" "wmcmin TYPE('l::len2)" 
  "wmsweep_body TYPE('l::len2)" "wmsweep TYPE('l::len2)" wmbl_body "wmbelow TYPE('l::len2)"
  wmeq_body "wmequal TYPE('l::len2)"

sepref_def wmmin_upd_impl is "uncurry3 (PR_CONST (wmmin_upd TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l::len2))\<^sup>d *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wmmin_upd_def
  by sepref

sepref_def wmcmin_body_impl is "uncurry4 (PR_CONST (wmcmin_body TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wmcmin_body_def
  by sepref

sepref_def wmcmin_impl is "uncurry4 (PR_CONST (wmcmin TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wmcmin_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmsweep_body_impl is "uncurry3 (PR_CONST (wmsweep_body TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l::len2))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wmsweep_body_def
  by sepref

sepref_def wmsweep_impl is "uncurry2 (PR_CONST (wmsweep TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l::len2))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k
    *\<^sub>a (mlab_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a mlab_assn TYPE('l)"
  unfolding PR_CONST_def wmsweep_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmbl_body_impl is "uncurry3 wmbl_body"
  :: "(mlab_assn TYPE('l::len2))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wmbl_body_def
  by sepref

sepref_def wmbelow_impl is "uncurry2 (PR_CONST (wmbelow TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l::len2))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wmbelow_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmeq_body_impl is "uncurry3 wmeq_body"
  :: "(mlab_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wmeq_body_def
  by sepref

sepref_def wmequal_impl is "uncurry3 (PR_CONST (wmequal TYPE('l::len2)))"
  :: "(mlab_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wmequal_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>The minimum passes and their cost\<close>

definition blk_mmin :: "(char list, nat) acost" where
  "blk_mmin = cost ''add'' 1 + mop_array_nth_cost + cost ''icmp_slt'' 1 + cost ''if'' 1 + mop_array_upd_cost"

definition blk_mcmin :: "(char list, nat) acost" where
  "blk_mcmin = mop_array_nth_cost + (mop_array_nth_cost + (mop_array_nth_cost + blk_mmin))"

definition blk_msweep :: "(char list, nat) acost" where
  "blk_msweep = mop_array_nth_cost + (mop_array_nth_cost + blk_mmin)"

lemma wfR2_blk_mcmin: "wfR2 blk_mcmin"
  unfolding blk_mcmin_def blk_mmin_def by simp

lemma wfR2_blk_msweep: "wfR2 blk_msweep"
  unfolding blk_msweep_def blk_mmin_def by simp

lemma wmmin_upd_spec:
  assumes u: "u < length r" and fit: "a + b \<in> sints LENGTH('l::len2)"
  shows "wmmin_upd TYPE('l) r u a b \<le> SPECT
    (emb (\<lambda>y. y = r[u := min (r ! u) (a + b)]) (lift_acost blk_mmin))"
  unfolding wmmin_upd_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto simp: min_def; fail),
    (unfold blk_mmin_def lift_acost_propagate lift_acost_cost)?, sc_solve,
    (simp add: sym_cost_simps lift_acost_zero)?) | (use u fit in simp; fail))+
  done

lemma merge_anth_spec:
  "i < length xs \<Longrightarrow> mop_array_nth xs i \<le> SPECT (emb (\<lambda>r. r = xs ! i) (lift_acost mop_array_nth_cost))"
  unfolding mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp_all add: emb'_def)

lemma wmcmin_body_spec:
  assumes i: "i < length og" "i < length key" "i < length ofs"
    and u: "og ! i < length r" and fit: "key ! i + ofs ! i \<in> sints LENGTH('l::len2)"
  shows "wmcmin_body TYPE('l) og ofs key i r \<le> SPECT
    (emb (\<lambda>y. y = r[og ! i := min (r ! (og ! i)) (key ! i + ofs ! i)]) (lift_acost blk_mcmin))"
  unfolding wmcmin_body_def blk_mcmin_def
  apply (rule spec_bind[OF merge_anth_spec[OF i(1)]])
  apply (rule spec_bind[OF merge_anth_spec[OF i(2)]])
  apply (rule spec_bind[OF merge_anth_spec[OF i(3)]])
  by (simp add: wmmin_upd_spec[OF u fit])

lemma wmsweep_body_spec:
  assumes i: "i < length es" and e: "es ! i = (u, v, w)"
    and u: "u < length l0" and v: "v < length nx" and fit: "l0 ! u + w \<in> sints LENGTH('l::len2)"
  shows "wmsweep_body TYPE('l) l0 es i nx \<le> SPECT
    (emb (\<lambda>y. y = nx[v := min (nx ! v) (l0 ! u + w)]) (lift_acost blk_msweep))"
  unfolding wmsweep_body_def blk_msweep_def
  apply (rule spec_bind[OF Radix_W.dnth_spec[OF i]])
  apply (simp only: e)
  apply hypsubst
  apply (simp only: prod.case)
  apply (rule spec_bind[OF merge_anth_spec[OF u]])
  by (simp add: wmmin_upd_spec[OF v fit])

lemma wmcmin_simr:
  assumes len: "nc = length og" "nc < max_snat LENGTH('l::len2)"
    "nc \<le> length key" "nc \<le> length ofs"
  and orig: "\<And>i. i < nc \<Longrightarrow> og ! i < length r"
  and fit: "\<And>i. i < nc \<Longrightarrow> key ! i + ofs ! i \<in> sints LENGTH('l)"
  and budget: "blk_mcmin + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (tcmin og ofs key 0 r) (wmcmin TYPE('l) og ofs key nc r)"
proof -
  let ?xs = "[0..<length og]"
  let ?f = "\<lambda>i r. r[og ! i := min (r ! (og ! i)) (key ! i + ofs ! i)]"
  have fl: "length (fold ?f us t) = length t" for us t
    by (induction us arbitrary: t) simp_all
  have S: "simr (\<lambda>t s. t = s \<and> True) K (tfoldl 4 ?f ?xs r)
      (wfor TYPE('l) 0 (length ?xs) (wmcmin_body TYPE('l) og ofs key) r)"
  proof (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True"])
    show "length ?xs < max_snat LENGTH('l)" using len by simp
    show "r = r" "True" by simp_all
    show "wfR2 blk_mcmin" by (rule wfR2_blk_mcmin)
    show "blk_mcmin + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K" by (rule budget)+
  next
    fix i t assume i: "i < length ?xs" and t: "t = fold ?f (take i ?xs) r"
    have inc: "i < nc" using i len by simp
    have il: "i < length og" "i < length key" "i < length ofs" using inc len by auto
    have u: "og ! i < length t" using orig[OF inc] t fl by simp
    show "wmcmin_body TYPE('l) og ofs key i t \<le>
      SPECT (emb (\<lambda>t'. t' = ?f (?xs ! i) (fold ?f (take i ?xs) r) \<and> True) (lift_acost blk_mcmin))"
      using wmcmin_body_spec[OF il u fit[OF inc]] t i by simp
  qed
  show ?thesis unfolding tcmin_fold wmcmin_def len(1) using simr_rel[OF S, of "(=)"] by simp
qed

lemma wmsweep_simr:
  assumes len: "length es < max_snat LENGTH('l::len2)"
    and vs: "\<And>u v w. (u, v, w) \<in> set es \<Longrightarrow> u < length l0 \<and> v < length nx"
    and fit: "\<And>u v w. (u, v, w) \<in> set es \<Longrightarrow> l0 ! u + w \<in> sints LENGTH('l)"
    and budget: "blk_msweep + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (tfoldl 4 (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l0 ! u + w)]) es nx)
     (wmsweep TYPE('l) l0 es nx)"
proof -
  let ?f = "\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l0 ! u + w)]"
  have fl: "length (fold ?f xs t) = length t" for xs t
    by (induction xs arbitrary: t) (auto split: prod.splits)
  have S: "simr (\<lambda>t s. t = s \<and> True) K (tfoldl 4 ?f es nx)
      (wfor TYPE('l) 0 (length es) (wmsweep_body TYPE('l) l0 es) nx)"
  proof (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True"])
    show "length es < max_snat LENGTH('l)" by (rule len)
    show "nx = nx" "True" by simp_all
    show "wfR2 blk_msweep" by (rule wfR2_blk_msweep)
    show "blk_msweep + for_it_cost \<le> 4 *m K" "for_exit_cost \<le> 1 *m K" by (rule budget)+
  next
    fix i t assume i: "i < length es" and t: "t = fold ?f (take i es) nx"
    obtain u v w where e: "es ! i = (u, v, w)" by (cases "es ! i") auto
    have m: "(u, v, w) \<in> set es" using nth_mem[OF i] e by simp
    have u: "u < length l0" and v: "v < length t" using vs[OF m] t fl by simp_all
    show "wmsweep_body TYPE('l) l0 es i t \<le>
      SPECT (emb (\<lambda>t'. t' = ?f (es ! i) (fold ?f (take i es) nx) \<and> True) (lift_acost blk_msweep))"
      using wmsweep_body_spec[OF i e u v fit[OF m]] t e by simp
  qed
  show ?thesis unfolding wmsweep_def mop_dlen_bind using simr_rel[OF S, of "(=)"] by simp
qed

subsection \<open>Scanning the round's labels\<close>

definition blk_mbelow :: "(char list, nat) acost" where
  "blk_mbelow = mop_array_nth_cost + cost ''icmp_slt'' 1 + cost ''or'' 1"

definition blk_meq :: "(char list, nat) acost" where
  "blk_meq = mop_array_nth_cost + mop_array_nth_cost + cost ''icmp_eq'' 1 + cost ''and'' 1"

definition blk_meq_test :: "(char list, nat) acost" where
  "blk_meq_test = cost ''icmp_eq'' 1 + cost ''if'' 1"

lemma wmbl_body_spec:
  assumes i: "i < length l"
  shows "wmbl_body l fl i bad \<le> SPECT
    (emb (\<lambda>b. b = (bad \<or> l ! i < fl)) (lift_acost blk_mbelow))"
  unfolding wmbl_body_def mop_array_nth_def mop_list_get_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_mbelow_def lift_acost_propagate lift_acost_cost)?, sc_solve,
    (simp add: sym_cost_simps lift_acost_zero)?) | (use i in simp; fail))+
  done

lemma wmbelow_simr:
  assumes len: "n \<le> length l" "n < max_snat LENGTH('l::len2)"
    and budget: "blk_mbelow + for_it_cost \<le> 2 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (texr 2 (\<lambda>i. l ! i < fl) 0 n) (wmbelow TYPE('l) l fl n)"
proof -
  let ?xs = "[0..<n]"
  let ?P = "\<lambda>i. l ! i < fl"
  let ?f = "\<lambda>i a. a \<or> ?P i"
  have E: "simr (=) K (texr 2 ?P 0 n) (wmbelow TYPE('l) l fl n)
      \<longleftrightarrow> simr (=) K (tfoldl 2 ?f ?xs False) (wmbelow TYPE('l) l fl n)"
    by (rule simr_cong[OF texr_as_fold])
  have T: "simr (\<lambda>t s. t = s \<and> True) K (tfoldl 2 ?f ?xs False)
      (wfor TYPE('l) 0 (length ?xs) (wmbl_body l fl) False)"
  proof (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True"])
    show "length ?xs < max_snat LENGTH('l)" using len by simp
    show "False = False" "True" by simp_all
    show "wfR2 blk_mbelow" unfolding blk_mbelow_def by simp
    show "blk_mbelow + for_it_cost \<le> 2 *m K" "for_exit_cost \<le> 1 *m K" by (rule budget)+
  next
    fix i t assume i: "i < length ?xs" and t: "t = fold ?f (take i ?xs) False"
    have il: "i < length l" using i len by simp
    show "wmbl_body l fl i t \<le>
      SPECT (emb (\<lambda>t'. t' = ?f (?xs ! i) (fold ?f (take i ?xs) False) \<and> True) (lift_acost blk_mbelow))"
      using wmbl_body_spec[OF il] t i by simp
  qed
  show ?thesis
    apply (subst E)
    unfolding wmbelow_def using simr_rel[OF T, of "(=)"] by simp
qed

lemma wmeq_body_spec:
  assumes i: "i < length xs" "i < length ys"
  shows "wmeq_body xs ys i eq \<le> SPECT
    (emb (\<lambda>b. b = (eq \<and> xs ! i = ys ! i)) (lift_acost blk_meq))"
  unfolding wmeq_body_def mop_array_nth_def mop_list_get_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_meq_def lift_acost_propagate lift_acost_cost)?, sc_solve,
    (simp add: sym_cost_simps lift_acost_zero)?) | (use i in simp; fail))+
  done

lemma fold_and_scan: "fold (\<lambda>i a. a \<and> P i) xs b = (b \<and> (\<forall>i\<in>set xs. P i))"
  by (induction xs arbitrary: b) auto

lemma wmeq_loop_simr:
  assumes len: "length xs = length ys" "length ys < max_snat LENGTH('l::len2)"
    and budget: "blk_meq + for_it_cost \<le> 2 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (leq_t xs ys) (wfor TYPE('l) 0 (length ys) (wmeq_body xs ys) True)"
proof -
  let ?is = "[0..<length ys]"
  let ?f = "\<lambda>i a. a \<and> xs ! i = ys ! i"
  have eq: "(\<forall>i\<in>set ?is. xs ! i = ys ! i) = (xs = ys)"
  proof
    assume a: "\<forall>i\<in>set ?is. xs ! i = ys ! i"
    show "xs = ys"
    proof (rule nth_equalityI[OF len(1)])
      fix i assume "i < length xs"
      then show "xs ! i = ys ! i" using a len(1) by simp
    qed
  qed simp
  have F: "fold ?f ?is True = (xs = ys)" unfolding fold_and_scan eq by simp
  have E: "simr (=) K (leq_t xs ys) (wfor TYPE('l) 0 (length ys) (wmeq_body xs ys) True)
    \<longleftrightarrow> simr (=) K (tfoldl 2 ?f ?is True) (wfor TYPE('l) 0 (length ys) (wmeq_body xs ys) True)"
  proof (rule simr_cong)
    show "tval (leq_t xs ys) = tval (tfoldl 2 ?f ?is True)"
      by (simp only: leq_t_eq tick_simps tfoldl_parts F)
    show "ttime (leq_t xs ys) = ttime (tfoldl 2 ?f ?is True)"
      by (simp add: tfoldl_parts)
  qed
  have T: "simr (\<lambda>t s. t = s \<and> True) K (tfoldl 2 ?f ?is True)
      (wfor TYPE('l) 0 (length ?is) (wmeq_body xs ys) True)"
  proof (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True"])
    show "length ?is < max_snat LENGTH('l)" using len by simp
    show "True = True" "True" by simp_all
    show "wfR2 blk_meq" unfolding blk_meq_def by simp
    show "blk_meq + for_it_cost \<le> 2 *m K" "for_exit_cost \<le> 1 *m K" by (rule budget)+
  next
    fix i t assume i: "i < length ?is" and t: "t = fold ?f (take i ?is) True"
    have il: "i < length xs" "i < length ys" using i len by simp_all
    show "wmeq_body xs ys i t \<le>
      SPECT (emb (\<lambda>t'. t' = ?f (?is ! i) (fold ?f (take i ?is) True) \<and> True) (lift_acost blk_meq))"
      using wmeq_body_spec[OF il] t i by simp
  qed
  show ?thesis unfolding E using simr_rel[OF T, of "(=)"] by simp
qed

lemma wmequal_simr:
  assumes len: "nx = length xs" "ny = length ys" "ny < max_snat LENGTH('l::len2)"
    and budget: "blk_meq + for_it_cost \<le> 2 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) (blk_meq_test + K) (leq_t xs ys) (wmequal TYPE('l) xs ys nx ny)"
proof (rule simrI)
  let ?C = "(2 * length ys + 1) *m K"
  let ?Q = "\<lambda>b. b = (xs = ys)"
  let ?a = "wfor TYPE('l) 0 ny (wmeq_body xs ys) True"
  let ?b = "RETURNT False :: (bool, ecost) nrest"
  have C: "SPECT (emb ?Q (lift_acost ?C)) = SPECT (emb (\<lambda>b. b = tval (leq_t xs ys)) (lift_acost ?C))"
    by simp
  have A: "(if nx = ny then ?a else ?b) \<le> SPECT (emb ?Q (lift_acost ?C))"
  proof (cases "nx = ny")
    case True
    have e: "length xs = length ys" using True len by simp
    show ?thesis using wmeq_loop_simr[OF e len(3)[unfolded len(2)] budget] unfolding simr_def len(2)
      using True len(2) by simp
  next
    case False
    then have ne: "xs \<noteq> ys" using len by auto
    have "0 \<le> ?C" by (cases K) (simp add: less_eq_acost_def zero_acost_def)
    then have "?b \<le> SPECT (emb ?Q (lift_acost ?C))"
      using spec_weaken[OF ret_spec[of False], of ?C] ne by simp
    then show ?thesis using False by simp
  qed
  have B: "MIf (nx = ny) ?a ?b \<le> SPECT (emb ?Q (lift_acost (cost ''if'' 1 + ?C)))"
    unfolding MIf_def lift_acost_propagate lift_acost_cost consume_emb[symmetric] one_enat_def
    by (rule consume_mono_ecost[OF order_refl A])
  have P: "SPECc2 ''icmp_eq'' (=) nx ny \<le> SPECT
      (emb (\<lambda>b. b = (nx = ny)) (lift_acost (cost ''icmp_eq'' 1)))"
    unfolding SPECc2_def by (simp add: emb'_def le_fun_def lift_acost_cost one_enat_def)
  show "wmequal TYPE('l) xs ys nx ny \<le> SPECT
      (emb (\<lambda>b. b = tval (leq_t xs ys)) (lift_acost (blk_meq_test + ?C)))"
    unfolding wmequal_def blk_meq_test_def C[symmetric] add.assoc
    apply (rule spec_bind[OF P])
    apply hypsubst
    unfolding leq_t_eq tick_simps
    by (rule B)
  have one: "1 \<le> 2 * length ys + 1" by simp
  have T: "blk_meq_test \<le> (2 * length ys + 1) *m blk_meq_test"
    by (rule le_nK[OF acost_le_refl one])
  have "blk_meq_test + ?C \<le> (2 * length ys + 1) *m blk_meq_test + ?C"
    by (rule acost_add_mono_nat[OF T acost_le_refl])
  then show "blk_meq_test + ?C \<le> ttime (leq_t xs ys) *m (blk_meq_test + K)"
    by (simp only: leq_t_eq tick_simps costmult_add_distrib)
qed

subsection \<open>Allocating the signed label vectors of the merge\<close>

text \<open>The closure starts from one offset key per copy. A subsequent sweep
  copies the closed labels once, then uses the original array for reads
  and the copy for writes. These maps allocate and fill ordinary arrays.\<close>

definition wmkey_at :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> (int, ecost) nrest" where
  "wmkey_at TY og ofs l i = doN {
    u \<leftarrow> mop_array_nth og i;
    d \<leftarrow> mop_array_nth l u;
    o' \<leftarrow> mop_array_nth ofs i;
    ASSERT (d - o' \<in> sints LENGTH('l));
    SPECc2 ''sub'' (-) d o' }"

definition wmkey_vec :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> (int list, ecost) nrest" where
  "wmkey_vec TY og ofs l nc = nmap TY (sint_assn' TY) 0 nc (wmkey_at TY og ofs l)"

definition wmcopy_labels :: "'l::len2 itself \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> (int list, ecost) nrest" where
  "wmcopy_labels TY l n = nmap TY (sint_assn' TY) 0 n (mop_array_nth l)"

sepref_register "wmkey_at TYPE('l::len2)" "wmkey_vec TYPE('l::len2)" "wmcopy_labels TYPE('l::len2)"

sepref_def wmkey_at_impl is "uncurry3 (PR_CONST (wmkey_at TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wmkey_at_def
  by sepref

sepref_def wmkey_vec_impl is "uncurry3 (PR_CONST (wmkey_vec TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k
    *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a array_assn (sint_assn' TYPE('l))"
  unfolding PR_CONST_def wmkey_vec_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wmcopy_labels_impl is "uncurry (PR_CONST (wmcopy_labels TYPE('l::len2)))"
  :: "(array_assn (sint_assn' TYPE('l::len2)))\<^sup>k
    *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a array_assn (sint_assn' TYPE('l))"
  unfolding PR_CONST_def wmcopy_labels_def nmap_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

definition blk_mkey :: "(char list, nat) acost" where
  "blk_mkey = mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost + cost ''sub'' 1"

lemma wmkey_at_spec:
  assumes i: "i < length og" "i < length ofs"
    and u: "og ! i < length l" and fit: "l ! (og ! i) - ofs ! i \<in> sints LENGTH('l::len2)"
  shows "wmkey_at TYPE('l) og ofs l i \<le> SPECT
    (emb (\<lambda>key. key = l ! (og ! i) - ofs ! i) (lift_acost blk_mkey))"
  unfolding wmkey_at_def mop_array_nth_def mop_list_get_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_mkey_def lift_acost_propagate lift_acost_cost)?, sc_solve,
    (simp add: sym_cost_simps lift_acost_zero)?) | (use i u fit in simp; fail))+
  done

lemma wmkey_vec_simr:
  assumes n: "nc = length og" "nc < max_snat LENGTH('l::len2)" "nc \<le> length ofs"
    and u: "\<And>i. i < nc \<Longrightarrow> og ! i < length l"
    and fit: "\<And>i. i < nc \<Longrightarrow> l ! (og ! i) - ofs ! i \<in> sints LENGTH('l)"
    and budget: "blk_mkey + mop_array_upd_cost + for_it_cost \<le> 2 *m K"
      "cost'_narray_new nc + for_exit_cost \<le> (nc + 1) *m K"
  shows "simr (=) K (tupt 2 (\<lambda>i. l ! (og ! i) - ofs ! i) 0 nc) (wmkey_vec TYPE('l) og ofs l nc)"
proof -
  let ?f = "\<lambda>i. l ! (og ! i) - ofs ! i"
  have S: "sim K (tmap 2 ?f [0..<nc]) (wmkey_vec TYPE('l) og ofs l nc)"
    unfolding wmkey_vec_def
  proof (rule tmap_sim)
    show "nc = length [0..<nc]" by simp
    show "nc < max_snat LENGTH('l)" by (rule n(2))
    show "wfR2 blk_mkey" unfolding blk_mkey_def by simp
    show "blk_mkey + mop_array_upd_cost + for_it_cost \<le> 2 *m K"
      "cost'_narray_new nc + for_exit_cost \<le> (nc + 1) *m K" by (rule budget)+
  next
    fix i assume i: "i < nc"
    have il: "i < length og" "i < length ofs" using i n by auto
    show "wmkey_at TYPE('l) og ofs l i \<le> SPECT
      (emb (\<lambda>y. y = ?f ([0..<nc] ! i)) (lift_acost blk_mkey))"
      using wmkey_at_spec[OF il u[OF i] fit[OF i]] i by simp
  qed
  show ?thesis unfolding sim_simr[symmetric]
    by (rule sim_cong[OF tupt_as_tmap, THEN iffD2, OF S])
qed

lemma wmcopy_labels_simr:
  assumes n: "n = length l" "n < max_snat LENGTH('l::len2)"
    and budget: "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m K"
      "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m K"
  shows "simr (=) K (tmap 1 (\<lambda>x. x) l) (wmcopy_labels TYPE('l) l n)"
  unfolding sim_simr[symmetric] wmcopy_labels_def
proof (rule tmap_sim)
  show "n = length l" "n < max_snat LENGTH('l)" by (rule n)+
  show "wfR2 mop_array_nth_cost" by simp
  show "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m K"
    "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m K" by (rule budget)+
next
  fix i assume "i < n"
  then have il: "i < length l" using n(1) by simp
  show "mop_array_nth l i \<le> SPECT (emb (\<lambda>y. y = (\<lambda>x. x) (l ! i)) (lift_acost mop_array_nth_cost))"
    unfolding mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using il by (simp_all add: emb'_def)
qed

subsection \<open>The merge closure on a vector of labels\<close>

type_synonym wmclosure_state = "int list \<times> (nat \<times> int) list option list"

abbreviation wmclosure_assn :: "'l::len2 itself \<Rightarrow> wmclosure_state \<Rightarrow> _ \<Rightarrow> assn" where
  "wmclosure_assn TY \<equiv> array_assn (sint_assn' TY) \<times>\<^sub>a eoarray_assn (darc_assn TY)"

definition wmclosure :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wmclosure_state \<Rightarrow> (wmclosure_state, ecost) nrest" where
  "wmclosure TY og ofs low nb nc x = (case x of (lab,down) \<Rightarrow> doN {
      k0 \<leftarrow> wmkey_vec TY og ofs lab nc;
      (key,down) \<leftarrow> wdial_run TY low nc nb k0 down;
      lab \<leftarrow> wmcmin TY og ofs key nc lab;
      RETURN (lab,down) })"

sepref_register "wmclosure TYPE('l::len2)"

sepref_def wmclosure_impl is "uncurry5 (PR_CONST (wmclosure TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wmclosure_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wmclosure_assn TYPE('l)"
  unfolding PR_CONST_def wmclosure_def by sepref

definition Kclosure :: "(char list, nat) acost" where
  "Kclosure = (2 *m Kdial) + ((blk_mkey + mop_array_upd_cost + for_it_cost)
       + ((cost'_narray_new 1 + for_exit_cost) + (blk_mcmin + for_it_cost)))"

lemma wfR2_Kclosure: "wfR2 Kclosure"
  unfolding Kclosure_def Kdial_def blk_mkey_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_Kdial_loop wfR2_Kdial_init wfR2_Kdispose wfR2_blk_mcmin wfR2_costmult)

lemma simr_keep_pair:
  assumes "simr (=) C p q"
  shows "simr (\<lambda>x y. x = (y,d)) C p (doN { y \<leftarrow> q; RETURN (y,d) })"
  unfolding simr_def
  apply (subst add_0_right[symmetric, of "ttime p"])
  apply (rule spec_bindK[OF assms[unfolded simr_def]])
  apply (rule spec_retK[where n = 0])
  by simp

context merge_graph
begin

lemma down_row_length:
  assumes i: "i < K"
  shows "length (down ! i) \<le> length to"
proof -
  have v: "vs ! (orig ! i) < N"
    using copy_vertex[OF i] vsN unfolding n_def by (auto intro: nth_mem)
  have out: "length (out_edges st (vs ! (orig ! i))) \<le> length to"
  proof -
    have "st ! Suc (vs ! (orig ! i)) \<le> st ! N"
      by (rule sorted_nth_mono[OF csr(2)]) (use csr(1) v in simp_all)
    then show ?thesis by (simp add: out_edges_def csr(3))
  qed
  have bounded: "length (concat (map f es)) \<le> length es" if "\<forall>e\<in>set es. length (f e) \<le> 1"
    for f :: "nat \<Rightarrow> (nat \<times> int) list" and es using that by (induction es) auto
  have a: "length (arcs_of i) \<le> length (out_edges st (vs ! (orig ! i)))"
    unfolding arcs_of_def
    apply (rule order_trans)
     apply (rule bounded)
     apply (simp split: option.split)
    unfolding region_edges_def by (rule length_filter_le)
  show ?thesis using le_trans[OF a out] i by (simp add: down_def)
qed

lemma wmclosure_simr:
  assumes l: "length l = n" and r: "\<And>u. u < n \<Longrightarrow> floor \<le> l ! u \<and> l ! u \<le> 0"
    and B: "mconst B" "\<And>u. u < K \<Longrightarrow> length (down ! u) \<le> B"
    and W: "2 * B + 1 < max_snat LENGTH('l::len2)"
  shows "simr (\<lambda>x y. x = (y,map Some down)) Kclosure (rclosure orig off down low nbk l)
    (wmclosure TYPE('l) orig off low nbk K (l,map Some down))"
proof -
  interpret D: dial K down "key0_of l" low nbk using dial_ok[OF l r] by (simp add: key0_of_def)
  let ?d = "D.dial_ram"
  let ?k = "tupt 2 (\<lambda>i. l ! (orig ! i) - off ! i) 0 K"
  let ?Q = "\<lambda>x y. x = (y,map Some down)"
  let ?Rd = "\<lambda>x s. x = (fst s,map Some down) \<and> D.dinv (D.stk s)"
  have sz: "nat \<bar>low\<bar> + nbk \<le> B" "K \<le> B"
    using low_eq B(1) m_le_K unfolding mconst_def by simp_all
  have dw: "mag down \<le> B" using down_mag B(1) m_le_K unfolding mconst_def by linarith
  have w: "B < max_snat LENGTH('l)" using W by linarith
  have kn: "K < max_snat LENGTH('l)" using sz(2) w by linarith
  have ol: "orig ! i < length l" if "i < K" for i using copy_vertex[OF that] l by simp
  have k0: "tval ?k = key0_of l" by (simp add: tupt_eq key0_of_def)
  have a0: "l ! (orig ! i) - off ! i \<in> sints LENGTH('l)" if i: "i < K" for i
  proof -
    have h: "\<bar>low\<bar> + int nbk \<le> int B" using of_nat_mono[OF sz(1), where 'a=int] by simp
    have t: "key0_of l ! i = l ! (orig ! i) - off ! i" using i by (simp add: key0_of_def)
    have "\<bar>key0_of l ! i\<bar> \<le> int B"
      using D.key0_rng[OF i] h by (simp add: abs_le_iff; linarith)
    then show ?thesis unfolding t by (intro wsints) (use w in simp)
  qed
  have C0: "2 *m Kdial \<le> Kclosure"
    unfolding Kclosure_def by (rule acost_le_add_right_trans[OF acost_le_refl])
  have C1: "blk_mkey + mop_array_upd_cost + for_it_cost \<le> Kclosure"
    unfolding Kclosure_def by (rule acost_le_add_left_trans, rule acost_le_add_right_trans[OF acost_le_refl])
  have C2: "cost'_narray_new 1 + for_exit_cost \<le> Kclosure"
    unfolding Kclosure_def by (rule acost_le_add_left_trans, rule acost_le_add_left_trans, rule acost_le_add_right_trans[OF acost_le_refl])
  have C3: "for_exit_cost \<le> Kclosure"
    by (rule acost_le_trans_nat[OF _ C2], rule acost_le_add_left_trans[OF acost_le_refl])
  have C4: "blk_mcmin + for_it_cost \<le> Kclosure"
    unfolding Kclosure_def by (rule acost_le_add_left_trans, rule acost_le_add_left_trans, rule acost_le_add_left_trans[OF acost_le_refl])
  have Cn: "cost'_narray_new K + for_exit_cost \<le> (K + 1) *m Kclosure"
  proof -
    note e = C2
    have le: "cost'_narray_new K \<le> (K + 1) *m cost'_narray_new 1" by (rule narray_new_K[OF acost_le_refl])
    have ex: "for_exit_cost \<le> (K + 1) *m for_exit_cost"
      using costmult_mono_left[of 1 "K + 1" for_exit_cost] by (simp add: costmult_one)
    have "cost'_narray_new K + for_exit_cost \<le> (K + 1) *m cost'_narray_new 1 + (K + 1) *m for_exit_cost"
      by (rule acost_add_mono_nat[OF le ex])
    also have "\<dots> = (K + 1) *m (cost'_narray_new 1 + for_exit_cost)"
      by (rule costmult_add_distrib[symmetric])
    also have "\<dots> \<le> (K + 1) *m Kclosure" by (rule costmult_mono_right[OF e])
    finally show ?thesis .
  qed
  have Cm: "blk_mkey + mop_array_upd_cost + for_it_cost \<le> 2 *m Kclosure"
    using acost_le_trans_nat[OF C1] costmult_mono_left[of 1 2 Kclosure] by (simp add: costmult_one)
  have Cc: "blk_mcmin + for_it_cost \<le> 4 *m Kclosure" "for_exit_cost \<le> 1 *m Kclosure"
    using acost_le_trans_nat[OF C4] costmult_mono_left[of 1 4 Kclosure] C3 by (simp_all add: costmult_one)
  have T: "simr (=) Kclosure ?k (wmkey_vec TYPE('l) orig off l K)"
    by (rule wmkey_vec_simr[OF K_def kn _ ol a0 Cm Cn]) (simp add: len_off)
  have Dial: "simr ?Rd Kclosure ?d (wdial_run TYPE('l) low K nbk (key0_of l) (map Some down))"
    by (rule simr_mono[OF D.wdial_run_spec[OF sz dw B(2) W] C0])
  have keylen: "length (fst (tval ?d)) = K" if "D.dinv (D.stk (tval ?d))"
    using that by (cases "tval ?d") (simp add: D.stk_def D.dinv_def)
  have am: "fst (tval ?d) ! i + off ! i \<in> sints LENGTH('l)"
    if i: "i < K" and inv: "D.dinv (D.stk (tval ?d))" for i
  proof -
    have u: "mag (fst (tval ?d)) \<le> B" using D.dial_ram_mag(2)[OF sz] by (cases "tval ?d") simp
    have v: "mag (fst (tval ?d) ! i) \<le> B" using mag_nth_le[OF u] keylen[OF inv] i by simp
    have f: "2 * K + 2 * m \<le> B"
      using m_le_K B(1) unfolding mconst_def by linarith
    have z: "mag (off ! i) \<le> B"
      by (rule le_trans[OF mag_nth_le[OF off_mag] f]) (simp add: len_off i)
    have "\<bar>fst (tval ?d) ! i + off ! i\<bar> \<le> int (2 * B)"
      using mag_add_le[of "fst (tval ?d) ! i" "off ! i"] v z by (simp only: mag_int_le) linarith
    then show ?thesis by (intro wsints) (use W in linarith)
  qed
  have R: "rclosure orig off down low nbk l = do {
      k \<leftarrow> ?k;
      d \<leftarrow> dial.dial_ram K down k low nbk;
      tcmin orig off (fst d) 0 l }"
    unfolding rclosure_def K_def[symmetric] by (rule refl)
  show ?thesis unfolding R wmclosure_def prod.case
    apply (rule simr_bind[OF T], hypsubst, simp only: k0)
    apply (rule simr_bind[OF Dial])
    apply (elim conjE, hypsubst, simp only: prod.case)
    subgoal premises inv
      apply (rule simr_keep_pair)
      apply (rule wmcmin_simr[OF K_def kn _ _ ol _ Cc])
        apply (simp add: keylen[OF inv])
       apply (simp add: len_off)
      by (assumption, rule am[OF _ inv], assumption)
    done
qed

end

subsection \<open>The packed edge list for the merge\<close>

text \<open>Scan the vertices of the piece and the CSR row of each vertex in order.
  When the head is marked, append a triple containing the two positions
  in the piece and the original signed weight. The resulting array has
  the order of the counted cons pass.\<close>

lemma is_init_medge_inv[sepref_gen_algo_rules]:
  "GEN_ALGO (0::nat, 0::nat, 0::int)
    (is_init (invalid_assn (pure ((snat_rel :: ('l::len2 word \<times> nat) set) \<times>\<^sub>r
       (snat_rel :: ('l word \<times> nat) set) \<times>\<^sub>r (sint_rel :: ('l word \<times> int) set)))))"
  by (rule is_init_invalid_pure[OF is_init_medge_rel])

lemmas [sepref_fr_rules] = dpush_hfref[OF is_init_medge] dempty_hfref[OF is_init_medge]

type_synonym medgelist = "(nat \<times> nat \<times> int) list"

definition wmedge_add :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> medgelist
    \<Rightarrow> (medgelist, ecost) nrest" where
  "wmedge_add TY to eid cst idx mb u e acc = doN {
     y \<leftarrow> mop_array_nth to e;
     in_piece \<leftarrow> mop_array_nth mb y;
     MIf in_piece
       (doN { v \<leftarrow> mop_array_nth idx y;
              j \<leftarrow> mop_array_nth eid e;
              w \<leftarrow> mop_array_nth cst j;
              ASSERT (length acc + length acc + 1 < max_snat LENGTH('l));
              mop_dpush acc (u, v, w) })
       (RETURN acc) }"

definition wmedge_row :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool list
    \<Rightarrow> nat \<Rightarrow> medgelist \<Rightarrow> (medgelist, ecost) nrest" where
  "wmedge_row TY st to eid cst vs idx mb u acc = doN {
     x \<leftarrow> mop_dnth vs u;
     a \<leftarrow> mop_array_nth st x;
     ASSERT (x + 1 < max_snat LENGTH('l));
     y \<leftarrow> SPECc2 ''add'' (+) x 1;
     b \<leftarrow> mop_array_nth st y;
     wfor TY a b (wmedge_add TY to eid cst idx mb u) acc }"

definition wmedges :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool list
    \<Rightarrow> (medgelist, ecost) nrest" where
  "wmedges TY st to eid cst vs idx mb = doN {
     acc \<leftarrow> mop_dempty (snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a sint_assn' TY) TY;
     nv \<leftarrow> mop_dlen vs;
     wfor TY 0 nv (wmedge_row TY st to eid cst vs idx mb) acc }"

sepref_register "wmedge_add TYPE('l::len2)" "wmedge_row TYPE('l::len2)" "wmedges TYPE('l::len2)"

sepref_def wmedge_add_impl is "uncurry7 (PR_CONST (wmedge_add TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k
      *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (medge_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a medge_assn TYPE('l)"
  unfolding PR_CONST_def wmedge_add_def
  by sepref

sepref_def wmedge_row_impl is "uncurry8 (PR_CONST (wmedge_row TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k
      *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a medge_assn TYPE('l)"
  unfolding PR_CONST_def wmedge_row_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmedges_impl is "uncurry6 (PR_CONST (wmedges TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>k
      *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      \<rightarrow>\<^sub>a medge_assn TYPE('l)"
  unfolding PR_CONST_def wmedges_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition Kmedges :: "(char list, nat) acost" where
  "Kmedges = mop_array_nth_cost + (cost ''add'' 1 + (cost ''if'' 1 + (dpush_acost +
    (for_it_cost + (for_exit_cost + cost'_narray_new 0)))))"

lemma Kmedges_parts:
  "mop_array_nth_cost \<le> Kmedges" "cost ''add'' 1 \<le> Kmedges" "cost ''if'' 1 \<le> Kmedges"
  "dpush_acost \<le> Kmedges" "for_it_cost \<le> Kmedges" "for_exit_cost \<le> Kmedges"
  "cost'_narray_new 0 \<le> Kmedges"
  unfolding Kmedges_def by kh_le+

lemma wfR2_Kmedges: "wfR2 Kmedges"
  unfolding Kmedges_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma Kmedges_iter:
  "a *m Kmedges + for_it_cost \<le> (a + 1) *m Kmedges"
proof -
  have "a *m Kmedges + for_it_cost \<le> a *m Kmedges + 1 *m Kmedges"
    by (rule acost_add_mono_nat[OF acost_le_refl]) (use Kmedges_parts(5) in simp)
  then show ?thesis by (simp only: costmult_add_left)
qed

lemma wmedge_add_spec:
  assumes e: "e < length to" "e < length eid"
    and y: "to ! e < length mb" "to ! e < length idx"
    and j: "eid ! e < length cst"
    and cap: "length acc + length acc + 1 < max_snat LENGTH('l::len2)"
  shows "wmedge_add TYPE('l) to eid cst idx mb u e acc \<le> SPECT
    (emb (\<lambda>r. r = (if mb ! (to ! e) then acc @ [(u, idx ! (to ! e), cst ! (eid ! e))] else acc))
      (lift_acost (7 *m Kmedges)))"
proof -
  let ?t = "mb ! (to ! e)"
  let ?a = "acc @ [(u, idx ! (to ! e), cst ! (eid ! e))]"
  let ?R = "\<lambda>r. r = (if ?t then ?a else acc)"
  let ?C = "?t"
  note KK = Kmedges_parts
  have P: "mop_dpush acc (u, idx ! (to ! e), cst ! (eid ! e)) \<le> SPECT
      (emb (\<lambda>r. r = ?a) (lift_acost (1 *m Kmedges)))"
    by (rule spec_oneK[OF _ KK(4)]) (simp add: mop_dpush_def cap)
  have B: "MIf ?t (doN {
      v \<leftarrow> mop_array_nth idx (to ! e);
      j \<leftarrow> mop_array_nth eid e;
      w \<leftarrow> mop_array_nth cst j;
      ASSERT (length acc + length acc + 1 < max_snat LENGTH('l));
      mop_dpush acc (u, v, w) }) (RETURN acc)
      \<le> SPECT (emb ?R (lift_acost ((4 + 1) *m Kmedges)))"
  proof (rule mif_K[OF _ _ KK(3)])
    assume t: ?t
    show "doN {
      v \<leftarrow> mop_array_nth idx (to ! e);
      j \<leftarrow> mop_array_nth eid e;
      w \<leftarrow> mop_array_nth cst j;
      ASSERT (length acc + length acc + 1 < max_snat LENGTH('l));
      mop_dpush acc (u, v, w) } \<le> SPECT (emb ?R (lift_acost (4 *m Kmedges)))"
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF nth_K[OF y(2) KK(1)]], hypsubst)
       apply (rule spec_bindK[OF nth_K[OF e(2) KK(1)]], hypsubst)
       apply (rule spec_bindK[OF nth_K[OF j KK(1)]], hypsubst)
       apply (rule spec_assertK[OF cap])
       apply (rule spec_postK[OF P])
      using t by simp_all
  next
    assume "\<not> ?t"
    then show "RETURN acc \<le> SPECT (emb ?R (lift_acost (4 *m Kmedges)))"
      by (intro spec_retK) simp
  qed
  show ?thesis unfolding wmedge_add_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF e(1) KK(1)]], hypsubst)
     apply (rule spec_bindK[OF nth_K[OF y(1) KK(1)]], hypsubst)
     apply (rule B)
    by simp
qed

definition medge_row :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> bool list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> medgelist" where
  "medge_row to eid cst idx mb u a b =
     map (\<lambda>e. (u, idx ! (to ! e), cst ! (eid ! e))) (filter (\<lambda>e. mb ! (to ! e)) [a..<b])"

lemma medge_row_length: "length (medge_row to eid cst idx mb u a b) \<le> b - a"
  unfolding medge_row_def length_map length_upt[symmetric] by (rule length_filter_le)

lemma medge_row_Suc:
  assumes "a \<le> i"
  shows "medge_row to eid cst idx mb u a (Suc i) =
      medge_row to eid cst idx mb u a i @
      (if mb ! (to ! i) then [(u, idx ! (to ! i), cst ! (eid ! i))] else [])"
  using assms unfolding medge_row_def by (subst upt_Suc_append) simp_all

lemma wmedge_row_loop:
  assumes ab: "a \<le> b" "b < max_snat LENGTH('l::len2)"
    and E: "\<And>e. a \<le> e \<Longrightarrow> e < b \<Longrightarrow>
        e < length to \<and> e < length eid \<and> to ! e < length mb \<and> to ! e < length idx \<and> eid ! e < length cst"
    and cap: "2 * (length acc + (b - a)) + 1 < max_snat LENGTH('l)"
  shows "wfor TYPE('l) a b (wmedge_add TYPE('l) to eid cst idx mb u) acc \<le> SPECT
    (emb (\<lambda>r. r = acc @ medge_row to eid cst idx mb u a b)
      (lift_acost ((8 * (b - a) + 1) *m Kmedges)))"
proof -
  let ?row = "medge_row to eid cst idx mb u a"
  let ?I = "\<lambda>i r. r = acc @ ?row i"
  have W: "wfor TYPE('l) a b (wmedge_add TYPE('l) to eid cst idx mb u) acc \<le> SPECT
      (emb (?I b) (lift_acost ((sum_list (map (\<lambda>_. 8) [a..<b]) + 1) *m Kmedges)))"
  proof (rule wfor_nrule[OF ab, where I="?I" and C="\<lambda>_. 7 *m Kmedges"])
    show "?I a acc" by (simp add: medge_row_def)
    show "wfR2 (7 *m Kmedges)" by (rule wfR2_costmult[OF wfR2_Kmedges])
    show "7 *m Kmedges + for_it_cost \<le> 8 *m Kmedges" using Kmedges_iter[of 7] by simp
    show "for_exit_cost \<le> Kmedges" by (rule Kmedges_parts(6))
  next
    fix i r assume i: "a \<le> i" "i < b" and R: "?I i r"
    have e: "i < length to" "i < length eid" "to ! i < length mb" "to ! i < length idx" "eid ! i < length cst"
      using E[OF i] by blast+
    have l: "length r \<le> length acc + (b - a)" using R medge_row_length[of to eid cst idx mb u a i] i by simp
    have fit: "length r + length r + 1 < max_snat LENGTH('l)" using add_le_mono[OF l l] cap by (simp add: mult_2; linarith)
    show "wmedge_add TYPE('l) to eid cst idx mb u i r \<le> SPECT (emb (?I (Suc i)) (lift_acost (7 *m Kmedges)))"
      by (rule spec_postK[OF wmedge_add_spec[OF e fit]])
         (simp add: R medge_row_Suc[OF i(1)] split: if_splits)
  qed
  show ?thesis using W by (simp add: sum_list_triv mult.commute)
qed

lemma wmedge_row_spec:
  assumes u: "u < length vs" and x: "Suc (vs ! u) < length st"
    and succ: "vs ! u + 1 < max_snat LENGTH('l::len2)"
    and ab: "st ! (vs ! u) \<le> st ! Suc (vs ! u)" "st ! Suc (vs ! u) < max_snat LENGTH('l)"
    and E: "\<And>e. st ! (vs ! u) \<le> e \<Longrightarrow> e < st ! Suc (vs ! u) \<Longrightarrow>
        e < length to \<and> e < length eid \<and> to ! e < length mb \<and> to ! e < length idx \<and> eid ! e < length cst"
    and cap: "2 * (length acc + deg st (vs ! u)) + 1 < max_snat LENGTH('l)"
  shows "wmedge_row TYPE('l) st to eid cst vs idx mb u acc \<le> SPECT
     (emb (\<lambda>r. r = acc @ medge_row to eid cst idx mb u (st ! (vs ! u)) (st ! Suc (vs ! u)))
      (lift_acost ((8 * deg st (vs ! u) + 5) *m Kmedges)))"
proof -
  let ?x = "vs ! u"
  let ?a = "st ! ?x"
  let ?b = "st ! Suc ?x"
  note KK = Kmedges_parts
  have l: "?x < length st" using x by simp
  have deg: "deg st ?x = ?b - ?a" by (simp add: deg_def out_edges_def)
  have D: "mop_dnth vs u \<le> SPECT (emb (\<lambda>r. r = ?x) (lift_acost (1 *m Kmedges)))"
    by (rule spec_oneK[OF Radix_W.dnth_spec[OF u] KK(1)])
  note A = nth_K[OF l KK(1)]
    and B = nth_K[OF x KK(1)]
    and L = wmedge_row_loop[OF ab E cap[unfolded deg]]
  show ?thesis unfolding wmedge_row_def deg
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF D], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_assertK[OF succ])
     apply (rule spec_bindK[OF specc2_K[OF KK(2)]], hypsubst)
     apply (simp only: Suc_eq_plus1[symmetric])
     apply (rule spec_bindK[OF B], hypsubst)
     apply (rule L, assumption+)
    by presburger
qed

context merge_graph
begin

lemma wmedges_input_size:
  "n \<le> N" "DV \<le> length to"
proof -
  show "n \<le> N" using card_mono[of "{..<N}" "set vs"] vsN vsd
    by (simp add: n_def distinct_card)
  have A: "sum_list (map (deg st) [0..<k]) = st ! k - st ! 0"
    if "k \<le> N" for k
    using that
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have L: "st ! 0 \<le> st ! k" "st ! k \<le> st ! Suc k" using Suc.prems csr(1,2)
      by (simp_all add: sorted_nth_mono)
    then show ?case using Suc by (simp add: deg_def out_edges_def)
  qed
  have "DV = sum (deg st) (set vs)" unfolding DV_def
    using vsd by (simp add: sum_list_distinct_conv_sum_set)
  also have "\<dots> \<le> sum (deg st) {..<N}" using vsN by (intro sum_mono2) auto
  also have "\<dots> = sum_list (map (deg st) [0..<N])"
    by (simp add: sum_list_distinct_conv_sum_set atLeast0LessThan)
  also have "\<dots> \<le> length to" using A[OF order_refl] csr(3) by simp
  finally show "DV \<le> length to" .
qed

lemma wmedges_round_fits:
  assumes N: "N < word_limit" and cap: "2 * DV + 1 < word_limit"
  shows "length vs < word_limit" "n < word_limit" "length edges < word_limit"
proof -
  show "n < word_limit" by (rule le_less_trans[OF wmedges_input_size(1) N])
  then show "length vs < word_limit" by (simp add: n_def)
  have "length edges \<le> 2 * DV + 1" using edges_len by (simp; presburger)
  then show "length edges < word_limit" by (rule le_less_trans[OF _ cap])
qed

lemma wmedges_input_cap:
  assumes "2 * length to + 1 < word_limit"
  shows "2 * DV + 1 < word_limit"
  by (rule le_less_trans[OF add_le_mono1[OF mult_le_mono2[OF wmedges_input_size(2)]] assms])

lemma wmedges_simr:
  assumes n: "length vs < max_snat LENGTH('l::len2)"
    and nc: "N < max_snat LENGTH('l)"
    and m: "length to < max_snat LENGTH('l)"
    and cap: "2 * DV + 1 < max_snat LENGTH('l)"
    and mb: "marks mb"
  shows "simr (=) (6 *m Kmedges) (tedges mb 0 (st ! (vs ! 0)))
       (wmedges TYPE('l) st to eid cst vs index mb)"
proof -
  let ?d = "\<lambda>u. deg st (vs ! u)"
  let ?row = "\<lambda>u. medge_row to eid cst index mb u (st ! (vs ! u)) (st ! Suc (vs ! u))"
  let ?out = "\<lambda>u. concat (map ?row [0..<u])"
  let ?vis = "\<lambda>u. sum_list (map ?d [0..<u])"
  let ?I = "\<lambda>u acc. acc = ?out u"
  note KK = Kmedges_parts
  have nn: "n < max_snat LENGTH('l)" using n by (simp add: n_def)
  have ld: "length (?row u) \<le> ?d u" for u
    using medge_row_length[of to eid cst index mb u "st ! (vs ! u)" "st ! Suc (vs ! u)"]
    by (simp add: deg_def out_edges_def)
  have lp: "length (?out u) \<le> ?vis u" for u
  proof (induction u)
    case 0 then show ?case by simp
  next
    case (Suc u) then show ?case using ld[of u] by simp
  qed
  have pn: "?vis n = DV" by (rule vs_deg)
  have ps: "?vis (Suc u) \<le> DV" if "u < n" for u
  proof -
    have k: "Suc u + (n - Suc u) = n" using that by simp
    have eq: "[0..<n] = [0..<Suc u] @ [Suc u..<n]"
      using upt_add_eq_append[of 0 "Suc u" "n - Suc u"] by (simp only: k zero_le)
    have "?vis (Suc u) \<le> sum_list (map ?d ([0..<Suc u] @ [Suc u..<n]))"
      by (simp only: map_append sum_list_append)
    then show ?thesis using pn eq by simp
  qed
  have D: "wfor TYPE('l) 0 n (wmedge_row TYPE('l) st to eid cst vs index mb) []
      \<le> SPECT (emb (?I n)
        (lift_acost ((sum_list (map (\<lambda>u. 8 * ?d u + 6) [0..<n]) + 1) *m Kmedges)))"
  proof (rule wfor_nrule[OF zero_le nn, where I="?I" and C="\<lambda>u. (8 * ?d u + 5) *m Kmedges"])
    show "?I 0 []" by simp
    show "wfR2 ((8 * ?d u + 5) *m Kmedges)" for u by (rule wfR2_costmult[OF wfR2_Kmedges])
    show "(8 * ?d u + 5) *m Kmedges + for_it_cost \<le> (8 * ?d u + 6) *m Kmedges" for u
      using Kmedges_iter[of "8 * ?d u + 5"] by (simp add: add_ac)
    show "for_exit_cost \<le> Kmedges" by (rule KK(6))
  next
    fix i acc assume i: "0 \<le> i" "i < n" and R: "?I i acc"
    let ?v = "vs ! i"
    let ?a = "st ! ?v"
    let ?b = "st ! Suc ?v"
    have iv: "i < length vs" using i by (simp add: n_def)
    have v: "?v < N" using vsN nth_mem[OF iv] by auto
    have stv: "Suc ?v < length st" using v csr(1) by simp
    have fit: "?v + 1 < max_snat LENGTH('l)" using v nc by simp
    have ab: "?a \<le> ?b" "?b < max_snat LENGTH('l)"
    proof -
      show "?a \<le> ?b" using csr(2) stv by (simp add: sorted_nth_mono)
      have "?b \<le> st ! N" by (rule sorted_nth_mono[OF csr(2)]) (use v csr(1) in simp_all)
      then show "?b < max_snat LENGTH('l)" using m csr(3) by simp
    qed
    have E: "e < length to \<and> e < length eid \<and> to ! e < length mb \<and>
      to ! e < length index \<and> eid ! e < length cst" if b: "?a \<le> e" "e < ?b" for e
    proof -
      have ef: "e \<in> set (out_edges st ?v)" using b by (simp add: out_edges_def)
      have e: "e < length to" using edge_lt[OF csr(2,1) v ef] csr(3) by simp
      show ?thesis using heads[OF e] e csr(4) mb idx_len by (simp add: marks_def)
    qed
    have la: "length acc + ?d i \<le> DV" using lp[of i] ps[OF i(2)] unfolding R by simp
    have le: "2 * (length acc + ?d i) \<le> 2 * DV" by (rule mult_le_mono2[OF la])
    have fc: "2 * (length acc + ?d i) + 1 < max_snat LENGTH('l)"
      by (rule le_less_trans[OF add_le_mono1[OF le] cap])
    show "wmedge_row TYPE('l) st to eid cst vs index mb i acc \<le> SPECT
        (emb (?I (Suc i)) (lift_acost ((8 * ?d i + 5) *m Kmedges)))"
      by (rule spec_postK[OF wmedge_row_spec[OF iv stv fit ab E fc]]) (simp_all add: R)
  qed
  have out: "?out n = edges_mb mb" by (simp add: edges_mb_def medge_row_def redges_def out_edges_def)
  have price: "sum_list (map (\<lambda>u. 8 * ?d u + 6) [0..<n]) = 8 * DV + 6 * n"
    by (simp add: sum_list_addf sum_list_const_mult sum_list_triv vs_deg)
  have A: "mop_dempty (snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l)) TYPE('l) \<le> SPECT
       (emb (\<lambda>es::medgelist. es = []) (lift_acost (1 *m Kmedges)))"
    by (rule spec_oneK[OF _ KK(7)]) (simp add: mop_dempty_def)
  have V: "wmedges TYPE('l) st to eid cst vs index mb \<le> SPECT
    (emb (\<lambda>r. r = edges_mb mb) (lift_acost ((8 * DV + 6 * n + 2) *m Kmedges)))"
    unfolding wmedges_def mop_dlen_bind n_def[symmetric]
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule D[unfolded out price])
    by presburger
  show ?thesis
    unfolding simr_def tedges_all tick_simps vs_deg costmult_assoc
    apply (rule spec_weaken[OF V])
    apply (rule costmult_mono_left)
    by (simp add: algebra_simps; linarith)
qed

end

subsection \<open>The merge-round controller\<close>

text \<open>A running state owns one label array. The closure replaces that array.
  The sweep reads the closed labels while writing a fresh copy. The
  controller discards the array that does not survive the round. A
  failed result still carries one array to keep the ownership type
  uniform, but the observation ignores its labels.\<close>

type_synonym mround_edges = "(nat \<times> nat \<times> int) list"

type_synonym mround_state = "nat \<times> bool \<times> bool \<times> int list"

definition wmround_guard :: "mround_state \<Rightarrow> (bool, ecost) nrest" where
  "wmround_guard s = (case s of (fuel, active, _, _) \<Rightarrow> doN {
     has_fuel \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 fuel;
     SPECc2 ''and'' (\<and>) active has_fuel })"

definition wmround_body :: "'l::len2 itself
    \<Rightarrow> (int list \<times> 'd \<Rightarrow> (int list \<times> 'd, ecost) nrest)
    \<Rightarrow> int \<Rightarrow> mround_edges \<Rightarrow> nat \<Rightarrow> mround_state \<times> 'd
    \<Rightarrow> (mround_state \<times> 'd, ecost) nrest" where
  "wmround_body TY H fl ed n s = (case s of ((fuel, active, ok, l), d) \<Rightarrow> doN {
     ASSERT (0 < fuel);
     left \<leftarrow> SPECc2 ''sub'' (-) fuel 1;
     (l1, d') \<leftarrow> H (l, d);
     bad1 \<leftarrow> wmbelow TY l1 fl n;
     MIf bad1 (RETURN ((left, False, False, l1), d'))
       (doN { l2 \<leftarrow> wmcopy_labels TY l1 n;
              l2 \<leftarrow> wmsweep TY l1 ed l2;
              bad2 \<leftarrow> wmbelow TY l2 fl n;
              MIf bad2
                (doN { mop_free l1; RETURN ((left, False, False, l2), d') })
                (doN { same \<leftarrow> wmequal TY l2 l1 n n;
                       MIf same
                         (doN { mop_free l2; RETURN ((left, False, True, l1), d') })
                         (doN { mop_free l1; RETURN ((left, True, False, l2), d') }) }) }) })"

definition wmrounds :: "'l::len2 itself
    \<Rightarrow> (int list \<times> 'd \<Rightarrow> (int list \<times> 'd, ecost) nrest)
    \<Rightarrow> int \<Rightarrow> mround_edges \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> 'd
    \<Rightarrow> (bool \<times> int list \<times> 'd, ecost) nrest" where
  "wmrounds TY H fl ed n fuel l d = doN {
     ((_, _, ok, l'), d') \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (wmround_guard \<circ> fst)
       (wmround_body TY H fl ed n) ((fuel, True, False, l), d);
     RETURN (ok, l', d') }"

definition mround_guard :: "mround_state \<Rightarrow> bool" where
  "mround_guard s \<longleftrightarrow> (case s of (fuel, active, _, _) \<Rightarrow> active \<and> 0 < fuel)"

definition mround_result :: "bool \<times> int list \<Rightarrow> mresult" where
  "mround_result x = (case x of (ok, l) \<Rightarrow> if ok then Return l else NegCycle)"

definition mround_tick :: "(int list \<Rightarrow> int list tick) \<Rightarrow> int \<Rightarrow> mround_edges
    \<Rightarrow> nat \<Rightarrow> mround_state \<Rightarrow> mround_state tick" where
  "mround_tick C fl ed n s = (case s of (fuel, active, ok, l) \<Rightarrow> do {
     l1 \<leftarrow> C l;
     bad1 \<leftarrow> texr 2 (\<lambda>u. l1 ! u < fl) 0 n;
     if bad1 then tret (fuel - 1, False, False, l1) else do {
       l2 \<leftarrow> tmap 1 (\<lambda>x. x) l1;
       l2 \<leftarrow> tfoldl 4 (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) ed l2;
       bad2 \<leftarrow> texr 2 (\<lambda>u. l2 ! u < fl) 0 n;
       if bad2 then tret (fuel - 1, False, False, l2) else do {
         same \<leftarrow> leq_t l2 l1;
         if same then tret (fuel - 1, False, True, l1) else tret (fuel - 1, True, False, l2) } } })"

definition Kmr_guard :: "(char list, nat) acost" where
  "Kmr_guard = cost ''icmp_slt'' 1 + cost ''and'' 1"

lemma wmround_guard_spec:
  "wmround_guard s \<le> SPECT [mround_guard s \<mapsto> lift_acost Kmr_guard]"
  unfolding wmround_guard_def mround_guard_def Kmr_guard_def
  apply (cases s)
  apply (simp only: split_beta SPECc2_def)
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma mround_tick_pos:
  "0 < ttime (mround_tick C fl ed n s)"
  by (cases s) (simp add: mround_tick_def split_beta texr_eq split: if_split)

context merge_graph
begin

abbreviation "mrc \<equiv> rclosure orig off down low nbk"
abbreviation "mrt k ls \<equiv> rrounds orig off down edges low nbk k ls"
abbreviation "mrf \<equiv> mround_tick mrc floor edges (length vs)"

definition mround_answer :: "mround_state \<Rightarrow> mresult" where
  "mround_answer s = (case s of (fuel, active, ok, l) \<Rightarrow>
     if active then tval (mrt fuel l) else mround_result (ok, l))"

definition mround_left :: "mround_state \<Rightarrow> nat" where
  "mround_left s = (case s of (fuel, active, ok, l) \<Rightarrow>
     if active then ttime (mrt fuel l) else 0)"

definition mround_ok :: "mround_state \<Rightarrow> bool" where
  "mround_ok s \<longleftrightarrow> (case s of (fuel, active, ok, l) \<Rightarrow>
     active \<longrightarrow> \<not> ok \<and> length l = n \<and>
       (\<forall>u<n. floor \<le> l ! u \<and> l ! u \<le> 0))"

lemma mround_exit:
  assumes "\<not> mround_guard s" "mround_ok s"
  shows "mround_answer s = mround_result (fst (snd (snd s)), snd (snd (snd s)))"
  using assms by (cases s) (auto simp: split_beta mround_guard_def mround_ok_def mround_answer_def mround_result_def)

lemma mround_tick_eq:
  assumes go: "mround_guard s"
  shows "mround_answer (tval (mrf s)) = mround_answer s"
    "ttime (mrf s) + mround_left (tval (mrf s)) = mround_left s"
proof -
  obtain fuel active ok l where S: "s = (fuel, active, ok, l)" by (cases s) auto
  have a: "active" and k: "0 < fuel" using go unfolding S mround_guard_def by simp_all
  obtain k0 where F: "fuel = Suc k0"
  proof (cases fuel)
    case 0 then show thesis using k by simp
  next
    case (Suc j) then show thesis by (rule that)
  qed
  let ?l1 = "tval (mrc l)"
  let ?l2 = "fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (?l1 ! u + w)]) edges ?l1"
  have G: "mround_answer (tval (mrf s)) = mround_answer s \<and>
    ttime (mrf s) + mround_left (tval (mrf s)) = mround_left s"
    unfolding S F
    by (cases "\<exists>u<n. ?l1 ! u < floor"; cases "\<exists>u<n. ?l2 ! u < floor"; cases "?l1 = ?l2";
        simp_all add: a mround_tick_def mround_answer_def mround_left_def mround_result_def
          tmap_eq tfoldl_parts n_def)
  then show "mround_answer (tval (mrf s)) = mround_answer s"
    "ttime (mrf s) + mround_left (tval (mrf s)) = mround_left s" by simp_all
qed

lemma mround_tick_ok:
  assumes W: "mround_ok s" and go: "mround_guard s"
  shows "mround_ok (tval (mrf s))"
proof -
  obtain fuel active ok l where S: "s = (fuel, active, ok, l)" by (cases s) auto
  have ac: "active" using go unfolding S mround_guard_def by simp
  have len: "length l = n" and rng: "\<And>u. u < n \<Longrightarrow> floor \<le> l ! u \<and> l ! u \<le> 0"
    using W ac unfolding S mround_ok_def by simp_all
  let ?l1 = "closure l"
  let ?l2 = "sweep ?l1"
  note C = rclosure_spec[OF len rng]
  have len1: "length ?l1 = n" and d1: "\<And>u. u < n \<Longrightarrow> ?l1 ! u \<le> l ! u"
    using closure_props[OF len rng] by blast+
  note F = sweep_fold_le[of ?l1 edges ?l1]
  have len2: "length ?l2 = n" and d2: "\<And>u. u < n \<Longrightarrow> ?l2 ! u \<le> ?l1 ! u"
    using F len1 unfolding sweep_def by simp_all
  have le0: "?l2 ! u \<le> 0" if "u < n" for u
    using d2[OF that] d1[OF that] rng[OF that] by linarith
  have good: "\<forall>u<n. floor \<le> ?l2 ! u \<and> ?l2 ! u \<le> 0"
    if "\<not> (\<exists>u<n. ?l2 ! u < floor)"
    using that le0 by (meson not_less)
  show ?thesis
    unfolding S mround_tick_def prod.case
    by (cases "\<exists>u<n. ?l1 ! u < floor"; cases "\<exists>u<n. ?l2 ! u < floor"; cases "?l1 = ?l2";
        simp_all add: C(1) tmap_eq tfoldl_parts sweep_def[symmetric] mround_ok_def len2 good)
qed

lemma wmround_body_from_closure:
  assumes H: "H (l, d) \<le> SPECT
      (emb (\<lambda>x. x = (tval (mrc l), d)) (lift_acost ((c * ttime (mrc l)) *m KM)))"
    and state: "mround_ok (fuel, active, ok, l)" "mround_guard (fuel, active, ok, l)"
    and nfit: "n < max_snat LENGTH('l::len2)" "length edges < max_snat LENGTH('l)"
    and edge: "\<And>u v w. (u, v, w) \<in> set edges \<Longrightarrow> u < n \<and> v < n"
    and fit: "\<And>u v w. (u, v, w) \<in> set edges \<Longrightarrow> tval (mrc l) ! u + w \<in> sints LENGTH('l)"
    and costs: "blk_mbelow + for_it_cost \<le> 2 *m KM"
      "blk_msweep + for_it_cost \<le> 4 *m KM"
      "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m KM"
      "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m KM"
      "blk_meq + for_it_cost \<le> 2 *m KM" "for_exit_cost \<le> 1 *m KM"
      "blk_meq_test + KM \<le> KMR" "KM \<le> KMR"
      "cost ''sub'' 1 \<le> KMR" "cost ''if'' 1 \<le> KMR"
  shows "wmround_body TYPE('l) H floor edges n ((fuel, active, ok, l), d) \<le> SPECT
    (emb (\<lambda>s'. s' = (tval (mrf (fuel, active, ok, l)), d))
      (lift_acost (((c + 5) * ttime (mrf (fuel, active, ok, l))) *m KMR)))"
proof -
  let ?s = "(fuel, active, ok, l)"
  let ?left = "fuel - 1"
  let ?l1 = "tval (mrc l)"
  let ?q = "tmap 1 (\<lambda>x. x) ?l1"
  let ?sw = "tfoldl 4 (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (?l1 ! u + w)]) edges ?l1"
  let ?l2 = "tval ?sw"
  let ?scan = "\<lambda>ls. texr 2 (\<lambda>u. ls ! u < floor) 0 n"
  let ?r1 = "tval (?scan ?l1)"
  let ?r2 = "tval (?scan ?l2)"
  let ?eq = "leq_t ?l2 ?l1"
  let ?same = "tval ?eq"
  let ?Q = "\<lambda>s'. s' = (tval (mrf ?s), d)"
  let ?j = "if ?r2 then 0 else ttime ?eq"
  let ?z = "if ?r1 then 0 else ttime ?q + ttime ?sw + ttime (?scan ?l2) + ?j"
  let ?a = "doN { mop_free ?l2; RETURN ((?left, False, True, ?l1), d) }"
  let ?b = "doN { mop_free ?l1; RETURN ((?left, True, False, ?l2), d) }"
  let ?bad = "doN { mop_free ?l1; RETURN ((?left, False, False, ?l2), d) }"
  let ?E = "doN { same \<leftarrow> wmequal TYPE('l) ?l2 ?l1 n n; MIf same ?a ?b }"
  let ?T = "doN { l2 \<leftarrow> wmcopy_labels TYPE('l) ?l1 n;
                   l2 \<leftarrow> wmsweep TYPE('l) ?l1 edges l2;
                   bad2 \<leftarrow> wmbelow TYPE('l) l2 floor n;
                   MIf bad2 (doN { mop_free ?l1; RETURN ((?left, False, False, l2), d) })
                     (doN { same \<leftarrow> wmequal TYPE('l) l2 ?l1 n n;
                            MIf same (doN { mop_free l2; RETURN ((?left, False, True, ?l1), d) })
                              (doN { mop_free ?l1; RETURN ((?left, True, False, l2), d) }) }) }"
  let ?U = "doN { bad1 \<leftarrow> wmbelow TYPE('l) ?l1 floor n;
                  MIf bad1 (RETURN ((?left, False, False, ?l1), d)) ?T }"
  have p: "0 < fuel" and ac: "active" using state(2) by (simp_all add: mround_guard_def)
  have len: "length l = n" and rng: "\<And>u. u < n \<Longrightarrow> floor \<le> l ! u \<and> l ! u \<le> 0"
    using state(1) ac by (simp_all add: mround_ok_def)
  have len1: "length ?l1 = n" using rclosure_spec(1)[OF len rng] closure_props[OF len rng] by simp
  have len2: "length ?l2 = n" using sweep_fold_le(1)[of ?l1 edges ?l1] len1 by (simp add: tfoldl_parts)
  have eq1: "tval ?q = ?l1" by (simp add: tmap_eq)
  have B1: "wmbelow TYPE('l) ?l1 floor n \<le> SPECT
    (emb (\<lambda>b. b = ?r1) (lift_acost (ttime (?scan ?l1) *m KMR)))"
    by (rule simr_mono[OF wmbelow_simr[OF _ nfit(1) costs(1,6)] costs(8), unfolded simr_def])
      (simp add: len1)
  have B2: "wmbelow TYPE('l) ?l2 floor n \<le> SPECT
    (emb (\<lambda>b. b = ?r2) (lift_acost (ttime (?scan ?l2) *m KMR)))"
    by (rule simr_mono[OF wmbelow_simr[OF _ nfit(1) costs(1,6)] costs(8), unfolded simr_def])
      (simp add: len2)
  have CP: "wmcopy_labels TYPE('l) ?l1 n \<le> SPECT
    (emb (\<lambda>x. x = ?l1) (lift_acost (ttime ?q *m KMR)))"
    using simr_mono[OF wmcopy_labels_simr[OF len1[symmetric] nfit(1) costs(3,4)] costs(8), unfolded simr_def]
    by (simp only: eq1)
  have SW: "wmsweep TYPE('l) ?l1 edges ?l1 \<le> SPECT
    (emb (\<lambda>x. x = ?l2) (lift_acost (ttime ?sw *m KMR)))"
    by (rule simr_mono[OF wmsweep_simr[OF nfit(2) _ fit costs(2,6)] costs(8), unfolded simr_def])
      (use edge len1 in simp)
  have EQ: "wmequal TYPE('l) ?l2 ?l1 n n \<le> SPECT
    (emb (\<lambda>b. b = ?same) (lift_acost (ttime ?eq *m KMR)))"
    by (rule simr_mono[OF wmequal_simr[OF len2[symmetric] len1[symmetric] nfit(1) costs(5,6)] costs(7), unfolded simr_def])
  have shape: "tval (mrf ?s) = (if ?r1 then (?left,False,False,?l1)
       else if ?r2 then (?left,False,False,?l2)
       else if ?same then (?left,False,True,?l1) else (?left,True,False,?l2))"
    unfolding mround_tick_def n_def[symmetric]
    by (simp only: prod.case; cases ?r1; cases ?r2; cases ?same)
      (simp_all only: tick_simps eq1 if_True if_False)
  have time: "ttime (mrf ?s) = ttime (mrc l) + ttime (?scan ?l1) + ?z"
    unfolding mround_tick_def n_def[symmetric]
    by (simp only: prod.case tick_simps eq1; cases ?r1; cases ?r2; cases ?same)
      (simp_all only: tick_simps eq1 if_True if_False add_0 add_ac)
  have H1: "H (l, d) \<le> SPECT
      (emb (\<lambda>x. x = (?l1, d)) (lift_acost ((c * ttime (mrc l)) *m KMR)))"
    by (rule spec_weaken[OF H costmult_mono_right[OF costs(8)]])
  have E: "?E \<le> SPECT (emb ?Q (lift_acost ((ttime ?eq + (0 + 1)) *m KMR)))"
    if R1: "\<not> ?r1" and R2: "\<not> ?r2"
    apply (rule spec_bindK[OF EQ], hypsubst)
    apply (rule mif_K[OF _ _ costs(10)])
     apply (simp_all only: mop_free_def nres_bind_left_identity)
    by (rule spec_retK; simp only: shape R1 R2 if_True if_False)+
  have B: "MIf ?r2 ?bad ?E \<le> SPECT (emb ?Q (lift_acost ((?j + 1 + 1) *m KMR)))"
    if R1: "\<not> ?r1"
  proof (rule mif_K[OF _ _ costs(10)])
    assume r2: "?r2"
    show "?bad \<le> SPECT (emb ?Q (lift_acost ((?j + 1) *m KMR)))"
      unfolding mop_free_def nres_bind_left_identity by (rule spec_retK) (simp only: shape R1 r2 if_True if_False)
  next
    assume B: "\<not> ?r2"
    show "?E \<le> SPECT (emb ?Q (lift_acost ((?j + 1) *m KMR)))"
      using E[OF R1 B] by (simp only: B if_False add_0_left)
  qed
  have T: "?T \<le> SPECT (emb ?Q (lift_acost ((?z + 2) *m KMR)))"
    if R1: "\<not> ?r1"
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF CP], hypsubst)
     apply (rule spec_bindK[OF SW], hypsubst)
     apply (rule spec_bindK[OF B2], hypsubst)
     apply (rule B[OF R1])
    using R1 by (simp add: add_ac)
  have U: "?U \<le> SPECT (emb ?Q (lift_acost ((ttime (?scan ?l1) + (?z + 2 + 1)) *m KMR)))"
    apply (rule spec_bindK[OF B1], hypsubst)
    apply (rule mif_K[OF _ T costs(10)])
    by (rule spec_retK; simp only: shape if_True)
  have S: "wmround_body TYPE('l) H floor edges n (?s, d) \<le>
      SPECT (emb ?Q (lift_acost ((1 + (c * ttime (mrc l) + (ttime (?scan ?l1) + (?z + 2 + 1)))) *m KMR)))"
    unfolding wmround_body_def prod.case
    apply (rule spec_assertK[OF p])
    apply (rule spec_bindK[OF specc2_K[OF costs(9)]], hypsubst)
    apply (rule spec_bindK[OF H1], hypsubst)
    by (simp only: prod.case; rule U)
  have t: "0 < ttime (mrf ?s)" by (rule mround_tick_pos)
  have w: "ttime (mrc l) \<le> ttime (mrf ?s)"
    unfolding time by (rule order_trans[where y="ttime (mrc l) + ttime (?scan ?l1)"]) simp_all
  have v0: "y + z + 4 \<le> 5 * (x + y + z)" if "0 < x + y + z" for x y z :: nat
    using that by presburger
  have v: "ttime (?scan ?l1) + ?z + 4 \<le> 5 * ttime (mrf ?s)"
    unfolding time by (rule v0[OF t[unfolded time]])
  have wg: "c * ttime (mrc l) \<le> c * ttime (mrf ?s)"
    by (rule mult_le_mono2[OF w])
  have ar: "1 + (x + (y + (z + 2 + 1))) = x + (y + z + 4)" for x y z :: nat
    by presburger
  show ?thesis
    apply (rule spec_moreK[OF S])
    unfolding ar distrib_right by (rule add_le_mono[OF wg v])
qed

text \<open>The potential is the exact counted time remaining from the
  current labels and fuel. Once a result is decided the potential
  is zero. The extra unit of budget pays for the final guard even
  if the initial counted program takes zero steps.\<close>

theorem wmrounds_from_body:
  assumes wf: "wfR2 KM" and gd: "Kmr_guard + cost ''if'' 1 + cost ''call'' 1 \<le> KM"
    and body: "\<And>s. mround_ok s \<Longrightarrow> mround_guard s \<Longrightarrow>
      wmround_body TYPE('l::len2) H floor edges n (s, d) \<le> SPECT
        (emb (\<lambda>s'. s' = (tval (mrf s), d)) (lift_acost ((a * ttime (mrf s)) *m KM)))"
    and init: "length l = n" "\<forall>u<n. floor \<le> l ! u \<and> l ! u \<le> 0"
  shows "wmrounds TYPE('l) H floor edges n fuel l d \<le> SPECT
     (emb (\<lambda>(ok,l',d'). mround_result (ok,l') = tval (mrt fuel l) \<and> d' = d)
       (lift_acost (((a + 1) * ttime (mrt fuel l) + 1) *m KM)))"
proof -
  let ?s0 = "((fuel, True, False, l), d)"
  let ?R = "\<lambda>(ok,l',d'). mround_result (ok,l') = tval (mrt fuel l) \<and> d' = d"
  let ?I = "\<lambda>s. mround_ok (fst s) \<and> mround_answer (fst s) = tval (mrt fuel l) \<and> snd s = d"
  let ?p = "\<lambda>s. ((a + 1) * mround_left (fst s)) *m KM"
  let ?G = "Kmr_guard + cost ''if'' 1 + cost ''call'' 1"
  let ?b = "wmround_body TYPE('l) H floor edges n"
  let ?g = "mround_guard \<circ> fst"
  let ?wg = "wmround_guard \<circ> fst"
  let ?W = "monadic_WHILEIT (\<lambda>_. True) ?wg ?b ?s0"
  have L: "?W \<le> SPECT (emb (\<lambda>s. ?I s \<and> \<not> ?g s) (lift_acost (?p ?s0 + ?G)))"
  proof (rule while_rule[where I="?I" and g="?g" and E="?p" and Cc=Kmr_guard
       and B="\<lambda>s. (a * ttime (mrf (fst s))) *m KM"])
    show "?I ?s0" using init by (simp add: mround_ok_def mround_answer_def)
    show "wfR2 (?p s)" for s by (rule wfR2_costmult[OF wf])
    show "?wg s \<le> SPECT [?g s \<mapsto> lift_acost Kmr_guard]" if "?I s" for s
      by (simp add: wmround_guard_spec)
  next
    fix s assume I: "?I s" and B: "?g s"
    let ?t = "tval (mrf (fst s))"
    let ?D = "(a * ttime (mrf (fst s))) *m KM"
    have go: "mround_guard (fst s)" using B by simp
    have W: "mround_ok (fst s)" using I by simp
    have S: "(fst s, d) = s" using I by (cases s) auto
    have N: "?I (?t, d)" using mround_tick_eq(1)[OF go] mround_tick_ok[OF W go] I by simp
    have p: "mround_left (fst s) = ttime (mrf (fst s)) + mround_left ?t" using mround_tick_eq(2)[OF go] by simp
    have b: "a * ttime (mrf (fst s)) + 1 + (a + 1) * mround_left ?t \<le> (a + 1) * mround_left (fst s)"
      using mround_tick_pos[of mrc floor edges "length vs" "fst s"] unfolding p
      by (simp add: algebra_simps; linarith)
    have "?p (?t, d) + (Kmr_guard + ?D + cost ''if'' 1 + cost ''call'' 1)
       = (1 *m ?G) + (?D + ?p (?t, d))" by (simp add: costmult_one add_ac)
    also have "\<dots> \<le> (1 *m KM) + (?D + ?p (?t, d))"
      by (rule acost_add_mono_nat[OF costmult_mono_right[OF gd] acost_le_refl])
    also have "\<dots> = (a * ttime (mrf (fst s)) + 1 + (a + 1) * mround_left ?t) *m KM"
      by (simp only: fst_conv costmult_add_left add_ac)
    also have "\<dots> \<le> ?p s" by (rule costmult_mono_left[OF b])
    finally have cost: "?p (?t, d) + (Kmr_guard + ?D + cost ''if'' 1 + cost ''call'' 1) \<le> ?p s" .
    have M: "?b s \<le> SPECT (emb (\<lambda>s'. s' = (?t, d)) (lift_acost ?D))" using body[OF W go, unfolded S] .
    show "?b s \<le> SPECT (emb (\<lambda>s'. ?I s' \<and>
        ?p s' + (Kmr_guard + ?D + cost ''if'' 1 + cost ''call'' 1) \<le> ?p s) (lift_acost ?D))"
      by (rule spec_postK[OF M]) (simp only: N cost simp_thms)
  qed
  have R0: "wmrounds TYPE('l) H floor edges n fuel l d \<le> SPECT (emb ?R (lift_acost ((?p ?s0 + ?G) + 0)))"
    unfolding wmrounds_def
  proof (rule spec_bind[OF L])
    fix s assume I: "?I s \<and> \<not> ?g s"
    obtain k active ok ls d' where S: "s = ((k, active, ok, ls), d')" by (cases s) auto
    have q: "?R (ok, ls, d')" using I mround_exit[of "fst s"] unfolding S by auto
    show "(case s of (u, e) \<Rightarrow> (case u of (_, _, ok, l') \<Rightarrow> \<lambda>d'. RETURN (ok, l', d')) e)
        \<le> SPECT (emb ?R (lift_acost 0))"
      unfolding S prod.case by (rule spec_postK[OF ret_spec]) (use q in simp)
  qed
  have R: "wmrounds TYPE('l) H floor edges n fuel l d \<le> SPECT (emb ?R (lift_acost (?p ?s0 + ?G)))"
    using R0 by simp
  have "?p ?s0 + ?G \<le> ?p ?s0 + 1 *m KM"
    by (rule acost_add_mono_nat[OF acost_le_refl]) (use gd in simp)
  also have "\<dots> = ((a + 1) * ttime (mrt fuel l) + 1) *m KM"
    by (simp only: fst_conv mround_left_def prod.case if_True costmult_add_left)
  finally show ?thesis by (rule spec_weaken[OF R])
qed

end

definition Kmr_pass :: "(char list, nat) acost \<Rightarrow> (char list, nat) acost" where
  "Kmr_pass C = (blk_mbelow + for_it_cost) + ((blk_msweep + for_it_cost) +
      ((mop_array_nth_cost + mop_array_upd_cost + for_it_cost) + ((blk_meq + for_it_cost) +
      ((cost'_narray_new 1 + for_exit_cost) + C))))"

definition Kmr_all :: "(char list, nat) acost \<Rightarrow> (char list, nat) acost" where
  "Kmr_all C = (blk_meq_test + Kmr_pass C) + (cost ''sub'' 1 +
    (cost ''if'' 1 + (Kmr_guard + cost ''if'' 1 + cost ''call'' 1)))"

lemma Kmr_all_parts:
  "blk_meq_test + Kmr_pass C \<le> Kmr_all C" "Kmr_pass C \<le> Kmr_all C"
  "cost ''sub'' 1 \<le> Kmr_all C" "cost ''if'' 1 \<le> Kmr_all C"
  "Kmr_guard + cost ''if'' 1 + cost ''call'' 1 \<le> Kmr_all C"
proof -
  show "blk_meq_test + Kmr_pass C \<le> Kmr_all C" unfolding Kmr_all_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
  show "Kmr_pass C \<le> Kmr_all C" unfolding Kmr_all_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
  show "cost ''sub'' 1 \<le> Kmr_all C" unfolding Kmr_all_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
  show "cost ''if'' 1 \<le> Kmr_all C" unfolding Kmr_all_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
  show "Kmr_guard + cost ''if'' 1 + cost ''call'' 1 \<le> Kmr_all C" unfolding Kmr_all_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
qed

lemma Kmr_pass_parts:
  "blk_mbelow + for_it_cost \<le> 2 *m Kmr_pass C"
  "blk_msweep + for_it_cost \<le> 4 *m Kmr_pass C"
  "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kmr_pass C"
  "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m Kmr_pass C"
  "blk_meq + for_it_cost \<le> 2 *m Kmr_pass C" "for_exit_cost \<le> 1 *m Kmr_pass C"
  "C \<le> Kmr_pass C"
proof -
  have L: "blk_mbelow + for_it_cost \<le> Kmr_pass C"
    "blk_msweep + for_it_cost \<le> Kmr_pass C"
    "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> Kmr_pass C"
    "blk_meq + for_it_cost \<le> Kmr_pass C" "for_exit_cost \<le> Kmr_pass C"
    "cost'_narray_new 1 + for_exit_cost \<le> Kmr_pass C"
    "C \<le> Kmr_pass C"
  proof -
    show "blk_mbelow + for_it_cost \<le> Kmr_pass C" unfolding Kmr_pass_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
    show "blk_msweep + for_it_cost \<le> Kmr_pass C" unfolding Kmr_pass_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
    show "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> Kmr_pass C" unfolding Kmr_pass_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
    show "blk_meq + for_it_cost \<le> Kmr_pass C" unfolding Kmr_pass_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
    show "for_exit_cost \<le> Kmr_pass C" unfolding Kmr_pass_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
    show "cost'_narray_new 1 + for_exit_cost \<le> Kmr_pass C" unfolding Kmr_pass_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
    show "C \<le> Kmr_pass C" unfolding Kmr_pass_def by (fast intro: acost_le_refl acost_le_add_left_trans acost_le_add_right_trans)
  qed
  show "blk_mbelow + for_it_cost \<le> 2 *m Kmr_pass C" by (rule le_nK[OF L(1)]) simp
  show "blk_msweep + for_it_cost \<le> 4 *m Kmr_pass C" by (rule le_nK[OF L(2)]) simp
  show "mop_array_nth_cost + mop_array_upd_cost + for_it_cost \<le> 1 *m Kmr_pass C" using L(3) by (simp only: costmult_one)
  have A: "cost'_narray_new n \<le> (n + 1) *m cost'_narray_new 1"
    by (rule narray_new_K[OF acost_le_refl])
  have B: "for_exit_cost \<le> (n + 1) *m for_exit_cost" by (rule le_nK[OF acost_le_refl]) simp
  have "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m cost'_narray_new 1 + (n + 1) *m for_exit_cost"
    by (rule acost_add_mono_nat[OF A B])
  also have "\<dots> = (n + 1) *m (cost'_narray_new 1 + for_exit_cost)"
    by (simp only: costmult_add_distrib)
  also have "\<dots> \<le> (n + 1) *m Kmr_pass C" by (rule costmult_mono_right[OF L(6)])
  finally show "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m Kmr_pass C" .
  show "blk_meq + for_it_cost \<le> 2 *m Kmr_pass C" by (rule le_nK[OF L(4)]) simp
  show "for_exit_cost \<le> 1 *m Kmr_pass C" using L(5) by (simp only: costmult_one)
  show "C \<le> Kmr_pass C" by (rule L(7))
qed

lemma wfR2_Kmr_all:
  "wfR2 C \<Longrightarrow> wfR2 (Kmr_all C)"
  unfolding Kmr_all_def Kmr_pass_def Kmr_guard_def blk_meq_test_def blk_mbelow_def
    blk_msweep_def blk_mmin_def blk_meq_def for_it_cost_def for_exit_cost_def
  by simp

context merge_graph
begin

lemma mround_edge_bounds:
  "(u, v, w) \<in> set edges \<Longrightarrow> u < n \<and> v < n \<and> mag w \<le> mag cst"
  using cost_mag by (auto simp: edges_def)

theorem wmrounds_spec:
  assumes wf: "wfR2 C" and B: "mconst B" "B < max_snat LENGTH('l::len2)"
    and nfit: "n < max_snat LENGTH('l)" "length edges < max_snat LENGTH('l)"
    and H: "\<And>ls. length ls = n \<Longrightarrow> (\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0) \<Longrightarrow>
      H (ls,d) \<le> SPECT (emb (\<lambda>x. x = (tval (mrc ls),d)) (lift_acost (ttime (mrc ls) *m C)))"
    and init: "length l = n" "\<forall>u<n. floor \<le> l ! u \<and> l ! u \<le> 0"
  shows "wmrounds TYPE('l) H floor edges n fuel l d \<le> SPECT
     (emb (\<lambda>(ok,l',d'). mround_result (ok,l') = tval (mrt fuel l) \<and> d' = d)
       (lift_acost (((1 + 5 + 1) * ttime (mrt fuel l) + 1) *m Kmr_all C)))"
proof (rule wmrounds_from_body[OF wfR2_Kmr_all[OF wf] Kmr_all_parts(5) _ init])
  fix s assume w: "mround_ok s" and g: "mround_guard s"
  obtain k a ok ls where S: "s = (k,a,ok,ls)" by (cases s) auto
  have A: "a" using g by (simp add: S mround_guard_def)
  have len: "length ls = n" and rng: "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0"
    using w A by (simp_all add: S mround_ok_def)
  have HC: "H (ls,d) \<le> SPECT (emb (\<lambda>x. x = (tval (mrc ls),d))
      (lift_acost ((1 * ttime (mrc ls)) *m Kmr_pass C)))"
    unfolding mult_1 by (rule spec_weaken[OF H[OF len rng] costmult_mono_right[OF Kmr_pass_parts(7)]])
  have ED: "u < n \<and> v < n" if "(u,v,w') \<in> set edges" for u v w'
    using mround_edge_bounds[OF that] by simp
  have FIT: "tval (mrc ls) ! u + w' \<in> sints LENGTH('l)" if e: "(u,v,w') \<in> set edges" for u v w'
  proof -
    let ?ls = "tval (mrc ls)"
    have L: "length ?ls = n" using closure_props[OF len rng] rclosure_spec(1)[OF len rng] by simp
    have um: "?ls ! u \<in> set ?ls" using ED[OF e] L by (simp add: nth_mem)
    have lm: "mag (?ls ! u) \<le> 4 * n + 12 * K + 1"
      using mag_list_elem[OF um] rclosure_mag(2)[OF len rng B(1)] by (rule order_trans)
    have wm: "mag w' \<le> mag cst" using mround_edge_bounds[OF e] by simp
    have a: "\<bar>?ls ! u\<bar> \<le> int (4 * n + 12 * K + 1)" using lm by (simp only: mag_int_def nat_le_iff)
    have b: "\<bar>w'\<bar> \<le> int (mag cst)" using wm by (simp only: mag_int_def nat_le_iff)
    have Bz: "int (4 * n + 12 * K + 1 + mag cst) \<le> int B"
      using B(1) by (simp add: mconst_def)
    have "\<bar>?ls ! u + w'\<bar> < int (max_snat LENGTH('l))"
      using abs_triangle_ineq[of "?ls ! u" w'] a b Bz B(2) by (simp; linarith)
    then show ?thesis by (rule wsints)
  qed
  have BODY: "wmround_body TYPE('l) H floor edges n (s, d) \<le> SPECT
        (emb (\<lambda>s'. s' = (tval (mrf s), d)) (lift_acost (((1 + 5) * ttime (mrf s)) *m Kmr_all C)))"
    unfolding S
    apply (rule wmround_body_from_closure[where c=1 and KM="Kmr_pass C"])
    by (rule HC w[unfolded S] g[unfolded S] nfit Kmr_pass_parts Kmr_all_parts | erule ED FIT)+
  show "wmround_body TYPE('l) H floor edges n (s, d) \<le> SPECT
    (emb (\<lambda>s'. s' = (tval (mrf s), d)) (lift_acost (((1 + 5) * ttime (mrf s)) *m Kmr_all C)))" by (rule BODY)
qed

end

subsection \<open>Placing the copies of a child\<close>

text \<open>One loop emits the original vertex, the child number, and the shifted
  potential into their final positions. The caller reserves the destination
  arrays and computes the shift once per child.\<close>

type_synonym copy_arrays = "nat list \<times> nat list \<times> int list"

definition wcp_body :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> copy_arrays \<Rightarrow> (copy_arrays, ecost) nrest" where
  "wcp_body TY ix vs ys c b sh k a = (case a of (og, cg, os) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth vs k;
     u \<leftarrow> mop_array_nth ix v;
     y \<leftarrow> mop_array_nth ys k;
     ASSERT (b + k < max_snat LENGTH('l) \<and> sh + y \<in> sints LENGTH('l));
     i \<leftarrow> SPECc2 ''add'' (+) b k;
     z \<leftarrow> SPECc2 ''add'' (+) sh y;
     og \<leftarrow> mop_array_upd og i u;
     cg \<leftarrow> mop_array_upd cg i c;
     os \<leftarrow> mop_array_upd os i z;
     RETURN (og, cg, os) })"

definition wcp_child :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> copy_arrays \<Rightarrow> (copy_arrays, ecost) nrest" where
  "wcp_child TY ix vs ys c b sh n a = wfor TY 0 n (wcp_body TY ix vs ys c b sh) a"

abbreviation "cpnat_assn TY \<equiv> array_assn (snat_assn' TY)"
abbreviation "cpint_assn TY \<equiv> array_assn (sint_assn' TY)"
abbreviation "cpas_assn TY \<equiv> cpnat_assn TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpint_assn TY"

sepref_register "wcp_body TYPE('l::len2)" "wcp_child TYPE('l::len2)"

sepref_def wcp_body_impl is "uncurry7 (PR_CONST (wcp_body TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpint_assn TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpas_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a cpas_assn TYPE('l)"
  unfolding PR_CONST_def wcp_body_def
  by sepref

sepref_def wcp_child_impl is "uncurry7 (PR_CONST (wcp_child TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (cpnat_assn TYPE('l))\<^sup>k *\<^sub>a (cpint_assn TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (sint_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpas_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a cpas_assn TYPE('l)"
  unfolding PR_CONST_def wcp_child_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition blk_cp :: "(char list, nat) acost" where
  "blk_cp = mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost + cost ''add'' 1 + cost ''add'' 1 +
    mop_array_upd_cost + mop_array_upd_cost + mop_array_upd_cost"

lemma wfR2_blk_cp: "wfR2 blk_cp" unfolding blk_cp_def by simp

lemma wcp_body_spec:
  assumes k: "k < length vs" "vs ! k < length ix" "k < length ys"
    and out: "b + k < length og" "b + k < length cg" "b + k < length os"
    and fit: "b + k < max_snat LENGTH('l::len2)" "sh + ys ! k \<in> sints LENGTH('l)"
  shows "wcp_body TYPE('l) ix vs ys c b sh k (og, cg, os) \<le> SPECT (emb
    (\<lambda>r. r = (og[b + k := ix ! (vs ! k)], cg[b + k := c], os[b + k := sh + ys ! k]))
    (lift_acost blk_cp))"
  unfolding wcp_body_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_cp_def lift_acost_propagate lift_acost_cost)?, sc_solve,
     (simp add: sym_cost_simps lift_acost_zero)?) | (use k out fit in simp; fail))+
  done

definition cp_segment :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "cp_segment b xs a = take b a @ xs @ drop (b + length xs) a"

lemma cp_segment_empty [simp]: "cp_segment b [] a = a"
  by (simp add: cp_segment_def)

lemma cp_segment_length:
  "b + length xs \<le> length a \<Longrightarrow> length (cp_segment b xs a) = length a"
  by (simp add: cp_segment_def)

lemma cp_segment_snoc:
  assumes h: "b + length xs < length a"
  shows "(cp_segment b xs a)[b + length xs := x] = cp_segment b (xs @ [x]) a"
proof -
  have l: "length (take b a @ xs) = b + length xs" using h by simp
  have d: "drop (b + length xs) a = a ! (b + length xs) # drop (Suc (b + length xs)) a"
    using h by (rule Cons_nth_drop_Suc[symmetric])
  show ?thesis unfolding cp_segment_def
    using h l d by (simp add: list_update_append add.assoc)
qed

lemma cp_segment_append:
  assumes h: "b + length xs + length ys \<le> length a"
  shows "cp_segment (b + length xs) ys (cp_segment b xs a) = cp_segment b (xs @ ys) a"
proof -
  have b: "length (take b a @ xs) = b + length xs" using h by simp
  have t: "take (b + length xs) (cp_segment b xs a) = take b a @ xs"
    unfolding cp_segment_def append_assoc[symmetric] using b by simp
  have d: "drop (b + length xs + length ys) (cp_segment b xs a) = drop (b + length xs + length ys) a"
    unfolding cp_segment_def append_assoc[symmetric] using b by (simp add: drop_append drop_drop add_ac)
  show ?thesis unfolding cp_segment_def[of "b + length xs" ys] t d
    by (simp add: cp_segment_def add.assoc)
qed

definition cp_store :: "nat \<Rightarrow> copy_arrays \<Rightarrow> copy_arrays \<Rightarrow> copy_arrays" where
  "cp_store b ins outs = (case ins of (vs, cs, ys) \<Rightarrow> case outs of (og, cg, os) \<Rightarrow>
    (cp_segment b vs og, cp_segment b cs cg, cp_segment b ys os))"

lemma wcp_child_spec:
  assumes len: "n = length vs" "n = length ys"
    and out: "b + n \<le> length og" "b + n \<le> length cg" "b + n \<le> length os"
    and fit: "b + n < max_snat LENGTH('l::len2)"
    and ix: "\<forall>v \<in> set vs. v < length ix"
    and si: "\<forall>y \<in> set ys. sh + y \<in> sints LENGTH('l)"
  shows "wcp_child TYPE('l) ix vs ys c b sh n (og, cg, os) \<le> SPECT (emb
    (\<lambda>r. r = cp_store b (map ((!) ix) vs, replicate n c, map ((+) sh) ys) (og, cg, os))
    (lift_acost (n *m (blk_cp + for_it_cost) + for_exit_cost)))"
proof -
  let ?vs = "\<lambda>k. map ((!) ix) (take k vs)"
  let ?ys = "\<lambda>k. map ((+) sh) (take k ys)"
  let ?O = "\<lambda>k. cp_segment b (?vs k) og"
  let ?C = "\<lambda>k. cp_segment b (replicate k c) cg"
  let ?S = "\<lambda>k. cp_segment b (?ys k) os"
  let ?I = "\<lambda>k r. r = (?O k, ?C k, ?S k)"
  have W: "wfor TYPE('l) 0 n (wcp_body TYPE('l) ix vs ys c b sh) (og, cg, os)
      \<le> SPECT (emb (?I n)
        (lift_acost (sum_list (map (\<lambda>_. blk_cp + for_it_cost) [0..<n]) + for_exit_cost)))"
  proof (rule wfor_rule[where I = ?I and C = "\<lambda>_. blk_cp"])
    show "0 \<le> n" by simp
    show "n < max_snat LENGTH('l)" using fit by simp
    show "?I 0 (og, cg, os)" by simp
    show "wfR2 blk_cp" by (rule wfR2_blk_cp)
  next
    fix k r assume "0 \<le> k" and k: "k < n" and r: "?I k r"
    have k': "k < length vs" "vs ! k < length ix" "k < length ys"
      using len k ix by auto
    have fits: "b + k < max_snat LENGTH('l)" "sh + ys ! k \<in> sints LENGTH('l)"
      using fit k k'(3) si by auto
    have l: "length (?vs k) = k" "length (?ys k) = k" using len k by simp_all
    have bo: "b + k < length og" "b + k < length cg" "b + k < length os"
      using k out by linarith+
    have b_le: "b + length (?vs k) \<le> length og" "b + length (replicate k c) \<le> length cg"
      "b + length (?ys k) \<le> length os"
      using less_imp_le[OF bo(1)] less_imp_le[OF bo(2)] less_imp_le[OF bo(3)] l by simp_all
    have lo: "b + k < length (?O k)" "b + k < length (?C k)" "b + k < length (?S k)"
      using bo by (simp_all only: cp_segment_length[OF b_le(1)] cp_segment_length[OF b_le(2)] cp_segment_length[OF b_le(3)])
    have vo: "(?O k)[b + k := ix ! (vs ! k)] = ?O (Suc k)"
      using cp_segment_snoc[of b "?vs k" og "ix ! (vs ! k)"] bo(1) l(1) k'(1)
      by (simp add: take_Suc_conv_app_nth)
    have co: "(?C k)[b + k := c] = ?C (Suc k)"
      using cp_segment_snoc[of b "replicate k c" cg c] bo(2)
      by (simp add: replicate_append_same)
    have so: "(?S k)[b + k := sh + ys ! k] = ?S (Suc k)"
      using cp_segment_snoc[of b "?ys k" os "sh + ys ! k"] bo(3) l(2) k'(3)
      by (simp add: take_Suc_conv_app_nth)
    show "wcp_body TYPE('l) ix vs ys c b sh k r \<le> SPECT (emb (?I (Suc k)) (lift_acost blk_cp))"
      unfolding r using wcp_body_spec[OF k' lo fits, where c = c] by (simp only: vo co so)
  qed
  have same: "take n vs = vs" "take n ys = ys" using len by simp_all
  show ?thesis using W unfolding same wcp_child_def cp_store_def
    by (simp add: sum_list_const_acost)
qed

context merge_graph
begin

lemma wcp_cpass_child:
  assumes len: "n0 = length cv" "n0 = length cy"
    and out: "b + n0 \<le> length og" "b + n0 \<le> length cg" "b + n0 \<le> length os"
    and fit: "b + n0 < max_snat LENGTH('l::len2)"
    and ix: "\<forall>v \<in> set cv. v < length index"
    and si: "\<forall>y \<in> set cy. (2 * int (b + n0) + 2 * int (Suc j)) + y \<in> sints LENGTH('l)"
  shows "wcp_child TYPE('l) index cv cy j b (2 * int (b + n0) + 2 * int (Suc j)) n0 (og, cg, os)
    \<le> SPECT (emb (\<lambda>r. r = cp_store b (cpass j b [(cv, cy)]) (og, cg, os))
      (lift_acost (n0 *m (blk_cp + for_it_cost) + for_exit_cost)))"
  using wcp_child_spec[OF len out fit ix si, of j]
  by (simp add: Let_def len(1))

lemma wcp_model_child:
  assumes j: "j < m" and fit: "2 * K + 2 * m < max_snat LENGTH('l::len2)"
    and size: "length og = K" "length cg = K" "length os = K"
  shows "wcp_child TYPE('l) index (cvs j) (cys j) j (base j) (shift j) (length (cvs j)) (og, cg, os)
    \<le> SPECT (emb (\<lambda>r. r = cp_store (base j) (cpass j (base j) [(cvs j, cys j)]) (og, cg, os))
      (lift_acost (length (cvs j) *m (blk_cp + for_it_cost) + for_exit_cost)))"
proof -
  have cylen: "length (cvs j) = length (cys j)" using ch[OF j] by simp
  have l: "base j + length (cvs j) \<le> K" using base_le[OF j] len_orig by simp
  have out: "base j + length (cvs j) \<le> length og" "base j + length (cvs j) \<le> length cg"
    "base j + length (cvs j) \<le> length os" using l size by simp_all
  have f: "base j + length (cvs j) < max_snat LENGTH('l)" using l fit by linarith
  have ix: "\<forall>v \<in> set (cvs j). v < length index" using ch[OF j] vsN idx_len by auto
  have sh: "shift j = 2 * int (base j + length (cvs j)) + 2 * int (Suc j)" by (simp add: shift_base base_Suc)
  have si: "\<forall>y \<in> set (cys j). shift j + y \<in> sints LENGTH('l)"
  proof (intro ballI)
    fix y assume y: "y \<in> set (cys j)"
    then obtain i where i: "i < length (cvs j)" "y = cys j ! i"
      by (auto simp: in_set_conv_nth cylen[symmetric])
    have yy: "- 2 * int (length (cvs j)) \<le> y" "y \<le> 0" using cy[OF j i(1)] i(2) by simp_all
    have lo: "0 \<le> shift j + y" using yy(1) shift_pos[of j] by linarith
    have hi: "shift j + y \<le> int (2 * K + 2 * m)" using shift_le_total[OF j] total_shift_eq yy(2) by linarith
    have "\<bar>shift j + y\<bar> < int (max_snat LENGTH('l))" using lo hi fit by simp
    then show "shift j + y \<in> sints LENGTH('l)"
      by (simp add: min_sint_def max_sint_def max_snat_def abs_less_iff)
  qed
  show ?thesis using wcp_cpass_child[OF refl cylen out f ix, of j] si
    by (simp only: sh)
qed

end

subsection \<open>The copy-building prefix invariant\<close>

definition cp_join :: "copy_arrays \<Rightarrow> copy_arrays \<Rightarrow> copy_arrays" where
  "cp_join x y = (fst x @ fst y, fst (snd x) @ fst (snd y), snd (snd x) @ snd (snd y))"

lemma cp_store_parts:
  "cp_store b x y = (cp_segment b (fst x) (fst y), cp_segment b (fst (snd x)) (fst (snd y)),
    cp_segment b (snd (snd x)) (snd (snd y)))"
  unfolding cp_store_def by (simp add: split_beta)

lemma cp_store_extend:
  assumes len: "length (fst x) = d" "length (fst (snd x)) = d" "length (snd (snd x)) = d"
    and out: "b + d + length (fst y) \<le> length (fst a)" "b + d + length (fst (snd y)) \<le> length (fst (snd a))"
      "b + d + length (snd (snd y)) \<le> length (snd (snd a))"
  shows "cp_store (b + d) y (cp_store b x a) = cp_store b (cp_join x y) a"
proof -
  have s: "b + length (fst x) + length (fst y) \<le> length (fst a)"
    "b + length (fst (snd x)) + length (fst (snd y)) \<le> length (fst (snd a))"
    "b + length (snd (snd x)) + length (snd (snd y)) \<le> length (snd (snd a))"
    using out by (simp_all only: len)
  show ?thesis
    unfolding cp_store_parts cp_join_def fst_conv snd_conv
    using cp_segment_append[OF s(1)] cp_segment_append[OF s(2)] cp_segment_append[OF s(3)]
    by (simp only: len)
qed

context merge_graph
begin

lemma cpass_append:
  "cpass j b (xs @ ys) = cp_join (cpass j b xs)
    (cpass (j + length xs) (b + sum_list (map (length \<circ> fst) xs)) ys)"
  by (induction xs arbitrary: j b) (simp_all add: cp_join_def Let_def add_ac comp_def)

lemma cpass_lengths:
  assumes len: "\<forall>p \<in> set xs. length (snd p) = length (fst p)"
  shows "length (fst (cpass j b xs)) = sum_list (map (length \<circ> fst) xs)"
    "length (fst (snd (cpass j b xs))) = sum_list (map (length \<circ> fst) xs)"
    "length (snd (snd (cpass j b xs))) = sum_list (map (length \<circ> fst) xs)"
  using len by (induction xs arbitrary: j b) (auto simp: Let_def comp_def)

lemma prefix_children_len:
  assumes j: "j \<le> m"
  shows "sum_list (map (length \<circ> fst) (take j children)) = base j"
proof -
  have "map (\<lambda>i. length (cvs i)) [0..<j] = map (length \<circ> fst) (take j children)"
    using j by (intro nth_equalityI) (simp_all add: m_def cvs_def)
  then show ?thesis by (simp add: base_def)
qed

lemma cpass_prefix_lengths:
  assumes j: "j \<le> m"
  shows "length (fst (cpass 0 0 (take j children))) = base j"
    "length (fst (snd (cpass 0 0 (take j children)))) = base j"
    "length (snd (snd (cpass 0 0 (take j children)))) = base j"
proof -
  have len: "\<forall>p \<in> set (take j children). length (snd p) = length (fst p)"
  proof (intro ballI)
    fix p assume "p \<in> set (take j children)"
    then obtain i where i: "i < length (take j children)" "p = take j children ! i"
      by (auto simp: in_set_conv_nth)
    have im: "i < m" using i by (simp add: m_def)
    have p: "p = children ! i" using i by simp
    show "length (snd p) = length (fst p)" using ch[OF im] by (simp add: p cvs_def cys_def)
  qed
  show "length (fst (cpass 0 0 (take j children))) = base j"
    "length (fst (snd (cpass 0 0 (take j children)))) = base j"
    "length (snd (snd (cpass 0 0 (take j children)))) = base j"
    using cpass_lengths[OF len, of 0 0] by (simp_all only: prefix_children_len[OF j])
qed

lemma cp_store_prefix_step:
  assumes j: "j < m"
    and size: "length (fst a) = K" "length (fst (snd a)) = K" "length (snd (snd a)) = K"
    and p: "p = cp_store 0 (cpass 0 0 (take j children)) a"
  shows "cp_store (base j) (cpass j (base j) [children ! j]) p =
    cp_store 0 (cpass 0 0 (take (Suc j) children)) a"
proof -
  let ?x = "cpass 0 0 (take j children)"
  let ?y = "cpass j (base j) [children ! j]"
  have js: "j \<le> m" using j by simp
  have n: "j < length children" using j by (simp add: m_def)
  have one: "length (snd (children ! j)) = length (fst (children ! j))"
    using ch[OF j] by (simp add: cvs_def cys_def)
  have xs: "length (fst ?x) = base j" "length (fst (snd ?x)) = base j" "length (snd (snd ?x)) = base j"
    by (rule cpass_prefix_lengths[OF js])+
  have ys: "length (fst ?y) = length (cvs j)" "length (fst (snd ?y)) = length (cvs j)"
    "length (snd (snd ?y)) = length (cvs j)" using one by (simp_all add: Let_def cvs_def)
  have out: "0 + base j + length (fst ?y) \<le> length (fst a)"
    "0 + base j + length (fst (snd ?y)) \<le> length (fst (snd a))"
    "0 + base j + length (snd (snd ?y)) \<le> length (snd (snd a))"
    using base_le[OF j] by (simp_all only: ys size len_orig add_0)
  have "cp_store (base j) ?y p = cp_store 0 (cp_join ?x ?y) a"
    using cp_store_extend[OF xs out] by (simp add: p)
  also have "cp_join ?x ?y = cpass 0 0 (take (Suc j) children)"
    by (simp add: take_Suc_conv_app_nth[OF n] cpass_append prefix_children_len[OF js] n)
  finally show ?thesis .
qed

lemma cp_store_prefix_empty: "cp_store 0 (cpass 0 0 (take 0 children)) a = a"
  by (simp add: cp_store_parts prod.expand)

lemma cp_store_prefix_full:
  assumes size: "length (fst a) = K" "length (fst (snd a)) = K" "length (snd (snd a)) = K"
  shows "cp_store 0 (cpass 0 0 (take m children)) a = (orig, col, off)"
proof -
  have s: "take m children = children" by (simp add: m_def)
  have length: "length orig = K" "length col = K" "length off = K" by (simp_all add: K_def[symmetric] len_col len_off)
  show ?thesis unfolding s cpass_all cp_store_parts cp_segment_def fst_conv snd_conv
    using length size by simp
qed

text \<open>The wrapper carries the length of the prefix while it fills the arrays.
  A client supplies the child iteration (including how its two input arrays are
  obtained). The loop rule composes the per-child vector costs without charging
  every child for the largest child.\<close>

lemma wcp_for_prefix:
  fixes C :: "nat \<Rightarrow> (char list, nat) acost"
  assumes fit: "m < max_snat LENGTH('l::len2)"
    and size: "length (fst a) = K" "length (fst (snd a)) = K" "length (snd (snd a)) = K"
    and fc: "\<And>j. wfR2 (C j)"
    and child: "\<And>j. j < m \<Longrightarrow>
      body j (base j, cp_store 0 (cpass 0 0 (take j children)) a) \<le> SPECT (emb
      (\<lambda>r. r = (base (Suc j), cp_store 0 (cpass 0 0 (take (Suc j) children)) a))
      (lift_acost (C j)))"
  shows "wfor TYPE('l) 0 m body (0, a) \<le> SPECT (emb
    (\<lambda>r. r = (K, tval (tcp 0 0 0 children)))
    (lift_acost (sum_list (map (\<lambda>j. C j + for_it_cost) [0..<m]) + for_exit_cost)))"
proof -
  let ?I = "\<lambda>j r. r = (base j, cp_store 0 (cpass 0 0 (take j children)) a)"
  have L: "wfor TYPE('l) 0 m body (0, a) \<le> SPECT (emb (?I m)
    (lift_acost (sum_list (map (\<lambda>j. C j + for_it_cost) [0..<m]) + for_exit_cost)))"
  proof (rule wfor_rule[where I = ?I and C = C, OF _ fit])
    show "0 \<le> m" by simp
    show "?I 0 (0, a)" by (simp add: base_def cp_store_parts prod.expand)
    show "wfR2 (C j)" for j by (rule fc)
  next
    fix j r assume "0 \<le> j" and j: "j < m" and r: "?I j r"
    show "body j r \<le> SPECT (emb (?I (Suc j)) (lift_acost (C j)))"
      unfolding r by (rule child[OF j])
  qed
  have val: "tval (tcp 0 0 0 children) = (orig, col, off)" by (simp only: tcp_all tick_simps cpass_all)
  show ?thesis using L by (simp only: len_orig[symmetric] cp_store_prefix_full[OF size] val)
qed

end

subsection \<open>Preparing the next child shift\<close>

text \<open>Keeping the prefix length as a word avoids recomputing the prefix sum.
  The conversion of its nonnegative doubled shift to a signed word changes no bits.\<close>

definition wcp_int :: "nat \<Rightarrow> (int, ecost) nrest" where
  "wcp_int x = RETURN (int x)"

lemma wcp_int_hnr[sepref_fr_rules]: "(\<lambda>x. return x, wcp_int)
    \<in> (snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding wcp_int_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

sepref_register wcp_int

definition wcp_shift :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int, ecost) nrest" where
  "wcp_shift TY b n j = doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> b + n < max_snat LENGTH('l)
       \<and> b + n + j < max_snat LENGTH('l) \<and> Suc (b + n + j) < max_snat LENGTH('l)
       \<and> 2 * Suc (b + n + j) < max_snat LENGTH('l));
     b' \<leftarrow> SPECc2 ''add'' (+) b n;
     t \<leftarrow> SPECc2 ''add'' (+) b' j;
     t' \<leftarrow> SPECc2 ''add'' (+) t 1;
     d \<leftarrow> SPECc2 ''mul'' (*) 2 t';
     sh \<leftarrow> wcp_int d;
     RETURN (b', sh) }"

sepref_register "wcp_shift TYPE('l::len2)"

sepref_def wcp_shift_impl is "uncurry2 (PR_CONST (wcp_shift TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l)"
  unfolding PR_CONST_def wcp_shift_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

definition blk_cp_shift :: "(char list, nat) acost" where
  "blk_cp_shift = cost ''add'' 3 + cost ''mul'' 1"

lemma wfR2_blk_cp_shift: "wfR2 blk_cp_shift" by (simp add: blk_cp_shift_def)

lemma wcp_shift_bounds:
  "2 * Suc (b + n + j) < T \<Longrightarrow> 2 < T \<and> b + n < T \<and> b + n + j < T
    \<and> Suc (b + n + j) < T \<and> 2 * Suc (b + n + j) < T"
  for b n j T :: nat
  by presburger

lemma wcp_shift_spec:
  assumes fit: "2 * Suc (b + n + j) < max_snat LENGTH('l::len2)"
  shows "wcp_shift TYPE('l) b n j \<le> SPECT (emb
    (\<lambda>r. r = (b + n, 2 * int (b + n) + 2 * int (Suc j)))
    (lift_acost blk_cp_shift))"
  unfolding wcp_shift_def wcp_int_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
   apply (rule emb_leI)
    apply (simp add: algebra_simps)
   apply (unfold blk_cp_shift_def lift_acost_propagate lift_acost_cost)
   apply sc_solve
   apply (simp add: sym_cost_simps lift_acost_zero)
  by (rule wcp_shift_bounds[OF fit])

lemma wcp_shift_le:
  "b \<le> K \<Longrightarrow> j < m \<Longrightarrow> 2 * Suc (b + j) \<le> 2 * K + 2 * m"
  for b K j m :: nat
  by presburger

context merge_graph
begin

lemma wcp_shift_graph:
  assumes j: "j < m" and fit: "2 * K + 2 * m < max_snat LENGTH('l::len2)"
  shows "wcp_shift TYPE('l) (base j) (length (cvs j)) j \<le> SPECT (emb
    (\<lambda>r. r = (base (Suc j), shift j)) (lift_acost blk_cp_shift))"
proof -
  have b: "base j + length (cvs j) \<le> K" using base_le[OF j] by (simp add: len_orig)
  have k: "2 * Suc (base j + length (cvs j) + j) \<le> 2 * K + 2 * m"
    by (rule wcp_shift_le[OF b j])
  show ?thesis using wcp_shift_spec[OF le_less_trans[OF k fit]]
    by (simp only: base_Suc shift_base)
qed

end

subsection \<open>Reserving the copy tables\<close>

definition wcp_alloc :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (copy_arrays, ecost) nrest" where
  "wcp_alloc TY k = doN {
     og \<leftarrow> mop_array_new (snat_assn' TY) 0 k;
     cg \<leftarrow> mop_array_new (snat_assn' TY) 0 k;
     os \<leftarrow> mop_array_new (sint_assn' TY) 0 k;
     RETURN (og, cg, os) }"

sepref_register "wcp_alloc TYPE('l::len2)"

sepref_def wcp_alloc_impl is "PR_CONST (wcp_alloc TYPE('l::len2))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a cpas_assn TYPE('l)"
  unfolding PR_CONST_def wcp_alloc_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

lemma wcp_alloc_spec:
  "wcp_alloc TYPE('l::len2) k \<le> SPECT (emb
    (\<lambda>a. a = (replicate k 0, replicate k 0, replicate k 0))
    (lift_acost (cost'_narray_new k + (cost'_narray_new k + cost'_narray_new k))))"
  unfolding wcp_alloc_def mop_array_new_def mop_list_init_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule emb_leI)
   apply simp
  apply (simp add: lift_acost_propagate add_ac)
  by (unfold Autoref_Tagging.PROTECT_def, simp_all)

subsection \<open>Building the copy tables from the owned children\<close>

text \<open>Each occupied entry owns a flat vertex array and a flat signed-label array,
  together with their common length. A pass moves ownership of one entry out of the
  table and restores it after reading. The whole pass consumes the input ownership
  assertion and returns it with the same contents, alongside three newly allocated
  arrays. The caller already knows the number of children and the total number of copies.\<close>

type_synonym cp_child = "nat \<times> nat list \<times> int list"
type_synonym cp_children = "cp_child option list"
type_synonym cp_loop_state = "nat \<times> cp_children \<times> copy_arrays \<times> nat list"

abbreviation "cpc_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a cpnat_assn TY \<times>\<^sub>a cpint_assn TY"
abbreviation "cpcs_assn TY \<equiv> eoarray_assn (cpc_assn TY)"
abbreviation "cpst_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a cpcs_assn TY \<times>\<^sub>a cpas_assn TY \<times>\<^sub>a cpnat_assn TY"

definition cp_child_of :: "(nat list \<times> int list) \<Rightarrow> cp_child" where
  "cp_child_of p = (length (fst p), fst p, snd p)"

abbreviation "cp_children_of chd \<equiv> map (Some \<circ> cp_child_of) chd"

definition wcp_advance :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> cp_loop_state
    \<Rightarrow> (cp_loop_state, ecost) nrest" where
  "wcp_advance TY ix j st = (case st of (b, cs, a, ends) \<Rightarrow> doN {
     (ent, cs) \<leftarrow> mop_oarray_extract cs j;
     (case ent of (n, vs, ys) \<Rightarrow> doN {
       (b', sh) \<leftarrow> wcp_shift TY b n j;
       a \<leftarrow> wcp_child TY ix vs ys j b sh n a;
       cs \<leftarrow> mop_oarray_upd cs j (n, vs, ys);
       ends \<leftarrow> mop_array_upd ends j b';
       RETURN (b', cs, a, ends) }) })"

definition wcp_pass :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> cp_children
    \<Rightarrow> (cp_children \<times> copy_arrays \<times> nat list, ecost) nrest" where
  "wcp_pass TY ix m k cs = doN {
     a \<leftarrow> wcp_alloc TY k;
     ends \<leftarrow> mop_array_new (snat_assn' TY) 0 m;
     (_, cs, a, ends) \<leftarrow> wfor TY 0 m (wcp_advance TY ix) (0, cs, a, ends);
     RETURN (cs, a, ends) }"

sepref_register mop_oarray_upd "wcp_advance TYPE('l::len2)" "wcp_pass TYPE('l::len2)"

sepref_def wcp_advance_impl is "uncurry2 (PR_CONST (wcp_advance TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpst_assn TYPE('l))\<^sup>d
    \<rightarrow>\<^sub>a cpst_assn TYPE('l)"
  unfolding PR_CONST_def wcp_advance_def
  by sepref

sepref_def wcp_pass_impl is "uncurry3 (PR_CONST (wcp_pass TYPE('l::len2)))"
  :: "(cpnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a cpcs_assn TYPE('l) \<times>\<^sub>a cpas_assn TYPE('l) \<times>\<^sub>a cpnat_assn TYPE('l)"
  unfolding PR_CONST_def wcp_pass_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma cp_extract_spec:
  assumes "j < length cs" "cs ! j = Some ent"
  shows "mop_oarray_extract cs j \<le> SPECT (emb (\<lambda>r. r = (ent, cs[j := None]))
    (lift_acost mop_array_nth_cost))"
  unfolding mop_oarray_extract_def mop_eo_extract_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (use assms in simp; fail), (unfold lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (use assms in simp; fail))+
  done

lemma cp_restore_spec:
  assumes "j < length cs" "cs ! j = Some ent"
  shows "mop_oarray_upd (cs[j := None]) j ent \<le> SPECT (emb (\<lambda>r. r = cs)
    (lift_acost mop_array_upd_cost))"
  unfolding mop_oarray_upd_def mop_eo_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule emb_leI)
   apply (simp only: list_update_overwrite assms(2)[symmetric] list_update_id)
  apply simp
  using assms by simp

lemma cp_return_spec: "RETURNT x \<le> SPECT (emb (\<lambda>r. r = x) (lift_acost (0 :: (char list, nat) acost)))"
  by (auto simp: RETURNT_alt le_fun_def emb'_def lift_acost_zero)

definition cp_iter_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "cp_iter_cost n = mop_array_nth_cost + (blk_cp_shift +
    ((n *m (blk_cp + for_it_cost) + for_exit_cost) + (mop_array_upd_cost + (mop_array_upd_cost + 0))))"

abbreviation "cp_copy_cost \<equiv> blk_cp + for_it_cost"

definition cp_child_overhead :: "(char list, nat) acost" where
  "cp_child_overhead = mop_array_nth_cost + blk_cp_shift + for_exit_cost +
    mop_array_upd_cost + mop_array_upd_cost + for_it_cost"

definition tcp_machine_cost :: "nat \<Rightarrow> nat \<Rightarrow> (char list, nat) acost" where
  "tcp_machine_cost k m =
     (cost'_narray_new k + (cost'_narray_new k + cost'_narray_new k)) +
     (cost'_narray_new m + ((k *m cp_copy_cost + m *m cp_child_overhead + for_exit_cost) + 0))"

lemma cp_wfR2_iter_cost: "wfR2 (cp_iter_cost n)"
  unfolding cp_iter_cost_def blk_cp_shift_def blk_cp_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma cp_costmult_one:
  "1 *m (C :: (char list, nat) acost) = C"
  by (cases C) (simp add: costmult_def)

lemma cp_sum_iters:
  "sum_list (map (\<lambda>j. cp_iter_cost (n j) + for_it_cost) js) =
   (sum_list (map n js)) *m cp_copy_cost + length js *m cp_child_overhead"
proof (induction js)
  case Nil
  then show ?case by simp
next
  case (Cons i js)
  have e: "Suc (length js) *m cp_child_overhead =
    cp_child_overhead + length js *m cp_child_overhead"
    using costmult_add_left[of 1 "length js" cp_child_overhead] by (simp add: cp_costmult_one)
  show ?case unfolding list.map list.size sum_list.Cons e costmult_add_left Cons.IH
    unfolding cp_iter_cost_def cp_child_overhead_def by (simp add: add_ac)
qed

definition Kcp_base :: "(char list, nat) acost" where
  "Kcp_base = cost'_narray_new 1 + (cp_copy_cost + (cp_child_overhead + for_exit_cost))"

definition Kcp :: "(char list, nat) acost" where
  "Kcp = 5 *m Kcp_base"

lemma Kcp_parts:
  "cost'_narray_new 1 \<le> Kcp_base" "cp_copy_cost \<le> Kcp_base"
  "cp_child_overhead \<le> Kcp_base" "for_exit_cost \<le> Kcp_base"
  unfolding Kcp_base_def
  by ((rule acost_le_add_nat | rule acost_le_add_left | rule acost_le_trans_nat[OF _ acost_le_add_left])+)+

lemma cp_alloc_linear: "cost'_narray_new n \<le> (n + 1) *m Kcp_base"
proof -
  have "cost'_narray_new n \<le> (n + 1) *m cost'_narray_new 1"
    by (auto simp: less_eq_acost_def cost_def costmult_def plus_acost_alt zero_acost_def)
  also have "... \<le> (n + 1) *m Kcp_base" by (rule costmult_mono_right[OF Kcp_parts(1)])
  finally show ?thesis .
qed

lemma tcp_machine_cost_bound:
  "tcp_machine_cost k m \<le> (8 * k + 4 * m + 1) *m Kcp"
proof -
  let ?B = Kcp_base
  let ?n = "(k + 1) + ((k + 1) + (k + 1)) + ((m + 1) + (k + m + 1))"
  have B: "tcp_machine_cost k m \<le>
    ((k + 1) *m ?B + ((k + 1) *m ?B + (k + 1) *m ?B)) +
    ((m + 1) *m ?B + ((k *m ?B + m *m ?B + 1 *m ?B) + 0))"
    unfolding tcp_machine_cost_def cp_costmult_one
    by (intro acost_add_mono_nat cp_alloc_linear costmult_mono_right Kcp_parts acost_le_refl)
  have "tcp_machine_cost k m \<le> ?n *m ?B" using B by (simp only: costmult_add_left add_0_right)
  also have "... \<le> ((8 * k + 4 * m + 1) * 5) *m ?B"
    by (rule costmult_mono_left) presburger
  finally show ?thesis unfolding Kcp_def costmult_assoc .
qed

context merge_graph
begin

lemma wcp_advance_spec:
  assumes j: "j < m" and fit: "2 * K + 2 * m < max_snat LENGTH('l::len2)"
    and size: "length og = K" "length cg = K" "length os = K" and le: "j < length ends"
  shows "wcp_advance TYPE('l) index j (base j, cp_children_of children, (og, cg, os), ends)
    \<le> SPECT (emb (\<lambda>r. r = (base (Suc j), cp_children_of children,
       cp_store (base j) (cpass j (base j) [children ! j]) (og, cg, os), ends[j := base (Suc j)]))
      (lift_acost (cp_iter_cost (length (cvs j)))))"
proof -
  let ?cs = "cp_children_of children"
  let ?ent = "(length (cvs j), cvs j, cys j)"
  have j': "j < length ?cs" using j by (simp add: m_def)
  have E: "?cs ! j = Some ?ent" using j by (simp add: cp_child_of_def cvs_def cys_def m_def)
  have one: "children ! j = (cvs j, cys j)" by (simp add: cvs_def cys_def prod.expand)
  show ?thesis
    unfolding wcp_advance_def cp_iter_cost_def prod.case one
    apply (rule spec_bind[OF cp_extract_spec[OF j' E]], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bind[OF wcp_shift_graph[OF j fit]], hypsubst)
    apply (simp only: prod.case)
    apply (rule spec_bind[OF wcp_model_child[OF j fit size]], hypsubst)
    apply (rule spec_bind[OF cp_restore_spec[OF j' E]], hypsubst)
    apply (rule spec_bind[OF array_upd_spec[OF le]], hypsubst)
    by (rule cp_return_spec)
qed

definition copy_ends :: "nat list" where
  "copy_ends = map (\<lambda>j. base (Suc j)) [0..<m]"

lemma copy_ends_nth:
  "j < m \<Longrightarrow> copy_ends ! j = base (Suc j)"
  by (simp add: copy_ends_def)

abbreviation "cp_end_prefix j \<equiv> cp_segment 0 (map (\<lambda>i. base (Suc i)) [0..<j]) (replicate m 0)"

lemma cp_end_prefix_len:
  assumes "j \<le> m"
  shows "length (cp_end_prefix j) = m"
  using cp_segment_length[of 0 "map (\<lambda>i. base (Suc i)) [0..<j]" "replicate m 0"] assms by simp

lemma cp_end_prefix_step:
  assumes "j < m"
  shows "(cp_end_prefix j)[j := base (Suc j)] = cp_end_prefix (Suc j)"
  using cp_segment_snoc[of 0 "map (\<lambda>i. base (Suc i)) [0..<j]" "replicate m 0" "base (Suc j)"] assms
  by (simp add: upt_Suc_append)

lemma cp_end_prefix_full: "cp_end_prefix m = copy_ends"
  by (simp add: copy_ends_def cp_segment_def)

lemma wcp_scan_spec:
  assumes fit: "2 * K + 2 * m < max_snat LENGTH('l::len2)"
    and size: "length (fst a) = K" "length (fst (snd a)) = K" "length (snd (snd a)) = K"
  shows "wfor TYPE('l) 0 m (wcp_advance TYPE('l) index) (0, cp_children_of children, a, replicate m 0)
    \<le> SPECT (emb (\<lambda>r. r = (K, cp_children_of children, tval (tcp 0 0 0 children), copy_ends))
      (lift_acost (K *m cp_copy_cost + m *m cp_child_overhead + for_exit_cost)))"
proof -
  let ?cs = "cp_children_of children"
  let ?A = "\<lambda>i. cp_store 0 (cpass 0 0 (take i children)) a"
  let ?I = "\<lambda>i r. r = (base i, ?cs, ?A i, cp_end_prefix i)"
  let ?C = "\<lambda>i. cp_iter_cost (length (cvs i))"
  have fm: "m < max_snat LENGTH('l)" using fit by linarith
  have L: "wfor TYPE('l) 0 m (wcp_advance TYPE('l) index) (0, ?cs, a, replicate m 0)
    \<le> SPECT (emb (?I m) (lift_acost (sum_list (map (\<lambda>i. ?C i + for_it_cost) [0..<m]) + for_exit_cost)))"
  proof (rule wfor_rule[where I = ?I and C = ?C, OF _ fm])
    show "0 \<le> m" by simp
    show "?I 0 (0, ?cs, a, replicate m 0)"
      by (simp add: base_def cp_store_parts prod.expand)
    show "wfR2 (?C i)" for i by (rule cp_wfR2_iter_cost)
  next
    fix j r assume "0 \<le> j" and j: "j < m" and state: "?I j r"
    have jm: "j \<le> m" using j by simp
    have be: "base j \<le> K" using base_le[OF j] len_orig by linarith
    let ?p = "cpass 0 0 (take j children)"
    note p = cpass_prefix_lengths[OF jm]
    have so: "0 + length (fst ?p) \<le> length (fst a)"
      "0 + length (fst (snd ?p)) \<le> length (fst (snd a))"
      "0 + length (snd (snd ?p)) \<le> length (snd (snd a))"
      using be by (simp_all only: p size add_0)
    obtain og cg os where arr: "?A j = (og, cg, os)" by (metis prod.exhaust)
    have length_A: "length (fst (?A j)) = K" "length (fst (snd (?A j))) = K" "length (snd (snd (?A j))) = K"
      unfolding cp_store_parts fst_conv snd_conv
      by (simp_all only: cp_segment_length[OF so(1)] cp_segment_length[OF so(2)] cp_segment_length[OF so(3)] size)
    have out: "length og = K" "length cg = K" "length os = K"
      using length_A unfolding arr by simp_all
    have el: "j < length (cp_end_prefix j)" using j by (simp only: cp_end_prefix_len[OF jm])
    have a': "cp_store (base j) (cpass j (base j) [children ! j]) (og, cg, os) = ?A (Suc j)"
      using cp_store_prefix_step[OF j size arr[symmetric]] .
    show "wcp_advance TYPE('l) index j r \<le> SPECT (emb (?I (Suc j)) (lift_acost (?C j)))"
      using wcp_advance_spec[OF j fit out el] unfolding a' cp_end_prefix_step[OF j] state arr .
  qed
  have v: "tval (tcp 0 0 0 children) = (orig, col, off)" by (simp only: tcp_all tick_simps cpass_all)
  have k: "sum_list (map (\<lambda>j. length (cvs j)) [0..<m]) = K" by (simp only: len_orig base_def)
  show ?thesis using L unfolding cp_sum_iters k length_upt diff_zero cp_store_prefix_full[OF size]
    cp_end_prefix_full len_orig[symmetric] v .
qed

lemma wcp_pass_exact:
  assumes fit: "2 * K + 2 * m < max_snat LENGTH('l::len2)"
  shows "wcp_pass TYPE('l) index m K (cp_children_of children) \<le> SPECT (emb
    (\<lambda>r. r = (cp_children_of children, tval (tcp 0 0 0 children), copy_ends))
    (lift_acost (tcp_machine_cost K m)))"
proof -
  let ?a = "(replicate K (0::nat), replicate K (0::nat), replicate K (0::int))"
  have sz: "length (fst ?a) = K" "length (fst (snd ?a)) = K" "length (snd (snd ?a)) = K" by simp_all
  show ?thesis unfolding wcp_pass_def tcp_machine_cost_def
    apply (rule spec_bind[OF wcp_alloc_spec], hypsubst)
    apply (rule spec_bind[OF array_new_spec], hypsubst)
    apply (rule spec_bind[OF wcp_scan_spec[OF fit sz]], hypsubst)
    apply (simp only: prod.case)
    by (rule cp_return_spec)
qed

lemma wcp_pass_spec:
  assumes fit: "2 * K + 2 * m < max_snat LENGTH('l::len2)"
  shows "wcp_pass TYPE('l) index m K (cp_children_of children) \<le> SPECT (emb
    (\<lambda>r. r = (cp_children_of children, tval (tcp 0 0 0 children), copy_ends))
    (lift_acost (ttime (tcp 0 0 0 children) *m Kcp)))"
  by (rule spec_weaken[OF wcp_pass_exact[OF fit]]) (simp only: tcp_all tick_simps tcp_machine_cost_bound)

lemma wcp_pass_simr:
  "2 * K + 2 * m < max_snat LENGTH('l::len2) \<Longrightarrow>
   simr (\<lambda>r x. r = (cp_children_of children, x, copy_ends)) Kcp
      (tcp 0 0 0 children) (wcp_pass TYPE('l) index m K (cp_children_of children))"
  unfolding simr_def by (rule wcp_pass_spec)

lemmas wcp_pass_llvm = llvm_costed_refinement[
  OF wcp_pass_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wcp_pass_spec]

end

subsection \<open>Scalar and label setup for merge\<close>

definition wmsetup_bounds :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> (int \<times> int \<times> nat, ecost) nrest" where
  "wmsetup_bounds TY n k m = doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 2 * n < max_snat LENGTH('l)
       \<and> k + m < max_snat LENGTH('l) \<and> n + (k + m) < max_snat LENGTH('l)
       \<and> 2 * (n + (k + m)) < max_snat LENGTH('l)
       \<and> 2 * (n + (k + m)) + 1 < max_snat LENGTH('l));
     twice_n \<leftarrow> SPECc2 ''mul'' (*) 2 n;
     km \<leftarrow> SPECc2 ''add'' (+) k m;
     nkm \<leftarrow> SPECc2 ''add'' (+) n km;
     twice_nkm \<leftarrow> SPECc2 ''mul'' (*) 2 nkm;
     nbk \<leftarrow> SPECc2 ''add'' (+) twice_nkm 1;
     i \<leftarrow> wcp_int twice_n;
     j \<leftarrow> wcp_int twice_nkm;
     ASSERT (-i \<in> sints LENGTH('l) \<and> -j \<in> sints LENGTH('l));
     fl \<leftarrow> SPECc2 ''sub'' (-) 0 i;
     lo \<leftarrow> SPECc2 ''sub'' (-) 0 j;
     RETURN (fl, lo, nbk) }"

definition wmsetup_fuel :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wmsetup_fuel TY n bound = doN {
     emp \<leftarrow> SPECc2 ''icmp_eq'' (=) n 0;
     MIf emp (RETURN 1) (doN {
       ASSERT (0 < n);
       cap \<leftarrow> SPECc2 ''sub'' (-) n 1;
       less \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) bound cap;
       q \<leftarrow> MIf less (RETURN bound) (RETURN cap);
       ASSERT (q + 1 < max_snat LENGTH('l));
       SPECc2 ''add'' (+) q 1 }) }"

definition wmsetup_labels :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (int list, ecost) nrest" where
  "wmsetup_labels TY n = mop_array_new (sint_assn' TY) 0 n"

sepref_register "wmsetup_bounds TYPE('l::len2)" "wmsetup_fuel TYPE('l::len2)" "wmsetup_labels TYPE('l::len2)"

sepref_def wmsetup_bounds_impl is "uncurry2 (PR_CONST (wmsetup_bounds TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
    \<rightarrow>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a sint_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wmsetup_bounds_def
  apply (annot_snat_const "TYPE('l)")
  apply (annot_sint_const "TYPE('l)")
  by sepref

sepref_def wmsetup_fuel_impl is "uncurry (PR_CONST (wmsetup_fuel TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wmsetup_fuel_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmsetup_labels_impl is "PR_CONST (wmsetup_labels TYPE('l::len2))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a cpint_assn TYPE('l)"
  unfolding PR_CONST_def wmsetup_labels_def
  apply (annot_sint_const "TYPE('l)")
  by sepref

lemma wmsetup_labels_spec:
  "wmsetup_labels TYPE('l::len2) n \<le> SPECT (emb (\<lambda>a. a = replicate n 0) (lift_acost (cost'_narray_new n)))"
  unfolding wmsetup_labels_def by (rule array_new_spec)

definition blk_msetup_bounds :: "(char list, nat) acost" where
  "blk_msetup_bounds = cost ''mul'' 2 + cost ''add'' 3 + cost ''sub'' 2"

definition blk_msetup_fuel :: "(char list, nat) acost" where
  "blk_msetup_fuel = cost ''icmp_eq'' 1 + cost ''icmp_sle'' 1 + cost ''if'' 2 +
    cost ''sub'' 1 + cost ''add'' 1"

lemma wmsetup_bounds_aux:
  assumes f: "2 * (n + (k + m)) + 1 < (M :: nat)"
  shows "2 * n < M \<and> k + m < M \<and> n + (k + m) < M \<and> 2 * (n + (k + m)) < M"
  using f by presburger

lemma wmsetup_sints:
  "\<bar>x\<bar> < int (max_snat LENGTH('l::len2)) \<Longrightarrow> x \<in> sints LENGTH('l)"
  by (simp add: min_sint_def max_sint_def max_snat_def abs_less_iff)

lemma wmsetup_bounds_spec:
  assumes f: "2 * (n + (k + m)) + 1 < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
  shows "wmsetup_bounds TYPE('l) n k m \<le> SPECT (emb
    (\<lambda>r. r = (- int (2 * n), - int (2 * (n + (k + m))), 2 * (n + (k + m)) + 1))
    (lift_acost blk_msetup_bounds))"
proof -
  have a: "2 * n < max_snat LENGTH('l) \<and> k + m < max_snat LENGTH('l) \<and> n + (k + m) < max_snat LENGTH('l)
    \<and> 2 * (n + (k + m)) < max_snat LENGTH('l)" by (rule wmsetup_bounds_aux[OF f(1)])
  have s: "- int (2 * n) \<in> sints LENGTH('l)" "- int (2 * (n + (k + m))) \<in> sints LENGTH('l)"
    using a by (intro wmsetup_sints; simp)+
  show ?thesis unfolding wmsetup_bounds_def wcp_int_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule emb_leI)
     apply simp
    apply (unfold blk_msetup_bounds_def lift_acost_propagate lift_acost_cost)
    apply sc_solve
    apply (simp add: sym_cost_simps lift_acost_zero)
    using a f s by simp_all
qed

lemma wmsetup_fuel_spec:
  assumes n: "n < max_snat LENGTH('l::len2)"
  shows "wmsetup_fuel TYPE('l) n b \<le> SPECT (emb (\<lambda>r. r = Suc (min b (n - 1))) (lift_acost blk_msetup_fuel))"
proof -
  have cap: "min b (n - 1) + 1 < max_snat LENGTH('l)" if "0 < n"
    using that n min.cobounded2[of b "n - 1"] by linarith
  show ?thesis unfolding wmsetup_fuel_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply ((rule emb_leI, (simp add: min_def; fail), (unfold blk_msetup_fuel_def lift_acost_propagate lift_acost_cost)?,
        sc_solve, (simp add: sym_cost_simps lift_acost_zero)?) |
      (use cap in \<open>simp add: min_def; fail\<close>))+
    done
qed

context merge_graph
begin

lemma wmsetup_bounds_merge:
  assumes fit: "nbk < max_snat LENGTH('l::len2)" "2 < max_snat LENGTH('l)"
  shows "wmsetup_bounds TYPE('l) n K m \<le> SPECT (emb (\<lambda>r. r = (floor, low, nbk))
    (lift_acost blk_msetup_bounds))"
proof -
  have fl: "floor = - int (2 * n)" by (simp add: floor_def)
  have lo: "low = - int (2 * (n + (K + m)))" by (simp add: low_def fl total_shift_eq algebra_simps)
  have nb: "nbk = 2 * (n + (K + m)) + 1" by (simp add: nbk_def lo)
  show ?thesis unfolding fl lo nb
    by (rule wmsetup_bounds_spec[OF fit[unfolded nb]])
qed

end

subsection \<open>Packing merge edges from a flat region array\<close>

definition wmedge_row_flat :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool list
    \<Rightarrow> nat \<Rightarrow> medgelist \<Rightarrow> (medgelist, ecost) nrest" where
  "wmedge_row_flat TY st to eid cst vs idx mb u acc = doN {
     x \<leftarrow> mop_array_nth vs u;
     a \<leftarrow> mop_array_nth st x;
     ASSERT (x + 1 < max_snat LENGTH('l));
     y \<leftarrow> SPECc2 ''add'' (+) x 1;
     b \<leftarrow> mop_array_nth st y;
     wfor TY a b (wmedge_add TY to eid cst idx mb u) acc }"

definition wmedges_flat :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list
    \<Rightarrow> (medgelist, ecost) nrest" where
  "wmedges_flat TY st to eid cst vs idx n mb = doN {
     acc \<leftarrow> mop_dempty (snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a sint_assn' TY) TY;
     wfor TY 0 n (wmedge_row_flat TY st to eid cst vs idx mb) acc }"

sepref_register "wmedge_row_flat TYPE('l::len2)" "wmedges_flat TYPE('l::len2)"

sepref_def wmedge_row_flat_impl is "uncurry8 (PR_CONST (wmedge_row_flat TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a medge_assn TYPE('l)"
  unfolding PR_CONST_def wmedge_row_flat_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmedges_flat_impl is "uncurry7 (PR_CONST (wmedges_flat TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k
      *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn bool1_assn)\<^sup>k \<rightarrow>\<^sub>a medge_assn TYPE('l)"
  unfolding PR_CONST_def wmedges_flat_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

lemma wmedge_row_flat_eq:
  "wmedge_row_flat TY st to eid cst vs idx mb = wmedge_row TY st to eid cst vs idx mb"
  unfolding wmedge_row_flat_def wmedge_row_def mop_dnth_def mop_array_nth_def
  by (simp add: consume_RETURNT emb'_def fun_upd_def eq_commute)

lemma wm_flat_dlen_bind:
  "bindT (mop_dlen xs) g = g (length xs)"
  unfolding mop_dlen_def lift_acost_zero
  by (simp add: emb'_def RETURNT_def[symmetric] flip: SPECT_single_emb')

lemma wmedges_flat_eq:
  "n = length vs \<Longrightarrow> wmedges_flat TY st to eid cst vs idx n mb = wmedges TY st to eid cst vs idx mb"
  by (simp add: wmedges_flat_def wmedges_def wm_flat_dlen_bind wmedge_row_flat_eq)

subsection \<open>Ownership and composition of the merge prefix\<close>

type_synonym wmp_csr = "nat list \<times> nat list \<times> nat list \<times> int list"
type_synonym wmp_out = "cp_children \<times> bool list \<times> (nat list \<times> int list) \<times>
    ((nat \<times> int) list option list \<times> medgelist) \<times> (int \<times> int \<times> nat \<times> nat) \<times> int list"

abbreviation "wmp_csr_assn TY \<equiv>
  mnat_assn TY \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a mnat_assn TY \<times>\<^sub>a mlab_assn TY"

abbreviation "wmp_out_assn TY \<equiv> cpcs_assn TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a
  (mnat_assn TY \<times>\<^sub>a mlab_assn TY) \<times>\<^sub>a (wd_rows_assn TY \<times>\<^sub>a medge_assn TY) \<times>\<^sub>a
  (sint_assn' TY \<times>\<^sub>a sint_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY) \<times>\<^sub>a mlab_assn TY"

definition wmp_mark_body :: "nat list \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> (bool list, ecost) nrest" where
  "wmp_mark_body vs x j mb = doN { v \<leftarrow> mop_array_nth vs j; mop_array_upd mb v x }"

definition wmp_mark :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow>
    bool \<Rightarrow> bool list \<Rightarrow> (bool list, ecost) nrest" where
  "wmp_mark TY vs n x mb = wfor TY 0 n (wmp_mark_body vs x) mb"


text \<open>The flat wrapper groups the pointers only in the concrete calling convention.
  Returning an abstract pair of owned arrays would require a move, not a copy.\<close>

definition wmp_down :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int list
    \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> ((nat \<times> int) list option list, ecost) nrest" where
  "wmp_down TY st to eid cst vs idx mb og ofs ends n m K =
    wdown TY (st,to,eid,cst,vs,idx,mb,og,ofs) ends n m K"

sepref_register "wmp_down TYPE('l::len2)"

lemma wmp_down_hfref[sepref_fr_rules]:
  "(uncurry12 (\<lambda>st to eid cst vs idx mb og ofs ends n m K.
     wdown_impl (st,to,eid,cst,vs,idx,mb,og,ofs) ends n m K),
    uncurry12 (PR_CONST (wmp_down TYPE('l::len2)))) \<in>
    (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a
    (mlab_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a
    (array_assn bool1_assn)\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a
    (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
    (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wd_rows_assn TYPE('l)"
  unfolding wmp_down_def PR_CONST_def
  apply (rule hfrefI)
  apply (clarsimp simp only: prod.case uncurry_apply split: prod.splits)
  apply (simp only: hfprod_fst_snd keep_drop_sels prod_assn_def prod.case sep_conj_assoc)
  subgoal for a b ba bb bc bd be bf bg bh bi bj bk aa bl bm bn bo bp bq br bs bt bu bv bw
    using hfrefD[OF wdown_impl.refine,
      of "(((((aa,bl,bm,bn,bo,bp,bq,br,bs), bt), bu), bv), bw)"
         "(((((a,b,ba,bb,bc,bd,be,bf,bg), bh), bi), bj), bk)"]
    by (simp only: PR_CONST_def hfprod_fst_snd keep_drop_sels prod_assn_def prod.case uncurry_apply sep_conj_assoc)
  done

definition wm_prefix :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> bool list \<Rightarrow> (wmp_out, ecost) nrest" where
  "wm_prefix TY gr vs idx n m K bound cs mb =
    (case gr of (st,to,eid,cst) \<Rightarrow> doN {
      mb \<leftarrow> wmp_mark TY vs n True mb;
      (cs,(og,col,ofs),ends) \<leftarrow> wcp_pass TY idx m K cs;
      (fl,lo,nbk) \<leftarrow> wmsetup_bounds TY n K m;
      fuel \<leftarrow> wmsetup_fuel TY n bound;
      rows \<leftarrow> wmp_down TY st to eid cst vs idx mb og ofs ends n m K;
      ed \<leftarrow> wmedges_flat TY st to eid cst vs idx n mb;
      lab \<leftarrow> wmsetup_labels TY n;
      mop_free col;
      mop_free ends;
      RETURN (cs, mb, (og,ofs), (rows,ed), (fl,lo,nbk,fuel), lab) })"

sepref_register wmp_mark_body "wmp_mark TYPE('l::len2)" "wm_prefix TYPE('l::len2)"

sepref_def wmp_mark_body_impl is "uncurry3 wmp_mark_body"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn bool1_assn"
  unfolding wmp_mark_body_def
  by sepref

sepref_def wmp_mark_impl is "uncurry3 (PR_CONST (wmp_mark TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      bool1_assn\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn bool1_assn"
  unfolding PR_CONST_def wmp_mark_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wm_prefix_impl is "uncurry8 (PR_CONST (wm_prefix TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a
      (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a
      (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a wmp_out_assn TYPE('l)"
  unfolding PR_CONST_def wm_prefix_def
  by sepref

definition blk_mp_mark :: "(char list, nat) acost" where "blk_mp_mark = mop_array_nth_cost + mop_array_upd_cost"

lemma wfR2_blk_mp_mark: "wfR2 blk_mp_mark" unfolding blk_mp_mark_def by simp

lemma wmp_mark_body_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length a"
  shows "wmp_mark_body Ps x i a \<le> SPECT (emb (\<lambda>r. r = a[Ps ! i := x]) (lift_acost blk_mp_mark))"
  unfolding wmp_mark_body_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_mp_mark_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (use i v in simp; fail))+
  done

lemma wmp_fold_set_len: "length (fold (\<lambda>v a. a[v := x]) xs ua) = length ua"
  by (induction xs arbitrary: ua) simp_all

lemma wmp_mark_simr:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and V: "\<forall>v\<in>set Ps. v < length ua"
    and K: "blk_mp_mark + for_it_cost \<le> 2 *m K" "for_exit_cost \<le> 1 *m K"
  shows "simr (=) K (step (2 * length Ps + 1) (fold (\<lambda>v a. a[v := x]) Ps ua)) (wmp_mark TYPE('l) Ps np x ua)"
proof -
  let ?f = "\<lambda>v a. a[v := x]"
  have e: "simr (=) K (step (2 * length Ps + 1) (fold ?f Ps ua)) (wmp_mark TYPE('l) Ps np x ua)
      \<longleftrightarrow> simr (=) K (tfoldl 2 ?f Ps ua) (wmp_mark TYPE('l) Ps np x ua)"
    by (rule simr_cong) (simp_all add: tfoldl_parts)
  have T: "simr (\<lambda>t s. t = s \<and> True) K (tfoldl 2 ?f Ps ua) (wfor TYPE('l) 0 (length Ps) (wmp_mark_body Ps x) ua)"
  proof (rule tfoldl_simr[where R = "(=)" and P = "\<lambda>_ _. True"])
    show "length Ps < max_snat LENGTH('l)" using np by simp
    show "ua = ua" "True" by simp_all
    show "wfR2 blk_mp_mark" by (rule wfR2_blk_mp_mark)
    show "blk_mp_mark + for_it_cost \<le> 2 *m K" "for_exit_cost \<le> 1 *m K" by (rule K(1), rule K(2))
  next
    fix i t assume i: "i < length Ps" and t: "t = fold ?f (take i Ps) ua"
    have v: "Ps ! i < length t" using V i t wmp_fold_set_len[of x "take i Ps" ua] by simp
    show "wmp_mark_body Ps x i t \<le> SPECT (emb (\<lambda>t'. t' = ?f (Ps ! i) (fold ?f (take i Ps) ua) \<and> True) (lift_acost blk_mp_mark))"
      using wmp_mark_body_spec[OF i v, of x] t by simp
  qed
  show ?thesis unfolding e unfolding wmp_mark_def np(1) by (rule simr_rel[OF T]) simp
qed


context merge_graph
begin

lemma wm_prefix_spec:
  fixes A Ecost C :: "(char list, nat) acost" and mb :: "bool list"
  defines "mb1 \<equiv> fold (\<lambda>v a. a[v := True]) vs mb"
  assumes np: "n < max_snat LENGTH('l::len2)"
    and v: "\<forall>x\<in>set vs. x < length mb"
    and cp: "2 * K + 2 * m < max_snat LENGTH('l)"
    and nb: "nbk < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
    and mark: "blk_mp_mark + for_it_cost \<le> 2 *m A" "for_exit_cost \<le> 1 *m A"
    and dn: "wdown TYPE('l) (st,to,eid,cst,vs,index,mb1,orig,off) copy_ends n m K
      \<le> SPECT (emb (\<lambda>r. r = rows) (lift_acost C))"
    and ed: "wmedges TYPE('l) st to eid cst vs index mb1
      \<le> SPECT (emb (\<lambda>r. r = edges) (lift_acost Ecost))"
  shows "wm_prefix TYPE('l) (st,to,eid,cst) vs index n m K bound (cp_children_of children) mb
    \<le> SPECT (emb
      (\<lambda>r. r = (cp_children_of children, mb1, (orig,off), (rows,edges),
        (floor,low,nbk,Suc (min bound (n - 1))), replicate n 0))
      (lift_acost ((2 * n + 1) *m A + (ttime (tcp 0 0 0 children) *m Kcp +
        (blk_msetup_bounds + (blk_msetup_fuel + (C + (Ecost + cost'_narray_new n))))))))"
proof -
  have size: "n = length vs" by (rule n_def)
  have mk: "wmp_mark TYPE('l) vs n True mb \<le> SPECT
      (emb (\<lambda>r. r = mb1) (lift_acost ((2 * n + 1) *m A)))"
    using wmp_mark_simr[OF size np v mark, of True]
    unfolding simr_def mb1_def size by (simp add: tick_simps)
  have cp': "wcp_pass TYPE('l) index m K (cp_children_of children) \<le> SPECT
      (emb (\<lambda>r. r = (cp_children_of children,(orig,col,off),copy_ends))
        (lift_acost (ttime (tcp 0 0 0 children) *m Kcp)))"
    using wcp_pass_spec[OF cp] by (simp only: tcp_all tick_simps cpass_all)
  have fed: "wmedges_flat TYPE('l) st to eid cst vs index n mb1
      \<le> SPECT (emb (\<lambda>r. r = edges) (lift_acost Ecost))"
    unfolding wmedges_flat_eq[OF size] by (rule ed)
  show ?thesis unfolding wm_prefix_def wmp_down_def prod.case
    apply (rule spec_bind[OF mk])
    apply hypsubst_thin
    apply (rule spec_bind[OF cp'])
    apply hypsubst_thin
    apply (simp only: prod.case)
    apply (rule spec_bind[OF wmsetup_bounds_merge[OF nb]])
    apply hypsubst_thin
    apply (simp only: prod.case)
    apply (rule spec_bind[OF wmsetup_fuel_spec[OF np]])
    apply hypsubst_thin
    apply (rule spec_bind[OF dn])
    apply hypsubst_thin
    apply (rule spec_bind[OF fed])
    apply hypsubst_thin
    apply (subst add.right_neutral[symmetric, of "cost'_narray_new n"])
    apply (rule spec_bind[OF wmsetup_labels_spec])
    apply hypsubst_thin
    apply (simp add: mop_free_def)
    by (simp add: RETURNT_def emb'_def lift_acost_zero)
qed

end

subsection \<open>The concrete merge controller\<close>

type_synonym wmo_state = "mround_state \<times> (nat \<times> int) list option list"
type_synonym wmo_out = "cp_children \<times> bool list \<times> bool \<times> int list"

abbreviation "wmo_state_assn TY \<equiv> (snat_assn' TY \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TY)
  \<times>\<^sub>a wd_rows_assn TY"

abbreviation "wmo_out_assn TY \<equiv>
  cpcs_assn TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TY"

definition wmo_guard :: "wmo_state \<Rightarrow> (bool, ecost) nrest" where
  "wmo_guard x = (case x of (s,d) \<Rightarrow> wmround_guard s)"

lemma wmo_guard_eq: "wmround_guard \<circ> fst = wmo_guard"
  unfolding wmo_guard_def by (auto simp: fun_eq_iff)

definition wmo_body :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> mround_edges \<Rightarrow> nat \<Rightarrow>
    wmo_state \<Rightarrow> (wmo_state, ecost) nrest" where
  "wmo_body TY og ofs lo nbk nc fl ed n = wmround_body TY (wmclosure TY og ofs lo nbk nc) fl ed n"

definition wmo_rounds :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> mround_edges \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list
    \<Rightarrow> (nat \<times> int) list option list \<Rightarrow> (bool \<times> int list \<times> (nat \<times> int) list option list, ecost) nrest" where
  "wmo_rounds TY og ofs lo nbk nc fl ed n fuel lab dn = wmrounds TY (wmclosure TY og ofs lo nbk nc) fl ed n fuel lab dn"

definition wmmerge :: "'l::len2 itself \<Rightarrow> wmp_csr \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> cp_children \<Rightarrow> bool list \<Rightarrow> (wmo_out, ecost) nrest" where
  "wmmerge TY gr vs idx n m nc bound cs mb = doN {
    (cs,mb,(og,ofs),(dn,ed),(fl,lo,nbk,fuel),lab) \<leftarrow> wm_prefix TY gr vs idx n m nc bound cs mb;
    (ok,lab,dn) \<leftarrow> wmo_rounds TY og ofs lo nbk nc fl ed n fuel lab dn;
    wdown_free TY nc dn;
    mop_free og;
    mop_free ofs;
    mop_free ed;
    mb \<leftarrow> wmp_mark TY vs n False mb;
    RETURN (cs,mb,ok,lab) }"

sepref_register wmo_guard "wmo_body TYPE('l::len2)" "wmo_rounds TYPE('l::len2)" "wmmerge TYPE('l::len2)"

sepref_def wmo_guard_impl is "wmo_guard"
  :: "(wmo_state_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wmo_guard_def comp_def wmround_guard_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmo_body_impl is "uncurry8 (PR_CONST (wmo_body TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (wmo_state_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wmo_state_assn TYPE('l)"
  unfolding PR_CONST_def wmo_body_def wmround_body_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wmo_rounds_impl is "uncurry10 (PR_CONST (wmo_rounds TYPE('l::len2)))"
  :: "(mnat_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (sint_assn' TYPE('l))\<^sup>k *\<^sub>a (medge_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (mlab_assn TYPE('l))\<^sup>d *\<^sub>a (wd_rows_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a mlab_assn TYPE('l) \<times>\<^sub>a wd_rows_assn TYPE('l)"
  unfolding PR_CONST_def wmo_rounds_def wmrounds_def
  unfolding wmo_guard_eq wmo_body_def[symmetric]
  by sepref

sepref_def wmmerge_impl is "uncurry8 (PR_CONST (wmmerge TYPE('l::len2)))"
  :: "(wmp_csr_assn TYPE('l::len2))\<^sup>k *\<^sub>a (mnat_assn TYPE('l))\<^sup>k *\<^sub>a
      (mnat_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a
      (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (cpcs_assn TYPE('l))\<^sup>d *\<^sub>a
      (array_assn bool1_assn)\<^sup>d \<rightarrow>\<^sub>a wmo_out_assn TYPE('l)"
  supply dyn_free[OF is_init_medge, sepref_frame_free_rules]
  unfolding PR_CONST_def wmmerge_def
  by sepref

definition wmo_result :: "wmo_out \<Rightarrow> mresult" where
  "wmo_result r = (case r of (_,_,ok,l) \<Rightarrow> mround_result (ok,l))"

lemma wmmerge_asm_spec:
  fixes CP CR CF CM :: "(char list, nat) acost"
  assumes pref: "wm_prefix TYPE('l::len2) gr vs idx n m nc b cs mb \<le> SPECT (emb
      (\<lambda>r. r = (cs,mb1,(og,ofs),(dn,ed),(fl,lo,nbk,fuel),lab))
      (lift_acost CP))"
    and rounds: "wmo_rounds TYPE('l) og ofs lo nbk nc fl ed n fuel lab dn \<le> SPECT (emb
      (\<lambda>(ok,l,ds). mround_result (ok,l) = answer \<and> ds = dn) (lift_acost CR))"
    and reclaim: "wdown_free TYPE('l) nc dn \<le> SPECT (emb (\<lambda>r. r = nc) (lift_acost CF))"
    and unmark: "wmp_mark TYPE('l) vs n False mb1 \<le> SPECT (emb (\<lambda>r. r = mb2) (lift_acost CM))"
  shows "wmmerge TYPE('l) gr vs idx n m nc b cs mb \<le> SPECT (emb
      (\<lambda>r. fst r = cs \<and> fst (snd r) = mb2 \<and> wmo_result r = answer)
      (lift_acost (CP + (CR + (CF + CM)))))"
  unfolding wmmerge_def
  apply (rule spec_bind[OF pref])
  apply hypsubst_thin
  apply (simp only: prod.case)
  apply (rule spec_bind[OF rounds])
  subgoal for x y
    apply (cases y)
    apply (simp only: split_beta HOL.simp_thms mop_free_def nres_bind_left_identity fst_conv snd_conv)
    apply (erule conjE)
    apply hypsubst_thin
    apply (rule spec_bind[OF reclaim])
    apply (subst add.right_neutral[symmetric, of CM])
    apply (rule spec_bind[OF unmark])
    by (auto simp: RETURNT_def emb'_def wmo_result_def lift_acost_zero le_fun_def)
  done

lemmas wmmerge_asm_llvm =
  llvm_costed_refinement[OF wmmerge_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wmmerge_asm_spec]

definition Kwmo_mark :: "(char list, nat) acost" where
  "Kwmo_mark = blk_mp_mark + for_it_cost + for_exit_cost"

lemma Kwmo_mark_budget:
  "blk_mp_mark + for_it_cost \<le> 2 *m Kwmo_mark"
  "for_exit_cost \<le> 1 *m Kwmo_mark"
proof -
  have a: "blk_mp_mark + for_it_cost \<le> Kwmo_mark"
    unfolding Kwmo_mark_def by (rule acost_le_add_right_trans[OF acost_le_refl])
  have b: "1 *m Kwmo_mark \<le> 2 *m Kwmo_mark"
    by (rule costmult_mono_left) simp
  show "blk_mp_mark + for_it_cost \<le> 2 *m Kwmo_mark"
    using acost_le_trans_nat[OF a b[unfolded costmult_one]] .
  show "for_exit_cost \<le> 1 *m Kwmo_mark"
    unfolding Kwmo_mark_def unfolding costmult_one by (rule acost_le_add_left_trans[OF acost_le_refl])
qed

definition Kwmo_merge :: "(char list, nat) acost \<Rightarrow> (char list, nat) acost" where
  "Kwmo_merge R = (Kwmo_mark + (Kcp + (blk_msetup_bounds + (blk_msetup_fuel +
    ((2 *m Kdown0) + (6 *m Kmedges + cost'_narray_new 1)))))) + (8 *m R + (Kdown_free + Kwmo_mark))"

definition Kmerge_word :: "(char list, nat) acost" where
  "Kmerge_word = Kwmo_merge (Kmr_all Kclosure)"

lemma wfR2_Kcp_word: "wfR2 Kcp"
  unfolding Kcp_def Kcp_base_def cp_child_overhead_def blk_cp_def blk_cp_shift_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_costmult)

lemma wfR2_Kmerge_word: "wfR2 Kmerge_word"
  unfolding Kmerge_word_def Kwmo_merge_def Kwmo_mark_def blk_mp_mark_def blk_msetup_bounds_def blk_msetup_fuel_def
    for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_Kcp_word wfR2_Kdown0 wfR2_Kmedges wfR2_Kdown_free wfR2_Kmr_all wfR2_Kclosure wfR2_costmult)

context merge_graph
begin

abbreviation "wmo_counted_rounds \<equiv>
  rrounds orig off down edges low nbk (Suc (min bound (n - 1))) (replicate n 0)"

lemma wmmerge_from_rounds:
  assumes blank: "length mb = N" "\<forall>x<N. \<not> mb ! x"
    and fit: "n < max_snat LENGTH('l::len2)" "N < max_snat LENGTH('l)"
      "2 * length to + 1 < max_snat LENGTH('l)" "2 * DV + 1 < max_snat LENGTH('l)"
      "mag cst + 4 * K + 4 * m < max_snat LENGTH('l)"
      "nbk < max_snat LENGTH('l)" "2 < max_snat LENGTH('l)"
    and R: "wmo_rounds TYPE('l) orig off low nbk K floor edges n (Suc (min bound (n - 1)))
      (replicate n 0) (map Some down) \<le> SPECT (emb (\<lambda>(ok,l,ds).
        mround_result (ok,l) = tval wmo_counted_rounds \<and> ds = map Some down)
        (lift_acost ((7 * ttime wmo_counted_rounds + 1) *m R)))"
  shows "simr (\<lambda>x y. fst x = cp_children_of children \<and> fst (snd x) = snd y \<and> wmo_result x = fst y)
    (Kwmo_merge R) (rmerge mb)
    (wmmerge TYPE('l) (st,to,eid,cst) vs index n m K bound (cp_children_of children) mb)"
proof -
  let ?mb1 = "fold (\<lambda>v a. a[v := True]) vs mb"
  let ?mb2 = "fold (\<lambda>v a. a[v := False]) vs ?mb1"
  let ?p = "tcp 0 0 0 children"
  let ?d = "tdown orig off ?mb1"
  let ?ed = "tedges ?mb1 0 (st ! (vs ! 0))"
  let ?r = wmo_counted_rounds
  let ?T = "ttime (rmerge mb)"
  have ns: "n = length vs" by (rule n_def)
  have m1: "marks ?mb1" using fold_set_marks[OF blank(1) vsN, of True] blank(2)
    by (auto simp: marks_def)
  have V: "\<forall>x\<in>set vs. x < length mb" "\<forall>x\<in>set vs. x < length ?mb1"
    using vsN blank(1) m1 by (auto simp: marks_def)
  have cpy: "2 * K + 2 * m < max_snat LENGTH('l)" "K < max_snat LENGTH('l)" "m < max_snat LENGTH('l)"
    using fit(5) by linarith+
  have to: "length to < max_snat LENGTH('l)" using fit(3) by linarith
  have D: "wdown TYPE('l) (st,to,eid,cst,vs,index,?mb1,orig,off) copy_ends n m K \<le> SPECT
      (emb (\<lambda>r. r = map Some down) (lift_acost (ttime ?d *m Kdown)))"
    using wdown_spec[OF m1 fit(2,3,5) cpy(2,3)] by (simp only: copy_ends_def tdown_parts down_lt_eq[OF m1])
  have EE: "wmedges TYPE('l) st to eid cst vs index ?mb1 \<le> SPECT
      (emb (\<lambda>r. r = edges) (lift_acost (ttime ?ed *m (6 *m Kmedges))))"
    using wmedges_simr[OF fit(1)[unfolded ns] fit(2) to fit(4) m1]
    by (simp only: simr_def tedges_all tick_simps edges_mb_eq[OF m1])
  note P = wm_prefix_spec[OF fit(1) V(1) cpy(1) fit(6,7) Kwmo_mark_budget D EE]
  have F: "wdown_free TYPE('l) K (map Some down) \<le> SPECT
      (emb (\<lambda>r. r = K) (lift_acost ((K + 1) *m Kdown_free)))"
    by (rule wdown_free_spec[OF _ cpy(2)]) (simp add: down_def)
  have U: "wmp_mark TYPE('l) vs n False ?mb1 \<le> SPECT
      (emb (\<lambda>r. r = ?mb2) (lift_acost ((2 * n + 1) *m Kwmo_mark)))"
    using wmp_mark_simr[OF ns fit(1) V(2) Kwmo_mark_budget, of False]
    by (simp only: simr_def ns tick_simps)
  note ASM = wmmerge_asm_spec[OF P R F U]
  have result: "tval (rmerge mb) = (tval ?r, ?mb2)"
    by (simp add: rmerge_def cpass_all down_lt_eq[OF m1] edges_mb_eq[OF m1] del: rrounds.simps)
  have time: "?T = (2 * n + 1) + ttime ?p + (2 * (K + m) + 4) + ttime ?d + ttime ?ed +
      (n + 1) + ttime ?r + (2 * n + 1)"
    by (simp add: rmerge_def tcp_all cpass_all tdown_parts tedges_all down_lt_eq[OF m1]
      edges_mb_eq[OF m1] K_def[symmetric] del: rrounds.simps)
  have mon: "2 * n + 1 \<le> ?T" "ttime ?p \<le> ?T" "1 \<le> ?T" "ttime ?d \<le> ?T"
    "ttime ?ed \<le> ?T" "n + 1 \<le> ?T" "ttime ?r \<le> ?T" "K + 1 \<le> ?T"
    using time[unfolded distrib_left] by linarith+
  have lab: "cost'_narray_new n \<le> ?T *m cost'_narray_new 1"
    by (rule acost_le_trans_nat[OF narray_new_K[OF acost_le_refl] costmult_mono_left[OF mon(6)]])
  have scal: "blk_msetup_bounds \<le> ?T *m blk_msetup_bounds"
    "blk_msetup_fuel \<le> ?T *m blk_msetup_fuel"
    using costmult_mono_left[OF mon(3)] by (simp_all add: costmult_one)
  have rcap0: "7 * ttime ?r + 1 \<le> ?T * 8" using mon(3,7) by linarith
  have rcap: "(7 * ttime ?r + 1) *m R \<le> ?T *m (8 *m R)"
    using costmult_mono_left[OF rcap0, of R] by (simp only: costmult_assoc)
  show ?thesis unfolding simr_def result fst_conv snd_conv
    apply (rule spec_weaken[OF ASM])
    unfolding Kwmo_merge_def Kdown_def costmult_add_distrib
    by (intro lab[unfolded costmult_add_distrib] scal rcap acost_add_mono_nat costmult_mono_left mon)
qed

lemma wmmerge_simr:
  assumes blank: "length mb = N" "\<forall>x<N. \<not> mb ! x"
    and fit: "N < max_snat LENGTH('l::len2)" "length to \<le> B"
      "mconst B" "2 * B + 1 < max_snat LENGTH('l)"
  shows "simr (\<lambda>x y. fst x = cp_children_of children \<and> fst (snd x) = snd y \<and> wmo_result x = fst y)
    Kmerge_word (rmerge mb)
    (wmmerge TYPE('l) (st,to,eid,cst) vs index n m K bound (cp_children_of children) mb)"
proof -
  have bb: "B < max_snat LENGTH('l)" using fit(4) by linarith
  have to: "2 * length to + 1 < max_snat LENGTH('l)" using fit(2,4) by linarith
  have dv: "2 * DV + 1 < max_snat LENGTH('l)"
    by (rule wmedges_input_cap[OF to])
  note ne = wmedges_round_fits[OF fit(1) dv]
  have cst: "mag cst + 4 * K + 4 * m < max_snat LENGTH('l)"
    using m_le_K fit(3) bb unfolding mconst_def by linarith
  have nb: "nbk < max_snat LENGTH('l)"
    using m_le_K fit(3) bb unfolding mconst_def low_eq(2) by linarith
  have two: "2 < max_snat LENGTH('l)"
    using fit(3) bb unfolding mconst_def by linarith
  have rows: "length (down ! i) \<le> B" if "i < K" for i
    by (rule le_trans[OF down_row_length[OF that] fit(2)])
  let ?H = "wmclosure TYPE('l) orig off low nbk K"
  have H: "?H (ls,map Some down) \<le> SPECT
      (emb (\<lambda>r. r = (tval (mrc ls),map Some down)) (lift_acost (ttime (mrc ls) *m Kclosure)))"
    if len: "length ls = n" and rng: "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0" for ls
    using wmclosure_simr[OF len rng fit(3) rows fit(4)] unfolding simr_def .
  have init: "length (replicate n (0::int)) = n"
    "\<forall>u<n. floor \<le> replicate n 0 ! u \<and> replicate n (0::int) ! u \<le> 0"
    by (simp_all add: floor_def)
  have seven: "(1 + 5 + 1 :: nat) = 7" by simp
  have R: "wmo_rounds TYPE('l) orig off low nbk K floor edges n (Suc (min bound (n - 1)))
      (replicate n 0) (map Some down) \<le> SPECT (emb (\<lambda>(ok,l,ds).
        mround_result (ok,l) = tval wmo_counted_rounds \<and> ds = map Some down)
        (lift_acost ((7 * ttime wmo_counted_rounds + 1) *m Kmr_all Kclosure)))"
    using wmrounds_spec[OF wfR2_Kclosure fit(3) bb ne(2,3) H init, of "Suc (min bound (n - 1))"]
    unfolding wmo_rounds_def seven .
  show ?thesis unfolding Kmerge_word_def
    by (rule wmmerge_from_rounds[OF blank ne(2) fit(1) to dv cst nb two R])
qed

lemmas wmmerge_llvm =
  llvm_costed_refinement[OF wmmerge_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wmmerge_simr[unfolded simr_def]]

end

subsection \<open>The merge result and its closed time bound\<close>

context merge_graph
begin

theorem wmmerge_bound:
  assumes blank: "length mb = N" "\<forall>x<N. \<not> mb ! x"
    and fit: "N < max_snat LENGTH('l::len2)" "length to \<le> B"
      "mconst B" "2 * B + 1 < max_snat LENGTH('l)"
  shows "wmmerge TYPE('l) (st,to,eid,cst) vs index n m K bound (cp_children_of children) mb \<le>
    SPECT (emb (\<lambda>x. fst x = cp_children_of children \<and> fst (snd x) = mb \<and> wmo_result x = merge)
      (lift_acost ((90 * Suc bound * (n + K + DV + DC + 1)) *m Kmerge_word)))"
proof -
  note S = wmmerge_simr[OF blank fit, unfolded simr_def]
  note R = rmerge_spec[OF blank]
  have reset: "snd (tval (rmerge mb)) = mb"
    by (rule nth_equalityI) (use R(2,3) blank in auto)
  show ?thesis
    apply (rule spec_postK[OF spec_weaken[OF S costmult_mono_left[OF R(4)]]])
    by (simp only: R(1) reset)
qed

lemmas wmmerge_bound_llvm =
  llvm_costed_refinement[OF wmmerge_impl.refine[to_hnr, unfolded APP_def PR_CONST_def] wmmerge_bound]

end

end
