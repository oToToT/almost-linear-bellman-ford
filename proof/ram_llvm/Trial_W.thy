section \<open>The trial of a center in LLVM\<close>
theory Trial_W
  imports Reader_W Mikan_RAM.Trial_Mag
begin

text \<open>The trial of a center, \<open>rtrial\<close> of \<open>Trial_RAM\<close>, refined to LLVM at every word size
  \<open>'l\<close>: one attempt, two searches and their reads followed by the early choice
  (\<open>wattempt_simr\<close>); the doubling loop (\<open>wdouble_simr\<close>), simulated against the counted while
  loop \<open>rdloop\<close>, which \<open>rdloop_rdouble\<close> ties to the recursive \<open>rdouble\<close>; and the whole trial
  (\<open>wtrial_spec\<close>, with the closed bound \<open>wtrial_bound\<close>). The word-size premises are
  \<open>bconst B\<close> of \<open>Trial_Mag\<close>, that the time stamp plus the counted trial's steps stay within
  \<open>B\<close>, and that \<open>(B + 8)^3\<close> and \<open>2^r\<close> fit the signed word.\<close>

subsection \<open>A natural as an integer\<close>

definition wint :: "nat \<Rightarrow> (int, ecost) nrest" where "wint x = RETURN (int x)"

lemma wint_hnr[sepref_fr_rules]:
  "(\<lambda>x. return x, wint) \<in> (snat_assn' TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a sint_assn' TYPE('l)"
  unfolding wint_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_def snat_invar_def word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (subst sep_conj_commute) (rule entails_intro_GC)

sepref_register wint

subsection \<open>The programs\<close>

text \<open>A trial answer is \<open>(found, heavy, out, pts, a, b, c1, c2)\<close>; the record array is the
  one of the search the answer came from, or the first one when the answer has no records.\<close>

type_synonym wws = "int list \<times> nat list \<times> wbks \<times> nat"
type_synonym wtr = "bool \<times> bool \<times> bool \<times> (nat \<times> nat) list \<times> nat \<times> nat \<times> nat \<times> nat"

definition wearly :: "wrs \<Rightarrow> (nat \<times> nat) list \<Rightarrow> wrs \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (wtr, ecost) nrest" where
  "wearly z1 p1 z2 p2 = (case z1 of (l1, h1, a1, b1, c1, d1) \<Rightarrow> case z2 of (l2, h2, a2, b2, c2, d2) \<Rightarrow>
     MIf l1 (RETURN (True, False, True, p1, a1, b1, c1, d1))
       (MIf h1 (MIf l2 (RETURN (True, False, False, p2, a2, b2, c2, d2))
                  (MIf h2 (RETURN (True, True, False, p1, 0, 0, 0, 0)) (RETURN (False, False, False, p1, 0, 0, 0, 0))))
         (MIf l2 (RETURN (True, False, False, p2, a2, b2, c2, d2)) (RETURN (False, False, False, p1, 0, 0, 0, 0)))))"

abbreviation wtr_assn :: "'l::len2 itself \<Rightarrow> wtr \<Rightarrow> _ \<Rightarrow> assn" where
  "wtr_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY
     \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

abbreviation wws_assn :: "'l::len2 itself \<Rightarrow> wws \<Rightarrow> _ \<Rightarrow> assn" where
  "wws_assn TY \<equiv> array_assn (sint_assn' TY) \<times>\<^sub>a array_assn (snat_assn' TY) \<times>\<^sub>a bstate_assn TY \<times>\<^sub>a snat_assn' TY"

sepref_register wearly

sepref_def wearly_impl is "uncurry3 wearly"
  :: "(wrs_assn TYPE('l::len2))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d *\<^sub>a (wrs_assn TYPE('l))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wtr_assn TYPE('l)"
  supply dyn_free[OF is_init_snat2, sepref_frame_free_rules]
  unfolding wearly_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

text \<open>One attempt. The band constants are computed as in \<open>rattempt\<close>, the powers by shifts.\<close>

definition wattempt :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wws \<Rightarrow> (wtr \<times> wws, ecost) nrest" where
  "wattempt TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T ua wa s bud ws = (case ws of (lab, seen, qm, t) \<Rightarrow> doN {
     ASSERT (2 < max_snat LENGTH('l) \<and> 4 < max_snat LENGTH('l) \<and> 7 < max_snat LENGTH('l)
       \<and> 12 < max_snat LENGTH('l) \<and> 2 * D < max_snat LENGTH('l) \<and> 2 * b < max_snat LENGTH('l)
       \<and> 2 * b + 4 < max_snat LENGTH('l) \<and> 7 * b < max_snat LENGTH('l) \<and> 12 * L < max_snat LENGTH('l) \<and> b \<noteq> 0);
     d2 \<leftarrow> SPECc2 ''mul'' (*) 2 D;
     cd \<leftarrow> wint d2;
     b2 \<leftarrow> SPECc2 ''mul'' (*) 2 b;
     e1 \<leftarrow> SPECc2 ''add'' (+) b2 4;
     ASSERT (e1 < LENGTH('l) \<and> (1::nat) << e1 < max_snat LENGTH('l));
     g \<leftarrow> SPECc2 ''shl'' (<<) 1 e1;
     e2 \<leftarrow> SPECc2 ''mul'' (*) 7 b;
     ASSERT (e2 < LENGTH('l) \<and> (1::nat) << e2 < max_snat LENGTH('l));
     p \<leftarrow> SPECc2 ''shl'' (<<) 1 e2;
     x1 \<leftarrow> SPECc2 ''udiv'' (div) L b;
     ASSERT (x1 + 1 < max_snat LENGTH('l) \<and> x1 + 1 + p < max_snat LENGTH('l));
     x2 \<leftarrow> SPECc2 ''add'' (+) x1 1;
     x3 \<leftarrow> SPECc2 ''add'' (+) x2 p;
     l12 \<leftarrow> SPECc2 ''mul'' (*) 12 L;
     ASSERT (g \<noteq> 0);
     x4 \<leftarrow> SPECc2 ''udiv'' (div) l12 g;
     b7 \<leftarrow> SPECc2 ''mul'' (*) 7 b;
     ASSERT (b7 * x4 < max_snat LENGTH('l) \<and> x3 + b7 * x4 < max_snat LENGTH('l));
     x5 \<leftarrow> SPECc2 ''mul'' (*) b7 x4;
     n \<leftarrow> SPECc2 ''add'' (+) x3 x5;
     ASSERT (4 * g < max_snat LENGTH('l) \<and> 4 * g * n < max_snat LENGTH('l) \<and> 4 * n < max_snat LENGTH('l)
       \<and> 4 * n \<noteq> 0);
     g4 \<leftarrow> SPECc2 ''mul'' (*) 4 g;
     sS \<leftarrow> SPECc2 ''mul'' (*) g4 n;
     n4 \<leftarrow> SPECc2 ''mul'' (*) 4 n;
     lw \<leftarrow> SPECc2 ''udiv'' (div) D n4;
     (lab, seen, qm, p1, stop1, ik1) \<leftarrow> wsearch TY r lt st1 to1 eid1 cst ua mass cd t s bud lab seen qm;
     z1 \<leftarrow> wrread TY mass p1 btab L T g n D sS lw stop1 ik1;
     ASSERT (t + 1 < max_snat LENGTH('l) \<and> t + 1 + 1 < max_snat LENGTH('l));
     t1 \<leftarrow> SPECc2 ''add'' (+) t 1;
     (lab, seen, qm, p2, stop2, ik2) \<leftarrow> wsearch TY r lt st2 to2 eid2 cst wa mass cd t1 s bud lab seen qm;
     z2 \<leftarrow> wrread TY mass p2 btab L T g n D sS lw stop2 ik2;
     t2 \<leftarrow> SPECc2 ''add'' (+) t1 1;
     res \<leftarrow> wearly z1 p1 z2 p2;
     RETURN (res, (lab, seen, qm, t2)) })"

sepref_register "wattempt TYPE('l::len2)"

sepref_def wattempt_impl is "uncurry19 (PR_CONST (wattempt TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wtr_assn TYPE('l) \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wattempt_def
  apply (annot_snat_const "TYPE('l)")
  by sepref


text \<open>The doubling loop: \<open>(j, bud, acc, res, ws)\<close> with \<open>j\<close> attempts left, the budget, the
  amount spent so far, the last answer and the workspace. The first answer is a dummy with an
  empty record array.\<close>

type_synonym wds = "nat \<times> nat \<times> nat \<times> wtr \<times> wws"

definition wdcond :: "wds \<Rightarrow> (bool, ecost) nrest" where
  "wdcond x = (case x of (j, bud, acc, (f, rest), ws) \<Rightarrow> doN {
     nf \<leftarrow> SPECc1 ''add'' Not f;
     c \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 j;
     SPECc2 ''and'' (\<and>) nf c })"

text \<open>The previous answer's record array is dropped at the start of an attempt; \<open>wforget\<close>
  takes it as a consumed argument, so Sepref frees it.\<close>

definition wforget :: "(nat \<times> nat) list \<Rightarrow> (unit, ecost) nrest" where
  "wforget x = SPECT (emb (\<lambda>r. r = ()) 0)"

lemma wforget_hfref: "(dfree_impl, wforget) \<in> (bkt_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
proof -
  have F: "llvm_htriple (bkt_assn TYPE('l) xs si) (dfree_impl si) (\<lambda>_. \<box>)" for xs si
    by (rule MK_FREED[OF dyn_free[OF is_init_snat2]])
  have T: "llvm_htriple ($0 ** hn_ctxt (bkt_assn TYPE('l)) xs si) (dfree_impl si)
      (\<lambda>r. (EXS x. \<up>(x = ()) ** unit_assn x r) ** hn_invalid (bkt_assn TYPE('l)) xs si)" for xs si
  proof (rule htriple_pure_preI)
    assume "pure_part ($0 ** hn_ctxt (bkt_assn TYPE('l)) xs si)"
    then have pb: "pure_part (bkt_assn TYPE('l) xs si)" unfolding hn_ctxt_def using pure_part_split_conj by blast
    show ?thesis
      apply (rule htriple_ent_pre[OF _ htriple_ent_post[OF _ F[of xs si]]])
      subgoal unfolding hn_ctxt_def dollar_zero by (simp add: sep_algebra_simps)
      subgoal for r using pb unfolding invalid_assn_def hn_ctxt_def
        by (auto simp: entails_def sep_algebra_simps pure_def)
      done
  qed
  show ?thesis
    apply (rule hfrefI)
    apply (simp only: keep_drop_sels wforget_def)
    by (rule hnr_of_htriple[OF T, unfolded hn_ctxt_def])
qed

lemmas [sepref_fr_rules] = wforget_hfref
sepref_register wforget

definition wdbody :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat
    \<Rightarrow> wds \<Rightarrow> (wds, ecost) nrest" where
  "wdbody TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T ua wa s x = (case x of (j, bud, acc, res, ws) \<Rightarrow> doN {
     (case res of (f0, h0, o0, p0, a0, b0, c0, d0) \<Rightarrow> wforget p0);
     (a, ws) \<leftarrow> wattempt TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T ua wa s bud ws;
     ASSERT (2 < max_snat LENGTH('l) \<and> 2 * bud < max_snat LENGTH('l) \<and> acc + 2 * bud < max_snat LENGTH('l) \<and> 1 \<le> j);
     b2 \<leftarrow> SPECc2 ''mul'' (*) 2 bud;
     acc' \<leftarrow> SPECc2 ''add'' (+) acc b2;
     (case a of (f, rest) \<Rightarrow> MIf f (RETURN (j, bud, acc', (f, rest), ws)) (doN {
        j' \<leftarrow> SPECc2 ''sub'' (-) j 1;
        le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) b2 T;
        nb \<leftarrow> MIf le (RETURN b2) (RETURN T);
        RETURN (j', nb, acc', (f, rest), ws) })) })"

definition wdouble :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat
    \<Rightarrow> wds \<Rightarrow> (wds, ecost) nrest" where
  "wdouble TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T ua wa s x =
     monadic_WHILEIT (\<lambda>_. True) wdcond (wdbody TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T ua wa s) x"

definition wtrial :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat
    \<Rightarrow> wws \<Rightarrow> (wtr \<times> wws, ecost) nrest" where
  "wtrial TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T ua wa s ws = doN {
     bt \<leftarrow> mop_array_nth btab T;
     ASSERT (bt + 1 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''add'' (+) bt 1;
     e \<leftarrow> mop_dempty (wpair_assn TY) TY;
     (j', bud, acc, res, ws) \<leftarrow> wdouble TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T ua wa s
       (j, 1, 0, (False, False, False, e, 0, 0, 0, 0), ws);
     RETURN (res, ws) }"

abbreviation wds_assn :: "'l::len2 itself \<Rightarrow> wds \<Rightarrow> _ \<Rightarrow> assn" where
  "wds_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a wtr_assn TY \<times>\<^sub>a wws_assn TY"

sepref_register wdcond "wdbody TYPE('l::len2)" "wdouble TYPE('l::len2)" "wtrial TYPE('l::len2)"

sepref_def wdcond_impl is "wdcond" :: "(wds_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wdcond_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wdbody_impl is "uncurry18 (PR_CONST (wdbody TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wds_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wds_assn TYPE('l)"
  supply dyn_free[OF is_init_snat2, sepref_frame_free_rules]
  unfolding PR_CONST_def wdbody_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wdouble_impl is "uncurry18 (PR_CONST (wdouble TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wds_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wds_assn TYPE('l)"
  unfolding PR_CONST_def wdouble_def
  by sepref

sepref_def wtrial_impl is "uncurry18 (PR_CONST (wtrial TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wws_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wtr_assn TYPE('l) \<times>\<^sub>a wws_assn TYPE('l)"
  supply dyn_free[OF is_init_snat2, sepref_frame_free_rules]
  unfolding PR_CONST_def wtrial_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>The doubling loop as a counted while loop\<close>

text \<open>\<open>rdouble\<close> adds the budget after its recursive call; the machine loop adds it before the
  next attempt. A counted while loop with that order returns the same answer, budget, spent
  amount and workspace, within two more steps (\<open>rdloop_rdouble\<close>).\<close>

context band_ram
begin

definition rdcond :: "nat \<times> nat \<times> nat \<times> rtrial option \<times> wstate \<Rightarrow> bool" where
  "rdcond x = (case x of (j, bud, acc, res, ws) \<Rightarrow> res = None \<and> 0 < j)"

definition rdbody :: "nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat \<times> rtrial option \<times> wstate
    \<Rightarrow> (nat \<times> nat \<times> nat \<times> rtrial option \<times> wstate) tick" where
  "rdbody T ua wa s x = (case x of (j, bud, acc, res, ws) \<Rightarrow> do {
     a \<leftarrow> rattempt T ua wa s bud ws;
     (case fst a of Some z \<Rightarrow> step 1 (j, bud, acc + 2*bud, Some z, snd a)
      | None \<Rightarrow> step 3 (j - 1, min (2*bud) T, acc + 2*bud, None, snd a)) })"

abbreviation "rdloop T ua wa s x \<equiv> twhile 1 rdcond (rdbody T ua wa s) x"

lemma rdloop_run: "while_option rdcond (\<lambda>x. tval (rdbody T ua wa s x)) x \<noteq> None"
proof -
  let ?f = "\<lambda>x. tval (rdbody T ua wa s x)"
  have "\<exists>x'. while_option rdcond ?f x = Some x'"
  proof (rule wf_while_option_Some[where P = "\<lambda>_. True"])
    show "wf {(y, x). (True \<and> rdcond x) \<and> y = ?f x}"
      by (rule wf_subset[OF wf_measure[of "\<lambda>(j, bud, acc, res, ws). if res = None then Suc j else 0"]])
        (auto simp: rdcond_def rdbody_def split: option.split)
  qed simp_all
  then show ?thesis by auto
qed

lemma rdloop_rdouble:
  "fst (snd (snd (snd (tval (rdloop T ua wa s (j, bud, acc, None, ws)))))) = fst (fst (tval (rdouble T ua wa s j bud ws)))
  \<and> fst (snd (tval (rdloop T ua wa s (j, bud, acc, None, ws)))) = fst (snd (fst (tval (rdouble T ua wa s j bud ws))))
  \<and> fst (snd (snd (tval (rdloop T ua wa s (j, bud, acc, None, ws))))) = acc + snd (snd (fst (tval (rdouble T ua wa s j bud ws))))
  \<and> snd (snd (snd (snd (tval (rdloop T ua wa s (j, bud, acc, None, ws)))))) = snd (tval (rdouble T ua wa s j bud ws))
  \<and> ttime (rdloop T ua wa s (j, bud, acc, None, ws)) \<le> ttime (rdouble T ua wa s j bud ws) + 2"
proof (induction j arbitrary: bud acc ws)
  case 0
  have c: "\<not> rdcond (0, bud, acc, None, ws)" by (simp add: rdcond_def)
  show ?case using twhile_unfold(3,4)[OF rdloop_run c] by simp
next
  case (Suc j)
  have c: "rdcond (Suc j, bud, acc, None, ws)" by (simp add: rdcond_def)
  note U = twhile_unfold(1,2)[OF rdloop_run c]
  let ?a = "tval (rattempt T ua wa s bud ws)"
  show ?case
  proof (cases "fst ?a")
    case (Some z)
    let ?x = "(Suc j, bud, acc + 2*bud, Some z, snd ?a)"
    have bv: "tval (rdbody T ua wa s (Suc j, bud, acc, None, ws)) = ?x"
      "ttime (rdbody T ua wa s (Suc j, bud, acc, None, ws)) = ttime (rattempt T ua wa s bud ws) + 1"
      using Some by (simp_all add: rdbody_def)
    have c2: "\<not> rdcond ?x" by (simp add: rdcond_def)
    note E = twhile_unfold(3,4)[OF rdloop_run c2]
    have rv: "tval (rdouble T ua wa s (Suc j) bud ws) = ((Some z, bud, 2*bud), snd ?a)"
      "ttime (rdouble T ua wa s (Suc j) bud ws) = ttime (rattempt T ua wa s bud ws) + 1" using Some by simp_all
    show ?thesis unfolding U bv E rv by simp
  next
    case None
    let ?nb = "min (2*bud) T"
    let ?x = "(j, ?nb, acc + 2*bud, None, snd ?a)"
    have bv: "tval (rdbody T ua wa s (Suc j, bud, acc, None, ws)) = ?x"
      "ttime (rdbody T ua wa s (Suc j, bud, acc, None, ws)) = ttime (rattempt T ua wa s bud ws) + 3"
      using None by (simp_all add: rdbody_def)
    note IH = Suc.IH[of ?nb "acc + 2*bud" "snd ?a"]
    let ?rr = "tval (rdouble T ua wa s j ?nb (snd ?a))"
    have rv: "tval (rdouble T ua wa s (Suc j) bud ws) =
        ((fst (fst ?rr), fst (snd (fst ?rr)), 2*bud + snd (snd (fst ?rr))), snd ?rr)"
      "ttime (rdouble T ua wa s (Suc j) bud ws) =
        ttime (rattempt T ua wa s bud ws) + 3 + ttime (rdouble T ua wa s j ?nb (snd ?a)) + 2"
      using None by simp_all
    show ?thesis unfolding U bv rv using IH by simp
  qed
qed

end

subsection \<open>Specifications of the pieces\<close>


definition wtab :: "wtr \<Rightarrow> rtrial option" where
  "wtab x = (case x of (f, h, out, pts, a, b, c1, c2) \<Rightarrow>
     if f then Some (if h then RTHeavy else RTCut out (map hrec pts) a b c1 c2) else None)"

method early_case = (rule emb_leI, simp add: wtab_def zab_def rearly_def,
  (unfold lift_acost_propagate lift_acost_cost)?, sc_solve, simp add: sym_cost_simps lift_acost_zero)

lemma wearly_spec:
  "wearly z1 p1 z2 p2 \<le> SPECT (emb (\<lambda>x. wtab x = rearly (map hrec p1) (zab z1) (map hrec p2) (zab z2))
     (lift_acost (cost ''if'' 4)))"
proof -
  obtain l1 h1 a1 b1 c1 d1 where z1: "z1 = (l1, h1, a1, b1, c1, d1)" by (cases z1) auto
  obtain l2 h2 a2 b2 c2 d2 where z2: "z2 = (l2, h2, a2, b2, c2, d2)" by (cases z2) auto
  show ?thesis unfolding z1 z2 wearly_def prod.case
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    by early_case+
qed


lemma split6: obtains x1 x2 x3 x4 x5 x6 where "x = (x1, x2, x3, x4, x5, x6)"
  by (rule that[of "fst x" "fst (snd x)" "fst (snd (snd x))" "fst (snd (snd (snd x)))" "fst (snd (snd (snd (snd x))))"
      "snd (snd (snd (snd (snd x))))"]) simp

definition wsr :: "nat \<Rightarrow> wws \<Rightarrow> wstate \<Rightarrow> bool" where
  "wsr K x y \<longleftrightarrow> (case x of (lab', seen', qm, t') \<Rightarrow> case y of (lab, seen, q, t) \<Rightarrow>
     lab' = lab \<and> seen' = seen \<and> brel (Suc K) qm (snd q) \<and> t' = t)"

subsection \<open>Cost vector\<close>

definition blk_cst :: "(char list, nat) acost" where
  "blk_cst = cost ''mul'' 9 + cost ''add'' 4 + cost ''shl'' 2 + cost ''udiv'' 3"
definition blk_dc :: "(char list, nat) acost" where
  "blk_dc = cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''call'' 1"
definition blk_db :: "(char list, nat) acost" where
  "blk_db = cost ''mul'' 1 + cost ''add'' 1 + cost ''if'' 2 + cost ''sub'' 1 + cost ''icmp_sle'' 1"
definition blk_ds :: "(char list, nat) acost" where
  "blk_ds = cost ''mul'' 1 + cost ''add'' 1 + cost ''if'' 1"
definition blk_tr :: "(char list, nat) acost" where
  "blk_tr = cost ''load'' 1 + cost ''ofs_ptr'' 1 + cost ''add'' 1 + cost'_narray_new 0"
definition Kt :: "(char list, nat) acost" where
  "Kt = Ks + (Kd + (blk_cst + (blk_dc + (blk_db + (blk_tr + (cost ''add'' 1 + (cost ''if'' 4 + blk_ds)))))))"

method kt_le = (unfold Kt_def, (rule acost_le_add_nat acost_le_refl acost_le_add_left acost_le_add_left_trans
  acost_le_add_right_trans)+)

lemma Kt_Ks: "Ks \<le> Kt" by kt_le
lemma Kt_Kd: "Kd \<le> Kt" by kt_le
lemma Kt_blocks: "blk_cst \<le> Kt" "blk_dc \<le> Kt" "blk_db \<le> Kt" "blk_tr \<le> Kt" "cost ''add'' 1 \<le> Kt"
  "cost ''if'' 4 \<le> Kt" "blk_ds \<le> Kt"
  by kt_le+

lemma le_nKt: "X \<le> Kt \<Longrightarrow> 1 \<le> m \<Longrightarrow> X \<le> m *m Kt" by (rule le_nK)

lemma four_le9: "(X :: ('x, nat) acost) + X + X + X \<le> 9 *m X"
  by (cases X) (simp add: costmult_def less_eq_acost_def plus_acost_alt)

lemma att_cost:
  "blk_cst + cost ''add'' 1 + cost ''add'' 1 + cost ''if'' 4 + a1 *m Ks + b1 *m Kd + a2 *m Ks + b2 *m Kd
     \<le> (a1 + b1 + a2 + b2 + 9) *m Kt"
proof -
  have c: "blk_cst + cost ''add'' 1 + cost ''add'' 1 + cost ''if'' 4 \<le> 9 *m Kt"
  proof -
    have "blk_cst + cost ''add'' 1 + cost ''add'' 1 + cost ''if'' 4 \<le> Kt + Kt + Kt + Kt"
      by (intro acost_add_mono_nat Kt_blocks)
    also have "Kt + Kt + Kt + Kt \<le> 9 *m Kt" by (rule four_le9)
    finally show ?thesis .
  qed
  have "blk_cst + cost ''add'' 1 + cost ''add'' 1 + cost ''if'' 4 + a1 *m Ks + b1 *m Kd + a2 *m Ks + b2 *m Kd
      \<le> 9 *m Kt + a1 *m Kt + b1 *m Kt + a2 *m Kt + b2 *m Kt"
    by (intro acost_add_mono_nat c costmult_mono_right Kt_Ks Kt_Kd)
  also have "9 *m Kt + a1 *m Kt + b1 *m Kt + a2 *m Kt + b2 *m Kt = (a1 + b1 + a2 + b2 + 9) *m Kt"
    by (simp only: costmult_add_left add_ac)
  finally show ?thesis .
qed

context band_ram
begin

text \<open>The band constants as the program computes them.\<close>

lemma shl_one: "(1::nat) << x = 2 ^ x" by (simp add: shiftl_def push_bit_eq_mult)

lemma band_vals:
  "(1::nat) << (2 * b + 4) = B.bG" "(1::nat) << (7 * b) = 2 ^ (7 * b)"
  "L div b + 1 + 2 ^ (7 * b) + 7 * b * (12 * L div B.bG) = B.bN"
  "4 * B.bG * B.bN = B.bS" "D div (4 * B.bN) = B.lw"
  by (simp_all add: shl_one bG_pow B.bN_def band_blocks_def B.bS_def B.lw_def)


lemma pow_lt_max: "(2::nat) ^ e < max_snat n \<Longrightarrow> e < n"
proof -
  assume a: "(2::nat) ^ e < max_snat n"
  have "(2::nat) ^ e < 2 ^ (n - 1)" using a by (simp add: max_snat_def)
  then have "e < n - 1" by simp
  then show ?thesis by simp
qed

lemma wattempt_simr:
  fixes ws :: wstate and wsm :: wws
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N"
    and T: "T = G.vol P" and ws: "ws_ok ws" and R0: "wsr RK.K wsm ws"
    and C: "bconst B" and tB: "ep ws + ttime (rattempt T ua wa s bud ws) \<le> B" and bud: "bud \<le> T"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
  shows "simr (\<lambda>x y. fst y = wtab (fst x) \<and> wsr RK.K (snd x) (snd y)) Kt (rattempt T ua wa s bud ws)
    (wattempt TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T
      ua wa s bud wsm)"
proof -
  obtain lab seen q t where e: "ws = (lab, seen, q, t)" by (cases ws)
  obtain qm where em: "wsm = (lab, seen, qm, t)" and bq: "brel (Suc RK.K) qm (snd q)"
    using R0 by (cases wsm) (auto simp: e wsr_def)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t" "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}"
    "fst q = 0" using ws e by (simp_all add: ws_ok_def)
  have t2: "2 \<le> ttime (rattempt T ua wa s bud ws)" by (simp add: rattempt_def e)
  have tB2: "Suc (Suc t) \<le> B" using tB t2 e by simp
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have TB: "T \<le> B" using bconst_T1[OF C TV] .
  have bB: "bud \<le> B" using bud TB by linarith
  have Cs: "2*D \<le> B" "4*B.bG*Suc B.bN \<le> B" "512 * B.bH \<le> B" using C unfolding bconst_def by linarith+
  interpret R0: rreader mass "[]" btab L T B.bG B.bN D B.bS B.lw
    by unfold_locales (use btab TV in simp)
  note F = R0.fit_facts[OF fit(1)]
  have BM: "B < max_snat LENGTH('l)" using F(1) by linarith
  have g1: "1 \<le> B.bG" by (simp add: B.bG_def)
  have n1: "1 \<le> B.bN" by (simp add: B.bN_def band_blocks_def)
  have gN: "B.bG \<le> B" "B.bN \<le> B" "4 * B.bG * B.bN \<le> B" "4 * B.bG \<le> B" "4 * B.bN \<le> B"
  proof -
    have "4 * B.bG * 1 \<le> 4 * B.bG * Suc B.bN" by (rule mult_le_mono2) simp
    moreover have "4 * B.bG * B.bN \<le> 4 * B.bG * Suc B.bN" by (rule mult_le_mono2) simp
    moreover have "4 * 1 * B.bN \<le> 4 * B.bG * B.bN" using g1 by (intro mult_le_mono) simp_all
    ultimately show "B.bG \<le> B" "B.bN \<le> B" "4 * B.bG * B.bN \<le> B" "4 * B.bG \<le> B" "4 * B.bN \<le> B"
      using Cs(2) by linarith+
  qed
  have pN: "2 ^ (7 * b) \<le> B.bN" "7 * b * (12 * L div B.bG) \<le> B.bN" "L div b + 1 + 2 ^ (7 * b) \<le> B.bN"
    by (simp_all add: B.bN_def band_blocks_def)
  have bpos: "b \<noteq> 0" using b_pos by simp
  have e7: "7 * b < 2 ^ (7 * b)" by (rule less_exp)
  have e2: "2 * b + 4 < 2 ^ (2 * b + 4)" by (rule less_exp)
  have g2: "2 ^ (2 * b + 4) = B.bG" using band_vals(1) by (simp add: shl_one)
  have BB: "B * B < max_snat LENGTH('l)" using F(2)[OF order_refl order_refl] .
  have L12: "24 * L \<le> B * B"
  proof -
    have "384 * L \<le> B.bH * B.bG"
    proof -
      obtain G' where G': "B.bG = Suc G'" using g1 by (cases B.bG) auto
      have d: "(384 * L + G') div B.bG * B.bG + (384 * L + G') mod B.bG = 384 * L + G'" by (rule div_mult_mod_eq)
      have m: "(384 * L + G') mod B.bG < B.bG" using g1 by simp
      have "384 * L \<le> (384 * L + G') div B.bG * B.bG" using d m G' by linarith
      moreover have "384 * L + B.bG - 1 = 384 * L + G'" using G' by simp
      ultimately show ?thesis by (simp add: B.bH_def)
    qed
    moreover have "B.bH * B.bG \<le> B * B" using Cs(3) gN(1) by (intro mult_le_mono) simp_all
    ultimately show ?thesis by linarith
  qed
  have UV: "U \<subseteq> V" "W \<subseteq> V" using U P by blast+
  have okU: "(\<lambda>v. v < N \<and> ua ! v) = (\<lambda>v. v \<in> U)" using ua(1) by (auto simp: marked_def)
  have okW: "(\<lambda>v. v < N \<and> wa ! v) = (\<lambda>v. v \<in> W)" using wa(1) by (auto simp: marked_def)
  interpret S1: search_ram N "st True" "to True" "eid True" cst "\<lambda>v. v < N \<and> ua ! v" mass s "int (2*D)" t r k w ltb
    unfolding okU by (rule ram_search[OF UV(1) s(1)])
  have b2: "2 * B + 4 < max_snat LENGTH('l)"
  proof -
    have "8 * 8 \<le> (B + 8) * (B + 8)" by (intro mult_le_mono) simp_all
    then have "(B + 8) * 2 \<le> (B + 8) * ((B + 8) * (B + 8))" by (intro mult_le_mono2) simp
    then show ?thesis using fit(1) by (simp add: mult.assoc)
  qed
  have SC1: "S1.sconst B" using C tB2 unfolding S1.sconst_def bconst_def nat_int by simp
  have ok1: "\<forall>u<N. (u < N \<and> ua ! u) \<longleftrightarrow> ua ! u" by simp
  note S1W = S1.wsearch_simr[OF w0(1,2,3) w0(4,5,6) bq bB ua(2) ok1 ml SC1 b2 fit(2)]
  let ?r1 = "tval (S1.rsearch bud lab seen q)"
  have S1S: "wsearch TYPE('l) r ltb (st True) (to True) (eid True) cst ua mass (int (2*D)) t s bud lab seen qm
      \<le> SPECT (emb (\<lambda>x. S1.wsrel x ?r1) (lift_acost (ttime (S1.rsearch bud lab seen q) *m Ks)))"
    using S1W unfolding simr_def .
  have AS: "2 < max_snat LENGTH('l)" "4 < max_snat LENGTH('l)" "7 < max_snat LENGTH('l)" "12 < max_snat LENGTH('l)"
    "2 * D < max_snat LENGTH('l)" "2 * b < max_snat LENGTH('l)" "2 * b + 4 < max_snat LENGTH('l)"
    "7 * b < max_snat LENGTH('l)" "12 * L < max_snat LENGTH('l)" "2 * b + 4 < LENGTH('l)" "B.bG < max_snat LENGTH('l)"
    "7 * b < LENGTH('l)" "2 ^ (7 * b) < max_snat LENGTH('l)" "L div b + 1 < max_snat LENGTH('l)"
    "L div b + 1 + 2 ^ (7 * b) < max_snat LENGTH('l)" "B.bG \<noteq> 0" "7 * b * (12 * L div B.bG) < max_snat LENGTH('l)"
    "B.bN < max_snat LENGTH('l)" "4 * B.bG < max_snat LENGTH('l)" "4 * B.bG * B.bN < max_snat LENGTH('l)"
    "4 * B.bN < max_snat LENGTH('l)" "4 * B.bN \<noteq> 0" "t + 1 < max_snat LENGTH('l)" "t + 1 + 1 < max_snat LENGTH('l)"
    "B.bS < max_snat LENGTH('l)"
  proof -
    have gB: "B.bG < max_snat LENGTH('l)" using gN(1) BM by linarith
    have pB: "2 ^ (7 * b) < max_snat LENGTH('l)" using pN(1) gN(2) BM by linarith
    show "2 < max_snat LENGTH('l)" "4 < max_snat LENGTH('l)" "7 < max_snat LENGTH('l)" "12 < max_snat LENGTH('l)"
      using F(4) by linarith+
    show "2 * D < max_snat LENGTH('l)" using Cs(1) BM by linarith
    show "2 * b + 4 < max_snat LENGTH('l)" "2 * b < max_snat LENGTH('l)" using e2 g2 gB by linarith+
    show "7 * b < max_snat LENGTH('l)" using e7 pB by linarith
    show "12 * L < max_snat LENGTH('l)" using L12 BB by linarith
    show "2 * b + 4 < LENGTH('l)" by (rule pow_lt_max) (use g2 gB in simp)
    show "B.bG < max_snat LENGTH('l)" by (rule gB)
    show "7 * b < LENGTH('l)" by (rule pow_lt_max[OF pB])
    show "2 ^ (7 * b) < max_snat LENGTH('l)" by (rule pB)
    show "L div b + 1 < max_snat LENGTH('l)" "L div b + 1 + 2 ^ (7 * b) < max_snat LENGTH('l)"
      using pN(3) gN(2) BM by linarith+
    show "B.bG \<noteq> 0" using g1 by simp
    show "7 * b * (12 * L div B.bG) < max_snat LENGTH('l)" using pN(2) gN(2) BM by linarith
    show "B.bN < max_snat LENGTH('l)" "4 * B.bG < max_snat LENGTH('l)" "4 * B.bG * B.bN < max_snat LENGTH('l)"
      "4 * B.bN < max_snat LENGTH('l)" using gN BM by linarith+
    show "4 * B.bN \<noteq> 0" using n1 by simp
    show "t + 1 < max_snat LENGTH('l)" "t + 1 + 1 < max_snat LENGTH('l)" using tB2 BM by linarith+
    show "B.bS < max_snat LENGTH('l)" using gN(3) BM by (simp add: B.bS_def)
  qed
  show ?thesis unfolding simr_def em wattempt_def prod.case SPECc2_def wint_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (unfold band_vals)
    defer
    apply (simp_all only: AS bpos simp_thms)[7]
    apply (rule gwp_use_spec[OF S1S])
    subgoal premises pr for x1
    proof -
      obtain lab1 seen1 qm1 p1 stop1 ik1 where x1: "x1 = (lab1, seen1, qm1, p1, stop1, ik1)" by (rule split6)
      note A = side_search[OF P U(1) s(1) ua(1) T w0, of True bud]
      obtain la1 se1 q1 ps1 inc1 where r1: "?r1 = (la1, se1, q1, ps1, inc1)" by (cases ?r1) auto
      have W1: "S1.wsrel x1 ?r1" using pr by blast
      have rel1: "lab1 = la1" "seen1 = se1" "brel (Suc RK.K) qm1 (snd q1)" "ps1 = map hrec p1"
        "inc1 = (if stop1 then Some (int ik1) else None)" using W1 unfolding x1 r1 S1.wsrel_def prod.case by simp_all
      have rs1: "tval (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
          bud lab seen q) = (la1, se1, q1, ps1, inc1)" using r1 by simp
      have A1: "length la1 = N" "length se1 = N" "\<forall>v<N. se1 ! v \<le> t" "RK.rq_inv q1" "RK.recs (fst (snd q1)) = {#}"
        "fst q1 = 0" "length ps1 \<le> bud" "set (map snd ps1) \<subseteq> U" "vol_pts mass ps1 \<le> bud"
        using A(2-7) A(10) A(12) A(13) unfolding rs1 by simp_all
      interpret R1: rreader mass ps1 btab L T B.bG B.bN D B.bS B.lw
        by unfold_locales (use btab TV in simp)
      have RC1: "R1.rconst B" unfolding R1.rconst_def using A1(7,9) bB TB gN(2) Cs(2) C unfolding bconst_def by simp
      have V1: "\<forall>x\<in>set p1. snd x < length mass"
      proof
        fix x assume "x \<in> set p1"
        then have "snd x \<in> set (map snd ps1)" using rel1(4) by (force simp: hrec_def)
        then show "snd x < length mass" using A1(8) UV(1) region ml by auto
      qed
      have btT: "T < length btab" using TV bt by linarith
      have fL: "24 * L < max_snat LENGTH('l)" using L12 BB by linarith
      note R1W = R1.wrread_simr[OF rel1(4) V1 RC1 btT fit(1) fL, of stop1 ik1]
      have R1S: "wrread TYPE('l) mass p1 btab L T B.bG B.bN D B.bS B.lw stop1 ik1
          \<le> SPECT (emb (\<lambda>x. tval (R1.rread inc1) = zab x) (lift_acost (ttime (R1.rread inc1) *m Kd)))"
        using R1W unfolding simr_def rel1(5) .
      have m1: "\<forall>v<N. se1 ! v < t + 1" using A1(3) by (simp add: le_imp_less_Suc)
      interpret S2: search_ram N "st False" "to False" "eid False" cst "\<lambda>v. v < N \<and> wa ! v" mass s "int (2*D)" "t + 1"
        r k w ltb
        unfolding okW by (rule ram_search[OF UV(2) s(2)])
      have SC2: "S2.sconst B" using C tB2 unfolding S2.sconst_def bconst_def nat_int by simp
      have ok2: "\<forall>u<N. (u < N \<and> wa ! u) \<longleftrightarrow> wa ! u" by simp
      note S2W = S2.wsearch_simr[OF A1(1,2) m1 A1(4,5,6) rel1(3) bB wa(2) ok2 ml SC2 b2 fit(2)]
      let ?r2 = "tval (S2.rsearch bud la1 se1 q1)"
      have S2S: "wsearch TYPE('l) r ltb (st False) (to False) (eid False) cst wa mass (int (2*D)) (t + 1) s bud la1 se1 qm1
          \<le> SPECT (emb (\<lambda>x. S2.wsrel x ?r2) (lift_acost (ttime (S2.rsearch bud la1 se1 q1) *m Ks)))"
        using S2W unfolding simr_def .
      show ?thesis unfolding x1 prod.case rel1(1,2)
        apply (refine_vcg \<open>-\<close>)
        apply (rule gwp_use_spec[OF R1S])
        apply (refine_vcg \<open>-\<close>)
         prefer 2 apply (simp only: AS simp_thms)
        apply (rule gwp_use_spec[OF S2S])
        subgoal premises pr2 for z1 x2
        proof -
          obtain lab2 seen2 qm2 p2 stop2 ik2 where x2: "x2 = (lab2, seen2, qm2, p2, stop2, ik2)" by (rule split6)
          note B = side_search[OF P U(2) s(2) wa(1) T A1(1,2) m1 A1(4,5,6), of False bud]
          obtain la2 se2 q2 ps2 inc2 where r2: "?r2 = (la2, se2, q2, ps2, inc2)" by (cases ?r2) auto
          have W2: "S2.wsrel x2 ?r2" using pr2 by blast
          have rel2: "lab2 = la2" "seen2 = se2" "brel (Suc RK.K) qm2 (snd q2)" "ps2 = map hrec p2"
            "inc2 = (if stop2 then Some (int ik2) else None)" using W2 unfolding x2 r2 S2.wsrel_def prod.case by simp_all
          have rs2: "tval (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> wa ! v) mass s
              (int (2*D)) (t + 1) r ltb bud la1 se1 q1) = (la2, se2, q2, ps2, inc2)" using r2 by simp
          have B1: "length ps2 \<le> bud" "set (map snd ps2) \<subseteq> W" "vol_pts mass ps2 \<le> bud"
            using B(10) B(12) B(13) unfolding rs2 by simp_all
          interpret R2: rreader mass ps2 btab L T B.bG B.bN D B.bS B.lw
            by unfold_locales (use btab TV in simp)
          have RC2: "R2.rconst B" unfolding R2.rconst_def using B1(1,3) bB TB gN(2) Cs(2) C unfolding bconst_def
            by simp
          have V2: "\<forall>x\<in>set p2. snd x < length mass"
          proof
            fix x assume "x \<in> set p2"
            then have "snd x \<in> set (map snd ps2)" using rel2(4) by (force simp: hrec_def)
            then show "snd x < length mass" using B1(2) UV(2) region ml by auto
          qed
          note R2W = R2.wrread_simr[OF rel2(4) V2 RC2 btT fit(1) fL, of stop2 ik2]
          have R2S: "wrread TYPE('l) mass p2 btab L T B.bG B.bN D B.bS B.lw stop2 ik2
              \<le> SPECT (emb (\<lambda>x. tval (R2.rread inc2) = zab x) (lift_acost (ttime (R2.rread inc2) *m Kd)))"
            using R2W unfolding simr_def rel2(5) .
          have v: "tval (rattempt T ua wa s bud ws) = (rearly ps1 (tval (R1.rread inc1)) ps2 (tval (R2.rread inc2)),
              (la2, se2, q2, Suc (Suc t)))" using rs1 rs2 by (simp add: rattempt_def e band_flat)
          have tm: "ttime (rattempt T ua wa s bud ws) = ttime (S1.rsearch bud lab seen q) + ttime (R1.rread inc1)
              + ttime (S2.rsearch bud la1 se1 q1) + ttime (R2.rread inc2) + 9"
            using rs1 rs2 by (simp add: rattempt_def e band_flat)
          have hn: "blk_cst + cost ''add'' 1 + cost ''add'' 1 + cost ''if'' 4 + ttime (S1.rsearch bud lab seen q) *m Ks
              + ttime (R1.rread inc1) *m Reader_W.Kd + ttime (S2.rsearch bud la1 se1 q1) *m Ks
              + ttime (R2.rread inc2) *m Reader_W.Kd
              \<le> ttime (rattempt T ua wa s bud ws) *m Kt" unfolding tm by (rule att_cost)
          show ?thesis unfolding x2 prod.case
            apply (refine_vcg \<open>-\<close>)
            apply (rule gwp_use_spec[OF R2S])
            apply (refine_vcg \<open>-\<close>)
            apply (rule gwp_use_spec[OF wearly_spec])
            apply (refine_vcg \<open>-\<close>)
            subgoal premises pr3 for z2 res
              apply (rule emb_leI)
              subgoal unfolding v using pr3 pr2(1) rel1(4) rel2 by (simp add: wsr_def)
              apply (rule order_trans[OF _ lift_acost_mono[OF hn]])
              unfolding blk_cst_def lift_acost_propagate lift_acost_cost
              apply sc_solve
              by (simp add: sym_cost_simps lift_acost_zero)
            done
        qed
        done
    qed
    done
qed


text \<open>The doubling loop. Its invariant ties the machine state to the counted one and carries what the
  body's assertions and magnitudes need: the budget is at most \<open>T\<close>, the spent amount stays below
  \<open>2 (T+1) T\<close>, and the time stamp plus the rest of the counted loop fits in \<open>B\<close>.\<close>

lemma wdcond_spec:
  "wdcond (j, bud, acc, (f, rest), ws) \<le> SPECT [(\<not> f \<and> 0 < j) \<mapsto> lift_acost (cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1)]"
  unfolding wdcond_def SPECc1_def SPECc2_def prod.case
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)

lemma wtab_f: "(wtab x = None) = (\<not> fst x)"
  by (simp add: wtab_def split: prod.split)

lemma rattempt_ep: "ep (snd (tval (rattempt T ua wa s bud ws))) = Suc (Suc (ep ws))"
  by (cases ws) (simp add: rattempt_def)

lemma rattempt_t2: "2 \<le> ttime (rattempt T ua wa s bud ws)"
  by (cases ws) (simp add: rattempt_def)

lemma rdbody_val:
  "tval (rdbody T ua wa s (j, bud, acc, res, ws)) = (case fst (tval (rattempt T ua wa s bud ws)) of
     Some z \<Rightarrow> (j, bud, acc + 2*bud, Some z, snd (tval (rattempt T ua wa s bud ws)))
   | None \<Rightarrow> (j - 1, min (2*bud) T, acc + 2*bud, None, snd (tval (rattempt T ua wa s bud ws))))"
  "ttime (rdbody T ua wa s (j, bud, acc, res, ws)) = ttime (rattempt T ua wa s bud ws) +
     (case fst (tval (rattempt T ua wa s bud ws)) of Some z \<Rightarrow> 1 | None \<Rightarrow> 3)"
  by (simp_all add: rdbody_def split: option.split)

definition drel :: "nat \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> wds \<Rightarrow> nat \<times> nat \<times> nat \<times> rtrial option \<times> wstate
    \<Rightarrow> bool" where
  "drel B T ua wa s x y \<longleftrightarrow> (case x of (j', bud', acc', res', wsm) \<Rightarrow> case y of (j, bud, acc, res, ws) \<Rightarrow>
     j' = j \<and> bud' = bud \<and> acc' = acc \<and> res = wtab res' \<and> wsr RK.K wsm ws \<and> ws_ok ws \<and> bud \<le> T \<and>
     acc \<le> 2 * Suc T * T \<and> (res = None \<longrightarrow> acc + 2 * j * T \<le> 2 * Suc T * T) \<and>
     ep ws + ttime (rdloop T ua wa s (j, bud, acc, res, ws)) \<le> B)"

lemma wdbody_simr:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N" and T: "T = G.vol P"
    and C: "bconst B" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and R: "drel B T ua wa s x y" and c: "rdcond y"
  shows "simr (drel B T ua wa s) Kt (rdbody T ua wa s y)
    (wdbody TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T ua wa s x)"
proof -
  obtain j bud acc res ws where y: "y = (j, bud, acc, res, ws)" by (cases y)
  obtain j' bud' acc' res' wsm where x: "x = (j', bud', acc', res', wsm)" by (cases x)
  obtain f0 h0 o0 p0 a0 b0 c0 d0 where res': "res' = (f0, h0, o0, p0, a0, b0, c0, d0)" by (metis prod.exhaust)
  have rr: "j' = j" "bud' = bud" "acc' = acc" "res = wtab res'" "wsr RK.K wsm ws" "ws_ok ws" "bud \<le> T"
    "acc \<le> 2 * Suc T * T" "res = None \<longrightarrow> acc + 2 * j * T \<le> 2 * Suc T * T"
    "ep ws + ttime (rdloop T ua wa s (j, bud, acc, res, ws)) \<le> B" using R unfolding drel_def x y prod.case by blast+
  have cy: "res = None" "0 < j" using c by (simp_all add: rdcond_def y)
  let ?ra = "rattempt T ua wa s bud ws"
  let ?y' = "tval (rdbody T ua wa s y)"
  have tl: "ttime (rdloop T ua wa s y) = 1 + ttime (rdbody T ua wa s y) + ttime (rdloop T ua wa s ?y')"
    by (rule twhile_unfold(2)[OF rdloop_run c])
  note bv = rdbody_val[of T ua wa s j bud acc res ws]
  have tbody: "ttime ?ra + 1 \<le> ttime (rdbody T ua wa s y)" unfolding y bv(2) by (simp split: option.split)
  have tB: "ep ws + ttime ?ra \<le> B" using rr(10) tl tbody unfolding y by linarith
  note AS = wattempt_simr[OF P U s ua wa T rr(6) rr(5) C tB rr(7) fit bt ml]
  have AS': "wattempt TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D
      T ua wa s bud wsm \<le> SPECT (emb (\<lambda>x. fst (tval ?ra) = wtab (fst x) \<and> wsr RK.K (snd x) (snd (tval ?ra)))
      (lift_acost (ttime ?ra *m Kt)))" using AS unfolding simr_def .
  have ok': "ws_ok (snd (tval ?ra))" by (rule rattempt_spec(2)[OF P U s ua(1) wa(1) T rr(6)])
  have ep': "ep (snd (tval ?ra)) = Suc (Suc (ep ws))" by (rule rattempt_ep)
  have t2: "2 \<le> ttime ?ra" by (rule rattempt_t2)
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have TT: "4 * (T + 1) * (T + 1) \<le> B" by (rule bconst_T[OF C TV])
  interpret R0: rreader mass "[]" btab L T B.bG B.bN D B.bS B.lw
    by unfold_locales (use btab TV in simp)
  note F = R0.fit_facts[OF fit(1)]
  have BM: "B < max_snat LENGTH('l)" using F(1) by linarith
  have jT: "2 * j * T = 2 * T + 2 * (j - 1) * T"
  proof -
    obtain j0 where j0: "j = Suc j0" using cy(2) gr0_implies_Suc by blast
    show ?thesis unfolding j0 by (simp add: algebra_simps)
  qed
  have TS: "2 * Suc T * T \<le> B"
  proof -
    have "2 * Suc T * T \<le> 4 * (T + 1) * (T + 1)" by (simp add: algebra_simps)
    then show ?thesis using TT by linarith
  qed
  have sp: "acc + 2 * bud \<le> 2 * Suc T * T" "acc + 2 * bud + 2 * (j - 1) * T \<le> 2 * Suc T * T"
    using rr(7,9) cy(1) jT by linarith+
  have AB: "2 < max_snat LENGTH('l)" "2 * bud < max_snat LENGTH('l)" "acc + 2 * bud < max_snat LENGTH('l)" "1 \<le> j"
  proof -
    show "2 < max_snat LENGTH('l)" using F(4) by linarith
    have "2 * bud \<le> 2 * Suc T * T"
    proof -
      have "T \<le> Suc T * T" by simp
      then show ?thesis using rr(7) by linarith
    qed
    then show "2 * bud < max_snat LENGTH('l)" using TS BM by linarith
    show "acc + 2 * bud < max_snat LENGTH('l)" using sp(1) TS BM by linarith
    show "1 \<le> j" using cy(2) by simp
  qed
  have hn: "ttime ?ra *m Kt + X \<le> ttime (rdbody T ua wa s y) *m Kt" if X: "X \<le> Kt" for X
  proof -
    have "ttime ?ra *m Kt + X \<le> ttime ?ra *m Kt + 1 *m Kt"
      by (intro acost_add_mono_nat acost_le_refl le_nK[OF X]) simp
    also have "\<dots> = (ttime ?ra + 1) *m Kt" by (simp only: costmult_add_left)
    also have "\<dots> \<le> ttime (rdbody T ua wa s y) *m Kt" by (rule costmult_mono_left[OF tbody])
    finally show ?thesis .
  qed
  have tl': "ttime (rdloop T ua wa s y) = 1 + ttime (rdbody T ua wa s y) + ttime (rdloop T ua wa s ?y')" by (rule tl)
  show ?thesis unfolding simr_def x y res' wdbody_def prod.case rr(1,2,3) wforget_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF AS'])
    subgoal premises pa for u xa
    proof -
      obtain a wsm2 where xa: "xa = (a, wsm2)" by (cases xa)
      obtain f rest where a: "a = (f, rest)" by (cases a)
      have ra: "fst (tval ?ra) = wtab (f, rest)" "wsr RK.K wsm2 (snd (tval ?ra))" using pa(2) unfolding xa a by simp_all
      have tl2: "ep (snd (tval ?ra)) + ttime (rdloop T ua wa s ?y') \<le> B"
        using rr(10) tl' tbody ep' t2 unfolding y by linarith
      have vS: "tval (rdbody T ua wa s (j, bud, acc, res, ws)) =
          (j, bud, acc + 2*bud, wtab (f, rest), snd (tval ?ra))" if "f"
        using ra(1) wtab_f[of "(f, rest)"] that unfolding bv(1) by (auto split: option.split)
      have vN: "tval (rdbody T ua wa s (j, bud, acc, res, ws)) =
          (j - 1, min (2*bud) T, acc + 2*bud, wtab (f, rest), snd (tval ?ra))" if "\<not> f"
        using ra(1) wtab_f[of "(f, rest)"] that unfolding bv(1) by (auto split: option.split)
      have tl3: "ep (snd (tval ?ra)) + ttime (rdloop T ua wa s (tval (rdbody T ua wa s (j, bud, acc, res, ws)))) \<le> B"
        using tl2 unfolding y .
      have hn': "ttime ?ra *m Kt + blk_db \<le> ttime (rdbody T ua wa s (j, bud, acc, res, ws)) *m Kt"
        using hn[OF Kt_blocks(3)] unfolding y .
      have hs': "ttime ?ra *m Kt + blk_ds \<le> ttime (rdbody T ua wa s (j, bud, acc, res, ws)) *m Kt"
        using hn[OF Kt_blocks(7)] unfolding y .
      show ?thesis unfolding xa a prod.case SPECc2_def
        apply (refine_vcg \<open>-\<close>)
        subgoal premises pf
          apply (rule emb_leI)
          subgoal
          proof -
            have nn: "(wtab (True, rest) = None) = False" by (simp add: wtab_f)
            have fT: "f = True" using pf(2) by simp
            show ?thesis using ra(2) ok' rr(7) sp(1) tl3
              unfolding drel_def prod.case vS[OF pf(2)] fT by (simp add: nn)
          qed
          apply (rule order_trans[OF _ lift_acost_mono[OF hs']])
          unfolding blk_ds_def lift_acost_propagate lift_acost_cost
          apply sc_solve
          by (simp add: sym_cost_simps lift_acost_zero)
        subgoal premises pf
          apply (rule emb_leI)
          subgoal using ra(2) ok' sp tl3 wtab_f[of "(f, rest)"] pf(2,3)
            unfolding drel_def prod.case vN[OF pf(2)] by (simp add: min_def)
          apply (rule order_trans[OF _ lift_acost_mono[OF hn']])
          unfolding blk_db_def lift_acost_propagate lift_acost_cost
          apply sc_solve
          by (simp add: sym_cost_simps lift_acost_zero)
        subgoal premises pf
          apply (rule emb_leI)
          subgoal using ra(2) ok' sp tl3 wtab_f[of "(f, rest)"] pf(2,3)
            unfolding drel_def prod.case vN[OF pf(2)] by (simp add: min_def)
          apply (rule order_trans[OF _ lift_acost_mono[OF hn']])
          unfolding blk_db_def lift_acost_propagate lift_acost_cost
          apply sc_solve
          by (simp add: sym_cost_simps lift_acost_zero)
        subgoal using AB by blast
        done
    qed
    done
qed


lemma wdouble_simr:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N" and T: "T = G.vol P"
    and C: "bconst B" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and R0: "drel B T ua wa s x0 y0"
  shows "simr (drel B T ua wa s) Kt (rdloop T ua wa s y0)
    (wdouble TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T ua wa s x0)"
  unfolding wdouble_def
proof (rule twhile_simrel[where Rel = "drel B T ua wa s", OF rdloop_run[of T ua wa s y0] R0])
  show "wdcond x \<le> SPECT [rdcond y \<mapsto> lift_acost (cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1)]"
    if "drel B T ua wa s x y" for x y
  proof -
    obtain j bud acc res ws where y: "y = (j, bud, acc, res, ws)" by (cases y)
    obtain j' bud' acc' f rest wsm where x: "x = (j', bud', acc', (f, rest), wsm)" by (metis prod.exhaust)
    have e: "j' = j" "res = wtab (f, rest)" using that unfolding drel_def x y prod.case by blast+
    have c: "(\<not> f \<and> 0 < j) = rdcond y" unfolding y rdcond_def prod.case e(2) wtab_f by simp
    show ?thesis unfolding x e(1) c[symmetric] by (rule wdcond_spec)
  qed
  show "simr (drel B T ua wa s) Kt (rdbody T ua wa s y)
    (wdbody TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T ua wa s x)"
    if "drel B T ua wa s x y" "rdcond y" for x y
    by (rule wdbody_simr[OF P U s ua wa T C fit bt ml that])
  show "cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> 1 *m Kt"
    using le_nK[OF Kt_blocks(2), of 1] by (simp add: blk_dc_def)
qed


text \<open>The trial: the counted trial's answer and workspace, within one more than its counted steps.\<close>

theorem wtrial_spec:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N" and T: "T = G.vol P"
    and ws: "ws_ok ws" and R0: "wsr RK.K wsm ws"
    and C: "bconst B" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N" and tB: "ep ws + ttime (rtrial T ua wa s ws) \<le> B"
  shows "wtrial TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T ua wa s
      wsm \<le> SPECT (emb (\<lambda>x. fst (tval (rtrial T ua wa s ws)) = wtab (fst x) \<and> wsr RK.K (snd x) (snd (tval (rtrial T ua wa s ws))))
      (lift_acost ((ttime (rtrial T ua wa s ws) + 1) *m Kt)))"
proof -
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have j: "btab ! T = bits T" by (rule btab[OF TV])
  have T1: "Suc T \<le> B" by (rule bconst_TB[OF C TV])
  have TT: "4 * (T + 1) * (T + 1) \<le> B" by (rule bconst_T[OF C TV])
  interpret R0: rreader mass "[]" btab L T B.bG B.bN D B.bS B.lw
    by unfold_locales (use btab TV in simp)
  note F = R0.fit_facts[OF fit(1)]
  have BM: "B < max_snat LENGTH('l)" using F(1) by linarith
  have T0: "1 \<le> T"
  proof -
    have "s \<in> P" using s U by blast
    then show ?thesis using T G.vol_pos[OF P] by force
  qed
  have bT: "bits T \<le> T" by (rule bits_le_self)
  let ?d = "rdouble T ua wa s (Suc (bits T)) 1 ws"
  let ?y0 = "(Suc (bits T), 1, 0, None, ws) :: nat \<times> nat \<times> nat \<times> rtrial option \<times> wstate"
  let ?l = "tval (rdloop T ua wa s ?y0)"
  note E = rdloop_rdouble[of T ua wa s "Suc (bits T)" 1 0 ws]
  have tr: "ttime (rtrial T ua wa s ws) = 2 + ttime ?d" unfolding rtrial_def tick_simps j by simp
  have vr: "tval (rtrial T ua wa s ws) = (fst (fst (tval ?d)), snd (tval ?d))" unfolding rtrial_def tick_simps j by simp
  have tl: "ttime (rdloop T ua wa s ?y0) \<le> ttime (rtrial T ua wa s ws)" using E tr by linarith
  have jb: "0 + 2 * Suc (bits T) * T \<le> 2 * Suc T * T" using bT by simp
  have I0: "drel B T ua wa s (Suc (bits T), 1, 0, (False, False, False, [], 0, 0, 0, 0), wsm) ?y0"
    unfolding drel_def prod.case using R0 ws T0 jb tl tB by (simp add: wtab_def)
  note LS = wdouble_simr[OF P U s ua wa T C fit bt ml I0]
  have L': "wdouble TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T
      ua wa s (Suc (bits T), 1, 0, (False, False, False, [], 0, 0, 0, 0), wsm)
      \<le> SPECT (emb (\<lambda>x. drel B T ua wa s x ?l) (lift_acost (ttime (rdloop T ua wa s ?y0) *m Kt)))"
    using LS unfolding simr_def .
  have hn: "blk_tr + ttime (rdloop T ua wa s ?y0) *m Kt \<le> (ttime (rtrial T ua wa s ws) + 1) *m Kt"
  proof -
    have "blk_tr + ttime (rdloop T ua wa s ?y0) *m Kt \<le> 1 *m Kt + ttime (rtrial T ua wa s ws) *m Kt"
      by (intro acost_add_mono_nat le_nK[OF Kt_blocks(4)] costmult_mono_left[OF tl]) simp
    also have "\<dots> = (ttime (rtrial T ua wa s ws) + 1) *m Kt" by (simp only: costmult_add_left add.commute)
    finally show ?thesis .
  qed
  have A1: "bits T + 1 < max_snat LENGTH('l)" "T < length btab" using bT T1 BM TV bt by linarith+
  show ?thesis unfolding wtrial_def SPECc2_def mop_dempty_def mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises pp for e
    proof -
      have jj: "btab ! T + 1 = Suc (bits T)" using j by simp
      show ?thesis unfolding jj pp(3)
        apply (rule gwp_use_spec[OF L'])
        subgoal premises pd for xd
        proof -
          obtain j' bud acc res wsm' where xd: "xd = (j', bud, acc, res, wsm')" by (cases xd)
          obtain jl bl al rl wl where l: "?l = (jl, bl, al, rl, wl)" by (cases ?l)
          have dr: "rl = wtab res" "wsr RK.K wsm' wl" using pd unfolding xd l drel_def prod.case by blast+
          have el: "rl = fst (fst (tval ?d))" "wl = snd (tval ?d)" using E unfolding l by simp_all
          show ?thesis unfolding xd prod.case
            apply (refine_vcg \<open>-\<close>)
            apply (rule emb_leI)
            subgoal unfolding vr using dr el by simp
            apply (rule order_trans[OF _ lift_acost_mono[OF hn]])
            unfolding blk_tr_def lift_acost_propagate lift_acost_cost
            apply sc_solve
            by (simp add: sym_cost_simps lift_acost_zero)
        qed
        done
    qed
    subgoal using A1 j by simp
    subgoal using A1 by simp
    done
qed


corollary wtrial_bound:
  assumes P: "P \<subseteq> V" and U: "U \<subseteq> P" "W \<subseteq> P" and s: "s \<in> U" "s \<in> W"
    and ua: "marked ua = U" "length ua = N" and wa: "marked wa = W" "length wa = N" and T: "T = G.vol P"
    and ws: "ws_ok ws" and R0: "wsr RK.K wsm ws"
    and C: "bconst B" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N" and tB: "ep ws + ttime (rtrial T ua wa s ws) \<le> B"
  shows "wtrial TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T ua wa s
      wsm \<le> SPECT (emb (\<lambda>x. fst (tval (rtrial T ua wa s ws)) = wtab (fst x) \<and> wsr RK.K (snd x) (snd (tval (rtrial T ua wa s ws))))
      (lift_acost ((3 + (RC + 5) * band_spent P U W s) *m Kt)))"
proof -
  have "ttime (rtrial T ua wa s ws) + 1 \<le> 3 + (RC + 5) * band_spent P U W s"
    using rtrial_spec(3)[OF P U s ua(1) wa(1) T ws] by linarith
  then have K: "(ttime (rtrial T ua wa s ws) + 1) *m Kt \<le> (3 + (RC + 5) * band_spent P U W s) *m Kt"
    by (rule costmult_mono_left)
  show ?thesis by (rule spec_weaken[OF wtrial_spec[OF P U s ua wa T ws R0 C fit bt ml tB] K])
qed

end

end
