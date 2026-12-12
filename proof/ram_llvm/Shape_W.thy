section \<open>Layout of a band on the word machine\<close>
theory Shape_W
  imports Heavy_W Mikan_RAM.Shape_Mag
begin

text \<open>The layout keeps one owned bucket per vertex. It distributes the saved cuts in
  forward order, writes child and outer pieces into ownership arrays, and
  reuses the other workspace arrays. The forward passes have the same result
  as the backward cons passes of the counted program.\<close>

subsection \<open>Buckets\<close>

text \<open>An array of vertex lists, one per vertex, each an owned growable array. After an update
  inside the scope of an extraction, Sepref passes the array on only inside a tuple with a number
  (\<open>wbpush\<close>, \<open>wclb\<close>); helpers that return a bare array are unfolded into their callers.\<close>

abbreviation bk_assn :: "'l::len2 itself \<Rightarrow> nat list option list \<Rightarrow> _ \<Rightarrow> assn" where
  "bk_assn TY \<equiv> eoarray_assn (vs_assn TY)"

definition vforget :: "nat list \<Rightarrow> (unit, ecost) nrest" where
  "vforget x = SPECT (emb (\<lambda>r. r = ()) 0)"

lemma vforget_hfref: "(dfree_impl, vforget) \<in> (vs_assn TYPE('l::len2))\<^sup>d \<rightarrow>\<^sub>a unit_assn"
proof -
  have F: "llvm_htriple (vs_assn TYPE('l) xs si) (dfree_impl si) (\<lambda>_. \<box>)" for xs si
    by (rule MK_FREED[OF dyn_free[OF is_init_snat]])
  have T: "llvm_htriple ($0 ** hn_ctxt (vs_assn TYPE('l)) xs si) (dfree_impl si)
      (\<lambda>r. (EXS x. \<up>(x = ()) ** unit_assn x r) ** hn_invalid (vs_assn TYPE('l)) xs si)" for xs si
  proof (rule htriple_pure_preI)
    assume "pure_part ($0 ** hn_ctxt (vs_assn TYPE('l)) xs si)"
    then have pb: "pure_part (vs_assn TYPE('l) xs si)" unfolding hn_ctxt_def using pure_part_split_conj by blast
    show ?thesis
      apply (rule htriple_ent_pre[OF _ htriple_ent_post[OF _ F[of xs si]]])
      subgoal unfolding hn_ctxt_def dollar_zero by (simp add: sep_algebra_simps)
      subgoal for r using pb unfolding invalid_assn_def hn_ctxt_def
        by (auto simp: entails_def sep_algebra_simps pure_def)
      done
  qed
  show ?thesis
    apply (rule hfrefI)
    apply (simp only: keep_drop_sels vforget_def)
    by (rule hnr_of_htriple[OF T, unfolded hn_ctxt_def])
qed

lemmas [sepref_fr_rules] = vforget_hfref
sepref_register vforget

definition wbpush :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (nat list option list \<times> nat, ecost) nrest" where
  "wbpush TY v j bk = doN {
     (l, bk) \<leftarrow> mop_oarray_extract bk v;
     ASSERT (length l + length l + 1 < max_snat LENGTH('l));
     l \<leftarrow> mop_dpush l j;
     bk \<leftarrow> mop_oarray_upd bk v l;
     RETURN (bk, v) }"

definition wmin :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wmin TY a n = doN { c \<leftarrow> SPECc2 ''icmp_slt'' (<) a n; MIf c (RETURN a) (RETURN n) }"

sepref_register "wmin TYPE('l::len2)"

sepref_def wmin_impl is "uncurry (PR_CONST (wmin TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wmin_def
  by sepref

subsection \<open>The cut lists into the buckets\<close>

definition wrb :: "'l::len2 itself \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list
    \<Rightarrow> (nat list option list, ecost) nrest" where
  "wrb TY pts j i bk = doN { (k, v) \<leftarrow> mop_dnth pts i; (bk, _) \<leftarrow> wbpush TY v j bk; RETURN bk }"

definition wcutb :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wcut \<Rightarrow> nat list option list \<Rightarrow> (nat list option list, ecost) nrest" where
  "wcutb TY j c bk = (case c of (out, pts, a, b, c1, c2) \<Rightarrow> doN {
     n \<leftarrow> mop_dlen pts;
     ha \<leftarrow> wmin TY a n;
     bk \<leftarrow> wfor TY 0 ha (wrb TY pts j) bk;
     ASSERT (j + 2 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
     j1 \<leftarrow> SPECc2 ''add'' (+) j 1;
     hb \<leftarrow> wmin TY b n;
     bk \<leftarrow> wfor TY 0 hb (wrb TY pts j1) bk;
     j2 \<leftarrow> SPECc2 ''add'' (+) j 2;
     hz \<leftarrow> wmin TY c2 n;
     lz \<leftarrow> wmin TY c1 hz;
     bk \<leftarrow> wfor TY lz hz (wrb TY pts j2) bk;
     wforget pts;
     RETURN bk })"

definition wdmb :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wcut option list \<times> nat list option list
    \<Rightarrow> (wcut option list \<times> nat list option list, ecost) nrest" where
  "wdmb TY c x = (case x of (cs, bk) \<Rightarrow> doN {
     (z, cs) \<leftarrow> mop_oarray_extract cs c;
     ASSERT (3 * c < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''mul'' (*) 3 c;
     bk \<leftarrow> wcutb TY j z bk;
     RETURN (cs, bk) })"

definition wdmk :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wcut option list \<Rightarrow> nat list option list
    \<Rightarrow> (nat list option list, ecost) nrest" where
  "wdmk TY k cs bk = doN {
     (cs, bk) \<leftarrow> wfor TY 0 k (wdmb TY) (cs, bk);
     mop_oarray_free cs;
     RETURN bk }"

sepref_register "wdmb TYPE('l::len2)"

sepref_def wdmb_impl is "uncurry (PR_CONST (wdmb TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (eoarray_assn (wcut_assn TYPE('l)) \<times>\<^sub>a bk_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a eoarray_assn (wcut_assn TYPE('l)) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdmb_def wcutb_def wrb_def wbpush_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>The sorted lists\<close>

definition wonb :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (nat list option list, ecost) nrest" where
  "wonb TY i a = doN { e \<leftarrow> mop_dempty (snat_assn' TY) TY; mop_oarray_upd a i e }"

definition wonew :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> (nat list option list, ecost) nrest" where
  "wonew TY n = doN { a \<leftarrow> mop_oarray_new n; wfor TY 0 n (wonb TY) a }"

definition wdoj :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list \<Rightarrow> (nat list option list, ecost) nrest" where
  "wdoj TY l v q out = doN { j \<leftarrow> mop_dnth l q; (out, _) \<leftarrow> wbpush TY j v out; RETURN out }"

definition wdob :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list option list \<times> nat list option list
    \<Rightarrow> (nat list option list \<times> nat list option list, ecost) nrest" where
  "wdob TY Ps i x = (case x of (bk, out) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth Ps i;
     (l, bk) \<leftarrow> mop_oarray_extract bk v;
     n \<leftarrow> mop_dlen l;
     out \<leftarrow> wfor TY 0 n (wdoj TY l v) out;
     bk \<leftarrow> mop_oarray_upd bk v l;
     RETURN (bk, out) })"

definition wclb :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list option list \<times> nat
    \<Rightarrow> (nat list option list \<times> nat, ecost) nrest" where
  "wclb TY Ps i x = (case x of (bk, _) \<Rightarrow> doN {
     v \<leftarrow> mop_array_nth Ps i;
     (l, bk) \<leftarrow> mop_oarray_extract bk v;
     vforget l;
     e \<leftarrow> mop_dempty (snat_assn' TY) TY;
     bk \<leftarrow> mop_oarray_upd bk v e;
     RETURN (bk, v) })"

definition wdist :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list option list
    \<Rightarrow> (nat list option list \<times> nat list option list, ecost) nrest" where
  "wdist TY Ps np m3 bk = doN {
     out \<leftarrow> wonew TY m3;
     (bk, out) \<leftarrow> wfor TY 0 np (wdob TY Ps) (bk, out);
     (bk, _) \<leftarrow> wfor TY 0 np (wclb TY Ps) (bk, 0);
     RETURN (out, bk) }"

sepref_register "wdob TYPE('l::len2)" "wdist TYPE('l::len2)"

sepref_def wdob_impl is "uncurry2 (PR_CONST (wdob TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (bk_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdob_def wdoj_def wbpush_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wdist_impl is "uncurry3 (PR_CONST (wdist TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wdist_def wonew_def wonb_def wclb_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref


subsection \<open>The node of a side\<close>

text \<open>Cut \<open>c\<close> owns the lists \<open>3c\<close>, \<open>3c + 1\<close> and \<open>3c + 2\<close> of the sorted lists: its
  outer piece, its ball and its band. They move into the node's arrays at the places
  \<open>rkids\<close> and \<open>routs\<close> of \<open>Shape_RAM\<close> give them; the rest \<open>R\<close> comes in two copies.\<close>

type_synonym wsn = "nat list option list \<times> (nat list \<times> nat) option list \<times> (nat \<times> nat list) option list"

definition wsnb :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> wsn \<Rightarrow> (wsn, ecost) nrest" where
  "wsnb TY sd m d c x = (case x of (out, ks, os) \<Rightarrow> doN {
     ASSERT (3 * c + 2 < max_snat LENGTH('l) \<and> 2 * m + 1 < max_snat LENGTH('l) \<and> c < m
       \<and> 2 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l));
     j \<leftarrow> SPECc2 ''mul'' (*) 3 c;
     (A, out) \<leftarrow> mop_oarray_extract out j;
     j1 \<leftarrow> SPECc2 ''add'' (+) j 1;
     (B, out) \<leftarrow> mop_oarray_extract out j1;
     j2 \<leftarrow> SPECc2 ''add'' (+) j 2;
     (Z, out) \<leftarrow> mop_oarray_extract out j2;
     MIf sd
       (doN {
          ks \<leftarrow> mop_oarray_upd ks c (B, d);
          q \<leftarrow> SPECc2 ''mul'' (*) 2 c;
          c1 \<leftarrow> SPECc2 ''add'' (+) c 1;
          os \<leftarrow> mop_oarray_upd os q (c1, A);
          q1 \<leftarrow> SPECc2 ''add'' (+) q 1;
          os \<leftarrow> mop_oarray_upd os q1 (0, Z);
          RETURN (out, ks, os) })
       (doN {
          mc \<leftarrow> SPECc2 ''sub'' (-) m c;
          ks \<leftarrow> mop_oarray_upd ks mc (B, d);
          q \<leftarrow> SPECc2 ''mul'' (*) 2 mc;
          mc1 \<leftarrow> SPECc2 ''add'' (+) mc 1;
          os \<leftarrow> mop_oarray_upd os q (mc1, A);
          q1 \<leftarrow> SPECc2 ''sub'' (-) q 1;
          os \<leftarrow> mop_oarray_upd os q1 (0, Z);
          RETURN (out, ks, os) }) })"

definition wsnode :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list option list
    \<Rightarrow> ((nat list \<times> nat) option list \<times> (nat \<times> nat list) option list, ecost) nrest" where
  "wsnode TY sd m d R1 R2 out = doN {
     ASSERT (m + 1 < max_snat LENGTH('l) \<and> 2 * m + 1 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
     m1 \<leftarrow> SPECc2 ''add'' (+) m 1;
     ks \<leftarrow> mop_oarray_new m1;
     m2 \<leftarrow> SPECc2 ''mul'' (*) 2 m;
     m21 \<leftarrow> SPECc2 ''add'' (+) m2 1;
     os \<leftarrow> mop_oarray_new m21;
     (out, ks, os) \<leftarrow> wfor TY 0 m (wsnb TY sd m d) (out, ks, os);
     mop_oarray_free out;
     MIf sd
       (doN { ks \<leftarrow> mop_oarray_upd ks m (R1, d); os \<leftarrow> mop_oarray_upd os m2 (m1, R2); RETURN (ks, os) })
       (doN { ks \<leftarrow> mop_oarray_upd ks 0 (R1, d); os \<leftarrow> mop_oarray_upd os 0 (1, R2); RETURN (ks, os) }) }"

definition wside :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat
    \<Rightarrow> wcut option list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list option list \<Rightarrow> (wnode \<times> nat list option list, ecost) nrest" where
  "wside TY D d bS lw bN Ps np sd k cs R1 R2 bk = doN {
     bk \<leftarrow> wdmk TY k cs bk;
     ASSERT (3 * k < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and> 128 < max_snat LENGTH('l) \<and> 512 < max_snat LENGTH('l)
       \<and> 128 * bS < max_snat LENGTH('l) \<and> 512 * bN < max_snat LENGTH('l));
     m3 \<leftarrow> SPECc2 ''mul'' (*) 3 k;
     (out, bk) \<leftarrow> wdist TY Ps np m3 bk;
     (ks, os) \<leftarrow> wsnode TY sd k d R1 R2 out;
     t0 \<leftarrow> wdivz D bS;
     ASSERT (t0 + 1 < max_snat LENGTH('l));
     t \<leftarrow> SPECc2 ''add'' (+) t0 1;
     bi \<leftarrow> SPECc2 ''mul'' (*) 128 bS;
     bo \<leftarrow> SPECc2 ''mul'' (*) 512 bN;
     RETURN ((ks, t, bi, os, lw, bo), bk) }"

sepref_register "wsnb TYPE('l::len2)" "wsnode TYPE('l::len2)" "wside TYPE('l::len2)"

sepref_def wsnb_impl is "uncurry4 (PR_CONST (wsnb TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (bk_assn TYPE('l) \<times>\<^sub>a eoarray_assn (vs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))
          \<times>\<^sub>a eoarray_assn (snat_assn' TYPE('l) \<times>\<^sub>a vs_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a bk_assn TYPE('l) \<times>\<^sub>a eoarray_assn (vs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))
          \<times>\<^sub>a eoarray_assn (snat_assn' TYPE('l) \<times>\<^sub>a vs_assn TYPE('l))"
  unfolding PR_CONST_def wsnb_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wsnode_impl is "uncurry5 (PR_CONST (wsnode TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (vs_assn TYPE('l))\<^sup>d
      *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (bk_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a eoarray_assn (vs_assn TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)) \<times>\<^sub>a eoarray_assn (snat_assn' TYPE('l) \<times>\<^sub>a vs_assn TYPE('l))"
  unfolding PR_CONST_def wsnode_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wside_impl is "uncurry12 (PR_CONST (wside TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (eoarray_assn (wcut_assn TYPE('l)))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d *\<^sub>a (vs_assn TYPE('l))\<^sup>d
      *\<^sub>a (bk_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a bk_assn TYPE('l)"
  unfolding PR_CONST_def wside_def wdmk_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref


subsection \<open>The layout\<close>

definition wbfb :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list, ecost) nrest" where
  "wbfb TY Ps a i acc = doN {
     v \<leftarrow> mop_array_nth Ps i;
     t \<leftarrow> mop_array_nth a v;
     MIf t (doN { ASSERT (length acc + length acc + 1 < max_snat LENGTH('l)); mop_dpush acc v }) (RETURN acc) }"

definition wbfilt :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> (nat list, ecost) nrest" where
  "wbfilt TY Ps np a = doN { acc \<leftarrow> mop_dempty (snat_assn' TY) TY; wfor TY 0 np (wbfb TY Ps a) acc }"

definition wfcb :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wcut option list \<Rightarrow> (wcut option list, ecost) nrest" where
  "wfcb TY q cs = doN {
     (z, cs) \<leftarrow> mop_oarray_extract cs q;
     (case z of (out, pts, a, b, c1, c2) \<Rightarrow> doN { wforget pts; RETURN cs }) }"

definition wfcuts :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> wcut option list \<Rightarrow> (nat, ecost) nrest" where
  "wfcuts TY k cs = doN { cs \<leftarrow> wfor TY 0 k (wfcb TY) cs; mop_oarray_free cs; RETURN k }"

definition wenode :: "'l::len2 itself \<Rightarrow> (wnode, ecost) nrest" where
  "wenode TY = doN {
     ks \<leftarrow> mop_oarray_new 0;
     os \<leftarrow> mop_oarray_new 0;
     RETURN (ks, 1, 0, os, 0, 0) }"

sepref_register "wbfb TYPE('l::len2)" "wbfilt TYPE('l::len2)" "wfcuts TYPE('l::len2)"
  "wenode TYPE('l::len2)"

sepref_def wbfb_impl is "uncurry3 (PR_CONST (wbfb TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (vs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a vs_assn TYPE('l)"
  unfolding PR_CONST_def wbfb_def
  by sepref

sepref_def wbfilt_impl is "uncurry2 (PR_CONST (wbfilt TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>k
      \<rightarrow>\<^sub>a vs_assn TYPE('l)"
  unfolding PR_CONST_def wbfilt_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wfcuts_impl is "uncurry (PR_CONST (wfcuts TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (eoarray_assn (wcut_assn TYPE('l)))\<^sup>d \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wfcuts_def wfcb_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wenode_impl is "uncurry0 (PR_CONST (wenode TYPE('l::len2)))"
  :: "unit_assn\<^sup>k \<rightarrow>\<^sub>a wnode_assn TYPE('l::len2)"
  unfolding PR_CONST_def wenode_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

type_synonym wrws = "bool list \<times> bool list \<times> nat list \<times> nat list \<times> nat list option list \<times> wws"

abbreviation wrws_assn :: "'l::len2 itself \<Rightarrow> wrws \<Rightarrow> _ \<Rightarrow> assn" where
  "wrws_assn TY \<equiv> array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a array_assn (snat_assn' TY)
     \<times>\<^sub>a array_assn (snat_assn' TY) \<times>\<^sub>a bk_assn TY \<times>\<^sub>a wws_assn TY"

definition wshape :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wrws \<Rightarrow> (wnode \<times> wrws, ecost) nrest" where
  "wshape TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D d g h hs bS lw bN n Ps np x =
   (case x of (ua, wa, pa, qa, bk, ws) \<Rightarrow> doN {
     T \<leftarrow> wsum TY mass Ps np;
     ua \<leftarrow> wmark TY Ps np True ua;
     wa \<leftarrow> wmark TY Ps np True wa;
     cs \<leftarrow> mop_oarray_new np;
     (fk, sc, cs, k, ua, wa, ws) \<leftarrow> wcollect TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np (ua, wa, T, T, ws, cs);
     ASSERT (3 < max_snat LENGTH('l) \<and> 4 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
     sd \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 3;
     sf \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 4;
     side \<leftarrow> SPECc2 ''or'' (\<or>) sd sf;
     MIf side
       (doN {
          R1 \<leftarrow> MIf sd (wbfilt TY Ps np ua) (wbfilt TY Ps np wa);
          R2 \<leftarrow> MIf sd (wbfilt TY Ps np ua) (wbfilt TY Ps np wa);
          ua \<leftarrow> wmark TY Ps np False ua;
          wa \<leftarrow> wmark TY Ps np False wa;
          (nd, bk) \<leftarrow> wside TY D d bS lw bN Ps np sd k cs R1 R2 bk;
          RETURN (nd, (ua, wa, pa, qa, bk, ws)) })
       (doN {
          ua \<leftarrow> wmark TY Ps np False ua;
          wa \<leftarrow> wmark TY Ps np False wa;
          _ \<leftarrow> wfcuts TY k cs;
          hv \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 2;
          MIf hv
            (doN {
               (nd, ua, pa, qa, ws) \<leftarrow> wheavy TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs Ps np sc ua pa qa ws;
               RETURN (nd, (ua, wa, pa, qa, bk, ws)) })
            (doN { nd \<leftarrow> wenode TY; RETURN (nd, (ua, wa, pa, qa, bk, ws)) }) }) })"

sepref_register "wshape TYPE('l::len2)"

abbreviation "uncurry24 f \<equiv> uncurry (uncurry (uncurry (uncurry21 f)))"

sepref_def wshape_impl is "uncurry24 (PR_CONST (wshape TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wrws_assn TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a wnode_assn TYPE('l) \<times>\<^sub>a wrws_assn TYPE('l)"
  unfolding PR_CONST_def wshape_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver


subsection \<open>Loops priced per index\<close>

lemma costmult_one: "1 *m (K :: ('x, nat) acost) = K" by (cases K) (simp add: costmult_def)

lemma lift_acost_ge0: "0 \<le> lift_acost (C :: ('x, nat) acost)"
  by (cases C) (simp add: lift_acost_def less_eq_acost_def zero_acost_def)

lemma sum_list_costmult: "sum_list (map (\<lambda>i. n i *m (K :: ('x, nat) acost)) xs) = sum_list (map n xs) *m K"
  by (induction xs) (simp_all add: costmult_add_left)

lemma sum_list_acost_mono:
  "(\<And>i. i \<in> set xs \<Longrightarrow> (f i :: ('x, nat) acost) \<le> g i) \<Longrightarrow> sum_list (map f xs) \<le> sum_list (map g xs)"
  by (induction xs) (auto intro: acost_add_mono_nat acost_le_refl)

lemma wfor_nrule:
  fixes C :: "nat \<Rightarrow> (char list, nat) acost"
  assumes ab: "a \<le> b" "b < max_snat LENGTH('l::len2)" and I0: "I a s\<^sub>0" and wfC: "\<And>i. wfR2 (C i)"
    and step: "\<And>i s. a \<le> i \<Longrightarrow> i < b \<Longrightarrow> I i s \<Longrightarrow> body i s \<le> SPECT (emb (I (Suc i)) (lift_acost (C i)))"
    and C: "\<And>i. a \<le> i \<Longrightarrow> i < b \<Longrightarrow> C i + for_it_cost \<le> n i *m K" and E: "for_exit_cost \<le> K"
  shows "wfor TYPE('l) a b body s\<^sub>0 \<le> SPECT (emb (I b) (lift_acost ((sum_list (map n [a..<b]) + 1) *m K)))"
proof -
  have "sum_list (map (\<lambda>i. C i + for_it_cost) [a..<b]) + for_exit_cost \<le> sum_list (map (\<lambda>i. n i *m K) [a..<b]) + K"
    by (intro acost_add_mono_nat sum_list_acost_mono E) (use C in auto)
  also have "\<dots> = (sum_list (map n [a..<b]) + 1) *m K" by (simp only: sum_list_costmult costmult_add_left costmult_one)
  finally have c: "sum_list (map (\<lambda>i. C i + for_it_cost) [a..<b]) + for_exit_cost \<le> (sum_list (map n [a..<b]) + 1) *m K" .
  show ?thesis by (rule spec_weaken[OF wfor_rule[OF ab I0 wfC step] c])
qed

subsection \<open>Pushing onto the buckets\<close>

definition bpush :: "nat \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "bpush j l bk = fold (\<lambda>v a. a[v := a ! v @ [j]]) l bk"

lemma bpush_snoc: "bpush j (l @ [v]) bk = (bpush j l bk)[v := bpush j l bk ! v @ [j]]"
  by (simp add: bpush_def)

lemma bpush_length [simp]: "length (bpush j l bk) = length bk"
  unfolding bpush_def by (induction l arbitrary: bk) simp_all

lemma bpush_nth:
  assumes "distinct l" "set l \<subseteq> {..<length bk}" "u < length bk"
  shows "bpush j l bk ! u = (if u \<in> set l then bk ! u @ [j] else bk ! u)"
  using assms
proof (induction l arbitrary: bk)
  case Nil then show ?case by (simp add: bpush_def)
next
  case (Cons v l)
  have v: "v < length bk" "v \<notin> set l" "distinct l" using Cons.prems by auto
  have IH: "bpush j l (bk[v := bk ! v @ [j]]) ! u = (if u \<in> set l then bk[v := bk ! v @ [j]] ! u @ [j] else bk[v := bk ! v @ [j]] ! u)"
    using Cons.IH[OF v(3)] Cons.prems by auto
  show ?case using IH v Cons.prems(3) by (cases "u = v") (auto simp: bpush_def)
qed

fun dist_fw :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "dist_fw j [] bk = bk"
| "dist_fw j (l # Ls) bk = dist_fw (Suc j) Ls (bpush j l bk)"

lemma dist_fw_length [simp]: "length (dist_fw j Ls bk) = length bk"
  by (induction Ls arbitrary: j bk) simp_all

lemma dist_fw_append: "dist_fw j (Ls1 @ Ls2) bk = dist_fw (j + length Ls1) Ls2 (dist_fw j Ls1 bk)"
  by (induction Ls1 arbitrary: j bk) simp_all

lemma dist_fw_nth:
  assumes "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length bk}" and v: "v < length bk"
  shows "dist_fw j Ls bk ! v = bk ! v @ map (\<lambda>i. j + i) (filter (\<lambda>i. v \<in> set (Ls ! i)) [0..<length Ls])"
using assms(1) v proof (induction Ls arbitrary: j bk)
  case Nil then show ?case by simp
next
  case (Cons l Ls)
  let ?b = "bpush j l bk"
  have p: "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length ?b}" "distinct l" "set l \<subseteq> {..<length bk}"
    using Cons.prems by auto
  have IH: "dist_fw (Suc j) Ls ?b ! v = ?b ! v @ map (\<lambda>i. Suc j + i) (filter (\<lambda>i. v \<in> set (Ls ! i)) [0..<length Ls])"
    using Cons.IH[OF p(1)] Cons.prems(2) by simp
  have up: "[0..<Suc (length Ls)] = 0 # map Suc [0..<length Ls]" by (simp add: upt_conv_Cons map_Suc_upt)
  have fm: "filter (\<lambda>i. v \<in> set ((l # Ls) ! i)) (map Suc [0..<length Ls]) =
      map Suc (filter (\<lambda>i. v \<in> set (Ls ! i)) [0..<length Ls])"
    by (simp add: filter_map comp_def)
  have mm: "map (\<lambda>i. j + i) (map Suc xs) = map (\<lambda>i. Suc j + i) xs" for xs :: "nat list" by simp
  have B: "bpush j l bk ! v = (if v \<in> set l then bk ! v @ [j] else bk ! v)" by (rule bpush_nth[OF p(2,3) Cons.prems(2)])
  show ?case unfolding dist_fw.simps IH B length_Cons up
    by (cases "v \<in> set l") (simp_all only: filter.simps nth_Cons_0 fm mm if_True if_False list.map append_Cons, simp_all)
qed

lemma dist_fw_mk:
  assumes "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length bk}" and e: "\<forall>v<length bk. bk ! v = []"
  shows "dist_fw 0 Ls bk = dist_mk 0 Ls bk"
proof (rule nth_equalityI)
  show "length (dist_fw 0 Ls bk) = length (dist_mk 0 Ls bk)" by (simp add: dist_mk_length)
  fix v assume "v < length (dist_fw 0 Ls bk)"
  then have v: "v < length bk" by simp
  show "dist_fw 0 Ls bk ! v = dist_mk 0 Ls bk ! v"
    using dist_fw_nth[OF assms(1) v, of 0] dist_mk_spec[OF assms(1) v, of 0] e v by simp
qed

subsection \<open>Putting the vertices into their lists\<close>

definition oput :: "nat \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "oput v l out = fold (\<lambda>j a. a[j := a ! j @ [v]]) l out"

lemma oput_bpush: "oput v l out = bpush v l out"
  by (simp add: oput_def bpush_def)

definition dout_fw :: "nat list \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "dout_fw Ps bk out = fold (\<lambda>v a. oput v (bk ! v) a) Ps out"

lemma dout_fw_snoc: "dout_fw (Ps @ [v]) bk out = oput v (bk ! v) (dout_fw Ps bk out)"
  by (simp add: dout_fw_def)

lemma dout_fw_length [simp]: "length (dout_fw Ps bk out) = length out"
  by (induction Ps rule: rev_induct) (simp_all add: dout_fw_def[of "[]"] dout_fw_snoc oput_bpush)

lemma dout_fw_nth:
  assumes "\<forall>v \<in> set Ps. distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<length out}" and j: "j < length out"
  shows "dout_fw Ps bk out ! j = out ! j @ filter (\<lambda>v. j \<in> set (bk ! v)) Ps"
using assms(1) proof (induction Ps rule: rev_induct)
  case Nil then show ?case by (simp add: dout_fw_def)
next
  case (snoc v Ps)
  have p: "\<forall>v \<in> set Ps. distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<length out}" "distinct (bk ! v)"
    "set (bk ! v) \<subseteq> {..<length (dout_fw Ps bk out)}" using snoc.prems by auto
  show ?case using snoc.IH[OF p(1)] bpush_nth[OF p(2,3), of j v] j by (simp add: dout_fw_snoc oput_bpush)
qed


subsection \<open>Costs in units of one vector\<close>

text \<open>Each machine block below is bounded by a number of copies of one cost vector \<open>K\<close>;
  binds add the numbers.\<close>

lemma spec_bindK:
  fixes K :: "(char list, nat) acost"
  assumes "m \<le> SPECT (emb P (lift_acost (a *m K)))" "\<And>x. P x \<Longrightarrow> f x \<le> SPECT (emb Q (lift_acost (b *m K)))"
  shows "bindT m f \<le> SPECT (emb Q (lift_acost ((a + b) *m K)))"
  using spec_bind[OF assms] by (simp add: costmult_add_left)

lemma spec_retK: "P x \<Longrightarrow> RETURNT x \<le> SPECT (emb P (lift_acost (n *m (K :: (char list, nat) acost))))"
  by (auto simp: RETURNT_def le_fun_def emb'_def lift_acost_ge0)

lemma spec_assertK: "\<phi> \<Longrightarrow> m \<le> S \<Longrightarrow> bindT (ASSERT \<phi>) (\<lambda>_. m) \<le> S"
  by simp

lemma spec_moreK:
  "m \<le> SPECT (emb P (lift_acost (a *m (K :: (char list, nat) acost)))) \<Longrightarrow> a \<le> b \<Longrightarrow> m \<le> SPECT (emb P (lift_acost (b *m K)))"
  by (rule spec_weaken[OF _ costmult_mono_left])

lemma spec_postK: "m \<le> SPECT (emb P T) \<Longrightarrow> (\<And>x. P x \<Longrightarrow> Q x) \<Longrightarrow> m \<le> SPECT (emb Q T)"
  by (erule order_trans) (auto simp: le_fun_def emb'_def)

lemma spec_oneK:
  "m \<le> SPECT (emb P (lift_acost C)) \<Longrightarrow> C \<le> (K :: (char list, nat) acost) \<Longrightarrow> m \<le> SPECT (emb P (lift_acost (1 *m K)))"
  by (rule spec_weaken) simp_all

lemma specc2_spec: "SPECc2 n f a b \<le> SPECT (emb (\<lambda>r. r = f a b) (lift_acost (cost n 1)))"
  unfolding SPECc2_def by (auto simp: le_fun_def emb'_def lift_acost_cost one_enat_def)

lemma specc2_K: "cost n 1 \<le> K \<Longrightarrow> SPECc2 n f a b \<le> SPECT (emb (\<lambda>r. r = f a b) (lift_acost (1 *m K)))"
  apply (rule spec_weaken[OF specc2_spec])
  by (simp add: costmult_one)

lemma dlen_K: "mop_dlen xs \<le> SPECT (emb (\<lambda>r. r = length xs) (lift_acost (0 *m K)))"
  unfolding mop_dlen_def by simp

lemma wforget_K: "wforget x \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding wforget_def by (simp add: lift_acost_zero)

lemma vforget_K: "vforget x \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding vforget_def by (simp add: lift_acost_zero)

definition blk_wm :: "(char list, nat) acost" where "blk_wm = cost ''icmp_slt'' 1 + cost ''if'' 1"

lemma wmin_spec: "wmin TYPE('l::len2) a n \<le> SPECT (emb (\<lambda>r. r = min a n) (lift_acost blk_wm))"
  unfolding wmin_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by ((rule emb_leI, (auto; fail), (unfold blk_wm_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?))+

lemma wmin_K: "blk_wm \<le> K \<Longrightarrow> wmin TYPE('l::len2) a n \<le> SPECT (emb (\<lambda>r. r = min a n) (lift_acost (1 *m K)))"
  by (rule spec_oneK[OF wmin_spec])

definition blk_bp :: "(char list, nat) acost" where
  "blk_bp = mop_array_nth_cost + dpush_acost + mop_array_upd_cost"

definition blk_rb :: "(char list, nat) acost" where "blk_rb = mop_array_nth_cost + blk_bp"

lemma wfR2_blk_rb: "wfR2 blk_rb"
  unfolding blk_rb_def blk_bp_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)

lemma wbpush_spec:
  assumes v: "v < length bk" and f: "length (bk ! v) + length (bk ! v) + 1 < max_snat LENGTH('l::len2)"
  shows "wbpush TYPE('l) v j (map Some bk) \<le> SPECT (emb (\<lambda>r. r = (map Some (bk[v := bk ! v @ [j]]), v)) (lift_acost blk_bp))"
  unfolding wbpush_def mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def mop_dpush_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using v f
  apply (simp_all add: nth_list_update)
  apply (rule emb_leI)
   apply (simp add: map_update)
  unfolding blk_bp_def
  by (simp add: lift_acost_propagate lift_acost_cost add_ac cost_same_curr_add cost_same_curr_left_add)

lemma wrb_spec:
  assumes i: "i < length pts" and v: "snd (pts ! i) < length bk"
    and f: "length (bk ! snd (pts ! i)) + length (bk ! snd (pts ! i)) + 1 < max_snat LENGTH('l::len2)"
  shows "wrb TYPE('l) pts j i (map Some bk)
    \<le> SPECT (emb (\<lambda>r. r = map Some (bk[snd (pts ! i) := bk ! snd (pts ! i) @ [j]])) (lift_acost blk_rb))"
proof -
  obtain k u where e: "pts ! i = (k, u)" by (cases "pts ! i") auto
  have u: "u = snd (pts ! i)" using e by simp
  note A = Radix_W.dnth_spec[OF i, unfolded e]
  show ?thesis unfolding wrb_def blk_rb_def u[symmetric]
    apply (rule spec_bind[OF A])
    apply hypsubst
    apply (simp only: prod.case)
    apply (rule spec_bind[OF wbpush_spec[OF v f, unfolded u[symmetric]], where C = 0, simplified])
    by (simp add: ret_spec)
qed

lemma bpush_len_le: "distinct l \<Longrightarrow> set l \<subseteq> {..<length bk} \<Longrightarrow> u < length bk \<Longrightarrow> length (bpush j l bk ! u) \<le> Suc (length (bk ! u))"
  by (simp add: bpush_nth)

lemma wrl_spec:
  assumes ab: "lo \<le> hi" "hi \<le> length pts" "hi < max_snat LENGTH('l::len2)" and d: "distinct (map snd pts)"
    and V: "\<forall>x\<in>set pts. snd x < length bk" and M: "\<forall>u<length bk. length (bk ! u) \<le> M"
    and f: "M + M + 1 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K"
  shows "wfor TYPE('l) lo hi (wrb TYPE('l) pts j) (map Some bk)
    \<le> SPECT (emb (\<lambda>r. r = map Some (bpush j (map snd (drop lo (take hi pts))) bk)) (lift_acost ((hi - lo + 1) *m K)))"
proof -
  let ?I = "\<lambda>i s. s = map Some (bpush j (map snd (drop lo (take i pts))) bk)"
  have W: "wfor TYPE('l) lo hi (wrb TYPE('l) pts j) (map Some bk)
      \<le> SPECT (emb (?I hi) (lift_acost ((sum_list (map (\<lambda>_. 1) [lo..<hi]) + 1) *m K)))"
  proof (rule wfor_nrule[OF ab(1,3), where I = "?I" and C = "\<lambda>_. blk_rb"])
    show "?I lo (map Some bk)" by (simp add: bpush_def)
    show "wfR2 blk_rb" by (rule wfR2_blk_rb)
    show "blk_rb + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K" using K by simp_all
  next
    fix i s assume i: "lo \<le> i" "i < hi" and s: "?I i s"
    let ?l = "map snd (drop lo (take i pts))" and ?v = "snd (pts ! i)"
    have il: "i < length pts" using i ab by simp
    have dl: "distinct ?l"
    proof -
      have "distinct (map snd (take i pts))" using d by (metis distinct_take take_map)
      then show ?thesis by (metis distinct_drop drop_map)
    qed
    have sub: "set (drop lo (take i pts)) \<subseteq> set pts"
      by (rule subset_trans[OF set_drop_subset set_take_subset])
    have sl: "set ?l \<subseteq> {..<length bk}" using V sub by auto
    have nv: "?v \<notin> set ?l"
    proof
      assume "?v \<in> set ?l"
      then obtain t where t: "t < i - lo" "snd (pts ! (lo + t)) = ?v" using il
        by (auto simp: in_set_conv_nth nth_drop)
      have q: "lo \<le> lo + t" "lo + t < i" "snd (pts ! (lo + t)) = ?v"
        using t by simp_all
      have "lo + t < length pts" using q il by simp
      then show False using q il nth_eq_iff_index_eq[OF d, of "lo + t" i] by simp
    qed
    have vb: "?v < length bk" using V il by simp
    have e: "bpush j ?l bk ! ?v = bk ! ?v" using bpush_nth[OF dl sl vb] nv by simp
    have ff: "length (bpush j ?l bk ! ?v) + length (bpush j ?l bk ! ?v) + 1 < max_snat LENGTH('l)"
      using M[rule_format, OF vb] f unfolding e by linarith
    have tk: "drop lo (take (Suc i) pts) = drop lo (take i pts) @ [pts ! i]"
      using i il by (simp add: take_Suc_conv_app_nth)
    show "wrb TYPE('l) pts j i s \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_rb))"
      unfolding s
      by (rule spec_postK[OF wrb_spec[OF il _ ff]]) (simp_all add: vb tk bpush_snoc)
  qed
  show ?thesis using W by (simp add: sum_list_triv)
qed

lemma cut3_cutab: "cut3 (cutab (out, pts, a, b, c1, c2)) = [map snd (take a pts), map snd (take b pts), map snd (drop c1 (take c2 pts))]"
  unfolding cutab_def cut3_def
  by (simp add: take_map drop_map map_map comp_def hrec_def split_def)

lemma dist_fw3: "dist_fw j [x, y, z] bk = bpush (j + 2) z (bpush (j + 1) y (bpush j x bk))"
  by simp


lemma bpush_M:
  assumes "distinct l" "set l \<subseteq> {..<length bk}" "\<forall>u<length bk. length (bk ! u) \<le> M"
  shows "\<forall>u<length (bpush j l bk). length (bpush j l bk ! u) \<le> Suc M"
  using assms bpush_nth[OF assms(1,2)] by (auto simp: le_SucI)

lemma snd_take_facts:
  assumes "distinct (map snd pts)" "\<forall>x\<in>set pts. snd x < n"
  shows "distinct (map snd (take a pts))" "set (map snd (take a pts)) \<subseteq> {..<n}"
    "distinct (map snd (drop c (take a pts)))" "set (map snd (drop c (take a pts))) \<subseteq> {..<n}"
proof -
  have t: "map snd (take a pts) = take a (map snd pts)" "map snd (drop c (take a pts)) = drop c (take a (map snd pts))"
    by (simp_all add: take_map drop_map)
  show "distinct (map snd (take a pts))" "distinct (map snd (drop c (take a pts)))" unfolding t using assms(1) by simp_all
  have V: "set (map snd pts) \<subseteq> {..<n}" using assms(2) by auto
  have A: "set (take a (map snd pts)) \<subseteq> {..<n}" by (rule subset_trans[OF set_take_subset V])
  have Z: "set (drop c (take a (map snd pts))) \<subseteq> {..<n}" by (rule subset_trans[OF set_drop_subset A])
  show "set (map snd (take a pts)) \<subseteq> {..<n}" "set (map snd (drop c (take a pts))) \<subseteq> {..<n}"
    unfolding t by (rule A, rule Z)
qed

lemma wcutb_spec:
  assumes d: "distinct (map snd pts)" and V: "\<forall>x\<in>set pts. snd x < length bk" and M: "\<forall>u<length bk. length (bk ! u) \<le> M"
    and f: "M + M + 5 < max_snat LENGTH('l::len2)" "length pts < max_snat LENGTH('l)" "j + 2 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "blk_wm \<le> K" "cost ''add'' 1 \<le> K"
  shows "wcutb TYPE('l) j (out, pts, a, b, c1, c2) (map Some bk) \<le> SPECT (emb
      (\<lambda>r. r = map Some (dist_fw j (cut3 (cutab (out, pts, a, b, c1, c2))) bk))
      (lift_acost ((sum_list (map length (cut3 (cutab (out, pts, a, b, c1, c2)))) + 9) *m K)))"
proof -
  let ?n = "length pts"
  let ?A = "map snd (take a pts)" and ?B = "map snd (take b pts)" and ?Z = "map snd (drop c1 (take c2 pts))"
  let ?b1 = "bpush j ?A bk"
  let ?b2 = "bpush (j + 1) ?B ?b1"
  let ?b3 = "bpush (j + 2) ?Z ?b2"
  note SA = snd_take_facts[OF d V, of a] and SB = snd_take_facts[OF d V, of b]
  have M1: "\<forall>u<length ?b1. length (?b1 ! u) \<le> Suc M" by (rule bpush_M[OF SA(1,2) M])
  have M2: "\<forall>u<length ?b2. length (?b2 ! u) \<le> Suc (Suc M)" by (rule bpush_M[OF SB(1) _ M1]) (use SB(2) in simp)
  have V1: "\<forall>x\<in>set pts. snd x < length ?b1" "\<forall>x\<in>set pts. snd x < length ?b2" using V by simp_all
  have f1: "M + M + 1 < max_snat LENGTH('l)" "Suc M + Suc M + 1 < max_snat LENGTH('l)"
    "Suc (Suc M) + Suc (Suc M) + 1 < max_snat LENGTH('l)" using f(1) by simp_all
  have mn: "min x ?n \<le> ?n" "min x ?n < max_snat LENGTH('l)" for x using f(2) by simp_all
  have take_min: "take (min n (length xs)) xs = take n xs" for xs :: "'a list" and n
    by (cases "n \<le> length xs") (simp_all add: min_def)
  have ac: "j + 2 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l)" using f(3) by linarith
  have L1: "wfor TYPE('l) 0 (min a ?n) (wrb TYPE('l) pts j) (map Some bk)
      \<le> SPECT (emb (\<lambda>r. r = map Some ?b1) (lift_acost ((length ?A + 1) *m K)))"
    using wrl_spec[OF _ mn(1,2) d V M f1(1) K(1,2), of 0 a j] by (simp add: take_min min.commute)
  have L2: "wfor TYPE('l) 0 (min b ?n) (wrb TYPE('l) pts (j + 1)) (map Some ?b1)
      \<le> SPECT (emb (\<lambda>r. r = map Some ?b2) (lift_acost ((length ?B + 1) *m K)))"
    using wrl_spec[OF _ mn(1,2) d V1(1) M1 f1(2) K(1,2), of 0 b "j + 1"] by (simp add: take_min min.commute)
  have drop_min: "drop (min n (length xs)) xs = drop n xs" for xs :: "'a list" and n
    by (cases "n \<le> length xs") (simp_all add: min_def)
  have dz: "drop (min c1 (min c2 ?n)) (take (min c2 ?n) pts) = drop c1 (take c2 pts)"
    using drop_min[of c1 "take c2 pts"] by (simp add: take_min min.commute)
  have L3: "wfor TYPE('l) (min c1 (min c2 ?n)) (min c2 ?n) (wrb TYPE('l) pts (j + 2)) (map Some ?b2)
      \<le> SPECT (emb (\<lambda>r. r = map Some ?b3) (lift_acost ((length ?Z + 1) *m K)))"
  proof -
    have cnt: "min c2 ?n - min c1 (min c2 ?n) = length ?Z" by (simp add: min_def)
    have lm: "min c1 (min c2 ?n) \<le> min c2 ?n" by (rule min.cobounded2)
    show ?thesis using wrl_spec[OF lm mn(1,2) d V1(2) M2 f1(3) K(1,2), of "j + 2", unfolded dz cnt] .
  qed
  have val: "?b3 = dist_fw j (cut3 (cutab (out, pts, a, b, c1, c2))) bk"
    unfolding cut3_cutab dist_fw3 ..
  have cnt: "sum_list (map length (cut3 (cutab (out, pts, a, b, c1, c2)))) = length ?A + length ?B + length ?Z"
    unfolding cut3_cutab by simp
  show ?thesis
    unfolding wcutb_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF dlen_K], hypsubst)
     apply (rule spec_bindK[OF wmin_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF L1], hypsubst)
     apply (rule spec_assertK[OF ac])
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF wmin_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF L2], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(4)]], hypsubst)
     apply (rule spec_bindK[OF wmin_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF wmin_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF L3], hypsubst)
     apply (rule spec_bindK[OF wforget_K])
     apply (rule spec_retK[where n = 0])
     apply (simp only: val)
    unfolding cnt by simp
qed


subsection \<open>All cuts into the buckets\<close>

lemma extract_spec:
  assumes "c < length cs" "cs ! c \<noteq> None"
  shows "mop_oarray_extract cs c \<le> SPECT (emb (\<lambda>r. r = (the (cs ! c), cs[c := None])) (lift_acost mop_array_nth_cost))"
  unfolding mop_oarray_extract_def mop_eo_extract_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (use assms in simp; fail))+
  done

lemma rnone_step:
  assumes "c < length cs"
  shows "(replicate c None @ drop c cs) ! c = cs ! c" "length (replicate c None @ drop c cs) = length cs"
    "(replicate c None @ drop c cs)[c := None] = replicate (Suc c) None @ drop (Suc c) cs"
proof -
  have d: "drop c cs = cs ! c # drop (Suc c) cs" using assms by (simp add: Cons_nth_drop_Suc)
  show "(replicate c None @ drop c cs) ! c = cs ! c" unfolding d by (simp add: nth_append)
  show "length (replicate c None @ drop c cs) = length cs" using assms by simp
  show "(replicate c None @ drop c cs)[c := None] = replicate (Suc c) None @ drop (Suc c) cs"
    unfolding d by (simp add: list_update_append replicate_append_same[symmetric])
qed

lemma cutab_hrec: "map snd (map hrec pts) = map snd pts"
  by (induction pts) (auto simp: hrec_def)

lemma rgood_cutab:
  assumes "rgood P (cutab z)"
  shows "distinct (map snd (fst (snd z)))" "\<forall>x\<in>set (fst (snd z)). snd x \<in> P"
proof -
  obtain out pts a b c1 c2 where z: "z = (out, pts, a, b, c1, c2)" by (cases z) auto
  have h: "snd (hrec t) = snd t" for t :: "nat \<times> nat" by (cases t) (simp add: hrec_def)
  show "distinct (map snd (fst (snd z)))" "\<forall>x\<in>set (fst (snd z)). snd x \<in> P"
    using assms unfolding z cutab_def rgood_def
    by (auto simp: h comp_def image_image)
qed

lemma len_cut3: "length (concat (map cut3 zs)) = 3 * length zs"
  by (induction zs) (simp_all add: cut3_def)

lemma dist_fw_len_le:
  assumes "\<forall>l \<in> set Ls. distinct l \<and> set l \<subseteq> {..<length bk}" "\<forall>v<length bk. bk ! v = []"
  shows "\<forall>u<length (dist_fw 0 Ls bk). length (dist_fw 0 Ls bk ! u) \<le> length Ls"
proof (intro allI impI)
  fix u assume "u < length (dist_fw 0 Ls bk)"
  then have u: "u < length bk" by simp
  have "length (filter (\<lambda>i. u \<in> set (Ls ! i)) [0..<length Ls]) \<le> length Ls"
    using length_filter_le[of _ "[0..<length Ls]"] by simp
  then show "length (dist_fw 0 Ls bk ! u) \<le> length Ls" using dist_fw_nth[OF assms(1) u, of 0] assms(2) u by simp
qed

lemma wdmb_spec:
  assumes c: "c < length cs" "cs ! c \<noteq> None" and d: "distinct (map snd (fst (snd (the (cs ! c)))))"
    and V: "\<forall>x\<in>set (fst (snd (the (cs ! c)))). snd x < length bk" and M: "\<forall>u<length bk. length (bk ! u) \<le> M"
    and f: "M + M + 5 < max_snat LENGTH('l::len2)" "length (fst (snd (the (cs ! c)))) < max_snat LENGTH('l)"
      "3 * c + 3 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "blk_wm \<le> K" "cost ''add'' 1 \<le> K"
      "mop_array_nth_cost \<le> K" "cost ''mul'' 1 \<le> K"
  shows "wdmb TYPE('l) c (cs, map Some bk) \<le> SPECT (emb
      (\<lambda>r. r = (cs[c := None], map Some (dist_fw (3 * c) (cut3 (cutab (the (cs ! c)))) bk)))
      (lift_acost ((sum_list (map length (cut3 (cutab (the (cs ! c))))) + 11) *m K)))"
proof -
  obtain out pts a b c1 c2 where z: "the (cs ! c) = (out, pts, a, b, c1, c2)" by (cases "the (cs ! c)") auto
  have d': "distinct (map snd pts)" "\<forall>x\<in>set pts. snd x < length bk" "length pts < max_snat LENGTH('l)"
    using d V f(2) z by simp_all
  have f3: "3 * c + 2 < max_snat LENGTH('l)" using f(3) by linarith
  have ac: "3 * c < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l)" using f(3) by linarith
  note CU = wcutb_spec[OF d'(1,2) M f(1) d'(3) f3 K(1-4), of out a b c1 c2]
  have X: "mop_oarray_extract cs c \<le> SPECT (emb (\<lambda>r. r = ((out, pts, a, b, c1, c2), cs[c := None])) (lift_acost (1 *m K)))"
    using spec_oneK[OF extract_spec[OF c] K(5)] z by simp
  show ?thesis
    unfolding wdmb_def prod.case z
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF X])
     apply (simp only: prod.case)
     apply hypsubst
     apply (rule spec_assertK[OF ac])
     apply (rule spec_bindK[OF specc2_K[OF K(6)]], hypsubst)
     apply (rule spec_bindK[OF CU], hypsubst)
     apply (rule spec_retK[where n = 0])
     apply (rule refl)
    by simp
qed


lemma oarray_free_K: "set xs \<subseteq> {None} \<Longrightarrow> mop_oarray_free xs \<le> SPECT (emb (\<lambda>r. r = ()) (lift_acost (0 *m K)))"
  unfolding mop_oarray_free_def
  by (rule spec_assertK) (assumption, simp add: consume_RETURNT lift_acost_zero ret_spec emb'_def le_fun_def)

abbreviation czs :: "nat \<Rightarrow> wcut option list \<Rightarrow> rtrial list" where
  "czs k cs \<equiv> map (cutab \<circ> the) (take k cs)"

lemma wdmk_spec:
  assumes k: "k \<le> length cs" and S: "\<forall>q<k. cs ! q \<noteq> None" and Nn: "\<forall>q. k \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None"
    and G: "\<forall>z \<in> set (czs k cs). rgood P z" and PN: "P \<subseteq> {..<length bk}" and e: "\<forall>v<length bk. bk ! v = []"
    and f: "6 * k + 5 < max_snat LENGTH('l::len2)" "\<forall>q<k. length (fst (snd (the (cs ! q)))) < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "blk_wm \<le> K" "cost ''add'' 1 \<le> K"
      "mop_array_nth_cost \<le> K" "cost ''mul'' 1 \<le> K" "wfR2 K"
  shows "wdmk TYPE('l) k cs (map Some bk) \<le> SPECT (emb
      (\<lambda>r. r = map Some (dist_mk 0 (concat (map cut3 (czs k cs))) bk))
      (lift_acost ((sum_list (map length (concat (map cut3 (czs k cs)))) + 12 * k + 1) *m K)))"
proof -
  let ?L = "\<lambda>c. concat (map cut3 (czs c cs))"
  let ?I = "\<lambda>c x. x = (replicate c None @ drop c cs, map Some (dist_fw 0 (?L c) bk))"
  let ?n = "\<lambda>c. sum_list (map length (cut3 (cutab (the (cs ! c))))) + 12"
  have kl: "k < max_snat LENGTH('l)" using f(1) by simp
  have Ls: "\<forall>l \<in> set (?L c). distinct l \<and> set l \<subseteq> {..<length bk}" if "c \<le> k" for c
  proof -
    have sub: "set (take c cs) \<subseteq> set (take k cs)"
      by (rule set_take_subset_set_take[OF that])
    have "\<forall>z \<in> set (czs c cs). rgood P z" using G sub by auto
    then have "\<forall>l \<in> set (?L c). distinct l \<and> set l \<subseteq> P"
      by (auto dest!: cut3_good(1))
    then show ?thesis using PN by blast
  qed
  have W: "wfor TYPE('l) 0 k (wdmb TYPE('l)) (cs, map Some bk)
      \<le> SPECT (emb (?I k) (lift_acost ((sum_list (map ?n [0..<k]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le kl, where I = "?I" and C = "\<lambda>c. (?n c - 1) *m K"])
    show "?I 0 (cs, map Some bk)" by simp
    show "wfR2 ((?n c - 1) *m K)" for c using K(7) by (rule wfR2_costmult)
    show "(?n c - 1) *m K + for_it_cost \<le> ?n c *m K" for c
    proof -
      have i: "for_it_cost \<le> K"
        by (rule acost_le_trans_nat[OF _ K(1)], rule acost_le_add_left_trans, rule acost_le_refl)
      have "(?n c - 1) *m K + for_it_cost \<le> (?n c - 1) *m K + 1 *m K"
        by (intro acost_add_mono_nat acost_le_refl) (simp add: costmult_one i)
      also have "\<dots> = (?n c - 1 + 1) *m K" by (rule costmult_add_left[symmetric])
      also have "\<dots> = ?n c *m K" by (simp add: add.commute)
      finally show ?thesis .
    qed
    show "for_exit_cost \<le> K" by (rule K(2))
  next
    fix c x assume c: "0 \<le> c" "c < k" and x: "?I c x"
    have cl: "c < length cs" using c k by simp
    have sc: "cs ! c \<noteq> None" using S c by simp
    note R = rnone_step[OF cl]
    have tk: "take (Suc c) cs = take c cs @ [cs ! c]" using cl by (simp add: take_Suc_conv_app_nth)
    have idx: "c < length (take k cs)" using c k by simp
    have mem: "cs ! c \<in> set (take k cs)" using nth_mem[OF idx] c by simp
    have g: "rgood P (cutab (the (cs ! c)))" using G mem by auto
    note gc = rgood_cutab[OF g]
    have V: "\<forall>x\<in>set (fst (snd (the (cs ! c)))). snd x < length (dist_fw 0 (?L c) bk)" using gc(2) PN by auto
    have lc: "length (?L c) = 3 * c"
      by (simp only: len_cut3 length_map length_take min.absorb2[OF less_imp_le[OF cl]])
    have M: "\<forall>u<length (dist_fw 0 (?L c) bk). length (dist_fw 0 (?L c) bk ! u) \<le> 3 * c"
      by (rule dist_fw_len_le[OF Ls[OF less_imp_le[OF c(2)]] e, unfolded lc])
    have f1: "3 * c + 3 * c + 5 < max_snat LENGTH('l)" "3 * c + 3 < max_snat LENGTH('l)" using f(1) c by linarith+
    have W1: "wdmb TYPE('l) c (replicate c None @ drop c cs, map Some (dist_fw 0 (?L c) bk)) \<le> SPECT (emb
      (\<lambda>r. r = ((replicate c None @ drop c cs)[c := None],
        map Some (dist_fw (3 * c) (cut3 (cutab (the (cs ! c)))) (dist_fw 0 (?L c) bk))))
      (lift_acost ((sum_list (map length (cut3 (cutab (the (cs ! c))))) + 11) *m K)))"
      using wdmb_spec[of c "replicate c None @ drop c cs", unfolded R(1,2), OF cl sc gc(1) V M f1(1) f(2)[rule_format, OF c(2)] f1(2) K(1-6)] .
    have v: "dist_fw (3 * c) (cut3 (cutab (the (cs ! c)))) (dist_fw 0 (?L c) bk) = dist_fw 0 (?L (Suc c)) bk"
      unfolding tk by (simp only: map_append list.map concat_append concat.simps append_Nil dist_fw_append dist_fw.simps(1) lc add_0 comp_apply)
    have n_eq: "?n c - 1 = sum_list (map length (cut3 (cutab (the (cs ! c))))) + 11"
      by (simp add: add.commute)
    show "wdmb TYPE('l) c x \<le> SPECT (emb (?I (Suc c)) (lift_acost ((?n c - 1) *m K)))"
      unfolding x n_eq by (rule spec_postK[OF W1]) (simp only: R(3) v)
  qed
  have sumn: "sum_list (map ?n [0..<k]) = sum_list (map length (?L k)) + 12 * k"
  proof -
    have "sum_list (map ?n [0..<k]) = sum_list (map (\<lambda>c. sum_list (map length (cut3 (cutab (the (cs ! c)))))) [0..<k]) + 12 * k"
      by (simp add: sum_list_addf sum_list_triv)
    also have "sum_list (map (\<lambda>c. sum_list (map length (cut3 (cutab (the (cs ! c)))))) [0..<k]) = sum_list (map length (?L k))"
    proof -
      have n: "map (\<lambda>c. cutab (the (cs ! c))) [0..<k] = czs k cs"
        by (rule nth_equalityI) (use k in simp_all)
      have S: "sum_list (map length (concat ls)) = sum_list (map (\<lambda>l. sum_list (map length l)) ls)"
        for ls :: "nat list list list" by (induction ls) simp_all
      show ?thesis unfolding S n[symmetric] by (simp add: comp_def)
    qed
    finally show ?thesis .
  qed
  have fr: "set (replicate k None @ drop k cs) \<subseteq> {None}"
    using Nn k by (auto simp: in_set_conv_nth nth_drop)
  have mk: "dist_fw 0 (?L k) bk = dist_mk 0 (?L k) bk" by (rule dist_fw_mk[OF Ls[OF order_refl] e])
  show ?thesis
    unfolding wdmk_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF W])
     apply hypsubst
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF fr]])
     apply (rule spec_retK[where n = 0])
     apply (simp only: mk)
    unfolding sumn by simp
qed


subsection \<open>The sorted lists and the emptied buckets\<close>

lemma narray_new_K:
  assumes "cost'_narray_new 1 \<le> (K :: (char list, nat) acost)"
  shows "cost'_narray_new n \<le> (n + 1) *m K"
proof -
  obtain f where K: "K = acostC f" by (cases K)
  have "cost'_narray_new n \<le> (n + 1) *m cost'_narray_new 1"
    by (auto simp: less_eq_acost_def cost_def costmult_def plus_acost_alt zero_acost_def)
  also have "\<dots> \<le> (n + 1) *m K" by (rule costmult_mono_right[OF assms])
  finally show ?thesis .
qed

lemma oarray_new_spec:
  "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n None) (lift_acost (cost'_narray_new n)))"
  unfolding mop_oarray_new_def mop_olist_new_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by ((rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?))+

definition blk_on :: "(char list, nat) acost" where "blk_on = cost'_narray_new 0 + mop_array_upd_cost"

lemma wfR2_blk_on: "wfR2 blk_on" unfolding blk_on_def by simp

lemma wonb_spec:
  assumes "i < length a" "a ! i = None"
  shows "wonb TYPE('l::len2) i a \<le> SPECT (emb (\<lambda>r. r = a[i := Some []]) (lift_acost blk_on))"
  unfolding wonb_def mop_dempty_def mop_oarray_upd_def mop_eo_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail), (unfold blk_on_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (use assms in simp; fail))+
  done

lemma wonew_spec:
  assumes n: "n < max_snat LENGTH('l::len2)" and K: "blk_on + for_it_cost \<le> K" "for_exit_cost \<le> K"
    "cost'_narray_new 1 \<le> K"
  shows "wonew TYPE('l) n \<le> SPECT (emb (\<lambda>r. r = map Some (replicate n [])) (lift_acost ((2 * n + 2) *m K)))"
proof -
  let ?I = "\<lambda>i a. a = map Some (replicate i ([] :: nat list)) @ replicate (n - i) None"
  have W: "wfor TYPE('l) 0 n (wonb TYPE('l)) (replicate n None)
      \<le> SPECT (emb (?I n) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<n]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le n, where I = "?I" and C = "\<lambda>_. blk_on"])
    show "?I 0 (replicate n None)" by simp
    show "wfR2 blk_on" by (rule wfR2_blk_on)
    show "blk_on + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K" using K by simp_all
  next
    fix i a assume i: "0 \<le> i" "i < n" and a: "?I i a"
    have e: "n - i = Suc (n - Suc i)" using i by simp
    have upd: "(replicate i (Some ([]::nat list)) @ None # ys)[i := Some []] =
        replicate i (Some []) @ Some [] # ys" for ys
      using list_update_length[of "replicate i (Some ([]::nat list))" None ys "Some []"] by simp
    have r: "(map Some (replicate i ([]::nat list)) @ replicate (n - i) None)[i := Some []] = map Some (replicate (Suc i) []) @ replicate (n - Suc i) None"
    proof -
      have "((map Some (replicate i ([]::nat list))) @ replicate (n - i) None)[i := Some []] =
          replicate i (Some []) @ Some [] # replicate (n - Suc i) None"
        unfolding e replicate_Suc map_replicate by (rule upd)
      also have "\<dots> = map Some (replicate (Suc i) ([]::nat list)) @ replicate (n - Suc i) None"
        by (simp add: replicate_append_same[symmetric, where x="Some []"])
      finally show ?thesis .
    qed
    show "wonb TYPE('l) i a \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_on))"
      unfolding a
      apply (rule spec_postK[OF wonb_spec])
        using i apply simp
       apply (simp add: nth_append e)
      by (simp only: r)
  qed
  have N: "mop_oarray_new n \<le> SPECT (emb (\<lambda>r. r = replicate n None) (lift_acost ((n + 1) *m K)))"
    by (rule spec_weaken[OF oarray_new_spec narray_new_K[OF K(3)]])
  show ?thesis
    unfolding wonew_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF N], hypsubst)
     apply (rule spec_postK[OF W])
     apply simp
    by (simp add: sum_list_triv)
qed

lemma wdoj_spec:
  assumes q: "q < length l" and v: "l ! q < length out"
    and f: "length (out ! (l ! q)) + length (out ! (l ! q)) + 1 < max_snat LENGTH('l::len2)"
  shows "wdoj TYPE('l) l v q (map Some out)
    \<le> SPECT (emb (\<lambda>r. r = map Some (out[l ! q := out ! (l ! q) @ [v]])) (lift_acost blk_rb))"
  unfolding wdoj_def blk_rb_def
  apply (rule spec_bind[OF Radix_W.dnth_spec[OF q]])
  apply hypsubst
  apply (rule spec_bind[OF wbpush_spec[OF v f], where C = 0, simplified])
  by (simp add: ret_spec)

lemma wdoj_loop:
  assumes d: "distinct l" "set l \<subseteq> {..<length out}" and n: "length l < max_snat LENGTH('l::len2)"
    and M: "\<forall>u<length out. length (out ! u) \<le> M" and f: "M + M + 1 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K"
  shows "wfor TYPE('l) 0 (length l) (wdoj TYPE('l) l v) (map Some out)
    \<le> SPECT (emb (\<lambda>r. r = map Some (bpush v l out)) (lift_acost ((length l + 1) *m K)))"
proof -
  let ?I = "\<lambda>i s. s = map Some (bpush v (take i l) out)"
  have W: "wfor TYPE('l) 0 (length l) (wdoj TYPE('l) l v) (map Some out)
      \<le> SPECT (emb (?I (length l)) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<length l]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le n, where I = "?I" and C = "\<lambda>_. blk_rb"])
    show "?I 0 (map Some out)" by (simp add: bpush_def)
    show "wfR2 blk_rb" by (rule wfR2_blk_rb)
    show "blk_rb + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K" using K by simp_all
  next
    fix i s assume i: "0 \<le> i" "i < length l" and s: "?I i s"
    have dt: "distinct (take i l)" "set (take i l) \<subseteq> {..<length out}"
      using d(1) apply simp
      by (rule subset_trans[OF set_take_subset d(2)])
    have ni: "l ! i \<notin> set (take i l)" using d(1) i by (simp add: in_set_conv_nth nth_eq_iff_index_eq)
    have li: "l ! i < length out" using d(2) nth_mem[OF i(2)] by auto
    have e: "bpush v (take i l) out ! (l ! i) = out ! (l ! i)" using bpush_nth[OF dt li] ni by simp
    have ff: "length (bpush v (take i l) out ! (l ! i)) + length (bpush v (take i l) out ! (l ! i)) + 1 < max_snat LENGTH('l)"
      using M[rule_format, OF li] f unfolding e by linarith
    have tk: "take (Suc i) l = take i l @ [l ! i]" using i by (simp add: take_Suc_conv_app_nth)
    show "wdoj TYPE('l) l v i s \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_rb))"
      unfolding s by (rule spec_postK[OF wdoj_spec[OF i(2) _ ff]]) (simp_all add: li tk bpush_snoc)
  qed
  show ?thesis using W by (simp add: sum_list_triv)
qed


lemma nth_K: "i < length xs \<Longrightarrow> mop_array_nth_cost \<le> K \<Longrightarrow>
    mop_array_nth xs i \<le> SPECT (emb (\<lambda>r. r = xs ! i) (lift_acost (1 *m K)))"
  unfolding mop_array_nth_def mop_list_get_def
  by (rule spec_oneK[where C = mop_array_nth_cost])
    (rule gwp_specifies_I, refine_vcg \<open>-\<close>, (rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?,
      sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)+)

lemma extract_K: "c < length cs \<Longrightarrow> cs ! c \<noteq> None \<Longrightarrow> mop_array_nth_cost \<le> K \<Longrightarrow>
    mop_oarray_extract cs c \<le> SPECT (emb (\<lambda>r. r = (the (cs ! c), cs[c := None])) (lift_acost (1 *m K)))"
  by (rule spec_oneK[OF extract_spec])

lemma upd_K: "i < length xs \<Longrightarrow> xs ! i = None \<Longrightarrow> mop_array_upd_cost \<le> K \<Longrightarrow>
    mop_oarray_upd xs i x \<le> SPECT (emb (\<lambda>r. r = xs[i := Some x]) (lift_acost (1 *m K)))"
  unfolding mop_oarray_upd_def mop_eo_set_def
  by (rule spec_oneK[where C = mop_array_upd_cost])
    (rule gwp_specifies_I, refine_vcg \<open>-\<close>, ((rule emb_leI, (auto; fail), (unfold lift_acost_propagate lift_acost_cost)?,
      sc_solve, (simp add: sym_cost_simps lift_acost_zero)?) | (simp; fail))+)

lemma dempty_K: "cost'_narray_new 0 \<le> K \<Longrightarrow>
    mop_dempty (snat_assn' TYPE('l::len2)) TYPE('l) \<le> SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m K)))"
  unfolding mop_dempty_def by (rule spec_oneK) simp_all

lemma some_back: "v < length bk \<Longrightarrow> (map Some bk)[v := None, v := Some (bk ! v)] = map Some bk"
  by (simp add: map_update[symmetric])

lemma wdob_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length bk" and d: "distinct (bk ! (Ps ! i))" "set (bk ! (Ps ! i)) \<subseteq> {..<length out}"
    and n: "length (bk ! (Ps ! i)) < max_snat LENGTH('l::len2)"
    and M: "\<forall>u<length out. length (out ! u) \<le> M" and f: "M + M + 1 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "mop_array_nth_cost \<le> K" "mop_array_upd_cost \<le> K"
  shows "wdob TYPE('l) Ps i (map Some bk, map Some out)
    \<le> SPECT (emb (\<lambda>r. r = (map Some bk, map Some (oput (Ps ! i) (bk ! (Ps ! i)) out)))
      (lift_acost ((length (bk ! (Ps ! i)) + 4) *m K)))"
proof -
  have vl: "Ps ! i < length (map Some bk)" "map Some bk ! (Ps ! i) \<noteq> None" using v by simp_all
  note L = wdoj_loop[OF d n M f K(1,2), of "Ps ! i"]
  show ?thesis
    unfolding wdob_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF i K(3)]], hypsubst)
     apply (rule spec_bindK[OF extract_K[OF vl K(3)]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF dlen_K])
     apply (simp only: option.sel nth_map[OF v])
     apply hypsubst
     apply (rule spec_bindK[OF L], hypsubst)
     apply (rule spec_bindK[OF upd_K], use v in simp, use v in simp, rule K(4), hypsubst)
     apply (rule spec_retK[where n = 0])
     apply (simp only: some_back[OF v] oput_bpush)
    by simp
qed

lemma wclb_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length bk"
    and K: "mop_array_nth_cost \<le> K" "mop_array_upd_cost \<le> K" "cost'_narray_new 0 \<le> K"
  shows "wclb TYPE('l::len2) Ps i (map Some bk, u) \<le> SPECT (emb (\<lambda>r. fst r = map Some (bk[Ps ! i := []])) (lift_acost (4 *m K)))"
proof -
  have vl: "Ps ! i < length (map Some bk)" "map Some bk ! (Ps ! i) \<noteq> None" using v by simp_all
  show ?thesis
    unfolding wclb_def prod.case
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF nth_K[OF i K(1)]], hypsubst)
     apply (rule spec_bindK[OF extract_K[OF vl K(1)]], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF vforget_K])
     apply (rule spec_bindK[OF dempty_K[OF K(3)]], hypsubst)
     apply (rule spec_bindK[OF upd_K], use v in simp, use v in simp, rule K(2), hypsubst)
     apply (rule spec_retK[where n = 0])
     apply (simp add: map_update)
    by simp
qed

lemma clear_len [simp]: "length (fold (\<lambda>v a. a[v := []]) xs bk) = length bk"
  by (induction xs arbitrary: bk) simp_all

lemma wdist_spec:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and m: "m3 < max_snat LENGTH('l)"
    and V: "\<forall>v\<in>set Ps. v < length bk \<and> distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<m3} \<and> length (bk ! v) < max_snat LENGTH('l)"
    and f: "np + np + 1 < max_snat LENGTH('l)"
    and K: "blk_rb + for_it_cost \<le> K" "for_exit_cost \<le> K" "mop_array_nth_cost \<le> K" "mop_array_upd_cost \<le> K"
      "cost'_narray_new 0 \<le> K" "blk_on + for_it_cost \<le> K" "cost'_narray_new 1 \<le> K" "wfR2 K"
  shows "wdist TYPE('l) Ps np m3 (map Some bk) \<le> SPECT (emb
      (\<lambda>r. r = (map Some (dout_fw Ps bk (replicate m3 [])), map Some (fold (\<lambda>v a. a[v := []]) Ps bk)))
      (lift_acost ((2 * m3 + sum_list (map (\<lambda>v. length (bk ! v)) Ps) + 10 * length Ps + 4) *m K)))"
proof -
  have it: "n *m K + for_it_cost \<le> Suc n *m K" for n
  proof -
    have i: "for_it_cost \<le> K"
      by (rule acost_le_trans_nat[OF _ K(1)], rule acost_le_add_left_trans, rule acost_le_refl)
    have "n *m K + for_it_cost \<le> n *m K + 1 *m K"
      by (intro acost_add_mono_nat acost_le_refl) (simp add: costmult_one i)
    also have "\<dots> = (n + 1) *m K" by (rule costmult_add_left[symmetric])
    finally show ?thesis by simp
  qed
  let ?o = "replicate m3 [] :: nat list list"
  let ?I = "\<lambda>i x. x = (map Some bk, map Some (dout_fw (take i Ps) bk ?o))"
  let ?n = "\<lambda>i. length (bk ! (Ps ! i)) + 5"
  have W1: "wfor TYPE('l) 0 np (wdob TYPE('l) Ps) (map Some bk, map Some ?o)
      \<le> SPECT (emb (?I np) (lift_acost ((sum_list (map ?n [0..<np]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le np(2), where I = "?I" and C = "\<lambda>i. (length (bk ! (Ps ! i)) + 4) *m K"])
    show "?I 0 (map Some bk, map Some ?o)" by (simp add: dout_fw_def)
    show "wfR2 ((length (bk ! (Ps ! i)) + 4) *m K)" for i using K(8) by (rule wfR2_costmult)
    show "(length (bk ! (Ps ! i)) + 4) *m K + for_it_cost \<le> ?n i *m K" for i using it[of "length (bk ! (Ps ! i)) + 4"] by (simp add: add.commute)
    show "for_exit_cost \<le> K" by (rule K(2))
  next
    fix i x assume i: "0 \<le> i" "i < np" and x: "?I i x"
    have il: "i < length Ps" using i np by simp
    have Vi: "Ps ! i < length bk" "distinct (bk ! (Ps ! i))" "set (bk ! (Ps ! i)) \<subseteq> {..<length (dout_fw (take i Ps) bk ?o)}"
      "length (bk ! (Ps ! i)) < max_snat LENGTH('l)" using V il nth_mem[OF il] by auto
    have Vt: "\<forall>v \<in> set (take i Ps). distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<length ?o}"
      using V set_take_subset[of i Ps] by auto
    have M: "\<forall>u<length (dout_fw (take i Ps) bk ?o). length (dout_fw (take i Ps) bk ?o ! u) \<le> np"
    proof (intro allI impI)
      fix u assume "u < length (dout_fw (take i Ps) bk ?o)"
      then have u: "u < length ?o" by simp
      have "length (filter (\<lambda>v. u \<in> set (bk ! v)) (take i Ps)) \<le> np" by (rule order_trans[OF length_filter_le]) (simp add: np(1))
      then show "length (dout_fw (take i Ps) bk ?o ! u) \<le> np" using dout_fw_nth[OF Vt u] u by simp
    qed
    have tk: "take (Suc i) Ps = take i Ps @ [Ps ! i]" using il by (simp add: take_Suc_conv_app_nth)
    show "wdob TYPE('l) Ps i x \<le> SPECT (emb (?I (Suc i)) (lift_acost ((length (bk ! (Ps ! i)) + 4) *m K)))"
      unfolding x by (rule spec_postK[OF wdob_spec[OF il Vi(1,2,3,4) M f K(1-4)]]) (simp add: tk dout_fw_snoc)
  qed
  let ?J = "\<lambda>i (b :: nat list option list \<times> nat). fst b = map Some (fold (\<lambda>v a. a[v := []]) (take i Ps) bk)"
  have W2: "wfor TYPE('l) 0 np (wclb TYPE('l) Ps) (map Some bk, 0)
      \<le> SPECT (emb (?J np) (lift_acost ((sum_list (map (\<lambda>_. 5) [0..<np]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le np(2), where I = "?J" and C = "\<lambda>_. 4 *m K"])
    show "?J 0 (map Some bk, 0)" by simp
    show "wfR2 (4 *m K)" using K(8) by (rule wfR2_costmult)
    show "4 *m K + for_it_cost \<le> 5 *m K" using it[of 4] by simp
    show "for_exit_cost \<le> K" by (rule K(2))
  next
    fix i b assume i: "0 \<le> i" "i < np" and b: "?J i b"
    have il: "i < length Ps" using i np by simp
    have v: "Ps ! i < length (fold (\<lambda>v a. a[v := []]) (take i Ps) bk)" using V il nth_mem[OF il] by simp
    have tk: "take (Suc i) Ps = take i Ps @ [Ps ! i]" using il by (simp add: take_Suc_conv_app_nth)
    obtain b1 b2 where bb: "b = (b1, b2)" by (cases b)
    have b1: "b1 = map Some (fold (\<lambda>v a. a[v := []]) (take i Ps) bk)" using b bb by simp
    show "wclb TYPE('l) Ps i b \<le> SPECT (emb (?J (Suc i)) (lift_acost (4 *m K)))"
      unfolding bb b1 by (rule spec_postK[OF wclb_spec[OF il v K(3,4,5)]]) (simp add: tk)
  qed
  have s1: "sum_list (map ?n [0..<np]) = sum_list (map (\<lambda>v. length (bk ! v)) Ps) + 5 * length Ps"
  proof -
    have "map (\<lambda>i. length (bk ! (Ps ! i))) [0..<np] = map (\<lambda>v. length (bk ! v)) Ps"
      by (rule nth_equalityI) (use np(1) in simp_all)
    then show ?thesis using np(1) by (simp add: sum_list_addf sum_list_triv)
  qed
  show ?thesis
    unfolding wdist_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF wonew_spec[OF m K(6,2,7)]], hypsubst)
     apply (rule spec_bindK[OF W1], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF W2])
     apply (simp only: split_paired_all prod.case fst_conv)
     apply hypsubst
     apply (rule spec_retK[where n = 0])
     apply (simp add: np(1))
    unfolding s1 by (simp add: sum_list_triv np(1))
qed


subsection \<open>Places in the node\<close>

lemma trip_len: "length (trip xs) = length xs div 3"
  by (induction xs rule: trip.induct) simp_all

lemma trip_nth:
  assumes "c < length xs div 3"
  shows "trip xs ! c = (xs ! (3 * c), xs ! (3 * c + 1), xs ! (3 * c + 2))"
  using assms
proof (induction xs arbitrary: c rule: trip.induct)
  case (1 x y z xs)
  show ?case
  proof (cases c)
    case 0
    then show ?thesis by simp
  next
    case (Suc c')
    have dl: "length (x # y # z # xs) div 3 = Suc (length xs div 3)" by simp
    have h: "c' < length xs div 3" using 1(2) unfolding dl Suc by simp
    have a: "3 * Suc c' = Suc (Suc (Suc (3 * c')))"
      "3 * Suc c' + 1 = Suc (Suc (Suc (3 * c' + 1)))"
      "3 * Suc c' + 2 = Suc (Suc (Suc (3 * c' + 2)))" by simp_all
    show ?thesis unfolding Suc using 1(1)[OF h]
      by (simp only: trip.simps(1) nth_Cons_Suc a(1) add_Suc)
  qed
qed simp_all

lemma outsT_len: "length (outsT i xs R) = 2 * length xs + 1" by (induction xs arbitrary: i) simp_all
lemma outsF_len: "length (outsF i xs) = 2 * length xs" by (induction xs arbitrary: i) simp_all

lemma outsT_at:
  "c < length xs \<Longrightarrow> outsT i xs R ! (2 * c) = (Some (i + c), fst (xs ! c))"
  "c < length xs \<Longrightarrow> outsT i xs R ! (2 * c + 1) = (None, snd (snd (xs ! c)))"
  "outsT i xs R ! (2 * length xs) = (Some (i + length xs), R)"
proof (induction xs arbitrary: i c)
  case (Cons x xs)
  { case 1 then show ?case using Cons.IH(1)[of "c - 1" "Suc i"] by (cases c) simp_all }
  { case 2 then show ?case using Cons.IH(2)[of "c - 1" "Suc i"] by (cases c) simp_all }
  { case 3 show ?case using Cons.IH(3)[of "Suc i"] by simp }
qed simp_all

lemma outsF_at:
  "c < length xs \<Longrightarrow> outsF i xs ! (2 * c) = (None, snd (snd (xs ! c)))"
  "c < length xs \<Longrightarrow> outsF i xs ! (2 * c + 1) = (Some (i + c), fst (xs ! c))"
proof (induction xs arbitrary: i c)
  case (Cons x xs)
  { case 1 then show ?case using Cons.IH(1)[of "c - 1" "Suc i"] by (cases c) simp_all }
  { case 2 then show ?case using Cons.IH(2)[of "c - 1" "Suc i"] by (cases c) simp_all }
qed simp_all

definition tcode :: "nat option \<Rightarrow> nat" where "tcode q = (case q of None \<Rightarrow> 0 | Some k \<Rightarrow> Suc k)"

lemma tagab_tcode [simp]: "tagab (tcode q) = q" by (cases q) (simp_all add: tcode_def tagab_def)

definition ksF :: "bool \<Rightarrow> ('a \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> ('a \<times> nat) list" where
  "ksF sd xs R d = map (\<lambda>l. (l, d)) (rkids sd xs R)"

definition osF :: "bool \<Rightarrow> ('a \<times> 'a \<times> 'a) list \<Rightarrow> 'a \<Rightarrow> (nat \<times> 'a) list" where
  "osF sd xs R = map (\<lambda>(q, l). (tcode q, l)) (routs sd xs R)"

definition pK :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "pK sd m c = (if sd then c else m - c)"
definition pA :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "pA sd m c = (if sd then 2 * c else 2 * (m - c))"
definition pZ :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where "pZ sd m c = (if sd then 2 * c + 1 else 2 * (m - c) - 1)"
definition pR :: "bool \<Rightarrow> nat \<Rightarrow> nat" where "pR sd m = (if sd then m else 0)"
definition pRo :: "bool \<Rightarrow> nat \<Rightarrow> nat" where "pRo sd m = (if sd then 2 * m else 0)"

lemma ksF_len: "length (ksF sd xs R d) = length xs + 1" by (cases sd) (simp_all add: ksF_def)
lemma osF_len: "length (osF sd xs R) = 2 * length xs + 1"
  by (cases sd) (simp_all add: osF_def routs_def outsT_len outsF_len)

lemma ksF_at:
  assumes c: "c < length xs"
  shows "ksF sd xs R d ! pK sd (length xs) c = (fst (snd (xs ! c)), d)"
proof (cases sd)
  case False
  have i: "length xs - c = Suc (length xs - Suc c)" using c by simp
  have rv: "rev (map (fst \<circ> snd) xs) ! (length xs - Suc c) = fst (snd (xs ! c))"
    using c by (simp add: rev_nth)
  have lt: "length xs - Suc c < length xs" using c by simp
  show ?thesis using False rv lt unfolding ksF_def pK_def i by simp
qed (use c in \<open>simp add: ksF_def pK_def nth_append\<close>)

lemma ksF_root_at:
  "ksF sd xs R d ! pR sd (length xs) = (R, d)"
  by (cases sd) (simp_all add: ksF_def pR_def nth_append)

lemma osF_at:
  assumes c: "c < length xs"
  shows "osF sd xs R ! pA sd (length xs) c = (Suc (pK sd (length xs) c), fst (xs ! c))"
    "osF sd xs R ! pZ sd (length xs) c = (0, snd (snd (xs ! c)))"
proof -
  let ?m = "length xs"
  let ?i = "?m - Suc c"
  have i: "?m - c = Suc ?i" using c by simp
  have rv: "rev xs ! ?i = xs ! c" using c by (simp add: rev_nth)
  have lt: "?i < length (rev xs)" using c by simp
  have len: "2 * ?i < length (outsF 1 (rev xs))" "2 * ?i + 1 < length (outsF 1 (rev xs))"
    using lt by (simp_all add: outsF_len)
  have ofalse: "osF False xs R = (1, R) # map (\<lambda>(q,l). (tcode q,l)) (outsF 1 (rev xs))"
    by (simp add: osF_def routs_def tcode_def)
  have pa: "2 * (?m - c) = Suc (2 * ?i + 1)" using i by linarith
  have pz: "2 * (?m - c) - 1 = Suc (2 * ?i)" using pa by simp
  have plus1: "1 + ?i = Suc ?i" by simp
  show "osF sd xs R ! pA sd ?m c = (Suc (pK sd ?m c), fst (xs ! c))"
  proof (cases sd)
    case True then show ?thesis using c outsT_at(1)[OF c, of 0 R] outsT_len[of 0 xs R]
      by (simp add: osF_def routs_def pA_def pK_def tcode_def)
  next
    case False
    show ?thesis unfolding pA_def pK_def
      apply (simp only: False if_False)
      apply (subst pa)
      by (simp only: ofalse nth_Cons_Suc nth_map[OF len(2)] outsF_at(2)[OF lt]
          rv prod.case tcode_def option.case i plus1)
  qed
  show "osF sd xs R ! pZ sd ?m c = (0, snd (snd (xs ! c)))"
  proof (cases sd)
    case True then show ?thesis using c outsT_at(2)[OF c, of 0 R] outsT_len[of 0 xs R]
      by (simp add: osF_def routs_def pZ_def tcode_def)
  next
    case False
    show ?thesis unfolding pZ_def
      by (simp only: False if_False pz ofalse nth_Cons_Suc nth_map[OF len(1)] outsF_at(1)[OF lt]
          rv prod.case tcode_def option.case)
  qed
qed

lemma osF_root_at: "osF sd xs R ! pRo sd (length xs) = (Suc (pR sd (length xs)), R)"
  by (cases sd) (simp_all add: osF_def routs_def pRo_def pR_def tcode_def outsT_at(3) outsT_len)

lemma pK_cover: "i \<le> m \<Longrightarrow> i = pR sd m \<or> (\<exists>c<m. i = pK sd m c)"
  by (cases sd) (auto simp: pR_def pK_def intro: exI[of _ "m - i"])

lemma pO_cover: "p \<le> 2 * m \<Longrightarrow> p = pRo sd m \<or> (\<exists>c<m. p = pA sd m c) \<or> (\<exists>c<m. p = pZ sd m c)"
proof (cases sd)
  case True
  assume p: "p \<le> 2 * m"
  show ?thesis
  proof (cases "p = 2 * m")
    case False
    then have "p < 2 * m" using p by simp
    then show ?thesis using True by (cases "even p") (auto simp: pA_def pZ_def elim!: evenE oddE)
  qed (simp add: pRo_def True)
next
  case False
  assume p: "p \<le> 2 * m"
  show ?thesis
  proof (cases "p = 0")
    case nz: False
    show ?thesis
    proof (cases "even p")
      case True
      then obtain q where q: "p = 2 * q" by (auto elim: evenE)
      then have "0 < q" "q \<le> m" using nz p by simp_all
      then show ?thesis using False q by (auto simp: pA_def intro!: exI[of _ "m - q"])
    next
      case odd: False
      then obtain q where q: "p = 2 * q + 1" by (auto elim: oddE)
      then have "q < m" using p by simp
      then show ?thesis using False q by (auto simp: pZ_def intro!: exI[of _ "m - Suc q"])
    qed
  qed (simp add: pRo_def False)
qed

lemma pK_inj: "c < m \<Longrightarrow> c' < m \<Longrightarrow> pK sd m c = pK sd m c' \<Longrightarrow> c = c'" by (cases sd) (auto simp: pK_def)
lemma pO_inj: "c < m \<Longrightarrow> c' < m \<Longrightarrow> pA sd m c = pA sd m c' \<Longrightarrow> c = c'"
  "c < m \<Longrightarrow> c' < m \<Longrightarrow> pZ sd m c = pZ sd m c' \<Longrightarrow> c = c'"
  "c < m \<Longrightarrow> c' < m \<Longrightarrow> pA sd m c \<noteq> pZ sd m c'"
  "c < m \<Longrightarrow> pA sd m c \<noteq> pRo sd m" "c < m \<Longrightarrow> pZ sd m c \<noteq> pRo sd m"
  "c < m \<Longrightarrow> pK sd m c \<noteq> pR sd m"
  by (cases sd; auto simp: pA_def pZ_def pRo_def pK_def pR_def; presburger)+

lemma pO_lt: "c < m \<Longrightarrow> pA sd m c < 2 * m + 1" "c < m \<Longrightarrow> pZ sd m c < 2 * m + 1" "pRo sd m < 2 * m + 1"
  "c < m \<Longrightarrow> pK sd m c < m + 1" "pR sd m < m + 1"
  by (auto simp: pA_def pZ_def pRo_def pK_def pR_def)


definition blk_sT :: "(char list, nat) acost" where
  "blk_sT = cost ''mul'' 1 + mop_array_nth_cost + cost ''add'' 1 + mop_array_nth_cost + cost ''add'' 1 + mop_array_nth_cost
     + cost ''if'' 1 + mop_array_upd_cost + cost ''mul'' 1 + cost ''add'' 1 + mop_array_upd_cost + cost ''add'' 1
     + mop_array_upd_cost"

definition blk_sF :: "(char list, nat) acost" where
  "blk_sF = cost ''mul'' 1 + mop_array_nth_cost + cost ''add'' 1 + mop_array_nth_cost + cost ''add'' 1 + mop_array_nth_cost
     + cost ''if'' 1 + cost ''sub'' 1 + mop_array_upd_cost + cost ''mul'' 1 + cost ''add'' 1 + mop_array_upd_cost
     + cost ''sub'' 1 + mop_array_upd_cost"

lemma wsnb_spec:
  assumes c: "c < m" and o: "3 * c + 2 < length out" "out ! (3 * c) \<noteq> None" "out ! (3 * c + 1) \<noteq> None"
      "out ! (3 * c + 2) \<noteq> None"
    and k: "pK sd m c < length ks" "ks ! pK sd m c = None"
    and s: "pA sd m c < length os" "os ! pA sd m c = None" "pZ sd m c < length os" "os ! pZ sd m c = None"
    and f: "3 * c + 2 < max_snat LENGTH('l::len2)" "2 * m + 1 < max_snat LENGTH('l)"
  shows "wsnb TYPE('l) sd m d c (out, ks, os) \<le> SPECT (emb (\<lambda>r. r =
      (out[3 * c := None, 3 * c + 1 := None, 3 * c + 2 := None],
       ks[pK sd m c := Some (the (out ! (3 * c + 1)), d)],
       os[pA sd m c := Some (Suc (pK sd m c), the (out ! (3 * c))), pZ sd m c := Some (0, the (out ! (3 * c + 2)))]))
      (lift_acost (if sd then blk_sT else blk_sF)))"
proof (cases sd)
  case True
  have e: "sd = True" using True by simp
  show ?thesis
    unfolding e wsnb_def prod.case SPECc2_def mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def
      pK_def pA_def pZ_def if_True
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using c o k s f unfolding e pK_def pA_def pZ_def if_True
    apply (simp_all add: nth_list_update)
    apply ((rule emb_leI, (auto simp: nth_list_update; fail),
      (unfold blk_sT_def lift_acost_propagate lift_acost_cost)?, sc_solve,
      (simp add: sym_cost_simps lift_acost_zero)?) | (linarith; fail))+
    done
next
  case False
  have e: "sd = False" using False by simp
  have ne: "2 * (m - c) - 1 \<noteq> 2 * (m - c)" using c by simp
  show ?thesis
    unfolding e wsnb_def prod.case SPECc2_def mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def
      pK_def pA_def pZ_def if_False
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using c o k s f ne unfolding e pK_def pA_def pZ_def if_False
    apply (simp_all add: nth_list_update)
    apply ((rule emb_leI, (auto simp: nth_list_update; fail),
        (unfold blk_sF_def lift_acost_propagate lift_acost_cost)?, sc_solve,
        (simp add: sym_cost_simps lift_acost_zero)?) | (linarith; fail))+
    done
qed


lemma mif_K:
  assumes "sd \<Longrightarrow> a \<le> SPECT (emb Q (lift_acost (n *m K)))" "\<not> sd \<Longrightarrow> b \<le> SPECT (emb Q (lift_acost (n *m K)))"
    and "cost ''if'' 1 \<le> K"
  shows "MIf sd a b \<le> SPECT (emb Q (lift_acost ((n + 1) *m K)))"
proof -
  have S: "(if sd then a else b) \<le> SPECT (emb Q (lift_acost (n *m K)))" using assms(1,2) by (cases sd) simp_all
  have M: "MIf sd a b \<le> SPECT (emb Q (lift_acost (cost ''if'' 1 + n *m K)))"
    unfolding MIf_def lift_acost_propagate lift_acost_cost consume_emb[symmetric] one_enat_def
    by (rule consume_mono_ecost[OF order_refl S])
  have "cost ''if'' 1 + n *m K \<le> 1 *m K + n *m K"
    by (rule acost_add_mono_nat) (simp only: costmult_one, rule assms(3), rule acost_le_refl)
  also have "\<dots> = (1 + n) *m K" by (rule costmult_add_left[symmetric])
  also have "\<dots> = (n + 1) *m K" by (simp only: add.commute)
  finally show ?thesis by (rule spec_weaken[OF M])
qed

definition kI :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a option list" where
  "kI sd m c xs = map (\<lambda>i. if i \<in> pK sd m ` {..<c} then Some (xs ! i) else None) [0..<m + 1]"

definition oI :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a option list" where
  "oI sd m c xs = map (\<lambda>p. if p \<in> pA sd m ` {..<c} \<union> pZ sd m ` {..<c} then Some (xs ! p) else None) [0..<2 * m + 1]"

lemma kI_length [simp]: "length (kI sd m c xs) = m + 1" by (simp add: kI_def)
lemma oI_length [simp]: "length (oI sd m c xs) = 2 * m + 1" by (simp add: oI_def)

lemma kI_nth [simp]:
  "i < m + 1 \<Longrightarrow> kI sd m c xs ! i = (if i \<in> pK sd m ` {..<c} then Some (xs ! i) else None)"
  by (simp add: kI_def del: upt_Suc)

lemma oI_nth [simp]:
  "i < 2 * m + 1 \<Longrightarrow>
    oI sd m c xs ! i = (if i \<in> pA sd m ` {..<c} \<union> pZ sd m ` {..<c} then Some (xs ! i) else None)"
  by (simp add: oI_def del: upt_Suc)

lemma kI_step:
  assumes c: "c < m"
  shows "(kI sd m c xs)[pK sd m c := Some (xs ! pK sd m c)] = kI sd m (Suc c) xs"
proof -
  have l: "pK sd m c < m + 1" using pO_lt(4)[OF c] .
  show ?thesis
    apply (rule nth_equalityI)
     apply simp
    using l by (auto simp: nth_list_update lessThan_Suc)
qed

lemma kI_new: "kI sd m 0 xs = replicate (m + 1) None" by (simp add: kI_def map_replicate_const)
lemma oI_new: "oI sd m 0 xs = replicate (2 * m + 1) None" by (simp add: oI_def map_replicate_const)

lemma oI_step:
  assumes c: "c < m"
  shows "(oI sd m c xs)[pA sd m c := Some (xs ! pA sd m c), pZ sd m c := Some (xs ! pZ sd m c)] = oI sd m (Suc c) xs"
proof -
  have l: "pA sd m c < 2 * m + 1" "pZ sd m c < 2 * m + 1" using pO_lt(1,2)[OF c] .
  show ?thesis
    apply (rule nth_equalityI)
     apply simp
    using l by (auto simp: nth_list_update lessThan_Suc)
qed

lemma kI_none:
  assumes c: "c < m"
  shows "kI sd m c xs ! pK sd m c = None"
proof -
  have l: "pK sd m c < m + 1" by (rule pO_lt(4)[OF c])
  have ne: "pK sd m c \<notin> pK sd m ` {..<c}"
  proof
    assume "pK sd m c \<in> pK sd m ` {..<c}"
    then obtain j where j: "j < c" "pK sd m c = pK sd m j" by auto
    have "j < m" using j c by linarith
    then have "c = j" by (rule pK_inj[OF c _ j(2)])
    then show False using j by simp
  qed
  show ?thesis by (simp only: kI_nth[OF l] ne if_False)
qed

lemma oI_none:
  assumes c: "c < m"
  shows "oI sd m c xs ! pA sd m c = None" "oI sd m c xs ! pZ sd m c = None"
proof -
  have hit: "pA sd m c \<noteq> pA sd m j" "pZ sd m c \<noteq> pZ sd m j"
      "pA sd m c \<noteq> pZ sd m j" "pZ sd m c \<noteq> pA sd m j" if j: "j < c" for j
  proof -
    have jm: "j < m" using c j by linarith
    show "pA sd m c \<noteq> pA sd m j" "pZ sd m c \<noteq> pZ sd m j"
      using pO_inj(1,2)[OF c jm, of sd] j by auto
    show "pA sd m c \<noteq> pZ sd m j" by (rule pO_inj(3)[OF c jm])
    show "pZ sd m c \<noteq> pA sd m j" using pO_inj(3)[OF jm c, of sd] by auto
  qed
  have a: "pA sd m c \<notin> pA sd m ` {..<c} \<union> pZ sd m ` {..<c}" using hit(1,3) by auto
  have z: "pZ sd m c \<notin> pA sd m ` {..<c} \<union> pZ sd m ` {..<c}" using hit(2,4) by auto
  show "oI sd m c xs ! pA sd m c = None" by (simp only: oI_nth[OF pO_lt(1)[OF c]] a if_False)
  show "oI sd m c xs ! pZ sd m c = None" by (simp only: oI_nth[OF pO_lt(2)[OF c]] z if_False)
qed

lemma kI_full:
  assumes "length xs = m + 1"
  shows "(kI sd m m xs)[pR sd m := Some (xs ! pR sd m)] = map Some xs"
proof (rule nth_equalityI)
  show "length ((kI sd m m xs)[pR sd m := Some (xs ! pR sd m)]) = length (map Some xs)" using assms by (simp add: kI_def)
  fix i assume "i < length ((kI sd m m xs)[pR sd m := Some (xs ! pR sd m)])"
  then have i: "i \<le> m" by (simp add: kI_def)
  show "(kI sd m m xs)[pR sd m := Some (xs ! pR sd m)] ! i = map Some xs ! i"
    using pK_cover[OF i, of sd] i assms pO_lt(5)[of sd m] by (auto simp: nth_list_update)
qed

lemma oI_full:
  assumes "length xs = 2 * m + 1"
  shows "(oI sd m m xs)[pRo sd m := Some (xs ! pRo sd m)] = map Some xs"
proof (rule nth_equalityI)
  show "length ((oI sd m m xs)[pRo sd m := Some (xs ! pRo sd m)]) = length (map Some xs)" using assms by (simp add: oI_def)
  fix p assume "p < length ((oI sd m m xs)[pRo sd m := Some (xs ! pRo sd m)])"
  then have p: "p \<le> 2 * m" by (simp add: oI_def)
  show "(oI sd m m xs)[pRo sd m := Some (xs ! pRo sd m)] ! p = map Some xs ! p"
    using pO_cover[OF p, of sd] p assms pO_lt(3)[of sd m] by (auto simp: nth_list_update)
qed


lemma wfR2_blk_s: "wfR2 blk_sT" "wfR2 blk_sF" unfolding blk_sT_def blk_sF_def by simp_all

lemma rnone3:
  assumes "3 * c + 2 < length cs"
  shows "(replicate (3 * c) None @ drop (3 * c) cs)[3 * c := None, 3 * c + 1 := None, 3 * c + 2 := None]
    = replicate (3 * Suc c) None @ drop (3 * Suc c) cs"
proof -
  have a: "3 * c < length cs" "Suc (3 * c) < length cs" "Suc (Suc (3 * c)) < length cs" using assms by simp_all
  have r: "3 * c + 1 = Suc (3 * c)" "3 * c + 2 = Suc (Suc (3 * c))" "3 * Suc c = Suc (Suc (Suc (3 * c)))" by simp_all
  show ?thesis by (simp only: r rnone_step(3)[OF a(1)] rnone_step(3)[OF a(2)] rnone_step(3)[OF a(3)])
qed

lemma wsnode_spec:
  assumes ol: "length outl = 3 * m" and f: "3 * m + 2 < max_snat LENGTH('l::len2)" "2 * m + 2 < max_snat LENGTH('l)"
    and K: "cost ''add'' 1 \<le> K" "cost ''mul'' 1 \<le> K" "cost ''if'' 1 \<le> K" "mop_array_upd_cost \<le> K"
      "cost'_narray_new 1 \<le> K" "blk_sT + for_it_cost \<le> K" "blk_sF + for_it_cost \<le> K" "for_exit_cost \<le> K"
  shows "wsnode TYPE('l) sd m d R R (map Some outl) \<le> SPECT (emb
      (\<lambda>r. r = (map Some (ksF sd (trip outl) R d), map Some (osF sd (trip outl) R)))
      (lift_acost ((5 * m + 11) *m K)))"
proof -
  let ?xs = "trip outl" and ?KS = "ksF sd (trip outl) R d" and ?OS = "osF sd (trip outl) R"
  have lx: "length ?xs = m" using ol by (simp add: trip_len)
  have lk: "length ?KS = m + 1" "length ?OS = 2 * m + 1" using lx by (simp_all add: ksF_len osF_len)
  let ?I = "\<lambda>c x. x = (replicate (3 * c) None @ drop (3 * c) (map Some outl), kI sd m c ?KS, oI sd m c ?OS)"
  have ml: "m < max_snat LENGTH('l)" using f by simp
  have W: "wfor TYPE('l) 0 m (wsnb TYPE('l) sd m d) (map Some outl, replicate (m + 1) None, replicate (2 * m + 1) None)
      \<le> SPECT (emb (?I m) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<m]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le ml, where I = "?I" and C = "\<lambda>_. if sd then blk_sT else blk_sF"])
    show "?I 0 (map Some outl, replicate (m + 1) None, replicate (2 * m + 1) None)" by (simp add: kI_new oI_new)
    show "wfR2 (if sd then blk_sT else blk_sF)" using wfR2_blk_s by simp
    show "(if sd then blk_sT else blk_sF) + for_it_cost \<le> 1 *m K" using K(6,7) by simp
    show "for_exit_cost \<le> K" by (rule K(8))
  next
    fix c x assume c: "0 \<le> c" "c < m" and x: "?I c x"
    let ?out = "replicate (3 * c) None @ drop (3 * c) (map Some outl)"
    have c3: "3 * c + 2 < length outl" using c ol by linarith
    have on: "?out ! (3 * c + t) = Some (outl ! (3 * c + t))" if "t < 3" for t
      using that c3 by (simp add: nth_append)
    have o0: "?out ! (3 * c) = Some (outl ! (3 * c))" using on[of 0] by simp
    have tn: "?xs ! c = (outl ! (3 * c), outl ! (3 * c + 1), outl ! (3 * c + 2))" using c ol by (simp add: trip_nth)
    have ka: "?KS ! pK sd m c = (outl ! (3 * c + 1), d)" using ksF_at[of c ?xs sd R d] c lx tn by simp
    have oa: "?OS ! pA sd m c = (Suc (pK sd m c), outl ! (3 * c))" "?OS ! pZ sd m c = (0, outl ! (3 * c + 2))"
      using osF_at(1,2)[of c ?xs sd R] c lx tn by simp_all
    have kl: "pK sd m c < length (kI sd m c ?KS)" "pA sd m c < length (oI sd m c ?OS)" "pZ sd m c < length (oI sd m c ?OS)"
      using pO_lt(4,1,2)[of c m sd] c by (simp_all add: kI_def oI_def)
    have f2: "3 * c + 2 < max_snat LENGTH('l)" "2 * m + 1 < max_snat LENGTH('l)" using c f by linarith+
    note S = wsnb_spec[OF c(2) _ _ _ _ kl(1) kI_none[OF c(2)] kl(2) oI_none(1)[OF c(2)] kl(3) oI_none(2)[OF c(2)] f2,
        of ?out d]
    show "wsnb TYPE('l) sd m d c x \<le> SPECT (emb (?I (Suc c)) (lift_acost (if sd then blk_sT else blk_sF)))"
      unfolding x
      apply (rule spec_postK[OF S])
      using c3 on[of 0] on[of 1] on[of 2] apply (simp_all add: nth_append)[4]
      using rnone3[of c "map Some outl"] c3 kI_step[OF c(2), of sd ?KS] oI_step[OF c(2), of sd ?OS] on[of 0] on[of 1] on[of 2] ka oa
      by simp
  qed
  have fr: "set (replicate (3 * m) None @ drop (3 * m) (map Some outl)) \<subseteq> {None}" using ol by (simp add: set_replicate_conv_if)
  have kR: "?KS ! pR sd m = (R, d)" using ksF_root_at[of sd ?xs R d] lx by simp
  have oR: "?OS ! pRo sd m = (Suc (pR sd m), R)" using osF_root_at[of sd ?xs R] lx by simp
  have KF: "(kI sd m m ?KS)[pR sd m := Some (R, d)] = map Some ?KS" using kI_full[OF lk(1), of sd] kR by simp
  have OF: "(oI sd m m ?OS)[pRo sd m := Some (Suc (pR sd m), R)] = map Some ?OS" using oI_full[OF lk(2), of sd] oR by simp
  have Rk: "pR sd m \<notin> pK sd m ` {..<m}"
  proof
    assume "pR sd m \<in> pK sd m ` {..<m}"
    then obtain q where q: "q < m" "pR sd m = pK sd m q" by auto
    show False using pO_inj(6)[OF q(1), of sd] q(2) by simp
  qed
  have Ro: "pRo sd m \<notin> pA sd m ` {..<m} \<union> pZ sd m ` {..<m}"
  proof
    assume "pRo sd m \<in> pA sd m ` {..<m} \<union> pZ sd m ` {..<m}"
    then obtain q where q: "q < m" "pRo sd m = pA sd m q \<or> pRo sd m = pZ sd m q" by auto
    show False using pO_inj(4,5)[OF q(1), of sd] q(2) by auto
  qed
  have lK: "pR sd m < length (kI sd m m ?KS)" "kI sd m m ?KS ! pR sd m = None"
    using pO_lt(5)[of sd m] Rk by simp_all
  have lO: "pRo sd m < length (oI sd m m ?OS)" "oI sd m m ?OS ! pRo sd m = None"
    using pO_lt(3)[of sd m] Ro by simp_all
  have N1: "mop_oarray_new (m + 1) \<le> SPECT (emb (\<lambda>r. r = replicate (m + 1) None) (lift_acost ((m + 2) *m K)))"
    using spec_weaken[OF oarray_new_spec narray_new_K[OF K(5)], of "m + 1"] by simp
  have N2: "mop_oarray_new (2 * m + 1) \<le> SPECT (emb (\<lambda>r. r = replicate (2 * m + 1) None) (lift_acost ((2 * m + 2) *m K)))"
    using spec_weaken[OF oarray_new_spec narray_new_K[OF K(5)], of "2 * m + 1"] by simp
  have br: "MIf sd (doN { ks \<leftarrow> mop_oarray_upd (kI sd m m ?KS) m (R, d); os \<leftarrow> mop_oarray_upd (oI sd m m ?OS) (2 * m) (m + 1, R);
        RETURN (ks, os) })
      (doN { ks \<leftarrow> mop_oarray_upd (kI sd m m ?KS) 0 (R, d); os \<leftarrow> mop_oarray_upd (oI sd m m ?OS) 0 (1, R); RETURN (ks, os) })
    \<le> SPECT (emb (\<lambda>r. r = (map Some ?KS, map Some ?OS)) (lift_acost ((2 + 1) *m K)))"
  proof (rule mif_K[OF _ _ K(3)])
    assume sd: sd
    have p: "pR sd m = m" "pRo sd m = 2 * m" using sd by (simp_all add: pR_def pRo_def)
    show "doN { ks \<leftarrow> mop_oarray_upd (kI sd m m ?KS) m (R, d); os \<leftarrow> mop_oarray_upd (oI sd m m ?OS) (2 * m) (m + 1, R);
        RETURN (ks, os) } \<le> SPECT (emb (\<lambda>r. r = (map Some ?KS, map Some ?OS)) (lift_acost (2 *m K)))"
      using lK lO KF OF unfolding p
      apply -
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF upd_K], assumption, assumption, rule K(4), hypsubst)
       apply (rule spec_bindK[OF upd_K], assumption, assumption, rule K(4), hypsubst)
       apply (rule spec_retK[where n = 0])
      by simp_all
  next
    assume sd: "\<not> sd"
    have p: "pR sd m = 0" "pRo sd m = 0" using sd by (simp_all add: pR_def pRo_def)
    show "doN { ks \<leftarrow> mop_oarray_upd (kI sd m m ?KS) 0 (R, d); os \<leftarrow> mop_oarray_upd (oI sd m m ?OS) 0 (1, R);
        RETURN (ks, os) } \<le> SPECT (emb (\<lambda>r. r = (map Some ?KS, map Some ?OS)) (lift_acost (2 *m K)))"
      using lK lO KF OF unfolding p
      apply -
      apply (rule spec_moreK)
       apply (rule spec_bindK[OF upd_K], assumption, assumption, rule K(4), hypsubst)
       apply (rule spec_bindK[OF upd_K], assumption, assumption, rule K(4), hypsubst)
       apply (rule spec_retK[where n = 0])
      by simp_all
  qed
  have a1: "m + 1 < max_snat LENGTH('l) \<and> 2 * m + 1 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l)"
    using f by linarith
  show ?thesis
    unfolding wsnode_def
    apply (rule spec_moreK)
     apply (rule spec_assertK[OF a1])
     apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
     apply (rule spec_bindK[OF N1], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(2)]], hypsubst)
     apply (rule spec_bindK[OF specc2_K[OF K(1)]], hypsubst)
     apply (rule spec_bindK[OF N2], hypsubst)
     apply (rule spec_bindK[OF W], hypsubst)
     apply (simp only: prod.case)
     apply (rule spec_bindK[OF oarray_free_K[OF fr]])
     apply (rule br)
    by (simp add: sum_list_triv)
qed

subsection \<open>Filtering the remainder and releasing unused cuts\<close>

definition blk_bf :: "(char list, nat) acost" where
  "blk_bf = mop_array_nth_cost + mop_array_nth_cost + cost ''if'' 1 + dpush_acost"

lemma wfR2_blk_bf: "wfR2 blk_bf"
  unfolding blk_bf_def dpush_acost_def Kdyn_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)

lemma wbfb_spec:
  assumes i: "i < length Ps" and v: "Ps ! i < length a"
    and f: "length acc + length acc + 1 < max_snat LENGTH('l::len2)"
  shows "wbfb TYPE('l) Ps a i acc \<le> SPECT (emb
    (\<lambda>r. r = (if a ! (Ps ! i) then acc @ [Ps ! i] else acc)) (lift_acost blk_bf))"
  unfolding wbfb_def mop_array_nth_def mop_list_get_def mop_dpush_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto; fail),
      (unfold blk_bf_def dpush_acost_def Kdyn_def costmult_add_distrib
        costmult_cost lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
    | (use i v f in simp; fail))+
  done

lemma wbfilt_spec:
  assumes np: "np = length Ps" "np < max_snat LENGTH('l::len2)" and V: "\<forall>v\<in>set Ps. v < length a"
    and f: "np + np + 1 < max_snat LENGTH('l)"
    and K: "blk_bf + for_it_cost \<le> K" "for_exit_cost \<le> K" "cost'_narray_new 0 \<le> K"
  shows "wbfilt TYPE('l) Ps np a \<le> SPECT (emb
    (\<lambda>r. r = filter ((!) a) Ps) (lift_acost ((np + 2) *m K)))"
proof -
  let ?I = "\<lambda>i acc. acc = filter ((!) a) (take i Ps)"
  have W: "wfor TYPE('l) 0 np (wbfb TYPE('l) Ps a) [] \<le> SPECT
     (emb (?I np) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<np]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le np(2), where I = "?I" and C = "\<lambda>_. blk_bf"])
    show "?I 0 []" by simp
    show "wfR2 blk_bf" by (rule wfR2_blk_bf)
    show "blk_bf + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K" using K by (simp_all add: costmult_one)
  next
    fix i acc assume i: "0 \<le> i" "i < np" and I: "?I i acc"
    have il: "i < length Ps" using i np by simp
    have "length acc \<le> length (take i Ps)" using I length_filter_le[of "(!) a" "take i Ps"] by simp
    then have l: "length acc \<le> np" using np(1) by simp
    have ff: "length acc + length acc + 1 < max_snat LENGTH('l)" using l f by linarith
    have v: "Ps ! i < length a" using V il by simp
    have fe: "filter ((!) a) (take (Suc i) Ps) = (if a ! (Ps ! i) then acc @ [Ps ! i] else acc)"
      using I il by (simp add: take_Suc_conv_app_nth)
    show "wbfb TYPE('l) Ps a i acc \<le> SPECT (emb (?I (Suc i)) (lift_acost blk_bf))"
      unfolding fe by (rule wbfb_spec[OF il v ff])
  qed
  have W': "wfor TYPE('l) 0 np (wbfb TYPE('l) Ps a) [] \<le> SPECT
    (emb (\<lambda>r. r = filter ((!) a) Ps) (lift_acost ((np + 1) *m K)))"
    using W np(1) by (simp add: sum_list_triv)
  show ?thesis unfolding wbfilt_def
    using spec_bindK[OF dempty_K[OF K(3)], where b = "np + 1"] W' by simp
qed

lemma wfcb_spec:
  assumes "i < length cs" "cs ! i \<noteq> None"
  shows "wfcb TYPE('l::len2) i cs \<le> SPECT
    (emb (\<lambda>r. r = cs[i := None]) (lift_acost mop_array_nth_cost))"
proof -
  obtain out pts a b c1 c2 where z: "the (cs ! i) = (out, pts, a, b, c1, c2)"
    by (cases "the (cs ! i)") auto
  show ?thesis unfolding wfcb_def
    by (rule spec_bind[OF extract_spec[OF assms], where C = 0, simplified])
       (simp add: z wforget_ret ret_spec)
qed

lemma wfcuts_spec:
  assumes k: "k \<le> length cs" "k < max_snat LENGTH('l::len2)"
    and S: "\<forall>i<k. cs ! i \<noteq> None"
    and Nn: "\<forall>i. k \<le> i \<longrightarrow> i < length cs \<longrightarrow> cs ! i = None"
    and K: "mop_array_nth_cost + for_it_cost \<le> K" "for_exit_cost \<le> K"
  shows "wfcuts TYPE('l) k cs \<le> SPECT (emb (\<lambda>r. r = k) (lift_acost ((k + 1) *m K)))"
proof -
  let ?I = "\<lambda>i acc. acc = replicate i None @ drop i cs"
  have W: "wfor TYPE('l) 0 k (wfcb TYPE('l)) cs \<le> SPECT
     (emb (?I k) (lift_acost ((sum_list (map (\<lambda>_. 1) [0..<k]) + 1) *m K)))"
  proof (rule wfor_nrule[OF zero_le k(2), where I = "?I" and C = "\<lambda>_. mop_array_nth_cost"])
    show "?I 0 cs" "wfR2 mop_array_nth_cost" by simp_all
    show "mop_array_nth_cost + for_it_cost \<le> 1 *m K" "for_exit_cost \<le> K"
      using K by (simp_all add: costmult_one)
  next
    fix i acc assume i: "0 \<le> i" "i < k" and I: "?I i acc"
    have il: "i < length cs" using i k by simp
    note E = rnone_step[OF il]
    have a: "i < length acc" "acc ! i \<noteq> None" using I E S i il by simp_all
    show "wfcb TYPE('l) i acc \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_nth_cost))"
      by (rule spec_postK[OF wfcb_spec[OF a]]) (simp add: I E)
  qed
  have fr: "set (replicate k None @ drop k cs) \<subseteq> {None}"
  proof -
    have "set (drop k cs) \<subseteq> {None}"
      by (rule subsetI) (use Nn k(1) in \<open>auto simp: in_set_conv_nth nth_drop\<close>)
    then show ?thesis by auto
  qed
  show ?thesis unfolding wfcuts_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF W], hypsubst)
     apply (rule spec_bindK[OF oarray_free_K[OF fr]])
     apply (rule spec_retK[where n = 0], rule refl)
    by (simp add: sum_list_triv)
qed

lemma wenode_spec:
  assumes "cost'_narray_new 0 \<le> K"
  shows "wenode TYPE('l::len2) \<le> SPECT
    (emb (\<lambda>r. r = ([], 1, 0, [], 0, 0)) (lift_acost (2 *m K)))"
proof -
  have A: "mop_oarray_new 0 \<le> SPECT (emb (\<lambda>r. r = []) (lift_acost (1 *m K)))"
    using spec_oneK[OF oarray_new_spec[of 0] assms] by simp
  show ?thesis unfolding wenode_def
    apply (rule spec_moreK)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_bindK[OF A], hypsubst)
     apply (rule spec_retK[where n = 0], rule refl)
    by simp
qed

subsection \<open>The side node and its total cost\<close>

lemma dout_fw_out:
  assumes "\<forall>v\<in>set Ps. distinct (bk ! v) \<and> set (bk ! v) \<subseteq> {..<m}"
  shows "dout_fw Ps bk (replicate m []) = dist_out bk Ps (replicate m [])"
proof (rule nth_equalityI)
  note O = dist_out_spec[of Ps bk "replicate m []", simplified, OF assms]
  show "length (dout_fw Ps bk (replicate m [])) = length (dist_out bk Ps (replicate m []))"
    using O by simp
  fix i assume "i < length (dout_fw Ps bk (replicate m []))"
  then have i: "i < m" by simp
  note D = dout_fw_nth[of Ps bk "replicate m []" i, simplified, OF assms i]
  show "dout_fw Ps bk (replicate m []) ! i = dist_out bk Ps (replicate m []) ! i"
    using D O i by simp
qed

definition Kshape0 :: "(char list, nat) acost" where
  "Kshape0 = (blk_rb + for_it_cost) + (for_exit_cost + (blk_wm + (cost ''add'' 1 + (mop_array_nth_cost +
    (cost ''mul'' 1 + (mop_array_upd_cost + (cost'_narray_new 0 + ((blk_on + for_it_cost) +
    (cost'_narray_new 1 + ((blk_sT + for_it_cost) + ((blk_sF + for_it_cost) + (cost ''if'' 1 +
    (blk_dz + ((blk_bf + for_it_cost) + ((mop_array_nth_cost + for_it_cost) +
    ((blk_sb + for_it_cost) + ((blk_mk + for_it_cost) + (cost ''icmp_eq'' 1 + cost ''or'' 1))))))))))))))))))"

lemma Kshape0_parts:
  "blk_rb + for_it_cost \<le> Kshape0" "for_exit_cost \<le> Kshape0" "blk_wm \<le> Kshape0"
  "cost ''add'' 1 \<le> Kshape0" "mop_array_nth_cost \<le> Kshape0" "cost ''mul'' 1 \<le> Kshape0"
  "mop_array_upd_cost \<le> Kshape0" "cost'_narray_new 0 \<le> Kshape0" "blk_on + for_it_cost \<le> Kshape0"
  "cost'_narray_new 1 \<le> Kshape0" "blk_sT + for_it_cost \<le> Kshape0" "blk_sF + for_it_cost \<le> Kshape0"
  "cost ''if'' 1 \<le> Kshape0" "blk_dz \<le> Kshape0" "blk_bf + for_it_cost \<le> Kshape0"
  "mop_array_nth_cost + for_it_cost \<le> Kshape0" "blk_sb + for_it_cost \<le> Kshape0"
  "blk_mk + for_it_cost \<le> Kshape0" "cost ''icmp_eq'' 1 \<le> Kshape0" "cost ''or'' 1 \<le> Kshape0"
  unfolding Kshape0_def by kh_le+

lemma wfR2_Kshape0: "wfR2 Kshape0"
  unfolding Kshape0_def blk_wm_def blk_dz_def blk_sb_def blk_mk_def for_it_cost_def for_exit_cost_def
  by (simp add: wfR2_blk_rb wfR2_blk_on wfR2_blk_s wfR2_blk_bf for_it_cost_def)

definition shrel :: "nat \<Rightarrow> nat list \<Rightarrow> wnode \<times> wrws \<Rightarrow> rnode \<times> band_ram.rws \<Rightarrow> bool" where
  "shrel K Ps x y \<longleftrightarrow> (case x of (nd, ua', wa', pa', qa', bk', wsm) \<Rightarrow>
    case y of (rn, ua, wa, pa, qa, bk, ws) \<Rightarrow>
      rn = wnab Ps nd \<and> ua' = ua \<and> wa' = wa \<and> pa' = pa \<and> qa' = qa
      \<and> bk' = map Some bk \<and> wsr K wsm ws)"

context band_ram
begin

lemma wside_spec:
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
      in rn = wnab Ps nd \<and> bk' = map Some bs)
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
     apply (simp add: V)
    using bnd np by linarith
qed


subsection \<open>Splitting off the common passes\<close>

definition rshape_end :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list list
  \<Rightarrow> (rcover option \<times> bool list \<times> bool list \<times> wstate)
  \<Rightarrow> (rnode \<times> rws) tick" where
  "rshape_end Ps pa qa bk y = (case y of (c, ua, wa, ws) \<Rightarrow>
    let u = fold (\<lambda>v a. a[v := False]) Ps ua; w = fold (\<lambda>v a. a[v := False]) Ps wa in
      case c of
        Some (RCenter s) \<Rightarrow> do {
          h \<leftarrow> rheavy Ps s u pa qa ws;
          (case h of (nd, uu, p, q, ww) \<Rightarrow> tret (nd, (uu, w, p, q, bk, ww))) }
      | Some (RSide sd zs) \<Rightarrow>
          rside Ps sd zs (filter ((!) (if sd then ua else wa)) Ps) (u, w, pa, qa, bk, ws)
      | None \<Rightarrow> tret (RNode Ps [] 1 0 [] 0 0, (u, w, pa, qa, bk, ws)))"

lemma rshape_end_split:
  assumes T: "T = sum_list (map ((!) mass) Ps)"
    and u: "u = fold (\<lambda>v a. a[v := True]) Ps ua"
    and w0x: "w0x = fold (\<lambda>v a. a[v := True]) Ps wa"
    and rc: "rc = rcollect T Ps u w0x T T ws"
  shows "tval (rshape Ps (ua, wa, pa, qa, bk, ws)) = tval (rshape_end Ps pa qa bk (tval rc))"
    "ttime (rshape Ps (ua, wa, pa, qa, bk, ws)) =
       17 * length Ps + 6 + ttime rc + ttime (rshape_end Ps pa qa bk (tval rc))"
proof -
  obtain cv a b w' where cv: "tval rc = (cv, a, b, w')" by (metis prod.exhaust)
  show "tval (rshape Ps (ua, wa, pa, qa, bk, ws)) = tval (rshape_end Ps pa qa bk (tval rc))"
    "ttime (rshape Ps (ua, wa, pa, qa, bk, ws)) =
       17 * length Ps + 6 + ttime rc + ttime (rshape_end Ps pa qa bk (tval rc))"
    unfolding rshape_def prod.case
    by (simp_all add: T[symmetric] u[symmetric] w0x[symmetric] rc[symmetric] cv
       rshape_end_def Let_def split_beta split: option.split rcover.split)
qed

end

definition wshape_tail where
  "wshape_tail TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS lw bN Ps np pa qa bk x =
   (case x of (fk, sc, cs, k, ua, wa, wm) \<Rightarrow> doN {
     ASSERT (3 < max_snat LENGTH('l::len2) \<and> 4 < max_snat LENGTH('l) \<and> 2 < max_snat LENGTH('l));
     sd \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 3;
     sf \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 4;
     side \<leftarrow> SPECc2 ''or'' (\<or>) sd sf;
     MIf side
       (doN {
          R1 \<leftarrow> MIf sd (wbfilt TY Ps np ua) (wbfilt TY Ps np wa);
          R2 \<leftarrow> MIf sd (wbfilt TY Ps np ua) (wbfilt TY Ps np wa);
          ua \<leftarrow> wmark TY Ps np False ua;
          wa \<leftarrow> wmark TY Ps np False wa;
          (nd, bk) \<leftarrow> wside TY D d bS lw bN Ps np sd k cs R1 R2 bk;
          RETURN (nd, (ua, wa, pa, qa, bk, wm)) })
       (doN {
          ua \<leftarrow> wmark TY Ps np False ua;
          wa \<leftarrow> wmark TY Ps np False wa;
          _ \<leftarrow> wfcuts TY k cs;
          hv \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 2;
          MIf hv
            (doN {
               (nd, ua, pa, qa, wm) \<leftarrow> wheavy TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs Ps np sc ua pa qa wm;
               RETURN (nd, (ua, wa, pa, qa, bk, wm)) })
            (doN { nd \<leftarrow> wenode TY; RETURN (nd, (ua, wa, pa, qa, bk, wm)) }) }) })"
  for TY :: "'l::len2 itself"

lemma wshape_split:
  "wshape TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D d g h hs bS lw bN n Ps np (ua, wa, pa, qa, bk, ws) = doN {
     T \<leftarrow> wsum TY mass Ps np;
     ua \<leftarrow> wmark TY Ps np True ua;
     wa \<leftarrow> wmark TY Ps np True wa;
     cs \<leftarrow> mop_oarray_new np;
     x \<leftarrow> wcollect TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np (ua, wa, T, T, ws, cs);
     wshape_tail TY r lt st1 to1 eid1 st2 to2 eid2 cst mass D d g h hs bS lw bN Ps np pa qa bk x }"
  unfolding wshape_def wshape_tail_def prod.case by (rule refl)


definition Kshape_base :: "(char list, nat) acost" where
  "Kshape_base = Kshape0 + (Kw + Kh)"

definition Kshape :: "(char list, nat) acost" where
  "Kshape = 4 *m Kshape_base"

lemma Kshape_base_parts: "Kshape0 \<le> Kshape_base" "Kw \<le> Kshape_base" "Kh \<le> Kshape_base"
  unfolding Kshape_base_def by kh_le+

lemma shape_cube_fit:
  assumes f: "(B + 8) * (B + 8) * (B + 8) < M"
  shows "6 * B + 5 < (M :: nat)" "512 < M"
proof -
  have e: "6 * B + 5 \<le> (B + 8) * 8 * 8" by simp
  also have "\<dots> \<le> (B + 8) * (B + 8) * (B + 8)"
    by (intro mult_le_mono) simp_all
  finally show "6 * B + 5 < M" using f by linarith
  have "8 * 8 * (8::nat) \<le> (B + 8) * (B + 8) * (B + 8)"
    by (intro mult_le_mono) simp_all
  then show "512 < M" using f by linarith
qed

context band_ram
begin

lemma wshape_tail_spec:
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
      (\<lambda>x. shrel RK.K Ps x (tval (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws))))
      (lift_acost ((8 * np + 12 + 2 * ttime (rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws))) *m Kshape_base)))"
proof -
  let ?K = Kshape_base
  note K = Kshape0_parts[THEN acost_le_trans_nat, OF Kshape_base_parts(1)]
  let ?u = "fold (\<lambda>v a. a[v := False]) Ps ua" and ?w = "fold (\<lambda>v a. a[v := False]) Ps wa"
  let ?p = "rshape_end Ps pa qa bk (rcab fk sc cs nc, ua, wa, ws)"
  let ?post = "\<lambda>x. shrel RK.K Ps x (tval ?p)"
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
    note S = wside_spec[OF cut(1,3,4) G dis Ps(2) PN ini(3) np f npm(2) fpts f2(1) CF(2) f2(2,3,4),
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
       apply (auto simp: shrel_def Let_def split_beta dest!: cp)[1]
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
      note H = wheavy_simr[OF P sc Ps U(1) ini(1,2) ws(1,2) C B fit ml np]
      show "doN { (nd, u, p, q, ww) \<leftarrow> ?hv; RETURN (nd, (u, ?w, p, q, map Some bk, ww)) }
          \<le> SPECT (emb ?post (lift_acost ((ttime ?p + 2) *m ?K)))"
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF simr_mono[OF H Kshape_base_parts(3), unfolded simr_def]])
         apply (simp only: split_paired_all prod.case)
         apply (rule spec_retK[where n = 0])
         apply (cases "tval ?h")
         apply (simp add: hvrel_def shrel_def rshape_end_def c Let_def split_beta)
        by (simp add: pe)
    next
      assume fk: "fk \<noteq> 2"
      have c: "rcab fk sc cs nc = None" using non fk by (simp add: rcab_def)
      show "doN { nd \<leftarrow> wenode TYPE('l); RETURN (nd, (?u, ?w, pa, qa, map Some bk, wm)) }
        \<le> SPECT (emb ?post (lift_acost ((ttime ?p + 2) *m ?K)))"
        apply (rule spec_moreK)
         apply (rule spec_bindK[OF wenode_spec[OF K(8)]], hypsubst)
         apply (rule spec_retK[where n = 0])
         apply (simp add: rshape_end_def c Let_def shrel_def wnab_def ws(2))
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

theorem wshape_simr:
  assumes P: "P \<subseteq> V" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ok: "rws_ok (ua, wa, pa, qa, bk, ws)" and wsm: "wsr RK.K wm ws"
    and wm: "wmag B ws" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N"
    and bud: "ep ws + ttime (rshape Ps (ua, wa, pa, qa, bk, ws)) \<le> B"
  shows "simr (shrel RK.K Ps) Kshape (rshape Ps (ua, wa, pa, qa, bk, ws))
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
  let ?post = "\<lambda>r. shrel RK.K Ps r (tval ?p)"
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
      note T = wshape_tail_spec[OF P Ps refl lu al(5) ss(1) w0(3,4,5) ss(2-5) mo C fit ml b1[unfolded yy]]
      show ?thesis unfolding xx using T vp yy by simp
    qed
    by (subst chain_arith, rule order_refl)
qed

end

end
