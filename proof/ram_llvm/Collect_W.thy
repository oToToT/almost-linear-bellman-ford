section \<open>The collection over the centers in LLVM\<close>
theory Collect_W
  imports Trial_W Mikan_Verified.Solver_Refinement Mikan_RAM.Collect_Mag
begin

text \<open>The collection of cuts over the centers of one call, \<open>rcollect\<close> of \<open>Collect_RAM\<close>,
  refined to LLVM at every word size \<open>'l\<close>. The machine runs the centers in a while loop instead
  of the recursion: each cut goes into an ownership array that the caller passes in empty, newest
  last, and a final pass moves the cuts of the ending side to the front and frees the others. A
  counted while loop \<open>rcloop\<close> with that order takes at most one more step per center and two
  more in all (\<open>rcloop_rcollect\<close>); the machine loop simulates it (\<open>wcloop_simr\<close>), each
  trial through \<open>wtrial_spec\<close> and each unmarking through \<open>wunmark_spec\<close>. The whole
  collection stays within a constant times its counted steps plus twice the number of centers
  (\<open>wcollect_spec\<close>, with the closed bound \<open>wcollect_bound\<close>). The word-size premises are
  those of \<open>Trial_W\<close>, with the counted collection's steps in place of the trial's, and the
  cuts array has a free slot for every center and at most \<open>B\<close> slots.\<close>

subsection \<open>Unmarking\<close>

text \<open>Unmark the vertices of the first \<open>a\<close> records and take their mass off the volume.\<close>

definition wumbody :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> bool list \<times> nat
    \<Rightarrow> (bool list \<times> nat, ecost) nrest" where
  "wumbody TY n mass pts k x = (case x of (ua, v) \<Rightarrow> doN {
     p \<leftarrow> mop_dnth pts k;
     (case p of (d, u) \<Rightarrow> doN {
       c \<leftarrow> SPECc2 ''icmp_slt'' (<) u n;
       MIf c (doN {
         m \<leftarrow> mop_array_nth ua u;
         MIf m (doN {
           ua \<leftarrow> mop_array_upd ua u False;
           mu \<leftarrow> mop_array_nth mass u;
           v \<leftarrow> wsubz v mu;
           RETURN (ua, v) }) (RETURN (ua, v)) }) (RETURN (ua, v)) }) })"

definition wunmark :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat
    \<Rightarrow> (bool list \<times> nat, ecost) nrest" where
  "wunmark TY n mass pts a ua v = doN {
     l \<leftarrow> mop_dlen pts;
     c \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) a l;
     m \<leftarrow> MIf c (RETURN a) (RETURN l);
     wfor TY 0 m (\<lambda>k x. wumbody TY n mass pts k x) (ua, v) }"

sepref_register "wumbody TYPE('l::len2)" "wunmark TYPE('l::len2)"

sepref_def wumbody_impl is "uncurry4 (PR_CONST (wumbody TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>d
      \<rightarrow>\<^sub>a array_assn bool1_assn \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wumbody_def
  by sepref

sepref_def wunmark_impl is "uncurry5 (PR_CONST (wunmark TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn bool1_assn)\<^sup>d *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a array_assn bool1_assn \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wunmark_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref


subsection \<open>The loop over the centers\<close>

text \<open>A cut is \<open>(out, pts, a, b, c1, c2)\<close>. The cuts are kept in an ownership array, newest last;
  the loop state ends with a code: \<open>0\<close> while running, \<open>1\<close> for no answer, \<open>2\<close> for a heavy
  center \<open>sc\<close>, \<open>3\<close> and \<open>4\<close> for the side \<open>True\<close> and \<open>False\<close>.\<close>

type_synonym wcut = "bool \<times> (nat \<times> nat) list \<times> nat \<times> nat \<times> nat \<times> nat"
type_synonym wcs = "nat \<times> bool list \<times> bool list \<times> nat \<times> nat \<times> wws \<times> wcut option list \<times> nat \<times> nat \<times> nat"

abbreviation wcut_assn :: "'l::len2 itself \<Rightarrow> wcut \<Rightarrow> _ \<Rightarrow> assn" where
  "wcut_assn TY \<equiv> bool1_assn \<times>\<^sub>a bkt_assn TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

abbreviation wcs_assn :: "'l::len2 itself \<Rightarrow> wcs \<Rightarrow> _ \<Rightarrow> assn" where
  "wcs_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a snat_assn' TY
     \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a wws_assn TY \<times>\<^sub>a eoarray_assn (wcut_assn TY) \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY
     \<times>\<^sub>a snat_assn' TY"

definition wccond :: "wcs \<Rightarrow> (bool, ecost) nrest" where
  "wccond x = (case x of (i, ua, wa, vU, vW, ws, cuts, nc, fk, sc) \<Rightarrow> SPECc2 ''icmp_eq'' (=) fk 0)"

definition wcbody :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> wcs \<Rightarrow> (wcs, ecost) nrest" where
  "wcbody TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np x =
     (case x of (i, ua, wa, vU, vW, ws, cuts, nc, fk, sc) \<Rightarrow> doN {
       ASSERT (4 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and> 4 * vU < max_snat LENGTH('l)
         \<and> 4 * vW < max_snat LENGTH('l) \<and> 3 * T < max_snat LENGTH('l));
       u4 \<leftarrow> SPECc2 ''mul'' (*) 4 vU;
       w4 \<leftarrow> SPECc2 ''mul'' (*) 4 vW;
       t3 \<leftarrow> SPECc2 ''mul'' (*) 3 T;
       su \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) u4 t3;
       sw \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) w4 t3;
       e \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) np i;
       MIf e (doN {
         f \<leftarrow> MIf su (RETURN 3) (MIf sw (RETURN 4) (RETURN 1));
         RETURN (i, ua, wa, vU, vW, ws, cuts, nc, f, sc) })
       (doN {
         s \<leftarrow> mop_array_nth Ps i;
         ASSERT (i + 1 < max_snat LENGTH('l));
         i1 \<leftarrow> SPECc2 ''add'' (+) i 1;
         g \<leftarrow> SPECc2 ''or'' (\<or>) su sw;
         MIf g (doN {
           f \<leftarrow> MIf su (RETURN 3) (RETURN 4);
           RETURN (i1, ua, wa, vU, vW, ws, cuts, nc, f, sc) })
         (doN {
           c \<leftarrow> SPECc2 ''icmp_slt'' (<) s n;
           h \<leftarrow> MIf c (doN { y \<leftarrow> mop_array_nth ua s; MIf y (mop_array_nth wa s) (RETURN False) }) (RETURN False);
           MIf h (doN {
             (res, ws) \<leftarrow> wtrial TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T ua wa s ws;
             (case res of (f0, hv, out, pts, a0, b0, c1, c2) \<Rightarrow> doN {
               nh \<leftarrow> SPECc1 ''add'' Not hv;
               ct \<leftarrow> SPECc2 ''and'' (\<and>) f0 nh;
               MIf ct (doN {
                 (ua, wa, vU, vW) \<leftarrow> MIf out
                   (doN { (ua, vU) \<leftarrow> wunmark TY n mass pts a0 ua vU; RETURN (ua, wa, vU, vW) })
                   (doN { (wa, vW) \<leftarrow> wunmark TY n mass pts a0 wa vW; RETURN (ua, wa, vU, vW) });
                 cuts \<leftarrow> mop_oarray_upd cuts nc (out, pts, a0, b0, c1, c2);
                 ASSERT (nc + 1 < max_snat LENGTH('l));
                 nc \<leftarrow> SPECc2 ''add'' (+) nc 1;
                 RETURN (i1, ua, wa, vU, vW, ws, cuts, nc, 0, sc) })
               (doN { wforget pts; RETURN (i1, ua, wa, vU, vW, ws, cuts, nc, 2, s) }) }) })
           (RETURN (i1, ua, wa, vU, vW, ws, cuts, nc, 0, sc)) }) }) })"

definition wcloop :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> wcs \<Rightarrow> (wcs, ecost) nrest" where
  "wcloop TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np x =
     monadic_WHILEIT (\<lambda>_. True) wccond (wcbody TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np) x"

sepref_register wccond "wcbody TYPE('l::len2)" "wcloop TYPE('l::len2)"

sepref_def wccond_impl is "wccond" :: "(wcs_assn TYPE('l::len2))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wccond_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wcbody_impl is "uncurry18 (PR_CONST (wcbody TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wcs_assn TYPE('l)"
  unfolding PR_CONST_def wcbody_def
  apply (annot_snat_const "TYPE('l)")
  by sepref_solver

sepref_def wcloop_impl is "uncurry18 (PR_CONST (wcloop TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wcs_assn TYPE('l))\<^sup>d \<rightarrow>\<^sub>a wcs_assn TYPE('l)"
  unfolding PR_CONST_def wcloop_def
  by sepref

subsection \<open>Keeping the cuts of the ending side\<close>

text \<open>Cuts \<open>0..<nc\<close> in order: with \<open>kp\<close> set, a cut on side \<open>sd\<close> moves to the next kept slot;
  every other cut's records are freed. The kept cuts end in slots \<open>0..<k\<close>.\<close>

definition wkbody :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<times> wcut option list
    \<Rightarrow> (nat \<times> wcut option list, ecost) nrest" where
  "wkbody TY kp sd j x = (case x of (k, cuts) \<Rightarrow> doN {
     (c, cuts) \<leftarrow> mop_oarray_extract cuts j;
     (case c of (out, pts, a0, b0, c1, c2) \<Rightarrow> doN {
       e \<leftarrow> MIf out (RETURN sd) (SPECc1 ''add'' Not sd);
       e \<leftarrow> SPECc2 ''and'' (\<and>) kp e;
       MIf e (doN {
         cuts \<leftarrow> mop_oarray_upd cuts k (out, pts, a0, b0, c1, c2);
         ASSERT (k + 1 < max_snat LENGTH('l));
         k \<leftarrow> SPECc2 ''add'' (+) k 1;
         RETURN (k, cuts) })
       (doN { wforget pts; RETURN (k, cuts) }) }) })"

definition wkeep :: "'l::len2 itself \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wcut option list
    \<Rightarrow> (nat \<times> wcut option list, ecost) nrest" where
  "wkeep TY kp sd nc cuts = wfor TY 0 nc (\<lambda>j x. wkbody TY kp sd j x) (0, cuts)"

sepref_register "wkbody TYPE('l::len2)" "wkeep TYPE('l::len2)"

sepref_def wkbody_impl is "uncurry3 (PR_CONST (wkbody TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l))"
  unfolding PR_CONST_def wkbody_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wkeep_impl is "uncurry3 (PR_CONST (wkeep TYPE('l::len2)))"
  :: "bool1_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (eoarray_assn (wcut_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l))"
  unfolding PR_CONST_def wkeep_def wfor_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>The whole collection\<close>

text \<open>The cuts array comes from the caller, empty and with a slot for every center.\<close>

definition wcollect :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list
    \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat
    \<Rightarrow> bool list \<times> bool list \<times> nat \<times> nat \<times> wws \<times> wcut option list
    \<Rightarrow> (nat \<times> nat \<times> wcut option list \<times> nat \<times> bool list \<times> bool list \<times> wws, ecost) nrest" where
  "wcollect TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np y = (case y of (ua, wa, vU, vW, ws, cuts) \<Rightarrow> doN {
     (i, ua, wa, vU, vW, ws, cuts, nc, fk, sc) \<leftarrow>
       wcloop TY r lt st1 to1 eid1 st2 to2 eid2 cst mass btab L b D T n Ps np (0, ua, wa, vU, vW, ws, cuts, 0, 0, 0);
     ASSERT (3 < max_snat LENGTH('l));
     kp \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) 3 fk;
     sd \<leftarrow> SPECc2 ''icmp_eq'' (=) fk 3;
     (k, cuts) \<leftarrow> wkeep TY kp sd nc cuts;
     RETURN (fk, sc, cuts, k, ua, wa, ws) })"

sepref_register "wcollect TYPE('l::len2)"

sepref_def wcollect_impl is "uncurry18 (PR_CONST (wcollect TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (array_assn (sint_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)
          \<times>\<^sub>a wws_assn TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l)))\<^sup>d
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a eoarray_assn (wcut_assn TYPE('l)) \<times>\<^sub>a snat_assn' TYPE('l)
          \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a wws_assn TYPE('l)"
  unfolding PR_CONST_def wcollect_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>The collect loop as a counted while loop\<close>

text \<open>\<open>rcollect\<close> joins each cut after its recursive call. The machine loop keeps the cuts in a
  list, newest first, and joins them at the end. A counted while loop with that order pays
  the same steps per center, so it takes at most one more step per center tried and two more
  in all (\<open>rcloop_rcollect\<close>).\<close>

type_synonym rcs = "nat list \<times> bool list \<times> bool list \<times> nat \<times> nat \<times> wstate \<times> rtrial list \<times> rcover option option"

fun rj :: "rtrial \<Rightarrow> rcover \<Rightarrow> rcover" where
  "rj (RTCut out ps a b c1 c2) c = rjoin out (RTCut out ps a b c1 c2) c"
| "rj RTHeavy c = c"

context band_ram
begin

definition rcbody :: "nat \<Rightarrow> rcs \<Rightarrow> rcs tick" where
  "rcbody T x = (case x of (cs, ua, wa, vU, vW, ws, zs, fin) \<Rightarrow> (case cs of
     [] \<Rightarrow> step 4 ([], ua, wa, vU, vW, ws, zs,
       Some (if 4*vU \<le> 3*T then Some (RSide True []) else if 4*vW \<le> 3*T then Some (RSide False []) else None))
   | s # ss \<Rightarrow> do {
       g \<leftarrow> step 4 (4*vU \<le> 3*T \<or> 4*vW \<le> 3*T);
       if g then step 2 (ss, ua, wa, vU, vW, ws, zs,
         Some (if 4*vU \<le> 3*T then Some (RSide True []) else Some (RSide False [])))
       else do {
         h \<leftarrow> step 4 (s < N \<and> ua ! s \<and> wa ! s);
         if \<not> h then tret (ss, ua, wa, vU, vW, ws, zs, None)
         else do {
           tr \<leftarrow> rtrial T ua wa s ws;
           (case fst tr of
             Some (RTCut out ps a0 b0 c1 c2) \<Rightarrow>
               if out then do {
                 u \<leftarrow> unmark ua vU a0 ps;
                 step 2 (ss, fst u, wa, snd u, vW, snd tr, RTCut out ps a0 b0 c1 c2 # zs, None) }
               else do {
                 u \<leftarrow> unmark wa vW a0 ps;
                 step 2 (ss, ua, fst u, vU, snd u, snd tr, RTCut out ps a0 b0 c1 c2 # zs, None) }
           | _ \<Rightarrow> step 1 (ss, ua, wa, vU, vW, snd tr, zs, Some (Some (RCenter s)))) } } }))"

definition rccond :: "rcs \<Rightarrow> bool" where
  "rccond x = (case x of (cs, ua, wa, vU, vW, ws, zs, fin) \<Rightarrow> fin = None)"

abbreviation "rcloop T x \<equiv> twhile 1 rccond (rcbody T) x"

lemma rcloop_run: "while_option rccond (\<lambda>x. tval (rcbody T x)) x \<noteq> None"
proof -
  let ?f = "\<lambda>x. tval (rcbody T x)"
  have "\<exists>x'. while_option rccond ?f x = Some x'"
  proof (rule wf_while_option_Some[where P = "\<lambda>_. True"])
    show "wf {(y, x). (True \<and> rccond x) \<and> y = ?f x}"
      by (rule wf_subset[OF wf_measure[of "\<lambda>(cs, ua, wa, vU, vW, ws, zs, fin). if fin = None then Suc (length cs) else 0"]])
        (auto simp: rccond_def rcbody_def split: list.split option.split rtrial.split)
  qed simp_all
  then show ?thesis by auto
qed


lemma rcloop_rcollect:
  "case tval (rcloop T (cs, ua, wa, vU, vW, ws, zs, None)) of (cs', ua', wa', vU', vW', ws', zs', fin') \<Rightarrow>
     \<exists>new base. zs' = new @ zs \<and> fin' = Some base \<and> length new \<le> length cs \<and>
       tval (rcollect T cs ua wa vU vW ws) = (map_option (fold rj new) base, ua', wa', ws') \<and>
       ttime (rcloop T (cs, ua, wa, vU, vW, ws, zs, None)) \<le> ttime (rcollect T cs ua wa vU vW ws) + length cs + 2"
proof (induction cs arbitrary: ua wa vU vW ws zs)
  case Nil
  let ?x = "([], ua, wa, vU, vW, ws, zs, None) :: rcs"
  have c: "rccond ?x" by (simp add: rccond_def)
  note U = twhile_unfold(1,2)[OF rcloop_run c]
  let ?b = "if 4*vU \<le> 3*T then Some (RSide True []) else if 4*vW \<le> 3*T then Some (RSide False []) else None"
  let ?y = "([], ua, wa, vU, vW, ws, zs, Some ?b) :: rcs"
  have bv: "tval (rcbody T ?x) = ?y" "ttime (rcbody T ?x) = 4" by (simp_all add: rcbody_def)
  have c2: "\<not> rccond ?y" by (simp add: rccond_def)
  note E = twhile_unfold(3,4)[OF rcloop_run c2]
  show ?case unfolding U bv E by simp
next
  case (Cons s ss)
  let ?x = "(s # ss, ua, wa, vU, vW, ws, zs, None) :: rcs"
  have c: "rccond ?x" by (simp add: rccond_def)
  note U = twhile_unfold(1,2)[OF rcloop_run c]
  show ?case
  proof (cases "4*vU \<le> 3*T \<or> 4*vW \<le> 3*T")
    case True
    let ?b = "if 4*vU \<le> 3*T then Some (RSide True []) else Some (RSide False [])"
    let ?y = "(ss, ua, wa, vU, vW, ws, zs, Some ?b) :: rcs"
    have bv: "tval (rcbody T ?x) = ?y" "ttime (rcbody T ?x) = 6" using True by (simp_all add: rcbody_def)
    have c2: "\<not> rccond ?y" by (simp add: rccond_def)
    note E = twhile_unfold(3,4)[OF rcloop_run c2]
    have rv: "tval (rcollect T (s # ss) ua wa vU vW ws) = (?b, ua, wa, ws)"
      "ttime (rcollect T (s # ss) ua wa vU vW ws) = 6" using True by simp_all
    show ?thesis unfolding U bv E rv by simp
  next
    case go: False
    show ?thesis
    proof (cases "s < N \<and> ua ! s \<and> wa ! s")
      case False
      let ?y = "(ss, ua, wa, vU, vW, ws, zs, None) :: rcs"
      have h: "(s < N \<and> ua ! s \<and> wa ! s) = False" using False by blast
      have bv: "tval (rcbody T ?x) = ?y" "ttime (rcbody T ?x) = 8"
        using go unfolding rcbody_def prod.case list.case h by simp_all
      have rv: "tval (rcollect T (s # ss) ua wa vU vW ws) = tval (rcollect T ss ua wa vU vW ws)"
        "ttime (rcollect T (s # ss) ua wa vU vW ws) = 8 + ttime (rcollect T ss ua wa vU vW ws)"
        using go by (simp_all only: rcollect.simps h) simp_all
      note IH = Cons.IH[of zs ua wa vU vW ws]
      show ?thesis unfolding U bv rv using IH by (auto split: prod.splits)
    next
      case True
      let ?tr = "rtrial T ua wa s ws"
      show ?thesis
      proof (cases "fst (tval ?tr)")
        case None
        let ?y = "(ss, ua, wa, vU, vW, snd (tval ?tr), zs, Some (Some (RCenter s))) :: rcs"
        have bv: "tval (rcbody T ?x) = ?y" "ttime (rcbody T ?x) = 9 + ttime ?tr"
          using go True None by (simp_all add: rcbody_def)
        have c2: "\<not> rccond ?y" by (simp add: rccond_def)
        note E = twhile_unfold(3,4)[OF rcloop_run c2]
        have rv: "tval (rcollect T (s # ss) ua wa vU vW ws) = (Some (RCenter s), ua, wa, snd (tval ?tr))"
          "ttime (rcollect T (s # ss) ua wa vU vW ws) = 9 + ttime ?tr" using go True None by simp_all
        show ?thesis unfolding U bv E rv by simp
      next
        case (Some z)
        show ?thesis
        proof (cases z)
          case RTHeavy
          let ?y = "(ss, ua, wa, vU, vW, snd (tval ?tr), zs, Some (Some (RCenter s))) :: rcs"
          have bv: "tval (rcbody T ?x) = ?y" "ttime (rcbody T ?x) = 9 + ttime ?tr"
            using go True Some RTHeavy by (simp_all add: rcbody_def)
          have c2: "\<not> rccond ?y" by (simp add: rccond_def)
          note E = twhile_unfold(3,4)[OF rcloop_run c2]
          have rv: "tval (rcollect T (s # ss) ua wa vU vW ws) = (Some (RCenter s), ua, wa, snd (tval ?tr))"
            "ttime (rcollect T (s # ss) ua wa vU vW ws) = 9 + ttime ?tr" using go True Some RTHeavy by simp_all
          show ?thesis unfolding U bv E rv by simp
        next
          case (RTCut out ps a0 b0 c1 c2)
          show ?thesis
          proof (cases out)
            case True
            let ?u = "unmark ua vU a0 ps"
            let ?y = "(ss, fst (tval ?u), wa, snd (tval ?u), vW, snd (tval ?tr), z # zs, None) :: rcs"
            have bv: "tval (rcbody T ?x) = ?y" "ttime (rcbody T ?x) = 10 + ttime ?tr + ttime ?u"
              using go \<open>s < N \<and> ua ! s \<and> wa ! s\<close> Some RTCut True by (simp_all add: rcbody_def)
            let ?rr = "rcollect T ss (fst (tval ?u)) wa (snd (tval ?u)) vW (snd (tval ?tr))"
            have rv: "tval (rcollect T (s # ss) ua wa vU vW ws) = (map_option (rjoin out z) (fst (tval ?rr)), snd (tval ?rr))"
              "ttime (rcollect T (s # ss) ua wa vU vW ws) = 10 + ttime ?tr + ttime ?u + ttime ?rr"
              using go \<open>s < N \<and> ua ! s \<and> wa ! s\<close> Some RTCut True by simp_all
            note IH = Cons.IH[of "z # zs" "fst (tval ?u)" wa "snd (tval ?u)" vW "snd (tval ?tr)"]
            have jz: "rj z = rjoin out z" using RTCut by (simp add: fun_eq_iff)
            show ?thesis unfolding U bv rv using IH jz by (auto split: prod.splits simp: option.map_comp o_def)
          next
            case False
            let ?u = "unmark wa vW a0 ps"
            let ?y = "(ss, ua, fst (tval ?u), vU, snd (tval ?u), snd (tval ?tr), z # zs, None) :: rcs"
            have bv: "tval (rcbody T ?x) = ?y" "ttime (rcbody T ?x) = 10 + ttime ?tr + ttime ?u"
              using go \<open>s < N \<and> ua ! s \<and> wa ! s\<close> Some RTCut False by (simp_all add: rcbody_def)
            let ?rr = "rcollect T ss ua (fst (tval ?u)) vU (snd (tval ?u)) (snd (tval ?tr))"
            have rv: "tval (rcollect T (s # ss) ua wa vU vW ws) = (map_option (rjoin out z) (fst (tval ?rr)), snd (tval ?rr))"
              "ttime (rcollect T (s # ss) ua wa vU vW ws) = 10 + ttime ?tr + ttime ?u + ttime ?rr"
              using go \<open>s < N \<and> ua ! s \<and> wa ! s\<close> Some RTCut False by simp_all
            note IH = Cons.IH[of "z # zs" ua "fst (tval ?u)" vU "snd (tval ?u)" "snd (tval ?tr)"]
            have jz: "rj z = rjoin out z" using RTCut by (simp add: fun_eq_iff)
            show ?thesis unfolding U bv rv using IH jz by (auto split: prod.splits simp: option.map_comp o_def)
          qed
        qed
      qed
    qed
  qed
qed


end

subsection \<open>Unmarking as a counted fold\<close>

lemma tfold0_map: "tfold0 f (map h xs) s = tfold0 (\<lambda>x. f (h x)) xs s"
  by (induction xs arbitrary: s) simp_all

lemma tfold0_nth: "tfold0 f xs s = tfold0 (\<lambda>k. f (xs ! k)) [0..<length xs] s"
proof (induction xs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have u: "[0..<length (x # xs)] = 0 # map Suc [0..<length xs]" by (simp add: upt_conv_Cons map_Suc_upt)
  show ?case unfolding u by (simp add: tfold0_map Cons.IH)
qed

definition blk_um :: "(char list, nat) acost" where
  "blk_um = mop_array_nth_cost + cost ''icmp_slt'' 1 + cost ''if'' 1 + mop_array_nth_cost + cost ''if'' 1
     + mop_array_upd_cost + mop_array_nth_cost + blk_sz"

definition Ku :: "(char list, nat) acost" where
  "Ku = blk_um + (for_it_cost + (for_exit_cost + cost ''icmp_sle'' 1 + cost ''if'' 1))"

lemma wfR2_blk_um: "wfR2 blk_um" unfolding blk_um_def blk_sz_def by simp

context band_ram
begin

definition umg :: "helem \<Rightarrow> bool list \<times> nat \<Rightarrow> (bool list \<times> nat) tick" where
  "umg p x = (case x of (ua, v) \<Rightarrow> do {
     g \<leftarrow> step 4 (snd p < N \<and> ua ! snd p);
     if g then do { ub \<leftarrow> step 3 (ua[snd p := False]); u \<leftarrow> step 3 (v - mass ! snd p); tret (ub, u) }
     else tret (ua, v) })"

lemma unmark_fold: "tval (unmark ua v a ps) = tval (tfold0 umg (take a ps) (ua, v)) \<and>
    ttime (unmark ua v a ps) = ttime (tfold0 umg (take a ps) (ua, v)) + 1"
proof (induction ps arbitrary: a ua v)
  case Nil then show ?case by (cases a) simp_all
next
  case (Cons p ps) then show ?case by (cases a) (auto simp: umg_def)
qed

lemma umg_time: "4 \<le> ttime (umg p x)" by (cases x) (simp add: umg_def)

lemma wumbody_spec:
  assumes j: "j < length pts" and n: "n = N" and ml: "length mass = N" and l: "length ua = N"
  shows "wumbody TYPE('l::len2) n mass pts j (ua, v) \<le> SPECT (emb (\<lambda>x. x = tval (umg (hrec (pts ! j)) (ua, v)))
    (lift_acost blk_um))"
  unfolding wumbody_def prod.case mop_dnth_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def
    mop_list_set_def wsubz_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (auto simp: umg_def hrec_def n; fail),
      (unfold blk_um_def blk_sz_def lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
    | (simp add: n ml l j; fail))+
  done


lemma umg_len: "length (fst (tval (umg p x))) = length (fst x)" by (cases x) (simp add: umg_def)

lemma Ku_it: "blk_um + for_it_cost \<le> Ku"
  unfolding Ku_def by (intro acost_add_mono_nat acost_le_refl acost_le_add_right_trans)

lemma Ku_ex: "for_exit_cost + cost ''icmp_sle'' 1 + cost ''if'' 1 \<le> Ku"
  unfolding Ku_def by (rule acost_le_add_left_trans, rule acost_le_add_left_trans, rule acost_le_refl)

lemma wunmark_spec:
  assumes n: "n = N" and ml: "length mass = N" and l: "length ua = N" and am: "min a (length pts) < max_snat LENGTH('l::len2)"
  shows "wunmark TYPE('l) n mass pts a ua v \<le> SPECT (emb (\<lambda>x. x = tval (unmark ua v a (map hrec pts)))
    (lift_acost (ttime (unmark ua v a (map hrec pts)) *m Ku)))"
proof -
  let ?ps = "take a (map hrec pts)"
  let ?m = "min a (length pts)"
  let ?f = "\<lambda>k. umg (?ps ! k)"
  let ?R = "\<lambda>k t s. t = s \<and> length (fst s) = N"
  have lm: "length ?ps = ?m" by simp
  have F: "tfold0 umg ?ps (ua, v) = tfold0 ?f [0..<?m] (ua, v)" using tfold0_nth[of umg ?ps] lm by simp
  have U: "tval (unmark ua v a (map hrec pts)) = tval (tfold0 ?f [0..<?m] (ua, v))"
    "ttime (unmark ua v a (map hrec pts)) = ttime (tfold0 ?f [0..<?m] (ua, v)) + 1"
    using unmark_fold[of ua v a "map hrec pts"] F by simp_all
  have W: "wfor TYPE('l) 0 ?m (\<lambda>k x. wumbody TYPE('l) n mass pts k x) (ua, v)
      \<le> SPECT (emb (\<lambda>t. ?R (?m - 0) t (tval (tfold0 ?f [0..<?m] (ua, v))))
        (lift_acost (ttime (tfold0 ?f [0..<?m] (ua, v)) *m (blk_um + for_it_cost) + for_exit_cost)))"
  proof (rule wfor_tfold0[where R = ?R])
    show "0 \<le> ?m" by simp
    show "?m < max_snat LENGTH('l)" by (rule am)
    show "?R 0 (ua, v) (ua, v)" using l by simp
    show "wfR2 blk_um" by (rule wfR2_blk_um)
    show "blk_um + for_it_cost \<le> blk_um + for_it_cost" by (rule acost_le_refl)
  next
    fix q assume "q < ?m - 0"
    show "0 < ttime (?f (0 + q) (fstate ?f [0..<?m] (ua, v) q))" using umg_time by (simp add: less_le_trans[OF _ umg_time])
  next
    fix q t assume q: "q < ?m - 0" and R: "?R q t (fstate ?f [0..<?m] (ua, v) q)"
    obtain ua1 v1 where s1: "fstate ?f [0..<?m] (ua, v) q = (ua1, v1)" by (cases "fstate ?f [0..<?m] (ua, v) q")
    have t: "t = (ua1, v1)" "length ua1 = N" using R s1 by simp_all
    have kp: "q < length pts" "?ps ! q = hrec (pts ! q)" using q by simp_all
    note S = wumbody_spec[OF kp(1) n ml t(2), of v1]
    have tl: "1 \<le> ttime (umg (hrec (pts ! q)) (ua1, v1))" using umg_time[of "hrec (pts ! q)" "(ua1, v1)"] by linarith
    have C: "blk_um \<le> ttime (umg (hrec (pts ! q)) (ua1, v1)) *m blk_um" by (rule le_nK[OF acost_le_refl tl])
    show "simr (?R (Suc q)) blk_um (?f (0 + q) (fstate ?f [0..<?m] (ua, v) q)) (wumbody TYPE('l) n mass pts (0 + q) t)"
    proof -
      have S': "wumbody TYPE('l) n mass pts q (ua1, v1) \<le> SPECT (emb (\<lambda>x. x = tval (umg (hrec (pts ! q)) (ua1, v1)))
          (lift_acost (ttime (umg (hrec (pts ! q)) (ua1, v1)) *m blk_um)))" by (rule spec_weaken[OF S C])
      have L: "length (fst (tval (umg (hrec (pts ! q)) (ua1, v1)))) = N" using umg_len[of "hrec (pts ! q)" "(ua1, v1)"] t(2)
        by simp
      show ?thesis unfolding simr_def s1 t(1) kp(2) add_0 using S' L
        by (elim order_trans) (auto simp: le_fun_def emb'_def)
    qed
  qed
  have hn: "ttime (tfold0 ?f [0..<?m] (ua, v)) *m (blk_um + for_it_cost) + (for_exit_cost + cost ''icmp_sle'' 1 + cost ''if'' 1)
      \<le> ttime (unmark ua v a (map hrec pts)) *m Ku"
  proof -
    have "ttime (tfold0 ?f [0..<?m] (ua, v)) *m (blk_um + for_it_cost) + (for_exit_cost + cost ''icmp_sle'' 1 + cost ''if'' 1)
        \<le> ttime (tfold0 ?f [0..<?m] (ua, v)) *m Ku + 1 *m Ku"
      by (intro acost_add_mono_nat costmult_mono_right[OF Ku_it] le_nK[OF Ku_ex]) simp
    also have "\<dots> = ttime (unmark ua v a (map hrec pts)) *m Ku" unfolding U(2) by (simp only: costmult_add_left)
    finally show ?thesis .
  qed
  have fin: "Some (cost ''if'' 1 + (0 + lift_acost 0 + cost ''icmp_sle'' 1) +
      lift_acost (ttime (tfold0 ?f [0..<?m] (ua, v)) *m (blk_um + for_it_cost) + for_exit_cost))
    \<le> emb (\<lambda>x. x = tval (unmark ua v a (map hrec pts))) (lift_acost (ttime (unmark ua v a (map hrec pts)) *m Ku)) t"
    if "?R (?m - 0) t (tval (tfold0 ?f [0..<?m] (ua, v)))" for t
    apply (rule emb_leI)
    subgoal using that U(1) by simp
    apply (rule order_trans[OF _ lift_acost_mono[OF hn]])
    unfolding lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  show ?thesis unfolding wunmark_def mop_dlen_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises pb for x
    proof -
      have mm: "min a (length pts) = a" using pb by simp
      show ?thesis by (rule gwp_use_spec[OF W[unfolded mm]]) (rule fin[unfolded mm])
    qed
    subgoal premises pb for x
    proof -
      have mm: "min a (length pts) = length pts" using pb by simp
      show ?thesis unfolding pb(1) by (rule gwp_use_spec[OF W[unfolded mm]]) (rule fin[unfolded mm])
    qed
    done
qed


end

subsection \<open>Simulating the loop over the centers\<close>

definition cutab :: "wcut \<Rightarrow> rtrial" where
  "cutab c = (case c of (out, pts, a, b, c1, c2) \<Rightarrow> RTCut out (map hrec pts) a b c1 c2)"

definition fkab :: "nat \<Rightarrow> nat \<Rightarrow> rcover option option" where
  "fkab fk sc = (if fk = 0 then None else Some (if fk = 2 then Some (RCenter sc)
     else if fk = 3 then Some (RSide True []) else if fk = 4 then Some (RSide False []) else None))"

definition cuts_ok :: "nat \<Rightarrow> wcut option list \<Rightarrow> rtrial list \<Rightarrow> bool" where
  "cuts_ok nc cuts zs \<longleftrightarrow> nc \<le> length cuts \<and> (\<forall>j<nc. cuts ! j \<noteq> None) \<and> (\<forall>j<length cuts. nc \<le> j \<longrightarrow> cuts ! j = None)
     \<and> zs = rev (map (cutab \<circ> the) (take nc cuts))"

lemma cuts_ok_add:
  assumes "cuts_ok nc cuts zs" "nc < length cuts"
  shows "cuts ! nc = None" "cuts_ok (Suc nc) (cuts[nc := Some c]) (cutab c # zs)"
proof -
  show "cuts ! nc = None" using assms unfolding cuts_ok_def by blast
  have t: "take (Suc nc) (cuts[nc := Some c]) = take nc cuts @ [Some c]"
    using assms(2) by (simp add: take_Suc_conv_app_nth take_update_swap list_update_append)
  show "cuts_ok (Suc nc) (cuts[nc := Some c]) (cutab c # zs)"
    using assms unfolding cuts_ok_def t by (auto simp: nth_list_update simp del: not_None_eq)
qed

text \<open>One step of the counted loop is charged at most the sum of the loop's own primitive operations, one
  trial constant and one unmarking constant.\<close>

definition blk_cut :: "(char list, nat) acost" where
  "blk_cut = cost ''mul'' 3 + cost ''icmp_sle'' 3 + cost ''if'' 7 + cost ''add'' 3 + cost ''or'' 1 + cost ''icmp_slt'' 1
     + cost ''and'' 1 + cost ''load'' 3 + cost ''store'' 1 + cost ''ofs_ptr'' 4"

definition blk_cb :: "(char list, nat) acost" where
  "blk_cb = cost ''mul'' 3 + cost ''icmp_sle'' 3 + cost ''if'' 8 + cost ''add'' 3 + cost ''or'' 1 + cost ''icmp_slt'' 1
     + cost ''and'' 1 + cost ''icmp_eq'' 1 + cost ''call'' 1 + cost ''load'' 3 + cost ''store'' 1 + cost ''ofs_ptr'' 4"


definition blk_hv :: "(char list, nat) acost" where
  "blk_hv = cost ''mul'' 3 + cost ''icmp_sle'' 3 + cost ''if'' 6 + cost ''add'' 2 + cost ''or'' 1 + cost ''icmp_slt'' 1
     + cost ''and'' 1 + cost ''load'' 3 + cost ''ofs_ptr'' 3"

definition blk_cc :: "(char list, nat) acost" where "blk_cc = cost ''icmp_eq'' 1 + cost ''if'' 1 + cost ''call'' 1"

definition Kcl :: "(char list, nat) acost" where "Kcl = blk_cb + (blk_cut + (blk_hv + (Kt + (Ku + blk_cc))))"

lemma Kcl_parts: "blk_cb \<le> Kcl" "blk_cut \<le> Kcl" "blk_hv \<le> Kcl" "Kt \<le> Kcl" "Ku \<le> Kcl" "blk_cc \<le> Kcl"
  unfolding Kcl_def by (rule acost_le_add_nat acost_le_refl acost_le_add_left acost_le_add_left_trans
    acost_le_add_right_trans)+

lemma blk_cb_le: "1 \<le> m \<Longrightarrow> blk_cb \<le> m *m Kcl" by (rule le_nK[OF Kcl_parts(1)])

context band_ram
begin

lemma rdouble_ep: "ep (snd (tval (rdouble T ua wa s j bud ws))) \<le> ep ws + ttime (rdouble T ua wa s j bud ws)"
proof (induction j arbitrary: bud ws)
  case 0 then show ?case by simp
next
  case (Suc j)
  let ?a = "rattempt T ua wa s bud ws"
  have e: "ep (snd (tval ?a)) = Suc (Suc (ep ws))" by (rule rattempt_ep)
  have t2: "2 \<le> ttime ?a" by (rule rattempt_t2)
  show ?case
  proof (cases "fst (tval ?a)")
    case None
    note IH = Suc.IH[of "min (2*bud) T" "snd (tval ?a)"]
    show ?thesis using None e t2 IH by simp
  next
    case (Some z) then show ?thesis using e t2 by simp
  qed
qed

lemma rtrial_ep: "ep (snd (tval (rtrial T ua wa s ws))) \<le> ep ws + ttime (rtrial T ua wa s ws)"
  using rdouble_ep[of T ua wa s "Suc (btab ! T)" 1 ws] unfolding rtrial_def by simp

definition crel :: "nat set \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> wcs \<Rightarrow> rcs \<Rightarrow> bool" where
  "crel P T Ps B x y \<longleftrightarrow> (case x of (i, ua', wa', vU', vW', wsm, cuts, nc, fk, sc) \<Rightarrow>
     case y of (cs, ua, wa, vU, vW, ws, zs, fin) \<Rightarrow>
     i \<le> length Ps \<and> cs = drop i Ps \<and> ua' = ua \<and> wa' = wa \<and> vU' = vU \<and> vW' = vW \<and> wsr RK.K wsm ws \<and>
     cuts_ok nc cuts zs \<and> nc + length cs \<le> length cuts \<and> length cuts \<le> B \<and> fin = fkab fk sc \<and> fk \<le> 4 \<and>
     length ua = N \<and> length wa = N \<and> marked ua \<subseteq> P \<and> marked wa \<subseteq> P \<and>
     vU = G.vol (marked ua) \<and> vW = G.vol (marked wa) \<and> ws_ok ws \<and>
     ep ws + ttime (rcloop T (cs, ua, wa, vU, vW, ws, zs, fin)) \<le> B)"


lemma wcbody_simr:
  assumes P: "P \<subseteq> V" and T: "T = G.vol P" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N" and n: "n = N" and np: "np = length Ps" and PB: "length Ps \<le> B"
    and R: "crel P T Ps B x y" and c: "rccond y"
  shows "simr (crel P T Ps B) Kcl (rcbody T y)
    (wcbody TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T n Ps np x)"
proof -
  obtain cs ua wa vU vW ws zs fin where y: "y = (cs, ua, wa, vU, vW, ws, zs, fin)" by (metis prod.exhaust)
  obtain i ua' wa' vU' vW' wsm cuts nc fk sc where x: "x = (i, ua', wa', vU', vW', wsm, cuts, nc, fk, sc)"
    by (metis prod.exhaust)
  have rr: "i \<le> length Ps" "cs = drop i Ps" "ua' = ua" "wa' = wa" "vU' = vU" "vW' = vW" "wsr RK.K wsm ws"
    "cuts_ok nc cuts zs" "nc + length cs \<le> length cuts" "length cuts \<le> B" "fin = fkab fk sc" "fk \<le> 4"
    "length ua = N" "length wa = N" "marked ua \<subseteq> P" "marked wa \<subseteq> P"
    "vU = G.vol (marked ua)" "vW = G.vol (marked wa)" "ws_ok ws"
    "ep ws + ttime (rcloop T (cs, ua, wa, vU, vW, ws, zs, fin)) \<le> B"
    using R unfolding crel_def x y prod.case by blast+
  have f0: "fin = None" using c by (simp add: rccond_def y)
  let ?y = "(drop i Ps, ua, wa, vU, vW, ws, zs, None) :: rcs"
  have yy: "y = ?y" using y rr(2) f0 by simp
  have cy: "rccond ?y" by (simp add: rccond_def)
  have tl: "ttime (rcloop T ?y) = 1 + ttime (rcbody T ?y) + ttime (rcloop T (tval (rcbody T ?y)))"
    by (rule twhile_unfold(2)[OF rcloop_run cy])
  have tl2: "ep ws + ttime (rcbody T ?y) + ttime (rcloop T (tval (rcbody T ?y))) \<le> B"
    using rr(20) tl unfolding rr(2) f0 by linarith
  have tl3: "ep ws + ttime (rcloop T (tval (rcbody T ?y))) \<le> B" using tl2 by linarith
  have t1: "1 \<le> ttime (rcbody T ?y)" by (simp add: rcbody_def split: list.split)
  have hc: "blk_cb \<le> ttime (rcbody T ?y) *m Kcl" by (rule blk_cb_le[OF t1])
  \<comment> \<open>Bounds for the machine's assertions.\<close>
  have TV: "T \<le> Tm" using T G.vol_mono[OF P subset_refl] Tm by linarith
  have TT: "4 * (T + 1) * (T + 1) \<le> B" by (rule bconst_T[OF C TV])
  have e1: "4 * (T + 1) * (T + 1) = 4 * T * T + 8 * T + 4" by (simp add: algebra_simps)
  have T4: "4 * T + 4 \<le> B" using TT e1 by linarith
  have BM: "B < max_snat LENGTH('l)"
  proof -
    have "(B + 8) * 1 * 1 \<le> (B + 8) * (B + 8) * (B + 8)" by (intro mult_le_mono) simp_all
    then have "B + 8 \<le> (B + 8) * (B + 8) * (B + 8)" by simp
    then show ?thesis using fit(1) by linarith
  qed
  have vUT: "vU \<le> T" "vW \<le> T" using rr(17,18) G.vol_mono[OF rr(15) P] G.vol_mono[OF rr(16) P] T by simp_all
  have AS: "4 < max_snat LENGTH('l)" "3 < max_snat LENGTH('l)" "4 * vU < max_snat LENGTH('l)"
    "4 * vW < max_snat LENGTH('l)" "3 * T < max_snat LENGTH('l)" using T4 BM vUT by linarith+
  \<comment> \<open>The counted body on each constant branch.\<close>
  have D: "drop i Ps = Ps ! i # drop (Suc i) Ps" if "i < length Ps" using that by (simp add: Cons_nth_drop_Suc)
  have V1: "tval (rcbody T ?y) = ([], ua, wa, vU, vW, ws, zs,
      Some (if 4*vU \<le> 3*T then Some (RSide True []) else if 4*vW \<le> 3*T then Some (RSide False []) else None))"
    if "length Ps \<le> i" using that by (simp add: rcbody_def)
  have V2: "tval (rcbody T ?y) = (drop (Suc i) Ps, ua, wa, vU, vW, ws, zs,
      Some (if 4*vU \<le> 3*T then Some (RSide True []) else Some (RSide False [])))"
    if "i < length Ps" "4*vU \<le> 3*T \<or> 4*vW \<le> 3*T" using that unfolding D[OF that(1)] by (simp add: rcbody_def)
  have V3: "tval (rcbody T ?y) = (drop (Suc i) Ps, ua, wa, vU, vW, ws, zs, None)"
    if "i < length Ps" "\<not> (4*vU \<le> 3*T \<or> 4*vW \<le> 3*T)" "\<not> (Ps ! i < N \<and> ua ! (Ps ! i) \<and> wa ! (Ps ! i))"
  proof -
    have g: "(4*vU \<le> 3*T \<or> 4*vW \<le> 3*T) = False" "(Ps ! i < N \<and> ua ! (Ps ! i) \<and> wa ! (Ps ! i)) = False"
      using that(2,3) by blast+
    show ?thesis unfolding D[OF that(1)] rcbody_def prod.case list.case g by simp
  qed
  have cr: "crel P T Ps B (i', ua, wa, vU, vW, wsm, cuts, nc, f, sc) (tval (rcbody T ?y))"
    if "tval (rcbody T ?y) = (cs', ua, wa, vU, vW, ws, zs, fin')" "cs' = drop i' Ps" "i \<le> i'" "i' \<le> length Ps"
      "f \<le> 4" "fin' = fkab f sc" for i' cs' f fin'
    using tl3 rr that unfolding crel_def prod.case that(1) by auto
  show ?thesis unfolding simr_def x yy wcbody_def prod.case SPECc2_def SPECc1_def rr(3-6) np n mop_array_nth_def
      mop_list_get_def mop_oarray_upd_def mop_eo_set_def wforget_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply ((rule emb_leI, ((rule cr[OF V1], auto simp: fkab_def rr(1); fail) | (rule cr[OF V2], auto simp: fkab_def; fail)
          | (rule cr[OF V3], auto simp: fkab_def; fail)),
        rule order_trans[OF _ lift_acost_mono[OF hc]], unfold blk_cb_def lift_acost_propagate lift_acost_cost, sc_solve,
        (simp add: sym_cost_simps lift_acost_zero)?)
      | (simp add: AS rr(13,14); fail) | (use PB BM in linarith))+
    subgoal premises pp
    proof -
      have il: "i < length Ps" and go: "(4*vU \<le> 3*T \<or> 4*vW \<le> 3*T) = False"
        and hh: "(Ps ! i < N \<and> ua ! (Ps ! i) \<and> wa ! (Ps ! i)) = True" using pp by blast+
      let ?s = "Ps ! i"
      let ?tr = "rtrial T ua wa ?s ws"
      have sUW: "?s \<in> marked ua" "?s \<in> marked wa" using hh rr(13,14) by (auto simp: marked_def)
      note RS = rtrial_spec[OF P rr(15) rr(16) sUW refl refl T rr(19)]
      have tb: "ttime ?tr + 9 \<le> ttime (rcbody T ?y)"
        unfolding D[OF il] rcbody_def prod.case list.case go hh
        by (simp split: option.split rtrial.split)
      have tB: "ep ws + ttime ?tr \<le> B" using tl2 tb by linarith
      note TS = wtrial_spec[OF P rr(15) rr(16) sUW refl rr(13) refl rr(14) T rr(19) rr(7) C fit bt ml tB]
      show ?thesis
        apply (rule gwp_use_spec[OF TS])
        subgoal premises pt for xt
        proof -
          obtain res wsm' where xt: "xt = (res, wsm')" by (cases xt)
          obtain f0 hv out pts a0 b0 c1 c2 where res: "res = (f0, hv, out, pts, a0, b0, c1, c2)" by (metis prod.exhaust)
          have rt: "fst (tval ?tr) = wtab res" "wsr RK.K wsm' (snd (tval ?tr))" using pt unfolding xt by simp_all
          have cut: "fst (tval ?tr) = Some (RTCut out (map hrec pts) a0 b0 c1 c2)" if "f0 \<and> \<not> hv"
            using rt(1) that unfolding res wtab_def by simp
          have am: "min a0 (length pts) < max_snat LENGTH('l)" if "f0 \<and> \<not> hv"
          proof -
            have g: "rgood P (RTCut out (map hrec pts) a0 b0 c1 c2)" using RS(5) cut[OF that] by simp
            let ?S = "set (map snd (map hrec pts))"
            have d: "distinct (map snd (map hrec pts))" "?S \<subseteq> P" using g unfolding rgood_def rtrial.case
              by (simp_all only: list.map_comp image_comp set_map)
            have "length pts = card ?S" using distinct_card[OF d(1)] by simp
            also have "\<dots> \<le> G.vol ?S" by (rule G.card_le_vol) (use d(2) P in blast)
            also have "\<dots> \<le> G.vol P" by (rule G.vol_mono[OF d(2) P])
            finally show ?thesis using T T4 BM by linarith
          qed
          have ep2: "ep (snd (tval ?tr)) \<le> ep ws + ttime ?tr" by (rule rtrial_ep)
          have ncl: "nc < length cuts" "nc + 1 < max_snat LENGTH('l)" "cuts ! nc = None"
          proof -
            show "nc < length cuts" using rr(9) il unfolding rr(2) by simp
            then show "nc + 1 < max_snat LENGTH('l)" using rr(10) BM by linarith
            show "cuts ! nc = None" by (rule cuts_ok_add(1)[OF rr(8) \<open>nc < length cuts\<close>])
          qed
          have cok: "cuts_ok (nc + 1) (cuts[nc := Some (out, pts, a0, b0, c1, c2)])
              (RTCut out (map hrec pts) a0 b0 c1 c2 # zs)"
            using cuts_ok_add(2)[OF rr(8) ncl(1), of "(out, pts, a0, b0, c1, c2)"] by (simp add: cutab_def)
          have dl: "nc + 1 + length (drop (Suc i) Ps) \<le> length cuts" using rr(9) il unfolding rr(2) by simp
          show ?thesis unfolding xt res prod.case
            apply (refine_vcg \<open>-\<close>)
            subgoal premises pc
            proof -
              have c: "f0 \<and> \<not> hv" and ou: out using pc by simp_all
              let ?u = "unmark ua vU a0 (map hrec pts)"
              note US = wunmark_spec[OF refl ml rr(13) am[OF c]]
              note UM = unmark_spec[OF rr(13) rr(17), of a0 "map hrec pts"]
              have VC: "tval (rcbody T ?y) = (drop (Suc i) Ps, fst (tval ?u), wa, snd (tval ?u), vW, snd (tval ?tr),
                  RTCut out (map hrec pts) a0 b0 c1 c2 # zs, None)"
                "ttime (rcbody T ?y) = 10 + ttime ?tr + ttime ?u"
                unfolding D[OF il] rcbody_def prod.case list.case go hh using cut[OF c] ou by simp_all
              have hn: "blk_cut + ((ttime ?tr + 1) *m Kt + ttime ?u *m Ku) \<le> ttime (rcbody T ?y) *m Kcl"
              proof -
                have "blk_cut + ((ttime ?tr + 1) *m Kt + ttime ?u *m Ku)
                    \<le> 1 *m Kcl + ((ttime ?tr + 1) *m Kcl + ttime ?u *m Kcl)"
                  by (intro acost_add_mono_nat le_nK[OF Kcl_parts(2)] costmult_mono_right Kcl_parts) simp
                also have "\<dots> = (1 + (ttime ?tr + 1) + ttime ?u) *m Kcl" by (simp only: costmult_add_left add.assoc)
                also have "\<dots> \<le> ttime (rcbody T ?y) *m Kcl" by (rule costmult_mono_left) (simp add: VC(2))
                finally show ?thesis .
              qed
              show ?thesis
                apply (rule gwp_use_spec[OF US])
                subgoal premises pu for xu
                proof -
                  obtain ua2 vU2 where xu: "xu = (ua2, vU2)" by (cases xu)
                  have u2: "ua2 = fst (tval ?u)" "vU2 = snd (tval ?u)" using pu unfolding xu by (simp_all add: prod_eq_iff)
                  have crC: "crel P T Ps B (i + 1, ua2, wa, vU2, vW, wsm', cuts[nc := Some (out, pts, a0, b0, c1, c2)],
                      nc + 1, 0, sc) (tval (rcbody T ?y))"
                  proof -
                    have tC: "ep (snd (tval ?tr)) + ttime (rcloop T (tval (rcbody T ?y))) \<le> B"
                      using ep2 tl2 VC(2) by linarith
                    show ?thesis unfolding VC(1) crel_def prod.case u2
                      using il rt(2) cok dl rr(10,14,15,16,18) RS(2) UM tC[unfolded VC(1)] by (auto simp: fkab_def)
                  qed
                  show ?thesis unfolding xu prod.case
                    apply (refine_vcg \<open>-\<close>)
                    apply ((((elim Pair_inject)+)?, hypsubst?, rule emb_leI, (rule crC; fail),
                        rule order_trans[OF _ lift_acost_mono[OF hn]],
                        unfold blk_cut_def lift_acost_propagate lift_acost_cost, sc_solve,
                        (simp add: sym_cost_simps lift_acost_zero)?) | (rule ncl(2)) | (intro conjI ncl(1) ncl(3)))+
                    done
                qed
                done
            qed
            subgoal premises pc
            proof -
              have c: "f0 \<and> \<not> hv" and ou: "\<not> out" using pc by simp_all
              let ?u = "unmark wa vW a0 (map hrec pts)"
              note US = wunmark_spec[OF refl ml rr(14) am[OF c]]
              note UM = unmark_spec[OF rr(14) rr(18), of a0 "map hrec pts"]
              have VC: "tval (rcbody T ?y) = (drop (Suc i) Ps, ua, fst (tval ?u), vU, snd (tval ?u), snd (tval ?tr),
                  RTCut out (map hrec pts) a0 b0 c1 c2 # zs, None)"
                "ttime (rcbody T ?y) = 10 + ttime ?tr + ttime ?u"
                unfolding D[OF il] rcbody_def prod.case list.case go hh using cut[OF c] ou by simp_all
              have hn: "blk_cut + ((ttime ?tr + 1) *m Kt + ttime ?u *m Ku) \<le> ttime (rcbody T ?y) *m Kcl"
              proof -
                have "blk_cut + ((ttime ?tr + 1) *m Kt + ttime ?u *m Ku)
                    \<le> 1 *m Kcl + ((ttime ?tr + 1) *m Kcl + ttime ?u *m Kcl)"
                  by (intro acost_add_mono_nat le_nK[OF Kcl_parts(2)] costmult_mono_right Kcl_parts) simp
                also have "\<dots> = (1 + (ttime ?tr + 1) + ttime ?u) *m Kcl" by (simp only: costmult_add_left add.assoc)
                also have "\<dots> \<le> ttime (rcbody T ?y) *m Kcl" by (rule costmult_mono_left) (simp add: VC(2))
                finally show ?thesis .
              qed
              show ?thesis
                apply (rule gwp_use_spec[OF US])
                subgoal premises pu for xu
                proof -
                  obtain wa2 vW2 where xu: "xu = (wa2, vW2)" by (cases xu)
                  have u2: "wa2 = fst (tval ?u)" "vW2 = snd (tval ?u)" using pu unfolding xu by (simp_all add: prod_eq_iff)
                  have crC: "crel P T Ps B (i + 1, ua, wa2, vU, vW2, wsm', cuts[nc := Some (out, pts, a0, b0, c1, c2)],
                      nc + 1, 0, sc) (tval (rcbody T ?y))"
                  proof -
                    have tC: "ep (snd (tval ?tr)) + ttime (rcloop T (tval (rcbody T ?y))) \<le> B"
                      using ep2 tl2 VC(2) by linarith
                    show ?thesis unfolding VC(1) crel_def prod.case u2
                      using il rt(2) cok dl rr(10,13,15,16,17) RS(2) UM tC[unfolded VC(1)] by (auto simp: fkab_def)
                  qed
                  show ?thesis unfolding xu prod.case
                    apply (refine_vcg \<open>-\<close>)
                    apply ((((elim Pair_inject)+)?, hypsubst?, rule emb_leI, (rule crC; fail),
                        rule order_trans[OF _ lift_acost_mono[OF hn]],
                        unfold blk_cut_def lift_acost_propagate lift_acost_cost, sc_solve,
                        (simp add: sym_cost_simps lift_acost_zero)?) | (rule ncl(2)) | (intro conjI ncl(1) ncl(3)))+
                    done
                qed
                done
            qed
            subgoal premises pc
            proof -
              have c: "\<not> (f0 \<and> \<not> hv)" using pc by simp
              have nh: "fst (tval ?tr) = None \<or> fst (tval ?tr) = Some RTHeavy"
                using rt(1) c unfolding res wtab_def by auto
              have VH: "tval (rcbody T ?y) = (drop (Suc i) Ps, ua, wa, vU, vW, snd (tval ?tr), zs, Some (Some (RCenter ?s)))"
                "ttime (rcbody T ?y) = 9 + ttime ?tr"
                using nh unfolding D[OF il] rcbody_def prod.case list.case go hh by auto
              have hn: "blk_hv + (ttime ?tr + 1) *m Kt \<le> ttime (rcbody T ?y) *m Kcl"
              proof -
                have "blk_hv + (ttime ?tr + 1) *m Kt \<le> 1 *m Kcl + (ttime ?tr + 1) *m Kcl"
                  by (intro acost_add_mono_nat le_nK[OF Kcl_parts(3)] costmult_mono_right Kcl_parts) simp
                also have "\<dots> = (1 + (ttime ?tr + 1)) *m Kcl" by (simp only: costmult_add_left)
                also have "\<dots> \<le> ttime (rcbody T ?y) *m Kcl" by (rule costmult_mono_left) (simp add: VH(2))
                finally show ?thesis .
              qed
              have crH: "crel P T Ps B (i + 1, ua, wa, vU, vW, wsm', cuts, nc, 2, ?s) (tval (rcbody T ?y))"
              proof -
                have tC: "ep (snd (tval ?tr)) + ttime (rcloop T (tval (rcbody T ?y))) \<le> B"
                  using ep2 tl2 VH(2) by linarith
                show ?thesis unfolding VH(1) crel_def prod.case
                  using il rt(2) rr RS(2) tC[unfolded VH(1)] by (auto simp: fkab_def)
              qed
              show ?thesis
                apply (rule emb_leI)
                subgoal by (rule crH)
                apply (rule order_trans[OF _ lift_acost_mono[OF hn]])
                unfolding blk_hv_def lift_acost_propagate lift_acost_cost
                apply sc_solve
                by (simp add: sym_cost_simps lift_acost_zero)
            qed
            done
        qed
        done
    qed
    apply ((rule emb_leI, ((rule cr[OF V1], auto simp: fkab_def rr(1); fail) | (rule cr[OF V2], auto simp: fkab_def; fail)
          | (rule cr[OF V3], auto simp: fkab_def; fail)),
        rule order_trans[OF _ lift_acost_mono[OF hc]], unfold blk_cb_def lift_acost_propagate lift_acost_cost, sc_solve,
        (simp add: sym_cost_simps lift_acost_zero)?)
      | (simp add: AS rr(13,14); fail) | (use PB BM in linarith))+
    done
qed


lemma wcloop_simr:
  assumes P: "P \<subseteq> V" and T: "T = G.vol P" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N" and n: "n = N" and np: "np = length Ps" and PB: "length Ps \<le> B"
    and R0: "crel P T Ps B x0 y0"
  shows "simr (crel P T Ps B) Kcl (rcloop T y0)
    (wcloop TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T n Ps np x0)"
  unfolding wcloop_def
proof (rule twhile_simrel[where Rel = "crel P T Ps B", OF rcloop_run R0])
  show "wccond x \<le> SPECT [rccond y \<mapsto> lift_acost (cost ''icmp_eq'' 1)]" if "crel P T Ps B x y" for x y
  proof -
    obtain cs ua wa vU vW ws zs fin where y: "y = (cs, ua, wa, vU, vW, ws, zs, fin)" by (metis prod.exhaust)
    obtain i ua' wa' vU' vW' wsm cuts nc fk sc where x: "x = (i, ua', wa', vU', vW', wsm, cuts, nc, fk, sc)"
      by (metis prod.exhaust)
    have e: "fin = fkab fk sc" using that unfolding crel_def x y prod.case by blast
    have c: "(fk = 0) = rccond y" unfolding y rccond_def prod.case e fkab_def by simp
    show ?thesis unfolding x c[symmetric] wccond_def SPECc2_def prod.case
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)
  qed
  show "simr (crel P T Ps B) Kcl (rcbody T y)
    (wcbody TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T n Ps np x)"
    if "crel P T Ps B x y" "rccond y" for x y
    by (rule wcbody_simr[OF P T C fit bt ml n np PB that])
  show "cost ''icmp_eq'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> 1 *m Kcl"
    using le_nK[OF Kcl_parts(6), of 1] by (simp add: blk_cc_def)
qed

end


subsection \<open>Compacting the kept cuts\<close>

text \<open>After the loop the cuts of the final side move to the front of the array, in the order they were
  found; the others are freed. The machine pays one constant per cut, which the counted loop's two
  steps per cut cover.\<close>

definition kkeep :: "bool \<Rightarrow> bool \<Rightarrow> wcut \<Rightarrow> bool" where
  "kkeep kp sd c \<longleftrightarrow> kp \<and> (if fst c then sd else \<not> sd)"

definition kpure :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<times> wcut option list \<Rightarrow> nat \<times> wcut option list" where
  "kpure kp sd j x = (case x of (k, cs) \<Rightarrow>
     if kkeep kp sd (the (cs ! j)) then (k + 1, cs[j := None, k := cs ! j]) else (k, cs[j := None]))"

definition kst :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<times> wcut option list \<Rightarrow> (nat \<times> wcut option list) tick" where
  "kst kp sd j x = step 1 (kpure kp sd j x)"

abbreviation kept :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> wcut option list \<Rightarrow> wcut list" where
  "kept kp sd j cs0 \<equiv> filter (kkeep kp sd) (map the (take j cs0))"

lemma kfold:
  assumes "j \<le> length cs0" "\<forall>q<j. cs0 ! q \<noteq> None"
  shows "fold (kpure kp sd) [0..<j] (0, cs0) = (length (kept kp sd j cs0),
    map Some (kept kp sd j cs0) @ replicate (j - length (kept kp sd j cs0)) None @ drop j cs0)"
  using assms
proof (induction j)
  case 0 then show ?case by simp
next
  case (Suc j)
  let ?K = "kept kp sd j cs0"
  let ?k = "length ?K"
  have j: "j < length cs0" using Suc.prems(1) by simp
  obtain c where c: "cs0 ! j = Some c" using Suc.prems(2) by auto
  have IH: "fold (kpure kp sd) [0..<j] (0, cs0) = (?k, map Some ?K @ replicate (j - ?k) None @ drop j cs0)"
    using Suc by simp
  have kj: "?k \<le> j" using length_filter_le[of "kkeep kp sd" "map the (take j cs0)"] j by simp
  have d: "drop j cs0 = Some c # drop (Suc j) cs0" using j c by (simp add: Cons_nth_drop_Suc[symmetric])
  have tk: "take (Suc j) cs0 = take j cs0 @ [Some c]" using j c by (simp add: take_Suc_conv_app_nth)
  have sj: "Suc j - ?k = Suc (j - ?k)" using kj by simp
  let ?L = "map Some ?K @ replicate (j - ?k) None @ drop j cs0"
  have at: "?L ! j = Some c" using kj unfolding d by (simp add: nth_append)
  have up: "?L[j := None] = map Some ?K @ replicate (Suc j - ?k) None @ drop (Suc j) cs0"
    using kj unfolding d sj by (simp add: list_update_append replicate_app_Cons_same)
  have st: "fold (kpure kp sd) [0..<Suc j] (0, cs0) = kpure kp sd j (?k, ?L)" using IH by simp
  show ?case
  proof (cases "kkeep kp sd c")
    case True
    have u2: "(map Some ?K @ replicate (Suc j - ?k) None @ drop (Suc j) cs0)[?k := Some c]
        = map Some (?K @ [c]) @ replicate (Suc j - Suc ?k) None @ drop (Suc j) cs0"
      unfolding sj by (simp add: list_update_append)
    have "kpure kp sd j (?k, ?L) = (?k + 1, (map Some ?K @ replicate (Suc j - ?k) None @ drop (Suc j) cs0)[?k := Some c])"
      using True unfolding kpure_def prod.case at option.sel up by simp
    then show ?thesis unfolding st u2 using True tk by simp
  next
    case False
    have "kpure kp sd j (?k, ?L) = (?k, map Some ?K @ replicate (Suc j - ?k) None @ drop (Suc j) cs0)"
      using False unfolding kpure_def prod.case at option.sel up by simp
    then show ?thesis unfolding st using False tk by simp
  qed
qed

definition blk_kb :: "(char list, nat) acost" where
  "blk_kb = cost ''load'' 1 + cost ''ofs_ptr'' 2 + cost ''if'' 2 + cost ''add'' 2 + cost ''and'' 1 + cost ''store'' 1"

lemma wfR2_blk_kb: "wfR2 blk_kb" unfolding blk_kb_def by simp

lemma wkbody_spec:
  assumes j: "j < length cs" "cs ! j \<noteq> None" and k: "k \<le> j" "k < j \<Longrightarrow> cs ! k = None"
    and jm: "j + 1 < max_snat LENGTH('l::len2)"
  shows "wkbody TYPE('l) kp sd j (k, cs) \<le> SPECT (emb (\<lambda>x. x = kpure kp sd j (k, cs)) (lift_acost blk_kb))"
proof -
  obtain ou p a0 b0 c1 c2 where c: "cs ! j = Some (ou, p, a0, b0, c1, c2)" using j(2) by (metis not_None_eq prod.exhaust)
  have kn: "cs[j := None] ! k = None" using k j(1) by (cases "k = j") auto
  have kl: "k < length cs" using k(1) j(1) by linarith
  show ?thesis unfolding wkbody_def prod.case mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def
      SPECc1_def SPECc2_def wforget_def c option.sel
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply ((rule emb_leI, (auto simp: kpure_def kkeep_def c; fail),
        (unfold blk_kb_def lift_acost_propagate lift_acost_cost)?, sc_solve, (simp add: sym_cost_simps lift_acost_zero)?)
      | ((((elim Pair_inject)+)?, (hypsubst+)?, simp add: j c kn kl del: nth_list_update nth_list_update_neq); fail)
      | (use jm k j in linarith))+
    done
qed


lemma wkeep_spec:
  assumes nc: "nc \<le> length cs0" and some: "\<forall>q<nc. cs0 ! q \<noteq> None" and lm: "length cs0 < max_snat LENGTH('l::len2)"
  shows "wkeep TYPE('l) kp sd nc cs0 \<le> SPECT (emb (\<lambda>x. x = fold (kpure kp sd) [0..<nc] (0, cs0))
    (lift_acost (nc *m (blk_kb + for_it_cost) + for_exit_cost)))"
proof -
  let ?f = "kst kp sd"
  let ?R = "\<lambda>j t s. t = s"
  have fs: "fstate ?f [0..<nc] (0, cs0) q = fold (kpure kp sd) [0..<q] (0, cs0)" if "q \<le> nc" for q
    using that by (simp add: fstate_def kst_def take_upt min_def)
  have tv: "tval (tfold0 ?f [0..<nc] (0, cs0)) = fold (kpure kp sd) [0..<nc] (0, cs0)"
    by (simp add: tfold0_val kst_def)
  have tt: "ttime (tfold0 ?f [0..<nc] (0, cs0)) = nc" by (simp add: tfold0_time kst_def sum_list_triv)
  have W: "wfor TYPE('l) 0 nc (\<lambda>j x. wkbody TYPE('l) kp sd j x) (0, cs0)
      \<le> SPECT (emb (\<lambda>t. ?R (nc - 0) t (tval (tfold0 ?f [0..<nc] (0, cs0))))
        (lift_acost (ttime (tfold0 ?f [0..<nc] (0, cs0)) *m (blk_kb + for_it_cost) + for_exit_cost)))"
  proof (rule wfor_tfold0[where R = ?R])
    show "0 \<le> nc" by simp
    show "nc < max_snat LENGTH('l)" using nc lm by linarith
    show "?R 0 (0, cs0) (0, cs0)" by simp
    show "wfR2 blk_kb" by (rule wfR2_blk_kb)
    show "blk_kb + for_it_cost \<le> blk_kb + for_it_cost" by (rule acost_le_refl)
  next
    fix q assume "q < nc - 0"
    show "0 < ttime (?f (0 + q) (fstate ?f [0..<nc] (0, cs0) q))" by (simp add: kst_def)
  next
    fix q t assume q: "q < nc - 0" and R: "?R q t (fstate ?f [0..<nc] (0, cs0) q)"
    let ?K = "kept kp sd q cs0"
    let ?k = "length ?K"
    let ?L = "map Some ?K @ replicate (q - ?k) None @ drop q cs0"
    have some': "\<forall>p<q. cs0 ! p \<noteq> None" using some q by simp
    have st: "fstate ?f [0..<nc] (0, cs0) q = (?k, ?L)"
      using fs[of q] kfold[of q cs0 kp sd] q nc some' by simp
    have kq: "?k \<le> q" using length_filter_le[of "kkeep kp sd" "map the (take q cs0)"] q nc by simp
    have ql: "q < length cs0" using q nc by simp
    have L: "q < length ?L" "?L ! q \<noteq> None" "?k < q \<Longrightarrow> ?L ! ?k = None" "q + 1 < max_snat LENGTH('l)"
    proof -
      show "q < length ?L" using kq ql by simp
      show "?L ! q \<noteq> None" using kq ql some q by (simp add: nth_append)
      show "?k < q \<Longrightarrow> ?L ! ?k = None" by (simp add: nth_append)
      show "q + 1 < max_snat LENGTH('l)" using ql lm by linarith
    qed
    note S = wkbody_spec[OF L(1) L(2) kq L(3) L(4), of kp sd]
    have one: "1 *m blk_kb = blk_kb" by (cases blk_kb) (simp add: costmult_def)
    show "simr (?R (Suc q)) blk_kb (?f (0 + q) (fstate ?f [0..<nc] (0, cs0) q)) (wkbody TYPE('l) kp sd (0 + q) t)"
      unfolding simr_def R st add_0 kst_def using S by (simp add: one)
  qed
  show ?thesis unfolding wkeep_def using W unfolding tv tt by simp
qed


subsection \<open>The collection within a constant times its counted steps\<close>

definition con :: "bool \<Rightarrow> rtrial \<Rightarrow> bool" where
  "con sd z = (case z of RTCut out ps a b c1 c2 \<Rightarrow> out = sd | RTHeavy \<Rightarrow> False)"

lemma fold_rj_center: "fold rj zs (RCenter s) = RCenter s"
proof (induction zs)
  case (Cons z zs) then show ?case by (cases z) simp_all
qed simp

lemma fold_rj_side: "fold rj zs (RSide sd xs) = RSide sd (filter (con sd) (rev zs) @ xs)"
proof (induction zs arbitrary: xs)
  case (Cons z zs) then show ?case by (cases z) (simp_all add: con_def)
qed simp

lemma con_cutab: "con sd (cutab c) = (fst c = sd)" by (cases c) (simp add: cutab_def con_def)

definition rcab :: "nat \<Rightarrow> nat \<Rightarrow> wcut option list \<Rightarrow> nat \<Rightarrow> rcover option" where
  "rcab fk sc cs k = (if fk = 2 then Some (RCenter sc)
     else if fk = 3 then Some (RSide True (map (cutab \<circ> the) (take k cs)))
     else if fk = 4 then Some (RSide False (map (cutab \<circ> the) (take k cs))) else None)"

lemma rcab_fold:
  assumes fk: "fkab fk sc = Some base" "fk \<le> 4" and nc: "nc \<le> length cs1"
  shows "map_option (fold rj (rev (map (cutab \<circ> the) (take nc cs1)))) base
    = rcab fk sc (map Some (kept (3 \<le> fk) (fk = 3) nc cs1) @ rest) (length (kept (3 \<le> fk) (fk = 3) nc cs1))"
proof -
  have f: "fk \<in> {1, 2, 3, 4}" using fk unfolding fkab_def by (auto split: if_splits)
  have side: "filter (con sd) (map (cutab \<circ> the) (take nc cs1)) = map cutab (filter (kkeep True sd) (map the (take nc cs1)))"
    for sd by (simp add: filter_map o_def con_cutab kkeep_def) (metis (full_types))
  show ?thesis using f fk(1) unfolding fkab_def rcab_def
    by (auto simp: fold_rj_center fold_rj_side side kkeep_def)
qed


definition Kw :: "(char list, nat) acost" where
  "Kw = Kcl + ((blk_kb + for_it_cost) + (cost ''icmp_sle'' 1 + cost ''icmp_eq'' 1 + for_exit_cost))"

lemma Kw_parts: "Kcl \<le> Kw" "blk_kb + for_it_cost \<le> Kw" "cost ''icmp_sle'' 1 + cost ''icmp_eq'' 1 + for_exit_cost \<le> Kw"
  unfolding Kw_def by (rule acost_le_add_nat acost_le_refl acost_le_add_left acost_le_add_left_trans
    acost_le_add_right_trans)+

lemma fit_B: "(B + 8) * (B + 8) * (B + 8) < (M :: nat) \<Longrightarrow> B + 8 < M"
proof -
  assume f: "(B + 8) * (B + 8) * (B + 8) < M"
  have "(B + 8) * 1 * 1 \<le> (B + 8) * (B + 8) * (B + 8)" by (intro mult_le_mono) simp_all
  then have "B + 8 \<le> (B + 8) * (B + 8) * (B + 8)" by simp
  then show ?thesis using f by linarith
qed

context band_ram
begin

theorem wcollect_spec_count:
  assumes P: "P \<subseteq> V" and U: "marked ua \<subseteq> P" "marked wa \<subseteq> P" and ua: "length ua = N" and wa: "length wa = N"
    and vU: "vU = G.vol (marked ua)" and vW: "vW = G.vol (marked wa)" and ws: "ws_ok ws" and R0: "wsr RK.K wsm ws"
    and T: "T = G.vol P" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N" and n: "n = N" and np: "np = length Ps"
    and cuts: "length Ps \<le> length cuts0" "length cuts0 \<le> B" "\<forall>q<length cuts0. cuts0 ! q = None"
    and tB: "ep ws + ttime (rcollect T Ps ua wa vU vW ws) + length Ps + 2 \<le> B"
  shows "wcollect TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T n Ps np
      (ua, wa, vU, vW, wsm, cuts0) \<le> SPECT (emb (\<lambda>(fk, sc, cs, k, ua', wa', wsm').
        tval (rcollect T Ps ua wa vU vW ws) = (rcab fk sc cs k, ua', wa', snd (snd (snd (tval (rcollect T Ps ua wa vU vW ws)))))
        \<and> wsr RK.K wsm' (snd (snd (snd (tval (rcollect T Ps ua wa vU vW ws)))))
        \<and> k \<le> length Ps \<and> k \<le> length cs \<and> length cs \<le> B \<and> (\<forall>q<k. cs ! q \<noteq> None) \<and> (\<forall>q. k \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None))
      (lift_acost ((ttime (rcollect T Ps ua wa vU vW ws) + 2 * length Ps + 3) *m Kw)))"
proof -
  let ?rc = "rcollect T Ps ua wa vU vW ws"
  let ?y0 = "(Ps, ua, wa, vU, vW, ws, [], None) :: rcs"
  let ?x0 = "(0, ua, wa, vU, vW, wsm, cuts0, 0, 0, 0) :: wcs"
  have PB: "length Ps \<le> B" using cuts by linarith
  have BM: "B + 8 < max_snat LENGTH('l)" by (rule fit_B[OF fit(1)])
  note RC = rcloop_rcollect[where T = T and cs = Ps and ua = ua and wa = wa and vU = vU and vW = vW and ws = ws and zs = "[]"]
  obtain cs' ua' wa' vU' vW' ws' zs' fin' where lv: "tval (rcloop T ?y0) = (cs', ua', wa', vU', vW', ws', zs', fin')"
    by (metis prod.exhaust)
  obtain new base where nb: "zs' = new @ []" "fin' = Some base" "length new \<le> length Ps"
    "tval ?rc = (map_option (fold rj new) base, ua', wa', ws')" "ttime (rcloop T ?y0) \<le> ttime ?rc + length Ps + 2"
    using RC unfolding lv prod.case by blast
  have I0: "crel P T Ps B ?x0 ?y0" unfolding crel_def prod.case cuts_ok_def
    using cuts PB U ua wa vU vW ws R0 nb(5) tB by (auto simp: fkab_def)
  have L: "wcloop TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T n Ps np ?x0
      \<le> SPECT (emb (\<lambda>x. crel P T Ps B x (tval (rcloop T ?y0))) (lift_acost (ttime (rcloop T ?y0) *m Kcl)))"
    using wcloop_simr[OF P T C fit bt ml n np PB I0] unfolding simr_def .
  show ?thesis unfolding wcollect_def prod.case SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF L])
    subgoal premises pl for xl
    proof -
      obtain i ua1 wa1 vU1 vW1 wsm1 cuts1 nc fk sc where xl: "xl = (i, ua1, wa1, vU1, vW1, wsm1, cuts1, nc, fk, sc)"
        by (metis prod.exhaust)
      have cr: "crel P T Ps B xl (cs', ua', wa', vU', vW', ws', zs', fin')" using pl lv by simp
      have rr: "ua1 = ua'" "wa1 = wa'" "wsr RK.K wsm1 ws'" "cuts_ok nc cuts1 new" "length cuts1 \<le> B"
        "fin' = fkab fk sc" "fk \<le> 4"
        using cr nb(1) unfolding crel_def xl prod.case by auto
      have co: "nc \<le> length cuts1" "\<forall>q<nc. cuts1 ! q \<noteq> None" "\<forall>q<length cuts1. nc \<le> q \<longrightarrow> cuts1 ! q = None"
        "new = rev (map (cutab \<circ> the) (take nc cuts1))"
        using rr(4) unfolding cuts_ok_def by auto
      have ncl: "nc \<le> length Ps" using co(1,4) nb(3) by simp
      have lm: "length cuts1 < max_snat LENGTH('l)" using rr(5) BM by linarith
      have fb: "fkab fk sc = Some base" using rr(6) nb(2) by simp
      let ?kp = "3 \<le> fk"
      let ?sd = "fk = 3"
      let ?K = "kept ?kp ?sd nc cuts1"
      let ?cs = "map Some ?K @ replicate (nc - length ?K) None @ drop nc cuts1"
      have kf: "fold (kpure ?kp ?sd) [0..<nc] (0, cuts1) = (length ?K, ?cs)" by (rule kfold[OF co(1,2)])
      note KS = wkeep_spec[OF co(1,2) lm, of ?kp ?sd]
      have val: "tval ?rc = (rcab fk sc ?cs (length ?K), ua1, wa1, ws')"
        using rcab_fold[OF fb rr(7) co(1), where rest = "replicate (nc - length ?K) None @ drop nc cuts1"]
        unfolding nb(4) co(4) rr(1,2) by simp
      have kl: "length ?K \<le> nc" using length_filter_le[of "kkeep ?kp ?sd" "map the (take nc cuts1)"] co(1) by simp
      have lay: "length ?K \<le> length ?cs" "length ?cs \<le> B" "\<forall>q<length ?K. ?cs ! q \<noteq> None"
        "\<forall>q. length ?K \<le> q \<longrightarrow> q < length ?cs \<longrightarrow> ?cs ! q = None"
      proof -
        show "length ?K \<le> length ?cs" by simp
        show "length ?cs \<le> B" using kl co(1) rr(5) by simp
        show "\<forall>q<length ?K. ?cs ! q \<noteq> None" by (simp add: nth_append)
        show "\<forall>q. length ?K \<le> q \<longrightarrow> q < length ?cs \<longrightarrow> ?cs ! q = None"
          using kl co(1,3) by (auto simp: nth_append)
      qed
      have hn: "ttime (rcloop T ?y0) *m Kcl + (cost ''icmp_sle'' 1 + cost ''icmp_eq'' 1)
          + (nc *m (blk_kb + for_it_cost) + for_exit_cost) \<le> (ttime ?rc + 2 * length Ps + 3) *m Kw"
      proof -
        have e: "ttime (rcloop T ?y0) *m Kcl + (cost ''icmp_sle'' 1 + cost ''icmp_eq'' 1)
            + (nc *m (blk_kb + for_it_cost) + for_exit_cost)
          = ttime (rcloop T ?y0) *m Kcl + ((cost ''icmp_sle'' 1 + cost ''icmp_eq'' 1 + for_exit_cost)
            + nc *m (blk_kb + for_it_cost))" by (simp only: add_ac)
        have "\<dots> \<le> (ttime ?rc + length Ps + 2) *m Kw + (1 *m Kw + nc *m Kw)"
          by (intro acost_add_mono_nat acost_le_trans_nat[OF costmult_mono_left[OF nb(5)] costmult_mono_right[OF Kw_parts(1)]]
              le_nK[OF Kw_parts(3)] costmult_mono_right[OF Kw_parts(2)]) simp
        also have "\<dots> = (ttime ?rc + length Ps + 2 + 1 + nc) *m Kw" by (simp only: costmult_add_left add.assoc)
        also have "\<dots> \<le> (ttime ?rc + 2 * length Ps + 3) *m Kw" by (rule costmult_mono_left) (use ncl in simp)
        finally show ?thesis unfolding e .
      qed
      show ?thesis unfolding xl prod.case
        apply (refine_vcg \<open>-\<close>)
        apply (rule gwp_use_spec[OF KS])
        subgoal premises pk for xk
        proof -
          have xk: "xk = (length ?K, ?cs)" using pk kf by simp
          show ?thesis unfolding xk prod.case
            apply (refine_vcg \<open>-\<close>)
            apply (rule emb_leI)
            subgoal unfolding prod.case val snd_conv using lay rr(3) le_trans[OF kl ncl] by (intro conjI refl) blast+
            apply (rule order_trans[OF _ lift_acost_mono[OF hn]])
            unfolding lift_acost_propagate lift_acost_cost
            by (simp add: one_enat_def add.assoc)
        qed
        using BM by linarith
    qed
    done
qed

corollary wcollect_spec:
  assumes P: "P \<subseteq> V" and U: "marked ua \<subseteq> P" "marked wa \<subseteq> P" and ua: "length ua = N" and wa: "length wa = N"
    and vU: "vU = G.vol (marked ua)" and vW: "vW = G.vol (marked wa)" and ws: "ws_ok ws" and R0: "wsr RK.K wsm ws"
    and T: "T = G.vol P" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N" and n: "n = N" and np: "np = length Ps"
    and cuts: "length Ps \<le> length cuts0" "length cuts0 \<le> B" "\<forall>q<length cuts0. cuts0 ! q = None"
    and tB: "ep ws + ttime (rcollect T Ps ua wa vU vW ws) + length Ps + 2 \<le> B"
  shows "wcollect TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T n Ps np
      (ua, wa, vU, vW, wsm, cuts0) \<le> SPECT (emb (\<lambda>(fk, sc, cs, k, ua', wa', wsm').
        tval (rcollect T Ps ua wa vU vW ws) = (rcab fk sc cs k, ua', wa', snd (snd (snd (tval (rcollect T Ps ua wa vU vW ws)))))
        \<and> wsr RK.K wsm' (snd (snd (snd (tval (rcollect T Ps ua wa vU vW ws)))))
        \<and> k \<le> length cs \<and> length cs \<le> B \<and> (\<forall>q<k. cs ! q \<noteq> None) \<and> (\<forall>q. k \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None))
      (lift_acost ((ttime (rcollect T Ps ua wa vU vW ws) + 2 * length Ps + 3) *m Kw)))"
  by (rule order_trans[OF wcollect_spec_count[OF P U ua wa vU vW ws R0 T C fit bt ml n np cuts tB]])
    (auto simp: le_fun_def emb'_def split_beta)

corollary wcollect_bound:
  assumes P: "P \<subseteq> V" and U: "marked ua \<subseteq> P" "marked wa \<subseteq> P" and ua: "length ua = N" and wa: "length wa = N"
    and vU: "vU = G.vol (marked ua)" and vW: "vW = G.vol (marked wa)" and ws: "ws_ok ws" and R0: "wsr RK.K wsm ws"
    and T: "T = G.vol P" and C: "bconst B"
    and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)" "2 ^ r < max_snat LENGTH('l)"
    and bt: "Tm < length btab" and ml: "length mass = N" and n: "n = N" and np: "np = length Ps"
    and cuts: "length Ps \<le> length cuts0" "length cuts0 \<le> B" "\<forall>q<length cuts0. cuts0 ! q = None"
    and tB: "ep ws + ttime (rcollect T Ps ua wa vU vW ws) + length Ps + 2 \<le> B"
  shows "wcollect TYPE('l) r ltb (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass btab L b D T n Ps np
      (ua, wa, vU, vW, wsm, cuts0) \<le> SPECT (emb (\<lambda>(fk, sc, cs, k, ua', wa', wsm').
        tval (rcollect T Ps ua wa vU vW ws) = (rcab fk sc cs k, ua', wa', snd (snd (snd (tval (rcollect T Ps ua wa vU vW ws)))))
        \<and> wsr RK.K wsm' (snd (snd (snd (tval (rcollect T Ps ua wa vU vW ws)))))
        \<and> k \<le> length cs \<and> length cs \<le> B \<and> (\<forall>q<k. cs ! q \<noteq> None) \<and> (\<forall>q. k \<le> q \<longrightarrow> q < length cs \<longrightarrow> cs ! q = None))
      (lift_acost ((18 * length Ps + 7 + CC * band_allowance P Ps (marked ua) (marked wa)) *m Kw)))"
proof -
  have "ttime (rcollect T Ps ua wa vU vW ws) \<le> 16 * length Ps + 4 + CC * band_allowance P Ps (marked ua) (marked wa)"
    using rcollect_spec[OF P T U ua wa refl refl vU vW ws] unfolding collect_ok_def by blast
  then have K: "(ttime (rcollect T Ps ua wa vU vW ws) + 2 * length Ps + 3) *m Kw
      \<le> (18 * length Ps + 7 + CC * band_allowance P Ps (marked ua) (marked wa)) *m Kw"
    by (intro costmult_mono_left) linarith
  show ?thesis by (rule spec_weaken[OF wcollect_spec[OF P U ua wa vU vW ws R0 T C fit bt ml n np cuts tB] K])
qed

end

end
