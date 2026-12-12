section \<open>The search reader in LLVM\<close>
theory Reader_W
  imports Search_W Mikan_RAM.Reader_Mag
begin

text \<open>The reader of a search, the block and shell tests of \<open>Reader_RAM\<close>, refined to LLVM at
  every word size \<open>'l\<close>, step by step against the counted reader: the cursor over the stored
  records (\<open>wadv_simr\<close>), the block and shell passes (\<open>wbpass_simr\<close>, \<open>wspass_simr\<close>), the
  block choice (\<open>wrchoose_simr\<close>) and the whole read (\<open>wrread_simr\<close>, with the closed bound
  \<open>wrread_spec\<close>). The word-size premises are \<open>rconst B\<close>, which bounds every count and value
  the reader holds by \<open>B\<close>, and that \<open>(B + 8)^3\<close> and \<open>24 L\<close> fit the signed word. Divisions by
  a stored value and subtractions go through total helpers, so the program agrees with HOL's
  \<open>x div 0 = 0\<close> and truncated subtraction where the counted reader relies on them.\<close>

subsection \<open>Total division and subtraction\<close>

text \<open>HOL's \<open>x div 0 = 0\<close> and \<open>x - y = 0\<close> for \<open>x < y\<close>, with a test before the machine operation.\<close>

definition wdivz :: "nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wdivz x y = doN {
     z \<leftarrow> SPECc2 ''icmp_eq'' (=) y 0;
     MIf z (RETURN 0) (doN { ASSERT (y \<noteq> 0); SPECc2 ''udiv'' (div) x y }) }"

definition wsubz :: "nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wsubz x y = doN {
     z \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) y x;
     MIf z (doN { ASSERT (y \<le> x); SPECc2 ''sub'' (-) x y }) (RETURN 0) }"

sepref_register wdivz wsubz

sepref_def wdivz_impl is "uncurry wdivz"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding wdivz_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wsubz_impl is "uncurry wsubz"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding wsubz_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

subsection \<open>The cursor\<close>

definition wacond :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> (bool, ecost) nrest" where
  "wacond pts r x = (case x of (p, s) \<Rightarrow> doN {
     l \<leftarrow> mop_dlen pts;
     c \<leftarrow> SPECc2 ''icmp_slt'' (<) p l;
     MIf c (doN { (k, v) \<leftarrow> mop_dnth pts p; SPECc2 ''icmp_sle'' (\<le>) k r }) (RETURN False) })"

definition wabody :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat, ecost) nrest" where
  "wabody TY mass pts x = (case x of (p, s) \<Rightarrow> doN {
     (k, v) \<leftarrow> mop_dnth pts p;
     m \<leftarrow> mop_array_nth mass v;
     ASSERT (p + 1 < max_snat LENGTH('l) \<and> s + m < max_snat LENGTH('l));
     p \<leftarrow> SPECc2 ''add'' (+) p 1;
     s \<leftarrow> SPECc2 ''add'' (+) s m;
     RETURN (p, s) })"

definition wadv :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat, ecost) nrest" where
  "wadv TY mass pts r x = monadic_WHILEIT (\<lambda>_. True) (wacond pts r) (wabody TY mass pts) x"

sepref_register wacond "wabody TYPE('l::len2)" "wadv TYPE('l::len2)"

sepref_def wacond_impl is "uncurry2 wacond"
  :: "(bkt_assn TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn"
  unfolding wacond_def
  by sepref

sepref_def wabody_impl is "uncurry2 (PR_CONST (wabody TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wabody_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wadv_impl is "uncurry3 (PR_CONST (wadv TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l) \<times>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wadv_def
  by sepref

subsection \<open>Radii, the deficit table and the two tests\<close>

definition wrad :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wrad TY D S a = doN { ASSERT (D * a < max_snat LENGTH('l)); x \<leftarrow> SPECc2 ''mul'' (*) D a; wdivz x S }"

definition wdtab :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "wdtab btab tv x = doN { i \<leftarrow> wdivz tv x; b \<leftarrow> mop_array_nth btab i; wsubz b 1 }"

definition wbhit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "wbhit TY tv G L s s' df = doN {
     ASSERT (8 < max_snat LENGTH('l) \<and> 12 < max_snat LENGTH('l) \<and> tv + 7 < max_snat LENGTH('l)
       \<and> 12 * L < max_snat LENGTH('l) \<and> df * G < max_snat LENGTH('l) \<and> s * (df * G) < max_snat LENGTH('l));
     t7 \<leftarrow> SPECc2 ''add'' (+) tv 7;
     t8 \<leftarrow> wdivz t7 8;
     heavy \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) t8 s';
     d \<leftarrow> wsubz s' s;
     dg \<leftarrow> SPECc2 ''mul'' (*) df G;
     sdg \<leftarrow> SPECc2 ''mul'' (*) s dg;
     l12 \<leftarrow> SPECc2 ''mul'' (*) 12 L;
     rhs \<leftarrow> wdivz sdg l12;
     thin \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) d rhs;
     SPECc2 ''or'' (\<or>) heavy thin }"

definition wshit :: "'l::len2 itself \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (bool, ecost) nrest" where
  "wshit TY L s s' df = doN {
     ASSERT (24 < max_snat LENGTH('l) \<and> 24 * L < max_snat LENGTH('l) \<and> s * df < max_snat LENGTH('l));
     d \<leftarrow> wsubz s' s;
     sd \<leftarrow> SPECc2 ''mul'' (*) s df;
     l24 \<leftarrow> SPECc2 ''mul'' (*) 24 L;
     rhs \<leftarrow> wdivz sd l24;
     SPECc2 ''icmp_sle'' (\<le>) d rhs }"

sepref_register "wrad TYPE('l::len2)" wdtab "wbhit TYPE('l::len2)" "wshit TYPE('l::len2)"

sepref_def wrad_impl is "uncurry2 (PR_CONST (wrad TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding PR_CONST_def wrad_def
  by sepref

sepref_def wdtab_impl is "uncurry2 wdtab"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a snat_assn' TYPE('l)"
  unfolding wdtab_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wbhit_impl is "uncurry5 (PR_CONST (wbhit TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wbhit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wshit_impl is "uncurry3 (PR_CONST (wshit TYPE('l::len2)))"
  :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      \<rightarrow>\<^sub>a bool1_assn"
  unfolding PR_CONST_def wshit_def
  apply (annot_snat_const "TYPE('l)")
  by sepref


subsection \<open>The two passes\<close>

text \<open>A pass state is the next index, the cursor, and whether the test has hit; the counted
  pass's answer is then a function of it (\<open>bab\<close>, \<open>sab\<close>).\<close>

type_synonym wps = "nat \<times> nat \<times> nat \<times> bool"

definition wpcond :: "nat \<Rightarrow> wps \<Rightarrow> (bool, ecost) nrest" where
  "wpcond e x = (case x of (k, p, s, hit) \<Rightarrow> doN {
     nh \<leftarrow> SPECc1 ''add'' Not hit;
     c \<leftarrow> SPECc2 ''icmp_slt'' (<) k e;
     SPECc2 ''and'' (\<and>) nh c })"

definition wbbody :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wps \<Rightarrow> (wps, ecost) nrest" where
  "wbbody TY mass pts btab L tv G D S x = (case x of (k, p, s, hit) \<Rightarrow> doN {
     ASSERT (4 < max_snat LENGTH('l) \<and> k + 1 < max_snat LENGTH('l) \<and> 4 * G < max_snat LENGTH('l)
       \<and> 4 * G * (k + 1) < max_snat LENGTH('l));
     k1 \<leftarrow> SPECc2 ''add'' (+) k 1;
     g4 \<leftarrow> SPECc2 ''mul'' (*) 4 G;
     a \<leftarrow> SPECc2 ''mul'' (*) g4 k1;
     rr \<leftarrow> wrad TY D S a;
     (p', s') \<leftarrow> wadv TY mass pts rr (p, s);
     df \<leftarrow> wdtab btab tv s';
     h \<leftarrow> wbhit TY tv G L s s' df;
     MIf h (RETURN (k, p', s', True)) (RETURN (k1, p', s', False)) })"

definition wsbody :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> wps \<Rightarrow> (wps, ecost) nrest" where
  "wsbody TY mass pts btab L tv D S x = (case x of (i, p, s, hit) \<Rightarrow> doN {
     ASSERT (i + 1 < max_snat LENGTH('l));
     i1 \<leftarrow> SPECc2 ''add'' (+) i 1;
     rr \<leftarrow> wrad TY D S i1;
     (p', s') \<leftarrow> wadv TY mass pts rr (p, s);
     df \<leftarrow> wdtab btab tv s;
     h \<leftarrow> wshit TY L s s' df;
     MIf h (RETURN (i, p', s', True)) (RETURN (i1, p', s', False)) })"

definition wbpass :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> wps \<Rightarrow> (wps, ecost) nrest" where
  "wbpass TY mass pts btab L tv G n D S x = monadic_WHILEIT (\<lambda>_. True) (wpcond n) (wbbody TY mass pts btab L tv G D S) x"

definition wspass :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> wps \<Rightarrow> (wps, ecost) nrest" where
  "wspass TY mass pts btab L tv D S e x = monadic_WHILEIT (\<lambda>_. True) (wpcond e) (wsbody TY mass pts btab L tv D S) x"

abbreviation wps_assn :: "'l::len2 itself \<Rightarrow> wps \<Rightarrow> _ \<Rightarrow> assn" where
  "wps_assn TY \<equiv> snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a bool1_assn"

sepref_register wpcond "wbbody TYPE('l::len2)" "wsbody TYPE('l::len2)" "wbpass TYPE('l::len2)" "wspass TYPE('l::len2)"

sepref_def wpcond_impl is "uncurry wpcond" :: "(snat_assn' TYPE('l::len2))\<^sup>k *\<^sub>a (wps_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding wpcond_def
  by sepref

sepref_def wbbody_impl is "uncurry8 (PR_CONST (wbbody TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wps_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wps_assn TYPE('l)"
  unfolding PR_CONST_def wbbody_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wsbody_impl is "uncurry7 (PR_CONST (wsbody TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (wps_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wps_assn TYPE('l)"
  unfolding PR_CONST_def wsbody_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wbpass_impl is "uncurry9 (PR_CONST (wbpass TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wps_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wps_assn TYPE('l)"
  unfolding PR_CONST_def wbpass_def
  by sepref

sepref_def wspass_impl is "uncurry8 (PR_CONST (wspass TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (wps_assn TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wps_assn TYPE('l)"
  unfolding PR_CONST_def wspass_def
  by sepref

subsection \<open>The block choice and the answer\<close>

text \<open>A choice is \<open>(found, heavy, k, i)\<close>; an answer is \<open>(light, heavy, a, b, c1, c2)\<close>
  (\<open>cab\<close>, \<open>zab\<close>).\<close>

type_synonym wch = "bool \<times> bool \<times> nat \<times> nat"
type_synonym wrs = "bool \<times> bool \<times> nat \<times> nat \<times> nat \<times> nat"

definition wrchoose :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (wch, ecost) nrest" where
  "wrchoose TY mass pts btab L tv G n D S = doN {
     (p0, s0) \<leftarrow> wadv TY mass pts 0 (0, 0);
     (k, p, s, hit) \<leftarrow> wbpass TY mass pts btab L tv G n D S (0, p0, s0, False);
     MIf hit (doN {
       ASSERT (8 < max_snat LENGTH('l) \<and> tv + 7 < max_snat LENGTH('l));
       t7 \<leftarrow> SPECc2 ''add'' (+) tv 7;
       t8 \<leftarrow> wdivz t7 8;
       heavy \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) t8 s;
       MIf heavy (RETURN (True, True, k, 0)) (doN {
         ASSERT (4 < max_snat LENGTH('l) \<and> 3 < max_snat LENGTH('l) \<and> 4 * G < max_snat LENGTH('l)
           \<and> 4 * G * k < max_snat LENGTH('l) \<and> 4 * G * k + G < max_snat LENGTH('l) \<and> 3 * G < max_snat LENGTH('l)
           \<and> 4 * G * k + 3 * G < max_snat LENGTH('l));
         g4 \<leftarrow> SPECc2 ''mul'' (*) 4 G;
         g4k \<leftarrow> SPECc2 ''mul'' (*) g4 k;
         a \<leftarrow> SPECc2 ''add'' (+) g4k G;
         ra \<leftarrow> wrad TY D S a;
         (pa, sa) \<leftarrow> wadv TY mass pts ra (0, 0);
         g3 \<leftarrow> SPECc2 ''mul'' (*) 3 G;
         e \<leftarrow> SPECc2 ''add'' (+) g4k g3;
         (i, p2, s2, hit2) \<leftarrow> wspass TY mass pts btab L tv D S e (a, pa, sa, False);
         RETURN (hit2, False, k, i) }) })
     (RETURN (False, False, 0, 0)) }"

definition wrread :: "'l::len2 itself \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> (wrs, ecost) nrest" where
  "wrread TY mass pts btab L tv G n D S w stop ik = doN {
     (found, heavy, k, i) \<leftarrow> wrchoose TY mass pts btab L tv G n D S;
     MIf found (doN {
       ASSERT (4 < max_snat LENGTH('l) \<and> k + 1 < max_snat LENGTH('l) \<and> 4 * G < max_snat LENGTH('l)
         \<and> 4 * G * (k + 1) < max_snat LENGTH('l));
       k1 \<leftarrow> SPECc2 ''add'' (+) k 1;
       g4 \<leftarrow> SPECc2 ''mul'' (*) 4 G;
       bk \<leftarrow> SPECc2 ''mul'' (*) g4 k1;
       e \<leftarrow> wrad TY D S bk;
       le \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) ik e;
       cut \<leftarrow> SPECc2 ''and'' (\<and>) stop le;
       MIf cut (RETURN (False, False, 0, 0, 0, 0))
         (MIf heavy (RETURN (False, True, 0, 0, 0, 0)) (doN {
            ri \<leftarrow> wrad TY D S i;
            (a, sa) \<leftarrow> wadv TY mass pts ri (0, 0);
            ASSERT (i + 1 < max_snat LENGTH('l) \<and> ri + w < max_snat LENGTH('l));
            i1 \<leftarrow> SPECc2 ''add'' (+) i 1;
            ri1 \<leftarrow> wrad TY D S i1;
            (b, sb) \<leftarrow> wadv TY mass pts ri1 (0, 0);
            wle \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) w ri;
            lo \<leftarrow> MIf wle (doN {
                ASSERT (w \<le> ri);
                rl \<leftarrow> SPECc2 ''sub'' (-) ri w;
                (c1, s1) \<leftarrow> wadv TY mass pts rl (0, 0);
                RETURN c1 }) (RETURN 0);
            rh \<leftarrow> SPECc2 ''add'' (+) ri w;
            (c2, s2) \<leftarrow> wadv TY mass pts rh (0, 0);
            RETURN (True, False, a, b, lo, c2) })) })
     (RETURN (False, False, 0, 0, 0, 0)) }"

abbreviation wch_assn :: "'l::len2 itself \<Rightarrow> wch \<Rightarrow> _ \<Rightarrow> assn" where
  "wch_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

abbreviation wrs_assn :: "'l::len2 itself \<Rightarrow> wrs \<Rightarrow> _ \<Rightarrow> assn" where
  "wrs_assn TY \<equiv> bool1_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY \<times>\<^sub>a snat_assn' TY"

sepref_register "wrchoose TYPE('l::len2)" "wrread TYPE('l::len2)"

sepref_def wrchoose_impl is "uncurry8 (PR_CONST (wrchoose TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wch_assn TYPE('l)"
  unfolding PR_CONST_def wrchoose_def
  apply (annot_snat_const "TYPE('l)")
  by sepref

sepref_def wrread_impl is "uncurry11 (PR_CONST (wrread TYPE('l::len2)))"
  :: "(array_assn (snat_assn' TYPE('l::len2)))\<^sup>k *\<^sub>a (bkt_assn TYPE('l))\<^sup>k *\<^sub>a (array_assn (snat_assn' TYPE('l)))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a (snat_assn' TYPE('l))\<^sup>k *\<^sub>a bool1_assn\<^sup>k
      *\<^sub>a (snat_assn' TYPE('l))\<^sup>k \<rightarrow>\<^sub>a wrs_assn TYPE('l)"
  unfolding PR_CONST_def wrread_def
  apply (annot_snat_const "TYPE('l)")
  by sepref


subsection \<open>Specifications of the pieces\<close>

definition blk_dz :: "(char list, nat) acost" where "blk_dz = cost ''icmp_eq'' 1 + cost ''if'' 1 + cost ''udiv'' 1"
definition blk_sz :: "(char list, nat) acost" where "blk_sz = cost ''icmp_sle'' 1 + cost ''if'' 1 + cost ''sub'' 1"

lemma wdivz_spec: "wdivz x y \<le> SPECT (emb (\<lambda>r. r = x div y) (lift_acost blk_dz))"
  unfolding wdivz_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  subgoal
    apply (rule emb_leI)
    subgoal by simp
    unfolding blk_dz_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps)
  subgoal
    apply (rule emb_leI)
    subgoal by simp
    unfolding blk_dz_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps)
  subgoal by simp
  done

lemma wsubz_spec: "wsubz x y \<le> SPECT (emb (\<lambda>r. r = x - y) (lift_acost blk_sz))"
  unfolding wsubz_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  subgoal
    apply (rule emb_leI)
    subgoal by simp
    unfolding blk_sz_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps)
  subgoal by simp
  subgoal
    apply (rule emb_leI)
    subgoal by simp
    unfolding blk_sz_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps)
  done

definition blk_ac :: "(char list, nat) acost" where
  "blk_ac = cost ''icmp_slt'' 1 + cost ''if'' 1 + cost ''load'' 1 + cost ''ofs_ptr'' 1 + cost ''icmp_sle'' 1"
definition blk_ab :: "(char list, nat) acost" where
  "blk_ab = cost ''load'' 2 + cost ''ofs_ptr'' 2 + cost ''add'' 2"
definition Ka :: "(char list, nat) acost" where
  "Ka = blk_ac + cost ''if'' 1 + cost ''call'' 1 + blk_ab"

lemma wfR2_Ka: "wfR2 Ka" unfolding Ka_def blk_ac_def blk_ab_def by simp

lemma wacond_spec:
  "wacond pts r (p, s) \<le> SPECT (emb (\<lambda>c. c = (p < length pts \<and> fst (pts ! p) \<le> r)) (lift_acost blk_ac))"
  unfolding wacond_def mop_dlen_def mop_dnth_def SPECc2_def prod.case
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  subgoal for k v
    apply (rule emb_leI)
    subgoal by (simp add: case_prod_unfold)
    unfolding blk_ac_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  subgoal by simp
  subgoal
    apply (rule emb_leI)
    subgoal by simp
    unfolding blk_ac_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    apply (simp add: sym_cost_simps lift_acost_zero)
    by (rule needname_nonneg)
  done

lemma wabody_spec:
  assumes "p < length pts" "snd (pts ! p) < length mass" "p + 1 < max_snat LENGTH('l::len2)"
    "s + mass ! snd (pts ! p) < max_snat LENGTH('l)"
  shows "wabody TYPE('l) mass pts (p, s) \<le> SPECT (emb (\<lambda>x. x = (Suc p, s + mass ! snd (pts ! p))) (lift_acost blk_ab))"
  unfolding wabody_def mop_dnth_def mop_array_nth_def mop_list_get_def SPECc2_def prod.case
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  subgoal for x a b aa ba
    apply (rule emb_leI)
    subgoal by simp
    unfolding blk_ab_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  subgoal using assms by simp
  subgoal using assms by simp
  subgoal using assms by simp
  done


lemma Ka_ac: "blk_ac + cost ''if'' 1 + cost ''call'' 1 \<le> 3 *m Ka"
proof -
  have "blk_ac + cost ''if'' 1 + cost ''call'' 1 \<le> Ka" unfolding Ka_def by (rule acost_le_add_nat)
  then show ?thesis using acost_le_scale[of 3 Ka] by (simp add: acost_le_trans_nat)
qed

lemma Ka_ab: "blk_ab \<le> 3 *m Ka"
proof -
  have "blk_ab \<le> Ka" unfolding Ka_def by (rule acost_le_add_left)
  then show ?thesis using acost_le_scale[of 3 Ka] by (simp add: acost_le_trans_nat)
qed

text \<open>The cursor: the records are the search's pairs with integer keys (\<open>hrec\<close>), their
  vertices index the mass array, and every position and prefix mass fits the word.\<close>

lemma wadv_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and p0: "p0 \<le> length ps" and s0: "s0 = vol_pts mass (take p0 ps)"
    and B: "length ps \<le> B" "vol_pts mass ps \<le> B" and fit: "B < max_snat LENGTH('l::len2)"
  shows "simr (=) Ka (adv mass ps r (p0, s0)) (wadv TYPE('l) mass pts r (p0, s0))"
proof -
  let ?b = "\<lambda>(p, s). p < length ps \<and> fst (ps ! p) \<le> int r"
  let ?f = "\<lambda>(p, s). step 3 (Suc p, s + mass ! snd (ps ! p))"
  define W where "W = (\<lambda>(p::nat, s::nat). p \<le> length ps \<and> s = vol_pts mass (take p ps))"
  have run: "while_option ?b (\<lambda>s. tval (?f s)) (p0, s0) \<noteq> None"
  proof -
    have "\<exists>s'. while_option ?b (\<lambda>s. tval (?f s)) (p0, s0) = Some s'"
    proof (rule wf_while_option_Some[where P = "\<lambda>_. True"])
      show "wf {(t, s). (True \<and> ?b s) \<and> t = tval (?f s)}"
        by (rule wf_subset[OF wf_measure[of "\<lambda>(p, s). length ps - p"]]) (auto simp: case_prod_unfold)
    qed simp_all
    then show ?thesis by auto
  qed
  have W0: "W (p0, s0)" using p0 s0 by (simp add: W_def)
  have cond: "wacond pts r t \<le> SPECT [?b t \<mapsto> lift_acost blk_ac]" if "W t" for t
  proof -
    obtain p s where t: "t = (p, s)" by (cases t)
    have e: "(p < length pts \<and> fst (pts ! p) \<le> r) = ?b (p, s)" using P by (auto simp: hrec_def)
    have "wacond pts r (p, s) \<le> SPECT (emb (\<lambda>c. c = ?b (p, s)) (lift_acost blk_ac))"
      using wacond_spec[of pts r p s] by (simp only: e)
    then show ?thesis unfolding t SPECT_single_emb' .
  qed
  have body: "simr (\<lambda>t' s'. s' = t' \<and> W t') Ka (?f t) (wabody TYPE('l) mass pts t)" if "W t" "?b t" for t
  proof -
    obtain p s where t: "t = (p, s)" by (cases t)
    have pl: "p < length pts" and sv: "s = vol_pts mass (take p ps)" using that P by (simp_all add: t W_def)
    have vm: "snd (pts ! p) < length mass" using V pl by simp
    have ps_p: "ps ! p = hrec (pts ! p)" using P pl by simp
    have vs: "s + mass ! snd (pts ! p) = vol_pts mass (take (Suc p) ps)"
      using vol_take_Suc[of p ps mass] pl P sv ps_p by (simp add: hrec_def)
    have vB: "vol_pts mass (take (Suc p) ps) \<le> B" using vol_take_le[of mass "Suc p" ps] B(2) by simp
    have f1: "p + 1 < max_snat LENGTH('l)" using pl P B(1) fit by simp
    have f2: "s + mass ! snd (pts ! p) < max_snat LENGTH('l)" using vs vB fit by simp
    note S = wabody_spec[OF pl vm f1 f2]
    have W1: "W (Suc p, s + mass ! snd (pts ! p))" using pl P vs by (simp add: W_def)
    have fv: "?f (p, s) = step 3 (Suc p, s + mass ! snd (pts ! p))" using ps_p by (simp add: hrec_def)
    have S': "wabody TYPE('l) mass pts (p, s) \<le> SPECT (emb (\<lambda>r. (Suc p, s + mass ! snd (pts ! p)) = r
        \<and> W r) (lift_acost blk_ab))"
      using S by (rule order_trans) (use W1 in \<open>auto simp: le_fun_def emb'_def\<close>)
    show ?thesis unfolding t fv
      by (rule simr_step[where R = "\<lambda>t' s'. s' = t' \<and> W t'" and x = "(Suc p, s + mass ! snd (pts ! p))", OF S' Ka_ab])
  qed
  note T = twhile_simr[where \<alpha> = "\<lambda>t. t" and W = W and c = 3 and b = ?b and f = ?f and cq = "wacond pts r"
      and fq = "wabody TYPE('l) mass pts" and K = Ka and Cc = blk_ac, OF run W0 wfR2_Ka cond body Ka_ac]
  have T': "simr (\<lambda>t s. s = t \<and> W t) Ka (adv mass ps r (p0, s0)) (wadv TYPE('l) mass pts r (p0, s0))"
    unfolding adv_def wadv_def by (rule T)
  show ?thesis by (rule simr_rel[OF T']) auto
qed

corollary wadv0_simr:
  assumes "ps = map hrec pts" "\<forall>x\<in>set pts. snd x < length mass"
    "length ps \<le> B" "vol_pts mass ps \<le> B" "B < max_snat LENGTH('l::len2)"
  shows "simr (=) Ka (adv mass ps r (0, 0)) (wadv TYPE('l) mass pts r (0, 0))"
  by (rule wadv_simr[OF assms(1,2) _ _ assms(3-5)]) (simp_all add: vol_pts_def)


definition blk_rad :: "(char list, nat) acost" where "blk_rad = cost ''mul'' 1 + blk_dz"
definition blk_dt :: "(char list, nat) acost" where
  "blk_dt = blk_dz + cost ''load'' 1 + cost ''ofs_ptr'' 1 + blk_sz"
definition blk_bh :: "(char list, nat) acost" where
  "blk_bh = cost ''add'' 1 + blk_dz + cost ''icmp_sle'' 1 + blk_sz + cost ''mul'' 3 + blk_dz + cost ''icmp_sle'' 1 + cost ''or'' 1"
definition blk_sh :: "(char list, nat) acost" where
  "blk_sh = blk_sz + cost ''mul'' 2 + blk_dz + cost ''icmp_sle'' 1"

lemma wrad_spec:
  assumes "D * a < max_snat LENGTH('l::len2)"
  shows "wrad TYPE('l) D S a \<le> SPECT (emb (\<lambda>r. r = D * a div S) (lift_acost blk_rad))"
  unfolding wrad_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wdivz_spec])
  subgoal
    apply (rule emb_leI)
    subgoal by simp
    unfolding blk_rad_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  subgoal using assms by simp
  done

lemma wdtab_spec:
  assumes "tv div x < length btab"
  shows "wdtab btab tv x \<le> SPECT (emb (\<lambda>r. r = dtab btab tv x) (lift_acost blk_dt))"
  unfolding wdtab_def mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wdivz_spec])
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wsubz_spec])
  subgoal
    apply (rule emb_leI)
    subgoal by (simp add: dtab_def)
    unfolding blk_dt_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  subgoal using assms by simp
  done

lemma wbhit_spec:
  assumes "8 < max_snat LENGTH('l::len2)" "12 < max_snat LENGTH('l)" "tv + 7 < max_snat LENGTH('l)"
    "12 * L < max_snat LENGTH('l)" "df * G < max_snat LENGTH('l)" "s * (df * G) < max_snat LENGTH('l)"
  shows "wbhit TYPE('l) tv G L s s' df \<le> SPECT (emb (\<lambda>r. r = ((tv + 7) div 8 \<le> s' \<or> s' - s \<le> s * (df * G) div (12 * L)))
      (lift_acost blk_bh))"
  unfolding wbhit_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wdivz_spec])
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wsubz_spec])
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wdivz_spec])
  apply (refine_vcg \<open>-\<close>)
  subgoal
    apply (rule emb_leI)
    subgoal by simp
    unfolding blk_bh_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  using assms by simp_all

lemma wshit_spec:
  assumes "24 < max_snat LENGTH('l::len2)" "24 * L < max_snat LENGTH('l)" "s * df < max_snat LENGTH('l)"
  shows "wshit TYPE('l) L s s' df \<le> SPECT (emb (\<lambda>r. r = (s' - s \<le> s * df div (24 * L))) (lift_acost blk_sh))"
  unfolding wshit_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wsubz_spec])
  apply (refine_vcg \<open>-\<close>)
  apply (rule gwp_use_spec[OF wdivz_spec])
  apply (refine_vcg \<open>-\<close>)
  subgoal
    apply (rule emb_leI)
    subgoal by simp
    unfolding blk_sh_def blk_sz_def blk_dz_def lift_acost_propagate lift_acost_cost
    apply sc_solve
    by (simp add: sym_cost_simps lift_acost_zero)
  using assms by simp_all


subsection \<open>Cost vectors\<close>

text \<open>One block per counted step of a pass, of the choice and of the answer. \<open>Kp\<close> holds them
  all and the cursor's \<open>Ka\<close>. The choice and the answer each test a flag after a call where the
  counted program takes no step; that test is paid by the call's own steps, one each, so
  \<open>Kc\<close> and \<open>Kd\<close> add one branch each.\<close>

definition blk_pcc :: "(char list, nat) acost" where
  "blk_pcc = cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''call'' 1"
definition blk_b1 :: "(char list, nat) acost" where "blk_b1 = cost ''add'' 1 + cost ''mul'' 2 + blk_rad"
definition blk_s1 :: "(char list, nat) acost" where "blk_s1 = cost ''add'' 1 + blk_rad"
definition blk_hv :: "(char list, nat) acost" where
  "blk_hv = cost ''add'' 1 + blk_dz + cost ''icmp_sle'' 1 + cost ''if'' 1"
definition blk_la :: "(char list, nat) acost" where "blk_la = cost ''mul'' 2 + cost ''add'' 1"
definition blk_le :: "(char list, nat) acost" where "blk_le = cost ''mul'' 1 + cost ''add'' 1"
definition blk_cut :: "(char list, nat) acost" where
  "blk_cut = cost ''icmp_sle'' 1 + cost ''and'' 1 + cost ''if'' 2"
definition blk_rh :: "(char list, nat) acost" where
  "blk_rh = cost ''icmp_sle'' 1 + cost ''if'' 1 + cost ''add'' 1"

definition Kp :: "(char list, nat) acost" where
  "Kp = Ka + (blk_pcc + (blk_b1 + (blk_s1 + (blk_dt + (blk_bh + (blk_sh + (blk_hv + (blk_la + (blk_rad
     + (blk_le + (blk_cut + (blk_rh + (cost ''sub'' 1 + cost ''if'' 1)))))))))))))"
definition Kc :: "(char list, nat) acost" where "Kc = Kp + cost ''if'' 1"
definition Kd :: "(char list, nat) acost" where "Kd = Kc + cost ''if'' 1"

method kp_le = (unfold Kp_def, (rule acost_le_add_nat acost_le_refl acost_le_add_left acost_le_add_left_trans)+)

lemma Kp_Ka: "Ka \<le> Kp" by kp_le
lemma Kp_blocks: "blk_pcc \<le> Kp" "blk_b1 \<le> Kp" "blk_s1 \<le> Kp" "blk_dt \<le> Kp" "blk_bh \<le> Kp" "blk_sh \<le> Kp"
  "blk_hv \<le> Kp" "blk_la \<le> Kp" "blk_rad \<le> Kp" "blk_le \<le> Kp" "blk_cut \<le> Kp" "blk_rh \<le> Kp"
  "cost ''sub'' 1 \<le> Kp" "cost ''if'' 1 \<le> Kp"
  by kp_le+

lemma wfR2_Kp: "wfR2 Kp"
  unfolding Kp_def blk_pcc_def blk_b1_def blk_s1_def blk_dt_def blk_bh_def blk_sh_def blk_hv_def blk_la_def blk_rad_def
    blk_le_def blk_cut_def blk_rh_def blk_dz_def blk_sz_def
  using wfR2_Ka by simp

lemma Kc_Kp: "Kp \<le> Kc" unfolding Kc_def by (rule acost_le_add_nat)
lemma Kd_Kc: "Kc \<le> Kd" unfolding Kd_def by (rule acost_le_add_nat)

lemma le_nK: "(X :: ('x, nat) acost) \<le> K \<Longrightarrow> 1 \<le> n \<Longrightarrow> X \<le> n *m K"
  using acost_le_trans_nat acost_le_scale by blast

text \<open>A call whose counted time is at least one pays for one more branch at the next vector.\<close>

lemma pay_branch:
  assumes "1 \<le> t" shows "t *m (K :: (char list, nat) acost) + cost ''if'' 1 \<le> t *m (K + cost ''if'' 1)"
proof -
  have "cost ''if'' 1 \<le> t *m (cost ''if'' 1 :: (char list, nat) acost)" by (rule acost_le_scale) (use assms in simp)
  then have "t *m K + cost ''if'' 1 \<le> t *m K + t *m cost ''if'' 1" by (intro acost_add_mono_nat acost_le_refl)
  also have "\<dots> = t *m (K + cost ''if'' 1)" by (cases K) (simp add: costmult_def cost_def plus_acost_alt algebra_simps)
  finally show ?thesis .
qed

text \<open>A machine choice and a machine answer as the counted ones.\<close>

definition cab :: "wch \<Rightarrow> band_choice option" where
  "cab x = (case x of (found, heavy, k, i) \<Rightarrow> if found then Some (if heavy then Heavy_Block k else Light_Cut k i) else None)"

definition zab :: "wrs \<Rightarrow> rside" where
  "zab x = (case x of (light, heavy, a, b, c1, c2) \<Rightarrow> if light then RLight a b c1 c2 else if heavy then RHeavy else RMore)"

context rreader
begin

text \<open>The word-size premise of the reader: \<open>rconst B\<close> bounds every stored value by \<open>B\<close>; the
  tests multiply up to three of them, so \<open>(B + 8)^3\<close> must fit, and so must \<open>24 L\<close>.\<close>

lemma fit_facts:
  assumes fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
  shows "B + 8 < max_snat LENGTH('l)"
    "\<And>x y. x \<le> B \<Longrightarrow> y \<le> B \<Longrightarrow> x * y < max_snat LENGTH('l)"
    "\<And>x y z. x \<le> B \<Longrightarrow> y \<le> B \<Longrightarrow> z \<le> B \<Longrightarrow> x * (y * z) < max_snat LENGTH('l)"
    "24 < max_snat LENGTH('l)"
proof -
  have "(8::nat) * 8 * 8 \<le> (B + 8) * (B + 8) * (B + 8)" by (intro mult_le_mono) simp_all
  then show "24 < max_snat LENGTH('l)" using fit by linarith
  have b1: "1 \<le> B + 8" by simp
  have "(B + 8) * 1 * 1 \<le> (B + 8) * (B + 8) * (B + 8)" by (intro mult_le_mono b1 order_refl)
  then have "B + 8 \<le> (B + 8) * (B + 8) * (B + 8)" by simp
  then show "B + 8 < max_snat LENGTH('l)" using fit by (rule le_less_trans)
  show "x * y < max_snat LENGTH('l)" if "x \<le> B" "y \<le> B" for x y
  proof -
    have "x * y \<le> (B + 8) * (B + 8)" using that by (intro mult_le_mono) simp_all
    also have "(B + 8) * (B + 8) * 1 \<le> (B + 8) * (B + 8) * (B + 8)" by (intro mult_le_mono order_refl b1)
    then have "(B + 8) * (B + 8) \<le> (B + 8) * (B + 8) * (B + 8)" by simp
    finally show ?thesis using fit by (rule le_less_trans)
  qed
  show "x * (y * z) < max_snat LENGTH('l)" if "x \<le> B" "y \<le> B" "z \<le> B" for x y z
  proof -
    have "x * (y * z) \<le> (B + 8) * ((B + 8) * (B + 8))" using that by (intro mult_le_mono) simp_all
    then show ?thesis using fit by (simp add: mult.assoc)
  qed
qed

lemma twhile_ge: "while_option b (\<lambda>s. tval (f s)) s \<noteq> None \<Longrightarrow> c \<le> ttime (twhile c b f s)"
  using twhile_unfold(2,4)[of b f s c] by (cases "b s") simp_all

lemma wpcond_spec:
  "wpcond e (k, p, s, hit) \<le> SPECT [(\<not> hit \<and> k < e) \<mapsto> lift_acost (cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1)]"
  unfolding wpcond_def SPECc1_def SPECc2_def prod.case
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp add: lift_acost_propagate lift_acost_cost one_enat_def add_ac)

text \<open>The counted pass states as functions of the machine ones.\<close>

definition pab :: "wps \<Rightarrow> nat \<times> nat \<times> nat \<times> (nat \<times> nat) option" where
  "pab x = (case x of (k, p, s, hit) \<Rightarrow> (k, p, s, if hit then Some (k, s) else None))"

definition sab :: "wps \<Rightarrow> nat \<times> nat \<times> nat \<times> nat option" where
  "sab x = (case x of (i, p, s, hit) \<Rightarrow> (i, p, s, if hit then Some i else None))"

subsection \<open>The passes\<close>

lemma wbbody_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and fL: "24 * L < max_snat LENGTH('l)"
    and I: "BI (pab t)" and live: "(\<lambda>(k, p, s, res). res = None \<and> k < n) (pab t)"
  shows "simr (\<lambda>t' s'. s' = pab t' \<and> BI (pab t')) Kp (bbody (pab t)) (wbbody TYPE('l) mass pts btab L T G D S t)"
proof -
  obtain k p s hit where t: "t = (k, p, s, hit)" by (metis prod_cases4)
  have h0: "\<not> hit" "k < n" using live by (simp_all add: t pab_def split: if_splits)
  have pt: "pab t = (k, p, s, None)" using h0 by (simp add: t pab_def)
  have pk: "p = ct (4*G*k)" "s = wt (4*G*k)" using I h0 by (simp_all add: pt BI_def)
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B" "n \<le> B"
    using C by (simp_all add: rconst_def)
  note F = fit_facts[OF fit]
  let ?a = "4*G*Suc k"
  let ?r = "D * ?a div S"
  have kX: "?a \<le> 4*G*Suc n" using h0(2) by simp
  have aB: "?a \<le> B" using kX cB(3) by linarith
  have DaB: "D * ?a \<le> B" using mult_le_mono2[OF kX, of D] cB(4) by linarith
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of "4*G*k" "4*G*Suc k"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) at_ct by simp
  have pl: "p \<le> length ps" using pc cnt_le[of ps ?r] by linarith
  have BM: "B < max_snat LENGTH('l)" using F(1) by linarith
  have c: "tval (adv mass ps ?r (p, s)) = (ct ?a, wt ?a)" using adv_spec(1)[OF pc sc] by simp
  have rr: "D * (4 * G * (k + 1)) div S = ?r" by simp
  have AS: "wadv TYPE('l) mass pts (D * (4 * G * (k + 1)) div S) (p, s)
      \<le> SPECT (emb (\<lambda>y. y = (ct ?a, wt ?a)) (lift_acost (ttime (adv mass ps ?r (p, s)) *m Ka)))"
    unfolding rr using wadv_simr[OF P V pl sc cB(1,2) BM, of ?r] c by (simp add: simr_def)
  have RS: "wrad TYPE('l) D S (4 * G * (k + 1)) \<le> SPECT (emb (\<lambda>r. r = D * (4 * G * (k + 1)) div S) (lift_acost blk_rad))"
    by (rule wrad_spec) (use DaB BM in simp)
  have wtB: "wt ?a \<le> B" using wt_le cB(2) le_trans by blast
  have sB: "s \<le> B" using pk(2) wt_le cB(2) le_trans by blast
  have dB: "dtab btab T (wt ?a) \<le> B" using dtab_le cB(5) le_trans by blast
  have g1: "G * 1 \<le> G * (4 * Suc n)" by (rule mult_le_mono2) simp
  have g2: "G * (4 * Suc n) = 4*G*Suc n" by (simp only: ac_simps)
  have GB: "G \<le> B" using g1 cB(3) unfolding g2 by linarith
  have dt: "T div wt ?a < length btab" using bt div_le_dividend le_less_trans by blast
  note DT = wdtab_spec[OF dt]
  have h8: "8 < max_snat LENGTH('l)" using F(4) by linarith
  have h12: "12 < max_snat LENGTH('l)" using F(4) by linarith
  have hT: "T + 7 < max_snat LENGTH('l)" using F(1) cB(5) by linarith
  have hL: "12 * L < max_snat LENGTH('l)" using fL by linarith
  note BH = wbhit_spec[OF h8 h12 hT hL F(2)[OF dB GB] F(3)[OF sB dB GB]]
  let ?Ta = "ttime (adv mass ps ?r (p, s))"
  let ?h = "(T + 7) div 8 \<le> wt ?a \<or> wt ?a - s \<le> s * (dtab btab T (wt ?a) * G) div (12 * L)"
  have bv: "tval (bbody (k, p, s, None)) = (if ?h then (k, ct ?a, wt ?a, Some (k, wt ?a)) else (Suc k, ct ?a, wt ?a, None))"
    by (simp add: bbody_def c del: mult_Suc_right)
  have tm: "ttime (bbody (k, p, s, None)) = 23 + ?Ta" by (simp add: bbody_def c del: mult_Suc_right)
  have BIr: "BI (tval (bbody (k, p, s, None)))" using bpass_body[OF I live] pt by simp
  let ?tg = "blk_b1 + ?Ta *m Ka + blk_dt + blk_bh + cost ''if'' 1"
  have B: "wbbody TYPE('l) mass pts btab L T G D S t
      \<le> SPECT (emb (\<lambda>r. tval (bbody (pab t)) = pab r \<and> BI (pab r)) (lift_acost ?tg))"
    unfolding t wbbody_def SPECc2_def prod.case
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF RS])
    apply hypsubst
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF AS])
    apply hypsubst
    apply (simp only: prod.case)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF DT])
    apply hypsubst
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF BH])
    apply hypsubst
    apply (refine_vcg \<open>-\<close>)
    subgoal premises pp
      apply (rule emb_leI)
      subgoal using pp(2) bv BIr h0(1) by (simp add: pab_def del: mult_Suc_right)
      unfolding blk_b1_def lift_acost_propagate lift_acost_cost
      apply sc_solve
      by (simp add: sym_cost_simps lift_acost_zero)
    subgoal premises pp
      apply (rule emb_leI)
      subgoal using pp(2) bv BIr h0(1) by (simp add: pab_def del: mult_Suc_right)
      unfolding blk_b1_def lift_acost_propagate lift_acost_cost
      apply sc_solve
      by (simp add: sym_cost_simps lift_acost_zero)
    subgoal using h0(2) cB(3,6) aB BM F(4) GB by simp
    done
  have Cst: "?tg \<le> ttime (bbody (pab t)) *m Kp"
  proof -
    have "?tg \<le> 6 *m Kp + ?Ta *m Kp + 4 *m Kp + 12 *m Kp + 1 *m Kp"
      by (intro acost_add_mono_nat costmult_mono_right le_nK Kp_Ka Kp_blocks) simp_all
    also have "\<dots> = (6 + ?Ta + 4 + 12 + 1) *m Kp" by (simp only: costmult_add_left)
    also have "\<dots> = ttime (bbody (pab t)) *m Kp" using tm pt by (intro arg_cong[where f = "\<lambda>x. x *m Kp"]) simp
    finally show ?thesis .
  qed
  show ?thesis unfolding simr_def by (rule spec_weaken[OF B Cst])
qed


text \<open>Both passes stop: the measures are those of \<open>bpass_body\<close> and \<open>spass_body\<close>.\<close>

lemma bpass_run:
  assumes I0: "BI x0" shows "while_option (\<lambda>(k, p, s, res). res = None \<and> k < n) (\<lambda>s. tval (bbody s)) x0 \<noteq> None"
proof -
  let ?b = "\<lambda>(k, p, s, res). res = None \<and> k < n"
  have "\<exists>s'. while_option ?b (\<lambda>s. tval (bbody s)) x0 = Some s'"
  proof (rule wf_while_option_Some[where P = BI])
    show "wf {(t, s). (BI s \<and> ?b s) \<and> t = tval (bbody s)}"
      by (rule wf_subset[OF wf_measure[of "\<lambda>(k, p, s, res). (n - k) + (if res = None then 1 else 0)"]])
        (auto dest: bpass_body)
    show "BI (tval (bbody s))" if "BI s" "?b s" for s using bpass_body[OF that] by blast
  qed (rule I0)
  then show ?thesis by auto
qed

lemma bpass_ge: "BI x0 \<Longrightarrow> 3 \<le> ttime (bpass x0)"
  unfolding bpass_def by (rule twhile_ge[OF bpass_run])

lemma spass_run:
  assumes I0: "SI a e x0" shows "while_option (\<lambda>(i, p, s, res). res = None \<and> i < e) (\<lambda>s. tval (sbody s)) x0 \<noteq> None"
proof -
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  have "\<exists>s'. while_option ?b (\<lambda>s. tval (sbody s)) x0 = Some s'"
  proof (rule wf_while_option_Some[where P = "SI a e"])
    show "wf {(t, s). (SI a e s \<and> ?b s) \<and> t = tval (sbody s)}"
      by (rule wf_subset[OF wf_measure[of "smu e"]]) (auto dest: spass_body)
    show "SI a e (tval (sbody s))" if "SI a e s" "?b s" for s using spass_body[OF that] by blast
  qed (rule I0)
  then show ?thesis by auto
qed

lemma wbpass_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and fL: "24 * L < max_snat LENGTH('l)" and I0: "BI (pab t0)"
  shows "simr (\<lambda>t s. s = pab t \<and> BI (pab t)) Kp (bpass (pab t0)) (wbpass TYPE('l) mass pts btab L T G n D S t0)"
proof -
  let ?b = "\<lambda>(k, p, s, res). res = None \<and> k < n"
  have run: "while_option ?b (\<lambda>s. tval (bbody s)) (pab t0) \<noteq> None" by (rule bpass_run[OF I0])
  have cond: "wpcond n t \<le> SPECT [?b (pab t) \<mapsto> lift_acost (cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1)]" for t
  proof -
    obtain k p s hit where t: "t = (k, p, s, hit)" by (metis prod_cases4)
    have e: "?b (pab (k, p, s, hit)) = (\<not> hit \<and> k < n)" by (simp add: pab_def)
    show ?thesis unfolding t e by (rule wpcond_spec)
  qed
  have cost: "cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> 3 *m Kp"
    using le_nK[OF Kp_blocks(1), of 3] by (simp add: blk_pcc_def)
  note T = twhile_simr[where \<alpha> = pab and W = "\<lambda>t. BI (pab t)" and c = 3 and b = ?b and f = bbody and cq = "wpcond n"
      and fq = "wbbody TYPE('l) mass pts btab L T G D S" and K = Kp, OF run I0 wfR2_Kp cond wbbody_simr[OF P V C bt fit fL] cost]
  show ?thesis unfolding bpass_def wbpass_def by (rule T)
qed

lemma wsbody_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and fL: "24 * L < max_snat LENGTH('l)" and eB: "e \<le> 4*G*Suc n"
    and I: "SI a e (sab t)" and live: "(\<lambda>(i, p, s, res). res = None \<and> i < e) (sab t)"
  shows "simr (\<lambda>t' s'. s' = sab t' \<and> SI a e (sab t')) Kp (sbody (sab t)) (wsbody TYPE('l) mass pts btab L T D S t)"
proof -
  obtain i p s hit where t: "t = (i, p, s, hit)" by (metis prod_cases4)
  have h0: "\<not> hit" "i < e" using live by (simp_all add: t sab_def split: if_splits)
  have pt: "sab t = (i, p, s, None)" using h0 by (simp add: t sab_def)
  have pk: "p = ct i" "s = wt i" using I h0 by (simp_all add: pt SI_def)
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B" "n \<le> B"
    using C by (simp_all add: rconst_def)
  note F = fit_facts[OF fit]
  let ?r = "D * Suc i div S"
  have iX: "Suc i \<le> 4*G*Suc n" using h0(2) eB by simp
  have iB: "Suc i \<le> B" using iX cB(3) by linarith
  have DiB: "D * Suc i \<le> B" using mult_le_mono2[OF iX, of D] cB(4) by linarith
  have pc: "p \<le> cnt ps ?r" using pk(1) ct_mono[of i "Suc i"] by simp
  have sc: "s = vol_pts mass (take p ps)" using pk(1,2) at_ct by simp
  have pl: "p \<le> length ps" using pc cnt_le[of ps ?r] by linarith
  have BM: "B < max_snat LENGTH('l)" using F(1) by linarith
  have c: "tval (adv mass ps ?r (p, s)) = (ct (Suc i), wt (Suc i))" using adv_spec(1)[OF pc sc] by simp
  have rr: "D * (i + 1) div S = ?r" by simp
  have AS: "wadv TYPE('l) mass pts (D * (i + 1) div S) (p, s)
      \<le> SPECT (emb (\<lambda>y. y = (ct (Suc i), wt (Suc i))) (lift_acost (ttime (adv mass ps ?r (p, s)) *m Ka)))"
    unfolding rr using wadv_simr[OF P V pl sc cB(1,2) BM, of ?r] c by (simp add: simr_def)
  have RS: "wrad TYPE('l) D S (i + 1) \<le> SPECT (emb (\<lambda>r. r = D * (i + 1) div S) (lift_acost blk_rad))"
    by (rule wrad_spec) (use DiB BM in simp)
  have sB: "s \<le> B" using pk(2) wt_le cB(2) le_trans by blast
  have dB: "dtab btab T s \<le> B" using dtab_le cB(5) le_trans by blast
  have dt: "T div s < length btab" using bt div_le_dividend le_less_trans by blast
  note DT = wdtab_spec[OF dt]
  note SH = wshit_spec[OF F(4) fL F(2)[OF sB dB]]
  let ?Ta = "ttime (adv mass ps ?r (p, s))"
  let ?h = "wt (Suc i) - s \<le> s * dtab btab T s div (24 * L)"
  have sv: "tval (sbody (i, p, s, None)) = (if ?h then (i, ct (Suc i), wt (Suc i), Some i) else (Suc i, ct (Suc i), wt (Suc i), None))"
    by (simp add: sbody_def c del: mult_Suc_right)
  have tm: "ttime (sbody (i, p, s, None)) = 19 + ?Ta" by (simp add: sbody_def c del: mult_Suc_right)
  have SIr: "SI a e (tval (sbody (i, p, s, None)))" using spass_body[OF I live] pt by simp
  let ?tg = "blk_s1 + ?Ta *m Ka + blk_dt + blk_sh + cost ''if'' 1"
  have B: "wsbody TYPE('l) mass pts btab L T D S t
      \<le> SPECT (emb (\<lambda>r. tval (sbody (sab t)) = sab r \<and> SI a e (sab r)) (lift_acost ?tg))"
    unfolding t wsbody_def SPECc2_def prod.case
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF RS])
    apply hypsubst
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF AS])
    apply hypsubst
    apply (simp only: prod.case)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF DT])
    apply hypsubst
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF SH])
    apply hypsubst
    apply (refine_vcg \<open>-\<close>)
    subgoal premises pp
      apply (rule emb_leI)
      subgoal using pp(2) sv SIr h0(1) by (simp add: sab_def)
      unfolding blk_s1_def lift_acost_propagate lift_acost_cost
      apply sc_solve
      by (simp add: sym_cost_simps lift_acost_zero)
    subgoal premises pp
      apply (rule emb_leI)
      subgoal using pp(2) sv SIr h0(1) by (simp add: sab_def)
      unfolding blk_s1_def lift_acost_propagate lift_acost_cost
      apply sc_solve
      by (simp add: sym_cost_simps lift_acost_zero)
    subgoal using iB BM by simp
    done
  have Cst: "?tg \<le> ttime (sbody (sab t)) *m Kp"
  proof -
    have "?tg \<le> 6 *m Kp + ?Ta *m Kp + 4 *m Kp + 8 *m Kp + 1 *m Kp"
      by (intro acost_add_mono_nat costmult_mono_right le_nK Kp_Ka Kp_blocks) simp_all
    also have "\<dots> = (6 + ?Ta + 4 + 8 + 1) *m Kp" by (simp only: costmult_add_left)
    also have "\<dots> = ttime (sbody (sab t)) *m Kp" using tm pt by (intro arg_cong[where f = "\<lambda>x. x *m Kp"]) simp
    finally show ?thesis .
  qed
  show ?thesis unfolding simr_def by (rule spec_weaken[OF B Cst])
qed

lemma wspass_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and fL: "24 * L < max_snat LENGTH('l)" and eB: "e \<le> 4*G*Suc n" and I0: "SI a e (sab t0)"
  shows "simr (\<lambda>t s. s = sab t \<and> SI a e (sab t)) Kp (spass e (sab t0)) (wspass TYPE('l) mass pts btab L T D S e t0)"
proof -
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  have run: "while_option ?b (\<lambda>s. tval (sbody s)) (sab t0) \<noteq> None" by (rule spass_run[OF I0])
  have cond: "wpcond e t \<le> SPECT [?b (sab t) \<mapsto> lift_acost (cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1)]" for t
  proof -
    obtain i p s hit where t: "t = (i, p, s, hit)" by (metis prod_cases4)
    have eq: "?b (sab (i, p, s, hit)) = (\<not> hit \<and> i < e)" by (simp add: sab_def)
    show ?thesis unfolding t eq by (rule wpcond_spec)
  qed
  have cost: "cost ''add'' 1 + cost ''icmp_slt'' 1 + cost ''and'' 1 + cost ''if'' 1 + cost ''call'' 1 \<le> 3 *m Kp"
    using le_nK[OF Kp_blocks(1), of 3] by (simp add: blk_pcc_def)
  note T = twhile_simr[where \<alpha> = sab and W = "\<lambda>t. SI a e (sab t)" and c = 3 and b = ?b and f = sbody and cq = "wpcond e"
      and fq = "wsbody TYPE('l) mass pts btab L T D S" and K = Kp, OF run I0 wfR2_Kp cond wsbody_simr[OF P V C bt fit fL eB] cost]
  show ?thesis unfolding spass_def wspass_def by (rule T)
qed


subsection \<open>The choice and the read\<close>

lemma wrchoose_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and fL: "24 * L < max_snat LENGTH('l)"
  shows "simr (\<lambda>x z. z = cab x) Kc rchoose (wrchoose TYPE('l) mass pts btab L T G n D S)"
proof -
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B" "n \<le> B"
    using C by (simp_all add: rconst_def)
  note F = fit_facts[OF fit]
  have BM: "B < max_snat LENGTH('l)" using F(1) by linarith
  have c0: "tval (adv mass ps 0 (0, 0)) = (cnt ps 0, prefix_weight mass ps 0)" using adv0(1)[of mass ps 0] .
  have A0: "wadv TYPE('l) mass pts 0 (0, 0) \<le> SPECT (emb (\<lambda>y. y = (cnt ps 0, prefix_weight mass ps 0))
      (lift_acost (ttime (adv mass ps 0 (0, 0)) *m Ka)))"
    using wadv0_simr[OF P V cB(1,2) BM, of 0] c0 by (simp add: simr_def)
  let ?x0 = "(0::nat, cnt ps 0, prefix_weight mass ps 0, False)"
  have pab0: "pab ?x0 = (0, cnt ps 0, prefix_weight mass ps 0, None)" by (simp add: pab_def)
  have I0: "BI (pab ?x0)" by (simp add: pab0 BI_def cnt_le)
  let ?bv = "tval (bpass (pab ?x0))"
  have BP: "wbpass TYPE('l) mass pts btab L T G n D S ?x0
      \<le> SPECT (emb (\<lambda>y. ?bv = pab y \<and> BI (pab y)) (lift_acost (ttime (bpass (pab ?x0)) *m Kp)))"
    using wbpass_simr[OF P V C bt fit fL I0] unfolding simr_def .
  let ?Tz = "ttime (adv mass ps 0 (0, 0))" and ?Tb = "ttime (bpass (pab ?x0))"
  have Tb1: "1 \<le> ?Tb" using bpass_ge[OF I0] by linarith
  have KaKc: "Ka \<le> Kc" and KpKc: "Kp \<le> Kc" using Kp_Ka Kc_Kp acost_le_trans_nat by blast+
  have Kcb: "X \<le> Kp \<Longrightarrow> X \<le> 4 *m Kc" for X
  proof -
    assume "X \<le> Kp"
    then have "X \<le> Kc" using KpKc by (rule acost_le_trans_nat)
    then show ?thesis by (rule le_nK) simp
  qed
  have head: "?Tz *m Ka + (?Tb *m Kp + cost ''if'' 1) \<le> ?Tz *m Kc + ?Tb *m Kc"
    using pay_branch[OF Tb1, of Kp] by (intro acost_add_mono_nat costmult_mono_right KaKc) (simp add: Kc_def)
  show ?thesis unfolding simr_def
    unfolding wrchoose_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF A0])
    apply hypsubst
    apply (simp only: prod.case)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF BP])
    subgoal premises pb for x y
    proof -
      obtain k p s hit where y: "y = (k, p, s, hit)" by (metis prod_cases4)
      have bv: "?bv = (k, p, s, if hit then Some (k, s) else None)" and BIy: "BI (k, p, s, if hit then Some (k, s) else None)"
        using pb by (simp_all add: y pab_def)
      have rc: "rchoose = do { c0 \<leftarrow> adv mass ps 0 (0, 0); b \<leftarrow> bpass (0, fst c0, snd c0, None);
          (case snd (snd (snd b)) of None \<Rightarrow> tret None
           | Some (k, s1) \<Rightarrow> do {
              heavy \<leftarrow> step 4 ((T+7) div 8 \<le> s1);
              if heavy then tret (Some (Heavy_Block k)) else do {
                a \<leftarrow> step 4 (4*G*k + G); ra \<leftarrow> step 4 (D * a div S); ca \<leftarrow> adv mass ps ra (0, 0);
                e \<leftarrow> step 4 (4*G*k + 3*G); sp \<leftarrow> spass e (a, fst ca, snd ca, None);
                tret (map_option (Light_Cut k) (snd (snd (snd sp)))) } }) }" by (rule rchoose_def)
      have bv': "tval (bpass (0, cnt ps 0, prefix_weight mass ps 0, None)) = (k, p, s, if hit then Some (k, s) else None)"
        using bv pab0 by simp
      show ?thesis unfolding y prod.case
        apply (refine_vcg \<open>-\<close>)
        subgoal premises ph
        proof -
          have kn: "k < n" using BIy ph(1) by (simp add: BI_def)
          have kX: "4*G*Suc k \<le> 4*G*Suc n" using kn by simp
          have kB: "4*G*k + 4*G \<le> B" using kX cB(3) unfolding mult_Suc_right by linarith
          have aX: "4*G*k + G \<le> 4*G*Suc n" "4*G*k + 3*G \<le> 4*G*Suc n" using kX unfolding mult_Suc_right by linarith+
          have DaB: "D * (4*G*k + G) \<le> B" using mult_le_mono2[OF aX(1), of D] cB(4) by linarith
          let ?a = "4*G*k + G" and ?e = "4*G*k + 3*G"
          let ?ra = "D * ?a div S"
          have RS: "wrad TYPE('l) D S ?a \<le> SPECT (emb (\<lambda>r. r = ?ra) (lift_acost blk_rad))"
            by (rule wrad_spec) (use DaB BM in simp)
          have ca: "tval (adv mass ps ?ra (0, 0)) = (cnt ps ?ra, prefix_weight mass ps ?ra)" by (rule adv0(1))
          have A2: "wadv TYPE('l) mass pts ?ra (0, 0) \<le> SPECT (emb (\<lambda>y. y = (cnt ps ?ra, prefix_weight mass ps ?ra))
              (lift_acost (ttime (adv mass ps ?ra (0, 0)) *m Ka)))"
            using wadv0_simr[OF P V cB(1,2) BM, of ?ra] ca by (simp add: simr_def)
          let ?y0 = "(?a, cnt ps ?ra, prefix_weight mass ps ?ra, False)"
          have I2: "SI ?a ?e (sab ?y0)" by (simp add: sab_def SI_def cnt_le)
          let ?sv = "tval (spass ?e (sab ?y0))"
          have SP: "wspass TYPE('l) mass pts btab L T D S ?e ?y0
              \<le> SPECT (emb (\<lambda>y. ?sv = sab y \<and> SI ?a ?e (sab y)) (lift_acost (ttime (spass ?e (sab ?y0)) *m Kp)))"
            using wspass_simr[OF P V C bt fit fL aX(2) I2] unfolding simr_def .
          have sab0: "sab ?y0 = (?a, cnt ps ?ra, prefix_weight mass ps ?ra, None)" by (simp add: sab_def)
          let ?Ta = "ttime (adv mass ps ?ra (0, 0))" and ?Ts = "ttime (spass ?e (sab ?y0))"
          show ?thesis
            apply (rule gwp_use_spec[OF wdivz_spec])
            apply hypsubst
            apply (refine_vcg \<open>-\<close>)
            subgoal premises hv
            proof -
              have tv: "tval rchoose = Some (Heavy_Block k)" "ttime rchoose = ?Tz + ?Tb + 4"
                using ph(1) hv(1) by (simp_all add: rc c0 bv' pab0)
              have Cb: "?Tz *m Ka + (?Tb *m Kp + cost ''if'' 1) + blk_hv \<le> ttime rchoose *m Kc"
              proof -
                have "?Tz *m Ka + (?Tb *m Kp + cost ''if'' 1) + blk_hv \<le> ?Tz *m Kc + ?Tb *m Kc + 4 *m Kc"
                  by (intro acost_add_mono_nat head Kcb Kp_blocks)
                also have "\<dots> = ttime rchoose *m Kc" unfolding tv(2) by (simp only: costmult_add_left)
                finally show ?thesis .
              qed
              show ?thesis
                apply (rule emb_leI)
                subgoal using tv(1) by (simp add: cab_def)
                apply (rule order_trans[OF _ lift_acost_mono[OF Cb]])
                unfolding blk_hv_def lift_acost_propagate lift_acost_cost
                apply sc_solve
                by (simp add: sym_cost_simps lift_acost_zero)
            qed
            apply (rule gwp_use_spec[OF RS])
            apply hypsubst
            apply (refine_vcg \<open>-\<close>)
            apply (rule gwp_use_spec[OF A2])
            apply hypsubst
            apply (simp only: prod.case)
            apply (refine_vcg \<open>-\<close>)
            apply (rule gwp_use_spec[OF SP])
            subgoal premises ps2 for t8 ra pr z
            proof -
              obtain i p2 s2 hit2 where z: "z = (i, p2, s2, hit2)" by (metis prod_cases4)
              have sv: "?sv = (i, p2, s2, if hit2 then Some i else None)" using ps2 by (simp add: z sab_def)
              have tv: "tval rchoose = (if hit2 then Some (Light_Cut k i) else None)"
                  "ttime rchoose = ?Tz + ?Tb + 4 + 4 + 4 + ?Ta + 4 + ?Ts"
                using ph(1) ps2 sv by (simp_all add: rc c0 bv' pab0 ca sab0 del: mult_Suc_right)
              have Cb: "?Tz *m Ka + (?Tb *m Kp + cost ''if'' 1) + blk_hv + blk_la + blk_rad + ?Ta *m Ka + blk_le + ?Ts *m Kp
                  \<le> ttime rchoose *m Kc"
              proof -
                have "?Tz *m Ka + (?Tb *m Kp + cost ''if'' 1) + blk_hv + blk_la + blk_rad + ?Ta *m Ka + blk_le + ?Ts *m Kp
                    \<le> ?Tz *m Kc + ?Tb *m Kc + 4 *m Kc + 4 *m Kc + 4 *m Kc + ?Ta *m Kc + 4 *m Kc + ?Ts *m Kc"
                  by (intro acost_add_mono_nat head Kcb Kp_blocks costmult_mono_right KaKc KpKc)
                also have "\<dots> = ttime rchoose *m Kc" unfolding tv(2) by (simp only: costmult_add_left)
                finally show ?thesis .
              qed
              show ?thesis unfolding z prod.case
                apply (refine_vcg \<open>-\<close>)
                apply (rule emb_leI)
                subgoal using tv(1) by (simp add: cab_def)
                apply (rule order_trans[OF _ lift_acost_mono[OF Cb]])
                unfolding blk_hv_def blk_la_def blk_le_def lift_acost_propagate lift_acost_cost
                apply sc_solve
                by (simp add: sym_cost_simps lift_acost_zero)
            qed
            subgoal using kB F(4) cB(3) BM by simp
            done
        qed
        subgoal using F(4) F(1) cB(5) by linarith
        subgoal premises ph
        proof -
          have tv: "tval rchoose = None" "ttime rchoose = ?Tz + ?Tb"
            using ph(1) by (simp_all add: rc c0 bv' pab0)
          have Cb: "?Tz *m Ka + (?Tb *m Kp + cost ''if'' 1) \<le> ttime rchoose *m Kc"
            using head unfolding tv(2) by (simp only: costmult_add_left)
          show ?thesis
            apply (rule emb_leI)
            subgoal using tv(1) by (simp add: cab_def)
            apply (rule order_trans[OF _ lift_acost_mono[OF Cb]])
            unfolding lift_acost_propagate lift_acost_cost
            apply sc_solve
            by (simp add: sym_cost_simps lift_acost_zero)
        qed
        done
    qed
    done
qed


text \<open>The choice takes at least one counted step, which pays the read's test of its flag.\<close>

lemma rchoose_ge: "1 \<le> ttime rchoose"
proof -
  let ?x = "(0::nat, cnt ps 0, prefix_weight mass ps 0, None :: (nat \<times> nat) option)"
  have I: "BI ?x" by (simp add: BI_def cnt_le)
  have "ttime (bpass ?x) \<le> ttime rchoose" by (simp add: rchoose_def adv0(1))
  then show ?thesis using bpass_ge[OF I] by linarith
qed

lemma wrread_simr:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and fL: "24 * L < max_snat LENGTH('l)"
  shows "simr (\<lambda>x z. z = zab x) Kd (rread (if stop then Some (int ik) else None))
    (wrread TYPE('l) mass pts btab L T G n D S w stop ik)"
proof -
  let ?inc = "if stop then Some (int ik) else None"
  have cB: "q \<le> B" "vol_pts mass ps \<le> B" "4*G*Suc n \<le> B" "D * (4*G*Suc n) + w \<le> B" "T \<le> B" "n \<le> B"
    using C by (simp_all add: rconst_def)
  note F = fit_facts[OF fit]
  have BM: "B < max_snat LENGTH('l)" using F(1) by linarith
  have A0: "wadv TYPE('l) mass pts r (0, 0) \<le> SPECT (emb (\<lambda>y. y = (cnt ps r, prefix_weight mass ps r))
      (lift_acost (ttime (adv mass ps r (0, 0)) *m Ka)))" for r
    using wadv0_simr[OF P V cB(1,2) BM, of r] adv0(1)[of mass ps r] by (simp add: simr_def)
  have RS: "D * a \<le> B \<Longrightarrow> wrad TYPE('l) D S a \<le> SPECT (emb (\<lambda>r. r = D * a div S) (lift_acost blk_rad))" for a
    by (rule wrad_spec) (use BM in simp)
  have CH: "wrchoose TYPE('l) mass pts btab L T G n D S \<le> SPECT (emb (\<lambda>x. tval rchoose = cab x) (lift_acost (ttime rchoose *m Kc)))"
    using wrchoose_simr[OF P V C bt fit fL] unfolding simr_def .
  let ?tr = "ttime rchoose"
  have KaKd: "Ka \<le> Kd" using Kp_Ka Kc_Kp Kd_Kc acost_le_trans_nat by blast
  have Kdb: "X \<le> Kp \<Longrightarrow> 1 \<le> m \<Longrightarrow> X \<le> m *m Kd" for X m
  proof -
    assume "X \<le> Kp" "1 \<le> m"
    have "Kp \<le> Kd" using Kc_Kp Kd_Kc by (rule acost_le_trans_nat)
    then have "X \<le> Kd" using \<open>X \<le> Kp\<close> acost_le_trans_nat by blast
    then show ?thesis using \<open>1 \<le> m\<close> by (rule le_nK)
  qed
  have hd: "?tr *m Kc + cost ''if'' 1 \<le> ?tr *m Kd" unfolding Kd_def by (rule pay_branch[OF rchoose_ge])
  show ?thesis unfolding simr_def wrread_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF CH])
    subgoal premises pc for x
    proof -
      obtain found heavy k i where x: "x = (found, heavy, k, i)" by (metis prod_cases4)
      have ch: "tval rchoose = (if found then Some (if heavy then Heavy_Block k else Light_Cut k i) else None)"
        using pc by (simp add: x cab_def)
      let ?e = "D * (4 * G * (k + 1)) div S"
      have Cb9: "?tr *m Kc + cost ''if'' 1 + blk_b1 + blk_cut \<le> (?tr + 9) *m Kd"
      proof -
        have "?tr *m Kc + cost ''if'' 1 + blk_b1 + blk_cut \<le> ?tr *m Kd + 6 *m Kd + 3 *m Kd"
          by (intro acost_add_mono_nat hd Kdb Kp_blocks) simp_all
        also have "\<dots> = (?tr + 6 + 3) *m Kd" by (simp only: costmult_add_left)
        also have "\<dots> = (?tr + 9) *m Kd" by (simp only: add.assoc) simp
        finally show ?thesis .
      qed
      show ?thesis unfolding x prod.case
        apply (refine_vcg \<open>-\<close>)
        subgoal premises pf
        proof -
          let ?z = "if heavy then Heavy_Block k else Light_Cut k i"
          have cz: "choose_band L T G (\<lambda>i. wt i) n = Some ?z" using ch pf(1) rchoose_spec(1) by simp
          obtain k' where "block_of ?z = k'" "k' < n" by (rule choose_band_parts[OF cz])
          then have kn: "k < n" by (cases heavy) (simp_all add: block_of_def)
          have kX: "4*G*(k+1) \<le> 4*G*Suc n" using kn by simp
          have DkB: "D * (4*G*(k+1)) \<le> B" using mult_le_mono2[OF kX, of D] cB(4) by linarith
          have rd_cut: "tval (rread ?inc) = RMore" "ttime (rread ?inc) = ?tr + 9" if "stop \<and> ik \<le> ?e"
            using that pf(1) ch by (cases heavy; simp add: rread_def block_of_def inc_le_def del: mult_Suc_right)+
          have rd_hv: "tval (rread ?inc) = RHeavy" "ttime (rread ?inc) = ?tr + 9" if "\<not> (stop \<and> ik \<le> ?e)" "heavy"
            using that pf(1) ch by (cases stop; simp add: rread_def block_of_def inc_le_def del: mult_Suc_right)+
          show ?thesis
            apply (rule gwp_use_spec[OF RS[OF DkB]])
            apply hypsubst
            apply (refine_vcg \<open>-\<close>)
            subgoal premises pc
              apply (rule emb_leI)
              subgoal using rd_cut(1) pc by (simp add: zab_def)
              apply (rule order_trans[OF _ lift_acost_mono[OF Cb9[folded rd_cut(2)[OF pc(1)]]]])
              unfolding blk_b1_def blk_cut_def lift_acost_propagate lift_acost_cost
              apply sc_solve
              by (simp add: sym_cost_simps lift_acost_zero)
            subgoal premises ph
              apply (rule emb_leI)
              subgoal using rd_hv(1) ph by (simp add: zab_def)
              apply (rule order_trans[OF _ lift_acost_mono[OF Cb9[folded rd_hv(2)[OF ph(1,2)]]]])
              unfolding blk_b1_def blk_cut_def lift_acost_propagate lift_acost_cost
              apply sc_solve
              by (simp add: sym_cost_simps lift_acost_zero)
            subgoal premises pl for x
            proof -
              have cl: "choose_band L T G (\<lambda>i. wt i) n = Some (Light_Cut k i)" using cz pl(2) by simp
              note LI = choose_band_light[OF cl]
              have kS: "4*G*Suc k \<le> 4*G*Suc n" using kn by simp
              have iX: "i + 1 \<le> 4*G*Suc n" using LI(4) kS unfolding mult_Suc_right by linarith
              have Di1B: "D * (i + 1) \<le> B" using mult_le_mono2[OF iX, of D] cB(4) by linarith
              have DiB: "D * i \<le> B" using Di1B by (simp add: algebra_simps)
              have riw: "D * i div S + w \<le> B"
                using div_le_dividend[of "D * i" S] mult_le_mono2[of i "4*G*Suc n" D] iX cB(4) by linarith
              have a1: "i + 1 < max_snat LENGTH('l)" using iX cB(3) BM by linarith
              have a2: "D * i div S + w < max_snat LENGTH('l)" using riw BM by linarith
              let ?ri = "D * i div S" and ?rj = "D * (i + 1) div S"
              let ?Ta = "ttime (adv mass ps ?ri (0, 0))" and ?Tb = "ttime (adv mass ps ?rj (0, 0))"
                and ?Tc = "ttime (adv mass ps (?ri - w) (0, 0))" and ?Td = "ttime (adv mass ps (?ri + w) (0, 0))"
              have rd_lw: "tval (rread ?inc) = RLight (cnt ps ?ri) (cnt ps ?rj) (cnt ps (?ri - w)) (cnt ps (?ri + w))"
                  "ttime (rread ?inc) = ?tr + 9 + 4 + ?Ta + 4 + ?Tb + (1 + ?Tc) + 1 + ?Td + 4" if "w \<le> ?ri"
                using that pl(1,2) pf(1) ch by (cases stop; simp add: rread_def block_of_def inc_le_def adv0(1) del: mult_Suc_right)+
              have rd_ln: "tval (rread ?inc) = RLight (cnt ps ?ri) (cnt ps ?rj) 0 (cnt ps (?ri + w))"
                  "ttime (rread ?inc) = ?tr + 9 + 4 + ?Ta + 4 + ?Tb + 1 + ?Td + 4" if "\<not> w \<le> ?ri"
                using that pl(1,2) pf(1) ch by (cases stop; simp add: rread_def block_of_def inc_le_def adv0(1) del: mult_Suc_right)+
              have Cw: "?tr *m Kc + cost ''if'' 1 + blk_b1 + blk_cut + blk_rad + ?Ta *m Ka + blk_s1 + ?Tb *m Ka
                  + cost ''sub'' 1 + ?Tc *m Ka + blk_rh + ?Td *m Ka \<le> ttime (rread ?inc) *m Kd" if "w \<le> ?ri"
              proof -
                have "?tr *m Kc + cost ''if'' 1 + blk_b1 + blk_cut + blk_rad + ?Ta *m Ka + blk_s1 + ?Tb *m Ka
                    + cost ''sub'' 1 + ?Tc *m Ka + blk_rh + ?Td *m Ka
                    \<le> ?tr *m Kd + 6 *m Kd + 3 *m Kd + 4 *m Kd + ?Ta *m Kd + 4 *m Kd + ?Tb *m Kd
                    + 1 *m Kd + ?Tc *m Kd + 1 *m Kd + ?Td *m Kd"
                  by (intro acost_add_mono_nat hd costmult_mono_right KaKd Kdb Kp_blocks) simp_all
                also have "\<dots> = (?tr + 6 + 3 + 4 + ?Ta + 4 + ?Tb + 1 + ?Tc + 1 + ?Td) *m Kd"
                  by (simp only: costmult_add_left)
                also have "\<dots> \<le> ttime (rread ?inc) *m Kd" using rd_lw(2)[OF that] by (intro costmult_mono_left) simp
                finally show ?thesis .
              qed
              have Cn: "?tr *m Kc + cost ''if'' 1 + blk_b1 + blk_cut + blk_rad + ?Ta *m Ka + blk_s1 + ?Tb *m Ka
                  + blk_rh + ?Td *m Ka \<le> ttime (rread ?inc) *m Kd" if "\<not> w \<le> ?ri"
              proof -
                have "?tr *m Kc + cost ''if'' 1 + blk_b1 + blk_cut + blk_rad + ?Ta *m Ka + blk_s1 + ?Tb *m Ka
                    + blk_rh + ?Td *m Ka
                    \<le> ?tr *m Kd + 6 *m Kd + 3 *m Kd + 4 *m Kd + ?Ta *m Kd + 4 *m Kd + ?Tb *m Kd
                    + 1 *m Kd + ?Td *m Kd"
                  by (intro acost_add_mono_nat hd costmult_mono_right KaKd Kdb Kp_blocks) simp_all
                also have "\<dots> = (?tr + 6 + 3 + 4 + ?Ta + 4 + ?Tb + 1 + ?Td) *m Kd"
                  by (simp only: costmult_add_left)
                also have "\<dots> \<le> ttime (rread ?inc) *m Kd" using rd_ln(2)[OF that] by (intro costmult_mono_left) simp
                finally show ?thesis .
              qed
              show ?thesis
                apply (rule gwp_use_spec[OF RS[OF DiB]])
                apply hypsubst
                apply (refine_vcg \<open>-\<close>)
                apply (rule gwp_use_spec[OF A0])
                apply hypsubst
                apply (simp only: prod.case)
                apply (refine_vcg \<open>-\<close>)
                apply (rule gwp_use_spec[OF RS[OF Di1B]])
                apply hypsubst
                apply (refine_vcg \<open>-\<close>)
                apply (rule gwp_use_spec[OF A0])
                apply hypsubst
                apply (simp only: prod.case)
                apply (refine_vcg \<open>-\<close>)
                subgoal premises pw
                  apply (rule gwp_use_spec[OF A0])
                  apply hypsubst
                  apply (simp only: prod.case)
                  apply (refine_vcg \<open>-\<close>)
                  apply (rule gwp_use_spec[OF A0])
                  apply hypsubst
                  apply (simp only: prod.case)
                  apply (refine_vcg \<open>-\<close>)
                  apply (rule emb_leI)
                  subgoal using rd_lw(1)[OF pw(2)] by (simp add: zab_def)
                  apply (rule order_trans[OF _ lift_acost_mono[OF Cw[OF pw(2)]]])
                  unfolding blk_b1_def blk_cut_def blk_s1_def blk_rh_def lift_acost_propagate lift_acost_cost
                  apply sc_solve
                  by (simp add: sym_cost_simps lift_acost_zero)
                subgoal by assumption
                subgoal premises pn
                  apply (rule gwp_use_spec[OF A0])
                  apply hypsubst
                  apply (simp only: prod.case)
                  apply (refine_vcg \<open>-\<close>)
                  apply (rule emb_leI)
                  subgoal using rd_ln(1)[OF pn(2)] by (simp add: zab_def)
                  apply (rule order_trans[OF _ lift_acost_mono[OF Cn[OF pn(2)]]])
                  unfolding blk_b1_def blk_cut_def blk_s1_def blk_rh_def lift_acost_propagate lift_acost_cost
                  apply sc_solve
                  by (simp add: sym_cost_simps lift_acost_zero)
                subgoal using a1 a2 by simp
                done
            qed
            done
        qed
        subgoal premises pa
        proof -
          have cz: "choose_band L T G (\<lambda>i. wt i) n = Some (if heavy then Heavy_Block k else Light_Cut k i)"
            using ch pa rchoose_spec(1) by simp
          obtain k' where "block_of (if heavy then Heavy_Block k else Light_Cut k i) = k'" "k' < n"
            by (rule choose_band_parts[OF cz])
          then have kn: "k < n" by (cases heavy) (simp_all add: block_of_def)
          have "4*G*(k+1) \<le> 4*G*Suc n" using kn by simp
          then have b4: "4*G*(k+1) < max_snat LENGTH('l)" using cB(3) BM by linarith
          have "4*G \<le> 4*G*(k+1)" by simp
          then have b3: "4*G < max_snat LENGTH('l)" using b4 by linarith
          have b2: "k + 1 < max_snat LENGTH('l)" using kn cB(6) BM by linarith
          have b1: "4 < max_snat LENGTH('l)" using F(4) by linarith
          show ?thesis using b1 b2 b3 b4 by blast
        qed
        subgoal premises pn
        proof -
          have rd: "tval (rread ?inc) = RMore" "ttime (rread ?inc) = ?tr" using ch pn by (simp_all add: rread_def)
          have hn: "?tr *m Kc + cost ''if'' 1 \<le> ttime (rread ?inc) *m Kd" unfolding rd(2) by (rule hd)
          show ?thesis
            apply (rule emb_leI)
            subgoal using rd(1) by (simp add: zab_def)
            apply (rule order_trans[OF _ lift_acost_mono[OF hn]])
            unfolding lift_acost_propagate lift_acost_cost
            apply sc_solve
            by (simp add: sym_cost_simps lift_acost_zero)
        qed
        done
    qed
    done
qed


text \<open>The closed bound: the read runs within \<open>116q + 143\<close> steps of the counted reader, each
  paid by one \<open>Kd\<close>, so its cost is \<open>O(q)\<close> basic operations for the \<open>q\<close> stored records.\<close>

corollary wrread_spec:
  assumes P: "ps = map hrec pts" and V: "\<forall>x\<in>set pts. snd x < length mass"
    and C: "rconst B" and bt: "T < length btab" and fit: "(B + 8) * (B + 8) * (B + 8) < max_snat LENGTH('l::len2)"
    and fL: "24 * L < max_snat LENGTH('l)"
  shows "wrread TYPE('l) mass pts btab L T G n D S w stop ik
    \<le> SPECT (emb (\<lambda>x. tval (rread (if stop then Some (int ik) else None)) = zab x) (lift_acost ((116 * q + 143) *m Kd)))"
proof -
  let ?inc = "if stop then Some (int ik) else None"
  have T: "ttime (rread ?inc) *m Kd \<le> (116 * q + 143) *m Kd" using rread_spec(2) by (rule costmult_mono_left)
  have W: "wrread TYPE('l) mass pts btab L T G n D S w stop ik
      \<le> SPECT (emb (\<lambda>x. tval (rread ?inc) = zab x) (lift_acost (ttime (rread ?inc) *m Kd)))"
    using wrread_simr[OF P V C bt fit fL] by (simp only: simr_def)
  show ?thesis by (rule spec_weaken[OF W T])
qed

end

end
