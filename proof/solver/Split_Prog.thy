section \<open>The split of one piece\<close>
theory Split_Prog
  imports Mikan_Verified.Split_Center Mikan_Verified.Split_Arrays Mikan_Verified.Heavy_Search
begin

text \<open>
  \<open>split\<close> of \<open>Split_Model\<close> visits the vertices of the piece as centers. A center already in a
  core of either side is skipped. Otherwise \<open>center_trials\<close> runs its budget loop. An accepted
  side bans the core, adds its volume to the side's removed volume and keeps the pad; once a
  side has removed a quarter of the volume, its pads and the rest of the piece form the cover,
  in reverse order for incoming balls. If both sides are heavy, two full balls around the center
  give the heavy cover of three groups.

  Region membership and the two banned sets are arrays that are zero outside a split. The split
  sets them for the vertices of the piece and clears exactly those entries before returning,
  so no counter is needed. The heavy cover marks the incoming pad with 3, then its core and the
  outgoing core with 2; before that every mark is 0 or 1.

  A cover is an array of pieces \<open>((length, half), vertices)\<close>, each vertex array of exactly its
  length, so that the pieces can be passed on to the recursive calls unchanged.
\<close>

type_synonym cpiece = "(nat \<times> bool) \<times> nat list"

abbreviation "piece_assn \<equiv> (vid_assn \<times>\<^sub>a bool1_assn) \<times>\<^sub>a array_assn vid_assn"
abbreviation "cover_assn \<equiv> eoarray_assn piece_assn"

definition new_cover :: "nat \<Rightarrow> (cpiece option list, ecost) nrest" where
  "new_cover n = mop_oarray_new n"

definition centry :: "nat list \<times> bool \<Rightarrow> cpiece" where
  "centry x = ((length (fst x), snd x), fst x)"

subsection \<open>Accepting a light core\<close>

definition accept_side where
  "accept_side pv cn pn k r pads ban mass quarter = doN {
     ban \<leftarrow> mark_prefix pv cn ban 1;
     w \<leftarrow> volume_prefix pv cn mass;
     pad \<leftarrow> copy_prefix pv pn;
     pads \<leftarrow> mop_oarray_upd pads k ((pn, False), pad);
     ASSERT (k + 1 < max_snat 64);
     k \<leftarrow> SPECc2 ''add'' (+) k 1;
     ASSERT (r + w < max_snat 64);
     r \<leftarrow> SPECc2 ''add'' (+) r w;
     full \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) quarter r;
     RETURN (k, r, pads, ban, full)
   }"

type_synonym split_state = "nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> nat \<times> cpiece option list \<times> cpiece option list
  \<times> nat list \<times> nat list \<times> int list \<times> nat list \<times> nat"

definition split_cond :: "nat \<Rightarrow> split_state \<Rightarrow> (bool, ecost) nrest" where
  "split_cond n = (\<lambda>(i,out,_). doN {
     live \<leftarrow> SPECc2 ''icmp_eq'' (=) out 0;
     MIf live (SPECc2 ''icmp_slt'' (<) i n) (RETURN False)
   })"

definition split_visit where
  "split_visit N st0 to0 eid0 st1 to1 eid1 cst mass d mem S L T fuel quarter c i hc k0 k1 r0 r1 pads0 pads1 ban0 ban1 lab seen e = doN {
     (res,lab,seen,e,pv,cn,pn) \<leftarrow> center_trials N st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 c S L T fuel lab seen e;
     acc0 \<leftarrow> SPECc2 ''icmp_eq'' (=) res 1;
     MIf acc0 (doN {
       (k0,r0,pads0,ban0,full) \<leftarrow> accept_side pv cn pn k0 r0 pads0 ban0 mass quarter;
       out \<leftarrow> MIf full (RETURN 1) (RETURN 0);
       RETURN (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)
     }) (doN {
       acc1 \<leftarrow> SPECc2 ''icmp_eq'' (=) res 2;
       MIf acc1 (doN {
         (k1,r1,pads1,ban1,full) \<leftarrow> accept_side pv cn pn k1 r1 pads1 ban1 mass quarter;
         out \<leftarrow> MIf full (RETURN 2) (RETURN 0);
         RETURN (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)
       }) (doN {
         heavy \<leftarrow> SPECc2 ''icmp_eq'' (=) res 3;
         MIf heavy (RETURN (i,3::nat,c,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e))
           (RETURN (i,4,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e))
       })
     })
   }"

definition split_step where
  "split_step N st0 to0 eid0 st1 to1 eid1 cst mass d mem S L T fuel quarter vs =
    (\<lambda>(i,out::nat,hc::nat,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e). doN {
       c \<leftarrow> mop_array_nth vs i;
       b0 \<leftarrow> mop_array_nth ban0 c;
       b1 \<leftarrow> mop_array_nth ban1 c;
       x0 \<leftarrow> SPECc2 ''icmp_eq'' (=) b0 1;
       x1 \<leftarrow> SPECc2 ''icmp_eq'' (=) b1 1;
       skip \<leftarrow> SPECc2 ''or'' (\<or>) x0 x1;
       ASSERT (i + 1 < max_snat 64);
       i \<leftarrow> SPECc2 ''add'' (+) i 1;
       MIf skip (RETURN (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e))
         (split_visit N st0 to0 eid0 st1 to1 eid1 cst mass d mem S L T fuel quarter c i hc k0 k1 r0 r1 pads0 pads1 ban0 ban1 lab seen e)
     })"

subsection \<open>Assembling a cover\<close>

definition drop_pads where
  "drop_pads pads k = doN {
     pads \<leftarrow> for_loop 0 k (\<lambda>j pads. doN { (x, pads) \<leftarrow> mop_oarray_extract pads j; RETURN pads }) pads;
     mop_oarray_free pads
   }"

definition light_cover0 where
  "light_cover0 vs n ban pads k = doN {
     (cnt,rest) \<leftarrow> filter_marked vs n ban 1 1 False;
     ASSERT (k + 1 < max_snat 64);
     sz \<leftarrow> SPECc2 ''add'' (+) k 1;
     cover \<leftarrow> new_cover sz;
     (pads,cover) \<leftarrow> for_loop 0 k (\<lambda>j (pads,cover). doN {
       (x, pads) \<leftarrow> mop_oarray_extract pads j;
       cover \<leftarrow> mop_oarray_upd cover j x;
       RETURN (pads,cover)
     }) (pads,cover);
     cover \<leftarrow> mop_oarray_upd cover k ((cnt,False),rest);
     mop_oarray_free pads;
     RETURN (cover,sz)
   }"

definition light_cover1 where
  "light_cover1 vs n ban pads k = doN {
     (cnt,rest) \<leftarrow> filter_marked vs n ban 1 1 False;
     ASSERT (k + 1 < max_snat 64);
     sz \<leftarrow> SPECc2 ''add'' (+) k 1;
     cover \<leftarrow> new_cover sz;
     cover \<leftarrow> mop_oarray_upd cover 0 ((cnt,False),rest);
     (pads,cover) \<leftarrow> for_loop 0 k (\<lambda>j (pads,cover). doN {
       ASSERT (j + 1 < max_snat 64);
       dst \<leftarrow> SPECc2 ''add'' (+) j 1;
       ASSERT (dst \<le> k);
       src \<leftarrow> SPECc2 ''sub'' (-) k dst;
       (x, pads) \<leftarrow> mop_oarray_extract pads src;
       cover \<leftarrow> mop_oarray_upd cover dst x;
       RETURN (pads,cover)
     }) (pads,cover);
     mop_oarray_free pads;
     RETURN (cover,sz)
   }"

definition heavy_side where
  "heavy_side n st to eid cst mass cap e mem ban hc T lab seen d h = doN {
     (lab,seen,e,pk,pv,q,stop,ik) \<leftarrow> split_ball_prog n st to eid cst mass cap e mem 1 ban 2 hc T lab seen;
     (fl,core,pad) \<leftarrow> heavy_search pk pv mass q d h T;
     RETURN (lab,seen,e,pv,q,core,pad)
   }"

definition heavy_groups where
  "heavy_groups pv op oc pv' ic ip ban0 ban1 vs n = doN {
     ban1 \<leftarrow> mark_prefix pv' ip ban1 3;
     ban1 \<leftarrow> mark_prefix pv' ic ban1 2;
     ban0 \<leftarrow> mark_prefix pv oc ban0 2;
     (c0,g0) \<leftarrow> filter_marked pv op ban1 2 2 False;
     (c1,g1) \<leftarrow> filter_marked pv op ban1 2 3 True;
     (c2,g2) \<leftarrow> filter_marked vs n ban0 2 2 False;
     cover \<leftarrow> new_cover 3;
     cover \<leftarrow> mop_oarray_upd cover 0 ((c0,False),g0);
     cover \<leftarrow> mop_oarray_upd cover 1 ((c1,True),g1);
     cover \<leftarrow> mop_oarray_upd cover 2 ((c2,False),g2);
     RETURN (cover,ban0,ban1)
   }"

definition heavy_split where
  "heavy_split N st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 L T vs n hc lab seen e = doN {
     r \<leftarrow> SPECc2 ''udiv'' (div) d (32::nat);
     cap \<leftarrow> shell_key r;
     ASSERT (384 * L < max_snat 64);
     h \<leftarrow> SPECc2 ''mul'' (*) (384::nat) L;
     (lab,seen,e,pv,q,oc,op) \<leftarrow> heavy_side N st0 to0 eid0 cst mass cap e mem ban0 hc T lab seen d h;
     (lab,seen,e,pv',q',ic,ip) \<leftarrow> heavy_side N st1 to1 eid1 cst mass cap e mem ban1 hc T lab seen d h;
     (cover,ban0,ban1) \<leftarrow> heavy_groups pv op oc pv' ic ip ban0 ban1 vs n;
     RETURN (cover,3::nat,ban0,ban1,lab,seen,e)
   }"

definition split_finish where
  "split_finish N st0 to0 eid0 st1 to1 eid1 cst mass d mem L T vs n out hc k0 k1 pads0 pads1 ban0 ban1 lab seen e = doN {
     is1 \<leftarrow> SPECc2 ''icmp_eq'' (=) out (1::nat);
     MIf is1 (doN {
         (cover,nc) \<leftarrow> light_cover0 vs n ban0 pads0 k0;
         drop_pads pads1 k1;
         RETURN (True,cover,nc,ban0,ban1,lab,seen,e)
       }) (doN {
         is2 \<leftarrow> SPECc2 ''icmp_eq'' (=) out 2;
         MIf is2 (doN {
           (cover,nc) \<leftarrow> light_cover1 vs n ban1 pads1 k1;
           drop_pads pads0 k0;
           RETURN (True,cover,nc,ban0,ban1,lab,seen,e)
         }) (doN {
           drop_pads pads0 k0;
           drop_pads pads1 k1;
           is3 \<leftarrow> SPECc2 ''icmp_eq'' (=) out 3;
           MIf is3 (doN {
             (cover,nc,ban0,ban1,lab,seen,e) \<leftarrow> heavy_split N st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 L T vs n hc lab seen e;
             RETURN (True,cover,nc,ban0,ban1,lab,seen,e)
           }) (doN {
             cover \<leftarrow> new_cover 0;
             RETURN (False,cover,0,ban0,ban1,lab,seen,e)
           })
         })
       })
   }"

definition split_clear where
  "split_clear vs n mem ban0 ban1 = doN {
     mem \<leftarrow> mark_prefix vs n mem 0;
     ban0 \<leftarrow> mark_prefix vs n ban0 0;
     ban1 \<leftarrow> mark_prefix vs n ban1 0;
     RETURN (mem,ban0,ban1)
   }"

definition split_prog where
  "split_prog N st0 to0 eid0 st1 to1 eid1 cst mass L S vs n d mem ban0 ban1 lab seen e = doN {
     T \<leftarrow> volume_prefix vs n mass;
     lg \<leftarrow> log2_iter T;
     ASSERT (lg + 3 < max_snat 64);
     fuel \<leftarrow> SPECc2 ''add'' (+) lg 3;
     ASSERT (T + 3 < max_snat 64);
     t3 \<leftarrow> SPECc2 ''add'' (+) T 3;
     quarter \<leftarrow> SPECc2 ''udiv'' (div) t3 4;
     mem \<leftarrow> mark_prefix vs n mem 1;
     pads0 \<leftarrow> new_cover n;
     pads1 \<leftarrow> new_cover n;
     (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (split_cond n)
       (split_step N st0 to0 eid0 st1 to1 eid1 cst mass d mem S L T fuel quarter vs)
       (0,0,0,0,0,0,0,pads0,pads1,ban0,ban1,lab,seen,e);
     (ok,cover,nc,ban0,ban1,lab,seen,e) \<leftarrow> split_finish N st0 to0 eid0 st1 to1 eid1 cst mass d mem L T vs n out hc
        k0 k1 pads0 pads1 ban0 ban1 lab seen e;
     (mem,ban0,ban1) \<leftarrow> split_clear vs n mem ban0 ban1;
     RETURN (ok,cover,nc,mem,ban0,ban1,lab,seen,e)
   }"

subsection \<open>Correctness of the assembly steps\<close>

lemma wfR2_row_loop: "wfR2 c \<Longrightarrow> wfR2 (row_loop_cost k c)"
  by (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def wfR2_costmult)

lemma sum_credits_zero: "Sum_any (the_acost (0::(string,nat) acost)) = 0"
  by (simp add: zero_acost_def)

lemmas credit_sums = sum_credits_zero sum_credits_add sum_credits_mult sum_credits_single wfR2_add wfR2_cost wfR2_costmult
  wfR2_zero row_loop_credits wfR2_row_loop

method credits_sum = (rule ecredits_trans, (rule ecredits_sum_le | rule order_refl | rule zero_le_ecredits
  | rule atom_le_ecredits | (rule lift_le_ecredits, (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def; fail)))+)

lemma accept_side_correct:
  assumes p: "cn \<le> pn" "pn \<le> length pv" "pn < max_snat 64"
    and inb: "\<forall>x\<in>set (take cn pv). x < length ban \<and> x < length mass"
    and k: "k < length pads" "pads ! k = None" "k + 1 < max_snat 64"
    and fit: "r + sum_list (map (\<lambda>x. mass ! x) (take cn pv)) < max_snat 64"
  defines "w \<equiv> sum_list (map (\<lambda>x. mass ! x) (take cn pv))"
  shows "accept_side pv cn pn k r pads ban mass quarter \<le> SPECT (emb (\<lambda>res. res = (k + 1, r + w,
      pads[k := Some ((pn,False), take pn pv)], fold (\<lambda>x a. a[x := 1]) (take cn pv) ban, quarter \<le> r + w))
    (ecredits (26 * pn + 20)))"
proof -
  have cn: "cn \<le> length pv" "cn < max_snat 64" using p by simp_all
  have pn: "pn < max_snat 64" using p by simp
  have w: "w < max_snat 64" using fit by (simp add: w_def)
  note mark = mark_prefix_correct[OF cn, of ban 1] inb
  note vol = volume_prefix_correct[OF cn, of mass] inb
  note copy = copy_prefix_correct[OF p(2) pn]
  have mk: "mark_prefix pv cn ban 1 \<le> SPECT (emb (\<lambda>a. a = fold (\<lambda>x a. a[x := 1]) (take cn pv) ban)
      (lift_acost (row_loop_cost cn mark_charge)))" using mark by simp
  have vl: "volume_prefix pv cn mass \<le> SPECT (emb (\<lambda>v. v = w) (lift_acost (row_loop_cost cn volume_charge)))"
    using vol fit w unfolding w_def by simp
  show ?thesis unfolding accept_side_def SPECc2_def mop_oarray_upd_def mop_eo_set_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF mk] gwp_use_spec[OF vl] gwp_use_spec[OF copy])
    apply (rule emb_leI)
    subgoal by simp
    subgoal
      apply credits_sum
      using p by (simp only: credit_sums; simp add: algebra_simps)
    using k fit by (simp_all add: w_def)
qed

lemma drop_pads_correct:
  fixes pads :: "'a option list"
  assumes k: "k \<le> length pads" "k < max_snat 64" and some: "\<forall>j<k. pads ! j \<noteq> None"
    and none: "\<forall>j<length pads. k \<le> j \<longrightarrow> pads ! j = None"
  shows "drop_pads pads k \<le> SPECT (emb (\<lambda>_. True) (ecredits (6 * k + 3)))"
proof -
  let ?I = "\<lambda>j (xs::'a option list). length xs = length pads \<and> (\<forall>i<length pads. xs ! i = (if i < j then None else pads ! i))"
  have loop: "for_loop 0 k (\<lambda>j pads. doN { (x, pads) \<leftarrow> mop_oarray_extract pads j; RETURN pads }) pads
     \<le> SPECT (emb (?I k) (lift_acost (row_loop_cost k mop_array_nth_cost)))"
  proof (rule row_loop_rule[OF k(2), where I="?I"])
    fix j xs assume j: "j < k" and I: "?I j xs"
    have jl: "j < length xs" "xs ! j \<noteq> None" using I j k(1) some by auto
    show "doN { (x, pads) \<leftarrow> mop_oarray_extract xs j; RETURN pads } \<le> SPECT (emb (?I (Suc j)) (lift_acost mop_array_nth_cost))"
      unfolding mop_oarray_extract_def mop_eo_extract_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using jl I by (auto simp: emb'_def nth_list_update less_Suc_eq)
  qed (auto simp: wfR2_add)
  show ?thesis unfolding drop_pads_def mop_oarray_free_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop])
    subgoal
      apply (rule emb_leI, simp)
      apply credits_sum
      by (simp only: credit_sums; simp)
    subgoal using none by (auto simp: set_conv_nth)
    done
qed



abbreviation "lpiece p \<equiv> Some ((length p, False), p)"

lemma filter_all:
  fixes ban :: "nat list" and a b :: nat
  assumes "n = length vs" "n < max_snat 64" "\<forall>x\<in>set vs. x < length ban"
  shows "filter_marked vs n ban a b inside \<le> SPECT (emb (\<lambda>r. r = (length (filter (keep_of ban a b inside) vs),
      filter (keep_of ban a b inside) vs)) (ecredits (35 * n + 11)))"
proof -
  have f: "filter_marked vs n ban a b inside \<le> SPECT (emb (\<lambda>r. r = (length (filter (keep_of ban a b inside) vs),
      filter (keep_of ban a b inside) vs)) (lift_acost (filter_cost n (length (filter (keep_of ban a b inside) vs)))))"
    using filter_marked_correct[of n vs ban a b inside] assms by simp
  have l: "length (filter (keep_of ban a b inside) vs) \<le> n" using assms(1) by simp
  show ?thesis
    apply (rule spec_to_credits[OF f])
     apply (simp add: filter_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def)
    unfolding filter_cost_def using l by (simp only: credit_sums; simp)
qed

lemma light_cover0_correct:
  fixes ban :: "nat list" and pl :: "nat list list"
  assumes vs: "n = length vs" "n < max_snat 64" and inb: "\<forall>x\<in>set vs. x < length ban"
    and pads: "pads = map lpiece pl @ replicate (length pads - length pl) None" "length pl \<le> length pads"
    and k: "k = length pl" "k + 1 < max_snat 64"
  defines "rest \<equiv> filter (keep_of ban 1 1 False) vs"
  shows "light_cover0 vs n ban pads k \<le> SPECT (emb (\<lambda>(cover, sz). sz = k + 1 \<and> cover = map lpiece (pl @ [rest]))
    (ecredits (35 * n + 9 * k + 25)))"
proof -
  let ?I = "\<lambda>j (ps::cpiece option list, cv::cpiece option list). length ps = length pads
     \<and> (\<forall>i<length pads. ps ! i = (if i < j then None else pads ! i))
     \<and> cv = map lpiece (take j pl) @ replicate (k + 1 - j) None"
  obtain R where pr: "pads = map lpiece pl @ replicate R None" using pads(1) by blast
  have pj: "pads ! j = lpiece (pl ! j)" if "j < k" for j
    using that k(1) by (simp add: pr nth_append)
  have pn: "pads ! j = None" if "k \<le> j" "j < length pads" for j
    using that k(1) by (simp add: pr nth_append)
  have loop: "for_loop 0 k (\<lambda>j (pads,cover). doN {
       (x, pads) \<leftarrow> mop_oarray_extract pads j; cover \<leftarrow> mop_oarray_upd cover j x; RETURN (pads,cover) })
       (pads, replicate (k + 1) None)
     \<le> SPECT (emb (?I k) (lift_acost (row_loop_cost k (mop_array_nth_cost + mop_array_upd_cost))))"
  proof (rule row_loop_rule[where I="?I"])
    show "k < max_snat 64" using k by simp
    show "?I 0 (pads, replicate (k + 1) None)" by simp
    fix j st assume j: "j < k" and I: "?I j st"
    obtain ps cv where st: "st = (ps,cv)" by (cases st)
    have I': "length ps = length pads" "\<forall>i<length pads. ps ! i = (if i < j then None else pads ! i)"
      "cv = map lpiece (take j pl) @ replicate (k + 1 - j) None" using I by (simp_all add: st)
    have jl: "j < length pads" using j k pads(2) by simp
    have psj: "ps ! j = lpiece (pl ! j)" using I'(2) jl pj[OF j] by simp
    have cvj: "j < length cv" "cv ! j = None" using I'(3) j k(1) by (simp_all add: nth_append min_def)
    have kj: "k + 1 - j = Suc (k - j)" using j by simp
    have r: "replicate (k + 1 - j) None = None # replicate (k - j) (None :: cpiece option)"
      by (simp only: kj replicate_Suc)
    have lt: "length (map lpiece (take j pl)) = j" using j k(1) by simp
    have u: "(xs @ None # rest)[length xs := y] = xs @ y # rest" for xs rest :: "cpiece option list" and y
      by (simp add: list_update_append)
    have upd: "cv[j := lpiece (pl ! j)] = map lpiece (take (Suc j) pl) @ replicate (k + 1 - Suc j) None"
      unfolding I'(3) r using u[of "map lpiece (take j pl)" "replicate (k - j) None" "lpiece (pl ! j)"] lt j k(1)
      by (simp add: take_Suc_conv_app_nth)
    show "(case st of (pads,cover) \<Rightarrow> doN { (x, pads) \<leftarrow> mop_oarray_extract pads j;
        cover \<leftarrow> mop_oarray_upd cover j x; RETURN (pads,cover) })
      \<le> SPECT (emb (?I (Suc j)) (lift_acost (mop_array_nth_cost + mop_array_upd_cost)))"
      unfolding st prod.case mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      by ((rule emb_leI, (use I' psj cvj upd jl in \<open>auto simp: nth_list_update less_Suc_eq\<close>; fail),
          (simp add: lift_acost_propagate lift_acost_cost, sc_solve, simp add: one_enat_def))
        | (use I' psj cvj jl in simp; fail))+
  qed simp
  note filt = filter_all[OF vs inb, of 1 1 False]
  have fin: "cv[k := Some ((length rest, False), rest)] = map lpiece (pl @ [rest])" "set ps \<subseteq> {None}"
    if "?I k (ps, cv)" for ps cv
  proof -
    have cv: "cv = map lpiece pl @ [None]" using that k(1) by simp
    show "cv[k := Some ((length rest, False), rest)] = map lpiece (pl @ [rest])"
      using k(1) by (simp add: cv list_update_append)
    have "\<forall>i<length ps. ps ! i = None" using that pn k(1) by auto
    then show "set ps \<subseteq> {None}" by (auto simp: in_set_conv_nth)
  qed
  have cvk: "k < length cv \<and> cv ! k = None" if "?I k (ps, cv)" for ps cv using that k(1) by (simp add: nth_append)
  show ?thesis unfolding light_cover0_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF filt])
    subgoal premises F for fr
      unfolding F prod.case SPECc2_def new_cover_def mop_oarray_new_def mop_olist_new_def
      apply (refine_vcg \<open>-\<close>)
      apply (rule gwp_use_spec[OF loop])
      subgoal for st
        apply (cases st)
        apply (simp only: prod.case mop_oarray_upd_def mop_eo_set_def mop_oarray_free_def)
        apply (refine_vcg \<open>-\<close>)
        apply ((rule emb_leI, (use fin in \<open>simp add: rest_def\<close>; fail),
            (credits_sum, simp add: credit_sums))
          | (use cvk fin in \<open>simp add: rest_def\<close>; fail))+
        done
      using k by simp_all
    done
qed

lemma light_cover1_correct:
  fixes ban :: "nat list" and pl :: "nat list list"
  assumes vs: "n = length vs" "n < max_snat 64" and inb: "\<forall>x\<in>set vs. x < length ban"
    and pads: "pads = map lpiece pl @ replicate (length pads - length pl) None" "length pl \<le> length pads"
    and k: "k = length pl" "k + 1 < max_snat 64"
  defines "rest \<equiv> filter (keep_of ban 1 1 False) vs"
  shows "light_cover1 vs n ban pads k \<le> SPECT (emb (\<lambda>(cover, sz). sz = k + 1 \<and> cover = map lpiece (rev (pl @ [rest])))
    (ecredits (35 * n + 11 * k + 25)))"
proof -
  let ?r = "lpiece rest"
  let ?I = "\<lambda>j (ps::cpiece option list, cv::cpiece option list). length ps = length pads
     \<and> (\<forall>i<length pads. ps ! i = (if k - j \<le> i \<and> i < k then None else pads ! i))
     \<and> cv = ?r # map lpiece (take j (rev pl)) @ replicate (k - j) None"
  obtain R where pr: "pads = map lpiece pl @ replicate R None" using pads(1) by blast
  have pj: "pads ! j = lpiece (pl ! j)" if "j < k" for j
    using that k(1) by (simp add: pr nth_append)
  have pn: "pads ! j = None" if "k \<le> j" "j < length pads" for j
    using that k(1) by (simp add: pr nth_append)
  have loop: "for_loop 0 k (\<lambda>j (pads,cover). doN {
       ASSERT (j + 1 < max_snat 64); dst \<leftarrow> SPECc2 ''add'' (+) j 1; ASSERT (dst \<le> k);
       src \<leftarrow> SPECc2 ''sub'' (-) k dst; (x, pads) \<leftarrow> mop_oarray_extract pads src;
       cover \<leftarrow> mop_oarray_upd cover dst x; RETURN (pads,cover) })
       (pads, (replicate (k + 1) None)[0 := ?r])
     \<le> SPECT (emb (?I k) (lift_acost (row_loop_cost k (Abstract_Cost.cost ''add'' 1 + Abstract_Cost.cost ''sub'' 1
        + mop_array_nth_cost + mop_array_upd_cost))))"
  proof (rule row_loop_rule[where I="?I"])
    show "k < max_snat 64" using k by simp
    show "?I 0 (pads, (replicate (k + 1) None)[0 := ?r])" by auto
    fix j st assume j: "j < k" and I: "?I j st"
    obtain ps cv where st: "st = (ps,cv)" by (cases st)
    have I': "length ps = length pads" "\<forall>i<length pads. ps ! i = (if k - j \<le> i \<and> i < k then None else pads ! i)"
      "cv = ?r # map lpiece (take j (rev pl)) @ replicate (k - j) None" using I by (simp_all add: st)
    have jl: "k - Suc j < length pads" using j k pads(2) by simp
    have src: "ps ! (k - Suc j) = lpiece (pl ! (k - Suc j))" using I'(2) jl pj[of "k - Suc j"] j by simp
    have rv: "rev pl ! j = pl ! (k - Suc j)" using j k(1) by (simp add: rev_nth)
    have kj: "k - j = Suc (k - Suc j)" using j by simp
    have r: "replicate (k - j) None = None # replicate (k - Suc j) (None :: cpiece option)"
      by (simp only: kj replicate_Suc)
    have lt: "length (?r # map lpiece (take j (rev pl))) = Suc j" using j k(1) by simp
    have u: "(xs @ None # rest')[length xs := y] = xs @ y # rest'" for xs rest' :: "cpiece option list" and y
      by (simp add: list_update_append)
    have cvj: "Suc j < length cv" "cv ! Suc j = None" using I'(3) j k(1) by (simp_all add: r nth_append)
    have upd: "cv[Suc j := lpiece (pl ! (k - Suc j))] = ?r # map lpiece (take (Suc j) (rev pl)) @ replicate (k - Suc j) None"
      unfolding I'(3) r using u[of "?r # map lpiece (take j (rev pl))" "replicate (k - Suc j) None" "lpiece (pl ! (k - Suc j))"] lt j k(1) rv
      by (simp add: take_Suc_conv_app_nth)
    show "(case st of (pads,cover) \<Rightarrow> doN {
       ASSERT (j + 1 < max_snat 64); dst \<leftarrow> SPECc2 ''add'' (+) j 1; ASSERT (dst \<le> k);
       src \<leftarrow> SPECc2 ''sub'' (-) k dst; (x, pads) \<leftarrow> mop_oarray_extract pads src;
       cover \<leftarrow> mop_oarray_upd cover dst x; RETURN (pads,cover) })
      \<le> SPECT (emb (?I (Suc j)) (lift_acost (Abstract_Cost.cost ''add'' 1 + Abstract_Cost.cost ''sub'' 1
        + mop_array_nth_cost + mop_array_upd_cost)))"
      unfolding st prod.case mop_oarray_extract_def mop_eo_extract_def mop_oarray_upd_def mop_eo_set_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      by ((rule emb_leI, (use I' src cvj upd jl j in \<open>auto simp: nth_list_update\<close>; fail),
          (simp add: lift_acost_propagate lift_acost_cost, sc_solve, simp add: one_enat_def))
        | (use I' src cvj jl j k in simp; fail))+
  qed simp
  note filt = filter_all[OF vs inb, of 1 1 False]
  have fin: "cv = map lpiece (rev (pl @ [rest]))" "set ps \<subseteq> {None}" if "?I k (ps, cv)" for ps cv
  proof -
    show "cv = map lpiece (rev (pl @ [rest]))" using that k(1) by simp
    have "\<forall>i<length ps. ps ! i = None" using that pn k(1) by auto
    then show "set ps \<subseteq> {None}" by (auto simp: in_set_conv_nth)
  qed
  show ?thesis unfolding light_cover1_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF filt])
    subgoal premises F for fr
      unfolding F prod.case SPECc2_def new_cover_def mop_oarray_new_def mop_olist_new_def mop_oarray_upd_def mop_eo_set_def
      apply (refine_vcg \<open>-\<close>)
      apply (rule gwp_use_spec[OF loop[unfolded rest_def SPECc2_def mop_oarray_upd_def mop_eo_set_def]])
      subgoal for st
        apply (cases st)
        apply (simp only: prod.case mop_oarray_free_def)
        apply (refine_vcg \<open>-\<close>)
        apply ((rule emb_leI, (use fin in \<open>simp add: rest_def\<close>; fail),
            (credits_sum, simp add: credit_sums))
          | (use fin in \<open>simp add: rest_def\<close>; fail))+
        done
      using k by simp_all
    done
qed


lemma fold_mark_nth:
  "v < length arr \<Longrightarrow> fold (\<lambda>x a. a[x := c]) xs arr ! v = (if v \<in> set xs then c else arr ! v)"
proof (induction xs arbitrary: arr)
  case (Cons x xs)
  have l: "v < length (arr[x := c])" using Cons.prems by simp
  show ?case using Cons.IH[OF l] Cons.prems by (cases "x = v") (auto simp: nth_list_update)
qed simp

lemma fold_mark_length[simp]: "length (fold (\<lambda>x a. a[x := c]) xs arr) = length arr"
  by (induction xs arbitrary: arr) simp_all

lemma (in hshells) hsearch_counts:
  assumes "hsearch j = Some (cn, pn)"
  shows "cn \<le> pn" "pn \<le> length pts"
proof -
  obtain i where i: "cn = hcnt (i - 1)" "pn = hcnt i" using hsearch_some[OF assms] by blast
  obtain zs where "upto (hrad i) pts = upto (hrad (i - 1)) pts @ zs"
    using upto_mono[OF hrad_mono[of "i - 1" i]] by auto
  then show "cn \<le> pn" using i by (simp add: hcnt_def)
  show "pn \<le> length pts" using i by (simp add: hcnt_def upto_def length_takeWhile_le)
qed

context split_call
begin

abbreviation "split_fit \<equiv> trial_fit T \<and> T + T < max_snat 64"
abbreviation "mem_marks mem \<equiv> length mem = N \<and> (\<forall>v<N. mem ! v = (if v \<in> P then 1 else 0))"

abbreviation "heavy_marks_ok ban \<equiv> length ban = N \<and> (\<forall>v<N. ban ! v \<le> 1)"

lemma ball_amortised:
  assumes m: "marks_ok (lab,seen,e)" and c: "c < N" and cls: "length mem = N" "length ban = N"
      "\<forall>v<N. (v \<in> P) \<longleftrightarrow> mem!v = 1 \<and> ban!v \<noteq> 2"
    and range: "N < 2^62" "length (sto s) < 2^62" "int (d div 32) < 2^62" "\<forall>i<length cst. \<bar>cst!i\<bar> < 2^62" "Suc T < 2^62"
    and s: "s = 0 \<or> s = 1"
  shows "split_ball_prog N (sst s) (sto s) (seid s) cst mass (int (d div 32)) e mem 1 ban 2 c T lab seen \<le>
    SPECT (emb' (\<lambda>r. (case r of (ls,ms,t,pk,pv,pn,stop,ik) \<Rightarrow>
        ball s (\<lambda>u. u \<in> P) (int (d div 32)) T c (lab,seen,e) = ((ls,ms,t), hlist pk pv pn, if stop then Some ik else None)
        \<and> marks_ok (ls,ms,t) \<and> pn \<le> T \<and> length pv = Suc T \<and> length pk = Suc T)
      \<and> fst (snd (snd r)) \<le> e + 8 + 156 * Suc T * cH T)
      (\<lambda>r. ecredits (e + 8 + 156 * Suc T * cH T - fst (snd (snd r)))))"
proof -
  have pos: "0 \<le> int (d div 32)" by simp
  note run = split_ball_prog_correct[OF m c pos cls range]
  interpret Bs: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>_. True" mass c 0 0
    by unfold_locales (use side_csr c in auto)
  have ep: "N < epoch_last" "e \<le> epoch_last" using range m by (simp_all add: marks_ok_def)
  note credit = Bs.split_ball_credit_bound[OF ep, of T]
  have inl: "in_llvm (renew_cost N e + bsearch.ball_cost T)"
    by (simp add: renew_cost_def Bs.ball_cost_def Bs.bpop_charge_def Bs.bedge_charge_def
      Bs.bcond_cost_def Bs.bbody_fix_def settle_fix_def for_exit_cost_def for_it_cost_def pop_cost_def
      down_iter_cost_def down_body_cost_def swap_cost_def Bs.brelax_cost_def Bs.brelax_fix_def push_cost_def
      up_iter_cost_def up_body_cost_def Let_def)
  have wf: "wfR2 (renew_cost N e + bsearch.ball_cost T)" by (rule in_llvm_wfR2[OF inl])
  show ?thesis
  proof (rule spec_to_amortised[OF run inl])
    fix r assume q: "case r of (ls,ms,t,pk,pv,pn,stop,ik) \<Rightarrow>
        ball s (\<lambda>u. u \<in> P) (int (d div 32)) T c (lab,seen,e) = ((ls,ms,t), hlist pk pv pn, if stop then Some ik else None)
        \<and> marks_ok (ls,ms,t) \<and> pn \<le> T \<and> length pv = Suc T \<and> length pk = Suc T"
    then have "fst (snd (snd r)) = (if e = epoch_last then 1 else Suc e)"
      by (auto split: prod.splits dest: ball_epoch)
    moreover have "Sum_any (the_acost (renew_cost N e + bsearch.ball_cost T + Abstract_Cost.cost ''store'' 1))
        = Sum_any (the_acost (renew_cost N e + bsearch.ball_cost T)) + 1"
      by (simp only: sum_credits_add[OF wf wfR2_cost] sum_credits_single)
    ultimately show "Sum_any (the_acost (renew_cost N e + bsearch.ball_cost T)) + fst (snd (snd r))
        \<le> e + 8 + 156 * Suc T * cH T" using credit by simp
  qed
qed

end



context split_graph
begin

lemma n_le_T: "length vs \<le> T"
proof -
  have mpos: "1 \<le> mass ! v" if "v \<in> P" for v using mdeg[of v] that PN by force
  have "length vs = sum_list (map (\<lambda>v. 1::nat) vs)" by (simp add: sum_list_triv)
  also have "\<dots> \<le> T" unfolding T_def vol_def by (rule sum_list_mono) (use mpos in \<open>auto simp: P_def\<close>)
  finally show ?thesis .
qed

lemma accept_facts:
  assumes m: "marks_ok m" and cP: "c \<in> P" "c \<notin> B0" "c \<notin> B1"
    and run: "center_schedule (bits T + 2) False False 1 c B0 B1 m = ((Accept s core pad, z), fb, spent)"
  defines "B \<equiv> if s = 0 then B0 else B1"
  shows "2 * spent \<le> 13 * vol core" "distinct core" "set core \<subseteq> P - B" "set pad \<subseteq> P - B"
    "24 * vol pad \<le> 25 * vol core" "length pad \<le> vol pad" "1 \<le> vol core" "s = 0 \<or> s = 1" "marks_ok z"
    "distinct pad"
proof -
  have cN: "c < N" using cP PN by auto
  note cb = center_core_budget[OF m cP run]
  show "2 * spent \<le> 13 * vol core" "distinct core" "set core \<subseteq> P - B" using cb by (simp_all add: B_def)
  have accept: "try_center (bits T + 2) False False 1 c B0 B1 m = (Accept s core pad, z)"
    using center_schedule_result[of "bits T + 2" False False 1 c B0 B1 m] run by (simp only: fst_conv)
  obtain b' cn pn pts y where res: "marks_ok y" "s = 0 \<or> s = 1" "sh_light s B b' c y = (Light cn pn, pts, z)"
    "core = map snd (take cn pts)" "pad = map snd (take pn pts)"
    using try_accept[OF cN cP(1) dvs PN Tl m accept] unfolding B_def by blast
  show "s = 0 \<or> s = 1" by (rule res(2))
  have open_c: "c \<notin> B" using cP res(2) by (auto simp: B_def)
  note light = sh_light_light[OF res(1) cN cP(1) open_c PN res(3), folded res(4,5)]
  note ls = light_sets[OF res(1) cP(1) open_c res(3), folded res(4,5)]
  show "set pad \<subseteq> P - B" using light by blast
  show dp: "distinct pad" using ls by blast
  have gain: "vol pad - vol core \<le> fraction (vol core) (bits (T div vol core) - 1) (24 * L)" using ls by blast
  show "24 * vol pad \<le> 25 * vol core" by (rule integer_light_pad[OF Tl L(1) gain])
  have mpos: "1 \<le> mass ! v" if "v \<in> P" for v using mdeg[of v] that PN by force
  have "length pad \<le> vol pad"
  proof -
    have "length pad = sum_list (map (\<lambda>v. 1::nat) pad)" by (simp add: sum_list_triv)
    also have "\<dots> \<le> vol pad" unfolding vol_def
      by (rule sum_list_mono) (use mpos light in auto)
    finally show ?thesis .
  qed
  then show "length pad \<le> vol pad" .
  have "mass ! c \<le> vol core" unfolding vol_def by (rule member_le_sum_list) (use light(1) res(4) in auto)
  then show "1 \<le> vol core" using mpos[OF cP(1)] by simp
  show "marks_ok z" using try_center_ok[OF cN cP(1) dvs PN Tl _ _ _ m, of 1 "bits T + 1" False False B0 B1]
    accept less_two_power_bits[of T] T1 by (simp add: numeral_2_eq_2)
qed

end


context split_graph
begin

abbreviation "opiece x \<equiv> Some (centry x)"

lemma ball_points_P:
  assumes run: "ball sd (\<lambda>u. u \<in> P) cap b c m = (m', hlist pk pv q, inc)" and m: "marks_ok m"
    and c: "c \<in> P" and cap: "0 \<le> cap" and len: "q \<le> length pk" "q \<le> length pv"
  shows "set (take q pv) \<subseteq> P"
proof
  fix x assume "x \<in> set (take q pv)"
  then obtain j where j: "j < q" "x = pv ! j" using len by (auto simp: in_set_conv_nth)
  have hj: "hlist pk pv q ! j = (pk ! j, pv ! j)" "j < length (hlist pk pv q)" using j len by (simp_all add: hlist_def)
  have mem: "(pk ! j, pv ! j) \<in> set (hlist pk pv q)" using nth_mem[OF hj(2)] hj(1) by simp
  have cN: "c < N" using c PN by auto
  note post = ball_call(2)[OF m cN cap run]
  have "x = c \<or> x \<in> P" using ball_points_ok(1)[OF post cN cap mem] j by simp
  then show "x \<in> P" using c by auto
qed

lemma hlist_prefix: "k \<le> q \<Longrightarrow> q \<le> length pk \<Longrightarrow> q \<le> length pv \<Longrightarrow> map snd (take k (hlist pk pv q)) = take k pv"
  by (simp add: take_map[symmetric] trial_vertices min_absorb1)

lemma heavy_marks_nth:
  assumes l: "length ban = N" and inb: "set icv \<union> set ipv \<subseteq> {..<N}" and v: "v < N"
  shows "fold (\<lambda>x a. a[x := 2]) icv (fold (\<lambda>x a. a[x := 3]) ipv ban) ! v
    = (if v \<in> set icv then 2 else if v \<in> set ipv then 3 else ban ! v)"
  using fold_mark_nth[of v "fold (\<lambda>x a. a[x := 3]) ipv ban" 2 icv] fold_mark_nth[of v ban 3 ipv] l v by simp

end


context split_graph
begin

lemma hs_credits:
  "Sum_any (the_acost (Abstract_Cost.cost ''mul'' 1 + Abstract_Cost.cost ''udiv'' 2 + shell_guard_exit +
     q *m shell_cursor_unit + h *m hiter_charge + hexit_charge + Abstract_Cost.cost ''if'' 1)) = 13*q + 21*h + 15"
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost; simp add: algebra_simps)

lemma heavy_side_correct:
  assumes m: "marks_ok (lab,seen,e)" and hc: "hc \<in> P" and cls: "length mem = N" "length ban = N"
      "\<forall>v<N. (v \<in> P) \<longleftrightarrow> mem!v = 1 \<and> ban!v \<noteq> 2"
    and fit: "split_fit" and sd: "sd = 0 \<or> sd = 1"
  defines "A \<equiv> 8 + 156 * Suc T * cH T + (13 * T + 21 * (384 * L) + 15)"
  shows "heavy_side N (sst sd) (sto sd) (seid sd) cst mass (int (d div 32)) e mem ban hc T lab seen d (384 * L) \<le>
    SPECT (emb' (\<lambda>(ls,ms,t,pv,q,core,pad). (\<exists>pk inc. ball sd (\<lambda>u. u \<in> P) (int (d div 32)) T hc (lab,seen,e)
        = ((ls,ms,t), hlist pk pv q, inc) \<and> q \<le> length pk
        \<and> hshells.hsearch mass (hlist pk pv q) d (384 * L) T 1 = Some (core, pad))
        \<and> q \<le> T \<and> length pv = Suc T \<and> marks_ok (ls,ms,t) \<and> t \<le> e + A)
      (\<lambda>(ls,ms,t,pv,q,core,pad). ecredits (e + A - t)))"
proof -
  let ?Ab = "8 + 156 * Suc T * cH T" and ?cap = "int (d div 32)"
  have hcN: "hc < N" using hc PN by auto
  have fv: "N < 2^62" "length (sto sd) < 2^62" "\<forall>i<length cst. \<bar>cst!i\<bar> < 2^62" "Suc T < 2^62"
    "d < max_snat 64" "T < max_snat 64" using fit sd by (auto simp: sto_def)
  have capb: "?cap < 2^62"
  proof -
    have "d div 32 < 2^62" using fv(5) by (simp add: div_less_iff_less_mult max_snat_def)
    then have "int (d div 32) < int (2^62)" by (simp only: of_nat_less_iff)
    then show ?thesis by simp
  qed
  note B = ball_amortised[OF m hcN cls fv(1,2) capb fv(3,4) sd]
  show ?thesis unfolding heavy_side_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF B])
    subgoal premises p1 for r1
    proof -
      obtain ls ms t pk pv q stop ik where r1: "r1 = (ls,ms,t,pk,pv,q,stop,ik)" by (metis prod.exhaust)
      have run: "ball sd (\<lambda>u. u \<in> P) ?cap T hc (lab,seen,e) = ((ls,ms,t), hlist pk pv q, if stop then Some ik else None)"
        and mk: "marks_ok (ls,ms,t)" and q: "q \<le> T" "length pv = Suc T" "length pk = Suc T"
        and tb: "t \<le> e + ?Ab" using p1 by (simp_all add: r1)
      have buf: "q \<le> length pk" "q \<le> length pv" using q by simp_all
      have qm: "q < max_snat 64" using q fv(6) by simp
      note HS = heavy_ball_shell[OF run m hcN buf qm fv(6,5)]
      have HSc: "heavy_search pk pv mass q d (384 * L) T \<le> SPECT (emb (\<lambda>(flag,core,pad). flag = 1
          \<and> hshells.hsearch mass (hlist pk pv q) d (384 * L) T 1 = Some (core,pad)) (ecredits (13 * T + 21 * (384 * L) + 15)))"
        apply (rule spec_to_credits[OF HS])
         apply simp
        using q by (simp only: hs_credits; simp)
      show ?thesis unfolding r1 prod.case
        apply (rule gwp_bindT_I)
        apply (rule gwp_use_spec[OF HSc])
        subgoal for r2
          apply (cases r2)
          apply (simp only: prod.case)
          apply (refine_vcg \<open>-\<close>)
          apply (rule emb'_leI)
          subgoal using run buf q mk tb by (auto simp: A_def)
          by (simp add: ecredits_add, rule ecredits_mono, use tb in \<open>simp add: A_def\<close>)
        done
    qed
    done
qed

lemma heavy_groups_correct:
  fixes ban0 ban1 :: "nat list"
  assumes len: "op \<le> length pv" "oc \<le> op" "ip \<le> length pv'" "ic \<le> ip"
    and inP: "set (take op pv) \<subseteq> P" "set (take ip pv') \<subseteq> P"
    and b: "heavy_marks_ok ban0" "heavy_marks_ok ban1" and n: "n = length vs"
    and le: "op \<le> T" "ip \<le> T" and fit: "split_fit"
  defines "icv \<equiv> take ic pv'" and "ipv \<equiv> take ip pv'" and "ocv \<equiv> take oc pv" and "opv \<equiv> take op pv"
  shows "heavy_groups pv op oc pv' ic ip ban0 ban1 vs n \<le> SPECT (emb (\<lambda>(cover,ban0',ban1').
      cover = map opiece [(filter (\<lambda>v. v \<notin> set icv) opv, False), (filter (\<lambda>v. v \<in> set ipv) opv, True),
        (filter (\<lambda>v. v \<notin> set ocv) vs, False)]
      \<and> ban0' = fold (\<lambda>x a. a[x := 2]) ocv ban0 \<and> ban1' = fold (\<lambda>x a. a[x := 2]) icv (fold (\<lambda>x a. a[x := 3]) ipv ban1))
    (ecredits (120 * T + 35 * n + 60)))"
proof -
  have Tm: "T < max_snat 64" using fit by simp
  have km: "op < max_snat 64" "oc < max_snat 64" "ip < max_snat 64" "ic < max_snat 64" using le len Tm by simp_all
  have nm: "n < max_snat 64" using n n_le_T Tm by simp
  have sub: "set icv \<subseteq> set ipv" "set ocv \<subseteq> set opv"
    using set_take_subset_set_take[OF len(4), of pv'] set_take_subset_set_take[OF len(2), of pv]
    by (simp_all add: icv_def ipv_def ocv_def opv_def)
  have NP: "\<And>v. v \<in> P \<Longrightarrow> v < N" using PN by auto
  have inN: "\<forall>x\<in>set ipv. x < length ban1" "\<forall>x\<in>set icv. x < length ban1" "\<forall>x\<in>set ocv. x < length ban0"
    "\<forall>x\<in>set opv. x < length ban1" "\<forall>x\<in>set vs. x < length ban0"
    using inP sub b NP by (auto simp: ipv_def opv_def P_def)
  let ?b1a = "fold (\<lambda>x a. a[x := 3]) ipv ban1"
  let ?b1 = "fold (\<lambda>x a. a[x := 2]) icv ?b1a" and ?b0 = "fold (\<lambda>x a. a[x := 2]) ocv ban0"
  have M1: "mark_prefix pv' ip ban1 3 \<le> SPECT (emb (\<lambda>a. a = ?b1a) (lift_acost (row_loop_cost ip mark_charge)))"
    using mark_prefix_correct[OF len(3) km(3), of ban1 3] inN(1) by (simp add: ipv_def)
  have M2: "mark_prefix pv' ic ?b1a 2 \<le> SPECT (emb (\<lambda>a. a = ?b1) (lift_acost (row_loop_cost ic mark_charge)))"
    using mark_prefix_correct[of ic pv' ?b1a 2] len km(4) inN(2) by (simp add: icv_def)
  have M3: "mark_prefix pv oc ban0 2 \<le> SPECT (emb (\<lambda>a. a = ?b0) (lift_acost (row_loop_cost oc mark_charge)))"
    using mark_prefix_correct[of oc pv ban0 2] len km(2) inN(3) by (simp add: ocv_def)
  have k0: "keep_of ?b1 2 2 False v = (v \<notin> set icv)" if "v \<in> set opv" for v
  proof -
    have vN: "v < length ban1" using that inN(4) by simp
    have hm: "?b1 ! v = (if v \<in> set icv then 2 else if v \<in> set ipv then 3 else ban1 ! v)"
      by (rule heavy_marks_nth) (use b(2) inN(1,2) vN in auto)
    have "ban1 ! v \<le> 1" using b(2) vN by auto
    then show ?thesis using hm by auto
  qed
  have k1: "keep_of ?b1 2 3 True v = (v \<in> set ipv)" if "v \<in> set opv" for v
  proof -
    have vN: "v < length ban1" using that inN(4) by simp
    have hm: "?b1 ! v = (if v \<in> set icv then 2 else if v \<in> set ipv then 3 else ban1 ! v)"
      by (rule heavy_marks_nth) (use b(2) inN(1,2) vN in auto)
    have "ban1 ! v \<le> 1" using b(2) vN by auto
    then show ?thesis using hm sub(1) by auto
  qed
  have k2: "keep_of ?b0 2 2 False v = (v \<notin> set ocv)" if "v \<in> set vs" for v
  proof -
    have vN: "v < length ban0" using that inN(5) by simp
    show ?thesis using fold_mark_nth[of v ban0 2 ocv] vN b(1) by auto
  qed
  have g0: "filter (keep_of ?b1 2 2 False) (take op pv) = filter (\<lambda>v. v \<notin> set icv) opv"
    unfolding opv_def[symmetric] by (rule filter_cong[OF refl], erule k0)
  have g1: "filter (keep_of ?b1 2 3 True) (take op pv) = filter (\<lambda>v. v \<in> set ipv) opv"
    unfolding opv_def[symmetric] by (rule filter_cong[OF refl], erule k1)
  have g2: "filter (keep_of ?b0 2 2 False) vs = filter (\<lambda>v. v \<notin> set ocv) vs"
    by (rule filter_cong[OF refl], erule k2)
  have lb: "length ?b1 = length ban1" "length ?b0 = length ban0" by simp_all
  have F1: "filter_marked pv op ?b1 2 2 False \<le> SPECT (emb (\<lambda>r. r = (length (filter (\<lambda>v. v \<notin> set icv) opv),
      filter (\<lambda>v. v \<notin> set icv) opv)) (ecredits (35 * T + 11)))"
  proof -
    have f: "filter_marked pv op ?b1 2 2 False \<le> SPECT (emb (\<lambda>r. r = (length (filter (\<lambda>v. v \<notin> set icv) opv),
        filter (\<lambda>v. v \<notin> set icv) opv)) (lift_acost (filter_cost op (length (filter (\<lambda>v. v \<notin> set icv) opv)))))"
      using filter_marked_correct[of op pv ?b1 2 2 False] len km inN(4) lb g0 by (simp add: opv_def)
    have l: "length (filter (\<lambda>v. v \<notin> set icv) opv) \<le> op" by (simp add: opv_def order.trans[OF length_filter_le])
    show ?thesis
      apply (rule spec_to_credits[OF f])
       apply (simp add: filter_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def)
      unfolding filter_cost_def using l le by (simp only: credit_sums; simp)
  qed
  have F2: "filter_marked pv op ?b1 2 3 True \<le> SPECT (emb (\<lambda>r. r = (length (filter (\<lambda>v. v \<in> set ipv) opv),
      filter (\<lambda>v. v \<in> set ipv) opv)) (ecredits (35 * T + 11)))"
  proof -
    have f: "filter_marked pv op ?b1 2 3 True \<le> SPECT (emb (\<lambda>r. r = (length (filter (\<lambda>v. v \<in> set ipv) opv),
        filter (\<lambda>v. v \<in> set ipv) opv)) (lift_acost (filter_cost op (length (filter (\<lambda>v. v \<in> set ipv) opv)))))"
      using filter_marked_correct[of op pv ?b1 2 3 True] len km inN(4) lb g1 by (simp add: opv_def)
    have l: "length (filter (\<lambda>v. v \<in> set ipv) opv) \<le> op" by (simp add: opv_def order.trans[OF length_filter_le])
    show ?thesis
      apply (rule spec_to_credits[OF f])
       apply (simp add: filter_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def)
      unfolding filter_cost_def using l le by (simp only: credit_sums; simp)
  qed
  have F3: "filter_marked vs n ?b0 2 2 False \<le> SPECT (emb (\<lambda>r. r = (length (filter (\<lambda>v. v \<notin> set ocv) vs),
      filter (\<lambda>v. v \<notin> set ocv) vs)) (ecredits (35 * n + 11)))"
    using filter_all[OF n nm, of ?b0 2 2 False] inN(5) lb g2 by simp
  show ?thesis unfolding heavy_groups_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF M1])
    subgoal premises A1 for a1
      unfolding A1 apply (rule gwp_bindT_I, rule gwp_use_spec[OF M2])
      subgoal premises A2 for a2
        unfolding A2 apply (rule gwp_bindT_I, rule gwp_use_spec[OF M3])
        subgoal premises A3 for a3
          unfolding A3 apply (rule gwp_bindT_I, rule gwp_use_spec[OF F1])
          subgoal premises A4 for a4
            unfolding A4 prod.case apply (rule gwp_bindT_I, rule gwp_use_spec[OF F2])
            subgoal premises A5 for a5
              unfolding A5 prod.case apply (rule gwp_bindT_I, rule gwp_use_spec[OF F3])
              subgoal premises A6 for a6
                unfolding A6 prod.case new_cover_def mop_oarray_new_def mop_olist_new_def mop_oarray_upd_def mop_eo_set_def
                apply (refine_vcg \<open>-\<close>)
                apply ((rule emb_leI, (simp add: centry_def; fail), (credits_sum, use le len in \<open>simp add: credit_sums\<close>))
                  | (simp; fail))+
                done
              done
            done
          done
        done
      done
    done
qed

lemma heavy_total_arith:
  fixes A H X T Lv n e t1 t2 :: nat
  assumes "t1 \<le> e + A" "t2 \<le> t1 + A" "A = 8 + 156 * H + 156 * X + 13 * T + 8064 * Lv + 15"
    "H \<le> X" "T \<le> X" "Lv \<le> 64"
  shows "t2 \<le> e + (1400 * X + 35 * n + 1032300)"
    "(e + A - t1) + (t1 + A - t2) + (120 * T + 35 * n + 60) + 2 \<le> e + (1400 * X + 35 * n + 1032300) - t2"
  using assms by simp_all

lemma heavy_split_correct:
  assumes m: "marks_ok (lab,seen,e)" and hc: "hc \<in> P" and mem: "mem_marks mem"
    and b0: "heavy_marks_ok ban0" and b1: "heavy_marks_ok ban1" and fit: "split_fit"
  defines "HB \<equiv> 1400 * (cH T * T) + 35 * length vs + 1032300"
  shows "heavy_split N st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 L T vs (length vs) hc lab seen e \<le>
    SPECT (emb' (\<lambda>(cover,nc,ban0',ban1',lab',seen',e'). (\<exists>cl. heavy_cover hc (lab,seen,e) = (Some cl, (lab',seen',e'))
        \<and> cover = map opiece cl \<and> length cl = 3) \<and> nc = 3 \<and> length ban0' = N \<and> length ban1' = N
        \<and> (\<forall>v<N. v \<notin> P \<longrightarrow> ban0' ! v = ban0 ! v \<and> ban1' ! v = ban1 ! v) \<and> e' \<le> e + HB)
      (\<lambda>(cover,nc,ban0',ban1',lab',seen',e'). ecredits (e + HB - e')))"
proof -
  define A where "A = 8 + 156 * Suc T * cH T + (13 * T + 21 * (384 * L) + 15)"
  let ?A = A and ?cap = "int (d div 32)"
  have cls0: "\<forall>v<N. (v \<in> P) \<longleftrightarrow> mem!v = 1 \<and> ban0!v \<noteq> 2" using mem b0 by auto
  have cls1: "\<forall>v<N. (v \<in> P) \<longleftrightarrow> mem!v = 1 \<and> ban1!v \<noteq> 2" using mem b1 by auto
  have S0: "heavy_side N st0 to0 eid0 cst mass ?cap e mem ban0 hc T lab seen d (384 * L) \<le>
    SPECT (emb' (\<lambda>(ls,ms,t,pv,q,core,pad). (\<exists>pk inc. ball 0 (\<lambda>u. u \<in> P) ?cap T hc (lab,seen,e)
        = ((ls,ms,t), hlist pk pv q, inc) \<and> q \<le> length pk
        \<and> hshells.hsearch mass (hlist pk pv q) d (384 * L) T 1 = Some (core, pad))
        \<and> q \<le> T \<and> length pv = Suc T \<and> marks_ok (ls,ms,t) \<and> t \<le> e + ?A)
      (\<lambda>(ls,ms,t,pv,q,core,pad). ecredits (e + ?A - t)))"
    using heavy_side_correct[OF m hc _ _ cls0 fit, of 0, folded A_def] mem b0 by (simp add: sst_def sto_def seid_def)
  have h64: "384 * L < max_snat 64" using L by (simp add: max_snat_def)
  have cap0: "0 \<le> ?cap" by simp
  show ?thesis unfolding heavy_split_def SPECc2_def shell_key_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF S0])
    subgoal premises p1 for r1
    proof -
      obtain ls1 ms1 t1 pv q oc op where r1: "r1 = (ls1,ms1,t1,pv,q,oc,op)" by (metis prod.exhaust)
      obtain pk inc where run0: "ball 0 (\<lambda>u. u \<in> P) ?cap T hc (lab,seen,e) = ((ls1,ms1,t1), hlist pk pv q, inc)"
        and pk: "q \<le> length pk" and hs0: "hshells.hsearch mass (hlist pk pv q) d (384 * L) T 1 = Some (oc, op)"
        and q: "q \<le> T" "length pv = Suc T" and m1: "marks_ok (ls1,ms1,t1)" and t1: "t1 \<le> e + ?A"
        using p1 unfolding r1 by auto
      interpret H0: hshells mass "hlist pk pv q" d "384 * L" T .
      have qv: "q \<le> length pv" using q by simp
      have lh: "length (hlist pk pv q) = q" using pk qv by (simp add: hlist_def)
      have c0: "oc \<le> op" "op \<le> q" using H0.hsearch_counts[OF hs0] lh by simp_all
      have P0: "set (take q pv) \<subseteq> P" by (rule ball_points_P[OF run0 m hc cap0 pk qv])
      have S1: "heavy_side N st1 to1 eid1 cst mass ?cap t1 mem ban1 hc T ls1 ms1 d (384 * L) \<le>
        SPECT (emb' (\<lambda>(ls,ms,t,pv,q,core,pad). (\<exists>pk inc. ball 1 (\<lambda>u. u \<in> P) ?cap T hc (ls1,ms1,t1)
            = ((ls,ms,t), hlist pk pv q, inc) \<and> q \<le> length pk
            \<and> hshells.hsearch mass (hlist pk pv q) d (384 * L) T 1 = Some (core, pad))
            \<and> q \<le> T \<and> length pv = Suc T \<and> marks_ok (ls,ms,t) \<and> t \<le> t1 + ?A)
          (\<lambda>(ls,ms,t,pv,q,core,pad). ecredits (t1 + ?A - t)))"
        using heavy_side_correct[OF m1 hc _ _ cls1 fit, of 1, folded A_def] mem b1 by (simp add: sst_def sto_def seid_def)
      show ?thesis unfolding r1 prod.case
        apply (rule gwp_bindT_I)
        apply (rule gwp_use_spec[OF S1])
        subgoal premises p2 for r2
        proof -
          obtain ls2 ms2 t2 pv' q' ic ip where r2: "r2 = (ls2,ms2,t2,pv',q',ic,ip)" by (metis prod.exhaust)
          obtain pk' inc' where run1: "ball 1 (\<lambda>u. u \<in> P) ?cap T hc (ls1,ms1,t1) = ((ls2,ms2,t2), hlist pk' pv' q', inc')"
            and pk': "q' \<le> length pk'" and hs1: "hshells.hsearch mass (hlist pk' pv' q') d (384 * L) T 1 = Some (ic, ip)"
            and q': "q' \<le> T" "length pv' = Suc T" and m2: "marks_ok (ls2,ms2,t2)" and t2: "t2 \<le> t1 + ?A"
            using p2 unfolding r2 by auto
          interpret H1: hshells mass "hlist pk' pv' q'" d "384 * L" T .
          have qv': "q' \<le> length pv'" using q' by simp
          have lh': "length (hlist pk' pv' q') = q'" using pk' qv' by (simp add: hlist_def)
          have c1: "ic \<le> ip" "ip \<le> q'" using H1.hsearch_counts[OF hs1] lh' by simp_all
          have P1: "set (take q' pv') \<subseteq> P" by (rule ball_points_P[OF run1 m1 hc cap0 pk' qv'])
          have inP: "set (take op pv) \<subseteq> P" "set (take ip pv') \<subseteq> P"
            using P0 P1 set_take_subset_set_take[OF c0(2), of pv] set_take_subset_set_take[OF c1(2), of pv'] by auto
          have lo: "op \<le> length pv" "ip \<le> length pv'" "op \<le> T" "ip \<le> T" using c0 c1 qv qv' q q' by simp_all
          note G = heavy_groups_correct[where pv=pv and op=op and oc=oc and pv'=pv' and ic=ic and ip=ip
            and n="length vs", OF lo(1) c0(1) lo(2) c1(1) inP b0 b1 refl lo(3,4) fit]
          have opv: "map snd (take op (hlist pk pv q)) = take op pv" "map snd (take oc (hlist pk pv q)) = take oc pv"
            using hlist_prefix[OF c0(2) pk qv] hlist_prefix[of oc q pk pv] c0 pk qv by simp_all
          have ipv: "map snd (take ip (hlist pk' pv' q')) = take ip pv'" "map snd (take ic (hlist pk' pv' q')) = take ic pv'"
            using hlist_prefix[OF c1(2) pk' qv'] hlist_prefix[of ic q' pk' pv'] c1 pk' qv' by simp_all
          have HC: "heavy_cover hc (lab,seen,e) = (Some [(filter (\<lambda>v. v \<notin> set (take ic pv')) (take op pv), False),
              (filter (\<lambda>v. v \<in> set (take ip pv')) (take op pv), True),
              (filter (\<lambda>v. v \<notin> set (take oc pv)) vs, False)], (ls2,ms2,t2))"
            unfolding heavy_cover_def run0 prod.case hs0 option.case run1 hs1 using opv ipv by (simp add: Let_def)
          have Aeq: "A = 8 + 156 * cH T + 156 * (cH T * T) + 13 * T + 8064 * L + 15" unfolding A_def by (simp add: algebra_simps)
          have HX1: "cH T * 1 \<le> cH T * T" using T1 by (rule mult_le_mono2)
          have HX2: "1 * T \<le> cH T * T" by (rule mult_le_mono1) simp
          have HX: "cH T \<le> cH T * T" "T \<le> cH T * T" using HX1 HX2 by simp_all
          have keep: "\<forall>v<N. v \<notin> P \<longrightarrow> fold (\<lambda>x a. a[x := 2]) (take oc pv) ban0 ! v = ban0 ! v
              \<and> fold (\<lambda>x a. a[x := 2]) (take ic pv') (fold (\<lambda>x a. a[x := 3]) (take ip pv') ban1) ! v = ban1 ! v"
          proof (intro allI impI)
            fix v assume v: "v < N" "v \<notin> P"
            have o: "v \<notin> set (take oc pv)" using v(2) P0 set_take_subset_set_take[OF order.trans[OF c0(1) c0(2)], of pv] by auto
            have i1: "v \<notin> set (take ip pv')" using v(2) inP(2) by auto
            have i0: "v \<notin> set (take ic pv')" using i1 set_take_subset_set_take[OF c1(1), of pv'] by auto
            show "fold (\<lambda>x a. a[x := 2]) (take oc pv) ban0 ! v = ban0 ! v
              \<and> fold (\<lambda>x a. a[x := 2]) (take ic pv') (fold (\<lambda>x a. a[x := 3]) (take ip pv') ban1) ! v = ban1 ! v"
              using fold_mark_nth[of v ban0 2 "take oc pv"] fold_mark_nth[of v "fold (\<lambda>x a. a[x := 3]) (take ip pv') ban1" 2 "take ic pv'"]
                fold_mark_nth[of v ban1 3 "take ip pv'"] v b0 b1 o i0 i1 by simp
          qed
          show ?thesis unfolding r2 prod.case
            apply (rule gwp_bindT_I)
            apply (rule gwp_use_spec[OF G])
            subgoal for r3
              apply (cases r3)
              apply (simp only: prod.case)
              apply (refine_vcg \<open>-\<close>)
              apply (rule emb'_leI)
              subgoal using HC keep b0 b1 heavy_total_arith(1)[OF t1 t2 Aeq HX L(2), of "length vs"] by (auto simp: HB_def)
              apply (simp only: prod.case)
              apply (credits_sum)
              using heavy_total_arith(2)[OF t1 t2 Aeq HX L(2), of "length vs"] by (simp add: HB_def)
            done
        qed
        done
    qed
    using h64 by simp
qed


end

subsection \<open>The loop over the centers\<close>

context split_graph
begin

definition sp_B0 :: "split_state \<Rightarrow> nat set" where
  "sp_B0 s = (case s of (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Rightarrow> {v. v < N \<and> ban0 ! v = 1})"
definition sp_B1 :: "split_state \<Rightarrow> nat set" where
  "sp_B1 s = (case s of (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Rightarrow> {v. v < N \<and> ban1 ! v = 1})"
definition sp_p0 :: "split_state \<Rightarrow> nat list list" where
  "sp_p0 s = (case s of (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Rightarrow> map (\<lambda>x. snd (the x)) (take k0 pads0))"
definition sp_p1 :: "split_state \<Rightarrow> nat list list" where
  "sp_p1 s = (case s of (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Rightarrow> map (\<lambda>x. snd (the x)) (take k1 pads1))"
definition sp_marks :: "split_state \<Rightarrow> marks" where
  "sp_marks s = (case s of (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Rightarrow> (lab,seen,e))"
definition sp_sides :: "split_state \<Rightarrow> sides" where
  "sp_sides s = (case s of (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Rightarrow>
     (sp_B0 s, sp_B1 s, r0, r1, sp_p0 s, sp_p1 s))"

definition split_inv where
  "split_inv R s \<longleftrightarrow> (case s of (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Rightarrow>
     i \<le> length vs \<and> out \<le> 4 \<and> marks_ok (lab,seen,e)
     \<and> heavy_marks_ok ban0 \<and> heavy_marks_ok ban1 \<and> sp_B0 s \<subseteq> P \<and> sp_B1 s \<subseteq> P
     \<and> r0 = vm (sp_B0 s) \<and> r1 = vm (sp_B1 s) \<and> k0 \<le> i \<and> k1 \<le> i
     \<and> pads0 = map lpiece (sp_p0 s) @ replicate (length vs - k0) None \<and> length (sp_p0 s) = k0
     \<and> pads1 = map lpiece (sp_p1 s) @ replicate (length vs - k1) None \<and> length (sp_p1 s) = k1
     \<and> (out = 0 \<longrightarrow> split_loop (drop i vs) (sp_sides s) (lab,seen,e) = R)
     \<and> (out = 1 \<longrightarrow> R = (Some (light_cover 0 (sp_B0 s) (sp_p0 s)), (lab,seen,e)))
     \<and> (out = 2 \<longrightarrow> R = (Some (light_cover 1 (sp_B1 s) (sp_p1 s)), (lab,seen,e)))
     \<and> (out = 3 \<longrightarrow> R = heavy_cover hc (lab,seen,e) \<and> hc \<in> P)
     \<and> (out = 4 \<longrightarrow> R = (None, (lab,seen,e))))"

definition split_pot where
  "split_pot s = (case s of (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Rightarrow>
     e + (if out = 0 then 700 * (cH T * snd (measured_split (drop i vs) (sp_sides s) (lab,seen,e)))
            + 58 * (vm (P - sp_B0 s) + vm (P - sp_B1 s)) + 50 * (length vs - i)
          else if out = 3 then 1400 * (cH T * T) else 0))"

end


context split_graph
begin

lemma vm_union_core:
  assumes "distinct core" "set core \<subseteq> P - B" "B \<subseteq> P"
  shows "vm B + vol core = vm (B \<union> set core)"
proof -
  have fin: "finite B" using assms(3) finite_subset[of B P] by (simp add: P_def)
  have disj: "B \<inter> set core = {}" using assms(2) by auto
  show ?thesis using sum.union_disjoint[OF fin finite_set disj, of "\<lambda>v. mass ! v"]
    by (simp add: vm_def vol_eq_sum[OF assms(1)])
qed

lemma vm_le_T: "B \<subseteq> P \<Longrightarrow> vm B \<le> T"
proof -
  assume "B \<subseteq> P"
  then have "vm B \<le> vm P" unfolding vm_def by (intro sum_mono2) (simp_all add: P_def)
  also have "vm P = T" by (simp add: vm_def T_def P_def vol_eq_sum[OF dvs])
  finally show ?thesis .
qed

lemma pads_extend:
  fixes ps :: "nat list list"
  assumes "pads = map lpiece ps @ replicate (n - k) None" "length ps = k" "k < n"
  shows "pads[k := lpiece x] = map lpiece (ps @ [x]) @ replicate (n - Suc k) None"
    "map (\<lambda>y. snd (the y)) (take (Suc k) (pads[k := lpiece x])) = ps @ [x]"
proof -
  have nk: "n - k = Suc (n - Suc k)" using assms(3) by simp
  have r: "replicate (n - k) None = None # replicate (n - Suc k) (None :: cpiece option)"
    by (simp only: nk replicate_Suc)
  have upd: "(map lpiece ps @ None # rest)[k := y] = map lpiece ps @ y # rest" for rest :: "cpiece option list" and y
    using assms(2) by (simp add: list_update_append)
  show "pads[k := lpiece x] = map lpiece (ps @ [x]) @ replicate (n - Suc k) None"
    unfolding assms(1) r upd by simp
  then show "map (\<lambda>y. snd (the y)) (take (Suc k) (pads[k := lpiece x])) = ps @ [x]"
    using assms(2) by (simp add: comp_def)
qed

lemma pads_prefix: "pads = map lpiece ps @ replicate r None \<Longrightarrow> map (\<lambda>y. snd (the y)) (take (length ps) pads) = ps"
  by (simp add: comp_def)

lemma ban_union:
  fixes ban :: "nat list"
  assumes "length ban = N" "set core \<subseteq> P" "P \<subseteq> {..<N}"
  shows "{v. v < N \<and> fold (\<lambda>x a. a[x := 1]) core ban ! v = 1} = {v. v < N \<and> ban ! v = 1} \<union> set core"
  using assms fold_mark_nth[of _ ban 1 core] by auto

lemma ban_bounded:
  fixes ban :: "nat list"
  assumes "heavy_marks_ok ban" "set core \<subseteq> P" "P \<subseteq> {..<N}"
  shows "heavy_marks_ok (fold (\<lambda>x a. a[x := 1]) core ban)"
  using assms fold_mark_nth[of _ ban 1 core] by auto

lemma pad_cost_le: "24 * vp \<le> 25 * vc \<Longrightarrow> pn \<le> vp \<Longrightarrow> 26 * pn \<le> 28 * (vc::nat)"
  by simp

end


context split_graph
begin

lemma split_inv_alt:
  "s = (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Longrightarrow> split_inv R s \<longleftrightarrow>
     i \<le> length vs \<and> out \<le> 4 \<and> marks_ok (lab,seen,e)
     \<and> heavy_marks_ok ban0 \<and> heavy_marks_ok ban1 \<and> sp_B0 s \<subseteq> P \<and> sp_B1 s \<subseteq> P
     \<and> r0 = vm (sp_B0 s) \<and> r1 = vm (sp_B1 s) \<and> k0 \<le> i \<and> k1 \<le> i
     \<and> pads0 = map lpiece (sp_p0 s) @ replicate (length vs - k0) None \<and> length (sp_p0 s) = k0
     \<and> pads1 = map lpiece (sp_p1 s) @ replicate (length vs - k1) None \<and> length (sp_p1 s) = k1
     \<and> (out = 0 \<longrightarrow> split_loop (drop i vs) (sp_sides s) (lab,seen,e) = R)
     \<and> (out = 1 \<longrightarrow> R = (Some (light_cover 0 (sp_B0 s) (sp_p0 s)), (lab,seen,e)))
     \<and> (out = 2 \<longrightarrow> R = (Some (light_cover 1 (sp_B1 s) (sp_p1 s)), (lab,seen,e)))
     \<and> (out = 3 \<longrightarrow> R = heavy_cover hc (lab,seen,e) \<and> hc \<in> P)
     \<and> (out = 4 \<longrightarrow> R = (None, (lab,seen,e)))"
  unfolding split_inv_def by simp

lemma split_pot_alt:
  "s = (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Longrightarrow> split_pot s =
     e + (if out = 0 then 700 * (cH T * snd (measured_split (drop i vs) (sp_sides s) (lab,seen,e)))
            + 58 * (vm (P - sp_B0 s) + vm (P - sp_B1 s)) + 50 * (length vs - i)
          else if out = 3 then 1400 * (cH T * T) else 0)"
  unfolding split_pot_def by simp

lemma accept_arith:
  fixes t e H sp X vc V0 V1 n i0 pn :: nat
  assumes "t \<le> e + (1200 * (H * sp) + 8)" "26 * pn \<le> 28 * vc" "1 \<le> vc" "i0 < n"
  shows "t + (if full then 0 else 700 * (H * X) + 58 * (V0 + V1) + 50 * (n - Suc i0))
      + ((e + (1200 * (H * sp) + 8) - t) + (26 * pn + 20) + 30)
    \<le> e + (700 * (H * (2 * sp + (if full then 0 else X))) + 58 * ((vc + V0) + V1) + 50 * (n - i0))"
  using assms by (cases full) (simp_all add: algebra_simps)

abbreviation "visit_pre R s i0 c \<equiv> split_inv R s \<and> fst (snd s) = 0 \<and> fst s = i0 \<and> i0 < length vs \<and> c = vs ! i0
  \<and> c \<notin> sp_B0 s \<and> c \<notin> sp_B1 s"

lemma visit_accept0:
  assumes I: "split_inv R s" and s: "s = (i0,0,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)"
    and i: "i0 < length vs" and c: "c = vs ! i0" "c \<notin> sp_B0 s" "c \<notin> sp_B1 s"
    and sched: "center_schedule (bits T + 2) False False 1 c (sp_B0 s) (sp_B1 s) (lab,seen,e)
      = ((Accept 0 core pad, (ls,ms,t)), fb, spent)"
    and cp: "core = take cn pv" "pad = take pn pv" "cn \<le> pn" "pn \<le> length pv"
    and tb: "t \<le> e + (1200 * (cH T * spent) + 8)" and fit_T: "T < max_snat 64"
  defines "w \<equiv> sum_list (map (\<lambda>x. mass ! x) (take cn pv))"
    and "s' \<equiv> (Suc i0, if (T + 3) div 4 \<le> r0 + sum_list (map (\<lambda>x. mass ! x) (take cn pv)) then 1 else 0, hc, k0 + 1, k1, r0 + sum_list (map (\<lambda>x. mass ! x) (take cn pv)), r1,
       pads0[k0 := lpiece (take pn pv)], pads1, fold (\<lambda>x a. a[x := 1]) (take cn pv) ban0, ban1, ls, ms, t)"
  shows "split_inv R s'" "split_pot s' + ((e + (1200 * (cH T * spent) + 8) - t) + (26 * pn + 20) + 30) \<le> split_pot s"
    "k0 < length pads0" "pads0 ! k0 = None" "r0 + w < max_snat 64" "\<forall>x\<in>set (take cn pv). x < length ban0 \<and> x < length mass"
    "pn < max_snat 64"
proof -
  let ?m = "(lab,seen,e)" and ?B0 = "sp_B0 s" and ?B1 = "sp_B1 s" and ?p0 = "sp_p0 s" and ?p1 = "sp_p1 s"
  let ?n = "length vs"
  have inv: "marks_ok ?m" "heavy_marks_ok ban0" "heavy_marks_ok ban1" "?B0 \<subseteq> P" "?B1 \<subseteq> P"
    "r0 = vm ?B0" "r1 = vm ?B1" "k0 \<le> i0" "k1 \<le> i0"
    "pads0 = map lpiece ?p0 @ replicate (?n - k0) None" "length ?p0 = k0"
    "pads1 = map lpiece ?p1 @ replicate (?n - k1) None" "length ?p1 = k1"
    "split_loop (drop i0 vs) (sp_sides s) ?m = R"
    using I by (simp_all add: split_inv_def s)
  have cP: "c \<in> P" using nth_mem[OF i] c(1) by (simp add: P_def)
  note af = accept_facts[OF inv(1) cP c(2,3) sched]
  have core: "distinct core" "set core \<subseteq> P - ?B0" using af by simp_all
  have wv: "w = vol core" by (simp add: w_def vol_def cp(1))
  have pnl: "pn = length pad" using cp(2,4) by simp
  have pnv: "pn \<le> vol pad" using af(6) pnl by simp
  have c26: "26 * pn \<le> 28 * vol core" by (rule pad_cost_le[OF af(5) pnv])
  have vc1: "1 \<le> vol core" by (rule af(7))
  have s'e: "s' = (Suc i0, if (T + 3) div 4 \<le> r0 + w then 1 else 0, hc, k0 + 1, k1, r0 + w, r1,
       pads0[k0 := lpiece pad], pads1, fold (\<lambda>x a. a[x := 1]) core ban0, ban1, ls, ms, t)"
    by (simp add: s'_def cp w_def)
  have cPs: "set core \<subseteq> P" using core(2) by auto
  have Bun: "sp_B0 s' = ?B0 \<union> set core"
    using ban_union[of ban0 core, OF _ cPs PN] inv(2) by (simp add: s'e sp_B0_def s)
  have B1': "sp_B1 s' = ?B1" by (simp add: s'e sp_B1_def s)
  have kl: "k0 < ?n" using inv(8) i by simp
  note pe = pads_extend[OF inv(10) inv(11) kl, of pad]
  have p0': "sp_p0 s' = ?p0 @ [pad]" using pe(2) by (simp add: s'e sp_p0_def)
  have p1': "sp_p1 s' = ?p1" by (simp add: s'e sp_p1_def s)
  have rw: "r0 + w = vm (?B0 \<union> set core)" using vm_union_core[OF core inv(4)] inv(6) wv by simp
  have hs: "sp_sides s = (?B0, ?B1, r0, r1, ?p0, ?p1)" by (simp add: sp_sides_def s)
  have hs': "sp_sides s' = (?B0 \<union> set core, ?B1, r0 + w, r1, ?p0 @ [pad], ?p1)"
    using Bun B1' p0' p1' by (simp add: sp_sides_def s'e)
  have dr: "drop i0 vs = c # drop (Suc i0) vs" using i c(1) by (simp add: Cons_nth_drop_Suc)
  have tc: "try_center (bits T + 2) False False 1 c ?B0 ?B1 ?m = (Accept 0 core pad, (ls,ms,t))"
    using center_schedule_result[of "bits T + 2" False False 1 c ?B0 ?B1 ?m] sched by simp
  have loop: "split_loop (drop i0 vs) (sp_sides s) ?m = (if (T + 3) div 4 \<le> r0 + w
      then (Some (light_cover 0 (?B0 \<union> set core) (?p0 @ [pad])), (ls,ms,t))
      else split_loop (drop (Suc i0) vs) (?B0 \<union> set core, ?B1, r0 + w, r1, ?p0 @ [pad], ?p1) (ls,ms,t))"
    unfolding dr hs using c(2,3) tc wv by simp
  have meas: "snd (measured_split (drop i0 vs) (sp_sides s) ?m) = 2 * spent + (if (T + 3) div 4 \<le> r0 + w then 0
      else snd (measured_split (drop (Suc i0) vs) (?B0 \<union> set core, ?B1, r0 + w, r1, ?p0 @ [pad], ?p1) (ls,ms,t)))"
    unfolding dr hs measured_split_step[OF c(2,3) sched] using wv by simp
  have rem: "vol core + vm (P - (?B0 \<union> set core)) = vm (P - ?B0)" by (rule remaining_core_mass[OF core])
  have mk: "marks_ok (ls,ms,t)" by (rule af(9))
  show "split_inv R s'"
    unfolding split_inv_alt[OF s'e] Bun B1' p0' p1' hs'
    using inv loop pe(1) mk rw i ban_bounded[OF inv(2) cPs PN] core(2) by (auto simp: Let_def)
  have pot: "split_pot s = e + (700 * (cH T * (2 * spent + (if (T + 3) div 4 \<le> r0 + w then 0
      else snd (measured_split (drop (Suc i0) vs) (?B0 \<union> set core, ?B1, r0 + w, r1, ?p0 @ [pad], ?p1) (ls,ms,t)))))
      + 58 * ((vol core + vm (P - (?B0 \<union> set core))) + vm (P - ?B1)) + 50 * (?n - i0))"
    unfolding split_pot_alt[OF s] meas rem by simp
  have pot': "split_pot s' = t + (if (T + 3) div 4 \<le> r0 + w then 0
      else 700 * (cH T * snd (measured_split (drop (Suc i0) vs) (?B0 \<union> set core, ?B1, r0 + w, r1, ?p0 @ [pad], ?p1) (ls,ms,t)))
        + 58 * (vm (P - (?B0 \<union> set core)) + vm (P - ?B1)) + 50 * (?n - Suc i0))"
    unfolding split_pot_alt[OF s'e] hs' Bun B1' by simp
  show "split_pot s' + ((e + (1200 * (cH T * spent) + 8) - t) + (26 * pn + 20) + 30) \<le> split_pot s"
    unfolding pot pot' by (rule accept_arith[OF tb c26 vc1 i])
  show "k0 < length pads0" "pads0 ! k0 = None" using inv(10,11) kl by (simp_all add: nth_append)
  have "vm (?B0 \<union> set core) \<le> T" by (rule vm_le_T) (use inv(4) core(2) in auto)
  then show "r0 + w < max_snat 64" using rw fit_T by simp
  show "\<forall>x\<in>set (take cn pv). x < length ban0 \<and> x < length mass" using core(2) inv(2) PN mlen by (auto simp: cp(1))
  have "vol pad = vm (set pad)" by (simp add: vm_def vol_eq_sum[OF af(10)])
  also have "\<dots> \<le> T" by (rule vm_le_T) (use af(4) in auto)
  finally show "pn < max_snat 64" using pnv fit_T by simp
qed

lemma visit_accept1:
  assumes I: "split_inv R s" and s: "s = (i0,0,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)"
    and i: "i0 < length vs" and c: "c = vs ! i0" "c \<notin> sp_B0 s" "c \<notin> sp_B1 s"
    and sched: "center_schedule (bits T + 2) False False 1 c (sp_B0 s) (sp_B1 s) (lab,seen,e)
      = ((Accept 1 core pad, (ls,ms,t)), fb, spent)"
    and cp: "core = take cn pv" "pad = take pn pv" "cn \<le> pn" "pn \<le> length pv"
    and tb: "t \<le> e + (1200 * (cH T * spent) + 8)" and fit_T: "T < max_snat 64"
  defines "w \<equiv> sum_list (map (\<lambda>x. mass ! x) (take cn pv))"
    and "s' \<equiv> (Suc i0, if (T + 3) div 4 \<le> r1 + sum_list (map (\<lambda>x. mass ! x) (take cn pv)) then 2 else 0, hc, k0, k1 + 1, r0, r1 + sum_list (map (\<lambda>x. mass ! x) (take cn pv)),
       pads0, pads1[k1 := lpiece (take pn pv)], ban0, fold (\<lambda>x a. a[x := 1]) (take cn pv) ban1, ls, ms, t)"
  shows "split_inv R s'" "split_pot s' + ((e + (1200 * (cH T * spent) + 8) - t) + (26 * pn + 20) + 30) \<le> split_pot s"
    "k1 < length pads1" "pads1 ! k1 = None" "r1 + w < max_snat 64" "\<forall>x\<in>set (take cn pv). x < length ban1 \<and> x < length mass"
    "pn < max_snat 64"
proof -
  let ?m = "(lab,seen,e)" and ?B0 = "sp_B0 s" and ?B1 = "sp_B1 s" and ?p0 = "sp_p0 s" and ?p1 = "sp_p1 s"
  let ?n = "length vs"
  have inv: "marks_ok ?m" "heavy_marks_ok ban0" "heavy_marks_ok ban1" "?B0 \<subseteq> P" "?B1 \<subseteq> P"
    "r0 = vm ?B0" "r1 = vm ?B1" "k0 \<le> i0" "k1 \<le> i0"
    "pads0 = map lpiece ?p0 @ replicate (?n - k0) None" "length ?p0 = k0"
    "pads1 = map lpiece ?p1 @ replicate (?n - k1) None" "length ?p1 = k1"
    "split_loop (drop i0 vs) (sp_sides s) ?m = R"
    using I by (simp_all add: split_inv_def s)
  have cP: "c \<in> P" using nth_mem[OF i] c(1) by (simp add: P_def)
  note af = accept_facts[OF inv(1) cP c(2,3) sched]
  have core: "distinct core" "set core \<subseteq> P - ?B1" using af by simp_all
  have wv: "w = vol core" by (simp add: w_def vol_def cp(1))
  have pnl: "pn = length pad" using cp(2,4) by simp
  have pnv: "pn \<le> vol pad" using af(6) pnl by simp
  have c26: "26 * pn \<le> 28 * vol core" by (rule pad_cost_le[OF af(5) pnv])
  have vc1: "1 \<le> vol core" by (rule af(7))
  have s'e: "s' = (Suc i0, if (T + 3) div 4 \<le> r1 + w then 2 else 0, hc, k0, k1 + 1, r0, r1 + w,
       pads0, pads1[k1 := lpiece pad], ban0, fold (\<lambda>x a. a[x := 1]) core ban1, ls, ms, t)"
    by (simp add: s'_def cp w_def)
  have cPs: "set core \<subseteq> P" using core(2) by auto
  have Bun: "sp_B1 s' = ?B1 \<union> set core"
    using ban_union[of ban1 core, OF _ cPs PN] inv(3) by (simp add: s'e sp_B1_def s)
  have B1': "sp_B0 s' = ?B0" by (simp add: s'e sp_B0_def s)
  have kl: "k1 < ?n" using inv(9) i by simp
  note pe = pads_extend[OF inv(12) inv(13) kl, of pad]
  have p0': "sp_p1 s' = ?p1 @ [pad]" using pe(2) by (simp add: s'e sp_p1_def)
  have p1': "sp_p0 s' = ?p0" by (simp add: s'e sp_p0_def s)
  have rw: "r1 + w = vm (?B1 \<union> set core)" using vm_union_core[OF core inv(5)] inv(7) wv by simp
  have hs: "sp_sides s = (?B0, ?B1, r0, r1, ?p0, ?p1)" by (simp add: sp_sides_def s)
  have hs': "sp_sides s' = (?B0, ?B1 \<union> set core, r0, r1 + w, ?p0, ?p1 @ [pad])"
    using Bun B1' p0' p1' by (simp add: sp_sides_def s'e)
  have dr: "drop i0 vs = c # drop (Suc i0) vs" using i c(1) by (simp add: Cons_nth_drop_Suc)
  have tc: "try_center (bits T + 2) False False 1 c ?B0 ?B1 ?m = (Accept 1 core pad, (ls,ms,t))"
    using center_schedule_result[of "bits T + 2" False False 1 c ?B0 ?B1 ?m] sched by simp
  have loop: "split_loop (drop i0 vs) (sp_sides s) ?m = (if (T + 3) div 4 \<le> r1 + w
      then (Some (light_cover 1 (?B1 \<union> set core) (?p1 @ [pad])), (ls,ms,t))
      else split_loop (drop (Suc i0) vs) (?B0, ?B1 \<union> set core, r0, r1 + w, ?p0, ?p1 @ [pad]) (ls,ms,t))"
    unfolding dr hs using c(2,3) tc wv by simp
  have meas: "snd (measured_split (drop i0 vs) (sp_sides s) ?m) = 2 * spent + (if (T + 3) div 4 \<le> r1 + w then 0
      else snd (measured_split (drop (Suc i0) vs) (?B0, ?B1 \<union> set core, r0, r1 + w, ?p0, ?p1 @ [pad]) (ls,ms,t)))"
    unfolding dr hs measured_split_step[OF c(2,3) sched] using wv by simp
  have rem: "vol core + vm (P - (?B1 \<union> set core)) = vm (P - ?B1)" by (rule remaining_core_mass[OF core])
  have mk: "marks_ok (ls,ms,t)" by (rule af(9))
  show "split_inv R s'"
    unfolding split_inv_alt[OF s'e] Bun B1' p0' p1' hs'
    using inv loop pe(1) mk rw i ban_bounded[OF inv(3) cPs PN] core(2) by (auto simp: Let_def)
  have pot: "split_pot s = e + (700 * (cH T * (2 * spent + (if (T + 3) div 4 \<le> r1 + w then 0
      else snd (measured_split (drop (Suc i0) vs) (?B0, ?B1 \<union> set core, r0, r1 + w, ?p0, ?p1 @ [pad]) (ls,ms,t)))))
      + 58 * ((vol core + vm (P - (?B1 \<union> set core))) + vm (P - ?B0)) + 50 * (?n - i0))"
    unfolding split_pot_alt[OF s] meas rem[symmetric] by (simp add: add_ac)
  have pot': "split_pot s' = t + (if (T + 3) div 4 \<le> r1 + w then 0
      else 700 * (cH T * snd (measured_split (drop (Suc i0) vs) (?B0, ?B1 \<union> set core, r0, r1 + w, ?p0, ?p1 @ [pad]) (ls,ms,t)))
        + 58 * (vm (P - (?B1 \<union> set core)) + vm (P - ?B0)) + 50 * (?n - Suc i0))"
    unfolding split_pot_alt[OF s'e] hs' Bun B1' by (simp add: add_ac)
  show "split_pot s' + ((e + (1200 * (cH T * spent) + 8) - t) + (26 * pn + 20) + 30) \<le> split_pot s"
    unfolding pot pot' by (rule accept_arith[OF tb c26 vc1 i])
  show "k1 < length pads1" "pads1 ! k1 = None" using inv(12,13) kl by (simp_all add: nth_append)
  have "vm (?B1 \<union> set core) \<le> T" by (rule vm_le_T) (use inv(5) core(2) in auto)
  then show "r1 + w < max_snat 64" using rw fit_T by simp
  show "\<forall>x\<in>set (take cn pv). x < length ban1 \<and> x < length mass" using core(2) inv(3) PN mlen by (auto simp: cp(1))
  have "vol pad = vm (set pad)" by (simp add: vm_def vol_eq_sum[OF af(10)])
  also have "\<dots> \<le> T" by (rule vm_le_T) (use af(4) in auto)
  finally show "pn < max_snat 64" using pnv fit_T by simp
qed


lemma visit_other:
  assumes I: "split_inv R s" and s: "s = (i0,0,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)"
    and i: "i0 < length vs" and c: "c = vs ! i0" "c \<notin> sp_B0 s" "c \<notin> sp_B1 s"
    and sched: "center_schedule (bits T + 2) False False 1 c (sp_B0 s) (sp_B1 s) (lab,seen,e)
      = ((res, (ls,ms,t)), fb, spent)"
    and res: "res = BothHeavy \<or> res = Stuck"
    and tb: "t \<le> e + (1200 * (cH T * spent) + 8)"
  defines "s' \<equiv> (Suc i0, if res = BothHeavy then 3 else 4, if res = BothHeavy then c else hc, k0, k1, r0, r1,
       pads0, pads1, ban0, ban1, ls, ms, t)"
  shows "split_inv R s'" "split_pot s' + ((e + (1200 * (cH T * spent) + 8) - t) + 30) \<le> split_pot s"
proof -
  let ?m = "(lab,seen,e)" and ?B0 = "sp_B0 s" and ?B1 = "sp_B1 s" and ?p0 = "sp_p0 s" and ?p1 = "sp_p1 s"
  let ?n = "length vs"
  have inv: "marks_ok ?m" "heavy_marks_ok ban0" "heavy_marks_ok ban1" "?B0 \<subseteq> P" "?B1 \<subseteq> P"
    "r0 = vm ?B0" "r1 = vm ?B1" "k0 \<le> i0" "k1 \<le> i0"
    "pads0 = map lpiece ?p0 @ replicate (?n - k0) None" "length ?p0 = k0"
    "pads1 = map lpiece ?p1 @ replicate (?n - k1) None" "length ?p1 = k1"
    "split_loop (drop i0 vs) (sp_sides s) ?m = R"
    using I by (simp_all add: split_inv_def s)
  have cP: "c \<in> P" "c < N" using nth_mem[OF i] c(1) PN by (auto simp: P_def)
  have tc: "try_center (bits T + 2) False False 1 c ?B0 ?B1 ?m = (res, (ls,ms,t))"
    using center_schedule_result[of "bits T + 2" False False 1 c ?B0 ?B1 ?m] sched by simp
  have fuel: "T \<le> 1 * 2 ^ (bits T + 1)" using less_two_power_bits[of T] by simp
  have mk: "marks_ok (ls,ms,t)"
    using try_center_ok[OF cP(2,1) dvs PN Tl _ _ fuel inv(1), of False False ?B0 ?B1] tc T1 by (simp add: numeral_2_eq_2)
  have hs: "sp_sides s = (?B0, ?B1, r0, r1, ?p0, ?p1)" by (simp add: sp_sides_def s)
  have dr: "drop i0 vs = c # drop (Suc i0) vs" using i c(1) by (simp add: Cons_nth_drop_Suc)
  have s'e: "s' = (Suc i0, if res = BothHeavy then 3 else 4, if res = BothHeavy then c else hc, k0, k1, r0, r1,
       pads0, pads1, ban0, ban1, ls, ms, t)" by (simp add: s'_def)
  have same: "sp_B0 s' = ?B0" "sp_B1 s' = ?B1" "sp_p0 s' = ?p0" "sp_p1 s' = ?p1"
    by (simp_all add: s'e s sp_B0_def sp_B1_def sp_p0_def sp_p1_def)
  have loop: "split_loop (drop i0 vs) (sp_sides s) ?m = (if res = BothHeavy then heavy_cover c (ls,ms,t) else (None, (ls,ms,t)))"
    unfolding dr hs using c(2,3) tc res by auto
  have meas: "snd (measured_split (drop i0 vs) (sp_sides s) ?m) = 2 * spent + (if res = BothHeavy then 2 * T else 0)"
    unfolding dr hs measured_split_step[OF c(2,3) sched] using res by auto
  show "split_inv R s'"
    unfolding split_inv_alt[OF s'e] same using inv loop mk i cP by (auto simp: Let_def)
  have pot: "split_pot s = e + (700 * (cH T * (2 * spent + (if res = BothHeavy then 2 * T else 0)))
      + 58 * (vm (P - ?B0) + vm (P - ?B1)) + 50 * (?n - i0))"
    unfolding split_pot_alt[OF s] meas by simp
  have pot': "split_pot s' = t + (if res = BothHeavy then 1400 * (cH T * T) else 0)"
    unfolding split_pot_alt[OF s'e] by simp
  show "split_pot s' + ((e + (1200 * (cH T * spent) + 8) - t) + 30) \<le> split_pot s"
    unfolding pot pot' using tb i by (cases "res = BothHeavy") (simp_all add: algebra_simps)
qed



lemma marks_for_of:
  assumes "mem_marks mem" "heavy_marks_ok ban" "B = {v. v < N \<and> ban ! v = 1}" "B \<subseteq> P"
  shows "marks_for mem ban B"
  using assms PN unfolding marks_for_def by auto

lemma split_visit_correct:
  assumes I: "split_inv R s" and s: "s = (i0,0,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)"
    and i: "i0 < length vs" and c: "c = vs ! i0" "c \<notin> sp_B0 s" "c \<notin> sp_B1 s"
    and mem: "mem_marks mem" and fit: "split_fit" and fuel: "fuel = bits T + 2" and q: "quarter = (T + 3) div 4"
  shows "split_visit N st0 to0 eid0 st1 to1 eid1 cst mass d mem S L T fuel quarter c (Suc i0) hc k0 k1 r0 r1
      pads0 pads1 ban0 ban1 lab seen e
    \<le> SPECT (emb' (\<lambda>s'. split_inv R s' \<and> split_pot s' + 20 \<le> split_pot s) (\<lambda>s'. ecredits (split_pot s - split_pot s' - 20)))"
proof -
  let ?m = "(lab,seen,e)" and ?B0 = "sp_B0 s" and ?B1 = "sp_B1 s"
  have inv: "marks_ok ?m" "heavy_marks_ok ban0" "heavy_marks_ok ban1" "?B0 \<subseteq> P" "?B1 \<subseteq> P"
    using I by (simp_all add: split_inv_def s)
  have cP: "c \<in> P" "c < N" using nth_mem[OF i] c(1) PN by (auto simp: P_def)
  have B0e: "?B0 = {v. v < N \<and> ban0 ! v = 1}" "?B1 = {v. v < N \<and> ban1 ! v = 1}" by (simp_all add: s sp_B0_def sp_B1_def)
  have ctx: "center_ctx c ?B0 ?B1 mem ban0 ban1"
    using cP mem fit marks_for_of[OF mem inv(2) B0e(1) inv(4)] marks_for_of[OF mem inv(3) B0e(2) inv(5)] by simp
  obtain out_o z fb spent where sched: "center_schedule (bits T + 2) False False 1 c ?B0 ?B1 ?m = ((out_o, z), fb, spent)"
    by (metis prod.exhaust)
  have tc: "try_center (bits T + 2) False False 1 c ?B0 ?B1 ?m = (out_o, z)"
    using center_schedule_result[of "bits T + 2" False False 1 c ?B0 ?B1 ?m] sched by simp
  have tcf: "try_center fuel False False 1 c ?B0 ?B1 ?m = (out_o, z)" using tc fuel by simp
  have spf: "center_spent c ?B0 ?B1 fuel ?m = spent" using sched fuel by simp
  note ct = center_trials_correct[OF ctx inv(1) T1, of fuel]
  show ?thesis unfolding split_visit_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF ct])
    subgoal premises p for r
    proof -
      obtain res ls ms t pv cn pn where r: "r = (res,ls,ms,t,pv,cn,pn)" by (metis prod.exhaust)
      have z: "z = (ls,ms,t)" and co: "center_out out_o res pv cn pn" and tb: "t \<le> e + (1200 * (cH T * spent) + 8)"
        using p by (simp_all add: r tcf[simplified] spf[simplified])
      have sched': "center_schedule (bits T + 2) False False 1 c ?B0 ?B1 ?m = ((out_o, (ls,ms,t)), fb, spent)"
        using sched z by simp
      have fitT: "T < max_snat 64" using fit by simp
      show ?thesis
      proof (cases out_o)
        case (Accept sd core pad)
        have co': "res = sd + 1" "core = take cn pv" "pad = take pn pv" "cn \<le> pn" "pn \<le> length pv"
          using co by (simp_all add: center_out_def Accept)
        have sd: "sd = 0 \<or> sd = 1" using accept_facts(8)[OF inv(1) cP(1) c(2,3) sched'[unfolded Accept]] .
        show ?thesis
        proof (cases "sd = 0")
          case True
          note V = visit_accept0[OF I s i c sched'[unfolded Accept True] co'(2-5) tb fitT]
          have "k0 \<le> i0" using I by (simp add: split_inv_def s)
          then have k1: "k0 + 1 < max_snat 64" using i n_le_T fitT by simp
          note acc = accept_side_correct[OF co'(4,5) V(7) V(6) V(3,4) k1 V(5), of quarter]
          show ?thesis
            apply (simp only: r prod.case co'(1) True add_0 SPECc2_def)
            apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF acc])
            apply ((rule emb'_leI, (use V(1,2) q co'(5) in \<open>simp add: min_absorb1\<close>; fail),
                (credits_bound, use V(2) q co'(5) spf[simplified] in \<open>simp add: min_absorb1\<close>)) | (simp; fail))+
            done
        next
          case False
          then have sd1: "sd = 1" using sd by simp
          note V = visit_accept1[OF I s i c sched'[unfolded Accept sd1] co'(2-5) tb fitT]
          have "k1 \<le> i0" using I by (simp add: split_inv_def s)
          then have k1: "k1 + 1 < max_snat 64" using i n_le_T fitT by simp
          note acc = accept_side_correct[OF co'(4,5) V(7) V(6) V(3,4) k1 V(5), of quarter]
          show ?thesis
            apply (simp only: r prod.case co'(1) sd1 SPECc2_def)
            apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF acc])
            apply ((rule emb'_leI, (use V(1,2) q co'(5) in \<open>simp add: min_absorb1\<close>; fail),
                (credits_bound, use V(2) q co'(5) spf[simplified] in \<open>simp add: min_absorb1\<close>)) | (simp; fail))+
            done
        qed
      next
        case BothHeavy
        have r3: "res = 3" using co by (simp add: center_out_def BothHeavy)
        note V = visit_other[OF I s i c sched'[unfolded BothHeavy] _ tb, simplified]
        show ?thesis
          apply (simp only: r prod.case r3 SPECc2_def)
          apply (refine_vcg \<open>-\<close>)
          by ((rule emb'_leI, (use V in simp; fail), (credits_bound, use V spf[simplified] in simp)) | (simp; fail))+
      next
        case Stuck
        have r0: "res = 0" using co by (simp add: center_out_def Stuck)
        note V = visit_other[OF I s i c sched'[unfolded Stuck] _ tb, simplified]
        show ?thesis
          apply (simp only: r prod.case r0 SPECc2_def)
          apply (refine_vcg \<open>-\<close>)
          by ((rule emb'_leI, (use V in simp; fail), (credits_bound, use V spf[simplified] in simp)) | (simp; fail))+
      qed
    qed
    done
qed


lemma split_skip:
  assumes I: "split_inv R s" and s: "s = (i0,0,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)"
    and i: "i0 < length vs" and c: "c = vs ! i0" "c \<in> sp_B0 s \<or> c \<in> sp_B1 s"
  defines "s' \<equiv> (Suc i0,0,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)"
  shows "split_inv R s'" "split_pot s' + 50 = split_pot s"
proof -
  have dr: "drop i0 vs = c # drop (Suc i0) vs" using i c(1) by (simp add: Cons_nth_drop_Suc)
  have same: "sp_B0 s' = sp_B0 s" "sp_B1 s' = sp_B1 s" "sp_p0 s' = sp_p0 s" "sp_p1 s' = sp_p1 s" "sp_sides s' = sp_sides s"
    by (simp_all add: s'_def s sp_B0_def sp_B1_def sp_p0_def sp_p1_def sp_sides_def)
  have hs: "sp_sides s = (sp_B0 s, sp_B1 s, r0, r1, sp_p0 s, sp_p1 s)" by (simp add: sp_sides_def s)
  have loop: "split_loop (drop i0 vs) (sp_sides s) (lab,seen,e) = split_loop (drop (Suc i0) vs) (sp_sides s) (lab,seen,e)"
    unfolding dr hs using c(2) by auto
  have meas: "measured_split (drop i0 vs) (sp_sides s) (lab,seen,e) = measured_split (drop (Suc i0) vs) (sp_sides s) (lab,seen,e)"
    unfolding dr hs using c(2) by auto
  show "split_inv R s'" using I i loop unfolding split_inv_alt[OF s] split_inv_alt[OF s'_def[unfolded atomize_eq]] same
    by auto
  show "split_pot s' + 50 = split_pot s"
    unfolding split_pot_alt[OF s] split_pot_alt[OF s'_def[unfolded atomize_eq]] same meas using i by simp
qed

lemma split_step_correct:
  assumes I: "split_inv R s" and g: "case s of (i,out,_) \<Rightarrow> out = 0 \<and> i < length vs"
    and mem: "mem_marks mem" and fit: "split_fit" and fuel: "fuel = bits T + 2" and q: "quarter = (T + 3) div 4"
  shows "split_step N st0 to0 eid0 st1 to1 eid1 cst mass d mem S L T fuel quarter vs s \<le>
    SPECT (emb' (\<lambda>s'. split_inv R s' \<and> split_pot s' + (1 + 2) \<le> split_pot s)
      (\<lambda>s'. ecredits (split_pot s - split_pot s' - (1 + 2))))"
proof -
  obtain i0 out hc k0 k1 r0 r1 pads0 pads1 ban0 ban1 lab seen e
    where s: "s = (i0,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)" by (metis prod.exhaust)
  have out: "out = 0" and i: "i0 < length vs" using g by (simp_all add: s)
  have s0: "s = (i0,0,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)" using s out by simp
  have inv: "heavy_marks_ok ban0" "heavy_marks_ok ban1" using I by (simp_all add: split_inv_def s)
  let ?c = "vs ! i0"
  have cN: "?c < N" using nth_mem[OF i] PN by (auto simp: P_def)
  have inB: "(?c \<in> sp_B0 s \<or> ?c \<in> sp_B1 s) = (ban0 ! ?c = 1 \<or> ban1 ! ?c = 1)"
    using cN by (simp add: s sp_B0_def sp_B1_def)
  note skip = split_skip[OF I s0 i refl]
  note visit = split_visit_correct[OF I s0 i refl _ _ mem fit fuel q, unfolded Suc_eq_plus1 s0]
  have fitn: "i0 + 1 < max_snat 64" using i n_le_T fit by simp
  show ?thesis unfolding s0 split_step_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply ((rule emb'_leI, (use skip inB in \<open>simp add: s0[symmetric]\<close>; fail),
        (credits_sum, use skip inB in \<open>simp add: s0[symmetric] credit_sums\<close>))
      | (rule gwp_use_spec[OF visit], (use inB in \<open>simp add: s0[symmetric]\<close>; fail)+,
         rule emb'_leI, (simp; fail), (credits_sum, simp add: credit_sums))
      | (use i inv cN fitn in simp; fail))+
    done
qed

end

context split_graph
begin

lemma split_cond_correct:
  "split_cond n s \<le> SPECT [(case s of (i,out,_) \<Rightarrow> out = 0 \<and> i < n) \<mapsto>
     lift_acost (Abstract_Cost.cost ''icmp_eq'' 1 + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''icmp_slt'' 1)]"
proof -
  obtain i out rest where s: "s = (i,out,rest)" by (metis prod.exhaust)
  show ?thesis unfolding s split_cond_def prod.case SPECc2_def SPECT_single_emb'
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    by (rule emb_leI, simp, simp add: lift_acost_propagate lift_acost_cost, sc_solve, simp add: one_enat_def)+
qed

lemma cond_credits: "Abstract_Cost.cost ''icmp_eq'' 1 + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''icmp_slt'' (1::nat) \<le> credits 1"
  unfolding credits_def less_eq_acost_def
  by (simp add: the_acost_propagate Abstract_Cost.cost_def zero_acost_def llvm_currencies_def)

abbreviation "split_s0 lab seen e \<equiv> (0::nat,0::nat,0::nat,0::nat,0::nat,0::nat,0::nat,
  replicate (length vs) None :: cpiece option list, replicate (length vs) None :: cpiece option list,
  replicate N (0::nat), replicate N (0::nat), lab, seen, e)"

lemma split_init:
  assumes m: "marks_ok (lab,seen,e)"
  shows "split_inv (split (lab,seen,e)) (split_s0 lab seen e)"
    "split_pot (split_s0 lab seen e) = e + 700 * (cH T * snd (measured_split vs ({},{},0,0,[],[]) (lab,seen,e)))
       + 58 * (T + T) + 50 * length vs"
proof -
  have B: "sp_B0 (split_s0 lab seen e) = {}" "sp_B1 (split_s0 lab seen e) = {}"
    by (simp_all add: sp_B0_def sp_B1_def)
  have p: "sp_p0 (split_s0 lab seen e) = []" "sp_p1 (split_s0 lab seen e) = []"
    by (simp_all add: sp_p0_def sp_p1_def)
  have sides: "sp_sides (split_s0 lab seen e) = ({},{},0,0,[],[])" by (simp add: sp_sides_def B p)
  have vmP: "vm P = T" by (simp add: vm_def T_def P_def vol_eq_sum[OF dvs])
  show "split_inv (split (lab,seen,e)) (split_s0 lab seen e)"
    unfolding split_inv_def prod.case B p sides using m by (simp add: split_def vm_def)
  show "split_pot (split_s0 lab seen e) = e + 700 * (cH T * snd (measured_split vs ({},{},0,0,[],[]) (lab,seen,e)))
       + 58 * (T + T) + 50 * length vs"
    unfolding split_pot_def prod.case B sides by (simp add: vmP)
qed

lemma split_loop_correct:
  assumes m: "marks_ok (lab,seen,e)" and mem: "mem_marks mem" and fit: "split_fit"
    and fuel: "fuel = bits T + 2" and q: "quarter = (T + 3) div 4"
  shows "monadic_WHILEIT (\<lambda>_. True) (split_cond (length vs))
      (split_step N st0 to0 eid0 st1 to1 eid1 cst mass d mem S L T fuel quarter vs) (split_s0 lab seen e)
    \<le> SPECT (emb' (\<lambda>s. split_inv (split (lab,seen,e)) s \<and> \<not> (case s of (i,out,_) \<Rightarrow> out = 0 \<and> i < length vs)
          \<and> split_pot s \<le> split_pot (split_s0 lab seen e))
      (\<lambda>s. ecredits (split_pot (split_s0 lab seen e) - split_pot s + (1 + 2))))"
  by (rule while_credits[OF split_init(1)[OF m] split_cond_correct cond_credits
      split_step_correct[OF _ _ mem fit fuel q]])

end


context split_graph
begin

lemma split_pot_final:
  assumes "\<not> (case s of (i,out,_) \<Rightarrow> out = 0 \<and> i < length vs)" "split_inv R s"
  shows "split_pot s \<ge> (case s of (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e) \<Rightarrow>
    e + (if out = 3 then 1400 * (cH T * T) else 0))"
  using assms by (cases s) (auto simp: split_pot_def)

lemma fuel_bits: "1 \<le> x \<Longrightarrow> Discrete.log x + 3 = bits x + 2"
  by (simp add: bits_is_bit_length bit_length_def)

lemma log_le_self: "1 \<le> x \<Longrightarrow> Suc (Discrete.log x) \<le> x"
proof -
  assume "1 \<le> x"
  then have b: "2 ^ Discrete.log x \<le> x" by (intro Discrete.log_exp2_le) simp
  have a: "Discrete.log x < 2 ^ Discrete.log x" by (rule less_exp)
  show ?thesis using order.strict_trans2[OF a b] by simp
qed

definition split_bound :: nat where "split_bound = 23800 * (cH T * T) + 400 * T + 1034000"

lemma mem_init:
  assumes "set vs \<subseteq> {..<N}"
  shows "mem_marks (fold (\<lambda>x a. a[x := 1]) vs (replicate N (0::nat)))"
  using assms fold_mark_nth[of _ "replicate N (0::nat)" 1 vs] by (auto simp: P_def)

end


context split_graph
begin

abbreviation "clean_marks ban \<equiv> length ban = N \<and> (\<forall>v<N. v \<notin> P \<longrightarrow> ban ! v = (0::nat))"

lemma inv_clean: "heavy_marks_ok ban \<Longrightarrow> {v. v < N \<and> ban ! v = 1} \<subseteq> P \<Longrightarrow> clean_marks ban"
  by (auto simp: le_Suc_eq)

lemma keep_ban: "set vs \<subseteq> {..<N} \<Longrightarrow> length (ban::nat list) = N \<Longrightarrow>
    filter (keep_of ban 1 1 False) vs = filter (\<lambda>v. v \<notin> {v. v < N \<and> ban ! v = 1}) vs"
  by (rule filter_cong) auto

theorem split_finish_correct:
  assumes I: "split_inv R sf" and stop: "\<not> (case sf of (i,out,_) \<Rightarrow> out = 0 \<and> i < length vs)"
    and sf: "sf = (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab,seen,e)"
    and mem: "mem_marks mem" and fit: "split_fit"
  defines "X \<equiv> (if out = 3 then 1400 * (cH T * T) + 35 * length vs + 1032300 else 0)"
  shows "split_finish N st0 to0 eid0 st1 to1 eid1 cst mass d mem L T vs (length vs) out hc k0 k1 pads0 pads1 ban0 ban1 lab seen e
    \<le> SPECT (emb' (\<lambda>(ok,cover,nc,ban0',ban1',lab',seen',e'). snd R = (lab',seen',e') \<and> (ok \<longleftrightarrow> fst R \<noteq> None)
         \<and> (\<forall>cl. fst R = Some cl \<longrightarrow> cover = map opiece cl \<and> nc = length cl)
         \<and> clean_marks ban0' \<and> clean_marks ban1' \<and> e' \<le> e + X)
      (\<lambda>(ok,cover,nc,ban0',ban1',lab',seen',e'). ecredits (e + X + 60 * length vs + 50 - e')))"
proof -
  let ?n = "length vs" and ?B0 = "sp_B0 sf" and ?B1 = "sp_B1 sf" and ?p0 = "sp_p0 sf" and ?p1 = "sp_p1 sf"
  have inv: "i \<le> ?n" "out \<le> 4" "marks_ok (lab,seen,e)" "heavy_marks_ok ban0" "heavy_marks_ok ban1" "?B0 \<subseteq> P" "?B1 \<subseteq> P"
    "k0 \<le> i" "k1 \<le> i"
    "pads0 = map lpiece ?p0 @ replicate (?n - k0) None" "length ?p0 = k0"
    "pads1 = map lpiece ?p1 @ replicate (?n - k1) None" "length ?p1 = k1"
    "out = 0 \<longrightarrow> split_loop (drop i vs) (sp_sides sf) (lab,seen,e) = R"
    "out = 1 \<longrightarrow> R = (Some (light_cover 0 ?B0 ?p0), (lab,seen,e))"
    "out = 2 \<longrightarrow> R = (Some (light_cover 1 ?B1 ?p1), (lab,seen,e))"
    "out = 3 \<longrightarrow> R = heavy_cover hc (lab,seen,e) \<and> hc \<in> P"
    "out = 4 \<longrightarrow> R = (None, (lab,seen,e))"
    using I[unfolded split_inv_alt[OF sf]] by blast+
  have B: "?B0 = {v. v < N \<and> ban0 ! v = 1}" "?B1 = {v. v < N \<and> ban1 ! v = 1}" by (simp_all add: sf sp_B0_def sp_B1_def)
  have c0: "clean_marks ban0" "clean_marks ban1"
    using inv_clean[OF inv(4) inv(6)[unfolded B(1)]] inv_clean[OF inv(5) inv(7)[unfolded B(2)]] by simp_all
  have Tm: "T < max_snat 64" using fit by simp
  have nm: "?n < max_snat 64" using n_le_T Tm by simp
  have vsN: "set vs \<subseteq> {..<N}" using PN by (simp add: P_def)
  have inb: "\<forall>x\<in>set vs. x < length ban0" "\<forall>x\<in>set vs. x < length ban1" using vsN inv(4,5) by auto
  have kn: "k0 \<le> ?n" "k1 \<le> ?n" using inv(1,8,9) by simp_all
  have pl: "pads0 = map lpiece ?p0 @ replicate (length pads0 - length ?p0) None" "length ?p0 \<le> length pads0"
    "pads1 = map lpiece ?p1 @ replicate (length pads1 - length ?p1) None" "length ?p1 \<le> length pads1"
    using inv(10-13) kn by simp_all
  have km: "k0 + 1 < max_snat 64" "k1 + 1 < max_snat 64" "k0 < max_snat 64" "k1 < max_snat 64"
    using kn n_le_T fit T1 by simp_all
  have D0: "drop_pads pads0 k0 \<le> SPECT (emb (\<lambda>_. True) (ecredits (6 * k0 + 3)))"
    by (rule drop_pads_correct) (use inv(10,11) kn km in \<open>auto simp: nth_append\<close>)
  have D1: "drop_pads pads1 k1 \<le> SPECT (emb (\<lambda>_. True) (ecredits (6 * k1 + 3)))"
    by (rule drop_pads_correct) (use inv(12,13) kn km in \<open>auto simp: nth_append\<close>)
  note L0 = light_cover0_correct[OF refl nm inb(1) pl(1,2) inv(11)[symmetric] km(1)]
  note L1 = light_cover1_correct[OF refl nm inb(2) pl(3,4) inv(13)[symmetric] km(2)]
  have kb0: "filter (keep_of ban0 1 1 False) vs = filter (\<lambda>v. v \<notin> ?B0) vs"
    unfolding B(1) by (rule keep_ban[OF vsN]) (use inv(4) in simp)
  have kb1: "filter (keep_of ban1 1 1 False) vs = filter (\<lambda>v. v \<notin> ?B1) vs"
    unfolding B(2) by (rule keep_ban[OF vsN]) (use inv(5) in simp)
  have lc0: "map opiece (light_cover 0 ?B0 ?p0) = map lpiece (?p0 @ [filter (keep_of ban0 1 1 False) vs])"
    unfolding kb0 by (simp add: light_cover_def centry_def)
  have lc1: "map opiece (light_cover 1 ?B1 ?p1) = map lpiece (rev (?p1 @ [filter (keep_of ban1 1 1 False) vs]))"
    unfolding kb1 by (simp add: light_cover_def centry_def rev_map)
  have ll: "length (light_cover sd B ps) = Suc (length ps)" for sd B ps by (simp add: light_cover_def Let_def)
  have none: "R = (None, (lab,seen,e))" if "out \<noteq> 1" "out \<noteq> 2" "out \<noteq> 3"
  proof (cases "out = 4")
    case True then show ?thesis using inv(18) by simp
  next
    case False
    then have o0: "out = 0" using that inv(2) by simp
    then have "i = ?n" using stop inv(1) sf by simp
    then show ?thesis using inv(14) o0 by (simp add: sp_sides_def)
  qed
  show ?thesis
  proof (cases "out = 1")
    case True
    show ?thesis unfolding split_finish_def SPECc2_def True
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF L0] gwp_use_spec[OF D1])
      apply ((rule emb'_leI, (use inv(15) True lc0 c0 inv(11) in \<open>simp add: X_def ll\<close>; fail),
          (simp only: prod.case, credits_sum, use kn inv(11,13) in simp)) | (simp; fail))+
      done
  next
    case n1: False
    show ?thesis
    proof (cases "out = 2")
      case True
      show ?thesis unfolding split_finish_def SPECc2_def True
        apply (rule gwp_specifies_I)
        apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF L1] gwp_use_spec[OF D0])
        apply ((rule emb'_leI, (use inv(16) True lc1 c0 inv(13) in \<open>simp add: X_def ll\<close>; fail),
            (simp only: prod.case, credits_sum, use kn inv(11,13) in simp)) | (simp; fail))+
        done
    next
      case n2: False
      show ?thesis
      proof (cases "out = 3")
        case True
        have hc: "hc \<in> P" and R3: "R = heavy_cover hc (lab,seen,e)" using inv(17) True by simp_all
        note H = heavy_split_correct[OF inv(3) hc mem inv(4,5) fit]
        show ?thesis unfolding split_finish_def SPECc2_def True
          apply (rule gwp_specifies_I)
          apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF D0] gwp_use_spec[OF D1] gwp_use_spec[OF H])
          apply ((rule emb'_leI, (use R3 c0 True in \<open>auto simp: X_def\<close>; fail),
              (simp only: prod.case, credits_sum, use kn inv(11,13) True in \<open>simp add: X_def\<close>)) | (simp; fail))+
          done
      next
        case n3: False
        have R0: "R = (None, (lab,seen,e))" by (rule none[OF n1 n2 n3])
        show ?thesis unfolding split_finish_def SPECc2_def new_cover_def mop_oarray_new_def mop_olist_new_def
          apply (rule gwp_specifies_I)
          apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF D0] gwp_use_spec[OF D1])
          apply ((rule emb'_leI, (use R0 c0 n1 n2 n3 in \<open>simp add: X_def\<close>; fail),
              (simp only: prod.case, credits_sum, use kn n3 in \<open>simp add: X_def credit_sums\<close>)) | (use n1 n2 n3 in simp; fail))+
          done
      qed
    qed
  qed
qed

end


context split_graph
begin

lemma clear_zero:
  assumes "clean_marks a"
  shows "fold (\<lambda>x a. a[x := 0]) vs a = replicate N 0"
proof (rule nth_equalityI)
  show "length (fold (\<lambda>x a. a[x := 0]) vs a) = length (replicate N (0::nat))" using assms by simp
  fix v assume "v < length (fold (\<lambda>x a. a[x := 0]) vs a)"
  then have v: "v < N" "v < length a" using assms by simp_all
  show "fold (\<lambda>x a. a[x := 0]) vs a ! v = replicate N 0 ! v"
    using fold_mark_nth[OF v(2), of 0 vs] assms v by (auto simp: P_def)
qed

lemma split_clear_correct:
  assumes "clean_marks mem" "clean_marks ban0" "clean_marks ban1" and nm: "length vs < max_snat 64"
  shows "split_clear vs (length vs) mem ban0 ban1 \<le> SPECT (emb (\<lambda>r. r = (replicate N 0, replicate N 0, replicate N 0))
    (ecredits (24 * length vs + 9)))"
proof -
  have vsN: "set vs \<subseteq> {..<N}" using PN by (simp add: P_def)
  have M: "mark_prefix vs (length vs) a 0 \<le> SPECT (emb (\<lambda>r. r = replicate N 0) (ecredits (8 * length vs + 3)))"
    if "clean_marks a" for a :: "nat list"
  proof -
    have m: "mark_prefix vs (length vs) a 0 \<le> SPECT (emb (\<lambda>r. r = fold (\<lambda>x a. a[x := 0]) vs a)
        (lift_acost (row_loop_cost (length vs) mark_charge)))"
      using mark_prefix_correct[of "length vs" vs a 0] nm vsN that by auto
    show ?thesis
      apply (rule spec_to_credits[OF m[unfolded clear_zero[OF that]]])
       apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
      by (simp only: credit_sums; simp)
  qed
  show ?thesis unfolding split_clear_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF M[OF assms(1)]] gwp_use_spec[OF M[OF assms(2)]] gwp_use_spec[OF M[OF assms(3)]])
    apply (rule emb_leI, simp)
    apply credits_sum
    by simp
qed

lemma split_total_arith:
  fixes n T HW HT P0 Pf e e' e2 X R :: nat
  assumes "HW \<le> 34 * HT" "n \<le> T" "P0 = e + 700 * HW + 58 * (T + T) + 50 * n" "e' + R \<le> Pf" "Pf \<le> P0"
    "e2 \<le> e' + X" "X \<le> R + 35 * n + 1032300"
  shows "(9 * n + 3) + 5 * T + 3 + (8 * n + 3) + 2 * (n + 5) + (P0 - Pf + 3) + (e' + X + 60 * n + 50 - e2) + (24 * n + 9)
      \<le> e + (23800 * HT + 400 * T + 1034000) - e2"
    "e2 \<le> e + (23800 * HT + 400 * T + 1034000)"
  using assms by simp_all

theorem split_prog_correct:
  assumes m: "marks_ok (lab,seen,e)" and fit: "split_fit"
  shows "split_prog N st0 to0 eid0 st1 to1 eid1 cst mass L S vs (length vs) d (replicate N 0) (replicate N 0) (replicate N 0)
      lab seen e
    \<le> SPECT (emb' (\<lambda>(ok,cover,nc,mem',ban0',ban1',lab',seen',e'). mem' = replicate N 0 \<and> ban0' = replicate N 0
         \<and> ban1' = replicate N 0 \<and> snd (split (lab,seen,e)) = (lab',seen',e') \<and> (ok \<longleftrightarrow> fst (split (lab,seen,e)) \<noteq> None)
         \<and> (\<forall>cl. fst (split (lab,seen,e)) = Some cl \<longrightarrow> cover = map opiece cl \<and> nc = length cl) \<and> e' \<le> e + split_bound)
      (\<lambda>(ok,cover,nc,mem',ban0',ban1',lab',seen',e'). ecredits (e + split_bound - e')))"
proof -
  let ?n = "length vs" and ?R = "split (lab,seen,e)"
  have Tm: "T < max_snat 64" using fit by simp
  have nT: "?n \<le> T" by (rule n_le_T)
  have nm: "?n < max_snat 64" using nT Tm by simp
  have vsN: "set vs \<subseteq> {..<N}" using PN by (simp add: P_def)
  have Tv: "sum_list (map (\<lambda>x. mass ! x) (take ?n vs)) = T" by (simp add: T_def vol_def)
  have VOL: "volume_prefix vs ?n mass \<le> SPECT (emb (\<lambda>w. w = T) (ecredits (9 * ?n + 3)))"
  proof -
    have v: "volume_prefix vs ?n mass \<le> SPECT (emb (\<lambda>w. w = T) (lift_acost (row_loop_cost ?n volume_charge)))"
      using volume_prefix_correct[of ?n vs mass] nm vsN mlen Tm Tv by auto
    show ?thesis
      apply (rule spec_to_credits[OF v])
       apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
      by (simp only: credit_sums; simp)
  qed
  have LOG: "log2_iter T \<le> SPECT (emb (\<lambda>r. r = Discrete.log T) (ecredits (5 * T)))"
  proof -
    have s: "Sum_any (the_acost (Suc (Discrete.log T) *m log_body)) = 5 * Suc (Discrete.log T)"
      by (simp only: credit_sums; simp)
    show ?thesis
      apply (rule spec_to_credits[OF log_budget])
       apply simp
      unfolding s using log_le_self[OF T1] by simp
  qed
  have MEM: "mark_prefix vs ?n (replicate N 0) 1 \<le> SPECT (emb (\<lambda>a. a = fold (\<lambda>x a. a[x := 1]) vs (replicate N 0))
      (ecredits (8 * ?n + 3)))"
  proof -
    have mk: "mark_prefix vs ?n (replicate N 0) 1 \<le> SPECT (emb (\<lambda>a. a = fold (\<lambda>x a. a[x := 1]) vs (replicate N 0))
        (lift_acost (row_loop_cost ?n mark_charge)))"
      using mark_prefix_correct[of ?n vs "replicate N (0::nat)" 1] nm vsN by auto
    show ?thesis
      apply (rule spec_to_credits[OF mk])
       apply (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def)
      by (simp only: credit_sums; simp)
  qed
  note mem = mem_init[OF vsN]
  note LOOP = split_loop_correct[OF m mem fit fuel_bits[OF T1] refl]
  have lt3: "Discrete.log T + 3 < max_snat 64" "T + 3 < max_snat 64"
    using log_le_self[OF T1] Tm fit by (simp_all add: max_snat_def)
  note init = split_init[OF m]
  have W0: "snd (measured_split vs ({},{},0,0,[],[]) (lab,seen,e)) \<le> 34 * T"
    using split_ball_budgets[OF m] by simp
  show ?thesis unfolding split_prog_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF VOL])
    subgoal premises A1 for tv
      unfolding A1 apply (rule gwp_bindT_I, rule gwp_use_spec[OF LOG])
      subgoal premises A2 for lg
        unfolding A2 SPECc2_def apply (refine_vcg \<open>-\<close>)
        apply (rule gwp_use_spec[OF MEM])
        subgoal premises A3 for mm
          unfolding A3 new_cover_def mop_oarray_new_def mop_olist_new_def apply (refine_vcg \<open>-\<close>)
          apply (rule gwp_use_spec[OF LOOP])
          subgoal premises A4 for sf
          proof -
            obtain i out hc k0 k1 r0 r1 pads0 pads1 ban0 ban1 lab' seen' e' where
              sf: "sf = (i,out,hc,k0,k1,r0,r1,pads0,pads1,ban0,ban1,lab',seen',e')" by (metis prod.exhaust)
            have I: "split_inv ?R sf" and stop: "\<not> (case sf of (i,out,_) \<Rightarrow> out = 0 \<and> i < length vs)"
              and Ple: "split_pot sf \<le> split_pot (split_s0 lab seen e)" using A4 by blast+
            note FIN = split_finish_correct[OF I stop sf mem fit]
            have Pf: "split_pot sf \<ge> e' + (if out = 3 then 1400 * (cH T * T) else 0)"
              using split_pot_final[OF stop I] by (simp add: sf)
            have HW: "cH T * snd (measured_split vs ({},{},0,0,[],[]) (lab,seen,e)) \<le> 34 * (cH T * T)"
              using mult_le_mono2[OF W0, of "cH T"] by (simp add: mult.left_commute)
            show ?thesis unfolding sf prod.case
              apply (rule gwp_bindT_I, rule gwp_use_spec[OF FIN])
              subgoal premises A5 for rf
              proof -
                obtain ok cover nc b0 b1 l2 s2 e2 where rf: "rf = (ok,cover,nc,b0,b1,l2,s2,e2)" by (metis prod.exhaust)
                let ?X = "if out = 3 then 1400 * (cH T * T) + 35 * length vs + 1032300 else 0"
                have F: "snd ?R = (l2,s2,e2)" "ok \<longleftrightarrow> fst ?R \<noteq> None"
                  "\<forall>cl. fst ?R = Some cl \<longrightarrow> cover = map opiece cl \<and> nc = length cl"
                  "clean_marks b0" "clean_marks b1" "e2 \<le> e' + ?X"
                  using A5 by (simp_all add: rf)
                have cm: "clean_marks (fold (\<lambda>x a. a[x := 1]) vs (replicate N (0::nat)))" using mem by simp
                note CLR = split_clear_correct[OF cm F(4) F(5) nm]
                have Xle: "?X \<le> (if out = 3 then 1400 * (cH T * T) else 0) + 35 * length vs + 1032300" by simp
                note AR = split_total_arith[OF HW nT init(2) Pf Ple F(6) Xle]
                show ?thesis unfolding rf prod.case
                  apply (rule gwp_bindT_I, rule gwp_use_spec[OF CLR])
                  subgoal premises A6 for rc
                    unfolding A6 prod.case
                    apply (refine_vcg \<open>-\<close>)
                    apply (rule emb'_leI)
                    subgoal using F AR(2) by (auto simp: split_bound_def)
                    apply (simp only: prod.case)
                    apply credits_sum
                    apply (cases "out = 3")
                    subgoal using AR(1) by (simp add: split_bound_def credit_sums sf)
                    subgoal using AR(1) by (simp add: split_bound_def credit_sums sf)
                    done
                  done
              qed
              done
          qed
          by (simp_all add: Autoref_Tagging.PROTECT_def)
        using lt3 by simp_all
      done
    done
qed

end

subsection \<open>Refinement to LLVM\<close>

sepref_register mark_prefix volume_prefix copy_prefix filter_marked mark_test mop_oarray_extract mop_oarray_upd mop_oarray_free new_cover
sepref_def new_cover_impl is "new_cover" :: "vid_assn\<^sup>k \<rightarrow>\<^sub>a cover_assn"
  unfolding new_cover_def by sepref
sepref_def mark_prefix_impl is "uncurry3 mark_prefix"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>d *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a array_assn vid_assn"
  unfolding mark_prefix_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref
sepref_def volume_prefix_impl is "uncurry2 volume_prefix"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding volume_prefix_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref
sepref_def copy_prefix_impl is "uncurry copy_prefix"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a array_assn vid_assn"
  unfolding copy_prefix_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref
sepref_def mark_test_impl is "uncurry4 mark_test"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a bool1_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a bool1_assn"
  unfolding mark_test_def by sepref
sepref_def filter_marked_impl is "uncurry5 filter_marked"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      *\<^sub>a bool1_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a array_assn vid_assn"
  unfolding filter_marked_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_register accept_side
sepref_def accept_side_impl is "uncurry8 accept_side"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      *\<^sub>a cover_assn\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a cover_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a bool1_assn"
  unfolding accept_side_def apply (annot_snat_const "TYPE(64)") by sepref


sepref_register drop_pads light_cover0 light_cover1
sepref_def drop_pads_impl is "uncurry drop_pads"
  :: "cover_assn\<^sup>d *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a unit_assn"
  unfolding drop_pads_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref
sepref_def light_cover0_impl is "uncurry4 light_cover0"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a cover_assn\<^sup>d *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a cover_assn \<times>\<^sub>a vid_assn"
  unfolding light_cover0_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref
sepref_def light_cover1_impl is "uncurry4 light_cover1"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a cover_assn\<^sup>d *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a cover_assn \<times>\<^sub>a vid_assn"
  unfolding light_cover1_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_register split_ball_prog heavy_search heavy_split
sepref_def heavy_split_impl is "uncurry20 heavy_split"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_kbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a cover_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn"
  unfolding heavy_split_def heavy_side_def heavy_groups_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_register center_trials split_cond
sepref_def split_prog_impl is "uncurry19 split_prog"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a light_kbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a bool1_assn \<times>\<^sub>a cover_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a light_vbuf
       \<times>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn"
  unfolding split_prog_def split_cond_def split_step_def split_visit_def split_finish_def split_clear_def
  apply (annot_snat_const "TYPE(64)") by sepref

end
