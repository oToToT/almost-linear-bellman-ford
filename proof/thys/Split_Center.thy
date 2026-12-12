section \<open>The budget loop for one split center\<close>
theory Split_Center
  imports Light_Trial Credits "Mikan_Math.Split_Budget"
begin

text \<open>
  \<open>try_center\<close> of \<open>Split_Model\<close> tries both directions with budget \<open>b\<close>, doubling it (capped by the
  piece volume \<open>T\<close>) until one direction accepts a light core or both are heavy. The program
  keeps the model's fuel \<open>bits T + 2\<close> in its state. Region membership and the banned sets are
  arrays with marks \<open>1\<close>: \<open>v \<in> P - B\<close> iff \<open>mem!v = 1\<close> and \<open>ban!v \<noteq> 1\<close>.

  A light trial with budget \<open>b\<close> costs \<open>A b\<close> amortised credits, paying one counter renewal with
  the ball epoch as potential. A round makes at most two trials, so with the budget sum \<open>spent\<close>
  of \<open>center_schedule\<close> the loop costs at most \<open>e - e' + 1200 H spent\<close> credits plus a constant,
  where \<open>e\<close> and \<open>e'\<close> are the epochs before and after and \<open>H = 1 + log (T + 1)\<close>.
\<close>

lemma (in bsearch) in_llvm_light_trial_cost: "in_llvm (light_trial_cost N' e b T)"
  by (simp add: light_trial_cost_def renew_cost_def ball_cost_def bpop_charge_def bedge_charge_def
      bcond_cost_def bbody_fix_def settle_fix_def for_exit_cost_def for_it_cost_def pop_cost_def
      down_iter_cost_def down_body_cost_def swap_cost_def brelax_cost_def brelax_fix_def push_cost_def
      up_iter_cost_def up_body_cost_def light_budget_def growth_budget_def Let_def)

subsection \<open>The program\<close>

definition side_trial where
  "side_trial h n st to eid cst mass d e mem ban c b lab seen S L T pv =
     MIf h (RETURN (lab,seen,e,pv,0::nat,2::nat,0::nat,0::nat))
       (light_trial n st to eid cst mass d e mem 1 ban 1 c b lab seen S L T)"

type_synonym center_state = "nat \<times> bool \<times> bool \<times> nat \<times> nat \<times> int list \<times> nat list \<times> nat \<times> nat list \<times> nat \<times> nat"

definition center_cond :: "center_state \<Rightarrow> (bool, ecost) nrest" where
  "center_cond = (\<lambda>(f,h0,h1,b,res,lab,seen,e,pv,cn,pn). doN {
     live \<leftarrow> SPECc2 ''icmp_eq'' (=) res 0;
     MIf live (SPECc2 ''icmp_slt'' (<) 0 f) (RETURN False)
   })"

definition center_finish where
  "center_finish f h0 h1 b code0 code1 lab seen e pv cn pn T = doN {
     heavy0 \<leftarrow> SPECc2 ''icmp_eq'' (=) code0 (2::nat);
     h0 \<leftarrow> SPECc2 ''or'' (\<or>) h0 heavy0;
     heavy1 \<leftarrow> SPECc2 ''icmp_eq'' (=) code1 (2::nat);
     h1 \<leftarrow> SPECc2 ''or'' (\<or>) h1 heavy1;
     both \<leftarrow> SPECc2 ''and'' (\<and>) h0 h1;
     MIf both (RETURN (f,h0,h1,b,3::nat,lab,seen,e,pv,cn,pn)) (doN {
       ASSERT (b + b < max_snat 64);
       b2 \<leftarrow> SPECc2 ''add'' (+) b b;
       small \<leftarrow> SPECc2 ''icmp_slt'' (<) b2 T;
       b \<leftarrow> MIf small (RETURN b2) (RETURN T);
       RETURN (f,h0,h1,b,0,lab,seen,e,pv,cn,pn)
     })
   }"

definition center_side1 where
  "center_side1 n st1 to1 eid1 cst mass d mem ban1 c S L T f h0 h1 b code0 lab seen e pv = doN {
     (lab,seen,e,pv,q,code1,cn,pn) \<leftarrow> side_trial h1 n st1 to1 eid1 cst mass d e mem ban1 c b lab seen S L T pv;
     light1 \<leftarrow> SPECc2 ''icmp_eq'' (=) code1 1;
     MIf light1 (RETURN (f,h0,h1,b,2,lab,seen,e,pv,cn,pn)) (center_finish f h0 h1 b code0 code1 lab seen e pv cn pn T)
   }"

definition center_step where
  "center_step n st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 c S L T =
    (\<lambda>(f,h0,h1,b,res::nat,lab,seen,e,pv,cn,pn). doN {
       ASSERT (1 \<le> f);
       f \<leftarrow> SPECc2 ''sub'' (-) f 1;
       (lab,seen,e,pv,q,code0,cn,pn) \<leftarrow> side_trial h0 n st0 to0 eid0 cst mass d e mem ban0 c b lab seen S L T pv;
       light0 \<leftarrow> SPECc2 ''icmp_eq'' (=) code0 1;
       MIf light0 (RETURN (f,h0,h1,b,1,lab,seen,e,pv,cn,pn))
         (center_side1 n st1 to1 eid1 cst mass d mem ban1 c S L T f h0 h1 b code0 lab seen e pv)
     })"

definition center_trials where
  "center_trials n st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 c S L T fuel lab seen e = doN {
     pv \<leftarrow> mop_array_new vid_assn 0 0;
     (f,h0,h1,b,res,lab,seen,e,pv,cn,pn) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) center_cond
       (center_step n st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 c S L T)
       (fuel,False,False,1,0,lab,seen,e,pv,0,0);
     RETURN (res,lab,seen,e,pv,cn,pn)
   }"

subsection \<open>Correctness and amortised cost\<close>

abbreviation "trial_amort T b \<equiv> 26 + 156*Suc b*Suc(Discrete.log(Suc b)) + (b+2)*(39+5*Suc(Discrete.log T)) + 13*b"
abbreviation "cH T \<equiv> Suc (Discrete.log (Suc T))"

lemma trial_amort_le:
  assumes b: "1 \<le> b" "b \<le> T"
  shows "trial_amort T b \<le> 483 * (b * cH T)"
proof -
  define X where "X = b * cH T"
  have l1: "Suc (Discrete.log (Suc b)) \<le> cH T" using b by (simp add: Discrete.log_le_iff)
  have l2: "Suc (Discrete.log T) \<le> cH T" by (simp add: Discrete.log_le_iff)
  have b1: "b \<le> X" unfolding X_def by simp
  have a: "Suc b*Suc(Discrete.log(Suc b)) \<le> (2*b)*cH T"
    using b l1 by (intro mult_le_mono) simp_all
  have a': "156*Suc b*Suc(Discrete.log(Suc b)) \<le> 312*X"
  proof -
    have "156*(Suc b*Suc(Discrete.log(Suc b))) \<le> 156*((2*b)*cH T)" using a by (rule mult_le_mono2)
    also have "\<dots> = 312*X" unfolding X_def by (simp only: mult.assoc[symmetric]; simp)
    finally show ?thesis by (simp only: mult.assoc)
  qed
  have c: "(b+2)*(39+5*Suc(Discrete.log T)) \<le> (3*b)*(44*cH T)"
    using b l2 by (intro mult_le_mono) simp_all
  have c': "(b+2)*(39+5*Suc(Discrete.log T)) \<le> 132*X"
  proof -
    have "(3*b)*(44*cH T) = 132*X" unfolding X_def by (simp only: mult.assoc mult.left_commute[of b]; simp)
    then show ?thesis using c by simp
  qed
  have e: "26 + 13*b \<le> 39*X" using b b1 by linarith
  have gen: "\<And>p q r::nat. p \<le> 312*X \<Longrightarrow> q \<le> 132*X \<Longrightarrow> r \<le> 39*X \<Longrightarrow> p + q + r \<le> 483*X" by simp
  have "trial_amort T b = 156*Suc b*Suc(Discrete.log(Suc b)) + (b+2)*(39+5*Suc(Discrete.log T)) + (26 + 13*b)"
    by simp
  then show ?thesis using gen[OF a' c' e] unfolding X_def by simp
qed

lemma trial_round_le:
  assumes b: "1 \<le> b" "b \<le> T"
  shows "2 * (trial_amort T b + 1) + 30 \<le> 1200 * (b * cH T)"
proof -
  have x: "1 \<le> b * cH T" using b by simp
  have gen: "\<And>A X::nat. A \<le> 483*X \<Longrightarrow> 1 \<le> X \<Longrightarrow> 2*(A+1)+30 \<le> 1200*X" by simp
  show ?thesis by (rule gen[OF trial_amort_le[OF b] x])
qed

context split_call
begin

lemma ball_epoch:
  "ball s ok cap b c (lab,seen,e) = ((l,ms,t),pts,inc) \<Longrightarrow> t = (if e = epoch_last then 1 else Suc e)"
  unfolding ball_def renew_def by (auto split: option.splits if_splits)

lemma sh_light_epoch:
  "sh_light s B b c (lab,seen,e) = (r,pts,(l,ms,t)) \<Longrightarrow> t = (if e = epoch_last then 1 else Suc e)"
  unfolding sh_light_def by (auto split: prod.splits dest: ball_epoch)

lemma sh_light_counts:
  assumes "sh_light s B b c m = (Light cn pn, pts, m')"
  shows "cn \<le> pn" "pn \<le> length pts"
proof -
  obtain m1 inc where bl: "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m = (m1, pts, inc)"
    and ls: "shells.lsearch mass pts inc d S L T 0 = Light cn pn"
    using assms by (auto simp: sh_light_def split: prod.splits)
  interpret Sh: shells mass pts inc d S L T .
  obtain i where i: "cn = Sh.cnt (i - 1)" "pn = Sh.cnt i"
    using Sh.lsearch_light[OF ls] by auto
  obtain zs where "upto (Sh.rad i) pts = upto (Sh.rad (i - 1)) pts @ zs"
    using upto_mono[OF Sh.rad_mono[of "i - 1" i]] by auto
  then show "cn \<le> pn" using i by (simp add: Sh.cnt_def)
  show "pn \<le> length pts" using i by (simp add: Sh.cnt_def upto_def length_takeWhile_le)
qed

definition marks_for :: "nat list \<Rightarrow> nat list \<Rightarrow> nat set \<Rightarrow> bool" where
  "marks_for mem ban B \<longleftrightarrow> length mem = N \<and> length ban = N \<and> (\<forall>v<N. (v \<in> P \<and> v \<notin> B) \<longleftrightarrow> mem!v = 1 \<and> ban!v \<noteq> 1)"

definition side_post where
  "side_post c h s B b m = (\<lambda>(ls,ms,t,pv'::nat list,q,code::nat,cn,pn). (\<exists>pts.
      (if h then (Heavy,[],m) else sh_light s B b c m) = (unpack_light code cn pn,pts,(ls,ms,t))
      \<and> (code = 1 \<longrightarrow> take q pv' = map snd pts \<and> pn \<le> q \<and> cn \<le> pn))
      \<and> marks_ok (ls,ms,t) \<and> code \<le> 2)"

abbreviation "trial_fit b \<equiv> N < 2^62 \<and> length to0 < 2^62 \<and> length to1 < 2^62 \<and> (\<forall>i<length cst. \<bar>cst!i\<bar> < 2^62)
  \<and> Suc b < 2^62 \<and> d < max_snat 64 \<and> T < max_snat 64 \<and> T \<le> 2^L"

lemma side_trial_correct:
  assumes m: "marks_ok (lab,seen,e)" and c: "c < N" and cls: "marks_for mem ban B"
    and fit: "trial_fit b" and s: "s = 0 \<or> s = 1"
  shows "side_trial h N (sst s) (sto s) (seid s) cst mass d e mem ban c b lab seen S L T pv \<le>
    SPECT (emb' (\<lambda>r. side_post c h s B b (lab,seen,e) r \<and> fst (snd (snd r)) \<le> e + trial_amort T b)
      (\<lambda>r. ecredits (e + (trial_amort T b + 1) - fst (snd (snd r)))))"
proof (cases h)
  case True
  have eq: "side_trial h N (sst s) (sto s) (seid s) cst mass d e mem ban c b lab seen S L T pv =
      SPECT [(lab,seen,e,pv,0,2,0,0) \<mapsto> Abstract_Cost.cost ''if'' 1]"
    unfolding side_trial_def MIf_def using True by (simp add: consume_RETURNT)
  have c: "Abstract_Cost.cost ''if'' (1::enat) \<le> ecredits (e + (trial_amort T b + 1) - e)"
    by (rule ecredits_trans[OF atom_le_ecredits(7)]) simp
  show ?thesis unfolding eq using m c True by (auto simp: le_fun_def emb'_def side_post_def)
next
  case False
  have cl: "length mem = N" "length ban = N" "\<forall>v<N. (v\<in>P \<and> v\<notin>B) \<longleftrightarrow> mem!v=1 \<and> ban!v\<noteq>1"
    using cls by (simp_all add: marks_for_def)
  have rg: "N<2^62" "length(sto s)<2^62" "\<forall>i<length cst. \<bar>cst!i\<bar><2^62" "Suc b<2^62"
    using fit s by (auto simp: sto_def)
  have ft: "d<max_snat 64" "T<max_snat 64" "T\<le>2^L" using fit by simp_all
  note run = light_trial_correct[OF m c cl rg ft]
  interpret Bs: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>_. True" mass c 0 0
    by unfold_locales (use side_csr c in auto)
  have ep: "N < epoch_last" "e \<le> epoch_last" using fit m by (simp_all add: marks_ok_def)
  note credit = Bs.light_trial_credits[OF ep, of b T]
  have wf: "wfR2 (light_trial_cost N e b T)" by (rule in_llvm_wfR2[OF Bs.in_llvm_light_trial_cost])
  have sum: "Sum_any (the_acost (light_trial_cost N e b T + Abstract_Cost.cost ''store'' 1))
      = Sum_any (the_acost (light_trial_cost N e b T)) + 1"
    by (simp only: sum_credits_add[OF wf wfR2_cost] sum_credits_single)
  have am: "light_trial N (sst s) (sto s) (seid s) cst mass d e mem 1 ban 1 c b lab seen S L T \<le>
      SPECT (emb' (\<lambda>r. (case r of (ls,ms,t,pv,q,code,cn,pn) \<Rightarrow> \<exists>pts.
         sh_light s B b c (lab,seen,e) = (unpack_light code cn pn,pts,(ls,ms,t))
         \<and> marks_ok (ls,ms,t) \<and> unpack_light code cn pn \<noteq> Fail \<and> take q pv=map snd pts
         \<and> q\<le>b \<and> pn\<le>q \<and> length pv=Suc b) \<and> fst (snd (snd r)) \<le> e + trial_amort T b)
       (\<lambda>r. ecredits (e + trial_amort T b - fst (snd (snd r)))))"
  proof (rule spec_to_amortised[OF run Bs.in_llvm_light_trial_cost])
    fix r assume q: "case r of (ls,ms,t,pv,q,code,cn,pn) \<Rightarrow> \<exists>pts.
         sh_light s B b c (lab,seen,e) = (unpack_light code cn pn,pts,(ls,ms,t))
         \<and> marks_ok (ls,ms,t) \<and> unpack_light code cn pn \<noteq> Fail \<and> take q pv=map snd pts
         \<and> q\<le>b \<and> pn\<le>q \<and> length pv=Suc b"
    then have "fst (snd (snd r)) = (if e = epoch_last then 1 else Suc e)"
      by (auto split: prod.splits dest: sh_light_epoch)
    then show "Sum_any (the_acost (light_trial_cost N e b T)) + fst (snd (snd r)) \<le> e + trial_amort T b"
      using credit sum by simp
  qed
  show ?thesis unfolding side_trial_def MIf_def using False
    apply (simp only: if_False)
    apply (rule gwp_specifies_I)
    apply (rule gwp_consume)
    apply (rule gwp_use_spec[OF am])
    subgoal premises p for r
    proof -
      obtain ls ms t pv' q code cn pn where r: "r = (ls,ms,t,pv',q,code,cn,pn)"
        by (cases r; rename_tac g; case_tac g) blast
      obtain pts where res: "sh_light s B b c (lab,seen,e) = (unpack_light code cn pn,pts,(ls,ms,t))"
        and ok: "marks_ok (ls,ms,t)" "unpack_light code cn pn \<noteq> Fail" "take q pv'=map snd pts" "pn\<le>q"
        and t: "t \<le> e + trial_amort T b"
        using p by (auto simp: r)
      have code: "code \<le> 2" using ok(2) by (auto split: if_splits)
      have le: "code = 1 \<longrightarrow> cn \<le> pn" using sh_light_counts(1)[of s B b c "(lab,seen,e)" cn pn pts] res by auto
      have cost: "ecredits (e + trial_amort T b - t) + Abstract_Cost.cost ''if'' 1 \<le> ecredits (e + (trial_amort T b + 1) - t)"
        apply credits_bound using t by simp
      show ?thesis
        using res ok code le t cost by (auto simp: r emb'_def side_post_def add.commute)
    qed
    done
qed


abbreviation "finish_state f h0 h1 b code0 code1 lab seen e pv cn pn \<equiv>
  (let a = h0 \<or> code0 = (2::nat); k = h1 \<or> code1 = (2::nat) in
   (f, a, k, if a \<and> k then b else min (2*b) T, if a \<and> k then 3::nat else 0, lab, seen, e, pv, cn, pn))"

lemma center_finish_correct:
  assumes "b + b < max_snat 64"
  shows "center_finish f h0 h1 b code0 code1 lab seen e pv cn pn T \<le>
    SPECT (emb (\<lambda>s'. s' = finish_state f h0 h1 b code0 code1 lab seen e pv cn pn) (ecredits 10))"
  unfolding center_finish_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply (rule emb_leI, (auto simp: Let_def min_def mult_2; fail), (credits_bound, simp))+
  using assms by simp

lemma take_pts:
  assumes "take q pv = map snd pts" "cn \<le> pn" "pn \<le> length pts"
  shows "take cn pv = map snd (take cn pts)" "take pn pv = map snd (take pn pts)" "pn \<le> length pv"
proof -
  have l: "length pts = min q (length pv)" using arg_cong[OF assms(1), of length] by simp
  have pq: "pn \<le> q" "cn \<le> q" using assms(2,3) l by auto
  have "take pn pv = take pn (take q pv)" "take cn pv = take cn (take q pv)" by (simp_all add: take_take min_absorb1 pq)
  then show "take cn pv = map snd (take cn pts)" "take pn pv = map snd (take pn pts)"
    using assms(1) by (simp_all add: take_map)
  show "pn \<le> length pv" using assms(3) l by simp
qed


definition center_epoch :: "center_state \<Rightarrow> nat" where
  "center_epoch s = (case s of (f,h0,h1,b,res,lab,seen,e,pv,cn,pn) \<Rightarrow> e)"

lemma center_epoch_simp[simp]: "center_epoch (f,h0,h1,b,res,lab,seen,e,pv,cn,pn) = e"
  by (simp add: center_epoch_def)

lemma side1_trial_correct:
  assumes m: "marks_ok (lab,seen,e)" and c: "c < N" and cls: "marks_for mem ban B" and fit: "trial_fit b"
  shows "side_trial h N st1 to1 eid1 cst mass d e mem ban c b lab seen S L T pv \<le>
    SPECT (emb' (\<lambda>r. side_post c h 1 B b (lab,seen,e) r \<and> fst (snd (snd r)) \<le> e + trial_amort T b)
      (\<lambda>r. ecredits (e + (trial_amort T b + 1) - fst (snd (snd r)))))"
  using side_trial_correct[OF m c cls fit, of 1] by (simp add: sst_def sto_def seid_def)

lemma side0_trial_correct:
  assumes m: "marks_ok (lab,seen,e)" and c: "c < N" and cls: "marks_for mem ban B" and fit: "trial_fit b"
  shows "side_trial h N st0 to0 eid0 cst mass d e mem ban c b lab seen S L T pv \<le>
    SPECT (emb' (\<lambda>r. side_post c h 0 B b (lab,seen,e) r \<and> fst (snd (snd r)) \<le> e + trial_amort T b)
      (\<lambda>r. ecredits (e + (trial_amort T b + 1) - fst (snd (snd r)))))"
  using side_trial_correct[OF m c cls fit, of 0] by (simp add: sst_def sto_def seid_def)

lemma center_side1_correct:
  assumes m: "marks_ok (lab,seen,e)" and c: "c < N" and cls: "marks_for mem ban1 B1" and fit: "trial_fit b"
    and bb: "b + b < max_snat 64"
  shows "center_side1 N st1 to1 eid1 cst mass d mem ban1 c S L T f h0 h1 b code0 lab seen e pv \<le>
    SPECT (emb' (\<lambda>s'. \<exists>ls ms t pv' q code1 cn pn. side_post c h1 1 B1 b (lab,seen,e) (ls,ms,t,pv',q,code1,cn,pn)
         \<and> t \<le> e + trial_amort T b
         \<and> s' = (if code1 = 1 then (f,h0,h1,b,2,ls,ms,t,pv',cn,pn) else finish_state f h0 h1 b code0 code1 ls ms t pv' cn pn))
      (\<lambda>s'. ecredits (e + (trial_amort T b + 1) - center_epoch s' + 12)))"
proof -
  note side = side1_trial_correct[OF m c cls fit, of h1 pv]
  show ?thesis unfolding center_side1_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF side])
    subgoal premises p for r
    proof -
      obtain ls ms t pv' q code1 cn pn where r: "r = (ls,ms,t,pv',q,code1,cn,pn)"
        by (cases r; rename_tac g; case_tac g) blast
      have post: "side_post c h1 1 B1 b (lab,seen,e) (ls,ms,t,pv',q,code1,cn,pn)" "t \<le> e + trial_amort T b"
        using p by (simp_all add: r)
      show ?thesis unfolding r prod.case
        apply (refine_vcg \<open>-\<close>)
        subgoal
          apply (rule emb'_leI)
          subgoal using post by (intro exI[of _ ls] exI[of _ ms] exI[of _ t] exI[of _ pv'] exI[of _ q]
              exI[of _ code1] exI[of _ cn] exI[of _ pn]) simp
          by (simp, credits_bound, simp)
        apply (rule gwp_use_spec[OF center_finish_correct[OF bb]])
        apply (rule emb'_leI)
        subgoal using post by (intro exI[of _ ls] exI[of _ ms] exI[of _ t] exI[of _ pv'] exI[of _ q]
            exI[of _ code1] exI[of _ cn] exI[of _ pn]) (simp add: Let_def)
        by (simp add: Let_def center_epoch_def, credits_bound, simp)
    qed
    done
qed


definition center_inv where
  "center_inv c B0 B1 R s \<longleftrightarrow> (case s of (f,h0,h1,b,res,lab,seen,e,pv,cn,pn) \<Rightarrow>
     marks_ok (lab,seen,e) \<and> 1 \<le> b \<and> b \<le> T \<and> res \<le> 3
     \<and> (res = 0 \<longrightarrow> try_center f h0 h1 b c B0 B1 (lab,seen,e) = R)
     \<and> (res = 1 \<longrightarrow> R = (Accept 0 (take cn pv) (take pn pv), (lab,seen,e)) \<and> cn \<le> pn \<and> pn \<le> length pv)
     \<and> (res = 2 \<longrightarrow> R = (Accept 1 (take cn pv) (take pn pv), (lab,seen,e)) \<and> cn \<le> pn \<and> pn \<le> length pv)
     \<and> (res = 3 \<longrightarrow> R = (BothHeavy, (lab,seen,e))))"

definition center_pot where
  "center_pot c B0 B1 s = (case s of (f,h0,h1,b,res,lab,seen,e,pv,cn,pn) \<Rightarrow>
     e + (if res = 0 then 1200 * (cH T * snd (snd (center_schedule f h0 h1 b c B0 B1 (lab,seen,e)))) else 0))"

lemma center_pot_live: "center_pot c B0 B1 (f,h0,h1,b,0::nat,lab,seen,e,pv,cn,pn) =
    e + 1200 * (cH T * snd (snd (center_schedule f h0 h1 b c B0 B1 (lab,seen,e))))"
  by (simp add: center_pot_def)

lemma center_pot_done: "(res::nat) \<noteq> 0 \<Longrightarrow> center_pot c B0 B1 (f,h0,h1,b,res,lab,seen,e,pv,cn,pn) = e"
  by (simp add: center_pot_def)

lemma round_arith1:
  fixes t0 e A W Z :: nat
  assumes "t0 \<le> e + A" "2*(A+1)+30 \<le> W"
  shows "3 + (e + (A + 1) - t0) \<le> e + W + Z - (t0 + Z) - 3" "t0 + Z + 3 \<le> e + W + Z"
  using assms by simp_all

lemma round_arith2:
  fixes t0 t1 e A W Z :: nat
  assumes "t0 \<le> e + A" "t1 \<le> t0 + A" "2*(A+1)+30 \<le> W"
  shows "3 + (e + (A + 1) - t0) + (t0 + (A + 1) - t1 + 12) \<le> e + W + Z - (t1 + Z) - 3" "t1 + Z + 3 \<le> e + W + Z"
  using assms by simp_all

lemma unpack_cases: "code \<le> (2::nat) \<Longrightarrow> (unpack_light code cn pn = Light cn pn \<longleftrightarrow> code = 1)
    \<and> (unpack_light code cn pn = Heavy \<longleftrightarrow> code = 2) \<and> (unpack_light code cn pn = Unfinished \<longleftrightarrow> code = 0)
    \<and> unpack_light code cn pn \<noteq> Fail"
  by auto

abbreviation "center_ctx c B0 B1 mem ban0 ban1 \<equiv> c \<in> P \<and> c < N \<and> marks_for mem ban0 B0 \<and> marks_for mem ban1 B1
  \<and> trial_fit T \<and> T + T < max_snat 64"

lemma center_step_correct:
  assumes ctx: "center_ctx c B0 B1 mem ban0 ban1"
    and I: "center_inv c B0 B1 R s" and g: "(case s of (f,h0,h1,b,res,_) \<Rightarrow> res = 0 \<and> 0 < f)"
  shows "center_step N st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 c S L T s \<le>
    SPECT (emb' (\<lambda>s'. center_inv c B0 B1 R s' \<and> center_pot c B0 B1 s' + (1 + 2) \<le> center_pot c B0 B1 s)
      (\<lambda>s'. ecredits (center_pot c B0 B1 s - center_pot c B0 B1 s' - (1 + 2))))"
proof -
  obtain f h0 h1 b res lab seen e pv cn pn where s: "s = (f,h0,h1,b,res,lab,seen,e,pv,cn,pn)"
    by (cases s; rename_tac g; case_tac g) blast
  obtain f' where f: "f = Suc f'" and res: "res = 0" using g by (cases f) (auto simp: s)
  let ?m = "(lab,seen,e)"
  have inv: "marks_ok ?m" "1 \<le> b" "b \<le> T" "try_center (Suc f') h0 h1 b c B0 B1 ?m = R"
    using I by (simp_all add: s f res center_inv_def)
  have fitb: "trial_fit b" using ctx inv(3) by auto
  have bb: "b + b < max_snat 64" using ctx inv(3) by simp
  have cl: "marks_for mem ban0 B0" "marks_for mem ban1 B1" "c < N" using ctx by simp_all
  define W where "W = 1200 * (b * cH T)"
  have W: "2 * (trial_amort T b + 1) + 30 \<le> W" unfolding W_def by (rule trial_round_le[OF inv(2,3)])
  note side0 = side0_trial_correct[OF inv(1) cl(3) cl(1) fitb, of h0 pv]
  have pot_fin: "center_pot c B0 B1 (Suc f',h0,h1,b,0::nat,lab,seen,e,pv,cn,pn) = e + W + 0"
    if sp: "snd (snd (center_schedule (Suc f') h0 h1 b c B0 B1 ?m)) = b"
    unfolding center_pot_live sp W_def by (simp add: mult.commute)
  show ?thesis unfolding s f res center_step_def prod.case SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF side0])
    subgoal premises p0 for r0
    proof -
      obtain ls0 ms0 t0 pv0 q0 code0 cn0 pn0 where r0: "r0 = (ls0,ms0,t0,pv0,q0,code0,cn0,pn0)"
        by (cases r0; rename_tac g; case_tac g) blast
      obtain pts0 where run0: "(if h0 then (Heavy,[],?m) else sh_light 0 B0 b c ?m)
            = (unpack_light code0 cn0 pn0,pts0,(ls0,ms0,t0))"
        and light0: "code0 = 1 \<longrightarrow> take q0 pv0 = map snd pts0 \<and> pn0 \<le> q0 \<and> cn0 \<le> pn0"
        and m1: "marks_ok (ls0,ms0,t0)" and c0: "code0 \<le> 2" and t0: "t0 \<le> e + trial_amort T b"
        using p0 by (auto simp: r0 side_post_def)
      note uc0 = unpack_cases[OF c0, of cn0 pn0]
      show ?thesis unfolding r0 prod.case
        apply (refine_vcg \<open>-\<close>)
        subgoal \<comment> \<open>side 0 accepts\<close>
        proof -
          assume l: "code0 = 1"
          have nh: "\<not> h0" using run0 l by (cases h0) auto
          have sh: "sh_light 0 B0 b c ?m = (Light cn0 pn0, pts0, (ls0,ms0,t0))" using run0 nh l by simp
          note cnt = sh_light_counts[OF sh]
          note tk = take_pts[of q0 pv0 pts0 cn0 pn0] light0 l cnt
          have round: "center_round h0 h1 b c B0 B1 ?m = Finish (Accept 0 (map snd (take cn0 pts0)) (map snd (take pn0 pts0))) (ls0,ms0,t0)"
            using sh nh by (simp add: center_round_def)
          have R: "R = (Accept 0 (take cn0 pv0) (take pn0 pv0), (ls0,ms0,t0))"
            using inv(4)[unfolded try_center_round round] tk by simp
          have sp: "snd (snd (center_schedule (Suc f') h0 h1 b c B0 B1 ?m)) = b" by (simp add: round)
          note ar = round_arith1[OF t0 W, of 0]
          show ?thesis
            unfolding pot_fin[OF sp]
            apply (rule emb'_leI)
            subgoal using R tk inv m1 ar(2) by (simp add: center_inv_def center_pot_done)
            apply credits_bound
            using ar(1) by (simp add: center_pot_done)
        qed
        apply (rule gwp_use_spec[OF center_side1_correct[OF m1 cl(3) cl(2) fitb bb]])
        subgoal premises p1 for s'
        proof -
          have nl: "code0 \<noteq> 1" using p1 by auto
          obtain ls1 ms1 t1 pv1 q1 code1 cn1 pn1 where
            post1: "side_post c h1 1 B1 b (ls0,ms0,t0) (ls1,ms1,t1,pv1,q1,code1,cn1,pn1)" and t1: "t1 \<le> t0 + trial_amort T b"
            and s': "s' = (if code1 = 1 then (f',h0,h1,b,2,ls1,ms1,t1,pv1,cn1,pn1)
                     else finish_state f' h0 h1 b code0 code1 ls1 ms1 t1 pv1 cn1 pn1)"
            using p1 by (simp only: diff_Suc_1) blast
          obtain pts1 where run1: "(if h1 then (Heavy,[],(ls0,ms0,t0)) else sh_light 1 B1 b c (ls0,ms0,t0))
              = (unpack_light code1 cn1 pn1,pts1,(ls1,ms1,t1))"
            and light1: "code1 = 1 \<longrightarrow> take q1 pv1 = map snd pts1 \<and> pn1 \<le> q1 \<and> cn1 \<le> pn1"
            and m2: "marks_ok (ls1,ms1,t1)" and c1: "code1 \<le> 2"
            using post1 unfolding side_post_def prod.case by blast
          note uc1 = unpack_cases[OF c1, of cn1 pn1]
          define r0v where "r0v = unpack_light code0 cn0 pn0"
          define r1v where "r1v = unpack_light code1 cn1 pn1"
          have run0': "(if h0 then (Heavy,[],?m) else sh_light 0 B0 b c ?m) = (r0v,pts0,(ls0,ms0,t0))"
            using run0 by (simp only: r0v_def)
          have run1': "(if h1 then (Heavy,[],(ls0,ms0,t0)) else sh_light 1 B1 b c (ls0,ms0,t0)) = (r1v,pts1,(ls1,ms1,t1))"
            using run1 by (simp only: r1v_def)
          have r0c: "r0v = Heavy \<or> r0v = Unfinished" using uc0 nl c0 by (auto simp: r0v_def)
          have round: "center_round h0 h1 b c B0 B1 ?m = (case r1v of
              Light cn pn \<Rightarrow> Finish (Accept 1 (map snd (take cn pts1)) (map snd (take pn pts1))) (ls1,ms1,t1)
            | Fail \<Rightarrow> Finish Stuck (ls1,ms1,t1)
            | _ \<Rightarrow> (if (h0 \<or> r0v = Heavy) \<and> (h1 \<or> r1v = Heavy)
                   then Finish BothHeavy (ls1,ms1,t1)
                   else Retry (h0 \<or> r0v = Heavy) (h1 \<or> r1v = Heavy) (ls1,ms1,t1)))"
            using r0c unfolding center_round_def run0' prod.case
            by (elim disjE; simp only: lresult.case run1' prod.case)
          note ar = round_arith2[OF t0 t1 W]
          show ?thesis
          proof (cases "code1 = 1")
            case True
            have nh: "\<not> h1" using run1 True by (cases h1) auto
            have sh: "sh_light 1 B1 b c (ls0,ms0,t0) = (Light cn1 pn1, pts1, (ls1,ms1,t1))" using run1 nh True by simp
            note cnt = sh_light_counts[OF sh]
            note tk = take_pts[of q1 pv1 pts1 cn1 pn1] light1 True cnt
            have rd: "center_round h0 h1 b c B0 B1 ?m = Finish (Accept 1 (map snd (take cn1 pts1)) (map snd (take pn1 pts1))) (ls1,ms1,t1)"
              using round True uc1 by (simp add: r1v_def)
            have R: "R = (Accept 1 (take cn1 pv1) (take pn1 pv1), (ls1,ms1,t1))"
              using inv(4)[unfolded try_center_round rd] tk by simp
            have sp: "snd (snd (center_schedule (Suc f') h0 h1 b c B0 B1 ?m)) = b" by (simp add: rd)
            have st: "s' = (f',h0,h1,b,2,ls1,ms1,t1,pv1,cn1,pn1)" using s' True by simp
            show ?thesis
              unfolding pot_fin[OF sp] st
              apply (rule emb'_leI)
              subgoal using R tk inv m2 ar(2)[of 0] by (simp add: center_inv_def center_pot_done)
              apply credits_bound
              using ar(1)[of 0] by (simp add: center_pot_done)
          next
            case False
            let ?a = "h0 \<or> code0 = 2" and ?k = "h1 \<or> code1 = 2"
            have hv: "(h0 \<or> r0v = Heavy) = ?a" "(h1 \<or> r1v = Heavy) = ?k"
              using uc0 uc1 by (auto simp: r0v_def r1v_def)
            have r1c: "r1v = Heavy \<or> r1v = Unfinished"
              using uc1 False c1 by (auto simp: r1v_def)
            have rd: "center_round h0 h1 b c B0 B1 ?m = (if ?a \<and> ?k then Finish BothHeavy (ls1,ms1,t1)
                else Retry ?a ?k (ls1,ms1,t1))"
              using r1c unfolding round hv by (elim disjE; simp only: lresult.case)
            show ?thesis
            proof (cases "?a \<and> ?k")
              case True
              have R: "R = (BothHeavy, (ls1,ms1,t1))" using inv(4)[unfolded try_center_round rd] True by simp
              have sp: "snd (snd (center_schedule (Suc f') h0 h1 b c B0 B1 ?m)) = b" using True by (simp add: rd)
              have st: "s' = (f',?a,?k,b,3,ls1,ms1,t1,pv1,cn1,pn1)" using s' False True by (simp add: Let_def)
              show ?thesis
                unfolding pot_fin[OF sp] st
                apply (rule emb'_leI)
                subgoal using R inv m2 ar(2)[of 0] by (simp add: center_inv_def center_pot_done)
                apply credits_bound
                using ar(1)[of 0] by (simp add: center_pot_done)
            next
              case nb: False
              let ?b' = "min (2*b) T"
              have R: "R = try_center f' ?a ?k ?b' c B0 B1 (ls1,ms1,t1)"
                using inv(4)[unfolded try_center_round rd] nb by simp
              define Z where "Z = 1200 * (cH T * snd (snd (center_schedule f' ?a ?k ?b' c B0 B1 (ls1,ms1,t1))))"
              have sp: "snd (snd (center_schedule (Suc f') h0 h1 b c B0 B1 ?m)) =
                  b + snd (snd (center_schedule f' ?a ?k ?b' c B0 B1 (ls1,ms1,t1)))"
              proof -
                have rd': "center_round h0 h1 b c B0 B1 ?m = Retry ?a ?k (ls1,ms1,t1)" using rd nb by simp
                obtain ans fb sp' where cs: "center_schedule f' ?a ?k ?b' c B0 B1 (ls1,ms1,t1) = (ans,fb,sp')"
                  by (cases "center_schedule f' ?a ?k ?b' c B0 B1 (ls1,ms1,t1)") auto
                show ?thesis by (simp only: center_schedule.simps rd' center_decision.case cs prod.case snd_conv)
              qed
              have potS: "center_pot c B0 B1 (Suc f',h0,h1,b,0::nat,lab,seen,e,pv,cn,pn) = e + W + Z"
                unfolding center_pot_live sp Z_def W_def by (simp add: algebra_simps)
              have st: "s' = (f',?a,?k,?b',0,ls1,ms1,t1,pv1,cn1,pn1)" using s' False nb by (simp add: Let_def)
              have potN: "center_pot c B0 B1 s' = t1 + Z" unfolding st center_pot_live Z_def ..
              have b': "1 \<le> ?b'" "?b' \<le> T" using inv(2,3) by auto
              show ?thesis
                apply (rule emb'_leI)
                subgoal unfolding potS potN using R inv m2 ar(2)[of Z] b' by (simp add: st center_inv_def)
                apply (simp only: potS potN)
                apply credits_bound
                using ar(1)[of Z] by (simp add: st)
            qed
          qed
        qed
        done
    qed
    using inv by simp
qed


definition center_out :: "outcome \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "center_out out res pv cn pn \<longleftrightarrow> (case out of
     Accept s core pad \<Rightarrow> res = s + 1 \<and> core = take cn pv \<and> pad = take pn pv \<and> cn \<le> pn \<and> pn \<le> length pv
   | BothHeavy \<Rightarrow> res = 3 | Stuck \<Rightarrow> res = 0)"

abbreviation "center_spent c B0 B1 fuel m \<equiv> snd (snd (center_schedule fuel False False 1 c B0 B1 m))"

theorem center_trials_correct:
  fixes fuel :: nat
  assumes ctx: "center_ctx c B0 B1 mem ban0 ban1" and m: "marks_ok (lab,seen,e)" and T1: "1 \<le> T"
  defines "K \<equiv> 1200 * (cH T * center_spent c B0 B1 fuel (lab,seen,e)) + 8"
  shows "center_trials N st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 c S L T fuel lab seen e \<le>
    SPECT (emb' (\<lambda>(res,ls,ms,t,pv,cn,pn). snd (try_center fuel False False 1 c B0 B1 (lab,seen,e)) = (ls,ms,t)
         \<and> center_out (fst (try_center fuel False False 1 c B0 B1 (lab,seen,e))) res pv cn pn \<and> marks_ok (ls,ms,t) \<and> t \<le> e + K)
      (\<lambda>(res,ls,ms,t,pv,cn,pn). ecredits (e + K - t)))"
proof -
  let ?R = "try_center fuel False False 1 c B0 B1 (lab,seen,e)"
  let ?P = "center_pot c B0 B1"
  let ?I = "center_inv c B0 B1 ?R"
  let ?g = "\<lambda>s::center_state. case s of (f,h0,h1,b,res,_) \<Rightarrow> res = 0 \<and> 0 < f"
  define Cc where "Cc = Abstract_Cost.cost ''icmp_eq'' (1::nat) + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''icmp_slt'' 1"
  have Cc: "Cc \<le> credits 1"
    unfolding Cc_def credits_def less_eq_acost_def
    by (simp add: the_acost_propagate Abstract_Cost.cost_def zero_acost_def llvm_currencies_def)
  have cond: "center_cond s \<le> SPECT [?g s \<mapsto> lift_acost Cc]" for s
  proof -
    obtain f h0 h1 b res lab seen e pv cn pn where s: "s = (f,h0,h1,b,res,lab,seen,e,pv,cn,pn)"
      by (cases s; rename_tac g; case_tac g) blast
    show ?thesis unfolding s center_cond_def prod.case SPECc2_def SPECT_single_emb'
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      by (rule emb_leI, simp, simp add: Cc_def lift_acost_propagate lift_acost_cost, sc_solve, simp add: one_enat_def)+
  qed
  let ?s0 = "(fuel,False,False,1::nat,0::nat,lab,seen,e,[]::nat list,0::nat,0::nat)"
  have I0: "?I ?s0" using m T1 by (simp add: center_inv_def)
  have loop: "monadic_WHILEIT (\<lambda>_. True) center_cond
       (center_step N st0 to0 eid0 st1 to1 eid1 cst mass d mem ban0 ban1 c S L T) ?s0
     \<le> SPECT (emb' (\<lambda>s. ?I s \<and> \<not> ?g s \<and> ?P s \<le> ?P ?s0) (\<lambda>s. ecredits (?P ?s0 - ?P s + (1 + 2))))"
    by (rule while_credits[OF I0 cond Cc center_step_correct[OF ctx]])
  have P0: "?P ?s0 = e + 1200 * (cH T * center_spent c B0 B1 fuel (lab,seen,e))"
    by (rule center_pot_live)
  have alloc: "lift_acost (cost'_narray_new 0) \<le> ecredits 5"
    apply (rule ecredits_trans[OF lift_le_ecredits])
     apply simp
    by (simp only: sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)
  have final: "?P s = center_epoch s \<and> center_out (fst ?R) (fst (snd (snd (snd (snd s))))) (fst (snd (snd (snd (snd (snd (snd (snd (snd s)))))))))
        (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd s)))))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd s))))))))))
      \<and> snd ?R = (fst (snd (snd (snd (snd (snd s))))), fst (snd (snd (snd (snd (snd (snd s)))))), center_epoch s)
      \<and> marks_ok (fst (snd (snd (snd (snd (snd s))))), fst (snd (snd (snd (snd (snd (snd s)))))), center_epoch s)"
    if "?I s" "\<not> ?g s" for s
  proof -
    obtain f h0 h1 b res lab' seen' e' pv cn pn where s: "s = (f,h0,h1,b,res,lab',seen',e',pv,cn,pn)"
      by (cases s; rename_tac g; case_tac g) blast
    have i: "marks_ok (lab',seen',e')" "res \<le> 3"
      "res = 0 \<longrightarrow> try_center f h0 h1 b c B0 B1 (lab',seen',e') = ?R"
      "res = 1 \<longrightarrow> ?R = (Accept 0 (take cn pv) (take pn pv), (lab',seen',e')) \<and> cn \<le> pn \<and> pn \<le> length pv"
      "res = 2 \<longrightarrow> ?R = (Accept 1 (take cn pv) (take pn pv), (lab',seen',e')) \<and> cn \<le> pn \<and> pn \<le> length pv"
      "res = 3 \<longrightarrow> ?R = (BothHeavy, (lab',seen',e'))"
      using that(1) by (simp_all add: s center_inv_def)
    have ng: "res \<noteq> 0 \<or> f = 0" using that(2) by (auto simp: s)
    show ?thesis
    proof (cases "res = 0")
      case True
      then have f0: "f = 0" using ng by simp
      have R: "?R = (Stuck, (lab',seen',e'))" using i(3) True f0 by simp
      show ?thesis using R i(1) True by (simp add: s f0 center_pot_live center_out_def)
    next
      case False
      have "res = 1 \<or> res = 2 \<or> res = 3" using False i(2) by auto
      then show ?thesis using i False by (auto simp: s center_pot_done center_out_def)
    qed
  qed
  show ?thesis unfolding center_trials_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (simp only: replicate_0 Autoref_Tagging.PROTECT_def)
    apply (rule gwp_use_spec[OF loop])
    subgoal premises p for sf
    proof -
      obtain f h0 h1 b res lab' seen' e' pv cn pn where s: "sf = (f,h0,h1,b,res,lab',seen',e',pv,cn,pn)"
        by (cases sf; rename_tac g; case_tac g) blast
      note fn = final[OF conjunct1[OF p(2)] conjunct1[OF conjunct2[OF p(2)]]]
      have le: "?P sf \<le> ?P ?s0" using p by blast
      show ?thesis unfolding s prod.case
        apply (refine_vcg \<open>-\<close>)
        apply (rule emb'_leI)
        subgoal using fn le P0 by (simp add: s K_def)
        apply (simp only: prod.case add_0_right)
        apply (rule order.trans[OF add_mono[OF alloc order_refl]])
        apply (simp only: ecredits_add)
        apply (rule ecredits_mono)
        using fn le P0 by (simp add: s K_def)
    qed
    by simp
qed

end


subsection \<open>Refinement to LLVM\<close>

sepref_register light_trial
sepref_def side_trial_impl is "uncurry18 side_trial"
  :: "bool1_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_kbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a light_vbuf\<^sup>d
    \<rightarrow>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
  unfolding side_trial_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_register side_trial center_cond
sepref_def center_trials_impl is "uncurry20 center_trials"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a light_kbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
  unfolding center_trials_def center_cond_def center_step_def center_side1_def center_finish_def
  apply (annot_snat_const "TYPE(64)") by sepref

lemmas (in split_call) center_trials_llvm =
  llvm_costed_refinement[OF center_trials_impl.refine[to_hnr, unfolded APP_def]]

end
