section \<open>Budgeted-ball light-shell decisions\<close>
theory Light_Search imports Light_Predicate Light_Trials begin

definition light_setup where
  "light_setup (q::nat) S L T = doN {
     ASSERT (q+2<max_snat 64 \<and> S+1<max_snat 64 \<and> 64*S<max_snat 64 \<and> 24*L<max_snat 64);
     nlim \<leftarrow> SPECc2 ''add'' (+) q 2;
     slim \<leftarrow> SPECc2 ''add'' (+) S 1;
     small \<leftarrow> SPECc2 ''icmp_slt'' (<) nlim slim;
     cap \<leftarrow> MIf small (RETURN nlim) (RETURN slim);
     den \<leftarrow> SPECc2 ''mul'' (*) (64::nat) S;
     growthden \<leftarrow> SPECc2 ''mul'' (*) (24::nat) L;
     blocks \<leftarrow> SPECc2 ''udiv'' (div) T 8;
     rem8 \<leftarrow> SPECc2 ''urem'' (mod) T 8;
     exact \<leftarrow> SPECc2 ''icmp_eq'' (=) rem8 0;
     target \<leftarrow> MIf exact (RETURN blocks) (doN {
       ASSERT (blocks+1<max_snat 64);
       SPECc2 ''add'' (+) blocks 1 });
     RETURN (cap,den,growthden,target)
   }"

type_synonym light_state = "nat \<times> nat \<times> nat \<times> nat \<times> nat"
definition light_guard where
  "light_guard cap = (\<lambda>(j::nat,i::nat,m::nat,core::nat,status::nat). doN {
    pending \<leftarrow> SPECc2 ''icmp_eq'' (=) status 4;
    MIf pending (SPECc2 ''icmp_slt'' (<) j cap) (RETURN False)
  })"
definition light_step where
  "light_step keys verts mass q stopped ik d den growthden T target =
   (\<lambda>(j::nat,i::nat,v::nat,core::nat,status::nat). doN {
    ASSERT (j+1<max_snat 64);
    t \<leftarrow> SPECc2 ''add'' (+) j 1;
    x \<leftarrow> shell_fraction d j den;
    r \<leftarrow> shell_key x;
    incomplete \<leftarrow> MIf stopped (SPECc2 ''icmp_sle'' (\<le>) ik r) (RETURN False);
    MIf incomplete (RETURN (t,i,v,i,0)) (doN {
       (p,m) \<leftarrow> shell_cursor keys verts mass q r (i,v);
       first \<leftarrow> SPECc2 ''icmp_eq'' (=) j 0;
       light \<leftarrow> MIf first (RETURN False) (doN {
         ASSERT (v\<le>m);
         gain \<leftarrow> SPECc2 ''sub'' (-) m v;
         light_growth v gain T growthden });
       code \<leftarrow> MIf light (RETURN (1::nat)) (doN {
         large \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) target m;
         MIf large (RETURN 2) (RETURN 4) });
       RETURN (t,p,m,i,code)
    })
   })"
definition light_search where
  "light_search keys verts mass q stopped ik d S L T = doN {
    (cap,den,growthden,target) \<leftarrow> light_setup q S L T;
    (j,p,m,core,code) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (light_guard cap)
      (light_step keys verts mass q stopped ik d den growthden T target) (0,0,0,0,4);
    RETURN (code,core,p)
  }"

sepref_register shell_cursor shell_key light_growth
sepref_def light_search_impl is "uncurry9 light_search"
  :: "(array_assn ball_key_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a bool1_assn\<^sup>k *\<^sub>a ball_key_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
  unfolding light_search_def light_setup_def light_guard_def light_step_def
  apply (annot_snat_const "TYPE(64)") by sepref


abbreviation "lsetup_charge \<equiv> Abstract_Cost.cost ''add'' (3::nat) + Abstract_Cost.cost ''mul'' 2 +
    Abstract_Cost.cost ''icmp_slt'' 1 + Abstract_Cost.cost ''if'' 2 + Abstract_Cost.cost ''udiv'' 1 +
    Abstract_Cost.cost ''urem'' 1 + Abstract_Cost.cost ''icmp_eq'' 1"

lemma light_setup_correct:
  assumes fit: "q+2<max_snat 64" "S+1<max_snat 64" "64*S<max_snat 64" "24*L<max_snat 64" "T<max_snat 64"
  shows "light_setup q S L T \<le> SPECT (emb (\<lambda>r. r=(min (q+2) (S+1),64*S,24*L,(T+7) div 8))
    (lift_acost lsetup_charge))"
proof -
  have ceil: "(if T mod 8 = 0 then T div 8 else T div 8+1) = (T+7) div 8" by presburger
  have cap: "T div 8+1<max_snat 64" proof (cases "T=0")
    case True then show ?thesis by (simp add: max_snat_def)
  next
    case False then have "T div 8<T" by (intro div_less_dividend) auto
    then show ?thesis using fit(5) by arith
  qed
  show ?thesis unfolding light_setup_def SPECc2_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    using fit cap ceil
    apply (simp_all add: min_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
    by (sc_solve; simp add: sym_cost_simps)+
qed

fun unpack_light :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lresult" where
  "unpack_light code cn pn = (if code=1 then Light cn pn else if code=2 then Heavy else if code=0 then Unfinished else Fail)"

locale light_points = shell_points keys verts mass q
  for keys verts mass q +
  fixes stopped :: bool and ik :: int and d S L T :: nat
  assumes size: "q+2<max_snat 64" "0<S" "(64*S)*(64*S)<max_snat 64" "d<max_snat 64" "T<max_snat 64"
    "T\<le>2^L" "1\<le>L" "L\<le>64"
begin

sublocale B: shells mass points "if stopped then Some ik else None" d S L T .

abbreviation "trial_cap \<equiv> min (q+2) (S+1)"
abbreviation "prev_count j \<equiv> if j=0 then 0 else B.cnt (j-1)"
abbreviation "prev_vol j \<equiv> if j=0 then 0 else B.sz (j-1)"

definition light_invariant where
  "light_invariant = (\<lambda>(j::nat,i::nat,v::nat,cn::nat,code::nat).
     j\<le>trial_cap \<and> i\<le>q \<and> (if code=4 then i=prev_count j \<and> v=prev_vol j \<and>
       B.search_with_fuel (q+2-j) j=B.lsearch 0
       else unpack_light code cn i=B.lsearch 0))"

lemma light_next_cursor:
  "shell_cursor keys verts mass q (B.rad j) (prev_count j,prev_vol j) \<le>
    SPECT (emb (\<lambda>s. s=(B.cnt j,B.sz j)) (lift_acost (shell_cursor_cost (B.cnt j - prev_count j))))"
proof -
  have mono: "B.cnt (j-1) \<le> B.cnt j" unfolding B.cnt_def by (rule count_mono[OF B.rad_mono]) simp
  have start: "prev_count j \<le> B.cnt j" using mono by simp
  have before: "prev_vol j=shell_mass mass verts (prev_count j)" unfolding B.sz_def B.cnt_def
    by (simp add: radius_vol shell_mass_def)
  show ?thesis apply (subst before) unfolding B.cnt_def B.sz_def by (rule shell_cursor_upto[OF start[unfolded B.cnt_def]])
qed

end

abbreviation "light_index (s::light_state) \<equiv> fst(snd s)"
abbreviation "light_code (s::light_state) \<equiv> snd(snd(snd(snd s)))"

context light_points
begin

abbreviation "cutoff j \<equiv> stopped \<and> ik\<le>B.rad j"
abbreviation "next_index j \<equiv> if cutoff j then prev_count j else B.cnt j"
abbreviation "accepted_code j \<equiv> if B.light_at j then (1::nat) else if (T+7) div 8 \<le> B.sz j then 2 else 4"

definition next_light where
  "next_light j = (if cutoff j then (Suc j,prev_count j,prev_vol j,prev_count j,0)
      else (Suc j,B.cnt j,B.sz j,prev_count j,accepted_code j))"

lemma next_light_invariant:
  assumes j: "j<trial_cap" and agree: "B.search_with_fuel (q+2-j) j=B.lsearch 0"
  shows "light_invariant (next_light j)"
proof -
  have jS: "j\<le>S" "j<q+2" using j by auto
  have fuel: "q+2-j=Suc(q+2-Suc j)" using jS by arith
  have p: "B.cnt k\<le>q" for k unfolding B.cnt_def by (rule count_bound)
  have code: "B.light_at j \<Longrightarrow> j\<noteq>0" by (simp add: B.light_at_def)
  have res: "(if cutoff j then Unfinished else if B.light_at j then Light (B.cnt (j-1)) (B.cnt j)
      else if (T+7) div 8 \<le> B.sz j then Heavy else B.search_with_fuel (q+2-Suc j) (Suc j)) = B.lsearch 0"
    using agree[unfolded fuel] jS by (simp add: inc_le_def split: if_splits)
  show ?thesis unfolding next_light_def light_invariant_def
    using j p[of j] p[of "j-1"] res code by (auto split: if_splits)
qed

end

abbreviation "light_step_fixed T \<equiv> fraction_charge + Abstract_Cost.cost ''add'' (1::nat) +
   Abstract_Cost.cost ''if'' 5 + Abstract_Cost.cost ''icmp_sle'' 2 + Abstract_Cost.cost ''icmp_eq'' 1 +
   Abstract_Cost.cost ''sub'' 1 + growth_budget T"

lemma shell_credit_pad: "(a::ecost)\<le>b \<Longrightarrow> a\<le>c+b"
  by (cases a; cases b; cases c) (auto simp: less_eq_acost_def plus_acost_alt intro: add_increasing)

method shell_credit =
  (rule acost_le_refl | solves \<open>sc_solve; simp add: sym_cost_simps\<close>
   | (rule acost_add_le_add; shell_credit) | (rule shell_credit_pad; shell_credit)
   | solves \<open>simp add: less_eq_acost_def cost_def zero_acost_def\<close>)

context light_points
begin
lemma light_step_correct:
  assumes j: "j<trial_cap" and input: "jdummy=(j,prev_count j,prev_vol j,core,4)"
  shows "light_step keys verts mass q stopped ik d (64*S) (24*L) T ((T+7) div 8) jdummy
    \<le> SPECT (emb (\<lambda>s. s=next_light j)
       (lift_acost (light_step_fixed T + shell_cursor_cost (next_index j-prev_count j))))"
proof -
  have jS: "j\<le>S" "j+1<max_snat 64" using j size(1) by auto
  have ratio: "shell_fraction d j (64*S) \<le> SPECT (emb (\<lambda>x. x=fraction d j (64*S)) (lift_acost fraction_charge))"
    by (rule shell_fraction_correct) (use jS size in auto)
  have old_fit: "prev_vol j < max_snat 64"
    using valid_points(5) shell_mass_mono[OF count_bound[of "B.rad (j-1)"], where mass=mass and verts=verts]
    by (simp add: B.sz_def radius_vol max_snat_def)
  have mono: "prev_vol j \<le> B.sz j" using B.sz_mono[of "j-1" j] by simp
  note growth = light_growth_correct[OF old_fit size(6,7,8), where added="B.sz j-prev_vol j"]
  have L: "(if j=0 then False else B.sz j-prev_vol j \<le>
     fraction (prev_vol j) (bits (T div prev_vol j)-1) (24*L))=B.light_at j"
    by (auto simp: B.light_at_def)
  show ?thesis unfolding input light_step_def prod.case SPECc2_def next_light_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF ratio])
    subgoal premises R for x
      unfolding R shell_key_def B.rad_def[symmetric] apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF light_next_cursor])
      using mono L
      apply (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits;
        (intro conjI impI)?; (solves \<open>shell_credit\<close>)?;
        (rule gwp_use_spec[OF light_growth_correct[OF _ size(6,7,8)]])?; (refine_vcg \<open>-\<close>)?)
      using old_fit
      apply (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps B.light_at_def split: if_splits)
      apply ((rule conjI impI | assumption | shell_credit | (rule B.sz_mono, simp)
        | (rule gwp_use_spec[OF light_growth_correct[OF _ size(6,7,8)]], assumption;
            refine_vcg \<open>-\<close>; simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)))+
      done
    using jS by simp
qed
end

abbreviation "light_guard_charge \<equiv> Abstract_Cost.cost ''icmp_eq'' (1::nat) + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''icmp_slt'' 1"
abbreviation "light_exit_charge \<equiv> light_guard_charge + Abstract_Cost.cost ''if'' (1::nat) + Abstract_Cost.cost ''call'' 1"
abbreviation "light_iteration T \<equiv> light_guard_charge + light_step_fixed T + shell_guard_exit + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"

lemma shell_mult_add: "(a+b) *m (c::(string,nat) acost) = a *m c + b *m c"
  by (cases c) (simp add: costmult_def plus_acost_alt algebra_simps)

definition light_budget where "light_budget q cap T = lsetup_charge + cap *m light_iteration T + q *m shell_cursor_unit + light_exit_charge"

context light_points
begin

abbreviation "loop_test (s::light_state) \<equiv> light_code s=4 \<and> fst s<trial_cap"
definition light_remaining where
  "light_remaining (s::light_state) = (trial_cap - fst s) *m light_iteration T + (q - light_index s) *m shell_cursor_unit"
abbreviation "light_program \<equiv> light_step keys verts mass q stopped ik d (64*S) (24*L) T ((T+7) div 8)"

lemma light_run_correct:
  "light_search keys verts mass q stopped ik d S L T \<le> SPECT (emb
    (\<lambda>(code,cn,pn). unpack_light code cn pn=B.lsearch 0 \<and> pn\<le>q)
    (lift_acost (light_budget q trial_cap T)))"
proof -
  let ?init="(0,0,0,0,4)::light_state"
  let ?B="\<lambda>s::light_state. light_step_fixed T + shell_cursor_cost (next_index (fst s)-light_index s)"
  have initial: "light_invariant ?init" unfolding light_invariant_def using B.bounded_light_search points_length by simp
  have loop: "monadic_WHILEIT (\<lambda>_. True) (light_guard trial_cap) light_program ?init \<le>
    SPECT (emb (\<lambda>s. light_invariant s \<and> \<not>loop_test s)
      (lift_acost (light_remaining ?init + light_exit_charge)))"
  proof (rule NREST_Loops.while_rule[where B="?B"])
    show "light_invariant ?init" by (rule initial)
    show "wfR2(light_remaining s)" for s by (simp add: light_remaining_def wfR2_costmult growth_budget_def)
    fix s assume I: "light_invariant s"
    obtain j i v c code where s: "s=(j,i,v,c,code)" by (cases s)
    show "light_guard trial_cap s \<le> SPECT [loop_test s \<mapsto> lift_acost light_guard_charge]"
      unfolding s light_guard_def prod.case SPECc2_def SPECT_single_emb'
      apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
      apply (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
      by ((intro impI conjI)?; (auto | shell_credit))+
    assume test: "loop_test s"
    have t: "code=4" "j<trial_cap" using test by (simp_all add: s)
    have state: "i=prev_count j" "v=prev_vol j" "B.search_with_fuel (q+2-j) j = B.lsearch 0"
      using I by (simp_all add: s light_invariant_def t)
    note inv=next_light_invariant[OF t(2) state(3)]
    have nxt: "fst (next_light j)=Suc j" "light_index (next_light j)=next_index j"
      by (simp_all add: next_light_def)
    have le: "i\<le>next_index j" "next_index j\<le>q"
      using count_mono[OF B.rad_mono[of "j-1" j]] count_bound[of "B.rad j"] count_bound[of "B.rad (j-1)"]
      by (auto simp: state(1) B.cnt_def)
    have a: "trial_cap-j=Suc (trial_cap-Suc j)" using t by arith
    have b: "q-i=(q-next_index j)+(next_index j-i)" using le by arith
    have cost: "light_remaining (next_light j) + (light_guard_charge + ?B s + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1) \<le> light_remaining s"
      unfolding light_remaining_def nxt s fst_conv snd_conv shell_cursor_cost_def
      by (simp only: a b costmult_Suc[symmetric] shell_mult_add; simp only: add_ac acost_le_refl)
    have run: "light_program s \<le> SPECT (emb (\<lambda>s'. s'=next_light j) (lift_acost (?B s)))"
      unfolding s fst_conv snd_conv state(1,2) t(1) by (rule light_step_correct[OF t(2) refl])
    show "light_program s \<le> SPECT (emb (\<lambda>s'. light_invariant s' \<and> light_remaining s' +
      (light_guard_charge + ?B s + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1) \<le> light_remaining s)
      (lift_acost (?B s)))"
      by (rule order.trans[OF run SPECT_emb_mono]) (use inv cost in auto)
  qed
  have result: "unpack_light code cn pn = B.lsearch 0 \<and> pn\<le>q"
    if inv: "light_invariant (j,pn,m,cn,code)" and exit: "\<not> loop_test (j,pn,m,cn,code)" for j pn m cn code
  proof (cases "code=4")
    case False then show ?thesis using inv by (simp add: light_invariant_def)
  next
    case True
    have j: "j=trial_cap" and pn: "pn\<le>q" and res: "B.search_with_fuel (q+2-j) j=B.lsearch 0"
      using inv exit True by (auto simp: light_invariant_def)
    have "B.search_with_fuel (q+2-j) j=Fail"
    proof (cases "q+2\<le>S+1")
      case True then show ?thesis by (simp add: j min_def)
    next
      case False then have "j=S+1" using j by simp
      then show ?thesis by (cases "q+2-j") simp_all
    qed
    then show ?thesis using res pn True by simp
  qed
  have square: "64*S\<le>(64*S)*(64*S)" using mult_le_mono2[of 1 "64*S" "64*S"] size(2) by simp
  have den: "64*S<max_snat 64" using square size(3) by arith
  have count: "S+1<max_snat 64" using den size(2) by arith
  have growth: "24*L<max_snat 64" using size(8) by (simp add: max_snat_def; arith)
  note cfg_spec=light_setup_correct[OF size(1) count den growth size(5)]
  show ?thesis unfolding light_search_def
    apply (rule gwp_specifies_I, rule gwp_bindT_I, rule gwp_use_spec[OF cfg_spec])
    subgoal premises cfg for z
      unfolding cfg prod.case apply (rule gwp_bindT_I, rule gwp_use_spec[OF loop])
      subgoal premises post for y
      proof -
        obtain j p m cn code where y: "y=(j,p,m,cn,code)" by (cases y)
        have good: "unpack_light code cn p=B.lsearch 0 \<and> p\<le>q"
          apply (rule result) using post by (auto simp only: y)
        show ?thesis unfolding y prod.case
          apply (refine_vcg \<open>-\<close>)
          using good by (simp add: emb'_def lift_acost_propagate light_budget_def light_remaining_def lift_acost_cost sym_cost_simps)
      qed
      done
    done
qed
end

lemmas (in light_points) light_run_llvm =
  llvm_costed_refinement[OF light_search_impl.refine[to_hnr, unfolded APP_def] light_run_correct]

lemma light_budget_credits:
  "Sum_any (the_acost (light_budget q cap T)) = 16 + cap*(39+5*Suc(Discrete.log T)) + 13*q"
  unfolding light_budget_def growth_budget_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost; simp add: algebra_simps)

lemma light_cost_add: "(a::(string,nat) acost)\<le>b \<Longrightarrow> c\<le>d \<Longrightarrow> a+c\<le>b+d"
  by (cases a; cases b; cases c; cases d) (auto simp: less_eq_acost_def plus_acost_alt intro: add_mono)

lemma light_bound_by_budget:
  assumes "q\<le>b"
  shows "light_budget q (min (q+2) (S+1)) T \<le> light_budget b (b+2) T"
  unfolding light_budget_def by (intro light_cost_add costmult_mono_nat acost_le_refl assms; use assms in auto)

end
