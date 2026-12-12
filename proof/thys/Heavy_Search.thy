section \<open>Searching a heavy ball for a low-volume shell\<close>
theory Heavy_Search imports Shell_Cursor begin

type_synonym heavy_state = "nat \<times> nat \<times> nat \<times> nat \<times> bool"

definition heavy_guard where
  "heavy_guard h = (\<lambda>(j::nat,i::nat,v::nat,core::nat,go::bool). MIf go (SPECc2 ''icmp_slt'' (<) j h) (RETURN False))"
definition heavy_step where
  "heavy_step keys verts mass q d h den threshold0 = (\<lambda>(j::nat,i::nat,v::nat,core::nat,go::bool). doN {
    ASSERT (j+1<max_snat 64);
    t \<leftarrow> SPECc2 ''add'' (+) j 1;
    ASSERT (h+t<max_snat 64);
    a \<leftarrow> SPECc2 ''add'' (+) h t;
    x \<leftarrow> shell_fraction d a den;
    r \<leftarrow> shell_key x;
    (p,m) \<leftarrow> shell_cursor keys verts mass q r (i,v);
    ASSERT (v\<le>m);
    delta \<leftarrow> SPECc2 ''sub'' (-) m v;
    again \<leftarrow> SPECc2 ''icmp_slt'' (<) threshold0 delta;
    RETURN (t,p,m,i,again)
  })"

definition heavy_search where
  "heavy_search keys verts mass q d h T = doN {
    ASSERT (h>0 \<and> 64*h<max_snat 64);
    den \<leftarrow> SPECc2 ''mul'' (*) (64::nat) h;
    threshold0 \<leftarrow> SPECc2 ''udiv'' (div) T h;
    x \<leftarrow> SPECc2 ''udiv'' (div) d 64;
    r \<leftarrow> shell_key x;
    (i,v) \<leftarrow> shell_cursor keys verts mass q r (0,0);
    (j,p,m,core,go) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (heavy_guard h)
        (heavy_step keys verts mass q d h den threshold0) (0,i,v,0,True);
    flag \<leftarrow> MIf go (RETURN (0::nat)) (RETURN 1);
    RETURN (flag,core,p)
  }"
sepref_register shell_fraction shell_cursor shell_key
sepref_def heavy_search_impl is "uncurry6 heavy_search"
  :: "(array_assn ball_key_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
       *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
  unfolding heavy_search_def heavy_guard_def heavy_step_def apply (annot_snat_const "TYPE(64)") by sepref


abbreviation "hguard_charge \<equiv> Abstract_Cost.cost ''if'' (1::nat) + Abstract_Cost.cost ''icmp_slt'' 1"
abbreviation "hstep_fixed \<equiv> Abstract_Cost.cost ''add'' (2::nat) + fraction_charge +
    Abstract_Cost.cost ''sub'' 1 + Abstract_Cost.cost ''icmp_slt'' 1"
abbreviation "hiter_charge \<equiv> hguard_charge + hstep_fixed + shell_guard_exit + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"
abbreviation "hexit_charge \<equiv> hguard_charge + Abstract_Cost.cost ''if'' (1::nat) + Abstract_Cost.cost ''call'' 1"
abbreviation "heavy_index (s::heavy_state) \<equiv> fst (snd s)"
abbreviation "heavy_go (s::heavy_state) \<equiv> snd (snd (snd (snd s)))"

locale heavy_points = shell_points keys verts mass q
  for keys verts mass q +
  fixes d h T :: nat
  assumes fits: "0<h" "(64*h)*(64*h)<max_snat 64" "d<max_snat 64"
begin
sublocale H: hshells mass points d h T .

definition heavy_invariant where
  "heavy_invariant = (\<lambda>(j::nat,i::nat,v::nat,core::nat,go::bool).
    j\<le>h \<and> i=H.hcnt j \<and> v=H.hsz j \<and>
    (if go then H.hsearch (Suc j) else Some (core,i)) = H.hsearch 1)"
abbreviation "heavy_test (s::heavy_state) \<equiv> heavy_go s \<and> fst s<h"
definition heavy_remaining where
  "heavy_remaining (s::heavy_state) = (h-fst s) *m hiter_charge + (q-heavy_index s) *m shell_cursor_unit"

lemma heavy_mult_add: "(a+b) *m (e :: (string,nat) acost) = a *m e + b *m e"
  by (cases e) (simp add: costmult_def plus_acost_alt algebra_simps)

lemma heavy_den: "64*h<max_snat 64"
proof -
  have "64*h \<le> (64*h)*(64*h)" using mult_le_mono2[of 1 "64*h" "64*h"] fits(1) by simp
  then show ?thesis using fits by arith
qed

lemma heavy_step_correct:
  assumes j: "j<h" and answer: "H.hsearch (Suc j) = H.hsearch 1"
  defines "next \<equiv> Suc j" and "delta \<equiv> H.hcnt (Suc j)-H.hcnt j"
  shows "heavy_step keys verts mass q d h (64*h) (T div h) (j,H.hcnt j,H.hsz j,c,True) \<le>
    SPECT (emb (\<lambda>s. heavy_invariant s \<and> fst s=next \<and> heavy_index s=H.hcnt next)
      (lift_acost (hstep_fixed + shell_cursor_cost delta)))"
proof -
  have count: "H.hcnt j \<le> H.hcnt next"
    unfolding H.hcnt_def by (rule count_mono[OF H.hrad_mono]) (simp add: next_def)
  have vol: "H.hsz j \<le> H.hsz next" by (rule H.hsz_mono) (simp add: next_def)
  have cap: "j+1<max_snat 64" "h+next<max_snat 64" using j heavy_den unfolding next_def by arith+
  have ratio: "shell_fraction d (h+next) (64*h) \<le> SPECT
     (emb (\<lambda>x. x=fraction d (h+next) (64*h)) (lift_acost fraction_charge))"
    by (rule shell_fraction_correct) (use j fits next_def in auto)
  have cursor: "shell_cursor keys verts mass q (H.hrad next) (H.hcnt j,H.hsz j) \<le>
    SPECT (emb (\<lambda>s. s=(H.hcnt next,H.hsz next)) (lift_acost (shell_cursor_cost delta)))"
    unfolding H.hsz_def H.hcnt_def delta_def next_def
    using shell_cursor_upto[OF count[unfolded H.hcnt_def next_def]]
    by (simp only: radius_vol)
  have rec: "(if T div h < H.hsz next-H.hsz j then H.hsearch (Suc next) else Some (H.hcnt j,H.hcnt next))=H.hsearch 1"
    using H.hsearch.simps[of "next"] answer j by (simp add: next_def not_less)
  show ?thesis unfolding heavy_step_def prod.case SPECc2_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    apply (simp_all only: cap[unfolded next_def] One_nat_def add_Suc_right add_0_right)
    apply (rule gwp_use_spec[OF ratio[unfolded next_def, simplified add_Suc_right]])
    subgoal premises R for x
      unfolding R shell_key_def apply (refine_vcg \<open>-\<close>)
      apply (rule gwp_use_spec[OF cursor[unfolded H.hrad_def next_def, simplified add_Suc_right]])
      subgoal premises P for s
        unfolding P prod.case apply (refine_vcg \<open>-\<close>)
        using vol rec j
        by (simp_all add: heavy_invariant_def next_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
      done
    using cap by (simp_all add: next_def)
qed

end

context heavy_points
begin

abbreviation "heavy_budget \<equiv> Abstract_Cost.cost ''mul'' (1::nat) + Abstract_Cost.cost ''udiv'' 2 +
    shell_guard_exit + q *m shell_cursor_unit + h *m hiter_charge + hexit_charge + Abstract_Cost.cost ''if'' 1"

theorem heavy_search_correct:
  "heavy_search keys verts mass q d h T \<le> SPECT (emb
    (\<lambda>(flag,core,p). flag\<le>1 \<and> (if flag=0 then None else Some (core,p)) = H.hsearch 1)
    (lift_acost heavy_budget))"
proof -
  let ?s0="(0,H.hcnt 0,H.hsz 0,0,True)"
  let ?B="\<lambda>s::heavy_state. hstep_fixed + shell_cursor_cost (H.hcnt (Suc (fst s)) - heavy_index s)"
  let ?F="heavy_step keys verts mass q d h (64*h) (T div h)"
  have cursor: "shell_cursor keys verts mass q (int(d div 64)) (0,0) \<le>
      SPECT (emb (\<lambda>s. s=(H.hcnt 0,H.hsz 0)) (lift_acost (shell_cursor_cost (H.hcnt 0))))"
    using shell_cursor_upto[of 0 "H.hrad 0"] by (simp add: H.hcnt_def H.hsz_def H.hrad_0[OF fits(1)] shell_mass_def)
  have loop: "monadic_WHILEIT (\<lambda>_. True) (heavy_guard h) ?F ?s0 \<le>
    SPECT (emb (\<lambda>s. heavy_invariant s \<and> \<not>heavy_test s)
      (lift_acost (heavy_remaining ?s0 + hexit_charge)))"
  proof (rule NREST_Loops.while_rule[where B="?B"])
    show "heavy_invariant ?s0" by (simp add: heavy_invariant_def)
    show "wfR2 (heavy_remaining s)" for s by (simp add: heavy_remaining_def wfR2_costmult)
    fix s assume I: "heavy_invariant s"
    obtain j i v c go where s: "s=(j,i,v,c,go)" by (cases s)
    have info: "j\<le>h" "i=H.hcnt j" "v=H.hsz j"
      "(if go then H.hsearch (Suc j) else Some(c,i)) = H.hsearch 1"
      using I by (simp_all add: s heavy_invariant_def)
    show "heavy_guard h s \<le> SPECT [heavy_test s \<mapsto> lift_acost hguard_charge]"
      unfolding s heavy_guard_def prod.case SPECc2_def SPECT_single_emb'
      apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
      apply (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      by (sc_solve; simp add: sym_cost_simps)+
    assume test: "heavy_test s"
    have t: "j<h" "go=True" using test by (simp_all add: s)
    have cap: "H.hcnt j \<le> H.hcnt (Suc j)" "H.hcnt (Suc j)\<le>q"
      unfolding H.hcnt_def by (intro count_mono H.hrad_mono, simp, rule count_bound)
    have a: "h-j=Suc (h-Suc j)" using t by arith
    have b: "q-i = (q-H.hcnt (Suc j))+(H.hcnt (Suc j)-i)" using cap info by arith
    have cost: "heavy_remaining s' + (hguard_charge + ?B s + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1)
       \<le> heavy_remaining s" if "fst s'=Suc j" "heavy_index s'=H.hcnt (Suc j)" for s'
      unfolding heavy_remaining_def that s fst_conv snd_conv shell_cursor_cost_def
      by (simp only: a b costmult_Suc[symmetric] heavy_mult_add add_ac acost_le_refl)
    note run = heavy_step_correct[OF t(1) info(4)[simplified t(2) if_True], where c=c, unfolded Let_def]
    show "?F s \<le> SPECT (emb (\<lambda>s'. heavy_invariant s' \<and> heavy_remaining s' +
      (hguard_charge + ?B s + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1)
       \<le> heavy_remaining s) (lift_acost (?B s)))"
      unfolding s info(2,3) t(2) fst_conv snd_conv
      apply (rule order.trans[OF run SPECT_emb_mono]) using cost by (auto simp: s info t(2))
  qed
  have result: "(if go then None else Some (c,p))=H.hsearch 1"
    if "heavy_invariant (j,p,m,c,go)" "\<not>heavy_test (j,p,m,c,go)" for j p m c go
  proof (cases go)
    case False then show ?thesis using that by (auto simp: heavy_invariant_def)
  next
    case True then have j: "j=h" and eq: "H.hsearch (Suc j) = H.hsearch 1" using that by (auto simp: heavy_invariant_def)
    have "H.hsearch (Suc j)=None" unfolding j by (subst H.hsearch.simps) simp
    then show ?thesis using eq True by simp
  qed
  have q: "H.hcnt 0+(q-H.hcnt 0)=q" using count_bound[of "H.hrad 0"] by (simp add: H.hcnt_def)
  have packed: "q *m shell_cursor_unit = H.hcnt 0 *m shell_cursor_unit + (q-H.hcnt 0) *m shell_cursor_unit"
    by (simp only: heavy_mult_add[symmetric] q)
  have combine: "shell_cursor_cost (H.hcnt 0) + heavy_remaining ?s0 + hexit_charge +
       (Abstract_Cost.cost ''mul'' 1 + Abstract_Cost.cost ''udiv'' 2 + Abstract_Cost.cost ''if'' 1) = heavy_budget"
    unfolding shell_cursor_cost_def heavy_remaining_def
    by (simp only: fst_conv snd_conv diff_zero packed; simp only: add_ac)
  show ?thesis unfolding combine[symmetric] heavy_search_def SPECc2_def shell_key_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF cursor] gwp_use_spec[OF loop])
    using fits heavy_den
    by (auto simp: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps split: prod.splits if_splits
      intro: result[of _ _ _ _ False, simplified] result[of _ _ _ _ True, simplified] result[of _ _ _ _ True, simplified, symmetric])
qed
end


lemmas (in heavy_points) heavy_search_llvm =
  llvm_costed_refinement[OF heavy_search_impl.refine[to_hnr, unfolded APP_def] heavy_search_correct]

definition [llvm_code]: "heavy_search_into keys verts mass q d h T out \<equiv> doM {
  r \<leftarrow> heavy_search_impl keys verts mass q d h T; ll_store r out
}"
lemmas (in heavy_points) heavy_search_into_correct =
  store_refined_result[OF heavy_search_llvm, folded heavy_search_into_def]

lemma (in heavy_points) heavy_search_credits:
  "Sum_any (the_acost (heavy_budget + Abstract_Cost.cost ''store'' 1)) = 13*q + 21*h + 16"
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost; simp add: algebra_simps)

declare heavy_search_impl_def[llvm_inline] shell_cursor_impl_def[llvm_inline] shell_fraction_impl_def[llvm_inline]

export_llvm heavy_search_into is \<open>void mikan_heavy_shell(int64_t*,int64_t*,int64_t*,int64_t,int64_t,int64_t,int64_t,mikan_heavy_shell_result*)\<close>
  defines \<open>typedef struct {int64_t found; struct {int64_t core; int64_t pad;} counts;} mikan_heavy_shell_result;\<close>
  file "../generated/mikan_heavy_shell.ll"


context split_call
begin

lemma heavy_ball_points:
  assumes run: "ball s (\<lambda>u. u\<in>P) (int(d div 32)) T c m = (m',hlist keys verts q,inc)"
    and active: "marks_ok m" "c<N" and buf: "q\<le>length keys" "q\<le>length verts"
    and fit: "q<max_snat 64" "T<max_snat 64" "d<max_snat 64"
  shows "heavy_points keys verts mass q d (384*L)"
proof -
  interpret B: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>u. u\<in>P" mass c "int(d div 32)" 0
    by unfold_locales (use side_csr active in auto)
  have nonneg: "0\<le>int(d div 32)" by simp
  note post=ball_call(2)[OF active nonneg run, unfolded B.ball_post_def]
  have member: "(keys!i,verts!i)\<in>set(hlist keys verts q)" if "i<q" for i
  proof -
    have "(hlist keys verts q)!i=(keys!i,verts!i)" using buf that by (simp add: hlist_def)
    moreover have "i<length(hlist keys verts q)" using buf that by (simp add: hlist_def)
    ultimately show ?thesis using nth_mem by metis
  qed
  have small: "(64*(384*L))*(64*(384*L)) \<le> (64*(384*64::nat))*(64*(384*64))"
    by (intro mult_mono L(2) order_refl) simp_all
  show ?thesis
    apply unfold_locales
           apply (rule buf)+
         apply (rule fit)
        subgoal for i using member[of i] post mlen by fastforce
       subgoal using post shell_hlist_mass[OF buf, of mass] fit by (auto simp: vol_pts_def)
      subgoal using L by simp
     subgoal using small by (simp add: max_snat_def; linarith)
    by (rule fit)
qed


theorem heavy_ball_shell:
  assumes run: "ball s (\<lambda>u. u\<in>P) (int(d div 32)) T c m = (m',hlist keys verts q,inc)"
    and active: "marks_ok m" "c<N" and buf: "q\<le>length keys" "q\<le>length verts"
    and fit: "q<max_snat 64" "T<max_snat 64" "d<max_snat 64"
  defines "h \<equiv> 384*L"
  shows "heavy_search keys verts mass q d h T \<le> SPECT (emb
    (\<lambda>(flag,core,pad). flag=1 \<and> hshells.hsearch mass (hlist keys verts q) d h T 1 = Some (core,pad))
    (lift_acost (Abstract_Cost.cost ''mul'' 1 + Abstract_Cost.cost ''udiv'' 2 + shell_guard_exit +
     q *m shell_cursor_unit + h *m hiter_charge + hexit_charge + Abstract_Cost.cost ''if'' 1)))"
proof -
  interpret A: heavy_points keys verts mass q d h T
    unfolding h_def by (rule heavy_ball_points[OF run active buf fit])
  have found: "hshells.hsearch mass (hlist keys verts q) d h T 1 \<noteq> None"
    unfolding h_def by (rule heavy_search_found(2)[OF active run])
  show ?thesis apply (rule order.trans[OF A.heavy_search_correct SPECT_emb_mono])
    using found by (auto split: prod.splits if_splits)
qed

lemmas heavy_ball_shell_llvm = llvm_costed_refinement[OF heavy_search_impl.refine[to_hnr, unfolded APP_def] heavy_ball_shell]
lemmas heavy_ball_shell_into = store_refined_result[OF heavy_ball_shell_llvm, folded heavy_search_into_def]

end

end
