section \<open>One light trial from global adjacency\<close>
theory Light_Trial imports Light_Search begin

definition light_trial where
  "light_trial n st to eid cst mass d e mem rid ban ex c b lab seen S L T = doN {
    rad \<leftarrow> SPECc2 ''udiv'' (div) d (64::nat);
    cap \<leftarrow> shell_key rad;
    (ls,ms,t,pk,pv,q,stopped,ik) \<leftarrow> split_ball_prog n st to eid cst mass cap e mem rid ban ex c b lab seen;
    dec \<leftarrow> light_search pk pv mass q stopped ik d S L T;
    RETURN (ls,ms,t,pv,q,dec)
  }"

sepref_register split_ball_prog light_search shell_key
abbreviation "light_vbuf \<equiv> array_assn vid_assn"
abbreviation "light_kbuf \<equiv> array_assn ball_key_assn"

sepref_def light_trial_impl is "uncurry18 light_trial"
  :: "vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a light_kbuf\<^sup>k *\<^sub>a light_vbuf\<^sup>k
    *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_vbuf\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
    *\<^sub>a vid_assn\<^sup>k *\<^sub>a light_kbuf\<^sup>d *\<^sub>a light_vbuf\<^sup>d *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
    \<rightarrow>\<^sub>a light_kbuf \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn \<times>\<^sub>a light_vbuf \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
  unfolding light_trial_def apply (annot_snat_const "TYPE(64)") by sepref

definition light_trial_cost where
  "light_trial_cost N e b T = Abstract_Cost.cost ''udiv'' (1::nat) + renew_cost N e + bsearch.ball_cost b + light_budget b (b+2) T"

definition [llvm_code]: "light_trial_into n st to eid cst mass d e mem rid ban ex c b lab seen S L T out \<equiv> doM {
  r \<leftarrow> light_trial_impl n st to eid cst mass d e mem rid ban ex c b lab seen S L T; ll_store r out }"

lemma trial_vertices: "q\<le>length keys \<Longrightarrow> q\<le>length verts \<Longrightarrow> map snd (hlist keys verts q) = take q verts"
  by (rule nth_equalityI) (simp_all add: hlist_def)

context split_call
begin

lemma light_ball_points:
  assumes run: "ball side ok (int(d div 64)) b c m = (m',hlist pk pv q,inc)"
    and active: "marks_ok m" "c<N" and buf: "q\<le>length pk" "q\<le>length pv"
    and fit: "q\<le>b" "Suc b<2^62" "d<max_snat 64" "T<max_snat 64" "T\<le>2^L"
  shows "light_points pk pv mass q d S L T"
proof -
  interpret A: bsearch N "sst side" "sto side" "seid side" cst ok mass c "int(d div 64)" 0
    by unfold_locales (use side_csr active in auto)
  have pos: "0\<le>int(d div 64)" by simp
  note post=ball_call(2)[OF active pos run, unfolded A.ball_post_def]
  have member: "(pk!i,pv!i)\<in>set(hlist pk pv q)" if "i<q" for i
  proof -
    have "(hlist pk pv q)!i=(pk!i,pv!i)" using buf that by (simp add: hlist_def)
    moreover have "i<length(hlist pk pv q)" using buf that by (simp add: hlist_def)
    ultimately show ?thesis using nth_mem by metis
  qed
  have bits: "bits (L-1)\<le>6" unfolding bits_is_bit_length by (rule bit_length_bound) (use L in simp)
  have Smax: "S\<le>384*64*6" unfolding S using bits L by (intro mult_mono) auto
  have bound: "(64*S)*(64*S)\<le>(64*(384*64*6::nat))*(64*(384*64*6))"
    by (intro mult_mono Smax order_refl) simp_all
  show ?thesis
    apply unfold_locales
    apply (rule buf)+
    subgoal using fit(1,2) by (simp add: max_snat_def; arith)
    subgoal for i using member[of i] post mlen by fastforce
    subgoal using post shell_hlist_mass[OF buf, of mass] fit(2) by (auto simp: vol_pts_def max_snat_def)
    subgoal using fit(1,2) by (simp add: max_snat_def; arith)
    subgoal using L by (simp add: S)
    subgoal using bound by (simp add: max_snat_def; arith)
    by (rule fit L)+
qed


theorem light_trial_correct:
  assumes marks: "marks_ok (lab,seen,e)" and c: "c<N"
    and classes: "length mem=N" "length ban=N" "\<forall>v<N. (v\<in>P \<and> v\<notin>B) \<longleftrightarrow> mem!v=rid \<and> ban!v\<noteq>ex"
    and range: "N<2^62" "length(sto side)<2^62" "\<forall>i<length cst. \<bar>cst!i\<bar><2^62" "Suc b<2^62"
    and fit: "d<max_snat 64" "T<max_snat 64" "T\<le>2^L"
  shows "light_trial N (sst side) (sto side) (seid side) cst mass d e mem rid ban ex c b lab seen S L T
    \<le> SPECT (emb (\<lambda>(ls,ms,t,pv,q,code,cn,pn). \<exists>pts.
       sh_light side B b c (lab,seen,e) = (unpack_light code cn pn,pts,(ls,ms,t))
       \<and> marks_ok (ls,ms,t) \<and> unpack_light code cn pn \<noteq> Fail \<and> take q pv=map snd pts
       \<and> q\<le>b \<and> pn\<le>q \<and> length pv=Suc b)
       (lift_acost (light_trial_cost N e b T)))"
proof -
  have pos: "0\<le>int(d div 64)" by simp
  have cap: "int(d div 64)<2^62" using fit(1) by (simp add: max_snat_def; linarith)
  note ball=split_ball_prog_correct[OF marks c pos classes range(1,2) cap range(3,4)]
  show ?thesis
    unfolding light_trial_def SPECc2_def shell_key_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close> rules: gwp_use_spec[OF ball])
    subgoal premises out for unused ls ms t pk pv q unused_pair stopped ik
    proof -
      let ?ok="\<lambda>v. v\<in>P \<and> v\<notin>B"
      let ?inc="if stopped then Some ik else None"
      let ?pts="hlist pk pv q"
      have run: "ball side ?ok (int(d div 64)) b c (lab,seen,e)=((ls,ms,t),?pts,?inc)"
        and good: "marks_ok (ls,ms,t)" and q: "q\<le>b" and buf: "length pv=Suc b" "length pk=Suc b"
        using out by auto
      have valid: "q\<le>length pk" "q\<le>length pv" using buf q by auto
      interpret A: light_points pk pv mass q stopped ik d S L T
        by (rule light_ball_points[OF run marks c valid q range(4) fit])
      have res: "sh_light side B b c (lab,seen,e)=(A.B.lsearch 0,?pts,(ls,ms,t))" by (simp add: sh_light_def run)
      have nf: "A.B.lsearch 0\<noteq>Fail" by (rule sh_light_props(2)[OF marks c fit(3) res])
      have shell: "light_search pk pv mass q stopped ik d S L T \<le> SPECT (emb
        (\<lambda>(code,cn,pn). unpack_light code cn pn=A.B.lsearch 0 \<and> pn\<le>q) (lift_acost (light_budget b (b+2) T)))"
        apply (rule order.trans[OF A.light_run_correct])
        using light_bound_by_budget[OF q, of S T] by (auto simp: le_fun_def emb'_def intro: lift_acost_mono)
      show ?thesis
        apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF shell])
        using good q buf res nf trial_vertices[OF valid]
        by (auto simp del: unpack_light.simps simp: emb'_def light_trial_cost_def lift_acost_propagate lift_acost_cost sym_cost_simps split: prod.splits)
    qed
    done
qed

lemmas light_trial_llvm = llvm_costed_refinement[OF light_trial_impl.refine[to_hnr, unfolded APP_def] light_trial_correct]
lemmas light_trial_into_correct = store_refined_result[OF light_trial_llvm, folded light_trial_into_def]
end

context bsearch
begin

lemma light_trial_credits:
  assumes "N<epoch_last" "e\<le>epoch_last"
  defines "next \<equiv> if e=epoch_last then 1 else Suc e"
  shows "Sum_any (the_acost (light_trial_cost N e b T + Abstract_Cost.cost ''store'' 1)) + next
    \<le> e + 26 + 156*Suc b*Suc(Discrete.log(Suc b)) + (b+2)*(39+5*Suc(Discrete.log T)) + 13*b"
proof -
  have R: "wfR2 (renew_cost N e)" by (simp add: renew_cost_def)
  have B: "wfR2 (ball_cost b)"
    by (simp add: ball_cost_def bpop_charge_def bedge_charge_def bcond_cost_def bbody_fix_def
        settle_fix_def for_exit_cost_def for_it_cost_def wfR2_costmult wfR2_pop_cost wfR2_brelax_cost)
  have L: "wfR2 (light_budget b (b+2) T)" by (simp add: light_budget_def growth_budget_def wfR2_costmult)
  show ?thesis using split_ball_credit_bound[OF assms(1,2), of b]
    unfolding next_def light_trial_cost_def
    by (simp only: sum_credits_add sum_credits_single R B L wfR2_add wfR2_cost light_budget_credits; arith)
qed
end

declare light_trial_impl_def[llvm_inline] light_search_impl_def[llvm_inline] light_growth_impl_def[llvm_inline]
  shell_cursor_impl_def[llvm_inline] shell_fraction_impl_def[llvm_inline] W64.log2_iter_impl_def[llvm_inline]

export_llvm light_trial_into is \<open>void albf_light_trial(int64_t,int64_t*,int64_t*,int64_t*,int64_t*,int64_t*,int64_t,int64_t,int64_t*,int64_t,int64_t*,int64_t,int64_t,int64_t,int64_t*,int64_t*,int64_t,int64_t,int64_t,albf_light_trial_result*)\<close>
  defines \<open>typedef struct {int64_t *labels; struct {int64_t *seen; struct {int64_t epoch;
    struct {int64_t *vertices; struct {int64_t count; struct {int64_t code;
    struct {int64_t core; int64_t pad;} bounds;} decision;} points;} prefix;} ball;} marks;} albf_light_trial_result;\<close>
  file "../generated/albf_light_trial.ll"

end
