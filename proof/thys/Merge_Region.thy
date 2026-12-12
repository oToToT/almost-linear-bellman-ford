section \<open>Extracting the physical edges of a recursive piece\<close>
theory Merge_Region
  imports Merge_Pack "Mikan_Math.Potential_Model"
begin

definition region_index_step where
  "region_index_step vs i ix = doN {
     v \<leftarrow> mop_array_nth vs i;
     mop_array_upd ix v i
   }"

definition index_region where
  "index_region vs n ix = for_loop 0 n (region_index_step vs) ix"

definition local_index where
  "local_index vs ix = fold (\<lambda>i a. a[vs!i:=i]) [0..<length vs] ix"

lemma (in pot_ctx) local_index_region: "local_index vs ix=region vs ix"
  by (simp add: local_index_def region_def)

definition local_natural where "local_natural (x::int) = doN { ASSERT (0\<le>x); RETURN (nat x) }"
lemma local_natural_rule[sepref_fr_rules]:
  "(\<lambda>x. return x, local_natural) \<in> (sint_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding local_natural_def PR_CONST_def
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def snat_def snat_invar_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat.rel_def[unfolded snat_def] word_msb_sint sep_algebra_simps)
  unfolding ENTAILS_def by (metis entails_intro_GC sep_conj_commute)

definition region_member where
  "region_member vs n v candidate = doN {
     in_range \<leftarrow> SPECc2 ''icmp_slt'' (<) candidate n;
     MIf in_range (doN { x \<leftarrow> mop_array_nth vs candidate; SPECc2 ''icmp_eq'' (=) x v }) (RETURN False)
   }"

definition region_arc_step where
  "region_arc_step writing vs n ix to eid cst u e = (\<lambda>(count,arcs). doN {
    v \<leftarrow> mop_array_nth to e;
    candidate \<leftarrow> mop_array_nth ix v;
    keep \<leftarrow> region_member vs n v candidate;
    MIf keep (doN {
      ASSERT (count+1<max_snat 64);
      count' \<leftarrow> SPECc2 ''add'' (+) count 1;
      MIf writing (doN {
        id \<leftarrow> mop_array_nth eid e;
        w \<leftarrow> mop_array_nth cst id;
        ASSERT (w+2 \<in> sints 64);
        w \<leftarrow> SPECc2 ''add'' (+) w (sint_const TYPE(64) 2);
        code \<leftarrow> local_natural w;
        arcs \<leftarrow> mop_array_upd arcs count (u,candidate,code);
        RETURN (count',arcs)
      }) (RETURN (count',arcs))
    }) (RETURN (count,arcs))
   })"

definition region_row where
  "region_row writing vs n ix st to eid cst u s = doN {
     v \<leftarrow> mop_array_nth vs u;
     ASSERT (v+1<max_snat 64);
     v' \<leftarrow> SPECc2 ''add'' (+) v 1;
     lo \<leftarrow> mop_array_nth st v;
     hi \<leftarrow> mop_array_nth st v';
     for_loop lo hi (region_arc_step writing vs n ix to eid cst u) s
   }"

abbreviation "empty_physical \<equiv> (snat_const TYPE(64) 0,snat_const TYPE(64) 0,snat_const TYPE(64) 0)"
lemma empty_physical_init[sepref_gen_algo_rules]:
  "GEN_ALGO empty_physical (is_init physical_arc_assn)"
  by (simp add: GEN_ALGO_def is_init_def snat_rel_def snat.rel_def snat_invar_0 in_br_conv)

definition gather_region where
  "gather_region vs n ix st to eid cst = doN {
     empty_buf \<leftarrow> mop_array_new physical_arc_assn empty_physical 0;
     (h,_) \<leftarrow> for_loop 0 n (region_row False vs n ix st to eid cst) (0,empty_buf);
     arcs \<leftarrow> mop_array_new physical_arc_assn empty_physical h;
     (h,arcs) \<leftarrow> for_loop 0 n (region_row True vs n ix st to eid cst) (0,arcs);
     RETURN (h,arcs)
   }"

lemma hn_sint_two[sepref_fr_rules]:
  "hn_refine \<box> (return 2::_ llM) \<box> (sint_assn' TYPE(64)) (RETURNTecost$PR_CONST (sint_const TYPE(64) 2))"
  unfolding APP_def apply sepref_to_hoare unfolding sint_rel_def sint.rel_def in_br_conv
  by vcg'

sepref_register local_natural
sepref_def index_region_impl is "uncurry2 index_region"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn vid_assn"
  unfolding index_region_def region_index_step_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

abbreviation "vbuf_assn \<equiv> array_assn vid_assn"
abbreviation "scale_costs_assn \<equiv> array_assn (sint_assn' TYPE(64))"
abbreviation "gather_assn \<equiv> vid_assn \<times>\<^sub>a array_assn physical_arc_assn"
sepref_def region_arc_step_impl is "uncurry9 region_arc_step"
  :: "bool1_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k
      *\<^sub>a scale_costs_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a gather_assn\<^sup>d \<rightarrow>\<^sub>a gather_assn"
  unfolding region_arc_step_def region_member_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_register region_arc_step
sepref_def gather_region_impl is "uncurry6 gather_region"
  :: "vbuf_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k
      *\<^sub>a scale_costs_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a array_assn physical_arc_assn"
  unfolding gather_region_def region_row_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

definition merge_region where
  "merge_region vs n ix st to eid cst dir m bound0 = doN {
     ix \<leftarrow> index_region vs n ix;
     (h,phys) \<leftarrow> gather_region vs n ix st to eid cst;
     result \<leftarrow> merge_children dir ix n m phys h bound0;
     RETURN (ix,result)
   }"

sepref_register index_region gather_region merge_children
sepref_def merge_region_impl is "uncurry9 merge_region"
  :: "vbuf_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>d *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k
    *\<^sub>a scale_costs_assn\<^sup>k *\<^sub>a child_directory_assn\<^sup>d *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a
    vbuf_assn \<times>\<^sub>a child_directory_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a (vbuf_assn \<times>\<^sub>a vid_assn)"
  unfolding merge_region_def by sepref

definition region_index_cost where "region_index_cost n=row_loop_cost n (mop_array_nth_cost+mop_array_upd_cost)"

lemma index_region_correct:
  assumes vs: "set vs\<subseteq>{..<length ix}" and n: "length vs<max_snat 64"
  shows "index_region vs (length vs) ix \<le> SPECT (emb (\<lambda>a. a=local_index vs ix) (lift_acost (region_index_cost (length vs))))"
proof -
  let ?init="\<lambda>j. fold (\<lambda>i a. a[vs!i:=i]) [0..<j] ix"
  have len: "length (?init j)=length ix" for j by (induction j) simp_all
  have step: "region_index_step vs i s \<le> SPECT (emb (\<lambda>r. r=?init (Suc i)) (lift_acost (mop_array_nth_cost+mop_array_upd_cost)))"
    if i: "i<length vs" and s: "s=?init i" for i s
  proof -
    have fit: "vs!i<length ix" using vs nth_mem[OF i] by auto
    show ?thesis unfolding region_index_step_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
      by (simp_all add: s i len fit emb'_def lift_acost_propagate add_ac)
  qed
  show ?thesis unfolding index_region_def region_index_cost_def local_index_def
    by (rule row_loop_rule[where I="\<lambda>j a. a=?init j", OF n _ _ step]) simp_all
qed


definition member_charge where
  "member_charge = Abstract_Cost.cost ''icmp_slt'' (1::nat) + Abstract_Cost.cost ''if'' 1 +
      mop_array_nth_cost + Abstract_Cost.cost ''icmp_eq'' 1"
definition region_arc_charge where
  "region_arc_charge = mop_array_nth_cost + mop_array_nth_cost + member_charge +
     Abstract_Cost.cost ''if'' 2 + Abstract_Cost.cost ''add'' 2 +
     mop_array_nth_cost + mop_array_nth_cost + mop_array_upd_cost"
definition region_row_charge where
  "region_row_charge d = mop_array_nth_cost + Abstract_Cost.cost ''add'' 1 + mop_array_nth_cost +
       mop_array_nth_cost + row_loop_cost d region_arc_charge"

lemma region_member_correct:
  "region_member vs (length vs) v j \<le> SPECT (emb (\<lambda>b. b=(j<length vs \<and> vs!j=v)) (lift_acost member_charge))"
  unfolding region_member_def SPECc2_def mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
  apply (simp_all add: emb'_def member_charge_def lift_acost_cost lift_acost_propagate sym_cost_simps)
  by (sc_solve; simp add: sym_cost_simps)+

context merge_graph
begin

abbreviation "coded_region_arc u e \<equiv> (u,index!(to!e),nat(cst!(eid!e)+2))"
definition accepted_arcs where
  "accepted_arcs u es = map (coded_region_arc u) (filter (\<lambda>e. member(to!e)) es)"
abbreviation "row_codes u \<equiv> accepted_arcs u (out_edges st (vs!u))"
abbreviation "prior_rows u \<equiv> concat(map row_codes [0..<u])"

lemma all_region_codes: "physical_codes=prior_rows n"
  unfolding edges_def region_edges_def accepted_arcs_def
  by (simp add: map_concat comp_def)

definition gathered where
  "gathered writing done0 = (\<lambda>(h,arcs). h=length done0 \<and>
     length arcs=(if writing then length edges else 0) \<and>
     (writing \<longrightarrow> take h arcs=done0))"

lemma append_gathered:
  assumes I: "gathered wr done0 (h,buf)" and cap: "length done0<length edges"
  shows "gathered wr (done0@[arc]) (Suc h,if wr then buf[h:=arc] else buf)"
proof (cases wr)
  case True
  have h: "h=length done0" "h<length buf" "take h buf=done0" "length buf=length edges"
    using True I cap by (auto simp: gathered_def)
  have "take (Suc h) (buf[h:=arc])=done0@[arc]"
    using take_Suc_conv_app_nth[of h "buf[h:=arc]"] h by simp
  then show ?thesis using h True by (simp add: gathered_def)
qed (use I in \<open>simp add: gathered_def\<close>)

lemma step_region_edge:
  assumes u: "u<n" and e: "e\<in>set(out_edges st (vs!u))"
    and cap: "length edges<max_snat 64" "\<And>q. q<length cst \<Longrightarrow> cst!q+2 \<in> sints 64"
    and room: "member(to!e) \<Longrightarrow> length done0<length edges"
    and I: "gathered wr done0 s"
  shows "region_arc_step wr vs n index to eid cst u e s \<le>
    SPECT (emb (gathered wr (done0@accepted_arcs u [e])) (lift_acost region_arc_charge))"
proof -
  obtain h buf where s: "s=(h,buf)" by (cases s)
  let ?v="to!e" and ?j="index!(to!e)"
  have v: "vs!u<N" using vsN nth_mem[OF u[unfolded n_def]] by auto
  have hi: "st!Suc(vs!u)\<le>length to" using sorted_nth_mono[OF csr(2), of "Suc(vs!u)" N] csr(1,3) v by simp
  have ix: "e<length to" "e<length eid" using e hi csr(4) by (auto simp: out_edges_def)
  have dst: "?v<N" "eid!e<length cst" using heads[OF ix(1)] by auto
  have gate: "(?j<n \<and> vs!?j=?v)=member ?v"
    using vs_index[of ?v] nth_mem[of ?j vs] by (auto simp: member_def n_def dest: nth_mem)
  have checked: "region_member vs n ?v ?j \<le> SPECT (emb (\<lambda>b. b=member ?v) (lift_acost member_charge))"
    using region_member_correct[of vs ?v ?j] by (simp only: n_def[symmetric] gate)
  have h: "h=length done0" "length buf=(if wr then length edges else 0)" using I by (simp_all add: gathered_def s)
  have add: "Suc h<max_snat 64" if "member ?v" using room[OF that] cap(1) h by arith
  have nonneg: "0\<le>cst!(eid!e)+2" using E0[OF v e] lowc[OF conjunct1[OF E0[OF v e]]] by linarith
  have signed: "cst!(eid!e)+2\<in>sints 64" by (rule cap(2)[OF dst(2)])
  have inv: "gathered wr (done0@accepted_arcs u [e])
     (Suc h,if wr then buf[h:=coded_region_arc u e] else buf)" if keep: "member ?v"
    using append_gathered[OF I[unfolded s] room[OF keep], of "coded_region_arc u e"] by (simp add: accepted_arcs_def keep)
  show ?thesis unfolding region_arc_step_def s prod.case mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    apply (simp_all only: ix dst idx_len)
    apply (rule gwp_use_spec[OF checked])
    subgoal premises B for b
      unfolding B mop_array_upd_def mop_list_set_def SPECc2_def local_natural_def sint_const_def
      apply (refine_vcg \<open>-\<close>)
      using I[unfolded s] inv add nonneg signed h cap(1) room ix dst
      apply (simp_all add: accepted_arcs_def emb'_def region_arc_charge_def member_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      by (sc_solve; simp add: sym_cost_simps)+
    done
qed

lemma region_interval_split:
  assumes "a\<le>b" "b\<le>c"
  shows "[a..<c]=[a..<b]@[b..<c]"
  using upt_add_eq_append[of a b "c-b"] assms by simp

lemma region_row_correct:
  assumes u: "u<n" and cap: "N<max_snat 64" "length to<max_snat 64" "length edges<max_snat 64"
    "\<And>q. q<length cst \<Longrightarrow> cst!q+2 \<in> sints 64"
    and I: "gathered wr (prior_rows u) s"
  shows "region_row wr vs n index st to eid cst u s \<le>
    SPECT (emb (gathered wr (prior_rows (Suc u))) (lift_acost (region_row_charge (deg st (vs!u)))))"
proof -
  let ?v="vs!u" and ?lo="st!(vs!u)" and ?hi="st!Suc(vs!u)"
  let ?done="\<lambda>p. prior_rows u @ accepted_arcs u [?lo..<p]"
  have v: "?v<N" using vsN nth_mem[OF u[unfolded n_def]] by auto
  have lo: "?lo\<le>?hi" by (rule sorted_nth_mono[OF csr(2)]) (use v csr(1) in auto)
  have hi: "?hi\<le>length to" using sorted_nth_mono[OF csr(2), of "Suc ?v" N] csr(1,3) v by simp
  have final: "?done ?hi=prior_rows (Suc u)" by (simp add: out_edges_def)
  have rows: "length (prior_rows (Suc u))\<le>length edges"
  proof -
    have "length (prior_rows (Suc u))\<le>length (prior_rows n)"
      by (subst (2) region_interval_split[where b="Suc u"]) (use u in auto)
    then show ?thesis by (simp only: all_region_codes[symmetric] length_map)
  qed
  have step: "region_arc_step wr vs n index to eid cst u e b \<le>
    SPECT (emb (gathered wr (?done (Suc e))) (lift_acost region_arc_charge))"
    if e: "?lo\<le>e" "e<?hi" and b: "gathered wr (?done e) b" for e b
  proof -
    have eq: "accepted_arcs u [?lo..<Suc e] = accepted_arcs u [?lo..<e]@accepted_arcs u [e]"
      using e by (simp add: accepted_arcs_def)
    have room: "length (?done e)<length edges" if keep: "member (to!e)"
    proof -
      have "length (?done (Suc e))\<le>length (?done ?hi)"
        by (subst (2) region_interval_split[where b="Suc e"]) (use e in \<open>auto simp: accepted_arcs_def\<close>)
      with rows final eq keep show ?thesis by (simp add: accepted_arcs_def)
    qed
    have edge: "e\<in>set(out_edges st ?v)" using e by (simp add: out_edges_def)
    show ?thesis using step_region_edge[OF u edge cap(3,4) room b] by (simp only: eq append_assoc)
  qed
  have loop: "for_loop ?lo ?hi (region_arc_step wr vs n index to eid cst u) s \<le>
      SPECT (emb (gathered wr (prior_rows (Suc u))) (lift_acost (row_loop_cost (deg st ?v) region_arc_charge)))"
  proof -
    have init: "gathered wr (?done ?lo) s" using I by (simp add: accepted_arcs_def)
    have wf: "wfR2 region_arc_charge" by (simp add: region_arc_charge_def member_charge_def)
    have size: "?hi<max_snat 64" using hi cap by arith
    show ?thesis using for_loop_rule[where I="\<lambda>p. gathered wr (?done p)", OF lo size init _ step]
      by (simp add: wf final row_loop_cost_def deg_def out_edges_def sum_list_const_costmult)
  qed
  have fit: "Suc ?v<max_snat 64" "?v<length st" "Suc ?v<length st" using v cap(1) csr(1) by arith+
  show ?thesis unfolding region_row_def SPECc2_def mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    apply (simp_all only: u[unfolded n_def] Suc_eq_plus1[symmetric] fit)
    apply (rule gwp_use_spec[OF loop])
    by (simp add: emb'_def region_row_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
qed


definition region_pass_cost where
  "region_pass_cost = sum_list (map (\<lambda>u. region_row_charge (deg st (vs!u)) + for_it_cost) [0..<n]) + for_exit_cost"
definition gather_cost where
  "gather_cost = cost'_narray_new 0 + region_pass_cost + cost'_narray_new (length edges) + region_pass_cost"

lemma gather_region_correct:
  assumes cap: "N<max_snat 64" "length to<max_snat 64" "length edges<max_snat 64"
    "\<And>q. q<length cst \<Longrightarrow> cst!q+2 \<in> sints 64" "n<max_snat 64"
  shows "gather_region vs n index st to eid cst \<le>
    SPECT (emb (\<lambda>r. r=(length edges,physical_codes)) (lift_acost gather_cost))"
proof -
  have pass: "for_loop 0 n (region_row wr vs n index st to eid cst) s \<le>
    SPECT (emb (gathered wr physical_codes) (lift_acost region_pass_cost))"
    if init: "gathered wr [] s" for wr s
    unfolding region_pass_cost_def all_region_codes
    apply (rule for_loop_rule[where I="\<lambda>u. gathered wr (prior_rows u)", OF _ cap(5)])
       apply simp
      using init apply simp
     apply (simp add: region_row_charge_def region_arc_charge_def member_charge_def row_loop_cost_def
        for_it_cost_def for_exit_cost_def wfR2_costmult)
    by (rule region_row_correct[OF _ cap(1-4)]) assumption+
  have init: "gathered False [] (0,[])" by (simp add: gathered_def)
  have fill: "gathered True [] (0,replicate (length edges) empty_physical)" by (simp add: gathered_def)
  show ?thesis unfolding gather_region_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    apply (simp only: replicate_0)
    apply (rule gwp_use_spec[OF pass[OF init]])
    subgoal for r
    proof -
      obtain h scratch where r: "r=(h,scratch)" by (cases r)
      assume "gathered False physical_codes r"
      then have h: "h=length edges" by (simp add: r gathered_def)
      show ?thesis unfolding r prod.case h
        apply (refine_vcg \<open>-\<close>)
        apply (rule gwp_use_spec[OF pass[OF fill]])
        subgoal for result
        proof -
          obtain count buf where result: "result=(count,buf)" by (cases result)
          assume "gathered True physical_codes result"
          then have R: "count=length edges" "buf=physical_codes" by (auto simp: result gathered_def)
          show ?thesis unfolding result prod.case R
            apply (refine_vcg \<open>-\<close>)
            by (simp add: emb'_def gather_cost_def lift_acost_propagate lift_acost_cost sym_cost_simps)
        qed
        by simp
    qed
    by simp
qed


abbreviation "region_setup_budget \<equiv> region_index_cost n + gather_cost"
abbreviation "region_merge_budget \<equiv> region_setup_budget + child_merge_budget"

theorem merge_region_correct:
  assumes Z: "child_zeros zs" and ix: "length old=N" "index=local_index vs old"
    and cap: "N<max_snat 64" "length to<max_snat 64" "\<And>q. q<length cst \<Longrightarrow> cst!q+2\<in>sints 64"
    and size: "K+length merge_links<max_snat 64" "nbk<max_snat 64" "length edges<max_snat 64"
      "nat(2-low)<max_snat 64" "\<And>j. j<length merge_links \<Longrightarrow> snd(merge_links!j)<max_snat 64"
  shows "merge_region vs n old st to eid cst (child_directory zs) m bound \<le>
    SPECT (emb (\<lambda>(idx,r). idx=index \<and> child_merge_answer zs r) (lift_acost region_merge_budget))"
proof -
  have n: "n<max_snat 64" using size(2) unfolding child_bucket_formula by arith
  have input: "set vs\<subseteq>{..<length old}" using vsN ix(1) by simp
  note init=index_region_correct[OF input n[unfolded n_def], folded n_def ix(2)]
  have collect: "gather_region vs n index st to eid cst \<le> SPECT (emb (\<lambda>r. r=(length edges,physical_codes)) (lift_acost gather_cost))"
    by (rule gather_region_correct; fact)
  have merge: "merge_children (child_directory zs) index n m physical_codes (length edges) bound \<le>
      SPECT (emb (child_merge_answer zs) (lift_acost child_merge_budget))"
    by (rule merge_children_correct; fact)
  show ?thesis unfolding merge_region_def
    apply (rule gwp_specifies_I, rule gwp_bindT_I, rule gwp_use_spec[OF init])
    subgoal premises A for a
      unfolding A apply (rule gwp_bindT_I, rule gwp_use_spec[OF collect])
      subgoal premises B for b
        unfolding B prod.case apply (rule gwp_bindT_I, rule gwp_use_spec[OF merge])
        subgoal for r
          apply (refine_vcg \<open>-\<close>)
          by (simp add: emb'_def lift_acost_propagate sym_cost_simps)
        done
      done
    done
qed

lemmas merge_region_llvm = llvm_costed_refinement[OF merge_region_impl.refine[to_hnr, unfolded APP_def] merge_region_correct]

lemma region_setup_credits:
  "Sum_any(the_acost region_setup_budget) = 36*n + 46*(\<Sum>u\<leftarrow>[0..<n]. deg st (vs!u)) + length edges + 19"
proof -
  let ?f="\<lambda>u. region_row_charge (deg st (vs!u))+for_it_cost"
  have wf: "wfR2 (?f u)" for u
    by (simp add: region_row_charge_def region_arc_charge_def member_charge_def row_loop_cost_def
        for_it_cost_def for_exit_cost_def wfR2_costmult)
  have wfs: "wfR2 (sum_list (map ?f us))" for us by (rule wfR2_sum_list) (auto simp: wf)
  have each: "Sum_any(the_acost (?f u))=14+23*deg st (vs!u)" for u
    unfolding region_row_charge_def region_arc_charge_def member_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (simp only: sum_credits_add sum_credits_single sum_credits_mult wfR2_add wfR2_cost wfR2_costmult; simp add: algebra_simps)
  have sum: "Sum_any(the_acost(sum_list(map ?f us))) = 14*length us+23*(\<Sum>u\<leftarrow>us. deg st (vs!u))" for us
      proof (induction us)
    case Nil then show ?case by (simp add: zero_acost_def)
  next
    case (Cons u us) show ?case unfolding list.map sum_list.Cons sum_credits_add[OF wf wfs] each Cons.IH
      by (simp add: algebra_simps)
  qed
  have wf_pass: "wfR2 region_pass_cost" unfolding region_pass_cost_def for_exit_cost_def by (simp add: wfs)
  have pass: "Sum_any(the_acost region_pass_cost) = 14*n+23*(\<Sum>u\<leftarrow>[0..<n]. deg st (vs!u))+3"
    unfolding region_pass_cost_def for_exit_cost_def
    by (simp only: sum_credits_add sum_credits_single wfs wfR2_add wfR2_cost sum; simp)
  show ?thesis unfolding gather_cost_def region_index_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (simp only: sum_credits_add sum_credits_single sum_credits_mult wfR2_add wfR2_cost wfR2_costmult wf_pass pass; simp add: algebra_simps)
qed

end

definition [llvm_code]: "merge_region_into vs n ix st to eid cst dir m bound0 out \<equiv> doM {
    r \<leftarrow> merge_region_impl vs n ix st to eid cst dir m bound0;
    ll_store r out
  }"

lemmas (in merge_graph) merge_region_into_correct =
  store_refined_result[OF merge_region_llvm, folded merge_region_into_def]

declare region_arc_step_impl_def[llvm_inline] index_region_impl_def[llvm_inline]
  gather_region_impl_def[llvm_inline] merge_region_impl_def[llvm_inline]

export_llvm
  build_rows_into is \<open>void mikan_rows(int64_t,int64_t,int64_t*,int64_t*,mikan_row_result*)\<close>
  build_adjacency_into is \<open>void mikan_compact_adjacency(int64_t,int64_t,int64_t*,int64_t*,mikan_adjacency_result*)\<close>
  prepare_copies_into is \<open>void mikan_prepare_copies(mikan_solved_child*,int64_t*,int64_t,int64_t,mikan_copy_result*)\<close>
  merge_children_into is \<open>void mikan_merge_children(mikan_solved_child*,int64_t*,int64_t,int64_t,mikan_owned_region_edge*,int64_t,int64_t,mikan_child_merge_result*)\<close>
  merge_region_into is \<open>void mikan_merge_region(int64_t*,int64_t,int64_t*,int64_t*,int64_t*,int64_t*,int64_t*,mikan_solved_child*,int64_t,int64_t,mikan_region_merge_result*)\<close>
  defines \<open>
    typedef struct {int64_t *offsets; struct {int64_t *ids; int64_t *values;} entries;} mikan_row_result;
    typedef struct {mikan_row_result forward; mikan_row_result reverse;} mikan_adjacency_result;
    typedef struct {struct {int64_t size; int64_t zero_level;} shape;
      struct {int64_t *vertices; int64_t *levels;} buffers;} mikan_solved_child;
    typedef struct {mikan_solved_child *children; struct {struct {int64_t count; int64_t buckets;} sizes;
      struct {struct {int64_t *parents; int64_t *offsets;} copies; mikan_row_result rows;} data;} output;} mikan_copy_result;
    typedef struct {int64_t tail; struct {int64_t head; int64_t cost_plus_two;} edge;} mikan_owned_region_edge;
    typedef struct {mikan_solved_child *children; struct {int64_t zero_level; struct {int64_t *levels; int64_t success;} answer;} output;} mikan_child_merge_result;
    typedef struct {int64_t *index; mikan_child_merge_result merge;} mikan_region_merge_result;
  \<close> file "../generated/mikan_rows.ll"

end
