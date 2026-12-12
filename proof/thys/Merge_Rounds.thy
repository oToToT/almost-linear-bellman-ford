section \<open>Synchronous physical edges of a merge round\<close>
theory Merge_Rounds
  imports Merge_Buckets "Mikan_Math.Merge_Valid" "Mikan_Math.Merge_Incidence"
begin

text \<open>Physical merge costs are at least minus two. Store each cost plus two
  in the edge table. A separate destination array holds each relative level
  plus two during the sweep, including candidates below the merge floor.\<close>

abbreviation "physical_arc_assn \<equiv> vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"

definition bias_level where
  "bias_level levels i dest = doN {
     x \<leftarrow> mop_array_nth levels i;
     ASSERT (x+2<max_snat 64);
     y \<leftarrow> SPECc2 ''add'' (+) x 2;
     mop_array_upd dest i y
   }"

definition physical_edge where
  "physical_edge levels table0 i dest = doN {
     (u,v,c) \<leftarrow> mop_array_nth table0 i;
     x \<leftarrow> mop_array_nth levels u;
     old \<leftarrow> mop_array_nth dest v;
     possible \<leftarrow> SPECc2 ''icmp_slt'' (<) x old;
     MIf possible (doN {
       ASSERT (x\<le>old);
       gap \<leftarrow> SPECc2 ''sub'' (-) old x;
       better \<leftarrow> SPECc2 ''icmp_slt'' (<) c gap;
       MIf better (doN {
         ASSERT (x+c<max_snat 64);
         y \<leftarrow> SPECc2 ''add'' (+) x c;
         mop_array_upd dest v y
       }) (RETURN dest)
     }) (RETURN dest)
   }"

definition physical_sweep where
  "physical_sweep levels table0 n m = doN {
     dest \<leftarrow> mop_array_new vid_assn 0 n;
     dest \<leftarrow> for_loop 0 n (bias_level levels) dest;
     for_loop 0 m (physical_edge levels table0) dest
   }"

sepref_def physical_sweep_impl is "uncurry3 physical_sweep"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn physical_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a array_assn vid_assn"
  unfolding physical_sweep_def bias_level_def physical_edge_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

abbreviation "bias_charge \<equiv> mop_array_nth_cost + Abstract_Cost.cost ''add'' (1::nat) + mop_array_upd_cost"
definition physical_charge where
  "physical_charge = mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost +
     Abstract_Cost.cost ''icmp_slt'' (1::nat) + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''sub'' 1 +
     Abstract_Cost.cost ''icmp_slt'' 1 + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''add'' 1 + mop_array_upd_cost"
definition physical_budget where
  "physical_budget n m = cost'_narray_new n + row_loop_cost n bias_charge + row_loop_cost m physical_charge"

lemma physical_edge_correct:
  assumes bounds: "i<length table0" "u<length levels" "v<length dest"
    and edge: "table0!i=(u,v,c)" and fit: "dest!v<max_snat 64"
  shows "physical_edge levels table0 i dest \<le> SPECT (emb
    (\<lambda>r. r=dest[v:=min (dest!v) (levels!u+c)]) (lift_acost physical_charge))"
proof -
  let ?x="levels!u" and ?b="dest!v"
  have fits: "?x+c<max_snat 64" if "?x<?b" "c<?b-?x" using that fit by arith
  have take: "min ?b (?x+c)=?x+c" if "?x<?b" "c<?b-?x" using that by arith
  have keep: "dest[v:=min ?b (?x+c)]=dest" if "\<not>?x<?b \<or> \<not>c<?b-?x"
  proof -
    have "?b\<le>?x+c" using that by arith
    then show ?thesis by simp
  qed
  show ?thesis unfolding physical_edge_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (simp_all only: edge prod.inject simp_thms)
    apply (elim conjE, hypsubst_thin)+
    apply (simp_all add: bounds fits fits[unfolded add.commute[of "levels!u" c]] take keep emb'_def physical_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
    by (sc_solve; simp add: sym_cost_simps)+
qed

lemma bias_levels_correct:
  assumes len: "length xs=n" and size: "n<max_snat 64" and bound: "\<And>i. i<n \<Longrightarrow> xs!i+2<max_snat 64"
  shows "for_loop 0 n (bias_level xs) (replicate n 0) \<le>
    SPECT (emb (\<lambda>r. r=map (\<lambda>x. x+2) xs) (lift_acost (row_loop_cost n bias_charge)))"
proof -
  let ?I="\<lambda>i dest. length dest=n \<and> (\<forall>j<i. dest!j=xs!j+2)"
  have loop: "for_loop 0 n (bias_level xs) (replicate n 0) \<le> SPECT (emb (?I n) (lift_acost (row_loop_cost n bias_charge)))"
  proof (rule row_loop_rule[where I="?I", OF size])
    fix i dest assume i: "i<n" and I: "?I i dest"
    have step: "?I (Suc i) (dest[i:=xs!i+2])" using i I by (auto simp: nth_list_update less_Suc_eq)
    show "bias_level xs i dest \<le> SPECT (emb (?I (Suc i)) (lift_acost bias_charge))"
      unfolding bias_level_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using i len I bound[OF i] step by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed simp_all
  show ?thesis apply (rule order.trans[OF loop SPECT_emb_mono]) using len by (intro nth_equalityI) auto
qed

definition finish_vertex :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat list \<times> bool \<times> bool) \<Rightarrow> (nat list \<times> bool \<times> bool, ecost) nrest" where
  "finish_vertex threshold raw i = (\<lambda>(levels,bad,ch). doN {
     b \<leftarrow> mop_array_nth raw i;
     below \<leftarrow> SPECc2 ''icmp_slt'' (<) b threshold;
     MIf below (RETURN (levels,True,ch)) (doN {
       old \<leftarrow> mop_array_nth levels i;
       ASSERT (2\<le>b);
       x \<leftarrow> SPECc2 ''sub'' (-) b 2;
       less \<leftarrow> SPECc2 ''icmp_slt'' (<) x old;
       ch \<leftarrow> SPECc2 ''or'' (\<or>) ch less;
       levels \<leftarrow> mop_array_upd levels i x;
       RETURN (levels,bad,ch)
     })
   })"

definition finish_sweep where
  "finish_sweep n threshold raw levels = for_loop 0 n (finish_vertex threshold raw) (levels,False,False)"

definition finish_charge where
  "finish_charge = mop_array_nth_cost + mop_array_nth_cost + mop_array_upd_cost +
    Abstract_Cost.cost ''icmp_slt'' (2::nat) + Abstract_Cost.cost ''if'' 1 +
    Abstract_Cost.cost ''sub'' 1 + Abstract_Cost.cost ''or'' 1"

sepref_def finish_sweep_impl is "uncurry3 finish_sweep"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>d
      \<rightarrow>\<^sub>a array_assn vid_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding finish_sweep_def finish_vertex_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

definition finished_prefix :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list \<times> bool \<times> bool) \<Rightarrow> bool" where
  "finished_prefix initial raw threshold i = (\<lambda>(levels,bad,ch).
    length levels=length initial \<and>
    (\<forall>j<length initial. levels!j=(if j<i \<and> threshold\<le>raw!j then raw!j-2 else initial!j)) \<and>
    bad=(\<exists>j<i. raw!j<threshold) \<and>
    ch=(\<exists>j<i. threshold\<le>raw!j \<and> raw!j-2<initial!j))"

theorem finish_sweep_correct:
  assumes len: "length initial=n" "length raw=n" and size: "n<max_snat 64" and t: "2\<le>threshold"
  shows "finish_sweep n threshold raw initial \<le> SPECT (emb (finished_prefix initial raw threshold n)
      (lift_acost (row_loop_cost n finish_charge)))"
  unfolding finish_sweep_def
proof (rule row_loop_rule[where I="finished_prefix initial raw threshold", OF size])
  fix i s assume i: "i<n" and I: "finished_prefix initial raw threshold i s"
  obtain levels bad ch where s: "s=(levels,bad,ch)" by (cases s)
  have l: "length levels=n" "levels!i=initial!i" using I i len by (auto simp: s finished_prefix_def)
  let ?r="raw!i"
  have fail: "finished_prefix initial raw threshold (Suc i) (levels,True,ch)" if "?r<threshold"
    using I i len that unfolding s finished_prefix_def prod.case
    by (auto simp: less_Suc_eq)
  have ok: "finished_prefix initial raw threshold (Suc i) (levels[i:=?r-2],bad,ch \<or> ?r-2<levels!i)"
    if "threshold\<le>?r" using I i len that l unfolding s finished_prefix_def prod.case
    by (auto simp: less_Suc_eq nth_list_update)
  show "finish_vertex threshold raw i s \<le> SPECT (emb (finished_prefix initial raw threshold (Suc i)) (lift_acost finish_charge))"
    unfolding s finish_vertex_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using i len l t fail ok
    apply (simp_all add: emb'_def finish_charge_def lift_acost_cost lift_acost_propagate sym_cost_simps split: if_splits)
    by (sc_solve; simp add: sym_cost_simps; arith?)+
qed (simp_all add: finished_prefix_def finish_charge_def)

sepref_register close_copies physical_sweep finish_sweep

definition round_kernel where
  "round_kernel rows copies dims phys limit levels = (case dims of (k,a,b) \<Rightarrow> case phys of (es,n,h) \<Rightarrow> doN {
     levels \<leftarrow> close_copies rows copies k a b levels;
     raw \<leftarrow> physical_sweep levels es n h;
     finish_sweep n limit raw levels
   })"

abbreviation "merge_dims_assn \<equiv> vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
abbreviation "physical_table_assn \<equiv> array_assn physical_arc_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
sepref_def round_kernel_impl is "uncurry5 round_kernel"
  :: "copy_rows_assn\<^sup>k *\<^sub>a copy_inputs_assn\<^sup>k *\<^sub>a merge_dims_assn\<^sup>k *\<^sub>a physical_table_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      *\<^sub>a (array_assn vid_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn vid_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding round_kernel_def by sepref

definition round_budget where
  "round_budget k a b n h = close_budget k a b + physical_budget n h + row_loop_cost n finish_charge"

type_synonym round_state = "nat \<times> nat list \<times> bool"

definition rounds_guard :: "round_state \<Rightarrow> (bool, ecost) nrest" where
  "rounds_guard = (\<lambda>(r,lv,ok). SPECc2 ''icmp_slt'' (<) 0 r)"

definition rounds_step where
  "rounds_step rows copies dims phys threshold = (\<lambda>(r,lv,ok). doN {
      (lv,bad,ch) \<leftarrow> round_kernel rows copies dims phys threshold lv;
      MIf bad (RETURN (0,lv,False)) (MIf ch (doN {
        ASSERT (1\<le>r);
        r \<leftarrow> SPECc2 ''sub'' (-) r 1;
        RETURN (r,lv,False)
      }) (RETURN (0,lv,True)))
    })"

definition run_rounds where
  "run_rounds rows copies dims phys threshold fuel levels = doN {
     (_,lv,ok) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) rounds_guard
        (rounds_step rows copies dims phys threshold) (fuel,levels,False);
     RETURN (lv,ok)
   }"

sepref_register round_kernel
sepref_def run_rounds_impl is "uncurry6 run_rounds"
  :: "copy_rows_assn\<^sup>k *\<^sub>a copy_inputs_assn\<^sup>k *\<^sub>a merge_dims_assn\<^sup>k *\<^sub>a physical_table_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn vid_assn \<times>\<^sub>a bool1_assn"
  unfolding run_rounds_def rounds_guard_def rounds_step_def
  apply (annot_snat_const "TYPE(64)") by sepref

abbreviation "round_guard_cost \<equiv> Abstract_Cost.cost ''icmp_slt'' (1::nat)"
abbreviation "round_step_cost T \<equiv> T + Abstract_Cost.cost ''if'' (2::nat) + Abstract_Cost.cost ''sub'' 1"
abbreviation "round_exit_cost \<equiv> round_guard_cost + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"
definition rounds_budget where
  "rounds_budget r T = r *m (round_guard_cost + round_step_cost T + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1) + round_exit_cost"

definition merge_setup where
  "merge_setup n nb bound0 = doN {
     ASSERT (1\<le>nb);
     zero_level \<leftarrow> SPECc2 ''sub'' (-) nb 1;
     ASSERT (n+n<max_snat 64);
     twice \<leftarrow> SPECc2 ''add'' (+) n n;
     ASSERT (twice\<le>zero_level);
     shift0 \<leftarrow> SPECc2 ''sub'' (-) zero_level twice;
     ASSERT (shift0+2<max_snat 64);
     threshold \<leftarrow> SPECc2 ''add'' (+) shift0 2;
     nonempty \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 n;
     capped \<leftarrow> MIf nonempty (doN {
       ASSERT (1\<le>n);
       nm \<leftarrow> SPECc2 ''sub'' (-) n 1;
       small \<leftarrow> SPECc2 ''icmp_slt'' (<) bound0 nm;
       MIf small (RETURN bound0) (RETURN nm)
     }) (RETURN 0);
     ASSERT (capped+1<max_snat 64);
     fuel \<leftarrow> SPECc2 ''add'' (+) capped 1;
     RETURN (zero_level,threshold,fuel)
   }"

sepref_def merge_setup_impl is "uncurry2 merge_setup"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a merge_dims_assn"
  unfolding merge_setup_def apply (annot_snat_const "TYPE(64)") by sepref

definition solve_merge where
  "solve_merge rows copies dims phys n nb bound0 = doN {
     (z,t,fuel) \<leftarrow> merge_setup n nb bound0;
     lv \<leftarrow> mop_array_new vid_assn 0 n;
     lv \<leftarrow> for_loop 0 n (\<lambda>i lv. mop_array_upd lv i z) lv;
     (lv,ok) \<leftarrow> run_rounds rows copies dims phys t fuel lv;
     MIf ok (RETURN (lv,1::nat)) (RETURN (lv,0))
   }"

sepref_register run_rounds merge_setup
sepref_def solve_merge_impl is "uncurry6 solve_merge"
  :: "copy_rows_assn\<^sup>k *\<^sub>a copy_inputs_assn\<^sup>k *\<^sub>a merge_dims_assn\<^sup>k *\<^sub>a physical_table_assn\<^sup>k
      *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn"
  unfolding solve_merge_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

definition setup_charge where
  "setup_charge = Abstract_Cost.cost ''sub'' (3::nat) + Abstract_Cost.cost ''add'' 3 +
       Abstract_Cost.cost ''icmp_slt'' 2 + Abstract_Cost.cost ''if'' 2"

definition merge_budget where
  "merge_budget k a b n h fuel = setup_charge + cost'_narray_new n + row_loop_cost n mop_array_upd_cost +
    rounds_budget fuel (round_budget k a b n h) + Abstract_Cost.cost ''if'' 1"

lemma fill_merge_correct:
  assumes nr: "n<max_snat 64"
  shows "for_loop 0 n (\<lambda>i lv. mop_array_upd lv i z) (replicate n 0) \<le>
    SPECT (emb (\<lambda>lv. lv=replicate n (z::nat)) (lift_acost (row_loop_cost n mop_array_upd_cost)))"
proof -
  let ?I="\<lambda>i xs. length xs=n \<and> (\<forall>j<i. xs!j=z)"
  have run: "for_loop 0 n (\<lambda>i lv. mop_array_upd lv i z) (replicate n 0) \<le> SPECT (emb (?I n) (lift_acost (row_loop_cost n mop_array_upd_cost)))"
  proof (rule row_loop_rule[OF nr, where I="?I"])
    fix i xs assume i: "i<n" and xs: "?I i xs"
    have I: "?I (Suc i) (xs[i:=z])" using i xs by (auto simp: nth_list_update less_Suc_eq)
    show "mop_array_upd xs i z \<le> SPECT (emb (?I (Suc i)) (lift_acost mop_array_upd_cost))"
      unfolding mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using i xs I by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed simp_all
  show ?thesis apply (rule order.trans[OF run SPECT_emb_mono]) by (intro nth_equalityI) auto
qed

definition sync_relax where
  "sync_relax ls = (\<lambda>(u,v,w) dest. dest[v:=min (dest!v) (ls!u+w)])"

lemma length_sync_fold[simp]: "length (fold (sync_relax ls) es xs)=length xs"
  by (induction es arbitrary: xs) (auto simp: sync_relax_def split: prod.splits)

context merge_graph
begin

abbreviation "physical_codes \<equiv> map (\<lambda>(u,v,w). (u,v,nat (w+2))) edges"
abbreviation "biased ls \<equiv> map (\<lambda>x. nat (x-low+2)) ls"

theorem physical_sweep_correct:
  assumes ls: "length ls=n" "\<And>u. u<n \<Longrightarrow> low\<le>ls!u \<and> ls!u\<le>0"
    and size: "n<max_snat 64" "length edges<max_snat 64" "nat (2-low)<max_snat 64"
  shows "physical_sweep (label_levels ls) physical_codes n (length edges) \<le>
    SPECT (emb (\<lambda>dest. dest=biased (sweep ls)) (lift_acost (physical_budget n (length edges))))"
proof -
  let ?prefix="\<lambda>i. fold (sync_relax ls) (take i edges) ls"
  let ?I="\<lambda>i dest. dest=biased (?prefix i) \<and> (\<forall>u<n. low-2 \<le> ?prefix i ! u \<and> ?prefix i ! u \<le> 0)"
  have start: "map (\<lambda>x. x+2) (label_levels ls)=biased ls"
    proof (rule nth_equalityI)
    fix i assume "i<length (map (\<lambda>x. x+2) (label_levels ls))"
    then have i: "i<length ls" "i<n" using ls(1) by simp_all
    show "map (\<lambda>x. x+2) (label_levels ls)!i=biased ls!i" using ls(2)[OF i(2)] i by (simp; linarith)
  qed simp
  have I0: "?I 0 (biased ls)" using ls(2) by (simp; force)
  have step: "physical_edge (label_levels ls) physical_codes i dest \<le>
    SPECT (emb (?I (Suc i)) (lift_acost physical_charge))" if i: "i<length edges" and I: "?I i dest" for i dest
  proof -
    obtain u v w where e: "edges!i=(u,v,w)" by (cases "edges!i")
    have mem: "(u,v,w)\<in>set edges" using nth_mem[OF i] by (simp add: e)
    note ends = edges_E[OF mem]
    have w: "-2\<le>w" using lowc[OF ends(3)] ends(4) by simp
    let ?d="?prefix i"
    let ?x="nat (ls!u-low)" and ?old="nat (?d!v-low+2)" and ?c="nat (w+2)"
    let ?y="min (?d!v) (ls!u+w)"
    have d: "length ?d=n" by (simp add: ls)
    have b: "low-2\<le>?d!v" "?d!v\<le>0" using I ends(2) by blast+
    have x: "low\<le>ls!u" using ls(2)[OF ends(1)] by simp
    have eq: "int ?old=?d!v-low+2" "int ?x=ls!u-low" "int ?c=w+2" using b x w by simp_all
    have old_size: "?old<max_snat 64" using b size(3) by linarith
    have y: "low-2 \<le> ?y" "?y \<le> 0" using b x w by simp_all
    have snoc: "?prefix (Suc i)=?d[v:=?y]" by (simp add: take_Suc_conv_app_nth i e sync_relax_def)
    have repr: "dest=biased ?d" using I by blast
    have cell: "nat (?y-low+2)=min ?old (?x+?c)" using eq b x w by (simp add: min_def; linarith)
    have enc: "biased (?prefix (Suc i))=dest[v:=min ?old (?x+?c)]"
      unfolding snoc repr map_update cell by simp
    have inv: "?I (Suc i) (dest[v:=min ?old (?x+?c)])"
      using I enc y ends(2) unfolding snoc by (auto simp: nth_list_update ls(1) split: if_splits)
    have source: "label_levels ls !u=?x" using ends(1) ls by simp
    have old: "dest!v=?old" using I d ends(2) by simp
    have same: "dest[v:=?old]=dest" by (simp add: old[symmetric])
    have r: "i<length physical_codes" "u<length (label_levels ls)" "v<length dest"
      using i ends I ls by simp_all
    have arc: "physical_codes!i=(u,v,?c)" using i by (simp add: e)
    have fit: "dest!v<max_snat 64" using old_size by (simp only: old)
    show ?thesis apply (rule order.trans[OF physical_edge_correct[OF r arc fit] SPECT_emb_mono])
      using inv by (simp only: source old) blast
  qed
  have loop: "for_loop 0 (length edges) (physical_edge (label_levels ls) physical_codes) (biased ls)
    \<le> SPECT (emb (?I (length edges)) (lift_acost (row_loop_cost (length edges) physical_charge)))"
    apply (rule row_loop_rule[OF size(2) I0 _ step]) by (simp add: physical_charge_def)
  have final: "for_loop 0 (length edges) (physical_edge (label_levels ls) physical_codes) (biased ls)
    \<le> SPECT (emb (\<lambda>r. r=biased (sweep ls)) (lift_acost (row_loop_cost (length edges) physical_charge)))"
    apply (rule order.trans[OF loop SPECT_emb_mono]) by (simp add: sweep_def sync_relax_def)
  have fit: "label_levels ls ! u+2<max_snat 64" if "u<n" for u
    using ls(2)[OF that] size(3) ls(1) that by (simp; linarith)
  have len: "length (label_levels ls)=n" using ls by simp
  note seed=bias_levels_correct[OF len size(1) fit]
  show ?thesis unfolding physical_sweep_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF seed])
    apply assumption+
    subgoal premises init for dest
      unfolding init start apply (rule gwp_use_spec[OF final])
      by (simp add: emb'_def physical_budget_def lift_acost_propagate add_ac)
    by (simp add: Autoref_Tagging.PROTECT_def)
qed

lemmas physical_sweep_llvm = llvm_costed_refinement[OF physical_sweep_impl.refine[to_hnr, unfolded APP_def] physical_sweep_correct]

lemma merge_low_le_floor: "low\<le>floor"
  unfolding low_def total_shift_def by (simp; rule sum_list_nonneg; auto)

lemma closure_level_bounds:
  assumes ls: "length ls=n" "\<And>u. u<n \<Longrightarrow> floor\<le>ls!u \<and> ls!u\<le>0"
  shows "length (closure ls)=n" "\<And>u. u<n \<Longrightarrow> low\<le>closure ls!u \<and> closure ls!u\<le>0"
proof -
  interpret D: dial K down "key0_of ls" low nbk using dial_ok[OF ls] by (simp add: key0_of_def)
  obtain key where c: "length key = K"
    "\<And>i. i < K \<Longrightarrow> \<exists>s p. s < K \<and> is_arc_walk (dial.carcs K down) s p i \<and> key ! i = key0_of ls ! s + walk_weight p"
    "\<And>i s p. i < K \<Longrightarrow> s < K \<Longrightarrow> is_arc_walk (dial.carcs K down) s p i \<Longrightarrow> key ! i \<le> key0_of ls ! s + walk_weight p"
    "length (closure ls) = n"
    "\<And>u. u < n \<Longrightarrow> closure ls ! u \<le> ls ! u"
    "\<And>u i. u < n \<Longrightarrow> i < K \<Longrightarrow> orig ! i = u \<Longrightarrow> closure ls ! u \<le> key ! i + off ! i"
    "\<And>u. u < n \<Longrightarrow> closure ls ! u = ls ! u \<or> (\<exists>i<K. orig ! i = u \<and> closure ls ! u = key ! i + off ! i)"
    apply (rule closure_props[OF ls])
    subgoal by assumption
    subgoal premises p for key
      by (rule p(1)[of key]; (rule p(2-8)); assumption?)
    done
  note witness=c(2) and len=c(4) and upper=c(5) and attained=c(7)
  have nonneg: "is_arc_walk D.carcs s p v \<Longrightarrow> 0\<le>walk_weight p" for s p v
  proof (induction p arbitrary: s)
    case Nil then show ?case by (simp add: walk_weight_def)
  next
    case (Cons e p)
    obtain x y w where e: "e=(x,y,w)" by (cases e)
    have a: "x<K" "(y,w)\<in>set (down!x)" and walk: "is_arc_walk D.carcs y p v"
      using Cons.prems by (auto simp: e D.in_carcs)
    show ?case using Cons.IH[OF walk] D.arcs_ok[OF a] by (simp add: e walk_weight_def)
  qed
  have lower: "low\<le>key!i+off!i" if i: "i<K" for i
  proof -
    obtain s p where w: "s<K" "is_arc_walk D.carcs s p i" "key!i=key0_of ls!s+walk_weight p"
      using witness[OF i] by blast
    show ?thesis using nonneg[OF w(2)] D.key0_rng[OF w(1)] off_range[OF i] w(3) by linarith
  qed
  show "length (closure ls)=n" by (rule len)
  fix u assume u: "u<n"
  show "low\<le>closure ls!u \<and> closure ls!u\<le>0" using attained[OF u] lower upper[OF u] merge_low_le_floor ls(2)[OF u]
    by (elim disjE exE conjE; (intro conjI)?; (linarith | metis))
qed

lemma sweep_label_bounds:
  assumes ls: "length ls=n" "\<And>u. u<n \<Longrightarrow> low\<le>ls!u \<and> ls!u\<le>0"
  shows "length (sweep ls)=n" "\<And>u. u<n \<Longrightarrow> low-2\<le> sweep ls!u \<and> sweep ls!u\<le>ls!u"
proof -
  note F = fold_sweep[of ls edges _ ls, OF ls(1)]
  have ends: "\<forall>(a,b,w)\<in>set edges. a<n \<and> b<n" using edges_E by blast
  show "length (sweep ls)=n" unfolding sweep_def sync_relax_def[symmetric] by (simp add: ls)
  fix u assume u: "u<n"
  have upper: "sweep ls!u\<le>ls!u" and witness: "sweep ls!u=ls!u \<or>
        (\<exists>(a,b,w)\<in>set edges. b=u \<and> sweep ls!u=ls!a+w)"
    using F[OF ends u] unfolding sweep_def by blast+
  have lower: "low-2\<le>ls!a+w" if "(a,b,w)\<in>set edges" for a b w
    using ls(2)[OF edges_E(1)[OF that]] lowc[OF edges_E(3)[OF that]] edges_E(4)[OF that] by linarith
  show "low-2\<le> sweep ls!u \<and> sweep ls!u\<le>ls!u" using upper witness ls(2)[OF u] lower by fastforce
qed

abbreviation "floor_code \<equiv> nat (floor-low+2)"

definition round_observation where
  "round_observation ls = (\<lambda>(levels,bad,ch).
    bad=(\<exists>u<n. sweep (closure ls)!u<floor) \<and>
    (\<not>bad \<longrightarrow> levels=label_levels (sweep (closure ls)) \<and> ch=(sweep (closure ls)\<noteq>closure ls)))"

lemma finish_round_observation:
  assumes ls: "length ls=n" "\<And>u. u<n \<Longrightarrow> floor\<le>ls!u \<and> ls!u\<le>0"
    and fin: "finished_prefix (label_levels (closure ls)) (biased (sweep (closure ls))) floor_code n s"
  shows "round_observation ls s"
proof -
  obtain levels bad ch where s: "s=(levels,bad,ch)" by (cases s)
  let ?cl="closure ls" and ?sw="sweep (closure ls)"
  note cl=closure_level_bounds[OF ls, simplified]
  note sw=sweep_label_bounds[OF cl, simplified]
  have below: "biased ?sw!u<floor_code \<longleftrightarrow> ?sw!u<floor" if u: "u<n" for u
    using sw(2)[OF u] merge_low_le_floor u by (simp add: sw(1); linarith)
  have change: "biased ?sw!u-2<label_levels ?cl!u \<longleftrightarrow> ?sw!u\<noteq>?cl!u"
    if u: "u<n" and f: "floor\<le>?sw!u" for u
    using sw(2)[OF u] cl(2)[OF u] merge_low_le_floor f u by (simp add: cl(1) sw(1); linarith)
  have B: "bad=(\<exists>u<n. ?sw!u<floor)" using fin below unfolding s finished_prefix_def prod.case by meson
  have done_labels: "levels=label_levels ?sw \<and> ch=(?sw\<noteq>?cl)" if good: "\<not>bad"
  proof -
    have safe: "floor\<le>?sw!u" if "u<n" for u using B good that by fastforce
    have ok: "floor_code\<le>biased ?sw!u" if "u<n" for u using safe[OF that] below[OF that] by simp
    have L: "levels!u=biased ?sw!u-2" if "u<n" for u
      using fin that ok[OF that] unfolding s finished_prefix_def prod.case using cl(1) by auto
    have decoded: "levels=label_levels ?sw"
    proof (rule nth_equalityI)
      show "length levels=length (label_levels ?sw)" using fin cl(1) sw(1) by (simp add: s finished_prefix_def)
      fix u assume "u<length levels"
      then have u: "u<n" using fin cl(1) by (simp add: s finished_prefix_def)
      show "levels!u=label_levels ?sw!u" unfolding L[OF u] using u sw(1) safe[OF u] merge_low_le_floor by (simp; linarith)
    qed
    have c: "ch=(\<exists>u<n. ?sw!u\<noteq>?cl!u)" using fin ok change safe unfolding s finished_prefix_def prod.case by meson
    have "(?sw=?cl)=(\<forall>u<n. ?sw!u=?cl!u)" using sw(1) cl(1) by (auto intro!: nth_equalityI)
    then show ?thesis using c decoded by blast
  qed
  show ?thesis using B done_labels unfolding s round_observation_def prod.case by blast
qed

theorem round_kernel_correct:
  assumes ls: "length ls=n" "\<And>u. u<n \<Longrightarrow> floor\<le>ls!u \<and> ls!u\<le>0"
    and size: "K+length merge_links<max_snat 64" "nbk<max_snat 64"
      "n<max_snat 64" "length edges<max_snat 64" "nat (2-low)<max_snat 64"
  shows "round_kernel (offsets down,merge_links) (orig,map nat off) (K,length merge_links,nbk)
     (physical_codes,n,length edges) floor_code (label_levels ls) \<le> SPECT (emb (round_observation ls)
        (lift_acost (round_budget K (length merge_links) nbk n (length edges))))"
proof -
  let ?cl="closure ls"
  note cl=closure_level_bounds[OF ls, simplified]
  note sw=sweep_label_bounds[OF cl, simplified]
  note close=close_copies_correct[OF ls size(1,2)]
  note sweep=physical_sweep_correct[OF cl size(3-5)]
  have threshold: "2\<le>floor_code" using merge_low_le_floor by linarith
  have finish: "finish_sweep n floor_code (biased (sweep ?cl)) (label_levels ?cl) \<le>
    SPECT (emb (round_observation ls) (lift_acost (row_loop_cost n finish_charge)))"
    apply (rule order.trans[OF finish_sweep_correct SPECT_emb_mono])
    using cl(1) sw(1) size threshold finish_round_observation[OF ls] by simp_all
  show ?thesis unfolding round_kernel_def prod.case
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF close])
    apply assumption
    subgoal premises eq for lv
      unfolding eq apply (rule gwp_bindT_I, rule gwp_use_spec[OF sweep])
      apply assumption
      subgoal premises raw for out
        unfolding raw apply (rule gwp_use_spec[OF finish])
        by (simp add: emb'_def round_budget_def lift_acost_propagate add_ac)
      done
    done
qed

lemmas round_kernel_llvm = llvm_costed_refinement[OF round_kernel_impl.refine[to_hnr, unfolded APP_def] round_kernel_correct]

abbreviation "round_rows \<equiv> (offsets down,merge_links)"
abbreviation "round_copies \<equiv> (orig,map nat off)"
abbreviation "round_dims \<equiv> (K,length merge_links,nbk)"
abbreviation "round_phys \<equiv> (physical_codes,n,length edges)"
abbreviation "round_cost \<equiv> round_budget K (length merge_links) nbk n (length edges)"
abbreviation "input_labels ls \<equiv> length ls=n \<and> (\<forall>u<n. floor\<le>ls!u \<and> ls!u\<le>0)"

definition merge_answer where
  "merge_answer expect = (\<lambda>(levels,ok). if ok then \<exists>ls. expect=Return ls \<and> levels=label_levels ls
    else expect=NegCycle)"

definition rounds_invariant where
  "rounds_invariant expect = (\<lambda>(r,levels,ok). if r=0 then merge_answer expect (levels,ok)
    else \<exists>ls. input_labels ls \<and> levels=label_levels ls \<and> rounds_from r ls=expect)"

lemma observed_step:
  assumes live: "0<r" and input: "input_labels ls" and obs: "round_observation ls (lv,bad,ch)"
  defines "out \<equiv> if bad then (0,lv,False) else if ch then (r-1,lv,False) else (0,lv,True)"
  shows "rounds_invariant (rounds_from r ls) out \<and> fst out<r"
proof -
  have ls: "length ls=n" "\<And>u. u<n \<Longrightarrow> floor\<le>ls!u \<and> ls!u\<le>0" using input by auto
  let ?cl="closure ls" and ?sw="sweep (closure ls)"
  note cl=closure_level_bounds[OF ls, simplified]
  note sw=sweep_label_bounds[OF cl, simplified]
  have bad: "bad=(\<exists>u<n. ?sw!u<floor)" and ok: "\<not>bad \<Longrightarrow> lv=label_levels ?sw \<and> ch=(?sw\<noteq>?cl)"
    using obs by (simp_all add: round_observation_def)
  have below: "(\<exists>u<n. ?cl!u<floor) \<Longrightarrow> bad" using sw(2) bad by (meson le_less_trans)
  have recur: "rounds_from r ls=(if bad then NegCycle else if ch then rounds_from (r-1) ?sw else Return ?sw)"
    using live bad ok below by (cases r) (auto simp: Let_def)
  have safe: "input_labels ?sw" if "\<not>bad"
  proof -
    have u: "floor\<le>?sw!v \<and> ?sw!v\<le>0" if v: "v<n" for v
      using sw(2)[OF v] cl(2)[OF v] bad that \<open>\<not>bad\<close> by (auto; linarith)
    show ?thesis using sw(1) u by simp
  qed
  show ?thesis unfolding recur out_def rounds_invariant_def merge_answer_def
    using ok safe live by (cases bad; cases ch; cases "r-1=0") auto
qed

theorem run_rounds_correct:
  assumes input: "input_labels ls"
    and size: "K+length merge_links<max_snat 64" "nbk<max_snat 64"
      "n<max_snat 64" "length edges<max_snat 64" "nat (2-low)<max_snat 64"
  shows "run_rounds round_rows round_copies round_dims round_phys floor_code fuel (label_levels ls)
    \<le> SPECT (emb (merge_answer (rounds_from fuel ls)) (lift_acost (rounds_budget fuel round_cost)))"
proof -
  let ?expect="rounds_from fuel ls"
  let ?I="rounds_invariant ?expect"
  let ?g="\<lambda>s::round_state. 0<fst s"
  let ?B="round_step_cost round_cost"
  let ?U="round_guard_cost + ?B + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"
  let ?E="\<lambda>s::round_state. fst s *m ?U"
  let ?start="(fuel,label_levels ls,False)"
  let ?step="rounds_step round_rows round_copies round_dims round_phys floor_code"
  have wf: "wfR2 ?U" unfolding round_budget_def close_budget_def physical_budget_def physical_charge_def
    finish_charge_def copy_seed_charge_def copy_project_charge_def dial_pass_budget_def seed_budget_def
    bucket_unit_def bucket_fixed_def pop_charge_def improve_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def by (simp add: wfR2_costmult)
  have W: "monadic_WHILEIT (\<lambda>_. True) rounds_guard ?step ?start \<le>
       SPECT (emb (\<lambda>s. ?I s \<and> \<not>?g s) (lift_acost (?E ?start+round_exit_cost)))"
  proof (rule NREST_Loops.while_rule[where B="\<lambda>_. ?B"])
    show "?I ?start" using input by (cases fuel) (auto simp: rounds_invariant_def merge_answer_def)
    show "wfR2 (?E s)" for s using wf by (rule wfR2_costmult)
    show "rounds_guard s \<le> SPECT [?g s \<mapsto> lift_acost round_guard_cost]" for s
      by (cases s) (simp add: rounds_guard_def SPECc2_def lift_acost_cost one_enat_def)
    fix s assume inv: "?I s" and g: "?g s"
    obtain r lv ok where s: "s=(r,lv,ok)" by (cases s)
    have r: "0<r" using g unfolding s by simp
    obtain xs where X: "input_labels xs" "lv=label_levels xs" "rounds_from r xs=?expect"
      using inv r by (auto simp: s rounds_invariant_def)
    have ls: "length xs=n" "\<And>u. u<n \<Longrightarrow> floor\<le>xs!u \<and> xs!u\<le>0" using X(1) by auto
    note run=round_kernel_correct[OF ls size, folded X(2)]
    have cost: "z *m ?U + ?U \<le> r *m ?U" if "z<r" for z
    proof -
      have "z *m ?U + ?U = Suc z *m ?U" by (simp add: costmult_Suc)
      also have "\<dots> \<le> r *m ?U" using that by (intro costmult_mono_nat) auto
      finally show ?thesis .
    qed
    show "?step s \<le> SPECT (emb (\<lambda>z. ?I z \<and> ?E z+?U\<le>?E s) (lift_acost ?B))"
      unfolding s rounds_step_def prod.case
      apply (rule gwp_specifies_I)
      apply (rule gwp_bindT_I, rule gwp_use_spec[OF run])
      apply assumption
      subgoal for z
      proof -
        obtain levels bad ch where z: "z=(levels,bad,ch)" by (cases z)
        assume "round_observation xs z"
        then have obs: "round_observation xs (levels,bad,ch)" unfolding z .
        note advance=observed_step[OF r X(1) obs, unfolded X(3)]
        let ?out="if bad then (0,levels,False) else if ch then (r-1,levels,False) else (0,levels,True)"
        have P: "?I ?out \<and> ?E ?out + ?U \<le> r *m ?U"
          by (rule conjI[OF advance[THEN conjunct1] cost[OF advance[THEN conjunct2]]])
        have fixed: "Abstract_Cost.cost ''if'' i \<le> Abstract_Cost.cost ''if'' (2::enat) + Abstract_Cost.cost ''sub'' 1" if "i\<le>2" for i::enat
          using that by (simp add: less_eq_acost_def the_acost_propagate Abstract_Cost.cost_def zero_acost_def)
        have C: "lift_acost round_cost + Abstract_Cost.cost ''if'' i \<le> lift_acost round_cost +
             (Abstract_Cost.cost ''if'' (2::enat) + Abstract_Cost.cost ''sub'' 1)" if "i\<le>2" for i
          by (rule acost_add_le_add[OF acost_le_refl fixed[OF that]])
        show ?thesis unfolding z prod.case SPECc2_def
          apply (refine_vcg \<open>-\<close>)
          using r P C[of 1] C[of 2]
          by (auto simp: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
      qed
      done
  qed
  show ?thesis unfolding run_rounds_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF W])
    subgoal for s
    proof -
      obtain r lv ok where s: "s=(r,lv,ok)" by (cases s)
      assume post: "?I s \<and> \<not>?g s"
      have ans: "merge_answer ?expect (lv,ok)" using post unfolding s by (auto simp: rounds_invariant_def)
      show ?thesis unfolding s prod.case
        apply (refine_vcg \<open>-\<close>)
        using ans by (simp add: emb'_def rounds_budget_def)
    qed
    done
qed

abbreviation "round_limit \<equiv> Suc (min bound (n-1))"
lemma merge_setup_correct:
  assumes n: "n<max_snat 64" and fit: "nat (2-low)<max_snat 64"
  shows "merge_setup n nbk bound \<le> SPECT (emb (\<lambda>p. p=(nat (-low),floor_code,round_limit)) (lift_acost setup_charge))"
proof -
  have f: "floor=-2*int n" by (simp add: floor_def)
  have low: "low\<le>0" "low\<le> -2*int n" using merge_low_le_floor f by linarith+
  have bounds: "1\<le>nbk" "nbk-1=nat (-low)" "n+n<max_snat 64" "n+n\<le>nat (-low)"
      "nat (-low)-(n+n)+2=floor_code" "floor_code<max_snat 64" using low f fit unfolding nbk_def by linarith+
  have cap: "Suc (min bound (n-1))<max_snat 64" using n by (cases n) (simp_all add: max_snat_def)
  show ?thesis unfolding merge_setup_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using bounds cap
    apply (simp_all add: emb'_def setup_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps min_def split: if_splits)
    by (sc_solve; simp add: sym_cost_simps)+
qed

definition merge_result where
  "merge_result res = (\<lambda>(lv,status::nat). case res of NegCycle \<Rightarrow> status=0
       | Return ls \<Rightarrow> status=1 \<and> lv=label_levels ls)"

theorem solve_merge_correct:
  assumes size: "K+length merge_links<max_snat 64" "nbk<max_snat 64" "n<max_snat 64"
    "length edges<max_snat 64" "nat (2-low)<max_snat 64"
  shows "solve_merge round_rows round_copies round_dims round_phys n nbk bound \<le> SPECT (emb (merge_result merge)
    (lift_acost (merge_budget K (length merge_links) nbk n (length edges) round_limit)))"
proof -
  note params=merge_setup_correct[OF size(3,5)]
  have zero: "input_labels (replicate n 0)" by (simp add: floor_def)
  have lv: "label_levels (replicate n 0)=replicate n (nat (-low))" by simp
  note init=fill_merge_correct[OF size(3), of "nat (-low)"]
  note run=run_rounds_correct[OF zero size, where fuel=round_limit, unfolded lv merge_def[symmetric]]
  show ?thesis unfolding solve_merge_def prod.case
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF params])
    subgoal premises S for p
      unfolding S prod.case mop_array_new_def mop_list_init_def
      apply (refine_vcg \<open>-\<close>)
      apply (rule gwp_use_spec[OF init])
      subgoal premises F for buf
        unfolding F apply (rule gwp_bindT_I, rule gwp_use_spec[OF run])
        subgoal for r
        proof -
          obtain levels ok where r: "r=(levels,ok)" by (cases r)
          assume "merge_answer merge r"
          then have out: "merge_result merge (levels,if ok then 1 else 0)"
            by (cases merge; cases ok) (auto simp: merge_answer_def merge_result_def r)
          show ?thesis unfolding r prod.case
            apply (refine_vcg \<open>-\<close>)
            using out by (simp_all add: emb'_def merge_budget_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
        qed
        done
      by (simp add: Autoref_Tagging.PROTECT_def)
    done
qed

lemmas solve_merge_llvm = llvm_costed_refinement[OF solve_merge_impl.refine[to_hnr, unfolded APP_def] solve_merge_correct]

end

lemma round_credits:
  "Sum_any (the_acost (round_budget k a b n h)) =
     48*b+92*k+95*a+25*n+18*h+42"
  unfolding round_budget_def close_budget_def physical_budget_def physical_charge_def finish_charge_def
    copy_seed_charge_def copy_project_charge_def dial_pass_budget_def seed_budget_def bucket_unit_def bucket_fixed_def
    pop_charge_def improve_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

lemma merge_call_credits:
  "Sum_any (the_acost (merge_budget k a b n h fuel + Abstract_Cost.cost ''store'' 1)) =
    fuel * (48*b+92*k+95*a+25*n+18*h+48) + 7*n + 23"
  unfolding merge_budget_def rounds_budget_def setup_charge_def round_budget_def close_budget_def physical_budget_def
    physical_charge_def finish_charge_def copy_seed_charge_def copy_project_charge_def dial_pass_budget_def seed_budget_def
    bucket_unit_def bucket_fixed_def pop_charge_def improve_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

lemma (in merge_graph) prepared_merge_work:
  "Sum_any (the_acost (merge_budget K (length merge_links) nbk n (length edges) round_limit + Abstract_Cost.cost ''store'' 1))
    \<le> round_limit * (48*(1+2*n+4*K)+92*K+95*(\<Sum>j\<leftarrow>[0..<m]. \<Sum>x\<leftarrow>cvs j. deg st x)
      +25*n+18*(\<Sum>x\<leftarrow>vs. deg st x)+48) + 7*n + 23"
  unfolding merge_call_credits
  using bucket_count copy_arc_count region_edge_count
  by (intro add_right_mono mult_left_mono; simp add: length_concat; arith)

definition [llvm_code]: "merge_prepared_into stp ap op fp k a nb ep n h cap out \<equiv> doM {
    r \<leftarrow> solve_merge_impl (stp,ap) (op,fp) (k,a,nb) (ep,n,h) n nb cap;
    ll_store r out
  }"

lemmas (in merge_graph) merge_prepared_into_correct =
  store_refined_result[OF solve_merge_llvm[
    where ai="(stp,ap)" and bie="(op,fp)" and bid="(k,a,nb)" and bic="(ep,n,h)" and bib=n and bia=nb
      for stp ap op fp k a nb ep n h], folded merge_prepared_into_def]

declare solve_merge_impl_def[llvm_inline] merge_setup_impl_def[llvm_inline] run_rounds_impl_def[llvm_inline]
  round_kernel_impl_def[llvm_inline] physical_sweep_impl_def[llvm_inline] finish_sweep_impl_def[llvm_inline]

end
