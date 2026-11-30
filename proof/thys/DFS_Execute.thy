section \<open>Array execution of sparse depth-first search\<close>
theory DFS_Execute
  imports DFS_Vertices
begin

lemma edge_number_trunc[sepref_fr_rules]:
  "(\<lambda>x. ll_trunc x TYPE(64 word), PR_CONST (SPECc1 ''trunc'' (\<lambda>k. key_edge k)))
     \<in> [\<lambda>k. key_edge k < max_snat 64]\<^sub>a index_key_assn\<^sup>k \<rightarrow> vid_assn"
proof -
  have down: "is_down' UCAST(128 \<rightarrow> 64)" by (simp add: is_down')
  show ?thesis unfolding SPECc1_def PR_CONST_def one_enat_def lift_acost_cost[symmetric]
    supply [simp] = in_br_conv unat_rel_def unat.rel_def snat_rel_def snat.rel_def
    apply sepref_to_hoare
    apply (subst llvm_prim_arith_setup.ll_trunc_simp[OF down])
    apply vcg
    apply (simp add: snat_invar_alt unat_ucast snat_eq_unat max_snat_def sep_algebra_simps)
    by (simp add: ENTAILS_def)
qed

definition edge_head where
  "edge_head es keys j = doN {
     k \<leftarrow> mop_array_nth keys j;
     ASSERT (key_edge k < max_snat 64);
     i \<leftarrow> SPECc1 ''trunc'' (\<lambda>k. key_edge k) k;
     (_,v,_) \<leftarrow> mop_array_nth es i;
     RETURN v
   }"

abbreviation "edge_head_cost \<equiv> mop_array_nth_cost + Abstract_Cost.cost ''trunc'' (1::nat) + mop_array_nth_cost"

lemma (in indexed_dfs) edge_number_in_range:
  assumes j: "j<length es"
  shows "key_edge (keys!j) < length es"
proof -
  have "keys!j \<in> set keys" using j by (intro nth_mem) (simp add: sparse_index_def raw_index_def)
  then obtain i where i: "i<length es" "keys!j = fst (es!i) * key_base + i"
    by (auto simp: sparse_index_def raw_index_def edge_index_key_def)
  show ?thesis using i index_size by (simp add: max_snat_def)
qed

lemma (in indexed_dfs) edge_head_correct:
  assumes j: "j<length es"
  shows "edge_head es keys j \<le> SPECT (emb (\<lambda>v. v=head_at j) (lift_acost edge_head_cost))"
  unfolding edge_head_def SPECc1_def mop_array_nth_def mop_list_get_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using j edge_number_in_range[OF j] index_size
  by (auto simp: split_def sparse_index_def raw_index_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)

sepref_def edge_head_impl is "uncurry2 edge_head"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a (array_assn index_key_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a index_vertex_assn"
  unfolding edge_head_def by sepref

type_synonym dfs_arrays = "nat \<times> dfs_frame list \<times> nat \<times> nat list \<times> nat \<times> nat list \<times> nat list"

definition buffer_prefix where
  "buffer_prefix cap xs k buf \<longleftrightarrow> length buf = cap \<and> k = length xs \<and> k \<le> cap \<and> take k buf = xs"

lemma prefix_write:
  assumes "buffer_prefix cap xs k buf" "k<cap"
  shows "buffer_prefix cap (xs@[x]) (Suc k) (buf[k:=x])"
  using assms by (auto simp: buffer_prefix_def take_Suc_conv_app_nth)

lemma prefix_top:
  assumes "buffer_prefix cap (xs@[x]) k buf"
  shows "0<k" "k-1<length buf" "buf!(k-1)=x"
proof -
  show "0<k" "k-1<length buf" using assms by (auto simp: buffer_prefix_def)
  have K: "k=Suc (length xs)" and eq: "take k buf=xs@[x]" using assms by (auto simp: buffer_prefix_def)
  show "buf!(k-1)=x" using arg_cong[OF eq, of "\<lambda>ys. ys!length xs"] by (simp add: K nth_append)
qed

lemma prefix_pop:
  assumes "buffer_prefix cap (xs@[x]) k buf"
  shows "buffer_prefix cap xs (k-1) buf"
proof -
  have K: "k=Suc (length xs)" and eq: "take k buf=xs@[x]" using assms by (auto simp: buffer_prefix_def)
  have "take (length xs) buf = xs" using arg_cong[OF eq, of "take (length xs)"] by (simp add: K)
  thus ?thesis using assms K by (auto simp: buffer_prefix_def)
qed

lemma prefix_replace:
  assumes "buffer_prefix cap (xs@[x]) k buf"
  shows "buffer_prefix cap (xs@[y]) k (buf[k-1:=y])"
  using prefix_write[OF prefix_pop[OF assms], of y] assms
  by (auto simp: buffer_prefix_def)

definition dfs_marks where
  "dfs_marks (dir::nat list) ns marks \<longleftrightarrow> length marks = length dir \<and> set ns \<subseteq> set dir \<and>
    (\<forall>v\<in>set dir. (marks!cut_at dir v \<noteq> 0) = (v\<in>set ns)) \<and>
    (\<forall>i<length ns. marks!cut_at dir (ns!i) = Suc i)"

lemma marks_empty: "dfs_marks dir [] (replicate (length dir) 0)"
  if "linorder_class.sorted dir"
  using directory_lookup[OF that] by (simp add: dfs_marks_def)

lemma marks_insert:
  assumes M: "dfs_marks dir ns marks" and ord: "linorder_class.sorted dir"
    and mem: "v\<in>set dir" "v\<notin>set ns"
  shows "dfs_marks dir (ns@[v]) (marks[cut_at dir v := Suc (length ns)])"
proof -
  have inject: "(cut_at dir u = cut_at dir v) = (u=v)" if "u\<in>set dir" for u
    using directory_lookup[OF ord that] directory_lookup[OF ord mem(1)] by metis
  have pos: "cut_at dir v<length marks" using directory_lookup[OF ord mem(1)] M
    by (simp add: dfs_marks_def)
  have old: "cut_at dir (ns!i) \<noteq> cut_at dir v" if "i<length ns" for i
    using nth_mem[OF that] M mem inject[of "ns!i"] by (auto simp: dfs_marks_def)
  show ?thesis using M mem pos by (auto simp: dfs_marks_def nth_list_update nth_append
      inject old less_Suc_eq; metis inject)
qed

definition dfs_rep where
  "dfs_rep dir = (\<lambda>(stk,ns,fs) (sp,frames,d,names,f,finish,marks).
     buffer_prefix (length dir) (rev stk) sp frames \<and>
     buffer_prefix (length dir) ns d names \<and> buffer_prefix (length dir) fs f finish \<and>
     dfs_marks dir ns marks)"

definition dfs_push where
  "dfs_push keys m v slot = (\<lambda>(sp,frames,d,names,f,finish,marks). doN {
      (a,b) \<leftarrow> sparse_row keys m v;
      frames \<leftarrow> mop_array_upd frames sp (v,a,b);
      names \<leftarrow> mop_array_upd names d v;
      ASSERT (d+1 < max_snat 64);
      d' \<leftarrow> SPECc2 ''add'' (+) d 1;
      marks \<leftarrow> mop_array_upd marks slot d';
      ASSERT (sp+1 < max_snat 64);
      sp' \<leftarrow> SPECc2 ''add'' (+) sp 1;
      RETURN (sp',frames,d',names,f,finish,marks)
    })"

definition dfs_push_cost where
  "dfs_push_cost m = sparse_row_cost m + mop_array_upd_cost + mop_array_upd_cost + mop_array_upd_cost + Abstract_Cost.cost ''add'' 2"

definition dfs_step_arrays where
  "dfs_step_arrays es keys m dir cap = (\<lambda>(sp,frames,d,names,f,finish,marks). doN {
     ASSERT (0 < sp);
     t \<leftarrow> SPECc2 ''sub'' (-) sp 1;
     (v,a,b) \<leftarrow> mop_array_nth frames t;
     more \<leftarrow> SPECc2 ''icmp_slt'' (<) a b;
     MIf more (doN {
       w \<leftarrow> edge_head es keys a;
       ASSERT (a+1 < max_snat 64);
       next \<leftarrow> SPECc2 ''add'' (+) a 1;
       frames \<leftarrow> mop_array_upd frames t (v,next,b);
       slot \<leftarrow> index_bound dir cap w;
       mark \<leftarrow> mop_array_nth marks slot;
       fresh \<leftarrow> SPECc2 ''icmp_eq'' (=) mark 0;
       MIf fresh (dfs_push keys m w slot (sp,frames,d,names,f,finish,marks))
           (RETURN (sp,frames,d,names,f,finish,marks))
     }) (doN {
       finish \<leftarrow> mop_array_upd finish f v;
       ASSERT (f+1 < max_snat 64);
       f' \<leftarrow> SPECc2 ''add'' (+) f 1;
       RETURN (t,frames,d,names,f',finish,marks)
     })
   })"

abbreviation "dfs_frame_assn \<equiv> index_vertex_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
abbreviation "dfs_arrays_assn \<equiv> vid_assn \<times>\<^sub>a array_assn dfs_frame_assn \<times>\<^sub>a vid_assn
    \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a array_assn vid_assn"

sepref_register sparse_row edge_head dfs_push
sepref_def dfs_push_impl is "uncurry4 dfs_push"
  :: "(array_assn index_key_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a dfs_arrays_assn\<^sup>d \<rightarrow>\<^sub>a dfs_arrays_assn"
  unfolding dfs_push_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

sepref_def dfs_step_impl is "uncurry5 dfs_step_arrays"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a (array_assn index_key_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
     *\<^sub>a (array_assn index_vertex_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a dfs_arrays_assn\<^sup>d \<rightarrow>\<^sub>a dfs_arrays_assn"
  unfolding dfs_step_arrays_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

abbreviation "zero_frame \<equiv> (unat_const TYPE(64) 0,snat_const TYPE(64) 0,snat_const TYPE(64) 0)"
lemma frame_init[sepref_gen_algo_rules]:
  "GEN_ALGO zero_frame (is_init dfs_frame_assn)"
  by (simp add: GEN_ALGO_def is_init_def unat_rel_def unat.rel_def snat_rel_def snat.rel_def snat_invar_0 in_br_conv)

definition dfs_guard where
  "dfs_guard = (\<lambda>(sp,frames,d,names,f,finish,marks). SPECc2 ''icmp_slt'' (<) 0 sp)"

definition dfs_traverse where
  "dfs_traverse es keys m dir cap src = doN {
     frames \<leftarrow> mop_array_new dfs_frame_assn zero_frame cap;
     names \<leftarrow> mop_array_new index_vertex_assn (unat_const TYPE(64) 0) cap;
     finish \<leftarrow> mop_array_new index_vertex_assn (unat_const TYPE(64) 0) cap;
     marks \<leftarrow> mop_array_new vid_assn 0 cap;
     slot \<leftarrow> index_bound dir cap src;
     start \<leftarrow> dfs_push keys m src slot (0,frames,0,names,0,finish,marks);
     (_,_,d,names,_,finish,marks) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) dfs_guard (dfs_step_arrays es keys m dir cap) start;
     RETURN (d,names,finish,marks)
   }"

sepref_register dfs_step_arrays
sepref_def dfs_traverse_impl is "uncurry5 dfs_traverse"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a (array_assn index_key_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
     *\<^sub>a (array_assn index_vertex_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k
     \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a array_assn vid_assn"
  unfolding dfs_traverse_def dfs_guard_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

declare edge_head_impl_def[llvm_inline] dfs_push_impl_def[llvm_inline]
  dfs_step_impl_def[llvm_inline] dfs_traverse_impl_def[llvm_inline] vertex_slot_impl_def[llvm_inline]

definition dfs_view :: "dfs_arrays \<Rightarrow> frame_state" where
  "dfs_view = (\<lambda>(sp,frames,d,names,f,finish,marks). (rev (take sp frames),take d names,take f finish))"
lemma dfs_view_rep:
  assumes "dfs_rep dir state s"
  shows "dfs_view s = state" "fst s=length (fst state)"
proof -
  obtain stk ns fs where state: "state=(stk,ns,fs)" by (cases state)
  obtain sp frames d names f finish marks where s: "s=(sp,frames,d,names,f,finish,marks)" by (cases s)
  show "dfs_view s=state" "fst s=length (fst state)" using assms
    by (auto simp: dfs_view_def dfs_rep_def buffer_prefix_def state s)
qed

locale dfs_workspace = indexed_dfs +
  assumes workspace_size: "Suc (length es)<max_snat 64" and vertex_size: "n\<le>key_base"
begin

abbreviation "directory \<equiv> vertex_directory es source"
abbreviation "capacity \<equiv> Suc (length es)"
abbreviation "slot_of v \<equiv> cut_at directory v"

lemma push_correct:
  assumes R: "dfs_rep directory (stk,ns,fs) s"
    and space: "length stk<capacity" "length ns<capacity"
    and v: "v<n" "v\<in>set directory" "v\<notin>set ns"
  shows "dfs_push keys (length es) v (slot_of v) s \<le> SPECT (emb
    (dfs_rep directory ((v,first_pos v,end_pos v)#stk,ns@[v],fs)) (lift_acost (dfs_push_cost (length es))))"
proof -
  obtain sp frames d names f finish marks where s: "s=(sp,frames,d,names,f,finish,marks)" by (cases s)
  have reps: "buffer_prefix capacity (rev stk) sp frames" "buffer_prefix capacity ns d names"
    "buffer_prefix capacity fs f finish" "dfs_marks directory ns marks" using R by (simp_all add: s dfs_rep_def)
  have sp: "sp < length frames" "sp+1<max_snat 64" and d: "d < length names" "d+1<max_snat 64"
    using reps space workspace_size by (auto simp: buffer_prefix_def)
  have slot: "slot_of v<length marks" using directory_lookup[OF _ v(2)] reps(4) by (simp add: dfs_marks_def)
  have D: "d=length ns" using reps(2) by (simp add: buffer_prefix_def)
  have SF: "buffer_prefix capacity (rev stk@[(v,first_pos v,end_pos v)]) (Suc sp)
      (frames[sp:=(v,first_pos v,end_pos v)])"
    by (rule prefix_write[OF reps(1)]) (use reps(1) space in \<open>simp add: buffer_prefix_def\<close>)
  have N: "buffer_prefix capacity (ns@[v]) (Suc d) (names[d:=v])"
    by (rule prefix_write[OF reps(2)]) (simp add: D space)
  have M: "dfs_marks directory (ns@[v]) (marks[slot_of v:=Suc d])"
    unfolding D by (rule marks_insert[OF reps(4) _ v(2,3)]) simp
  have after: "dfs_rep directory ((v,first_pos v,end_pos v)#stk,ns@[v],fs)
      (Suc sp,frames[sp:=(v,first_pos v,end_pos v)],Suc d,names[d:=v],f,finish,marks[slot_of v:=Suc d])"
    using SF N M reps(3) by (simp add: dfs_rep_def)
  have bound: "v<key_base" using v vertex_size by simp
  show ?thesis unfolding s dfs_push_def prod.case
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF open_row_correct[OF bound]])
    subgoal premises row for ab
      unfolding row prod.case mop_array_upd_def mop_list_set_def SPECc2_def
      apply (refine_vcg \<open>-\<close>)
      using sp d slot after by (simp_all add: dfs_push_cost_def emb'_def norm_cost sym_cost_simps)
    done
qed

abbreviation "step_fixed \<equiv> Abstract_Cost.cost ''sub'' (1::nat) + mop_array_nth_cost +
    Abstract_Cost.cost ''icmp_slt'' 1 + Abstract_Cost.cost ''if'' 1 + edge_head_cost +
    Abstract_Cost.cost ''add'' 1 + mop_array_upd_cost + mop_array_nth_cost +
    Abstract_Cost.cost ''icmp_eq'' 1 + Abstract_Cost.cost ''if'' 1"
abbreviation "step_budget \<equiv> (step_fixed + index_bound_cost capacity) + dfs_push_cost (length es)"

lemma step_correct:
  assumes I: "cursors.well_stacked (fr#stk,ns,fs)" and R: "dfs_rep directory (fr#stk,ns,fs) s"
  shows "dfs_step_arrays es keys (length es) directory capacity s \<le> SPECT (emb
    (dfs_rep directory (cursors.frames_step (fr#stk,ns,fs))) (lift_acost step_budget))"
proof -
  obtain v a b where fr: "fr=(v,a,b)" by (cases fr)
  obtain sp frames d names f finish marks where s: "s=(sp,frames,d,names,f,finish,marks)" by (cases s)
  have st: "buffer_prefix capacity (rev stk@[(v,a,b)]) sp frames" and names: "buffer_prefix capacity ns d names"
    and finish: "buffer_prefix capacity fs f finish" and marks: "dfs_marks directory ns marks"
    using R by (simp_all add: fr s dfs_rep_def)
  note top = prefix_top[OF st]
  note safe = cursors.stacked_step[OF I]
  let ?t = "sp-1"
  have bounds: "a\<le>b" "b\<le>length es" using I by (simp_all add: fr cursors.well_stacked_def)
  show ?thesis
  proof (cases "a<b")
    case False
    have transition: "cursors.frames_step (fr#stk,ns,fs) = (stk,ns,fs@[v])" using False by (simp add: fr)
    have room: "length fs<capacity" using dfs_storage_bound[OF safe[unfolded transition]] by simp
    have f: "f<length finish" "f+1<max_snat 64" using room finish workspace_size by (auto simp: buffer_prefix_def)
    have F: "f<capacity" using room finish by (simp add: buffer_prefix_def)
    have post: "dfs_rep directory (stk,ns,fs@[v]) (?t,frames,d,names,f+1,finish[f:=v],marks)"
      using prefix_pop[OF st] prefix_write[OF finish F, of v] names marks
      by (simp add: dfs_rep_def)
    show ?thesis unfolding s transition dfs_step_arrays_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def
        mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using top False f post
      apply (simp_all add: emb'_def split_def)
      apply (simp only: lift_acost_propagate lift_acost_cost)
      apply (rule acost_le_add_right, rule acost_le_add_right)
      by (sc_solve; simp add: sym_cost_simps)
  next
    case True
    let ?w = "head_at a" and ?slot = "slot_of (head_at a)"
    let ?advanced = "(v,Suc a,b)#stk"
    let ?out = "(sp,frames[?t:=(v,Suc a,b)],d,names,f,finish,marks)"
    let ?P = "dfs_rep directory (cursors.frames_step (fr#stk,ns,fs))"
    have live: "reachable es source ?w" "?w<n"
    proof -
      have event: "concat (map cursors.frame_events (fr#stk)) =
        Discover ?w # cursors.frame_events (v,Suc a,b) @ concat (map cursors.frame_events stk)"
        unfolding list.map concat.simps fr cursors.event_advance[OF True] by simp
      have inv: "dfs_inv (Discover ?w # cursors.frame_events (v,Suc a,b) @ concat (map cursors.frame_events stk),rev ns,rev fs)"
        using I unfolding cursors.well_stacked_def cursors.frame_decode.simps event by blast
      show "reachable es source ?w" "?w<n" using inv by (auto simp: dfs_inv_def)
    qed
    have mem: "?w\<in>set directory" by (rule directory_contains[OF live(1)])
    have ix: "a<length es" "a+1<max_snat 64" using True bounds index_size by simp_all
    have lookup: "index_bound directory capacity ?w \<le> SPECT (emb (\<lambda>i. i=?slot) (lift_acost (index_bound_cost capacity)))"
      by (rule index_bound_correct[OF _ workspace_size]) simp_all
    have slot: "?slot<length marks" using directory_slot[OF live(1)] marks by (auto simp: dfs_marks_def)
    have old: "(marks!?slot=0) = (?w\<notin>set ns)" using mem marks by (auto simp: dfs_marks_def)
    have advanced: "dfs_rep directory (?advanced,ns,fs) ?out"
      using prefix_replace[OF st, of "(v,Suc a,b)"] names finish marks by (simp add: dfs_rep_def)
    have seen: "?P ?out" if "marks!?slot\<noteq>0"
      using advanced that old True by (simp add: fr Let_def)
    have push: "dfs_push keys (length es) ?w ?slot ?out \<le> SPECT (emb ?P (lift_acost (dfs_push_cost (length es))))"
      if "marks!?slot=0"
    proof -
      have fresh: "?w\<notin>set ns" using old that by simp
      have transition: "cursors.frames_step (fr#stk,ns,fs) =
          ((?w,first_pos ?w,end_pos ?w)#?advanced,ns@[?w],fs)" using fresh True by (simp add: fr Let_def)
      have space: "length ?advanced<capacity" "length ns<capacity" using dfs_storage_bound[OF safe[unfolded transition]] by simp_all
      show ?thesis unfolding transition by (rule push_correct[OF advanced space live(2) mem fresh])
    qed
    show ?thesis unfolding s dfs_step_arrays_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def
        mop_array_upd_def mop_list_set_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply (all \<open>(solves \<open>use top True ix in simp\<close>)?\<close>)
      apply (simp_all only: split_def top prod.case fst_conv snd_conv)
      apply (all \<open>(solves \<open>use top True ix in simp\<close>)?\<close>)
      apply (clarify)
      apply (rule gwp_use_spec[OF edge_head_correct[OF ix(1)]])
      subgoal premises w for w
        unfolding w
        apply (refine_vcg \<open>-\<close>)
        apply (all \<open>(solves \<open>use top ix in simp\<close>)?\<close>)
        apply (rule gwp_use_spec[OF lookup])
        subgoal premises pos for pos
          unfolding pos
          apply (refine_vcg \<open>-\<close>)
          apply (all \<open>(solves \<open>use slot in simp\<close>)?\<close>)
          subgoal premises zero
            apply (simp only: Suc_eq_plus1[symmetric])
            apply (rule gwp_use_spec[OF push])
            using zero by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
          subgoal premises nz
            apply (simp only: Suc_eq_plus1[symmetric])
            apply (rule emb_leI, rule seen)
            subgoal using nz by simp
            apply (simp only: lift_acost_propagate lift_acost_cost)
            apply (rule acost_le_add_right)
            by (simp add: sym_cost_simps)
          done
        done
      done
  qed
qed

text \<open>The loop potential recovers its iteration number from the event-count
  identity. The executable tests only the physical stack depth.\<close>
definition consumed_events where
  "consumed_events s = (case cursors.frame_decode (dfs_view s) of
      (pending,seen,ord) \<Rightarrow> event_count seen - length pending)"

lemma consumed_at:
  assumes R: "dfs_rep directory (cursors.frames_at i) s" and i: "i\<le>dfs_iterations"
  shows "consumed_events s=i"
proof -
  obtain qs ns fs where state: "dfs_at i=(qs,ns,fs)" by (cases "dfs_at i")
  have sim: "cursors.frame_decode (dfs_view s) = (qs,ns,fs)"
    using cursors.frames_simulation[of i] dfs_view_rep(1)[OF R] state by simp
  show ?thesis by (simp add: consumed_events_def sim conjunct1[OF dfs_account[OF i state], symmetric])
qed

abbreviation "dfs_iter_charge \<equiv> index_cmp_charge + step_budget + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"
abbreviation "dfs_exit_charge \<equiv> index_cmp_charge + Abstract_Cost.cost ''if'' (1::nat) + Abstract_Cost.cost ''call'' 1"
abbreviation "dfs_loop_cost \<equiv> dfs_iterations *m dfs_iter_charge + dfs_exit_charge"

lemma loop_correct:
  assumes start: "dfs_rep directory cursors.frames_start initial"
  shows "monadic_WHILEIT (\<lambda>_. True) dfs_guard (dfs_step_arrays es keys (length es) directory capacity) initial
    \<le> SPECT (emb (dfs_rep directory (cursors.frames_at dfs_iterations)) (lift_acost dfs_loop_cost))"
proof -
  let ?I = "\<lambda>s. \<exists>i\<le>dfs_iterations. dfs_rep directory (cursors.frames_at i) s"
  let ?g = "\<lambda>s::dfs_arrays. 0 < fst s"
  let ?E = "\<lambda>s. (dfs_iterations-consumed_events s) *m dfs_iter_charge"
  have W: "monadic_WHILEIT (\<lambda>_. True) dfs_guard (dfs_step_arrays es keys (length es) directory capacity) initial
    \<le> SPECT (emb (\<lambda>s. ?I s \<and> \<not>?g s) (lift_acost (?E initial + dfs_exit_charge)))"
  proof (rule NREST_Loops.while_rule[where B="\<lambda>_. step_budget"])
    show "?I initial" using start by (intro exI[of _ 0]) simp
    show "wfR2 (?E s)" for s by (simp add: wfR2_costmult dfs_push_cost_def sparse_row_cost_def index_bound_cost_def index_body_charge_def)
    show "dfs_guard s \<le> SPECT [?g s \<mapsto> lift_acost index_cmp_charge]" for s::dfs_arrays
      by (cases s) (simp add: dfs_guard_def SPECc2_def lift_acost_cost one_enat_def)
    fix s assume I: "?I s" and go: "?g s"
    obtain i where i: "i\<le>dfs_iterations" and R: "dfs_rep directory (cursors.frames_at i) s" using I by blast
    obtain stk ns fs where view: "cursors.frames_at i=(stk,ns,fs)" by (cases "cursors.frames_at i")
    have ne: "stk\<noteq>[]" using dfs_view_rep(2)[OF R] view go by auto
    then obtain v rest where stk: "stk=v#rest" by (cases stk) auto
    have events: "fst (dfs_at i)\<noteq>[]" by (simp only: conjunct2[OF cursors.frames_simulation[of i], symmetric] cursors.frame_empty view fst_conv ne not_False_eq_True)
    have live: "i<dfs_iterations" using events i dfs_stops_at_count(2) by (cases "i=dfs_iterations") auto
    have well: "cursors.well_stacked (v#rest,ns,fs)" using cursors.frames_simulation[of i] by (simp add: view stk)
    note body = step_correct[OF well R[unfolded view stk]]
    have suc: "cursors.frames_at (Suc i) = cursors.frames_step (v#rest,ns,fs)" by (simp add: view stk)
    have spent: "consumed_events s=i" by (rule consumed_at[OF R i])
    show "dfs_step_arrays es keys (length es) directory capacity s \<le> SPECT (emb
      (\<lambda>s'. ?I s' \<and> ?E s' + dfs_iter_charge \<le> ?E s) (lift_acost step_budget))"
    proof (rule order.trans[OF body[folded suc] SPECT_emb_mono], rule conjI)
      fix r assume res: "dfs_rep directory (cursors.frames_at (Suc i)) r"
      show "?I r" using res live by (intro exI[of _ "Suc i"]) simp
      have spent': "consumed_events r=Suc i" by (rule consumed_at[OF res]) (use live in simp)
      show "?E r + dfs_iter_charge \<le> ?E s" unfolding spent spent' costmult_Suc using live by (simp add: acost_le_refl)
    qed
  qed
  have zero: "consumed_events initial=0" by (rule consumed_at[where i=0]) (use start in simp_all)
  show ?thesis
  proof (rule order.trans[OF W[unfolded zero Nat.diff_0] SPECT_emb_mono])
    fix r assume fin: "?I r \<and> \<not>?g r"
    then obtain i where i: "i\<le>dfs_iterations" and R: "dfs_rep directory (cursors.frames_at i) r" by blast
    have stopped: "\<not>0 < fst r" using fin by simp
    have empty: "fst (cursors.frames_at i)=[]" using dfs_view_rep(2)[OF R] stopped by auto
    have stop: "fst (dfs_at i)=[]" by (simp only: conjunct2[OF cursors.frames_simulation[of i], symmetric] cursors.frame_empty empty)
    have "dfs_iterations\<le>i" unfolding dfs_iterations_def by (rule Least_le, rule stop)
    with i R show "dfs_rep directory (cursors.frames_at dfs_iterations) r" by simp
  qed
qed

abbreviation "traversal_cost \<equiv> cost'_narray_new capacity + cost'_narray_new capacity +
    cost'_narray_new capacity + cost'_narray_new capacity + index_bound_cost capacity +
    dfs_push_cost (length es) + dfs_loop_cost"

definition traversal_result where
  "traversal_result seen ord = (\<lambda>(d,names,finish,marks).
     buffer_prefix capacity (rev seen) d names \<and> buffer_prefix capacity (rev ord) d finish \<and>
     dfs_marks directory (rev seen) marks)"

theorem traverse_correct:
  assumes run: "dfs=Some ([],seen,ord)"
  shows "dfs_traverse es keys (length es) directory capacity source \<le> SPECT (emb
    (traversal_result seen ord) (lift_acost traversal_cost))"
proof -
  let ?empty = "(0,replicate capacity (0,0,0),0,replicate capacity 0,0,replicate capacity 0,replicate capacity 0)"
  have base: "dfs_rep directory ([],[],[]) ?empty"
    using marks_empty[of directory] by (simp add: dfs_rep_def buffer_prefix_def)
  have start: "dfs_push keys (length es) source (slot_of source) ?empty \<le>
    SPECT (emb (dfs_rep directory cursors.frames_start) (lift_acost (dfs_push_cost (length es))))"
    using push_correct[OF base, where v=source] valid by (simp add: cursors.frames_start_def)
  have lookup: "index_bound directory capacity source \<le> SPECT (emb
    (\<lambda>p. p=slot_of source) (lift_acost (index_bound_cost capacity)))"
    by (rule index_bound_correct[OF _ workspace_size]) simp_all
  have len: "length ord=length seen" using dfs_storage_bound(1)[OF
      conjunct1[OF cursors.frames_simulation[of dfs_iterations], unfolded cursors.frames_at_end[OF run]]] by simp
  have result: "traversal_result seen ord (d,names,finish,marks)"
    if "dfs_rep directory (cursors.frames_at dfs_iterations) (sp,frames,d,names,f,finish,marks)"
    for sp frames d names f finish marks
  proof -
    have f: "f=d" using that len by (simp add: cursors.frames_at_end[OF run] dfs_rep_def buffer_prefix_def)
    show ?thesis using that by (simp add: f cursors.frames_at_end[OF run] dfs_rep_def traversal_result_def)
  qed
  show ?thesis unfolding dfs_traverse_def mop_array_new_def mop_list_init_def unat_const_def snat_const_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF lookup])
    subgoal premises eq for slot
      unfolding eq
      apply (rule gwp_bindT_I, rule gwp_use_spec[OF start])
      subgoal premises begun for st
        apply (rule gwp_bindT_I, rule gwp_use_spec[OF loop_correct[OF begun]])
        subgoal for r
        proof -
          obtain sp frames d names f finish marks where r: "r=(sp,frames,d,names,f,finish,marks)" by (cases r)
          assume "dfs_rep directory (cursors.frames_at dfs_iterations) r"
          hence ok: "traversal_result seen ord (d,names,finish,marks)" using result by (simp add: r)
          show ?thesis unfolding r prod.case
            apply (refine_vcg \<open>-\<close>)
            apply (rule emb_leI, rule ok)
            by (simp only: lift_acost_propagate lift_acost_cost add_0_left add_0_right one_enat_def[symmetric] add_ac acost_le_refl)
        qed
        done
      done
    by simp_all
qed

lemmas traversal_llvm = llvm_costed_refinement[OF dfs_traverse_impl.refine[to_hnr, unfolded APP_def] traverse_correct]

lemma traversal_credit_total:
  defines "h \<equiv> bit_length capacity" and "g \<equiv> bit_length (length es)"
  shows "Sum_any (the_acost (traversal_cost + Abstract_Cost.cost ''store'' 1)) =
      4 * capacity + 45 + 11 * h + 22 * g + dfs_iterations * (41 + 11 * h + 22 * g)"
  unfolding dfs_push_cost_def sparse_row_cost_def index_bound_cost_def index_body_charge_def h_def g_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

theorem traversal_input_credits:
  shows "Sum_any (the_acost (traversal_cost + Abstract_Cost.cost ''store'' 1)) \<le>
    4 * capacity + 45 + 11 * bit_length capacity + 22 * bit_length (length es) +
    (2 * length es + 1) * (41 + 11 * bit_length capacity + 22 * bit_length (length es))"
proof -
  obtain seen ord where run: "dfs=Some ([],seen,ord)" by (rule dfs_final)
  show ?thesis unfolding traversal_credit_total by (intro add_left_mono mult_le_mono1 dfs_input_work(1)[OF run])
qed

end

definition [llvm_code]: "dfs_into ep keys m dir cap src out \<equiv> doM {
    r \<leftarrow> dfs_traverse_impl ep keys m dir cap src;
    ll_store r out
  }"

lemmas (in dfs_workspace) traversal_into_correct = store_refined_result[OF traversal_llvm, folded dfs_into_def]

end
