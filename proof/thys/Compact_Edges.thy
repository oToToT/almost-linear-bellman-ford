section \<open>In-place construction of minimum-weight compact edge rows\<close>
theory Compact_Edges
  imports DFS_Prepare "Mikan_Math.Coalesce_Row"
begin

definition compact_row_rep where
  "compact_row_rep cap d prev u xs = (\<lambda>(q,buf,slots).
     buffer_prefix cap (prev @ map (Pair u) (coalesced xs)) q buf \<and>
     last_slots (length prev) xs slots \<and> length slots=d)"

definition compact_insert where
  "compact_insert base u v w = (\<lambda>(q,buf,slots). doN {
     t \<leftarrow> mop_array_nth slots v;
     fresh \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) t base;
     MIf fresh (doN {
       buf \<leftarrow> mop_array_upd buf q (u,v,w);
       ASSERT (q+1 < max_snat 64);
       next \<leftarrow> SPECc2 ''add'' (+) q 1;
       slots \<leftarrow> mop_array_upd slots v next;
       RETURN (next,buf,slots)
     }) (doN {
       ASSERT (0 < t);
       p \<leftarrow> SPECc2 ''sub'' (-) t 1;
       (_,_,old) \<leftarrow> mop_array_nth buf p;
       smaller \<leftarrow> SPECc2 ''icmp_slt'' (<) w old;
       z \<leftarrow> MIf smaller (RETURN w) (RETURN old);
       buf \<leftarrow> mop_array_upd buf p (u,v,z);
       RETURN (q,buf,slots)
     })
   })"

abbreviation "compact_state_assn \<equiv> vid_assn \<times>\<^sub>a array_assn probe_arc_assn \<times>\<^sub>a array_assn vid_assn"

sepref_def compact_insert_impl is "uncurry4 compact_insert"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a probe_key_assn\<^sup>k *\<^sub>a compact_state_assn\<^sup>d \<rightarrow>\<^sub>a compact_state_assn"
  unfolding compact_insert_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

definition insert_charge where
  "insert_charge = mop_array_nth_cost + mop_array_nth_cost + mop_array_upd_cost + mop_array_upd_cost +
     Abstract_Cost.cost ''icmp_sle'' (1::nat) + Abstract_Cost.cost ''icmp_slt'' 1 +
     Abstract_Cost.cost ''if'' 2 + Abstract_Cost.cost ''sub'' 1 + Abstract_Cost.cost ''add'' 1"

lemma compact_insert_correct:
  assumes R: "compact_row_rep cap d prev u xs s" and V: "v<d"
    and space: "length prev + length (coalesced xs) < cap" "cap < max_snat 64"
  shows "compact_insert (length prev) u v w s \<le> SPECT (emb
     (compact_row_rep cap d prev u (xs@[(v,w)])) (lift_acost insert_charge))"
proof -
  obtain q buf slots where S: "s=(q,buf,slots)" by (cases s)
  let ?cs = "coalesced xs"
  let ?ys = "prev @ map (Pair u) ?cs"
  have B: "buffer_prefix cap ?ys q buf" and T: "last_slots (length prev) xs slots"
    and D: "length slots=d" using R by (simp_all add: compact_row_rep_def S)
  have Q: "q=length prev+length ?cs" and L: "length buf=cap" and P: "take q buf=?ys"
    using B unfolding buffer_prefix_def by auto
  have v: "v<length slots" using V D by simp
  have new: "compact_row_rep cap d prev u (xs@[(v,w)])
     (Suc q,buf[q:=(u,v,w)],slots[v:=Suc q])" if t: "slots!v \<le> length prev"
  proof -
    have fresh: "v\<notin>set (row_targets xs)" using t T v unfolding last_slots_def by auto
    have A: "buffer_prefix cap (?ys@[(u,v,w)]) (Suc q) (buf[q:=(u,v,w)])"
      using prefix_write[OF B, of "(u,v,w)"] space Q by simp
    show ?thesis using A last_slots_new[OF T v t, of w] D
      by (simp add: compact_row_rep_def coalesced_new[OF fresh] Q)
  qed
  have existing: "slots!v-1 < length buf \<and>
    compact_row_rep cap d prev u (xs@[(v,w)])
      (q,buf[slots!v-1:=(u,v,min (snd (snd (buf!(slots!v-1)))) w)],slots)"
    if t: "length prev < slots!v"
  proof -
    let ?p = "slots!v-1"
    let ?j = "?p-length prev"
    note J = last_slots_lookup[OF T v t]
    have in_q: "?p<q" using J(1) Q t by arith
    have eq: "buf!?p=?ys!?p" using arg_cong[OF P, of "\<lambda>ls. ls!?p"] in_q by simp
    have lower: "\<not> ?p<length prev" using t by arith
    have weight: "snd (snd (buf!?p))=snd (?cs!?j)" using eq J(1) lower by (simp add: nth_append)
    have updated: "take q (buf[?p:=(u,v,min (snd (snd (buf!?p))) w)]) =
        prev @ map (Pair u) (coalesced (xs@[(v,w)]))"
      unfolding take_update_swap P coalesced_existing[OF J(1,2)] weight
      using lower by (simp add: list_update_append map_update)
    show ?thesis using updated B in_q last_slots_existing[OF T v t, of w] D J(1,2)
      by (auto simp: compact_row_rep_def buffer_prefix_def coalesced_existing)
  qed
  show ?thesis unfolding S compact_insert_def prod.case SPECc2_def
      mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (all \<open>(solves \<open>use v Q L space in simp\<close>)?\<close>)
    apply (simp_all only: split_def prod.case fst_conv snd_conv)
    subgoal premises h
      apply (rule emb_leI)
      subgoal using new[OF h(2)] by simp
      unfolding insert_charge_def by (simp only: lift_acost_propagate lift_acost_cost; sc_solve; simp add: sym_cost_simps)
    subgoal premises h for a b c
      apply (rule emb_leI)
      subgoal using conjunct2[OF existing[OF not_le_imp_less[OF h(2)]]] h(5,6) by simp
      unfolding insert_charge_def by (simp only: lift_acost_propagate lift_acost_cost; sc_solve; simp add: sym_cost_simps)
    subgoal premises h for a b c
      apply (rule emb_leI)
      subgoal using conjunct2[OF existing[OF not_le_imp_less[OF h(2)]]] h(5,6) by simp
      unfolding insert_charge_def by (simp only: lift_acost_propagate lift_acost_cost; sc_solve; simp add: sym_cost_simps)
    subgoal premises h by (rule conjunct1[OF existing[OF not_le_imp_less[OF h(2)]]])
    done
qed

lemma (in indexed_dfs) indexed_weighted_row:
  "map (\<lambda>j. snd (es!key_edge (keys!j))) [first_pos v..<end_pos v] = input_row v"
proof -
  note bounds = sparse_row_interval[OF refl index_size, of v]
  have len: "length keys=length es" by (simp add: sparse_index_def raw_index_def)
  have room: "length es<key_base" using index_size by (simp add: max_snat_def)
  have slice: "map ((!) keys) [first_pos v..<end_pos v] =
    take (end_pos v-first_pos v) (drop (first_pos v) keys)"
    using bounds(1,2) len by (intro nth_equalityI) auto
  have indices: "map (\<lambda>j. key_edge (keys!j)) [first_pos v..<end_pos v] =
      filter (\<lambda>i. fst (es!i)=v) [0..<length es]"
    using arg_cong[OF slice[unfolded bounds(3)], of "map key_edge"]
      sparse_index_stable[OF room, of v] by (simp add: comp_def)
  have edges: "map ((!) es) (filter (\<lambda>i. fst (es!i)=v) [0..<length es]) = filter (\<lambda>e. fst e=v) es"
    using filter_map[of "\<lambda>e. fst e=v" "(!) es" "[0..<length es]"] by (simp add: comp_def map_nth)
  show ?thesis using arg_cong[OF indices, of "map (\<lambda>i. snd (es!i))"] arg_cong[OF edges, of "map snd"]
    by (simp add: input_row_def comp_def)
qed

definition renamed_edge where
  "renamed_edge es keys dir cap marks j = doN {
     k \<leftarrow> mop_array_nth keys j;
     ASSERT (key_edge k < max_snat 64);
     i \<leftarrow> SPECc1 ''trunc'' (\<lambda>k. key_edge k) k;
     (_,v,w) \<leftarrow> mop_array_nth es i;
     slot \<leftarrow> index_bound dir cap v;
     t \<leftarrow> mop_array_nth marks slot;
     ASSERT (0 < t);
     v' \<leftarrow> SPECc2 ''sub'' (-) t (snat_const TYPE(64) 1);
     RETURN (v',w)
   }"

sepref_def renamed_edge_impl is "uncurry5 renamed_edge"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a (array_assn index_key_assn)\<^sup>k *\<^sub>a (array_assn index_vertex_assn)\<^sup>k
      *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a probe_key_assn"
  unfolding renamed_edge_def
  by sepref

definition renamed_charge where
  "renamed_charge k = edge_head_cost + index_bound_cost k + mop_array_nth_cost + Abstract_Cost.cost ''sub'' (1::nat)"

context dfs_workspace
begin

abbreviation "renamed_at ns j \<equiv> (compact_id ns (head_at j), snd (snd (es!key_edge (keys!j))))"

lemma renamed_edge_correct:
  assumes j: "j<length es" and M: "dfs_marks directory ns marks" and ns: "distinct ns" "head_at j\<in>set ns"
  shows "renamed_edge es keys directory capacity marks j \<le> SPECT (emb
     (\<lambda>e. e=renamed_at ns j) (lift_acost (renamed_charge capacity)))"
proof -
  let ?v = "head_at j"
  note id = compact_id_member[OF ns]
  have in_dir: "?v\<in>set directory" using ns M unfolding dfs_marks_def by blast
  have slot: "slot_of ?v < length marks" using M directory_lookup[OF _ in_dir] by (simp add: dfs_marks_def)
  have at_id: "marks!slot_of (ns!compact_id ns ?v)=Suc (compact_id ns ?v)" using M id(1)
    unfolding dfs_marks_def by blast
  have tag: "marks!slot_of ?v=Suc (compact_id ns ?v)" using at_id unfolding id(2) .
  have lookup: "index_bound directory capacity ?v \<le> SPECT (emb (\<lambda>i. i=slot_of ?v) (lift_acost (index_bound_cost capacity)))"
    by (rule index_bound_correct[OF _ workspace_size]) simp_all
  have len: "length keys=length es" by (simp add: sparse_index_def raw_index_def)
  note edge = edge_number_in_range[OF j]
  obtain a b c where E: "es!key_edge(keys!j)=(a,b,c)" by (cases "es!key_edge(keys!j)")
  show ?thesis unfolding renamed_edge_def SPECc1_def SPECc2_def mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (all \<open>(solves \<open>use j edge len index_size in simp\<close>)?\<close>)
    apply (simp only: E split_def prod.case fst_conv snd_conv prod.inject)
    apply clarify
    apply (rule gwp_use_spec[OF lookup[simplified E fst_conv snd_conv]])
    subgoal premises p for p
      unfolding p
      apply (refine_vcg \<open>-\<close>)
      using slot tag by (simp_all add: E renamed_charge_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
    done
qed

end

definition compact_interval where
  "compact_interval es keys dir cap marks u lo hi s =
    for_loop lo hi (\<lambda>j acc. doN {
      (v,w) \<leftarrow> renamed_edge es keys dir cap marks j;
      compact_insert (fst s) u v w acc
    }) s"

definition compact_step_charge where
  "compact_step_charge k = renamed_charge k + insert_charge"

lemma coalesced_length_le: "length (coalesced xs) \<le> length xs"
  using length_remdups_leq[of "rev (map fst xs)"] by (simp add: coalesced_def row_targets_def)

context dfs_workspace
begin

lemma compact_interval_correct:
  fixes lo hi :: nat and ns :: "nat list" and row :: weighted_row
  defines "row \<equiv> map (renamed_at ns) [lo..<hi]"
  assumes bounds: "lo \<le> hi" "hi \<le> length es" and ns: "distinct ns"
    and live: "\<And>j. lo \<le> j \<Longrightarrow> j<hi \<Longrightarrow> head_at j\<in>set ns"
    and M: "dfs_marks directory ns marks"
    and R: "compact_row_rep (length es) (length ns) prev u [] s"
    and room: "length prev + (hi-lo) \<le> length es"
  shows "compact_interval es keys directory capacity marks u lo hi s \<le> SPECT (emb
    (compact_row_rep (length es) (length ns) prev u row)
    (lift_acost (row_loop_cost (hi-lo) (compact_step_charge capacity))))"
proof -
  let ?I = "\<lambda>i. compact_row_rep (length es) (length ns) prev u (map (renamed_at ns) [lo..<i])"
  have base: "fst s=length prev" using R
    by (cases s) (simp add: compact_row_rep_def buffer_prefix_def coalesced_def row_targets_def)
  have init: "?I lo s" using R by simp
  have step: "doN { (v,w) \<leftarrow> renamed_edge es keys directory capacity marks j;
           compact_insert (fst s) u v w a } \<le> SPECT (emb (?I (Suc j) ) (lift_acost (compact_step_charge capacity)))"
    if J: "lo \<le> j" "j<hi" and A: "?I j a" for j a
  proof -
    let ?xs = "map (renamed_at ns) [lo..<j]"
    have ix: "j<length es" using bounds J by simp
    have V: "compact_id ns (head_at j)<length ns" by (rule compact_id_member(1)[OF ns live[OF J]])
    have free: "length prev + length (coalesced ?xs) < length es"
      using coalesced_length_le[of ?xs] room J by (simp; arith)
    note insert = compact_insert_correct[OF A V free index_size, of "snd (snd (es!key_edge (keys!j)))"]
    show ?thesis
      apply (rule gwp_specifies_I)
      apply (rule gwp_bindT_I, rule gwp_use_spec[OF renamed_edge_correct[OF ix M ns live[OF J]]])
      subgoal premises e for e
        unfolding e prod.case base
        apply (rule gwp_use_spec[OF insert])
        using J by (simp add: compact_step_charge_def emb'_def lift_acost_propagate sym_cost_simps)
      done
  qed
  have wf: "wfR2 (compact_step_charge capacity)"
    by (simp add: compact_step_charge_def renamed_charge_def insert_charge_def index_bound_cost_def index_body_charge_def wfR2_costmult)
  have hi: "hi<max_snat 64" using bounds index_size by simp
  show ?thesis using for_loop_rule[OF bounds(1) hi init wf step]
    by (simp add: compact_interval_def row_def row_loop_cost_def sum_list_const_costmult)
qed

end

definition compact_one where
  "compact_one = (\<lambda>(es,keys,dir,marks,names) m cap u s. doN {
     orig \<leftarrow> mop_array_nth names u;
     (lo,hi) \<leftarrow> sparse_row keys m orig;
     compact_interval es keys dir cap marks u lo hi s
   })"

abbreviation "compact_inputs_assn \<equiv> array_assn index_arc_assn \<times>\<^sub>a array_assn index_key_assn
     \<times>\<^sub>a array_assn index_vertex_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a array_assn index_vertex_assn"

lemma interval_split: "compact_interval es keys dir cap marks u lo hi =
  (\<lambda>(q,buf,slots). for_loop lo hi (\<lambda>j acc. doN {
    (v,w) \<leftarrow> renamed_edge es keys dir cap marks j;
    compact_insert q u v w acc }) (q,buf,slots))"
  by (intro ext) (auto simp: compact_interval_def split: prod.splits)

sepref_register renamed_edge compact_insert
sepref_def compact_one_impl is "uncurry4 compact_one"
  :: "compact_inputs_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a compact_state_assn\<^sup>d \<rightarrow>\<^sub>a compact_state_assn"
  unfolding compact_one_def interval_split for_loop_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

abbreviation "zero_compact_arc \<equiv> (snat_const TYPE(64) 0,snat_const TYPE(64) 0,sint_const TYPE(64) 0)"
lemma compact_arc_init[sepref_gen_algo_rules]: "GEN_ALGO zero_compact_arc (is_init probe_arc_assn)"
  by (simp add: GEN_ALGO_def is_init_def snat_rel_def snat.rel_def sint_rel_def sint.rel_def snat_invar_0 in_br_conv)

definition compact_edges where
  "compact_edges inputs m d = doN {
    ASSERT (Suc m < max_snat 64);
    cap \<leftarrow> SPECc2 ''add'' (+) m 1;
    buf \<leftarrow> mop_array_new probe_arc_assn zero_compact_arc m;
    slots \<leftarrow> mop_array_new vid_assn 0 d;
    (q,buf,_) \<leftarrow> for_loop 0 d (compact_one inputs m cap) (0,buf,slots);
    RETURN (q,buf)
  }"

sepref_register compact_one
sepref_def compact_edges_impl is "uncurry2 compact_edges"
  :: "compact_inputs_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a array_assn probe_arc_assn"
  unfolding compact_edges_def for_loop_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

context dfs_workspace
begin

abbreviation "weighted ns i \<equiv> rename_row (compact_id ns) (input_row (ns!i))"
abbreviation "packed ns i \<equiv> map (Pair i) (coalesced (weighted ns i))"
abbreviation "previous ns i \<equiv> concat (map (packed ns) [0..<i])"

lemma input_row_volume:
  assumes ns: "distinct ns"
  shows "sum_list (map (\<lambda>j. length (input_row (ns!j))) [0..<length ns]) \<le> length es"
proof -
  have eq: "length (input_row v)=length (heads v)" for v using input_row_targets[of v] by (metis length_map)
  have map: "map (\<lambda>j. length (input_row (ns!j))) [0..<length ns] = map (\<lambda>v. length (heads v)) ns"
    unfolding eq by (intro nth_equalityI) auto
  show ?thesis unfolding map head_volume[OF ns] by simp
qed

lemma packed_space:
  assumes ns: "distinct ns" and i: "i<length ns"
  shows "length (previous ns i) + length (input_row (ns!i)) \<le> length es"
proof -
  let ?n = "\<lambda>j. length (input_row (ns!j))"
  have one: "length (packed ns j) \<le> ?n j" for j
    using coalesced_length_le[of "weighted ns j"] by (simp add: rename_row_def)
  note volume = input_row_volume[OF ns]
  have le: "sum_list (map (\<lambda>j. length (packed ns j)) [0..<i]) \<le> sum_list (map ?n [0..<i])"
    by (rule sum_list_mono) (rule one)
  have prefix: "sum_list (map ?n [0..<Suc i]) \<le> sum_list (map ?n [0..<length ns])"
  proof -
    have len: "Suc i + (length ns - Suc i) = length ns" using i by arith
    note part = upt_add_eq_append[OF bot_nat_0.extremum, of "Suc i" "length ns-Suc i", unfolded len]
    have total: "sum_list (map ?n [0..<length ns]) =
      sum_list (map ?n [0..<Suc i]) + sum_list (map ?n [Suc i..<length ns])"
      using arg_cong[OF part, of "\<lambda>ls. sum_list (map ?n ls)"] by (simp only: map_append sum_list_append)
    show ?thesis by (subst total) simp
  qed
  show ?thesis using le prefix volume by (simp add: length_concat comp_def; arith)
qed

definition one_charge where
  "one_charge ns i = mop_array_nth_cost + sparse_row_cost (length es) +
     row_loop_cost (length (input_row (ns!i))) (compact_step_charge capacity)"

lemma one_correct:
  assumes N: "buffer_prefix capacity ns (length ns) names" and M: "dfs_marks directory ns marks"
    and ns: "distinct ns" "set ns={v. reachable es source v}" and i: "i<length ns"
    and R: "compact_row_rep (length es) (length ns) (previous ns i) i [] s"
  shows "compact_one (es,keys,directory,marks,names) (length es) capacity i s \<le> SPECT (emb
    (compact_row_rep (length es) (length ns) (previous ns (Suc i)) (Suc i) [])
    (lift_acost (one_charge ns i)))"
proof -
  let ?v = "ns!i"
  let ?lo = "first_pos ?v" and ?hi = "end_pos ?v"
  note B = sparse_row_interval[OF refl index_size, of ?v]
  have root: "reachable es source ?v" using nth_mem[OF i] ns by blast
  have valid: "?v<n" using directory_contains[OF root] wf valid
    by (auto simp: valid_input_graph_def image_iff split: prod.splits)
  have live: "head_at j\<in>set ns" if "?lo\<le>j" "j<?hi" for j
  proof -
    have "head_at j\<in>set (map head_at [?lo..<?hi])" using that by simp
    hence mem: "head_at j\<in>set (heads ?v)" unfolding cursors.neighbors[OF valid] .
    show ?thesis using live_head[OF root mem] by (simp add: ns(2))
  qed
  have edges: "map (renamed_at ns) [?lo..<?hi] = weighted ns i"
    unfolding rename_row_def indexed_weighted_row[symmetric] by (simp add: comp_def split_def)
  have len: "?hi-?lo = length (input_row ?v)" using arg_cong[OF indexed_weighted_row[of ?v], of length] by simp
  have space: "length (previous ns i)+(?hi-?lo) \<le> length es" unfolding len by (rule packed_space[OF ns(1) i])
  note interval = compact_interval_correct[OF B(1,2) ns(1) live M R space]
  have reset: "compact_row_rep (length es) (length ns) (previous ns (Suc i)) (Suc i) [] a"
    if "compact_row_rep (length es) (length ns) (previous ns i) i (weighted ns i) a" for a
  proof -
    obtain q buf slots where A: "a=(q,buf,slots)" by (cases a)
    have old: "last_slots (length (previous ns i)) (weighted ns i) slots" using that by (simp add: A compact_row_rep_def)
    have empty: "coalesced []=[]" by (simp add: coalesced_def row_targets_def)
    show ?thesis using that last_slots_next_row[OF old] by (simp add: A compact_row_rep_def empty)
  qed
  have prefix: "take (length ns) names=ns" using N by (simp add: buffer_prefix_def)
  have in_prefix: "i<length (take (length ns) names)" unfolding prefix by (rule i)
  have name: "i<length names" "names!i=?v"
    subgoal using N i by (simp add: buffer_prefix_def)
    using arg_cong[OF prefix, of "\<lambda>ls. ls!i"] by (simp only: nth_take[OF in_prefix])
  have v: "?v<key_base" using valid vertex_size by simp
  show ?thesis unfolding compact_one_def prod.case mop_array_nth_def mop_list_get_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (all \<open>(solves \<open>use name in simp\<close>)?\<close>)
    apply (simp only: name)
    apply (rule gwp_use_spec[OF open_row_correct[OF v]])
    subgoal premises ij for ij
      unfolding ij prod.case
      apply (rule gwp_use_spec[OF interval[unfolded edges len]])
      apply assumption+
      apply (rule emb_leI, erule reset)
      by (simp only: one_charge_def lift_acost_propagate add_0_right acost_le_refl)
    done
qed

end

definition compact_row_charge where
  "compact_row_charge m = mop_array_nth_cost + sparse_row_cost m + for_exit_cost + for_it_cost"
definition compact_budget where
  "compact_budget m d = Abstract_Cost.cost ''add'' (1::nat) + cost'_narray_new m + cost'_narray_new d +
    (d *m compact_row_charge m + m *m (compact_step_charge (Suc m) + for_it_cost) + for_exit_cost)"

lemma compact_charge_add_mono:
  fixes a b c d :: "(string,nat) acost"
  assumes "a \<le> b" "c \<le> d"
  shows "a+c \<le> b+d"
  using assms by (cases a; cases b; cases c; cases d) (auto simp: less_eq_acost_def plus_acost_alt intro: add_mono)

lemma compact_sum_charges:
  fixes r e :: "(string,nat) acost"
  shows "sum_list (map (\<lambda>i. r + f i *m e) indices) = length indices *m r + sum_list (map f indices) *m e"
proof -
  have add: "(a+b) *m e = a *m e + b *m e" for a b::nat
    by (cases e) (simp add: costmult_def plus_acost_alt algebra_simps)
  show ?thesis by (induction indices) (simp_all add: add costmult_Suc[symmetric] add_ac)
qed

context dfs_workspace
begin

lemma all_rows_charge:
  assumes ns: "distinct ns"
  shows "sum_list (map (\<lambda>i. one_charge ns i + for_it_cost) [0..<length ns]) \<le>
    length ns *m compact_row_charge (length es) + length es *m (compact_step_charge capacity + for_it_cost)"
proof -
  let ?f = "\<lambda>i. length (input_row (ns!i))"
  note volume = input_row_volume[OF ns]
  have row: "one_charge ns i + for_it_cost = compact_row_charge (length es) +
      ?f i *m (compact_step_charge capacity + for_it_cost)" for i
    by (simp add: one_charge_def row_loop_cost_def compact_row_charge_def add_ac)
  show ?thesis unfolding row compact_sum_charges length_upt Nat.diff_0
    by (intro compact_charge_add_mono acost_le_refl costmult_mono_nat volume)
qed

theorem compact_correct:
  assumes N: "buffer_prefix capacity ns d names" and M: "dfs_marks directory ns marks"
    and ns: "distinct ns" "set ns={v. reachable es source v}"
  shows "compact_edges (es,keys,directory,marks,names) (length es) d \<le>
    SPECT (emb (\<lambda>(q,buf). buffer_prefix (length es) (records ns) q buf)
      (lift_acost (compact_budget (length es) d)))"
proof -
  let ?m = "length es"
  let ?inputs = "(es,keys,directory,marks,names)"
  let ?I = "\<lambda>i. compact_row_rep ?m d (previous ns i) i []"
  let ?init = "(0,replicate ?m (0,0,0),replicate d 0)"
  let ?sum = "sum_list (map (\<lambda>i. one_charge ns i + for_it_cost) [0..<d])"
  let ?limit = "d *m compact_row_charge ?m + ?m *m (compact_step_charge capacity + for_it_cost)"
  have D: "d=length ns" and room: "d<max_snat 64" using N workspace_size by (auto simp: buffer_prefix_def)
  have init: "?I 0 ?init" by (simp add: compact_row_rep_def buffer_prefix_def last_slots_def coalesced_def row_targets_def)
  have wf: "wfR2 (one_charge ns i)" for i by (simp add: one_charge_def row_loop_cost_def compact_step_charge_def
     renamed_charge_def insert_charge_def sparse_row_cost_def index_bound_cost_def index_body_charge_def for_it_cost_def for_exit_cost_def wfR2_costmult)
  have loop: "for_loop 0 d (compact_one ?inputs ?m capacity) ?init \<le>
       SPECT (emb (?I d) (lift_acost (?sum + for_exit_cost)))"
    apply (rule for_loop_rule[where I="?I" and C="one_charge ns", OF _ room init wf])
    using one_correct[OF N[unfolded D] M ns] by (auto simp: D)
  have bound: "?sum \<le> ?limit" unfolding D by (rule all_rows_charge[OF ns(1)])
  have loop': "for_loop 0 d (compact_one ?inputs ?m capacity) ?init \<le>
       SPECT (emb (?I d) (lift_acost (?limit + for_exit_cost)))"
    apply (rule order.trans[OF loop])
    using bound by (auto simp: le_fun_def emb'_def intro!: lift_acost_mono compact_charge_add_mono acost_le_refl)
  have post: "buffer_prefix ?m (records ns) q buf" if "?I d (q,buf,slots)" for q buf slots
    using that by (simp add: D compact_row_rep_def records_from_compact_rows[OF ns] coalesced_def row_targets_def)
  show ?thesis unfolding compact_edges_def SPECc2_def mop_array_new_def mop_list_init_def snat_const_def sint_const_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (simp only: Suc_eq_plus1[symmetric])
    apply (rule gwp_use_spec[OF loop'])
    subgoal for r
      apply (cases r)
      apply (simp only: prod.case)
      apply (refine_vcg \<open>-\<close>)
      by (simp add: post split_def emb'_def compact_budget_def lift_acost_propagate lift_acost_cost sym_cost_simps)
    using workspace_size by simp_all
qed

lemmas compact_llvm = llvm_costed_refinement[OF compact_edges_impl.refine[to_hnr, unfolded APP_def] compact_correct]

end

lemma compact_input_credits:
  "Sum_any (the_acost (compact_budget m d + Abstract_Cost.cost ''store'' 1)) =
    m + d + 15 + d * (19 + 22 * bit_length m) + m * (29 + 11 * bit_length (Suc m))"
  unfolding compact_budget_def compact_row_charge_def compact_step_charge_def renamed_charge_def insert_charge_def
    sparse_row_cost_def index_bound_cost_def index_body_charge_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

definition [llvm_code]: "prepare_graph ep m src \<equiv> doM {
    (kp,dp,d,np,fp,mp) \<leftarrow> prepare_dfs ep m src;
    arcs \<leftarrow> compact_edges_impl (ep,kp,dp,mp,np) m d;
    return ((kp,dp,d,np,fp,mp),arcs)
  }"

definition [llvm_code]: "prepare_graph_into ep m src out \<equiv> doM {
    r \<leftarrow> prepare_graph ep m src;
    ll_store r out
  }"

context dfs_workspace
begin

definition graph_arcs where
  "graph_arcs ns = (\<lambda>(q,bp). EXS z. \<up>(case z of (k,buf) \<Rightarrow> buffer_prefix (length es) (records ns) k buf)
       \<and>* (vid_assn \<times>\<^sub>a array_assn probe_arc_assn) z (q,bp))"

theorem prepare_graph_correct:
  assumes run: "dfs=Some ([],seen,ord)"
  shows "llvm_htriple
    ($lift_acost (fill_index_cost (length es)) \<and>* $unat_sort.introsort_impl_cost (length es) \<and>*
     $lift_acost (fill_vertices_cost (length es)) \<and>* $unat_sort.introsort_impl_cost capacity \<and>*
     $lift_acost counted_cost \<and>* $lift_acost (compact_budget (length es) (length seen)) \<and>*
     array_assn index_arc_assn es ep \<and>* vid_assn (length es) m \<and>* index_vertex_assn source src)
    (prepare_graph ep m src)
    (\<lambda>(p,a). prepared seen ord p \<and>* graph_arcs (rev seen) a \<and>*
     array_assn index_arc_assn es ep \<and>* vid_assn (length es) m \<and>* index_vertex_assn source src)"
proof -
  note I = dfs_final_invariant[OF run]
  have D: "distinct (rev seen)" "set (rev seen)={v. reachable es source v}" using dfs_reachable(1,6)[OF I] by simp_all
  have compact: "llvm_htriple
    ($lift_acost (compact_budget (length es) (length seen)) \<and>* array_assn index_arc_assn es ep \<and>*
      array_assn index_key_assn keys kp \<and>* array_assn index_vertex_assn directory dp \<and>*
      array_assn vid_assn marks mp \<and>* array_assn index_vertex_assn names np \<and>*
      vid_assn (length es) m \<and>* vid_assn d count)
    (compact_edges_impl (ep,kp,dp,mp,np) m count)
    (\<lambda>a. graph_arcs (rev seen) a \<and>* array_assn index_arc_assn es ep \<and>*
      array_assn index_key_assn keys kp \<and>* array_assn index_vertex_assn directory dp \<and>*
      array_assn vid_assn marks mp \<and>* array_assn index_vertex_assn names np \<and>*
      vid_assn (length es) m \<and>* vid_assn d count)"
    if R: "traversal_result seen ord (d,names,finish,marks)"
    for kp dp mp np d count names finish marks
  proof -
    have N: "buffer_prefix capacity (rev seen) d names" and M: "dfs_marks directory (rev seen) marks"
      using R by (simp_all add: traversal_result_def)
    have len: "length seen=d" using N by (simp add: buffer_prefix_def)
    note call = compact_llvm[OF N M D, unfolded hn_ctxt_def]
    show ?thesis unfolding len graph_arcs_def
      supply [vcg_rules] = call
      by vcg
  qed
  show ?thesis unfolding prepare_graph_def
    supply [vcg_rules] = prepare_correct[OF run, unfolded prepared_def] compact
    unfolding prepared_def
    by vcg
qed

lemmas prepare_graph_into_correct = store_refined_result[OF prepare_graph_correct, folded prepare_graph_into_def]

end

declare compact_insert_impl_def[llvm_inline] renamed_edge_impl_def[llvm_inline]
  compact_one_impl_def[llvm_inline] compact_edges_impl_def[llvm_inline] prepare_graph_def[llvm_inline]

export_llvm make_sparse_index is "mikan_sparse_index"
  sparse_row_into is "mikan_sparse_row"
  make_vertices is "mikan_dfs_vertices"
  vertex_slot_impl is "mikan_vertex_slot"
  dfs_into is "mikan_dfs_traverse"
  prepare_dfs_into is "mikan_prepare_dfs"
  prepare_graph_into is "mikan_prepare_graph" file "../generated/mikan_sparse_index.ll"

end
