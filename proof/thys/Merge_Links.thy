section \<open>Materializing the copy arcs selected on physical edges\<close>
theory Merge_Links
  imports Merge_Children
begin

definition encoded_arc_length where
  "encoded_arc_length code s t = doN {
     ASSERT (2\<le> s);
     a \<leftarrow> SPECc2 ''sub'' (-) s 2;
     below \<leftarrow> SPECc2 ''icmp_slt'' (<) a t;
     MIf below (doN {
       ASSERT (a\<le>t);
       d \<leftarrow> SPECc2 ''sub'' (-) t a;
       ASSERT (d\<le>code);
       SPECc2 ''sub'' (-) code d
     }) (doN {
       ASSERT (t\<le>a);
       d \<leftarrow> SPECc2 ''sub'' (-) a t;
       ASSERT (code+d<max_snat 64);
       SPECc2 ''add'' (+) code d
     })
   }"

definition arc_length_charge where
  "arc_length_charge = Abstract_Cost.cost ''sub'' (3::nat) + Abstract_Cost.cost ''icmp_slt'' 1 +
      Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''add'' 1"

lemma encoded_arc_length_correct:
  assumes z: "2\<le> s" "int code + int s - int t - 2 = int len" "len<max_snat 64"
  shows "encoded_arc_length code s t \<le> SPECT (emb (\<lambda>x. x=len) (lift_acost arc_length_charge))"
  unfolding encoded_arc_length_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using z
  apply (simp_all add: emb'_def arc_length_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
  by ((intro conjI)?; (sc_solve; simp add: sym_cost_simps) | arith)+

definition visit_copy where
  "visit_copy writing ids offs cuts da code p = (\<lambda>(pos,links). doN {
     cut \<leftarrow> mop_array_nth cuts p;
     found \<leftarrow> SPECc2 ''icmp_slt'' (<) da cut;
     MIf found (doN {
       src \<leftarrow> mop_array_nth ids p;
       h \<leftarrow> mop_array_nth pos src;
       ASSERT (h+1<max_snat 64);
       h' \<leftarrow> SPECc2 ''add'' (+) h 1;
       pos \<leftarrow> mop_array_upd pos src h';
       MIf writing (doN {
         ASSERT (1\<le>cut);
         last0 \<leftarrow> SPECc2 ''sub'' (-) cut 1;
         dest \<leftarrow> mop_array_nth ids last0;
         s \<leftarrow> mop_array_nth offs src;
         t \<leftarrow> mop_array_nth offs dest;
         l \<leftarrow> encoded_arc_length code s t;
         links \<leftarrow> mop_array_upd links h (dest,l);
         RETURN (pos,links)
       }) (RETURN (pos,links))
     }) (RETURN (pos,links))
   })"

definition visit_edge where
  "visit_edge writing rows offs phys i = (\<lambda>(cuts,buf). case rows of (starts,ids,cs) \<Rightarrow> doN {
     (u,v,code) \<leftarrow> mop_array_nth phys i;
     ASSERT (u+1<max_snat 64);
     u' \<leftarrow> SPECc2 ''add'' (+) u 1;
     ASSERT (v+1<max_snat 64);
     v' \<leftarrow> SPECc2 ''add'' (+) v 1;
     sa \<leftarrow> mop_array_nth starts u;
     se \<leftarrow> mop_array_nth starts u';
     da \<leftarrow> mop_array_nth starts v;
     de \<leftarrow> mop_array_nth starts v';
     cuts \<leftarrow> merge_cursor cs sa se da de cuts;
     buf \<leftarrow> for_loop sa se (visit_copy writing ids offs cuts da code) buf;
     RETURN (cuts,buf)
   })"

abbreviation "link_buf_assn \<equiv> array_assn vid_assn \<times>\<^sub>a array_assn (vid_assn \<times>\<^sub>a vid_assn)"
sepref_register merge_cursor
sepref_def visit_edge_impl is "uncurry5 visit_edge"
  :: "bool1_assn\<^sup>k *\<^sub>a copy_vectors_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn physical_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
     *\<^sub>a (array_assn vid_assn \<times>\<^sub>a link_buf_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn vid_assn \<times>\<^sub>a link_buf_assn"
  unfolding visit_edge_def visit_copy_def encoded_arc_length_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

definition visit_charge where
  "visit_charge = mop_array_nth_cost + Abstract_Cost.cost ''icmp_slt'' (1::nat) + Abstract_Cost.cost ''if'' 1 +
      mop_array_nth_cost + mop_array_nth_cost + Abstract_Cost.cost ''add'' 1 + mop_array_upd_cost +
      Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''sub'' 1 + mop_array_nth_cost +
      mop_array_nth_cost + mop_array_nth_cost + arc_length_charge + mop_array_upd_cost"

definition visit_edge_cost where
  "visit_edge_cost a b = mop_array_nth_cost + Abstract_Cost.cost ''add'' (2::nat) +
    mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost +
    cursor_cost a b + row_loop_cost a visit_charge"

definition visit_value where
  "visit_value writing ids offs cuts da code p = (\<lambda>(pos,links).
     let j=cuts!p; c=ids!p; h=pos!c; t=ids!(j-1); l=nat(int code+int(offs!c)-int(offs!t)-2)
     in if da<j then (pos[c:=Suc h],if writing then links[h:=(t,l)] else links) else (pos,links))"

definition visit_room where
  "visit_room writing ids offs cuts da code p = (\<lambda>(pos,links).
    p<length cuts \<and> (da<cuts!p \<longrightarrow> (let c=ids!p; h=pos!c; t=ids!(cuts!p-1);
      l=int code+int(offs!c)-int(offs!t)-2 in
      p<length ids \<and> c<length pos \<and> Suc h<max_snat 64 \<and> (writing \<longrightarrow>
        cuts!p-1<length ids \<and> c<length offs \<and> t<length offs \<and> 2\<le>offs!c \<and>
        0\<le>l \<and> nat l<max_snat 64 \<and> h<length links))))"

lemma visit_copy_correct:
  assumes room: "visit_room writing ids offs cuts da code p buf"
  shows "visit_copy writing ids offs cuts da code p buf \<le> SPECT (emb
    (\<lambda>x. x=visit_value writing ids offs cuts da code p buf) (lift_acost visit_charge))"
proof -
  obtain pos links where buf: "buf=(pos,links)" by (cases buf)
  let ?c="ids!p" and ?h="pos!(ids!p)" and ?t="ids!(cuts!p-1)"
  let ?l="int code+int(offs!?c)-int(offs!?t)-2"
  have p: "p<length cuts" using room by (simp add: buf visit_room_def)
  show ?thesis
  proof (cases "da<cuts!p")
    case False
    show ?thesis unfolding buf visit_copy_def visit_value_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def
      apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
      apply (simp_all add: p False Let_def emb'_def visit_charge_def arc_length_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      by (sc_solve; simp add: sym_cost_simps)
  next
    case found: True
    have r: "p<length ids" "?c<length pos" "Suc ?h<max_snat 64" using found room by (auto simp: buf visit_room_def Let_def)
    show ?thesis
    proof (cases writing)
      case False
      show ?thesis unfolding buf False visit_copy_def visit_value_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
        apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
        apply (simp_all add: False p found r Let_def emb'_def visit_charge_def arc_length_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
        by (sc_solve; simp add: sym_cost_simps)
    next
      case True
      have s: "cuts!p-1<length ids" "?c<length offs" "?t<length offs" "2\<le>offs!?c"
        "0\<le>?l" "nat ?l<max_snat 64" "?h<length links" "1\<le>cuts!p"
        using found room True by (auto simp: buf visit_room_def Let_def)
      have leng: "encoded_arc_length code (offs!?c) (offs!?t) \<le> SPECT (emb (\<lambda>x. x=nat ?l) (lift_acost arc_length_charge))"
        by (rule encoded_arc_length_correct) (use s in auto)
      show ?thesis unfolding buf True visit_copy_def visit_value_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
        apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
        apply (simp_all add: True found p r s[simplified])
        apply (rule gwp_use_spec[OF leng[simplified]])
        apply (refine_vcg \<open>-\<close>)
        by (simp_all add: True s[simplified] p found r Let_def emb'_def visit_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
    qed
  qed
qed

definition visit_prefix where
  "visit_prefix writing ids offs cuts da code sa p buf =
     foldl (\<lambda>b j. visit_value writing ids offs cuts da code j b) buf [sa..<p]"

lemma visit_loop_correct:
  assumes ab: "sa\<le> se" "se<max_snat 64"
    and room: "\<And>p. sa\<le>p \<Longrightarrow> p< se \<Longrightarrow> visit_room writing ids offs cuts da code p
                 (visit_prefix writing ids offs cuts da code sa p buf)"
  shows "for_loop sa se (visit_copy writing ids offs cuts da code) buf \<le> SPECT (emb
    (\<lambda>b. b=visit_prefix writing ids offs cuts da code sa se buf) (lift_acost (row_loop_cost (se-sa) visit_charge)))"
proof -
  let ?I="\<lambda>p b. b=visit_prefix writing ids offs cuts da code sa p buf"
  have step: "visit_copy writing ids offs cuts da code p b \<le> SPECT (emb (?I (Suc p)) (lift_acost visit_charge))"
    if p: "sa\<le>p" "p< se" and b: "?I p b" for p b
    using visit_copy_correct[OF room[OF p]] p b by (simp add: visit_prefix_def)
  have wf: "wfR2 visit_charge" by (simp add: visit_charge_def arc_length_charge_def)
  show ?thesis
    using for_loop_rule[where C="\<lambda>_. visit_charge" and I="?I", OF ab _ _ step] wf
    by (simp add: visit_prefix_def row_loop_cost_def sum_list_const_costmult)
qed

lemma visit_edge_credits:
  "Sum_any (the_acost (visit_edge_cost a b + Abstract_Cost.cost ''store'' 1)) = 45*a+14*b+19"
  unfolding visit_edge_cost_def visit_charge_def arc_length_charge_def cursor_cost_def cursor_iteration_def
    cursor_body_cost_def cursor_guard_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

lemma (in merge_ctx) visit_edges_credits:
  "(\<Sum>(u,v,w)\<leftarrow>edges. Sum_any (the_acost (visit_edge_cost (length(copies u)) (length(copies v)) +
          Abstract_Cost.cost ''store'' 1))) \<le>
    19*length edges + 45*(\<Sum>child\<leftarrow>children. \<Sum>x\<leftarrow>fst child. incident_count (index!x))"
proof -
  have bound: "(\<Sum>(u,v,w)\<leftarrow>es. 45*length(copies u)+14*length(copies v)+19)
      \<le> 19*length es + 45*(\<Sum>(u,v,w)\<leftarrow>es. length(copies u)+length(copies v))" for es :: "arc list"
    proof (induction es)
    case Nil then show ?case by simp
  next
    case (Cons a es)
    obtain u v w where e: "a=(u,v,w)" by (cases a)
    show ?case using Cons.IH by (simp add: e algebra_simps; arith)
  qed
  show ?thesis unfolding visit_edge_credits using bound[of edges] by (simp only: cursor_advances_by_child)
qed

context merge_graph
begin

abbreviation edge_cuts where
  "edge_cuts cs ids sa da u v initial out \<equiv>
     copy_rows.written cs sa da (da+length(copies v)) initial (sa+length(copies u)) out \<and>
     (\<forall>k<length(copies u). let j=out!(sa+k) in target v (fst(copies u!k)) =
        (if j=da then None else Some(ids!(j-1))))"

theorem visit_edge_correct:
  assumes physical: "i<length phys" "phys!i=(u,v,code)"
    and starts: "Suc u<length st0" "Suc v<length st0" "length st0<max_snat 64"
      "st0!u=sa" "st0!Suc u=sa+length(copies u)" "st0!v=da" "st0!Suc v=da+length(copies v)"
    and rows: "packed_row cs ids sa (copies u)" "packed_row cs ids da (copies v)"
    and size: "sa+length(copies u)\<le>length initial" "length cs<max_snat 64"
    and room: "\<And>out p. edge_cuts cs ids sa da u v initial out \<Longrightarrow> sa\<le>p \<Longrightarrow> p< sa+length(copies u) \<Longrightarrow>
      visit_room writing ids offs out da code p (visit_prefix writing ids offs out da code sa p buf)"
  shows "visit_edge writing (st0,ids,cs) offs phys i (initial,buf) \<le> SPECT (emb
    (\<lambda>(out,b). edge_cuts cs ids sa da u v initial out \<and>
       b=visit_prefix writing ids offs out da code sa (sa+length(copies u)) buf)
    (lift_acost (visit_edge_cost (length(copies u)) (length(copies v)))))"
proof -
  let ?se="sa+length(copies u)"
  have ends: "u<length st0" "v<length st0" "Suc u<max_snat 64" "Suc v<max_snat 64"
    using starts by arith+
  have se: "?se<max_snat 64" using rows size by (auto simp: packed_row_def)
  have loop: "for_loop sa ?se (visit_copy writing ids offs out da code) buf \<le> SPECT (emb
    (\<lambda>b. b=visit_prefix writing ids offs out da code sa ?se buf)
    (lift_acost (row_loop_cost (length(copies u)) visit_charge)))"
    if O: "edge_cuts cs ids sa da u v initial out" for out
    using visit_loop_correct[OF le_add1 se room[OF O]] by simp
  note cuts=merge_edge_cursor[OF rows size]
  show ?thesis unfolding visit_edge_def prod.case mop_array_nth_def mop_list_get_def SPECc2_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    apply (simp_all add: physical starts ends prod.case)
    apply (rule gwp_use_spec[OF cuts])
    subgoal premises O for out
      apply (rule gwp_bindT_I, rule gwp_use_spec[OF loop[OF O]])
      apply (refine_vcg \<open>-\<close>)
      using O by (auto simp: Let_def emb'_def visit_edge_cost_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
    done
qed

lemmas visit_edge_llvm = llvm_costed_refinement[OF visit_edge_impl.refine[to_hnr, unfolded APP_def] visit_edge_correct]

definition copy_contribution where
  "copy_contribution c = (\<lambda>(u,v,w). if orig!c=u then case target v (col!c) of None \<Rightarrow> []
       | Some t \<Rightarrow> [(t,nat(w+off!c-off!t))] else [])"

definition copy_prefix where
  "copy_prefix i c = concat (map (copy_contribution c) (take i edges))"

lemma copy_prefix_step:
  "i<length edges \<Longrightarrow> copy_prefix (Suc i) c=copy_prefix i c @ copy_contribution c (edges!i)"
  by (simp add: copy_prefix_def take_Suc_conv_app_nth)

lemma copy_prefix_full:
  assumes c: "c<K"
  shows "copy_prefix (length edges) c=map (\<lambda>(v,w). (v,nat w)) (down!c)"
proof -
  let ?u="orig!c"
  let ?phys="\<lambda>u. map (\<lambda>e. (u,index!(to!e),cst!(eid!e))) (region_edges u)"
  let ?row="\<lambda>u. concat (map (copy_contribution c) (?phys u))"
  have u: "?u<n" using copy_vertex[OF c] by simp
  have other: "?row v=[]" if "v\<noteq>?u" for v using that by (simp add: copy_contribution_def comp_def)
  have one: "concat (map ?row [0..<j]) = (if ?u<j then ?row ?u else [])" for j
    proof (induction j)
    case 0 then show ?case by simp
  next
    case (Suc j) show ?case
    proof (cases "j=?u")
      case True then show ?thesis using Suc.IH by simp
    next
      case False show ?thesis using Suc.IH other[OF False] False by (simp only: upt_Suc map_append concat_append list.map concat.simps append_Nil; auto)
    qed
  qed
  have all_rows: "concat (map (copy_contribution c) (concat xs)) = concat (map (\<lambda>es. concat (map (copy_contribution c) es)) xs)" for xs
    by (induction xs) simp_all
  have emitted: "copy_prefix (length edges) c=?row ?u"
    unfolding copy_prefix_def take_all[OF le_refl] edges_def all_rows using one[of n] u by (simp add: comp_def)
  have proj: "map f (concat (map g xs)) = concat (map (\<lambda>x. map f (g x)) xs)" for f :: "(nat \<times> int) \<Rightarrow> nat \<times> nat" and g xs
    by (induction xs) simp_all
  have same: "copy_contribution c (?u,index!(to!e),cst!(eid!e)) =
    map (\<lambda>(v,w).(v,nat w)) (case target (index!(to!e)) (col!c) of None \<Rightarrow> []
      | Some t \<Rightarrow> [(t,cst!(eid!e)+off!c-off!t)])" for e by (simp add: copy_contribution_def split: option.splits)
  show ?thesis unfolding emitted down_def using c by (simp add: arcs_of_def proj comp_def same)
qed

lemma copy_prefix_pos:
  assumes c: "c<K" and i: "i\<le>length edges"
  shows "length (copy_prefix i c) \<le> length(down!c)"
proof -
  have split: "copy_prefix (length edges) c = copy_prefix i c @ concat (map (copy_contribution c) (drop i edges))"
    unfolding copy_prefix_def by (simp flip: concat_append map_append)
  show ?thesis using arg_cong[OF split, of length] copy_prefix_full[OF c] by simp
qed

lemma selected_arc_at:
  assumes c: "c<K" and i: "i<length edges" and select: "copy_contribution c (edges!i)=[link]"
  defines "p \<equiv> offsets down!c+length(copy_prefix i c)"
  shows "p<offsets down!Suc c" "p<length merge_links" "merge_links!p=link"
proof -
  let ?a="length(copy_prefix i c)" and ?r="map (\<lambda>(v,w).(v,nat w)) (down!c)"
  have sz: "length down=K" by (simp add: down_def)
  have len: "?a<length(down!c)" using copy_prefix_pos[OF c, of "Suc i"] copy_prefix_step[OF i, of c] select i by simp
  have cut: "?r=copy_prefix i c @ [link] @ concat (map (copy_contribution c) (drop (Suc i) edges))"
  proof -
    have "edges=take (Suc i) edges @ drop (Suc i) edges" by simp
    then have "copy_prefix (length edges) c=copy_prefix (Suc i) c @ concat (map (copy_contribution c) (drop (Suc i) edges))"
      unfolding copy_prefix_def by (simp flip: map_append concat_append)
    then show ?thesis using copy_prefix_full[OF c] copy_prefix_step[OF i, of c] select by simp
  qed
  have off: "offsets down!c=length(concat(take c down))"
    "offsets down!Suc c=length(concat(take c down))+length(down!c)"
    using sz c by (simp_all add: offset_nth take_Suc_conv_app_nth)
  have decomp: "concat down=concat(take c down) @ down!c @ concat(drop (Suc c) down)"
    using arg_cong[OF id_take_nth_drop[of c down], of concat] sz c by simp
  show "p<offsets down!Suc c" unfolding p_def off using len by simp
  show "p<length merge_links" unfolding p_def off decomp using len by simp
  have "?r!?a=link" using cut by (metis nth_append_length list.sel(1) hd_append2 append_Cons append_Nil)
  then show "merge_links!p=link" unfolding p_def off decomp using len by (simp add: nth_append)
qed

lemma selected_link_value:
  assumes c: "c<K" and i: "i<length edges" and edge: "edges!i=(u,v,w)" and source: "orig!c=u"
    and dest: "target v (col!c)=Some t"
  defines "slot \<equiv> offsets down!c+length(copy_prefix i c)"
  shows "t<K" "slot<length merge_links"
    "merge_links!slot=(t,nat(int(nat(w+2))+int(nat(off!c))-int(nat(off!t))-2))"
    "0\<le>int(nat(w+2))+int(nat(off!c))-int(nat(off!t))-2"
proof -
  have mem: "(u,v,w)\<in>set edges" using i edge by (metis nth_mem)
  obtain e where e: "e\<in>set (region_edges u)" "v=index!(to!e)" "w=cst!(eid!e)" using mem edges_mem by blast
  have arc: "(t,w+off!c-off!t)\<in>set(arcs_of c)" unfolding arcs_of_def using e source dest by force
  note arc_props=arcs_of_props[OF c arc]
  show "t<K" by (rule arc_props)
  have low: "-2\<le>w" using edges_E[OF mem] lowc by auto
  have weight: "int(nat(w+2))+int(nat(off!c))-int(nat(off!t))-2=w+off!c-off!t"
    using low off_range[OF c] off_range[OF arc_props(1)] by simp
  show "0\<le>int(nat(w+2))+int(nat(off!c))-int(nat(off!t))-2" unfolding weight by (rule arc_props)
  have pick: "copy_contribution c (edges!i)=[(t,nat(w+off!c-off!t))]"
    by (simp add: edge copy_contribution_def source dest)
  show "slot<length merge_links" "merge_links!slot=(t,nat(int(nat(w+2))+int(nat(off!c))-int(nat(off!t))-2))"
    unfolding slot_def weight using selected_arc_at[OF c i pick] by auto
qed

end

definition [llvm_code]: "visit_edge_into flag starts ids colours offs phys i cuts pos links result \<equiv> doM {
    b \<leftarrow> visit_edge_impl flag (starts,ids,colours) offs phys i (cuts,pos,links);
    ll_store b result
  }"

lemmas (in merge_graph) visit_edge_into_correct =
  store_refined_result[OF visit_edge_llvm[where bid="(starts,ids,colours)" and bi="(cuts,pos,links)"
    for starts ids colours cuts pos links], folded visit_edge_into_def]

definition [llvm_code]: "count_edge_into starts ids colours offs phys i cuts pos links result \<equiv>
  visit_edge_into (0::1 word) starts ids colours offs phys i cuts pos links result"
definition [llvm_code]: "write_edge_into starts ids colours offs phys i cuts pos links result \<equiv>
  visit_edge_into (1::1 word) starts ids colours offs phys i cuts pos links result"

lemmas (in merge_graph) count_edge_into_correct =
  visit_edge_into_correct[where ai="0::1 word" and writing=False, folded count_edge_into_def]
lemmas (in merge_graph) write_edge_into_correct =
  visit_edge_into_correct[where ai="1::1 word" and writing=True, folded write_edge_into_def]

declare merge_cursor_impl_def[llvm_inline] visit_edge_impl_def[llvm_inline] visit_edge_into_def[llvm_inline]

end
