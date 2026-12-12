section \<open>Building the packed copy graph for a merge\<close>
theory Merge_Pack
  imports Merge_Links
begin

definition pack_links where
  "pack_links rows offs phys k h = doN {
     cuts \<leftarrow> mop_array_new vid_assn 0 k;
     counts \<leftarrow> mop_array_new vid_assn 0 k;
     unused_links \<leftarrow> mop_array_new (vid_assn \<times>\<^sub>a vid_assn) empty_node 0;
     (cuts,counts,_) \<leftarrow> for_loop 0 h (visit_edge False rows offs phys) (cuts,counts,unused_links);
     ASSERT (k+1<max_snat 64);
     len \<leftarrow> SPECc2 ''add'' (+) k 1;
     st \<leftarrow> mop_array_new vid_assn 0 len;
     (pos,st) \<leftarrow> for_loop 0 k row_prefix_body (counts,st);
     a \<leftarrow> mop_array_nth st k;
     links \<leftarrow> mop_array_new (vid_assn \<times>\<^sub>a vid_assn) empty_node a;
     (_,_,links) \<leftarrow> for_loop 0 h (visit_edge True rows offs phys) (cuts,pos,links);
     RETURN (st,links)
   }"

sepref_register visit_edge
sepref_def pack_links_impl is "uncurry4 pack_links"
  :: "copy_vectors_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn physical_arc_assn)\<^sup>k
      *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a link_buf_assn"
  unfolding pack_links_def row_prefix_body_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

definition merge_children where
  "merge_children dir idx n m phys h bound0 = doN {
     (dir,(k,b),(parents,offs),rows) \<leftarrow> prepare_copies dir idx n m;
     (starts,links) \<leftarrow> pack_links rows offs phys k h;
     a \<leftarrow> mop_array_nth starts k;
     res \<leftarrow> solve_merge (starts,links) (parents,offs) (k,a,b) (phys,n,h) n b bound0;
     ASSERT (1\<le>b);
     z \<leftarrow> SPECc2 ''sub'' (-) b 1;
     RETURN (dir,z,res)
   }"

sepref_register prepare_copies pack_links solve_merge
sepref_def merge_children_impl is "uncurry6 merge_children"
  :: "child_directory_assn\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
     *\<^sub>a (array_assn physical_arc_assn)\<^sup>d *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a
      child_directory_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a (array_assn vid_assn \<times>\<^sub>a vid_assn)"
  unfolding merge_children_def apply (annot_snat_const "TYPE(64)") by sepref

context merge_graph
begin

definition link_buffer where
  "link_buffer wr f = (\<lambda>(pos,links). length pos=K \<and> length links=(if wr then length merge_links else 0) \<and>
      (\<forall>c<K. pos!c=(if wr then offsets down!c else 0)+f c \<and>
        (wr \<longrightarrow> (\<forall>j<f c. links!(offsets down!c+j)=merge_links!(offsets down!c+j)))))"

abbreviation "edge_amount i seen c \<equiv> length(copy_prefix i c) +
    (if c\<in>seen then length(copy_contribution c (edges!i)) else 0)"

lemma link_buffer_inc:
  assumes I: "link_buffer wr f (pos,links)" and c: "c<K"
    and emit: "wr \<Longrightarrow> pos!c<length links" "wr \<Longrightarrow> merge_links!(pos!c)=arc"
  shows "link_buffer wr (f(c:=Suc(f c))) (pos[c:=Suc(pos!c)],if wr then links[pos!c:=arc] else links)"
proof -
  have P: "length pos=K" "length links=(if wr then length merge_links else 0)"
    "\<And>x. x<K \<Longrightarrow> pos!x=(if wr then offsets down!x else 0)+f x"
    "\<And>x j. wr \<Longrightarrow> x<K \<Longrightarrow> j<f x \<Longrightarrow> links!(offsets down!x+j)=merge_links!(offsets down!x+j)"
    using I by (auto simp: link_buffer_def)
  have positions: "(pos[c:=Suc(pos!c)])!x=(if wr then offsets down!x else 0)+(f(c:=Suc(f c))) x"
    if "x<K" for x using P(3)[OF that] P(3)[OF c] P(1) c by (cases "x=c") (simp_all add: nth_list_update)
  have stored: "(links[pos!c:=arc])!(offsets down!x+j)=merge_links!(offsets down!x+j)"
    if W: wr and x: "x<K" and j: "j<(f(c:=Suc(f c))) x" for x j
  proof (cases "offsets down!x+j=pos!c")
    case True then show ?thesis using emit[OF W] by simp
  next
    case False
    have "j<f x" using False j P(3)[OF c] W by (auto simp: less_Suc_eq split: if_splits)
    then show ?thesis using P(4)[OF W x] False by (simp add: nth_list_update)
  qed
  show ?thesis using P(1,2) positions stored by (cases wr) (auto simp: link_buffer_def)
qed

lemma pack_one_copy:
  assumes edge: "i<length edges" "edges!i=(u,v,w)" and c: "c<K" "orig!c=u" "c\<notin>seen"
    and p: "p<length cuts" "p<length ids" "ids!p=c" "da\<le>cuts!p" "cuts!p\<le>length ids"
    and dest: "target v (col!c)=(if cuts!p=da then None else Some(ids!(cuts!p-1)))"
    and cap: "length merge_links<max_snat 64" "\<And>j. j<length merge_links \<Longrightarrow> snd(merge_links!j)<max_snat 64"
    and I: "link_buffer wr (edge_amount i seen) buf"
  shows "visit_room wr ids (map nat off) cuts da (nat(w+2)) p buf"
    "link_buffer wr (edge_amount i (insert c seen)) (visit_value wr ids (map nat off) cuts da (nat(w+2)) p buf)"
proof -
  obtain pos links where buf: "buf=(pos,links)" by (cases buf)
  have sizes: "length pos=K" "length links=(if wr then length merge_links else 0)"
    "pos!c=(if wr then offsets down!c else 0)+length(copy_prefix i c)"
    using I c by (auto simp: buf link_buffer_def)
  have both: "visit_room wr ids (map nat off) cuts da (nat(w+2)) p buf \<and>
    link_buffer wr (edge_amount i (insert c seen)) (visit_value wr ids (map nat off) cuts da (nat(w+2)) p buf)"
  proof (cases "da<cuts!p")
    case False
    have eq: "cuts!p=da" using False p by simp
    have skip: "copy_contribution c (edges!i)=[]" using edge c dest eq by (simp add: copy_contribution_def)
    have same: "edge_amount i (insert c seen)=edge_amount i seen"
      using skip by (intro ext) auto
    show ?thesis using False p I unfolding same by (simp add: buf visit_room_def visit_value_def Let_def)
  next
    case True
    let ?t="ids!(cuts!p-1)" and ?slot="offsets down!c+length(copy_prefix i c)"
    let ?l="int(nat(w+2))+int(nat(off!c))-int(nat(off!?t))-2"
    have dst: "target v (col!c)=Some ?t" using True dest by simp
    note selected=selected_link_value[OF c(1) edge c(2) dst]
    have len: "nat ?l<max_snat 64" using cap(2)[OF selected(2)] selected(3) by simp
    have increment: "Suc(pos!c)<max_snat 64" using sizes(3) selected(2) cap(1) by (cases wr) arith+
    have off: "c<length off" "?t<length off" "2\<le>nat(off!c)" using len_off c selected(1) off_range[OF c(1)] by auto
    have slot: "wr \<Longrightarrow> pos!c=?slot" "wr \<Longrightarrow> pos!c<length links" using sizes selected(2) by auto
    have room: "visit_room wr ids (map nat off) cuts da (nat(w+2)) p buf"
      using p c(1) sizes(1) off increment True len selected(4) slot by (auto simp: buf visit_room_def Let_def)
    have pick: "length(copy_contribution c (edges!i))=1" by (simp add: edge c dst copy_contribution_def)
    have bump: "edge_amount i (insert c seen)=(edge_amount i seen)(c:=Suc(edge_amount i seen c))"
      using c(3) pick by (intro ext) auto
    have written: "link_buffer wr (edge_amount i (insert c seen))
        (pos[c:=Suc(pos!c)],if wr then links[pos!c:=(?t,nat ?l)] else links)"
      unfolding bump apply (rule link_buffer_inc[OF I[unfolded buf] c(1)])
      using slot(2) apply blast
      using slot(1) selected(3) by metis
    have val_eq: "visit_value wr ids (map nat off) cuts da (nat(w+2)) p buf =
        (pos[c:=Suc(pos!c)],if wr then links[pos!c:=(?t,nat ?l)] else links)"
      unfolding buf visit_value_def prod.case Let_def
      by (simp only: if_True True p(3) nth_map[OF off(1)] nth_map[OF off(2)])
    show ?thesis using room written by (simp only: val_eq)
  qed
  from both show "visit_room wr ids (map nat off) cuts da (nat(w+2)) p buf" and
    "link_buffer wr (edge_amount i (insert c seen)) (visit_value wr ids (map nat off) cuts da (nat(w+2)) p buf)" by auto
qed

abbreviation "seen_copies u j \<equiv> set(take j (map snd (copies u)))"

lemma row_scan_progress:
  assumes edge: "i<length edges" "edges!i=(u,v,w)"
    and src: "packed_row cs ids sa (copies u)" and dst: "packed_row cs ids da (copies v)"
    and space: "sa+length(copies u)\<le>length initial" "length cs<max_snat 64"
    and cuts: "edge_cuts cs ids sa da u v initial out"
    and cap: "length merge_links<max_snat 64" "\<And>j. j<length merge_links \<Longrightarrow> snd(merge_links!j)<max_snat 64"
    and init: "link_buffer wr (\<lambda>c. length(copy_prefix i c)) buf"
  shows "length out=length initial"
    "\<And>j. j<length(copies u) \<Longrightarrow> visit_room wr ids (map nat off) out da (nat(w+2)) (sa+j)
      (visit_prefix wr ids (map nat off) out da (nat(w+2)) sa (sa+j) buf)"
    "link_buffer wr (\<lambda>c. length(copy_prefix (Suc i) c))
      (visit_prefix wr ids (map nat off) out da (nat(w+2)) sa (sa+length(copies u)) buf)"
proof -
  let ?xs="copies u" and ?row="map snd (copies u)" and ?run="\<lambda>j. visit_prefix wr ids (map nat off) out da (nat(w+2)) sa (sa+j) buf"
  interpret R: copy_rows cs sa "sa+length ?xs" da "da+length(copies v)" initial
    by unfold_locales (use src dst space packed_row_ordered[OF src copies_colour_order]
         packed_row_ordered[OF dst copies_colour_order] in \<open>auto simp: packed_row_def\<close>)
  have W: "R.written (sa+length ?xs) out" using cuts by blast
  show len: "length out=length initial" using W by (simp add: R.written_def)
  have distinct: "distinct ?row" by (simp add: copies_def comp_def)
  have step: "visit_room wr ids (map nat off) out da (nat(w+2)) (sa+j) (?run j) \<and>
      link_buffer wr (edge_amount i (seen_copies u (Suc j))) (?run (Suc j))"
    if j: "j<length ?xs" and I: "link_buffer wr (edge_amount i (seen_copies u j)) (?run j)" for j
  proof -
    let ?p="sa+j" and ?c="ids!(sa+j)"
    have entry: "(cs!?p,?c)=?xs!j" using src j by (simp add: packed_row_def)
    have mem: "(cs!?p,?c)\<in>set ?xs" unfolding entry by (rule nth_mem[OF j])
    have known: "?c<K" "orig!?c=u" "col!?c=cs!?p" using mem by (auto simp: copies_def)
    have id: "?row!j=?c" using j entry by (simp add: entry[symmetric])
    have snoc: "take (Suc j) ?row=take j ?row@[?c]" using j id by (simp add: take_Suc_conv_app_nth)
    have d: "distinct(take (Suc j) ?row)" by (rule distinct_take[OF distinct])
    have fresh: "?c\<notin>seen_copies u j" using d snoc by simp
    have pin: "?p<length initial" "?p<length ids" using space src j by (auto simp: packed_row_def)
    have cut: "copy_cut cs da (da+length(copies v)) (cs!?p) (out!?p)"
      using W[unfolded R.written_def] pin j by (auto dest!: spec[where x="?p"])
    have ptr: "?p<length out" "?p<length ids" "?c=ids!?p" "da\<le>out!?p" "out!?p\<le>length ids"
      using cut pin len dst by (auto simp: copy_cut_def packed_row_def)
    have tar: "target v (col!?c)=(if out!?p=da then None else Some(ids!(out!?p-1)))"
      using cuts j known(3) entry by (auto simp: Let_def entry[symmetric] dest!: spec[where x=j])
    note one=pack_one_copy[OF edge known(1,2) fresh ptr tar cap I]
    have run: "?run (Suc j)=visit_value wr ids (map nat off) out da (nat(w+2)) ?p (?run j)"
      by (simp add: visit_prefix_def)
    show ?thesis unfolding run snoc using one by simp
  qed
  have inv: "j\<le>length ?xs \<Longrightarrow> link_buffer wr (edge_amount i (seen_copies u j)) (?run j)" for j
  proof (induction j)
    case 0 then show ?case using init by (simp add: visit_prefix_def)
  next
    case (Suc j) then show ?case using step[of j] by simp
  qed
  show "visit_room wr ids (map nat off) out da (nat(w+2)) (sa+j) (?run j)" if j: "j<length ?xs" for j
    using step[OF j inv[OF less_imp_le[OF j]]] by blast
  have final: "edge_amount i (seen_copies u (length ?xs)) c=length(copy_prefix (Suc i) c)" if "c<K" for c
    using that edge unfolding copy_prefix_step[OF edge(1)] by (auto simp: copies_def comp_def copy_contribution_def)
  show "link_buffer wr (\<lambda>c. length(copy_prefix (Suc i) c)) (?run (length ?xs))"
    using inv[of "length ?xs"] final by (cases "?run (length ?xs)") (auto simp: link_buffer_def)
qed

definition packed_parents where
  "packed_parents starts ids cs \<longleftrightarrow> length starts=Suc n \<and> length ids=K \<and> length cs=K \<and>
      (\<forall>u<n. packed_row cs ids (starts!u) (copies u) \<and> starts!Suc u=starts!u+length(copies u))"

abbreviation "edge_charge i \<equiv> case edges!i of (u,v,w) \<Rightarrow> visit_edge_cost (length(copies u)) (length(copies v))"
abbreviation "pass_charge \<equiv> sum_list (map (\<lambda>i. edge_charge i + for_it_cost) [0..<length edges])+for_exit_cost"
abbreviation "pass_inv wr i \<equiv> (\<lambda>(cuts,buf). length cuts=K \<and> link_buffer wr (\<lambda>c. length(copy_prefix i c)) buf)"

lemma copy_edge_pass:
  assumes rows: "packed_parents starts ids cs" and cap: "Suc n<max_snat 64" "K<max_snat 64"
    "length edges<max_snat 64" "length merge_links<max_snat 64"
    "\<And>j. j<length merge_links \<Longrightarrow> snd(merge_links!j)<max_snat 64"
    and init: "pass_inv wr 0 state"
  shows "for_loop 0 (length edges) (visit_edge wr (starts,ids,cs) (map nat off) physical_codes) state \<le>
     SPECT (emb (pass_inv wr (length edges)) (lift_acost pass_charge))"
proof -
  have step: "visit_edge wr (starts,ids,cs) (map nat off) physical_codes i s \<le>
      SPECT (emb (pass_inv wr (Suc i)) (lift_acost (edge_charge i)))"
    if i: "i<length edges" and I: "pass_inv wr i s" for i s
  proof -
    obtain initial buf where s: "s=(initial,buf)" by (cases s)
    obtain u v w where e: "edges!i=(u,v,w)" by (cases "edges!i")
    let ?sa="starts!u" and ?da="starts!v"
    have mem: "(u,v,w)\<in>set edges" using i e by (metis nth_mem)
    note uv=edges_E[OF mem]
    have rs: "packed_row cs ids ?sa (copies u)" "packed_row cs ids ?da (copies v)"
      "starts!Suc u=?sa+length(copies u)" "starts!Suc v=?da+length(copies v)"
      using rows uv(1,2) unfolding packed_parents_def by blast+
    have sz: "length starts=Suc n" "length cs=K" "length initial=K"
      using rows I unfolding packed_parents_def s by simp_all
    have cap0: "?sa+length(copies u)\<le>length initial" "length cs<max_snat 64"
      using rs(1) sz cap(2) by (auto simp: packed_row_def)
    have ini: "link_buffer wr (\<lambda>c. length(copy_prefix i c)) buf" using I by (simp add: s)
    note row=row_scan_progress[OF i e rs(1,2) cap0 _ cap(4,5) ini]
    have room: "visit_room wr ids (map nat off) out ?da (nat(w+2)) p
       (visit_prefix wr ids (map nat off) out ?da (nat(w+2)) ?sa p buf)"
      if O: "edge_cuts cs ids ?sa ?da u v initial out" and p: "?sa\<le>p" "p< ?sa+length(copies u)" for out p
    proof -
      have j: "p-?sa<length(copies u)" "?sa+(p-?sa)=p" using p by arith+
      show ?thesis using row(2)[OF O, of "p-?sa"] j by simp
    qed
    have base: "i<length physical_codes" "physical_codes!i=(u,v,nat(w+2))"
      "Suc u<length starts" "Suc v<length starts" "length starts<max_snat 64"
      using i e sz uv(1,2) cap(1) by simp_all
    note run=visit_edge_correct[OF base refl rs(3) refl rs(4) rs(1,2) cap0 room]
    show ?thesis unfolding s e prod.case
      apply (rule order.trans[OF run SPECT_emb_mono])
      apply assumption+
      subgoal premises H for r
      proof -
        obtain out b where rr: "r=(out,b)" by (cases r)
        note O=conjunct1[OF H[unfolded rr prod.case]]
        note b=conjunct2[OF H[unfolded rr prod.case]]
        show ?thesis unfolding rr prod.case b using row(1)[OF O] row(3)[OF O] sz(3) by simp
      qed
      done
  qed
  have wf: "wfR2 (edge_charge i)" for i
    by (simp add: visit_edge_cost_def visit_charge_def arc_length_charge_def row_loop_cost_def for_it_cost_def
        for_exit_cost_def cursor_cost_def cursor_iteration_def cursor_guard_cost_def cursor_body_cost_def
        wfR2_costmult split: prod.splits)
  show ?thesis by (rule for_loop_rule[where I="pass_inv wr" and C="\<lambda>i. edge_charge i", OF _ cap(3) init wf]) (use step in auto)
qed

definition link_prefixed where
  "link_prefixed i = (\<lambda>(pos,starts). length pos=K \<and> length starts=Suc K \<and>
    (\<forall>c<K. pos!c=(if c<i then offsets down!c else length(down!c))) \<and>
    (\<forall>c\<le>i. starts!c=offsets down!c))"

lemma copy_offsets_loop:
  assumes Kcap: "Suc K<max_snat 64" and Acap: "length merge_links<max_snat 64"
    and counted: "link_buffer False (\<lambda>c. length(copy_prefix (length edges) c)) (counts,unused_links)"
  shows "for_loop 0 K row_prefix_body (counts,replicate (Suc K) 0) \<le>
    SPECT (emb (link_prefixed K) (lift_acost (row_loop_cost K prefix_charge)))"
proof (rule row_loop_rule[where I=link_prefixed])
  have sz: "length down=K" by (simp add: down_def)
  show "link_prefixed 0 (counts,replicate (Suc K) 0)" using counted
    by (auto simp: link_prefixed_def link_buffer_def offsets_properties copy_prefix_full)
  fix c s assume c: "c<K" and I: "link_prefixed c s"
  obtain pos starts where s: "s=(pos,starts)" by (cases s)
  have arr: "length pos=K" "length starts=Suc K" "pos!c=length(down!c)" "starts!c=offsets down!c"
    using I c by (auto simp: s link_prefixed_def)
  have endpos: "starts!c+pos!c=offsets down!Suc c"
    using arr(3,4) sz c by (simp add: offset_nth take_Suc_conv_app_nth)
  have last: "offsets down!Suc c\<le>length merge_links"
    using sorted_nth_mono[OF offsets_properties(3)[of down], of "Suc c" K] offsets_properties(1,4)[of down] sz c by simp
  have fit: "starts!c+pos!c<max_snat 64" "Suc c<max_snat 64" "Suc c<length starts" using endpos last Acap Kcap arr c by arith+
  have inv: "link_prefixed (Suc c) (pos[c:=starts!c],starts[Suc c:=starts!c+pos!c])"
    using I c arr endpos fit by (auto simp: s link_prefixed_def nth_list_update less_Suc_eq le_Suc_eq)
  show "row_prefix_body c s \<le> SPECT (emb (link_prefixed (Suc c)) (lift_acost prefix_charge))"
    unfolding row_prefix_body_def s prod.case mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    using arr(1,2) c fit inv by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
qed (use Kcap in auto)

lemma copy_offsets_done:
  assumes P: "link_prefixed K (pos,starts)"
  shows "starts=offsets down" "starts!K=length merge_links"
    "link_buffer True (\<lambda>c. length(copy_prefix 0 c)) (pos,replicate (length merge_links) (0,0))"
proof -
  have sz: "length down=K" by (simp add: down_def)
  show eq: "starts=offsets down" using P offsets_properties(1)[of down] sz
    by (intro nth_equalityI) (auto simp: link_prefixed_def)
  show "starts!K=length merge_links" using offsets_properties(4)[of down] sz by (simp add: eq)
  show "link_buffer True (\<lambda>c. length(copy_prefix 0 c)) (pos,replicate (length merge_links) (0,0))"
    using P by (auto simp: link_prefixed_def link_buffer_def copy_prefix_def)
qed

lemma copy_fill_done:
  assumes I: "link_buffer True (\<lambda>c. length(copy_prefix (length edges) c)) (pos,links)"
  shows "links=merge_links"
proof (rule nth_equalityI)
  show len: "length links=length merge_links" using I by (simp add: link_buffer_def)
  fix j assume j: "j<length links"
  obtain c a where row: "c<K" "a<length(arcs_of c)" "j=(\<Sum>t\<leftarrow>[0..<c]. length(arcs_of t))+a"
    using concat_nth_split[of j arcs_of K] j len by (auto simp: down_def)
  have addr: "offsets down!c=(\<Sum>t\<leftarrow>[0..<c]. length(arcs_of t))" using row(1)
    by (simp add: down_def offset_nth take_map take_upt length_concat comp_def)
  have off: "a<length(copy_prefix (length edges) c)" using row(1,2) by (simp add: copy_prefix_full down_def)
  have "links!(offsets down!c+a)=merge_links!(offsets down!c+a)" using I row(1) off unfolding link_buffer_def by auto
  then show "links!j=merge_links!j" by (simp only: row(3) addr)
qed

definition pack_budget where
  "pack_budget = cost'_narray_new K + cost'_narray_new K + cost'_narray_new 0 +
     pass_charge + Abstract_Cost.cost ''add'' 1 + cost'_narray_new (Suc K) +
     row_loop_cost K prefix_charge + mop_array_nth_cost + cost'_narray_new (length merge_links) + pass_charge"

theorem pack_links_correct:
  assumes rows: "packed_parents starts ids cs"
    and cap: "Suc n<max_snat 64" "Suc K<max_snat 64" "length edges<max_snat 64" "length merge_links<max_snat 64"
      "\<And>j. j<length merge_links \<Longrightarrow> snd(merge_links!j)<max_snat 64"
  shows "pack_links (starts,ids,cs) (map nat off) physical_codes K (length edges) \<le>
      SPECT (emb (\<lambda>r. r=(offsets down,merge_links)) (lift_acost pack_budget))"
proof -
  have k: "K<max_snat 64" using cap(2) by simp
  have pass: "for_loop 0 (length edges) (visit_edge wr (starts,ids,cs) (map nat off) physical_codes) state \<le>
      SPECT (emb (pass_inv wr (length edges)) (lift_acost pass_charge))"
    if "pass_inv wr 0 state" for wr state
    by (rule copy_edge_pass[OF rows cap(1) k cap(3,4)]) (use cap(5) that in auto)
  have init: "pass_inv False 0 (replicate K (0::nat),replicate K 0,[])"
    by (simp add: link_buffer_def copy_prefix_def)
  note count=pass[OF init]
  show ?thesis unfolding pack_links_def mop_array_new_def mop_list_init_def SPECc2_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    apply (simp only: replicate_0)
    apply (rule gwp_use_spec[OF count])
    subgoal for r
    proof -
      obtain cuts counts unused_links where r: "r=(cuts,counts,unused_links)" by (cases r)
      assume R: "pass_inv False (length edges) r"
      have C: "length cuts=K" "link_buffer False (\<lambda>c. length(copy_prefix (length edges) c)) (counts,unused_links)"
        using R by (simp_all add: r)
      note pref=copy_offsets_loop[OF cap(2,4) C(2)]
      show ?thesis unfolding r prod.case
        apply (refine_vcg \<open>-\<close>)
        apply (simp_all only: Suc_eq_plus1[symmetric] cap(2))
        apply (rule gwp_use_spec[OF pref])
        subgoal for pair
        proof -
          obtain pos offsets0 where pair: "pair=(pos,offsets0)" by (cases pair)
          assume "link_prefixed K pair" then have P: "link_prefixed K (pos,offsets0)" by (simp add: pair)
          note positions=copy_offsets_done[OF P]
          have out: "pass_inv True 0 (cuts,pos,replicate (length merge_links) (0,0))" using C(1) positions(3) by simp
          note fill=pass[OF out]
          have size: "K<length offsets0" using P by (simp add: link_prefixed_def)
          show ?thesis unfolding pair prod.case mop_array_nth_def mop_list_get_def
            apply (refine_vcg \<open>-\<close>)
            apply (simp_all add: positions(2) size snat_const_def)
            apply (rule gwp_use_spec[OF fill[unfolded length_map]])
            subgoal for result
            proof -
              obtain scratch cursors links where result: "result=(scratch,cursors,links)" by (cases result)
              assume "pass_inv True (length edges) result"
              then have final: "links=merge_links" using copy_fill_done by (auto simp: result)
              show ?thesis unfolding result prod.case
                apply (refine_vcg \<open>-\<close>)
                using positions(1) final by (simp add: emb'_def pack_budget_def lift_acost_propagate lift_acost_cost sym_cost_simps)
            qed
            done
        qed
        done
    qed
    by (simp_all add: Autoref_Tagging.PROTECT_def)
qed

lemmas pack_links_llvm = llvm_costed_refinement[OF pack_links_impl.refine[to_hnr, unfolded APP_def] pack_links_correct]

lemma pack_links_credits:
  "Sum_any (the_acost (pack_budget + Abstract_Cost.cost ''store'' 1)) \<le>
    17*K + length merge_links + 44*length edges +
    90*(\<Sum>child\<leftarrow>children. \<Sum>x\<leftarrow>fst child. incident_count(index!x)) + 39"
proof -
  let ?charge="\<lambda>(u,v,w::int). visit_edge_cost (length(copies u)) (length(copies v))+for_it_cost"
  let ?sum="\<lambda>es. sum_list(map ?charge es)"
  have wf: "wfR2 (?charge e)" for e
    by (cases e) (simp add: visit_edge_cost_def visit_charge_def arc_length_charge_def row_loop_cost_def
      for_it_cost_def for_exit_cost_def cursor_cost_def cursor_iteration_def cursor_guard_cost_def
      cursor_body_cost_def wfR2_costmult)
  have wfs: "wfR2 (?sum es)" for es by (intro wfR2_sum_list) (simp only: set_map; blast intro: wf)
  have each: "Sum_any (the_acost (?charge (u,v,w)))=45*length(copies u)+14*length(copies v)+22" for u v w
    unfolding prod.case visit_edge_cost_def visit_charge_def arc_length_charge_def row_loop_cost_def
      for_it_cost_def for_exit_cost_def cursor_cost_def cursor_iteration_def cursor_guard_cost_def cursor_body_cost_def
    by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
        simp add: algebra_simps)
  have bound: "Sum_any(the_acost (?sum es)) \<le> 22*length es + 45*(\<Sum>(u,v,w)\<leftarrow>es. length(copies u)+length(copies v))" for es
  proof (induction es)
    case Nil then show ?case by (simp add: zero_acost_def)
  next
    case (Cons e es)
    obtain u v w where e: "e=(u,v,w)" by (cases e)
    show ?case unfolding list.map sum_list.Cons sum_credits_add[OF wf wfs] e each
      using Cons.IH by (simp add: algebra_simps; arith)
  qed
  have map_eq: "map (\<lambda>i. edge_charge i+for_it_cost) [0..<length edges] = map ?charge edges"
    by (rule nth_equalityI) (simp_all split: prod.splits)
  have wfx: "wfR2 for_exit_cost" by (simp add: for_exit_cost_def)
  have wfp: "wfR2 pass_charge" by (simp only: map_eq wfR2_add wfs wfx)
  have wfr: "wfR2 (row_loop_cost K prefix_charge)"
    by (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def wfR2_costmult)
  have pass: "Sum_any(the_acost pass_charge)=Sum_any(the_acost(?sum edges))+3"
    apply (subst map_eq, subst sum_credits_add[OF wfs wfx])
    unfolding for_exit_cost_def
    by (simp only: sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)
  have prefix: "Sum_any(the_acost(row_loop_cost K prefix_charge))=14*K+3"
    unfolding row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (simp only: sum_credits_add sum_credits_single sum_credits_mult wfR2_costmult wfR2_add wfR2_cost; simp add: algebra_simps)
  have total: "Sum_any(the_acost(pack_budget+Abstract_Cost.cost ''store'' 1)) =
     17*K+length merge_links+2*Sum_any(the_acost(?sum edges))+39"
    unfolding pack_budget_def
    by (simp only: sum_credits_add sum_credits_single wfR2_add wfR2_cost wfp wfr pass prefix; simp add: algebra_simps)
  show ?thesis unfolding total using bound[of edges, unfolded cursor_advances_by_child] by arith
qed

abbreviation "rounds_work \<equiv> merge_budget K (length merge_links) nbk n (length edges) round_limit"
definition child_merge_budget where
  "child_merge_budget = child_rows_budget + pack_budget + mop_array_nth_cost + rounds_work + Abstract_Cost.cost ''sub'' 1"

abbreviation "child_merge_answer zs \<equiv> (\<lambda>(dir,z,r). dir=child_directory zs \<and> z=nbk-1 \<and> merge_result merge r)"

theorem merge_children_correct:
  assumes Z: "child_zeros zs"
    and size: "K+length merge_links<max_snat 64" "nbk<max_snat 64" "length edges<max_snat 64"
      "nat(2-low)<max_snat 64" "\<And>j. j<length merge_links \<Longrightarrow> snd(merge_links!j)<max_snat 64"
  shows "merge_children (child_directory zs) index n m physical_codes (length edges) bound \<le>
    SPECT (emb (child_merge_answer zs) (lift_acost child_merge_budget))"
proof -
  have cap: "Suc n<max_snat 64" "Suc K<max_snat 64" "1\<le>nbk" "n<max_snat 64"
    using size(2) unfolding child_bucket_formula by arith+
  have ac: "length merge_links<max_snat 64" using size(1) by arith
  note children=prepare_copies_correct[OF Z size(2)]
  note run=solve_merge_correct[OF size(1,2) cap(4) size(3,4)]
  have sz: "length down=K" by (simp add: down_def)
  have read: "K<length(offsets down)" "offsets down!K=length merge_links"
    using offsets_properties(1,4)[of down] sz by simp_all
  show ?thesis unfolding merge_children_def prod.case
    apply (rule gwp_specifies_I, rule gwp_bindT_I, rule gwp_use_spec[OF children])
    subgoal for cbuf
    proof -
      obtain dir k b parents offs starts ids cs where cbuf: "cbuf=(dir,(k,b),(parents,offs),starts,ids,cs)" by (metis prod.exhaust)
      assume "child_rows_result zs cbuf"
      then have eq: "dir=child_directory zs" "k=K" "b=nbk" "parents=orig" "offs=map nat off"
        and rows: "packed_parents starts ids cs"
        by (auto simp: cbuf child_rows_result_def packed_parents_def)
      have pack: "pack_links (starts,ids,cs) (map nat off) physical_codes K (length edges) \<le>
        SPECT (emb (\<lambda>r. r=round_rows) (lift_acost pack_budget))"
        by (rule pack_links_correct[OF rows cap(1,2) size(3) ac size(5)]) simp
      show ?thesis unfolding cbuf prod.case eq
        apply (rule gwp_bindT_I, rule gwp_use_spec[OF pack])
        subgoal premises P for p
          unfolding P prod.case mop_array_nth_def mop_list_get_def
          apply (refine_vcg \<open>-\<close>)
          apply (simp_all only: read)
          apply (rule gwp_use_spec[OF run])
          subgoal for r
            unfolding SPECc2_def apply (refine_vcg \<open>-\<close>)
            using cap(3) by (simp_all add: emb'_def child_merge_budget_def lift_acost_propagate lift_acost_cost sym_cost_simps)
          done
        done
    qed
    done
qed

lemmas merge_children_llvm = llvm_costed_refinement[OF merge_children_impl.refine[to_hnr, unfolded APP_def] merge_children_correct]

lemma child_merge_components_finite: "wfR2 child_rows_budget" "wfR2 pack_budget" "wfR2 rounds_work"
proof -
  show "wfR2 child_rows_budget"
    unfolding child_rows_budget_def build_rows_cost_def
    by (auto simp: row_loop_cost_def for_it_cost_def for_exit_cost_def emit_child_charge_def emit_copy_charge_def
        wfR2_costmult intro!: wfR2_sum_list wfR2_add)
  show "wfR2 pack_budget"
    unfolding pack_budget_def
    by (auto simp: row_loop_cost_def for_it_cost_def for_exit_cost_def visit_edge_cost_def visit_charge_def
        arc_length_charge_def cursor_cost_def cursor_iteration_def cursor_guard_cost_def cursor_body_cost_def
        wfR2_costmult split: prod.splits intro!: wfR2_sum_list wfR2_add)
  show "wfR2 rounds_work"
    unfolding merge_budget_def rounds_budget_def setup_charge_def round_budget_def close_budget_def physical_budget_def
      physical_charge_def finish_charge_def copy_seed_charge_def copy_project_charge_def dial_pass_budget_def seed_budget_def
      bucket_unit_def bucket_fixed_def pop_charge_def improve_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (simp add: wfR2_costmult)
qed

theorem child_merge_credits:
  "Sum_any (the_acost (child_merge_budget + Abstract_Cost.cost ''store'' 1)) \<le>
    16*n+69*K+24 * m+length merge_links+44*length edges+
    90*(\<Sum>child\<leftarrow>children. \<Sum>x\<leftarrow>fst child. incident_count(index!x))+
    round_limit*(48*nbk+92*K+95*length merge_links+25*n+18*length edges+48)+7*n+120"
proof -
  note decomposition=sum_credits_add sum_credits_single wfR2_cost wfR2_add child_merge_components_finite
  show ?thesis unfolding child_merge_budget_def
    using child_rows_credits pack_links_credits merge_call_credits[of K "length merge_links" nbk n "length edges" round_limit]
    by (simp only: decomposition; arith)
qed

end
definition [llvm_code]: "pack_links_into st ids cs offs phys k h out \<equiv> doM {
    r \<leftarrow> pack_links_impl (st,ids,cs) offs phys k h;
    ll_store r out
  }"

lemmas (in merge_graph) pack_links_into_correct =
  store_refined_result[OF pack_links_llvm[where ai="(stp,idp,csp)" for stp idp csp], folded pack_links_into_def]

definition [llvm_code]: "merge_children_into dir idx n m phys h bound out \<equiv> doM {
    r \<leftarrow> merge_children_impl dir idx n m phys h bound;
    ll_store r out
  }"

lemmas (in merge_graph) merge_children_into_correct =
  store_refined_result[OF merge_children_llvm, folded merge_children_into_def]

declare pack_links_impl_def[llvm_inline] merge_children_impl_def[llvm_inline]

export_llvm dial_pass_impl is \<open>int64_t* mikan_bucket_closure(int64_t*,mikan_bucket_arc*,int64_t,int64_t,int64_t,int64_t*)\<close>
  merge_closure_call is \<open>int64_t* mikan_merge_closure(int64_t*,mikan_bucket_arc*,int64_t*,int64_t*,int64_t,int64_t,int64_t,int64_t*)\<close>
  merge_prepared_into is \<open>void mikan_merge_prepared(int64_t*,mikan_bucket_arc*,int64_t*,int64_t*,int64_t,int64_t,int64_t,mikan_physical_arc*,int64_t,int64_t,int64_t,mikan_merge_result*)\<close>
  count_edge_into is \<open>void mikan_count_copy_edge(int64_t*,int64_t*,int64_t*,int64_t*,mikan_physical_arc*,int64_t,int64_t*,int64_t*,mikan_bucket_arc*,mikan_link_buffers*)\<close>
  write_edge_into is \<open>void mikan_write_copy_edge(int64_t*,int64_t*,int64_t*,int64_t*,mikan_physical_arc*,int64_t,int64_t*,int64_t*,mikan_bucket_arc*,mikan_link_buffers*)\<close>
  pack_links_into is \<open>void mikan_pack_links(int64_t*,int64_t*,int64_t*,int64_t*,mikan_physical_arc*,int64_t,int64_t,mikan_packed_links*)\<close>
  defines \<open>
    typedef struct {int64_t vertex; int64_t length;} mikan_bucket_arc;
    typedef struct {int64_t tail; struct {int64_t head; int64_t cost_plus_two;} edge;} mikan_physical_arc;
    typedef struct {int64_t *cuts; struct {int64_t *positions; mikan_bucket_arc *links;} buffers;} mikan_link_buffers;
    typedef struct {int64_t *levels; int64_t success;} mikan_merge_result;
    typedef struct {int64_t *starts; mikan_bucket_arc *links;} mikan_packed_links;
  \<close> file "../generated/mikan_bucket_closure.ll"

end
