section \<open>Certifying an edge order supplied by a shortest-path implementation\<close>
theory Proposed_Order imports "Mikan_Verified.Sparse_Index" "Mikan_Math.Sparse_Solver" begin

text \<open>A proposer can give the input IDs of tight tree edges in discovery
  order. Prefix the original input with those edges. Every original arc is
  still present, and every prefixed arc is read from the immutable original
  array, including when the proposer supplies an out-of-range ID.\<close>

definition hinted_arcs where
  "hinted_arcs es ids = map (\<lambda>j. es!(if j<length es then j else 0)) ids @ es"

lemma hinted_set: "es\<noteq>[] \<Longrightarrow> set(hinted_arcs es ids)=set es"
  unfolding hinted_arcs_def by (auto intro: nth_mem split: if_splits)
lemma hinted_length[simp]: "length(hinted_arcs es ids)=length es + length ids"
  by (simp add: hinted_arcs_def add.commute)
lemma hinted_walk:
  "es\<noteq>[] \<Longrightarrow> is_arc_walk (hinted_arcs es ids) u p v=is_arc_walk es u p v"
  by (induction p arbitrary: u) (auto simp: hinted_set split: prod.splits)
theorem hinted_result:
  "es\<noteq>[] \<Longrightarrow> correct_shortest_paths fits_signed_64_bits n (hinted_arcs es ids) s r=correct_shortest_paths fits_signed_64_bits n es s r"
  by (simp add: correct_shortest_paths_def correct_distance_label_def reachable_negative_cycle_def reachable_def is_shortest_distance_def hinted_walk split: shortest_path_result.splits option.splits)
lemma hinted_wf:
  "es\<noteq>[] \<Longrightarrow> valid_input_graph n (hinted_arcs es ids)=valid_input_graph n es"
  by (simp add: valid_input_graph_def hinted_set)

theorem hinted_sparse_result:
  "es\<noteq>[] \<Longrightarrow> correct_sparse_encoding n (hinted_arcs es ids) s r=correct_sparse_encoding n es s r"
  by (cases r) (simp_all add: correct_sparse_encoding_def hinted_result)

lemma sweep_join:
  "probe_sweep (xs@ys) ds = (case probe_sweep xs ds of None \<Rightarrow> None | Some(d,ch) \<Rightarrow>
       map_option (\<lambda>(e,more). (e,ch\<or>more)) (probe_sweep ys d))"
  by (induction xs arbitrary: ds) (auto simp: map_option_case split: option.splits prod.splits)

lemma quiet_sweep:
  "(\<And>e. e\<in>set xs \<Longrightarrow> probe_relax e ds=Some(ds,False)) \<Longrightarrow> probe_sweep xs ds=Some(ds,False)"
  by (induction xs) auto

theorem certified_prefix_finishes:
  assumes ne: "es\<noteq>[]" and eligible: "n-1\<le>length(hinted_arcs es ids)"
    and walks: "probe_sweep (take (length ids) (hinted_arcs es ids)) ((replicate n None)[s:=Some 0])=Some(ds,ch)"
    and fixed: "\<And>e. e\<in>set es \<Longrightarrow> probe_relax e ds=Some(ds,False)"
  shows "dense_attempt n (hinted_arcs es ids) s=Some(Distances ds)"
proof -
  let ?p="map (\<lambda>j. es!(if j<length es then j else 0)) ids"
  have prefix: "probe_sweep ?p ((replicate n None)[s:=Some 0])=Some(ds,ch)"
    using walks by (simp add: hinted_arcs_def)
  have full: "probe_sweep es ds=Some(ds,False)" by (rule quiet_sweep[OF fixed])
  have reverse_quiet: "probe_sweep (rev(hinted_arcs es ids)) ds=Some(ds,False)"
    by (rule quiet_sweep) (simp add: hinted_set ne fixed)
  have scan: "probe_sweep (hinted_arcs es ids) ((replicate n None)[s:=Some 0])=Some(ds,ch)"
    unfolding hinted_arcs_def by (simp only: sweep_join[of ?p es] prefix option.case prod.case full; simp)
  show ?thesis using eligible by (cases ch; simp add: dense_attempt_def scan reverse_quiet)
qed

definition tight_edges where
  "tight_edges ds es = filter (\<lambda>(u,v,w). \<exists>a. ds!u=Some a \<and> ds!v=Some(a+w)) es"

lemma tight_walk_bound:
  assumes feasible: "\<And>u v w a. (u,v,w)\<in>set es \<Longrightarrow> ds!u=Some a \<Longrightarrow>
      \<exists>b. ds!v=Some b \<and> b\<le>a+w"
    and path: "is_arc_walk es u ps v" and start: "ds!u=Some a"
  shows "\<exists>b. ds!v=Some b \<and> b\<le>a+walk_weight ps \<and>
      (b=a+walk_weight ps \<longrightarrow> is_arc_walk (tight_edges ds es) u ps v)"
using path start proof (induction ps arbitrary: u a)
  case Nil then show ?case by (simp add: walk_weight_def)
next
  case (Cons e ps)
  obtain x y w where e: "e=(x,y,w)" by (cases e)
  have mem: "(u,y,w)\<in>set es" and x: "x=u" and tail: "is_arc_walk es y ps v"
    using Cons.prems by (auto simp: e)
  obtain d where d: "ds!y=Some d" "d\<le>a+w" using feasible[OF mem Cons.prems(2)] by blast
  obtain b where b: "ds!v=Some b" "b\<le>d+walk_weight ps"
      "b=d+walk_weight ps \<longrightarrow> is_arc_walk (tight_edges ds es) y ps v"
    using Cons.IH[OF tail d(1)] by blast
  have sum: "walk_weight (e#ps)=w+walk_weight ps" by (simp add: e walk_weight_def)
  have tight: "is_arc_walk (tight_edges ds es) u (e#ps) v" if eq: "b=a+walk_weight(e#ps)"
  proof -
    have "d=a+w" "b=d+walk_weight ps" using eq sum b(2) d(2) by linarith+
    thus ?thesis using b(3) d(1) mem Cons.prems(2) by (simp add: e x tight_edges_def)
  qed
  show ?case using b(1,2) d(2) sum tight by (intro exI[of _ b]; auto; linarith)
qed

theorem shortest_vertex_has_tight_walk:
  assumes source: "ds!s=Some 0" and label: "ds!v=Some d" and shortest: "is_shortest_distance es s v d"
    and feasible: "\<And>u v w a. (u,v,w)\<in>set es \<Longrightarrow> ds!u=Some a \<Longrightarrow>
      \<exists>b. ds!v=Some b \<and> b\<le>a+w"
  shows "reachable (tight_edges ds es) s v"
proof -
  obtain ps where ps: "is_arc_walk es s ps v" "walk_weight ps=d"
    using shortest unfolding is_shortest_distance_def by blast
  show ?thesis using tight_walk_bound[where ds=ds and es=es and u=s and ps=ps and v=v and a=0, OF feasible ps(1) source] ps(2) label
    unfolding reachable_def by (auto intro!: exI[of _ ps])
qed

definition tree_labels where
  "tree_labels ds S = map (\<lambda>i. if i\<in>S then ds!i else None) [0..<length ds]"

fun tight_order where
  "tight_order ds S [] = True"
| "tight_order ds S ((u,v,w)#ps) = (u<length ds \<and> v<length ds \<and> u\<in>S \<and> v\<notin>S \<and>
    (\<exists>a. ds!u=Some a \<and> ds!v=Some(a+w) \<and> fits_signed_64_bits(a+w)) \<and> tight_order ds (insert v S) ps)"

lemma tight_order_sweep:
  assumes tree: "tight_order ds S ps"
  shows "probe_sweep ps (tree_labels ds S) =
      Some(tree_labels ds (S \<union> set(map (fst o snd) ps)),ps\<noteq>[])"
using tree proof (induction ps arbitrary: S)
  case Nil then show ?case by simp
next
  case (Cons e ps)
  obtain u v w where e: "e=(u,v,w)" by (cases e)
  obtain a where edge: "u<length ds" "v<length ds" "u\<in>S" "v\<notin>S" "ds!u=Some a" "ds!v=Some(a+w)" "fits_signed_64_bits(a+w)"
    and tail: "tight_order ds (insert v S) ps" using Cons.prems by (auto simp: e)
  have upd: "(tree_labels ds S)[v:=Some(a+w)]=tree_labels ds (insert v S)"
    by (rule nth_equalityI) (use edge in \<open>auto simp: tree_labels_def nth_list_update\<close>)
  have step: "probe_relax e (tree_labels ds S)=Some(tree_labels ds (insert v S),True)"
    using edge upd by (simp add: e probe_relax_def tree_labels_def)
  show ?case using Cons.IH[OF tail] by (simp add: e step[unfolded e] insert_absorb Un_insert_left)
qed

theorem tight_tree_certificate:
  assumes ne: "es\<noteq>[]" and n: "n=length ds" "s<n" "ds!s=Some 0"
    and tree: "tight_order ds {s} (take (length ids) (hinted_arcs es ids))"
    and covers: "\<And>v d. v<n \<Longrightarrow> ds!v=Some d \<Longrightarrow> v\<in>insert s (set(map (fst o snd) (take (length ids) (hinted_arcs es ids))))"
    and eligible: "n-1\<le>length(hinted_arcs es ids)"
    and safe: "\<And>u v w a. (u,v,w)\<in>set es \<Longrightarrow> ds!u=Some a \<Longrightarrow>
       fits_signed_64_bits(a+w) \<and> (\<exists>b. ds!v=Some b \<and> b\<le>a+w)"
  shows "dense_attempt n (hinted_arcs es ids) s = Some(Distances ds)"
proof -
  let ?p="take (length ids) (hinted_arcs es ids)"
  have initial: "tree_labels ds {s}=(replicate n None)[s:=Some 0]"
    by (rule nth_equalityI) (use n in \<open>auto simp: tree_labels_def nth_list_update\<close>)
  have all: "tree_labels ds ({s} \<union> set(map (fst o snd) ?p))=ds"
  proof (rule nth_equalityI)
    show "length(tree_labels ds ({s} \<union> set(map (fst o snd) ?p)))=length ds" by (simp add: tree_labels_def)
    fix i assume "i<length(tree_labels ds ({s} \<union> set(map (fst o snd) ?p)))"
    then have i: "i<n" using n by (simp add: tree_labels_def)
    show "tree_labels ds ({s} \<union> set(map (fst o snd) ?p))!i=ds!i"
      using i covers[OF i] n by (cases "ds!i"; auto simp: tree_labels_def)
  qed
  have fixed: "probe_relax e ds=Some(ds,False)" if member: "e\<in>set es" for e
  proof -
    obtain u v w where e: "e=(u,v,w)" by (cases e)
    show ?thesis
    proof (cases "ds!u")
      case None then show ?thesis by (simp add: e probe_relax_def)
    next
      case (Some a)
      obtain b where b: "ds!v=Some b" "b\<le>a+w" "fits_signed_64_bits(a+w)"
        using safe[OF member[unfolded e] Some] by blast
      show ?thesis using Some b by (simp add: e probe_relax_def Let_def)
    qed
  qed
  show ?thesis by (rule certified_prefix_finishes[OF ne eligible _ fixed])
       (use tight_order_sweep[OF tree] in \<open>simp only: initial all\<close>)
qed

definition hint_as_index :: "nat \<Rightarrow> (nat, ecost) nrest" where
  "hint_as_index x = doN { ASSERT (x < max_snat 64); RETURN x }"

lemma hint_as_index_rule[sepref_fr_rules]:
  "(\<lambda>x. return x, hint_as_index) \<in> (unat_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding hint_as_index_def
  supply [simp] = in_br_conv unat_rel_def unat.rel_def snat_rel_def snat.rel_def snat_invar_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_eq_unat msb_unat_big max_snat_def sep_algebra_simps)
  unfolding ENTAILS_def by (metis entails_intro_GC sep_conj_commute)

sepref_register hint_as_index

definition hint_index :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat,ecost) nrest" where
  "hint_index ids m k i = doN {
    prefix \<leftarrow> SPECc2 ''icmp_slt'' (<) i k;
    MIf prefix (doN {
       j \<leftarrow> mop_array_nth ids i;
       valid \<leftarrow> SPECc2 ''icmp_ult'' (<) j m;
       MIf valid (hint_as_index j) (RETURN 0)
     }) (doN {ASSERT (k\<le>i); SPECc2 ''sub'' (-) i k})
  }"

sepref_def hint_index_impl is "uncurry3 hint_index"
  :: "(array_assn index_vertex_assn)\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding hint_index_def apply (annot_snat_const "TYPE(64)") by sepref
sepref_register hint_index

definition hint_step :: "arc list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> (arc list,ecost) nrest" where
  "hint_step es ids m k i out = doN {
    j \<leftarrow> hint_index ids m k i;
    e \<leftarrow> mop_array_nth es j;
    mop_array_upd out i e
  }"

definition hint_fill where
  "hint_fill es ids m k size_out out = for_loop 0 size_out (hint_step es ids m k) out"

abbreviation "hint_charge \<equiv> (mop_array_nth_cost + mop_array_nth_cost + mop_array_upd_cost
   + Abstract_Cost.cost ''icmp_slt'' (1::nat) + Abstract_Cost.cost ''icmp_ult'' 1 + Abstract_Cost.cost ''if'' 2 + Abstract_Cost.cost ''sub'' 1)"

lemma hint_fill_correct:
  fixes es :: "arc list"
  assumes m: "m=length es" "0<m" and k: "k=length ids" and size_out: "size_out=m+k" "size_out < max_snat 64"
    and out: "length buf=size_out"
  shows "hint_fill es ids m k size_out buf \<le> SPECT (emb (\<lambda>xs. xs=hinted_arcs es ids)
       (lift_acost (row_loop_cost size_out hint_charge)))"
proof -
  let ?es="hinted_arcs es ids"
  let ?I="\<lambda>i xs. length xs=size_out \<and> (\<forall>j<i. xs!j=?es!j)"
  have loop: "hint_fill es ids m k size_out buf \<le> SPECT (emb (?I size_out) (lift_acost (row_loop_cost size_out hint_charge)))"
    unfolding hint_fill_def
  proof (rule row_loop_rule[where I="?I"])
    fix i xs assume i: "i < size_out" and I: "?I i xs"
    let ?j="if i<k then (if ids!i<m then ids!i else 0) else i-k"
    have j: "?j<length es" using i m k size_out by auto
    have eq: "?es!i=es!?j" using i k m size_out by (auto simp: hinted_arcs_def nth_append)
    have update: "?I (Suc i) (xs[i:=es!?j])" using I i eq
      by (auto simp: nth_list_update less_Suc_eq)
    show "hint_step es ids m k i xs \<le> SPECT (emb (?I (Suc i)) (lift_acost hint_charge))"
      unfolding hint_step_def hint_index_def hint_as_index_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def SPECc2_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply (all \<open>(rule emb_leI)?\<close>)
      apply (all \<open>(solves \<open>use i m k I update in simp\<close>)?\<close>)
      apply (all \<open>(solves \<open>use i j m k I size_out in arith\<close>)?\<close>)
      by (simp only: lift_acost_propagate lift_acost_cost;
          sc_solve; simp add: one_enat_def numeral_eq_enat)+
  qed (use out size_out in auto)
  show ?thesis
    apply (rule order.trans[OF loop SPECT_emb_mono])
    using k m size_out by (intro nth_equalityI) auto
qed

sepref_def hint_fill_impl is "uncurry5 hint_fill"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a (array_assn index_vertex_assn)\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      *\<^sub>a (array_assn index_arc_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn index_arc_assn"
  unfolding hint_fill_def hint_step_def for_loop_def
  apply (annot_snat_const "TYPE(64)") by sepref

lemmas hint_fill_llvm = llvm_costed_refinement[OF hint_fill_impl.refine[to_hnr, unfolded APP_def] hint_fill_correct]

lemma hint_credit_total:
  "Sum_any (the_acost (row_loop_cost t hint_charge)) = 15*t+3"
  unfolding row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

lemma hint_fill_array:
  assumes "m=length es" "0<m" "k=length ids" "t=m+k" "t<max_snat 64" "length buf=t"
  shows "llvm_htriple
    (($lift_acost (row_loop_cost t hint_charge)) \<and>* array_assn index_arc_assn es ep
     \<and>* array_assn index_vertex_assn ids ip \<and>* index_vertex_assn m mi \<and>* vid_assn k ki
     \<and>* vid_assn t ti \<and>* array_assn index_arc_assn buf bp)
    (hint_fill_impl ep ip mi ki ti bp)
    (\<lambda>p. array_assn index_arc_assn (hinted_arcs es ids) p \<and>* array_assn index_arc_assn es ep
     \<and>* array_assn index_vertex_assn ids ip \<and>* index_vertex_assn m mi \<and>* vid_assn k ki \<and>* vid_assn t ti
       \<and>* invalid_assn (array_assn index_arc_assn) buf bp)"
  apply (rule cons_rule[OF hint_fill_llvm[OF assms, unfolded hn_ctxt_def]])
   apply (simp add: sep_conj_ac)
  by (auto simp: entails_lift_extract_simps pred_lift_extract_simps sep_conj_exists sep_conj_ac)

text \<open>The consumer may be either native entry. Its postcondition can retain
  its returned result structure and a separate caller-owned output pointer.\<close>
lemma replay_then_consume:
  fixes consume
  assumes len: "m=length es" "0<m" "k=length ids" "t=m+k" "t<max_snat 64" "length buf=t"
    and consumer: "\<And>p. llvm_htriple
      (P \<and>* array_assn index_arc_assn (hinted_arcs es ids) p \<and>* vid_assn t ti)
      (consume p) (\<lambda>r. Q r \<and>* array_assn index_arc_assn (hinted_arcs es ids) p \<and>* vid_assn t ti)"
  shows "llvm_htriple
    (($$ ''call'' 1) \<and>* ($$ ''call'' 1) \<and>* ($lift_acost (row_loop_cost t hint_charge)) \<and>* array_assn index_arc_assn es ep
     \<and>* array_assn index_vertex_assn ids ip \<and>* index_vertex_assn m mi \<and>* vid_assn k ki
     \<and>* vid_assn t ti \<and>* array_assn index_arc_assn buf bp \<and>* P)
    (doM { p \<leftarrow> ll_call (hint_fill_impl ep ip mi ki ti bp); ll_call (consume p) })
    (\<lambda>r. EXS p. Q r \<and>* array_assn index_arc_assn (hinted_arcs es ids) p
     \<and>* array_assn index_arc_assn es ep \<and>* array_assn index_vertex_assn ids ip
     \<and>* index_vertex_assn m mi \<and>* vid_assn k ki \<and>* vid_assn t ti
       \<and>* invalid_assn (array_assn index_arc_assn) buf bp)"
  unfolding ll_call_def
  supply [vcg_rules] = hint_fill_array[OF len] consumer
  by vcg

declare hint_index_impl_def [llvm_inline]
export_llvm hint_fill_impl is "mikan_hint_fill" file "../generated/mikan_hint_fill.ll"
end
