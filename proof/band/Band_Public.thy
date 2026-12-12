section \<open>Band shortest paths from the original unbounded edge list\<close>
theory Band_Public
  imports Band_Rows "Mikan_Adaptive.Staged_Public"
begin

text \<open>The public band solver is the public staged solver with the band correction oracle in
  place of the staged one. Scaling, compaction, the residue scan and the final Dijkstra pass
  are shared; only the oracle and the definitions that name it are new.\<close>

context staged_sssp
begin

abbreviation "band_tagged c \<equiv> (band_correct c,Call V (4*N) [])"

lemma band_sound: "band_tagged c=(Some p,t) \<Longrightarrow> feasible H.G.E c V p"
  using band_oracle_sound by (simp add: E)
lemma band_complete: "restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v)\<in>H.G.E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(band_tagged c)\<noteq>None"
  using band_oracle_complete by (simp add: E)

definition band_answer where "band_answer=(case fst(compact_integer_graph.result H.input N W w T band_tagged) of
    None \<Rightarrow> Some Negative_Cycle | Some p \<Rightarrow> map_option (Distances o map Some) (H.finish_heap p))"

theorem band_sssp_correct:
  obtains r where "band_answer=Some r"
    "(case r of Negative_Cycle \<Rightarrow> reachable_negative_cycle H.input 0 | Overflow \<Rightarrow> False
      | Distances ds \<Rightarrow> \<not>reachable_negative_cycle H.input 0 \<and> length ds=N \<and>
       (\<forall>v<N. \<exists>x. ds!v=Some x \<and> is_distance H.input 0 v x))"
proof -
  let ?run="compact_integer_graph.result H.input N W w T band_tagged"
  show thesis
  proof (cases "fst ?run")
    case None
    have "reachable_negative_cycle H.input 0"
      by (rule H.G.original_distances(1)[where correct=band_tagged]; (rule band_sound | rule band_complete | fact None | assumption)+)
    then show thesis using None by (intro that[of Negative_Cycle]) (simp_all add: band_answer_def)
  next
    case (Some p)
    have nz: "0\<le>z" if edge: "(u,v,z)\<in>set(map (residue_graph.tilt p H.G.a) H.input)" for u v z
      by (rule H.G.final_lengths[where correct=band_tagged]; (rule band_sound | rule band_complete | fact Some | fact edge | assumption)+)
    obtain xs where res: "H.finish_heap p=Some xs" "length xs=N" "\<not>reachable_negative_cycle H.input 0"
       "\<And>v. v<N \<Longrightarrow> is_distance H.input 0 v (xs!v)" by (rule H.finish_heap_exact[OF nz]; blast)
    show thesis by (rule that[of "Distances(map Some xs)"]) (use res in \<open>simp_all add: band_answer_def Some\<close>)
  qed
qed

end

definition band_core_answer where "band_core_answer cs n w=(let st=row_offsets n cs; dest=row_heads n cs; ids=row_ids n cs;
   raw=map ((!) (weights cs)) (ids True); H=Suc(bits n);
   (h,T)=row_certificate H H (arcs n (st True) (dest True) raw)
  in staged_sssp.band_answer n st dest ids (tails cs) (targets cs) (weight_bound cs) raw w T)"
definition band_public where "band_public n A s=(if word_input n A s then
   (case dfs_data.dfs (erase_weights A) s of None \<Rightarrow> None | Some (_,seen,ord) \<Rightarrow>
     (let ns=rev seen; cs=weighted_records A ns in map_option (compact_graph.restore n ns)
           (band_core_answer cs (length ns) (\<lambda>i j. least_weight A (ns!i) (ns!j))))) else None)"

context unbounded_compaction
begin

interpretation D: compact_graph n "erase_weights A" source ns "records ns" by (rule records_rep[OF ns reached])

theorem band_public_core:
  obtains r where "band_core_answer C (length ns) edgeweight=Some r"
    "word_result (length ns) C 0 r"
proof -
  let ?n="length ns" and ?f="tails C" and ?t="targets C" and ?w="weights C"
  let ?st="row_offsets ?n C" and ?to="row_heads ?n C" and ?eid="row_ids ?n C"
  let ?raw="map ((!) ?w) (?eid True)" and ?B="weight_bound C"
  have nz: "0<?n" using ns by simp
  have facts: "fst(C!i)<?n \<and> fst(snd(C!i))<?n" if i: "i<length C" for i
  proof -
    obtain u v z where pair: "C!i=(u,v,z)" by (cases "C!i")
    have mem: "(u,v,z)\<in>set C" using nth_mem[OF i] by (simp only: pair)
    obtain x where arc: "(u,v,x)\<in>set(records ns)" using mem[unfolded arc_rep] by blast
    show ?thesis using D.lift_edge[OF arc] by (simp only: pair fst_conv snd_conv; blast)
  qed
  interpret F: adjacency ?n ?f ?t by unfold_locales (use facts in auto)
  interpret B: adjacency ?n ?t ?f by unfold_locales (use facts in auto)
  have forward: "?st True=F.st" "?to True=F.dest" "?eid True=F.ids" and
    backward: "?st False=B.st" "?to False=B.dest" "?eid False=B.ids"
    by (simp_all add: row_offsets_def row_heads_def row_ids_def)
  interpret G: word_rows ?n ?st ?to ?eid ?f ?t
  proof
    show "0<?n" by fact
    show "length ?t=length ?f" by simp
    show "length(?st out)=Suc ?n" "sorted(?st out)" "?st out!?n=length(?to out)" "length(?eid out)=length(?to out)"
      for out by (cases out; simp_all only: forward backward F.layout B.layout)+
    show "?to out!i<?n \<and> ?eid out!i<length ?f" if "i<length(?to out)" for out i
      using that F.heads[of i] B.heads[of i] by (cases out; simp_all add: forward backward)
    show "(?f!(?eid out!i),?t!(?eid out!i))=(if out then (u,?to out!i) else (?to out!i,u))"
      if u: "u<?n" and i: "i\<in>set(out_edges(?st out) u)" for out u i
      using i F.member[OF u, of i] B.member[OF u, of i] by (cases out; simp_all only: forward backward if_True if_False; blast)
    show "(let u=if out then ?f!i else ?t!i in u<?n \<and> (\<exists>e\<in>set(out_edges(?st out) u). ?eid out!e=i))"
      if i: "i<length ?f" for out i
      using F.covers[OF i] B.covers[of i] facts[of i] i by (cases out; simp_all add: forward backward Let_def)
  qed
  have heads: "\<forall>e<length F.dest. F.dest!e<?n" by (intro allI impI, drule F.heads, erule conjunct1)
  have count: "length ?raw=length F.dest" by (simp add: forward)
  have rows: "csr ?n (?st True) (?to True) ?raw"
    unfolding csr_def forward by (intro conjI; (rule F.layout | rule count[unfolded forward] | rule heads))
  let ?es="arcs ?n (?st True) (?to True) ?raw"
  have costs: "set ?es=set C"
  proof (intro set_eqI)
    fix a :: arc obtain u v z where a: "a=(u,v,z)" by (cases a)
    show "(a\<in>set ?es)=(a\<in>set C)"
    proof
      assume "a\<in>set ?es"
      then obtain i where i: "u<?n" "i\<in>set(out_edges(?st True) u)" "v=?to True!i" "z=?raw!i"
        by (simp only: a in_arcs; blast)
      have b: "i<length(?to True)" by (rule out_edges_bound[OF rows i(1,2)])
      have ix: "?eid True!i<length C" using F.heads[of i] b by (simp add: forward)
      have xy: "?f!(?eid True!i)=u" "?t!(?eid True!i)=v" using G.row[OF i(1,2)] by (simp_all add: i)
      have w: "z=?w!(?eid True!i)" using i(4) b by (simp add: forward)
      obtain x y t where e: "C!(?eid True!i)=(x,y,t)" by (cases "C!(?eid True!i)")
      have "a=C!(?eid True!i)" using xy w by (simp add: a e ix)
      then show "a\<in>set C" using nth_mem[OF ix] by simp
    next
      assume "a\<in>set C" then obtain i where i: "i<length C" "C!i=a" by (auto simp: in_set_conv_nth)
      have uv: "?f!i=u" "?t!i=v" "?w!i=z" using i by (simp_all add: a)
      have u: "u<?n" using i facts[OF i(1)] by (simp add: a)
      obtain e where e: "e\<in>set(out_edges(?st True) u)" "?eid True!e=i" using F.covers[of i] i(1) uv(1) by (simp only: forward length_map; blast)
      have b: "e<length(?to True)" by (rule out_edges_bound[OF rows u e(1)])
      show "a\<in>set ?es" unfolding a in_arcs
        using u e uv b G.row[OF u e(1)] by (intro exI[of _ e]; simp add: forward)
    qed
  qed
  have walks: "\<And>u p v. SSSP_Spec.walk ?es u p v=SSSP_Spec.walk C u p v" by (rule same_arc_walk[OF costs])
  obtain h T where scan: "row_certificate (Suc(bits ?n)) (Suc(bits ?n)) ?es=(h,T)" by (cases "row_certificate (Suc(bits ?n)) (Suc(bits ?n)) ?es")
  interpret S: staged_sssp ?n ?st ?to ?eid ?f ?t ?B ?raw edgeweight T
  proof (rule staged_sssp.intro[OF G.word_rows_axioms], rule residue_csr.intro, rule compact_integer_graph.intro)
    show "0<?n" by fact
    show "0<?B" by (rule weight_extent)
    show "u<?n \<and> v<?n \<and> z=edgeweight u v \<and> -int ?B\<le>z" if a: "(u,v,z)\<in>set ?es" for u v z
    proof -
      obtain x where x: "(u,v,x)\<in>set(records ns)" "z=edgeweight u v" using a[unfolded costs] arc_rep by blast
      show ?thesis using D.lift_edge[OF x(1)] weight_extent(2)[OF a[unfolded costs]] x(2) by blast
    qed
    show "reachable ?es 0 i" if "i<?n" for i using compact_live[OF that] by (simp only: reachable_def walks)
    show "residue_csr_axioms ?n (?st True) (?to True) ?raw" by (rule residue_csr_axioms.intro, rule rows)
  qed
  obtain r where r: "S.band_answer=Some r" "(case r of Negative_Cycle \<Rightarrow> reachable_negative_cycle ?es 0 | Overflow \<Rightarrow> False
      | Distances ds \<Rightarrow> \<not>reachable_negative_cycle ?es 0 \<and> length ds=?n \<and> (\<forall>v<?n. \<exists>x. ds!v=Some x \<and> is_distance ?es 0 v x))"
    by (rule S.band_sssp_correct; blast)
  have answer: "band_core_answer C ?n edgeweight=Some r" by (simp only: band_core_answer_def Let_def scan prod.case r)
  have ok: "word_result ?n C 0 r" using r(2) unfolding word_result_def reachable_negative_cycle_def reachable_def is_distance_def walks
    by (cases r; auto split: option.splits; metis option.inject)
  show thesis by (rule that[OF answer ok])
qed

end

theorem band_public_correct:
  "(\<exists>r. band_public n A s=Some r) \<longleftrightarrow> word_input n A s"
  "band_public n A s=Some r \<Longrightarrow> word_result n A s r"
proof -
  have ok: "\<exists>r. band_public n A s=Some r \<and> word_result n A s r" if valid: "word_input n A s"
  proof -
    interpret G: input_graph n "erase_weights A" s
      by unfold_locales (use valid in \<open>auto simp: wf_graph_def word_input_def erased_edge list_all_iff in_int64_def int64_min_def int64_max_def\<close>)
    obtain seen ord where run: "G.dfs=Some([],seen,ord)" and good: "G.dfs_inv([],seen,ord)" by (rule G.dfs_final)
    note g=G.dfs_reachable[OF good]
    interpret C: unbounded_compaction n A s "rev seen"
      by (rule unbounded_compaction.intro[OF G.input_graph_axioms], rule unbounded_compaction_axioms.intro)
         (use g in \<open>simp_all add: rev_nth last_conv_nth\<close>)
    obtain r where res: "band_core_answer C.C (length(rev seen)) C.edgeweight=Some r" "word_result (length(rev seen)) C.C 0 r" by (rule C.band_public_core; blast)
    have got: "band_public n A s=Some(compact_graph.restore n (rev seen) r)"
      by (simp only: band_public_def if_P[OF valid] run option.case prod.case Let_def res(1) option.map)
    show ?thesis using got C.restore_word[OF res(2)] by blast
  qed
  have fail: "band_public n A s=None" if "\<not>word_input n A s" using that by (simp add: band_public_def)
  show "(\<exists>r. band_public n A s=Some r) \<longleftrightarrow> word_input n A s" using ok fail by (cases "word_input n A s"; fastforce)
  show "band_public n A s=Some r \<Longrightarrow> word_result n A s r" using ok fail by (cases "word_input n A s"; fastforce)
qed
text \<open>Keep executable regression evaluations outside the proof of the public result.\<close>
ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms band_public_correct}) then ()
  else error "The public band SSSP theorem depends on an oracle"
\<close>

end
