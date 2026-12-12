section \<open>The solver on the compact reachable graph\<close>
theory Compact_Solver
  imports Scaling_Model
begin

definition finish_labels :: "int list \<Rightarrow> shortest_path_result" where
  "finish_labels xs = (if list_all fits_signed_64_bits xs then Distances (map Some xs) else Overflow)"

lemma finish_labels_correct:
  assumes nc: "\<not> reachable_negative_cycle A s" and len: "length xs = n"
    and exact: "\<And>v. v < n \<Longrightarrow> is_shortest_distance A s v (xs ! v)"
  shows "correct_shortest_paths fits_signed_64_bits n A s (finish_labels xs)"
proof (cases "list_all fits_signed_64_bits xs")
  case True
  then have "fits_signed_64_bits (xs ! v)" if "v < n" for v
    using len that by (simp add: list_all_length)
  with True len nc exact show ?thesis by (simp add: correct_shortest_paths_def correct_distance_label_def finish_labels_def)
next
  case False
  then obtain v where "v < n" "\<not> fits_signed_64_bits (xs ! v)" using len by (auto simp: list_all_length)
  with exact nc False show ?thesis unfolding finish_labels_def correct_shortest_paths_def by auto
qed

definition drun where
  "drun n st to sc pr = while_option (\<lambda>s. snd (snd s) \<noteq> []) (dstep st to sc pr) (dstate0 n)"

lemma drun_final_unbounded:
  assumes pre: "nonnegative_csr n st to sc pr"
  obtains lab fin where "drun n st to sc pr = Some (lab, fin, [])"
    "dinv n st to sc pr (lab, fin, [])"
proof -
  let ?I = "dinv n st to sc pr"
  let ?g = "\<lambda>s::dstate. snd (snd s) \<noteq> []"
  let ?f = "dstep st to sc pr"
  let ?m = "\<lambda>s::dstate. length (snd (snd s)) + Dijkstra_Model.usum n st s"
  have step: "?I (?f s) \<and> ?m (?f s) < ?m s" if "?I s" "?g s" for s
  proof -
    obtain lab fin h where s: "s = (lab, fin, h)" by (cases s)
    have I: "?I (lab, fin, h)" and h: "h \<noteq> []" using that by (simp_all add: s)
    note d = dstep_correct_unbounded[OF pre I h]
    have "?m (?f (lab,fin,h)) < length h + Dijkstra_Model.usum n st (lab,fin,h)" using d(2,3) by linarith
    then show ?thesis using d(1) by (simp add: s)
  qed
  have wf: "wf {(t,s). (?I s \<and> ?g s) \<and> t = ?f s}"
    by (rule wf_subset[OF wf_measure[of ?m]]) (auto dest: step)
  note init = dinv_init_unbounded[OF pre]
  obtain s where run: "while_option ?g ?f (dstate0 n) = Some s"
    using wf_while_option_Some[OF wf, of "dstate0 n"] init step by blast
  have I: "?I s" using while_option_rule[of ?I ?g ?f] run init step by blast
  have h: "snd (snd s) = []" using while_option_stop[OF run] by simp
  show thesis using that run I h by (cases s) (auto simp: drun_def)
qed

lemmas drun_final = drun_final_unbounded[OF dpre_nonnegative]

context scaling_graph
begin

definition compact_solve :: "shortest_path_result option" where
  "compact_solve = (let r = scan_run N st0 to0 w0 order in
     if scan_ok N st0 to0 w0 r then Some (finish_labels (fst r))
     else case fst scaling of SBug \<Rightarrow> None | SNeg \<Rightarrow> Some Negative_Cycle
       | SPrice pr \<Rightarrow> map_option (\<lambda>(lab,fin,h). finish_labels
           (map (\<lambda>v. (lab ! v + pr ! v - pr ! 0) div 2 ^ shift) [0..<N]))
           (drun N st0 to0 sc pr))"

lemma compact_csr: "csr N st0 to0 w0"
  using csr0 h0 by (simp add: csr_def w0_def)

lemma reachable_incoming:
  assumes r: "reachable W 0 v" and nz: "v \<noteq> 0"
  shows "\<exists>u<N. \<exists>e\<in>set (out_edges st0 u). to0 ! e = v"
proof -
  obtain p where p: "is_arc_walk W 0 p v" using r unfolding reachable_def by blast
  have "p \<noteq> []" using p nz by auto
  then obtain q a b c where q: "p = q @ [(a,b,c)]" by (cases p rule: rev_cases) auto
  have "(a,b,c) \<in> set W" "b = v" using p by (auto simp: q walk_snoc_iff)
  then show ?thesis by (auto simp: in_arcs)
qed

theorem compact_solve_correct:
  assumes reach: "\<And>v. v < N \<Longrightarrow> reachable W 0 v"
  shows "\<exists>r. compact_solve = Some r \<and> correct_shortest_paths fits_signed_64_bits N W 0 r"
proof (cases "scan_ok N st0 to0 w0 (scan_run N st0 to0 w0 order)")
  case True
  let ?r = "scan_run N st0 to0 w0 order"
  have O: "set order \<subseteq> {0..<N}" unfolding order(2) by (intro subsetI) simp
  have into: "\<And>v. v < N \<Longrightarrow> v \<noteq> 0 \<Longrightarrow> \<exists>u<N. \<exists>e\<in>set (out_edges st0 u). to0 ! e = v"
    using reach reachable_incoming by blast
  note ex = scan_correct[OF compact_csr sizes(1) O into True]
  have "length (fst ?r) = N" using scan_run_inv[OF compact_csr sizes(1) O refl]
    by (simp add: scan_inv_def)
  then have "correct_shortest_paths fits_signed_64_bits N W 0 (finish_labels (fst ?r))"
    using finish_labels_correct[OF ex(2)] ex(1) by blast
  then show ?thesis using True by (simp add: compact_solve_def Let_def)
next
  case False
  note res = scaling_result[OF reach]
  show ?thesis
  proof (cases "fst scaling")
    case SBug then show ?thesis using res by simp
  next
    case SNeg then show ?thesis using res False by (simp add: compact_solve_def Let_def correct_shortest_paths_def)
  next
    case (SPrice pr)
    have pre: "dpre N st0 to0 sc pr" and sh: "shifted N st0 to0 sc pr w0 shift"
      and nc: "\<not> reachable_negative_cycle W 0" using res SPrice by simp_all
    obtain lab fin where run: "drun N st0 to0 sc pr = Some (lab,fin,[])"
      and I: "dinv N st0 to0 sc pr (lab,fin,[])" by (rule drun_final[OF pre])
    let ?d = "\<lambda>v. (lab ! v + pr ! v - pr ! 0) div 2 ^ shift"
    have exact: "is_shortest_distance W 0 v (?d v)" if v: "v < N" for v
    proof -
      have "fin ! v" using dijkstra_final(1)[OF pre I v] shifted.reach_iff[OF sh] reach[OF v] by blast
      then show ?thesis by (rule shifted.distance[OF sh dijkstra_final(2)[OF pre I v]])
    qed
    have "correct_shortest_paths fits_signed_64_bits N W 0 (finish_labels (map ?d [0..<N]))"
      by (rule finish_labels_correct[OF nc]) (simp_all add: exact)
    then show ?thesis using False SPrice run by (simp add: compact_solve_def Let_def)
  qed
qed

end

end
