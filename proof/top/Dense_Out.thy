section \<open>One label per declared vertex\<close>
theory Dense_Out
  imports Public_Prog
begin

text \<open>The dense result: \<open>albf_solve\<close> returns the reachable vertices in increasing order with their
  distances; filling two arrays of the declared vertex count from them gives the dense answer of
  the same input.\<close>

lemma dense_of_sparse:
  assumes c: "sparse_correct n es s (Sparse_Distances (zip vs ds))" and l: "length vs = length ds"
  shows "distinct vs" "\<forall>v\<in>set vs. v < n"
    "sssp_correct n es s (Distances (map (map_of (zip vs ds)) [0..<n]))"
proof -
  have keys: "map fst (zip vs ds) = vs" using l by simp
  have C: "\<not> reachable_negative_cycle es s" "distinct vs" "set vs = {v. reachable es s v}"
      "\<And>v d. (v, d) \<in> set (zip vs ds) \<Longrightarrow> v < n \<and> is_distance es s v d \<and> in_int64 d"
    using c keys unfolding sparse_correct_def by auto
  show "distinct vs" by (rule C(2))
  show "\<forall>v\<in>set vs. v < n"
  proof
    fix v assume "v \<in> set vs"
    then obtain i where i: "i < length vs" "vs ! i = v" by (auto simp: in_set_conv_nth)
    have "(v, ds ! i) \<in> set (zip vs ds)" using i l by (metis in_set_zip fst_conv snd_conv)
    then show "v < n" using C(4) by blast
  qed
  have point: "case map_of (zip vs ds) v of None \<Rightarrow> \<not> reachable es s v
      | Some d \<Rightarrow> is_distance es s v d \<and> in_int64 d" for v
  proof (cases "map_of (zip vs ds) v")
    case None
    then have "v \<notin> set vs" using l by (simp add: map_of_zip_is_None)
    then show ?thesis using None C(3) by simp
  next
    case (Some d)
    then have "(v, d) \<in> set (zip vs ds)" by (rule map_of_SomeD)
    then show ?thesis using Some C(4) by simp
  qed
  show "sssp_correct n es s (Distances (map (map_of (zip vs ds)) [0..<n]))"
    using C(1) point by (simp add: sssp_correct_def)
qed

text \<open>A vertex ID below \<open>2^63\<close> is also an array index: the word is the same.\<close>

definition index_of_vertex :: "nat \<Rightarrow> (nat, ecost) nrest" where
  "index_of_vertex x = doN { ASSERT (x < max_snat 64); RETURN x }"

lemma index_of_vertex_rule[sepref_fr_rules]:
  "(\<lambda>x. return x, index_of_vertex) \<in> (unat_assn' TYPE(64))\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding index_of_vertex_def
  supply [simp] = in_br_conv unat_rel_def unat.rel_def snat_rel_def snat.rel_def snat_invar_def
  apply sepref_to_hoare
  apply vcg
  apply (simp add: snat_eq_unat msb_unat_big max_snat_def sep_algebra_simps)
  unfolding ENTAILS_def by (metis entails_intro_GC sep_conj_commute)

definition dense_fill :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list \<times> bool list, ecost) nrest" where
  "dense_fill n k vs ds = doN {
     lab \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 n;
     fin \<leftarrow> mop_array_new bool1_assn False n;
     for_loop 0 k (\<lambda>i (lab, fin). doN {
       v \<leftarrow> mop_array_nth vs i;
       d \<leftarrow> mop_array_nth ds i;
       vi \<leftarrow> index_of_vertex v;
       ASSERT (vi < n);
       lab \<leftarrow> mop_array_upd lab vi d;
       fin \<leftarrow> mop_array_upd fin vi True;
       RETURN (lab, fin)
     }) (lab, fin)
   }"

abbreviation dense_decode :: "nat \<Rightarrow> int list \<times> bool list \<Rightarrow> int option list" where
  "dense_decode n r \<equiv> map (\<lambda>v. if snd r ! v then Some (fst r ! v) else None) [0..<n]"

lemma dense_fill_correct:
  assumes k: "length vs = k" "length ds = k" "k < max_snat 64" and n: "n < max_snat 64"
    and vs: "distinct vs" "\<forall>v\<in>set vs. v < n"
  shows "dense_fill n k vs ds \<le> SPECT (emb (\<lambda>r. dense_decode n r = map (map_of (zip vs ds)) [0..<n])
    (ecredits (2 * n + 20 * k + 30)))"
proof -
  let ?m = "\<lambda>i. map_of (zip (take i vs) (take i ds))"
  let ?I = "\<lambda>i (lab, fin). length lab = n \<and> length fin = n \<and> (\<forall>v<n. fin ! v \<longleftrightarrow> v \<in> set (take i vs))
    \<and> (\<forall>v<n. fin ! v \<longrightarrow> Some (lab ! v) = ?m i v)"
  let ?C = "mop_array_nth_cost + mop_array_nth_cost + mop_array_upd_cost + mop_array_upd_cost"
  have mx: "v < max_snat 64" if "v \<in> set vs" for v using vs(2) that n by fastforce
  have loop: "for_loop 0 k (\<lambda>i (lab, fin). doN {
       v \<leftarrow> mop_array_nth vs i;
       d \<leftarrow> mop_array_nth ds i;
       vi \<leftarrow> index_of_vertex v;
       ASSERT (vi < n);
       lab \<leftarrow> mop_array_upd lab vi d;
       fin \<leftarrow> mop_array_upd fin vi True;
       RETURN (lab, fin)
     }) (replicate n 0, replicate n False) \<le> SPECT (emb (?I k) (lift_acost (row_loop_cost k ?C)))"
  proof (rule row_loop_rule[OF k(3), where I="?I"])
    show "?I 0 (replicate n 0, replicate n False)" by simp
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i st assume i: "i < k" and I: "?I i st"
    obtain lab fin where st: "st = (lab, fin)" by (cases st)
    have Is: "length lab = n" "length fin = n" "\<forall>v<n. fin ! v \<longleftrightarrow> v \<in> set (take i vs)"
      "\<forall>v<n. fin ! v \<longrightarrow> Some (lab ! v) = ?m i v" using I unfolding st prod.case by blast+
    have il: "i < length vs" "i < length ds" using i k by simp_all
    have vin: "vs ! i \<in> set vs" using il by simp
    have vn: "vs ! i < n" using vs(2) vin by blast
    have fresh: "vs ! i \<notin> set (take i vs)"
      using vs(1) il by (auto simp: in_set_conv_nth nth_eq_iff_index_eq)
    have tk: "take (Suc i) vs = take i vs @ [vs ! i]" "take (Suc i) ds = take i ds @ [ds ! i]"
      using il by (simp_all add: take_Suc_conv_app_nth)
    have mS: "?m (Suc i) w = (if w = vs ! i then Some (ds ! i) else ?m i w)" for w
    proof -
      have "length (take i vs) = length (take i ds)" using k by simp
      then have "zip (take (Suc i) vs) (take (Suc i) ds) = zip (take i vs) (take i ds) @ [(vs ! i, ds ! i)]"
        unfolding tk by simp
      moreover have "?m i (vs ! i) = None" using fresh k by (simp add: map_of_zip_is_None)
      ultimately show ?thesis by (auto simp: map_add_def map_of_append split: option.splits)
    qed
    have post: "?I (Suc i) (lab[vs ! i := ds ! i], fin[vs ! i := True])"
      using Is vn mS tk(1) by (auto simp: nth_list_update)
    show "(case st of (lab, fin) \<Rightarrow> doN {
       v \<leftarrow> mop_array_nth vs i;
       d \<leftarrow> mop_array_nth ds i;
       vi \<leftarrow> index_of_vertex v;
       ASSERT (vi < n);
       lab \<leftarrow> mop_array_upd lab vi d;
       fin \<leftarrow> mop_array_upd fin vi True;
       RETURN (lab, fin)
     }) \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding st prod.case mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def index_of_vertex_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb_leI, (use post in simp; fail),
          (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use il vn mx[OF vin] Is in simp; fail))+
      done
  qed
  have final: "dense_decode n r = map (map_of (zip vs ds)) [0..<n]" if "?I k r" for r
  proof -
    obtain lab fin where r: "r = (lab, fin)" by (cases r)
    have Is: "\<forall>v<n. fin ! v \<longleftrightarrow> v \<in> set vs" "\<forall>v<n. fin ! v \<longrightarrow> Some (lab ! v) = map_of (zip vs ds) v"
      using that k unfolding r prod.case by simp_all
    have none: "map_of (zip vs ds) v = None" if "v \<notin> set vs" for v using that k by (simp add: map_of_zip_is_None)
    have e: "(if fin ! v then Some (lab ! v) else None) = map_of (zip vs ds) v" if "v < n" for v
      using Is that none[of v] by (cases "fin ! v") auto
    show ?thesis unfolding r fst_conv snd_conv by (rule map_cong[OF refl]) (use e in simp)
  qed
  have loop2: "for_loop 0 k (\<lambda>i (lab, fin). doN {
       v \<leftarrow> mop_array_nth vs i;
       d \<leftarrow> mop_array_nth ds i;
       vi \<leftarrow> index_of_vertex v;
       ASSERT (vi < n);
       lab \<leftarrow> mop_array_upd lab vi d;
       fin \<leftarrow> mop_array_upd fin vi True;
       RETURN (lab, fin)
     }) (replicate n 0, replicate n False)
    \<le> SPECT (emb (\<lambda>r. dense_decode n r = map (map_of (zip vs ds)) [0..<n]) (ecredits (20 * k + 3)))"
    apply (rule spec_to_credits[OF order.trans[OF loop SPECT_emb_mono[OF final]]])
    apply (all \<open>(simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def; fail)?\<close>)
    by (simp only: credit_sums; simp)
  show ?thesis unfolding dense_fill_def mop_array_new_def mop_list_init_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop2])
    apply ((rule emb_leI, (simp; fail), (credits_sum3, simp add: credit_sums))
      | (use n in \<open>simp add: Autoref_Tagging.PROTECT_def\<close>; fail))+
    done
qed

subsection \<open>Refinement to LLVM\<close>

sepref_register index_of_vertex

sepref_def dense_fill_impl is "uncurry3 dense_fill"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn index_vertex_assn)\<^sup>k *\<^sub>a light_kbuf\<^sup>k
      \<rightarrow>\<^sub>a light_kbuf \<times>\<^sub>a array_assn bool1_assn"
  unfolding dense_fill_def for_loop_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

lemmas dense_fill_impl_correct =
  llvm_costed_refinement[OF dense_fill_impl.refine[to_hnr, unfolded APP_def] dense_fill_correct]

definition [llvm_code]: "dense_fill_into n k vs ds out \<equiv> doM {
    r \<leftarrow> dense_fill_impl n k vs ds;
    ll_store r out
  }"

lemmas dense_fill_into_correct = store_refined_result[OF dense_fill_impl_correct, folded dense_fill_into_def]

declare dense_fill_impl_def[llvm_inline]

export_llvm dense_fill_into is "albf_dense_fill" file "../generated/albf_dense_fill.ll"

end
