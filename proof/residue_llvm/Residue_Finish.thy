section \<open>Signed residue answers from the generated final heap\<close>
theory Residue_Finish imports Residue_Word "Mikan_Verified.Dijkstra" "Mikan_Residue.Residue_Cost" begin

unbundle bit_operations_syntax

context residue_csr
begin

theorem residue_dijkstra_correct:
  assumes dp: "dpre n st to scaled (price p)"
  shows "dijkstra_prog n st to scaled (price p) \<le> SPECT
    (emb (\<lambda>(lab,fin). length lab=n \<and> length fin=n \<and> \<not>reachable_negative_cycle input 0 \<and>
       (\<forall>v<n. fin!v \<and> is_shortest_distance input 0 v
          (let q=(lab!v+p v-p 0) div G.a in q-((q-(T v-T 0)) AND mask G.saved))))
      (lift_acost (dijkstra_cost n (length to))))"
proof -
  interpret R: residue_graph input n T p G.a G.g by (rule G.residue_model)
  have pre: "nonnegative_csr n st to scaled (price p)" by (rule dpre_nonnegative[OF dp])
  have nz: "0\<le>z" if "(u,v,z)\<in>set R.rs" for u v z
    using rarcs_props_unbounded[OF pre that[folded heap_lengths]] by blast
  have no: "\<not>reachable_negative_cycle input 0" by (rule R.original_cycles[OF nz G.src])
  have reach: "reachable R.rs 0 v" if v: "v<n" for v
  proof -
    obtain path where w: "is_arc_walk input 0 path v" using G.reach[OF v] by (auto simp: reachable_def)
    then show ?thesis unfolding reachable_def using R.forward[OF w] by blast
  qed
  have post: "(case z of (lab,fin) \<Rightarrow> length lab=n \<and> length fin=n \<and>
      \<not>reachable_negative_cycle input 0 \<and> (\<forall>v<n. fin!v \<and> is_shortest_distance input 0 v
        (let q=(lab!v+p v-p 0) div G.a in q-((q-(T v-T 0)) AND mask G.saved))))"
    if raw: "dijkstra_post n st to scaled (price p) z" for z
  proof -
    obtain lab fin where z: "z=(lab,fin)" by (cases z)
    have len: "length lab=n" "length fin=n" and res: "\<forall>v<n. (fin!v=reachable R.rs 0 v) \<and>
                (fin!v \<longrightarrow> is_shortest_distance R.rs 0 v (lab!v))" using raw by (simp_all add: z heap_lengths)
    have each: "fin!v \<and> is_shortest_distance input 0 v (let q=(lab!v+p v-p 0) div G.a in q-((q-(T v-T 0)) AND mask G.saved))"
      if v: "v<n" for v
    proof -
      have f: "fin!v" using res reach[OF v] v by blast
      have dist: "is_shortest_distance R.rs 0 v (lab!v)" using res f v by blast
      show ?thesis using R.residue_distance[OF nz G.src dist] f
        by (simp add: R.decode_remainder Let_def take_bit_eq_mask[symmetric] take_bit_eq_mod)
    qed
    show ?thesis using len no each by (simp only: z prod.case; blast)
  qed
  show ?thesis by (rule order.trans[OF dijkstra_correct[OF dp] SPECT_emb_mono], rule post)
qed

lemmas residue_heap_llvm = llvm_costed_refinement[OF
    dijkstra_impl.refine[to_hnr, unfolded APP_def] residue_dijkstra_correct]

end

lemmas recover_word_llvm = llvm_costed_refinement[OF
    recover_word_impl.refine[to_hnr, unfolded APP_def] recover_word_correct]

end
