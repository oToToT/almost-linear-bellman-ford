section \<open>Correctness and charged work for the same staged solver\<close>
theory Computed_Solver imports Region_Execution begin

context csr_regions
begin
context fixes j Q :: nat
  assumes s: "(2::nat)^Suc j\<le>L" "16\<le>L" "(2::nat)^Suc j=stage_cutoff L" "Q^2\<le>L"
    and signed: "pot_ctx N (st True) (to True) (eid True) (st False) (to False) (eid False) cst mass 1 384 E c"
begin

abbreviation "shapes X e \<equiv> csr_regions.staged_layout mass L N st to eid cst E c (e div 32) e arrange X j"
abbreviation "plans X e \<equiv> csr_regions.stage_plan mass L N st to eid cst E c (e div 32) e arrange X j Q"

lemma child_context:
  assumes B: "B\<subseteq>V" and e: "2\<le>e" "e\<le>4*card B"
  shows "csr_regions V mass L N st to eid cst E c e arrange"
proof -
  have fit: "e\<le>4*card V" using card_mono[OF G.finite_U B] e(2) by linarith
  show ?thesis
    apply (rule csr_regions.intro[OF G.recursion_axioms], rule csr_regions_axioms.intro)
    by (rule region | rule e(1) | rule fit | rule csr | rule degree | rule entries | rule arrange | assumption)+
qed

interpretation R: priced_recursion V "(!) mass" L plans
proof
  fix X e assume X: "X\<subseteq>V" "X\<noteq>{}" and e: "2\<le>e" "e\<le>4*card X"
  interpret B: csr_regions V mass L N st to eid cst E c "e div 32" e arrange by (rule child_context[OF X(1) e])
  show "plan_ok L G.vol X e (fst(plans X e)) (snd(plans X e))" by (rule B.computed_plan_ok[OF X s refl])
qed

interpretation A: staged_region_solver V mass L plans N "st True" "to True" "eid True" "st False" "to False" "eid False" cst E c shapes
proof (rule staged_region_solver.intro[OF R.priced_recursion_axioms signed], rule staged_region_solver_axioms.intro)
  show "V\<subseteq>{..<N}" by (rule region)
  fix X e assume X: "X\<subseteq>V" "X\<noteq>{}" and inv: "call_inv E c X e" and e: "2\<le>e" "e\<le>4*card X"
  interpret B: csr_regions V mass L N st to eid cst E c "e div 32" e arrange by (rule child_context[OF X(1) e])
  show "domain(shapes X e)=X \<and> lawful E c e (shapes X e) \<and> mset(requests(shapes X e))=mset(fst(plans X e)) \<and>
      (\<forall>(C,k)\<in>set(requests(shapes X e)). call_inv E c C k)" by (rule B.produced_layout[OF X inv s refl])
qed

theorem computed_region_solver:
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and inv: "call_inv E c X incoming" and d: "1\<le>incoming" "incoming\<le>4*card V"
  defines "k\<equiv>Suc(G.vol X+incoming)"
  shows "region_answer E c X (sorted_list_of_set X) (A.run_regions k X incoming)"
    "\<exists>b. plan_cost plans L G.vol k X incoming=Some b \<and> real b\<le>3*800544*real(G.vol X)*(real L)^2"
  unfolding k_def by (rule A.staged_region_answer[OF X(1) d(1) inv]; simp) (rule R.quadratic_budget[OF X d])

end
end
end
