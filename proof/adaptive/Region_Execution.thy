section \<open>Recursive staged execution with concrete labels\<close>
theory Region_Execution imports Region_Trial Computed_Layout begin

primrec solve_regions where
  "solve_regions order trial shape join 0 = (\<lambda>X d. NegCycle)"
| "solve_regions order trial shape join (Suc k) = (\<lambda>X incoming.
    let vs=order X; d=min incoming (4*length vs) in
    if vs=[] then Return [] else case trial vs of potential_ops.GNeg \<Rightarrow> NegCycle
      | potential_ops.GDone ys \<Rightarrow> Return ys | potential_ops.GMore \<Rightarrow>
        (if length vs\<le>16 \<or> d<2 then NegCycle
         else execute_layout order join (solve_regions order trial shape join k) (shape X d)))"

locale staged_region_solver =
  R: priced_recursion V "(!) mass" L plan +
  P: pot_ctx N st0 to0 eid0 st1 to1 eid1 cst mass 1 384 E c
  for V :: "nat set" and mass L plan N st0 to0 eid0 st1 to1 eid1 cst E c +
  fixes shape :: "nat set\<Rightarrow>nat\<Rightarrow>layout"
  assumes indices: "V\<subseteq>{..<N}"
    and layout: "\<And>X d. X\<subseteq>V \<Longrightarrow> X\<noteq>{} \<Longrightarrow> call_inv E c X d \<Longrightarrow> 2\<le>d \<Longrightarrow> d\<le>4*card X \<Longrightarrow>
        domain(shape X d)=X \<and> lawful E c d (shape X d) \<and> mset(requests(shape X d))=mset(fst(plan X d)) \<and>
        (\<forall>(B,e)\<in>set(requests(shape X d)). call_inv E c B e)"
begin

sublocale rows: signed_rows N st0 to0 eid0 cst E c
  by unfold_locales (rule P.csr0 | rule P.E0 | rule P.E0' | rule P.lowc | assumption)+

abbreviation "order_of \<equiv> sorted_list_of_set :: nat set\<Rightarrow>nat list"
abbreviation "run_regions \<equiv> solve_regions order_of (trial_region N st0 to0 eid0 cst) shape rows.combine"

theorem staged_region_answer:
  assumes X: "X\<subseteq>V" and d: "1\<le>incoming" "call_inv E c X incoming"
    and fuel: "R.G.vol X+incoming<k"
  shows "region_answer E c X (order_of X) (run_regions k X incoming)"
using assms proof (induction k arbitrary: X incoming)
  case 0 then show ?case by simp
next
  case (Suc k)
  let ?vs="order_of X"
  let ?d="min incoming (4*card X)"
  have f: "finite X" by (rule R.G.finite_sub[OF Suc.prems(1)])
  have order: "distinct ?vs" "set ?vs=X" "length ?vs=card X" using f by simp_all
  show ?case
  proof (cases "X={}")
    case True then show ?thesis by (simp add: region_answer_def valid_region_def)
  next
    case nonempty: False
    have vs: "?vs\<noteq>[]" "set ?vs\<subseteq>{..<N}" using order(2) nonempty Suc.prems(1) indices by auto
    have d: "1\<le>?d" using f nonempty Suc.prems(2) by (simp add: Suc_le_eq card_gt_0_iff)
    have inv: "call_inv E c X ?d" using Suc.prems(3) unfolding call_inv_def min_def by auto
    have vi: "call_inv E c (set ?vs) incoming" using Suc.prems(3) by (simp only: order)
    let ?trial="trial_region N st0 to0 eid0 cst ?vs"
    note init=P.trial_region_correct[OF order(1) vs(2,1) Suc.prems(2) vi]
    show ?thesis
    proof (cases ?trial)
      case GNeg then show ?thesis using init vs by (simp add: Let_def region_answer_def)
    next
      case (GDone ys) then show ?thesis using init vs order by (simp add: Let_def region_answer_def)
    next
      case more: GMore
      show ?thesis
      proof (cases "card X\<le>16 \<or> ?d<2")
        case True then show ?thesis using init vs order more by (auto simp: Let_def region_answer_def)
      next
        case big: False
        have two: "2\<le>?d" using big by arith
        let ?tr="shape X ?d"
        note sh=layout[OF Suc.prems(1) nonempty inv two min.cobounded2]
        obtain xs bill where pl: "plan X ?d=(xs,bill)" by (cases "plan X ?d")
        have eq: "set(requests ?tr)=set xs" using sh pl by (metis fst_conv set_mset_mset)
        have kids: "region_answer E c B (order_of B) (run_regions k B e)" if m: "(B,e)\<in>set(requests ?tr)" for B e
        proof -
          note b=R.node_budget(2)[OF Suc.prems(1) nonempty two min.cobounded2 pl m[unfolded eq]]
          have ci: "call_inv E c B e" using sh m by force
          have room: "R.G.vol B+e<k" using b Suc.prems(4) by linarith
          show ?thesis by (rule Suc.IH[OF _ _ ci room]) (use b in auto)
        qed
        have root: "domain ?tr=X" and ok: "lawful E c ?d ?tr" using sh by blast+
        have parent: "X\<subseteq>{..<N}" using Suc.prems(1) indices by blast
        have en: "distinct(order_of A) \<and> set(order_of A)=A" if "A\<subseteq>X" for A
          using finite_subset[OF that f] by simp
        note joined=rows.execute_layout_correct[where X=X and order=order_of, OF ok _ parent f inv d en kids]
        show ?thesis using joined[unfolded root, OF order_refl] big vs order more by (simp add: Let_def)
      qed
    qed
  qed
qed
end
end
