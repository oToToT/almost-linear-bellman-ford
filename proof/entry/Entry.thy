section \<open>Checked entry points\<close>
theory Entry
  imports "Mikan_Top.Solver_Export" Sparse_Probe_Output Ordered_Probe
begin

text \<open>The two exported functions take any edge array, vertex count and source. They check the
  input themselves: a source below the vertex count, fewer than \<open>2^50\<close> edges, and edges whose
  endpoints are vertices. On valid input they return the answer of the solver, sparse or one
  label per vertex; otherwise a status that names the failed check. The theorems
  at the end cover every input, and the credits they need depend only on the edge and vertex
  counts.\<close>

subsection \<open>Two views of an edge array\<close>

text \<open>The probe reads vertex IDs as signed words, the solver as unsigned ones; below \<open>2^63\<close> the
  same word represents the same number either way.\<close>

lemma word_unat_snat:
  fixes w :: "64 word"
  assumes x: "x < 2 ^ 63"
  shows "(w, x) \<in> unat_rel \<longleftrightarrow> (w, x) \<in> snat_rel"
proof -
  have "unat w = x \<longleftrightarrow> snat w = x \<and> snat_invar w"
  proof
    assume u: "unat w = x"
    have i: "snat_invar w" using u x by (simp add: snat_invar_def msb_unat_big)
    then show "snat w = x \<and> snat_invar w" using u snat_eq_unat(2)[OF i] by simp
  next
    assume "snat w = x \<and> snat_invar w"
    then show "unat w = x" using snat_eq_unat(2)[of w] by simp
  qed
  then show ?thesis by (auto simp: unat_rel_def snat_rel_def unat.rel_def snat.rel_def in_br_conv)
qed

definition small_arcs :: "arc list \<Rightarrow> bool" where
  "small_arcs es \<longleftrightarrow> (\<forall>(u, v, w) \<in> set es. u < 2 ^ 63 \<and> v < 2 ^ 63)"

lemma arcs_as_probe:
  assumes small: "small_arcs es"
  shows "array_assn index_arc_assn es = array_assn probe_arc_assn es"
proof -
  let ?R1 = "unat_rel' TYPE(64) \<times>\<^sub>r unat_rel' TYPE(64) \<times>\<^sub>r sint_rel' TYPE(64)"
  let ?R2 = "snat_rel' TYPE(64) \<times>\<^sub>r snat_rel' TYPE(64) \<times>\<^sub>r sint_rel' TYPE(64)"
  have elem: "(c, e) \<in> ?R1 \<longleftrightarrow> (c, e) \<in> ?R2" if "e \<in> set es" for c e
  proof -
    obtain u v w where e: "e = (u, v, w)" by (cases e)
    have uv: "u < 2 ^ 63" "v < 2 ^ 63" using small that e by (auto simp: small_arcs_def)
    obtain c1 c2 c3 where c: "c = (c1, c2, c3)" by (cases c)
    show ?thesis unfolding e c using word_unat_snat[OF uv(1)] word_unat_snat[OF uv(2)] by auto
  qed
  have lr: "(b, es) \<in> \<langle>?R1\<rangle>list_rel \<longleftrightarrow> (b, es) \<in> \<langle>?R2\<rangle>list_rel" for b
  proof -
    have E: "(b ! i, es ! i) \<in> ?R1 \<longleftrightarrow> (b ! i, es ! i) \<in> ?R2" if "i < length es" for i
      using elem[OF nth_mem[OF that]] .
    show ?thesis unfolding list_rel_def using E by (auto simp: list_all2_conv_all_nth)
  qed
  have p1: "is_pure index_arc_assn" "is_pure probe_arc_assn" by solve_constraint+
  show ?thesis
    unfolding pure_array_assn_alt[OF p1(1)] pure_array_assn_alt[OF p1(2)]
    by (simp add: hr_comp_def lr fun_eq_iff)
qed

subsection \<open>The input check\<close>

lemma atom_le_entry:
  "Abstract_Cost.cost ''icmp_ule'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''icmp_ult'' (1::enat) \<le> ecredits 1"
  by (rule cost_one_le_ecredits; simp add: llvm_currencies_def)+

method credits_sum4 = (rule ecredits_trans, (rule ecredits_sum_le | rule order_refl | rule zero_le_ecredits
  | rule atom_le_ecredits | rule atom_le_ecredits3 | rule atom_le_entry
  | (rule lift_le_ecredits, (simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def; fail)))+)

lemma below_2_64: "(n::nat) < 18446744073709551616 \<longleftrightarrow> n \<le> 18446744073709551615"
  by arith

definition input_ok :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool" where
  "input_ok n es src \<longleftrightarrow> n < 2 ^ 64 \<and> src < n \<and> length es < 2 ^ 50 \<and> valid_input_graph n es"

text \<open>Status 0: valid input. 3: the source is not a vertex. 5: too many edges. 4: an edge with an
  endpoint outside the graph. The solver returns 0 (distances), 1 (negative cycle) or 2 (overflow);
  the dense entry returns 6 when the answer is distances but the vertex count is \<open>2^63\<close> or more.
  The vertex count arrives as a 64-bit word, so its check never fails at run time.\<close>

definition check_status :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat" where
  "check_status n es src = (if \<not> (n < 2 ^ 64 \<and> src < n) then 3 else if 2 ^ 50 \<le> length es then 5
     else if valid_input_graph n es then 0 else 4)"

lemma check_status_ok: "check_status n es src = 0 \<longleftrightarrow> input_ok n es src"
  by (auto simp: check_status_def input_ok_def)

definition valid_step :: "(nat \<times> nat \<times> int) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> (bool, ecost) nrest" where
  "valid_step es n i ok = doN {
     (u, v, w) \<leftarrow> mop_array_nth es i;
     a \<leftarrow> SPECc2 ''icmp_ult'' (<) u n;
     b \<leftarrow> SPECc2 ''icmp_ult'' (<) v n;
     c \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) (-9223372036854775808) w;
     d \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) w 9223372036854775807;
     ab \<leftarrow> SPECc2 ''and'' (\<and>) a b;
     cd \<leftarrow> SPECc2 ''and'' (\<and>) c d;
     x \<leftarrow> SPECc2 ''and'' (\<and>) ab cd;
     SPECc2 ''and'' (\<and>) ok x
   }"

definition validate :: "(nat \<times> nat \<times> int) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "validate es m n src = doN {
     sn \<leftarrow> SPECc2 ''icmp_ule'' (\<le>) n (unat_const TYPE(64) 18446744073709551615);
     ss \<leftarrow> SPECc2 ''icmp_ult'' (<) src n;
     ok \<leftarrow> SPECc2 ''and'' (\<and>) sn ss;
     MIf ok (doN {
         sm \<leftarrow> SPECc2 ''icmp_slt'' (<) m 1125899906842624;
         MIf sm (doN {
             e \<leftarrow> for_loop 0 m (valid_step es n) True;
             MIf e (RETURN 0) (RETURN 4)
           }) (RETURN 5)
       }) (RETURN 3)
   }"

lemma valid_input_graph_take_Suc:
  assumes "i < length es"
  shows "valid_input_graph n (take (Suc i) es) \<longleftrightarrow> valid_input_graph n (take i es)
    \<and> (case es ! i of (u, v, w) \<Rightarrow> u < n \<and> v < n \<and> fits_signed_64_bits w)"
  using assms by (auto simp: valid_input_graph_def take_Suc_conv_app_nth split: prod.splits)

lemma validate_correct:
  assumes m: "m = length es" "m < max_snat 64"
  shows "validate es m n src \<le> SPECT (emb (\<lambda>c. c = check_status n es src) (ecredits (20 * m + 20)))"
proof -
  let ?I = "\<lambda>i ok. ok \<longleftrightarrow> valid_input_graph n (take i es)"
  let ?C = "mop_array_nth_cost + Abstract_Cost.cost ''icmp_ult'' (2::nat) + Abstract_Cost.cost ''icmp_sle'' 2
    + Abstract_Cost.cost ''and'' 4"
  have loop: "for_loop 0 m (valid_step es n) True \<le> SPECT (emb (?I m) (lift_acost (row_loop_cost m ?C)))"
  proof (rule row_loop_rule[OF m(2), where I="?I"])
    show "?I 0 True" by (simp add: valid_input_graph_def)
    show "wfR2 ?C" by (simp add: wfR2_add)
  next
    fix i ok assume i: "i < m" and I: "?I i ok"
    obtain u v w where e: "es ! i = (u, v, w)" by (cases "es ! i")
    have il: "i < length es" using i m by simp
    have step: "(ok \<and> (u < n \<and> v < n) \<and> - 9223372036854775808 \<le> w \<and> w \<le> 9223372036854775807)
        \<longleftrightarrow> valid_input_graph n (take (Suc i) es)"
      using I valid_input_graph_take_Suc[OF il, of n] e by (auto simp: fits_signed_64_bits_def)
    show "valid_step es n i ok \<le> SPECT (emb (?I (Suc i)) (lift_acost ?C))"
      unfolding valid_step_def SPECc2_def mop_array_nth_def mop_list_get_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply ((rule emb_leI, (use step e in simp; fail),
          (simp add: lift_acost_propagate lift_acost_cost; sc_solve; simp add: one_enat_def))
        | (use il e in simp; fail))+
      done
  qed
  have loop2: "for_loop 0 m (valid_step es n) True \<le> SPECT (emb (?I m) (ecredits (20 * m + 3)))"
    apply (rule spec_to_credits[OF loop])
    apply (all \<open>(simp add: row_loop_cost_def for_it_cost_def for_exit_cost_def llvm_currencies_def; fail)?\<close>)
    by (simp only: credit_sums; simp)
  have all: "take m es = es" using m by simp
  show ?thesis
    unfolding validate_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF loop2])
    apply ((rule emb_leI, (use all m in \<open>auto simp: check_status_def below_2_64\<close>; fail), (credits_sum4, simp))
      | (simp; fail))+
    done
qed

definition norm_status :: "nat \<Rightarrow> (nat, ecost) nrest" where
  "norm_status s = doN {
     z \<leftarrow> SPECc2 ''icmp_eq'' (=) s 0;
     MIf z (RETURN 0) (doN {
       one \<leftarrow> SPECc2 ''icmp_eq'' (=) s 1;
       MIf one (RETURN 1) (RETURN 2)
     })
   }"

lemma norm_status_correct:
  "norm_status s \<le> SPECT (emb (\<lambda>t. t = (if s = 0 then 0 else if s = 1 then 1 else 2)) (ecredits 4))"
  unfolding norm_status_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (simp; fail), (credits_sum4, simp)) | (simp; fail))+
  done

subsection \<open>Empty results\<close>

definition empty_sparse :: "nat \<Rightarrow> (nat \<times> nat \<times> nat list \<times> int list, ecost) nrest" where
  "empty_sparse c = doN {
     vs \<leftarrow> mop_array_new index_vertex_assn 0 0;
     ds \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 0;
     RETURN (c, 0, vs, ds)
   }"

definition empty_dense :: "nat \<Rightarrow> (nat \<times> int list \<times> bool list, ecost) nrest" where
  "empty_dense c = doN {
     lab \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 0;
     fin \<leftarrow> mop_array_new bool1_assn False 0;
     RETURN (c, lab, fin)
   }"

definition no_probe :: "(int list \<times> bool list \<times> bool, ecost) nrest" where
  "no_probe = doN {
     lab \<leftarrow> mop_array_new (sint_assn' TYPE(64)) 0 0;
     fin \<leftarrow> mop_array_new bool1_assn False 0;
     RETURN (lab, fin, False)
   }"

lemma no_probe_correct: "no_probe \<le> SPECT (emb (\<lambda>r. r = ([], [], False)) (ecredits 20))"
  unfolding no_probe_def mop_array_new_def mop_list_init_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (simp; fail), (credits_sum4, simp add: credit_sums))
    | (simp add: Autoref_Tagging.PROTECT_def; fail))+
  done

lemma empty_sparse_correct: "empty_sparse c \<le> SPECT (emb (\<lambda>r. r = (c, 0, [], [])) (ecredits 20))"
  unfolding empty_sparse_def mop_array_new_def mop_list_init_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (simp; fail), (credits_sum4, simp add: credit_sums))
    | (simp add: Autoref_Tagging.PROTECT_def; fail))+
  done

lemma empty_dense_correct: "empty_dense c \<le> SPECT (emb (\<lambda>r. r = (c, [], [])) (ecredits 20))"
  unfolding empty_dense_def mop_array_new_def mop_list_init_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  apply ((rule emb_leI, (simp; fail), (credits_sum4, simp add: credit_sums))
    | (simp add: Autoref_Tagging.PROTECT_def; fail))+
  done

subsection \<open>From a Hoare triple to a refinement\<close>

text \<open>An LLVM program runs deterministically, so the abstract result of a Hoare triple can be
  chosen after the run. This makes a verified function one step of a refined program.\<close>

lemma hnr_from_htriple:
  assumes ht: "llvm_htriple ($T ** \<Gamma>) c (\<lambda>r. (EXS x. \<up>(P x) ** R x r) ** \<Gamma>')"
  shows "hn_refine \<Gamma> c \<Gamma>' R (SPECT (emb P T))"
proof (rule hn_refineI)
  fix F s cr M
  assume M: "SPECT (emb P T) = REST M" and pre: "(\<Gamma> ** F) (ll_\<alpha> (s, cr))"
  have "((\<Gamma> ** F) ** $T) (ll_\<alpha> (s, cr + T))"
    using pre unfolding lift_\<alpha>_cost_def ll_\<alpha>_def
    apply (rule sep_conjI[where y="(0, T)"])
    subgoal by (simp add: time_credits_assn_def sep_algebra_simps)
    subgoal by (simp add: sep_disj_enat_def sep_disj_acost_def sep_algebra_simps)
    subgoal by (simp add: sep_disj_enat_def sep_disj_acost_def sep_algebra_simps)
    done
  then have "(($T ** \<Gamma>) ** F) (ll_\<alpha> (s, cr + T))" by (simp add: sep_conj_c)
  note W = ht[unfolded htriple_def, rule_format, OF this]
  from W[unfolded wp_alt] obtain r c' s' where run: "run c s = SUCC r c' s'" and le: "le_cost_ecost c' (cr + T)"
    and Q: "((((EXS x. \<up>(P x) ** R x r) ** \<Gamma>') ** GC) ** F) (ll_\<alpha> (s', minus_ecost_cost (cr + T) c'))"
    by blast
  from Q have "\<exists>x. P x \<and> (R x r ** \<Gamma>' ** GC ** F) (ll_\<alpha> (s', minus_ecost_cost (cr + T) c'))"
    by (simp add: sep_conj_exists sep_conj_assoc pred_lift_extract_simps)
  then obtain x where Px: "P x" and Q': "(R x r ** \<Gamma>' ** GC ** F) (ll_\<alpha> (s', minus_ecost_cost (cr + T) c'))"
    by blast
  have Q'': "(\<Gamma>' ** R x r ** F ** GC) (ll_\<alpha> (s', minus_ecost_cost (cr + T) c'))"
    using Q' by (simp add: sep_conj_ac)
  show "\<exists>ra Ca. M ra \<ge> Some Ca \<and> wp c (\<lambda>r s. (\<Gamma>' ** R ra r ** F ** GC) (ll_\<alpha> s)) (s, cr + Ca)"
  proof (intro exI conjI)
    show "M x \<ge> Some T" using M Px by (auto simp: emb'_def)
    show "wp c (\<lambda>r s. (\<Gamma>' ** R x r ** F ** GC) (ll_\<alpha> s)) (s, cr + T)"
      unfolding wp_alt using run le Q'' by blast
  qed
qed

subsection \<open>The solver as one step\<close>

text \<open>The credits of \<open>mikan_solve_impl\<close> depend on the number of reachable vertices. Every
  currency of them is bounded by their sum, and the sum by a closed form in the edge count.

  The factor \<open>288725124540000\<close> contains \<open>127\<close>, the most scaling rounds there can be
  (\<open>scales_le\<close>). A run has \<open>bits W + bits k + 1\<close> rounds, where \<open>W\<close> is the largest absolute
  value of a negative weight and \<open>k\<close> the number of reachable vertices. Counting the rounds
  instead of bounding them, the cost is \<open>O(m (log m)^2 log (m W))\<close>.\<close>

definition solve_total :: "nat \<Rightarrow> nat" where
  "solve_total m = prep_bound m + 37 * 288725124540000 * almost_linear (3 * Suc m)
     + 37 * (Suc m * (11 * bit_length (Suc m) + 200) + 200)"

context dfs_workspace
begin

definition solve_cost :: "(string, nat) acost" where
  "solve_cost = (case dfs of None \<Rightarrow> 0 | Some (_, seen, _) \<Rightarrow>
     fill_index_cost (length es) + unat_sort.introsort_cost3 (length es)
     + fill_vertices_cost (length es) + unat_sort.introsort_cost3 capacity
     + counted_cost + compact_budget (length es) (length seen)
     + credits (public_bound capacity) + Abstract_Cost.cost ''call'' 1)"

lemma solve_cost_run:
  assumes "dfs = Some ([], seen, ord)"
  shows "solve_cost = fill_index_cost (length es) + unat_sort.introsort_cost3 (length es)
     + fill_vertices_cost (length es) + unat_sort.introsort_cost3 capacity
     + counted_cost + compact_budget (length es) (length seen)
     + credits (public_bound capacity) + Abstract_Cost.cost ''call'' 1"
  using assms by (simp add: solve_cost_def)

lemma introsort_llvm: "in_llvm (unat_sort.introsort_cost3 k)"
  unfolding unat_sort.introsort_cost3_def by (simp add: llvm_currencies_def)

lemma solve_parts_llvm:
  "in_llvm (fill_index_cost k)" "in_llvm (fill_vertices_cost k)" "in_llvm (compact_budget k d)" "in_llvm counted_cost"
  by (simp_all add: llvm_currencies_def fill_index_cost_def fill_vertices_cost_def row_loop_cost_def
      for_it_cost_def for_exit_cost_def compact_budget_def compact_row_charge_def
      compact_step_charge_def renamed_charge_def insert_charge_def sparse_row_cost_def index_bound_cost_def
      index_body_charge_def dfs_push_cost_def)

lemma solve_cost_llvm:
  assumes run: "dfs = Some ([], seen, ord)"
  shows "in_llvm solve_cost"
  unfolding solve_cost_run[OF run]
  by (intro solve_parts_llvm introsort_llvm in_llvm_credits in_llvm_add in_llvm_cost) (simp add: llvm_currencies_def)

lemma solve_cost_total:
  assumes run: "dfs = Some ([], seen, ord)"
  shows "Sum_any (the_acost solve_cost) \<le> solve_total (length es)"
proof -
  note W = solve_parts_llvm[THEN in_llvm_wfR2] introsort_llvm[THEN in_llvm_wfR2] in_llvm_wfR2[OF in_llvm_credits]
  have A: "Sum_any (the_acost solve_cost) = Sum_any (the_acost (fill_index_cost (length es)))
      + Sum_any (the_acost (unat_sort.introsort_cost3 (length es))) + Sum_any (the_acost (fill_vertices_cost (length es)))
      + Sum_any (the_acost (unat_sort.introsort_cost3 capacity)) + Sum_any (the_acost counted_cost)
      + Sum_any (the_acost (compact_budget (length es) (length seen)))
      + Sum_any (the_acost (credits (public_bound capacity))) + 1"
    unfolding solve_cost_run[OF run]
    by (simp only: sum_credits_add wfR2_add wfR2_cost W sum_credits_single)
  have B: "Sum_any (the_acost (counted_cost + Abstract_Cost.cost ''store'' 1)) = Sum_any (the_acost counted_cost) + 1"
    "Sum_any (the_acost (compact_budget (length es) (length seen) + Abstract_Cost.cost ''store'' 1))
      = Sum_any (the_acost (compact_budget (length es) (length seen))) + 1"
    by (simp_all only: sum_credits_add wfR2_cost W sum_credits_single)
  have P: "project_all (unat_sort.introsort_impl_cost k) = Sum_any (the_acost (unat_sort.introsort_cost3 k))" for k
    by (rule project_all_is_Sumany_if_lifted[OF unat_sort.introsort_impl_cost_def])
  show ?thesis using mikan_solve_credits[OF run] unfolding A B P solve_total_def by linarith
qed

lemma solve_cost_le: "dfs = Some ([], seen, ord) \<Longrightarrow> lift_acost solve_cost \<le> ecredits (solve_total (length es))"
  by (rule order.trans[OF lift_le_ecredits[OF solve_cost_llvm] ecredits_mono[OF solve_cost_total]])

lemma solve_htriple:
  assumes run: "dfs = Some ([], seen, ord)" and size: "length es < 2 ^ 50"
  shows "llvm_htriple ($lift_acost solve_cost ** (index_vertex_assn n ni ** array_assn index_arc_assn es ep
      ** vid_assn (length es) mi ** index_vertex_assn source si))
    (mikan_solve_impl ep mi si)
    (\<lambda>r. solved_assn r ** (index_vertex_assn n ni ** array_assn index_arc_assn es ep
      ** vid_assn (length es) mi ** index_vertex_assn source si))"
proof -
  have split: "$lift_acost solve_cost = ($lift_acost (fill_index_cost (length es))
      ** $unat_sort.introsort_impl_cost (length es) ** $lift_acost (fill_vertices_cost (length es))
      ** $unat_sort.introsort_impl_cost capacity ** $lift_acost counted_cost
      ** $lift_acost (compact_budget (length es) (length seen)) ** $ecredits (public_bound capacity)
      ** $$ ''call'' 1)"
    unfolding solve_cost_run[OF run] lift_acost_propagate unat_sort.introsort_impl_cost_def
      time_credits_add[symmetric]
    by (simp only: sep_conj_assoc)
  show ?thesis
    unfolding split
    supply [vcg_rules] = mikan_solve_impl_correct[OF run size]
    by vcg
qed

end

lemma input_workspace: "input_ok n es src \<Longrightarrow> dfs_workspace n es src"
  by unfold_locales (auto simp: input_ok_def max_snat_def)

definition solve_pre :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "solve_pre n es m src \<longleftrightarrow> input_ok n es src \<and> m = length es"

definition solve_spec :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat list \<times> int list, ecost) nrest" where
  "solve_spec n es m src = SPECT (emb (\<lambda>x. correct_sparse_encoding n es src (public_answer x) \<and> public_ok x)
     (ecredits (solve_total m)))"

text \<open>The solver ignores the vertex count; the refinement mentions it for the specification.\<close>

definition "solve_call (ni::64 word) ep mi si = mikan_solve_impl ep mi si"

lemma solve_spec_hnr:
  assumes ok: "input_ok n es src"
  shows "hn_refine (index_vertex_assn n ni ** array_assn index_arc_assn es ep ** vid_assn (length es) mi
      ** index_vertex_assn src si)
    (solve_call ni ep mi si)
    (index_vertex_assn n ni ** array_assn index_arc_assn es ep ** vid_assn (length es) mi
      ** index_vertex_assn src si)
    public_result_assn (solve_spec n es (length es) src)"
proof -
  interpret W: dfs_workspace n es src by (rule input_workspace[OF ok])
  obtain seen ord where run: "W.dfs = Some ([], seen, ord)" by (rule W.dfs_final)
  have size: "length es < 2 ^ 50" using ok by (simp add: input_ok_def)
  note H = hnr_from_htriple[OF W.solve_htriple[OF run size, unfolded W.solved_assn_def]]
  show ?thesis unfolding solve_spec_def solve_call_def
    apply (rule hn_refine_cons_complete[OF H entails_refl entails_refl entails_refl])
    apply (rule SPECT_emb_mono_cost, assumption)
    by (rule W.solve_cost_le[OF run])
qed

lemma solve_spec_hnr':
  "solve_pre n es m src \<Longrightarrow>
   hn_refine (((hn_ctxt index_vertex_assn n ni ** hn_ctxt (array_assn index_arc_assn) es ep)
      ** hn_ctxt vid_assn m mi) ** hn_ctxt index_vertex_assn src si)
    (solve_call $ ni $ ep $ mi $ si)
    (((hn_ctxt index_vertex_assn n ni ** hn_ctxt (array_assn index_arc_assn) es ep)
      ** hn_ctxt vid_assn m mi) ** hn_ctxt index_vertex_assn src si)
    public_result_assn (solve_spec $ n $ es $ m $ src)"
  unfolding APP_def hn_ctxt_def solve_pre_def sep_conj_assoc using solve_spec_hnr by blast

sepref_register solve_spec
lemmas solve_spec_rule[sepref_fr_rules] = solve_spec_hnr'[to_hfref]

subsection \<open>The probe on the solver's edge array\<close>

text \<open>The probe's arrays have one entry per vertex when it reports success.\<close>

context probe_arrays
begin

lemma passes_valid:
  assumes init: "probe_valid n lab fin"
  shows "run_probe_passes dirs es m lab fin \<le> SPECT (emb (\<lambda>r.
     probe_return r = probe_passes (pass_order dirs) (probe_decode lab fin) \<and> probe_valid n (fst r) (fst (snd r)))
     (lift_acost (passes_cost m dirs)))"
using init
proof (induction dirs arbitrary: lab fin)
  case Nil show ?case
    apply (rule gwp_specifies_I)
    apply (simp only: run_probe_passes.simps passes_cost.simps list.map probe_passes.simps)
    apply (refine_vcg \<open>-\<close>)
    using Nil.prems by (simp add: probe_return_def emb'_def lift_acost_def less_eq_acost_def zero_acost_def)
next
  case (Cons dir dirs)
  let ?xs = "if dir then rev es else es"
  note sw = sweep_correct[OF Cons.prems, of dir]
  show ?case
    unfolding run_probe_passes.simps
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I, rule gwp_use_spec[OF sw])
    subgoal for s
    proof -
      obtain la fi ch ok where s: "s=(la,fi,ch,ok)" by (cases s)
      assume post: "probe_state_ok n s \<and> observed s = probe_sweep ?xs (probe_decode lab fin)"
      have I: "probe_valid n la fi" and sweep: "probe_sweep ?xs (probe_decode lab fin) =
        (if ok then Some (probe_decode la fi,ch) else None)" using post by (simp_all add: s observed_def probe_state_ok_def)
      show ?thesis unfolding s prod.case SPECc2_def
        apply (refine_vcg \<open>-\<close>)
        subgoal premises go
          apply (rule gwp_use_spec[OF Cons.IH[OF I]])
          using go by (simp add: sweep emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
        subgoal premises stop
          apply (rule emb_leI)
          subgoal using stop I by (cases ok; cases ch) (simp_all add: probe_return_def sweep)
          apply (simp only: passes_cost.simps lift_acost_propagate lift_acost_cost)
          apply (rule acost_le_add_right)
          by (simp add: sym_cost_simps)
        done
    qed
    done
qed

theorem dense_probe_valid:
  assumes valid: "source < n"
  shows "dense_probe_prog n m source es \<le> SPECT (emb (\<lambda>r. probe_return r = dense_attempt n es source
      \<and> (snd (snd r) \<longrightarrow> probe_valid n (fst r) (fst (snd r)))) (lift_acost (dense_probe_cost n m)))"
proof -
  have init: "probe_valid n (replicate n 0) ((replicate n False)[source:=True])"
    by (simp add: probe_valid_def fits_signed_64_bits_def)
  note run = passes_valid[OF init, of "[False,True,False]"]
  show ?thesis unfolding dense_probe_prog_def SPECc2_def mop_array_new_def mop_list_init_def mop_array_upd_def mop_list_set_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises elig
      apply (rule gwp_use_spec[OF run])
      using elig probe_init[OF valid]
      by (simp add: dense_attempt_def dense_probe_cost_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
    using valid by (simp_all add: dense_attempt_def dense_probe_cost_def probe_return_def emb'_def
      lift_acost_propagate lift_acost_cost sym_cost_simps)
qed

end

lemma probe_cost_llvm: "in_llvm (dense_probe_cost n m)"
  unfolding dense_probe_cost_def passes_cost.simps probe_sweep_cost_def probe_iteration_def probe_body_charge_def
    probe_edge_charge_def
  by (simp add: llvm_currencies_def)

lemma probe_credits: "lift_acost (dense_probe_cost n m) \<le> ecredits (2 * n + 99 * m + 34)"
proof -
  have "Sum_any (the_acost (dense_probe_cost n m)) + 1 = Sum_any (the_acost (dense_probe_cost n m + Abstract_Cost.cost ''store'' 1))"
    by (simp only: sum_credits_add[OF in_llvm_wfR2[OF probe_cost_llvm] wfR2_cost] sum_credits_single)
  then have "Sum_any (the_acost (dense_probe_cost n m)) \<le> 2 * n + 99 * m + 34"
    unfolding probe_credit_total by (cases "n - 1 \<le> m") simp_all
  then show ?thesis by (rule order.trans[OF lift_le_ecredits[OF probe_cost_llvm] ecredits_mono])
qed

definition "entry_probe \<equiv> dense_probe_prog"

lemma (in input_graph) entry_probe_outcome:
  assumes size: "length es < max_snat 64"
  shows "entry_probe n (length es) source es \<le> SPECT (emb (\<lambda>(lab, fin, solved).
      (solved \<longleftrightarrow> dense_attempt n es source \<noteq> None) \<and> (solved \<longrightarrow>
      length lab = n \<and> length fin = n \<and> correct_shortest_paths fits_signed_64_bits n es source (Distances (dense_decode n (lab, fin)))))
    (ecredits (2 * n + 99 * length es + 34)))"
proof -
  interpret P: probe_arrays n es by unfold_locales (use wf size in auto)
  show ?thesis unfolding entry_probe_def
    apply (rule order.trans[OF P.dense_probe_valid[OF valid] SPECT_emb_mono_cost[OF _ probe_credits]])
    subgoal for r
    proof -
      assume H: "probe_return r = dense_attempt n es source \<and> (snd (snd r) \<longrightarrow> probe_valid n (fst r) (fst (snd r)))"
      obtain l f b where r: "r = (l, f, b)" by (cases r)
      show ?thesis
      proof (cases b)
        case True
        have v: "probe_valid n l f" using H True r by simp
        have hit: "dense_attempt n es source = Some (Distances (probe_decode l f))"
          using H True r by (simp add: probe_return_def)
        have "correct_shortest_paths fits_signed_64_bits n es source (Distances (probe_decode l f))" by (rule dense_attempt_sound[OF hit])
        moreover have "probe_decode l f = dense_decode n (l, f)" using v by (simp add: probe_decode_def probe_valid_def)
        ultimately show ?thesis using v r True hit by (simp add: probe_valid_def)
      next
        case False then show ?thesis using H by (simp add: r probe_return_def)
      qed
    qed
    done
qed

lemma (in input_graph) entry_probe_correct:
  assumes size: "length es < max_snat 64"
  shows "entry_probe n (length es) source es \<le> SPECT (emb (\<lambda>(lab, fin, solved). solved \<longrightarrow>
      length lab = n \<and> length fin = n \<and> correct_shortest_paths fits_signed_64_bits n es source (Distances (dense_decode n (lab, fin))))
    (ecredits (2 * n + 99 * length es + 34)))"
  by (rule order.trans[OF entry_probe_outcome[OF size] SPECT_emb_mono]) auto

lemma entry_probe_hnr:
  "small_arcs es \<Longrightarrow>
   hn_refine (((hn_ctxt vid_assn n ni ** hn_ctxt vid_assn m mi) ** hn_ctxt vid_assn s si)
      ** hn_ctxt (array_assn index_arc_assn) es ep)
    (dense_probe_impl $ ni $ mi $ si $ ep)
    (((hn_ctxt vid_assn n ni ** hn_ctxt vid_assn m mi) ** hn_ctxt vid_assn s si)
      ** hn_ctxt (array_assn index_arc_assn) es ep)
    (array_assn probe_key_assn \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a bool1_assn) (entry_probe $ n $ m $ s $ es)"
proof -
  assume sa: "small_arcs es"
  have eq: "hn_ctxt (array_assn index_arc_assn) es ep = hn_ctxt (array_assn probe_arc_assn) es ep"
    by (simp only: hn_ctxt_def arcs_as_probe[OF sa])
  show ?thesis unfolding entry_probe_def eq
    using hfrefD[OF dense_probe_impl.refine, where a="(((n, m), s), es)" and c="(((ni, mi), si), ep)"]
    by (simp add: APP_def hn_ctxt_def uncurry_def prod_assn_pair_conv sep_conj_assoc del: prod_assn_pure_conv)
qed

sepref_register entry_probe
lemmas entry_probe_rule[sepref_fr_rules] = entry_probe_hnr[to_hfref]

subsection \<open>The entries\<close>

definition sparse_entry :: "arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat list \<times> int list, ecost) nrest" where
  "sparse_entry es m n src = doN {
     c \<leftarrow> validate es m n src;
     ok \<leftarrow> SPECc2 ''icmp_eq'' (=) c 0;
     MIf ok (doN {
         ASSERT (solve_pre n es m src);
         ASSERT (m + 1 < max_snat 64);
         cap \<leftarrow> SPECc2 ''add'' (+) m 1;
         capid \<leftarrow> probe_vertex cap;
         eligible \<leftarrow> SPECc2 ''icmp_ule'' (\<le>) n capid;
         (lab, fin, solved) \<leftarrow> MIf eligible (doN {
             ASSERT (small_arcs es);
             nv \<leftarrow> index_of_vertex n;
             sv \<leftarrow> index_of_vertex src;
             entry_probe nv m sv es
           }) no_probe;
         MIf solved (doN {
             nv \<leftarrow> index_of_vertex n;
             (k, vs, ds) \<leftarrow> pack_probe nv lab fin;
             RETURN (0, k, vs, ds)
           }) (doN {
             (s, k, vs, ds) \<leftarrow> solve_spec n es m src;
             s \<leftarrow> norm_status s;
             RETURN (s, k, vs, ds)
           })
       }) (empty_sparse c)
   }"

definition dense_entry :: "arc list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int list \<times> bool list, ecost) nrest" where
  "dense_entry es m n src = doN {
     c \<leftarrow> validate es m n src;
     ok \<leftarrow> SPECc2 ''icmp_eq'' (=) c 0;
     MIf ok (doN {
         ASSERT (solve_pre n es m src);
         small \<leftarrow> SPECc2 ''icmp_ult'' (<) n (unat_const TYPE(64) 9223372036854775808);
         (lab, fin, solved) \<leftarrow> MIf small (doN {
             ASSERT (small_arcs es);
             nv \<leftarrow> index_of_vertex n;
             sv \<leftarrow> index_of_vertex src;
             entry_probe nv m sv es
           }) no_probe;
         MIf solved (RETURN (0, lab, fin)) (doN {
             (s, k, vs, ds) \<leftarrow> solve_spec n es m src;
             z \<leftarrow> SPECc2 ''icmp_eq'' (=) s 0;
             MIf z (MIf small (doN {
                   nv \<leftarrow> index_of_vertex n;
                   (lab, fin) \<leftarrow> dense_fill nv k vs ds;
                   RETURN (0, lab, fin)
                 }) (empty_dense 6)) (doN {
                 s \<leftarrow> norm_status s;
                 empty_dense s
               })
           })
       }) (empty_dense c)
   }"

definition sparse_entry_post :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<times> nat list \<times> int list \<Rightarrow> bool" where
  "sparse_entry_post n es src x \<longleftrightarrow> (if input_ok n es src
     then fst x \<le> 2 \<and> correct_sparse_encoding n es src (public_answer x) \<and> public_ok x
     else x = (check_status n es src, 0, [], []))"

definition dense_entry_post :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> nat \<times> int list \<times> bool list \<Rightarrow> bool" where
  "dense_entry_post n es src x \<longleftrightarrow> (case x of (c, lab, fin) \<Rightarrow>
     if input_ok n es src then
       (c = 0 \<and> length lab = n \<and> length fin = n \<and> correct_shortest_paths fits_signed_64_bits n es src (Distances (dense_decode n (lab, fin))))
       \<or> (c = 1 \<and> lab = [] \<and> fin = [] \<and> correct_shortest_paths fits_signed_64_bits n es src Negative_Cycle)
       \<or> (c = 2 \<and> lab = [] \<and> fin = [] \<and> correct_shortest_paths fits_signed_64_bits n es src Overflow)
       \<or> (c = 6 \<and> lab = [] \<and> fin = [] \<and> 2 ^ 63 \<le> n \<and> (\<exists>xs. correct_sparse_encoding n es src (Sparse_Distances xs)))
     else c = check_status n es src \<and> lab = [] \<and> fin = [])"

definition sparse_bound :: "nat \<Rightarrow> nat" where
  "sparse_bound m = solve_total m + 180 * m + 200"

definition sparse_run_bound where
  "sparse_run_bound n es src = 180 * length es + 200 +
     (if n \<le> length es + 1 \<and> dense_attempt n es src \<noteq> None then 0 else solve_total (length es))"

definition dense_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "dense_bound n m = solve_total m + 119 * m + 24 * n + 100"

lemma public_norm:
  "public_answer (if s = 0 then 0 else if s = 1 then 1 else 2, k, vs, ds) = public_answer (s, k, vs, ds)"
  "public_ok (if s = 0 then 0 else if s = 1 then 1 else 2, k, vs, ds) = public_ok (s, k, vs, ds)"
  by (simp_all add: public_answer_def public_ok_def)

lemma sparse_run_correct:
  assumes m: "m = length es" "m < max_snat 64"
  shows "sparse_entry es m n src \<le> SPECT (emb (sparse_entry_post n es src) (ecredits (sparse_run_bound n es src)))"
proof -
  have fits: "m + 1 < max_snat 64" if "input_ok n es src"
    using that m by (simp add: input_ok_def max_snat_def; arith)
  have PROBE: "entry_probe n m src es \<le> SPECT (emb (\<lambda>(lab, fin, solved).
      (solved \<longleftrightarrow> dense_attempt n es src \<noteq> None) \<and> (solved \<longrightarrow>
      length lab = n \<and> length fin = n \<and> correct_shortest_paths fits_signed_64_bits n es src (Distances (dense_decode n (lab, fin)))))
    (ecredits (101 * m + 36)))" if ok: "input_ok n es src" and elig: "n\<le>m+1"
  proof -
    interpret G: input_graph n es src by unfold_locales (use ok in \<open>auto simp: input_ok_def\<close>)
    have small: "length es < max_snat 64" using m by simp
    have budget: "2 * n + 99 * length es + 34 \<le> 101 * length es + 36" using elig m(1) by linarith
    show ?thesis unfolding m(1)
      by (rule order.trans[OF G.entry_probe_outcome[OF small] SPECT_emb_mono_cost[OF _ ecredits_mono[OF budget]]])
  qed
  have PACK: "pack_probe n lab fin \<le> SPECT (emb (\<lambda>(k,vs,ds).
       correct_sparse_encoding n es src (public_answer (0,k,vs,ds)) \<and> public_ok (0,k,vs,ds)) (ecredits (50 * m + 80)))"
    if ok: "input_ok n es src" and elig: "n\<le>m+1" and valid: "length lab=n" "length fin=n"
        "correct_shortest_paths fits_signed_64_bits n es src (Distances (dense_decode n (lab,fin)))" for lab fin
  proof -
    interpret G: input_graph n es src by unfold_locales (use ok in \<open>auto simp: input_ok_def\<close>)
    have n: "n<max_snat 64" using fits[OF ok] elig by simp
    have k: "length (live_prefix fin n) \<le> n" by (rule live_prefix_bound)
    have P: "lift_acost (pack_probe_cost n (length (live_prefix fin n))) \<le> ecredits (50 * m + 80)"
      apply (rule order.trans[OF lift_le_ecredits ecredits_mono])
      subgoal by (simp add: pack_probe_cost_def row_loop_cost_def for_it_cost_def for_exit_cost_def llvm_currencies_def)
      using elig k by (simp add: pack_probe_cost_def credit_sums; arith)
    have result: "correct_sparse_encoding n es src (Sparse_Distances (zip (live_prefix fin n) (map ((!) lab) (live_prefix fin n))))"
      by (rule G.packed_probe_correct) (use valid(3) in \<open>simp only: fst_conv snd_conv\<close>)
    show ?thesis
      apply (rule order.trans[OF pack_probe_correct[OF valid(2,1) n] SPECT_emb_mono_cost[OF _ P]])
      using result by (auto simp: public_answer_def public_ok_def)
  qed
  show ?thesis
    unfolding sparse_entry_def solve_spec_def SPECc2_def index_of_vertex_def probe_vertex_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF validate_correct[OF m]] gwp_use_spec[OF empty_sparse_correct]
        gwp_use_spec[OF norm_status_correct] gwp_use_spec[OF PROBE] gwp_use_spec[OF PACK] gwp_use_spec[OF no_probe_correct])
    apply (all \<open>(use m fits in \<open>auto simp: check_status_ok solve_pre_def small_arcs_def input_ok_def max_snat_def
        valid_input_graph_def; arith\<close>; fail)?\<close>)
    apply (all \<open>(rule emb_leI)?\<close>)
    apply (all \<open>(use m in \<open>auto simp: sparse_entry_post_def check_status_ok public_norm public_answer_def public_ok_def\<close>; fail)?\<close>)
    apply (all \<open>credits_sum4\<close>)
    apply (all \<open>simp only: sparse_run_bound_def m(1)[symmetric]\<close>)
    by (all \<open>auto split: if_splits; linarith\<close>)
qed

lemma sparse_entry_correct:
  assumes m: "m=length es" "m<max_snat 64"
  shows "sparse_entry es m n src \<le> SPECT (emb (sparse_entry_post n es src) (ecredits (sparse_bound m)))"
  by (rule order.trans[OF sparse_run_correct[OF m] SPECT_emb_mono_cost[OF _ ecredits_mono]])
    (use m in \<open>auto simp: sparse_run_bound_def sparse_bound_def\<close>)

lemma distinct_below:
  assumes "distinct vs" "\<forall>v\<in>set vs. v < n"
  shows "length vs \<le> n"
proof -
  have "set vs \<subseteq> {0..<n}" using assms(2) by auto
  then have "card (set vs) \<le> card {0..<n}" by (rule card_mono[rotated]) simp
  then show ?thesis using distinct_card[OF assms(1)] by simp
qed

lemma dense_entry_correct:
  assumes m: "m = length es" "m < max_snat 64"
  shows "dense_entry es m n src \<le> SPECT (emb (dense_entry_post n es src) (ecredits (dense_bound n m)))"
proof -
  have PROBE: "entry_probe n m src es \<le> SPECT (emb (\<lambda>(lab, fin, solved). solved \<longrightarrow>
      length lab = n \<and> length fin = n \<and> correct_shortest_paths fits_signed_64_bits n es src (Distances (dense_decode n (lab, fin))))
    (ecredits (2 * n + 99 * m + 34)))" if ok: "input_ok n es src" and small: "n < 2 ^ 63"
  proof -
    interpret G: input_graph n es src by unfold_locales (use ok in \<open>auto simp: input_ok_def\<close>)
    show ?thesis using G.entry_probe_correct m by simp
  qed
  have FILL: "dense_fill n k vs ds \<le> SPECT (emb (\<lambda>r. length (fst r) = n \<and> length (snd r) = n
      \<and> correct_shortest_paths fits_signed_64_bits n es src (Distances (dense_decode n r))) (ecredits (22 * n + 30)))"
    if small: "n < 2 ^ 63" and c: "correct_sparse_encoding n es src (public_answer (s, k, vs, ds))"
      and p: "public_ok (s, k, vs, ds)" and z: "s = 0" for s k vs ds
  proof -
    have a: "public_answer (s, k, vs, ds) = Sparse_Distances (zip vs ds)" using z by (simp add: public_answer_def)
    have l: "length vs = k" "length ds = k" using p z by (simp_all add: public_ok_def)
    have lv: "length vs = length ds" using l by simp
    note D = dense_of_sparse[OF c[unfolded a] lv]
    have kn: "k \<le> n" using distinct_below[OF D(1,2)] l by simp
    have n63: "n < max_snat 64" using small by (simp add: max_snat_def)
    have k63: "k < max_snat 64" using kn n63 by simp
    show ?thesis
      apply (rule order.trans[OF dense_fill_correct[OF l k63 n63 D(1,2)] SPECT_emb_mono_cost])
      subgoal for r
      proof -
        assume H: "length (fst r) = n \<and> length (snd r) = n \<and> dense_decode n r = map (map_of (zip vs ds)) [0..<n]"
        then have "dense_decode n r = map (map_of (zip vs ds)) [0..<n]" by blast
        then have "correct_shortest_paths fits_signed_64_bits n es src (Distances (dense_decode n r))" using D(3) by (simp only:)
        then show ?thesis using H by blast
      qed
      using kn by (intro ecredits_mono) simp
  qed
  show ?thesis
    unfolding dense_entry_def solve_spec_def SPECc2_def index_of_vertex_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close> rules: gwp_use_spec[OF validate_correct[OF m]] gwp_use_spec[OF PROBE]
        gwp_use_spec[OF FILL] gwp_use_spec[OF empty_dense_correct] gwp_use_spec[OF norm_status_correct]
        gwp_use_spec[OF no_probe_correct])
    apply (all \<open>(use m in \<open>auto simp: check_status_ok solve_pre_def small_arcs_def input_ok_def max_snat_def
        valid_input_graph_def\<close>; fail)?\<close>)
    apply ((rule emb_leI, (use m in \<open>auto simp: dense_entry_post_def check_status_ok public_answer_def
        correct_sparse_encoding_def split: if_splits\<close>; fail), (credits_sum4, simp add: dense_bound_def))
      | (use m in \<open>auto simp: check_status_ok\<close>; fail))+
    done
qed

subsection \<open>Refinement to LLVM\<close>

sepref_register validate norm_status empty_sparse empty_dense no_probe dense_fill

sepref_def validate_impl is "uncurry3 validate"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding validate_def valid_step_def for_loop_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

sepref_def norm_status_impl is "norm_status" :: "vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding norm_status_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_def empty_sparse_impl is "empty_sparse" :: "vid_assn\<^sup>k \<rightarrow>\<^sub>a public_result_assn"
  unfolding empty_sparse_def
  apply (annot_with rl: newu)
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

sepref_def empty_dense_impl is "empty_dense" :: "vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a light_kbuf \<times>\<^sub>a array_assn bool1_assn"
  unfolding empty_dense_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

sepref_def no_probe_impl is "uncurry0 no_probe"
  :: "unit_assn\<^sup>k \<rightarrow>\<^sub>a light_kbuf \<times>\<^sub>a array_assn bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding no_probe_def
  apply (annot_snat_const "TYPE(64)") apply (annot_sint_const "TYPE(64)") by sepref

sepref_def sparse_entry_impl is "uncurry3 sparse_entry"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k
      \<rightarrow>\<^sub>a public_result_assn"
  unfolding sparse_entry_def apply (annot_snat_const "TYPE(64)") by sepref

sepref_def dense_entry_impl is "uncurry3 dense_entry"
  :: "(array_assn index_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k *\<^sub>a index_vertex_assn\<^sup>k
      \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a light_kbuf \<times>\<^sub>a array_assn bool1_assn"
  unfolding dense_entry_def apply (annot_snat_const "TYPE(64)") by sepref

lemmas sparse_entry_impl_correct =
  llvm_costed_refinement[OF sparse_entry_impl.refine[to_hnr, unfolded APP_def hn_ctxt_def] sparse_entry_correct[OF refl]]

lemmas sparse_run_impl_correct =
  llvm_costed_refinement[OF sparse_entry_impl.refine[to_hnr, unfolded APP_def hn_ctxt_def] sparse_run_correct[OF refl]]

lemmas dense_entry_impl_correct =
  llvm_costed_refinement[OF dense_entry_impl.refine[to_hnr, unfolded APP_def hn_ctxt_def] dense_entry_correct[OF refl]]

subsection \<open>The exported functions\<close>

definition [llvm_code]: "mikan_sparse_into ep m n src out \<equiv> doM {
    r \<leftarrow> sparse_entry_impl ep m n src;
    ll_store r out
  }"

definition [llvm_code]: "mikan_dense_into ep m n src out \<equiv> doM {
    r \<leftarrow> dense_entry_impl ep m n src;
    ll_store r out
  }"

text \<open>For every edge array \<open>es\<close> at \<open>ep\<close>, vertex count \<open>n\<close> and source \<open>src\<close>: given the
  credits, the function stores a result that satisfies the post. There is no other premise:
  the length word \<open>mi\<close> is a signed 64-bit count, so it already bounds the length. The credits
  bound every one of the 37 LLVM currencies, so a run takes at most 37 times as many operations.
  \<open>solve_total\<close> is \<open>O(m log\<^sup>2 m)\<close> by \<open>compact_bound_closed\<close>; the dense entry adds
  \<open>O(n + m)\<close>.\<close>

lemmas sparse_into_correct = store_refined_result[OF sparse_entry_impl_correct, folded mikan_sparse_into_def]
lemmas sparse_run_into_correct = store_refined_result[OF sparse_run_impl_correct, folded mikan_sparse_into_def]
lemmas dense_into_correct = store_refined_result[OF dense_entry_impl_correct, folded mikan_dense_into_def]

lemma vid_bound: "vid_assn k w = (\<up>(k < max_snat 64) ** vid_assn k w)"
proof -
  have "k < max_snat 64" if "snat w = k" for w :: "64 word" using snat_lt_max_snat[of w] that by simp
  then show ?thesis
    by (auto simp: pure_def snat_rel_def snat.rel_def in_br_conv fun_eq_iff pred_lift_extract_simps)
qed

text \<open>A pure fact that the precondition implies may be assumed.\<close>

lemma htriple_from_pure:
  assumes "\<Phi> \<Longrightarrow> llvm_htriple P c Q" and "\<And>s. P s \<Longrightarrow> (\<up>\<Phi> ** P) s"
  shows "llvm_htriple P c Q"
proof (rule cons_rule[of _ "\<up>\<Phi> ** P"])
  show "llvm_htriple (\<up>\<Phi> ** P) c Q"
    unfolding htriple_extract_pre_pure using assms(1) by blast
qed (use assms(2) in auto)

theorem mikan_sparse_correct:
  "llvm_htriple
    ($ecredits (sparse_bound (length es)) ** $$ ''store'' 1 ** \<upharpoonleft>ll_pto old out
      ** array_assn index_arc_assn es ep ** vid_assn (length es) mi
      ** index_vertex_assn n ni ** index_vertex_assn src si)
    (mikan_sparse_into ep mi ni si out)
    (\<lambda>_. EXS r. (EXS x. \<up>(sparse_entry_post n es src x) ** public_result_assn x r) ** \<upharpoonleft>ll_pto r out
      ** array_assn index_arc_assn es ep ** vid_assn (length es) mi
      ** index_vertex_assn n ni ** index_vertex_assn src si)"
  apply (rule htriple_from_pure[where \<Phi>="length es < max_snat 64"])
  subgoal premises p using sparse_into_correct[OF p] by (simp only: sep_conj_ac)
  subgoal by (subst (asm) vid_bound) (simp add: pred_lift_move_merge_simps pred_lift_extract_simps)
  done

theorem mikan_sparse_probe_correct:
  assumes hit: "n \<le> length es + 1" "dense_attempt n es src \<noteq> None"
  shows
  "llvm_htriple
    ($ecredits (180 * length es + 200) ** $$ ''store'' 1 ** \<upharpoonleft>ll_pto old out
      ** array_assn index_arc_assn es ep ** vid_assn (length es) mi
      ** index_vertex_assn n ni ** index_vertex_assn src si)
    (mikan_sparse_into ep mi ni si out)
    (\<lambda>_. EXS r. (EXS x. \<up>(sparse_entry_post n es src x) ** public_result_assn x r) ** \<upharpoonleft>ll_pto r out
      ** array_assn index_arc_assn es ep ** vid_assn (length es) mi
      ** index_vertex_assn n ni ** index_vertex_assn src si)"
proof -
  have budget: "sparse_run_bound n es src = 180 * length es + 200"
    using hit by (simp add: sparse_run_bound_def)
  show ?thesis
    apply (rule htriple_from_pure[where \<Phi>="length es < max_snat 64"])
    subgoal premises p using sparse_run_into_correct[OF p, where n=n and src=src] by (simp only: budget sep_conj_ac)
    subgoal by (subst (asm) vid_bound) (simp add: pred_lift_move_merge_simps pred_lift_extract_simps)
    done
qed

context ordered_scan_input
begin

context assumes ordered: "sweep_ordered es" and size: "n\<le>length es+1" begin
lemmas mikan_sparse_ordered_correct = mikan_sparse_probe_correct[OF size ordered_probe_finishes[OF ordered size]]
end

end

theorem mikan_dense_correct:
  "llvm_htriple
    ($ecredits (dense_bound n (length es)) ** $$ ''store'' 1 ** \<upharpoonleft>ll_pto old out
      ** array_assn index_arc_assn es ep ** vid_assn (length es) mi
      ** index_vertex_assn n ni ** index_vertex_assn src si)
    (mikan_dense_into ep mi ni si out)
    (\<lambda>_. EXS r. (EXS x. \<up>(dense_entry_post n es src x)
        ** (vid_assn \<times>\<^sub>a light_kbuf \<times>\<^sub>a array_assn bool1_assn) x r) ** \<upharpoonleft>ll_pto r out
      ** array_assn index_arc_assn es ep ** vid_assn (length es) mi
      ** index_vertex_assn n ni ** index_vertex_assn src si)"
  apply (rule htriple_from_pure[where \<Phi>="length es < max_snat 64"])
  subgoal premises p using dense_into_correct[OF p] by (simp only: sep_conj_ac)
  subgoal by (subst (asm) vid_bound) (simp add: pred_lift_move_merge_simps pred_lift_extract_simps)
  done

declare count_live_impl_def[llvm_inline] pack_probe_impl_def[llvm_inline]
  validate_impl_def[llvm_inline] norm_status_impl_def[llvm_inline] empty_sparse_impl_def[llvm_inline]
  empty_dense_impl_def[llvm_inline] no_probe_impl_def[llvm_inline] sparse_entry_impl_def[llvm_inline] dense_entry_impl_def[llvm_inline]
  solve_call_def[llvm_inline]

text \<open>Hinted_Entry exports these entries together with the two checked replay entries.\<close>

end
