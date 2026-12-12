section \<open>Refining large solver loops\<close>
theory Solver_Refinement
  imports Isabelle_LLVM_Time.Sorting_Setup
begin

text \<open>The loops carry many arrays and counters. Keep the following rules
  local to \<open>sepref_solver\<close> so they only affect the selected refinements.\<close>

subsection \<open>Constant operands\<close>

text \<open>Check the common indices and divisors once. Returning a constant
  leaves every array in the surrounding frame unchanged.\<close>

lemma solver_numerals:
  "2 \<in> snats LENGTH(64)" "3 \<in> snats LENGTH(64)" "4 \<in> snats LENGTH(64)" "128 \<in> snats LENGTH(64)"
  by (simp_all add: snats_def max_snat_def)

lemma frame_constant:
  assumes "hn_refine \<box> c \<box> R a"
  shows "hn_refine G c G R a"
  using hn_refine_frame[OF assms entails_refl, where F=G] by simp

lemmas solver_constants =
  frame_constant[OF hn_snat_0] frame_constant[OF hn_snat_1]
  frame_constant[OF hn_snat_numeral[OF solver_numerals(1)]]
  frame_constant[OF hn_snat_numeral[OF solver_numerals(2)]]
  frame_constant[OF hn_snat_numeral[OF solver_numerals(3)]]
  frame_constant[OF hn_snat_numeral[OF solver_numerals(4)]]

subsection \<open>Tuple patterns\<close>

text \<open>When a loop unpacks a pair and uses only its components, the
  refinement can track those components directly. This avoids carrying
  a second, invalidated copy of every intermediate pair.\<close>

lemma unpack_pair:
  assumes frame: "G \<turnstile> hn_ctxt (A \<times>\<^sub>a B) p q ** F"
    and body: "\<And>a1' a2' a1 a2. hn_refine (hn_ctxt A a1' a1 ** hn_ctxt B a2' a2 ** F)
        (f a1 a2) (post a1' a2' a1 a2) R (g a1' a2')"
    and finish: "\<And>a1' a2' a1 a2. post a1' a2' a1 a2 \<turnstile> hn_ctxt A' a1' a1 ** hn_ctxt B' a2' a2 ** F'"
  shows "hn_refine G (case_prod f q) (hn_ctxt (A' \<times>\<^sub>a B') p q ** F') R
          (case_prod $ (\<lambda>\<^sub>2a1' a2'. g a1' a2') $ p)"
  apply (rule hn_refine_cons_pre[OF _ frame])
  apply (cases p; cases q)
  unfolding APP_def PROTECT2_def hn_ctxt_def
  by (simp only: prod.case prod_assn_pair_conv sep_conj_assoc,
      rule hn_refine_cons_post[OF body[unfolded hn_ctxt_def] finish[unfolded hn_ctxt_def]])

subsection \<open>Branch joins\<close>

text \<open>At a branch join, Sepref determines what each branch must free and
  which resources both branches keep. In the recursive solver the surrounding
  proof can bind hundreds of variables. Solve the join on its two input frames
  alone, then apply the resulting theorem to the original goal. The ordinary
  translation step remains available if the local proof does not apply.\<close>

method_setup solver_translation = \<open>Scan.succeed (fn ctxt =>
  let
    val ctxt = ctxt |> Context.proof_map
      (Sepref_Translate.sepref_comb_rules.del_thm @{thm hn_case_prod_simple'} #>
       fold Sepref_Translate.sepref_comb_rules.add_thm @{thms unpack_pair solver_constants})

    fun prove_join state =
      let
        val ((_, goal), inner) = Variable.focus_cterm NONE (Thm.cprem_of state 1) ctxt
        val target = HOLogic.dest_Trueprop (Thm.term_of (Drule.strip_imp_concl goal))
        val first = Term.maxidx_of_term target + 1
        fun fresh i t = Var (("result", first + i), fastype_of t)
        fun apply_join proof =
          resolve_tac ctxt (Variable.export inner ctxt [Goal.conclude proof]) 1 state
      in
        case strip_comb target of
          (head, [left, free_left, right, free_right, output]) =>
            list_comb (head, [left, fresh 0 free_left, right, fresh 1 free_right, fresh 2 output])
            |> HOLogic.mk_Trueprop |> Thm.cterm_of inner |> Goal.init
            |> SOLVED' (Sepref_Translate.side_merge_tac inner) 1
            |> Seq.maps apply_join
        | _ => Seq.empty
      end

    val translate = Sepref_Translate.trans_step_tac ctxt 1
    val step = COND (fn st => Sepref_Frame.is_merge (Logic.concl_of_goal (Thm.prop_of st) 1))
      (prove_join ORELSE translate) translate
  in SIMPLE_METHOD (IF_EXGOAL (K (REPEAT_DETERM step THEN
       Sepref_Constraints.process_constraint_slot ctxt)) 1) end)\<close>

text \<open>Use Sepref's standard phases with the local rules in the translation phase.\<close>

method sepref_solver =
  (sepref_dbg_preproc, sepref_dbg_cons_init, sepref_dbg_id,
   sepref_dbg_monadify, sepref_dbg_opt_init, solver_translation,
   sepref_dbg_opt, sepref_dbg_cons_solve, sepref_dbg_cons_solve, sepref_dbg_constraints)

end
