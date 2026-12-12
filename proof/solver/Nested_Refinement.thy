section \<open>Refinement of deeply nested solver loops\<close>
theory Nested_Refinement
  imports Mikan_Verified.Solver_Refinement
begin

text \<open>Picking out one resource often needs just a permutation. Keep the
  remaining resources in order and let Sepref handle the other cases.\<close>

lemma frame_next:
  assumes "P \<turnstile> A ** F"
  shows "B ** P \<turnstile> A ** B ** F"
  by (subst sep_conj_left_commute[of A B], rule conj_entails_mono[OF entails_refl assms])

text \<open>The recursive call is monotone through a tuple match if its body
  is monotone for every pair of components. Applying this rule avoids
  splitting the entire program at each nested pattern.\<close>

lemma monotone_pair_case:
  assumes "\<And>x y. monotone input_order output_order (\<lambda>f. body f x y)"
  shows "monotone input_order output_order (\<lambda>f. case_prod (body f) pair)"
  by (cases pair) (simp only: prod.case assms)

text \<open>Each bind adds parameters to the refinement goal. After a dozen
  parameters, translate the nested expression separately, retaining the
  recursion hypothesis. Replace schematic outputs applied to the surrounding
  parameters by fresh unknowns. Isabelle must unify the resulting theorem
  with the original goal and discharge its premises. Any deferred constraints
  go back into Sepref's constraint slot.\<close>

method_setup nested_translation = \<open>Scan.succeed (fn ctxt =>
  let
    val ctxt = ctxt |> Context.proof_map
      (Named_Theorems.add_thm @{named_theorems partial_function_mono} @{thm monotone_pair_case} #>
       Sepref_Translate.sepref_comb_rules.del_thm @{thm hn_case_prod_simple'} #>
       fold Sepref_Translate.sepref_comb_rules.add_thm @{thms unpack_pair solver_constants})
    val translate = Sepref_Translate.trans_step_tac ctxt 1
    val match_frame = SOLVED' (REPEAT_ALL_NEW (DETERM o resolve_tac ctxt
      @{thms entails_refl frame_rem2 frame_next})) 1

    fun is_refinement @{mpat "Trueprop (hn_refine _ _ _ _ _)"} = true
      | is_refinement _ = false

    fun local_step outer state =
      let
        val ((_, goal), inner) = Variable.focus_cterm NONE (Thm.cprem_of state 1) outer
        val (prems, target) = Logic.strip_horn (Thm.term_of goal)
        val index = Unsynchronized.ref (Thm.maxidx_of state)
        fun shorten (t as f $ x) =
              if is_Var (head_of f) then Var (("result", Unsynchronized.inc index), fastype_of t)
              else shorten f $ shorten x
          | shorten t = t
        val join = Sepref_Frame.is_merge target
        val hypotheses = if join then [] else filter (is_refinement o Logic.strip_assums_concl) prems
        val task = Logic.list_implies (hypotheses, shorten target)
        val solve = if join then translate else REPEAT_DETERM (step inner)
        fun finish proof =
          let
            val rules = Variable.export inner outer [Goal.conclude proof]
            val premise = Sepref_Constraints.slot_constraint_tac ORELSE' Refine_Util.rprems_tac outer
          in (resolve_tac outer rules THEN_ALL_NEW premise) 1 state end
      in
        task |> Thm.cterm_of inner |> Goal.init
        |> (Sepref_Constraints.create_slot_tac THEN solve THEN Sepref_Constraints.dest_slot_tac 1)
        |> Seq.maps finish
      end
    and step outer state = SUBGOAL (fn (goal, _) =>
      case Logic.strip_assums_concl goal of
        @{mpat "Trueprop (_ \<turnstile> _)"} => match_frame ORELSE translate
      | target =>
          if Sepref_Frame.is_merge target orelse
             (is_refinement target andalso length (Logic.strip_params goal) >= 12)
          then local_step outer ORELSE translate
          else translate) 1 state
  in SIMPLE_METHOD (REPEAT_DETERM (step ctxt) THEN Sepref_Constraints.process_constraint_slot ctxt) end)\<close>

method sepref_nested =
  (sepref_dbg_preproc, sepref_dbg_cons_init, sepref_dbg_id,
   sepref_dbg_monadify, sepref_dbg_opt_init, nested_translation,
   sepref_dbg_opt, sepref_dbg_cons_solve, sepref_dbg_cons_solve, sepref_dbg_constraints)

end
