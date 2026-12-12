section \<open>Extraction of the staged public solver\<close>
theory Staged_Code imports Staged_Public Finite_Ball "Mikan_Residue.Residue_Code" begin

text \<open>The specializations below unfold the defining equations of the public
  data views. Recursion, finite search and reconstruction use executable HOL
  functions.\<close>
setup \<open>fn thy => Code.declare_default_eqns_global
  (map (fn c => (code_definition thy c, true))
    [@{const_name staged_sssp.answer}, @{const_name staged_sssp.solve_with_correction},
     @{const_name compact_integer_graph.result},
     @{const_name word_rows.correct}, @{const_name word_rows.costs},
     @{const_name word_rows.edges}, @{const_name word_rows.levels},
     @{const_name word_rows.masses}, @{const_name residue_csr.finish_heap},
     @{const_name compact_integer_graph.saved}, @{const_name word_scaling.capped},
     @{const_name csr_regions.staged_layout}, @{const_name csr_regions.next_stage},
     @{const_name csr_regions.outer_pieces}, @{const_name signed_rows.combine},
     @{const_name recursion.vol}, @{const_name residual_division.residual_result},
     @{const_name layout_peeling.reconstruct_from}, @{const_name residual_division.divide_residual},
     @{const_name trace_divider.from_trials}, @{const_name staged_peeling.active_set},
     @{const_name residue_graph.decode}, @{const_name csr_regions.chosen},
     @{const_name queue_view.points}, @{const_name word_scaling.run},
     @{const_name peel_stage.peel}, @{const_name peel_stage.pick_core},
     @{const_name trace_divider.heavy_parts}, @{const_name local_division.collect},
     @{const_name csr_regions.budget_run}, @{const_name center_doubling.run},
     @{const_name queue_view.read_side}, @{const_name queue_view.settled},
     @{const_name ball_queue.select_queue}]) thy\<close>

lemma vertices_code [code_unfold]: "{..<n::nat}=set [0..<n]" by auto

lemma staged_execution_examples:
  "staged_public 3 [(0,1,-(2^130)),(1,2,-1)] 0 =
     Some(Distances [Some 0, Some (-(2^130)), Some (-(2^130)-1)])"
  "staged_public 2 [(0,1,-(2^130)),(1,0,2^130-1)] 0 = Some Negative_Cycle"
  "staged_public 2 [(0,2,0)] 0=None"
  by eval+

text \<open>The reversed chain forces a real decomposition. At retained scale
  nine each negative chain edge has capped cost minus one. Two forward
  passes leave a changed label on the 24-vertex root.\<close>
abbreviation reverse_chain_fixture :: "arc list" where
  "reverse_chain_fixture \<equiv> (0,0,1) # map (\<lambda>i. (0,Suc i,2^130)) [0..<23]
                          @ map (\<lambda>i. (Suc i,i,-17)) [0..<23]"
lemma reverse_chain_requires_split:
  "(let n=24; cs=weighted_records reverse_chain_fixture [0..<n];
      cst=map (\<lambda>z. min (4*int n+4) (z*64 div 512 + 2)) (weights cs)
    in case trial_region n (row_offsets n cs True) (row_heads n cs True) (row_ids n cs True) cst [0..<n] of
      potential_ops.GMore \<Rightarrow> True | _ \<Rightarrow> False)"
  by eval

export_code staged_public nat_of_integer int_of_integer integer_of_int Negative_Cycle Overflow Distances in SML module_name Staged_SSSP file_prefix staged_sssp
export_code staged_public checking SML
end
