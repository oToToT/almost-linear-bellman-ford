section \<open>Extraction of the band public solver\<close>
theory Band_Code
  imports Band_Public "Mikan_Adaptive.Staged_Code"
begin

text \<open>The band constants below are defined in the assumption-free parameters of the band
  divider, the budgeted searches and the word rows. Their kernel definitions serve as code
  equations, as for the staged solver. The recursion itself is the primitive recursive
  \<open>band_regions\<close>.\<close>
setup \<open>fn thy => Code.declare_default_eqns_global
  (map (fn c => (code_definition thy c, true))
    [@{const_name staged_sssp.band_answer}, @{const_name word_rows.band_correct},
     @{const_name word_rows.band_shape_at}, @{const_name band_divider.band_shape},
     @{const_name band_divider.band_heavy_node}, @{const_name band_divider.heavy_pick},
     @{const_name band_csr.budget_trial}, @{const_name band_csr.band_run},
     @{const_name band_csr.side_at}, @{const_name band_divider.bG},
     @{const_name band_divider.bN}, @{const_name band_divider.bS},
     @{const_name band_divider.bH}, @{const_name band_divider.hS},
     @{const_name band_divider.lrad}, @{const_name band_divider.hvrad},
     @{const_name band_divider.lw}, @{const_name band_divider.hw}]) thy\<close>

lemma band_execution_examples:
  "band_public 3 [(0,1,-(2^130)),(1,2,-1)] 0 =
     Some(Distances [Some 0, Some (-(2^130)), Some (-(2^130)-1)])"
  "band_public 2 [(0,1,-(2^130)),(1,0,2^130-1)] 0 = Some Negative_Cycle"
  "band_public 2 [(0,2,0)] 0=None"
  "band_public 24 reverse_chain_fixture 0 =
     Some(Distances (Some 0 # map (\<lambda>i. Some (2^130 - 17*int (23-i))) [1..<24]))"
  by eval+

export_code band_public nat_of_integer int_of_integer integer_of_int Negative_Cycle Overflow Distances in SML module_name Band_SSSP file_prefix band_sssp
export_code band_public checking SML
end
