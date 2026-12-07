section \<open>Executable public residue solver\<close>
theory Residue_Code imports Residue_Public "HOL-Library.Code_Target_Numeral" begin

text \<open>The recursive programs live in assumption-free data locales.
  For array views and public wrappers defined in graph locales, register the
  kernel definition of each named constant. Looking up the constant in the
  definitions table excludes arbitrary facts or locale assumptions. No code
  equation for a recursive call is taken from this table.\<close>

ML \<open>
fun code_definition thy c =
  (case map_filter #def (Defs.specifications_of (Theory.defs_of thy) (Defs.Const, c)) of
     [name] => Thm.axiom thy name
   | _ => error ("Expected one kernel definition for " ^ c));
\<close>

setup \<open>fn thy => Code.declare_default_eqns_global
  (map (fn c => (code_definition thy c, true))
    [@{const_name input_graph.residue_solve}, @{const_name input_graph.solve_compacted_with},
     @{const_name input_graph.records}, @{const_name compact_graph.restore},
     @{const_name scaling_graph.w0}, @{const_name scaling_graph.solve_at},
     @{const_name scaling_graph.corrections_at},
     @{const_name dial.drun},
     @{const_name dial.buckets0}, @{const_name bsearch.brun}, @{const_name dial.dstep},
     @{const_name dial.relax_arc}, @{const_name dial.bucket_of}, @{const_name bsearch.bstep}, @{const_name bsearch.bdone},
     @{const_name bsearch.brelax},
     @{const_name bsearch.blen}]) thy\<close>

local_setup \<open>Local_Theory.note ((Binding.name "weights_global", []), [code_definition @{theory} @{const_name input_graph.weights_between}]) #> snd\<close>
lemma weight_list [code]:
  "input_graph.weights_between es u v = set (map (snd \<circ> snd) (filter (\<lambda>e. fst e=u \<and> fst(snd e)=v) es))"
  by (auto simp: weights_global image_iff split: prod.splits)

code_datatype potential_ops.GNeg potential_ops.GDone potential_ops.GMore
lemmas [code] = potential_ops.gres.case

text \<open>Expose the constructor case to strict target languages. The
  Gauss--Seidel result chooses whether to split and recurse. Passing all
  three alternatives to an ordinary ML function would evaluate the split
  even when the preliminary passes had already settled the region.\<close>
definition dispatch_pass where
  "dispatch_pass r neg done more = (case r of potential_ops.GNeg \<Rightarrow> neg ()
     | potential_ops.GDone xs \<Rightarrow> done xs | potential_ops.GMore \<Rightarrow> more ())"

lemma dispatch_pass_eqs [code]:
  "dispatch_pass potential_ops.GNeg neg done more = neg ()"
  "dispatch_pass (potential_ops.GDone xs) neg done more = done xs"
  "dispatch_pass potential_ops.GMore neg done more = more ()"
  by (simp_all only: dispatch_pass_def potential_ops.gres.case)

lemma dispatch_pass_code [code_unfold]:
  "(case r of potential_ops.GNeg \<Rightarrow> neg | potential_ops.GDone ys \<Rightarrow> done ys | potential_ops.GMore \<Rightarrow> more)
    = dispatch_pass r (\<lambda>_. neg) done (\<lambda>_. more)"
  by (simp only: dispatch_pass_def)

lemmas [code] = scaling_data.sloop.simps dfs_data.dfs_step.simps potential_ops.potential.simps
  potential_ops.gs_steps.simps potential_ops.gs_loop.simps split_ops.split_loop.simps split_ops.try_center.simps
  shells.lsearch.simps hshells.hsearch.simps merge_ctx.rounds_from.simps

lemmas [code] =
  dfs_data.dfs_def dfs_data.dfs_start_def dfs_data.heads_def

lemmas [code] =
  hshells.hcnt_def hshells.hrad_def hshells.hsz_def

lemmas [code] =
  merge_ctx.K_def merge_ctx.arcs_of_def merge_ctx.closure_def
  merge_ctx.col_def merge_ctx.copies_def merge_ctx.cvs_def
  merge_ctx.cys_def merge_ctx.down_def merge_ctx.edges_def
  merge_ctx.floor_def merge_ctx.low_def merge_ctx.m_def
  merge_ctx.member_def merge_ctx.merge_def merge_ctx.n_def
  merge_ctx.nbk_def merge_ctx.off_def merge_ctx.orig_def
  merge_ctx.region_edges_def merge_ctx.shift_def merge_ctx.sweep_def
  merge_ctx.target_def merge_ctx.total_shift_def

lemmas [code] =
  potential_ops.gpass_def potential_ops.gs_edges_def potential_ops.region_def

lemmas [code] =
  scaling_data.L_def scaling_data.M_def scaling_data.S_def
  scaling_data.add_corr_def scaling_data.costs_def scaling_data.limit_def
  scaling_data.mass_def scaling_data.negative_def scaling_data.scales_def
  scaling_data.shift_def scaling_data.state0_def scaling_data.sw_def

lemmas [code] =
  shells.cnt_def shells.light_at_def shells.rad_def
  shells.sz_def

lemmas [code] =
  split_data.ball_def split_data.renew_def split_data.seid_def
  split_data.sst_def split_data.sto_def

lemmas [code] =
  split_ops.P_def split_ops.T_def split_ops.heavy_cover_def
  split_ops.light_cover_def split_ops.sh_light_def split_ops.split_def
  split_ops.vol_def

lemma bounded_exists [code_unfold]: "(\<exists>i<n. P (i::nat)) = list_ex P [0..<n]" by (auto simp: list_ex_iff)
lemma inc_code [code]: "inc_le inc r = (case inc of None \<Rightarrow> False | Some k \<Rightarrow> k\<le>r)"
  by (cases inc) (auto simp: inc_le_def)

text \<open>Execute the public path, including a nonzero source, parallel edges,
  unreachable negative cycles, true cycles, shortened corrections, and both
  signs of signed-distance overflow.\<close>
lemma public_examples:
  "residue_sssp 4 [(1,0,8),(1,0,-1),(0,2,-1),(2,0,1),(3,3,-7)] 1 =
     Some (Distances [Some (-1),Some 0,Some (-2),None])"
  "residue_sssp 2 [(0,1,-7),(1,1,1)] 0 = Some (Distances [Some 0,Some (-7)])"
  "residue_sssp 2 [(0,1,-2),(1,0,0)] 0 = Some Negative_Cycle"
  "residue_sssp 3 [(0,1,2^63-1),(1,2,1)] 0 = Some Overflow"
  "residue_sssp 3 [(0,1,-(2^63)),(1,2,-1)] 0 = Some Overflow"
  "residue_sssp 2 [(0,2,0)] 0 = None"
  "residue_sssp 0 [] 0 = None"
  by eval+

export_code residue_sssp direct_residue nat_of_integer int_of_integer integer_of_int Negative_Cycle Overflow Distances in SML module_name Residue_SSSP file_prefix residue_sssp
export_code residue_sssp direct_residue nat_of_integer int_of_integer integer_of_int Negative_Cycle Overflow Distances checking SML
end
