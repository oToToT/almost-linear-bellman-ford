section \<open>Inlining for the LLVM export\<close>
theory Solver_Export
  imports Dense_Out
begin

text \<open>The checked entry points (\<open>Entry\<close>) are exported with this setup.\<close>

text \<open>Synthesised functions are inlined into their callers, except where the abstract program
  calls them through \<open>mop_call\<close>: the region scan, the split and the merge of the recursive
  potential, the potential itself, and the solver after the DFS. Those become functions of
  their own. The library's option-array allocation has no code equation of its own.\<close>

text \<open>The light trial uses \<open>log2_iter_impl\<close> in a plain bind and has it inlined; the sort of the
  preparation calls the same function through \<open>ll_call\<close>. Inlining it there would leave a loop
  where a call is expected, so it is inlined only in bind position.\<close>

schematic_goal log2_bind_inline: "Monad.bind (W64.log2_iter_impl x) f = ?R"
  unfolding W64.log2_iter_impl_def by (rule refl)
declare W64.log2_iter_impl_def[llvm_inline del] log2_bind_inline[llvm_inline]

declare narrayo_new_def[llvm_inline]
declare region_scan_impl_def[llvm_inline del] merge_region_impl_def[llvm_inline del]

declare Bit_Length.bits_impl_def[llvm_inline] Ordered_Scan.scan_impl_def[llvm_inline] dijkstra_impl_def[llvm_inline]
  side_trial_impl_def[llvm_inline] center_trials_impl_def[llvm_inline]

declare new_cover_impl_def[llvm_inline] mark_prefix_impl_def[llvm_inline] volume_prefix_impl_def[llvm_inline]
  copy_prefix_impl_def[llvm_inline] mark_test_impl_def[llvm_inline] filter_marked_impl_def[llvm_inline]
  accept_side_impl_def[llvm_inline] drop_pads_impl_def[llvm_inline] light_cover0_impl_def[llvm_inline]
  light_cover1_impl_def[llvm_inline] heavy_split_impl_def[llvm_inline]

declare new_children_impl_def[llvm_inline] drop_children_impl_def[llvm_inline] count_nonempty_impl_def[llvm_inline]

declare double_prices_impl_def[llvm_inline] scale_costs_impl_def[llvm_inline] add_corr_impl_def[llvm_inline]
  scaling_loop_impl_def[llvm_inline]

declare gather64_impl_def[llvm_inline] gatherw_impl_def[llvm_inline] Solver_Prog.bits_impl_def[llvm_inline]
  negative_impl_def[llvm_inline] bits_wide_impl_def[llvm_inline] pow2_impl_def[llvm_inline] mass_impl_def[llvm_inline]
  sw_impl_def[llvm_inline] params_impl_def[llvm_inline] setup_impl_def[llvm_inline] finish_scan_impl_def[llvm_inline]
  finish_dist_impl_def[llvm_inline] price_finish_impl_def[llvm_inline] scaled_impl_def[llvm_inline]
  compact_impl_def[llvm_inline]

declare split_records_impl_def[llvm_inline] order_impl_def[llvm_inline] sparse_out_impl_def[llvm_inline]
  mikan_solve_impl_def[llvm_inline]

end
