theory Mikan_Export
  imports Mikan_MIKAN_LLVM.Mikan_W
begin

declare mikan_word_abi_def[llvm_code]
declare mikan_verified_impl_def[llvm_inline] wb_band_impl_def[llvm_inline]
declare dfree_impl_def[llvm_inline] narrayo_new_def[llvm_inline]

declare wbb_body_impl_raw[llvm_inline]
declare wb_execute_impl_raw[llvm_inline]
declare wbb_kids_impl_raw[llvm_inline]
declare wbb_kid_step_impl_raw[llvm_inline]
declare wbb_call_impl_raw[llvm_inline]

text \<open>The exporter expects unconditional code equations. Some Sepref code
  entries retain their local initialization premises. In this export-only
  context replace those entries by the already defined unconditional raw
  equation for the same constant when available.\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of lthy
    val n = @{named_theorems llvm_code}
    val old = Named_Theorems.get lthy n
    val bad = filter_out (LLC_Lib.is_eqn o Thm.prop_of) old
    fun raw th =
      (case try (LLC_Lib.head_of_eqn o Thm.concl_of) th of
        SOME (Const (c, _)) =>
          (case try (Thm.axiom thy) (c ^ "_def_raw") of
            SOME def =>
              if Thm.nprems_of def = 0 andalso
                 (case LLC_Lib.head_of_eqn_thm def of Const (x, _) => x = c | _ => false)
              then SOME def else NONE
          | NONE => NONE)
      | _ => NONE)
    val defs = map_filter raw bad
    val _ = writeln ("Unconditional code equations substituted: " ^ string_of_int (length defs) ^
      " of " ^ string_of_int (length bad))
  in Local_Theory.declaration {syntax = false, pervasive = false}
    (fn phi => fold (Named_Theorems.del_thm n o Morphism.thm phi) bad #>
               fold (Named_Theorems.add_thm n o Morphism.thm phi) defs) lthy end
\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of lthy
    fun helper c =
      (exists (fn p => String.isPrefix p c)
        ["Exec_W.", "Dyn.", "Heavy_W.", "Merge_W.", "Finish_W.", "Collect_W.",
         "Trial_W.", "Reader_W.", "Search_W.", "Radix_W.", "Dijkstra_W.", "Shape_W.", "Heap_W."]
        orelse exists (fn p => String.isPrefix p c) ["Band_W.", "Mikan_W."])
      andalso String.isSuffix "_impl" c andalso c <> @{const_name wb_band_impl}
    val cs = filter helper (map fst (#constants (Consts.dest (Sign.consts_of thy))))
    val defs = map_filter (fn c => try (Thm.axiom thy) (c ^ "_def_raw")) cs
    val _ = writeln ("Inlined conservative machine definitions: " ^ string_of_int (length defs))
  in Local_Theory.declaration {syntax = false, pervasive = false}
     (fn phi => fold (Named_Simpsets.add_simp @{named_simpset llvm_inline} o Morphism.thm phi) defs) lthy end
\<close>

lemma wb_band_emit_mono[partial_function_mono]:
  "M.mono_body (\<lambda>rec. wbb_body_impl (\<lambda>x. ll_call (rec x)) a)"
  by (rule mono_body_consume[OF wbb_body_impl_mono])

ML_file "Mikan_Export.ML"

local_setup \<open>fn lthy =>
  let
    val output = getenv "MIKAN_LLVM_OUTPUT"
    val _ = if output = "" then error "Set MIKAN_LLVM_OUTPUT to the destination LLVM file" else ()
    val entry = @{term "mikan_word_abi :: (1024 word \<times> 1024 word \<times> 1024 word
      \<times> (1024 word \<times> 1024 word \<times> 1024 word) ptr) \<Rightarrow> _"}
  in Mikan_Export.write (Path.explode output) "mikan_verified" entry lthy end
\<close>

end
