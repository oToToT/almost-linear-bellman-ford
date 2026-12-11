(* Lower wide allocation counts without wrapping. All other instructions
   use the unmodified Isabelle-LLVM backend. *)
structure Mikan_Export =
struct
  open LLC_Intermediate

  val malloc = @{const_name ll_malloc}
  fun var ty name = (ty, OVar name)
  fun bind_instr name operands dst next = BlBind (SOME dst, CmInstr (name, operands), next)

  fun bound_names (BlReturn _) = []
    | bound_names (BlBind (dst, cmd, rest)) = map snd (the_list dst) @ nested_names cmd @ bound_names rest
  and nested_names (CmIf (_, yes, no)) = bound_names yes @ bound_names no
    | nested_names (CmWhile ((_, name), test, body, _)) = name :: (bound_names test @ bound_names body)
    | nested_names _ = []

  fun lower_eqn (EQN (result, proc, params, code)) =
    let
      val names = Unsynchronized.ref (fold Name.declare (map snd params @ bound_names code) Name.context)
      fun fresh ty stem =
        let val (name, names') = Name.variant stem (!names)
        in names := names'; (ty, name) end
      val guarded = Unsynchronized.ref 0
      val size = TInt 64

      fun block (BlBind (dst, CmInstr (opname, [OOType elem, OOOp (n as (wide as TInt bits, _))]), rest)) =
            if opname <> malloc orelse bits <= 64 then
              BlBind (dst, CmInstr (opname, [OOType elem, OOOp n]), block rest)
            else
              let
                val _ = guarded := !guarded + 1
                val narrow = fresh size "mikan_count"
                val restored = fresh wide "mikan_count_restored"
                val fits = fresh (TInt 1) "mikan_count_fits"
                val ptr = TPtr elem
                val allocation = fresh ptr "mikan_allocation"
                val yes = bind_instr malloc [OOType elem, OOOp (var size (snd narrow))]
                  allocation (BlReturn (SOME (var ptr (snd allocation))))
                val no = BlBind (NONE, CmCall (NONE, "llvm.trap", []),
                  BlReturn (SOME (ptr, OConst CNull)))
              in
                bind_instr @{const_name ll_trunc} [OOOp n, OOType size] narrow
                  (bind_instr @{const_name ll_zext} [OOOp (var size (snd narrow)), OOType wide] restored
                    (bind_instr @{const_name ll_icmp_eq} [OOOp n, OOOp (var wide (snd restored))] fits
                      (BlBind (dst, CmIf (var (TInt 1) (snd fits), yes, no), block rest))))
              end
        | block (BlBind (dst, CmIf (test, yes, no), rest)) =
            BlBind (dst, CmIf (test, block yes, block no), block rest)
        | block (BlBind (dst, CmWhile (state, test, body, init), rest)) =
            BlBind (dst, CmWhile (state, block test, block body, init), block rest)
        | block (BlBind (dst, command, rest)) = BlBind (dst, command, block rest)
        | block ret = ret
      val code' = block code
    in (EQN (result, proc, params, code'), !guarded) end

  fun write file sym term lthy =
    let
      val lthy = Config.put Syntax_Trans.eta_contract false lthy
        |> Local_Theory.begin_nested |> snd
      val _ = writeln "Gathering Isabelle-LLVM code equations"
      val (thms, lthy) = LLC_Preprocessor.gather_code_thms [term] lthy
      val _ = if null (Thm_Deps.all_oracles thms) then () else error "Code equations contain oracle dependencies"
      val _ = writeln ("Translating " ^ string_of_int (length thms) ^ " oracle-free code equations")
      val names = LLC_Compiler.compute_fun_names [(term, sym)] thms
      val (types, eqns) = LLC_Compiler.parse_cthms names thms lthy
      val (eqns, guarded) = split_list (map lower_eqn eqns)
      val count = fold (fn n => fn sum => n + sum) guarded 0
      val _ = writeln ("Wide allocation sites guarded: " ^ string_of_int count)
      val ir = LLC_Backend.compile_to_llvm lthy (types, eqns)
      val ir = ir ^ (if count = 0 then "" else "\ndeclare void @llvm.trap() noreturn\n")
      val _ = File.write file ir
      val _ = writeln ("Wrote " ^ Path.print file)
    in Local_Theory.end_nested lthy end
end
