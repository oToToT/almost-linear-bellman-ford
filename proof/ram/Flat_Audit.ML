(* Flatness audit for programs in the tick monad. *)
structure Flat_Audit =
struct

fun is_abs (Abs _) = true | is_abs _ = false;
fun str ctxt t = YXML.content_of (Print_Mode.setmp [] (Syntax.string_of_term ctxt) t);
fun is_tick T = (case body_type T of Type (n, _) => n = @{type_name tick} | _ => false);

(* Equations: the package's specification rules, else the definitional axiom. *)
fun head_const t = (case head_of t of Const (n, _) => SOME n | _ => NONE);
fun eq_parts prop = (case prop of
    @{const Trueprop} $ (Const (@{const_name HOL.eq}, _) $ l $ r) => SOME (l, r)
  | Const (@{const_name Pure.eq}, _) $ l $ r => SOME (l, r) | _ => NONE);
fun def_axioms thy n =
  Theory.all_axioms_of thy |> map_filter (fn (_, prop) =>
    (case eq_parts prop of SOME (l, r) => if head_const l = SOME n then SOME (l, r) else NONE | NONE => NONE));
fun equations ctxt n =
  let
    val thy = Proof_Context.theory_of ctxt
    val T = Sign.the_const_type thy n
    val rules = (Spec_Rules.retrieve ctxt (Const (n, T)) |> maps #rules) handle TYPE _ => []
    val from_rules = rules |> map_filter (fn th =>
      if Thm.nprems_of th > 0 then NONE else
      (case eq_parts (Thm.prop_of th) of SOME (l, r) => if head_const l = SOME n then SOME (l, r) else NONE | NONE => NONE))
    (* the one premise allowed is the predicate of the program's own locale on its parameters *)
    fun locale_prem th = (case (Thm.prems_of th, eq_parts (Thm.concl_of th)) of
        ([], _) => true
      | ([@{const Trueprop} $ p], SOME (l, _)) =>
          (case strip_comb p of
             (Const (loc, _), ps) => Long_Name.base_name (Long_Name.qualifier n) = Long_Name.base_name loc andalso
               is_some (try (Locale.check (Proof_Context.theory_of ctxt)) (loc, Position.none)) andalso
               forall is_Var ps andalso not (has_duplicates (op =) ps)
           | _ => false)
      | _ => false);
    fun from_thms ths = ths |> map_filter (fn th =>
      if not (locale_prem th) then NONE else
      (case eq_parts (Thm.concl_of th) of SOME (l, r) => if head_const l = SOME n then SOME (l, r) else NONE | NONE => NONE))
    val simps = (Global_Theory.get_thms thy (n ^ ".simps") handle ERROR _ => []) |> from_thms
  in if not (null from_rules) then from_rules else if not (null simps) then simps else def_axioms thy n end
  handle TYPE _ => [];

(* Bound variables of the equation's left side become free variables. *)
fun strip_lams (Abs (x, T, b)) = let val (v, b') = Term.dest_abs_global (Abs (x, T, b)) in
      (case strip_lams b' of (vs, c) => (Free v :: vs, c)) end
  | strip_lams t = ([], t);
fun body_of (l, r) = snd (strip_lams (Envir.eta_long [] r));
(* The parameters in order: the left side's arguments, then the abstracted ones. *)
fun params_of_eq (l, r) = snd (strip_comb l) @ fst (strip_lams (Envir.eta_long [] r));

val prim = [
  @{const_name HOL.conj}, @{const_name HOL.disj}, @{const_name HOL.Not}, @{const_name HOL.implies},
  @{const_name HOL.True}, @{const_name HOL.False}, @{const_name HOL.If}, @{const_name HOL.Let},
  @{const_name Nat.Suc}, @{const_name Groups.zero_class.zero}, @{const_name Groups.one_class.one},
  @{const_name Groups.plus_class.plus}, @{const_name Groups.minus_class.minus},
  @{const_name Groups.times_class.times}, @{const_name Groups.uminus_class.uminus},
  @{const_name Groups.abs_class.abs}, @{const_name Rings.divide_class.divide},
  @{const_name Rings.modulo_class.modulo}, @{const_name Orderings.ord_class.less},
  @{const_name Orderings.ord_class.less_eq}, @{const_name Orderings.ord_class.min},
  @{const_name Orderings.ord_class.max}, @{const_name Nat.semiring_1_class.of_nat},
  @{const_name Int.nat}, @{const_name Num.numeral_class.numeral}, @{const_name Num.num.One},
  @{const_name Num.num.Bit0}, @{const_name Num.num.Bit1},
  @{const_name Bit_Operations.semiring_bit_operations_class.take_bit},
  @{const_name Bit_Operations.semiring_bit_operations_class.drop_bit},
  @{const_name Bit_Operations.semiring_bit_operations_class.xor},
  @{const_name Product_Type.prod.fst}, @{const_name Product_Type.prod.snd},
  @{const_name Product_Type.prod.case_prod},
  @{const_name Option.option.map_option},
  @{const_name List.nth}, @{const_name List.list_update}, @{const_name Nat.size_class.size},
  @{const_name List.list.hd}, @{const_name List.list.tl}, @{const_name List.last}, @{const_name List.butlast},
  @{const_name Fun.comp}, @{const_name Fun.id}];

fun ctr_or_case ctxt n =
  is_some (Ctr_Sugar.ctr_sugar_of_case ctxt n) orelse
  (case try (Sign.the_const_type (Proof_Context.theory_of ctxt)) n of
     SOME T => (case body_type T of
         Type (ty, _) => (case Ctr_Sugar.ctr_sugar_of ctxt ty of
             SOME {ctrs, ...} => exists (fn c => (case c of Const (m, _) => m = n | _ => false)) ctrs
           | NONE => false)
       | _ => false)
   | NONE => false);

val memo = Unsynchronized.ref (Symtab.empty : string list Symtab.table);

fun is_two t = (case t of Const (@{const_name Num.numeral_class.numeral}, _) $ (Const (@{const_name Num.num.Bit0}, _) $ Const (@{const_name Num.num.One}, _)) => true | _ => false);

(* Offences of an expression of constant size; [] when flat. *)
fun flat ctxt t =
  let
    fun go (Const (@{const_name HOL.eq}, Type (_, [T, _])) $ a $ b) acc =
          (case (a, b) of
             (_, Const (@{const_name List.list.Nil}, _)) => go a acc
           | (Const (@{const_name List.list.Nil}, _), _) => go b acc
           | _ => if exists_subtype (fn Type (n, _) => n = @{type_name list} | _ => false) T
                  then "equality of lists" :: acc else go a (go b acc))
      | go (Const (@{const_name HOL.eq}, _)) acc = acc
      | go (Const (@{const_name List.append}, _) $ a $ (Const (@{const_name List.list.Cons}, _) $ x $ Const (@{const_name List.list.Nil}, _))) acc = go a (go x acc)
      | go (Const (@{const_name Power.power_class.power}, _) $ _ $ _) acc = "power outside its own step" :: acc
      | go (Const (@{const_name Bit_Operations.semiring_bit_operations_class.push_bit}, _) $ _ $ _) acc =
          "left shift outside its own step" :: acc
      | go (Const (n, T)) acc =
          if member (op =) prim n orelse ctr_or_case ctxt n then acc
          else if is_tick T then ("program " ^ n ^ " inside an expression") :: acc
          else (case helper ctxt n of [] => acc | bs => (n ^ " {" ^ space_implode ", " bs ^ "}") :: acc)
      | go (f $ x) acc = go f (go x acc)
      | go (Abs (_, _, b)) acc = go b acc
      | go _ acc = acc
  in distinct (op =) (go t []) end
and helper ctxt n =
  (case Symtab.lookup (!memo) n of SOME bs => bs | NONE =>
    let
      val _ = memo := Symtab.update (n, ["recursive"]) (!memo)
      val eqs = equations ctxt n
      val bs = if null eqs then ["no equations"] else maps (fn e => flat ctxt (body_of e)) eqs
      val bs = if length bs > 3 then take 3 bs @ ["..."] else bs
      val _ = memo := Symtab.update (n, bs) (!memo)
    in bs end);

(* Values that need no work: variables, literals, constructors, pairs, projections, closures. *)
fun is_fun t = (case try fastype_of t of SOME (Type ("fun", [_, U])) => not (is_tick (body_type U)) | _ => false);
fun trivial ctxt t =
  if is_fun t then null (flat ctxt t) else
  (case strip_comb t of
     (Free _, args) => forall (trivial ctxt) args | (Bound _, []) => true | (Var _, args) => forall (trivial ctxt) args
   | (Abs _, []) => null (flat ctxt t)
   | (Const (n, T), args) =>
       if n = @{const_name Num.numeral_class.numeral} then true
       else if member (op =) [@{const_name Groups.zero_class.zero}, @{const_name Groups.one_class.one},
                @{const_name Product_Type.prod.fst}, @{const_name Product_Type.prod.snd},
                @{const_name Nat.semiring_1_class.of_nat}, @{const_name Int.nat}, @{const_name HOL.If},
                @{const_name List.nth}, @{const_name List.list.hd}, @{const_name List.list.tl},
                @{const_name List.last}, @{const_name List.butlast}, @{const_name Nat.size_class.size},
                @{const_name HOL.True}, @{const_name HOL.False}, @{const_name Option.option.map_option}] n
            orelse (ctr_or_case ctxt n andalso not (is_some (Ctr_Sugar.ctr_sugar_of_case ctxt n)))
         then forall (trivial ctxt) args
       else if null args andalso not (is_tick T) andalso length (binder_types T) > 0 then null (helper ctxt n)
       else false
   | _ => false);

fun numeral t = (case t of
    Const (@{const_name Num.numeral_class.numeral}, _) $ _ => true
  | Const (@{const_name Groups.zero_class.zero}, _) => true
  | Const (@{const_name Groups.one_class.one}, _) => true
  | Const (@{const_name Nat.Suc}, _) $ u => numeral u
  | _ => false);
fun positive_numeral t = numeral t andalso (case t of Const (@{const_name Groups.zero_class.zero}, _) => false | _ => true);
(* A charge that is at least one whatever its variables are. *)
fun positive t = positive_numeral t orelse (case t of
    Const (@{const_name Nat.Suc}, _) $ _ => true
  | Const (@{const_name Groups.plus_class.plus}, _) $ a $ b => positive a orelse positive b
  | Const (@{const_name Groups.times_class.times}, _) $ a $ b => positive a andalso positive b
  | _ => false);

fun step_offences ctxt c e =
  (case e of
     Const (@{const_name Power.power_class.power}, _) $ b $ x =>
       if numeral c andalso is_two b then flat ctxt x else ["power of a base other than 2"]
   | Const (@{const_name Bit_Operations.semiring_bit_operations_class.push_bit}, _) $ k $ x =>
       if numeral c then flat ctxt k @ flat ctxt x else ["left shift charged other than a constant"]
   | Const (@{const_name Product_Type.Unity}, _) => []
   | Const (@{const_name List.upt}, _) $ Const (@{const_name Groups.zero_class.zero}, _) $ n =>
       let val ok = (case c of
           Const (@{const_name Groups.plus_class.plus}, _) $ n' $ Const (@{const_name Groups.one_class.one}, _) => n' aconv n
         | Const (@{const_name Nat.Suc}, _) $ n' => n' aconv n
         | _ => false)
       in if ok then flat ctxt n else ["range charged other than its length plus one"] end
   | Const (@{const_name List.replicate}, _) $ n $ x =>
       let val ok = (case c of
           Const (@{const_name Groups.plus_class.plus}, _) $ n' $ Const (@{const_name Groups.one_class.one}, _) => n' aconv n
         | Const (@{const_name Nat.Suc}, _) $ n' => n' aconv n
         | _ => false)
       in if ok then flat ctxt n @ flat ctxt x else ["allocation charged other than its length plus one"] end
   | _ => if numeral c then flat ctxt e else ["variable charge"]);

(* Path kinds: P = pays a step, Z = pays nothing and calls nothing, C = calls without paying. *)
datatype kind = P | Z | C;
fun seq ks1 ks2 = distinct (op =) (maps (fn k1 => map (fn k2 =>
  if k1 = P orelse k2 = P then P else if k1 = Z andalso k2 = Z then Z else C) ks2) ks1);

val programs = Unsynchronized.ref (Symtab.empty : kind list Symtab.table);
val stack = Unsynchronized.ref ([] : string list);
val offences = Unsynchronized.ref ([] : string list);
(* Charge parameters: a step may charge a parameter of its program if every call passes a positive
   numeral there, or a charge parameter of the caller. *)
val params_of = Unsynchronized.ref (Symtab.empty : term list Symtab.table);
val reqs = Unsynchronized.ref (Symtab.empty : int list Symtab.table);
val calls = Unsynchronized.ref ([] : (string * string * term list * term list) list);
fun index_in ps c = (case find_index (fn p => p aconv c) ps of ~1 => NONE | i => SOME i);
fun cur_params n = the_default [] (Symtab.lookup (!params_of) n);
fun param_index n c = index_in (cur_params n) c;
fun require n i = reqs := Symtab.map_default (n, []) (insert (op =) i) (!reqs);
val edges = Unsynchronized.ref ([] : string list);
fun offend n msg = offences := (n ^ ": " ^ msg) :: !offences;
(* A program passed as an argument while it is itself being audited (it passes itself on) is
   taken to pay, and checked once its own paths are known; the call it is passed to counts as
   paying nothing, so the path that makes it must pay by itself (else a program could pay only
   through its own recursive calls). *)
val owed = Unsynchronized.ref ([] : (string * string) list);
val passed_self = Unsynchronized.ref false;

fun program ctxt n =
  (case Symtab.lookup (!programs) n of SOME ks => ks | NONE =>
    if member (op =) (!stack) n then [C] else
    let
      val _ = stack := n :: !stack
      val eqs = equations ctxt n
      val _ = if null eqs then offend n "no equations" else ()
      val ks = distinct (op =) (maps (fn e => (params_of := Symtab.update (n, params_of_eq e) (!params_of);
        body ctxt n (body_of e))) eqs)
      val _ = if member (op =) ks C then offend n "a path calls a program without paying a step" else ()
      val _ = stack := tl (!stack)
      val _ = programs := Symtab.update (n, ks) (!programs)
    in ks end)

and arg ctxt n a =
  if trivial ctxt a then ()
  else offend n ("argument is not a plain value: " ^ str ctxt a ^ "  " ^ space_implode ", " (flat ctxt a))

(* Kinds of the paths of a program term t. *)
and body ctxt n t =
  (case strip_comb t of
     (Const (@{const_name Tick.step}, _), [c, e]) =>
       (case (if numeral c orelse e = @{term "()"} then NONE else param_index n c) of
          SOME i => (require n i;
            List.app (fn b => offend n ("step " ^ str ctxt c ^ " | " ^ str ctxt e ^ "  <" ^ b ^ ">")) (flat ctxt e); [P])
        | NONE =>
          (List.app (fn b => offend n ("step " ^ str ctxt c ^ " | " ^ str ctxt e ^ "  <" ^ b ^ ">")) (step_offences ctxt c e);
           if positive c then [P] else [Z]))
   | (Const (@{const_name Tick.tret}, _), [x]) => (arg ctxt n x; [Z])
   | (Const (@{const_name Tick.tbind}, _), [a, f]) => seq (body ctxt n a) (lam ctxt n f)
   | (Const (@{const_name Tick.twhile}, _), [c, b, f, s]) =>
       (if positive_numeral c then () else offend n "loop test charged nothing";
        (case flat ctxt b of [] => () | bs => offend n ("loop test is not flat: " ^ space_implode ", " bs));
        lam ctxt n f; arg ctxt n s; [P])
   | (Const (@{const_name HOL.If}, _), [c, x, y]) =>
       ((case flat ctxt c of [] => () | bs => offend n ("test is not flat: " ^ str ctxt c ^ "  " ^ space_implode ", " bs));
        distinct (op =) (body ctxt n x @ body ctxt n y))
   | (Const (@{const_name HOL.Let}, _), [x, f]) => (arg ctxt n x; lam ctxt n f)
   | (Const (m, T), args) =>
       if is_some (Ctr_Sugar.ctr_sugar_of_case ctxt m) orelse m = @{const_name Product_Type.prod.case_prod} then
         let val nb = length (binder_types T) - 1
         in if length args < nb + 1 then (offend n ("partial case " ^ str ctxt t); [C]) else
           (arg ctxt n (nth args nb);
            distinct (op =) (maps (lam ctxt n) (take nb args)) |> (fn ks => ks))
         end
       else if is_tick T then
         let
           val _ = edges := (n ^ " -> " ^ m) :: !edges
           val _ = calls := (n, m, args, cur_params n) :: !calls
           val recursive0 = member (op =) (!stack) m
           val ks = program ctxt m
           val recursive = recursive0
           fun counter a = recursive andalso (case a of
               Const (@{const_name Nat.Suc}, _) $ x => trivial ctxt x
             | Const (@{const_name Groups.plus_class.plus}, _) $ x $ Const (@{const_name Groups.one_class.one}, _) => trivial ctxt x
             | _ => false)
           val outer = !passed_self
           val _ = passed_self := false
           val _ = List.app (fn a => if counter a then () else if (is_tick (fastype_of a) handle TERM _ => false) then
                 (if prog_arg ctxt n a = [P] then () else offend n ("a program passed as an argument may pay nothing: " ^ str ctxt a))
               else arg ctxt n a) args
           val self = !passed_self
           val _ = passed_self := outer
         in if ks = [P] andalso not self then [P] else [C] end
       else (offend n ("not a program: " ^ str ctxt t); [C])
   | (Var (_, T), args) =>
       if is_tick T then (List.app (arg ctxt n) args; [P]) else (offend n ("not a program: " ^ str ctxt t); [C])
   | (Free (_, T), args) =>
       if is_tick T then (List.app (arg ctxt n) args; [P]) else (offend n ("not a program: " ^ str ctxt t); [C])
   | (Abs _, _) => (offend n ("redex " ^ str ctxt t); [C])
   | _ => (offend n ("unknown program " ^ str ctxt t); [C]))

(* A program given as an argument: a program being audited, passed on to itself, or as below. *)
and prog_arg ctxt n a =
  let
    fun strip (t as Abs _) = strip (snd (Term.dest_abs_global t)) | strip t = t
    val b = strip a
  in
    (case strip_comb b of
       (Const (m, T), args) =>
         if is_tick (body_type T) andalso member (op =) (!stack) m then
           (edges := (n ^ " -> " ^ m) :: !edges; calls := (n, m, args, cur_params n) :: !calls;
            List.app (arg ctxt n) args; owed := (n, m) :: !owed; passed_self := true; [P])
         else lam ctxt n a
     | _ => lam ctxt n a)
  end

(* A function returning a program: a lambda, or a partially applied program. *)
and lam ctxt n f =
  (case f of
     Abs _ => let val (_, b) = Term.dest_abs_global f in lam ctxt n b end
   | _ => if is_tick (fastype_of f) andalso not (is_abs f) andalso
            (case head_of f of Const (m, T) => body_type T = fastype_of f orelse length (snd (strip_comb f)) < length (binder_types T) | _ => false)
            andalso length (binder_types (fastype_of f)) > 0
          then (case strip_comb f of (Const (m, _), args) => (edges := (n ^ " -> " ^ m) :: !edges; calls := (n, m, args, cur_params n) :: !calls;
                  (List.app (arg ctxt n) args; let val ks = program ctxt m in if ks = [P] then [P] else [C] end))
                | _ => [C])
          else body ctxt n f)
  handle TERM _ => body ctxt n f;

(* Audit the programs reachable from n: their names and the offences found. *)
fun check ctxt n =
  let
    val _ = (memo := Symtab.empty; programs := Symtab.empty; stack := []; offences := []; edges := [];
             params_of := Symtab.empty; reqs := Symtab.empty; calls := []; owed := []; passed_self := false)
    val _ = program ctxt n
    val _ = List.app (fn (caller, m) => if Symtab.lookup (!programs) m = SOME [P] then ()
        else offend caller ("a program passed as an argument may pay nothing: " ^ m)) (!owed)
    val names = Symtab.keys (!programs)
    (* propagate charge parameters to callers, then check every call *)
    fun pass () = fold (fn (caller, callee, args, ps) => fn changed =>
        fold (fn i => fn ch => if i >= length args then ch else
            (case (if numeral (nth args i) then NONE else index_in ps (nth args i)) of
               SOME j => if member (op =) (the_default [] (Symtab.lookup (!reqs) caller)) j then ch
                         else (require caller j; true)
             | NONE => ch))
          (the_default [] (Symtab.lookup (!reqs) callee)) changed) (!calls) false
    fun fix () = if pass () then fix () else ()
    val _ = fix ()
    val _ = List.app (fn (caller, callee, args, ps) =>
        List.app (fn i =>
          if i >= length args then offend caller ("charge parameter " ^ string_of_int i ^ " of " ^ callee ^ " not passed")
          else let val a = nth args i in
            if positive_numeral a orelse is_some (index_in ps a) then ()
            else offend caller ("charge parameter of " ^ callee ^ " is not a positive numeral: " ^ str ctxt a) end)
        (the_default [] (Symtab.lookup (!reqs) callee))) (distinct (op =) (!calls))
    val _ = (case Symtab.lookup (!reqs) n of SOME (_ :: _) => offend n "the top program has charge parameters" | _ => ())
  in (names, distinct (op =) (rev (!offences))) end;

fun run ctxt n path =
  let val (names, offs) = check ctxt n
  in
    File.write (Path.explode path)
      (cat_lines (("PROGRAMS " ^ string_of_int (length names) ^ ": " ^ space_implode " " names) ::
        offs @ ["EDGES"] @ distinct (op =) (rev (!edges))));
    (length names, length offs)
  end;

end;
