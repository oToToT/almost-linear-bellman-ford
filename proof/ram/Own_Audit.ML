(* Ownership audit for programs in the tick monad.

   The step counts read a list as a pointer to an array that also grows and shrinks at both
   ends (a deque): xs ! i, length xs, hd and last read it; tl xs and butlast xs are views of the
   same array; xs[i := v], x # xs and xs @ [x] change it in place and return the same pointer.
   A pair, an option or a constructor holds the pointers of its lists. The audit checks, for
   every program reachable from the top one, that this in-place reading agrees with the
   functional one: no list is read after it was changed, and no list that is shared is changed.

   A path names a list: a variable, then fields (fst, snd, constructor arguments, the tail of a
   matched list) and elements (E, with the index when it is a plain value). A use is
     Spine    a read of numbers from the array itself: its length, a test for [], an element
              that holds no list;
     Borrow   a pointer that lives while one step or one call runs;
     Move     the pointer is stored: in the value of the step, in the result, or by a callee;
     Destroy  the array is changed in place.
   Programs are checked at the types they are called with. For each parameter a program records
   the parts it changes (D) and the parts it stores (M); a call changes, or stores, those parts
   of its arguments. Closures given to programs may change their own arguments (recorded per
   parameter) and store or return what they capture.

   Within one step, uses are ordered as evaluated, arguments first: a change meets no other use
   of the same array except reads inside its own arguments, reads of numbers before it, and
   element pointers taken before it. After a step changes a list, no later step uses it, except
   that writing back the very cell an element was taken from (bk[t := ...] after b <- bk ! t)
   refills it.

   A list stored and still used, stored twice, or returned by a closure that captures it, is
   shared. Every place a stored pointer goes is recorded: a variable, a part of the result, a
   parameter of a callee, the value of a closure. Shared is carried along these, and a change of
   a shared list, or of a part of one, is an error. *)
structure Own_Audit =
struct

datatype kind = Spine | Borrow | Move | Destroy;
datatype seg = F of string | E of string option;
type path = string * seg list;
type pos = string * string * seg list;
type dyn = {tags: (int * int) list, grp: int, within: int list};
type occ = {path: path, kind: kind, tags: (int * int) list, what: string, pos: int, grp: int,
  within: int list, did: int, refill: string option};

val counter = Unsynchronized.ref 0;
fun next () = (counter := !counter + 1; !counter);
fun fresh x = x ^ "#" ^ string_of_int (next ());
fun dest_abs_fresh (Abs (x, T, b)) = let val n = fresh x in (Free (n, T), subst_bound (Free (n, T), b)) end
  | dest_abs_fresh t = raise TERM ("dest_abs_fresh", [t]);
fun strip_abs_fresh (t as Abs _) = let val (v, b) = dest_abs_fresh t; val (vs, b') = strip_abs_fresh b in (v :: vs, b') end
  | strip_abs_fresh t = ([], t);

val str = Flat_Audit.str;
fun vname (Free (n, _)) = n
  | vname (Var ((n, i), _)) = n ^ "." ^ string_of_int i
  | vname _ = "?";
fun is_slot r = String.isPrefix "slot#" r;

fun seg_str (F s) = s | seg_str (E NONE) = "[_]" | seg_str (E (SOME i)) = "[" ^ i ^ "]";
fun path_str (r, ps) = space_implode "." (r :: map seg_str ps);

(* Does a value of this type hold a list? Type variables may; the parameters of a datatype are
   checked at the arguments, so its constructors are read with them as holding none. *)
val holds_memo = Unsynchronized.ref (Symtab.empty : bool Symtab.table);
fun holds_gen ctxt tv T =
  (case T of
     Type (@{type_name list}, _) => true
   | Type ("fun", _) => false
   | Type (n, args) => exists (holds_gen ctxt tv) args orelse ctr_holds ctxt n
   | TFree _ => tv
   | TVar _ => tv)
and ctr_holds ctxt n =
  (case Symtab.lookup (!holds_memo) n of SOME b => b | NONE =>
    let
      val _ = holds_memo := Symtab.update (n, false) (!holds_memo)
      val b = (case Ctr_Sugar.ctr_sugar_of ctxt n of
           SOME {ctrs, ...} => exists (fn c => exists (holds_gen ctxt false) (binder_types (fastype_of c))) ctrs
         | NONE => false)
      val _ = holds_memo := Symtab.update (n, b) (!holds_memo)
    in b end);
fun holds ctxt T = holds_gen ctxt true T;

fun seg_eq (E _) (E _) = true | seg_eq (F a) (F b) = a = b | seg_eq _ _ = false;
fun is_pre [] _ = true | is_pre _ [] = false | is_pre (a :: xs) (b :: ys) = seg_eq a b andalso is_pre xs ys;
fun meets ((r1, p1) : path) ((r2, p2) : path) = r1 = r2 andalso (is_pre p1 p2 orelse is_pre p2 p1);
(* p lies inside an element of q *)
fun in_elem ((r1, p1) : path) ((r2, p2) : path) =
  r1 = r2 andalso length p1 > length p2 andalso is_pre p2 p1 andalso (case nth p1 (length p2) of E _ => true | _ => false);
fun compatible t1 t2 = not (exists (fn (i, s) => exists (fn (j, s') => i = j andalso s <> s') t2) t1);
fun gives k = k = Move orelse k = Destroy;

(* Does a change of path a, or storing it, reach the later use b? A read of numbers from an
   array is not affected by an element taken out of it. *)
fun hits (a : path) (b : occ) =
  meets a (#path b) andalso not (#kind b = Spine andalso in_elem a (#path b));

val conflicts = Unsynchronized.ref ([] : string list);
fun short k = (case space_explode " :: " k of n :: _ => n | [] => k);
fun conflict k msg = conflicts := (short k ^ ": " ^ msg) :: !conflicts;

(* Programs and helpers at their types; the parts of each parameter they change (D) or store
   (M); which arguments the closures given for a parameter change or store. *)
val keys = Unsynchronized.ref (Symtab.empty : (string * typ) Symtab.table);
val dmodes = Unsynchronized.ref (Symtab.empty : seg list list list Symtab.table);
val mmodes = Unsynchronized.ref (Symtab.empty : seg list list list Symtab.table);
val fmodes = Unsynchronized.ref (Symtab.empty : bool list Symtab.table);
val changed = Unsynchronized.ref false;
val trace = Unsynchronized.ref ([] : string list);
val eq_memo = Unsynchronized.ref (Symtab.empty : (term * term) list Symtab.table);

(* Where stored pointers go, what is shared, what is changed. *)
val edges = Unsynchronized.ref ([] : (pos * pos) list);
val seeds = Unsynchronized.ref ([] : (pos * string) list);
val destroyed = Unsynchronized.ref ([] : (pos * string) list);

fun norm_rel ps =
  let val qs = map_filter (fn F "tail" => NONE | E _ => SOME (E NONE) | s => SOME s) ps
  in if length qs > 6 then take 6 qs else qs end;
fun arg_root i = "#arg" ^ string_of_int i;
fun fun_root i = "#fun" ^ string_of_int i;
fun fparam_root i j = "#fparam" ^ string_of_int i ^ "." ^ string_of_int j;
val result_root = "#result";

fun type_key ctxt m T = m ^ " :: " ^ YXML.content_of (Syntax.string_of_typ ctxt T);
fun register ctxt m T =
  let val k = type_key ctxt m T in
    (if Symtab.defined (!keys) k then () else (keys := Symtab.update (k, (m, T)) (!keys); changed := true)); k
  end;

fun equations ctxt m =
  (case Symtab.lookup (!eq_memo) m of SOME e => e | NONE =>
    let val e = Flat_Audit.equations ctxt m in eq_memo := Symtab.update (m, e) (!eq_memo); e end);

fun inst_eqs ctxt (m, T) =
  let val thy = Proof_Context.theory_of ctxt
  in map (fn (l, r) =>
       (case head_of l of
          Const (_, Tg) =>
            (let val tyenv = Sign.typ_match thy (Tg, T) Vartab.empty
             in (Envir.subst_term_types tyenv l, Envir.subst_term_types tyenv r) end
             handle Type.TYPE_MATCH => (l, r))
        | _ => (l, r))) (equations ctxt m)
  end;

fun mode_of tab k i = (case Symtab.lookup (!tab) k of SOME l => if i < length l then nth l i else [] | NONE => []);
fun set_mode tab k (l : seg list list list) =
  let
    val old = the_default [] (Symtab.lookup (!tab) k)
    val len = Int.max (length old, length l)
    fun at x i = if i < length x then nth x i else []
    val new = map (fn i => distinct (op =) (at old i @ at l i)) (0 upto len - 1)
    val same = length new = length old andalso
      forall (fn i => length (nth new i) = length (nth old i)) (0 upto len - 1)
  in if same then () else (tab := Symtab.update (k, new) (!tab); changed := true) end;
fun fkey k i = k ^ " %" ^ string_of_int i;
fun fmode_of k i j = (case Symtab.lookup (!fmodes) (fkey k i) of SOME l => j < length l andalso nth l j | NONE => false);
fun or_fmodes key flags =
  let
    val old = the_default [] (Symtab.lookup (!fmodes) key)
    val len = Int.max (length old, length flags)
    fun at l i = i < length l andalso nth l i
    val new = map (fn i => at old i orelse at flags i) (0 upto len - 1)
  in if new <> old then (fmodes := Symtab.update (key, new) (!fmodes); changed := true) else () end;

(* prog: the key of the program or helper; params: its parameters' names; env: the paths of
   variables bound by patterns, and of the parameters. *)
type ctx = {prog: string, params: string list, env: path Symtab.table};

fun pos_of (c : ctx) ((r, ps) : path) : pos = (#prog c, r, norm_rel ps);
fun add_pos ((s, r, ps) : pos) rel : pos = (s, r, norm_rel (ps @ rel));
fun edge a b = edges := (a, b) :: !edges;

fun index_str ctxt i =
  (case i of
     Free _ => SOME (vname i) | Var _ => SOME (vname i)
   | Const (@{const_name Groups.zero_class.zero}, _) => SOME "0"
   | Const (@{const_name Groups.one_class.one}, _) => SOME "1"
   | Const (@{const_name Num.numeral_class.numeral}, _) $ _ => SOME (str ctxt i)
   | _ => NONE);

fun path_of (c : ctx) t =
  (case t of
     Const (@{const_name Product_Type.prod.fst}, _) $ u => Option.map (fn (r, ps) => (r, ps @ [F "fst"])) (path_of c u)
   | Const (@{const_name Product_Type.prod.snd}, _) $ u => Option.map (fn (r, ps) => (r, ps @ [F "snd"])) (path_of c u)
   | Const (@{const_name List.list.tl}, _) $ u => path_of c u
   | Const (@{const_name List.butlast}, _) $ u => path_of c u
   | Free _ => SOME (the_default (vname t, []) (Symtab.lookup (#env c) (vname t)))
   | Var _ => SOME (the_default (vname t, []) (Symtab.lookup (#env c) (vname t)))
   | _ => NONE);

(* A path, or an element read from one. *)
fun apath ctxt (c : ctx) t =
  (case path_of c t of SOME p => SOME p | NONE =>
    (case strip_comb t of
       (Const (@{const_name List.nth}, _), [xs, i]) => Option.map (fn (r, ps) => (r, ps @ [E (index_str ctxt i)])) (path_of c xs)
     | (Const (@{const_name List.list.hd}, _), [xs]) => Option.map (fn (r, ps) => (r, ps @ [E (SOME "0")])) (path_of c xs)
     | _ => NONE));

fun replace pat rep t =
  if t aconv pat then rep else
  (case t of f $ x => replace pat rep f $ replace pat rep x | Abs (x, T, b) => Abs (x, T, replace pat rep b) | _ => t);

(* (f o g) x is f (g x); id x is x. *)
fun unfold_comb t =
  (case strip_comb t of
     (Const (@{const_name Fun.comp}, _), f :: g :: x :: rest) => unfold_comb (list_comb (Envir.beta_norm (f $ (g $ x)), rest))
   | (Const (@{const_name Fun.id}, _), x :: rest) => unfold_comb (list_comb (x, rest))
   | _ => t);

fun is_case ctxt m = is_some (Ctr_Sugar.ctr_sugar_of_case ctxt m) orelse m = @{const_name Product_Type.prod.case_prod};
fun is_ctr ctxt m = Flat_Audit.ctr_or_case ctxt m andalso not (is_case ctxt m);
fun is_prog_type T = Flat_Audit.is_tick T;

fun ctr_fields cn arity =
  if cn = @{const_name List.list.Cons} then [E (SOME "#hd"), F "tail"]
  else if cn = @{const_name Product_Type.Pair} then [F "fst", F "snd"]
  else map (fn j => F (Long_Name.base_name cn ^ "." ^ string_of_int j)) (0 upto arity - 1);

fun case_fields ctxt m k arity =
  if m = @{const_name Product_Type.prod.case_prod} then [F "fst", F "snd"]
  else (case Ctr_Sugar.ctr_sugar_of_case ctxt m of
     SOME {ctrs, ...} => (case nth ctrs k of Const (cn, _) => ctr_fields cn arity | _ => map (fn j => F ("f" ^ string_of_int j)) (0 upto arity - 1))
   | NONE => map (fn j => F ("f" ^ string_of_int j)) (0 upto arity - 1));

fun bind_vars env sp vs fs =
  (case sp of
     SOME (r, ps) => fold (fn (v, fld) => Symtab.update (vname v, (r, ps @ [fld])))
       (vs ~~ take (length vs) (fs @ replicate (length vs) (F "f"))) env
   | NONE => env);

(* The roots of the variables a closure mentions: what it can capture. *)
fun outer_roots (c : ctx) f =
  let val names = fold_aterms (fn Free (n, _) => insert (op =) n
      | Var ((n, i), _) => insert (op =) (n ^ "." ^ string_of_int i) | _ => I) f []
  in map (fn n => (case Symtab.lookup (#env c) n of SOME (r, _) => r | NONE => n)) names end;

fun elem_type T = (case T of Type (_, [ET]) => ET | _ => dummyT);
fun sub_dst dst rel = Option.map (fn q => add_pos q rel) dst;

(* A use; a stored pointer records where it goes; a change is recorded with its place. *)
fun mk (c : ctx) (d : dyn) p k what did refill dst : occ =
  let
    val _ = (case (k, dst) of (Move, SOME q) => edge (pos_of c p) q | _ => ())
    val _ = if k = Destroy then destroyed := (pos_of c p, short (#prog c) ^ ": " ^ what) :: !destroyed else ()
  in {path = p, kind = k, tags = #tags d, what = what, pos = next (), grp = #grp d, within = #within d, did = did, refill = refill} end;

(* Occurrences of lists in a value term used in the given way (Spine, Borrow or Move); dst is
   where the value goes. *)
fun occ ctxt (c : ctx) (d : dyn) mode dst t0 : occ list =
  let
    val t = unfold_comb t0
    val T = (fastype_of t handle TERM _ => dummyT)
    val what = str ctxt t
    fun at p k = [mk c d p k what 0 NONE dst]
    fun sub m dst' u = occ ctxt c d m dst' u
    fun store m = if m = Spine then Borrow else m
    fun elem xs iopt idx_occs =
      if holds ctxt (elem_type (fastype_of xs)) then
        (case path_of c xs of
           SOME (r, ps) => idx_occs @ at (r, ps @ [E iopt]) mode
         | NONE => idx_occs @ sub (store mode) dst xs)
      else idx_occs @ sub Spine NONE xs
    fun change xs inner_fn =
      let
        val did = next ()
        val d' = {tags = #tags d, grp = #grp d, within = did :: #within d}
        val inner = inner_fn d'
        val target = (case path_of c xs of
            SOME p => [mk c d p Destroy what did NONE NONE]
          | NONE => sub Move dst xs)
      in inner @ target end
  in
  (case path_of c t of
     SOME p => if holds ctxt T then at p mode else []
   | NONE =>
  (case strip_comb t of
     (Const (@{const_name List.nth}, _), [xs, i]) => elem xs (index_str ctxt i) (sub Spine NONE i)
   | (Const (@{const_name List.list.hd}, _), [xs]) => elem xs (SOME "0") []
   | (Const (@{const_name List.last}, _), [xs]) => elem xs (SOME "#last") []
   | (Const (@{const_name Nat.size_class.size}, _), [xs]) => sub Spine NONE xs
   | (Const (@{const_name List.list_update}, _), [xs, i, v]) =>
       let
         val ET = fastype_of v
         val slot = Free (fresh "slot", ET)
         val v' = replace (Const (@{const_name List.nth}, fastype_of xs --> @{typ nat} --> ET) $ xs $ i) slot v
         val did = next ()
         val d' = {tags = #tags d, grp = #grp d, within = did :: #within d}
         val inner = occ ctxt c d' Spine NONE i @ occ ctxt c d' Move (sub_dst dst [E NONE]) v'
         val target = (case path_of c xs of
             SOME p => [mk c d p Destroy what did (index_str ctxt i) NONE]
           | NONE => sub Move dst xs)
       in inner @ target end
   | (Const (@{const_name List.list.Cons}, _), [x, xs]) =>
       (case (path_of c x, path_of c xs) of
          (SOME (r1, p1), SOME (r2, p2)) =>
            if r1 = r2 andalso length p1 = length p2 andalso not (null p1) andalso
               take (length p1 - 1) p1 = take (length p2 - 1) p2 andalso
               List.last p1 = E (SOME "#hd") andalso List.last p2 = F "tail"
            then at (r1, take (length p1 - 1) p1) (store mode)
            else change xs (fn d' => occ ctxt c d' (store mode) (sub_dst dst [E NONE]) x)
        | _ => change xs (fn d' => occ ctxt c d' (store mode) (sub_dst dst [E NONE]) x))
   | (Const (@{const_name List.append}, _), [xs, Const (@{const_name List.list.Cons}, _) $ x $ Const (@{const_name List.list.Nil}, _)]) =>
       change xs (fn d' => occ ctxt c d' (store mode) (sub_dst dst [E NONE]) x)
   | (Const (@{const_name List.list.tl}, _), [xs]) => sub mode dst xs
   | (Const (@{const_name List.butlast}, _), [xs]) => sub mode dst xs
   | (Const (@{const_name HOL.eq}, _), [a, b]) => sub Spine NONE a @ sub Spine NONE b
   | (Const (@{const_name HOL.If}, _), [b, x, y]) =>
       let val id = next ()
       in sub Spine NONE b @ occ ctxt c {tags = #tags d @ [(id, 0)], grp = #grp d, within = #within d} mode dst x
            @ occ ctxt c {tags = #tags d @ [(id, 1)], grp = #grp d, within = #within d} mode dst y end
   | (Const (@{const_name HOL.Let}, _), [x, f]) =>
       let val (v, b) = dest_abs_fresh f
       in sub Move (SOME (#prog c, vname v, [])) x @ occ ctxt c d mode dst b end
   | (Const (m, Tm), args) =>
       if is_case ctxt m then value_case ctxt c d mode dst m Tm args
       else if is_ctr ctxt m then
         (case strip_type Tm of (_, _) =>
           flat (map_index (fn (j, a) => sub (store mode) (sub_dst dst [nth (ctr_fields m (length args)) j]) a) args))
       else if member (op =) [@{const_name Product_Type.prod.fst}, @{const_name Product_Type.prod.snd}] m then maps (sub mode dst) args
       else if m = @{const_name Option.option.map_option} then
         (case args of [f, x] => closure_value ctxt c d (sub_dst dst [F "Some.0"]) f @ sub mode dst x | _ => maps (sub Move dst) args)
       else if member (op =) Flat_Audit.prim m then maps (sub Spine NONE) args
       else if is_prog_type Tm then (conflict (#prog c) ("a program inside a value: " ^ what); [])
       else
         let
           (* the arguments are evaluated first, then the helper changes its own *)
           val hk = helper ctxt m Tm
           val did = next ()
           val d' = {tags = #tags d, grp = #grp d, within = did :: #within d}
           val parts = map_index (fn (i, a) =>
              (case a of
                 Abs _ => (closure_value ctxt c d' dst a, [])
               | _ =>
                 if not (null (mode_of dmodes hk i)) then
                   (case apath ctxt c a of
                      SOME p => if holds ctxt (fastype_of a) then ([], [mk c d p Destroy (str ctxt a) did NONE NONE]) else ([], [])
                    | NONE => (occ ctxt c d' Move dst a, []))
                 else if not (null (mode_of mmodes hk i)) then (occ ctxt c d' Move dst a, [])
                 else (occ ctxt c d' Borrow NONE a, []))) args
         in maps fst parts @ maps snd parts end
   | (Free _, args) => fun_args ctxt c d dst (vname (head_of t)) args
   | (Var _, args) => fun_args ctxt c d dst (vname (head_of t)) args
   | (Abs _, []) => closure_value ctxt c d dst t
   | (Abs _, args) => maps (sub Move dst) args @ closure_value ctxt c d dst (head_of t)
   | _ => []))
  end

(* f a1 .. ak for a function parameter f (number i) of the program: the arguments go to the
   parameters of the closures given for it, which may change or store them; its value is
   whatever those closures return. *)
and fun_args ctxt (c : ctx) (d : dyn) dst f args =
  let
    val i = find_index (fn r => r = f) (#params c)
    val _ = (case dst of SOME q => if i >= 0 then edge (#prog c, fun_root i, []) q else () | NONE => ())
  in flat (map_index (fn (j, a) =>
       if i >= 0 andalso not (fmode_of (#prog c) i j) then occ ctxt c d Borrow NONE a
       else occ ctxt c d Move (if i >= 0 then SOME (#prog c, fparam_root i j, []) else NONE) a) args)
  end

(* A closure inside a value: what it captures is borrowed while it lives; what it returns of
   it is shared. *)
and closure_value ctxt (c : ctx) (d : dyn) dst f =
  let
    val (_, b) = strip_abs_fresh f
    val os = occ ctxt c d Move dst b
  in captured c (outer_roots c f) os end

and captured (c : ctx) outer os =
  let
    val outside = filter (fn (x : occ) => member (op =) outer (fst (#path x)) andalso not (is_slot (fst (#path x)))) os
    val _ = List.app (fn (x : occ) =>
        if #kind x = Destroy then conflict (#prog c) ("a closure changes what it captures: " ^ #what x)
        else if #kind x = Move then seeds := (pos_of c (#path x), short (#prog c) ^ ": a closure returns or stores " ^ #what x) :: !seeds
        else ()) outside
  in map (fn (x : occ) => {path = #path x, kind = if #kind x = Spine then Spine else Borrow, tags = #tags x, what = #what x,
       pos = #pos x, grp = #grp x, within = #within x, did = 0, refill = NONE}) outside end

and value_case ctxt (c : ctx) (d : dyn) mode dst m Tm args =
  let val nb = length (binder_types Tm) - 1 in
    if length args < nb + 1 then maps (occ ctxt c d Move dst) args else
    let
      val scrut = nth args nb
      val sp = path_of c scrut
      val so = (case sp of SOME _ => [] | NONE => occ ctxt c d Borrow NONE scrut)
      val id = next ()
      val bs = flat (map_index (fn (k, br) =>
        let
          val (vs, b) = strip_abs_fresh (Envir.eta_long [] br)
          val vs = take (length (binder_types (fastype_of br))) vs
          val c' = {prog = #prog c, params = #params c, env = bind_vars (#env c) sp vs (case_fields ctxt m k (length vs))}
        in occ ctxt c' {tags = #tags d @ [(id, k)], grp = #grp d, within = #within d} mode dst b end) (take nb args))
    in so @ bs @ maps (occ ctxt c d Move dst) (drop (nb + 1) args) end
  end

(* A helper constant at its type: the parts of its parameters its value changes or contains. *)
and helper ctxt m T =
  let val k = type_key ctxt m T in
    if Symtab.defined (!dmodes) k then k else
    let
      val n = length (binder_types T)
      val _ = (dmodes := Symtab.update (k, []) (!dmodes); mmodes := Symtab.update (k, []) (!mmodes))
      val eqs = inst_eqs ctxt (m, T)
      val (dl, ml) = (case eqs of [] => (replicate n [[]], replicate n [[]]) | _ =>
        let
          fun one e =
            let
              val ps = Flat_Audit.params_of_eq e
              val env = fold (fn (i, p) => Symtab.update (vname p, (arg_root i, []))) (map_index I ps) Symtab.empty
              val c = {prog = k, params = map vname ps, env = env}
              val os = occ ctxt c {tags = [], grp = 0, within = []} Move (SOME (k, result_root, [])) (Flat_Audit.body_of e)
              fun rels kd i = map (fn (x : occ) => norm_rel (snd (#path x)))
                (filter (fn (x : occ) => fst (#path x) = arg_root i andalso #kind x = kd) os)
            in (map_index (fn (i, _) => rels Destroy i) ps, map_index (fn (i, _) => rels Move i) ps) end
          val ls = map one eqs
          fun merge sel = map (fn i => distinct (op =) (maps (fn l => let val x = sel l in if i < length x then nth x i else [] end) ls)) (0 upto n - 1)
        in (merge fst, merge snd) end)
      val _ = (dmodes := Symtab.update (k, dl) (!dmodes); mmodes := Symtab.update (k, ml) (!mmodes))
    in k end
  end;

(* Pairs of uses within one step or one call: a change meets no other use, except as said
   above; storing a pointer that is also stored or borrowed shares it. *)
fun unit_check (c : ctx) (os : occ list) =
  let
    val arr = Array.fromList (sort (fn (a : occ, b : occ) => int_ord (#pos a, #pos b)) os)
    val len = Array.length arr
    fun pair (a : occ) (b : occ) =
      if not (meets (#path a) (#path b) andalso compatible (#tags a) (#tags b) andalso
              not (#grp a <> 0 andalso #grp a = #grp b)) then ()
      else
        (case (#kind a, #kind b) of
           (_, Destroy) =>
             if (if member (op =) (#within a) (#did b) then gives (#kind a)
                 else (case #kind a of Spine => false | Destroy => true | _ => not (in_elem (#path a) (#path b))))
             then conflict (#prog c) ("one step uses " ^ path_str (#path a) ^ " and changes it: " ^ #what a ^ "  /  " ^ #what b) else ()
         | (Destroy, _) => conflict (#prog c) ("one step changes " ^ path_str (#path a) ^ " and uses it: " ^ #what a ^ "  /  " ^ #what b)
         | (Move, Spine) => ()
         | (Spine, _) => ()
         | (Borrow, Borrow) => ()
         | _ => seeds := (pos_of c (#path a), short (#prog c) ^ ": stored twice in one step: " ^ #what a) ::
                         (pos_of c (#path b), short (#prog c) ^ ": stored twice in one step: " ^ #what b) :: !seeds)
    val _ = List.app (fn i => List.app (fn j => pair (Array.sub (arr, i)) (Array.sub (arr, j))) (i + 1 upto len - 1)) (0 upto len - 1)
  in os end;

fun refill (a : occ) (b : occ) =
  #kind a = Move andalso #kind b = Destroy andalso
  (case (#path a, #path b, #refill b) of
     ((ra, pa), (rb, pb), SOME i) => ra = rb andalso pa = pb @ [E (SOME i)]
   | _ => false);

(* A later use of a changed list is an error; of a stored one, shares it. *)
fun seq_check (c : ctx) (first : occ list) (rest : occ list) =
  List.app (fn (a : occ) =>
    if #kind a = Destroy then
      List.app (fn (b : occ) => if hits (#path a) b andalso compatible (#tags a) (#tags b)
        then conflict (#prog c) ("used after it was changed: " ^ path_str (#path a) ^ ": " ^ #what a ^ "  then  " ^ #what b)
        else ()) rest
    else if #kind a = Move then
      (case find_first (fn (b : occ) => hits (#path a) b andalso compatible (#tags a) (#tags b) andalso not (refill a b)) rest of
         SOME b => seeds := (pos_of c (#path a), short (#prog c) ^ ": stored, then used: " ^ #what a ^ "  then  " ^ #what b) :: !seeds
       | NONE => ())
    else ()) first;

fun uses v t = exists_subterm (fn u => u = v) t;

(* Occurrences in a program term; disc: its value is thrown away; dst: where it goes. *)
fun body ctxt (c : ctx) (d : dyn) disc dst t : occ list =
  (case strip_comb t of
     (Const (@{const_name Tick.step}, _), [_, e]) => unit_check c (occ ctxt c d (if disc then Borrow else Move) dst e)
   | (Const (@{const_name Tick.tret}, _), [x]) => unit_check c (occ ctxt c d (if disc then Borrow else Move) dst x)
   | (Const (@{const_name Tick.tbind}, _), [m, f]) =>
       let
         val (v, rest) = dest_abs_fresh (Envir.eta_long [] f)
         val om = body ctxt c d (not (uses v rest)) (SOME (#prog c, vname v, [])) m
         val orest = body ctxt c d disc dst rest
       in seq_check c om orest; om @ orest end
   | (Const (@{const_name HOL.Let}, _), [x, f]) =>
       let
         val (v, rest) = dest_abs_fresh (Envir.eta_long [] f)
         val ox = unit_check c (occ ctxt c d (if uses v rest then Move else Borrow) (SOME (#prog c, vname v, [])) x)
         val orest = body ctxt c d disc dst rest
       in seq_check c ox orest; ox @ orest end
   | (Const (@{const_name HOL.If}, _), [b, x, y]) =>
       let
         val id = next ()
         val ob = occ ctxt c d Spine NONE b
         val ox = body ctxt c {tags = #tags d @ [(id, 0)], grp = #grp d, within = #within d} disc dst x
         val oy = body ctxt c {tags = #tags d @ [(id, 1)], grp = #grp d, within = #within d} disc dst y
       in seq_check c ob (ox @ oy); ob @ ox @ oy end
   | (Const (@{const_name Tick.twhile}, _), [_, b, f, s]) =>
       let
         (* the state: s, then each round's value; the last is the loop's *)
         val (fvs, fb) = strip_abs_fresh (Envir.eta_long [] f)
         val (bvs, bb) = strip_abs_fresh (Envir.eta_long [] b)
         val st = (case fvs of v :: _ => vname v | [] => fresh "state")
         val stp = (#prog c, st, [])
         val _ = (case dst of SOME q => edge stp q | NONE => ())
         val _ = List.app (fn v => edge stp (#prog c, vname v, [])) bvs
         val os = occ ctxt c d Move (SOME stp) s
         val of_ = body ctxt c d false (SOME stp) fb
         val ob = occ ctxt c d Spine NONE bb
         val cf = captured c (outer_roots c f) of_
         val cb = captured c (outer_roots c b) ob
       in unit_check c (cb @ cf @ os) end
   | (Const (m, T), args) =>
       if is_case ctxt m then
         let
           val nb = length (binder_types T) - 1
           val scrut = nth args nb
           val sp = path_of c scrut
           val so = (case sp of SOME _ => [] | NONE => unit_check c (occ ctxt c d Borrow NONE scrut))
           val id = next ()
           val bs = flat (map_index (fn (k, br) =>
             let
               val (vs, b) = strip_abs_fresh (Envir.eta_long [] br)
               val vs = take (length (binder_types (fastype_of br))) vs
               val c' = {prog = #prog c, params = #params c, env = bind_vars (#env c) sp vs (case_fields ctxt m k (length vs))}
             in body ctxt c' {tags = #tags d @ [(id, k)], grp = #grp d, within = #within d} disc dst b end) (take nb args))
         in seq_check c so bs; so @ bs end
       else if is_prog_type T then
         let
           val k = register ctxt m T
           val _ = (case dst of SOME q => edge (k, result_root, []) q | NONE => ())
           val os = flat (map_index (fn (i, a) =>
             (case fastype_of a of
                Type ("fun", _) => closure_arg ctxt c d a (k, i)
              | Ta => if is_prog_type Ta then closure_arg ctxt c d a (k, i) else call_arg ctxt c d (k, i) a)) args)
         in unit_check c os end
       else (conflict (#prog c) ("not a program: " ^ str ctxt t); [])
   | (Free _, args) => unit_check c (fun_args ctxt c d dst (vname (head_of t)) args)
   | (Var _, args) => unit_check c (fun_args ctxt c d dst (vname (head_of t)) args)
   | _ => (conflict (#prog c) ("unknown program " ^ str ctxt t); []))

(* An argument of a call: borrowed; the parts the callee changes are changed, those it stores
   go to its parameter. *)
and call_arg ctxt (c : ctx) (d : dyn) (k, i) a =
  let
    val g = next ()
    val d' = {tags = #tags d, grp = g, within = #within d}
    val drels = mode_of dmodes k i
    val mrels = filter_out (member (op =) drels) (mode_of mmodes k i)
    fun parts t rel =
      (case apath ctxt c t of
         SOME p => [(SOME p, t, rel)]
       | NONE =>
          (case (strip_comb t, rel) of
             ((Const (cn, _), args), F f :: rest) =>
               (case find_index (fn x => x = F f) (ctr_fields cn (length args)) of
                  ~1 => [(NONE, t, rel)]
                | j => if j < length args then parts (nth args j) rest else [(NONE, t, rel)])
           | _ => [(NONE, t, rel)]))
    fun part kd rel = maps (fn (po, t, r) =>
        (case po of
           SOME (rt, ps) => if holds ctxt (fastype_of t)
             then [mk c d' (rt, ps @ r) kd (str ctxt a) 0 NONE (if kd = Move then SOME (k, arg_root i, rel) else NONE)] else []
         | NONE => occ ctxt c d' Move (SOME (k, arg_root i, [])) t)) (parts a rel)
  in occ ctxt c d' Borrow NONE a @ maps (part Destroy) drels @ maps (part Move) mrels end

(* A closure given to a program (parameter i of key k): its parameters come from the callee,
   its value goes back to it. Records which of its own parameters it changes or stores;
   returns what it captures, borrowed. *)
and closure_arg ctxt (c : ctx) (d : dyn) f (k, i) =
  let
    val (vs, b) = strip_abs_fresh (Envir.eta_long [] f)
    val _ = List.app (fn (j, v) => edge (k, fparam_root i j, []) (#prog c, vname v, [])) (map_index I vs)
    val dst = SOME (k, fun_root i, [])
    val os = if is_prog_type (fastype_of b) then body ctxt c d false dst b else occ ctxt c d Move dst b
    val flags = map (fn v => exists (fn (x : occ) => fst (#path x) = vname v andalso gives (#kind x)) os) vs
    val _ = or_fmodes (fkey k i) flags
  in captured c (outer_roots c f) os end;

(* Variables of a pattern on the left of an equation are parts of the parameter. *)
fun bind_pattern root ps pat env =
  (case strip_comb pat of
     (Free _, []) => Symtab.update (vname pat, (root, ps)) env
   | (Var _, []) => Symtab.update (vname pat, (root, ps)) env
   | (Const (cn, _), args) => fold (fn (a, fld) => bind_pattern root (ps @ [fld]) a) (args ~~ ctr_fields cn (length args)) env
   | _ => env);

fun program ctxt key =
  let
    val (m, T) = the (Symtab.lookup (!keys) key)
    val eqs = inst_eqs ctxt (m, T)
    val _ = if null eqs then conflict key "no equations" else ()
    fun one e =
      let
        val ps = Flat_Audit.params_of_eq e
        val env = fold (fn (i, p) => fn env => (case p of
            Free _ => Symtab.update (vname p, (arg_root i, [])) env
          | Var _ => Symtab.update (vname p, (arg_root i, [])) env
          | _ => bind_pattern (arg_root i) [] p env)) (map_index I ps) Symtab.empty
        val c = {prog = key, params = map vname ps, env = env}
        val os = body ctxt c {tags = [], grp = 0, within = []} false (SOME (key, result_root, [])) (Flat_Audit.body_of e)
        fun rels kd i = map (fn (x : occ) => norm_rel (snd (#path x)))
          (filter (fn (x : occ) => fst (#path x) = arg_root i andalso #kind x = kd) os)
        val _ = List.app (fn (x : occ) =>
            if String.isPrefix "#arg" (fst (#path x)) andalso gives (#kind x) then
              trace := (short key ^ (if #kind x = Destroy then " changes " else " stores ") ^ path_str (#path x) ^ " in " ^ #what x) :: !trace
            else ()) os
      in (map_index (fn (i, _) => rels Destroy i) ps, map_index (fn (i, _) => rels Move i) ps) end
    val ls = map one eqs
    val n = fold (fn (l, _) => fn a => Int.max (length l, a)) ls 0
    fun merge sel = map (fn i => distinct (op =) (maps (fn l => let val x = sel l in if i < length x then nth x i else [] end) ls)) (0 upto n - 1)
  in set_mode dmodes key (merge fst); set_mode mmodes key (merge snd) end;

(* Shared is carried along the recorded flows. *)
fun propagate () =
  let
    val by_src = fold (fn (a as (s, r, _), b) => Symtab.map_default (s ^ " | " ^ r, []) (cons (a, b))) (!edges) Symtab.empty
    val tab = Unsynchronized.ref (Symtab.empty : (seg list * string) list Symtab.table)
    fun known (s, r, q) = exists (fn (q', _) => is_pre q' q) (the_default [] (Symtab.lookup (!tab) (s ^ " | " ^ r)))
    fun add (p as (s, r, q), why) work =
      if known p then work
      else (tab := Symtab.map_default (s ^ " | " ^ r, []) (cons (q, why)) (!tab); (p, why) :: work)
    fun go [] = ()
      | go (((s, r, q), why) :: work) =
          let
            val outs = the_default [] (Symtab.lookup by_src (s ^ " | " ^ r))
            val work' = fold (fn ((_, _, p1), (s2, r2, p2)) => fn w =>
                if is_pre p1 q then add ((s2, r2, norm_rel (p2 @ drop (length p1) q)), why) w
                else if is_pre q p1 then add ((s2, r2, p2), why) w
                else w) outs work
          in go work' end
    val _ = go (fold (fn sd => fn w => add sd w) (!seeds) [])
  in !tab end;

fun check ctxt n =
  let
    val _ = (trace := []; keys := Symtab.empty; dmodes := Symtab.empty; mmodes := Symtab.empty; fmodes := Symtab.empty;
             holds_memo := Symtab.empty; eq_memo := Symtab.empty)
    val thy = Proof_Context.theory_of ctxt
    val _ = register ctxt n (Sign.the_const_type thy n)
    fun loop r =
      let
        val _ = (changed := false; conflicts := []; edges := []; seeds := []; destroyed := [])
        val _ = List.app (program ctxt) (Symtab.keys (!keys))
      in if !changed andalso r < 100 then loop (r + 1) else r end
    val rounds = loop 0
    val shared = propagate ()
    val _ = List.app (fn ((s, r, q), what) =>
        (case find_first (fn (q', _) => is_pre q' q) (the_default [] (Symtab.lookup shared (s ^ " | " ^ r))) of
           SOME (_, why) => conflicts := (what ^ "  changes a shared list (" ^ why ^ ")") :: !conflicts
         | NONE => ())) (!destroyed)
  in (rounds, Symtab.keys (!keys), distinct (op =) (rev (!conflicts))) end;

end;
