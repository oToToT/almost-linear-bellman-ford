(* Run from the repository root with poly --script tests/residue_sml.ML. *)
use "proof/generated/residue_sssp.ML";

local
  structure R = Residue_SSSP
  fun nat n = R.nat_of_integer (IntInf.fromInt n)
  datatype answer = Cycle | Out_of_range | Labels of IntInf.int option list

  fun solve n edges src =
    let fun edge (u,v,w) = (nat u, (nat v, R.Int_of_integer w))
    in case R.residue_sssp (nat n) (map edge edges) (nat src) of
      SOME R.Negative_Cycle => Cycle
    | SOME R.Overflow => Out_of_range
    | SOME (R.Distances xs) => Labels (map (Option.map R.integer_of_int) xs)
    | NONE => raise Fail "valid graph rejected"
    end

  (* Synchronous Bellman-Ford over arbitrary-precision integers. *)
  fun oracle n edges src =
    let
      val bound = IntInf.pow (2, 63)
      fun fits NONE = true | fits (SOME d) = ~bound <= d andalso d < bound
      fun pass prev =
        let
          val next = Array.fromList prev
          fun relax (u,v,w) =
            case List.nth (prev,u) of
              NONE => ()
            | SOME p =>
                let val q = p + w in case Array.sub (next,v) of
                  NONE => Array.update (next,v,SOME q)
                | SOME best => if q < best then Array.update (next,v,SOME q) else ()
                end
        in List.app relax edges; Array.foldr op:: [] next end
      fun rounds i xs = if i=0 then xs else rounds (i-1) (pass xs)
      val ds = rounds (n-1) (List.tabulate (n, fn v => if v=src then SOME 0 else NONE))
    in if pass ds <> ds then Cycle else if List.all fits ds then Labels ds else Out_of_range end

  val checked = ref 0
  fun check n es s =
    if solve n es s = oracle n es s then checked := !checked+1
    else raise Fail ("different answers on case " ^ Int.toString (!checked))

  fun all_graphs 9 es = List.app (check 3 es) [0,1,2]
    | all_graphs i es =
        let val u = i div 3 and v = i mod 3
        in all_graphs (i+1) es;
           List.app (fn w => all_graphs (i+1) ((u,v,w)::es)) [~2,1]
        end

  val n = 24
  val ix = List.tabulate (n-1, fn i=>i)
  val path = List.concat (map (fn i => [(i,i+1,~7),(i+1,i,7)]) ix)
  val limit = IntInf.pow (2, 63)
in
  val () = all_graphs 0 []
  val () = List.app (fn es => check n es 0) [path, (n-1,n-1,1)::path, (n-1,0,~1)::path]
  val () = check 3 [(0,1,limit-1),(1,2,1)] 0
  val () = check 3 [(0,1,~limit),(1,2,~1)] 0
  val () = check 5 [(3,1,8),(3,1,~7),(1,2,~1),(2,1,1),(4,4,~9)] 3
  val () = print (Int.toString (!checked) ^ " exported solver comparisons passed\n")
end;
