(* Run from the repository root with poly --script tests/staged_sml.ML. *)
use "proof/generated/staged_sssp.ML";

use "tests/sssp_oracle.ML";

local
  structure R = Staged_SSSP
  fun nat n = R.nat_of_integer (IntInf.fromInt n)
  open Sssp_Oracle

  fun solve n edges src =
    let fun edge (u,v,w) = (nat u, (nat v, R.Int_of_integer w))
    in case R.staged_public (nat n) (map edge edges) (nat src) of
      SOME R.Negative_Cycle => Cycle
    | SOME R.Overflow => Out_of_range
    | SOME (R.Distances xs) => Labels (map (Option.map R.integer_of_int) xs)
    | NONE => raise Fail "valid graph rejected"
    end

  val checked = ref 0
  fun check n es s =
    if solve n es s = Sssp_Oracle.solve n es s then checked := !checked+1
    else raise Fail ("different answers on case " ^ Int.toString (!checked))

  val n = 24
  val ix = List.tabulate (n-1, fn i=>i)
  val path = List.concat (map (fn i => [(i,i+1,~7),(i+1,i,7)]) ix)
  val limit = IntInf.pow (2, 130)
  val reverse_chain = map (fn i => (i+1,i,~17)) ix
  val star = map (fn i => (0,i+1,limit)) ix
in
  val () = all_graphs check 0 []
  val () = List.app (fn es => check n es 0) [path, (n-1,n-1,1)::path, (n-1,0,~1)::path]
  val () = check 3 [(0,1,limit-1),(1,2,1)] 0
  val () = check 3 [(0,1,~limit),(1,2,~1)] 0
  val () = check 5 [(3,1,8),(3,1,~7),(1,2,~1),(2,1,1),(4,4,~9)] 3
  val () = check n ((0,0,1)::star @ reverse_chain) 0
  val () = check 3 [(0,1,~limit),(1,0,limit-1)] 0
  val () = if R.staged_public (nat 1) [(nat 0,(nat 1,R.Int_of_integer 0))] (nat 0) = NONE
           then () else raise Fail "invalid endpoint accepted"
  val () = print (Int.toString (!checked) ^ " exported staged solver comparisons passed\n")
end;
