structure Sssp_Oracle = struct
  datatype answer = Cycle | Out_of_range | Labels of IntInf.int option list

  (* Synchronous Bellman-Ford over arbitrary-precision integers. *)
  fun solve n (edges: (int * int * IntInf.int) list) src =
    let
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
    in if pass ds <> ds then Cycle else Labels ds end

  fun signed64 (Labels ds) =
        let val bound = IntInf.pow (2,63)
            fun fits NONE = true | fits (SOME x) = ~bound <= x andalso x < bound
        in if List.all fits ds then Labels ds else Out_of_range end
    | signed64 answer = answer

  fun all_graphs check 9 es = List.app (check 3 es) [0,1,2]
    | all_graphs check i es =
        let val u = i div 3 and v = i mod 3
        in all_graphs check (i+1) es;
           List.app (fn w => all_graphs check (i+1) ((u,v,w)::es)) [~2,1]
        end
end;
