theory Audit
  imports Tick
begin

text \<open>Two audits of programs in \<open>Tick\<close>, applied to the whole solver in \<open>Flat_Steps\<close>.
  \<open>Flat_Audit\<close> checks that every step charges at least the work of its value on a word RAM;
  \<open>Own_Audit\<close> checks that every list may be kept as one array changed in place. Both read the
  defining equations of the programs and fail on anything they do not recognise. The programs
  below test them: each audit must reject every program that breaks one of its rules, and accept
  the ones that do not. The build fails otherwise.\<close>

ML_file \<open>Flat_Audit.ML\<close>
ML_file \<open>Own_Audit.ML\<close>

subsection \<open>Steps that are not flat\<close>

text \<open>A walk over a list, a charge that is not a numeral, an equality of lists, a map, an
  allocation or a power charged too little, a recursion that pays nothing, a closure that walks a
  list, and a call of a program that does one of these.\<close>

definition fbad_walk :: "nat list \<Rightarrow> nat tick" where "fbad_walk xs = step 1 (sum_list xs)"
definition fbad_charge :: "nat list \<Rightarrow> nat tick" where "fbad_charge xs = step (length xs) 0"
definition fbad_eq :: "nat list \<Rightarrow> nat list \<Rightarrow> bool tick" where "fbad_eq xs ys = step 1 (xs = ys)"
definition fbad_map :: "nat list \<Rightarrow> nat list tick" where "fbad_map xs = step 1 (map Suc xs)"
definition fbad_alloc :: "nat \<Rightarrow> nat list tick" where "fbad_alloc n = step 1 (replicate n 0)"
definition fbad_pow :: "nat \<Rightarrow> nat tick" where "fbad_pow n = step 1 (3 ^ n)"
fun fbad_free :: "nat \<Rightarrow> nat tick" where
  "fbad_free 0 = step 1 0"
| "fbad_free (Suc n) = fbad_free n"
definition fbad_inner :: "nat list \<Rightarrow> nat tick" where
  "fbad_inner xs = tfoldl 1 (\<lambda>x a. a + sum_list xs) xs 0"
definition fbad_callee :: "nat list \<Rightarrow> nat tick" where
  "fbad_callee xs = do { a \<leftarrow> fbad_walk xs; step 1 (a + 1) }"
definition fgood :: "nat list \<Rightarrow> nat tick" where
  "fgood xs = do { a \<leftarrow> step 1 (xs ! 0 + 1); b \<leftarrow> step (length xs + 1) (replicate (length xs) a); tfoldl 2 (\<lambda>x s. s + x) b 0 }"


ML \<open>
  fun audit_flat expect n =
    let val (_, offs) = Flat_Audit.check @{context} n
    in if null offs = expect then ()
       else error ("Flat_Audit " ^ (if expect then "rejects " else "accepts ") ^ n ^ cat_lines ("" :: offs)) end;
  val _ = List.app (audit_flat false) [@{const_name fbad_walk}, @{const_name fbad_charge}, @{const_name fbad_eq},
    @{const_name fbad_map}, @{const_name fbad_alloc}, @{const_name fbad_pow}, @{const_name fbad_free},
    @{const_name fbad_inner}, @{const_name fbad_callee}];
  val _ = audit_flat true @{const_name fgood};
\<close>

subsection \<open>Lists that are not used linearly\<close>

text \<open>A list read after it was changed, directly, by a callee, or by \<open>x # xs\<close>; changed after it
  was stored twice, in a pair, by a callee, or by a copy that is still used; an element changed
  while the list that holds it is still read; a closure, or a loop body, that changes what it
  captures; and one step that changes a list and reads it. Then four programs that change lists
  in place correctly, one of which writes a changed element back into its cell.\<close>

definition inc :: "nat list \<Rightarrow> nat list tick" where "inc xs = step 1 (xs[0 := 1])"
definition dup :: "nat list \<Rightarrow> (nat list \<times> nat list) tick" where "dup xs = step 1 (xs, xs)"
definition keep :: "nat list \<Rightarrow> nat list tick" where "keep xs = step 1 xs"

definition bad_after :: "nat list \<Rightarrow> nat tick" where
  "bad_after xs = do { ys \<leftarrow> step 1 (xs[0 := 1]); step 1 (xs ! 0 + ys ! 0) }"
definition bad_pair :: "nat list \<Rightarrow> nat tick" where
  "bad_pair xs = do { p \<leftarrow> step 1 (xs, xs); q \<leftarrow> step 1 ((fst p)[0 := 1]); step 1 (snd p ! 0 + q ! 0) }"
definition bad_alias :: "nat list \<Rightarrow> nat tick" where
  "bad_alias xs = do { ys \<leftarrow> step 1 xs; zs \<leftarrow> step 1 (ys[0 := 1]); step 1 (xs ! 0 + zs ! 0) }"
definition bad_callee :: "nat list \<Rightarrow> nat tick" where
  "bad_callee xs = do { ys \<leftarrow> inc xs; step 1 (xs ! 0 + ys ! 0) }"
definition bad_dup :: "nat list \<Rightarrow> nat tick" where
  "bad_dup xs = do { p \<leftarrow> dup xs; a \<leftarrow> step 1 ((fst p)[0 := 1]); step 1 (snd p ! 0 + a ! 0) }"
definition bad_keep :: "nat list \<Rightarrow> nat tick" where
  "bad_keep xs = do { ys \<leftarrow> keep xs; zs \<leftarrow> inc ys; step 1 (xs ! 0 + zs ! 0) }"
definition bad_closure :: "nat list \<Rightarrow> nat tick" where
  "bad_closure xs = tfoldl 1 (\<lambda>x a. a + (xs[0 := x]) ! 0) [1, 2] 0"
definition bad_same_step :: "nat list \<Rightarrow> (nat list \<times> nat) tick" where
  "bad_same_step xs = step 1 (xs[0 := 1], xs ! 0)"
definition bad_cons :: "nat list \<Rightarrow> nat tick" where
  "bad_cons xs = do { ys \<leftarrow> step 1 (5 # xs); step 1 (length xs + length ys) }"
definition bad_nested :: "nat list list \<Rightarrow> nat tick" where
  "bad_nested xss = do { b \<leftarrow> step 1 (xss ! 0); c \<leftarrow> step 1 (b[0 := 1]); step 1 (xss ! 0 ! 0 + c ! 0) }"
definition bad_loop :: "nat list \<Rightarrow> nat tick" where
  "bad_loop xs = do { s \<leftarrow> twhile 1 (\<lambda>(i, ys). i < 3) (\<lambda>(i, ys). step 1 (Suc i, xs[i := i])) (0, xs); step 1 (fst s + xs ! 0) }"

definition good_update :: "nat list \<Rightarrow> nat tick" where
  "good_update xs = do { n \<leftarrow> step 1 (xs ! 0); ys \<leftarrow> step 1 (xs[0 := n + 1]); step 1 (ys ! 0) }"
definition good_callee :: "nat list \<Rightarrow> nat tick" where
  "good_callee xs = do { n \<leftarrow> step 1 (length xs); ys \<leftarrow> inc xs; step 1 (n + ys ! 0) }"
definition good_refill :: "nat list list \<Rightarrow> nat list list tick" where
  "good_refill xss = do { b \<leftarrow> step 1 (xss ! 0); c \<leftarrow> step 1 (b[0 := 1]); step 1 (xss[0 := c]) }"
definition good_loop :: "nat list \<Rightarrow> nat list tick" where
  "good_loop xs = do { s \<leftarrow> twhile 1 (\<lambda>(i, ys). i < 3) (\<lambda>(i, ys). step 1 (Suc i, ys[i := i])) (0, xs); step 1 (snd s) }"

ML \<open>
  fun audit_own expect n =
    let val (_, _, cs) = Own_Audit.check @{context} n
    in if null cs = expect then ()
       else error ("Own_Audit " ^ (if expect then "rejects " else "accepts ") ^ n ^ cat_lines ("" :: cs)) end;
  val _ = List.app (audit_own false) [@{const_name bad_after}, @{const_name bad_pair}, @{const_name bad_alias},
    @{const_name bad_callee}, @{const_name bad_dup}, @{const_name bad_keep}, @{const_name bad_closure},
    @{const_name bad_same_step}, @{const_name bad_cons}, @{const_name bad_nested}, @{const_name bad_loop}];
  val _ = List.app (audit_own true) [@{const_name good_update}, @{const_name good_callee}, @{const_name good_refill},
    @{const_name good_loop}];
\<close>

end
