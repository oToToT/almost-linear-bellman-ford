section \<open>The final Dijkstra pass, step by step\<close>
theory Finish_RAM
  imports Tick "Mikan_Math.Compact_Solver"
begin

instantiation shortest_path_result :: mag begin
fun mag_shortest_path_result :: "shortest_path_result \<Rightarrow> nat" where
  "mag_shortest_path_result Negative_Cycle = 0"
| "mag_shortest_path_result Overflow = 0"
| "mag_shortest_path_result (Distances ds) = mag ds"
instance ..
end

text \<open>
  The heap of \<open>Heap_Model\<close> is an array; a sift moves one level per round, so a push costs
  \<open>O(log i)\<close> at index \<open>i\<close> and a pop \<open>O(log |h|)\<close>. Dijkstra with stale entries
  (\<open>Dijkstra_Model.drun\<close>) makes at most \<open>m + 1\<close> rounds and \<open>m\<close> pushes, as its measure
  \<open>|h| + usum\<close> shows, so it costs \<open>O((m + 1) log (m + 2))\<close> on the RAM.
\<close>

lemma twhile_value:
  assumes run: "while_option b (\<lambda>s. tval (f s)) s0 = Some s'"
  shows "tval (twhile c b f s0) = s'"
  using run by (rule twhile_val)

subsection \<open>The heap\<close>

text \<open>A round computes the swapped heap and the next index in one step; the recursion passes
  them on through \<open>tbind\<close>, whose congruence rule gives the termination proof the value.\<close>

declare tbind_cong [fundef_cong]

function tsift_up :: "helem list \<Rightarrow> nat \<Rightarrow> helem list tick" where
  "tsift_up h i = (if i = 0 \<or> length h \<le> i then step 3 h
     else if fst (h ! i) < fst (h ! parent i) then do { q \<leftarrow> step 9 (swap h i (parent i), parent i); tsift_up (fst q) (snd q) }
     else step 6 h)"
  by auto
termination by (relation "measure snd") (auto simp: parent_less)

declare tsift_up.simps [simp del]

lemma log_parent: "0 < i \<Longrightarrow> Suc (Discrete.log (Suc (parent i))) = Discrete.log (Suc i)"
proof -
  assume i: "0 < i"
  have e: "Suc (parent i) = Suc i div 2" using i by (simp add: parent_def)
  have h: "Discrete.log (Suc i div 2) = Discrete.log (Suc i) - 1" by (rule log_half)
  have two: "Discrete.log 2 = 1" using log_twice[of 1] by simp
  have "Discrete.log 2 \<le> Discrete.log (Suc i)" using i by (intro log_le_iff) simp
  then show ?thesis using e h two by simp
qed

lemma tsift_up: "tval (tsift_up h i) = sift_up h i \<and> ttime (tsift_up h i) \<le> 9 * Discrete.log (Suc i) + 6"
proof (induction h i rule: tsift_up.induct)
  case (1 h i)
  show ?case
  proof (cases "i = 0 \<or> length h \<le> i")
    case True then show ?thesis by (simp add: tsift_up.simps[of h i] sift_up.simps[of h i])
  next
    case F: False
    show ?thesis
    proof (cases "fst (h ! i) < fst (h ! parent i)")
      case True
      have IH: "tval (tsift_up (swap h i (parent i)) (parent i)) = sift_up (swap h i (parent i)) (parent i) \<and>
          ttime (tsift_up (swap h i (parent i)) (parent i)) \<le> 9 * Discrete.log (Suc (parent i)) + 6"
        using "1.IH"[OF F True refl] by simp
      have l: "Suc (Discrete.log (Suc (parent i))) = Discrete.log (Suc i)" using F by (intro log_parent) simp
      have "ttime (tsift_up h i) = 9 + ttime (tsift_up (swap h i (parent i)) (parent i))"
        using F True by (simp add: tsift_up.simps[of h i])
      then have "ttime (tsift_up h i) \<le> 9 * Discrete.log (Suc i) + 6" using IH l by linarith
      then show ?thesis using F True IH by (simp add: tsift_up.simps[of h i] sift_up.simps[of h i])
    next
      case False then show ?thesis using F by (simp add: tsift_up.simps[of h i] sift_up.simps[of h i])
    qed
  qed
qed

lemma length_sift_up: "length (sift_up h i) = length h"
proof (induction h i rule: sift_up.induct)
  case (1 h i) show ?case by (subst sift_up.simps) (simp add: "1.IH")
qed

lemma min_child_less: "\<not> length h \<le> lchild i \<Longrightarrow> length h - min_child h i < length h - i"
proof -
  assume "\<not> length h \<le> lchild i"
  then have "lchild i < length h" by simp
  then have "min_child h i < length h" "i < min_child h i" using min_child_props by blast+
  then show ?thesis by simp
qed

function tsift_down :: "helem list \<Rightarrow> nat \<Rightarrow> helem list tick" where
  "tsift_down h i = (if length h \<le> lchild i then step 3 h
     else if fst (h ! min_child h i) < fst (h ! i) then do { j \<leftarrow> step 4 (min_child h i); q \<leftarrow> step 10 (swap h i j, j); tsift_down (fst q) (snd q) }
     else step 10 h)"
  by auto
termination by (relation "measure (\<lambda>(h, i). length h - i)") (auto simp: min_child_less)

declare tsift_down.simps [simp del]
declare tbind_cong [fundef_cong del]

lemma log_child:
  assumes "lchild i < length h"
  shows "Discrete.log (Suc (min_child h i)) \<le> Discrete.log (length h)"
    "Suc (Discrete.log (Suc i)) \<le> Discrete.log (Suc (min_child h i))"
proof -
  note M = min_child_props[OF assms]
  show "Discrete.log (Suc (min_child h i)) \<le> Discrete.log (length h)" using M(1) by (intro log_le_iff) simp
  have c: "2 * Suc i \<le> Suc (min_child h i)" using M(2,3) unfolding parent_def by presburger
  have "Discrete.log (2 * Suc i) = Suc (Discrete.log (Suc i))" by (rule log_twice) simp
  moreover have "Discrete.log (2 * Suc i) \<le> Discrete.log (Suc (min_child h i))" using c by (rule log_le_iff)
  ultimately show "Suc (Discrete.log (Suc i)) \<le> Discrete.log (Suc (min_child h i))" by simp
qed

lemma tsift_down: "tval (tsift_down h i) = sift_down h i \<and>
    ttime (tsift_down h i) \<le> 14 * (Discrete.log (length h) - Discrete.log (Suc i)) + 10"
proof (induction h i rule: tsift_down.induct)
  case (1 h i)
  show ?case
  proof (cases "length h \<le> lchild i")
    case True then show ?thesis by (simp add: tsift_down.simps[of h i] sift_down.simps[of h i])
  next
    case F: False
    show ?thesis
    proof (cases "fst (h ! min_child h i) < fst (h ! i)")
      case True
      have IH: "tval (tsift_down (swap h i (min_child h i)) (min_child h i)) = sift_down (swap h i (min_child h i)) (min_child h i) \<and>
          ttime (tsift_down (swap h i (min_child h i)) (min_child h i)) \<le>
          14 * (Discrete.log (length h) - Discrete.log (Suc (min_child h i))) + 10"
        using "1.IH"[OF F True refl refl] by simp
      note L = log_child[of i h]
      have lc: "lchild i < length h" using F by simp
      have "ttime (tsift_down h i) = 14 + ttime (tsift_down (swap h i (min_child h i)) (min_child h i))"
        using F True by (simp add: tsift_down.simps[of h i])
      moreover have "ttime (tsift_down (swap h i (min_child h i)) (min_child h i)) \<le>
          14 * (Discrete.log (length h) - Discrete.log (Suc (min_child h i))) + 10" using IH by simp
      ultimately have "ttime (tsift_down h i) \<le> 14 * (Discrete.log (length h) - Discrete.log (Suc i)) + 10"
        using L[OF lc] by linarith
      then show ?thesis using F True IH by (simp add: tsift_down.simps[of h i] sift_down.simps[of h i])
    next
      case False then show ?thesis using F by (simp add: tsift_down.simps[of h i] sift_down.simps[of h i])
    qed
  qed
qed

lemma length_sift_down: "length (sift_down h i) = length h"
proof (induction h i rule: sift_down.induct)
  case (1 h i) show ?case by (subst sift_down.simps) (simp add: "1.IH")
qed

definition tpush :: "helem list \<Rightarrow> helem \<Rightarrow> helem list tick" where
  "tpush h x = do { n \<leftarrow> step 1 (length h); h1 \<leftarrow> step 1 (h @ [x]); tsift_up h1 n }"

lemma tpush: "tval (tpush h x) = push h x" "ttime (tpush h x) \<le> 9 * Discrete.log (Suc (length h)) + 8"
  using tsift_up[of "h @ [x]" "length h"] by (simp_all add: tpush_def push_def)

lemma length_push: "length (push h x) = Suc (length h)"
  by (simp add: push_def length_sift_up)

definition tpop :: "helem list \<Rightarrow> helem list tick" where
  "tpop h = (if length h \<le> 1 then step 2 [] else do { h1 \<leftarrow> step 5 ((butlast h)[0 := last h]); tsift_down h1 0 })"

lemma tpop: "tval (tpop h) = pop h" "ttime (tpop h) \<le> 14 * Discrete.log (length h) + 15"
proof -
  show "tval (tpop h) = pop h" using tsift_down[of "(butlast h)[0 := last h]" 0] by (simp add: tpop_def pop_def)
  have "Discrete.log (length h - 1) \<le> Discrete.log (length h)" by (rule log_le_iff) simp
  then show "ttime (tpop h) \<le> 14 * Discrete.log (length h) + 15"
    using tsift_down[of "(butlast h)[0 := last h]" 0] by (simp add: tpop_def)
qed

subsection \<open>One round\<close>

definition trelax :: "nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> dstate \<Rightarrow> dstate tick" where
  "trelax to sc pr u k e s = (case s of (lab, fin, h) \<Rightarrow> do {
     v \<leftarrow> step 2 (to ! e);
     nk \<leftarrow> step 8 (k + red to sc pr u e);
     if \<not> fin ! v \<or> nk < lab ! v then do { h' \<leftarrow> tpush h (nk, v); step 5 (lab[v := nk], fin[v := True], h') }
     else step 4 (lab, fin, h) })"

lemma trelax: "tval (trelax to sc pr u k e s) = relax_d to sc pr u k e s"
    "ttime (trelax to sc pr u k e s) \<le> 9 * Discrete.log (Suc (length (snd (snd s)))) + 23"
    "length (snd (snd (relax_d to sc pr u k e s))) \<le> Suc (length (snd (snd s)))"
proof -
  obtain lab fin h where s: "s = (lab, fin, h)" by (cases s)
  show "tval (trelax to sc pr u k e s) = relax_d to sc pr u k e s"
    by (simp add: trelax_def relax_d_def s tpush Let_def)
  show "ttime (trelax to sc pr u k e s) \<le> 9 * Discrete.log (Suc (length (snd (snd s)))) + 23"
  proof (cases "\<not> fin ! (to ! e) \<or> k + red to sc pr u e < lab ! (to ! e)")
    case True
    have t: "ttime (trelax to sc pr u k e s) = 15 + ttime (tpush h (k + red to sc pr u e, to ! e))"
      using True by (simp add: trelax_def s)
    have p: "ttime (tpush h (k + red to sc pr u e, to ! e)) \<le> 9 * Discrete.log (Suc (length h)) + 8" by (rule tpush(2))
    show ?thesis using t p unfolding s by (simp only: snd_conv)
  next
    case False then show ?thesis by (simp add: trelax_def s)
  qed
  show "length (snd (snd (relax_d to sc pr u k e s))) \<le> Suc (length (snd (snd s)))"
    by (simp add: relax_d_def s Let_def length_push)
qed

primrec tfold :: "('b \<Rightarrow> 'a::mag \<Rightarrow> 'a tick) \<Rightarrow> 'b list \<Rightarrow> 'a \<Rightarrow> 'a tick" where
  "tfold f [] s = step 1 s"
| "tfold f (x # xs) s = do { s' \<leftarrow> f x s; tfold f xs s' }"

lemma tsettle: "tval (tfold (trelax to sc pr u k) es s) = fold (relax_d to sc pr u k) es s \<and>
    (length (snd (snd s)) + length es \<le> M \<longrightarrow>
      ttime (tfold (trelax to sc pr u k) es s) \<le> length es * (9 * Discrete.log (Suc M) + 23) + 1)"
proof (induction es arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons e es)
  note R = trelax[of to sc pr u k e s]
  note IH = Cons.IH[of "relax_d to sc pr u k e s"]
  show ?case
  proof (intro conjI impI)
    show "tval (tfold (trelax to sc pr u k) (e # es) s) = fold (relax_d to sc pr u k) (e # es) s" using R(1) IH by simp
    assume b: "length (snd (snd s)) + length (e # es) \<le> M"
    have l: "Discrete.log (Suc (length (snd (snd s)))) \<le> Discrete.log (Suc M)" using b by (intro log_le_iff) simp
    have b': "length (snd (snd (relax_d to sc pr u k e s))) + length es \<le> M" using R(3) b by simp
    have "ttime (tfold (trelax to sc pr u k) (e # es) s) =
        ttime (trelax to sc pr u k e s) + ttime (tfold (trelax to sc pr u k) es (relax_d to sc pr u k e s))" using R(1) by simp
    also have "\<dots> \<le> (9 * Discrete.log (Suc M) + 23) + (length es * (9 * Discrete.log (Suc M) + 23) + 1)"
      using R(2) l IH b' by (intro add_mono) simp_all
    finally show "ttime (tfold (trelax to sc pr u k) (e # es) s) \<le> length (e # es) * (9 * Discrete.log (Suc M) + 23) + 1" by simp
  qed
qed

text \<open>A pass over a range of indices, with a counter: \<open>tfor f i n\<close> is \<open>tfold f [i..<n]\<close>.\<close>

function tfor :: "(nat \<Rightarrow> 'a::mag \<Rightarrow> 'a tick) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a tick" where
  "tfor f i n s = (if i < n then do { s' \<leftarrow> f i s; tfor f (Suc i) n s' } else step 1 s)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(f, i, n, s). n - i)") auto

declare tfor.simps [simp del]

lemma tfor_eq: "tfor f i n s = tfold f [i..<n] s"
proof (induction "n - i" arbitrary: i s)
  case 0 then show ?case by (simp add: tfor.simps)
next
  case (Suc k)
  then have i: "i < n" and k: "k = n - Suc i" by simp_all
  have IH: "tfor f (Suc i) n = tfold f [Suc i..<n]" by (rule ext) (rule Suc.hyps(1)[OF k])
  show ?case using i by (subst tfor.simps) (simp add: upt_conv_Cons IH)
qed

definition tdstep :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dstate \<Rightarrow> dstate tick" where tdstep_flat:
  "tdstep st to sc pr s = (case s of (lab, fin, h) \<Rightarrow> do {
     ku \<leftarrow> step 2 (h ! 0);
     h' \<leftarrow> tpop h;
     if fst ku = lab ! snd ku then do {
       a \<leftarrow> step 3 (st ! snd ku); b \<leftarrow> step 3 (st ! Suc (snd ku));
       tfor (trelax to sc pr (snd ku) (fst ku)) a b (lab, fin, h') }
     else step 3 (lab, fin, h') })"

lemma tdstep_def: "tdstep st to sc pr s = (case s of (lab, fin, h) \<Rightarrow> do {
     ku \<leftarrow> step 2 (h ! 0);
     h' \<leftarrow> tpop h;
     if fst ku = lab ! snd ku then do {
       a \<leftarrow> step 3 (st ! snd ku); b \<leftarrow> step 3 (st ! Suc (snd ku));
       tfold (trelax to sc pr (snd ku) (fst ku)) [a..<b] (lab, fin, h') }
     else step 3 (lab, fin, h') })"
  unfolding tdstep_flat tfor_eq ..

lemma tdstep_val: "tval (tdstep st to sc pr s) = dstep st to sc pr s"
proof -
  obtain lab fin h where s: "s = (lab, fin, h)" by (cases s)
  obtain k u where hk: "h ! 0 = (k, u)" by (cases "h ! 0")
  have tf: "\<And>k es s. tval (tfold (trelax to sc pr u k) es s) = fold (relax_d to sc pr u k) es s"
    using tsettle by blast
  show ?thesis by (simp add: tdstep_def dstep_def settle_def s hk tpop out_edges_def tf)
qed

lemma tdstep_time:
  assumes h: "length h \<le> M" and d: "fst (h ! 0) = lab ! snd (h ! 0) \<Longrightarrow> length h - 1 + deg st (snd (h ! 0)) \<le> M"
  shows "ttime (tdstep st to sc pr (lab, fin, h)) + 2 \<le>
    Suc (if fst (h ! 0) = lab ! snd (h ! 0) then deg st (snd (h ! 0)) else 0) * (14 * Discrete.log (Suc M) + 32)"
proof -
  obtain k u where hk: "h ! 0 = (k, u)" by (cases "h ! 0")
  let ?L = "Discrete.log (Suc M)"
  have lp: "length (pop h) = length h - 1" by (simp add: pop_def length_sift_down)
  have pl: "Discrete.log (length h) \<le> ?L" using h by (intro log_le_iff) simp
  have P: "ttime (tpop h) \<le> 14 * ?L + 15" using tpop(2)[of h] pl by linarith
  show ?thesis
  proof (cases "k = lab ! u")
    case True
    have es: "length (out_edges st u) = deg st u" by (simp add: deg_def)
    have b: "length (snd (snd (lab, fin, pop h))) + length (out_edges st u) \<le> M" using d lp es hk True by simp
    have S: "ttime (tfold (trelax to sc pr u k) (out_edges st u) (lab, fin, pop h)) \<le> deg st u * (9 * ?L + 23) + 1"
      using tsettle[of to sc pr u k "out_edges st u" "(lab, fin, pop h)" M] b es by simp
    have "ttime (tdstep st to sc pr (lab, fin, h)) =
        2 + ttime (tpop h) + 6 + ttime (tfold (trelax to sc pr u k) (out_edges st u) (lab, fin, pop h))"
      using True by (simp add: tdstep_def hk tpop out_edges_def)
    also have "\<dots> \<le> 2 + (14 * ?L + 15) + 6 + (deg st u * (9 * ?L + 23) + 1)" using P S by linarith
    finally have t: "ttime (tdstep st to sc pr (lab, fin, h)) \<le> 24 + 14 * ?L + deg st u * (9 * ?L + 23)" by simp
    have m: "deg st u * (9 * ?L + 23) \<le> deg st u * (14 * ?L + 32)" by (intro mult_left_mono) simp_all
    have "ttime (tdstep st to sc pr (lab, fin, h)) + 2 \<le> (14 * ?L + 32) + deg st u * (14 * ?L + 32)" using t m by linarith
    then have "ttime (tdstep st to sc pr (lab, fin, h)) + 2 \<le> Suc (deg st u) * (14 * ?L + 32)" by (simp only: mult_Suc)
    then show ?thesis using True hk by simp
  next
    case False
    have "ttime (tdstep st to sc pr (lab, fin, h)) = 2 + ttime (tpop h) + 3" using False by (simp add: tdstep_def hk tpop)
    then show ?thesis using P False hk by simp
  qed
qed

subsection \<open>The loop\<close>

definition tdrun_run :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dstate tick" where tdrun_run_flat:
  "tdrun_run n st to sc pr = do {
     lab \<leftarrow> step (n + 1) (replicate n 0);
     fin \<leftarrow> step (n + 1) (replicate n False);
     s0 \<leftarrow> step 2 (lab, fin[0 := True], [(0, 0)]);
     twhile 2 (\<lambda>s. snd (snd s) \<noteq> []) (tdstep st to sc pr) s0 }"

lemma mag_replicate_zero: "mag (replicate n (0::int)) = 0"
  by (induction n) simp_all

lemma tdrun_run_def: "tdrun_run n st to sc pr = do {
     s0 \<leftarrow> step (2 * n + 4) (dstate0 n);
     twhile 2 (\<lambda>s. snd (snd s) \<noteq> []) (tdstep st to sc pr) s0 }"
  by (rule tick_eqI) (simp_all add: tdrun_run_flat dstate0_def mag_replicate_zero)

theorem tdrun_run_spec:
  assumes pre: "nonnegative_csr n st to sc pr"
  shows "drun n st to sc pr = Some (tval (tdrun_run n st to sc pr))"
    "ttime (tdrun_run n st to sc pr) \<le> 2 * n + 6 + (2 * length to + 1) * (14 * Discrete.log (length to + 2) + 32)"
proof -
  let ?m = "length to"
  let ?K = "14 * Discrete.log (?m + 2) + 32"
  let ?b = "\<lambda>s::dstate. snd (snd s) \<noteq> []"
  let ?P = "\<lambda>s. dinv n st to sc pr s \<and> length (snd (snd s)) + Dijkstra_Model.usum n st s \<le> ?m + 1"
  let ?\<mu> = "\<lambda>s. length (snd (snd s)) + Dijkstra_Model.usum n st s"
  let ?\<Phi> = "\<lambda>s. int ?K * int (length (snd (snd s)) + 2 * Dijkstra_Model.usum n st s)"
  have fv: "(\<lambda>s. tval (tdstep st to sc pr s)) = dstep st to sc pr" by (rule ext) (rule tdstep_val)
  have P0: "?P (dstate0 n)" using dinv_init_unbounded[OF pre] usum_init_unbounded[OF pre] by (simp add: dstate0_def)
  have body: "?P (tval (tdstep st to sc pr s)) \<and> ?\<mu> (tval (tdstep st to sc pr s)) < ?\<mu> s \<and>
      int (ttime (tdstep st to sc pr s)) + int 2 + ?\<Phi> (tval (tdstep st to sc pr s)) \<le> ?\<Phi> s" if P: "?P s" and b: "?b s" for s
  proof -
    obtain lab fin h where s: "s = (lab, fin, h)" by (cases s)
    have I: "dinv n st to sc pr (lab, fin, h)" and bd: "length h + Dijkstra_Model.usum n st (lab, fin, h) \<le> ?m + 1" and ne: "h \<noteq> []"
      using P b by (simp_all add: s)
    define c where "c = (case h ! 0 of (k, u) \<Rightarrow> if k = lab ! u then deg st u else 0)"
    note D = dstep_correct_unbounded[OF pre I ne, folded c_def]
    let ?s' = "dstep st to sc pr (lab, fin, h)"
    have v: "tval (tdstep st to sc pr (lab, fin, h)) = ?s'" by (rule tdstep_val)
    have cu: "c \<le> Dijkstra_Model.usum n st (lab, fin, h)" using D(3) by linarith
    have c': "(if fst (h ! 0) = lab ! snd (h ! 0) then deg st (snd (h ! 0)) else 0) = c"
      by (simp add: c_def split: prod.split)
    have hM: "length h \<le> Suc ?m" using bd by linarith
    have dM: "length h - 1 + deg st (snd (h ! 0)) \<le> Suc ?m" if t: "fst (h ! 0) = lab ! snd (h ! 0)"
    proof -
      have "deg st (snd (h ! 0)) = c" using c' t by simp
      then show ?thesis using cu bd by linarith
    qed
    have T: "ttime (tdstep st to sc pr (lab, fin, h)) + 2 \<le> Suc c * ?K"
      using tdstep_time[where to = to and sc = sc and pr = pr and fin = fin and lab = lab and st = st, OF hM dM] c' by simp
    have p: "?P ?s'" using D(1) D(2) D(3) bd by simp
    have mu: "?\<mu> ?s' < ?\<mu> (lab, fin, h)" using D(2) D(3) by simp
    have "int (length (snd (snd ?s')) + 2 * Dijkstra_Model.usum n st ?s') + int (Suc c) \<le> int (length h + 2 * Dijkstra_Model.usum n st (lab, fin, h))"
      using D(2) D(3) by simp
    then have "int ?K * int (length (snd (snd ?s')) + 2 * Dijkstra_Model.usum n st ?s') + int ?K * int (Suc c) \<le>
        int ?K * int (length h + 2 * Dijkstra_Model.usum n st (lab, fin, h))"
      by (metis distrib_left mult_left_mono of_nat_0_le_iff)
    moreover have "int (ttime (tdstep st to sc pr (lab, fin, h))) + int 2 \<le> int ?K * int (Suc c)"
      using T by (simp only: of_nat_add[symmetric] of_nat_mult[symmetric] of_nat_le_iff) (simp add: mult.commute)
    ultimately have "int (ttime (tdstep st to sc pr (lab, fin, h))) + int 2 + ?\<Phi> ?s' \<le> ?\<Phi> (lab, fin, h)" by simp
    then show ?thesis using p mu v s by simp
  qed
  note W = twhile_rule[where P = ?P and b = ?b and f = "tdstep st to sc pr" and \<mu> = ?\<mu> and \<Phi> = ?\<Phi> and c = 2, OF P0 body]
  obtain lab fin where run: "drun n st to sc pr = Some (lab, fin, [])" and inv: "dinv n st to sc pr (lab, fin, [])"
    by (rule drun_final_unbounded[OF pre])
  have wo: "while_option ?b (\<lambda>s. tval (tdstep st to sc pr s)) (dstate0 n) = Some (lab, fin, [])"
    using run unfolding fv drun_def .
  have tv: "tval (twhile 2 ?b (tdstep st to sc pr) (dstate0 n)) = (lab, fin, [])" by (rule twhile_value[OF wo])
  show "drun n st to sc pr = Some (tval (tdrun_run n st to sc pr))" using run tv by (simp add: tdrun_run_def)
  have nn: "0 \<le> ?\<Phi> (tval (twhile 2 ?b (tdstep st to sc pr) (dstate0 n)))" by (simp only: of_nat_mult[symmetric] of_nat_0_le_iff)
  have e: "?\<Phi> (dstate0 n) = int ?K * int (1 + 2 * ?m)" using usum_init_unbounded[OF pre] by (simp add: dstate0_def)
  have i: "int (ttime (twhile 2 ?b (tdstep st to sc pr) (dstate0 n))) \<le> int ?K * int (1 + 2 * ?m) + 2"
    using W(3) nn e by linarith
  have j: "int ((2 * ?m + 1) * ?K + 2) = int ?K * int (1 + 2 * ?m) + 2" by (simp add: algebra_simps)
  have "int (ttime (twhile 2 ?b (tdstep st to sc pr) (dstate0 n))) \<le> int ((2 * ?m + 1) * ?K + 2)" using i j by linarith
  then have "ttime (twhile 2 ?b (tdstep st to sc pr) (dstate0 n)) \<le> (2 * ?m + 1) * ?K + 2" by (simp only: of_nat_le_iff)
  moreover have "ttime (tdrun_run n st to sc pr) = 2 * n + 4 + ttime (twhile 2 ?b (tdstep st to sc pr) (dstate0 n))"
    by (simp add: tdrun_run_def)
  ultimately show "ttime (tdrun_run n st to sc pr) \<le> 2 * n + 6 + (2 * ?m + 1) * ?K" by linarith
qed


text \<open>The pass is padded to its bound. The bound is what a heap with room for every edge costs, so
  an implementation that allocates its heap once (\<open>Dijkstra_W\<close>) pays no more than the count.\<close>

definition tdrun_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tdrun_bound n m = 2 * n + 6 + (2 * m + 1) * (14 * Discrete.log (m + 2) + 32)"

definition tdrun :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dstate tick" where
  "tdrun n st to sc pr = do {
     s \<leftarrow> tdrun_run n st to sc pr;
     _ \<leftarrow> step (tdrun_bound n (length to) - ttime (tdrun_run n st to sc pr)) ();
     tret s }"

theorem tdrun_spec:
  assumes pre: "nonnegative_csr n st to sc pr"
  shows "drun n st to sc pr = Some (tval (tdrun n st to sc pr))"
    "ttime (tdrun n st to sc pr) \<le> 2 * n + 6 + (2 * length to + 1) * (14 * Discrete.log (length to + 2) + 32)"
    "ttime (tdrun n st to sc pr) = tdrun_bound n (length to)"
  using tdrun_run_spec[OF pre] by (simp_all add: tdrun_def tdrun_bound_def)

end
