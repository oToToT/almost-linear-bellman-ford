section \<open>A ball search on the radix queue that counts its steps\<close>
theory Search_RAM
  imports Radix_Keys "Mikan_Staged.Ball_Queue" "Mikan_Math.Ball_Budget"
begin

text \<open>The search of \<open>Ball_Model\<close> (\<open>bstep\<close>) with the radix queue of \<open>Radix_Keys\<close> in place of the
  binary heap. A record is a pair (distance, vertex) with the distance as key. The labels and
  epoch marks are shared arrays: a vertex counts as reached when its mark equals the epoch \<open>t\<close>,
  so a search needs no initialization beyond its centre. The queue's buckets and heap are a
  shared workspace that is empty at the start and is drained at the end.

  The queue may break ties between equal distances in any way, so this search is not one run of
  \<open>queue_search\<close> for a fixed \<open>arrange\<close>. Instead each step is matched with \<open>bstep\<close> on a heap
  whose root is the record the queue returned (\<open>choose_heap_min\<close>; the invariant \<open>binv\<close> sees the
  heap only through its multiset and heap order). This gives the facts that every consumer of a
  search uses: \<open>ball_post\<close> and, when the budget runs out at key \<open>K\<close>, \<open>b < layer_volume K\<close>.
  Together they fix every prefix below the cutoff, whatever the order of ties.

  Cost: a step costs \<open>CA = O(hc)\<close> plus \<open>CB = O(k + hc)\<close> per relaxed edge, amortized against the
  queue potential. A settled vertex has fewer edges than its mass, so the measure (records +
  budget) pays for everything: a search with budget \<open>b\<close> takes \<open>O((b + 1)(k + hc))\<close> steps,
  that is \<open>O((b + 1)\<surd>L)\<close> with \<open>r, k \<approx> \<surd>L\<close>.\<close>

type_synonym rstate = "int list \<times> nat list \<times> (nat, nat) rq \<times> helem list \<times> nat \<times> int option"

definition hrec :: "nat \<times> nat \<Rightarrow> helem" where "hrec p = (int (fst p), snd p)"

lemma hrec_simp [simp]: "hrec (a, v) = (int a, v)" by (simp add: hrec_def)

locale search_ram = bsearch N st to eid cst ok mass c cap t + nat_keys r k w lt
  for N st to eid cst ok mass c cap t r k w lt +
  assumes cap_w: "nat cap < 2^w" and degrees: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
begin

text \<open>Step charges: \<open>CB\<close> per relaxed edge (with the push), \<open>CA\<close> per extraction, and \<open>CD\<close> per unit
  of budget, which pays for the edges of a settled vertex and for the records they push.\<close>

definition CB :: nat where "CB = 28 + 15 * k + 2 * hc"
definition CA :: nat where "CA = 25 + 5 * hc"
definition CD :: nat where "CD = CA + CB"

lemma binv_mset:
  assumes "binv b (lab, seen, h, pts, bud, inc)" "heap_ok h'" "mset h' = mset h"
  shows "binv b (lab, seen, h', pts, bud, inc)"
proof -
  have same: "set h' = set h" using assms(3) by (rule mset_eq_setD)
  show ?thesis using assms(1) by (simp add: binv_def core_inv_def bsettled_def same assms(2,3))
qed

lemma root_choice:
  assumes ok: "heap_ok h" and m: "mset h = image_mset hrec M" and p: "p \<in># M"
    and least: "\<forall>q\<in>#M. fst p \<le> fst q"
  obtains h' where "heap_ok h'" "mset h' = mset h" "h' \<noteq> []" "h' ! 0 = hrec p"
proof -
  have sh: "set h = hrec ` set_mset M" using arg_cong[OF m, of set_mset] by simp
  have "hrec p \<in> set h" unfolding sh using p by (rule imageI)
  then obtain i where i: "i < length h" "h ! i = hrec p" by (auto simp: in_set_conv_nth)
  have low: "fst (h ! i) \<le> fst (h ! j)" if j: "j < length h" for j
  proof -
    have "h ! j \<in> hrec ` set_mset M" using nth_mem[OF j] unfolding sh .
    then obtain q where q: "q \<in># M" "h ! j = hrec q" by blast
    show ?thesis using least q i(2) by (simp add: hrec_def)
  qed
  note C = choose_heap_min[OF ok i(1) low]
  have ne: "swap h 0 i \<noteq> []"
  proof
    assume "swap h 0 i = []"
    then have "length h = 0" by (metis length_swap list.size(3))
    then show False using i(1) by simp
  qed
  show ?thesis by (rule that[OF C(1) C(2) ne C(3)[unfolded i(2)]])
qed

lemma empty_heap:
  assumes "rq_inv (l, bk, hp)"
  shows "hp = Leaf \<longleftrightarrow> recs bk = {#}"
proof -
  have ok: "bk_ok bk hp" using assms by (simp add: rq_inv_def)
  have m: "mset_tree hp = mset_set (occ bk)" using ok by (simp add: bk_ok_def)
  have "hp = Leaf \<longleftrightarrow> occ bk = {}" using m occ_finite(1)[of bk] by (metis mset_set_empty_iff mset_tree_empty)
  also have "\<dots> \<longleftrightarrow> (\<forall>x<Suc K. bk ! x = [])" by (auto simp: occ_def)
  also have "\<dots> \<longleftrightarrow> recs bk = {#}"
  proof
    assume e: "\<forall>x<Suc K. bk ! x = []"
    show "recs bk = {#}"
    proof (rule ccontr)
      assume "recs bk \<noteq> {#}"
      then obtain p where "p \<in># recs bk" by (meson multiset_nonemptyE)
      then obtain x where "x < Suc K" "p \<in> set (bk ! x)" using recs_mem by blast
      then show False using e by simp
    qed
  next
    assume e: "recs bk = {#}"
    show "\<forall>x<Suc K. bk ! x = []"
    proof (intro allI impI)
      fix x assume x: "x < Suc K"
      show "bk ! x = []"
      proof (rule ccontr)
        assume "bk ! x \<noteq> []"
        then obtain p where "p \<in> set (bk ! x)" by (cases "bk ! x") auto
        then have "p \<in># recs bk" using recs_mem x by blast
        then show False using e by simp
      qed
    qed
  qed
  finally show ?thesis .
qed

subsection \<open>Relaxing the edges of a settled vertex\<close>

text \<open>Relaxing edge \<open>e\<close> from a vertex settled at distance \<open>a\<close>: three steps for the loop's index
  update and test and the read of the head, four for the length (two reads, a maximum and an
  addition), six for the test and two for the writes.\<close>

definition rrelax :: "nat \<Rightarrow> nat \<Rightarrow> int list \<times> nat list \<times> (nat, nat) rq \<Rightarrow> (int list \<times> nat list \<times> (nat, nat) rq) tick" where
  "rrelax a e s = (case s of (lab, seen, q) \<Rightarrow> do {
     u \<leftarrow> step 3 (to ! e);
     nk \<leftarrow> step 4 (int a + blen e);
     g \<leftarrow> step 6 (ok u \<and> nk \<le> cap \<and> (seen ! u \<noteq> t \<or> nk < lab ! u));
     if g then do {
       q' \<leftarrow> rq_push (nat nk, u) q;
       step 2 (lab[u := nk], seen[u := t], q') }
     else tret (lab, seen, q) })"

fun rfold :: "nat \<Rightarrow> nat list \<Rightarrow> int list \<times> nat list \<times> (nat, nat) rq \<Rightarrow> (int list \<times> nat list \<times> (nat, nat) rq) tick" where
  "rfold a [] s = tret s"
| "rfold a (e # es) s = do { s' \<leftarrow> rrelax a e s; rfold a es s' }"

text \<open>The out-edges of a vertex are an index range; the loop runs over it with a counter.\<close>

function rfoldr :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int list \<times> nat list \<times> (nat, nat) rq \<Rightarrow> (int list \<times> nat list \<times> (nat, nat) rq) tick" where
  "rfoldr a i j s = (if i < j then do { s' \<leftarrow> rrelax a i s; rfoldr a (Suc i) j s' } else tret s)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(a, i, j, s). j - i)") auto

declare rfoldr.simps [simp del]

lemma rfoldr_eq: "rfoldr a i j s = rfold a [i..<j] s"
proof (induction "j - i" arbitrary: i s)
  case 0 then show ?case by (subst rfoldr.simps) simp
next
  case (Suc n)
  then have i: "i < j" and n: "n = j - Suc i" by simp_all
  have u: "[i..<j] = i # [Suc i..<j]" using i by (rule upt_conv_Cons)
  have IH: "rfoldr a (Suc i) j = rfold a [Suc i..<j]" by (rule ext) (rule Suc.hyps(1)[OF n])
  show ?case using i by (subst rfoldr.simps) (simp add: u IH)
qed

lemma rfoldr_out [simp]: "rfoldr a (st ! v) (st ! Suc v) s = rfold a (out_edges st v) s"
  by (simp add: rfoldr_eq out_edges_def)

lemma rfold_sim:
  assumes "rq_inv q" "heap_ok hh" "mset hh = image_mset hrec (recs (fst (snd q)))" "fst q \<le> a"
  shows "fst (tval (rfold a es (lab, seen, q))) = fst (fold (brelax (int a)) es (lab, seen, hh)) \<and>
    fst (snd (tval (rfold a es (lab, seen, q)))) = fst (snd (fold (brelax (int a)) es (lab, seen, hh))) \<and>
    rq_inv (snd (snd (tval (rfold a es (lab, seen, q))))) \<and>
    fst (snd (snd (tval (rfold a es (lab, seen, q))))) = fst q \<and>
    heap_ok (snd (snd (fold (brelax (int a)) es (lab, seen, hh)))) \<and>
    mset (snd (snd (fold (brelax (int a)) es (lab, seen, hh)))) =
      image_mset hrec (recs (fst (snd (snd (snd (tval (rfold a es (lab, seen, q)))))))) \<and>
    (\<forall>v. seen ! v \<le> t \<longrightarrow> fst (snd (tval (rfold a es (lab, seen, q)))) ! v \<le> t) \<and>
    int (ttime (rfold a es (lab, seen, q))) + pot (snd (snd (tval (rfold a es (lab, seen, q)))))
      \<le> pot q + int CB * int (length es)"
  using assms
proof (induction es arbitrary: lab seen q hh)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
  let ?u = "to ! e" and ?nk = "int a + blen e"
  let ?g = "ok ?u \<and> ?nk \<le> cap \<and> (seen ! ?u \<noteq> t \<or> ?nk < lab ! ?u)"
  have nk0: "0 \<le> ?nk" using blen_nonneg[of e] by simp
  show ?case
  proof (cases ?g)
    case True
    have kv: "nat ?nk < 2^w" using True cap_w by linarith
    have lq: "l \<le> nat ?nk" using Cons.prems(4) blen_nonneg[of e] q by simp
    have inv: "rq_inv (l, bk, hp)" using Cons.prems(1) q by simp
    have kv': "fst (nat ?nk, ?u) < 2^w" using kv by simp
    have lq': "l \<le> fst (nat ?nk, ?u)" using lq by simp
    note P = rq_push_spec[OF inv kv' lq']
    let ?q1 = "tval (rq_push (nat ?nk, ?u) (l, bk, hp))"
    have ab: "brelax (int a) e (lab, seen, hh) = (lab[?u := ?nk], seen[?u := t], push hh (?nk, ?u))"
      using True by (simp add: brelax_def Let_def)
    have rv: "tval (rrelax a e (lab, seen, q)) = (lab[?u := ?nk], seen[?u := t], ?q1)"
      using True by (simp add: rrelax_def q)
    have rt: "ttime (rrelax a e (lab, seen, q)) = 15 + ttime (rq_push (nat ?nk, ?u) (l, bk, hp))"
      using True by (simp add: rrelax_def q)
    note pc = push_correct[OF Cons.prems(2), of "(?nk, ?u)"]
    have m1: "mset (push hh (?nk, ?u)) = image_mset hrec (recs (fst (snd ?q1)))"
      using pc Cons.prems(3) P(3) nk0 q by simp
    have l1: "fst ?q1 \<le> a" using P(2) Cons.prems(4) q by simp
    note ih = Cons.IH[OF P(1) conjunct1[OF pc] m1 l1, of "lab[?u := ?nk]" "seen[?u := t]"]
    have v: "tval (rfold a (e # es) (lab, seen, q)) = tval (rfold a es (lab[?u := ?nk], seen[?u := t], ?q1))"
      using rv by simp
    have tm: "ttime (rfold a (e # es) (lab, seen, q)) = ttime (rrelax a e (lab, seen, q)) + ttime (rfold a es (lab[?u := ?nk], seen[?u := t], ?q1))"
      using rv by simp
    have f: "fold (brelax (int a)) (e # es) (lab, seen, hh) = fold (brelax (int a)) es (lab[?u := ?nk], seen[?u := t], push hh (?nk, ?u))"
      using ab by simp
    have marks: "\<forall>v. seen ! v \<le> t \<longrightarrow> seen[?u := t] ! v \<le> t"
    proof (intro allI impI)
      fix v assume a: "seen ! v \<le> t"
      consider "v \<noteq> ?u" | "v = ?u" "?u < length seen" | "length seen \<le> ?u" by linarith
      then show "seen[?u := t] ! v \<le> t"
      proof cases
        case 1 then show ?thesis using a by simp
      next
        case 2 then show ?thesis by simp
      next
        case 3 then show ?thesis using a by (simp add: list_update_beyond)
      qed
    qed
    have c1: "int (ttime (rq_push (nat ?nk, ?u) (l, bk, hp))) + pot ?q1 \<le> pot q + 13 + 15 * int k + 2 * int hc"
      using P(4) q by simp
    have c2: "int (ttime (rfold a es (lab[?u := ?nk], seen[?u := t], ?q1))) + pot (snd (snd (tval (rfold a es (lab[?u := ?nk], seen[?u := t], ?q1)))))
        \<le> pot ?q1 + int CB * int (length es)" using ih by blast
    have cost: "int (ttime (rfold a (e # es) (lab, seen, q))) + pot (snd (snd (tval (rfold a (e # es) (lab, seen, q)))))
        \<le> pot q + int CB * int (length (e # es))"
      unfolding tm rt v using c1 c2 by (simp add: algebra_simps CB_def)
    have "fst (snd (snd (tval (rfold a es (lab[?u := ?nk], seen[?u := t], ?q1))))) = fst ?q1" using ih by blast
    then have i4: "fst (snd (snd (tval (rfold a es (lab[?u := ?nk], seen[?u := t], ?q1))))) = fst q" using P(2) q by simp
    have i7: "\<forall>v. seen ! v \<le> t \<longrightarrow> fst (snd (tval (rfold a es (lab[?u := ?nk], seen[?u := t], ?q1)))) ! v \<le> t"
      using ih marks by blast
    show ?thesis unfolding v f using ih i4 i7 cost[unfolded v] by blast
  next
    case False
    have ab: "brelax (int a) e (lab, seen, hh) = (lab, seen, hh)"
      unfolding brelax_def Let_def using False by (simp only: prod.case if_False)
    have rv: "tval (rrelax a e (lab, seen, q)) = (lab, seen, q)" using False by (auto simp: rrelax_def q)
    have rt: "ttime (rrelax a e (lab, seen, q)) = 13" using False by (auto simp: rrelax_def q)
    note ih = Cons.IH[OF Cons.prems, of lab seen]
    have v: "tval (rfold a (e # es) (lab, seen, q)) = tval (rfold a es (lab, seen, q))" using rv by simp
    have tm: "ttime (rfold a (e # es) (lab, seen, q)) = 13 + ttime (rfold a es (lab, seen, q))" using rv rt by simp
    have f: "fold (brelax (int a)) (e # es) (lab, seen, hh) = fold (brelax (int a)) es (lab, seen, hh)" using ab by simp
    have c2: "int (ttime (rfold a es (lab, seen, q))) + pot (snd (snd (tval (rfold a es (lab, seen, q))))) \<le> pot q + int CB * int (length es)"
      using ih by blast
    have cost: "int (ttime (rfold a (e # es) (lab, seen, q))) + pot (snd (snd (tval (rfold a (e # es) (lab, seen, q)))))
        \<le> pot q + int CB * int (length (e # es))"
      unfolding tm v using c2 by (simp add: algebra_simps CB_def)
    show ?thesis unfolding v f using ih cost[unfolded v] by blast
  qed
qed

subsection \<open>One step\<close>

text \<open>Pop a least record; drop it if stale, stop if the budget cannot pay for its vertex,
  and otherwise settle the vertex and relax its edges. Two steps per test, four to read the
  vertex's edge range, three to append the settled pair and update the budget.\<close>

definition rstep :: "rstate \<Rightarrow> rstate tick" where
  "rstep s = (case s of (lab, seen, q, pts, bud, inc) \<Rightarrow> do {
     res \<leftarrow> rq_pop q;
     (case res of ((a, v), q') \<Rightarrow> do {
       stale \<leftarrow> step 2 (int a \<noteq> lab ! v);
       if stale then tret (lab, seen, q', pts, bud, inc)
       else do {
         short \<leftarrow> step 2 (bud < mass ! v);
         if short then tret (lab, seen, q', pts, bud, Some (int a))
         else do {
           i \<leftarrow> step 2 (st ! v);
           j \<leftarrow> step 2 (st ! Suc v);
           r \<leftarrow> rfoldr a i j (lab, seen, q');
           step 3 (fst r, fst (snd r), snd (snd r), pts @ [(int a, v)], bud - mass ! v, inc) } } }) })"

definition rlive :: "rstate \<Rightarrow> bool" where
  "rlive s = (case s of (lab, seen, q, pts, bud, inc) \<Rightarrow> inc = None \<and> snd (snd q) \<noteq> Leaf)"

definition rmeas :: "rstate \<Rightarrow> nat" where
  "rmeas s = (case s of (lab, seen, q, pts, bud, inc) \<Rightarrow> size (recs (fst (snd q))) + bud)"

definition Phi :: "rstate \<Rightarrow> int" where
  "Phi s = (case s of (lab, seen, q, pts, bud, inc) \<Rightarrow>
     int CA * int (size (recs (fst (snd q)))) + int CD * int bud + pot q)"

text \<open>The invariant: the queue is sound, the arrays keep their size and no mark passes the
  epoch; a running search is a state of \<open>bstep\<close> up to the order of the heap, and a stopped one
  has its result.\<close>

definition rrel :: "nat \<Rightarrow> rstate \<Rightarrow> bool" where
  "rrel b s \<longleftrightarrow> (case s of (lab, seen, q, pts, bud, inc) \<Rightarrow>
     rq_inv q \<and> length lab = N \<and> length seen = N \<and> (\<forall>v<N. seen ! v \<le> t) \<and>
     (case inc of
        None \<Rightarrow> (\<exists>h. binv b (lab, seen, h, pts, bud, None) \<and> mset h = image_mset hrec (recs (fst (snd q))))
      | Some z \<Rightarrow> ball_post b pts (Some z) \<and> b < layer_volume z))"

lemma CD_split: "int CD * x = int CA * x + int CB * x"
  by (simp add: CD_def algebra_simps)

lemma rstep_spec:
  assumes R: "rrel b s" and L: "rlive s"
  shows "rrel b (tval (rstep s))" "rmeas (tval (rstep s)) < rmeas s"
    "int (ttime (rstep s)) + 3 + Phi (tval (rstep s)) \<le> Phi s"
proof -
  obtain lab seen q pts bud inc where s: "s = (lab, seen, q, pts, bud, inc)" by (cases s)
  obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
  have inc: "inc = None" and hp: "hp \<noteq> Leaf" using L by (simp_all add: rlive_def s q)
  have inv: "rq_inv (l, bk, hp)" and len: "length lab = N" "length seen = N" and mk: "\<forall>v<N. seen ! v \<le> t"
    using R by (simp_all add: rrel_def s q)
  obtain h where I: "binv b (lab, seen, h, pts, bud, None)" and m: "mset h = image_mset hrec (recs bk)"
    using R by (auto simp: rrel_def s q inc)
  have ne: "recs bk \<noteq> {#}" using empty_heap[OF inv] hp by simp
  note P = rq_pop_spec[OF inv ne]
  obtain a v q' where res: "tval (rq_pop (l, bk, hp)) = ((a, v), q')" by (metis prod.exhaust)
  have mem: "(a, v) \<in># recs bk" and least: "\<forall>p\<in>#recs bk. a \<le> fst p" and inv': "rq_inv q'"
    and lq': "fst q' = a" and rq': "recs (fst (snd q')) + {#(a, v)#} = recs bk"
    and pc: "int (ttime (rq_pop (l, bk, hp))) + pot q' \<le> pot (l, bk, hp) + 11 + 5 * int hc"
    using P by (simp_all add: res)
  have hok: "heap_ok h" using binv_facts(4)[OF I] .
  have least': "\<forall>p\<in>#recs bk. fst (a, v) \<le> fst p" using least by simp
  obtain h' where h': "heap_ok h'" "mset h' = mset h" "h' \<noteq> []" "h' ! 0 = (int a, v)"
    using root_choice[OF hok m mem least'] hrec_simp[of a v] by metis
  have I': "binv b (lab, seen, h', pts, bud, None)" by (rule binv_mset[OF I h'(1,2)])
  note pp = pop_correct[OF h'(1,3)]
  have mpop: "mset (pop h') = image_mset hrec (recs (fst (snd q')))"
  proof -
    have "mset (pop h') = mset h' - {#(int a, v)#}" using pp h'(4) by simp
    also have "\<dots> = image_mset hrec (recs (fst (snd q')) + {#(a, v)#}) - {#(int a, v)#}"
      using h'(2) m rq' by simp
    finally show ?thesis by simp
  qed
  have vN: "v < N"
  proof -
    have "(int a, v) \<in> set h'" using h'(3,4) by (metis length_greater_0_conv nth_mem)
    then show ?thesis using binv_facts(5)[OF I'] by auto
  qed
  have sz: "size (recs bk) = Suc (size (recs (fst (snd q'))))" using arg_cong[OF rq', of size] by simp
  have lh': "length h' = size (recs bk)" using arg_cong[OF h'(2), of size] arg_cong[OF m, of size] by simp
  have ca: "int CA = 25 + 5 * int hc" by (simp add: CA_def)
  have caS: "int CA * int (size (recs bk)) = int CA * int (size (recs (fst (snd q')))) + int CA"
    using sz by (simp add: algebra_simps)
  have Ps: "Phi s = int CA * int (size (recs bk)) + int CD * int bud + pot (l, bk, hp)"
    by (simp add: Phi_def s q)
  have ms: "rmeas s = size (recs bk) + bud" by (simp add: rmeas_def s q)
  show "rrel b (tval (rstep s))" "rmeas (tval (rstep s)) < rmeas s"
    "int (ttime (rstep s)) + 3 + Phi (tval (rstep s)) \<le> Phi s"
  proof -
    consider (stale) "int a \<noteq> lab ! v" | (stop) "int a = lab ! v" "bud < mass ! v"
      | (settle) "int a = lab ! v" "mass ! v \<le> bud" by linarith
    then have "rrel b (tval (rstep s)) \<and> rmeas (tval (rstep s)) < rmeas s \<and>
      int (ttime (rstep s)) + 3 + Phi (tval (rstep s)) \<le> Phi s"
    proof cases
      case stale
      have v: "tval (rstep s) = (lab, seen, q', pts, bud, None)"
        and tm: "ttime (rstep s) = ttime (rq_pop (l, bk, hp)) + 2"
        using stale by (simp_all add: rstep_def s q res inc)
      have I2: "binv b (lab, seen, pop h', pts, bud, None)"
        using bstep_stale[OF I' h'(3,4) stale] by simp
      have r: "rrel b (tval (rstep s))" unfolding v rrel_def using inv' len mk I2 mpop by auto
      have Pn: "Phi (tval (rstep s)) = int CA * int (size (recs (fst (snd q')))) + int CD * int bud + pot q'"
        by (simp add: Phi_def v)
      have tmi: "int (ttime (rstep s)) = int (ttime (rq_pop (l, bk, hp))) + 2" using tm by simp
      have "rmeas (tval (rstep s)) < rmeas s" using sz ms by (simp add: rmeas_def v)
      then show ?thesis using r tmi pc caS ca Ps Pn by linarith
    next
      case stop
      have v: "tval (rstep s) = (lab, seen, q', pts, bud, Some (int a))"
        and tm: "ttime (rstep s) = ttime (rq_pop (l, bk, hp)) + 4"
        using stop by (simp_all add: rstep_def s q res inc)
      have post: "ball_post b pts (Some (int a))" using bstep_stop(2)[OF I' h'(3,4) stop] .
      have lay: "b < layer_volume (int a)" using stopped_layer[OF I' h'(3,4) stop] .
      have r: "rrel b (tval (rstep s))" unfolding v rrel_def using inv' len mk post lay by auto
      have Pn: "Phi (tval (rstep s)) = int CA * int (size (recs (fst (snd q')))) + int CD * int bud + pot q'"
        by (simp add: Phi_def v)
      have tmi: "int (ttime (rstep s)) = int (ttime (rq_pop (l, bk, hp))) + 4" using tm by simp
      have "rmeas (tval (rstep s)) < rmeas s" using sz ms by (simp add: rmeas_def v)
      then show ?thesis using r tmi pc caS ca Ps Pn by linarith
    next
      case settle
      let ?es = "out_edges st v"
      let ?r = "tval (rfold a ?es (lab, seen, q'))"
      let ?F = "fold (brelax (int a)) ?es (lab, seen, pop h')"
      have nshort: "\<not> bud < mass ! v" using settle by simp
      have v: "tval (rstep s) = (fst ?r, fst (snd ?r), snd (snd ?r), pts @ [(int a, v)], bud - mass ! v, None)"
        and tm: "ttime (rstep s) = ttime (rq_pop (l, bk, hp)) + 8 + ttime (rfold a ?es (lab, seen, q')) + 3"
        using settle nshort by (simp_all add: rstep_def s q res inc)
      have lqa: "fst q' \<le> a" using lq' by simp
      note S = rfold_sim[OF inv' conjunct1[OF pp] mpop lqa, of ?es lab seen]
      have bs: "bstep (lab, seen, h', pts, bud, None) =
          (fst ?F, fst (snd ?F), snd (snd ?F), pts @ [(int a, v)], bud - mass ! v, None)"
        using h'(4) settle nshort by (simp add: bstep_def case_prod_beta)
      note B = bstep_settle[OF I' h'(3,4) settle, unfolded bs]
      have I2: "binv b (fst ?r, fst (snd ?r), snd (snd ?F), pts @ [(int a, v)], bud - mass ! v, None)"
        using B(1) S by simp
      note F2 = binv_facts[OF I2]
      have mk2: "\<forall>u<N. fst (snd ?r) ! u \<le> t" using S mk by blast
      have mF: "mset (snd (snd ?F)) = image_mset hrec (recs (fst (snd (snd (snd ?r)))))" using S by blast
      have r: "rrel b (tval (rstep s))" unfolding v rrel_def prod.case option.case
        using S F2(2,3) mk2 I2 mF by blast
      have sN: "length (snd (snd ?F)) = size (recs (fst (snd (snd (snd ?r)))))"
        using arg_cong[OF mF, of size] by simp
      have grow: "size (recs (fst (snd (snd (snd ?r))))) + 1 \<le> size (recs bk) + deg st v"
        using B(2) sN lh' by simp
      have dm: "deg st v + 1 \<le> mass ! v" using degrees[OF vN] by simp
      have "rmeas (tval (rstep s)) < rmeas s" using grow dm settle(2) ms by (simp add: rmeas_def v)
      moreover have "int (ttime (rstep s)) + 3 + Phi (tval (rstep s)) \<le> Phi s"
      proof -
        let ?sN = "size (recs (fst (snd (snd (snd ?r)))))" and ?sb = "size (recs bk)"
        let ?dg = "deg st v" and ?ms = "mass ! v"
        have Pn: "Phi (tval (rstep s)) = int CA * int ?sN + int CD * int (bud - ?ms) + pot (snd (snd ?r))"
          by (simp add: Phi_def v)
        have tmi: "int (ttime (rstep s)) = int (ttime (rq_pop (l, bk, hp))) + 11 + int (ttime (rfold a ?es (lab, seen, q')))"
          using tm by simp
        have rc: "int (ttime (rfold a ?es (lab, seen, q'))) + pot (snd (snd ?r)) \<le> pot q' + int CB * int ?dg"
          using S by (simp add: deg_def)
        have f1: "int CA * int ?sN + int CA \<le> int CA * int ?sb + int CA * int ?dg"
        proof -
          have "int CA * (int ?sN + 1) \<le> int CA * (int ?sb + int ?dg)"
            by (rule mult_left_mono) (use grow in simp_all)
          then show ?thesis by (simp add: algebra_simps)
        qed
        have f2: "int CD * int (bud - ?ms) = int CD * int bud - int CD * int ?ms"
          using settle(2) by (simp add: of_nat_diff right_diff_distrib)
        have f3: "int CD * int ?dg + int CD \<le> int CD * int ?ms"
        proof -
          have "int CD * (int ?dg + 1) \<le> int CD * int ?ms" by (rule mult_left_mono) (use dm in simp_all)
          then show ?thesis by (simp add: algebra_simps)
        qed
        have f4: "int CD * int ?dg = int CA * int ?dg + int CB * int ?dg" by (rule CD_split)
        have f5: "int CD = int CA + int CB" by (simp add: CD_def)
        show ?thesis using Pn Ps tmi rc pc f1 f2 f3 f4 f5 ca by linarith
      qed
      ultimately show ?thesis using r by blast
    qed
    then show "rrel b (tval (rstep s))" "rmeas (tval (rstep s)) < rmeas s"
      "int (ttime (rstep s)) + 3 + Phi (tval (rstep s)) \<le> Phi s" by blast+
  qed
qed

subsection \<open>The whole search\<close>

text \<open>After a search the queue may still hold records; popping them all returns the shared
  workspace empty, at the price of one extraction per record, which the potential already holds.
  The base key is then reset to 0 for the next search.\<close>

definition rdrain :: "(nat, nat) rq \<Rightarrow> (nat, nat) rq tick" where
  "rdrain = twhile 2 (\<lambda>q. snd (snd q) \<noteq> Leaf) (\<lambda>q. do { res \<leftarrow> rq_pop q; tret (snd res) })"

lemma rdrain_spec:
  assumes inv: "rq_inv q"
  shows "rq_inv (tval (rdrain q))" "recs (fst (snd (tval (rdrain q)))) = {#}"
    "int (ttime (rdrain q)) \<le> int CA * int (size (recs (fst (snd q)))) + pot q + 2"
proof -
  define f :: "(nat, nat) rq \<Rightarrow> (nat, nat) rq tick" where "f = (\<lambda>q. do { res \<leftarrow> rq_pop q; tret (snd res) })"
  define \<Phi> where "\<Phi> = (\<lambda>q::(nat, nat) rq. int CA * int (size (recs (fst (snd q)))) + pot q)"
  have body: "rq_inv (tval (f q)) \<and> size (recs (fst (snd (tval (f q))))) < size (recs (fst (snd q))) \<and>
      int (ttime (f q)) + int 2 + \<Phi> (tval (f q)) \<le> \<Phi> q" if a: "rq_inv q" "snd (snd q) \<noteq> Leaf" for q
  proof -
    obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
    have inv': "rq_inv (l, bk, hp)" using a(1) q by simp
    have ne: "recs bk \<noteq> {#}" using empty_heap[OF inv'] a(2) q by simp
    note P = rq_pop_spec[OF inv' ne]
    let ?q' = "snd (tval (rq_pop (l, bk, hp)))"
    have v: "tval (f q) = ?q'" "ttime (f q) = ttime (rq_pop (l, bk, hp))" by (simp_all add: f_def q)
    have sz: "size (recs bk) = Suc (size (recs (fst (snd ?q'))))" using arg_cong[OF P(5), of size] by simp
    have ca: "int CA = 25 + 5 * int hc" by (simp add: CA_def)
    have caS: "int CA * int (size (recs bk)) = int CA * int (size (recs (fst (snd ?q')))) + int CA"
      using sz by (simp add: algebra_simps)
    have Pq: "\<Phi> q = int CA * int (size (recs bk)) + pot (l, bk, hp)" by (simp add: \<Phi>_def q)
    have Pn: "\<Phi> (tval (f q)) = int CA * int (size (recs (fst (snd ?q')))) + pot ?q'" by (simp add: \<Phi>_def v)
    have "int (ttime (f q)) + int 2 + \<Phi> (tval (f q)) \<le> \<Phi> q" using P(6) v caS ca Pq Pn by simp
    then show ?thesis using P(3) sz v q by simp
  qed
  note W = twhile_rule[where P = rq_inv and b = "\<lambda>q. snd (snd q) \<noteq> Leaf" and f = f
      and \<mu> = "\<lambda>q. size (recs (fst (snd q)))" and c = 2 and \<Phi> = \<Phi>, OF inv body]
  have rd: "rdrain q = twhile 2 (\<lambda>q. snd (snd q) \<noteq> Leaf) f q" by (simp add: rdrain_def f_def)
  show "rq_inv (tval (rdrain q))" using W(1) rd by simp
  obtain l bk hp where e: "tval (rdrain q) = (l, bk, hp)" by (metis prod.exhaust)
  have i: "rq_inv (l, bk, hp)" and lf: "hp = Leaf" using W(1,2) rd e by simp_all
  have "recs bk = {#}" using empty_heap[OF i] lf by simp
  then show "recs (fst (snd (tval (rdrain q)))) = {#}" using e by simp
  have "0 \<le> pot (tval (rdrain q))" by (rule pot_nonneg)
  then have "0 \<le> \<Phi> (tval (rdrain q))" unfolding \<Phi>_def by simp
  then show "int (ttime (rdrain q)) \<le> int CA * int (size (recs (fst (snd q)))) + pot q + 2"
    using W(3) rd by (simp add: \<Phi>_def)
qed

lemma rq_reset:
  assumes "rq_inv (l, bk, hp)" "recs bk = {#}"
  shows "rq_inv (0, bk, hp)" "pot (0, bk, hp) = 0"
proof -
  have e: "\<forall>x<Suc K. \<forall>p\<in>set (bk ! x). False"
  proof (intro allI impI ballI)
    fix x p assume "x < Suc K" "p \<in> set (bk ! x)"
    then have "p \<in># recs bk" using recs_mem by blast
    then show False using assms(2) by simp
  qed
  have k0: "(0::nat) < 2^w" by simp
  have ok: "bk_ok bk hp" using assms(1) by (simp add: rq_inv_def)
  show "rq_inv (0, bk, hp)" unfolding rq_inv_def prod.case using k0 ok e by blast
  show "pot (0, bk, hp) = 0" using assms(2) by (simp add: pot_def onz_def)
qed

text \<open>A search from the centre \<open>c\<close> with budget \<open>b\<close>, on label and mark arrays whose marks are all
  below the epoch \<open>t\<close> and an empty queue workspace with base key 0. It returns the arrays, the
  workspace (empty again, base key 0) and the settled pairs with the stopping key.\<close>

definition rsearch :: "nat \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> (nat, nat) rq \<Rightarrow>
    (int list \<times> nat list \<times> (nat, nat) rq \<times> helem list \<times> int option) tick" where
  "rsearch b lab seen q = do {
     lab1 \<leftarrow> step 1 (lab[c := 0]);
     seen1 \<leftarrow> step 1 (seen[c := t]);
     q1 \<leftarrow> rq_push (0, c) q;
     s \<leftarrow> twhile 3 rlive rstep (lab1, seen1, q1, [], b, None);
     q2 \<leftarrow> rdrain (fst (snd (snd s)));
     q3 \<leftarrow> step 1 (0, snd q2);
     tret (fst s, fst (snd s), q3, fst (snd (snd (snd s))), snd (snd (snd (snd (snd s))))) }"

theorem rsearch_spec:
  fixes b :: nat
  assumes len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen ! v < t"
    and Q: "rq_inv q" "recs (fst (snd q)) = {#}" "fst q = 0"
  defines "res \<equiv> tval (rsearch b lab seen q)"
  shows "ball_post b (fst (snd (snd (snd res)))) (snd (snd (snd (snd res))))"
    "\<forall>z. snd (snd (snd (snd res))) = Some z \<longrightarrow> b < layer_volume z"
    "length (fst res) = N" "length (fst (snd res)) = N" "\<forall>v<N. fst (snd res) ! v \<le> t"
    "rq_inv (fst (snd (snd res)))" "recs (fst (snd (fst (snd (snd res))))) = {#}"
    "fst (fst (snd (snd res))) = 0"
    "ttime (rsearch b lab seen q) \<le> 21 + 15 * k + 2 * hc + CA + CD * b"
proof -
  obtain l0 bk0 hp0 where q: "q = (l0, bk0, hp0)" by (cases q)
  have inv0: "rq_inv (l0, bk0, hp0)" and e0: "recs bk0 = {#}" and l0: "l0 = 0" using Q q by simp_all
  have pot0: "pot q = 0" using e0 q by (simp add: pot_def onz_def)
  have kv0: "fst (0::nat, c) < 2^w" by simp
  have le0: "l0 \<le> fst (0::nat, c)" using l0 by simp
  note P = rq_push_spec[OF inv0 kv0 le0]
  let ?q1 = "tval (rq_push (0, c) (l0, bk0, hp0))"
  let ?s0 = "(lab[c := 0], seen[c := t], ?q1, [] :: helem list, b, None :: int option)"
  have r1: "recs (fst (snd ?q1)) = {#(0, c)#}" using P(3) e0 by simp
  have pc: "int (ttime (rq_push (0, c) (l0, bk0, hp0))) + pot ?q1 \<le> 13 + 15 * int k + 2 * int hc"
    using P(4) pot0 q by simp
  have nt: "\<forall>v<N. seen ! v \<noteq> t" using old by (simp add: less_imp_neq)
  have B0: "binv b (lab[c := 0], seen[c := t], [(0, c)], [], b, None)" by (rule binit[OF len nt])
  have mk0: "\<forall>v<N. seen[c := t] ! v \<le> t"
  proof (intro allI impI)
    fix v assume v: "v < N"
    show "seen[c := t] ! v \<le> t"
    proof (cases "v = c")
      case True then show ?thesis using v len(2) by simp
    next
      case False then show ?thesis using old v by (simp add: less_imp_le)
    qed
  qed
  have R0: "rrel b ?s0" unfolding rrel_def prod.case option.case
  proof (intro conjI)
    show "\<exists>h. binv b (lab[c := 0], seen[c := t], h, [], b, None) \<and> mset h = image_mset hrec (recs (fst (snd ?q1)))"
      using B0 r1 by (intro exI[of _ "[(0, c)]"]) simp
  qed (use P(1) len mk0 in simp_all)
  have body: "rrel b (tval (rstep s)) \<and> rmeas (tval (rstep s)) < rmeas s \<and>
      int (ttime (rstep s)) + int 3 + Phi (tval (rstep s)) \<le> Phi s" if "rrel b s" "rlive s" for s
    using rstep_spec[OF that] by simp
  note W = twhile_rule[where P = "rrel b" and b = rlive and f = rstep and \<mu> = rmeas and c = 3
      and \<Phi> = Phi, OF R0 body]
  obtain labF seenF qF ptsF budF incF where sF:
    "tval (twhile 3 rlive rstep ?s0) = (labF, seenF, qF, ptsF, budF, incF)" by (metis prod.exhaust)
  have RF: "rrel b (labF, seenF, qF, ptsF, budF, incF)" and LF: "\<not> rlive (labF, seenF, qF, ptsF, budF, incF)"
    using W(1,2) sF by simp_all
  have invF: "rq_inv qF" and lenF: "length labF = N" "length seenF = N" and mkF: "\<forall>v<N. seenF ! v \<le> t"
    using RF by (simp_all add: rrel_def)
  note D = rdrain_spec[OF invF]
  obtain lD bkD hpD where qD: "tval (rdrain qF) = (lD, bkD, hpD)" by (metis prod.exhaust)
  have invD: "rq_inv (lD, bkD, hpD)" and eD: "recs bkD = {#}" using D(1,2) qD by simp_all
  note Z = rq_reset[OF invD eD]
  have rv: "res = (labF, seenF, (0, bkD, hpD), ptsF, incF)"
    unfolding res_def using sF qD q by (simp add: rsearch_def)
  have post: "ball_post b ptsF incF \<and> (\<forall>z. incF = Some z \<longrightarrow> b < layer_volume z)"
  proof (cases incF)
    case None
    obtain lF bkF hpF where qF: "qF = (lF, bkF, hpF)" by (cases qF)
    have "hpF = Leaf" using LF None qF by (simp add: rlive_def)
    then have "recs bkF = {#}" using empty_heap[of lF bkF hpF] invF qF by simp
    moreover obtain h where "binv b (labF, seenF, h, ptsF, budF, None)" "mset h = image_mset hrec (recs bkF)"
      using RF None qF by (auto simp: rrel_def)
    ultimately have "binv b (labF, seenF, [], ptsF, budF, None)" by simp
    then show ?thesis using bfinal None by blast
  next
    case (Some z)
    then show ?thesis using RF by (simp add: rrel_def)
  qed
  show "ball_post b (fst (snd (snd (snd res)))) (snd (snd (snd (snd res))))"
    "\<forall>z. snd (snd (snd (snd res))) = Some z \<longrightarrow> b < layer_volume z"
    "length (fst res) = N" "length (fst (snd res)) = N" "\<forall>v<N. fst (snd res) ! v \<le> t"
    "rq_inv (fst (snd (snd res)))" "recs (fst (snd (fst (snd (snd res))))) = {#}"
    "fst (fst (snd (snd res))) = 0"
    using post lenF mkF Z(1) eD by (simp_all add: rv)
  have tm: "ttime (rsearch b lab seen q) = 3 + ttime (rq_push (0, c) (l0, bk0, hp0))
      + ttime (twhile 3 rlive rstep ?s0) + ttime (rdrain qF)"
    using sF q by (simp add: rsearch_def)
  have Ps0: "Phi ?s0 = int CA + int CD * int b + pot ?q1" using r1 by (simp add: Phi_def)
  have PsF: "int CA * int (size (recs (fst (snd qF)))) + pot qF \<le> Phi (labF, seenF, qF, ptsF, budF, incF)"
    by (simp add: Phi_def)
  have loop: "int (ttime (twhile 3 rlive rstep ?s0)) + Phi (labF, seenF, qF, ptsF, budF, incF) \<le> Phi ?s0 + 3"
    using W(3) sF by simp
  have ca: "int CA = 25 + 5 * int hc" by (simp add: CA_def)
  have "int (ttime (rsearch b lab seen q)) \<le> 21 + 15 * int k + 2 * int hc + int CA + int CD * int b"
    using tm pc Ps0 PsF loop D(3) by simp
  then have "int (ttime (rsearch b lab seen q)) \<le> int (21 + 15 * k + 2 * hc + CA + CD * b)" by simp
  then show "ttime (rsearch b lab seen q) \<le> 21 + 15 * k + 2 * hc + CA + CD * b" by (simp only: of_nat_le_iff)
qed

end

end
