section \<open>The merge, step by step\<close>
theory Merge_RAM
  imports Tick "Mikan_Math.Merge_Closure_Work"
begin

instantiation mresult :: mag begin
fun mag_mresult :: "mresult \<Rightarrow> nat" where
  "mag_mresult (Return ys) = mag ys"
| "mag_mresult NegCycle = 0"
instance ..
end

text \<open>The merge of \<open>Merge_Model\<close> on the unit-cost machine. A round closes the labels with the
  bucket pass of \<open>Dial_Model\<close> and makes one sweep over the edges of the piece.

  \<^item> Every bucket is a stack. The model appends at the end of a list and pops its last
    element. Here a bucket is a list in reverse order, pushed and popped at its head, so each
    stack operation is one step. The pass is the model's pass on reversed buckets, step for
    step, and the model's potential \<open>dmeasure\<close> pays for it.
  \<^item> A copy's arcs go to the latest copy of the head whose colour is at most the copy's
    colour. The children are scanned in colour order; before a child's arcs are built, each
    of its copies becomes the latest copy of its vertex. So each arc costs one lookup.
  \<^item> The closure's labels are a minimum over all copies of each vertex, taken in one pass
    over the copies.

  Every pass is a loop of flat steps (\<open>Tick\<close>, \<open>Flat_Audit\<close>). Each loop is shown equal to
  the single step that charged the whole pass, or, where it stores more than the result
  (the bucket arrays of a round, the latest-copy array), its count and value are shown and
  \<open>Merge_Mag\<close> bounds what it stores.\<close>

subsection \<open>Small loops\<close>

text \<open>List equality, element by element.\<close>

definition leq_t :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool tick" where
  leq_t_flat: "leq_t xs ys = do {
     d \<leftarrow> texr 2 (\<lambda>u. xs ! u \<noteq> ys ! u) 0 (length ys);
     step 0 (length xs = length ys \<and> \<not> d) }"

lemma leq_t_eq [simp]: "leq_t xs ys = step (2 * length ys + 1) (xs = ys)"
  unfolding leq_t_flat texr_eq by (rule tick_eqI) (auto simp: list_eq_iff_nth_eq)

text \<open>The closure's minimum over the copies, \<open>cmin\<close> below, as a loop over the copies.\<close>

function tcmin :: "nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list tick" where
  "tcmin og ofs key i r = (if i < length og
     then do { r' \<leftarrow> step 4 (r[og ! i := min (r ! (og ! i)) (key ! i + ofs ! i)]); tcmin og ofs key (Suc i) r' }
     else step 1 r)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(og, ofs, key, i, r). length og - i)") auto

declare tcmin.simps [simp del]

lemma tcmin_fold:
  "tcmin og ofs key i r = tfoldl 4 (\<lambda>i r. r[og ! i := min (r ! (og ! i)) (key ! i + ofs ! i)]) [i..<length og] r"
proof (induction "length og - i" arbitrary: i r)
  case 0
  then have "\<not> i < length og" by simp
  then show ?case by (subst tcmin.simps) simp
next
  case (Suc k)
  then have i: "i < length og" by simp
  have IH: "tcmin og ofs key (Suc i) = tfoldl 4 (\<lambda>i r. r[og ! i := min (r ! (og ! i)) (key ! i + ofs ! i)]) [Suc i..<length og]"
    using Suc.hyps(1)[of "Suc i"] Suc.hyps(2) by fastforce
  show ?case using i by (subst tcmin.simps) (simp add: upt_conv_Cons IH)
qed

lemma mag_push: "mag (xs :: 'a::mag list list) \<le> mag (xs[b := v # xs ! b])"
proof (cases "b < length xs")
  case True
  have "mag x \<le> mag (xs[b := v # xs ! b])" if x: "x \<in> set xs" for x
  proof -
    obtain k where k: "k < length xs" "x = xs ! k" using x by (auto simp: in_set_conv_nth)
    show ?thesis
    proof (cases "k = b")
      case True
      have "mag x \<le> mag (v # xs ! b)" using k True by simp
      also have "\<dots> \<le> mag (xs[b := v # xs ! b])" using \<open>b < length xs\<close> by (intro mag_list_elem) (simp add: set_update_memI)
      finally show ?thesis .
    next
      case False
      have "x = xs[b := v # xs ! b] ! k" using k False by simp
      then show ?thesis using k by (simp add: mag_list_elem)
    qed
  qed
  then show ?thesis unfolding mag_list_le[of xs] by blast
qed simp

lemma mag_replicate_0 [simp]: "mag x = 0 \<Longrightarrow> mag (replicate k x) = 0"
  by (induction k) simp_all

subsection \<open>The bucket pass on stacks\<close>

lemma push_rev: "map rev (xs[b := v # xs ! b]) = (map rev xs)[b := (map rev xs) ! b @ [v]]"
  by (cases "b < length xs") (simp_all add: map_update)

context dial
begin

definition relax_st :: "int \<Rightarrow> nat \<times> int \<Rightarrow> int list \<times> nat list list \<Rightarrow> int list \<times> nat list list" where
  "relax_st lev = (\<lambda>(v, l) (key, bk). if lev + l < key ! v
     then (key[v := lev + l], bk[bucket_of (lev + l) := v # bk ! bucket_of (lev + l)]) else (key, bk))"

definition dstep_st :: "dial_state \<Rightarrow> dial_state" where
  "dstep_st = (\<lambda>(key, bk, i). if bk ! i = [] then (key, bk, Suc i) else
     (let u = hd (bk ! i); bk = bk[i := tl (bk ! i)]; lev = low + int i in
      if key ! u \<noteq> lev then (key, bk, i)
      else case fold (relax_st lev) (down ! u) (key, bk) of (key, bk) \<Rightarrow> (key, bk, i)))"

definition stk :: "dial_state \<Rightarrow> dial_state" where "stk = (\<lambda>(key, bk, i). (key, map rev bk, i))"

definition buckets0_st :: "nat list list" where
  "buckets0_st = fold (\<lambda>v bk. bk[bucket_of (key0 ! v) := v # bk ! bucket_of (key0 ! v)]) [0..<K] (replicate nb [])"

lemma relax_st_rev:
  "(case relax_st lev a (key, bk) of (k, b) \<Rightarrow> (k, map rev b)) = relax_arc lev a (key, map rev bk)"
  by (cases a) (simp add: relax_st_def relax_arc_def push_rev)

lemma fold_relax_st:
  "(case fold (relax_st lev) as (key, bk) of (k, b) \<Rightarrow> (k, map rev b)) = fold (relax_arc lev) as (key, map rev bk)"
proof (induction as arbitrary: key bk)
  case Nil then show ?case by simp
next
  case (Cons a as)
  obtain k1 b1 where e: "relax_st lev a (key, bk) = (k1, b1)" by (cases "relax_st lev a (key, bk)")
  have r: "relax_arc lev a (key, map rev bk) = (k1, map rev b1)" using relax_st_rev[of lev a key bk] e by simp
  show ?case using Cons.IH[of k1 b1] by (simp add: e r)
qed

lemma fold_relax_st_len: "length (snd (fold (relax_st lev) as s)) = length (snd s)"
proof (induction as arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons a as)
  have "length (snd (relax_st lev a s)) = length (snd s)"
    by (cases a; cases s) (simp add: relax_st_def)
  then show ?case using Cons.IH[of "relax_st lev a s"] by simp
qed

lemma dstep_st_len: "length (fst (snd (dstep_st s))) = length (fst (snd s))"
proof -
  obtain key bk i where s: "s = (key, bk, i)" by (cases s)
  have f: "length (snd (fold (relax_st (low + int i)) (down ! hd (bk ! i)) (key, bk[i := tl (bk ! i)]))) = length bk"
    using fold_relax_st_len[of "low + int i" "down ! hd (bk ! i)" "(key, bk[i := tl (bk ! i)])"] by simp
  show ?thesis unfolding s dstep_st_def using f by (auto simp: Let_def split: prod.split)
qed

lemma dstep_st_rev:
  assumes i: "i < length bk"
  shows "stk (dstep_st (key, bk, i)) = dstep (key, map rev bk, i)"
proof (cases "bk ! i = []")
  case True
  then show ?thesis using i by (simp add: dstep_st_def dstep_def stk_def)
next
  case False
  have ne: "rev (bk ! i) \<noteq> []" using False by simp
  have u: "last (rev (bk ! i)) = hd (bk ! i)" using False by (simp add: last_rev)
  have b1: "map rev (bk[i := tl (bk ! i)]) = (map rev bk)[i := rev (tl (bk ! i))]"
    by (simp add: map_update)
  obtain k1 c1 where fe: "fold (relax_st (low + int i)) (down ! hd (bk ! i)) (key, bk[i := tl (bk ! i)]) = (k1, c1)"
    by (cases "fold (relax_st (low + int i)) (down ! hd (bk ! i)) (key, bk[i := tl (bk ! i)])")
  have fa: "fold (relax_arc (low + int i)) (down ! hd (bk ! i)) (key, (map rev bk)[i := rev (tl (bk ! i))]) = (k1, map rev c1)"
    using fold_relax_st[of "low + int i" "down ! hd (bk ! i)" key "bk[i := tl (bk ! i)]"] fe b1 by simp
  show ?thesis using i False ne
    by (simp add: dstep_st_def dstep_def stk_def Let_def u butlast_rev b1 fe fa)
qed

lemma buckets0_st_rev: "map rev buckets0_st = buckets0"
proof -
  have g: "map rev (fold (\<lambda>v bk. bk[bucket_of (key0 ! v) := v # bk ! bucket_of (key0 ! v)]) xs b) = fold push0 xs (map rev b)"
    for xs b
  proof (induction xs arbitrary: b)
    case Nil then show ?case by simp
  next
    case (Cons v xs)
    show ?case using Cons.IH by (simp add: push_rev push0_def)
  qed
  show ?thesis unfolding buckets0_st_def buckets0_alt g by simp
qed

text \<open>The initial buckets, one push per copy.\<close>

function bk_init :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list list tick" where
  "bk_init v bk = (if v < K
     then do { bk' \<leftarrow> step 3 (bk[bucket_of (key0 ! v) := v # bk ! bucket_of (key0 ! v)]); bk_init (Suc v) bk' }
     else tret bk)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(v, bk). K - v)") auto

declare bk_init.simps [simp del]

lemma bk_init_eq:
  "bk_init v bk = step (3 * (K - v)) (fold (\<lambda>v bk. bk[bucket_of (key0 ! v) := v # bk ! bucket_of (key0 ! v)]) [v..<K] bk)"
proof (induction "K - v" arbitrary: v bk)
  case 0
  then have "\<not> v < K" by simp
  then show ?case by (subst bk_init.simps) (rule tick_eqI; simp)
next
  case (Suc k)
  let ?f = "\<lambda>v bk. bk[bucket_of (key0 ! v) := v # bk ! bucket_of (key0 ! v)]"
  have v: "v < K" "K - Suc v = k" using Suc.hyps(2) by simp_all
  have IH: "bk_init (Suc v) b = step (3 * k) (fold ?f [Suc v..<K] b)" for b
    using Suc.hyps(1)[of "Suc v" b] v(2) by simp
  have mono: "mag b \<le> mag (fold ?f xs b)" for xs b
  proof (induction xs arbitrary: b)
    case (Cons x xs) then show ?case using mag_push[of b "bucket_of (key0 ! x)" x] order_trans by fastforce
  qed simp
  show ?case using v
    by (subst bk_init.simps) (rule tick_eqI; simp add: IH upt_conv_Cons max_absorb2 mono)
qed

text \<open>One round of the pass: pop the top of the current bucket, skip it if its key moved on,
  else relax its arcs. Its count is \<open>8 * step_work\<close> of the model's state.\<close>

definition dbody :: "dial_state \<Rightarrow> dial_state tick" where
  "dbody s = (case s of (key, bk, i) \<Rightarrow> if bk ! i = [] then step 8 (key, bk, Suc i) else do {
     u \<leftarrow> step 1 (hd (bk ! i));
     bk1 \<leftarrow> step 1 (bk[i := tl (bk ! i)]);
     if key ! u \<noteq> low + int i then step 6 (key, bk1, i) else do {
       kb \<leftarrow> tfoldl 8 (relax_st (low + int i)) (down ! u) (key, bk1);
       step 5 (fst kb, snd kb, i) } })"

lemma dbody_val: "tval (dbody s) = dstep_st s"
  by (cases s) (simp add: dbody_def dstep_st_def Let_def tfoldl_parts split: prod.split)

lemma dbody_time: "i < length bk \<Longrightarrow> ttime (dbody (key, bk, i)) = 8 * step_work (stk (key, bk, i))"
  by (simp add: dbody_def step_work_def stk_def tfoldl_parts last_rev Let_def)

text \<open>The pass. Its first two steps are the old single step for the initial buckets.\<close>

definition dial_ram :: "dial_state tick" where
  dial_ram_flat: "dial_ram = do {
     b0 \<leftarrow> step (nb + 1) (replicate nb []);
     b1 \<leftarrow> bk_init 0 b0;
     twhile 1 (\<lambda>(key, bk, i). i < nb) dbody (key0, b1, 0) }"

lemma dial_ram_def:
  "dial_ram = do { b0 \<leftarrow> step (nb + 3 * K + 1) buckets0_st; twhile 1 (\<lambda>(key, bk, i). i < nb) dbody (key0, b0, 0) }"
  by (rule tick_eqI) (simp_all add: dial_ram_flat bk_init_eq buckets0_st_def)

theorem dial_ram_spec:
  "drun = Some (stk (tval dial_ram))"
  "ttime dial_ram \<le> 10 * nb + 12 * K + 18 * sum_list (map length down) + 2"
proof -
  let ?b = "\<lambda>s::dial_state. case s of (key, bk, i) \<Rightarrow> i < nb"
  let ?s0 = "(key0, buckets0_st, 0) :: dial_state"
  have s0: "stk ?s0 = (key0, buckets0, 0)" by (simp add: stk_def buckets0_st_rev)
  have "length (map rev buckets0_st) = nb" unfolding buckets0_st_rev using dinit by (simp add: dinv_def)
  then have lb0: "length buckets0_st = nb" by simp
  have comm: "map_option stk (while_option ?b dstep_st ?s0) = while_option ?b dstep (stk ?s0)"
  proof (rule while_option_commute_invariant[where P = "\<lambda>s. length (fst (snd s)) = nb"])
    show "length (fst (snd (dstep_st s))) = nb" if "length (fst (snd s)) = nb" for s using that dstep_st_len by simp
    show "?b s = ?b (stk s)" for s by (cases s) (simp add: stk_def)
    show "stk (dstep_st s) = dstep (stk s)" if "length (fst (snd s)) = nb" "?b s" for s
      using that dstep_st_rev by (cases s) (simp add: stk_def)
    show "length (fst (snd ?s0)) = nb" using lb0 by simp
  qed
  obtain key bk j where dr: "drun = Some (key, bk, j)" using drun_result by blast
  have w: "while_option ?b dstep (stk ?s0) = drun" unfolding s0 drun_def ..
  have mo: "map_option stk (while_option ?b dstep_st ?s0) = Some (key, bk, j)" using comm w dr by simp
  obtain s' where s': "while_option ?b dstep_st ?s0 = Some s'" "stk s' = (key, bk, j)"
  proof (cases "while_option ?b dstep_st ?s0")
    case None then show thesis using mo by simp
  next
    case (Some z) then show thesis using mo that by simp
  qed
  have body: "(\<lambda>s. tval (dbody s)) = dstep_st" by (simp add: dbody_val)
  have tw: "tval (twhile 1 ?b dbody ?s0) = s'"
    by (rule twhile_val) (simp only: body s'(1))
  show "drun = Some (stk (tval dial_ram))" using tw s'(2) dr by (simp add: dial_ram_def)
  have bodyok: "dinv (stk (tval (dbody s))) \<and> dmeasure (stk (tval (dbody s))) < dmeasure (stk s) \<and>
      int (ttime (dbody s)) + int 1 + int (9 * dmeasure (stk (tval (dbody s)))) \<le> int (9 * dmeasure (stk s))"
    if I: "dinv (stk s)" and g: "?b s" for s
  proof -
    obtain k b i where e: "s = (k, b, i)" by (cases s)
    have i: "i < nb" using g e by simp
    have st: "stk s = (k, map rev b, i)" using e by (simp add: stk_def)
    have I': "dinv (k, map rev b, i)" using I st by simp
    have lb: "i < length b" using I' i by (simp add: dinv_def)
    have ds: "stk (tval (dbody s)) = dstep (k, map rev b, i)" using dstep_st_rev[OF lb] e by (simp add: dbody_val)
    have tt: "ttime (dbody s) = 8 * step_work (k, map rev b, i)" using dbody_time[OF lb] e by (simp add: stk_def)
    note W = dstep_work[OF I' i]
    have sw: "1 \<le> step_work (k, map rev b, i)" by (simp add: step_work_def)
    have a1: "dinv (stk (tval (dbody s)))" "dmeasure (stk (tval (dbody s))) < dmeasure (stk s)"
      unfolding ds st using dstep_inv[OF I' i] dstep_measure[OF I' i] by simp_all
    have a2: "8 * step_work (k, map rev b, i) + 1 + 9 * dmeasure (stk (tval (dbody s))) \<le> 9 * dmeasure (stk s)"
      unfolding ds st using W sw by linarith
    show ?thesis using a1 a2 tt by simp
  qed
  have R: "int (ttime (twhile 1 ?b dbody ?s0)) + int (9 * dmeasure (stk (tval (twhile 1 ?b dbody ?s0))))
      \<le> int (9 * dmeasure (stk ?s0)) + int 1"
  proof (rule twhile_rule(3)[where P = "\<lambda>s. dinv (stk s)" and \<mu> = "\<lambda>s. dmeasure (stk s)"
      and \<Phi> = "\<lambda>s. int (9 * dmeasure (stk s))"])
    show "dinv (stk ?s0)" using s0 dinit by simp
    fix s assume "dinv (stk s)" "?b s"
    then show "dinv (stk (tval (dbody s))) \<and> dmeasure (stk (tval (dbody s))) < dmeasure (stk s) \<and>
      int (ttime (dbody s)) + int 1 + int (9 * dmeasure (stk (tval (dbody s)))) \<le> int (9 * dmeasure (stk s))"
      by (rule bodyok)
  qed
  have iw: "dmeasure (stk ?s0) \<le> nb + K + 2 * sum_list (map length down)" using initial_work s0 by simp
  have "ttime dial_ram = nb + 3 * K + 1 + ttime (twhile 1 ?b dbody ?s0)"
    by (simp add: dial_ram_def)
  then show "ttime dial_ram \<le> 10 * nb + 12 * K + 18 * sum_list (map length down) + 2" using R iw by linarith
qed

end

subsection \<open>The copies of the children\<close>

lemma edge_lt:
  assumes "sorted st" "length st = Suc N" "x < N" "e \<in> set (out_edges st x)"
  shows "e < st ! N"
proof -
  have "e < st ! Suc x" using assms(4) by (simp add: out_edges_def)
  moreover have "st ! Suc x \<le> st ! N" using assms(1,2,3) by (simp add: sorted_nth_mono)
  ultimately show ?thesis by simp
qed

context merge_graph
begin

text \<open>One pass over the children gives the vertex, the colour and the offset of every copy.
  The pass keeps the number of copies so far, from which the shift of a child follows.\<close>

fun cpass :: "nat \<Rightarrow> nat \<Rightarrow> (nat list \<times> int list) list \<Rightarrow> nat list \<times> nat list \<times> int list" where
  "cpass j b [] = ([], [], [])"
| "cpass j b (c # cs) = (let r = cpass (Suc j) (b + length (fst c)) cs;
     sh = 2 * int (b + length (fst c)) + 2 * int (Suc j) in
     (map ((!) index) (fst c) @ fst r, replicate (length (fst c)) j @ fst (snd r),
      map (\<lambda>y. sh + y) (snd c) @ snd (snd r)))"

lemma shift_base: "shift j = 2 * int (base (Suc j)) + 2 * int (Suc j)"
proof -
  have "(\<Sum>j'\<leftarrow>[0..<k]. 2 * int (length (cvs j')) + 2) = 2 * int (base k) + 2 * int k" for k
    by (induction k) (simp_all add: base_def)
  then show ?thesis by (simp add: shift_def base_Suc)
qed

lemma len_children: "length children = m" by (simp add: m_def)

lemma cpass_drop:
  "j \<le> m \<Longrightarrow> cpass j (base j) (drop j children) =
    (concat (map (\<lambda>j'. map ((!) index) (cvs j')) [j..<m]), concat (map (\<lambda>j'. replicate (length (cvs j')) j') [j..<m]),
     concat (map (\<lambda>j'. map (\<lambda>y. shift j' + y) (cys j')) [j..<m]))"
proof (induction "m - j" arbitrary: j)
  case 0
  then have "j = m" by simp
  then show ?case by (simp add: len_children)
next
  case (Suc k)
  have j: "j < m" using Suc.hyps(2) by simp
  have d: "drop j children = children ! j # drop (Suc j) children"
    using j by (simp add: Cons_nth_drop_Suc len_children)
  have u: "[j..<m] = j # [Suc j..<m]" using j by (simp add: upt_conv_Cons)
  note IH = Suc.hyps(1)[of "Suc j"]
  have IH': "cpass (Suc j) (base (Suc j)) (drop (Suc j) children) =
    (concat (map (\<lambda>j'. map ((!) index) (cvs j')) [Suc j..<m]), concat (map (\<lambda>j'. replicate (length (cvs j')) j') [Suc j..<m]),
     concat (map (\<lambda>j'. map (\<lambda>y. shift j' + y) (cys j')) [Suc j..<m]))"
    using IH Suc.hyps(2) j by simp
  have c: "fst (children ! j) = cvs j" "snd (children ! j) = cys j" by (simp_all add: cvs_def cys_def)
  show ?case unfolding d u using IH' by (simp add: Let_def c base_Suc[symmetric] shift_base)
qed

lemma cpass_all: "cpass 0 0 children = (orig, col, off)"
  using cpass_drop[of 0] by (simp add: orig_def col_def off_def base_def)

text \<open>The pass as a loop over the copies. \<open>b\<close> counts the copies so far and \<open>k\<close> the copies of
  the current child, so \<open>b - k\<close> is the child's first copy.\<close>

function tcp :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list \<times> int list) list \<Rightarrow> (nat list \<times> nat list \<times> int list) tick" where
  "tcp j k b [] = step 1 ([], [], [])"
| "tcp j k b (c # cs) = (if k < length (fst c) then do {
       r \<leftarrow> tcp j (Suc k) (Suc b) (c # cs);
       step 8 (index ! (fst c ! k) # fst r, j # fst (snd r),
         (2 * int (b - k + length (fst c)) + 2 * int (Suc j) + snd c ! k) # snd (snd r)) }
     else do { _ \<leftarrow> step 4 (); tcp (Suc j) 0 b cs })"
  by pat_completeness auto
termination by (relation "measures [\<lambda>(j, k, b, cs). length cs, \<lambda>(j, k, b, cs). case cs of [] \<Rightarrow> 0 | c # _ \<Rightarrow> length (fst c) - k]") auto

declare tcp.simps [simp del]

lemma mag_cons3: "mag r \<le> mag (x # fst r, y # fst (snd r), z # snd (snd r))"
  by (cases r) auto

lemma tcp_mag: "tmag (tcp j k b cs) = mag (tval (tcp j k b cs))"
proof (induction j k b cs rule: tcp.induct)
  case (1 j k b) then show ?case by (simp add: tcp.simps)
next
  case (2 j k b c cs)
  show ?case
  proof (cases "k < length (fst c)")
    case True
    let ?R = "tcp j (Suc k) (Suc b) (c # cs)"
    have t: "tmag ?R \<le> mag (index ! (fst c ! k) # fst (tval ?R), j # fst (snd (tval ?R)),
        (2 * int (b - k + length (fst c)) + 2 * int (Suc j) + snd c ! k) # snd (snd (tval ?R)))"
      unfolding 2(1)[OF True] by (rule mag_cons3)
    show ?thesis using True unfolding tcp.simps(2)[of j k b c cs]
      by (simp only: if_True tmag_simps tick_simps) (rule max_absorb2[OF t])
  next
    case False
    then show ?thesis using 2(2)[OF False] unfolding tcp.simps(2)[of j k b c cs] by simp
  qed
qed

lemma tcp_child:
  assumes len: "length (snd c) = length (fst c)"
  shows "k + d = length (fst c) \<Longrightarrow>
    tval (tcp j k (b + k) (c # cs)) =
      (map ((!) index) (drop k (fst c)) @ fst (tval (tcp (Suc j) 0 (b + length (fst c)) cs)),
       replicate d j @ fst (snd (tval (tcp (Suc j) 0 (b + length (fst c)) cs))),
       map (\<lambda>y. 2 * int (b + length (fst c)) + 2 * int (Suc j) + y) (drop k (snd c))
         @ snd (snd (tval (tcp (Suc j) 0 (b + length (fst c)) cs)))) \<and>
    ttime (tcp j k (b + k) (c # cs)) = 8 * d + 4 + ttime (tcp (Suc j) 0 (b + length (fst c)) cs)"
proof (induction d arbitrary: k)
  case 0
  then have k: "k = length (fst c)" by simp
  then show ?case using len unfolding tcp.simps(2)[of j k "b + k" c cs] by simp
next
  case (Suc d)
  have kl: "k < length (fst c)" using Suc.prems by simp
  have IH: "tval (tcp j (Suc k) (b + Suc k) (c # cs)) =
      (map ((!) index) (drop (Suc k) (fst c)) @ fst (tval (tcp (Suc j) 0 (b + length (fst c)) cs)),
       replicate d j @ fst (snd (tval (tcp (Suc j) 0 (b + length (fst c)) cs))),
       map (\<lambda>y. 2 * int (b + length (fst c)) + 2 * int (Suc j) + y) (drop (Suc k) (snd c))
         @ snd (snd (tval (tcp (Suc j) 0 (b + length (fst c)) cs)))) \<and>
    ttime (tcp j (Suc k) (b + Suc k) (c # cs)) = 8 * d + 4 + ttime (tcp (Suc j) 0 (b + length (fst c)) cs)"
    using Suc.IH[of "Suc k"] Suc.prems by simp
  have d1: "drop k (fst c) = fst c ! k # drop (Suc k) (fst c)" using kl by (rule Cons_nth_drop_Suc[symmetric])
  have d2: "drop k (snd c) = snd c ! k # drop (Suc k) (snd c)" using kl len by (simp add: Cons_nth_drop_Suc)
  show ?case unfolding tcp.simps(2)[of j k "b + k" c cs] using kl IH by (simp add: d1 d2)
qed

lemma tcp_run: "\<forall>c \<in> set cs. length (snd c) = length (fst c) \<Longrightarrow>
    tval (tcp j 0 b cs) = cpass j b cs \<and> ttime (tcp j 0 b cs) = 8 * sum_list (map (length \<circ> fst) cs) + 4 * length cs + 1"
proof (induction cs arbitrary: j b)
  case Nil then show ?case by (simp add: tcp.simps)
next
  case (Cons c cs)
  have l: "length (snd c) = length (fst c)" using Cons.prems by simp
  note C = tcp_child[OF l, of 0 "length (fst c)" j b cs]
  note IH = Cons.IH[of "Suc j" "b + length (fst c)"]
  show ?case using C IH Cons.prems by (simp add: Let_def)
qed

lemma K_sum: "K = sum_list (map (length \<circ> fst) children)"
proof -
  have "K = (\<Sum>j\<leftarrow>[0..<m]. length (cvs j))" using len_orig by (simp add: base_def)
  also have "map (\<lambda>j. length (cvs j)) [0..<m] = map (length \<circ> fst) children"
    by (rule nth_equalityI) (simp_all add: cvs_def m_def)
  finally show ?thesis by simp
qed

lemma tcp_all: "tcp 0 0 0 children = step (8 * K + 4 * m + 1) (cpass 0 0 children)"
proof -
  have l: "\<forall>c \<in> set children. length (snd c) = length (fst c)"
  proof
    fix c assume "c \<in> set children"
    then obtain j where "j < m" "c = children ! j" by (auto simp: in_set_conv_nth m_def)
    then show "length (snd c) = length (fst c)" using ch[of j] by (simp add: cvs_def cys_def)
  qed
  show ?thesis using tcp_run[OF l, of 0 0] tcp_mag[of 0 0 0 children]
    by (intro tick_eqI) (simp_all add: K_sum m_def)
qed


text \<open>The edges of the piece leaving a vertex, read with a membership array.\<close>

definition redges :: "bool list \<Rightarrow> nat \<Rightarrow> nat list" where
  "redges mb u = filter (\<lambda>e. mb ! (to ! e)) (out_edges st (vs ! u))"

definition marks :: "bool list \<Rightarrow> bool" where "marks mb \<longleftrightarrow> length mb = N \<and> (\<forall>w<N. mb ! w \<longleftrightarrow> w \<in> set vs)"

lemma redges_eq:
  assumes mb: "marks mb" and u: "u < n"
  shows "redges mb u = region_edges u"
  unfolding redges_def region_edges_def member_def
proof (rule filter_cong[OF refl])
  fix e assume e: "e \<in> set (out_edges st (vs ! u))"
  have "vs ! u \<in> set vs" using u by (simp add: n_def)
  then have x: "vs ! u < N" using vsN by blast
  have "e < length to" using edge_lt[OF csr(2,1) x e] csr(3) by simp
  then have "to ! e < N" using heads by blast
  then show "mb ! (to ! e) = (to ! e \<in> set vs)" using mb by (simp add: marks_def)
qed

text \<open>The latest copy of every vertex among the copies registered so far.\<close>

definition reg :: "nat list \<Rightarrow> nat \<Rightarrow> nat option list \<Rightarrow> nat option list" where
  "reg og i lt = lt[og ! i := Some i]"

definition latest :: "nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "latest k v = (let hs = filter (\<lambda>i. orig ! i = v) [0..<k] in if hs = [] then None else Some (last hs))"

lemma reg_fold: "k \<le> K \<Longrightarrow> length (fold (reg orig) [0..<k] (replicate n None)) = n \<and>
    (\<forall>v<n. fold (reg orig) [0..<k] (replicate n None) ! v = latest k v)"
proof (induction k)
  case 0 then show ?case by (simp add: latest_def)
next
  case (Suc k)
  have kK: "k < K" using Suc.prems by simp
  have on: "orig ! k < n" using copy_vertex[OF kK] by simp
  note IH = Suc.IH[OF less_imp_le[OF kK]]
  have f: "fold (reg orig) [0..<Suc k] (replicate n None) = (fold (reg orig) [0..<k] (replicate n None))[orig ! k := Some k]"
    by (simp add: reg_def)
  have l: "latest (Suc k) v = (if orig ! k = v then Some k else latest k v)" for v
    by (simp add: latest_def Let_def)
  show ?case unfolding f using IH on by (auto simp: l nth_list_update)
qed

lemma col_le: "i < K \<Longrightarrow> c < m \<Longrightarrow> (col ! i \<le> c) = (i < base (Suc c))"
proof -
  assume i: "i < K" and c: "c < m"
  obtain j a where p: "j < m" "a < length (cvs j)" "i = base j + a" "col ! i = j" using copy_pos[OF i] by metis
  show ?thesis
  proof
    assume "col ! i \<le> c"
    then have "j \<le> c" using p(4) by simp
    then have "base (Suc j) \<le> base (Suc c)"
    proof (cases "j = c")
      case False
      then have "j < c" using \<open>j \<le> c\<close> by simp
      then have "base j + length (cvs j) \<le> base (Suc c)" using base_le[of j "Suc c"] by simp
      then show ?thesis by (simp add: base_Suc)
    qed simp
    then show "i < base (Suc c)" using p(2,3) base_Suc[of j] by simp
  next
    assume ib: "i < base (Suc c)"
    show "col ! i \<le> c"
    proof (rule ccontr)
      assume "\<not> col ! i \<le> c"
      then have "c < j" using p(4) by simp
      then have "base c + length (cvs c) \<le> base j" by (rule base_le)
      then show False using ib p(3) base_Suc[of c] by simp
    qed
  qed
qed

lemma base_K: "base m = K" using len_orig by simp

lemma base_mono: "j \<le> j' \<Longrightarrow> base j \<le> base j'"
  by (induction j') (auto simp: base_Suc le_Suc_eq)

lemma target_latest:
  assumes c: "c < m"
  shows "target v c = latest (base (Suc c)) v"
proof -
  have Kc: "base (Suc c) \<le> K" using base_mono[of "Suc c" m] c base_K by simp
  have sp: "[0..<K] = [0..<base (Suc c)] @ [base (Suc c)..<K]"
    using upt_add_eq_append[of 0 "base (Suc c)" "K - base (Suc c)"] Kc by simp
  have f1: "filter (\<lambda>i. orig ! i = v \<and> col ! i \<le> c) [0..<base (Suc c)] = filter (\<lambda>i. orig ! i = v) [0..<base (Suc c)]"
    by (rule filter_cong[OF refl]) (use col_le c Kc in auto)
  have f2: "filter (\<lambda>i. orig ! i = v \<and> col ! i \<le> c) [base (Suc c)..<K] = []"
    using col_le c by (auto simp: filter_empty_conv)
  have hs: "filter (\<lambda>(c', i). c' \<le> c) (copies v) = map (\<lambda>i. (col ! i, i)) (filter (\<lambda>i. orig ! i = v \<and> col ! i \<le> c) [0..<K])"
    by (simp add: copies_def filter_map comp_def conj_commute)
  show ?thesis unfolding target_def latest_def hs sp filter_append f1 f2
    by (simp add: Let_def last_map)
qed

definition arcs_lt :: "nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat option list \<Rightarrow> nat \<Rightarrow> (nat \<times> int) list" where
  "arcs_lt og ofs mb lt i = concat (map (\<lambda>e. case lt ! (index ! (to ! e)) of None \<Rightarrow> []
       | Some t \<Rightarrow> [(t, cst ! (eid ! e) + ofs ! i - ofs ! t)]) (redges mb (og ! i)))"

lemma arcs_lt_eq:
  assumes mb: "marks mb" and j: "j < m" and i: "base j \<le> i" "i < base (Suc j)"
  shows "arcs_lt orig off mb (fold (reg orig) [0..<base (Suc j)] (replicate n None)) i = arcs_of i"
proof -
  have iK: "i < K" using i(2) base_mono[of "Suc j" m] j base_K by simp
  have ci: "col ! i = j"
  proof -
    have "col ! i \<le> j" using col_le[OF iK j] i(2) by simp
    moreover have "\<not> col ! i \<le> j - 1" if "0 < j"
    proof -
      have "j - 1 < m" using j by simp
      moreover have "\<not> i < base (Suc (j - 1))" using i(1) that by simp
      ultimately show ?thesis using col_le[OF iK] by blast
    qed
    ultimately show ?thesis by (cases j) auto
  qed
  have on: "orig ! i < n" using copy_vertex[OF iK] by simp
  have Kc: "base (Suc j) \<le> K" using base_mono[of "Suc j" m] j base_K by simp
  note R = reg_fold[OF Kc]
  show ?thesis unfolding arcs_lt_def arcs_of_def redges_eq[OF mb on] ci
  proof (rule arg_cong[of _ _ concat], rule map_cong[OF refl])
    fix e assume e: "e \<in> set (region_edges (orig ! i))"
    have "to ! e \<in> set vs" using region_edge[OF on e] by simp
    then have w: "index ! (to ! e) < n" using vs_index by blast
    have "fold (reg orig) [0..<base (Suc j)] (replicate n None) ! (index ! (to ! e)) = target (index ! (to ! e)) j"
      using R w target_latest[OF j] by simp
    then show "(case fold (reg orig) [0..<base (Suc j)] (replicate n None) ! (index ! (to ! e)) of None \<Rightarrow> []
        | Some t \<Rightarrow> [(t, cst ! (eid ! e) + off ! i - off ! t)]) =
      (case target (index ! (to ! e)) j of None \<Rightarrow> [] | Some t \<Rightarrow> [(t, cst ! (eid ! e) + off ! i - off ! t)])" by simp
  qed
qed

definition dblk :: "nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow>
    nat option list \<times> (nat \<times> int) list list \<times> nat \<Rightarrow> nat option list \<times> (nat \<times> int) list list \<times> nat" where
  "dblk og ofs mb cv s = (case s of (lt, acc, b) \<Rightarrow> let e = b + length cv; lt' = fold (reg og) [b..<e] lt in
     (lt', rev (map (arcs_lt og ofs mb lt') [b..<e]) @ acc, e))"

definition down_lt :: "nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> (nat \<times> int) list list" where
  "down_lt og ofs mb = rev (fst (snd (fold (dblk og ofs mb) (map fst children) (replicate n None, [], 0))))"

lemma dblk_fold:
  assumes mb: "marks mb"
  shows "j \<le> m \<Longrightarrow> fold (dblk orig off mb) (take j (map fst children)) (replicate n None, [], 0) =
    (fold (reg orig) [0..<base j] (replicate n None), rev (map arcs_of [0..<base j]), base j)"
proof (induction j)
  case 0 then show ?case by (simp add: base_def)
next
  case (Suc j)
  have j: "j < m" using Suc.prems by simp
  have t: "take (Suc j) (map fst children) = take j (map fst children) @ [cvs j]"
    using j by (simp add: take_Suc_conv_app_nth len_children cvs_def)
  have le: "base j \<le> base (Suc j)" by (simp add: base_Suc)
  have up: "[0..<base (Suc j)] = [0..<base j] @ [base j..<base (Suc j)]"
    using upt_add_eq_append[of 0 "base j" "base (Suc j) - base j"] le by simp
  have lt: "fold (reg orig) [base j..<base (Suc j)] (fold (reg orig) [0..<base j] (replicate n None)) =
      fold (reg orig) [0..<base (Suc j)] (replicate n None)" unfolding up by simp
  have ar: "map (arcs_lt orig off mb (fold (reg orig) [0..<base (Suc j)] (replicate n None))) [base j..<base (Suc j)] =
      map arcs_of [base j..<base (Suc j)]"
    by (rule map_cong[OF refl]) (use arcs_lt_eq[OF mb j] in auto)
  have e: "base j + length (cvs j) = base (Suc j)" by (simp add: base_Suc)
  have acc: "rev (map arcs_of [base j..<base (Suc j)]) @ rev (map arcs_of [0..<base j]) = rev (map arcs_of [0..<base (Suc j)])"
    unfolding up by simp
  have st: "dblk orig off mb (cvs j) (fold (reg orig) [0..<base j] (replicate n None), rev (map arcs_of [0..<base j]), base j) =
      (fold (reg orig) [0..<base (Suc j)] (replicate n None), rev (map arcs_of [0..<base (Suc j)]), base (Suc j))"
    unfolding dblk_def Let_def prod.case e lt ar acc ..
  show ?case by (simp only: t fold_append comp_apply fold.simps id_apply Suc.IH[OF less_imp_le[OF j]] st)
qed

lemma down_lt_eq: "marks mb \<Longrightarrow> down_lt orig off mb = down"
  using dblk_fold[of mb m] by (simp add: down_lt_def len_children base_K down_def)

text \<open>The same pass as loops: \<open>dreg\<close> registers the copies of a child, \<open>darcs\<close> builds the
  arcs of one copy edge by edge, \<open>dcop\<close> those of the copies of a child, \<open>dkids\<close> runs over
  the children and \<open>tdown\<close> reverses the result. Besides the arcs it stores the latest-copy
  array and the copy counts, all at most \<open>K\<close>.\<close>

function dreg :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option list \<Rightarrow> nat option list tick" where
  "dreg og i e lt = (if i < e then do { lt' \<leftarrow> step 2 (lt[og ! i := Some i]); dreg og (Suc i) e lt' } else tret lt)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(og, i, e, lt). e - i)") auto

declare dreg.simps [simp del]

lemma dreg_run: "tval (dreg og i e lt) = fold (reg og) [i..<e] lt \<and> ttime (dreg og i e lt) = 2 * (e - i)"
proof (induction og i e lt rule: dreg.induct)
  case (1 og i e lt)
  show ?case
  proof (cases "i < e")
    case True
    then show ?thesis using 1[OF True] unfolding dreg.simps[of og i e lt] by (simp add: upt_conv_Cons reg_def)
  next
    case False then show ?thesis unfolding dreg.simps[of og i e lt] by simp
  qed
qed

lemma dreg_mag: "mag lt \<le> M \<Longrightarrow> e \<le> M \<Longrightarrow> tmag (dreg og i e lt) \<le> M \<and> mag (tval (dreg og i e lt)) \<le> M"
proof (induction og i e lt rule: dreg.induct)
  case (1 og i e lt)
  show ?case
  proof (cases "i < e")
    case True
    have m: "mag (lt[og ! i := Some i]) \<le> M" using 1(2,3) True by (intro mag_update_le) simp_all
    show ?thesis using 1(1)[OF True m 1(3)] m True unfolding dreg.simps[of og i e lt] by simp
  next
    case False then show ?thesis using 1(2) unfolding dreg.simps[of og i e lt] by simp
  qed
qed

function darcs :: "nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat option list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int) list tick" where
  "darcs og ofs mb lt i e = (if e < st ! Suc (vs ! (og ! i)) then do {
      r \<leftarrow> darcs og ofs mb lt i (Suc e);
      step 8 (if mb ! (to ! e) then (case lt ! (index ! (to ! e)) of None \<Rightarrow> r
        | Some t \<Rightarrow> (t, cst ! (eid ! e) + ofs ! i - ofs ! t) # r) else r) }
    else step 1 [])"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(og, ofs, mb, lt, i, e). st ! Suc (vs ! (og ! i)) - e)") auto

declare darcs.simps [simp del]

definition arcs_from :: "nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat option list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int) list" where
  "arcs_from og ofs mb lt i e = concat (map (\<lambda>e. case lt ! (index ! (to ! e)) of None \<Rightarrow> []
     | Some t \<Rightarrow> [(t, cst ! (eid ! e) + ofs ! i - ofs ! t)]) (filter (\<lambda>e. mb ! (to ! e)) [e..<st ! Suc (vs ! (og ! i))]))"

lemma darcs_eq: "darcs og ofs mb lt i e = step (8 * (st ! Suc (vs ! (og ! i)) - e) + 1) (arcs_from og ofs mb lt i e)"
proof (induction og ofs mb lt i e rule: darcs.induct)
  case (1 og ofs mb lt i e)
  show ?case
  proof (cases "e < st ! Suc (vs ! (og ! i))")
    case True
    let ?r = "arcs_from og ofs mb lt i (Suc e)"
    have v: "arcs_from og ofs mb lt i e = (if mb ! (to ! e) then (case lt ! (index ! (to ! e)) of None \<Rightarrow> ?r
        | Some t \<Rightarrow> (t, cst ! (eid ! e) + ofs ! i - ofs ! t) # ?r) else ?r)"
      using True by (simp add: arcs_from_def upt_conv_Cons split: option.split)
    have m: "mag ?r \<le> mag (if mb ! (to ! e) then (case lt ! (index ! (to ! e)) of None \<Rightarrow> ?r
        | Some t \<Rightarrow> (t, cst ! (eid ! e) + ofs ! i - ofs ! t) # ?r) else ?r)"
      by (simp split: option.split)
    show ?thesis using 1[OF True] True m unfolding darcs.simps[of og ofs mb lt i e] v
      by (intro tick_eqI) (simp_all add: max_absorb2 split: option.split)
  next
    case False
    then show ?thesis unfolding darcs.simps[of og ofs mb lt i e] by (intro tick_eqI) (simp_all add: arcs_from_def)
  qed
qed

lemma darcs_lt: "darcs og ofs mb lt i (st ! (vs ! (og ! i))) = step (8 * deg st (vs ! (og ! i)) + 1) (arcs_lt og ofs mb lt i)"
  by (simp add: darcs_eq arcs_from_def arcs_lt_def redges_def out_edges_def deg_def)

function dcop :: "nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat option list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int) list list \<Rightarrow>
    (nat \<times> int) list list tick" where
  "dcop og ofs mb lt i e acc = (if i < e then do {
      a \<leftarrow> darcs og ofs mb lt i (st ! (vs ! (og ! i)));
      acc' \<leftarrow> step 4 (a # acc);
      dcop og ofs mb lt (Suc i) e acc' } else tret acc)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(og, ofs, mb, lt, i, e, acc). e - i)") auto

declare dcop.simps [simp del]

lemma dcop_eq: "dcop og ofs mb lt i e acc =
    step (sum_list (map (\<lambda>i. 8 * deg st (vs ! (og ! i)) + 5) [i..<e])) (rev (map (arcs_lt og ofs mb lt) [i..<e]) @ acc)"
proof (induction og ofs mb lt i e acc rule: dcop.induct)
  case (1 og ofs mb lt i e acc)
  show ?case
  proof (cases "i < e")
    case True
    show ?thesis using 1[OF True] True unfolding dcop.simps[of og ofs mb lt i e acc]
      by (intro tick_eqI) (simp_all add: darcs_lt upt_conv_Cons max.left_commute max.commute)
  next
    case False
    then show ?thesis unfolding dcop.simps[of og ofs mb lt i e acc] by (intro tick_eqI) simp_all
  qed
qed

fun dkids :: "nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> (nat list \<times> int list) list \<Rightarrow> nat option list \<Rightarrow>
    (nat \<times> int) list list \<Rightarrow> nat \<Rightarrow> (nat \<times> int) list list tick" where
  "dkids og ofs mb [] lt acc b = tret acc"
| "dkids og ofs mb (c # cs) lt acc b = do {
     e \<leftarrow> step 2 (b + length (fst c));
     lt' \<leftarrow> dreg og b e lt;
     acc' \<leftarrow> dcop og ofs mb lt' b e acc;
     dkids og ofs mb cs lt' acc' e }"

lemma dkids_val: "tval (dkids og ofs mb cs lt acc b) = fst (snd (fold (dblk og ofs mb) (map fst cs) (lt, acc, b)))"
  by (induction cs arbitrary: lt acc b) (simp_all add: dreg_run dcop_eq dblk_def Let_def)

lemma dkids_suffix: "\<exists>xs. tval (dkids og ofs mb cs lt acc b) = xs @ acc"
proof (induction cs arbitrary: lt acc b)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  let ?e = "b + length (fst c)"
  let ?lt = "fold (reg og) [b..<?e] lt"
  let ?acc = "rev (map (arcs_lt og ofs mb ?lt) [b..<?e]) @ acc"
  obtain xs where "tval (dkids og ofs mb cs ?lt ?acc ?e) = xs @ ?acc" using Cons.IH by blast
  then have "tval (dkids og ofs mb (c # cs) lt acc b) = (xs @ rev (map (arcs_lt og ofs mb ?lt) [b..<?e])) @ acc"
    by (simp add: dreg_run dcop_eq)
  then show ?case by blast
qed

lemma dkids_len: "length (tval (dkids og ofs mb cs lt acc b)) = length acc + sum_list (map (length \<circ> fst) cs)"
  by (induction cs arbitrary: lt acc b) (simp_all add: dreg_run dcop_eq)

lemma dkids_time: "ttime (dkids og ofs mb cs lt acc b) = 2 * length cs + 2 * sum_list (map (length \<circ> fst) cs)
    + sum_list (map (\<lambda>i. 8 * deg st (vs ! (og ! i)) + 5) [b..<b + sum_list (map (length \<circ> fst) cs)])"
proof (induction cs arbitrary: lt acc b)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  let ?L = "\<Sum>a\<leftarrow>cs. length (fst a)"
  have u: "[b..<b + (length (fst c) + ?L)] = [b..<b + length (fst c)] @ [b + length (fst c)..<b + length (fst c) + ?L]"
    using upt_add_eq_append[of b "b + length (fst c)" ?L] by (simp add: add.assoc)
  show ?case using Cons.IH by (simp add: dreg_run dcop_eq u)
qed

lemma dkids_mag: "mag lt \<le> b \<Longrightarrow> tmag (dkids og ofs mb cs lt acc b) =
    (if cs = [] then mag acc else max (mag (tval (dkids og ofs mb cs lt acc b))) (b + sum_list (map (length \<circ> fst) cs)))"
proof (induction cs arbitrary: lt acc b)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  let ?e = "b + length (fst c)"
  let ?lt = "fold (reg og) [b..<?e] lt"
  let ?acc = "rev (map (arcs_lt og ofs mb ?lt) [b..<?e]) @ acc"
  let ?r = "tval (dkids og ofs mb cs ?lt ?acc ?e)"
  have D: "tmag (dreg og b ?e lt) \<le> ?e" "mag ?lt \<le> ?e"
    using dreg_mag[of lt ?e ?e og b] Cons.prems dreg_run by auto
  have IH: "tmag (dkids og ofs mb cs ?lt ?acc ?e) = (if cs = [] then mag ?acc else max (mag ?r) (?e + sum_list (map (length \<circ> fst) cs)))"
    using Cons.IH[OF D(2)] .
  obtain xs where sx: "?r = xs @ ?acc" using dkids_suffix by blast
  have sa: "mag ?acc \<le> mag ?r" unfolding sx by simp
  have v: "tval (dkids og ofs mb (c # cs) lt acc b) = ?r" by (simp add: dreg_run dcop_eq)
  have t: "tmag (dkids og ofs mb (c # cs) lt acc b) = max ?e (max (tmag (dreg og b ?e lt)) (max (mag ?acc) (tmag (dkids og ofs mb cs ?lt ?acc ?e))))"
    by (simp add: dreg_run dcop_eq)
  show ?case unfolding t v IH using D(1) sa by (cases "cs = []") (auto simp: max_def)
qed

definition tdown :: "nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> (nat \<times> int) list list tick" where
  "tdown og ofs mb = do {
     lt \<leftarrow> step (n + 1) (replicate n None);
     acc \<leftarrow> dkids og ofs mb children lt [] 0;
     trev 1 acc [] }"

lemma sum_8_5: "sum_list (map (\<lambda>i. 8 * f i + 5) xs) = 8 * sum_list (map f xs) + 5 * length (xs :: nat list)"
  by (induction xs) simp_all

lemma tdown_parts:
  "tval (tdown og ofs mb) = down_lt og ofs mb"
  "ttime (tdown og ofs mb) = n + 2 * m + 8 * (K + sum_list (map (\<lambda>i. deg st (vs ! (og ! i))) [0..<K])) + 2"
  "tmag (tdown og ofs mb) = max (mag (down_lt og ofs mb)) K"
proof -
  let ?lt = "replicate n (None :: nat option)"
  have l0: "mag ?lt \<le> 0" by simp
  note M = dkids_mag[OF l0, of og ofs mb children "[]"]
  have L: "length (tval (dkids og ofs mb children ?lt [] 0)) = K"
    using dkids_len[of og ofs mb children ?lt "[]" 0] by (simp add: K_sum)
  show "tval (tdown og ofs mb) = down_lt og ofs mb" by (simp add: tdown_def trev_eq dkids_val down_lt_def)
  show "ttime (tdown og ofs mb) = n + 2 * m + 8 * (K + sum_list (map (\<lambda>i. deg st (vs ! (og ! i))) [0..<K])) + 2"
    using L by (simp add: tdown_def trev_eq dkids_time K_sum[symmetric] m_def[symmetric] sum_8_5)
  have MK: "tmag (dkids og ofs mb children ?lt [] 0) = max (mag (tval (dkids og ofs mb children ?lt [] 0))) K"
  proof (cases "children = []")
    case True
    have "K = sum_list (map (length \<circ> fst) children)" by (rule K_sum)
    also have "\<dots> = 0" using True by simp
    finally have K0: "K = 0" .
    have "tval (dkids og ofs mb children ?lt [] 0) = []" using L K0 by simp
    moreover have "tmag (dkids og ofs mb children ?lt [] 0) = 0" using M True by simp
    ultimately show ?thesis using K0 by simp
  next
    case False then show ?thesis using M by (simp add: K_sum)
  qed
  show "tmag (tdown og ofs mb) = max (mag (down_lt og ofs mb)) K"
    using MK by (simp add: tdown_def trev_eq dkids_val down_lt_def)
qed


text \<open>The edges of the piece with the positions of their ends.\<close>

definition edges_mb :: "bool list \<Rightarrow> (nat \<times> nat \<times> int) list" where
  "edges_mb mb = concat (map (\<lambda>u. map (\<lambda>e. (u, index ! (to ! e), cst ! (eid ! e))) (redges mb u)) [0..<n])"

lemma edges_mb_eq: "marks mb \<Longrightarrow> edges_mb mb = edges"
  unfolding edges_mb_def edges_def by (rule arg_cong[of _ _ concat], rule map_cong) (simp_all add: redges_eq)

text \<open>The same as a loop over the vertices of the piece and their edges.\<close>

function tedges :: "bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> int) list tick" where
  "tedges mb u e = (if u < length vs then
     (if e < st ! Suc (vs ! u) then do {
        r \<leftarrow> tedges mb u (Suc e);
        step 4 (if mb ! (to ! e) then (u, index ! (to ! e), cst ! (eid ! e)) # r else r) }
      else do { _ \<leftarrow> step 2 (); tedges mb (Suc u) (st ! (vs ! Suc u)) })
   else step 1 [])"
  by pat_completeness auto
termination by (relation "measures [\<lambda>(mb, u, e). length vs - u, \<lambda>(mb, u, e). st ! Suc (vs ! u) - e]") auto

declare tedges.simps [simp del]

lemma tedges_mag: "tmag (tedges mb u e) = mag (tval (tedges mb u e))"
proof (induction mb u e rule: tedges.induct)
  case (1 mb u e)
  show ?case
  proof (cases "u < length vs")
    case u: True
    show ?thesis
    proof (cases "e < st ! Suc (vs ! u)")
      case True
      then show ?thesis using 1(1)[OF u True] u unfolding tedges.simps[of mb u e]
        by (cases "mb ! (to ! e)") (simp_all add: max.left_commute max.commute)
    next
      case False
      then show ?thesis using 1(2)[OF u False] u unfolding tedges.simps[of mb u e] by simp
    qed
  next
    case False then show ?thesis unfolding tedges.simps[of mb u e] by simp
  qed
qed

lemma tedges_row:
  assumes u: "u < n"
  shows "st ! Suc (vs ! u) - e = d \<Longrightarrow>
    tval (tedges mb u e) = map (\<lambda>e. (u, index ! (to ! e), cst ! (eid ! e))) (filter (\<lambda>e. mb ! (to ! e)) [e..<st ! Suc (vs ! u)])
      @ tval (tedges mb (Suc u) (st ! (vs ! Suc u))) \<and>
    ttime (tedges mb u e) = 4 * d + 2 + ttime (tedges mb (Suc u) (st ! (vs ! Suc u)))"
proof (induction d arbitrary: e)
  case 0
  then have "\<not> e < st ! Suc (vs ! u)" by simp
  then show ?case using u unfolding tedges.simps[of mb u e] by (simp add: n_def)
next
  case (Suc d)
  have e: "e < st ! Suc (vs ! u)" using Suc.prems by simp
  have IH: "tval (tedges mb u (Suc e)) = map (\<lambda>e. (u, index ! (to ! e), cst ! (eid ! e))) (filter (\<lambda>e. mb ! (to ! e)) [Suc e..<st ! Suc (vs ! u)])
      @ tval (tedges mb (Suc u) (st ! (vs ! Suc u))) \<and>
    ttime (tedges mb u (Suc e)) = 4 * d + 2 + ttime (tedges mb (Suc u) (st ! (vs ! Suc u)))"
    using Suc.IH[of "Suc e"] Suc.prems by simp
  show ?case using u e IH unfolding tedges.simps[of mb u e] by (simp add: n_def upt_conv_Cons)
qed

lemma tedges_from:
  "u + d = n \<Longrightarrow> tval (tedges mb u (st ! (vs ! u))) = concat (map (\<lambda>u. map (\<lambda>e. (u, index ! (to ! e), cst ! (eid ! e))) (redges mb u)) [u..<n])
    \<and> ttime (tedges mb u (st ! (vs ! u))) = 2 * d + 4 * sum_list (map (\<lambda>u. deg st (vs ! u)) [u..<n]) + 1"
proof (induction d arbitrary: u)
  case 0
  then show ?case unfolding tedges.simps[of mb u "st ! (vs ! u)"] by (simp add: n_def)
next
  case (Suc d)
  have u: "u < n" using Suc.prems by simp
  have dg: "st ! Suc (vs ! u) - st ! (vs ! u) = deg st (vs ! u)" by (simp add: deg_def out_edges_def)
  note R = tedges_row[OF u dg, where mb = mb]
  note IH = Suc.IH[of "Suc u"]
  show ?case using R IH Suc.prems u
    by (simp add: upt_conv_Cons redges_def out_edges_def deg_def)
qed

lemma tedges_all:
  "tedges mb 0 (st ! (vs ! 0)) = step (2 * n + 4 * sum_list (map (\<lambda>u. deg st (vs ! u)) [0..<n]) + 1) (edges_mb mb)"
  using tedges_from[of 0 n mb] tedges_mag[of mb 0 "st ! (vs ! 0)"]
  by (intro tick_eqI) (simp_all add: edges_mb_def)


text \<open>The least value over the copies of each vertex, in one pass over the copies.\<close>

definition cmin :: "nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list" where
  "cmin og ofs key l = fold (\<lambda>i r. r[og ! i := min (r ! (og ! i)) (key ! i + ofs ! i)]) [0..<length og] l"

lemma cmin_eq:
  assumes l: "length l = n"
  shows "cmin orig off key l = map (\<lambda>u. fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (l ! u)) [0..<n]"
proof -
  let ?g = "\<lambda>i r. r[orig ! i := min (r ! (orig ! i)) (key ! i + off ! i)]"
  have g: "k \<le> K \<Longrightarrow> length (fold ?g [0..<k] l) = n \<and>
      (\<forall>u<n. fold ?g [0..<k] l ! u = fold (\<lambda>i acc. min acc (key ! i + off ! i)) (filter (\<lambda>i. orig ! i = u) [0..<k]) (l ! u))" for k
  proof (induction k)
    case 0 then show ?case using l by simp
  next
    case (Suc k)
    have kK: "k < K" using Suc.prems by simp
    have on: "orig ! k < n" using copy_vertex[OF kK] by simp
    note IH = Suc.IH[OF less_imp_le[OF kK]]
    show ?case using IH on by (auto simp: nth_list_update)
  qed
  have c: "map snd (copies u) = filter (\<lambda>i. orig ! i = u) [0..<K]" for u by (simp add: copies_def comp_def)
  show ?thesis
  proof (rule nth_equalityI)
    show "length (cmin orig off key l) = length (map (\<lambda>u. fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (l ! u)) [0..<n])"
      using g[of K] by (simp add: cmin_def K_def)
    fix u assume "u < length (cmin orig off key l)"
    then have u: "u < n" using g[of K] by (simp add: cmin_def K_def)
    show "cmin orig off key l ! u = map (\<lambda>u. fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (l ! u)) [0..<n] ! u"
      using g[of K] u by (simp add: cmin_def K_def[symmetric] c)
  qed
qed


subsection \<open>Rounds\<close>

definition rclosure :: "nat list \<Rightarrow> int list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> int list tick" where
  "rclosure og ofs dn lo nb l = do {
     k0 \<leftarrow> tupt 2 (\<lambda>i. l ! (og ! i) - ofs ! i) 0 (length og);
     d \<leftarrow> dial.dial_ram (length og) dn k0 lo nb;
     tcmin og ofs (fst d) 0 l }"

lemma rclosure_spec:
  assumes l: "length l = n" and r: "\<And>u. u < n \<Longrightarrow> floor \<le> l ! u \<and> l ! u \<le> 0"
  shows "tval (rclosure orig off down low nbk l) = closure l"
    "ttime (rclosure orig off down low nbk l) \<le> 19 * K + 10 * nbk + 18 * sum_list (map length down) + 4"
proof -
  interpret D: dial K down "key0_of l" low nbk using dial_ok[OF l r] by (simp add: key0_of_def)
  have k0: "map (\<lambda>i. l ! (orig ! i) - off ! i) [0..<K] = key0_of l" by (simp add: key0_of_def)
  note DS = D.dial_ram_spec
  obtain key bk i where e: "tval D.dial_ram = (key, bk, i)" by (cases "tval D.dial_ram")
  have dr: "D.drun = Some (key, map rev bk, i)" using DS(1) e by (simp add: D.stk_def)
  have cl: "closure l = map (\<lambda>u. fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (l ! u)) [0..<n]"
    using dr by (simp add: closure_def key0_of_def[symmetric] D.drun_def)
  have v: "tval (rclosure orig off down low nbk l) = cmin orig off key l"
    by (simp add: rclosure_def tupt_eq tcmin_fold tfoldl_parts cmin_def k0 K_def[symmetric] e)
  show "tval (rclosure orig off down low nbk l) = closure l" unfolding v cl by (rule cmin_eq[OF l])
  have "ttime (rclosure orig off down low nbk l) = 3 * K + 1 + ttime D.dial_ram + (4 * K + 1)"
    by (simp add: rclosure_def tupt_eq tcmin_fold tfoldl_parts k0 K_def[symmetric])
  then show "ttime (rclosure orig off down low nbk l) \<le> 19 * K + 10 * nbk + 18 * sum_list (map length down) + 4"
    using DS(2) by linarith
qed

lemma sweep_fold_le:
  fixes l0 nx :: "int list" and es :: "(nat \<times> nat \<times> int) list"
  shows "length (fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l0 ! u + w)]) es nx) = length nx \<and>
   (\<forall>v<length nx. fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l0 ! u + w)]) es nx ! v \<le> nx ! v)"
proof (induction es arbitrary: nx)
  case Nil then show ?case by auto
next
  case (Cons a es)
  obtain u v w where a: "a = (u, v, w)" by (cases a)
  let ?nx = "nx[v := min (nx ! v) (l0 ! u + w)]"
  have l: "length ?nx = length nx" by simp
  have le: "?nx ! x \<le> nx ! x" if "x < length nx" for x using that by (cases "x = v") simp_all
  note IH = Cons.IH[of ?nx]
  show ?case unfolding a fold_Cons comp_def using IH l le by (simp; fastforce)
qed

text \<open>The floor tests run over the vertices of the piece, the sweep over its edges.\<close>

lemma below_floor [simp]: "texr 2 (\<lambda>u. l ! u < floor) 0 (length vs) = step (2 * n + 1) (\<exists>u<n. l ! u < floor)"
  by (simp add: texr_eq n_def)

fun rrounds :: "nat list \<Rightarrow> int list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> (nat \<times> nat \<times> int) list \<Rightarrow> int \<Rightarrow> nat \<Rightarrow>
    nat \<Rightarrow> int list \<Rightarrow> mresult tick" where
  "rrounds og ofs dn ed lo nb 0 l = tret NegCycle"
| "rrounds og ofs dn ed lo nb (Suc k) l = do {
     l1 \<leftarrow> rclosure og ofs dn lo nb l;
     b1 \<leftarrow> texr 2 (\<lambda>u. l1 ! u < floor) 0 (length vs);
     if b1 then tret NegCycle else do {
       c1 \<leftarrow> tmap 1 (\<lambda>x. x) l1;
       l2 \<leftarrow> tfoldl 4 (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (l1 ! u + w)]) ed c1;
       b2 \<leftarrow> texr 2 (\<lambda>u. l2 ! u < floor) 0 (length vs);
       if b2 then tret NegCycle else do {
         e \<leftarrow> leq_t l2 l1;
         if e then tret (Return l1) else rrounds og ofs dn ed lo nb k l2 } } }"

definition RCo :: nat where
  "RCo = 19 * K + 10 * nbk + 18 * sum_list (map length down) + 8 * n + 4 * length edges + 9"

lemma rrounds_spec:
  "length l = n \<Longrightarrow> (\<forall>u<n. floor \<le> l ! u \<and> l ! u \<le> 0) \<Longrightarrow>
    tval (rrounds orig off down edges low nbk k l) = rounds_from k l \<and>
    ttime (rrounds orig off down edges low nbk k l) \<le> k * RCo"
proof (induction k arbitrary: l)
  case 0 then show ?case by simp
next
  case (Suc k)
  have r: "\<And>u. u < n \<Longrightarrow> floor \<le> l ! u \<and> l ! u \<le> 0" using Suc.prems(2) by blast
  note C = rclosure_spec[OF Suc.prems(1) r]
  let ?l1 = "closure l"
  obtain key where cp: "length ?l1 = n" "\<And>u. u < n \<Longrightarrow> ?l1 ! u \<le> l ! u"
    using closure_props[OF Suc.prems(1) r] by metis
  let ?l2 = "fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (?l1 ! u + w)]) edges ?l1"
  have sw: "sweep ?l1 = ?l2" by (simp add: sweep_def)
  note S = sweep_fold_le[of ?l1 edges ?l1]
  have ct: "ttime (rclosure orig off down low nbk l) + 8 * n + 4 * length edges + 5 \<le> RCo"
    using C(2) by (simp add: RCo_def)
  show ?case
  proof (cases "\<exists>u<n. ?l1 ! u < floor")
    case True
    have v: "tval (rrounds orig off down edges low nbk (Suc k) l) = NegCycle"
      "ttime (rrounds orig off down edges low nbk (Suc k) l) = ttime (rclosure orig off down low nbk l) + (2 * n + 1)"
    proof -
      have h: "(\<exists>u<n. ?l1 ! u < floor) = True" using True by simp
      show "tval (rrounds orig off down edges low nbk (Suc k) l) = NegCycle"
        "ttime (rrounds orig off down edges low nbk (Suc k) l) = ttime (rclosure orig off down low nbk l) + (2 * n + 1)"
        by (simp_all only: rrounds.simps tick_simps C(1) h if_True below_floor)
    qed
    have "rounds_from (Suc k) l = NegCycle" using True by (simp add: Let_def)
    then show ?thesis using v ct by simp
  next
    case f1: False
    show ?thesis
    proof (cases "\<exists>u<n. ?l2 ! u < floor")
      case True
      have v: "tval (rrounds orig off down edges low nbk (Suc k) l) = NegCycle"
        "ttime (rrounds orig off down edges low nbk (Suc k) l) =
          ttime (rclosure orig off down low nbk l) + (2 * n + 1) + (2 * n + 1) + (4 * length edges + 1) + (2 * n + 1)"
        using f1 True by (simp_all add: C(1) tfoldl_parts tmap_eq cp(1))
      have "rounds_from (Suc k) l = NegCycle" using f1 True by (simp add: Let_def sw)
      then show ?thesis using v ct by simp
    next
      case f2: False
      show ?thesis
      proof (cases "?l2 = ?l1")
        case True
        have v: "tval (rrounds orig off down edges low nbk (Suc k) l) = Return ?l1"
          "ttime (rrounds orig off down edges low nbk (Suc k) l) =
            ttime (rclosure orig off down low nbk l) + (2 * n + 1) + (2 * n + 1) + (4 * length edges + 1) + (2 * n + 1) + (2 * n + 1)"
          using f1 f2 True by (simp_all add: C(1) tfoldl_parts tmap_eq cp(1))
        have "rounds_from (Suc k) l = Return ?l1" using f1 f2 True by (simp add: Let_def sw)
        then show ?thesis using v ct by simp
      next
        case ne: False
        have l2: "length ?l2 = n" "\<forall>u<n. floor \<le> ?l2 ! u \<and> ?l2 ! u \<le> 0"
        proof -
          show "length ?l2 = n" using S cp(1) by simp
          show "\<forall>u<n. floor \<le> ?l2 ! u \<and> ?l2 ! u \<le> 0"
          proof (intro allI impI)
            fix u assume u: "u < n"
            have "?l2 ! u \<le> ?l1 ! u" using S cp(1) u by simp
            moreover have "?l1 ! u \<le> l ! u" by (rule cp(2)[OF u])
            moreover have "floor \<le> ?l2 ! u" using f2 u not_less by blast
            ultimately show "floor \<le> ?l2 ! u \<and> ?l2 ! u \<le> 0" using r[OF u] by simp
          qed
        qed
        note IH = Suc.IH[OF l2]
        have h: "(\<exists>u<n. ?l1 ! u < floor) = False" "(\<exists>u<n. ?l2 ! u < floor) = False" "(?l2 = ?l1) = False"
          using f1 f2 ne by simp_all
        have v: "tval (rrounds orig off down edges low nbk (Suc k) l) = tval (rrounds orig off down edges low nbk k ?l2)"
          "ttime (rrounds orig off down edges low nbk (Suc k) l) =
            ttime (rclosure orig off down low nbk l) + (2 * n + 1) + (2 * n + 1) + (4 * length edges + 1) + (2 * n + 1) + (2 * n + 1) +
            ttime (rrounds orig off down edges low nbk k ?l2)"
        proof -
          show "tval (rrounds orig off down edges low nbk (Suc k) l) = tval (rrounds orig off down edges low nbk k ?l2)"
            "ttime (rrounds orig off down edges low nbk (Suc k) l) =
            ttime (rclosure orig off down low nbk l) + (2 * n + 1) + (2 * n + 1) + (4 * length edges + 1) + (2 * n + 1) + (2 * n + 1) +
            ttime (rrounds orig off down edges low nbk k ?l2)"
            by (simp_all add: C(1) h tfoldl_parts tmap_eq cp(1))
        qed
        have "rounds_from (Suc k) l = rounds_from k ?l2" by (simp only: rounds_from.simps Let_def sw h if_False)
        then show ?thesis using v IH ct by simp
      qed
    qed
  qed
qed

subsection \<open>The whole merge\<close>

lemma tmark: "tfoldl 2 (\<lambda>v a. a[v := x]) vs (a :: bool list) = step (2 * n + 1) (fold (\<lambda>v a. a[v := x]) vs a)"
  by (simp add: tfoldl_eq n_def)

text \<open>The lowest key, from the number of copies.\<close>

definition low_of :: "nat \<Rightarrow> int" where "low_of k = floor - (2 * int k + 2 * int m)"

lemma shift_sum: "(\<Sum>j\<leftarrow>[0..<k]. 2 * int (length (cvs j)) + 2) = 2 * int (base k) + 2 * int k"
  by (induction k) (simp_all add: base_def)

lemma total_shift_eq: "total_shift = 2 * int K + 2 * int m"
  using shift_sum[of m] len_orig by (simp add: total_shift_def)

text \<open>The merge. The bounds of the buckets take three steps and the rest of their old charge
  as padding.\<close>

definition rmerge :: "bool list \<Rightarrow> (mresult \<times> bool list) tick" where
  rmerge_flat: "rmerge mb = do {
     mb1 \<leftarrow> tfoldl 2 (\<lambda>v a. a[v := True]) vs mb;
     oc \<leftarrow> tcp 0 0 0 children;
     _ \<leftarrow> step (2 * (K + m) + 1) ();
     lb \<leftarrow> step 3 (low_of (length (fst oc)), nat (1 - low_of (length (fst oc))), Suc (min bound (n - 1)));
     dn \<leftarrow> tdown (fst oc) (snd (snd oc)) mb1;
     ed \<leftarrow> tedges mb1 0 (st ! (vs ! 0));
     l0 \<leftarrow> step (n + 1) (replicate n 0);
     r \<leftarrow> rrounds (fst oc) (snd (snd oc)) dn ed (fst lb) (fst (snd lb)) (snd (snd lb)) l0;
     mb2 \<leftarrow> tfoldl 2 (\<lambda>v a. a[v := False]) vs mb1;
     tret (r, mb2) }"

text \<open>The merge with one step per pass, as it was charged.\<close>

lemma rmerge_def: "rmerge mb = do {
     mb1 \<leftarrow> step (2 * n + 1) (fold (\<lambda>v a. a[v := True]) vs mb);
     oc \<leftarrow> step (8 * K + 4 * m + 1) (cpass 0 0 children);
     lb \<leftarrow> step (2 * (K + m) + 4) (low, nbk);
     dn \<leftarrow> step (n + 2 * m + 8 * (K + sum_list (map (\<lambda>i. deg st (vs ! (fst oc ! i))) [0..<length (fst oc)])) + 2)
             (down_lt (fst oc) (snd (snd oc)) mb1);
     ed \<leftarrow> step (2 * n + 4 * sum_list (map (\<lambda>u. deg st (vs ! u)) [0..<n]) + 1) (edges_mb mb1);
     l0 \<leftarrow> step (n + 1) (replicate n 0);
     r \<leftarrow> rrounds (fst oc) (snd (snd oc)) dn ed (fst lb) (snd lb) (Suc (min bound (n - 1))) l0;
     mb2 \<leftarrow> step (2 * n + 1) (fold (\<lambda>v a. a[v := False]) vs mb1);
     tret (r, mb2) }"
  (is "_ = ?old")
proof -
  have lK: "low_of K = low" by (simp add: low_of_def low_def total_shift_eq)
  obtain rk where rk: "rk = Suc (min bound (n - 1))" by simp
  have Kn: "K \<le> nbk" "rk \<le> nbk"
    using total_shift_eq rk by (simp_all add: nbk_def low_def floor_def)
  note S = rmerge_flat tmark tcp_all tedges_all tdown_parts cpass_all K_def[symmetric] lK nbk_def[symmetric]
  show ?thesis
  proof (rule tick_eqI)
    show "tval (rmerge mb) = tval ?old" by (simp add: S del: rrounds.simps)
    show "ttime (rmerge mb) = ttime ?old" by (simp add: S del: rrounds.simps)
    show "tmag (rmerge mb) = tmag ?old"
    proof (rule antisym)
      show "tmag (rmerge mb) \<le> tmag ?old" unfolding rmerge_flat rk[symmetric]
        by (simp add: S del: rrounds.simps;
            blast intro: max.coboundedI1 max.coboundedI2 order_refl le_trans[OF Kn(1)] le_trans[OF Kn(2)])
      show "tmag ?old \<le> tmag (rmerge mb)" unfolding rmerge_flat rk[symmetric]
        by (simp add: S del: rrounds.simps; blast intro: max.coboundedI1 max.coboundedI2 order_refl)
    qed
  qed
qed


definition DV :: nat where "DV = sum_list (map (deg st) vs)"
definition DC :: nat where "DC = (\<Sum>j\<leftarrow>[0..<m]. \<Sum>v\<leftarrow>cvs j. deg st v)"

lemma map_nth_f: "map (\<lambda>i. f (xs ! i)) [0..<length xs] = map f xs"
  by (rule nth_equalityI) simp_all

lemma copy_deg: "sum_list (map (\<lambda>i. deg st (vs ! (orig ! i))) [0..<K]) = DC"
proof -
  let ?f = "\<lambda>u. deg st (vs ! u)"
  have e: "map (\<lambda>i. deg st (vs ! (orig ! i))) [0..<K] = map ?f orig" unfolding K_def by (rule map_nth_f)
  have row: "(\<Sum>x\<leftarrow>cvs j. ?f (index ! x)) = (\<Sum>x\<leftarrow>cvs j. deg st x)" if "j < m" for j
    using ch[OF that] vs_index by (intro arg_cong[of _ _ sum_list] map_cong) auto
  have flatten: "sum_list (map ?f (concat xs)) = (\<Sum>ys\<leftarrow>xs. sum_list (map ?f ys))" for xs
    by (induction xs) simp_all
  have "sum_list (map ?f orig) = (\<Sum>j\<leftarrow>[0..<m]. \<Sum>x\<leftarrow>cvs j. ?f (index ! x))"
    by (simp add: orig_def flatten comp_def)
  also have "\<dots> = DC" unfolding DC_def by (rule arg_cong[of _ _ sum_list], rule map_cong) (auto intro: row)
  finally show ?thesis unfolding e .
qed

lemma vs_deg: "sum_list (map (\<lambda>u. deg st (vs ! u)) [0..<n]) = DV"
  unfolding DV_def n_def by (simp only: map_nth_f)

lemma edges_len: "length edges \<le> DV"
proof -
  have "length edges = (\<Sum>u\<leftarrow>[0..<n]. length (region_edges u))" by (simp add: edges_def length_concat comp_def)
  also have "\<dots> \<le> (\<Sum>u\<leftarrow>[0..<n]. deg st (vs ! u))"
    by (rule sum_list_mono) (simp add: region_edges_def deg_def)
  finally show ?thesis using vs_deg by simp
qed

lemma m_le_K: "m \<le> K"
proof -
  have "j \<le> base j" if "j \<le> m" for j using that
  proof (induction j)
    case 0 then show ?case by simp
  next
    case (Suc j)
    have "1 \<le> length (cvs j)" using ch[of j] Suc.prems by (cases "cvs j") auto
    then show ?case using Suc by (simp add: base_Suc)
  qed
  then show ?thesis using base_K by fastforce
qed

lemma fold_set_marks:
  "length a = N \<Longrightarrow> set xs \<subseteq> {..<N} \<Longrightarrow> length (fold (\<lambda>v a. a[v := x]) xs a) = N \<and>
    (\<forall>u<N. fold (\<lambda>v a. a[v := x]) xs a ! u = (if u \<in> set xs then x else a ! u))"
proof (induction xs arbitrary: a)
  case Nil then show ?case by simp
next
  case (Cons v xs)
  have l: "length (a[v := x]) = N" "set xs \<subseteq> {..<N}" "v < N" using Cons.prems by auto
  note IH = Cons.IH[OF l(1,2)]
  have "fold (\<lambda>v a. a[v := x]) (v # xs) a ! u = (if u \<in> set (v # xs) then x else a ! u)" if "u < N" for u
    using IH that l(3) Cons.prems(1) by (cases "u = v") simp_all
  then show ?case using IH by simp
qed

theorem rmerge_spec:
  assumes mb: "length mb = N" "\<forall>w<N. \<not> mb ! w"
  shows "fst (tval (rmerge mb)) = merge" "length (snd (tval (rmerge mb))) = N" "\<forall>w<N. \<not> snd (tval (rmerge mb)) ! w"
    "ttime (rmerge mb) \<le> 90 * Suc bound * (n + K + DV + DC + 1)"
proof -
  let ?mb1 = "fold (\<lambda>v a. a[v := True]) vs mb"
  note M1 = fold_set_marks[OF mb(1) vsN, of True]
  have mk: "marks ?mb1" using M1 mb(2) by (auto simp: marks_def)
  let ?mb2 = "fold (\<lambda>v a. a[v := False]) vs ?mb1"
  note M2 = fold_set_marks[OF conjunct1[OF M1] vsN, of False]
  have l0: "length (replicate n (0::int)) = n" "\<forall>u<n. floor \<le> replicate n (0::int) ! u \<and> replicate n (0::int) ! u \<le> 0"
    by (simp_all add: floor_def)
  note R = rrounds_spec[OF l0, of "Suc (min bound (n - 1))"]
  have v: "tval (rmerge mb) = (tval (rrounds orig off down edges low nbk (Suc (min bound (n - 1))) (replicate n 0)), ?mb2)"
    by (simp add: rmerge_def cpass_all down_lt_eq[OF mk] edges_mb_eq[OF mk] del: rrounds.simps)
  show "fst (tval (rmerge mb)) = merge" unfolding v using R by (simp add: merge_def)
  show "length (snd (tval (rmerge mb))) = N" "\<forall>w<N. \<not> snd (tval (rmerge mb)) ! w"
    unfolding v using M1 M2 mb(2) by auto
  have t: "ttime (rmerge mb) = (2 * n + 1) + (8 * K + 4 * m + 1) + (2 * (K + m) + 4) +
      (n + 2 * m + 8 * (K + DC) + 2) + (2 * n + 4 * DV + 1) + (n + 1) +
      ttime (rrounds orig off down edges low nbk (Suc (min bound (n - 1))) (replicate n 0)) + (2 * n + 1)"
    by (simp add: rmerge_def cpass_all down_lt_eq[OF mk] edges_mb_eq[OF mk] K_def[symmetric] copy_deg vs_deg del: rrounds.simps)
  have rc: "RCo \<le> 59 * K + 28 * n + 18 * DC + 4 * DV + 19"
    using bucket_count copy_arc_count edges_len unfolding RCo_def DC_def by linarith
  have kr: "Suc (min bound (n - 1)) * RCo \<le> Suc bound * (59 * K + 28 * n + 18 * DC + 4 * DV + 19)"
    by (rule mult_le_mono[OF _ rc]) simp
  have mK: "m \<le> K" by (rule m_le_K)
  have one: "1 \<le> Suc bound" by simp
  have "(8 * n + 26 * K + 8 * DC + 4 * DV + 11) \<le> Suc bound * (8 * n + 26 * K + 8 * DC + 4 * DV + 11)"
    using one by simp
  then have "ttime (rmerge mb) \<le> Suc bound * (85 * K + 36 * n + 26 * DC + 8 * DV + 30)"
    using t R kr mK by (simp add: algebra_simps)
  also have "\<dots> \<le> Suc bound * (90 * (n + K + DV + DC + 1))" by (rule mult_le_mono2) simp
  finally show "ttime (rmerge mb) \<le> 90 * Suc bound * (n + K + DV + DC + 1)" by (simp add: algebra_simps)
qed

end

end
