section \<open>The trial and the label restrictions of one call, step by step\<close>
theory Exec_RAM
  imports Shape_RAM Merge_RAM "Mikan_Adaptive.Region_Trial" "Mikan_Band.Band_Execution"
begin

instantiation potential_ops.gres :: mag begin
definition mag_gres :: "potential_ops.gres \<Rightarrow> nat" where
  "mag_gres g = (case g of potential_ops.GDone ys \<Rightarrow> mag ys | _ \<Rightarrow> 0)"
instance ..
end

text \<open>
  A call first runs a few Gauss--Seidel passes over its region (\<open>trial_region\<close>). The region
  test \<open>v \<in> set vs\<close> becomes a read of a mark array, and the index array is a workspace that is
  zero outside the call, so \<open>region vs ix\<close> is exactly \<open>region vs (replicate N 0)\<close>. Both are
  reset before the call returns.

  Every step is flat: a pass over a list is a loop of constant steps, and each loop equals the
  single step that charged the whole pass before. A loop over an array records every
  intermediate array. Writing or clearing the index array may cover an entry that is larger
  than anything in the result, so these two loops first observe the array they start from with
  a step that charges nothing.
\<close>

subsection \<open>Loops over arrays\<close>

lemma mag_replicate_nil [simp]: "mag (replicate n ([] :: 'a::mag list)) = 0"
  by (induction n) simp_all

lemma mag_concat: "mag (concat xss) = mag (xss :: 'a::mag list list)"
  by (induction xss) simp_all

lemma push_mag_mono: "mag (b :: 'a::mag list list) \<le> mag (b[j := x # b ! j])"
proof (cases "j < length b")
  case jb: True
  show ?thesis unfolding mag_list_le[of b]
  proof
    fix y assume "y \<in> set b"
    then obtain p where p: "p < length b" "y = b ! p" by (auto simp: in_set_conv_nth)
    have m: "b[j := x # b ! j] ! p \<in> set (b[j := x # b ! j])" using p(1) by (simp add: nth_mem)
    show "mag y \<le> mag (b[j := x # b ! j])"
    proof (cases "p = j")
      case True
      then have "mag y \<le> mag (b[j := x # b ! j] ! p)" using p jb by simp
      then show ?thesis using mag_list_elem[OF m] by linarith
    next
      case False
      then show ?thesis using mag_list_elem[OF m] p by (auto simp: nth_list_update)
    qed
  qed
qed simp

lemma mag_fold_mono: "(\<And>x a. mag a \<le> mag (f x a)) \<Longrightarrow> mag s \<le> mag (fold f xs s)"
proof (induction xs arbitrary: s)
  case (Cons x xs)
  have "mag s \<le> mag (f x s)" by (rule Cons.prems)
  also have "\<dots> \<le> mag (fold f xs (f x s))" by (rule Cons.IH) (rule Cons.prems)
  finally show ?case by simp
qed simp

lemma fmid_mono: "(\<And>x a. mag a \<le> mag (f x a)) \<Longrightarrow> fmid f xs s \<le> mag (fold f xs s)"
proof (induction xs arbitrary: s)
  case (Cons x xs)
  have "mag (f x s) \<le> mag (fold f xs (f x s))" by (rule mag_fold_mono) (rule Cons.prems)
  moreover have "fmid f xs (f x s) \<le> mag (fold f xs (f x s))" by (rule Cons.IH) (rule Cons.prems)
  ultimately show ?case by simp
qed simp

lemma tfoldl_bool: "tfoldl c (f :: 'a \<Rightarrow> bool list \<Rightarrow> bool list) xs s = step (c * length xs + 1) (fold f xs s)"
  by (rule tfoldl_eq) simp

text \<open>The index array: position \<open>i\<close> of the region is written at \<open>vs ! i\<close>.\<close>

function tix_loop :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "tix_loop vs i n a = (if i < n then do { a' \<leftarrow> step 2 (a[vs ! i := i]); tix_loop vs (Suc i) n a' }
     else step 1 a)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(vs, i, n, a). n - i)") auto

declare tix_loop.simps [simp del]

lemma tix_loop_fold: "tix_loop vs i n a = tfoldl 2 (\<lambda>i a. a[vs ! i := i]) [i..<n] a"
proof (induction "n - i" arbitrary: i a)
  case 0 then show ?case by (simp add: tix_loop.simps)
next
  case (Suc k)
  then have i: "i < n" and k: "n - Suc i = k" by simp_all
  have u: "[i..<n] = i # [Suc i..<n]" using i by (rule upt_conv_Cons)
  have e: "tix_loop vs (Suc i) n = tfoldl 2 (\<lambda>i a. a[vs ! i := i]) [Suc i..<n]"
    by (rule ext) (rule Suc.hyps(1)[OF k[symmetric]])
  show ?case using i by (subst tix_loop.simps) (simp add: u e)
qed

lemma ix_len: "length (fold (\<lambda>i a. a[vs ! i := i]) xs a) = length a"
  by (induction xs arbitrary: a) simp_all

lemma ix_last: "i < n \<Longrightarrow> vs ! i < length a \<Longrightarrow> i \<le> fold (\<lambda>i a. a[vs ! i := i]) [0..<n] a ! (vs ! i)"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  let ?F = "fold (\<lambda>i a. a[vs ! i := i]) [0..<n] a"
  have l: "length ?F = length a" by (rule ix_len)
  have f: "fold (\<lambda>i a. a[vs ! i := i]) [0..<Suc n] a = ?F[vs ! n := n]" by simp
  show ?case
  proof (cases "i = n")
    case True then show ?thesis using Suc.prems l unfolding f by simp
  next
    case False
    then have i: "i < n" using Suc.prems(1) by simp
    show ?thesis
    proof (cases "vs ! i = vs ! n")
      case True then show ?thesis using Suc.prems(2) l i unfolding f by simp
    next
      case False
      have "?F[vs ! n := n] ! (vs ! i) = ?F ! (vs ! i)" by (rule nth_list_update_neq) (use False in auto)
      then show ?thesis using Suc.IH[OF i Suc.prems(2)] unfolding f by simp
    qed
  qed
qed

text \<open>A write covers an entry of the starting array or an earlier write, and the last write at a
  position is the largest, so every intermediate array is bounded by the start and the result.\<close>

lemma ix_fmid: "fmid (\<lambda>i a. a[vs ! i := i]) [0..<n] a \<le> max (mag a) (mag (fold (\<lambda>i a. a[vs ! i := i]) [0..<n] a))"
proof -
  let ?R = "fold (\<lambda>i a. a[vs ! i := i]) [0..<n] a"
  have lR: "length ?R = length a" by (rule ix_len)
  let ?P = "\<lambda>b. length b = length a \<and> (\<forall>p<length b. b ! p \<le> max (a ! p) (?R ! p))"
  show ?thesis
  proof (rule fmid_inv[where P = ?P])
    show "?P a" by simp
  next
    fix i b assume i: "i \<in> set [0..<n]" and b: "?P b"
    show "?P (b[vs ! i := i])"
    proof (intro conjI allI impI)
      show "length (b[vs ! i := i]) = length a" using b by simp
      fix p assume p: "p < length (b[vs ! i := i])"
      show "b[vs ! i := i] ! p \<le> max (a ! p) (?R ! p)"
      proof (cases "p = vs ! i")
        case True
        have pa: "vs ! i < length a" using p b True by simp
        have "i \<le> ?R ! (vs ! i)" using ix_last[of i n vs a] i pa by simp
        then show ?thesis using True p by simp
      next
        case False
        then have "b[vs ! i := i] ! p = b ! p" by simp
        then show ?thesis using b p by simp
      qed
    qed
  next
    fix b assume b: "?P b"
    show "mag b \<le> max (mag a) (mag ?R)" unfolding mag_list_le
    proof
      fix x assume "x \<in> set b"
      then obtain p where p: "p < length b" "x = b ! p" by (auto simp: in_set_conv_nth)
      have pa: "p < length a" using p(1) b by simp
      have h1: "a ! p \<le> mag a" using mag_list_elem[OF nth_mem[OF pa]] by simp
      have h2: "?R ! p \<le> mag ?R" using mag_list_elem[OF nth_mem[of p ?R]] pa lR by simp
      have h3: "x \<le> max (a ! p) (?R ! p)" using b p by simp
      show "mag x \<le> max (mag a) (mag ?R)" using order_trans[OF h3 max.mono[OF h1 h2]] by simp
    qed
  qed
qed

definition tix_region :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "tix_region vs a = do { _ \<leftarrow> step 0 a; tix_loop vs 0 (length vs) a }"

lemma tix_region_eq: "tix_region vs a = do { _ \<leftarrow> step 0 a; step (2 * length vs + 1) (potential_ops.region vs a) }"
proof -
  have "do { _ \<leftarrow> step 0 a; tfoldl 2 (\<lambda>i a. a[vs ! i := i]) [0..<length vs] a } =
      do { _ \<leftarrow> step 0 a; step (2 * length [0..<length vs] + 1) (fold (\<lambda>i a. a[vs ! i := i]) [0..<length vs] a) }"
    by (rule tfoldl_obs[OF ix_fmid])
  then show ?thesis unfolding tix_region_def tix_loop_fold potential_ops.region_def by simp
qed

text \<open>Clearing the index array.\<close>

definition tix_reset :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "tix_reset vs a = do { _ \<leftarrow> step 0 a; tfoldl 2 (\<lambda>v a. a[v := 0]) vs a }"

lemma tix_reset_eq: "tix_reset vs a = do { _ \<leftarrow> step 0 a; step (2 * length vs + 1) (fold (\<lambda>v a. a[v := 0]) vs a) }"
  unfolding tix_reset_def
proof (rule tfoldl_obs)
  show "fmid (\<lambda>v a. a[v := 0]) vs a \<le> max (mag a) (mag (fold (\<lambda>v a. a[v := 0]) vs a))"
    using fmid_update[where x = "0 :: nat" and xs = vs and s = a] by simp
qed

text \<open>The out-edges of the region, vertex by vertex, each edge with the position of its tail.\<close>

function tgs_out :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list tick" where
  "tgs_out st v i e acc = (if e < st ! Suc v then do { r \<leftarrow> tgs_out st v i (Suc e) acc; step 2 ((i, e) # r) }
     else step 2 acc)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(st, v, i, e, acc). st ! Suc v - e)") auto

declare tgs_out.simps [simp del]

lemma tgs_out_eq: "tgs_out st v i e acc = step (2 * (st ! Suc v - e) + 2) (map (\<lambda>e. (i, e)) [e..<st ! Suc v] @ acc)"
proof (induction "st ! Suc v - e" arbitrary: e)
  case 0
  then have c: "\<not> e < st ! Suc v" "st ! Suc v \<le> e" by simp_all
  show ?case unfolding tgs_out.simps[of st v i e acc] by (rule tick_eqI; simp add: c)
next
  case (Suc k)
  then have e: "e < st ! Suc v" and k: "st ! Suc v - Suc e = k" by simp_all
  have u: "[e..<st ! Suc v] = e # [Suc e..<st ! Suc v]" using e by (rule upt_conv_Cons)
  show ?case using e Suc.hyps(1)[OF k[symmetric]] Suc.hyps(2)
    by (subst tgs_out.simps) (rule tick_eqI; simp add: u max.assoc max.left_commute max.commute)
qed

function tgs_edges :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list tick" where
  "tgs_edges st vs i n = (if i < n then do { r \<leftarrow> tgs_edges st vs (Suc i) n; tgs_out st (vs ! i) i (st ! (vs ! i)) r }
     else step 1 [])"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(st, vs, i, n). n - i)") auto

declare tgs_edges.simps [simp del]

lemma tgs_edges_eq: "tgs_edges st vs i n =
    step (2 * (n - i) + 2 * length (concat (map (\<lambda>j. map (\<lambda>e. (j, e)) (out_edges st (vs ! j))) [i..<n])) + 1)
      (concat (map (\<lambda>j. map (\<lambda>e. (j, e)) (out_edges st (vs ! j))) [i..<n]))"
proof (induction "n - i" arbitrary: i)
  case 0
  then have c: "\<not> i < n" "n \<le> i" by simp_all
  show ?case unfolding tgs_edges.simps[of st vs i n] by (rule tick_eqI; simp add: c)
next
  case (Suc k)
  then have i: "i < n" and k: "n - Suc i = k" by simp_all
  have u: "[i..<n] = i # [Suc i..<n]" using i by (rule upt_conv_Cons)
  show ?case using i Suc.hyps(1)[OF k[symmetric]] Suc.hyps(2)
    by (subst tgs_edges.simps) (rule tick_eqI; simp add: u tgs_out_eq out_edges_def max.assoc max.left_commute max.commute)
qed

lemma tgs_edges_gs: "tgs_edges st vs 0 (length vs) =
    step (2 * length vs + 2 * length (potential_ops.gs_edges st vs) + 1) (potential_ops.gs_edges st vs)"
  by (simp add: tgs_edges_eq potential_ops.gs_edges_def)

subsection \<open>Gauss--Seidel passes\<close>

fun gsm :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> (nat \<times> nat) list \<Rightarrow>
    int list \<times> bool \<Rightarrow> (int list \<times> bool) option" where
  "gsm to eid cst mb ix fl [] s = Some s"
| "gsm to eid cst mb ix fl ((i, e) # ps) (lab, ch) = (let v = to ! e in
     if \<not> mb ! v then gsm to eid cst mb ix fl ps (lab, ch) else
     let nx = lab ! i + cst ! (eid ! e); t = ix ! v in
     if nx < lab ! t then (if nx < fl then None else gsm to eid cst mb ix fl ps (lab[t := nx], True))
     else gsm to eid cst mb ix fl ps (lab, ch))"

lemma gsm_eq:
  assumes mb: "\<And>v. v < N \<Longrightarrow> mb ! v \<longleftrightarrow> v \<in> set vs" and es: "\<forall>p\<in>set es. to ! snd p < N"
  shows "gsm to eid cst mb ix (- 2 * int (length vs)) es s = potential_ops.gs_steps to eid cst vs ix es s"
  using es
proof (induction es arbitrary: s)
  case Nil then show ?case by (cases s) (simp add: potential_ops.gs_steps.simps)
next
  case (Cons p ps)
  obtain i e where p: "p = (i, e)" by (cases p)
  obtain lab ch where s: "s = (lab, ch)" by (cases s)
  have v: "mb ! (to ! e) \<longleftrightarrow> to ! e \<in> set vs" using mb Cons.prems p by simp
  have pr: "\<forall>p\<in>set ps. to ! snd p < N" using Cons.prems by simp
  have IH: "\<And>s. gsm to eid cst mb ix (- 2 * int (length vs)) ps s = potential_ops.gs_steps to eid cst vs ix ps s"
    by (rule Cons.IH[OF pr])
  show ?case unfolding p s by (simp only: gsm.simps potential_ops.gs_steps.simps Let_def v IH)
qed

text \<open>One pass, edge by edge. A throw at the floor pays for the edges it skips.\<close>

fun tgs_pass :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> (nat \<times> nat) list \<Rightarrow>
    int list \<Rightarrow> bool \<Rightarrow> (int list \<times> bool) option tick" where
  "tgs_pass to eid cst mb ix fl [] lab ch = step 2 (Some (lab, ch))"
| "tgs_pass to eid cst mb ix fl ((i, e) # ps) lab ch =
     (if \<not> mb ! (to ! e) then do { _ \<leftarrow> step 6 (); tgs_pass to eid cst mb ix fl ps lab ch }
      else if lab ! i + cst ! (eid ! e) < lab ! (ix ! (to ! e)) then
        (if lab ! i + cst ! (eid ! e) < fl then do { _ \<leftarrow> step (6 * length ps + 6) (); step 2 None }
         else do {
           lab' \<leftarrow> step 6 (lab[ix ! (to ! e) := lab ! i + cst ! (eid ! e)]);
           tgs_pass to eid cst mb ix fl ps lab' True })
      else do { _ \<leftarrow> step 6 (); tgs_pass to eid cst mb ix fl ps lab ch })"

lemma tgs_pass_val [simp]: "tval (tgs_pass to eid cst mb ix fl ps lab ch) = gsm to eid cst mb ix fl ps (lab, ch)"
  by (induction to eid cst mb ix fl ps lab ch rule: tgs_pass.induct) (simp_all add: Let_def)

lemma tgs_pass_time [simp]: "ttime (tgs_pass to eid cst mb ix fl ps lab ch) = 6 * length ps + 2"
  by (induction to eid cst mb ix fl ps lab ch rule: tgs_pass.induct) simp_all

fun rgs :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow>
    int list \<Rightarrow> potential_ops.gres tick" where
  "rgs to eid cst mb ix fl es 0 lab = tret potential_ops.GMore"
| "rgs to eid cst mb ix fl es (Suc k) lab = do {
     r \<leftarrow> tgs_pass to eid cst mb ix fl es lab False;
     case r of None \<Rightarrow> tret potential_ops.GNeg
     | Some (lab', ch) \<Rightarrow> if ch then rgs to eid cst mb ix fl es k lab' else tret (potential_ops.GDone lab') }"

lemma rgs_spec:
  assumes mb: "\<And>v. v < N \<Longrightarrow> mb ! v \<longleftrightarrow> v \<in> set vs"
    and es: "\<forall>p\<in>set (potential_ops.gs_edges st vs). to ! snd p < N"
  shows "tval (rgs to eid cst mb ix (- 2 * int (length vs)) (potential_ops.gs_edges st vs) k lab) =
      potential_ops.gs_loop st to eid cst vs ix k lab"
    "ttime (rgs to eid cst mb ix (- 2 * int (length vs)) (potential_ops.gs_edges st vs) k lab) \<le>
      k * (6 * length (potential_ops.gs_edges st vs) + 2)"
proof -
  have "tval (rgs to eid cst mb ix (- 2 * int (length vs)) (potential_ops.gs_edges st vs) k lab) =
      potential_ops.gs_loop st to eid cst vs ix k lab \<and>
    ttime (rgs to eid cst mb ix (- 2 * int (length vs)) (potential_ops.gs_edges st vs) k lab) \<le>
      k * (6 * length (potential_ops.gs_edges st vs) + 2)"
  proof (induction k arbitrary: lab)
    case 0 then show ?case by (simp add: potential_ops.gs_loop.simps)
  next
    case (Suc k)
    note g = gsm_eq[OF mb es, where s = "(lab, False)" and eid = eid and cst = cst and ix = ix]
    show ?case
    proof (cases "potential_ops.gpass st to eid cst vs ix lab")
      case None
      then show ?thesis using g by (simp add: potential_ops.gs_loop.simps potential_ops.gpass_def)
    next
      case (Some r)
      obtain lab' ch where r: "r = (lab', ch)" by (cases r)
      show ?thesis using g Some Suc.IH[of lab'] unfolding r
        by (cases ch) (simp_all add: potential_ops.gs_loop.simps potential_ops.gpass_def)
    qed
  qed
  then show "tval (rgs to eid cst mb ix (- 2 * int (length vs)) (potential_ops.gs_edges st vs) k lab) =
      potential_ops.gs_loop st to eid cst vs ix k lab"
    "ttime (rgs to eid cst mb ix (- 2 * int (length vs)) (potential_ops.gs_edges st vs) k lab) \<le>
      k * (6 * length (potential_ops.gs_edges st vs) + 2)" by blast+
qed

lemma gs_edges_length: "length (potential_ops.gs_edges st vs) = sum_list (map (deg st) vs)"
proof -
  have "length (potential_ops.gs_edges st vs) = (\<Sum>i\<leftarrow>[0..<length vs]. deg st (vs ! i))"
    by (simp add: potential_ops.gs_edges_def length_concat comp_def deg_def)
  also have "map (\<lambda>i. deg st (vs ! i)) [0..<length vs] = map (deg st) vs" by (rule nth_equalityI) simp_all
  then have "(\<Sum>i\<leftarrow>[0..<length vs]. deg st (vs ! i)) = sum_list (map (deg st) vs)" by simp
  finally show ?thesis .
qed

lemma gs_edges_to:
  assumes st: "length st = Suc N" "sorted st" "st ! N = length to" and to: "\<And>e. e < length to \<Longrightarrow> to ! e < N"
    and vs: "set vs \<subseteq> {..<N}" and m: "(i, e) \<in> set (potential_ops.gs_edges st vs)"
  shows "to ! e < N"
proof -
  have i: "i < length vs" "e \<in> set (out_edges st (vs ! i))" using m by (auto simp: potential_ops.gs_edges_def)
  have x: "vs ! i < N" using vs nth_mem[OF i(1)] by blast
  have "e < st ! Suc (vs ! i)" using i(2) by (simp add: out_edges_def)
  also have "st ! Suc (vs ! i) \<le> st ! N" using st(1,2) x by (intro sorted_nth_mono) simp_all
  finally show ?thesis using to st(3) by simp
qed

lemma fold_upd_len: "length (fold (\<lambda>i a. a[f i := g i]) xs a) = length a"
  by (induction xs arbitrary: a) simp_all

lemma region_len: "length (potential_ops.region vs ix) = length ix"
  unfolding potential_ops.region_def by (rule fold_upd_len)

lemma region_out:
  "u \<notin> set vs \<Longrightarrow> length (potential_ops.region vs ix) = length ix \<and> potential_ops.region vs ix ! u = ix ! u"
proof -
  assume u: "u \<notin> set vs"
  have "length (fold (\<lambda>i a. a[vs ! i := i]) [0..<k] ix) = length ix \<and> fold (\<lambda>i a. a[vs ! i := i]) [0..<k] ix ! u = ix ! u"
    if "k \<le> length vs" for k using that
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have "vs ! k \<noteq> u" using u nth_mem[of k vs] Suc.prems by auto
    then show ?case using Suc by simp
  qed
  from this[OF order_refl] show ?thesis by (simp add: potential_ops.region_def)
qed

text \<open>The trial. The floor \<open>-2n\<close> and the number of passes are computed once; marking, indexing
  and the edge list are the loops above.\<close>

definition rtrial :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow>
    (potential_ops.gres \<times> bool list \<times> nat list) tick" where
  rtrial_flat: "rtrial st to eid cst vs mb ix = do {
     _ \<leftarrow> step (length vs) ();
     n \<leftarrow> step 1 (length vs);
     mb1 \<leftarrow> tfoldl 2 (\<lambda>v a. a[v := True]) vs mb;
     ix1 \<leftarrow> tix_region vs ix;
     es \<leftarrow> tgs_edges st vs 0 (length vs);
     l0 \<leftarrow> step (n + 1) (replicate n 0);
     fl \<leftarrow> step 0 (- 2 * int n);
     k \<leftarrow> step 0 (if n \<le> 16 then n else 2);
     r \<leftarrow> rgs to eid cst mb1 ix1 fl es k l0;
     mb2 \<leftarrow> tfoldl 2 (\<lambda>v a. a[v := False]) vs mb1;
     ix2 \<leftarrow> tix_reset vs ix1;
     tret (r, mb2, ix2) }"

lemma rtrial_def: "rtrial st to eid cst vs mb ix = do {
     _ \<leftarrow> step (length vs) ();
     n \<leftarrow> step 1 (length vs);
     mb1 \<leftarrow> step (2 * length vs + 1) (fold (\<lambda>v a. a[v := True]) vs mb);
     ix1 \<leftarrow> do { _ \<leftarrow> step 0 ix; step (2 * length vs + 1) (potential_ops.region vs ix) };
     es \<leftarrow> step (2 * length vs + 2 * length (potential_ops.gs_edges st vs) + 1) (potential_ops.gs_edges st vs);
     l0 \<leftarrow> step (n + 1) (replicate n 0);
     fl \<leftarrow> step 0 (- 2 * int n);
     k \<leftarrow> step 0 (if n \<le> 16 then n else 2);
     r \<leftarrow> rgs to eid cst mb1 ix1 fl es k l0;
     mb2 \<leftarrow> step (2 * length vs + 1) (fold (\<lambda>v a. a[v := False]) vs mb1);
     ix2 \<leftarrow> do { _ \<leftarrow> step 0 ix1; step (2 * length vs + 1) (fold (\<lambda>v a. a[v := 0]) vs ix1) };
     tret (r, mb2, ix2) }"
  unfolding rtrial_flat tfoldl_bool tix_region_eq tgs_edges_gs tix_reset_eq ..

theorem rtrial_spec:
  fixes eid :: "nat list" and cst :: "int list"
  assumes st: "length st = Suc N" "sorted st" "st ! N = length to" and to: "\<And>e. e < length to \<Longrightarrow> to ! e < N"
    and vs: "distinct vs" "set vs \<subseteq> {..<N}"
  defines "x \<equiv> rtrial st to eid cst vs (replicate N False) (replicate N 0)"
  shows "tval x = (trial_region N st to eid cst vs, replicate N False, replicate N 0)"
    "ttime x \<le> 100 * (length vs + sum_list (map (deg st) vs) + 1)"
proof -
  let ?n = "length vs" and ?es = "potential_ops.gs_edges st vs"
  let ?mb1 = "fold (\<lambda>v a. a[v := True]) vs (replicate N False)"
  let ?ix1 = "potential_ops.region vs (replicate N (0::nat))"
  note M1 = fold_mark[of "replicate N False" N vs True, OF _ vs(2)]
  have mb: "\<And>v. v < N \<Longrightarrow> ?mb1 ! v \<longleftrightarrow> v \<in> set vs" using M1 by simp
  have es: "\<forall>p\<in>set ?es. to ! snd p < N" using gs_edges_to[OF st to vs(2)] by auto
  let ?k = "if ?n \<le> 16 then ?n else 2"
  note G = rgs_spec[where st = st and to = to and eid = eid and cst = cst and ix = ?ix1 and k = ?k and lab = "replicate ?n 0",
      OF mb es]
  have mb2: "fold (\<lambda>v a. a[v := False]) vs ?mb1 = replicate N False"
  proof (rule nth_equalityI)
    note M2 = fold_mark[of ?mb1 N vs False, OF conjunct1[OF M1] vs(2)]
    show "length (fold (\<lambda>v a. a[v := False]) vs ?mb1) = length (replicate N False)" using M1 M2 by simp
    fix u assume "u < length (fold (\<lambda>v a. a[v := False]) vs ?mb1)"
    then show "fold (\<lambda>v a. a[v := False]) vs ?mb1 ! u = replicate N False ! u" using M1 M2 by auto
  qed
  have ix2: "fold (\<lambda>v a. a[v := 0]) vs ?ix1 = replicate N 0"
  proof (rule nth_equalityI)
    have l1: "length ?ix1 = N" by (simp add: region_len)
    note M2 = fold_mark[of ?ix1 N vs 0, OF l1 vs(2)]
    show "length (fold (\<lambda>v a. a[v := 0]) vs ?ix1) = length (replicate N (0::nat))" using M2 by simp
    fix u assume "u < length (fold (\<lambda>v a. a[v := 0]) vs ?ix1)"
    then have u: "u < N" using M2 by simp
    show "fold (\<lambda>v a. a[v := 0]) vs ?ix1 ! u = replicate N 0 ! u"
      using M2 u region_out[of u vs "replicate N 0"] by auto
  qed
  have tr: "trial_region N st to eid cst vs = potential_ops.gs_loop st to eid cst vs ?ix1 ?k (replicate ?n 0)"
    by (simp add: trial_region_def)
  show "tval x = (trial_region N st to eid cst vs, replicate N False, replicate N 0)"
    unfolding x_def rtrial_def using G(1) mb2 ix2 tr by (simp del: rgs.simps split del: if_split cong: if_cong)
  have kk: "?k \<le> 16" by simp
  define R where "R = ttime (rgs to eid cst ?mb1 ?ix1 (- 2 * int ?n) ?es ?k (replicate ?n 0))"
  have r: "R \<le> 16 * (6 * length ?es + 2)"
    unfolding R_def using G(2) mult_le_mono1[OF kk] by (meson order_trans)
  have t: "ttime x = (?n + 1) + (2 * ?n + 1) + (2 * ?n + 1) + (2 * ?n + 2 * length ?es + 1) + (?n + 1) +
      R + (2 * ?n + 1) + (2 * ?n + 1)"
    unfolding R_def x_def rtrial_def by (simp del: rgs.simps split del: if_split cong: if_cong)
  show "ttime x \<le> 100 * (length vs + sum_list (map (deg st) vs) + 1)"
  proof -
    have "ttime x \<le> 12 * ?n + 98 * length ?es + 39" using r t by simp
    also have "\<dots> \<le> 100 * (?n + length ?es + 1)" by simp
    finally show ?thesis unfolding gs_edges_length .
  qed
qed

subsection \<open>Sorting labels by bucket\<close>

text \<open>Labels of a region of \<open>n\<close> vertices lie in \<open>[-2n, 0]\<close>, so one pass over \<open>2n+1\<close>
  buckets sorts them.\<close>

definition bsort :: "nat \<Rightarrow> (nat \<times> int) list \<Rightarrow> (nat \<times> int) list" where
  "bsort m xs = concat (fold (\<lambda>x b. b[nat (snd x + int m) := x # b ! nat (snd x + int m)]) xs (replicate (Suc m) []))"

lemma mset_concat_push:
  assumes "k < length b"
  shows "mset (concat (b[k := x # b ! k])) = mset (concat b) + {#x#}"
proof -
  have b: "b = take k b @ b ! k # drop (Suc k) b" using assms by (rule id_take_nth_drop)
  have u: "b[k := x # b ! k] = take k b @ (x # b ! k) # drop (Suc k) b" using assms by (rule upd_conv_take_nth_drop)
  show ?thesis by (subst (2) b, subst u) simp
qed

lemma sorted_buckets:
  "(\<forall>j<length b. \<forall>y\<in>set (b ! j). snd y = int j - c) \<Longrightarrow> sorted (map snd (concat (b :: ('a \<times> int) list list)))"
proof (induction b rule: rev_induct)
  case Nil then show ?case by simp
next
  case (snoc z b)
  have ib: "\<forall>j<length b. \<forall>y\<in>set (b ! j). snd y = int j - c" using snoc.prems by (simp add: nth_append)
  have iz: "\<forall>y\<in>set z. snd y = int (length b) - c" using snoc.prems[rule_format, of "length b"] by simp
  have lt: "snd y < int (length b) - c" if "y \<in> set (concat b)" for y
  proof -
    have "y \<in> \<Union> (set ` set b)" using that by (simp only: set_concat)
    then obtain zz where zz: "zz \<in> set b" "y \<in> set zz" by blast
    then obtain j where j: "j < length b" "y \<in> set (b ! j)" by (metis in_set_conv_nth)
    then show ?thesis using ib by fastforce
  qed
  have sz: "sorted (map snd z)" using iz by (induction z) auto
  have cross: "\<forall>x\<in>set (map snd (concat b)). \<forall>y\<in>set (map snd z). x \<le> y"
  proof (intro ballI)
    fix x y assume x: "x \<in> set (map snd (concat b))" and y: "y \<in> set (map snd z)"
    obtain p where p: "p \<in> set (concat b)" "x = snd p" using x by auto
    obtain q where q: "q \<in> set z" "y = snd q" using y by auto
    show "x \<le> y" using lt[OF p(1)] iz q p by auto
  qed
  show ?case using snoc.IH[OF ib] sz cross by (simp only: concat_append concat.simps append_Nil2 map_append sorted_append)
qed

lemma bsort_fold:
  fixes m :: nat and xs :: "(nat \<times> int) list"
  defines "F \<equiv> \<lambda>x b. b[nat (snd x + int m) := x # b ! nat (snd x + int m)]"
  assumes r: "\<forall>x\<in>set xs. - int m \<le> snd x \<and> snd x \<le> 0"
  shows "length b = Suc m \<Longrightarrow> (\<forall>j<Suc m. \<forall>y\<in>set (b ! j). snd y = int j - int m) \<Longrightarrow>
    length (fold F xs b) = Suc m \<and> (\<forall>j<Suc m. \<forall>y\<in>set (fold F xs b ! j). snd y = int j - int m) \<and>
    mset (concat (fold F xs b)) = mset (concat b) + mset xs"
  using r
proof (induction xs arbitrary: b)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  let ?k = "nat (snd x + int m)"
  have k: "?k < Suc m" "snd x = int ?k - int m" using Cons.prems(3) by auto
  have l: "length (F x b) = Suc m" using Cons.prems(1) by (simp add: F_def)
  have i: "\<forall>j<Suc m. \<forall>y\<in>set (F x b ! j). snd y = int j - int m"
  proof (intro allI impI ballI)
    fix j y assume j: "j < Suc m" and y: "y \<in> set (F x b ! j)"
    show "snd y = int j - int m"
    proof (cases "j = ?k")
      case True
      then have "y = x \<or> y \<in> set (b ! j)" using y k(1) Cons.prems(1) by (simp add: F_def)
      then show ?thesis using Cons.prems(2) j k(2) True by blast
    next
      case False
      then have "y \<in> set (b ! j)" using y by (simp add: F_def)
      then show ?thesis using Cons.prems(2) j by blast
    qed
  qed
  have ms: "mset (concat (F x b)) = mset (concat b) + {#x#}"
    unfolding F_def by (rule mset_concat_push) (use k Cons.prems(1) in simp)
  have r': "\<forall>x\<in>set xs. - int m \<le> snd x \<and> snd x \<le> 0" using Cons.prems(3) by simp
  note IH = Cons.IH[OF l i r']
  have fx: "fold F (x # xs) b = fold F xs (F x b)" by simp
  show ?case unfolding fx using IH ms by simp
qed

lemma bsort_spec:
  assumes "\<forall>x\<in>set xs. - int m \<le> snd x \<and> snd x \<le> 0"
  shows "mset (bsort m xs) = mset xs" "sorted (map snd (bsort m xs))"
proof -
  have b0: "length (replicate (Suc m) ([] :: (nat \<times> int) list)) = Suc m"
    "\<forall>j<Suc m. \<forall>y\<in>set (replicate (Suc m) ([] :: (nat \<times> int) list) ! j). snd y = int j - int m"
    by (simp_all del: replicate_Suc)
  note F = bsort_fold[OF assms b0]
  have c0: "concat (replicate (Suc m) ([] :: (nat \<times> int) list)) = []" by (simp del: replicate_Suc)
  show "mset (bsort m xs) = mset xs" using F c0 by (simp add: bsort_def del: replicate_Suc)
  let ?b = "fold (\<lambda>x b. b[nat (snd x + int m) := x # b ! nat (snd x + int m)]) xs (replicate (Suc m) [])"
  have F1: "length ?b = Suc m" and F2: "\<forall>j<Suc m. \<forall>y\<in>set (?b ! j). snd y = int j - int m"
    using F by blast+
  show "sorted (map snd (bsort m xs))" unfolding bsort_def
    apply (rule sorted_buckets[of _ "int m"]) unfolding F1 using F2 by blast
qed

subsection \<open>Squeezing in any tie order\<close>

lemma squeeze_ties:
  assumes "sorted S" "i < length S" "j < length S" "S ! i = S ! j"
  shows "squeeze S ! i = squeeze S ! j"
proof (cases "i \<le> j")
  case True
  have g: "squeeze S ! j - squeeze S ! i \<le> S ! j - S ! i" "min 2 (S ! j - S ! i) \<le> squeeze S ! j - squeeze S ! i"
    using squeeze_gaps[OF assms(1) True assms(3)] by blast+
  have "S ! j - S ! i = 0" using assms(4) by simp
  then show ?thesis using g by linarith
next
  case False
  then have ji: "j \<le> i" by simp
  have g: "squeeze S ! i - squeeze S ! j \<le> S ! i - S ! j" "min 2 (S ! i - S ! j) \<le> squeeze S ! i - squeeze S ! j"
    using squeeze_gaps[OF assms(1) ji assms(2)] by blast+
  have "S ! i - S ! j = 0" using assms(4) by simp
  then show ?thesis using g by linarith
qed

lemma fold_write:
  assumes "distinct (map fst xs)" "k < length xs" "length Q = length xs" "\<forall>x\<in>set xs. fst x < length a"
  shows "fold (\<lambda>(x, q) a. a[fst x := q]) (zip xs Q) a ! fst (xs ! k) = Q ! k \<and>
    length (fold (\<lambda>(x, q) a. a[fst x := q]) (zip xs Q) a) = length a"
  using assms
proof (induction xs arbitrary: Q a k)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain q Q' where Q: "Q = q # Q'" using Cons.prems(3) by (cases Q) auto
  have d: "distinct (map fst xs)" "fst x \<notin> set (map fst xs)" using Cons.prems(1) by simp_all
  have a: "\<forall>y\<in>set xs. fst y < length (a[fst x := q])" using Cons.prems(4) by simp
  have lq: "length Q' = length xs" using Cons.prems(3) Q by simp
  have keep: "fold (\<lambda>(x, q) a. a[fst x := q]) (zip xs Q') b ! u = b ! u \<and>
      length (fold (\<lambda>(x, q) a. a[fst x := q]) (zip xs Q') b) = length b"
    if "u \<notin> set (map fst xs)" for u b
    using that lq
  proof (induction xs arbitrary: Q' b)
    case Nil then show ?case by simp
  next
    case (Cons y ys)
    obtain q' Q'' where Q': "Q' = q' # Q''" using Cons.prems(2) by (cases Q') auto
    have "fst y \<noteq> u" using Cons.prems(1) by auto
    then show ?case using Cons.IH[of Q'' "b[fst y := q']"] Cons.prems Q' by simp
  qed
  show ?case
  proof (cases k)
    case 0
    then show ?thesis using keep[OF d(2), of "a[fst x := q]"] Q Cons.prems(4) by simp
  next
    case (Suc k')
    have k': "k' < length xs" using Cons.prems(2) Suc by simp
    show ?thesis using Cons.IH[OF d(1) k' lq a] Q Suc by simp
  qed
qed

text \<open>A list of the vertices of \<open>W\<close> with their labels, sorted by label in any tie order, gives
  \<open>squeeze_labels\<close> of the labels of \<open>W\<close> in the order of \<open>W\<close>.\<close>

definition sq_one :: "int list \<Rightarrow> (nat \<times> int) list \<Rightarrow> nat list \<Rightarrow> int list \<times> int list" where
  "sq_one sq TW W = (let sq' = fold (\<lambda>(p, q) a. a[fst p := q]) (zip TW (squeeze (map snd TW))) sq
     in (map ((!) sq') W, sq'))"

lemma sq_one_spec:
  fixes h :: "nat \<Rightarrow> int"
  assumes W: "distinct W" and TW: "distinct (map fst TW)" "set (map fst TW) = set W" "\<forall>p\<in>set TW. snd p = h (fst p)"
    "sorted (map snd TW)" and sq: "\<forall>v\<in>set W. v < length sq"
  shows "fst (sq_one sq TW W) = squeeze_labels (map h W)" "length (snd (sq_one sq TW W)) = length sq"
proof -
  let ?zs = "map h W"
  let ?p = "sort_key ((!) ?zs) [0..<length ?zs]"
  let ?S = "map snd TW"
  let ?sq = "fold (\<lambda>(p, q) a. a[fst p := q]) (zip TW (squeeze ?S)) sq"
  note pp = squeeze_labels_perm[where zs = ?zs]
  have mW: "mset (map fst TW) = mset W" using set_eq_iff_mset_eq_distinct[OF TW(1) W] TW(2) by blast
  have S1: "?S = map h (map fst TW)" using TW(3) by (induction TW) auto
  have mS: "mset ?S = mset ?zs" unfolding S1 using mW by (metis mset_map)
  have Ssort: "sort ?zs = ?S" using properties_for_sort[OF mS TW(4)] .
  have mp: "mset (map ((!) ?zs) ?p) = mset ?zs"
  proof -
    have "mset ?p = mset [0..<length ?zs]" by simp
    then have "mset (map ((!) ?zs) ?p) = mset (map ((!) ?zs) [0..<length ?zs])" by (metis mset_map)
    also have "map ((!) ?zs) [0..<length ?zs] = ?zs" by (rule nth_equalityI) simp_all
    finally show ?thesis .
  qed
  have Psort: "sort ?zs = map ((!) ?zs) ?p" using properties_for_sort[OF mp pp(4)] .
  have SP: "?S = map ((!) ?zs) ?p" using Ssort Psort by simp
  have sqS: "sorted ?S" by (rule TW(4))
  have lS: "length ?S = length W" using mS by (metis size_mset length_map)
  have lwrite: "\<forall>x\<in>set TW. fst x < length sq" using sq TW(2) by auto
  have ltw: "length TW = length W" using lS by simp
  show "length (snd (sq_one sq TW W)) = length sq"
  proof (cases "TW = []")
    case True then show ?thesis by (simp add: sq_one_def)
  next
    case False
    then have "0 < length TW" by simp
    then show ?thesis using fold_write[OF TW(1) _ _ lwrite, of 0 "squeeze ?S"] by (simp add: sq_one_def Let_def)
  qed
  show "fst (sq_one sq TW W) = squeeze_labels (map h W)"
  proof (rule nth_equalityI)
    show "length (fst (sq_one sq TW W)) = length (squeeze_labels (map h W))" by (simp add: sq_one_def Let_def)
    fix i assume "i < length (fst (sq_one sq TW W))"
    then have i: "i < length W" by (simp add: sq_one_def Let_def)
    have "W ! i \<in> set (map fst TW)" using TW(2) nth_mem[OF i] by simp
    then obtain k where k: "k < length TW" "fst (TW ! k) = W ! i" by (auto simp: in_set_conv_nth)
    have wr: "?sq ! (W ! i) = squeeze ?S ! k" using fold_write[OF TW(1) k(1) _ lwrite, of "squeeze ?S"] k(2) by simp
    have Sk: "?S ! k = h (W ! i)" using TW(3) nth_mem[OF k(1)] k by auto
    have ip: "index ?p i < length ?p" "?p ! index ?p i = i" using pp(5)[of i] i by simp_all
    have Si: "?S ! index ?p i = h (W ! i)" using ip SP i by simp
    have ki: "k < length ?S" "index ?p i < length ?S" using k(1) ip(1) pp(3) lS by simp_all
    have "squeeze ?S ! k = squeeze ?S ! index ?p i" by (rule squeeze_ties[OF sqS ki]) (use Sk Si in simp)
    then have "?sq ! (W ! i) = squeeze (map ((!) ?zs) ?p) ! index ?p i" using wr SP by simp
    also have "\<dots> = squeeze_labels ?zs ! i" using squeeze_labels_nth[of i ?zs] i by simp
    finally show "fst (sq_one sq TW W) ! i = squeeze_labels (map h W) ! i" using i by (simp add: sq_one_def Let_def)
  qed
qed

subsection \<open>Restricting several sources to several targets\<close>

text \<open>
  A target \<open>(s, W)\<close> asks for the labels of source \<open>s\<close> restricted to \<open>W\<close> and squeezed.
  Every source is sorted by label once. The targets of a source register in a list per vertex;
  one pass over the sorted source hands each vertex to the targets that hold it, so every
  target receives its vertices sorted by label. Targets of one source may overlap.
\<close>

lemma fold_cons_at:
  "distinct xs \<Longrightarrow> set xs \<subseteq> {..<length a} \<Longrightarrow> length (fold (\<lambda>x a. a[x := y # a ! x]) xs a) = length a \<and>
    (\<forall>i<length a. fold (\<lambda>x a. a[x := y # a ! x]) xs a ! i = (if i \<in> set xs then y # a ! i else a ! i))"
proof (induction xs arbitrary: a)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have l: "length (a[x := y # a ! x]) = length a" "set xs \<subseteq> {..<length (a[x := y # a ! x])}" "distinct xs"
    "x \<notin> set xs" "x < length a" using Cons.prems by auto
  note IH = Cons.IH[OF l(3,2)]
  have "fold (\<lambda>x a. a[x := y # a ! x]) (x # xs) a ! i = (if i \<in> set (x # xs) then y # a ! i else a ! i)"
    if "i < length a" for i
    using IH that l(1,4,5) by (cases "i = x") auto
  then show ?case using IH l(1) by simp
qed

definition groups :: "nat \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> nat list list" where
  "groups ns tg = fold (\<lambda>j g. g[fst (tg ! j) := j # g ! fst (tg ! j)]) [0..<length tg] (replicate ns [])"

lemma groups_nth:
  assumes "\<forall>j<length tg. fst (tg ! j) < ns"
  shows "length (groups ns tg) = ns" "\<And>s. s < ns \<Longrightarrow> groups ns tg ! s = rev (filter (\<lambda>j. fst (tg ! j) = s) [0..<length tg])"
proof -
  let ?G = "\<lambda>k. fold (\<lambda>j g. g[fst (tg ! j) := j # g ! fst (tg ! j)]) [0..<k] (replicate ns [])"
  have "length (?G k) = ns \<and> (\<forall>s<ns. ?G k ! s = rev (filter (\<lambda>j. fst (tg ! j) = s) [0..<k]))" if "k \<le> length tg" for k
    using that
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have f: "fst (tg ! k) < ns" using assms Suc.prems by simp
    have "?G (Suc k) = (?G k)[fst (tg ! k) := k # ?G k ! fst (tg ! k)]" by simp
    then show ?case using Suc f by (auto simp: nth_list_update)
  qed
  from this[OF order_refl] show "length (groups ns tg) = ns"
    "\<And>s. s < ns \<Longrightarrow> groups ns tg ! s = rev (filter (\<lambda>j. fst (tg ! j) = s) [0..<length tg])"
    by (simp_all add: groups_def)
qed

definition reg_tg :: "(nat \<times> nat list) list \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "reg_tg tg js mb = fold (\<lambda>j mb. fold (\<lambda>v mb. mb[v := j # mb ! v]) (snd (tg ! j)) mb) js mb"

definition unreg_tg :: "(nat \<times> nat list) list \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "unreg_tg tg js mb = fold (\<lambda>j mb. fold (\<lambda>v mb. mb[v := []]) (snd (tg ! j)) mb) js mb"

definition push_src :: "nat list list \<Rightarrow> (nat \<times> int) list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> (nat \<times> int) list list" where
  "push_src mb T bk = fold (\<lambda>p bk. fold (\<lambda>j bk. bk[j := p # bk ! j]) (mb ! fst p) bk) T bk"

lemma reg_tg_nth:
  assumes "\<forall>j\<in>set js. distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<length mb}"
  shows "length (reg_tg tg js mb) = length mb \<and>
    (\<forall>u<length mb. reg_tg tg js mb ! u = rev (filter (\<lambda>j. u \<in> set (snd (tg ! j))) js) @ mb ! u)"
  using assms unfolding reg_tg_def
proof (induction js arbitrary: mb)
  case Nil then show ?case by simp
next
  case (Cons j js)
  let ?m1 = "fold (\<lambda>v mb. mb[v := j # mb ! v]) (snd (tg ! j)) mb"
  note F = fold_cons_at[of "snd (tg ! j)" mb j]
  have F': "length ?m1 = length mb \<and> (\<forall>i<length mb. ?m1 ! i = (if i \<in> set (snd (tg ! j)) then j # mb ! i else mb ! i))"
    using F Cons.prems by simp
  have pr: "\<forall>j\<in>set js. distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<length ?m1}" using Cons.prems F' by simp
  note IH = Cons.IH[OF pr]
  show ?case using IH F' by auto
qed

lemma unreg_tg_nth:
  assumes "\<forall>j\<in>set js. set (snd (tg ! j)) \<subseteq> {..<length mb}"
  shows "length (unreg_tg tg js mb) = length mb \<and>
    (\<forall>u<length mb. unreg_tg tg js mb ! u = (if \<exists>j\<in>set js. u \<in> set (snd (tg ! j)) then [] else mb ! u))"
  using assms unfolding unreg_tg_def
proof (induction js arbitrary: mb)
  case Nil then show ?case by simp
next
  case (Cons j js)
  let ?m1 = "fold (\<lambda>v mb. mb[v := []]) (snd (tg ! j)) mb"
  have F: "length ?m1 = length mb \<and> (\<forall>u<length mb. ?m1 ! u = (if u \<in> set (snd (tg ! j)) then [] else mb ! u))"
    using fold_mark[of mb "length mb" "snd (tg ! j)" "[]"] Cons.prems by simp
  have pr: "\<forall>j\<in>set js. set (snd (tg ! j)) \<subseteq> {..<length ?m1}" using Cons.prems F by simp
  note IH = Cons.IH[OF pr]
  show ?case using IH F by auto
qed

lemma push_src_nth:
  assumes "\<forall>p\<in>set T. distinct (mb ! fst p) \<and> set (mb ! fst p) \<subseteq> {..<length bk}"
  shows "length (push_src mb T bk) = length bk \<and>
    (\<forall>i<length bk. push_src mb T bk ! i = rev (filter (\<lambda>p. i \<in> set (mb ! fst p)) T) @ bk ! i)"
  using assms unfolding push_src_def
proof (induction T arbitrary: bk)
  case Nil then show ?case by simp
next
  case (Cons p T)
  let ?b1 = "fold (\<lambda>j bk. bk[j := p # bk ! j]) (mb ! fst p) bk"
  have F: "length ?b1 = length bk \<and> (\<forall>i<length bk. ?b1 ! i = (if i \<in> set (mb ! fst p) then p # bk ! i else bk ! i))"
    using fold_cons_at[of "mb ! fst p" bk p] Cons.prems by simp
  have pr: "\<forall>p\<in>set T. distinct (mb ! fst p) \<and> set (mb ! fst p) \<subseteq> {..<length ?b1}" using Cons.prems F by simp
  note IH = Cons.IH[OF pr]
  show ?case using IH F by auto
qed

definition dist_all :: "(nat \<times> int) list list \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow>
    (nat \<times> int) list list \<times> nat list list" where
  "dist_all Ts tg gr mb = fold (\<lambda>s (bk, mb). let mb1 = reg_tg tg (gr ! s) mb in
     (push_src mb1 (Ts ! s) bk, unreg_tg tg (gr ! s) mb1)) [0..<length Ts] (replicate (length tg) [], mb)"

lemma dist_all_spec:
  assumes tg: "\<forall>j<length tg. fst (tg ! j) < length Ts \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}"
    and Ts: "\<forall>s<length Ts. \<forall>p\<in>set (Ts ! s). fst p < N"
  shows "snd (dist_all Ts tg (groups (length Ts) tg) (replicate N [])) = replicate N []"
    "length (fst (dist_all Ts tg (groups (length Ts) tg) (replicate N []))) = length tg"
    "\<And>j. j < length tg \<Longrightarrow> fst (dist_all Ts tg (groups (length Ts) tg) (replicate N [])) ! j =
       rev (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (Ts ! fst (tg ! j)))"
proof -
  let ?gr = "groups (length Ts) tg"
  have g0: "\<forall>j<length tg. fst (tg ! j) < length Ts" using tg by blast
  note G = groups_nth[OF g0]
  let ?st = "\<lambda>s (bk, mb). let mb1 = reg_tg tg (?gr ! s) mb in (push_src mb1 (Ts ! s) bk, unreg_tg tg (?gr ! s) mb1)"
  let ?R = "\<lambda>k. fold ?st [0..<k] (replicate (length tg) [], replicate N [])"
  have inv: "snd (?R k) = replicate N [] \<and> length (fst (?R k)) = length tg \<and>
    (\<forall>j<length tg. fst (?R k) ! j = (if fst (tg ! j) < k then rev (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (Ts ! fst (tg ! j))) else []))"
    if "k \<le> length Ts" for k using that
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have kl: "k < length Ts" using Suc.prems by simp
    note IH = Suc.IH[OF less_imp_le[OF kl]]
    obtain bk where bk: "fst (?R k) = bk" by blast
    have Rk: "?R k = (bk, replicate N [])" by (rule prod_eqI) (use IH bk in simp_all)
    have gk: "?gr ! k = rev (filter (\<lambda>j. fst (tg ! j) = k) [0..<length tg])" using G(2)[OF kl] .
    have gks: "set (?gr ! k) = {j. j < length tg \<and> fst (tg ! j) = k}" "distinct (?gr ! k)" using gk by auto
    let ?m1 = "reg_tg tg (?gr ! k) (replicate N [])"
    have rp: "\<forall>j\<in>set (?gr ! k). distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<length (replicate N ([]::nat list))}"
      using tg gks(1) by auto
    note M1 = reg_tg_nth[OF rp]
    have m1: "\<And>u. u < N \<Longrightarrow> ?m1 ! u = rev (filter (\<lambda>j. u \<in> set (snd (tg ! j))) (?gr ! k))" using M1 by simp
    have lb: "length bk = length tg" using IH bk by simp
    have pp: "\<forall>p\<in>set (Ts ! k). distinct (?m1 ! fst p) \<and> set (?m1 ! fst p) \<subseteq> {..<length bk}"
    proof
      fix p assume p: "p \<in> set (Ts ! k)"
      have pN: "fst p < N" using Ts kl p by blast
      show "distinct (?m1 ! fst p) \<and> set (?m1 ! fst p) \<subseteq> {..<length bk}"
        using m1[OF pN] gks lb by auto
    qed
    note P = push_src_nth[OF pp]
    have up: "\<forall>j\<in>set (?gr ! k). set (snd (tg ! j)) \<subseteq> {..<length ?m1}" using tg gks(1) M1 by auto
    note U = unreg_tg_nth[OF up]
    have s1: "?R (Suc k) = ?st k (?R k)" by (simp only: upt_Suc_append[OF le0] fold_append comp_apply fold.simps id_apply)
    have step: "?R (Suc k) = (push_src ?m1 (Ts ! k) bk, unreg_tg tg (?gr ! k) ?m1)"
      unfolding s1 Rk by (simp only: Let_def prod.case)
    have mb': "unreg_tg tg (?gr ! k) ?m1 = replicate N []"
    proof (rule nth_equalityI)
      show "length (unreg_tg tg (?gr ! k) ?m1) = length (replicate N ([]::nat list))" using U M1 by simp
      fix u assume "u < length (unreg_tg tg (?gr ! k) ?m1)"
      then have u: "u < N" using U M1 by simp
      show "unreg_tg tg (?gr ! k) ?m1 ! u = replicate N [] ! u"
        using U M1 m1[OF u] u by (auto simp: filter_empty_conv)
    qed
    have bk': "push_src ?m1 (Ts ! k) bk ! j = (if fst (tg ! j) < Suc k then
        rev (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (Ts ! fst (tg ! j))) else [])" if j: "j < length tg" for j
    proof -
      have e: "push_src ?m1 (Ts ! k) bk ! j = rev (filter (\<lambda>p. j \<in> set (?m1 ! fst p)) (Ts ! k)) @ bk ! j"
        using P j lb by simp
      have mem: "j \<in> set (?m1 ! fst p) \<longleftrightarrow> fst (tg ! j) = k \<and> fst p \<in> set (snd (tg ! j))" if "p \<in> set (Ts ! k)" for p
      proof -
        have pN: "fst p < N" using Ts kl that by blast
        show ?thesis using m1[OF pN] gks(1) j by auto
      qed
      have fe: "filter (\<lambda>p. j \<in> set (?m1 ! fst p)) (Ts ! k) =
          (if fst (tg ! j) = k then filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (Ts ! k) else [])"
        using mem by (auto intro: filter_cong simp: filter_empty_conv)
      have old: "bk ! j = (if fst (tg ! j) < k then rev (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (Ts ! fst (tg ! j))) else [])"
        using IH bk j by simp
      show ?thesis
      proof (cases "fst (tg ! j) = k")
        case True
        then show ?thesis unfolding e fe old by simp
      next
        case False
        then have "fst (tg ! j) < k \<longleftrightarrow> fst (tg ! j) < Suc k" by auto
        then show ?thesis unfolding e fe old using False by simp
      qed
    qed
    show ?case unfolding step using mb' P lb bk' by simp
  qed
  note I = inv[OF order_refl]
  show "snd (dist_all Ts tg ?gr (replicate N [])) = replicate N []"
    "length (fst (dist_all Ts tg ?gr (replicate N []))) = length tg"
    using I by (simp_all add: dist_all_def)
  fix j assume j: "j < length tg"
  show "fst (dist_all Ts tg ?gr (replicate N [])) ! j = rev (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (Ts ! fst (tg ! j)))"
    using I j g0 by (simp add: dist_all_def)
qed

definition srt :: "nat list \<times> int list \<Rightarrow> (nat \<times> int) list" where
  "srt z = bsort (2 * length (fst z)) (zip (fst z) (snd z))"

lemma srt_spec:
  assumes d: "distinct (fst z)" and l: "length (snd z) = length (fst z)"
    and r: "\<forall>y\<in>set (snd z). - 2 * int (length (fst z)) \<le> y \<and> y \<le> 0"
  shows "distinct (map fst (srt z))" "set (map fst (srt z)) = set (fst z)" "sorted (map snd (srt z))"
    "\<forall>p\<in>set (srt z). snd p = snd z ! index (fst z) (fst p)"
proof -
  have r': "\<forall>x\<in>set (zip (fst z) (snd z)). - int (2 * length (fst z)) \<le> snd x \<and> snd x \<le> 0"
    using r by (auto dest: set_zip_rightD)
  note B = bsort_spec[OF r']
  have m: "mset (srt z) = mset (zip (fst z) (snd z))" using B(1) by (simp add: srt_def)
  have mf: "mset (map fst (srt z)) = mset (fst z)"
  proof -
    have "mset (map fst (srt z)) = mset (map fst (zip (fst z) (snd z)))" using m by (metis mset_map)
    also have "map fst (zip (fst z) (snd z)) = fst z" using l by simp
    finally show ?thesis .
  qed
  show "distinct (map fst (srt z))" using mset_eq_imp_distinct_iff[OF mf] d by simp
  show "set (map fst (srt z)) = set (fst z)" using mf by (metis set_mset_mset)
  show "sorted (map snd (srt z))" using B(2) by (simp add: srt_def)
  show "\<forall>p\<in>set (srt z). snd p = snd z ! index (fst z) (fst p)"
  proof
    fix p assume "p \<in> set (srt z)"
    then have "p \<in> set (zip (fst z) (snd z))" using m by (metis set_mset_mset)
    then obtain k where k: "k < length (fst z)" "p = (fst z ! k, snd z ! k)" using l by (auto simp: in_set_zip)
    then show "snd p = snd z ! index (fst z) (fst p)" using d by (simp add: index_nth_id)
  qed
qed

primrec sq_all :: "int list \<Rightarrow> ((nat \<times> int) list \<times> nat list) list \<Rightarrow> (nat list \<times> int list) list \<times> int list" where
  "sq_all sq [] = ([], sq)"
| "sq_all sq (x # xs) = (let r = sq_one sq (fst x) (snd x); t = sq_all (snd r) xs in ((snd x, fst r) # fst t, snd t))"

lemma sq_all_spec:
  "(\<forall>i<length xs. \<forall>a. length a = n \<longrightarrow> fst (sq_one a (fst (xs ! i)) (snd (xs ! i))) = rs ! i \<and>
      length (snd (sq_one a (fst (xs ! i)) (snd (xs ! i)))) = n) \<Longrightarrow> length rs = length xs \<Longrightarrow> length sq = n \<Longrightarrow>
    fst (sq_all sq xs) = map2 (\<lambda>x r. (snd x, r)) xs rs \<and> length (snd (sq_all sq xs)) = n"
proof (induction xs arbitrary: rs sq)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain r rs' where rs: "rs = r # rs'" using Cons.prems(2) by (cases rs) auto
  have h0: "fst (sq_one sq (fst x) (snd x)) = r" "length (snd (sq_one sq (fst x) (snd x))) = n"
    using Cons.prems(1)[rule_format, of 0 sq] Cons.prems(3) rs by simp_all
  have pr: "\<forall>i<length xs. \<forall>a. length a = n \<longrightarrow> fst (sq_one a (fst (xs ! i)) (snd (xs ! i))) = rs' ! i \<and>
      length (snd (sq_one a (fst (xs ! i)) (snd (xs ! i)))) = n"
  proof (intro allI impI)
    fix i and a :: "int list" assume i: "i < length xs" and a: "length a = n"
    show "fst (sq_one a (fst (xs ! i)) (snd (xs ! i))) = rs' ! i \<and> length (snd (sq_one a (fst (xs ! i)) (snd (xs ! i)))) = n"
      using Cons.prems(1)[rule_format, of "Suc i" a] i a rs by simp
  qed
  note IH = Cons.IH[OF pr _ h0(2)]
  show ?case using IH Cons.prems(2) rs h0(1) by (simp add: Let_def)
qed


subsection \<open>Loops of the restrictions\<close>

text \<open>Sorting one source: push its pairs into \<open>2n+1\<close> buckets, then concatenate the buckets.
  Pairs whose label is out of range would be dropped, so the loop pads its count to the full
  charge of the source.\<close>

fun tsrt_push :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> (nat \<times> int) list list tick" where
  "tsrt_push xs0 (v # vs) (y # ys) b = do {
     b' \<leftarrow> step 2 (b[nat (y + int (2 * length xs0)) := (v, y) # b ! nat (y + int (2 * length xs0))]);
     tsrt_push xs0 vs ys b' }"
| "tsrt_push xs0 [] ys b = step 1 b"
| "tsrt_push xs0 (v # vs) [] b = step 1 b"

lemma tsrt_push_fold: "tsrt_push xs0 vs ys b =
    tfoldl 2 (\<lambda>x b. b[nat (snd x + int (2 * length xs0)) := x # b ! nat (snd x + int (2 * length xs0))]) (zip vs ys) b"
  by (induction xs0 vs ys b rule: tsrt_push.induct) (rule tick_eqI; simp)+

fun tsrt_app :: "'a::mag list \<Rightarrow> 'a list \<Rightarrow> 'a list tick" where
  "tsrt_app [] acc = step 1 acc"
| "tsrt_app (x # xs) acc = do { r \<leftarrow> tsrt_app xs acc; step 1 (x # r) }"

lemma tsrt_app_eq: "tsrt_app xs acc = step (length xs + 1) (xs @ acc)"
  by (induction xs) (rule tick_eqI; simp add: max.assoc max.left_commute max.commute)+

fun tsrt_cat :: "'a::mag list list \<Rightarrow> 'a list tick" where
  "tsrt_cat [] = step 1 []"
| "tsrt_cat (xs # xss) = do { r \<leftarrow> tsrt_cat xss; tsrt_app xs r }"

lemma tsrt_cat_eq: "tsrt_cat xss = step (length xss + length (concat xss) + 1) (concat xss)"
  by (induction xss) (rule tick_eqI; simp add: tsrt_app_eq max.assoc max.left_commute max.commute)+

lemma fold_push_len: "length (fold (\<lambda>x b. b[g x := x # b ! g x]) xs b) = length b"
  by (induction xs arbitrary: b) simp_all

lemma fold_push_count: "length (concat (fold (\<lambda>x b. b[g x := x # b ! g x]) xs b)) \<le> length (concat b) + length xs"
proof (induction xs arbitrary: b)
  case (Cons x xs)
  have "length (concat (b[g x := x # b ! g x])) \<le> length (concat b) + 1"
  proof (cases "g x < length b")
    case True
    show ?thesis using arg_cong[OF mset_concat_push[OF True, of x], of size] by simp
  qed simp
  then show ?case using Cons.IH[of "b[g x := x # b ! g x]"] by simp
qed simp

lemma srt_len: "length (srt z) \<le> length (zip (fst z) (snd z))"
  using fold_push_count[of "\<lambda>x. nat (snd x + int (2 * length (fst z)))" "zip (fst z) (snd z)"
      "replicate (Suc (2 * length (fst z))) []"]
  by (simp add: srt_def bsort_def del: replicate_Suc)

definition tsrt :: "nat list \<times> int list \<Rightarrow> (nat \<times> int) list tick" where
  "tsrt z = do {
     _ \<leftarrow> step (4 * length (fst z) + 2 - 2 * length (zip (fst z) (snd z)) - length (srt z)) ();
     b \<leftarrow> step (Suc (Suc (2 * length (fst z)))) (replicate (Suc (2 * length (fst z))) []);
     b' \<leftarrow> tsrt_push (fst z) (fst z) (snd z) b;
     tsrt_cat b' }"

lemma tsrt_eq: "tsrt z = step (8 * length (fst z) + 7) (srt z)"
proof -
  let ?F = "\<lambda>x b. b[nat (snd x + int (2 * length (fst z))) := x # b ! nat (snd x + int (2 * length (fst z)))]"
  let ?zs = "zip (fst z) (snd z)"
  let ?bz = "replicate (Suc (2 * length (fst z))) ([] :: (nat \<times> int) list)"
  let ?b = "fold ?F ?zs ?bz"
  have v: "srt z = concat ?b" by (simp add: srt_def bsort_def)
  have lb: "length ?b = Suc (2 * length (fst z))" by (simp only: fold_push_len length_replicate)
  have l1: "length (srt z) \<le> length ?zs" by (rule srt_len)
  have l2: "length ?zs \<le> length (fst z)" by simp
  have fm: "fmid ?F ?zs ?bz \<le> mag ?b" by (rule fmid_mono) (rule push_mag_mono)
  have vm: "mag (srt z) = mag ?b" unfolding v by (rule mag_concat)
  have t: "ttime (tsrt z) = (4 * length (fst z) + 2 - 2 * length ?zs - length (srt z)) +
      (Suc (Suc (2 * length (fst z))) + ((2 * length ?zs + 1) + (length ?b + length (srt z) + 1)))"
    unfolding tsrt_def tsrt_push_fold by (simp only: tick_simps tfoldl_parts tsrt_cat_eq v)
  have m: "tmag (tsrt z) = max (mag ()) (max (mag ?bz) (max (max (fmid ?F ?zs ?bz) (mag ?b)) (mag (concat ?b))))"
    unfolding tsrt_def tsrt_push_fold by (simp only: tick_simps tmag_simps tfoldl_parts tsrt_cat_eq)
  show ?thesis
  proof (rule tick_eqI)
    show "tval (tsrt z) = tval (step (8 * length (fst z) + 7) (srt z))"
      unfolding tsrt_def tsrt_push_fold by (simp add: tfoldl_parts tsrt_cat_eq v)
    show "ttime (tsrt z) = ttime (step (8 * length (fst z) + 7) (srt z))" using t lb l1 l2 by simp
    show "tmag (tsrt z) = tmag (step (8 * length (fst z) + 7) (srt z))"
      using m fm vm by (simp add: mag_concat max_absorb2)
  qed
qed

fun tsrt_all :: "(nat list \<times> int list) list \<Rightarrow> (nat \<times> int) list list tick" where
  "tsrt_all [] = step 1 []"
| "tsrt_all (z # zs) = do { y \<leftarrow> tsrt z; ys \<leftarrow> tsrt_all zs; step 1 (y # ys) }"

lemma tsrt_all_eq: "tsrt_all zs = step (8 * sum_list (map (length \<circ> fst) zs) + 8 * length zs + 1) (map srt zs)"
  by (induction zs) (rule tick_eqI; simp add: tsrt_eq max.assoc max.left_commute max.commute)+

text \<open>The targets of every source.\<close>

function tgr_loop :: "(nat \<times> nat list) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list list \<Rightarrow> nat list list tick" where
  "tgr_loop tg j n g = (if j < n then do {
       g' \<leftarrow> step 3 (g[fst (tg ! j) := j # g ! fst (tg ! j)]); tgr_loop tg (Suc j) n g' }
     else tret g)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(tg, j, n, g). n - j)") auto

declare tgr_loop.simps [simp del]

lemma tgr_loop_eq:
  "tgr_loop tg j n g = step (3 * (n - j)) (fold (\<lambda>j g. g[fst (tg ! j) := j # g ! fst (tg ! j)]) [j..<n] g)"
proof (induction "n - j" arbitrary: j g)
  case 0
  then have c: "\<not> j < n" "n \<le> j" by simp_all
  show ?case unfolding tgr_loop.simps[of tg j n g] by (rule tick_eqI; simp add: c)
next
  case (Suc k)
  then have j: "j < n" and k: "n - Suc j = k" by simp_all
  have u: "[j..<n] = j # [Suc j..<n]" using j by (rule upt_conv_Cons)
  have m: "mag (g[fst (tg ! j) := j # g ! fst (tg ! j)]) \<le>
      mag (fold (\<lambda>j g. g[fst (tg ! j) := j # g ! fst (tg ! j)]) [Suc j..<n] (g[fst (tg ! j) := j # g ! fst (tg ! j)]))"
    by (rule mag_fold_mono) (rule push_mag_mono)
  show ?case using j Suc.hyps(1)[OF k[symmetric]] Suc.hyps(2) m
    by (subst tgr_loop.simps) (rule tick_eqI; simp add: u max_absorb2)
qed

definition tgr :: "nat \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> nat list list tick" where
  "tgr ns tg = do { g \<leftarrow> step (ns + 1) (replicate ns []); tgr_loop tg 0 (length tg) g }"

lemma tgr_eq: "tgr ns tg = step (3 * length tg + ns + 1) (groups ns tg)"
  unfolding tgr_def tgr_loop_eq groups_def by (rule tick_eqI) simp_all

text \<open>Handing the sorted sources to their targets. Registering and clearing the targets of a
  source walk their vertex lists; pushing a pair walks the targets registered at its vertex.\<close>

fun tdist_reg :: "(nat \<times> nat list) list \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list tick" where
  "tdist_reg tg [] mb = step 1 mb"
| "tdist_reg tg (j # js) mb = do {
     mb' \<leftarrow> tfoldl 2 (\<lambda>v mb. mb[v := j # mb ! v]) (snd (tg ! j)) mb; tdist_reg tg js mb' }"

fun tdist_unreg :: "(nat \<times> nat list) list \<Rightarrow> nat list \<Rightarrow> nat list list \<Rightarrow> nat list list tick" where
  "tdist_unreg tg [] mb = step 1 mb"
| "tdist_unreg tg (j # js) mb = do {
     mb' \<leftarrow> tfoldl 1 (\<lambda>v mb. mb[v := []]) (snd (tg ! j)) mb; tdist_unreg tg js mb' }"

fun tdist_push :: "nat list list \<Rightarrow> (nat \<times> int) list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> (nat \<times> int) list list tick" where
  "tdist_push mb [] bk = step 1 bk"
| "tdist_push mb (p # ps) bk = do {
     bk' \<leftarrow> tfoldl 2 (\<lambda>j bk. bk[j := p # bk ! j]) (mb ! fst p) bk; tdist_push mb ps bk' }"

lemma tdist_reg_val: "tval (tdist_reg tg js mb) = reg_tg tg js mb"
  by (induction js arbitrary: mb) (simp_all add: reg_tg_def tfoldl_parts)

lemma tdist_reg_time: "ttime (tdist_reg tg js mb) = (\<Sum>j\<leftarrow>js. 2 * length (snd (tg ! j)) + 1) + 1"
  by (induction js arbitrary: mb) (simp_all add: tfoldl_parts)

lemma tdist_unreg_val: "tval (tdist_unreg tg js mb) = unreg_tg tg js mb"
  by (induction js arbitrary: mb) (simp_all add: unreg_tg_def tfoldl_parts)

lemma tdist_unreg_time: "ttime (tdist_unreg tg js mb) = (\<Sum>j\<leftarrow>js. length (snd (tg ! j)) + 1) + 1"
  by (induction js arbitrary: mb) (simp_all add: tfoldl_parts)

lemma tdist_push_val: "tval (tdist_push mb ps bk) = push_src mb ps bk"
  by (induction ps arbitrary: bk) (simp_all add: push_src_def tfoldl_parts)

lemma tdist_push_time: "ttime (tdist_push mb ps bk) = (\<Sum>p\<leftarrow>ps. 2 * length (mb ! fst p) + 1) + 1"
  by (induction ps arbitrary: bk) (simp_all add: tfoldl_parts)

function tdist :: "(nat \<times> int) list list \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> int) list list \<Rightarrow> nat list list \<Rightarrow> ((nat \<times> int) list list \<times> nat list list) tick" where
  "tdist Ts tg gr s n bk mb = (if s < n then do {
       mb1 \<leftarrow> tdist_reg tg (gr ! s) mb;
       bk1 \<leftarrow> tdist_push mb1 (Ts ! s) bk;
       mb2 \<leftarrow> tdist_unreg tg (gr ! s) mb1;
       tdist Ts tg gr (Suc s) n bk1 mb2 }
     else step 1 (bk, mb))"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(Ts, tg, gr, s, n, bk, mb). n - s)") auto

declare tdist.simps [simp del]

lemma tdist_val: "tval (tdist Ts tg gr s n bk mb) = fold (\<lambda>s (bk, mb). let mb1 = reg_tg tg (gr ! s) mb in
    (push_src mb1 (Ts ! s) bk, unreg_tg tg (gr ! s) mb1)) [s..<n] (bk, mb)"
proof (induction "n - s" arbitrary: s bk mb)
  case 0 then show ?case by (simp add: tdist.simps)
next
  case (Suc k)
  then have s: "s < n" and k: "n - Suc s = k" by simp_all
  have u: "[s..<n] = s # [Suc s..<n]" using s by (rule upt_conv_Cons)
  show ?case using s Suc.hyps(1)[OF k[symmetric]]
    by (subst tdist.simps) (simp add: u tdist_reg_val tdist_push_val tdist_unreg_val Let_def)
qed

lemma tdist_all: "n = length Ts \<Longrightarrow> tval (tdist Ts tg gr 0 n (replicate (length tg) []) mb) = dist_all Ts tg gr mb"
  by (simp add: tdist_val dist_all_def)

lemma sum_3_2: "(\<Sum>j\<leftarrow>js. Suc (2 * f j)) + (\<Sum>j\<leftarrow>js. Suc (f j)) = (\<Sum>j\<leftarrow>js. Suc (Suc (3 * f j :: nat)))"
  by (induction js) simp_all

lemma tdist_time:
  assumes "\<And>s. k \<le> s \<Longrightarrow> s < n \<Longrightarrow> unreg_tg tg (gr ! s) (reg_tg tg (gr ! s) M) = M"
  shows "ttime (tdist Ts tg gr k n bk M) = (\<Sum>s\<leftarrow>[k..<n]. (\<Sum>j\<leftarrow>gr ! s. 3 * length (snd (tg ! j)) + 2) +
      (\<Sum>p\<leftarrow>Ts ! s. 2 * length (reg_tg tg (gr ! s) M ! fst p) + 1) + 3) + 1"
  using assms
proof (induction "n - k" arbitrary: k bk)
  case 0 then show ?case by (simp add: tdist.simps)
next
  case (Suc d)
  then have s: "k < n" and d: "n - Suc k = d" by simp_all
  have u: "[k..<n] = k # [Suc k..<n]" using s by (rule upt_conv_Cons)
  have r: "unreg_tg tg (gr ! k) (reg_tg tg (gr ! k) M) = M" using Suc.prems s by simp
  have pr: "\<And>s. Suc k \<le> s \<Longrightarrow> s < n \<Longrightarrow> unreg_tg tg (gr ! s) (reg_tg tg (gr ! s) M) = M" using Suc.prems by simp
  note IH = Suc.hyps(1)[OF d[symmetric] pr]
  show ?case using s r IH
    by (subst tdist.simps) (simp add: u tdist_reg_val tdist_push_time tdist_reg_time tdist_unreg_time tdist_unreg_val,
      rule sum_3_2)
qed

text \<open>Squeezing the restricted labels of every target into the squeeze array.\<close>

fun tsq_squeeze :: "(nat \<times> int) list \<Rightarrow> int list tick" where
  "tsq_squeeze [] = step 1 []"
| "tsq_squeeze [p] = step 2 [0]"
| "tsq_squeeze (p # q # ps) = do { r \<leftarrow> tsq_squeeze (q # ps); step 1 ((hd r - min 2 (snd q - snd p)) # r) }"

lemma tsq_squeeze_eq: "tsq_squeeze ps = step (length ps + 1) (squeeze (map snd ps))"
  by (induction ps rule: tsq_squeeze.induct) (rule tick_eqI; simp add: max.assoc max.left_commute max.commute)+

fun tsq_write :: "(nat \<times> int) list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> int list tick" where
  "tsq_write (p # ps) (q # qs) a = do { a' \<leftarrow> step 1 (a[fst p := q]); tsq_write ps qs a' }"
| "tsq_write [] qs a = step 1 a"
| "tsq_write (p # ps) [] a = step 1 a"

lemma tsq_write_fold: "tsq_write ps qs a = tfoldl 1 (\<lambda>(p, q) a. a[fst p := q]) (zip ps qs) a"
  by (induction ps qs a rule: tsq_write.induct) (rule tick_eqI; simp)+

text \<open>Reading the squeezed labels of a target, one vertex at a time.\<close>

fun tlook :: "int list \<Rightarrow> nat list \<Rightarrow> int list tick" where
  "tlook a [] = step 1 []"
| "tlook a (v # vs) = do { r \<leftarrow> tlook a vs; step 1 (a ! v # r) }"

lemma tlook_eq: "tlook a vs = step (length vs + 1) (map ((!) a) vs)"
  by (induction vs) (rule tick_eqI; simp add: max.assoc max.left_commute max.commute)+

fun tsq_all :: "int list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> (nat \<times> nat list) list \<Rightarrow>
    ((nat list \<times> int list) list \<times> int list) tick" where
  "tsq_all sq (b # bs) (t # ts) = do {
     tw \<leftarrow> trev 1 b [];
     s \<leftarrow> tsq_squeeze tw;
     sq1 \<leftarrow> tsq_write tw s sq;
     ls \<leftarrow> tlook sq1 (snd t);
     r \<leftarrow> tsq_all sq1 bs ts;
     step 1 ((snd t, ls) # fst r, snd r) }"
| "tsq_all sq [] ts = step 1 ([], sq)"
| "tsq_all sq (b # bs) [] = step 1 ([], sq)"

lemma tsq_all_val: "tval (tsq_all sq bks tg) = sq_all sq (zip (map rev bks) (map snd tg))"
  by (induction sq bks tg rule: tsq_all.induct)
     (simp_all add: trev_eq tsq_squeeze_eq tsq_write_fold tfoldl_parts tlook_eq sq_one_def Let_def)

lemma tsq_all_time:
  "length bks = length tg \<Longrightarrow> (\<forall>j<length tg. length (bks ! j) \<le> length (snd (tg ! j))) \<Longrightarrow>
    ttime (tsq_all sq bks tg) \<le> 4 * sum_list (map (length \<circ> snd) tg) + 5 * length tg + 1"
proof (induction tg arbitrary: bks sq)
  case Nil then show ?case by (cases bks) simp_all
next
  case (Cons t ts)
  obtain b bs where bks: "bks = b # bs" using Cons.prems(1) by (cases bks) auto
  have b: "length b \<le> length (snd t)" using Cons.prems(2) bks by fastforce
  have pr: "\<forall>j<length ts. length (bs ! j) \<le> length (snd (ts ! j))"
  proof (intro allI impI)
    fix j assume "j < length ts"
    then show "length (bs ! j) \<le> length (snd (ts ! j))" using Cons.prems(2)[rule_format, of "Suc j"] bks by simp
  qed
  have IH: "ttime (tsq_all sq' bs ts) \<le> 4 * sum_list (map (length \<circ> snd) ts) + 5 * length ts + 1" for sq'
    using Cons.IH[of bs sq'] Cons.prems(1) bks pr by (simp add: comp_def)
  let ?sq1 = "fold (\<lambda>(p, q) a. a[fst p := q]) (zip (rev b) (squeeze (map snd (rev b)))) sq"
  show ?case unfolding bks using b IH[of ?sq1]
    by (simp add: trev_eq tsq_squeeze_eq tsq_write_fold tfoldl_parts tlook_eq comp_def)
qed

subsection \<open>Restricting several sources to several targets: the program\<close>

text \<open>Sorting and grouping charge what they charged as single steps. Handing out and squeezing
  charge what their loops do; \<open>rmany_spec\<close> bounds that by the sizes of the sources and targets.\<close>

definition rmany :: "(nat list \<times> int list) list \<Rightarrow> (nat \<times> nat list) list \<Rightarrow> nat list list \<Rightarrow> int list \<Rightarrow>
    ((nat list \<times> int list) list \<times> nat list list \<times> int list) tick" where
  rmany_flat: "rmany srcs tg mb sq = do {
     Ts \<leftarrow> tsrt_all srcs;
     gr \<leftarrow> tgr (length srcs) tg;
     bk \<leftarrow> step (length tg + 1) (replicate (length tg) []);
     r \<leftarrow> tdist Ts tg gr 0 (length srcs) bk mb;
     ou \<leftarrow> tsq_all sq (fst r) tg;
     tret (fst ou, snd r, snd ou) }"

lemma rmany_def: "rmany srcs tg mb sq = do {
     Ts \<leftarrow> step (8 * sum_list (map (length \<circ> fst) srcs) + 8 * length srcs + 1) (map srt srcs);
     gr \<leftarrow> step (3 * length tg + length srcs + 1) (groups (length srcs) tg);
     bk \<leftarrow> step (length tg + 1) (replicate (length tg) []);
     r \<leftarrow> tdist Ts tg gr 0 (length srcs) bk mb;
     ou \<leftarrow> tsq_all sq (fst r) tg;
     tret (fst ou, snd r, snd ou) }"
  unfolding rmany_flat tsrt_all_eq tgr_eq ..

definition src_ok :: "nat \<Rightarrow> nat list \<times> int list \<Rightarrow> bool" where
  "src_ok N z \<longleftrightarrow> distinct (fst z) \<and> set (fst z) \<subseteq> {..<N} \<and> length (snd z) = length (fst z) \<and>
     (\<forall>y\<in>set (snd z). - 2 * int (length (fst z)) \<le> y \<and> y \<le> 0)"

text \<open>The cost of handing out the sources. A source registers its targets, so the push of a
  pair walks the targets that hold its vertex; summed over the pairs of the source this counts
  every vertex of a target of the source at most once.\<close>

lemma sum_upt_delta: "(\<Sum>s\<leftarrow>[0..<ns]. if a = s then c else 0) = (if a < ns then c else (0::nat))"
  by (induction ns) auto

lemma sum_partition:
  "\<forall>x\<in>set xs. g x < ns \<Longrightarrow> (\<Sum>s\<leftarrow>[0..<ns]. \<Sum>x\<leftarrow>filter (\<lambda>x. g x = s) xs. f x) = (\<Sum>x\<leftarrow>xs. f x :: nat)"
proof (induction xs)
  case Nil then show ?case by (induction ns) simp_all
next
  case (Cons x xs)
  have e: "map (\<lambda>s. \<Sum>y\<leftarrow>filter (\<lambda>y. g y = s) (x # xs). f y) [0..<ns] =
      map (\<lambda>s. (if g x = s then f x else 0) + (\<Sum>y\<leftarrow>filter (\<lambda>y. g y = s) xs. f y)) [0..<ns]"
    by (rule map_cong) auto
  have d: "(\<Sum>s\<leftarrow>[0..<ns]. if g x = s then f x else 0) = f x" using Cons.prems sum_upt_delta[where a = "g x" and c = "f x"] by simp
  show ?case using Cons d by (simp only: e sum_list_addf) simp
qed

lemma sum_list_map_rev: "sum_list (map f (rev xs)) = (sum_list (map f xs) :: nat)"
  by (induction xs) simp_all

lemma sum_groups:
  assumes "\<forall>j<length tg. fst (tg ! j) < ns"
  shows "(\<Sum>s\<leftarrow>[0..<ns]. \<Sum>j\<leftarrow>groups ns tg ! s. f j) = (\<Sum>j\<leftarrow>[0..<length tg]. f j :: nat)"
proof -
  have e: "map (\<lambda>s. \<Sum>j\<leftarrow>groups ns tg ! s. f j) [0..<ns] =
      map (\<lambda>s. \<Sum>j\<leftarrow>filter (\<lambda>j. fst (tg ! j) = s) [0..<length tg]. f j) [0..<ns]"
    by (rule map_cong) (simp_all add: groups_nth(2)[OF assms] sum_list_map_rev)
  have "(\<Sum>s\<leftarrow>[0..<ns]. \<Sum>j\<leftarrow>groups ns tg ! s. f j) =
      (\<Sum>s\<leftarrow>[0..<ns]. \<Sum>j\<leftarrow>filter (\<lambda>j. fst (tg ! j) = s) [0..<length tg]. f j)"
    unfolding e ..
  also have "\<dots> = (\<Sum>j\<leftarrow>[0..<length tg]. f j)" by (rule sum_partition) (use assms in simp)
  finally show ?thesis .
qed

lemma len_filter_sum: "length (filter P xs) = (\<Sum>x\<leftarrow>xs. if P x then 1 else 0)"
  by (induction xs) simp_all

lemma sum_filter_cons: "(\<Sum>j\<leftarrow>js. length (filter (\<lambda>q. P q j) (p # ps))) =
    (\<Sum>j\<leftarrow>js. if P p j then 1 else 0) + (\<Sum>j\<leftarrow>js. length (filter (\<lambda>q. P q j) ps) :: nat)"
  by (induction js) simp_all

lemma sum_filter_swap:
  "(\<Sum>p\<leftarrow>ps. length (filter (\<lambda>j. P p j) js)) = (\<Sum>j\<leftarrow>js. length (filter (\<lambda>p. P p j) ps))"
proof (induction ps)
  case Nil then show ?case by (induction js) simp_all
next
  case (Cons p ps)
  have "(\<Sum>q\<leftarrow>p # ps. length (filter (\<lambda>j. P q j) js)) =
      length (filter (\<lambda>j. P p j) js) + (\<Sum>q\<leftarrow>ps. length (filter (\<lambda>j. P q j) js))" by simp
  also have "\<dots> = (\<Sum>j\<leftarrow>js. if P p j then 1 else 0) + (\<Sum>j\<leftarrow>js. length (filter (\<lambda>q. P q j) ps))"
    by (simp only: Cons.IH len_filter_sum[of "\<lambda>j. P p j" js])
  also have "\<dots> = (\<Sum>j\<leftarrow>js. length (filter (\<lambda>q. P q j) (p # ps)))" by (rule sum_filter_cons[symmetric])
  finally show ?case .
qed

lemma filter_fst_len: "distinct (map fst T) \<Longrightarrow> length (filter (\<lambda>p. fst p \<in> set W) T) \<le> length W"
proof -
  assume d: "distinct (map fst T)"
  let ?F = "filter (\<lambda>p. fst p \<in> set W) T"
  have d2: "distinct (map fst ?F)" using d by (simp add: distinct_map_filter)
  have "length ?F = card (set (map fst ?F))" using distinct_card[OF d2] by simp
  also have "\<dots> \<le> card (set W)" by (rule card_mono) auto
  also have "\<dots> \<le> length W" by (rule card_length)
  finally show ?thesis .
qed

lemma sum_double: "(\<Sum>p\<leftarrow>ps. 2 * f p + 1) = 2 * sum_list (map f ps) + (length ps :: nat)"
  by (induction ps) simp_all

lemma sum_four: "(\<Sum>x\<leftarrow>xs. a x + (2 * b x + c x) + 3) =
    sum_list (map a xs) + 2 * sum_list (map b xs) + sum_list (map c xs) + 3 * (length xs :: nat)"
  by (induction xs) simp_all

lemma sum_three_two: "(\<Sum>x\<leftarrow>xs. 3 * f x + 2) = 3 * sum_list (map f xs) + 2 * (length xs :: nat)"
  by (induction xs) simp_all

lemma sum_upt_nth: "(\<Sum>j\<leftarrow>[0..<length xs]. f (xs ! j)) = (\<Sum>x\<leftarrow>xs. f x :: nat)"
proof -
  have "map (\<lambda>j. f (xs ! j)) [0..<length xs] = map f xs" by (rule nth_equalityI) simp_all
  then show ?thesis by simp
qed

lemma reg_restore:
  assumes "\<forall>j\<in>set js. distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}"
  shows "unreg_tg tg js (reg_tg tg js (replicate N [])) = replicate N []"
proof -
  have rp: "\<forall>j\<in>set js. distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<length (replicate N ([]::nat list))}"
    using assms by simp
  note M1 = reg_tg_nth[OF rp]
  have up: "\<forall>j\<in>set js. set (snd (tg ! j)) \<subseteq> {..<length (reg_tg tg js (replicate N []))}" using assms M1 by simp
  note U = unreg_tg_nth[OF up]
  show ?thesis
  proof (rule nth_equalityI)
    show "length (unreg_tg tg js (reg_tg tg js (replicate N []))) = length (replicate N ([]::nat list))" using U M1 by simp
    fix u assume "u < length (unreg_tg tg js (reg_tg tg js (replicate N [])))"
    then have u: "u < N" using U M1 by simp
    show "unreg_tg tg js (reg_tg tg js (replicate N [])) ! u = replicate N [] ! u"
      using U M1 u by (auto simp: filter_empty_conv)
  qed
qed

lemma tdist_cost:
  assumes tg: "\<forall>j<length tg. fst (tg ! j) < length Ts \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}"
    and Ts: "\<forall>s<length Ts. distinct (map fst (Ts ! s)) \<and> (\<forall>p\<in>set (Ts ! s). fst p < N)"
  shows "ttime (tdist Ts tg (groups (length Ts) tg) 0 (length Ts) bk (replicate N [])) \<le>
    5 * sum_list (map (length \<circ> snd) tg) + 2 * length tg + sum_list (map length Ts) + 3 * length Ts + 1"
proof -
  let ?gr = "groups (length Ts) tg" and ?M = "replicate N ([] :: nat list)"
  let ?W = "\<lambda>j. length (snd (tg ! j))"
  let ?B = "\<lambda>s. \<Sum>j\<leftarrow>?gr ! s. ?W j"
  let ?A = "\<lambda>s. \<Sum>j\<leftarrow>?gr ! s. 3 * ?W j + 2"
  let ?P = "\<lambda>s. \<Sum>p\<leftarrow>Ts ! s. 2 * length (reg_tg tg (?gr ! s) ?M ! fst p) + 1"
  have g0: "\<forall>j<length tg. fst (tg ! j) < length Ts" using tg by blast
  note G = groups_nth[OF g0]
  have js: "\<forall>j\<in>set (?gr ! s). distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}" if "s < length Ts" for s
    using G(2)[OF that] tg by auto
  have T: "ttime (tdist Ts tg ?gr 0 (length Ts) bk ?M) = (\<Sum>s\<leftarrow>[0..<length Ts]. ?A s + ?P s + 3) + 1"
    by (rule tdist_time) (rule reg_restore[OF js]; simp)
  have P: "?P s \<le> 2 * ?B s + length (Ts ! s)" if s: "s < length Ts" for s
  proof -
    have rp: "\<forall>j\<in>set (?gr ! s). distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<length ?M}" using js[OF s] by simp
    note M1 = reg_tg_nth[OF rp]
    have e: "length (reg_tg tg (?gr ! s) ?M ! fst p) = length (filter (\<lambda>j. fst p \<in> set (snd (tg ! j))) (?gr ! s))"
      if "p \<in> set (Ts ! s)" for p
    proof -
      have "fst p < N" using Ts s that by blast
      then show ?thesis using M1 by simp
    qed
    have mq: "map (\<lambda>p. 2 * length (reg_tg tg (?gr ! s) ?M ! fst p) + 1) (Ts ! s) =
        map (\<lambda>p. 2 * length (filter (\<lambda>j. fst p \<in> set (snd (tg ! j))) (?gr ! s)) + 1) (Ts ! s)"
      by (rule map_cong) (simp_all add: e)
    have a: "?P s = 2 * (\<Sum>p\<leftarrow>Ts ! s. length (filter (\<lambda>j. fst p \<in> set (snd (tg ! j))) (?gr ! s))) + length (Ts ! s)"
      unfolding mq by (rule sum_double)
    have b: "(\<Sum>p\<leftarrow>Ts ! s. length (filter (\<lambda>j. fst p \<in> set (snd (tg ! j))) (?gr ! s))) =
        (\<Sum>j\<leftarrow>?gr ! s. length (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (Ts ! s)))"
      by (rule sum_filter_swap)
    have c: "(\<Sum>j\<leftarrow>?gr ! s. length (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (Ts ! s))) \<le> ?B s"
      by (rule sum_list_mono) (rule filter_fst_len, use Ts s in blast)
    show ?thesis using a b c by linarith
  qed
  have s1: "(\<Sum>s\<leftarrow>[0..<length Ts]. ?A s + ?P s + 3) \<le> (\<Sum>s\<leftarrow>[0..<length Ts]. ?A s + (2 * ?B s + length (Ts ! s)) + 3)"
    by (rule sum_list_mono) (use P in simp)
  have s2: "(\<Sum>s\<leftarrow>[0..<length Ts]. ?A s + (2 * ?B s + length (Ts ! s)) + 3) =
      (\<Sum>s\<leftarrow>[0..<length Ts]. ?A s) + 2 * (\<Sum>s\<leftarrow>[0..<length Ts]. ?B s) + (\<Sum>s\<leftarrow>[0..<length Ts]. length (Ts ! s)) + 3 * length Ts"
    by (simp only: sum_four length_upt diff_zero)
  have W: "(\<Sum>j\<leftarrow>[0..<length tg]. ?W j) = sum_list (map (length \<circ> snd) tg)"
    unfolding comp_def by (rule sum_upt_nth[of "\<lambda>t. length (snd t)" tg])
  have sA: "(\<Sum>s\<leftarrow>[0..<length Ts]. ?A s) = 3 * sum_list (map (length \<circ> snd) tg) + 2 * length tg"
  proof -
    have "(\<Sum>s\<leftarrow>[0..<length Ts]. ?A s) = (\<Sum>j\<leftarrow>[0..<length tg]. 3 * ?W j + 2)" by (rule sum_groups[OF g0])
    also have "\<dots> = 3 * (\<Sum>j\<leftarrow>[0..<length tg]. ?W j) + 2 * length [0..<length tg]" by (rule sum_three_two)
    also have "\<dots> = 3 * sum_list (map (length \<circ> snd) tg) + 2 * length tg" by (simp only: W length_upt diff_zero)
    finally show ?thesis .
  qed
  have sB: "(\<Sum>s\<leftarrow>[0..<length Ts]. ?B s) = sum_list (map (length \<circ> snd) tg)"
    by (simp only: sum_groups[OF g0] W)
  have sT: "(\<Sum>s\<leftarrow>[0..<length Ts]. length (Ts ! s)) = sum_list (map length Ts)" by (rule sum_upt_nth[of length Ts])
  show ?thesis using T s1 s2 sA sB sT by linarith
qed

theorem rmany_spec:
  assumes srcs: "\<forall>z\<in>set srcs. src_ok N z"
    and tg: "\<forall>t\<in>set tg. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    and sq: "length sq = N"
  defines "x \<equiv> rmany srcs tg (replicate N []) sq"
  shows "fst (tval x) = map (\<lambda>t. restrict_to (srcs ! fst t) (snd t)) tg"
    "fst (snd (tval x)) = replicate N []" "length (snd (snd (tval x))) = N"
    "ttime x \<le> 15 * (sum_list (map (length \<circ> fst) srcs) + sum_list (map (length \<circ> snd) tg) + length srcs + length tg + 1)"
proof -
  let ?Ts = "map srt srcs"
  have so: "src_ok N (srcs ! s)" if "s < length srcs" for s using srcs that by simp
  have SR: "distinct (map fst (srt (srcs ! s)))" "set (map fst (srt (srcs ! s))) = set (fst (srcs ! s))"
    "sorted (map snd (srt (srcs ! s)))" "\<forall>p\<in>set (srt (srcs ! s)). snd p = snd (srcs ! s) ! index (fst (srcs ! s)) (fst p)"
    if "s < length srcs" for s
  proof -
    have a: "distinct (fst (srcs ! s))" "length (snd (srcs ! s)) = length (fst (srcs ! s))"
      "\<forall>y\<in>set (snd (srcs ! s)). - 2 * int (length (fst (srcs ! s))) \<le> y \<and> y \<le> 0"
      using so[OF that] by (simp_all add: src_ok_def)
    note T = srt_spec[OF a]
    show "distinct (map fst (srt (srcs ! s)))" by (rule T(1))
    show "set (map fst (srt (srcs ! s))) = set (fst (srcs ! s))" by (rule T(2))
    show "sorted (map snd (srt (srcs ! s)))" by (rule T(3))
    show "\<forall>p\<in>set (srt (srcs ! s)). snd p = snd (srcs ! s) ! index (fst (srcs ! s)) (fst p)" by (rule T(4))
  qed
  have tgj: "fst (tg ! j) < length srcs \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> set (fst (srcs ! fst (tg ! j)))"
    if "j < length tg" for j using tg that by simp
  have tN: "\<forall>j<length tg. fst (tg ! j) < length ?Ts \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}"
  proof (intro allI impI)
    fix j assume j: "j < length tg"
    have "set (fst (srcs ! fst (tg ! j))) \<subseteq> {..<N}" using so[of "fst (tg ! j)"] tgj[OF j] by (simp add: src_ok_def)
    then show "fst (tg ! j) < length ?Ts \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}" using tgj[OF j] by auto
  qed
  have TN: "\<forall>s<length ?Ts. \<forall>p\<in>set (?Ts ! s). fst p < N"
  proof (intro allI impI ballI)
    fix s p assume s: "s < length ?Ts" and p: "p \<in> set (?Ts ! s)"
    have "fst p \<in> set (map fst (srt (srcs ! s)))" using p s by simp
    then show "fst p < N" using SR(2)[of s] s so[of s] by (auto simp: src_ok_def)
  qed
  let ?gr = "groups (length srcs) tg"
  note D = dist_all_spec[OF tN TN]
  let ?D = "dist_all ?Ts tg ?gr (replicate N [])"
  let ?xs = "zip (map rev (fst ?D)) (map snd tg)"
  let ?rs = "map (\<lambda>t. snd (restrict_to (srcs ! fst t) (snd t))) tg"
  have lxs: "length ?xs = length tg" using D(2) by simp
  have xs_nth: "?xs ! j = (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (srt (srcs ! fst (tg ! j))), snd (tg ! j))"
    if "j < length tg" for j using D(2) D(3)[OF that] that tgj[OF that] by simp
  have each: "\<forall>i<length ?xs. \<forall>a. length a = N \<longrightarrow> fst (sq_one a (fst (?xs ! i)) (snd (?xs ! i))) = ?rs ! i \<and>
      length (snd (sq_one a (fst (?xs ! i)) (snd (?xs ! i)))) = N"
  proof (intro allI impI)
    fix j and a :: "int list" assume j: "j < length ?xs" and a: "length a = N"
    then have j': "j < length tg" using lxs by simp
    let ?s = "fst (tg ! j)" and ?W = "snd (tg ! j)"
    let ?z = "srcs ! ?s"
    let ?TW = "filter (\<lambda>p. fst p \<in> set ?W) (srt ?z)"
    have s: "?s < length srcs" using tgj[OF j'] by simp
    have Wd: "distinct ?W" and Wz: "set ?W \<subseteq> set (fst ?z)" using tgj[OF j'] by simp_all
    have c1: "distinct (map fst ?TW)" using SR(1)[OF s] by (simp add: distinct_map_filter)
    have c2: "set (map fst ?TW) = set ?W" using SR(2)[OF s] Wz by auto
    have c3: "\<forall>p\<in>set ?TW. snd p = (\<lambda>v. snd ?z ! index (fst ?z) v) (fst p)" using SR(4)[OF s] by simp
    have c4: "sorted (map snd ?TW)" using SR(3)[OF s] by (rule sorted_filter)
    have c5: "\<forall>v\<in>set ?W. v < length a" using a Wz so[OF s] by (auto simp: src_ok_def)
    note Q = sq_one_spec[OF Wd c1 c2 c3 c4 c5]
    have r: "?rs ! j = squeeze_labels (map (\<lambda>v. snd ?z ! index (fst ?z) v) ?W)"
      using j' by (simp add: restrict_to_def)
    show "fst (sq_one a (fst (?xs ! j)) (snd (?xs ! j))) = ?rs ! j \<and> length (snd (sq_one a (fst (?xs ! j)) (snd (?xs ! j)))) = N"
      using Q a r xs_nth[OF j'] by simp
  qed
  note SQ = sq_all_spec[OF each _ sq]
  have v: "tval x = (fst (sq_all sq ?xs), snd ?D, snd (sq_all sq ?xs))"
    by (simp add: x_def rmany_def tdist_all tsq_all_val)
  have m2: "map2 (\<lambda>x r. (snd x, r)) ?xs ?rs = map (\<lambda>t. restrict_to (srcs ! fst t) (snd t)) tg"
  proof (rule nth_equalityI)
    show "length (map2 (\<lambda>x r. (snd x, r)) ?xs ?rs) = length (map (\<lambda>t. restrict_to (srcs ! fst t) (snd t)) tg)"
      using lxs by simp
    fix j assume "j < length (map2 (\<lambda>x r. (snd x, r)) ?xs ?rs)"
    then have j: "j < length tg" using lxs by simp
    show "map2 (\<lambda>x r. (snd x, r)) ?xs ?rs ! j = map (\<lambda>t. restrict_to (srcs ! fst t) (snd t)) tg ! j"
      using j lxs xs_nth[OF j] by (simp add: restrict_to_def)
  qed
  show "fst (tval x) = map (\<lambda>t. restrict_to (srcs ! fst t) (snd t)) tg" using v SQ lxs m2 by simp
  show "fst (snd (tval x)) = replicate N []" using v D(1) by simp
  show "length (snd (snd (tval x))) = N" using v SQ lxs by simp
  let ?K = "sum_list (map (length \<circ> fst) srcs)" and ?Wt = "sum_list (map (length \<circ> snd) tg)"
  let ?d = "tdist ?Ts tg ?gr 0 (length srcs) (replicate (length tg) []) (replicate N [])"
  have TS: "\<forall>s<length ?Ts. distinct (map fst (?Ts ! s)) \<and> (\<forall>p\<in>set (?Ts ! s). fst p < N)"
    using SR(1) TN by simp
  have tD: "ttime ?d \<le> 5 * ?Wt + 2 * length tg + sum_list (map length ?Ts) + 3 * length srcs + 1"
    using tdist_cost[OF tN TS, of "replicate (length tg) []"] by simp
  have KT: "sum_list (map length ?Ts) \<le> ?K"
  proof -
    have a: "length (srt z) \<le> length (fst z)" for z using srt_len[of z] by simp
    have "sum_list (map (\<lambda>z. length (srt z)) srcs) \<le> sum_list (map (\<lambda>z. length (fst z)) srcs)"
      by (rule sum_list_mono) (rule a)
    then show ?thesis by (simp add: comp_def)
  qed
  have bl: "\<forall>j<length tg. length (fst ?D ! j) \<le> length (snd (tg ! j))"
  proof (intro allI impI)
    fix j assume j: "j < length tg"
    have s: "fst (tg ! j) < length srcs" using tgj[OF j] by simp
    show "length (fst ?D ! j) \<le> length (snd (tg ! j))"
      using D(3)[OF j] filter_fst_len[OF SR(1)[OF s], of "snd (tg ! j)"] s by simp
  qed
  have D2: "length (fst ?D) = length tg" using D(2) by simp
  have tQ: "ttime (tsq_all sq (fst ?D) tg) \<le> 4 * ?Wt + 5 * length tg + 1" by (rule tsq_all_time[OF D2 bl])
  have tx: "ttime x = (8 * ?K + 8 * length srcs + 1) + (3 * length tg + length srcs + 1) + (length tg + 1) +
      ttime ?d + ttime (tsq_all sq (fst ?D) tg)"
    by (simp add: x_def rmany_def tdist_all)
  have e: "15 * (?K + ?Wt + length srcs + length tg + 1) = 15 * ?K + 15 * ?Wt + 15 * length srcs + 15 * length tg + 15"
    by simp
  show "ttime x \<le> 15 * (?K + ?Wt + length srcs + length tg + 1)"
    using tx tD tQ KT e by linarith
qed

subsection \<open>One merge\<close>

text \<open>\<open>combine\<close> with the index array as a workspace that is zero outside the merge.\<close>

text \<open>Dropping the children with no vertices, one child at a time.\<close>

fun tkids :: "(nat list \<times> int list) list \<Rightarrow> (nat list \<times> int list) list tick" where
  "tkids [] = step 1 []"
| "tkids (z # zs) = do { r \<leftarrow> tkids zs; step 1 (if fst z \<noteq> [] then z # r else r) }"

lemma tkids_eq: "tkids ks = step (length ks + 1) (filter (\<lambda>z. fst z \<noteq> []) ks)"
  by (induction ks) (rule tick_eqI; simp add: max.assoc max.left_commute max.commute)+

lemma double_le: "1 \<le> (a::nat) \<Longrightarrow> a + b + c + 1 \<le> 2 * (a + b + c)" by presburger

lemma sum_list_filter_le_nat: "sum_list (map (f :: 'a \<Rightarrow> nat) (filter P xs)) \<le> sum_list (map f xs)"
  by (induction xs) auto

context signed_rows
begin

theorem combine_valid:
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
    and r: "combine vs ks b = Return ys"
  shows "valid_region E c (set vs) vs ys"
proof (cases "vs = []")
  case True then show ?thesis using r by (simp add: combine_def valid_region_def)
next
  case ne: False
  let ?ks = "filter (\<lambda>z. fst z \<noteq> []) ks"
  let ?ix = "potential_ops.region vs (replicate N 0)"
  have ix: "length ?ix = N" "\<And>i. i < length vs \<Longrightarrow> ?ix ! (vs ! i) = i"
    by (rule potential_ops.region_props[OF vs]; simp)+
  have inside: "fst (?ks ! j) \<noteq> [] \<and> set (fst (?ks ! j)) \<subseteq> set vs \<and>
      valid_region E c (set (fst (?ks ! j))) (fst (?ks ! j)) (snd (?ks ! j))" if j: "j < length ?ks" for j
  proof -
    have mem: "?ks ! j \<in> set ?ks" by (rule nth_mem[OF j])
    then show ?thesis using ks by auto
  qed
  interpret M: merge_graph N st to eid cst vs ?ix ?ks b E c
    apply unfold_locales
    apply (rule csr | rule heads | rule edge | rule incident | rule lower | rule vs | rule ix | assumption)+
    by (use inside in \<open>auto simp: merge_ctx.n_def merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def valid_region_def\<close>)
  have run: "M.merge = Return ys" using r ne by (simp add: combine_def)
  have n: "1 \<le> M.n" unfolding M.n_def using ne by (cases vs) auto
  note labels = M.merge_valid(1)[OF n run]
  have feas: "ys ! j \<le> ys ! i + c (vs ! i) (vs ! j)" if ij: "i < length vs" "j < length vs" and arc: "(vs ! i, vs ! j) \<in> E" for i j
  proof -
    have "M.lf ys (vs ! j) \<le> M.lf ys (vs ! i) + c (vs ! i) (vs ! j)"
      using labels nth_mem[OF ij(1)] nth_mem[OF ij(2)] arc unfolding feasible_def M.P_def by blast
    then show ?thesis by (simp only: M.lf_def ix(2)[OF ij(1)] ix(2)[OF ij(2)])
  qed
  show ?thesis using labels vs(1) feas by (auto simp: valid_region_def M.n_def)
qed

definition rcombine :: "nat list \<Rightarrow> (nat list \<times> int list) list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow>
    (mresult \<times> bool list \<times> nat list) tick" where
  rcombine_flat: "rcombine vs ks b mb ix = do {
     e \<leftarrow> step 1 (vs = []);
     if e then tret (Return [], mb, ix) else do {
       ix1 \<leftarrow> tix_region vs ix;
       chs \<leftarrow> tkids ks;
       r \<leftarrow> merge_graph.rmerge st to eid cst vs ix1 chs b mb;
       ix2 \<leftarrow> tix_reset vs ix1;
       tret (fst r, snd r, ix2) } }"

lemma rcombine_def: "rcombine vs ks b mb ix = do {
     e \<leftarrow> step 1 (vs = []);
     if e then tret (Return [], mb, ix) else do {
       ix1 \<leftarrow> do { _ \<leftarrow> step 0 ix; step (2 * length vs + 1) (potential_ops.region vs ix) };
       chs \<leftarrow> step (length ks + 1) (filter (\<lambda>z. fst z \<noteq> []) ks);
       r \<leftarrow> merge_graph.rmerge st to eid cst vs ix1 chs b mb;
       ix2 \<leftarrow> do { _ \<leftarrow> step 0 ix1; step (2 * length vs + 1) (fold (\<lambda>v a. a[v := 0]) vs ix1) };
       tret (fst r, snd r, ix2) } }"
  unfolding rcombine_flat tix_region_eq tix_reset_eq tkids_eq ..

definition kid_work :: "(nat list \<times> int list) list \<Rightarrow> nat" where
  "kid_work ks = sum_list (map (\<lambda>z. length (fst z) + sum_list (map (deg st) (fst z))) ks)"

theorem rcombine_spec:
  fixes b :: nat
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
  defines "x \<equiv> rcombine vs ks b (replicate N False) (replicate N 0)"
  shows "tval x = (combine vs ks b, replicate N False, replicate N 0)"
    "ttime x \<le> 180 * Suc b * (length vs + sum_list (map (deg st) vs) + kid_work ks) + 4 * length vs + length ks + 4"
proof -
  have all: "tval x = (combine vs ks b, replicate N False, replicate N 0) \<and> ttime x \<le> 180 * Suc b * (length vs + sum_list (map (deg st) vs) + kid_work ks) + 4 * length vs + length ks + 4"
  proof (cases "vs = []")
  case True
  then show ?thesis by (simp add: x_def rcombine_def combine_def)
next
  case ne: False
  let ?ks = "filter (\<lambda>z. fst z \<noteq> []) ks"
  let ?ix = "potential_ops.region vs (replicate N 0)"
  have ix: "length ?ix = N" "\<And>i. i < length vs \<Longrightarrow> ?ix ! (vs ! i) = i"
    by (rule potential_ops.region_props[OF vs]; simp)+
  have inside: "fst (?ks ! j) \<noteq> [] \<and> set (fst (?ks ! j)) \<subseteq> set vs \<and>
      valid_region E c (set (fst (?ks ! j))) (fst (?ks ! j)) (snd (?ks ! j))" if j: "j < length ?ks" for j
  proof -
    have mem: "?ks ! j \<in> set ?ks" by (rule nth_mem[OF j])
    then show ?thesis using ks by auto
  qed
  interpret M: merge_graph N st to eid cst vs ?ix ?ks b E c
    apply unfold_locales
    apply (rule csr | rule heads | rule edge | rule incident | rule lower | rule vs | rule ix | assumption)+
    by (use inside in \<open>auto simp: merge_ctx.n_def merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def valid_region_def\<close>)
  have mb: "length (replicate N False) = N" "\<forall>w<N. \<not> replicate N False ! w" by simp_all
  note R = M.rmerge_spec[OF mb]
  have ix2: "fold (\<lambda>v a. a[v := 0]) vs ?ix = replicate N 0"
  proof (rule nth_equalityI)
    note M2 = fold_mark[of ?ix N vs 0, OF ix(1) vs(2)]
    show "length (fold (\<lambda>v a. a[v := 0]) vs ?ix) = length (replicate N (0::nat))" using M2 by simp
    fix u assume "u < length (fold (\<lambda>v a. a[v := 0]) vs ?ix)"
    then have u: "u < N" using M2 by simp
    show "fold (\<lambda>v a. a[v := 0]) vs ?ix ! u = replicate N 0 ! u"
      using M2 u region_out[of u vs "replicate N 0"] by auto
  qed
  have mb2: "snd (tval (M.rmerge (replicate N False))) = replicate N False"
    by (rule nth_equalityI) (use R(2,3) in simp_all)
  have run: "combine vs ks b = M.merge" by (simp add: combine_def ne)
  have A: "tval x = (combine vs ks b, replicate N False, replicate N 0)"
    using R(1) mb2 ix2 run ne by (simp add: x_def rcombine_def)
  have K: "M.K = sum_list (map (length \<circ> fst) ?ks)"
  proof -
    have "M.K = (\<Sum>j\<leftarrow>[0..<M.m]. length (M.cvs j))" using M.len_orig by (simp add: M.base_def)
    also have "map (\<lambda>j. length (M.cvs j)) [0..<M.m] = map (length \<circ> fst) ?ks"
      by (rule nth_equalityI) (simp_all add: M.cvs_def M.m_def)
    finally show ?thesis by simp
  qed
  have DC: "M.DC = sum_list (map (\<lambda>z. sum_list (map (deg st) (fst z))) ?ks)"
  proof -
    have "map (\<lambda>j. \<Sum>v\<leftarrow>M.cvs j. deg st v) [0..<M.m] = map (\<lambda>z. sum_list (map (deg st) (fst z))) ?ks"
      by (rule nth_equalityI) (simp_all add: M.cvs_def M.m_def)
    then show ?thesis by (simp add: M.DC_def)
  qed
  have kw: "M.K + M.DC \<le> kid_work ks"
  proof -
    have "M.K + M.DC = sum_list (map (\<lambda>z. length (fst z) + sum_list (map (deg st) (fst z))) ?ks)"
      unfolding K DC by (simp add: sum_list_addf comp_def)
    also have "\<dots> \<le> kid_work ks" unfolding kid_work_def by (rule sum_list_filter_le_nat)
    finally show ?thesis .
  qed
  have nn: "M.n = length vs" by (simp add: M.n_def)
  have dv: "M.DV = sum_list (map (deg st) vs)" by (simp add: M.DV_def)
  have "ttime (M.rmerge (replicate N False)) \<le> 90 * Suc b * (length vs + sum_list (map (deg st) vs) + kid_work ks + 1)"
  proof -
    have "M.n + M.K + M.DV + M.DC + 1 \<le> length vs + sum_list (map (deg st) vs) + kid_work ks + 1"
      using kw nn dv by linarith
    then have "90 * Suc b * (M.n + M.K + M.DV + M.DC + 1) \<le> 90 * Suc b * (length vs + sum_list (map (deg st) vs) + kid_work ks + 1)"
      by (rule mult_le_mono2)
    then show ?thesis using R(4) by linarith
  qed
  moreover have "90 * Suc b * (length vs + sum_list (map (deg st) vs) + kid_work ks + 1) \<le>
      180 * Suc b * (length vs + sum_list (map (deg st) vs) + kid_work ks)"
  proof -
    have "1 \<le> length vs" using ne by (cases vs) auto
    then have "length vs + sum_list (map (deg st) vs) + kid_work ks + 1 \<le> 2 * (length vs + sum_list (map (deg st) vs) + kid_work ks)"
      by (rule double_le)
    then have "90 * Suc b * (length vs + sum_list (map (deg st) vs) + kid_work ks + 1) \<le>
        90 * Suc b * (2 * (length vs + sum_list (map (deg st) vs) + kid_work ks))" by (rule mult_le_mono2)
    then show ?thesis by (simp add: algebra_simps)
  qed
  moreover have "ttime x = 1 + (2 * length vs + 1) + (length ks + 1) + ttime (M.rmerge (replicate N False)) + (2 * length vs + 1)"
    using ne by (simp add: x_def rcombine_def)
  ultimately have "ttime x \<le> 180 * Suc b * (length vs + sum_list (map (deg st) vs) + kid_work ks) + 4 * length vs + length ks + 4"
    by linarith
  then show ?thesis using A by blast
qed
  then show "tval x = (combine vs ks b, replicate N False, replicate N 0)" "ttime x \<le> 180 * Suc b * (length vs + sum_list (map (deg st) vs) + kid_work ks) + 4 * length vs + length ks + 4" by blast+
qed

end

end
