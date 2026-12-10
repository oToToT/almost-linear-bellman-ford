section \<open>Programs that count their steps\<close>
theory Tick
  imports Main "HOL-Library.Monad_Syntax" "HOL-Library.While_Combinator"
begin

text \<open>A unit-cost random-access machine. A program returns its value and
  the number of steps it took. Lists stand for arrays, changed in place; other data, such as
  the nodes of a leftist heap, are records that are never changed, reached by pointers. One
  step reads or writes one cell, performs one arithmetic, bit or comparison operation, makes
  one test or allocates one cell. Programs build their values only with \<open>step n e\<close>, where
  \<open>e\<close> needs at most \<open>n\<close> such operations, and by calling other counted programs, whose own
  counts are added. \<open>Flat_Steps\<close> checks both rules over every program that the solver
  reaches: each step is flat, and each list can be one array changed in place.

  A program also records \<open>tmag\<close>, the largest number in any value that one of its steps
  produced. A bound \<open>B\<close> on \<open>tmag\<close> says that a word of \<open>\<lceil>log\<^sub>2 (B + 1)\<rceil> + 1\<close> bits holds every
  number the program ever stores, so the same steps run on a word RAM with words of that
  size. \<open>mag\<close> is the largest number in a value: a natural number itself, the absolute value
  of an integer, and the largest number in any component of a pair, list, option or other
  data structure. Lengths need no bound of their own, since a list of length \<open>k\<close> costs at
  least \<open>k\<close> steps to build. Only the values that steps produce are recorded; a flat step is
  an expression of constant size, so the numbers it computes on the way, such as a product
  that a test compares, fit in a constant number of such words.\<close>

class mag =
  fixes mag :: "'a \<Rightarrow> nat"

instantiation nat :: mag begin
definition mag_nat :: "nat \<Rightarrow> nat" where "mag_nat n = n"
instance ..
end

instantiation int :: mag begin
definition mag_int :: "int \<Rightarrow> nat" where "mag_int z = nat \<bar>z\<bar>"
instance ..
end

instantiation bool :: mag begin
definition mag_bool :: "bool \<Rightarrow> nat" where "mag_bool b = 0"
instance ..
end

instantiation unit :: mag begin
definition mag_unit :: "unit \<Rightarrow> nat" where "mag_unit u = 0"
instance ..
end

instantiation prod :: (mag, mag) mag begin
definition mag_prod :: "'a \<times> 'b \<Rightarrow> nat" where "mag_prod p = max (mag (fst p)) (mag (snd p))"
instance ..
end

instantiation option :: (mag) mag begin
definition mag_option :: "'a option \<Rightarrow> nat" where "mag_option x = (case x of None \<Rightarrow> 0 | Some y \<Rightarrow> mag y)"
instance ..
end

instantiation list :: (mag) mag begin
primrec mag_list :: "'a list \<Rightarrow> nat" where
  "mag_list [] = 0"
| "mag_list (x # xs) = max (mag x) (mag_list xs)"
instance ..
end

lemma mag_simps [simp]:
  "mag (n::nat) = n" "mag (z::int) = nat \<bar>z\<bar>" "mag (b::bool) = 0" "mag (u::unit) = 0"
  "mag (a, c) = max (mag a) (mag c)" "mag (None :: 'a::mag option) = 0" "mag (Some y) = mag y"
  by (simp_all add: mag_nat_def mag_int_def mag_bool_def mag_unit_def mag_prod_def mag_option_def)

lemma mag_list_le: "mag xs \<le> B \<longleftrightarrow> (\<forall>x\<in>set xs. mag x \<le> B)"
  by (induction xs) auto

lemma mag_bool_list [simp]: "mag (xs :: bool list) = 0"
  by (induction xs) simp_all

lemma mag_add_le: "mag ((a::int) + b) \<le> mag a + mag b"
proof -
  have "nat \<bar>a + b\<bar> \<le> nat (\<bar>a\<bar> + \<bar>b\<bar>)" by (rule nat_mono[OF abs_triangle_ineq])
  then show ?thesis by (simp add: nat_add_distrib)
qed

lemma mag_diff_le: "mag ((a::int) - b) \<le> mag a + mag b"
proof -
  have "nat \<bar>a - b\<bar> \<le> nat (\<bar>a\<bar> + \<bar>b\<bar>)" by (rule nat_mono[OF abs_triangle_ineq4])
  then show ?thesis by (simp add: nat_add_distrib)
qed

lemma mag_min_le: "mag (min (a::int) b) \<le> max (mag a) (mag b)"
  by (simp add: min_def)

lemma mag_list_elem: "x \<in> set xs \<Longrightarrow> mag x \<le> mag xs"
  using mag_list_le[of xs "mag xs"] by blast

lemma mag_int_le [simp]: "mag (z::int) \<le> B \<longleftrightarrow> - int B \<le> z \<and> z \<le> int B"
  by auto

text \<open>Bounds on lists built by the usual operations.\<close>

lemma mag_append [simp]: "mag (xs @ ys) = max (mag xs) (mag ys)"
  by (induction xs) auto

lemma mag_rev [simp]: "mag (rev xs) = mag xs"
  by (induction xs) (auto simp: max.commute)

lemma mag_subset: "set ys \<subseteq> set xs \<Longrightarrow> mag xs \<le> B \<Longrightarrow> mag ys \<le> B"
  unfolding mag_list_le by blast

lemma mag_nth_le [simp]: "mag xs \<le> B \<Longrightarrow> i < length xs \<Longrightarrow> mag (xs ! i) \<le> B"
  unfolding mag_list_le by simp

lemma mag_hd_le [simp]: "mag xs \<le> B \<Longrightarrow> xs \<noteq> [] \<Longrightarrow> mag (hd xs) \<le> B"
  unfolding mag_list_le by simp

lemma mag_update_le [simp]: "mag xs \<le> B \<Longrightarrow> mag x \<le> B \<Longrightarrow> mag (xs[i := x]) \<le> B"
  unfolding mag_list_le using set_update_subset_insert[of xs i x] by blast

lemma mag_replicate_le [simp]: "mag x \<le> B \<Longrightarrow> mag (replicate n x) \<le> B"
  unfolding mag_list_le by simp

lemma mag_tl_le [simp]: "mag xs \<le> B \<Longrightarrow> mag (tl xs) \<le> B"
  by (cases xs) simp_all

lemma mag_butlast_le [simp]: "mag xs \<le> B \<Longrightarrow> mag (butlast xs) \<le> B"
  unfolding mag_list_le by (auto dest: in_set_butlastD)

lemma mag_take_le [simp]: "mag xs \<le> B \<Longrightarrow> mag (take n xs) \<le> B"
  by (rule mag_subset[OF set_take_subset])

lemma mag_drop_le [simp]: "mag xs \<le> B \<Longrightarrow> mag (drop n xs) \<le> B"
  by (rule mag_subset[OF set_drop_subset])

lemma mag_filter_le [simp]: "mag xs \<le> B \<Longrightarrow> mag (filter P xs) \<le> B"
  by (rule mag_subset) auto

lemma mag_map_le: "(\<And>x. x \<in> set xs \<Longrightarrow> mag (f x) \<le> B) \<Longrightarrow> mag (map f xs) \<le> B"
  unfolding mag_list_le by simp

lemma mag_concat_le: "(\<And>x. x \<in> set xss \<Longrightarrow> mag x \<le> B) \<Longrightarrow> mag (concat xss) \<le> B"
  unfolding mag_list_le by auto

lemma mag_upt_le: "j \<le> Suc B \<Longrightarrow> mag [i..<j] \<le> B"
  unfolding mag_list_le by auto

lemma mag_zip_le: "mag xs \<le> B \<Longrightarrow> mag ys \<le> B \<Longrightarrow> mag (zip xs ys) \<le> B"
proof (induction xs arbitrary: ys)
  case (Cons x xs) then show ?case by (cases ys) simp_all
qed simp

lemma mag_nat_list_le: "mag (xs :: nat list) \<le> B \<longleftrightarrow> (\<forall>x\<in>set xs. x \<le> B)"
  by (simp add: mag_list_le)

datatype 'a tick = Tick (tval: 'a) (ttime: nat) (tmag: nat)

definition tbind :: "'a tick \<Rightarrow> ('a \<Rightarrow> 'b tick) \<Rightarrow> 'b tick" where
  "tbind m f = Tick (tval (f (tval m))) (ttime m + ttime (f (tval m))) (max (tmag m) (tmag (f (tval m))))"

adhoc_overloading Monad_Syntax.bind tbind

definition tret :: "'a::mag \<Rightarrow> 'a tick" where "tret x = Tick x 0 (mag x)"
definition step :: "nat \<Rightarrow> 'a::mag \<Rightarrow> 'a tick" where "step n x = Tick x n (mag x)"

lemma tick_simps [simp]:
  "tval (tbind m f) = tval (f (tval m))" "ttime (tbind m f) = ttime m + ttime (f (tval m))"
  "tval (tret x) = x" "ttime (tret x) = 0" "tval (step n x) = x" "ttime (step n x) = n"
  by (simp_all add: tbind_def tret_def step_def)

lemma tmag_simps [simp]:
  "tmag (tbind m f) = max (tmag m) (tmag (f (tval m)))" "tmag (tret x) = mag x" "tmag (step n x) = mag x"
  by (simp_all add: tbind_def tret_def step_def)

text \<open>A loop \<open>while b do f\<close> whose test costs \<open>c\<close> steps. Its count is that of the run of
  \<open>while_option\<close>; the rule below shows the run ends. A potential \<open>\<Phi>\<close> that pays for every round
  pays for the loop. Its magnitude is the largest over its rounds.\<close>

definition twhile :: "nat \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a tick) \<Rightarrow> 'a \<Rightarrow> 'a tick" where
  "twhile c b f s = (case while_option (\<lambda>p. b (fst p))
       (\<lambda>p. (tval (f (fst p)), fst (snd p) + c + ttime (f (fst p)), max (snd (snd p)) (tmag (f (fst p))))) (s, 0, 0) of
     Some p \<Rightarrow> Tick (fst p) (fst (snd p) + c) (snd (snd p)) | None \<Rightarrow> Tick s 0 0)"

lemma twhile_val:
  assumes "while_option b (\<lambda>s. tval (f s)) s0 = Some s'"
  shows "tval (twhile c b f s0) = s'"
proof -
  define g where "g = (\<lambda>p. (tval (f (fst p)), fst (snd p) + c + ttime (f (fst p)), max (snd (snd p)) (tmag (f (fst p)))))"
  have "map_option fst (while_option (\<lambda>p. b (fst p)) g (s0, 0, 0)) = while_option b (\<lambda>s. tval (f s)) (fst (s0, 0::nat, 0::nat))"
    by (rule while_option_commute_invariant[where P = "\<lambda>_. True"]) (simp_all add: g_def)
  then obtain p where p: "while_option (\<lambda>p. b (fst p)) g (s0, 0, 0) = Some p" "fst p = s'"
    using assms by (cases "while_option (\<lambda>p. b (fst p)) g (s0, 0, 0)") auto
  show ?thesis using p by (simp add: twhile_def g_def[symmetric])
qed

lemma twhile_rule:
  fixes \<mu> :: "'a \<Rightarrow> nat" and \<Phi> :: "'a \<Rightarrow> int"
  assumes P0: "P s0"
    and body: "\<And>s. P s \<Longrightarrow> b s \<Longrightarrow> P (tval (f s)) \<and> \<mu> (tval (f s)) < \<mu> s \<and>
      int (ttime (f s)) + int c + \<Phi> (tval (f s)) \<le> \<Phi> s"
  shows "P (tval (twhile c b f s0))" "\<not> b (tval (twhile c b f s0))"
    "int (ttime (twhile c b f s0)) + \<Phi> (tval (twhile c b f s0)) \<le> \<Phi> s0 + int c"
proof -
  define g where "g = (\<lambda>p. (tval (f (fst p)), fst (snd p) + c + ttime (f (fst p)), max (snd (snd p)) (tmag (f (fst p)))))"
  define Q where "Q = (\<lambda>p :: 'a \<times> nat \<times> nat. P (fst p) \<and> int (fst (snd p)) + \<Phi> (fst p) \<le> \<Phi> s0)"
  have step: "Q (g p)" if "Q p" "b (fst p)" for p
  proof -
    note B = body[of "fst p"]
    have "P (fst p)" "int (fst (snd p)) + \<Phi> (fst p) \<le> \<Phi> s0" using that(1) by (simp_all add: Q_def)
    then show ?thesis using B that(2) by (simp add: Q_def g_def)
  qed
  have wf: "wf {(q, p). (Q p \<and> b (fst p)) \<and> q = g p}"
    by (rule wf_subset[OF wf_measure[of "\<lambda>p. \<mu> (fst p)"]]) (auto simp: Q_def g_def dest: body)
  have Q0: "Q (s0, 0, 0)" using P0 by (simp add: Q_def)
  obtain p' where run: "while_option (\<lambda>p. b (fst p)) g (s0, 0, 0) = Some p'"
    using wf_while_option_Some[OF wf, of "(s0, 0, 0)"] step Q0 by blast
  have Qp: "Q p'" using while_option_rule[of Q "\<lambda>p. b (fst p)" g "(s0, 0, 0)" p'] run step Q0 by blast
  have nb: "\<not> b (fst p')" using while_option_stop[OF run] .
  have tw: "twhile c b f s0 = Tick (fst p') (fst (snd p') + c) (snd (snd p'))" using run by (simp add: twhile_def g_def[symmetric])
  show "P (tval (twhile c b f s0))" "\<not> b (tval (twhile c b f s0))"
    "int (ttime (twhile c b f s0)) + \<Phi> (tval (twhile c b f s0)) \<le> \<Phi> s0 + int c"
    using Qp nb by (simp_all add: tw Q_def)
qed

text \<open>A loop stores no number above \<open>B\<close> if no round does, on the states that an invariant
  reaches; the invariant holds at the end.\<close>

lemma twhile_mag:
  fixes \<mu> :: "'a \<Rightarrow> nat"
  assumes P0: "P s0"
    and body: "\<And>s. P s \<Longrightarrow> b s \<Longrightarrow> P (tval (f s)) \<and> \<mu> (tval (f s)) < \<mu> s \<and> tmag (f s) \<le> B"
  shows "P (tval (twhile c b f s0))" "tmag (twhile c b f s0) \<le> B"
proof -
  define g where "g = (\<lambda>p. (tval (f (fst p)), fst (snd p) + c + ttime (f (fst p)), max (snd (snd p)) (tmag (f (fst p)))))"
  define Q where "Q = (\<lambda>p :: 'a \<times> nat \<times> nat. P (fst p) \<and> snd (snd p) \<le> B)"
  have step: "Q (g p)" if "Q p" "b (fst p)" for p
    using that body[of "fst p"] by (simp add: Q_def g_def)
  have wf: "wf {(q, p). (Q p \<and> b (fst p)) \<and> q = g p}"
    by (rule wf_subset[OF wf_measure[of "\<lambda>p. \<mu> (fst p)"]]) (auto simp: Q_def g_def dest: body)
  have Q0: "Q (s0, 0, 0)" using P0 by (simp add: Q_def)
  obtain p' where run: "while_option (\<lambda>p. b (fst p)) g (s0, 0, 0) = Some p'"
    using wf_while_option_Some[OF wf, of "(s0, 0, 0)"] step Q0 by blast
  have Qp: "Q p'" using while_option_rule[of Q "\<lambda>p. b (fst p)" g "(s0, 0, 0)" p'] run step Q0 by blast
  have tw: "twhile c b f s0 = Tick (fst p') (fst (snd p') + c) (snd (snd p'))" using run by (simp add: twhile_def g_def[symmetric])
  show "P (tval (twhile c b f s0))" "tmag (twhile c b f s0) \<le> B" using Qp by (simp_all add: tw Q_def)
qed

section \<open>Loops built from steps\<close>

text \<open>The steps of the band programs are \emph{flat}: a step \<open>step c e\<close> has a constant charge
  \<open>c\<close> and an expression \<open>e\<close> of constant size over unit-cost operations, or it allocates an array
  (\<open>replicate n x\<close> or \<open>[0..<n]\<close> for \<open>n + 1\<close>), or it pads the count (\<open>step k ()\<close>). The loops
  below run a flat body once per element; each equals the single step that charges the whole
  pass, so a program may be written with either. \<open>Flat_Audit\<close> checks that the programs use flat
  steps only.\<close>

lemma tick_eqI: "tval p = tval q \<Longrightarrow> ttime p = ttime q \<Longrightarrow> tmag p = tmag q \<Longrightarrow> p = q"
  by (cases p; cases q) simp

lemma tbind_cong: "m = m' \<Longrightarrow> (\<And>x. x = tval m' \<Longrightarrow> f x = f' x) \<Longrightarrow> tbind m f = tbind m' f'"
  by (simp add: tbind_def)

lemma step_pad: "do { _ \<leftarrow> step a (); step b x } = step (a + b) x"
  by (rule tick_eqI) simp_all

primrec tmap :: "nat \<Rightarrow> ('a \<Rightarrow> 'b::mag) \<Rightarrow> 'a list \<Rightarrow> 'b list tick" where
  "tmap c f [] = step 1 []"
| "tmap c f (x # xs) = do { y \<leftarrow> step c (f x); ys \<leftarrow> tmap c f xs; step 1 (y # ys) }"

lemma tmap_eq: "tmap c f xs = step ((c + 1) * length xs + 1) (map f xs)"
  by (induction xs) (rule tick_eqI; simp add: max.left_commute max.commute)+

function tupt :: "nat \<Rightarrow> (nat \<Rightarrow> 'b::mag) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'b list tick" where
  "tupt c g i n = (if i < n then do { y \<leftarrow> step c (g i); ys \<leftarrow> tupt c g (Suc i) n; step 1 (y # ys) }
     else step 1 [])"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(c, g, i, n). n - i)") auto

declare tupt.simps [simp del]

lemma tupt_eq: "tupt c g i n = step ((c + 1) * (n - i) + 1) (map g [i..<n])"
proof (induction "n - i" arbitrary: i)
  case 0 then show ?case by (simp add: tupt.simps)
next
  case (Suc k)
  then have i: "i < n" and k: "n - Suc i = k" "n - i = Suc k" by simp_all
  have u: "[i..<n] = i # [Suc i..<n]" using i by (rule upt_conv_Cons)
  have IH: "tupt c g (Suc i) n = step ((c + 1) * k + 1) (map g [Suc i..<n])"
    using Suc.hyps(1)[OF k(1)[symmetric]] unfolding k(1) .
  show ?case unfolding k(2) using i
    by (subst tupt.simps) (rule tick_eqI; simp add: u IH max.left_commute max.commute)
qed

primrec tfilter :: "nat \<Rightarrow> ('a::mag \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list tick" where
  "tfilter c P [] = step 1 []"
| "tfilter c P (x # xs) = do { b \<leftarrow> step c (P x); ys \<leftarrow> tfilter c P xs; if b then step 1 (x # ys) else step 1 ys }"

lemma tfilter_eq: "tfilter c P xs = step ((c + 1) * length xs + 1) (filter P xs)"
  by (induction xs) (rule tick_eqI; simp)+

primrec tsum :: "nat \<Rightarrow> ('a \<Rightarrow> nat) \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> nat tick" where
  "tsum c g [] a = step 1 a"
| "tsum c g (x # xs) a = do { a' \<leftarrow> step c (a + g x); tsum c g xs a' }"

lemma tsum_eq: "tsum c g xs a = step (c * length xs + 1) (a + sum_list (map g xs))"
  by (induction xs arbitrary: a) (rule tick_eqI; simp add: add.assoc)+

primrec tall :: "nat \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> bool tick" where
  "tall c P [] = step 1 True"
| "tall c P (x # xs) = do { b \<leftarrow> step c (P x); r \<leftarrow> tall c P xs; step 0 (b \<and> r) }"

lemma tall_eq: "tall c P xs = step (c * length xs + 1) (list_all P xs)"
  by (induction xs) (rule tick_eqI; simp)+

function texr :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool tick" where
  "texr c P i n = (if i < n then do { b \<leftarrow> step c (P i); r \<leftarrow> texr c P (Suc i) n; step 0 (b \<or> r) }
     else step 1 False)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(c, P, i, n). n - i)") auto

declare texr.simps [simp del]

lemma texr_eq: "texr c P i n = step (c * (n - i) + 1) (\<exists>u. i \<le> u \<and> u < n \<and> P u)"
proof (induction "n - i" arbitrary: i)
  case 0 then show ?case by (subst texr.simps) (rule tick_eqI; simp)
next
  case (Suc k)
  then have i: "i < n" and k: "n - Suc i = k" "n - i = Suc k" by simp_all
  have e: "(\<exists>u. i \<le> u \<and> u < n \<and> P u) \<longleftrightarrow> P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)"
  proof
    assume "\<exists>u. i \<le> u \<and> u < n \<and> P u"
    then obtain u where "i \<le> u" "u < n" "P u" by blast
    then show "P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)" by (cases "u = i") auto
  qed (use i Suc_leD in blast)
  have IH: "texr c P (Suc i) n = step (c * k + 1) (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)"
    using Suc.hyps(1)[OF k(1)[symmetric]] unfolding k(1) .
  show ?case unfolding k(2) using i
    by (subst texr.simps) (rule tick_eqI; simp add: e IH)
qed

primrec trev :: "nat \<Rightarrow> 'a::mag list \<Rightarrow> 'a list \<Rightarrow> 'a list tick" where
  "trev c [] acc = step 1 acc"
| "trev c (x # xs) acc = do { a \<leftarrow> step c (x # acc); trev c xs a }"

lemma trev_eq: "trev c xs acc = step (c * length xs + 1) (rev xs @ acc)"
  by (induction xs arbitrary: acc) (rule tick_eqI; simp add: max.left_commute max.commute)+

text \<open>A fold stores its intermediate states; \<open>fmid\<close> is the largest number among them.\<close>

primrec tfoldl :: "nat \<Rightarrow> ('a \<Rightarrow> 'b::mag \<Rightarrow> 'b) \<Rightarrow> 'a list \<Rightarrow> 'b \<Rightarrow> 'b tick" where
  "tfoldl c f [] s = step 1 s"
| "tfoldl c f (x # xs) s = do { s' \<leftarrow> step c (f x s); tfoldl c f xs s' }"

primrec fmid :: "('a \<Rightarrow> 'b::mag \<Rightarrow> 'b) \<Rightarrow> 'a list \<Rightarrow> 'b \<Rightarrow> nat" where
  "fmid f [] s = 0"
| "fmid f (x # xs) s = max (mag (f x s)) (fmid f xs (f x s))"

lemma tfoldl_parts: "tval (tfoldl c f xs s) = fold f xs s" "ttime (tfoldl c f xs s) = c * length xs + 1"
  "tmag (tfoldl c f xs s) = max (fmid f xs s) (mag (fold f xs s))"
  by (induction xs arbitrary: s) (simp_all add: max.assoc)

lemma tfoldl_eq: "fmid f xs s \<le> mag (fold f xs s) \<Longrightarrow> tfoldl c f xs s = step (c * length xs + 1) (fold f xs s)"
  by (rule tick_eqI) (simp_all add: tfoldl_parts max_absorb2)

lemma tfoldl_obs: "fmid f xs s \<le> max (mag s) (mag (fold f xs s)) \<Longrightarrow>
    do { _ \<leftarrow> step 0 s; tfoldl c f xs s } = do { _ \<leftarrow> step 0 s; step (c * length xs + 1) (fold f xs s) }"
  by (rule tick_eqI) (auto simp: tfoldl_parts max_def)

lemma fmid_inv:
  assumes "P s" "\<And>x a. x \<in> set xs \<Longrightarrow> P a \<Longrightarrow> P (f x a)" "\<And>a. P a \<Longrightarrow> mag a \<le> B"
  shows "fmid f xs s \<le> B"
  using assms by (induction xs arbitrary: s) simp_all

lemma fmid_bool [simp]: "fmid (f :: 'a \<Rightarrow> bool list \<Rightarrow> bool list) xs s = 0"
  by (induction xs arbitrary: s) simp_all

lemma fmid_update: "fmid (\<lambda>v a. a[v := x]) xs s \<le> max (mag s) (mag x)"
  by (rule fmid_inv[where P = "\<lambda>a. mag a \<le> max (mag s) (mag x)"])
     (simp_all add: mag_update_le)

end
