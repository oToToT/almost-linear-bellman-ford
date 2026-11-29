theory Merge_Model
  imports Dial_Model
begin

text \<open>
  \<open>merge\<close> of \<open>src/almost_linear.cpp\<close> (lines 343--431). Vertices of the piece are indexed by
  their position in \<open>vs\<close>. Child \<open>j\<close> (a non-empty piece of the cover, in order) contributes a
  copy of each of its vertices, with offset \<open>shift j + y\<close> for its label \<open>y\<close>. An edge \<open>u \<rightarrow> w\<close> of
  the piece links each copy of \<open>u\<close> to the copy of \<open>w\<close> of the largest colour not above its own.
  Each round closes the labels over these arcs with the bucket pass of \<open>Dial_Model\<close>, then
  makes one synchronous Bellman--Ford sweep, and stops when the sweep changes nothing.
\<close>

datatype mresult = Return "int list" | NegCycle

locale merge_ctx =
  fixes N :: nat and st :: "nat list" and to :: "nat list" and eid :: "nat list" and cst :: "int list"
    and vs :: "nat list" and index :: "nat list" and children :: "(nat list \<times> int list) list" and bound :: nat
begin

definition n :: nat where "n = length vs"
definition m :: nat where "m = length children"
definition cvs :: "nat \<Rightarrow> nat list" where "cvs j = fst (children ! j)"
definition cys :: "nat \<Rightarrow> int list" where "cys j = snd (children ! j)"

text \<open>The running shift after child \<open>j\<close> (line 352).\<close>

definition shift :: "nat \<Rightarrow> int" where
  "shift j = (\<Sum>j'\<leftarrow>[0..<Suc j]. 2 * int (length (cvs j')) + 2)"

definition total_shift :: int where
  "total_shift = (\<Sum>j\<leftarrow>[0..<m]. 2 * int (length (cvs j)) + 2)"

definition orig :: "nat list" where
  "orig = concat (map (\<lambda>j. map (\<lambda>x. index ! x) (cvs j)) [0..<m])"

definition col :: "nat list" where
  "col = concat (map (\<lambda>j. replicate (length (cvs j)) j) [0..<m])"

definition off :: "int list" where
  "off = concat (map (\<lambda>j. map (\<lambda>y. shift j + y) (cys j)) [0..<m])"

definition K :: nat where "K = length orig"

text \<open>The copies of each index, in increasing colour (lines 355--356).\<close>

definition copies :: "nat \<Rightarrow> (nat \<times> nat) list" where
  "copies u = map (\<lambda>i. (col ! i, i)) (filter (\<lambda>i. orig ! i = u) [0..<K])"

definition member :: "nat \<Rightarrow> bool" where "member w \<longleftrightarrow> w \<in> set vs"

definition region_edges :: "nat \<Rightarrow> nat list" where
  "region_edges u = filter (\<lambda>e. member (to ! e)) (out_edges st (vs ! u))"

text \<open>The copy of \<open>v\<close> of the largest colour at most \<open>c\<close> (lines 369--372).\<close>

definition target :: "nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "target v c = (let hs = filter (\<lambda>(c', i). c' \<le> c) (copies v) in if hs = [] then None else Some (snd (last hs)))"

definition arcs_of :: "nat \<Rightarrow> (nat \<times> int) list" where
  "arcs_of from = concat (map (\<lambda>e. case target (index ! (to ! e)) (col ! from) of None \<Rightarrow> []
       | Some t \<Rightarrow> [(t, cst ! (eid ! e) + off ! from - off ! t)]) (region_edges (orig ! from)))"

definition down :: "(nat \<times> int) list list" where
  "down = map arcs_of [0..<K]"

definition edges :: "(nat \<times> nat \<times> int) list" where
  "edges = concat (map (\<lambda>u. map (\<lambda>e. (u, index ! (to ! e), cst ! (eid ! e))) (region_edges u)) [0..<n])"

definition floor :: int where "floor = - 2 * int n"
definition low :: int where "low = floor - total_shift"
definition nbk :: nat where "nbk = nat (1 - low)"

text \<open>One round: the closure, the floor check, the sweep and its floor check.\<close>

definition closure :: "int list \<Rightarrow> int list" where
  "closure labels = (let key0 = map (\<lambda>i. labels ! (orig ! i) - off ! i) [0..<K] in
     case dial.drun K down key0 low nbk of Some (key, _, _) \<Rightarrow>
       map (\<lambda>u. fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (labels ! u)) [0..<n]
     | None \<Rightarrow> labels)"

definition sweep :: "int list \<Rightarrow> int list" where
  "sweep labels = fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (labels ! u + w)]) edges labels"

fun rounds_from :: "nat \<Rightarrow> int list \<Rightarrow> mresult" where
  "rounds_from 0 labels = NegCycle"
| "rounds_from (Suc k) labels = (let l1 = closure labels in
     if \<exists>u<n. l1 ! u < floor then NegCycle else
     let l2 = sweep l1 in if \<exists>u<n. l2 ! u < floor then NegCycle else
     if l2 = l1 then Return l1 else rounds_from k l2)"

definition merge :: mresult where
  "merge = rounds_from (Suc (min bound (n - 1))) (replicate n 0)"

subsection \<open>Positions in the copy list\<close>

definition base :: "nat \<Rightarrow> nat" where
  "base j = (\<Sum>j'\<leftarrow>[0..<j]. length (cvs j'))"

lemma concat_nth_split:
  fixes f :: "nat \<Rightarrow> 'a list"
  shows "i < length (concat (map f [0..<k])) \<Longrightarrow>
    \<exists>j a. j < k \<and> a < length (f j) \<and> i = (\<Sum>j'\<leftarrow>[0..<j]. length (f j')) + a
          \<and> concat (map f [0..<k]) ! i = f j ! a"
proof (induction k arbitrary: i)
  case 0 then show ?case by simp
next
  case (Suc k)
  have c: "concat (map f [0..<Suc k]) = concat (map f [0..<k]) @ f k" by simp
  show ?case
  proof (cases "i < length (concat (map f [0..<k]))")
    case True
    obtain j a where "j < k" "a < length (f j)" "i = (\<Sum>j'\<leftarrow>[0..<j]. length (f j')) + a"
      "concat (map f [0..<k]) ! i = f j ! a" using Suc.IH[OF True] by blast
    then show ?thesis using True unfolding c by (intro exI[of _ j] exI[of _ a]) (simp add: nth_append)
  next
    case False
    define a where "a = i - length (concat (map f [0..<k]))"
    have l: "length (concat (map f [0..<k])) = (\<Sum>j'\<leftarrow>[0..<k]. length (f j'))"
      by (simp add: length_concat comp_def)
    have "a < length (f k)" using Suc.prems False by (simp add: a_def c)
    then show ?thesis using False l unfolding c by (intro exI[of _ k] exI[of _ a]) (simp add: nth_append a_def)
  qed
qed

lemma concat_nth_at:
  fixes f :: "nat \<Rightarrow> 'a list"
  shows "j < k \<Longrightarrow> a < length (f j) \<Longrightarrow>
    (\<Sum>j'\<leftarrow>[0..<j]. length (f j')) + a < length (concat (map f [0..<k]))
    \<and> concat (map f [0..<k]) ! ((\<Sum>j'\<leftarrow>[0..<j]. length (f j')) + a) = f j ! a"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have c: "concat (map f [0..<Suc k]) = concat (map f [0..<k]) @ f k" by simp
  have l: "length (concat (map f [0..<k])) = (\<Sum>j'\<leftarrow>[0..<k]. length (f j'))"
    by (simp add: length_concat comp_def)
  show ?case
  proof (cases "j < k")
    case True then show ?thesis using Suc unfolding c by (simp add: nth_append)
  next
    case False
    then have "j = k" using Suc.prems by simp
    then show ?thesis using Suc.prems l unfolding c by (simp add: nth_append)
  qed
qed

end

locale merge_graph = merge_ctx +
  fixes E :: "(nat \<times> nat) set" and cw :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes csr: "length st = Suc N" "sorted st" "st ! N = length to" "length eid = length to"
    and heads: "\<And>e. e < length to \<Longrightarrow> to ! e < N \<and> eid ! e < length cst"
    and E0: "\<And>x e. x < N \<Longrightarrow> e \<in> set (out_edges st x) \<Longrightarrow> (x, to ! e) \<in> E \<and> cst ! (eid ! e) = cw x (to ! e)"
    and E0': "\<And>x y. (x, y) \<in> E \<Longrightarrow> x < N \<and> (\<exists>e \<in> set (out_edges st x). to ! e = y)"
    and lowc: "\<And>x y. (x, y) \<in> E \<Longrightarrow> -2 \<le> cw x y"
    and vsd: "distinct vs" and vsN: "set vs \<subseteq> {..<N}"
    and idx_len: "length index = N" and idx: "\<And>i. i < n \<Longrightarrow> index ! (vs ! i) = i"
    and ch: "\<And>j. j < m \<Longrightarrow> length (cys j) = length (cvs j) \<and> distinct (cvs j) \<and> set (cvs j) \<subseteq> set vs \<and> cvs j \<noteq> []"
    and cy: "\<And>j a. j < m \<Longrightarrow> a < length (cvs j) \<Longrightarrow> - 2 * int (length (cvs j)) \<le> cys j ! a \<and> cys j ! a \<le> 0"
    and feas: "\<And>j a b. j < m \<Longrightarrow> a < length (cvs j) \<Longrightarrow> b < length (cvs j) \<Longrightarrow> (cvs j ! a, cvs j ! b) \<in> E
       \<Longrightarrow> cys j ! b \<le> cys j ! a + cw (cvs j ! a) (cvs j ! b)"
begin

lemma len_orig: "K = base m"
  by (simp add: K_def orig_def base_def length_concat comp_def)

lemma len_col: "length col = K"
  by (simp add: len_orig col_def base_def length_concat comp_def)

lemma len_off: "length off = K"
proof -
  have "length off = (\<Sum>j\<leftarrow>[0..<m]. length (cys j))" by (simp add: off_def length_concat comp_def)
  also have "\<dots> = (\<Sum>j\<leftarrow>[0..<m]. length (cvs j))"
    by (rule arg_cong[of _ _ sum_list], rule map_cong) (use ch in auto)
  finally show ?thesis by (simp add: len_orig base_def)
qed

lemma copy_pos:
  assumes "i < K"
  obtains j a where "j < m" "a < length (cvs j)" "i = base j + a"
    "orig ! i = index ! (cvs j ! a)" "col ! i = j" "off ! i = shift j + cys j ! a"
proof -
  obtain j a where p: "j < m" "a < length (map (\<lambda>x. index ! x) (cvs j))"
    "i = (\<Sum>j'\<leftarrow>[0..<j]. length (map (\<lambda>x. index ! x) (cvs j'))) + a"
    "orig ! i = map (\<lambda>x. index ! x) (cvs j) ! a"
    using concat_nth_split[of i "\<lambda>j. map (\<lambda>x. index ! x) (cvs j)" m] assms by (auto simp: K_def orig_def)
  have bj: "(\<Sum>j'\<leftarrow>[0..<j]. length (map (\<lambda>x. index ! x) (cvs j'))) = base j" by (simp add: base_def comp_def)
  have a: "a < length (cvs j)" using p(2) by simp
  have "col ! i = j"
  proof -
    have "(\<Sum>j'\<leftarrow>[0..<j]. length (replicate (length (cvs j')) j')) = base j" by (simp add: base_def comp_def)
    then show ?thesis using concat_nth_at[of j m a "\<lambda>j. replicate (length (cvs j)) j"] p(1) a p(3) bj
      by (simp add: col_def)
  qed
  moreover have "off ! i = shift j + cys j ! a"
  proof -
    have "(\<Sum>j'\<leftarrow>[0..<j]. length (map (\<lambda>y. shift j' + y) (cys j'))) = base j"
      unfolding base_def by (rule arg_cong[of _ _ sum_list], rule map_cong) (use ch p(1) in auto)
    moreover have "a < length (cys j)" using a ch[OF p(1)] by simp
    ultimately show ?thesis using concat_nth_at[of j m a "\<lambda>j. map (\<lambda>y. shift j + y) (cys j)"] p(1) p(3) bj
      by (simp add: off_def)
  qed
  ultimately show ?thesis using that p(1) a p(3,4) bj by simp
qed

lemma copy_at:
  assumes j: "j < m" and a: "a < length (cvs j)"
  shows "base j + a < K" "orig ! (base j + a) = index ! (cvs j ! a)" "col ! (base j + a) = j"
    "off ! (base j + a) = shift j + cys j ! a"
proof -
  have bj: "(\<Sum>j'\<leftarrow>[0..<j]. length (map (\<lambda>x. index ! x) (cvs j'))) = base j" by (simp add: base_def comp_def)
  note c = concat_nth_at[of j m a "\<lambda>j. map (\<lambda>x. index ! x) (cvs j)"]
  show "base j + a < K" "orig ! (base j + a) = index ! (cvs j ! a)"
    using c j a bj by (simp_all add: K_def orig_def)
  have "(\<Sum>j'\<leftarrow>[0..<j]. length (replicate (length (cvs j')) j')) = base j" by (simp add: base_def comp_def)
  then show "col ! (base j + a) = j"
    using concat_nth_at[of j m a "\<lambda>j. replicate (length (cvs j)) j"] j a by (simp add: col_def)
  have "(\<Sum>j'\<leftarrow>[0..<j]. length (map (\<lambda>y. shift j' + y) (cys j'))) = base j"
    unfolding base_def by (rule arg_cong[of _ _ sum_list], rule map_cong) (use ch j in auto)
  moreover have "a < length (cys j)" using a ch[OF j] by simp
  ultimately show "off ! (base j + a) = shift j + cys j ! a"
    using concat_nth_at[of j m a "\<lambda>j. map (\<lambda>y. shift j + y) (cys j)"] j by (simp add: off_def)
qed

lemma base_Suc: "base (Suc j) = base j + length (cvs j)"
  by (simp add: base_def)

lemma base_le: "j < j' \<Longrightarrow> base j + length (cvs j) \<le> base j'"
proof (induction j')
  case 0 then show ?case by simp
next
  case (Suc j')
  then show ?case by (cases "j = j'") (auto simp: base_Suc)
qed

lemma col_mono: "i \<le> i' \<Longrightarrow> i' < K \<Longrightarrow> col ! i \<le> col ! i'"
proof -
  assume ii: "i \<le> i'" "i' < K"
  have iK: "i < K" using ii by simp
  obtain j a where p: "j < m" "a < length (cvs j)" "i = base j + a" "col ! i = j" using copy_pos[OF iK] by metis
  obtain j' a' where p': "j' < m" "a' < length (cvs j')" "i' = base j' + a'" "col ! i' = j'"
    using copy_pos[OF ii(2)] by metis
  show ?thesis
  proof (rule ccontr)
    assume "\<not> col ! i \<le> col ! i'"
    then have "j' < j" using p(4) p'(4) by simp
    then have "base j' + length (cvs j') \<le> base j" by (rule base_le)
    then show False using p(3) p'(2,3) ii(1) by simp
  qed
qed

lemma vs_index: "x \<in> set vs \<Longrightarrow> index ! x < n \<and> vs ! (index ! x) = x"
proof -
  assume "x \<in> set vs"
  then obtain i where i: "i < n" "vs ! i = x" by (auto simp: n_def in_set_conv_nth)
  then show ?thesis using idx[OF i(1)] by simp
qed

lemma child_vs: "j < m \<Longrightarrow> a < length (cvs j) \<Longrightarrow> cvs j ! a \<in> set vs"
  using ch nth_mem by blast

lemma copy_vertex: "i < K \<Longrightarrow> orig ! i < n \<and> vs ! (orig ! i) \<in> set (cvs (col ! i)) \<and> col ! i < m"
proof -
  assume i: "i < K"
  obtain j a where p: "j < m" "a < length (cvs j)" "orig ! i = index ! (cvs j ! a)" "col ! i = j"
    using copy_pos[OF i] by metis
  then show ?thesis using vs_index[OF child_vs[OF p(1,2)]] by auto
qed

text \<open>Two copies of one vertex in one child are the same copy.\<close>

lemma copy_unique:
  assumes "i < K" "i' < K" "orig ! i = orig ! i'" "col ! i = col ! i'"
  shows "i = i'"
proof -
  obtain j a where p: "j < m" "a < length (cvs j)" "i = base j + a" "orig ! i = index ! (cvs j ! a)" "col ! i = j"
    using copy_pos[OF assms(1)] by metis
  obtain j' a' where p': "j' < m" "a' < length (cvs j')" "i' = base j' + a'" "orig ! i' = index ! (cvs j' ! a')" "col ! i' = j'"
    using copy_pos[OF assms(2)] by metis
  have jj: "j' = j" using p(5) p'(5) assms(4) by simp
  have "cvs j ! a = cvs j ! a'"
    using assms(3) p(4) p'(4) jj vs_index[OF child_vs[OF p(1,2)]] vs_index[OF child_vs[OF p(1)]] p'(2) by metis
  then have "a = a'" using ch[OF p(1)] p(2) p'(2) jj by (simp add: nth_eq_iff_index_eq)
  then show ?thesis using p(3) p'(3) jj by simp
qed

lemma sorted_le_last: "sorted xs \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<le> last xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons y ys) then show ?case by (cases ys) auto
qed

lemma target_some:
  assumes "target v c = Some t"
  shows "t < K" "orig ! t = v" "col ! t \<le> c" "\<And>i. i < K \<Longrightarrow> orig ! i = v \<Longrightarrow> col ! i \<le> c \<Longrightarrow> col ! i \<le> col ! t"
proof -
  define hs where "hs = filter (\<lambda>(c', i). c' \<le> c) (copies v)"
  have ne: "hs \<noteq> []" and t: "t = snd (last hs)" using assms by (auto simp: target_def hs_def Let_def split: if_splits)
  have hs: "hs = map (\<lambda>i. (col ! i, i)) (filter (\<lambda>i. orig ! i = v \<and> col ! i \<le> c) [0..<K])"
    by (simp add: hs_def copies_def filter_map comp_def conj_commute)
  define ix where "ix = filter (\<lambda>i. orig ! i = v \<and> col ! i \<le> c) [0..<K]"
  have isne: "ix \<noteq> []" using ne by (simp add: hs ix_def)
  have tl: "t = last ix" using t isne by (simp add: hs ix_def last_map)
  have tin: "t \<in> set ix" using tl isne by simp
  then show "t < K" "orig ! t = v" "col ! t \<le> c" by (auto simp: ix_def)
  show "col ! i \<le> col ! t" if "i < K" "orig ! i = v" "col ! i \<le> c" for i
  proof -
    have "i \<in> set ix" using that by (simp add: ix_def)
    moreover have "sorted ix" unfolding ix_def by (rule sorted_wrt_filter) simp
    ultimately have "i \<le> t" using tl isne sorted_le_last by blast
    then show ?thesis using col_mono \<open>t < K\<close> by simp
  qed
qed

lemma shift_Suc: "shift (Suc j) = shift j + 2 * int (length (cvs (Suc j))) + 2"
  by (simp add: shift_def)

lemma shift_ge: "j' < j \<Longrightarrow> shift j' + 2 * int (length (cvs j)) + 2 \<le> shift j"
proof (induction j)
  case 0 then show ?case by simp
next
  case (Suc j)
  show ?case
  proof (cases "j' = j")
    case True then show ?thesis by (simp add: shift_Suc)
  next
    case False
    then have "shift j' + 2 * int (length (cvs j)) + 2 \<le> shift j" using Suc by simp
    then show ?thesis by (simp add: shift_Suc)
  qed
qed

lemma shift_pos: "2 * int (length (cvs j)) + 2 \<le> shift j"
proof (cases j)
  case 0 then show ?thesis by (simp add: shift_def)
next
  case (Suc j')
  have "0 \<le> shift j'" unfolding shift_def by (rule sum_list_nonneg) auto
  then show ?thesis using shift_ge[of j' j] Suc by simp
qed

lemma shift_le_total: "j < m \<Longrightarrow> shift j \<le> total_shift"
proof -
  assume j: "j < m"
  have "[0..<m] = [0..<Suc j] @ [Suc j..<m]"
    using upt_add_eq_append[of 0 "Suc j" "m - Suc j"] j by simp
  then have "total_shift = shift j + (\<Sum>j'\<leftarrow>[Suc j..<m]. 2 * int (length (cvs j')) + 2)"
    by (simp add: total_shift_def shift_def)
  moreover have "0 \<le> (\<Sum>j'\<leftarrow>[Suc j..<m]. 2 * int (length (cvs j')) + 2)" by (rule sum_list_nonneg) auto
  ultimately show ?thesis by simp
qed

lemma off_range: "i < K \<Longrightarrow> 2 \<le> off ! i \<and> off ! i \<le> total_shift"
proof -
  assume i: "i < K"
  obtain j a where p: "j < m" "a < length (cvs j)" "off ! i = shift j + cys j ! a"
    using copy_pos[OF i] by metis
  have "- 2 * int (length (cvs j)) \<le> cys j ! a" "cys j ! a \<le> 0" using cy[OF p(1,2)] by auto
  then show ?thesis using p(3) shift_pos[of j] shift_le_total[OF p(1)] by linarith
qed

lemma region_edge: "u < n \<Longrightarrow> e \<in> set (region_edges u) \<Longrightarrow> e \<in> set (out_edges st (vs ! u)) \<and> to ! e \<in> set vs"
  by (simp add: region_edges_def member_def)

text \<open>The arcs of the copy graph are not negative: within a child its labels form a feasible
  potential, and a step down in colour is paid for by the shift (line 373).\<close>

lemma arcs_of_props:
  assumes f: "from < K" and tl: "(t, l) \<in> set (arcs_of from)"
  shows "t < K" "0 \<le> l"
    "\<exists>e. e \<in> set (region_edges (orig ! from)) \<and> target (index ! (to ! e)) (col ! from) = Some t
          \<and> l = cst ! (eid ! e) + off ! from - off ! t"
proof -
  obtain e where e: "e \<in> set (region_edges (orig ! from))"
    "target (index ! (to ! e)) (col ! from) = Some t" "l = cst ! (eid ! e) + off ! from - off ! t"
    using tl by (auto simp: arcs_of_def split: option.splits)
  then show "\<exists>e. e \<in> set (region_edges (orig ! from)) \<and> target (index ! (to ! e)) (col ! from) = Some t
          \<and> l = cst ! (eid ! e) + off ! from - off ! t" by blast
  note ts = target_some[OF e(2)]
  show "t < K" by (rule ts(1))
  obtain j a where p: "j < m" "a < length (cvs j)" "orig ! from = index ! (cvs j ! a)" "col ! from = j"
    "off ! from = shift j + cys j ! a" using copy_pos[OF f] by metis
  obtain j' b where q: "j' < m" "b < length (cvs j')" "orig ! t = index ! (cvs j' ! b)" "col ! t = j'"
    "off ! t = shift j' + cys j' ! b" using copy_pos[OF ts(1)] by metis
  define x where "x = cvs j ! a"
  have x: "x \<in> set vs" "vs ! (orig ! from) = x"
    using child_vs[OF p(1,2)] vs_index[OF child_vs[OF p(1,2)]] p(3) by (simp_all add: x_def)
  have ou: "orig ! from < n" using vs_index[OF x(1)] p(3) by (simp add: x_def)
  have er: "e \<in> set (out_edges st x)" "to ! e \<in> set vs" using region_edge[OF ou e(1)] x(2) by auto
  define w where "w = to ! e"
  have wq: "cvs j' ! b = w"
  proof -
    have "index ! (cvs j' ! b) = index ! w" using q(3) ts(2) by (simp add: w_def)
    then show ?thesis using vs_index[OF child_vs[OF q(1,2)]] vs_index[OF er(2)] by (metis w_def)
  qed
  have xN: "x < N" using x(1) vsN by auto
  have Ec: "(x, w) \<in> E" "cst ! (eid ! e) = cw x w" using E0[OF xN er(1)] by (simp_all add: w_def)
  have jj: "j' \<le> j" using ts(3) p(4) q(4) by simp
  have ya: "- 2 * int (length (cvs j)) \<le> cys j ! a" "cys j ! a \<le> 0" using cy[OF p(1,2)] by auto
  have yb: "cys j' ! b \<le> 0" using cy[OF q(1,2)] by auto
  show "0 \<le> l"
  proof (cases "j' = j")
    case True
    have bj: "b < length (cvs j)" using q(2) True by simp
    have wj: "cvs j ! b = w" using wq True by simp
    have "(cvs j ! a, cvs j ! b) \<in> E" using Ec(1) wj by (simp add: x_def)
    then have "cys j ! b \<le> cys j ! a + cw (cvs j ! a) (cvs j ! b)" by (rule feas[OF p(1,2) bj])
    then show ?thesis using e(3) Ec(2) p(5) q(5) True wj by (simp add: x_def)
  next
    case False
    then have "j' < j" using jj by simp
    then have "shift j' + 2 * int (length (cvs j)) + 2 \<le> shift j" by (rule shift_ge)
    moreover have "-2 \<le> cw x w" using lowc[OF Ec(1)] .
    ultimately show ?thesis using e(3) Ec(2) p(5) q(5) ya yb by linarith
  qed
qed

lemma dial_ok:
  assumes ls: "length ls = n" "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0"
  shows "dial K down (map (\<lambda>i. ls ! (orig ! i) - off ! i) [0..<K]) low nbk"
proof
  show "length down = K" by (simp add: down_def)
  show "v < K \<and> 0 \<le> l" if "u < K" "(v, l) \<in> set (down ! u)" for u v l
  proof -
    have "down ! u = arcs_of u" using that(1) by (simp add: down_def)
    then show ?thesis using arcs_of_props[OF that(1)] that(2) by simp
  qed
  show "length (map (\<lambda>i. ls ! (orig ! i) - off ! i) [0..<K]) = K" by simp
  show "low \<le> map (\<lambda>i. ls ! (orig ! i) - off ! i) [0..<K] ! v
      \<and> map (\<lambda>i. ls ! (orig ! i) - off ! i) [0..<K] ! v < low + int nbk" if "v < K" for v
  proof -
    have "orig ! v < n" using copy_vertex[OF that] by simp
    then have b: "floor \<le> ls ! (orig ! v)" "ls ! (orig ! v) \<le> 0" using ls(2) by auto
    have o: "2 \<le> off ! v" "off ! v \<le> total_shift" using off_range[OF that] by auto
    have "low \<le> 1" using o by (simp add: low_def floor_def)
    then have "low + int nbk = 1" by (simp add: nbk_def)
    then show ?thesis using b o that by (simp add: low_def)
  qed
qed

lemma fold_min:
  "fold (\<lambda>i acc. min acc (f i)) xs a \<le> a \<and> (\<forall>i \<in> set xs. fold (\<lambda>i acc. min acc (f i)) xs a \<le> f i)
   \<and> (fold (\<lambda>i acc. min acc (f i)) xs a = a \<or> (\<exists>i \<in> set xs. fold (\<lambda>i acc. min acc (f i)) xs a = f i))"
  for f :: "nat \<Rightarrow> int"
proof (induction xs arbitrary: a)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  note IH = Cons.IH[of "min a (f x)"]
  show ?case
  proof (cases "fold (\<lambda>i acc. min acc (f i)) xs (min a (f x)) = min a (f x)")
    case True then show ?thesis using IH by (auto simp: min_def)
  next
    case False then show ?thesis using IH by (auto simp: min_def)
  qed
qed

definition key0_of :: "int list \<Rightarrow> int list" where
  "key0_of ls = map (\<lambda>i. ls ! (orig ! i) - off ! i) [0..<K]"

lemma closure_props:
  assumes ls: "length ls = n" "\<And>u. u < n \<Longrightarrow> floor \<le> ls ! u \<and> ls ! u \<le> 0"
  obtains key where "length key = K"
    "\<And>i. i < K \<Longrightarrow> \<exists>s p. s < K \<and> walk (dial.carcs K down) s p i \<and> key ! i = key0_of ls ! s + weight p"
    "\<And>i s p. i < K \<Longrightarrow> s < K \<Longrightarrow> walk (dial.carcs K down) s p i \<Longrightarrow> key ! i \<le> key0_of ls ! s + weight p"
    "length (closure ls) = n"
    "\<And>u. u < n \<Longrightarrow> closure ls ! u \<le> ls ! u"
    "\<And>u i. u < n \<Longrightarrow> i < K \<Longrightarrow> orig ! i = u \<Longrightarrow> closure ls ! u \<le> key ! i + off ! i"
    "\<And>u. u < n \<Longrightarrow> closure ls ! u = ls ! u \<or> (\<exists>i<K. orig ! i = u \<and> closure ls ! u = key ! i + off ! i)"
proof -
  interpret D: dial K down "key0_of ls" low nbk using dial_ok[OF ls] by (simp add: key0_of_def)
  obtain key bk j where r: "D.drun = Some (key, bk, j)" "length key = K"
    "\<forall>v<K. D.achieved key v \<and> (\<forall>s p. s < K \<longrightarrow> walk D.carcs s p v \<longrightarrow> key ! v \<le> key0_of ls ! s + weight p)"
    using D.drun_result by blast
  have cl: "closure ls = map (\<lambda>u. fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (ls ! u)) [0..<n]"
    using r(1) by (simp add: closure_def key0_of_def[symmetric] D.drun_def)
  have cps: "set (map snd (copies u)) = {i. i < K \<and> orig ! i = u}" for u
    by (auto simp: copies_def)
  show ?thesis
  proof (rule that)
    show "length key = K" by (rule r(2))
    show "\<exists>s p. s < K \<and> walk D.carcs s p i \<and> key ! i = key0_of ls ! s + weight p" if "i < K" for i
      using r(3) that unfolding D.achieved_def by blast
    show "key ! i \<le> key0_of ls ! s + weight p" if "i < K" "s < K" "walk D.carcs s p i" for i s p
      using r(3) that by blast
    show "length (closure ls) = n" by (simp add: cl)
    fix u assume u: "u < n"
    note fm = fold_min[of "\<lambda>i. key ! i + off ! i" "map snd (copies u)" "ls ! u"]
    have cu: "closure ls ! u = fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (ls ! u)"
      using u by (simp add: cl)
    show "closure ls ! u \<le> ls ! u" using fm cu by simp
    show "closure ls ! u \<le> key ! i + off ! i" if "i < K" "orig ! i = u" for i
    proof -
      have mem: "i \<in> set (map snd (copies u))" using cps[of u] that by blast
      have "fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (ls ! u) \<le> key ! i + off ! i"
        using fm mem by blast
      then show ?thesis using cu by simp
    qed
    show "closure ls ! u = ls ! u \<or> (\<exists>i<K. orig ! i = u \<and> closure ls ! u = key ! i + off ! i)"
    proof -
      have "fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (ls ! u) = ls ! u
          \<or> (\<exists>i \<in> set (map snd (copies u)). fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (ls ! u)
                 = key ! i + off ! i)" using fm by blast
      then show ?thesis
      proof
        assume "fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (ls ! u) = ls ! u"
        then show ?thesis using cu by simp
      next
        assume "\<exists>i \<in> set (map snd (copies u)). fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (ls ! u)
                 = key ! i + off ! i"
        then obtain i where i: "i \<in> set (map snd (copies u))"
          "fold (\<lambda>i acc. min acc (key ! i + off ! i)) (map snd (copies u)) (ls ! u) = key ! i + off ! i" by blast
        have "i < K" "orig ! i = u" using i(1) cps[of u] by auto
        then show ?thesis using i(2) cu by (intro disjI2 exI[of _ i]) simp
      qed
    qed
  qed
qed

end

end
