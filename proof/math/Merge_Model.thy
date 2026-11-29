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

end

end
