theory Dijkstra_Model
  imports Scan_Model Heap_Model
begin

text \<open>
  The final pass of \<open>src/mikan.cpp\<close>. After the scaling loop every
  reduced length \<open>sc e + 2 + pr u - pr v\<close> is non-negative, and Dijkstra from vertex 0 under
  these lengths gives exact distances. The heap keeps stale entries: an improved vertex is
  pushed again, and a popped entry whose key differs from the label is skipped.

  A vertex is \<^emph>\<open>settled\<close> when it is reached and the heap holds no entry with its label.
  Settled vertices keep their labels, and their out-edges are relaxed. Each vertex settles
  once, so the loop pops at most one entry per edge plus one.
\<close>

definition red :: "nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "red to sc pr u e = sc ! e + 2 + pr ! u - pr ! (to ! e)"

definition rarcs :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> arc list" where
  "rarcs n st to sc pr = concat (map (\<lambda>u. map (\<lambda>e. (u, to ! e, red to sc pr u e)) (out_edges st u)) [0..<n])"

lemma in_rarcs:
  "(a, b, c) \<in> set (rarcs n st to sc pr)
     \<longleftrightarrow> (\<exists>e. a < n \<and> e \<in> set (out_edges st a) \<and> b = to ! e \<and> c = red to sc pr a e)"
  unfolding rarcs_def by auto

definition dpre :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "dpre n st to sc pr \<longleftrightarrow> csr n st to sc \<and> 0 < n \<and> n < 2 ^ 62 \<and> Suc (length to) < 2 ^ 62 \<and> length pr = n
     \<and> (\<forall>e < length to. \<bar>sc ! e\<bar> \<le> 2 ^ 128) \<and> (\<forall>v < n. \<bar>pr ! v\<bar> \<le> 2 ^ 250)
     \<and> (\<forall>u < n. \<forall>e \<in> set (out_edges st u). 0 \<le> red to sc pr u e)"

text \<open>Heap correctness needs only CSR shape, a source and nonnegative reduced
  lengths. The additional hypotheses in dpre are for finite machine arithmetic.\<close>
definition nonnegative_csr where
  "nonnegative_csr n st to sc pr \<longleftrightarrow> csr n st to sc \<and> 0<n \<and> length pr=n \<and>
     (\<forall>u<n. \<forall>e\<in>set(out_edges st u). 0\<le>red to sc pr u e)"

lemma dpre_nonnegative: "dpre n st to sc pr \<Longrightarrow> nonnegative_csr n st to sc pr"
  by (simp add: dpre_def nonnegative_csr_def)

lemma dpre_head_unbounded:
  assumes "nonnegative_csr n st to sc pr" "u < n" "e \<in> set (out_edges st u)"
  shows "e < length to" "to ! e < n"
proof -
  have c: "csr n st to sc" using assms(1) by (simp add: nonnegative_csr_def)
  show e: "e < length to" by (rule out_edges_bound[OF c assms(2,3)])
  show "to ! e < n" using c e by (simp add: csr_def)
qed

lemma dpre_red_unbounded: "nonnegative_csr n st to sc pr \<Longrightarrow> u < n \<Longrightarrow> e \<in> set (out_edges st u) \<Longrightarrow> 0 \<le> red to sc pr u e"
  by (simp add: nonnegative_csr_def)

lemma rarcs_props_unbounded:
  assumes "nonnegative_csr n st to sc pr" "(a, b, c) \<in> set (rarcs n st to sc pr)"
  shows "a < n" "b < n" "0 \<le> c"
  using assms dpre_head_unbounded[OF assms(1)] dpre_red_unbounded[OF assms(1)] by (auto simp: in_rarcs)

lemma weight_Cons: "walk_weight ((a, b, c) # p) = c + walk_weight p"
  by (simp add: walk_weight_def)

lemma walk_snoc_iff: "is_arc_walk A x (p @ [(a, b, c)]) y \<longleftrightarrow> is_arc_walk A x p a \<and> (a, b, c) \<in> set A \<and> b = y"
proof (induction p arbitrary: x)
  case Nil then show ?case by auto
next
  case (Cons q p) then show ?case by (cases q) auto
qed

lemma walk_nonneg_unbounded: "nonnegative_csr n st to sc pr \<Longrightarrow> is_arc_walk (rarcs n st to sc pr) x p y \<Longrightarrow> 0 \<le> walk_weight p"
proof (induction p arbitrary: x)
  case Nil then show ?case by (simp add: walk_weight_def)
next
  case (Cons q p)
  obtain a b c where q: "q = (a, b, c)" by (cases q)
  have "0 \<le> c" using Cons(3) rarcs_props_unbounded(3)[OF Cons(2)] by (auto simp: q)
  moreover have "0 \<le> walk_weight p" using Cons.IH[of b] Cons.prems by (auto simp: q)
  ultimately show ?case by (simp add: q weight_Cons)
qed

subsection \<open>The state and one step\<close>

type_synonym dstate = "int list \<times> bool list \<times> helem list"

definition relax_d :: "nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> dstate \<Rightarrow> dstate" where
  "relax_d to sc pr u k e = (\<lambda>(lab, fin, h). let v = to ! e; nk = k + red to sc pr u e in
     if \<not> fin ! v \<or> nk < lab ! v then (lab[v := nk], fin[v := True], push h (nk, v)) else (lab, fin, h))"

definition settle :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> dstate \<Rightarrow> dstate" where
  "settle st to sc pr u k s = fold (relax_d to sc pr u k) (out_edges st u) s"

definition dstep :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dstate \<Rightarrow> dstate" where
  "dstep st to sc pr s = (case s of (lab, fin, h) \<Rightarrow> (case h ! 0 of (k, u) \<Rightarrow>
     if k = lab ! u then settle st to sc pr u k (lab, fin, pop h) else (lab, fin, pop h)))"

definition dstate0 :: "nat \<Rightarrow> dstate" where
  "dstate0 n = (replicate n 0, (replicate n False)[0 := True], [(0, 0)])"

definition settled :: "dstate \<Rightarrow> nat \<Rightarrow> bool" where
  "settled s x = (case s of (lab, fin, h) \<Rightarrow> fin ! x \<and> (lab ! x, x) \<notin> set h)"

text \<open>The loop invariant. Settled vertices have relaxed their out-edges and lie below every key.\<close>

definition dinv :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> dstate \<Rightarrow> bool" where
  "dinv n st to sc pr s \<longleftrightarrow> (case s of (lab, fin, h) \<Rightarrow>
     length lab = n \<and> length fin = n \<and> heap_ok h
   \<and> (\<forall>(k, w) \<in> set h. w < n \<and> fin ! w \<and> lab ! w \<le> k)
   \<and> (\<forall>v<n. fin ! v \<longrightarrow> (\<exists>p. is_arc_walk (rarcs n st to sc pr) 0 p v \<and> walk_weight p = lab ! v))
   \<and> (\<forall>x<n. settled s x \<longrightarrow> (\<forall>e \<in> set (out_edges st x).
        fin ! (to ! e) \<and> lab ! (to ! e) \<le> lab ! x + red to sc pr x e))
   \<and> (\<forall>x<n. settled s x \<longrightarrow> (\<forall>(k, w) \<in> set h. lab ! x \<le> k))
   \<and> (\<forall>v<n. count (mset h) (lab ! v, v) \<le> 1)
   \<and> fin ! 0 \<and> lab ! 0 \<le> 0)"

text \<open>While \<open>u\<close> relaxes its edges: \<open>S\<close> is the settled set, now including \<open>u\<close>, and \<open>es\<close> the edges done.\<close>

definition sinv :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> int
                    \<Rightarrow> nat list \<Rightarrow> dstate \<Rightarrow> bool" where
  "sinv n st to sc pr S u k es s \<longleftrightarrow> (case s of (lab, fin, h) \<Rightarrow>
     length lab = n \<and> length fin = n \<and> heap_ok h
   \<and> (\<forall>(key, w) \<in> set h. w < n \<and> fin ! w \<and> lab ! w \<le> key \<and> k \<le> key)
   \<and> (\<forall>v<n. fin ! v \<longrightarrow> (\<exists>p. is_arc_walk (rarcs n st to sc pr) 0 p v \<and> walk_weight p = lab ! v))
   \<and> S \<subseteq> {..<n} \<and> (\<forall>x<n. settled s x \<longleftrightarrow> x \<in> S)
   \<and> (\<forall>x\<in>S. lab ! x \<le> k) \<and> u \<in> S \<and> lab ! u = k
   \<and> (\<forall>x\<in>S - {u}. \<forall>e \<in> set (out_edges st x).
        fin ! (to ! e) \<and> lab ! (to ! e) \<le> lab ! x + red to sc pr x e)
   \<and> (\<forall>e \<in> set es. fin ! (to ! e) \<and> lab ! (to ! e) \<le> k + red to sc pr u e)
   \<and> (\<forall>x\<in>S. \<forall>(key, w) \<in> set h. lab ! x \<le> key)
   \<and> (\<forall>v<n. count (mset h) (lab ! v, v) \<le> 1)
   \<and> fin ! 0 \<and> lab ! 0 \<le> 0 \<and> set es \<subseteq> set (out_edges st u))"

lemma relax_sinv_unbounded:
  assumes pre: "nonnegative_csr n st to sc pr" and u: "u < n" and e: "e \<in> set (out_edges st u)"
    and J: "sinv n st to sc pr S u k es s"
  shows "sinv n st to sc pr S u k (es @ [e]) (relax_d to sc pr u k e s)"
proof -
  obtain lab fin h where s: "s = (lab, fin, h)" by (cases s)
  define A where "A = rarcs n st to sc pr"
  define v where "v = to ! e"
  define nk where "nk = k + red to sc pr u e"
  have v: "v < n" using dpre_head_unbounded[OF pre u e] by (simp add: v_def)
  have r0: "0 \<le> red to sc pr u e" by (rule dpre_red_unbounded[OF pre u e])
  have J': "length lab = n" "length fin = n" "heap_ok h"
    "\<forall>(key, w) \<in> set h. w < n \<and> fin ! w \<and> lab ! w \<le> key \<and> k \<le> key"
    "\<forall>v<n. fin ! v \<longrightarrow> (\<exists>p. is_arc_walk A 0 p v \<and> walk_weight p = lab ! v)"
    "S \<subseteq> {..<n}" "\<forall>x<n. settled (lab, fin, h) x \<longleftrightarrow> x \<in> S"
    "\<forall>x\<in>S. lab ! x \<le> k" "u \<in> S" "lab ! u = k"
    "\<forall>x\<in>S - {u}. \<forall>e \<in> set (out_edges st x). fin ! (to ! e) \<and> lab ! (to ! e) \<le> lab ! x + red to sc pr x e"
    "\<forall>e \<in> set es. fin ! (to ! e) \<and> lab ! (to ! e) \<le> k + red to sc pr u e"
    "\<forall>x\<in>S. \<forall>(key, w) \<in> set h. lab ! x \<le> key"
    "\<forall>v<n. count (mset h) (lab ! v, v) \<le> 1"
    "fin ! 0" "lab ! 0 \<le> 0" "set es \<subseteq> set (out_edges st u)"
    using J unfolding sinv_def s A_def by auto
  have fu: "fin ! u" using J'(7)[rule_format, OF u] J'(9) by (simp add: settled_def)
  show ?thesis
  proof (cases "\<not> fin ! v \<or> nk < lab ! v")
    case False
    then have r: "relax_d to sc pr u k e s = s"
      by (simp add: relax_d_def s v_def nk_def Let_def)
    have "fin ! v \<and> lab ! v \<le> k + red to sc pr u e" using False by (simp add: nk_def)
    then have "sinv n st to sc pr S u k (es @ [e]) s"
      using J e unfolding s sinv_def v_def by auto
    then show ?thesis by (simp only: r)
  next
    case True
    define lab' where "lab' = lab[v := nk]"
    define fin' where "fin' = fin[v := True]"
    define h' where "h' = push h (nk, v)"
    have r: "relax_d to sc pr u k e s = (lab', fin', h')"
      using True by (simp add: relax_d_def s v_def nk_def Let_def lab'_def fin'_def h'_def)
    have pc: "heap_ok h'" "mset h' = mset h + {#(nk, v)#}"
      using push_correct[OF J'(3)] by (simp_all add: h'_def)
    have seth: "set h' = insert (nk, v) (set h)"
      using arg_cong[OF pc(2), of set_mset] by simp
    have vS: "v \<notin> S"
    proof
      assume "v \<in> S"
      then have "fin ! v" "lab ! v \<le> k"
        using J'(6,7,8) v by (auto simp: settled_def)
      then show False using True r0 by (simp add: nk_def)
    qed
    have uv: "u \<noteq> v" using vS J'(9) by auto
    have l'S: "lab' ! x = lab ! x" if "x \<in> S" for x
    proof -
      have "x \<noteq> v" using that vS by auto
      then show ?thesis by (simp add: lab'_def)
    qed
    have l'x: "lab' ! x = lab ! x" if "x \<noteq> v" for x using that by (simp add: lab'_def)
    have f'x: "fin' ! x = fin ! x" if "x \<noteq> v" for x using that by (simp add: fin'_def)
    have l'v: "lab' ! v = nk" "fin' ! v" using v J'(1,2) by (simp_all add: lab'_def fin'_def)
    have nov: "(nk, v) \<notin> set h"
    proof
      assume "(nk, v) \<in> set h"
      then have "fin ! v" "lab ! v \<le> nk" using J'(4) by auto
      then show False using True by simp
    qed
    have kn: "k \<le> nk" using r0 by (simp add: nk_def)
    have mono: "lab' ! y \<le> lab ! y \<and> fin' ! y" if "y < n" "fin ! y" for y
    proof (cases "y = v")
      case True then show ?thesis using that \<open>\<not> fin ! v \<or> nk < lab ! v\<close> J'(1,2) by (simp add: lab'_def fin'_def)
    next
      case False then show ?thesis using that by (simp add: lab'_def fin'_def)
    qed
    have walk_v: "\<exists>p. is_arc_walk A 0 p v \<and> walk_weight p = nk"
    proof -
      obtain p where p: "is_arc_walk A 0 p u" "walk_weight p = k" using J'(5,10) fu u by auto
      have "(u, v, red to sc pr u e) \<in> set A"
        using u e by (auto simp: A_def in_rarcs v_def)
      then have "is_arc_walk A 0 (p @ [(u, v, red to sc pr u e)]) v" using p(1) by (simp add: walk_snoc_iff)
      moreover have "walk_weight (p @ [(u, v, red to sc pr u e)]) = nk"
        using p(2) weight_snoc by (simp add: nk_def)
      ultimately show ?thesis by blast
    qed
    have sett: "settled (lab', fin', h') x \<longleftrightarrow> settled (lab, fin, h) x" if "x \<noteq> v" for x
      using that by (simp add: settled_def l'x f'x seth)
    have sett_v: "\<not> settled (lab', fin', h') v" by (simp add: settled_def l'v seth)
    have cnt: "count (mset h') (lab' ! y, y) \<le> 1" if "y < n" for y
    proof (cases "y = v")
      case True
      have "count (mset h) (nk, v) = 0" using nov by (simp add: count_eq_zero_iff)
      then show ?thesis using True pc(2) l'v by simp
    next
      case False
      then show ?thesis using J'(14) that pc(2) l'x by simp
    qed
    have "length lab' = n" "length fin' = n" using J'(1,2) by (simp_all add: lab'_def fin'_def)
    moreover have "\<forall>(key, w) \<in> set h'. w < n \<and> fin' ! w \<and> lab' ! w \<le> key \<and> k \<le> key"
    proof (intro ballI, clarify)
      fix key w assume "(key, w) \<in> set h'"
      then consider "(key, w) = (nk, v)" | "(key, w) \<in> set h" using seth by auto
      then show "w < n \<and> fin' ! w \<and> lab' ! w \<le> key \<and> k \<le> key"
      proof cases
        case 1 then show ?thesis using v l'v kn by simp
      next
        case 2
        then have o: "w < n" "fin ! w" "lab ! w \<le> key" "k \<le> key" using J'(4) by auto
        show ?thesis
        proof (cases "w = v")
          case True then show ?thesis using o l'v \<open>fin ! w\<close> \<open>\<not> fin ! v \<or> nk < lab ! v\<close> by auto
        next
          case False then show ?thesis using o l'x f'x by simp
        qed
      qed
    qed
    moreover have "\<forall>y<n. fin' ! y \<longrightarrow> (\<exists>p. is_arc_walk A 0 p y \<and> walk_weight p = lab' ! y)"
    proof (intro allI impI)
      fix y assume y: "y < n" "fin' ! y"
      show "\<exists>p. is_arc_walk A 0 p y \<and> walk_weight p = lab' ! y"
      proof (cases "y = v")
        case True then show ?thesis using walk_v l'v by simp
      next
        case False then show ?thesis using J'(5) y l'x f'x by simp
      qed
    qed
    moreover have "\<forall>x<n. settled (lab', fin', h') x \<longleftrightarrow> x \<in> S"
    proof (intro allI impI)
      fix x assume x: "x < n"
      show "settled (lab', fin', h') x \<longleftrightarrow> x \<in> S"
      proof (cases "x = v")
        case True then show ?thesis using sett_v vS by simp
      next
        case False then show ?thesis using sett[OF False] J'(7) x by simp
      qed
    qed
    moreover have "\<forall>x\<in>S. lab' ! x \<le> k" using J'(8) l'S by simp
    moreover have "lab' ! u = k" using J'(10) uv l'x by simp
    moreover have "\<forall>x\<in>S - {u}. \<forall>e \<in> set (out_edges st x).
        fin' ! (to ! e) \<and> lab' ! (to ! e) \<le> lab' ! x + red to sc pr x e"
    proof (intro ballI)
      fix x e' assume x: "x \<in> S - {u}" and e': "e' \<in> set (out_edges st x)"
      have o: "fin ! (to ! e')" "lab ! (to ! e') \<le> lab ! x + red to sc pr x e'"
        using J'(11) x e' by auto
      have "x < n" using x J'(6) by auto
      then have "to ! e' < n" using dpre_head_unbounded[OF pre _ e'] by simp
      then have "lab' ! (to ! e') \<le> lab ! (to ! e') \<and> fin' ! (to ! e')" using mono o(1) by blast
      then show "fin' ! (to ! e') \<and> lab' ! (to ! e') \<le> lab' ! x + red to sc pr x e'"
        using o(2) l'S[of x] x by auto
    qed
    moreover have "\<forall>e' \<in> set (es @ [e]). fin' ! (to ! e') \<and> lab' ! (to ! e') \<le> k + red to sc pr u e'"
    proof
      fix e' assume "e' \<in> set (es @ [e])"
      then consider "e' \<in> set es" | "e' = e" by auto
      then show "fin' ! (to ! e') \<and> lab' ! (to ! e') \<le> k + red to sc pr u e'"
      proof cases
        case 1
        then have o: "fin ! (to ! e')" "lab ! (to ! e') \<le> k + red to sc pr u e'" using J'(12) by auto
        then have "to ! e' < n" using dpre_head_unbounded[OF pre u] J'(17) \<open>e' \<in> set es\<close> by blast
        then have "lab' ! (to ! e') \<le> lab ! (to ! e') \<and> fin' ! (to ! e')" using mono o(1) by blast
        then show ?thesis using o(2) by simp
      next
        case 2 then show ?thesis using l'v by (simp add: v_def nk_def)
      qed
    qed
    moreover have "\<forall>x\<in>S. \<forall>(key, w) \<in> set h'. lab' ! x \<le> key"
    proof (intro ballI, clarify)
      fix x key w assume x: "x \<in> S" and kw: "(key, w) \<in> set h'"
      then consider "(key, w) = (nk, v)" | "(key, w) \<in> set h" using seth by auto
      then show "lab' ! x \<le> key"
      proof cases
        case 1
        have "lab ! x \<le> k" using J'(8) x by blast
        then show ?thesis using 1 kn l'S[OF x] by simp
      next
        case 2 then show ?thesis using J'(13) x l'S[OF x] by auto
      qed
    qed
    moreover have "\<forall>y<n. count (mset h') (lab' ! y, y) \<le> 1" using cnt by blast
    moreover have "fin' ! 0"
    proof (cases "v = 0")
      case True then show ?thesis using l'v(2) by simp
    next
      case False then show ?thesis using J'(15) f'x[OF False[symmetric]] by simp
    qed
    moreover have "lab' ! 0 \<le> 0"
    proof (cases "v = 0")
      case v0: True
      then have "nk < lab ! 0" using True J'(15) by simp
      then show ?thesis using v0 l'v(1) J'(16) by simp
    next
      case False then show ?thesis using J'(16) l'x[OF False[symmetric]] by simp
    qed
    ultimately show ?thesis using J'(6,9,17) e pc(1) unfolding r sinv_def A_def by simp
  qed
qed

lemma relax_len:
  assumes "heap_ok (snd (snd s))"
  shows "length (snd (snd (relax_d to sc pr u k e s))) \<le> Suc (length (snd (snd s)))"
proof -
  obtain lab fin h where s: "s = (lab, fin, h)" by (cases s)
  show ?thesis using assms by (simp add: s relax_d_def Let_def push_correct)
qed

lemma fold_relax_sinv_unbounded:
  assumes pre: "nonnegative_csr n st to sc pr" and u: "u < n"
  shows "sinv n st to sc pr S u k es s \<Longrightarrow> set es' \<subseteq> set (out_edges st u)
     \<Longrightarrow> sinv n st to sc pr S u k (es @ es') (fold (relax_d to sc pr u k) es' s)
       \<and> length (snd (snd (fold (relax_d to sc pr u k) es' s))) \<le> length (snd (snd s)) + length es'"
proof (induction es' arbitrary: es s)
  case Nil then show ?case by simp
next
  case (Cons e es')
  have J: "sinv n st to sc pr S u k (es @ [e]) (relax_d to sc pr u k e s)"
    using relax_sinv_unbounded[OF pre u _ Cons.prems(1)] Cons.prems(2) by simp
  have ho: "heap_ok (snd (snd s))" using Cons.prems(1) by (cases s) (simp add: sinv_def)
  have l: "length (snd (snd (relax_d to sc pr u k e s))) \<le> Suc (length (snd (snd s)))"
    by (rule relax_len[OF ho])
  show ?case using Cons.IH[OF J] Cons.prems(2) l by auto
qed

lemma pop_count:
  assumes "heap_ok h" "h \<noteq> []"
  shows "count (mset (pop h)) y = count (mset h) y - (if y = h ! 0 then 1 else 0)"
  using pop_correct[OF assms] by simp

lemma pop_mem:
  assumes "heap_ok h" "h \<noteq> []" "y \<noteq> h ! 0"
  shows "y \<in> set (pop h) \<longleftrightarrow> y \<in> set h"
proof -
  have c: "count (mset (pop h)) y = count (mset h) y" using pop_count[OF assms(1,2)] assms(3) by simp
  have "y \<in># mset (pop h) \<longleftrightarrow> y \<in># mset h"
    unfolding count_greater_zero_iff[symmetric] using c by simp
  then show ?thesis by simp
qed

lemma pop_sub:
  assumes "heap_ok h" "h \<noteq> []" "y \<in> set (pop h)"
  shows "y \<in> set h"
proof -
  have "y \<in># mset (pop h)" using assms(3) by simp
  then have "y \<in># mset h - {#h ! 0#}" using pop_correct[OF assms(1,2)] by simp
  then have "y \<in># mset h" by (rule in_diffD)
  then show ?thesis by simp
qed

lemma dinv_facts:
  assumes "dinv n st to sc pr (lab, fin, h)"
  shows "length lab = n" "length fin = n" "heap_ok h"
    "\<forall>(k, w) \<in> set h. w < n \<and> fin ! w \<and> lab ! w \<le> k"
    "\<forall>v<n. fin ! v \<longrightarrow> (\<exists>p. is_arc_walk (rarcs n st to sc pr) 0 p v \<and> walk_weight p = lab ! v)"
    "\<forall>x<n. settled (lab, fin, h) x \<longrightarrow> (\<forall>e \<in> set (out_edges st x).
        fin ! (to ! e) \<and> lab ! (to ! e) \<le> lab ! x + red to sc pr x e)"
    "\<forall>x<n. settled (lab, fin, h) x \<longrightarrow> (\<forall>(k, w) \<in> set h. lab ! x \<le> k)"
    "\<forall>v<n. count (mset h) (lab ! v, v) \<le> 1"
    "fin ! 0" "lab ! 0 \<le> 0"
  using assms unfolding dinv_def by auto

lemma settle_start:
  assumes I: "dinv n st to sc pr (lab, fin, h)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k, u)" and ku: "k = lab ! u"
  defines "S \<equiv> insert u {x. x < n \<and> settled (lab, fin, h) x}"
  shows "sinv n st to sc pr S u k [] (lab, fin, pop h)" "u < n" "\<not> settled (lab, fin, h) u"
proof -
  note F = dinv_facts[OF I]
  have mem: "(k, u) \<in> set h" using ne hk nth_mem[of 0 h] by auto
  then show u: "u < n" using F(4) by auto
  have fu: "fin ! u" using mem F(4) by auto
  show ns: "\<not> settled (lab, fin, h) u" using mem ku by (simp add: settled_def)
  note P = pop_correct[OF F(3) ne]
  have kmin: "\<forall>(key, w) \<in> set h. k \<le> key" using P hk by auto
  have c0: "0 < count (mset h) (k, u)" using mem by simp
  have "count (mset h) (k, u) \<le> 1" using F(8) u ku by simp
  then have c1: "count (mset h) (k, u) = 1" using c0 by linarith
  have nu: "(k, u) \<notin> set (pop h)"
    using pop_count[OF F(3) ne, of "(k, u)"] c1 hk by (simp flip: count_greater_zero_iff)
  have sub: "y \<in> set (pop h) \<Longrightarrow> y \<in> set h" for y by (rule pop_sub[OF F(3) ne])
  have sett: "settled (lab, fin, pop h) x \<longleftrightarrow> x \<in> S" if "x < n" for x
  proof (cases "x = u")
    case True then show ?thesis using fu nu ku by (simp add: settled_def S_def)
  next
    case False
    then have "(lab ! x, x) \<noteq> h ! 0" using hk by simp
    then show ?thesis using pop_mem[OF F(3) ne] False that by (simp add: settled_def S_def)
  qed
  have SB: "\<forall>x\<in>S. lab ! x \<le> k"
  proof
    fix x assume "x \<in> S"
    then consider "x = u" | "x < n" "settled (lab, fin, h) x" by (auto simp: S_def)
    then show "lab ! x \<le> k"
    proof cases
      case 1 then show ?thesis using ku by simp
    next
      case 2 then show ?thesis using F(7) mem by fastforce
    qed
  qed
  have SD: "\<forall>x\<in>S. \<forall>(key, w) \<in> set (pop h). lab ! x \<le> key"
  proof (intro ballI, clarify)
    fix x key w assume x: "x \<in> S" and kw: "(key, w) \<in> set (pop h)"
    have "k \<le> key" using kmin sub[OF kw] by auto
    then show "lab ! x \<le> key" using SB x by fastforce
  qed
  have "\<forall>v<n. count (mset (pop h)) (lab ! v, v) \<le> 1"
  proof (intro allI impI)
    fix v assume v: "v < n"
    have "count (mset (pop h)) (lab ! v, v) \<le> count (mset h) (lab ! v, v)"
      using pop_count[OF F(3) ne, of "(lab ! v, v)"] by simp
    then show "count (mset (pop h)) (lab ! v, v) \<le> 1" using F(8)[rule_format, OF v] by linarith
  qed
  moreover have "\<forall>(key, w) \<in> set (pop h). w < n \<and> fin ! w \<and> lab ! w \<le> key \<and> k \<le> key"
    using F(4) kmin sub by fastforce
  moreover have "\<forall>x\<in>S - {u}. \<forall>e \<in> set (out_edges st x).
        fin ! (to ! e) \<and> lab ! (to ! e) \<le> lab ! x + red to sc pr x e"
    using F(6) by (auto simp: S_def)
  moreover have "S \<subseteq> {..<n}" using u by (auto simp: S_def)
  ultimately show "sinv n st to sc pr S u k [] (lab, fin, pop h)"
    unfolding sinv_def using F(1,2,5,9,10) P sett SB SD ku by (simp add: S_def)
qed

lemma settle_end:
  assumes "sinv n st to sc pr S u k (out_edges st u) s"
  shows "dinv n st to sc pr s" "\<forall>x<n. settled s x \<longleftrightarrow> x \<in> S"
proof -
  obtain lab fin h where s: "s = (lab, fin, h)" by (cases s)
  note J = assms[unfolded s sinv_def, simplified]
  show "\<forall>x<n. settled s x \<longleftrightarrow> x \<in> S" using J by (simp add: s)
  have B: "\<forall>e \<in> set (out_edges st x). fin ! (to ! e) \<and> lab ! (to ! e) \<le> lab ! x + red to sc pr x e"
    if "x \<in> S" for x
  proof (cases "x = u")
    case True then show ?thesis using J by simp
  next
    case False then show ?thesis using J that by blast
  qed
  show "dinv n st to sc pr s" unfolding dinv_def s using J B by auto
qed

lemma stale_step:
  assumes I: "dinv n st to sc pr (lab, fin, h)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k, u)" and ku: "k \<noteq> lab ! u"
  shows "dinv n st to sc pr (lab, fin, pop h)" "\<forall>x. settled (lab, fin, pop h) x \<longleftrightarrow> settled (lab, fin, h) x"
proof -
  note F = dinv_facts[OF I]
  have m: "y \<in> set (pop h) \<longleftrightarrow> y \<in> set h" if "y = (lab ! x, x)" for y x
  proof -
    have "y \<noteq> h ! 0" using that hk ku by auto
    then show ?thesis by (rule pop_mem[OF F(3) ne])
  qed
  show sett: "\<forall>x. settled (lab, fin, pop h) x \<longleftrightarrow> settled (lab, fin, h) x"
    using m by (simp add: settled_def)
  have sub: "y \<in> set (pop h) \<Longrightarrow> y \<in> set h" for y by (rule pop_sub[OF F(3) ne])
  have "\<forall>v<n. count (mset (pop h)) (lab ! v, v) \<le> 1"
  proof (intro allI impI)
    fix v assume v: "v < n"
    have "count (mset (pop h)) (lab ! v, v) \<le> count (mset h) (lab ! v, v)"
      using pop_count[OF F(3) ne, of "(lab ! v, v)"] by simp
    then show "count (mset (pop h)) (lab ! v, v) \<le> 1" using F(8)[rule_format, OF v] by linarith
  qed
  moreover have "\<forall>(key, w) \<in> set (pop h). w < n \<and> fin ! w \<and> lab ! w \<le> key"
    using F(4) sub by fastforce
  moreover have "\<forall>x<n. settled (lab, fin, pop h) x \<longrightarrow> (\<forall>(key, w) \<in> set (pop h). lab ! x \<le> key)"
    using F(7) sub sett by fastforce
  ultimately show "dinv n st to sc pr (lab, fin, pop h)"
    unfolding dinv_def using F pop_correct[OF F(3) ne] sett by simp
qed

definition usum :: "nat \<Rightarrow> nat list \<Rightarrow> dstate \<Rightarrow> nat" where
  "usum n st s = sum (deg st) {x. x < n \<and> \<not> settled s x}"

text \<open>One step keeps the invariant. A settling step pops one entry, pushes at most
  \<open>deg u\<close> and settles \<open>u\<close>; a stale step only pops.\<close>

lemma dstep_correct_unbounded:
  assumes pre: "nonnegative_csr n st to sc pr" and I: "dinv n st to sc pr (lab, fin, h)" and ne: "h \<noteq> []"
  defines "c \<equiv> (case h ! 0 of (k, u) \<Rightarrow> if k = lab ! u then deg st u else 0)"
  shows "dinv n st to sc pr (dstep st to sc pr (lab, fin, h))"
    "length (snd (snd (dstep st to sc pr (lab, fin, h)))) + 1 \<le> length h + c"
    "usum n st (dstep st to sc pr (lab, fin, h)) + c \<le> usum n st (lab, fin, h)"
proof -
  obtain k u where hk: "h ! 0 = (k, u)" by (cases "h ! 0")
  note F = dinv_facts[OF I]
  have lp: "length (pop h) = length h - 1" using pop_correct[OF F(3) ne] by simp
  have h1: "1 \<le> length h" using ne by (cases h) auto
  have fin_set: "finite {x. x < n \<and> \<not> settled s x}" for s by simp
  have "dinv n st to sc pr (dstep st to sc pr (lab, fin, h))
      \<and> length (snd (snd (dstep st to sc pr (lab, fin, h)))) + 1 \<le> length h + c
      \<and> usum n st (dstep st to sc pr (lab, fin, h)) + c \<le> usum n st (lab, fin, h)"
  proof (cases "k = lab ! u")
    case True
    define S where "S = insert u {x. x < n \<and> settled (lab, fin, h) x}"
    note st0 = settle_start[OF I ne hk True, folded S_def]
    have ds: "dstep st to sc pr (lab, fin, h) = fold (relax_d to sc pr u k) (out_edges st u) (lab, fin, pop h)"
      using hk True by (simp add: dstep_def settle_def)
    note fr = fold_relax_sinv_unbounded[OF pre st0(2) st0(1) order_refl, simplified]
    note en = settle_end[OF fr[THEN conjunct1]]
    have cu: "c = deg st u" using hk True by (simp add: c_def)
    have "{x. x < n \<and> \<not> settled (dstep st to sc pr (lab, fin, h)) x}
        = {x. x < n \<and> \<not> settled (lab, fin, h) x} - {u}"
      using en(2) st0(2,3) unfolding ds by (auto simp: S_def)
    moreover have "u \<in> {x. x < n \<and> \<not> settled (lab, fin, h) x}" using st0(2,3) by simp
    ultimately have "usum n st (dstep st to sc pr (lab, fin, h)) + deg st u = usum n st (lab, fin, h)"
      unfolding usum_def by (simp add: sum.remove[OF fin_set])
    moreover have "length (snd (snd (dstep st to sc pr (lab, fin, h)))) + 1 \<le> length h + deg st u"
      using fr[THEN conjunct2] lp h1 unfolding ds by (simp add: deg_def)
    ultimately show ?thesis using en(1) ds cu by simp
  next
    case False
    note sk = stale_step[OF I ne hk False]
    have ds: "dstep st to sc pr (lab, fin, h) = (lab, fin, pop h)" using hk False by (simp add: dstep_def)
    have cu: "c = 0" using hk False by (simp add: c_def)
    show ?thesis using sk lp h1 unfolding ds cu usum_def by simp
  qed
  then show "dinv n st to sc pr (dstep st to sc pr (lab, fin, h))"
    "length (snd (snd (dstep st to sc pr (lab, fin, h)))) + 1 \<le> length h + c"
    "usum n st (dstep st to sc pr (lab, fin, h)) + c \<le> usum n st (lab, fin, h)" by auto
qed

subsection \<open>Correctness\<close>

text \<open>A walk lighter than every key ends at a settled vertex, whose label is at most its weight.\<close>

lemma walk_settled_unbounded:
  assumes pre: "nonnegative_csr n st to sc pr" and I: "dinv n st to sc pr (lab, fin, h)"
    and K: "\<forall>(key, w) \<in> set h. K \<le> key"
  shows "is_arc_walk (rarcs n st to sc pr) 0 p y \<Longrightarrow> walk_weight p < K
           \<Longrightarrow> settled (lab, fin, h) y \<and> lab ! y \<le> walk_weight p"
proof (induction p arbitrary: y rule: rev_induct)
  case Nil
  note F = dinv_facts[OF I]
  have y: "y = 0" using Nil by simp
  have "(lab ! 0, 0) \<notin> set h"
  proof
    assume "(lab ! 0, 0) \<in> set h"
    then have "K \<le> lab ! 0" using K by auto
    then show False using Nil.prems(2) F(10) by (simp add: walk_weight_def)
  qed
  then show ?case using y F(9,10) by (simp add: settled_def walk_weight_def)
next
  case (snoc q p)
  note F = dinv_facts[OF I]
  obtain a b c where q: "q = (a, b, c)" by (cases q)
  have w: "is_arc_walk (rarcs n st to sc pr) 0 p a" "(a, b, c) \<in> set (rarcs n st to sc pr)" "b = y"
    using snoc.prems(1) unfolding q walk_snoc_iff by auto
  then obtain e where e: "a < n" "e \<in> set (out_edges st a)" "b = to ! e" "c = red to sc pr a e"
    by (auto simp: in_rarcs)
  have c0: "0 \<le> c" using dpre_red_unbounded[OF pre e(1,2)] e(4) by simp
  have wq: "walk_weight (p @ [q]) = walk_weight p + c" by (simp add: q weight_snoc)
  have IH: "settled (lab, fin, h) a \<and> lab ! a \<le> walk_weight p"
    using snoc.IH[OF w(1)] snoc.prems(2) wq c0 by simp
  have B: "fin ! b \<and> lab ! b \<le> lab ! a + c" using F(6) IH e by blast
  have lb: "lab ! b \<le> walk_weight (p @ [q])" using B IH wq by simp
  moreover have "(lab ! b, b) \<notin> set h"
  proof
    assume "(lab ! b, b) \<in> set h"
    then have "K \<le> lab ! b" using K by auto
    then show False using lb snoc.prems(2) by simp
  qed
  ultimately show ?case using B w(3) by (simp add: settled_def)
qed

text \<open>The popped key of a settling step is the exact distance of its vertex.\<close>

lemma settle_min_unbounded:
  assumes pre: "nonnegative_csr n st to sc pr" and I: "dinv n st to sc pr (lab, fin, h)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k, u)" and ku: "k = lab ! u"
  shows "is_arc_walk (rarcs n st to sc pr) 0 p u \<Longrightarrow> k \<le> walk_weight p"
proof (rule ccontr)
  assume w: "is_arc_walk (rarcs n st to sc pr) 0 p u" and "\<not> k \<le> walk_weight p"
  note F = dinv_facts[OF I]
  have K: "\<forall>(key, w) \<in> set h. k \<le> key" using pop_correct[OF F(3) ne] hk by auto
  have "settled (lab, fin, h) u" using walk_settled_unbounded[OF pre I K w] \<open>\<not> k \<le> walk_weight p\<close> by simp
  moreover have "(k, u) \<in> set h" using ne hk nth_mem[of 0 h] by auto
  ultimately show False using ku by (simp add: settled_def)
qed

theorem dijkstra_final_unbounded:
  assumes pre: "nonnegative_csr n st to sc pr" and I: "dinv n st to sc pr (lab, fin, [])" and v: "v < n"
  shows "fin ! v \<longleftrightarrow> reachable (rarcs n st to sc pr) 0 v"
    "fin ! v \<Longrightarrow> is_shortest_distance (rarcs n st to sc pr) 0 v (lab ! v)"
proof -
  note F = dinv_facts[OF I]
  have low: "lab ! v \<le> walk_weight p" if "is_arc_walk (rarcs n st to sc pr) 0 p v" for p
    using walk_settled_unbounded[OF pre I _ that, of "walk_weight p + 1"] by simp
  show "fin ! v \<longleftrightarrow> reachable (rarcs n st to sc pr) 0 v"
  proof
    assume "fin ! v" then show "reachable (rarcs n st to sc pr) 0 v"
      using F(5) v by (auto simp: reachable_def)
  next
    assume "reachable (rarcs n st to sc pr) 0 v"
    then obtain p where p: "is_arc_walk (rarcs n st to sc pr) 0 p v" by (auto simp: reachable_def)
    show "fin ! v" using walk_settled_unbounded[OF pre I _ p, of "walk_weight p + 1"] by (simp add: settled_def)
  qed
  show "is_shortest_distance (rarcs n st to sc pr) 0 v (lab ! v)" if "fin ! v"
    using F(5) v that low unfolding is_shortest_distance_def by blast
qed

lemma dinv_init_unbounded: "nonnegative_csr n st to sc pr \<Longrightarrow> dinv n st to sc pr (dstate0 n)"
proof -
  assume pre: "nonnegative_csr n st to sc pr"
  then have n: "0 < n" by (simp add: nonnegative_csr_def)
  have fin: "((replicate n False)[0 := True]) ! v \<longleftrightarrow> v = 0" if "v < n" for v
    using that n by (simp add: nth_list_update)
  have w0: "\<exists>p. is_arc_walk (rarcs n st to sc pr) 0 p 0 \<and> walk_weight p = 0"
    by (rule exI[of _ "[]"]) (simp add: walk_weight_def)
  have ns: "\<not> settled (dstate0 n) x" if "x < n" for x
  proof (cases "x = 0")
    case True then show ?thesis using n by (simp add: settled_def dstate0_def)
  next
    case False then show ?thesis using fin[OF that] by (simp add: settled_def dstate0_def)
  qed
  show ?thesis
    unfolding dinv_def dstate0_def prod.case
    using n fin w0 ns[unfolded dstate0_def] by (auto simp: heap_ok_def)
qed

subsection \<open>Bounds for 256-bit arithmetic and for the heap\<close>

text \<open>Every reachable vertex has a walk of fewer than \<open>n\<close> arcs: cut out the part between two
  visits of one vertex. Along it the prices telescope, which bounds the popped keys.\<close>

lemmas dpre_head = dpre_head_unbounded[OF dpre_nonnegative]
lemmas dpre_red = dpre_red_unbounded[OF dpre_nonnegative]
lemmas rarcs_props = rarcs_props_unbounded[OF dpre_nonnegative]
lemmas walk_nonneg = walk_nonneg_unbounded[OF dpre_nonnegative]
lemmas relax_sinv = relax_sinv_unbounded[OF dpre_nonnegative]
lemmas fold_relax_sinv = fold_relax_sinv_unbounded[OF dpre_nonnegative]
lemmas dstep_correct = dstep_correct_unbounded[OF dpre_nonnegative]
lemmas walk_settled = walk_settled_unbounded[OF dpre_nonnegative]
lemmas settle_min = settle_min_unbounded[OF dpre_nonnegative]
lemmas dijkstra_final = dijkstra_final_unbounded[OF dpre_nonnegative]
lemmas dinv_init = dinv_init_unbounded[OF dpre_nonnegative]

definition vtx :: "nat \<Rightarrow> arc list \<Rightarrow> nat list" where
  "vtx x p = x # map (\<lambda>(a, b, c). b) p"

lemma length_vtx [simp]: "length (vtx x p) = Suc (length p)"
  by (simp add: vtx_def)

lemma walk_split:
  "is_arc_walk A x p y \<Longrightarrow> i \<le> length p
     \<Longrightarrow> is_arc_walk A x (take i p) (vtx x p ! i) \<and> is_arc_walk A (vtx x p ! i) (drop i p) y"
proof (induction p arbitrary: x i)
  case Nil then show ?case by (simp add: vtx_def)
next
  case (Cons q p)
  obtain a b c where q: "q = (a, b, c)" by (cases q)
  show ?case
  proof (cases i)
    case 0 then show ?thesis using Cons.prems by (simp add: vtx_def)
  next
    case (Suc j)
    have w: "(a, b, c) \<in> set A" "a = x" "is_arc_walk A b p y" using Cons.prems(1) unfolding q by auto
    have "is_arc_walk A b (take j p) (vtx b p ! j) \<and> is_arc_walk A (vtx b p ! j) (drop j p) y"
      using Cons.IH[OF w(3)] Cons.prems(2) Suc by simp
    moreover have "vtx x (q # p) ! i = vtx b p ! j" using Suc by (simp add: vtx_def q)
    ultimately show ?thesis using w Suc by (simp add: q)
  qed
qed

lemma walk_append: "is_arc_walk A x p z \<Longrightarrow> is_arc_walk A z q y \<Longrightarrow> is_arc_walk A x (p @ q) y"
proof (induction p arbitrary: x)
  case Nil then show ?case by simp
next
  case (Cons r p) then show ?case by (cases r) auto
qed

lemma vtx_bound:
  "is_arc_walk A x p y \<Longrightarrow> x < n \<Longrightarrow> \<forall>(a, b, c) \<in> set A. b < n \<Longrightarrow> set (vtx x p) \<subseteq> {..<n}"
proof (induction p arbitrary: x)
  case Nil then show ?case by (simp add: vtx_def)
next
  case (Cons q p)
  obtain a b c where q: "q = (a, b, c)" by (cases q)
  have w: "(a, b, c) \<in> set A" "is_arc_walk A b p y" using Cons.prems(1) unfolding q by auto
  have b: "b < n" using w(1) Cons.prems(3) by auto
  have "set (vtx b p) \<subseteq> {..<n}" by (rule Cons.IH[OF w(2) b Cons.prems(3)])
  then show ?case using Cons.prems(2) by (auto simp: vtx_def q)
qed

lemma short_walk:
  assumes "is_arc_walk A x p y" "x < n" "\<forall>(a, b, c) \<in> set A. b < n"
  shows "\<exists>q. is_arc_walk A x q y \<and> length q < n"
  using assms(1)
proof (induction "length p" arbitrary: p rule: less_induct)
  case less
  show ?case
  proof (cases "length p < n")
    case True then show ?thesis using less.prems by blast
  next
    case False
    have sub: "set (vtx x p) \<subseteq> {..<n}" by (rule vtx_bound[OF less.prems assms(2,3)])
    have "card (set (vtx x p)) \<le> n" using card_mono[OF _ sub] by simp
    then have "\<not> distinct (vtx x p)" using False distinct_card[of "vtx x p"] by auto
    then obtain i j where ij: "i < length (vtx x p)" "j < length (vtx x p)" "i \<noteq> j"
      "vtx x p ! i = vtx x p ! j" unfolding distinct_conv_nth by blast
    define i' where "i' = min i j"
    define j' where "j' = max i j"
    have ij': "i' < j'" "j' \<le> length p" "vtx x p ! i' = vtx x p ! j'"
      using ij by (auto simp: i'_def j'_def min_def max_def)
    have s1: "is_arc_walk A x (take i' p) (vtx x p ! j')" using walk_split[OF less.prems, of i'] ij' by simp
    have s2: "is_arc_walk A (vtx x p ! j') (drop j' p) y" using walk_split[OF less.prems, of j'] ij' by simp
    have w: "is_arc_walk A x (take i' p @ drop j' p) y" by (rule walk_append[OF s1 s2])
    have "length (take i' p @ drop j' p) < length p" using ij' by simp
    then show ?thesis using less.hyps w by blast
  qed
qed

lemma red_bound:
  assumes pre: "dpre n st to sc pr" and u: "u < n" and e: "e \<in> set (out_edges st u)"
  shows "0 \<le> red to sc pr u e" "red to sc pr u e \<le> 2 ^ 128 + 2 + 2 ^ 251"
proof -
  have e': "e < length to" "to ! e < n" using dpre_head[OF pre u e] by auto
  have b: "\<bar>sc ! e\<bar> \<le> 2 ^ 128" "\<bar>pr ! u\<bar> \<le> 2 ^ 250" "\<bar>pr ! (to ! e)\<bar> \<le> 2 ^ 250"
    using pre e' u unfolding dpre_def by auto
  show "0 \<le> red to sc pr u e" by (rule dpre_red[OF pre u e])
  have p2: "(2::int) ^ 251 = 2 ^ 250 + 2 ^ 250" by simp
  show "red to sc pr u e \<le> 2 ^ 128 + 2 + 2 ^ 251" using b p2 unfolding red_def abs_le_iff by linarith
qed

lemma walk_red_weight:
  assumes pre: "dpre n st to sc pr"
  shows "is_arc_walk (rarcs n st to sc pr) x p y \<Longrightarrow> walk_weight p \<le> int (length p) * (2 ^ 128 + 2) + pr ! x - pr ! y"
proof (induction p arbitrary: x)
  case Nil then show ?case by (simp add: walk_weight_def)
next
  case (Cons q p)
  obtain a b c where q: "q = (a, b, c)" by (cases q)
  have w: "(a, b, c) \<in> set (rarcs n st to sc pr)" "a = x" "is_arc_walk (rarcs n st to sc pr) b p y"
    using Cons.prems unfolding q by auto
  then obtain e where e: "a < n" "e \<in> set (out_edges st a)" "b = to ! e" "c = red to sc pr a e"
    by (auto simp: in_rarcs)
  have "e < length to" using dpre_head[OF pre e(1,2)] by simp
  then have "sc ! e \<le> 2 ^ 128" using pre unfolding dpre_def by fastforce
  then have "c \<le> 2 ^ 128 + 2 + pr ! x - pr ! b" using e w(2) by (simp add: red_def)
  moreover have "walk_weight p \<le> int (length p) * (2 ^ 128 + 2) + pr ! b - pr ! y" by (rule Cons.IH[OF w(3)])
  ultimately show ?case by (simp add: q weight_Cons algebra_simps)
qed

text \<open>The key popped by a settling step lies in \<open>[0, (n - 1) (2^128 + 2) + 2^251]\<close>.\<close>

lemma settle_key_bound:
  assumes pre: "dpre n st to sc pr" and I: "dinv n st to sc pr (lab, fin, h)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k, u)" and ku: "k = lab ! u"
  shows "0 \<le> k" "k \<le> int (n - 1) * (2 ^ 128 + 2) + 2 ^ 251"
proof -
  note F = dinv_facts[OF I]
  have mem: "(k, u) \<in> set h" using ne hk nth_mem[of 0 h] by auto
  then have u: "u < n" "fin ! u" using F(4) by auto
  obtain p where p: "is_arc_walk (rarcs n st to sc pr) 0 p u" "walk_weight p = k" using F(5) u ku by auto
  show "0 \<le> k" using walk_nonneg[OF pre p(1)] p(2) by simp
  have n: "0 < n" using pre by (simp add: dpre_def)
  have heads: "\<forall>(a, b, c) \<in> set (rarcs n st to sc pr). b < n" using rarcs_props[OF pre] by auto
  obtain q where q: "is_arc_walk (rarcs n st to sc pr) 0 q u" "length q < n" using short_walk[OF p(1) n heads] by blast
  have "k \<le> walk_weight q" by (rule settle_min[OF pre I ne hk ku q(1)])
  also have "\<dots> \<le> int (length q) * (2 ^ 128 + 2) + pr ! 0 - pr ! u" by (rule walk_red_weight[OF pre q(1)])
  also have "\<dots> \<le> int (n - 1) * (2 ^ 128 + 2) + 2 ^ 251"
  proof -
    have "int (length q) * (2 ^ 128 + 2) \<le> int (n - 1) * (2 ^ 128 + 2)"
      using q(2) by (intro mult_right_mono) simp_all
    moreover have "\<bar>pr ! 0\<bar> \<le> 2 ^ 250" "\<bar>pr ! u\<bar> \<le> 2 ^ 250" using pre n u unfolding dpre_def by auto
    moreover have "(2::int) ^ 251 = 2 ^ 250 + 2 ^ 250" by simp
    ultimately show ?thesis unfolding abs_le_iff by linarith
  qed
  finally show "k \<le> int (n - 1) * (2 ^ 128 + 2) + 2 ^ 251" .
qed

lemma dstate0_unsettled: "0 < n \<Longrightarrow> x < n \<Longrightarrow> \<not> settled (dstate0 n) x"
  by (cases "x = 0") (simp_all add: settled_def dstate0_def nth_list_update)

lemma usum_init_unbounded: "nonnegative_csr n st to sc pr \<Longrightarrow> usum n st (dstate0 n) = length to"
proof -
  assume pre: "nonnegative_csr n st to sc pr"
  then have n: "0 < n" and c: "csr n st to sc" by (simp_all add: nonnegative_csr_def)
  have "{x. x < n \<and> \<not> settled (dstate0 n) x} = {..<n}" using dstate0_unsettled[OF n] by auto
  then have "usum n st (dstate0 n) = sum (deg st) {..<n}" by (simp add: usum_def)
  also have "\<dots> = sum_list (map (deg st) [0..<n])"
    using sum_set_upt_conv_sum_list_nat[of "deg st" 0 n] by (simp add: atLeast0LessThan)
  also have "\<dots> = length to" by (rule deg_sum_all[OF c])
  finally show ?thesis .
qed

lemmas usum_init = usum_init_unbounded[OF dpre_nonnegative]

lemma usum_ge: "u < n \<Longrightarrow> \<not> settled s u \<Longrightarrow> deg st u \<le> usum n st s"
  unfolding usum_def by (rule member_le_sum) auto

subsection \<open>Back to the input weights\<close>

text \<open>
  The pass runs on \<open>sc e = w e \<cdot> 2^s\<close> with \<open>2n < 2^s\<close>. Prices telescope, so
  a walk of \<open>k\<close> arcs weighs \<open>2^s \<cdot> w + 2k\<close> plus the price difference of its ends. A walk can
  be shortened below \<open>n\<close> arcs without getting heavier when no reachable cycle is negative,
  and then \<open>2k < 2^s\<close>: rounding down recovers the distance under \<open>w\<close>.
\<close>

lemma weight_append [simp]: "walk_weight (p @ q) = walk_weight p + walk_weight q"
  by (simp add: walk_weight_def)

lemma walk_appendD: "is_arc_walk A x (p @ q) y \<Longrightarrow> \<exists>z. is_arc_walk A x p z \<and> is_arc_walk A z q y"
proof (induction p arbitrary: x)
  case Nil then show ?case by auto
next
  case (Cons r p) then show ?case by (cases r) auto
qed

lemma walk_reach: "is_arc_walk A x p y \<Longrightarrow> reachable A s x \<Longrightarrow> reachable A s y"
  unfolding reachable_def using walk_append by blast

text \<open>Cut out a closed piece \<open>p[i..j)\<close>; it is a closed walk from a vertex reachable from \<open>x\<close>.\<close>

lemma walk_cut:
  assumes w: "is_arc_walk A x p y" and ij: "i \<le> j" "j \<le> length p" and eq: "vtx x p ! i = vtx x p ! j"
  shows "is_arc_walk A x (take i p @ drop j p) y" "is_arc_walk A (vtx x p ! i) (drop i (take j p)) (vtx x p ! i)"
    "reachable A x (vtx x p ! i)" "walk_weight p = walk_weight (take i p @ drop j p) + walk_weight (drop i (take j p))"
proof -
  have s1: "is_arc_walk A x (take i p) (vtx x p ! i)" using walk_split[OF w, of i] ij by simp
  have s2: "is_arc_walk A (vtx x p ! j) (drop j p) y" using walk_split[OF w, of j] ij by simp
  show "is_arc_walk A x (take i p @ drop j p) y" using walk_append[OF s1 s2[folded eq]] .
  show "reachable A x (vtx x p ! i)" using s1 by (auto simp: reachable_def)
  have tj: "is_arc_walk A x (take j p) (vtx x p ! j)" using walk_split[OF w, of j] ij by simp
  have "vtx x (take j p) = take (Suc j) (vtx x p)" by (simp add: vtx_def take_map)
  then have "vtx x (take j p) ! i = vtx x p ! i" using ij by simp
  then show "is_arc_walk A (vtx x p ! i) (drop i (take j p)) (vtx x p ! i)"
    using walk_split[OF tj, of i] ij eq by simp
  have t: "take i (take j p) = take i p" using ij by (simp add: min_absorb1)
  have "take j p = take i p @ drop i (take j p)" using append_take_drop_id[of i "take j p"] t by simp
  then have "p = (take i p @ drop i (take j p)) @ drop j p" using append_take_drop_id[of j p] by simp
  then have "walk_weight p = walk_weight ((take i p @ drop i (take j p)) @ drop j p)" by (rule arg_cong)
  then have "walk_weight p = walk_weight (take i p) + walk_weight (drop i (take j p)) + walk_weight (drop j p)"
    by (simp only: weight_append)
  then show "walk_weight p = walk_weight (take i p @ drop j p) + walk_weight (drop i (take j p))" by simp
qed

lemma repeat_vertex:
  assumes "is_arc_walk A x p y" "x < n" "\<forall>(a, b, c) \<in> set A. b < n" "n \<le> length p"
  obtains i j where "i < j" "j \<le> length p" "vtx x p ! i = vtx x p ! j"
proof -
  have sub: "set (vtx x p) \<subseteq> {..<n}" by (rule vtx_bound[OF assms(1-3)])
  have "card (set (vtx x p)) \<le> n" using card_mono[OF _ sub] by simp
  then have "\<not> distinct (vtx x p)" using assms(4) distinct_card[of "vtx x p"] by auto
  then obtain i j where ij: "i < length (vtx x p)" "j < length (vtx x p)" "i \<noteq> j"
    "vtx x p ! i = vtx x p ! j" unfolding distinct_conv_nth by blast
  show ?thesis
  proof (cases "i < j")
    case True then show ?thesis using that ij by simp
  next
    case False then show ?thesis using that[of j i] ij by simp
  qed
qed

text \<open>Shortening a walk without making it heavier, when reachable cycles are not negative.\<close>

lemma short_walk_le:
  assumes "is_arc_walk A x p y" "x < n" "\<forall>(a, b, c) \<in> set A. b < n"
    and nn: "\<forall>z q. reachable A x z \<longrightarrow> is_arc_walk A z q z \<longrightarrow> 0 \<le> walk_weight q"
  shows "\<exists>q. is_arc_walk A x q y \<and> length q < n \<and> walk_weight q \<le> walk_weight p"
  using assms(1)
proof (induction "length p" arbitrary: p rule: less_induct)
  case less
  show ?case
  proof (cases "length p < n")
    case True then show ?thesis using less.prems by blast
  next
    case False
    have nl: "n \<le> length p" using False by simp
    obtain i j where ij: "i < j" "j \<le> length p" "vtx x p ! i = vtx x p ! j"
      by (rule repeat_vertex[OF less.prems assms(2,3) nl])
    have ij': "i \<le> j" using ij(1) by simp
    note cut = walk_cut[OF less.prems ij' ij(2,3)]
    have "0 \<le> walk_weight (drop i (take j p))" by (rule nn[rule_format, OF cut(3) cut(2)])
    then have wle: "walk_weight (take i p @ drop j p) \<le> walk_weight p" using cut(4) by simp
    have lt: "length (take i p @ drop j p) < length p" using ij by simp
    obtain q where q: "is_arc_walk A x q y" "length q < n" "walk_weight q \<le> walk_weight (take i p @ drop j p)"
      using less.hyps[OF lt cut(1)] by blast
    show ?thesis using q wle by (intro exI[of _ q]) simp
  qed
qed

text \<open>A negative closed walk contains a negative closed walk of at most \<open>n\<close> arcs.\<close>

lemma short_negative_cycle:
  assumes "is_arc_walk A x c x" "x < n" "\<forall>(a, b, c) \<in> set A. b < n" "walk_weight c < 0"
  shows "\<exists>y c'. reachable A x y \<and> is_arc_walk A y c' y \<and> length c' \<le> n \<and> walk_weight c' < 0"
  using assms(1,2,4)
proof (induction "length c" arbitrary: x c rule: less_induct)
  case less
  show ?case
  proof (cases "length c \<le> n")
    case True then show ?thesis using less.prems by (auto simp: reachable_def intro: exI[of _ "[]"])
  next
    case False
    obtain i j where ij: "i < j" "j \<le> length c" "vtx x c ! i = vtx x c ! j" "j < length c"
    proof -
      have wb: "is_arc_walk A x (butlast c) (vtx x c ! (length c - 1))"
        using walk_split[OF less.prems(1), of "length c - 1"] False by (simp add: butlast_conv_take)
      have nl: "n \<le> length (butlast c)" using False by simp
      obtain i j where "i < j" "j \<le> length (butlast c)" "vtx x (butlast c) ! i = vtx x (butlast c) ! j"
        by (rule repeat_vertex[OF wb less.prems(2) assms(3) nl])
      moreover have "vtx x (butlast c) ! k = vtx x c ! k" if "k \<le> length (butlast c)" for k
        using that by (cases k) (simp_all add: vtx_def nth_butlast map_butlast[symmetric])
      ultimately show ?thesis using that[of i j] False by simp
    qed
    have ij': "i \<le> j" using ij(1) by simp
    note cut = walk_cut[OF less.prems(1) ij' ij(2,3)]
    consider "walk_weight (take i c @ drop j c) < 0" | "walk_weight (drop i (take j c)) < 0"
      using cut(4) less.prems(3) by linarith
    then show ?thesis
    proof cases
      case 1
      have "length (take i c @ drop j c) < length c" using ij by simp
      then show ?thesis using less.hyps[OF _ cut(1) less.prems(2) 1] by blast
    next
      case 2
      have l: "length (drop i (take j c)) < length c" using ij by simp
      have "vtx x c ! i \<in> set (vtx x c)" using ij by (intro nth_mem) simp
      then have y: "vtx x c ! i < n" using vtx_bound[OF less.prems(1,2) assms(3)] by auto
      obtain z c' where "reachable A (vtx x c ! i) z" "is_arc_walk A z c' z" "length c' \<le> n" "walk_weight c' < 0"
        using less.hyps[OF l cut(2) y 2] by blast
      then show ?thesis using cut(3) unfolding reachable_def by (meson walk_append)
    qed
  qed
qed

locale shifted =
  fixes n :: nat and st to :: "nat list" and sc pr w :: "int list" and s :: nat
  assumes pre: "dpre n st to sc pr"
    and sc: "\<And>e. e < length to \<Longrightarrow> sc ! e = w ! e * 2 ^ s"
    and s: "2 * n < 2 ^ s"
begin

abbreviation "A \<equiv> rarcs n st to sc pr"
abbreviation "W \<equiv> arcs n st to w"

lemma s_int: "2 * int n < 2 ^ s"
proof -
  have "int (2 * n) < int (2 ^ s)" using s by (simp only: of_nat_less_iff)
  then show ?thesis by simp
qed

lemma W_heads: "(a, b, c) \<in> set W \<Longrightarrow> a < n \<and> b < n"
  using dpre_head[OF pre] by (auto simp: in_arcs)

lemma W_walk_end: "is_arc_walk W x p y \<Longrightarrow> x < n \<Longrightarrow> y < n"
proof (induction p arbitrary: x)
  case Nil then show ?case by simp
next
  case (Cons q p)
  obtain a b c where q: "q = (a, b, c)" by (cases q)
  then show ?case using Cons W_heads[of a b c] by auto
qed

lemma to_A:
  "is_arc_walk W x p y \<Longrightarrow> \<exists>q. is_arc_walk A x q y \<and> length q = length p
     \<and> walk_weight q = 2 ^ s * walk_weight p + 2 * int (length p) + pr ! x - pr ! y"
proof (induction p arbitrary: x)
  case Nil then show ?case by (intro exI[of _ "[]"]) (simp add: walk_weight_def)
next
  case (Cons r p)
  obtain a b c where r: "r = (a, b, c)" by (cases r)
  have w: "(a, b, c) \<in> set W" "a = x" "is_arc_walk W b p y" using Cons.prems unfolding r by auto
  then obtain e where e: "a < n" "e \<in> set (out_edges st a)" "b = to ! e" "c = w ! e"
    by (auto simp: in_arcs)
  have el: "e < length to" using dpre_head[OF pre e(1,2)] by simp
  obtain q where q: "is_arc_walk A b q y" "length q = length p"
    "walk_weight q = 2 ^ s * walk_weight p + 2 * int (length p) + pr ! b - pr ! y"
    using Cons.IH[OF w(3)] by blast
  have "(a, b, red to sc pr a e) \<in> set A" using e by (auto simp: in_rarcs)
  moreover have "red to sc pr a e = 2 ^ s * c + 2 + pr ! a - pr ! b"
    using sc[OF el] e by (simp add: red_def)
  ultimately show ?case using q w(2)
    by (intro exI[of _ "(a, b, red to sc pr a e) # q"]) (simp add: r weight_Cons algebra_simps)
qed

lemma to_W:
  "is_arc_walk A x q y \<Longrightarrow> \<exists>p. is_arc_walk W x p y \<and> length p = length q
     \<and> walk_weight q = 2 ^ s * walk_weight p + 2 * int (length p) + pr ! x - pr ! y"
proof (induction q arbitrary: x)
  case Nil then show ?case by (intro exI[of _ "[]"]) (simp add: walk_weight_def)
next
  case (Cons r q)
  obtain a b c where r: "r = (a, b, c)" by (cases r)
  have w: "(a, b, c) \<in> set A" "a = x" "is_arc_walk A b q y" using Cons.prems unfolding r by auto
  then obtain e where e: "a < n" "e \<in> set (out_edges st a)" "b = to ! e" "c = red to sc pr a e"
    by (auto simp: in_rarcs)
  have el: "e < length to" using dpre_head[OF pre e(1,2)] by simp
  obtain p where p: "is_arc_walk W b p y" "length p = length q"
    "walk_weight q = 2 ^ s * walk_weight p + 2 * int (length p) + pr ! b - pr ! y"
    using Cons.IH[OF w(3)] by blast
  have "(a, b, w ! e) \<in> set W" using e by (auto simp: in_arcs)
  moreover have "c = 2 ^ s * (w ! e) + 2 + pr ! a - pr ! b"
    using sc[OF el] e by (simp add: red_def)
  ultimately show ?case using p w(2)
    by (intro exI[of _ "(a, b, w ! e) # p"]) (simp add: r weight_Cons algebra_simps)
qed

theorem no_negative_cycle: "\<not> reachable_negative_cycle W 0"
proof
  assume "reachable_negative_cycle W 0"
  then obtain v c where v: "reachable W 0 v" "is_arc_walk W v c v" "walk_weight c < 0"
    unfolding reachable_negative_cycle_def by blast
  have n: "0 < n" using pre by (simp add: dpre_def)
  have vn: "v < n" using v(1) W_walk_end n by (auto simp: reachable_def)
  have heads: "\<forall>(a, b, c) \<in> set W. b < n" using W_heads by auto
  obtain y c' where c': "is_arc_walk W y c' y" "length c' \<le> n" "walk_weight c' < 0"
    using short_negative_cycle[OF v(2) vn heads v(3)] by blast
  obtain q where q: "is_arc_walk A y q y" "walk_weight q = 2 ^ s * walk_weight c' + 2 * int (length c')"
    using to_A[OF c'(1)] by auto
  have "2 ^ s * walk_weight c' \<le> 2 ^ s * (-1)" using c'(3) by (intro mult_left_mono) simp_all
  moreover have "2 * int (length c') < 2 ^ s" using c'(2) s_int by linarith
  ultimately have "walk_weight q < 0" using q(2) by simp
  then show False using walk_nonneg[OF pre q(1)] by simp
qed

theorem reach_iff: "reachable A 0 v \<longleftrightarrow> reachable W 0 v"
  unfolding reachable_def using to_A to_W by blast

lemma div_shift: "0 \<le> b \<Longrightarrow> b < 2 ^ s \<Longrightarrow> (2 ^ s * a + b) div 2 ^ s = (a :: int)"
proof -
  assume b: "0 \<le> b" "b < 2 ^ s"
  have "(b + a * 2 ^ s) div 2 ^ s = a + b div 2 ^ s" by (rule div_mult_self1) simp
  moreover have "b div 2 ^ s = 0" using b by (rule div_pos_pos_trivial)
  ultimately show ?thesis by (simp add: algebra_simps)
qed

lemma shift_le: "0 \<le> b \<Longrightarrow> b < 2 ^ s \<Longrightarrow> 2 ^ s * c \<le> 2 ^ s * a + b \<Longrightarrow> (c :: int) \<le> a"
proof (rule ccontr)
  assume b: "0 \<le> b" "b < 2 ^ s" and le: "2 ^ s * c \<le> 2 ^ s * a + b" and "\<not> c \<le> a"
  then have "a + 1 \<le> c" by simp
  then have "2 ^ s * (a + 1) \<le> 2 ^ s * c" by (intro mult_left_mono) simp_all
  then show False using le b by (simp add: algebra_simps)
qed

theorem distance:
  assumes D: "is_shortest_distance A 0 v D"
  shows "is_shortest_distance W 0 v ((D + pr ! v - pr ! 0) div 2 ^ s)"
proof -
  have n: "0 < n" using pre by (simp add: dpre_def)
  have hA: "\<forall>(a, b, c) \<in> set A. b < n" using rarcs_props[OF pre] by auto
  have hW: "\<forall>(a, b, c) \<in> set W. b < n" using W_heads by auto
  obtain q0 where q0: "is_arc_walk A 0 q0 v" "walk_weight q0 = D" using D unfolding is_shortest_distance_def by blast
  have nnA: "\<forall>z q. reachable A 0 z \<longrightarrow> is_arc_walk A z q z \<longrightarrow> 0 \<le> walk_weight q"
    using walk_nonneg[OF pre] by blast
  obtain q where q: "is_arc_walk A 0 q v" "length q < n" "walk_weight q \<le> D"
    using short_walk_le[OF q0(1) n hA nnA] q0(2) by blast
  have "D \<le> walk_weight q" using D q(1) unfolding is_shortest_distance_def by blast
  then have qD: "walk_weight q = D" using q(3) by simp
  obtain p where p: "is_arc_walk W 0 p v" "length p = length q"
    "walk_weight q = 2 ^ s * walk_weight p + 2 * int (length p) + pr ! 0 - pr ! v"
    using to_W[OF q(1)] by blast
  have b: "0 \<le> 2 * int (length p)" "2 * int (length p) < 2 ^ s" using p(2) q(2) s_int by linarith+
  have val: "(D + pr ! v - pr ! 0) div 2 ^ s = walk_weight p"
    using div_shift[OF b, of "walk_weight p"] p(3) qD by simp
  have nnW: "\<forall>z c. reachable W 0 z \<longrightarrow> is_arc_walk W z c z \<longrightarrow> 0 \<le> walk_weight c"
    using no_negative_cycle unfolding reachable_negative_cycle_def by force
  have low: "walk_weight p \<le> walk_weight p'" if p': "is_arc_walk W 0 p' v" for p'
  proof -
    obtain p'' where p'': "is_arc_walk W 0 p'' v" "length p'' < n" "walk_weight p'' \<le> walk_weight p'"
      using short_walk_le[OF p' n hW nnW] by blast
    obtain q'' where q'': "is_arc_walk A 0 q'' v"
      "walk_weight q'' = 2 ^ s * walk_weight p'' + 2 * int (length p'') + pr ! 0 - pr ! v"
      using to_A[OF p''(1)] by blast
    have "D \<le> walk_weight q''" using D q''(1) unfolding is_shortest_distance_def by blast
    then have "2 ^ s * walk_weight p \<le> 2 ^ s * walk_weight p'' + 2 * int (length p'')"
      using q''(2) p(3) qD b(1) by simp
    moreover have "0 \<le> 2 * int (length p'')" "2 * int (length p'') < 2 ^ s" using p''(2) s_int by linarith+
    ultimately have "walk_weight p \<le> walk_weight p''" using shift_le by blast
    then show ?thesis using p''(3) by simp
  qed
  show ?thesis unfolding val is_shortest_distance_def using p(1) low by blast
qed

end

end
