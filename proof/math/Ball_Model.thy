theory Ball_Model
  imports Dijkstra_Model "HOL-Library.Extended_Nat" "HOL-Library.While_Combinator"
begin

text \<open>
  The ball search of \<open>src/mikan.cpp\<close>: Dijkstra from a centre \<open>c\<close> over
  one side of the graph, restricted to admissible vertices \<open>ok\<close> (in the region and not
  banned), with lengths \<open>max 0 cost\<close>, ignoring labels above \<open>cap\<close>. It stops before settling a
  vertex whose mass exceeds the remaining budget and records that key as \<open>incomplete_at\<close>.

  A vertex is reached when its \<open>seen\<close> mark equals the epoch \<open>t\<close>, as in the C++. Settled vertices
  are the points, in the order they settle. The facts the shells need: the points are sorted,
  their keys are exact distances, and every admissible vertex within the cap and below the
  stopping key is a point.
\<close>

type_synonym bstate = "int list \<times> nat list \<times> helem list \<times> helem list \<times> nat \<times> int option"

locale bsearch =
  fixes N :: nat and st to eid :: "nat list" and cst :: "int list" and ok :: "nat \<Rightarrow> bool"
    and mass :: "nat list" and c :: nat and cap :: int and t :: nat
  assumes csr: "length st = Suc N" "sorted st" "st ! N = length to" "length eid = length to"
    and heads: "\<And>e. e < length to \<Longrightarrow> to ! e < N \<and> eid ! e < length cst"
    and c: "c < N" and cap: "0 \<le> cap"
begin

definition blen :: "nat \<Rightarrow> int" where
  "blen e = max 0 (cst ! (eid ! e))"

definition A :: "arc list" where
  "A = concat (map (\<lambda>u. map (\<lambda>e. (u, to ! e, blen e)) (filter (\<lambda>e. ok (to ! e)) (out_edges st u))) [0..<N])"

lemma in_A: "(a, b, l) \<in> set A \<longleftrightarrow> (\<exists>e. a < N \<and> e \<in> set (out_edges st a) \<and> ok (to ! e) \<and> b = to ! e \<and> l = blen e)"
  unfolding A_def by auto

lemma out_edge_bound: "u < N \<Longrightarrow> e \<in> set (out_edges st u) \<Longrightarrow> e < length to"
proof -
  assume u: "u < N" and e: "e \<in> set (out_edges st u)"
  have "st ! Suc u \<le> st ! N" using u csr(1,2) by (intro sorted_nth_mono) auto
  then show ?thesis using e csr(3) unfolding out_edges_def by auto
qed

lemma blen_nonneg: "0 \<le> blen e" by (simp add: blen_def)

lemma A_props: "(a, b, l) \<in> set A \<Longrightarrow> a < N \<and> b < N \<and> ok b \<and> 0 \<le> l"
  using heads out_edge_bound blen_nonneg by (fastforce simp: in_A)

lemma A_walk_nonneg: "is_arc_walk A x p y \<Longrightarrow> 0 \<le> walk_weight p"
proof (induction p arbitrary: x)
  case Nil then show ?case by (simp add: walk_weight_def)
next
  case (Cons q p)
  obtain a b l where q: "q = (a, b, l)" by (cases q)
  have "0 \<le> l" "0 \<le> walk_weight p" using Cons A_props[of a b l] by (auto simp: q)
  then show ?case by (simp add: q weight_Cons)
qed

lemma A_walk_ok: "is_arc_walk A x p y \<Longrightarrow> p \<noteq> [] \<Longrightarrow> ok y \<and> y < N"
proof (induction p arbitrary: x)
  case Nil then show ?case by simp
next
  case (Cons q p)
  obtain a b l where q: "q = (a, b, l)" by (cases q)
  show ?case
  proof (cases p)
    case Nil then show ?thesis using Cons.prems A_props[of a b l] by (auto simp: q)
  next
    case (Cons _ _) then show ?thesis using Cons.IH Cons.prems by (auto simp: q)
  qed
qed

text \<open>The exact distance from the centre, \<open>\<infinity>\<close> when no walk exists.\<close>

definition \<delta> :: "nat \<Rightarrow> enat" where
  "\<delta> v = (INF p \<in> {p. is_arc_walk A c p v}. enat (nat (walk_weight p)))"

lemma \<delta>_le: "is_arc_walk A c p v \<Longrightarrow> \<delta> v \<le> enat (nat (walk_weight p))"
  unfolding \<delta>_def by (rule INF_lower) simp

lemma \<delta>_attained:
  assumes "\<delta> v = enat k"
  shows "\<exists>p. is_arc_walk A c p v \<and> nat (walk_weight p) = k"
proof -
  define S where "S = (\<lambda>p. enat (nat (walk_weight p))) ` {p. is_arc_walk A c p v}"
  have d: "\<delta> v = Inf S" by (simp add: \<delta>_def S_def)
  have "S \<noteq> {}" using assms d by (auto simp: Inf_enat_def)
  then have "Inf S \<in> S" unfolding Inf_enat_def by (auto intro: LeastI)
  then show ?thesis using assms d by (auto simp: S_def)
qed

lemma \<delta>_tri:
  assumes "(x, y, l) \<in> set A"
  shows "\<delta> y \<le> \<delta> x + enat (nat l)"
proof (cases "\<delta> x")
  case infinity then show ?thesis by simp
next
  case (enat k)
  obtain p where p: "is_arc_walk A c p x" "nat (walk_weight p) = k" using \<delta>_attained[OF enat] by blast
  have "is_arc_walk A c (p @ [(x, y, l)]) y" using p(1) assms by (simp add: walk_snoc_iff)
  then have "\<delta> y \<le> enat (nat (walk_weight p + l))" using \<delta>_le weight_snoc by fastforce
  moreover have "nat (walk_weight p + l) = nat (walk_weight p) + nat l"
    using A_walk_nonneg[OF p(1)] A_props[OF assms] by (simp add: nat_add_distrib)
  ultimately show ?thesis using p(2) enat by simp
qed

subsection \<open>The search\<close>

definition brelax :: "int \<Rightarrow> nat \<Rightarrow> int list \<times> nat list \<times> helem list \<Rightarrow> int list \<times> nat list \<times> helem list" where
  "brelax k e = (\<lambda>(lab, seen, h). let u = to ! e; nk = k + blen e in
     if ok u \<and> nk \<le> cap \<and> (seen ! u \<noteq> t \<or> nk < lab ! u)
     then (lab[u := nk], seen[u := t], push h (nk, u)) else (lab, seen, h))"

definition bstep :: "bstate \<Rightarrow> bstate" where
  "bstep = (\<lambda>(lab, seen, h, pts, bud, inc). case h ! 0 of (k, v) \<Rightarrow>
     if k \<noteq> lab ! v then (lab, seen, pop h, pts, bud, inc)
     else if bud < mass ! v then (lab, seen, pop h, pts, bud, Some k)
     else case fold (brelax k) (out_edges st v) (lab, seen, pop h) of (lab', seen', h') \<Rightarrow>
       (lab', seen', h', pts @ [(k, v)], bud - mass ! v, inc))"

definition bsettled :: "int list \<Rightarrow> nat list \<Rightarrow> helem list \<Rightarrow> nat \<Rightarrow> bool" where
  "bsettled lab seen h x \<longleftrightarrow> seen ! x = t \<and> (lab ! x, x) \<notin> set h"

text \<open>Shared by the main invariant and by the one used while a vertex relaxes its edges.\<close>

definition core_inv :: "int list \<Rightarrow> nat list \<Rightarrow> helem list \<Rightarrow> bool" where
  "core_inv lab seen h \<longleftrightarrow> length lab = N \<and> length seen = N \<and> heap_ok h
   \<and> (\<forall>(k, w) \<in> set h. w < N \<and> seen ! w = t \<and> lab ! w \<le> k \<and> k \<le> cap)
   \<and> (\<forall>v<N. seen ! v = t \<longrightarrow> (\<exists>p. is_arc_walk A c p v \<and> walk_weight p = lab ! v))
   \<and> (\<forall>v<N. count (mset h) (lab ! v, v) \<le> 1)
   \<and> seen ! c = t \<and> lab ! c \<le> 0"

definition edges_ok :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "edges_ok lab seen x e \<longleftrightarrow> ok (to ! e) \<longrightarrow> lab ! x + blen e \<le> cap
     \<longrightarrow> seen ! (to ! e) = t \<and> lab ! (to ! e) \<le> lab ! x + blen e"

text \<open>While \<open>v\<close> relaxes: \<open>S\<close> is the settled set including \<open>v\<close>, and \<open>es\<close> the edges done.\<close>

definition rinv :: "nat set \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat list \<Rightarrow> helem list \<Rightarrow> int list \<times> nat list \<times> helem list
                    \<Rightarrow> bool" where
  "rinv S v k es P s \<longleftrightarrow> (case s of (lab, seen, h) \<Rightarrow> core_inv lab seen h
   \<and> (\<forall>(key, w) \<in> set h. k \<le> key)
   \<and> S \<subseteq> {..<N} \<and> (\<forall>x<N. bsettled lab seen h x \<longleftrightarrow> x \<in> S)
   \<and> (\<forall>x\<in>S. lab ! x \<le> k) \<and> v \<in> S \<and> lab ! v = k
   \<and> (\<forall>x\<in>S - {v}. \<forall>e \<in> set (out_edges st x). edges_ok lab seen x e)
   \<and> (\<forall>e \<in> set es. edges_ok lab seen v e)
   \<and> (\<forall>x\<in>S. \<forall>(key, w) \<in> set h. lab ! x \<le> key)
   \<and> set es \<subseteq> set (out_edges st v)
   \<and> (\<forall>(k', x) \<in> set P. x \<in> S \<and> lab ! x = k'))"

lemma brelax_rinv:
  assumes v: "v < N" and e: "e \<in> set (out_edges st v)" and J: "rinv S v k es P s"
  shows "rinv S v k (es @ [e]) P (brelax k e s)"
proof -
  obtain lab seen h where s: "s = (lab, seen, h)" by (cases s)
  define u where "u = to ! e"
  define nk where "nk = k + blen e"
  have el: "e < length to" by (rule out_edge_bound[OF v e])
  have u: "u < N" using heads[OF el] by (simp add: u_def)
  have r0: "0 \<le> blen e" by (rule blen_nonneg)
  have J': "length lab = N" "length seen = N" "heap_ok h"
    "\<forall>(key, w) \<in> set h. w < N \<and> seen ! w = t \<and> lab ! w \<le> key \<and> key \<le> cap"
    "\<forall>v<N. seen ! v = t \<longrightarrow> (\<exists>p. is_arc_walk A c p v \<and> walk_weight p = lab ! v)"
    "\<forall>v<N. count (mset h) (lab ! v, v) \<le> 1" "seen ! c = t" "lab ! c \<le> 0"
    "\<forall>(key, w) \<in> set h. k \<le> key" "S \<subseteq> {..<N}" "\<forall>x<N. bsettled lab seen h x \<longleftrightarrow> x \<in> S"
    "\<forall>x\<in>S. lab ! x \<le> k" "v \<in> S" "lab ! v = k"
    "\<forall>x\<in>S - {v}. \<forall>e \<in> set (out_edges st x). edges_ok lab seen x e"
    "\<forall>e \<in> set es. edges_ok lab seen v e"
    "\<forall>x\<in>S. \<forall>(key, w) \<in> set h. lab ! x \<le> key" "set es \<subseteq> set (out_edges st v)"
    "\<forall>(k', x) \<in> set P. x \<in> S \<and> lab ! x = k'"
    using J unfolding rinv_def core_inv_def s by auto
  have fv: "seen ! v = t" using J'(11)[rule_format, OF v] J'(13) by (simp add: bsettled_def)
  show ?thesis
  proof (cases "ok u \<and> nk \<le> cap \<and> (seen ! u \<noteq> t \<or> nk < lab ! u)")
    case False
    then have r: "brelax k e s = s"
      unfolding brelax_def s Let_def prod.case u_def[symmetric] nk_def[symmetric] by (rule if_not_P)
    have "edges_ok lab seen v e" using False J'(14) by (auto simp: edges_ok_def u_def nk_def)
    then have "rinv S v k (es @ [e]) P s" using J e unfolding s rinv_def by auto
    then show ?thesis by (simp only: r)
  next
    case True
    define lab' where "lab' = lab[u := nk]"
    define seen' where "seen' = seen[u := t]"
    define h' where "h' = push h (nk, u)"
    have r: "brelax k e s = (lab', seen', h')"
      unfolding brelax_def s Let_def prod.case u_def[symmetric] nk_def[symmetric] lab'_def seen'_def h'_def
      using True by (rule if_P)
    have pc: "heap_ok h'" "mset h' = mset h + {#(nk, u)#}"
      using push_correct[OF J'(3)] by (simp_all add: h'_def)
    have seth: "set h' = insert (nk, u) (set h)"
      using arg_cong[OF pc(2), of set_mset] by simp
    have uS: "u \<notin> S"
    proof
      assume "u \<in> S"
      then have "seen ! u = t" "lab ! u \<le> k"
        using J'(10,11,12) u by (auto simp: bsettled_def)
      then show False using True r0 by (simp add: nk_def)
    qed
    have uv: "v \<noteq> u" using uS J'(13) by auto
    have l'x: "lab' ! x = lab ! x" if "x \<noteq> u" for x using that by (simp add: lab'_def)
    have s'x: "seen' ! x = seen ! x" if "x \<noteq> u" for x using that by (simp add: seen'_def)
    have l'S: "lab' ! x = lab ! x" if "x \<in> S" for x
    proof -
      have "x \<noteq> u" using that uS by auto
      then show ?thesis by (rule l'x)
    qed
    have l'u: "lab' ! u = nk" "seen' ! u = t" using u J'(1,2) by (simp_all add: lab'_def seen'_def)
    have nou: "(nk, u) \<notin> set h"
    proof
      assume "(nk, u) \<in> set h"
      then have "seen ! u = t" "lab ! u \<le> nk" using J'(4) by auto
      then show False using True by simp
    qed
    have kn: "k \<le> nk" using r0 by (simp add: nk_def)
    have mono: "lab' ! y \<le> lab ! y \<and> seen' ! y = t" if "y < N" "seen ! y = t" for y
    proof (cases "y = u")
      case True then show ?thesis using that \<open>ok u \<and> nk \<le> cap \<and> (seen ! u \<noteq> t \<or> nk < lab ! u)\<close> J'(1,2)
        by (simp add: lab'_def seen'_def)
    next
      case False then show ?thesis using that by (simp add: lab'_def seen'_def)
    qed
    have eok: "edges_ok lab' seen' x e'" if "edges_ok lab seen x e'" "x \<in> S" "x < N"
      "e' \<in> set (out_edges st x)" for x e'
    proof -
      have el': "e' < length to" by (rule out_edge_bound[OF that(3,4)])
      have tn: "to ! e' < N" using heads[OF el'] by simp
      show ?thesis
        unfolding edges_ok_def
      proof (intro impI)
        assume o: "ok (to ! e')" "lab' ! x + blen e' \<le> cap"
        have "seen ! (to ! e') = t \<and> lab ! (to ! e') \<le> lab ! x + blen e'"
          using that(1) o l'S[OF that(2)] unfolding edges_ok_def by simp
        then show "seen' ! (to ! e') = t \<and> lab' ! (to ! e') \<le> lab' ! x + blen e'"
          using mono[OF tn] l'S[OF that(2)] by fastforce
      qed
    qed
    have walk_u: "\<exists>p. is_arc_walk A c p u \<and> walk_weight p = nk"
    proof -
      obtain p where p: "is_arc_walk A c p v" "walk_weight p = k" using J'(5,14) fv v by auto
      have "(v, u, blen e) \<in> set A" using v e True by (auto simp: in_A u_def)
      then have "is_arc_walk A c (p @ [(v, u, blen e)]) u" using p(1) by (simp add: walk_snoc_iff)
      moreover have "walk_weight (p @ [(v, u, blen e)]) = nk" using p(2) weight_snoc by (simp add: nk_def)
      ultimately show ?thesis by blast
    qed
    have sett: "bsettled lab' seen' h' x \<longleftrightarrow> bsettled lab seen h x" if "x \<noteq> u" for x
      using that by (simp add: bsettled_def l'x s'x seth)
    have sett_u: "\<not> bsettled lab' seen' h' u" by (simp add: bsettled_def l'u seth)
    have hent: "\<forall>(key, w) \<in> set h'. w < N \<and> seen' ! w = t \<and> lab' ! w \<le> key \<and> key \<le> cap \<and> k \<le> key"
    proof (intro ballI, clarify)
      fix key w assume "(key, w) \<in> set h'"
      then consider "(key, w) = (nk, u)" | "(key, w) \<in> set h" using seth by auto
      then show "w < N \<and> seen' ! w = t \<and> lab' ! w \<le> key \<and> key \<le> cap \<and> k \<le> key"
      proof cases
        case 1 then show ?thesis using u l'u kn True by simp
      next
        case 2
        then have o: "w < N" "seen ! w = t" "lab ! w \<le> key" "key \<le> cap" "k \<le> key" using J'(4,9) by auto
        then show ?thesis using mono[OF o(1,2)] by auto
      qed
    qed
    have "length lab' = N" "length seen' = N" using J'(1,2) by (simp_all add: lab'_def seen'_def)
    moreover have "\<forall>(key, w) \<in> set h'. w < N \<and> seen' ! w = t \<and> lab' ! w \<le> key \<and> key \<le> cap"
      using hent by auto
    moreover have "\<forall>(key, w) \<in> set h'. k \<le> key" using hent by auto
    moreover have "\<forall>y<N. seen' ! y = t \<longrightarrow> (\<exists>p. is_arc_walk A c p y \<and> walk_weight p = lab' ! y)"
    proof (intro allI impI)
      fix y assume y: "y < N" "seen' ! y = t"
      show "\<exists>p. is_arc_walk A c p y \<and> walk_weight p = lab' ! y"
      proof (cases "y = u")
        case True then show ?thesis using walk_u l'u by simp
      next
        case False then show ?thesis using J'(5) y l'x s'x by simp
      qed
    qed
    moreover have "\<forall>x<N. bsettled lab' seen' h' x \<longleftrightarrow> x \<in> S"
    proof (intro allI impI)
      fix x assume x: "x < N"
      show "bsettled lab' seen' h' x \<longleftrightarrow> x \<in> S"
      proof (cases "x = u")
        case True then show ?thesis using sett_u uS by simp
      next
        case False then show ?thesis using sett[OF False] J'(11) x by simp
      qed
    qed
    moreover have "\<forall>x\<in>S. lab' ! x \<le> k" using J'(12) l'S by simp
    moreover have "lab' ! v = k" using J'(14) uv l'x by simp
    moreover have "\<forall>x\<in>S - {v}. \<forall>e' \<in> set (out_edges st x). edges_ok lab' seen' x e'"
      using J'(15) eok J'(10) by blast
    moreover have "\<forall>e' \<in> set (es @ [e]). edges_ok lab' seen' v e'"
    proof
      fix e' assume "e' \<in> set (es @ [e])"
      then consider "e' \<in> set es" | "e' = e" by auto
      then show "edges_ok lab' seen' v e'"
      proof cases
        case 1 then show ?thesis using eok J'(16,18) J'(13) v by blast
      next
        case 2 then show ?thesis using l'u J'(14) uv l'x by (simp add: edges_ok_def u_def nk_def)
      qed
    qed
    moreover have "\<forall>x\<in>S. \<forall>(key, w) \<in> set h'. lab' ! x \<le> key"
    proof (intro ballI, clarify)
      fix x key w assume x: "x \<in> S" and kw: "(key, w) \<in> set h'"
      then consider "(key, w) = (nk, u)" | "(key, w) \<in> set h" using seth by auto
      then show "lab' ! x \<le> key"
      proof cases
        case 1
        have "lab ! x \<le> k" using J'(12) x by blast
        then show ?thesis using 1 kn l'S[OF x] by simp
      next
        case 2 then show ?thesis using J'(17) x l'S[OF x] by auto
      qed
    qed
    moreover have "\<forall>y<N. count (mset h') (lab' ! y, y) \<le> 1"
    proof (intro allI impI)
      fix y assume y: "y < N"
      show "count (mset h') (lab' ! y, y) \<le> 1"
      proof (cases "y = u")
        case True
        have "count (mset h) (nk, u) = 0" using nou by (simp add: count_eq_zero_iff)
        then show ?thesis using True pc(2) l'u by simp
      next
        case False then show ?thesis using J'(6) y pc(2) l'x by simp
      qed
    qed
    moreover have "seen' ! c = t"
    proof (cases "u = c")
      case True then show ?thesis using l'u(2) by simp
    next
      case False then show ?thesis using J'(7) s'x[OF False[symmetric]] by simp
    qed
    moreover have "lab' ! c \<le> 0"
    proof (cases "u = c")
      case uc: True
      then have "nk < lab ! c" using True J'(7) by simp
      then show ?thesis using uc l'u(1) J'(8) by simp
    next
      case False then show ?thesis using J'(8) l'x[OF False[symmetric]] by simp
    qed
    moreover have "\<forall>(k', x) \<in> set P. x \<in> S \<and> lab' ! x = k'" using J'(19) l'S by auto
    ultimately show ?thesis using J'(10,13,18) e pc(1) unfolding r rinv_def core_inv_def by simp
  qed
qed

definition binv :: "nat \<Rightarrow> bstate \<Rightarrow> bool" where
  "binv b0 s \<longleftrightarrow> (case s of (lab, seen, h, pts, bud, inc) \<Rightarrow> inc = None \<and> core_inv lab seen h
   \<and> (\<forall>x<N. bsettled lab seen h x \<longrightarrow> (\<forall>e \<in> set (out_edges st x). edges_ok lab seen x e))
   \<and> (\<forall>x<N. bsettled lab seen h x \<longrightarrow> (\<forall>(k, w) \<in> set h. lab ! x \<le> k))
   \<and> distinct (map snd pts) \<and> set (map snd pts) = {x. x < N \<and> bsettled lab seen h x}
   \<and> (\<forall>(k, x) \<in> set pts. lab ! x = k \<and> k \<le> cap) \<and> sorted (map fst pts)
   \<and> bud + sum_list (map (\<lambda>(k, x). mass ! x) pts) = b0)"

lemma fold_brelax_rinv:
  assumes v: "v < N"
  shows "rinv S v k es P s \<Longrightarrow> set es' \<subseteq> set (out_edges st v)
     \<Longrightarrow> rinv S v k (es @ es') P (fold (brelax k) es' s)
       \<and> length (snd (snd (fold (brelax k) es' s))) \<le> length (snd (snd s)) + length es'"
proof (induction es' arbitrary: es s)
  case Nil then show ?case by simp
next
  case (Cons e es')
  have J: "rinv S v k (es @ [e]) P (brelax k e s)"
    using brelax_rinv[OF v _ Cons.prems(1)] Cons.prems(2) by simp
  have ho: "heap_ok (snd (snd s))" using Cons.prems(1) by (cases s) (simp add: rinv_def core_inv_def)
  have l: "length (snd (snd (brelax k e s))) \<le> Suc (length (snd (snd s)))"
  proof -
    obtain lab seen h where s: "s = (lab, seen, h)" by (cases s)
    show ?thesis using ho by (simp add: s brelax_def Let_def push_correct)
  qed
  show ?case using Cons.IH[OF J] Cons.prems(2) l by auto
qed

text \<open>A walk lighter than every key and within the cap ends at a settled vertex.\<close>

lemma bwalk_settled:
  assumes I: "core_inv lab seen h"
    and B: "\<forall>x<N. bsettled lab seen h x \<longrightarrow> (\<forall>e \<in> set (out_edges st x). edges_ok lab seen x e)"
    and K: "\<forall>(key, w) \<in> set h. K \<le> key"
  shows "is_arc_walk A c p y \<Longrightarrow> walk_weight p < K \<Longrightarrow> walk_weight p \<le> cap \<Longrightarrow> bsettled lab seen h y \<and> lab ! y \<le> walk_weight p"
proof (induction p arbitrary: y rule: rev_induct)
  case Nil
  have I': "seen ! c = t" "lab ! c \<le> 0" using I by (simp_all add: core_inv_def)
  have y: "y = c" using Nil by simp
  have "(lab ! c, c) \<notin> set h"
  proof
    assume "(lab ! c, c) \<in> set h"
    then have "K \<le> lab ! c" using K by auto
    then show False using Nil.prems(2) I'(2) by (simp add: walk_weight_def)
  qed
  then show ?case using y I' by (simp add: bsettled_def walk_weight_def)
next
  case (snoc q p)
  obtain a b l where q: "q = (a, b, l)" by (cases q)
  have w: "is_arc_walk A c p a" "(a, b, l) \<in> set A" "b = y"
    using snoc.prems(1) unfolding q walk_snoc_iff by auto
  then obtain e where e: "a < N" "e \<in> set (out_edges st a)" "ok (to ! e)" "b = to ! e" "l = blen e"
    by (auto simp: in_A)
  have l0: "0 \<le> l" using e(5) blen_nonneg by simp
  have wq: "walk_weight (p @ [q]) = walk_weight p + l" by (simp add: q walk_weight_def)
  have IH: "bsettled lab seen h a \<and> lab ! a \<le> walk_weight p"
    using snoc.IH[OF w(1)] snoc.prems(2,3) wq l0 by simp
  have "edges_ok lab seen a e" using B IH e(1,2) by blast
  then have Bb: "seen ! b = t \<and> lab ! b \<le> lab ! a + l"
    using e IH snoc.prems(3) wq unfolding edges_ok_def by auto
  have lb: "lab ! b \<le> walk_weight (p @ [q])" using Bb IH wq by simp
  moreover have "(lab ! b, b) \<notin> set h"
  proof
    assume "(lab ! b, b) \<in> set h"
    then have "K \<le> lab ! b" using K by auto
    then show False using lb snoc.prems(2) by simp
  qed
  ultimately show ?case using Bb w(3) by (simp add: bsettled_def)
qed

text \<open>What a finished search returns. \<open>inc = Some K\<close> is \<open>incomplete_at\<close>; \<open>None\<close> is \<open>INT64_MAX\<close>.\<close>

definition ball_post :: "nat \<Rightarrow> helem list \<Rightarrow> int option \<Rightarrow> bool" where
  "ball_post b0 pts inc \<longleftrightarrow> distinct (map snd pts) \<and> sorted (map fst pts)
   \<and> (\<forall>(k, x) \<in> set pts. x < N \<and> 0 \<le> k \<and> k \<le> cap \<and> \<delta> x = enat (nat k))
   \<and> (\<forall>x<N. \<forall>d. \<delta> x = enat d \<longrightarrow> int d \<le> cap \<longrightarrow> (\<forall>K. inc = Some K \<longrightarrow> int d < K)
        \<longrightarrow> x \<in> snd ` set pts)
   \<and> (\<forall>K. inc = Some K \<longrightarrow> (\<forall>(k, x) \<in> set pts. k \<le> K) \<and> K \<le> cap)
   \<and> sum_list (map (\<lambda>(k, x). mass ! x) pts) \<le> b0"

lemma ball_post_of:
  assumes I: "binv b0 (lab, seen, h, pts, bud, None)" and K: "\<forall>(key, w) \<in> set h. K \<le> key"
    and inc: "\<forall>K'. inc = Some K' \<longrightarrow> K' = K \<and> (\<forall>(k, x) \<in> set pts. k \<le> K) \<and> K \<le> cap"
    and none: "inc = None \<Longrightarrow> h = []"
  shows "ball_post b0 pts inc"
proof -
  have C: "core_inv lab seen h" and B: "\<forall>x<N. bsettled lab seen h x \<longrightarrow> (\<forall>e \<in> set (out_edges st x). edges_ok lab seen x e)"
    and D: "\<forall>x<N. bsettled lab seen h x \<longrightarrow> (\<forall>(k, w) \<in> set h. lab ! x \<le> k)"
    and P: "distinct (map snd pts)" "set (map snd pts) = {x. x < N \<and> bsettled lab seen h x}"
      "\<forall>(k, x) \<in> set pts. lab ! x = k \<and> k \<le> cap" "sorted (map fst pts)"
      "bud + sum_list (map (\<lambda>(k, x). mass ! x) pts) = b0"
    using I unfolding binv_def by auto
  have W: "\<forall>v<N. seen ! v = t \<longrightarrow> (\<exists>p. is_arc_walk A c p v \<and> walk_weight p = lab ! v)" using C by (simp add: core_inv_def)
  have exact: "x < N \<and> 0 \<le> k \<and> k \<le> cap \<and> \<delta> x = enat (nat k)" if kx: "(k, x) \<in> set pts" for k x
  proof -
    have x: "x < N" "bsettled lab seen h x" using P(2) kx by (force simp: image_iff)+
    have lk: "lab ! x = k" "k \<le> cap" using P(3) kx by auto
    obtain p where p: "is_arc_walk A c p x" "walk_weight p = k" using W x by (auto simp: bsettled_def lk(1)[symmetric])
    have k0: "0 \<le> k" using A_walk_nonneg[OF p(1)] p(2) by simp
    have up: "\<delta> x \<le> enat (nat k)" using \<delta>_le[OF p(1)] p(2) by simp
    have low: "enat (nat k) \<le> \<delta> x"
    proof (cases "\<delta> x")
      case infinity then show ?thesis by simp
    next
      case (enat d)
      obtain q where q: "is_arc_walk A c q x" "nat (walk_weight q) = d" using \<delta>_attained[OF enat] by blast
      have q0: "0 \<le> walk_weight q" by (rule A_walk_nonneg[OF q(1)])
      show ?thesis
      proof (rule ccontr)
        assume "\<not> enat (nat k) \<le> \<delta> x"
        then have lt: "walk_weight q < k" using enat q(2) q0 k0 by simp
        have Kf: "\<forall>(key, w) \<in> set h. walk_weight q + 1 \<le> key"
          using D x lt lk(1) by fastforce
        have "lab ! x \<le> walk_weight q" using bwalk_settled[OF C B Kf q(1)] lt lk by simp
        then show False using lt lk(1) by simp
      qed
    qed
    show ?thesis using x(1) k0 lk(2) up low by simp
  qed
  have complete: "x \<in> snd ` set pts"
    if x: "x < N" "\<delta> x = enat d" "int d \<le> cap" "\<forall>K. inc = Some K \<longrightarrow> int d < K" for x d
  proof -
    obtain q where q: "is_arc_walk A c q x" "nat (walk_weight q) = d" using \<delta>_attained[OF x(2)] by blast
    have q0: "0 \<le> walk_weight q" by (rule A_walk_nonneg[OF q(1)])
    have wq: "walk_weight q = int d" using q(2) q0 by simp
    have Kq: "\<forall>(key, w) \<in> set h. walk_weight q + 1 \<le> key"
    proof (cases inc)
      case None then show ?thesis using none by simp
    next
      case (Some K')
      then have "K' = K" "int d < K'" using inc x(4) by auto
      then show ?thesis using K wq by fastforce
    qed
    have "bsettled lab seen h x" using bwalk_settled[OF C B Kq q(1)] wq x(3) by simp
    then show ?thesis using P(2) x(1) by (force simp: image_iff)
  qed
  have "sum_list (map (\<lambda>(k, x). mass ! x) pts) \<le> b0" using P(5) by simp
  then show ?thesis unfolding ball_post_def using P(1,4) exact complete inc by blast
qed

lemma binv_facts:
  assumes "binv b0 (lab, seen, h, pts, bud, inc)"
  shows "inc = None" "length lab = N" "length seen = N" "heap_ok h"
    "\<forall>(k, w) \<in> set h. w < N \<and> seen ! w = t \<and> lab ! w \<le> k \<and> k \<le> cap"
    "\<forall>v<N. seen ! v = t \<longrightarrow> (\<exists>p. is_arc_walk A c p v \<and> walk_weight p = lab ! v)"
    "\<forall>v<N. count (mset h) (lab ! v, v) \<le> 1" "seen ! c = t" "lab ! c \<le> 0"
    "\<forall>x<N. bsettled lab seen h x \<longrightarrow> (\<forall>e \<in> set (out_edges st x). edges_ok lab seen x e)"
    "\<forall>x<N. bsettled lab seen h x \<longrightarrow> (\<forall>(k, w) \<in> set h. lab ! x \<le> k)"
    "distinct (map snd pts)" "set (map snd pts) = {x. x < N \<and> bsettled lab seen h x}"
    "\<forall>(k, x) \<in> set pts. lab ! x = k \<and> k \<le> cap" "sorted (map fst pts)"
    "bud + sum_list (map (\<lambda>(k, x). mass ! x) pts) = b0"
  using assms unfolding binv_def core_inv_def by auto

lemma pop_less_count:
  assumes "heap_ok h" "h \<noteq> []" "v < N" "count (mset h) (lab ! v, v) \<le> 1"
  shows "count (mset (pop h)) (lab ! v, v) \<le> 1"
proof -
  have "count (mset (pop h)) (lab ! v, v) \<le> count (mset h) (lab ! v, v)"
    using pop_count[OF assms(1,2), of "(lab ! v, v)"] by simp
  then show ?thesis using assms(4) by linarith
qed

lemma bsettle_start:
  assumes I: "binv b0 (lab, seen, h, pts, bud, None)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k, v)" and kv: "k = lab ! v"
  defines "S \<equiv> insert v {x. x < N \<and> bsettled lab seen h x}"
  shows "rinv S v k [] pts (lab, seen, pop h)" "v < N" "\<not> bsettled lab seen h v"
    "\<forall>(k', x) \<in> set pts. k' \<le> k" "k \<le> cap"
proof -
  note F = binv_facts[OF I]
  have mem: "(k, v) \<in> set h" using ne hk nth_mem[of 0 h] by auto
  then show v: "v < N" using F(5) by auto
  have fv: "seen ! v = t" "k \<le> cap" using mem F(5) by auto
  then show "k \<le> cap" by simp
  show ns: "\<not> bsettled lab seen h v" using mem kv by (simp add: bsettled_def)
  note P = pop_correct[OF F(4) ne]
  have kmin: "\<forall>(key, w) \<in> set h. k \<le> key" using P hk by auto
  have c0: "0 < count (mset h) (k, v)" using mem by simp
  have "count (mset h) (k, v) \<le> 1" using F(7) v kv by simp
  then have c1: "count (mset h) (k, v) = 1" using c0 by linarith
  have nv: "(k, v) \<notin> set (pop h)"
    using pop_count[OF F(4) ne, of "(k, v)"] c1 hk by (simp flip: count_greater_zero_iff)
  have sub: "y \<in> set (pop h) \<Longrightarrow> y \<in> set h" for y by (rule pop_sub[OF F(4) ne])
  have sett: "bsettled lab seen (pop h) x \<longleftrightarrow> x \<in> S" if "x < N" for x
  proof (cases "x = v")
    case True then show ?thesis using fv nv kv by (simp add: bsettled_def S_def)
  next
    case False
    then have "(lab ! x, x) \<noteq> h ! 0" using hk by simp
    then show ?thesis using pop_mem[OF F(4) ne] False that by (simp add: bsettled_def S_def)
  qed
  have SB: "\<forall>x\<in>S. lab ! x \<le> k"
  proof
    fix x assume "x \<in> S"
    then consider "x = v" | "x < N" "bsettled lab seen h x" by (auto simp: S_def)
    then show "lab ! x \<le> k"
    proof cases
      case 1 then show ?thesis using kv by simp
    next
      case 2 then show ?thesis using F(11) mem by fastforce
    qed
  qed
  show "\<forall>(k', x) \<in> set pts. k' \<le> k"
  proof (intro ballI, clarify)
    fix k' x assume kx: "(k', x) \<in> set pts"
    then have "x < N" "bsettled lab seen h x" using F(13) by (force simp: image_iff)+
    then have "x \<in> S" by (simp add: S_def)
    then show "k' \<le> k" using SB F(14) kx by fastforce
  qed
  have SD: "\<forall>x\<in>S. \<forall>(key, w) \<in> set (pop h). lab ! x \<le> key"
  proof (intro ballI, clarify)
    fix x key w assume x: "x \<in> S" and kw: "(key, w) \<in> set (pop h)"
    have "k \<le> key" using kmin sub[OF kw] by auto
    then show "lab ! x \<le> key" using SB x by fastforce
  qed
  have "\<forall>u<N. count (mset (pop h)) (lab ! u, u) \<le> 1"
    using pop_less_count[OF F(4) ne] F(7) by blast
  moreover have "\<forall>(key, w) \<in> set (pop h). w < N \<and> seen ! w = t \<and> lab ! w \<le> key \<and> key \<le> cap"
    using F(5) sub by fastforce
  moreover have "\<forall>(key, w) \<in> set (pop h). k \<le> key" using kmin sub by fastforce
  moreover have "\<forall>x\<in>S - {v}. \<forall>e \<in> set (out_edges st x). edges_ok lab seen x e"
    using F(10) by (auto simp: S_def)
  moreover have "S \<subseteq> {..<N}" using v by (auto simp: S_def)
  moreover have "\<forall>(k', x) \<in> set pts. x \<in> S \<and> lab ! x = k'"
    using F(13,14) by (force simp: S_def image_iff)
  ultimately show "rinv S v k [] pts (lab, seen, pop h)"
    unfolding rinv_def core_inv_def using F(2,3,6,8,9) P sett SB SD kv by (simp add: S_def)
qed

lemma bsettle_end:
  assumes "rinv S v k (out_edges st v) P s"
  shows "core_inv (fst s) (fst (snd s)) (snd (snd s))"
    "\<forall>x<N. bsettled (fst s) (fst (snd s)) (snd (snd s)) x \<longleftrightarrow> x \<in> S"
    "\<forall>x<N. bsettled (fst s) (fst (snd s)) (snd (snd s)) x
       \<longrightarrow> (\<forall>e \<in> set (out_edges st x). edges_ok (fst s) (fst (snd s)) x e)"
    "\<forall>x<N. bsettled (fst s) (fst (snd s)) (snd (snd s)) x \<longrightarrow> (\<forall>(k, w) \<in> set (snd (snd s)). fst s ! x \<le> k)"
    "\<forall>(k', x) \<in> set P. fst s ! x = k'" "fst s ! v = k"
proof -
  obtain lab seen h where s: "s = (lab, seen, h)" by (cases s)
  note J = assms[unfolded s rinv_def, simplified]
  show "core_inv (fst s) (fst (snd s)) (snd (snd s))" using J by (simp add: s)
  show "\<forall>x<N. bsettled (fst s) (fst (snd s)) (snd (snd s)) x \<longleftrightarrow> x \<in> S" using J by (simp add: s)
  show "\<forall>(k', x) \<in> set P. fst s ! x = k'" using J by (auto simp: s)
  show "fst s ! v = k" using J by (simp add: s)
  have B: "\<forall>e \<in> set (out_edges st x). edges_ok lab seen x e" if "x \<in> S" for x
  proof (cases "x = v")
    case True then show ?thesis using J by simp
  next
    case False then show ?thesis using J that by blast
  qed
  show "\<forall>x<N. bsettled (fst s) (fst (snd s)) (snd (snd s)) x
       \<longrightarrow> (\<forall>e \<in> set (out_edges st x). edges_ok (fst s) (fst (snd s)) x e)"
    using J B by (simp add: s)
  show "\<forall>x<N. bsettled (fst s) (fst (snd s)) (snd (snd s)) x \<longrightarrow> (\<forall>(k, w) \<in> set (snd (snd s)). fst s ! x \<le> k)"
    using J by (auto simp: s)
qed

text \<open>A settling step keeps the invariant, pops one entry, pushes at most \<open>deg v\<close> and spends \<open>mass v\<close>.\<close>

lemma bstep_settle:
  assumes I: "binv b0 (lab, seen, h, pts, bud, None)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k, v)" and kv: "k = lab ! v" and m: "mass ! v \<le> bud"
  shows "binv b0 (bstep (lab, seen, h, pts, bud, None))"
    "length (fst (snd (snd (bstep (lab, seen, h, pts, bud, None))))) + 1 \<le> length h + deg st v"
    "fst (snd (snd (snd (snd (bstep (lab, seen, h, pts, bud, None)))))) + mass ! v = bud"
proof -
  note F = binv_facts[OF I]
  define S where "S = insert v {x. x < N \<and> bsettled lab seen h x}"
  note st0 = bsettle_start[OF I ne hk kv, folded S_def]
  obtain lab' seen' h' where fo: "fold (brelax k) (out_edges st v) (lab, seen, pop h) = (lab', seen', h')"
    by (cases "fold (brelax k) (out_edges st v) (lab, seen, pop h)")
  have ds: "bstep (lab, seen, h, pts, bud, None) = (lab', seen', h', pts @ [(k, v)], bud - mass ! v, None)"
    using hk kv m fo by (simp add: bstep_def)
  note fr = fold_brelax_rinv[OF st0(2) st0(1) order_refl, simplified, unfolded fo]
  note en = bsettle_end[OF fr[THEN conjunct1], simplified]
  have lp: "length (pop h) = length h - 1" using pop_correct[OF F(4) ne] by simp
  have h1: "1 \<le> length h" using ne by (cases h) auto
  have newset: "{x. x < N \<and> bsettled lab' seen' h' x} = insert v (set (map snd pts))"
    using en(2) st0(2) F(13) by (auto simp: S_def)
  have "distinct (map snd (pts @ [(k, v)]))" using F(12,13) st0(3) by auto
  moreover have "set (map snd (pts @ [(k, v)])) = {x. x < N \<and> bsettled lab' seen' h' x}" using newset by auto
  moreover have "\<forall>(k', x) \<in> set (pts @ [(k, v)]). lab' ! x = k' \<and> k' \<le> cap"
    using en(5,6) F(14) st0(5) by auto
  moreover have "sorted (map fst (pts @ [(k, v)]))" using F(15) st0(4) by (auto simp: sorted_append)
  moreover have "bud - mass ! v + sum_list (map (\<lambda>(k, x). mass ! x) (pts @ [(k, v)])) = b0"
    using F(16) m by simp
  ultimately show "binv b0 (bstep (lab, seen, h, pts, bud, None))"
    unfolding ds binv_def using en(1,3,4) by simp
  show "length (fst (snd (snd (bstep (lab, seen, h, pts, bud, None))))) + 1 \<le> length h + deg st v"
    using fr[THEN conjunct2] lp h1 unfolding ds by (simp add: deg_def)
  show "fst (snd (snd (snd (snd (bstep (lab, seen, h, pts, bud, None)))))) + mass ! v = bud"
    using m unfolding ds by simp
qed

lemma bstep_stale:
  assumes I: "binv b0 (lab, seen, h, pts, bud, None)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k, v)" and kv: "k \<noteq> lab ! v"
  shows "binv b0 (bstep (lab, seen, h, pts, bud, None))"
    "bstep (lab, seen, h, pts, bud, None) = (lab, seen, pop h, pts, bud, None)"
proof -
  note F = binv_facts[OF I]
  show ds: "bstep (lab, seen, h, pts, bud, None) = (lab, seen, pop h, pts, bud, None)"
    using hk kv by (simp add: bstep_def)
  have m: "y \<in> set (pop h) \<longleftrightarrow> y \<in> set h" if "y = (lab ! x, x)" for y x
  proof -
    have "y \<noteq> h ! 0" using that hk kv by auto
    then show ?thesis by (rule pop_mem[OF F(4) ne])
  qed
  have sett: "\<forall>x. bsettled lab seen (pop h) x \<longleftrightarrow> bsettled lab seen h x"
    using m by (simp add: bsettled_def)
  have sub: "y \<in> set (pop h) \<Longrightarrow> y \<in> set h" for y by (rule pop_sub[OF F(4) ne])
  have "\<forall>u<N. count (mset (pop h)) (lab ! u, u) \<le> 1"
    using pop_less_count[OF F(4) ne] F(7) by blast
  moreover have "\<forall>(key, w) \<in> set (pop h). w < N \<and> seen ! w = t \<and> lab ! w \<le> key \<and> key \<le> cap"
    using F(5) sub by fastforce
  moreover have "\<forall>x<N. bsettled lab seen (pop h) x \<longrightarrow> (\<forall>(key, w) \<in> set (pop h). lab ! x \<le> key)"
    using F(11) sub sett by fastforce
  ultimately show "binv b0 (bstep (lab, seen, h, pts, bud, None))"
    unfolding ds binv_def core_inv_def using F pop_correct[OF F(4) ne] sett by simp
qed

lemma bstep_stop:
  assumes I: "binv b0 (lab, seen, h, pts, bud, None)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k, v)" and kv: "k = lab ! v" and m: "bud < mass ! v"
  shows "bstep (lab, seen, h, pts, bud, None) = (lab, seen, pop h, pts, bud, Some k)"
    "ball_post b0 pts (Some k)"
proof -
  note F = binv_facts[OF I]
  show "bstep (lab, seen, h, pts, bud, None) = (lab, seen, pop h, pts, bud, Some k)"
    using hk kv m by (simp add: bstep_def)
  have K: "\<forall>(key, w) \<in> set h. k \<le> key" using pop_correct[OF F(4) ne] hk by auto
  note st0 = bsettle_start[OF I ne hk kv]
  show "ball_post b0 pts (Some k)" by (rule ball_post_of[OF I K]) (use st0(4,5) in auto)
qed

lemma bfinal: "binv b0 (lab, seen, [], pts, bud, None) \<Longrightarrow> ball_post b0 pts None"
  by (rule ball_post_of[of _ _ _ _ _ _ 0]) auto

lemma binit:
  assumes lab: "length lab = N" and seen: "length seen = N" "\<forall>v<N. seen ! v \<noteq> t"
  shows "binv b0 (lab[c := 0], seen[c := t], [(0, c)], [], b0, None)"
proof -
  have sc: "seen[c := t] ! v = t \<longleftrightarrow> v = c" if "v < N" for v
    using that seen c by (auto simp: nth_list_update)
  have ns: "\<not> bsettled (lab[c := 0]) (seen[c := t]) [(0, c)] x" if "x < N" for x
  proof (cases "x = c")
    case True then show ?thesis using lab c by (simp add: bsettled_def)
  next
    case False then show ?thesis using sc[OF that] by (simp add: bsettled_def)
  qed
  have w0: "\<exists>p. is_arc_walk A c p c \<and> walk_weight p = 0" by (rule exI[of _ "[]"]) (simp add: walk_weight_def)
  show ?thesis
    unfolding binv_def core_inv_def prod.case
    using lab seen c cap sc ns w0 by (auto simp: heap_ok_def)
qed

subsection \<open>The whole search\<close>

definition bdone :: "bstate \<Rightarrow> bool" where
  "bdone s \<longleftrightarrow> (case s of (lab, seen, h, pts, bud, inc) \<Rightarrow> h = [] \<or> inc \<noteq> None)"

definition brun :: "bstate \<Rightarrow> bstate option" where
  "brun = while_option (\<lambda>s. \<not> bdone s) bstep"

definition bmeasure :: "bstate \<Rightarrow> nat" where
  "bmeasure s = (case s of (lab, seen, h, pts, bud, inc) \<Rightarrow> length h + bud)"

text \<open>One step from a live state: it keeps the invariant, or stops with the result, and the
  measure \<open>|heap| + budget\<close> drops because a vertex has fewer edges than its mass.\<close>

lemma bstep_live:
  assumes I: "binv b0 s" and nd: "\<not> bdone s" and md: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
  shows "(binv b0 (bstep s) \<or> (\<exists>K. snd (snd (snd (snd (snd (bstep s))))) = Some K
            \<and> ball_post b0 (fst (snd (snd (snd (bstep s))))) (Some K)))
         \<and> bmeasure (bstep s) < bmeasure s"
proof -
  obtain lab seen h pts bud inc where s: "s = (lab, seen, h, pts, bud, inc)" by (cases s)
  have inc: "inc = None" using I by (simp add: s binv_def)
  have ne: "h \<noteq> []" using nd inc by (simp add: s bdone_def)
  note I' = I[unfolded s inc]
  note F = binv_facts[OF I']
  obtain k v where hk: "h ! 0 = (k, v)" by (cases "h ! 0")
  have lp: "length (pop h) = length h - 1" using pop_correct[OF F(4) ne] by simp
  have h1: "1 \<le> length h" using ne by (cases h) auto
  show ?thesis
  proof (cases "k = lab ! v")
    case kv: True
    have mem: "(k, v) \<in> set h" using ne hk nth_mem[of 0 h] by auto
    then have v: "v < N" using F(5) by auto
    show ?thesis
    proof (cases "bud < mass ! v")
      case True
      note sp = bstep_stop[OF I' ne hk kv True]
      show ?thesis using sp lp h1 by (simp add: s inc bmeasure_def)
    next
      case False
      note sp = bstep_settle[OF I' ne hk kv]
      obtain lab' seen' h' pts' bud' inc' where e: "bstep (lab, seen, h, pts, bud, None) = (lab', seen', h', pts', bud', inc')"
        by (cases "bstep (lab, seen, h, pts, bud, None)")
      have "length h' + 1 \<le> length h + deg st v" "bud' + mass ! v = bud"
        using sp(2,3) False e by simp_all
      then have "bmeasure (bstep s) < bmeasure s" using md[OF v] e by (simp add: s inc bmeasure_def)
      then show ?thesis using sp(1) False by (simp add: s inc)
    qed
  next
    case False
    note sp = bstep_stale[OF I' ne hk False]
    show ?thesis using sp lp h1 by (simp add: s inc bmeasure_def)
  qed
qed

theorem brun_post:
  assumes I: "binv b0 s0" and md: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
  shows "\<exists>s'. brun s0 = Some s' \<and> ball_post b0 (fst (snd (snd (snd s')))) (snd (snd (snd (snd (snd s')))))"
proof -
  define P where "P = (\<lambda>s. binv b0 s \<or> (\<exists>K. snd (snd (snd (snd (snd s)))) = Some K
                              \<and> ball_post b0 (fst (snd (snd (snd s)))) (Some K)))"
  have live: "binv b0 s" if "P s" "\<not> bdone s" for s
  proof -
    obtain lab seen h pts bud inc where s: "s = (lab, seen, h, pts, bud, inc)" by (cases s)
    show ?thesis using that by (auto simp: P_def s bdone_def)
  qed
  have step: "P (bstep s)" if "P s" "\<not> bdone s" for s
    using bstep_live[OF live[OF that] that(2) md] by (simp add: P_def)
  have dec: "bmeasure (bstep s) < bmeasure s" if "P s" "\<not> bdone s" for s
    using bstep_live[OF live[OF that] that(2) md] by simp
  have wf: "wf {(t, s). (P s \<and> \<not> bdone s) \<and> t = bstep s}"
    by (rule wf_subset[OF wf_measure[of bmeasure]]) (auto intro: dec)
  obtain s' where s': "brun s0 = Some s'"
    using wf_while_option_Some[OF wf, of s0] step I by (auto simp: brun_def P_def)
  have Ps': "P s' \<and> bdone s'"
    using while_option_rule[of P "\<lambda>s. \<not> bdone s" bstep s0 s'] s' step I
      while_option_stop[of "\<lambda>s. \<not> bdone s" bstep s0 s'] by (auto simp: brun_def P_def)
  obtain lab seen h pts bud inc where e: "s' = (lab, seen, h, pts, bud, inc)" by (cases s')
  have "ball_post b0 pts inc"
  proof (cases "binv b0 s'")
    case True
    then have "inc = None" "h = []" using Ps' by (auto simp: e binv_def bdone_def)
    then show ?thesis using bfinal True by (simp add: e)
  next
    case False then show ?thesis using Ps' by (auto simp: P_def e)
  qed
  then show ?thesis using s' e by simp
qed

text \<open>The search only marks vertices with its own epoch, so the marks stay below it.\<close>

definition marks_le :: "bstate \<Rightarrow> bool" where
  "marks_le s \<longleftrightarrow> (case s of (lab, seen, h, pts, bud, inc) \<Rightarrow>
     length lab = N \<and> length seen = N \<and> (\<forall>v<N. seen ! v \<le> t))"

lemma fold_brelax_marks:
  "length lab = N \<Longrightarrow> length seen = N \<Longrightarrow> \<forall>v<N. seen ! v \<le> t
     \<Longrightarrow> case fold (brelax k) es (lab, seen, h) of (lab', seen', h') \<Rightarrow>
           length lab' = N \<and> length seen' = N \<and> (\<forall>v<N. seen' ! v \<le> t)"
proof (induction es arbitrary: lab seen h)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain lab1 seen1 h1 where r: "brelax k e (lab, seen, h) = (lab1, seen1, h1)"
    by (cases "brelax k e (lab, seen, h)")
  have upd: "\<forall>v<N. seen[u := t] ! v \<le> t" for u
  proof (intro allI impI)
    fix v assume "v < N"
    then show "seen[u := t] ! v \<le> t" using Cons.prems by (cases "u = v") simp_all
  qed
  have "length lab1 = N \<and> length seen1 = N \<and> (\<forall>v<N. seen1 ! v \<le> t)"
    using Cons.prems r upd by (auto simp: brelax_def Let_def split: if_splits)
  then show ?case using Cons.IH r by simp
qed

lemma bstep_marks: "marks_le s \<Longrightarrow> marks_le (bstep s)"
proof -
  assume m: "marks_le s"
  obtain lab seen h pts bud inc where s: "s = (lab, seen, h, pts, bud, inc)" by (cases s)
  obtain k v where hk: "h ! 0 = (k, v)" by (cases "h ! 0")
  have b: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v \<le> t" using m by (simp_all add: marks_le_def s)
  show ?thesis
  proof (cases "k \<noteq> lab ! v \<or> bud < mass ! v")
    case True then show ?thesis using b hk by (auto simp: marks_le_def s bstep_def)
  next
    case False
    obtain lab' seen' h' where fo: "fold (brelax k) (out_edges st v) (lab, seen, pop h) = (lab', seen', h')"
      by (cases "fold (brelax k) (out_edges st v) (lab, seen, pop h)")
    have "length lab' = N \<and> length seen' = N \<and> (\<forall>v<N. seen' ! v \<le> t)"
      using fold_brelax_marks[OF b, of k "out_edges st v" "pop h"] fo by simp
    then show ?thesis using False hk fo by (simp add: marks_le_def s bstep_def)
  qed
qed

lemma brun_marks: "brun s0 = Some s' \<Longrightarrow> marks_le s0 \<Longrightarrow> marks_le s'"
  unfolding brun_def by (rule while_option_rule[where P = marks_le]) (auto intro: bstep_marks)

text \<open>With a budget covering every admissible vertex, the search never stops early.\<close>

lemma reached_admissible:
  assumes "core_inv lab seen h" "x < N" "seen ! x = t"
  shows "x = c \<or> ok x"
proof -
  obtain p where p: "is_arc_walk A c p x" using assms unfolding core_inv_def by blast
  show ?thesis
  proof (cases p)
    case Nil then show ?thesis using p by simp
  next
    case (Cons _ _) then show ?thesis using A_walk_ok[OF p] by simp
  qed
qed

lemma bstep_full:
  assumes I: "binv b0 s" and nd: "\<not> bdone s"
    and Q: "finite Q" "c \<in> Q" "\<And>u. u < N \<Longrightarrow> ok u \<Longrightarrow> u \<in> Q" "sum (\<lambda>v. mass ! v) Q \<le> b0"
  shows "binv b0 (bstep s)"
proof -
  obtain lab seen h pts bud inc where s: "s = (lab, seen, h, pts, bud, inc)" by (cases s)
  have inc: "inc = None" using I by (simp add: s binv_def)
  have ne: "h \<noteq> []" using nd inc by (simp add: s bdone_def)
  note I' = I[unfolded s inc]
  note F = binv_facts[OF I']
  obtain k v where hk: "h ! 0 = (k, v)" by (cases "h ! 0")
  show ?thesis
  proof (cases "k = lab ! v")
    case kv: True
    have mem: "(k, v) \<in> set h" using ne hk nth_mem[of 0 h] by auto
    then have v: "v < N" "seen ! v = t" using F(5) by auto
    have C: "core_inv lab seen h" using I' by (simp add: binv_def)
    have vQ: "v \<in> Q" using reached_admissible[OF C v] Q(2,3) v(1) by blast
    have ns: "\<not> bsettled lab seen h v" using mem kv by (simp add: bsettled_def)
    have vp: "v \<notin> set (map snd pts)" using F(13) ns by auto
    have pq: "set (map snd pts) \<subseteq> Q"
    proof
      fix x assume "x \<in> set (map snd pts)"
      then have "x < N" "seen ! x = t" using F(13) by (auto simp: bsettled_def)
      then show "x \<in> Q" using reached_admissible[OF C] Q(2,3) by blast
    qed
    have sp: "sum_list (map (\<lambda>(k, x). mass ! x) pts) = sum (\<lambda>x. mass ! x) (set (map snd pts))"
    proof -
      have "sum_list (map (\<lambda>(k, x). mass ! x) pts) = sum_list (map (\<lambda>x. mass ! x) (map snd pts))"
        by (induction pts) auto
      also have "\<dots> = sum (\<lambda>x. mass ! x) (set (map snd pts))" using F(12) by (rule sum_list_distinct_conv_sum_set)
      finally show ?thesis .
    qed
    have "sum (\<lambda>x. mass ! x) (set (map snd pts)) + mass ! v \<le> sum (\<lambda>x. mass ! x) Q"
    proof -
      have "sum (\<lambda>x. mass ! x) (insert v (set (map snd pts))) \<le> sum (\<lambda>x. mass ! x) Q"
        using pq vQ Q(1) by (intro sum_mono2) auto
      then show ?thesis using vp by (simp add: add.commute)
    qed
    then have "mass ! v \<le> bud" using F(16) sp Q(4) by linarith
    then show ?thesis using bstep_settle(1)[OF I' ne hk kv] by (simp add: s inc)
  next
    case False then show ?thesis using bstep_stale(1)[OF I' ne hk False] by (simp add: s inc)
  qed
qed

theorem brun_complete:
  assumes I: "binv b0 s0" and md: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
    and Q: "finite Q" "c \<in> Q" "\<And>u. u < N \<Longrightarrow> ok u \<Longrightarrow> u \<in> Q" "sum (\<lambda>v. mass ! v) Q \<le> b0"
  shows "\<exists>s'. brun s0 = Some s' \<and> snd (snd (snd (snd (snd s')))) = None"
proof -
  obtain s' where s': "brun s0 = Some s'" using brun_post[OF I md] by blast
  have "binv b0 s'"
    using while_option_rule[of "binv b0" "\<lambda>s. \<not> bdone s" bstep s0 s'] s' I bstep_full[OF _ _ Q]
    by (auto simp: brun_def)
  then show ?thesis using s' by (auto simp: binv_def)
qed

end

end
