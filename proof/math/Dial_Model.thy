theory Dial_Model
  imports Dijkstra_Model "HOL-Library.While_Combinator"
begin

text \<open>
  The bucket closure of \<open>merge\<close> (\<open>src/mikan.cpp\<close>): a multi-source
  shortest-path pass on a graph with non-negative arc lengths. Every node starts in the
  bucket of its initial key; buckets are scanned in increasing key order, each as a stack,
  and a popped node whose key has moved on is skipped. Keys only fall, never below the level
  being scanned, so at the end every node is processed and every arc is relaxed.
\<close>

type_synonym dial_state = "int list \<times> nat list list \<times> nat"

locale dial =
  fixes K :: nat and down :: "(nat \<times> int) list list" and key0 :: "int list" and low :: int and nb :: nat
  assumes down_len: "length down = K"
    and arcs_ok: "\<And>u v l. u < K \<Longrightarrow> (v, l) \<in> set (down ! u) \<Longrightarrow> v < K \<and> 0 \<le> l"
    and key0_len: "length key0 = K"
    and key0_rng: "\<And>v. v < K \<Longrightarrow> low \<le> key0 ! v \<and> key0 ! v < low + int nb"
begin

definition carcs :: "arc list" where
  "carcs = concat (map (\<lambda>u. map (\<lambda>(v, l). (u, v, l)) (down ! u)) [0..<K])"

lemma in_carcs: "(u, v, l) \<in> set carcs \<longleftrightarrow> u < K \<and> (v, l) \<in> set (down ! u)"
  unfolding carcs_def by auto

definition bucket_of :: "int \<Rightarrow> nat" where "bucket_of k = nat (k - low)"

definition relax_arc :: "int \<Rightarrow> nat \<times> int \<Rightarrow> int list \<times> nat list list \<Rightarrow> int list \<times> nat list list" where
  "relax_arc lev = (\<lambda>(v, l) (key, bk). if lev + l < key ! v
     then (key[v := lev + l], bk[bucket_of (lev + l) := bk ! bucket_of (lev + l) @ [v]]) else (key, bk))"

definition dstep :: "dial_state \<Rightarrow> dial_state" where
  "dstep = (\<lambda>(key, bk, i). if bk ! i = [] then (key, bk, Suc i) else
     (let u = last (bk ! i); bk = bk[i := butlast (bk ! i)]; lev = low + int i in
      if key ! u \<noteq> lev then (key, bk, i)
      else case fold (relax_arc lev) (down ! u) (key, bk) of (key, bk) \<Rightarrow> (key, bk, i)))"

definition buckets0 :: "nat list list" where
  "buckets0 = fold (\<lambda>v bk. bk[bucket_of (key0 ! v) := bk ! bucket_of (key0 ! v) @ [v]]) [0..<K]
               (replicate nb [])"

definition drun :: "dial_state option" where
  "drun = while_option (\<lambda>(key, bk, i). i < nb) dstep (key0, buckets0, 0)"

text \<open>A node is processed once its key is below the level, or at the level and off the stack.\<close>

definition processed :: "int list \<Rightarrow> nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "processed key bk i v \<longleftrightarrow> key ! v < low + int i \<or> (key ! v = low + int i \<and> v \<notin> set (bk ! i))"

definition achieved :: "int list \<Rightarrow> nat \<Rightarrow> bool" where
  "achieved key v \<longleftrightarrow> (\<exists>s p. s < K \<and> is_arc_walk carcs s p v \<and> key ! v = key0 ! s + walk_weight p)"

definition relaxed :: "int list \<Rightarrow> nat \<Rightarrow> bool" where
  "relaxed key u \<longleftrightarrow> (\<forall>(v, l) \<in> set (down ! u). key ! v \<le> key ! u + l)"

definition dinv :: "dial_state \<Rightarrow> bool" where
  "dinv s \<longleftrightarrow> (case s of (key, bk, i) \<Rightarrow> length key = K \<and> length bk = nb \<and> i \<le> nb
   \<and> (\<forall>j<nb. \<forall>v \<in> set (bk ! j). v < K)
   \<and> (\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v)
   \<and> (\<forall>v<K. processed key bk i v \<longrightarrow> relaxed key v)
   \<and> (\<forall>v<K. \<not> processed key bk i v \<longrightarrow> v \<in> set (bk ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v))
   \<and> (\<forall>j<nb. \<forall>v \<in> set (bk ! j). key ! v \<le> low + int j)
   \<and> (\<forall>j<nb. distinct (bk ! j)))"

lemma bucket_of_lt: "low \<le> k \<Longrightarrow> k < low + int nb \<Longrightarrow> bucket_of k < nb"
  unfolding bucket_of_def by linarith

lemma bucket_of_eq: "low \<le> k \<Longrightarrow> low + int (bucket_of k) = k"
  unfolding bucket_of_def by simp

text \<open>Relaxing the arcs of a node \<open>u\<close> at level \<open>lev\<close>: \<open>u\<close> itself and the processed nodes keep
  their keys, and every improved node goes on the stack of its new key.\<close>

definition rinv :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> int) list \<Rightarrow> int list \<times> nat list list \<Rightarrow> bool" where
  "rinv i u dn s \<longleftrightarrow> (case s of (key, bk) \<Rightarrow> length key = K \<and> length bk = nb \<and> i < nb
   \<and> (\<forall>j<nb. \<forall>v \<in> set (bk ! j). v < K)
   \<and> (\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v)
   \<and> u < K \<and> key ! u = low + int i \<and> u \<notin> set (bk ! i)
   \<and> (\<forall>v<K. v \<noteq> u \<longrightarrow> processed key bk i v \<longrightarrow> relaxed key v)
   \<and> (\<forall>v<K. \<not> processed key bk i v \<longrightarrow> v \<in> set (bk ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v))
   \<and> (\<forall>j<nb. \<forall>v \<in> set (bk ! j). key ! v \<le> low + int j)
   \<and> (\<forall>j<nb. distinct (bk ! j))
   \<and> (\<forall>(v, l) \<in> set dn. key ! v \<le> key ! u + l)
   \<and> set dn \<subseteq> set (down ! u))"

lemma relax_rinv:
  assumes J: "rinv i u dn s" and a: "(v, l) \<in> set (down ! u)"
  shows "rinv i u (dn @ [(v, l)]) (relax_arc (low + int i) (v, l) s)"
proof -
  obtain key bk where s: "s = (key, bk)" by (cases s)
  define lev where "lev = low + int i"
  have J': "length key = K" "length bk = nb" "i < nb" "\<forall>j<nb. \<forall>v \<in> set (bk ! j). v < K"
    "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v"
    "u < K" "key ! u = lev" "u \<notin> set (bk ! i)"
    "\<forall>v<K. v \<noteq> u \<longrightarrow> processed key bk i v \<longrightarrow> relaxed key v"
    "\<forall>v<K. \<not> processed key bk i v \<longrightarrow> v \<in> set (bk ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
    "\<forall>j<nb. \<forall>v \<in> set (bk ! j). key ! v \<le> low + int j" "\<forall>j<nb. distinct (bk ! j)"
    "\<forall>(v, l) \<in> set dn. key ! v \<le> key ! u + l" "set dn \<subseteq> set (down ! u)"
    using J unfolding rinv_def s lev_def by auto
  have vK: "v < K" "0 \<le> l" using arcs_ok[OF J'(6) a] by auto
  show ?thesis
  proof (cases "lev + l < key ! v")
    case False
    then have r: "relax_arc (low + int i) (v, l) s = s" by (simp add: relax_arc_def s lev_def)
    have kvl: "key ! v \<le> key ! u + l" using False J'(7) by simp
    have new: "\<forall>(x, l') \<in> set (dn @ [(v, l)]). key ! x \<le> key ! u + l'" using J'(13) kvl by auto
    have sub: "set (dn @ [(v, l)]) \<subseteq> set (down ! u)" using J'(14) a by simp
    have "rinv i u (dn @ [(v, l)]) (key, bk)"
      unfolding rinv_def prod.case using J'(1-12) new sub J'(7) by (simp only: lev_def) blast
    then show ?thesis using r s by simp
  next
    case True
    define nk where "nk = lev + l"
    define b where "b = bucket_of nk"
    define key' where "key' = key[v := nk]"
    define bk' where "bk' = bk[b := bk ! b @ [v]]"
    have r: "relax_arc (low + int i) (v, l) s = (key', bk')"
      using True by (simp add: relax_arc_def s lev_def nk_def b_def key'_def bk'_def)
    have vu: "v \<noteq> u" using True J'(7) vK(2) by auto
    have kv: "low \<le> key ! v" "key ! v \<le> key0 ! v" using J'(5) vK(1) by auto
    have nk: "lev \<le> nk" "nk < key ! v" "low \<le> nk" using True vK(2) J'(3) by (simp_all add: nk_def lev_def)
    have bn: "b < nb" using bucket_of_lt[OF nk(3)] nk(2) kv(2) key0_rng[OF vK(1)] by (simp add: b_def)
    have ib: "i \<le> b" using nk(1) by (simp add: b_def bucket_of_def lev_def)
    have lb: "low + int b = nk" using bucket_of_eq[OF nk(3)] by (simp add: b_def)
    have k'x: "key' ! x = key ! x" if "x \<noteq> v" for x using that by (simp add: key'_def)
    have k'v: "key' ! v = nk" using vK(1) J'(1) by (simp add: key'_def)
    have bk'j: "bk' ! j = bk ! j" if "j \<noteq> b" for j using that by (simp add: bk'_def)
    have bk'b: "bk' ! b = bk ! b @ [v]" using bn J'(2) by (simp add: bk'_def)
    have vnb: "v \<notin> set (bk ! b)"
    proof
      assume "v \<in> set (bk ! b)"
      then have "key ! v \<le> nk" using J'(11) bn lb by auto
      then show False using nk(2) by simp
    qed
    have ach: "achieved key' v"
    proof -
      obtain s0 p where p: "s0 < K" "is_arc_walk carcs s0 p u" "key ! u = key0 ! s0 + walk_weight p"
        using J'(5) J'(6) unfolding achieved_def by blast
      have "(u, v, l) \<in> set carcs" using J'(6) a by (simp add: in_carcs)
      then have w: "is_arc_walk carcs s0 (p @ [(u, v, l)]) v" using p(2) by (simp add: walk_snoc_iff)
      have wt: "walk_weight (p @ [(u, v, l)]) = walk_weight p + l" by (simp add: walk_weight_def)
      have "key' ! v = key0 ! s0 + walk_weight (p @ [(u, v, l)])" using wt p(3) J'(7) k'v by (simp add: nk_def)
      then show ?thesis unfolding achieved_def using p(1) w by blast
    qed
    have proc: "processed key' bk' i x \<longleftrightarrow> processed key bk i x" if "x \<noteq> v" for x
    proof -
      have "x \<in> set (bk' ! i) \<longleftrightarrow> x \<in> set (bk ! i)" using that by (cases "i = b") (simp_all add: bk'j bk'b)
      then show ?thesis using that by (simp add: processed_def k'x)
    qed
    have proc_v: "\<not> processed key' bk' i v"
    proof (cases "i = b")
      case True then show ?thesis using lb k'v bk'b by (simp add: processed_def)
    next
      case False then show ?thesis using nk(1) lb ib k'v by (simp add: processed_def lev_def)
    qed
    have "rinv i u (dn @ [(v, l)]) (key', bk')"
      unfolding rinv_def prod.case
    proof (intro conjI)
      show "length key' = K" "length bk' = nb" "i < nb" using J'(1-3) by (simp_all add: key'_def bk'_def)
      show "\<forall>j<nb. \<forall>x \<in> set (bk' ! j). x < K"
      proof (intro allI impI ballI)
        fix j x assume j: "j < nb" and x: "x \<in> set (bk' ! j)"
        show "x < K"
        proof (cases "j = b")
          case True then show ?thesis using x bk'b J'(4) bn vK(1) by auto
        next
          case False then show ?thesis using x bk'j J'(4) j by auto
        qed
      qed
      show "\<forall>x<K. low \<le> key' ! x \<and> key' ! x \<le> key0 ! x \<and> achieved key' x"
      proof (intro allI impI)
        fix x assume x: "x < K"
        show "low \<le> key' ! x \<and> key' ! x \<le> key0 ! x \<and> achieved key' x"
        proof (cases "x = v")
          case True then show ?thesis using k'v nk kv ach by simp
        next
          case False
          have "achieved key x" using J'(5) x by simp
          then have "achieved key' x" using False by (simp add: achieved_def k'x)
          then show ?thesis using J'(5) x False k'x by simp
        qed
      qed
      show "u < K" "key' ! u = low + int i" using J'(6,7) vu k'x by (simp_all add: lev_def)
      show "u \<notin> set (bk' ! i)" using J'(8) vu by (cases "i = b") (simp_all add: bk'j bk'b)
      show "\<forall>x<K. x \<noteq> u \<longrightarrow> processed key' bk' i x \<longrightarrow> relaxed key' x"
      proof (intro allI impI)
        fix x assume x: "x < K" "x \<noteq> u" "processed key' bk' i x"
        have xv: "x \<noteq> v" using proc_v x(3) by auto
        have "relaxed key x" using J'(9) x proc[OF xv] by simp
        have mono: "key' ! w \<le> key ! w" for w using k'x k'v nk(2) by (cases "w = v") auto
        show "relaxed key' x"
          unfolding relaxed_def
        proof (intro ballI, clarify)
          fix w l' assume "(w, l') \<in> set (down ! x)"
          then have "key ! w \<le> key ! x + l'" using \<open>relaxed key x\<close> unfolding relaxed_def by auto
          then show "key' ! w \<le> key' ! x + l'" using mono[of w] k'x[OF xv] by simp
        qed
      qed
      show "\<forall>x<K. \<not> processed key' bk' i x \<longrightarrow> x \<in> set (bk' ! bucket_of (key' ! x)) \<and> i \<le> bucket_of (key' ! x)"
      proof (intro allI impI)
        fix x assume x: "x < K" "\<not> processed key' bk' i x"
        show "x \<in> set (bk' ! bucket_of (key' ! x)) \<and> i \<le> bucket_of (key' ! x)"
        proof (cases "x = v")
          case True then show ?thesis using k'v bk'b ib by (simp add: b_def)
        next
          case False
          then have "x \<in> set (bk ! bucket_of (key ! x)) \<and> i \<le> bucket_of (key ! x)" using J'(10) x proc by simp
          then show ?thesis using False k'x bk'j bk'b by (cases "bucket_of (key ! x) = b") simp_all
        qed
      qed
      show "\<forall>j<nb. \<forall>x \<in> set (bk' ! j). key' ! x \<le> low + int j"
      proof (intro allI impI ballI)
        fix j x assume j: "j < nb" and x: "x \<in> set (bk' ! j)"
        show "key' ! x \<le> low + int j"
        proof (cases "x = v")
          case True
          show ?thesis
          proof (cases "j = b")
            case True then show ?thesis using k'v lb \<open>x = v\<close> by simp
          next
            case False
            then have "v \<in> set (bk ! j)" using x \<open>x = v\<close> bk'j by simp
            then have "key ! v \<le> low + int j" using J'(11) j by auto
            then show ?thesis using \<open>x = v\<close> k'v nk(2) by simp
          qed
        next
          case False
          then have "x \<in> set (bk ! j)" using x by (cases "j = b") (simp_all add: bk'j bk'b)
          then show ?thesis using J'(11) j False k'x by auto
        qed
      qed
      show "\<forall>j<nb. distinct (bk' ! j)"
      proof (intro allI impI)
        fix j assume j: "j < nb"
        show "distinct (bk' ! j)"
        proof (cases "j = b")
          case True then show ?thesis using bk'b J'(12) bn vnb by simp
        next
          case False then show ?thesis using bk'j J'(12) j by simp
        qed
      qed
      show "\<forall>(x, l') \<in> set (dn @ [(v, l)]). key' ! x \<le> key' ! u + l'"
      proof (intro ballI, clarify)
        fix x l' assume "(x, l') \<in> set (dn @ [(v, l)])"
        then consider "(x, l') \<in> set dn" | "x = v" "l' = l" by auto
        then show "key' ! x \<le> key' ! u + l'"
        proof cases
          case 1
          then have "key ! x \<le> key ! u + l'" using J'(13) by auto
          then show ?thesis using vu k'x k'v nk(2) by (cases "x = v") simp_all
        next
          case 2 then show ?thesis using k'v vu k'x J'(7) by (simp add: nk_def)
        qed
      qed
      show "set (dn @ [(v, l)]) \<subseteq> set (down ! u)" using J'(14) a by simp
    qed
    then show ?thesis using r by simp
  qed
qed

lemma fold_relax_rinv:
  "rinv i u dn s \<Longrightarrow> set es \<subseteq> set (down ! u) \<Longrightarrow> rinv i u (dn @ es) (fold (relax_arc (low + int i)) es s)"
proof (induction es arbitrary: dn s)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain v l where e: "e = (v, l)" by (cases e)
  have "rinv i u (dn @ [e]) (relax_arc (low + int i) e s)"
    using relax_rinv[OF Cons.prems(1)] Cons.prems(2) e by auto
  then show ?case using Cons.IH[of "dn @ [e]"] Cons.prems(2) by simp
qed

lemma butlast_mem: "distinct xs \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<noteq> last xs \<Longrightarrow> x \<in> set (butlast xs)"
  by (induction xs) (auto split: if_splits)

lemma last_notin_butlast: "distinct xs \<Longrightarrow> xs \<noteq> [] \<Longrightarrow> last xs \<notin> set (butlast xs)"
  by (induction xs) auto

lemma dstep_inv:
  assumes I: "dinv (key, bk, i)" and i: "i < nb"
  shows "dinv (dstep (key, bk, i))"
proof -
  have I': "length key = K" "length bk = nb" "\<forall>j<nb. \<forall>v \<in> set (bk ! j). v < K"
    "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v"
    "\<forall>v<K. processed key bk i v \<longrightarrow> relaxed key v"
    "\<forall>v<K. \<not> processed key bk i v \<longrightarrow> v \<in> set (bk ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
    "\<forall>j<nb. \<forall>v \<in> set (bk ! j). key ! v \<le> low + int j" "\<forall>j<nb. distinct (bk ! j)"
    using I unfolding dinv_def by auto
  show ?thesis
  proof (cases "bk ! i = []")
    case True
    have ds: "dstep (key, bk, i) = (key, bk, Suc i)" using True by (simp add: dstep_def)
    have pr: "processed key bk (Suc i) v \<longleftrightarrow> processed key bk i v" if "v < K" for v
    proof
      assume p: "processed key bk (Suc i) v"
      show "processed key bk i v"
      proof (cases "key ! v < low + int i \<or> key ! v = low + int i")
        case True then show ?thesis using \<open>bk ! i = []\<close> by (auto simp: processed_def)
      next
        case False
        then have "\<not> processed key bk i v" by (auto simp: processed_def)
        then have "v \<in> set (bk ! bucket_of (key ! v))" using I'(6) that by blast
        moreover have kv: "key ! v = low + int (Suc i)" using p False by (auto simp: processed_def)
        moreover have "bucket_of (key ! v) = Suc i" using kv by (simp add: bucket_of_def)
        ultimately show ?thesis using p kv by (simp add: processed_def)
      qed
    next
      assume "processed key bk i v" then show "processed key bk (Suc i) v"
        by (auto simp: processed_def)
    qed
    show ?thesis unfolding ds dinv_def prod.case
    proof (intro conjI)
      show "length key = K" "length bk = nb" "Suc i \<le> nb" using I'(1,2) i by simp_all
      show "\<forall>j<nb. \<forall>v \<in> set (bk ! j). v < K" by (rule I'(3))
      show "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v" by (rule I'(4))
      show "\<forall>v<K. processed key bk (Suc i) v \<longrightarrow> relaxed key v" using I'(5) pr by blast
      show "\<forall>v<K. \<not> processed key bk (Suc i) v \<longrightarrow> v \<in> set (bk ! bucket_of (key ! v)) \<and> Suc i \<le> bucket_of (key ! v)"
      proof (intro allI impI)
        fix v assume v: "v < K" "\<not> processed key bk (Suc i) v"
        then have "\<not> processed key bk i v" using pr by blast
        then have m: "v \<in> set (bk ! bucket_of (key ! v))" "i \<le> bucket_of (key ! v)" using I'(6) v(1) by blast+
        have "low + int (Suc i) \<le> key ! v" using v(2) by (auto simp: processed_def)
        then have "Suc i \<le> bucket_of (key ! v)" by (simp add: bucket_of_def)
        then show "v \<in> set (bk ! bucket_of (key ! v)) \<and> Suc i \<le> bucket_of (key ! v)" using m by simp
      qed
      show "\<forall>j<nb. \<forall>v \<in> set (bk ! j). key ! v \<le> low + int j" by (rule I'(7))
      show "\<forall>j<nb. distinct (bk ! j)" by (rule I'(8))
    qed
  next
    case ne: False
    define u where "u = last (bk ! i)"
    define bk1 where "bk1 = bk[i := butlast (bk ! i)]"
    define lev where "lev = low + int i"
    have uin: "u \<in> set (bk ! i)" using ne by (simp add: u_def)
    have uK: "u < K" using I'(3) i uin by auto
    have ul: "key ! u \<le> lev" using I'(7) i uin by (auto simp: lev_def)
    have b1i: "bk1 ! i = butlast (bk ! i)" using i I'(2) by (simp add: bk1_def)
    have b1j: "bk1 ! j = bk ! j" if "j \<noteq> i" for j using that by (simp add: bk1_def)
    have unot: "u \<notin> set (bk1 ! i)" using last_notin_butlast[OF _ ne] I'(8) i by (simp add: b1i u_def)
    have keep: "v \<in> set (bk1 ! i) \<longleftrightarrow> v \<in> set (bk ! i)" if "v \<noteq> u" for v
      using butlast_mem[of "bk ! i" v] in_set_butlastD[of v "bk ! i"] I'(8) i that by (auto simp: b1i u_def)
    have b1: "length bk1 = nb" "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). v < K" "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). key ! v \<le> low + int j"
      "\<forall>j<nb. distinct (bk1 ! j)"
      using I'(2,3,7,8) i by (auto simp: bk1_def nth_list_update dest: in_set_butlastD intro: distinct_butlast)
    have pr: "processed key bk1 i v \<longleftrightarrow> processed key bk i v" if "v \<noteq> u" for v
      using keep[OF that] by (simp add: processed_def)
    have unp: "\<not> processed key bk1 i v \<Longrightarrow> v \<in> set (bk1 ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
      if "v < K" "v \<noteq> u" for v
    proof -
      assume np: "\<not> processed key bk1 i v"
      then have m: "v \<in> set (bk ! bucket_of (key ! v))" "i \<le> bucket_of (key ! v)" using pr[OF that(2)] I'(6) that(1) by blast+
      show ?thesis
      proof (cases "bucket_of (key ! v) = i")
        case True then show ?thesis using m keep[OF that(2)] by simp
      next
        case False then show ?thesis using m b1j by simp
      qed
    qed
    show ?thesis
    proof (cases "key ! u = lev")
      case False
      have ds: "dstep (key, bk, i) = (key, bk1, i)" using ne False by (simp add: dstep_def u_def bk1_def lev_def Let_def)
      have up: "processed key bk1 i u" "processed key bk i u" using False ul by (auto simp: processed_def lev_def)
      have prall: "processed key bk1 i v \<longleftrightarrow> processed key bk i v" for v using pr up by (cases "v = u") auto
      show ?thesis unfolding ds dinv_def prod.case
      proof (intro conjI)
        show "length key = K" "length bk1 = nb" "i \<le> nb" using I'(1) b1(1) i by simp_all
        show "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). v < K" by (rule b1(2))
        show "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v" by (rule I'(4))
        show "\<forall>v<K. processed key bk1 i v \<longrightarrow> relaxed key v" using I'(5) prall by blast
        show "\<forall>v<K. \<not> processed key bk1 i v \<longrightarrow> v \<in> set (bk1 ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
          using unp up(1) by blast
        show "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). key ! v \<le> low + int j" by (rule b1(3))
        show "\<forall>j<nb. distinct (bk1 ! j)" by (rule b1(4))
      qed
    next
      case True
      obtain key' bk' where fo: "fold (relax_arc lev) (down ! u) (key, bk1) = (key', bk')"
        by (cases "fold (relax_arc lev) (down ! u) (key, bk1)")
      have ds: "dstep (key, bk, i) = (key', bk', i)" using ne True fo by (simp add: dstep_def u_def bk1_def lev_def Let_def)
      have R0: "rinv i u [] (key, bk1)"
        unfolding rinv_def prod.case
      proof (intro conjI)
        show "length key = K" "length bk1 = nb" "i < nb" using I'(1) b1(1) i by simp_all
        show "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). v < K" by (rule b1(2))
        show "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v" by (rule I'(4))
        show "u < K" "key ! u = low + int i" "u \<notin> set (bk1 ! i)" using uK True unot by (simp_all add: lev_def)
        show "\<forall>v<K. v \<noteq> u \<longrightarrow> processed key bk1 i v \<longrightarrow> relaxed key v" using I'(5) pr by blast
        show "\<forall>v<K. \<not> processed key bk1 i v \<longrightarrow> v \<in> set (bk1 ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
        proof (intro allI impI)
          fix v assume v: "v < K" "\<not> processed key bk1 i v"
          have "v \<noteq> u" using v(2) True unot by (auto simp: processed_def lev_def)
          then show "v \<in> set (bk1 ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)" using unp v by blast
        qed
        show "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). key ! v \<le> low + int j" by (rule b1(3))
        show "\<forall>j<nb. distinct (bk1 ! j)" by (rule b1(4))
      qed simp_all
      have R: "rinv i u (down ! u) (key', bk')"
        using fold_relax_rinv[OF R0, of "down ! u"] fo by (simp add: lev_def)
      have R': "length key' = K" "length bk' = nb" "\<forall>j<nb. \<forall>v \<in> set (bk' ! j). v < K"
        "\<forall>v<K. low \<le> key' ! v \<and> key' ! v \<le> key0 ! v \<and> achieved key' v"
        "u < K" "key' ! u = low + int i" "u \<notin> set (bk' ! i)"
        "\<forall>v<K. v \<noteq> u \<longrightarrow> processed key' bk' i v \<longrightarrow> relaxed key' v"
        "\<forall>v<K. \<not> processed key' bk' i v \<longrightarrow> v \<in> set (bk' ! bucket_of (key' ! v)) \<and> i \<le> bucket_of (key' ! v)"
        "\<forall>j<nb. \<forall>v \<in> set (bk' ! j). key' ! v \<le> low + int j" "\<forall>j<nb. distinct (bk' ! j)"
        "\<forall>(v, l) \<in> set (down ! u). key' ! v \<le> key' ! u + l"
        using R unfolding rinv_def by auto
      have ru: "relaxed key' u" using R'(12) by (simp add: relaxed_def)
      show ?thesis unfolding ds dinv_def prod.case
      proof (intro conjI)
        show "length key' = K" "length bk' = nb" "i \<le> nb" using R'(1,2) i by simp_all
        show "\<forall>j<nb. \<forall>v \<in> set (bk' ! j). v < K" by (rule R'(3))
        show "\<forall>v<K. low \<le> key' ! v \<and> key' ! v \<le> key0 ! v \<and> achieved key' v" by (rule R'(4))
        show "\<forall>v<K. processed key' bk' i v \<longrightarrow> relaxed key' v" using R'(8) ru by blast
        show "\<forall>v<K. \<not> processed key' bk' i v \<longrightarrow> v \<in> set (bk' ! bucket_of (key' ! v)) \<and> i \<le> bucket_of (key' ! v)"
          by (rule R'(9))
        show "\<forall>j<nb. \<forall>v \<in> set (bk' ! j). key' ! v \<le> low + int j" by (rule R'(10))
        show "\<forall>j<nb. distinct (bk' ! j)" by (rule R'(11))
      qed
    qed
  qed
qed

subsection \<open>Termination and result\<close>

definition entries :: "nat list list \<Rightarrow> nat" where
  "entries bk = sum_list (map length bk)"

definition dmeasure :: "dial_state \<Rightarrow> nat" where
  "dmeasure s = (case s of (key, bk, i) \<Rightarrow>
     entries bk + 2 * sum (\<lambda>v. length (down ! v)) {v. v < K \<and> \<not> processed key bk i v} + (nb - i))"

lemma entries_upd: "j < length bk \<Longrightarrow> entries (bk[j := xs]) + length (bk ! j) = entries bk + length xs"
proof (induction bk arbitrary: j)
  case Nil then show ?case by simp
next
  case (Cons b bk) then show ?case by (cases j) (auto simp: entries_def)
qed

lemma relax_step_facts:
  assumes J: "rinv i u dn s" and a: "(v, l) \<in> set (down ! u)"
  shows "entries (snd (relax_arc (low + int i) (v, l) s)) \<le> Suc (entries (snd s))"
    "\<forall>x<K. processed (fst (relax_arc (low + int i) (v, l) s)) (snd (relax_arc (low + int i) (v, l) s)) i x
             \<longleftrightarrow> processed (fst s) (snd s) i x"
proof -
  obtain key bk where s: "s = (key, bk)" by (cases s)
  have J': "length key = K" "length bk = nb" "i < nb" "u < K" "key ! u = low + int i"
    "\<forall>j<nb. \<forall>v \<in> set (bk ! j). key ! v \<le> low + int j" "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v"
    using J unfolding rinv_def s by auto
  have vK: "v < K" "0 \<le> l" using arcs_ok[OF J'(4) a] by auto
  show "entries (snd (relax_arc (low + int i) (v, l) s)) \<le> Suc (entries (snd s))"
  proof (cases "low + int i + l < key ! v")
    case True
    have nk: "low \<le> low + int i + l" "low + int i + l < key ! v" using True vK(2) by simp_all
    have b: "bucket_of (low + int i + l) < nb"
      using bucket_of_lt[OF nk(1)] nk(2) J'(7) vK(1) key0_rng[OF vK(1)] by fastforce
    then show ?thesis
      using True entries_upd[of "bucket_of (low + int i + l)" bk "bk ! bucket_of (low + int i + l) @ [v]"] J'(2)
      by (simp add: relax_arc_def s)
  qed (simp add: relax_arc_def s)
  show "\<forall>x<K. processed (fst (relax_arc (low + int i) (v, l) s)) (snd (relax_arc (low + int i) (v, l) s)) i x
             \<longleftrightarrow> processed (fst s) (snd s) i x"
  proof (cases "low + int i + l < key ! v")
    case False then show ?thesis by (simp add: relax_arc_def s)
  next
    case True
    define nk where "nk = low + int i + l"
    define b where "b = bucket_of nk"
    have np: "\<not> processed key bk i v" using True vK(2) by (auto simp: processed_def)
    have bb: "low + int b = nk" using vK(2) J'(3) by (simp add: b_def nk_def bucket_of_def)
    have ib: "i \<le> b" using vK(2) by (simp add: b_def nk_def bucket_of_def)
    have b: "b < nb" using bucket_of_lt[of nk] True vK J'(7) key0_rng[OF vK(1)] by (fastforce simp: b_def nk_def)
    show ?thesis
    proof (intro allI impI)
      fix x assume x: "x < K"
      show "processed (fst (relax_arc (low + int i) (v, l) s)) (snd (relax_arc (low + int i) (v, l) s)) i x
             \<longleftrightarrow> processed (fst s) (snd s) i x"
      proof (cases "x = v")
        case True
        have "\<not> processed (key[v := nk]) (bk[b := bk ! b @ [v]]) i v"
          using vK(1) J'(1,2) b bb ib by (cases "i = b") (auto simp: processed_def nk_def)
        then show ?thesis using \<open>low + int i + l < key ! v\<close> np True
          by (simp add: relax_arc_def s nk_def b_def)
      next
        case False
        have bl: "b < length bk" using b J'(2) by simp
        have "x \<in> set (bk[b := bk ! b @ [v]] ! i) \<longleftrightarrow> x \<in> set (bk ! i)"
          using False bl by (cases "i = b") (auto simp: nth_list_update)
        then show ?thesis using \<open>low + int i + l < key ! v\<close> False
          by (simp add: relax_arc_def s processed_def nk_def b_def)
      qed
    qed
  qed
qed

lemma fold_relax_facts:
  "rinv i u dn s \<Longrightarrow> set es \<subseteq> set (down ! u)
   \<Longrightarrow> entries (snd (fold (relax_arc (low + int i)) es s)) \<le> entries (snd s) + length es
     \<and> (\<forall>x<K. processed (fst (fold (relax_arc (low + int i)) es s)) (snd (fold (relax_arc (low + int i)) es s)) i x
             \<longleftrightarrow> processed (fst s) (snd s) i x)"
proof (induction es arbitrary: dn s)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain v l where e: "e = (v, l)" by (cases e)
  have a: "(v, l) \<in> set (down ! u)" using Cons.prems(2) e by simp
  note f = relax_step_facts[OF Cons.prems(1) a]
  have J: "rinv i u (dn @ [e]) (relax_arc (low + int i) e s)"
    using relax_rinv[OF Cons.prems(1) a] e by simp
  show ?case using Cons.IH[OF J] Cons.prems(2) f e by auto
qed

lemma finite_unproc: "finite {v. v < K \<and> \<not> processed key bk i v}" by simp

definition step_work :: "dial_state \<Rightarrow> nat" where
  "step_work s = (case s of (key,bk,i) \<Rightarrow> Suc
    (if bk!i = [] then 0 else let u = last (bk!i) in
       if key!u = low + int i then length (down!u) else 0))"

definition unscanned where
  "unscanned = (\<lambda>(key,bk,i). sum (\<lambda>v. length (down!v)) {v. v<K \<and> \<not> processed key bk i v})"

lemma dstep_charges:
  assumes I: "dinv (key, bk, i)" and i: "i < nb"
  shows "step_work (key,bk,i) + dmeasure (dstep (key, bk, i)) \<le> dmeasure (key, bk, i) \<and>
     (step_work (key,bk,i) - 1) + unscanned (dstep (key,bk,i)) \<le> unscanned (key,bk,i)"
proof -
  have I': "length key = K" "length bk = nb" "\<forall>j<nb. \<forall>v \<in> set (bk ! j). v < K"
    "\<forall>v<K. processed key bk i v \<longrightarrow> relaxed key v"
    "\<forall>v<K. \<not> processed key bk i v \<longrightarrow> v \<in> set (bk ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
    "\<forall>j<nb. \<forall>v \<in> set (bk ! j). key ! v \<le> low + int j" "\<forall>j<nb. distinct (bk ! j)"
    "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v"
    using I unfolding dinv_def by auto
  show ?thesis
  proof (cases "bk ! i = []")
    case True
    have ds: "dstep (key, bk, i) = (key, bk, Suc i)" using True by (simp add: dstep_def)
    have "{v. v < K \<and> \<not> processed key bk (Suc i) v} \<subseteq> {v. v < K \<and> \<not> processed key bk i v}"
      by (auto simp: processed_def)
    then have "sum (\<lambda>v. length (down ! v)) {v. v < K \<and> \<not> processed key bk (Suc i) v}
        \<le> sum (\<lambda>v. length (down ! v)) {v. v < K \<and> \<not> processed key bk i v}" by (intro sum_mono2) simp_all
    then show ?thesis using i True by (simp add: ds unscanned_def dmeasure_def step_work_def; arith)
  next
    case ne: False
    define u where "u = last (bk ! i)"
    define bk1 where "bk1 = bk[i := butlast (bk ! i)]"
    define lev where "lev = low + int i"
    have uin: "u \<in> set (bk ! i)" using ne by (simp add: u_def)
    have uK: "u < K" using I'(3) i uin by auto
    have ul: "key ! u \<le> lev" using I'(6) i uin by (auto simp: lev_def)
    have b1i: "bk1 ! i = butlast (bk ! i)" using i I'(2) by (simp add: bk1_def)
    have l0: "0 < length (bk ! i)" using ne by simp
    have eu: "entries bk1 + length (bk ! i) = entries bk + length (butlast (bk ! i))"
      using entries_upd[of i bk "butlast (bk ! i)"] i I'(2) by (simp add: bk1_def)
    have "length (butlast (bk ! i)) + 1 = length (bk ! i)" using l0 by simp
    then have ent: "entries bk1 + 1 = entries bk" using eu by linarith
    have unot: "u \<notin> set (bk1 ! i)" using last_notin_butlast[OF _ ne] I'(7) i by (simp add: b1i u_def)
    have keep: "v \<in> set (bk1 ! i) \<longleftrightarrow> v \<in> set (bk ! i)" if "v \<noteq> u" for v
      using butlast_mem[of "bk ! i" v] in_set_butlastD[of v "bk ! i"] I'(7) i that by (auto simp: b1i u_def)
    have pr: "processed key bk1 i v \<longleftrightarrow> processed key bk i v" if "v \<noteq> u" for v
      using keep[OF that] by (simp add: processed_def)
    show ?thesis
    proof (cases "key ! u = lev")
      case False
      have ds: "dstep (key, bk, i) = (key, bk1, i)" using ne False by (simp add: dstep_def u_def bk1_def lev_def Let_def)
      have pu: "processed key bk1 i u \<longleftrightarrow> processed key bk i u" using False ul by (auto simp: processed_def lev_def)
      have all: "processed key bk1 i v \<longleftrightarrow> processed key bk i v" for v
        using pu pr[of v] by (cases "v = u") simp_all
      then have "{v. v < K \<and> \<not> processed key bk1 i v} = {v. v < K \<and> \<not> processed key bk i v}"
        by simp
      then show ?thesis using ent ne False by (simp add: ds unscanned_def dmeasure_def step_work_def u_def lev_def Let_def)
    next
      case True
      obtain key' bk' where fo: "fold (relax_arc lev) (down ! u) (key, bk1) = (key', bk')"
        by (cases "fold (relax_arc lev) (down ! u) (key, bk1)")
      have ds: "dstep (key, bk, i) = (key', bk', i)" using ne True fo by (simp add: dstep_def u_def bk1_def lev_def Let_def)
      have R0: "rinv i u [] (key, bk1)"
      proof -
        have b1: "length bk1 = nb" "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). v < K" "\<forall>j<nb. \<forall>v \<in> set (bk1 ! j). key ! v \<le> low + int j"
          "\<forall>j<nb. distinct (bk1 ! j)"
          using I'(2,3,6,7) i by (auto simp: bk1_def nth_list_update dest: in_set_butlastD intro: distinct_butlast)
        have unp: "v \<in> set (bk1 ! bucket_of (key ! v)) \<and> i \<le> bucket_of (key ! v)"
          if "v < K" "\<not> processed key bk1 i v" for v
        proof -
          have vu: "v \<noteq> u" using that(2) True unot by (auto simp: processed_def lev_def)
          then have m: "v \<in> set (bk ! bucket_of (key ! v))" "i \<le> bucket_of (key ! v)" using pr[OF vu] I'(5) that by blast+
          show ?thesis
          proof (cases "bucket_of (key ! v) = i")
            case True then show ?thesis using m keep[OF vu] by simp
          next
            case False then show ?thesis using m by (simp add: bk1_def)
          qed
        qed
        show ?thesis unfolding rinv_def prod.case
          using I'(1,8) b1 i uK True unot I'(4) pr unp by (simp add: lev_def)
      qed
      note ff = fold_relax_facts[OF R0, of "down ! u"]
      have e1: "entries bk' \<le> entries bk1 + length (down ! u)" using ff fo by (simp add: lev_def)
      have pf: "\<forall>x<K. processed key' bk' i x \<longleftrightarrow> processed key bk1 i x" using ff fo by (simp add: lev_def)
      have pu: "processed key bk1 i u" "\<not> processed key bk i u" using True unot uin by (auto simp: processed_def lev_def)
      have pt: "\<not> processed key' bk' i x \<longleftrightarrow> \<not> processed key bk i x \<and> x \<noteq> u" if "x < K" for x
      proof (cases "x = u")
        case True then show ?thesis using pf that pu(1) by simp
      next
        case False then show ?thesis using pf that pr[OF False] by simp
      qed
      have sets: "{v. v < K \<and> \<not> processed key' bk' i v} = {v. v < K \<and> \<not> processed key bk i v} - {u}"
        using pt by auto
      have "sum (\<lambda>v. length (down ! v)) {v. v < K \<and> \<not> processed key' bk' i v} + length (down ! u)
          = sum (\<lambda>v. length (down ! v)) {v. v < K \<and> \<not> processed key bk i v}"
      proof -
        have mem: "u \<in> {v. v < K \<and> \<not> processed key bk i v}" using pu(2) uK by simp
        have "sum (\<lambda>v. length (down ! v)) {v. v < K \<and> \<not> processed key bk i v}
            = length (down ! u) + sum (\<lambda>v. length (down ! v)) ({v. v < K \<and> \<not> processed key bk i v} - {u})"
          by (rule sum.remove[OF finite_unproc mem])
        then show ?thesis unfolding sets by simp
      qed
      then show ?thesis using e1 ent ne True by (simp add: ds unscanned_def dmeasure_def step_work_def u_def lev_def Let_def; arith)
    qed
  qed
qed

lemmas dstep_work = dstep_charges[THEN conjunct1]
lemmas dstep_unscanned = dstep_charges[THEN conjunct2]

lemma dstep_measure:
  assumes "dinv (key,bk,i)" "i < nb"
  shows "dmeasure (dstep (key,bk,i)) < dmeasure (key,bk,i)"
  using dstep_work[OF assms] by (simp add: step_work_def)

definition push0 :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list list" where
  "push0 v bk = bk[bucket_of (key0 ! v) := bk ! bucket_of (key0 ! v) @ [v]]"

lemma buckets0_alt: "buckets0 = fold push0 [0..<K] (replicate nb [])"
  unfolding buckets0_def push0_def ..

lemma fold_push0:
  "length b = nb \<Longrightarrow> (\<forall>v \<in> set xs. v < K) \<Longrightarrow> distinct xs
   \<Longrightarrow> (\<forall>j<nb. distinct (b ! j) \<and> set (b ! j) \<inter> set xs = {})
   \<Longrightarrow> length (fold push0 xs b) = nb
     \<and> (\<forall>j<nb. distinct (fold push0 xs b ! j)
            \<and> set (fold push0 xs b ! j) = set (b ! j) \<union> {v \<in> set xs. bucket_of (key0 ! v) = j})"
proof (induction xs arbitrary: b)
  case Nil then show ?case by simp
next
  case (Cons v xs)
  have vK: "v < K" using Cons.prems(2) by simp
  have bv: "bucket_of (key0 ! v) < nb" using bucket_of_lt key0_rng[OF vK] by auto
  define b1 where "b1 = push0 v b"
  have l1: "length b1 = nb" using Cons.prems(1) by (simp add: b1_def push0_def)
  have bj: "b1 ! j = (if j = bucket_of (key0 ! v) then b ! j @ [v] else b ! j)" if "j < nb" for j
    using that Cons.prems(1) by (simp add: b1_def push0_def nth_list_update)
  have vb: "v \<notin> set (b ! j)" if "j < nb" for j using Cons.prems(4) that by auto
  have vx: "v \<notin> set xs" using Cons.prems(3) by simp
  have pre: "\<forall>j<nb. distinct (b1 ! j) \<and> set (b1 ! j) \<inter> set xs = {}"
    using Cons.prems(3,4) bj vb vx by auto
  have IH: "length (fold push0 xs b1) = nb
     \<and> (\<forall>j<nb. distinct (fold push0 xs b1 ! j)
            \<and> set (fold push0 xs b1 ! j) = set (b1 ! j) \<union> {v \<in> set xs. bucket_of (key0 ! v) = j})"
    using Cons.IH[OF l1 _ _ pre] Cons.prems(2,3) by simp
  have "set (b1 ! j) \<union> {v' \<in> set xs. bucket_of (key0 ! v') = j} = set (b ! j) \<union> {v' \<in> set (v # xs). bucket_of (key0 ! v') = j}"
    if "j < nb" for j using bj[OF that] by auto
  then show ?case using IH by (simp add: b1_def)
qed

lemma dinit: "dinv (key0, buckets0, 0)"
proof -
  have f: "length buckets0 = nb \<and> (\<forall>j<nb. distinct (buckets0 ! j)
            \<and> set (buckets0 ! j) = {v \<in> set [0..<K]. bucket_of (key0 ! v) = j})"
    using fold_push0[of "replicate nb []" "[0..<K]"] by (simp add: buckets0_alt)
  have mem: "v \<in> set (buckets0 ! bucket_of (key0 ! v))" if "v < K" for v
    using f that bucket_of_lt key0_rng[OF that] by auto
  have np: "\<not> processed key0 buckets0 0 v" if "v < K" for v
  proof -
    have "low \<le> key0 ! v" using key0_rng[OF that] by simp
    moreover have "key0 ! v = low \<Longrightarrow> bucket_of (key0 ! v) = 0" by (simp add: bucket_of_def)
    ultimately show ?thesis using mem[OF that] by (auto simp: processed_def)
  qed
  have ach: "achieved key0 v" if "v < K" for v
    unfolding achieved_def using that by (intro exI[of _ v] exI[of _ "[]"]) (simp add: walk_weight_def)
  have ent: "\<forall>j<nb. \<forall>v \<in> set (buckets0 ! j). v < K \<and> key0 ! v \<le> low + int j"
  proof (intro allI impI ballI)
    fix j v assume j: "j < nb" and v: "v \<in> set (buckets0 ! j)"
    then have "v < K" "bucket_of (key0 ! v) = j" using f by auto
    then show "v < K \<and> key0 ! v \<le> low + int j" using bucket_of_eq key0_rng by force
  qed
  show ?thesis unfolding dinv_def prod.case
    using f key0_len ent np mem ach key0_rng by auto
qed

text \<open>One unit per loop iteration and one per arc visited in its relaxation fold.
  Initialization places one entry per copy into the buckets. The remaining work pays
  two units per outgoing arc of every unprocessed copy, for its scan and a possible
  later pop. This counts the work of a pass even with zero-length arcs and stale entries.\<close>

lemma initial_work:
  "dmeasure (key0,buckets0,0) \<le> nb + K + 2 * sum_list (map length down)"
proof -
  have count: "entries (fold push0 xs b) = entries b + length xs"
    if "length b = nb" "\<forall>v\<in>set xs. v<K" for xs b
    using that
  proof (induction xs arbitrary: b)
    case Nil then show ?case by simp
  next
    case (Cons v xs)
    have v: "v<K" using Cons.prems by simp
    have j: "bucket_of (key0!v) < length b"
      using bucket_of_lt[of "key0!v"] key0_rng[OF v] Cons.prems(1) by simp
    have add: "entries (push0 v b) = Suc (entries b)"
      using entries_upd[OF j, of "b ! bucket_of (key0!v) @ [v]"]
      by (simp add: push0_def)
    have len: "length (push0 v b) = nb" using Cons.prems by (simp add: push0_def)
    show ?case using Cons.prems by (simp add: Cons.IH[OF len] add)
  qed
  have init: "entries buckets0 = K" unfolding buckets0_alt
    by (subst count) (simp_all add: entries_def)
  have bound: "(\<Sum>v\<in>{v. v<K \<and> \<not> processed key0 buckets0 0 v}. length (down!v)) \<le>
        (\<Sum>v<K. length (down!v))" by (intro sum_mono2) auto
  have all: "(\<Sum>v<K. length (down!v)) = sum_list (map length down)"
    by (simp add: sum_list_sum_nth down_len atLeast0LessThan)
  show ?thesis using init bound all by (simp add: dmeasure_def; arith)
qed

fun pass_work :: "nat \<Rightarrow> dial_state \<Rightarrow> nat" where
  "pass_work 0 s = 0"
| "pass_work (Suc k) (key,bk,i) = (if i < nb then
    step_work (key,bk,i) + pass_work k (dstep (key,bk,i)) else 0)"

lemma pass_work_le: "dinv s \<Longrightarrow> pass_work k s \<le> dmeasure s"
proof (induction k arbitrary: s)
  case 0 then show ?case by simp
next
  case (Suc k)
  obtain key bk i where s: "s = (key,bk,i)" by (cases s)
  show ?case
  proof (cases "i<nb")
    case True
    note I = Suc.prems[unfolded s]
    show ?thesis using dstep_work[OF I True] Suc.IH[OF dstep_inv[OF I True]]
      by (simp add: s True; arith)
  next
    case False then show ?thesis by (simp add: s)
  qed
qed

theorem bucket_pass_work:
  "pass_work k (key0,buckets0,0) \<le> nb + K + 2 * sum_list (map length down)"
  by (rule order_trans[OF pass_work_le[OF dinit] initial_work])

text \<open>The run ends with every key the least initial key plus walk length that reaches it.\<close>

theorem drun_result:
  "\<exists>key bk i. drun = Some (key, bk, i) \<and> length key = K
     \<and> (\<forall>v<K. achieved key v \<and> (\<forall>s p. s < K \<longrightarrow> is_arc_walk carcs s p v \<longrightarrow> key ! v \<le> key0 ! s + walk_weight p))"
proof -
  have wf: "wf {(t, s). (dinv s \<and> (case s of (key, bk, i) \<Rightarrow> i < nb)) \<and> t = dstep s}"
  proof (rule wf_subset[OF wf_measure[of dmeasure]])
    show "{(t, s). (dinv s \<and> (case s of (key, bk, i) \<Rightarrow> i < nb)) \<and> t = dstep s} \<subseteq> measure dmeasure"
      using dstep_measure by auto
  qed
  have step: "dinv (dstep s)" if "dinv s" "case s of (key, bk, i) \<Rightarrow> i < nb" for s
    using that dstep_inv by (cases s) auto
  obtain s' where s': "drun = Some s'"
    using wf_while_option_Some[OF wf, of "(key0, buckets0, 0)"] step dinit by (auto simp: drun_def)
  have I: "dinv s'" and stop: "\<not> (case s' of (key, bk, i) \<Rightarrow> i < nb)"
    using while_option_rule[of dinv "\<lambda>(key, bk, i). i < nb" dstep "(key0, buckets0, 0)" s'] s' step dinit
      while_option_stop[of "\<lambda>(key, bk, i). i < nb" dstep "(key0, buckets0, 0)" s']
    by (auto simp: drun_def)
  obtain key bk i where e: "s' = (key, bk, i)" by (cases s')
  have I': "length key = K" "i \<le> nb" "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v \<and> achieved key v"
    "\<forall>v<K. processed key bk i v \<longrightarrow> relaxed key v"
    using I unfolding e dinv_def by auto
  have i: "i = nb" using stop I'(2) by (simp add: e)
  have rel: "relaxed key v" if "v < K" for v
  proof -
    have "key ! v < low + int nb" using I'(3) key0_rng[OF that] that by fastforce
    then show ?thesis using I'(4) that i by (simp add: processed_def)
  qed
  have low: "key ! v \<le> key ! s + walk_weight p" if "is_arc_walk carcs s p v" "s < K" for s p v
    using that
  proof (induction p arbitrary: v rule: rev_induct)
    case Nil then show ?case by (simp add: walk_weight_def)
  next
    case (snoc q p)
    obtain a b l where q: "q = (a, b, l)" by (cases q)
    have w: "is_arc_walk carcs s p a" "(a, b, l) \<in> set carcs" "b = v"
      using snoc.prems(1) unfolding q walk_snoc_iff by auto
    have a: "a < K" "(b, l) \<in> set (down ! a)" using w(2) by (auto simp: in_carcs)
    have "key ! b \<le> key ! a + l" using rel[OF a(1)] a(2) by (auto simp: relaxed_def)
    moreover have "key ! a \<le> key ! s + walk_weight p" using snoc.IH[OF w(1) snoc.prems(2)] .
    moreover have "walk_weight (p @ [q]) = walk_weight p + l" by (simp add: q walk_weight_def)
    ultimately show ?case using w(3) by simp
  qed
  show ?thesis
    using s' e I'(1,3) low by (intro exI[of _ key] exI[of _ bk] exI[of _ i]) (fastforce)
qed

theorem drun_work:
  defines "start \<equiv> (key0,buckets0,0)"
  obtains k where "drun = Some ((dstep ^^ k) start)"
    "\<forall>j<k. snd (snd ((dstep ^^ j) start)) < nb"
    "nb \<le> snd (snd ((dstep ^^ k) start))"
    "pass_work k start \<le> nb + K + 2 * sum_list (map length down)"
proof -
  let ?done = "\<lambda>k. \<not> (snd (snd ((dstep ^^ k) start)) < nb)"
  have guard: "(\<lambda>(key,bk,i). i < nb) = (\<lambda>s::dial_state. snd (snd s) < nb)"
    by auto
  obtain t where "drun = Some t" using drun_result by blast
  then have ex: "\<exists>k. ?done k"
    by (auto simp: drun_def start_def guard while_option_def split: if_splits)
  let ?k = "LEAST k. ?done k"
  have stop: "?done ?k" using ex by (rule exE) (erule LeastI)
  have before: "\<forall>j<?k. \<not> ?done j" by (metis not_less_Least)
  have answer: "drun = Some ((dstep ^^ ?k) start)"
    unfolding drun_def guard while_option_def start_def[symmetric] by (simp only: if_P[OF ex])
  show thesis by (rule that[OF answer]) (use before stop bucket_pass_work[of ?k] in \<open>simp_all add: start_def\<close>)
qed

end

end
