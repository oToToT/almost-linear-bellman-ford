theory Correctness
  imports Main "HOL-Library.Extended_Nat"
begin

declare enat_0 [simp]

text \<open>
  Why \<open>potential\<close> in \<open>src/almost_linear.cpp\<close> never throws \<open>NegativeCycle\<close> when no reachable
  cycle is negative.

  Every potential that the recursion returns is feasible on its piece, because both
  \<open>potential\<close> and \<open>merge\<close> return only after a Bellman--Ford pass that changes nothing.
  So a reachable negative cycle forces a throw, and the converse is the content here.

  Fix one scale and its capped costs \<open>c \<ge> -2\<close>. Without a negative cycle, every closed
  walk \<open>C\<close> has \<open>c(C) \<ge> |C|\<close>, because each edge carries \<open>+2\<close> after rounding (\<open>restricted\<close>).
  Balls measure walks by their positive part \<open>pos\<close>. Every call \<open>potential(P, d)\<close> has
  weak diameter at most \<open>d\<^sub>P\<close>, or \<open>2(|P| - 1) \<le> d\<^sub>P\<close>. Then every vertex has a shortest walk
  in \<open>G[P]\<close> whose positive part is below \<open>2 d\<^sub>P\<close> (\<open>short_shortest_walk\<close>). Each break
  between merge segments costs \<open>\<lfloor>d\<^sub>P / 64S\<rfloor> + 1\<close> of it, so \<open>128 S\<close> rounds suffice.
\<close>

section \<open>Walks\<close>

text \<open>A walk is a non-empty vertex list whose consecutive pairs are edges.\<close>

definition edges_of :: "'v list \<Rightarrow> ('v \<times> 'v) list" where
  "edges_of xs = zip xs (tl xs)"

definition walk :: "('v \<times> 'v) set \<Rightarrow> 'v list \<Rightarrow> bool" where
  "walk E xs \<longleftrightarrow> xs \<noteq> [] \<and> set (edges_of xs) \<subseteq> E"

definition cost :: "('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v list \<Rightarrow> int" where
  "cost c xs = (\<Sum>(u, v)\<leftarrow>edges_of xs. c u v)"

text \<open>The positive part, which the ball searches use as their length (line 235).\<close>

definition posc :: "('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v list \<Rightarrow> nat" where
  "posc c xs = (\<Sum>(u, v)\<leftarrow>edges_of xs. nat (c u v))"

lemma edges_of_simps [simp]:
  "edges_of [] = []" "edges_of [x] = []" "edges_of (x # y # xs) = (x, y) # edges_of (y # xs)"
  by (simp_all add: edges_of_def)

lemma edges_of_append:
  "edges_of (xs @ y # ys) = edges_of (xs @ [y]) @ edges_of (y # ys)"
  by (induction xs rule: induct_list012) auto

lemma edges_of_snoc:
  "xs \<noteq> [] \<Longrightarrow> edges_of (xs @ [y]) = edges_of xs @ [(last xs, y)]"
  by (induction xs rule: induct_list012) auto

lemma cost_simps [simp]:
  "cost c [] = 0" "cost c [x] = 0" "cost c (x # y # xs) = c x y + cost c (y # xs)"
  by (simp_all add: cost_def)

lemma posc_simps [simp]:
  "posc c [] = 0" "posc c [x] = 0" "posc c (x # y # xs) = nat (c x y) + posc c (y # xs)"
  by (simp_all add: posc_def)

lemma cost_append: "cost c (xs @ y # ys) = cost c (xs @ [y]) + cost c (y # ys)"
  by (induction xs rule: induct_list012) auto

lemma posc_append: "posc c (xs @ y # ys) = posc c (xs @ [y]) + posc c (y # ys)"
  by (induction xs rule: induct_list012) auto

lemma cost_snoc: "xs \<noteq> [] \<Longrightarrow> cost c (xs @ [y]) = cost c xs + c (last xs) y"
  by (simp add: cost_def edges_of_snoc)

lemma posc_snoc: "xs \<noteq> [] \<Longrightarrow> posc c (xs @ [y]) = posc c xs + nat (c (last xs) y)"
  by (simp add: posc_def edges_of_snoc)

lemma walk_simps [simp]:
  "\<not> walk E []" "walk E [x]" "walk E (x # y # xs) \<longleftrightarrow> (x, y) \<in> E \<and> walk E (y # xs)"
  by (auto simp: walk_def)

lemma walk_append:
  "walk E (xs @ y # ys) \<longleftrightarrow> walk E (xs @ [y]) \<and> walk E (y # ys)"
  by (induction xs rule: induct_list012) auto

lemma walk_snoc:
  "xs \<noteq> [] \<Longrightarrow> walk E (xs @ [y]) \<longleftrightarrow> walk E xs \<and> (last xs, y) \<in> E"
  by (auto simp: walk_def edges_of_snoc)

lemma walk_appendD: "walk E (xs @ ys) \<Longrightarrow> xs \<noteq> [] \<Longrightarrow> walk E xs"
  by (induction xs rule: induct_list012) auto

lemma walk_appendD2: "walk E (xs @ ys) \<Longrightarrow> ys \<noteq> [] \<Longrightarrow> walk E ys"
proof (induction xs)
  case (Cons x xs)
  then show ?case
    by (cases "xs @ ys") auto
qed simp

text \<open>Gluing two walks that share an endpoint.\<close>

lemma cost_glue: "cost c (xs @ y # ys) = cost c (xs @ [y]) + cost c (y # ys)"
  by (rule cost_append)

lemma len_cost_pos:
  assumes "\<forall>(u, v) \<in> set (edges_of xs). -2 \<le> c u v"
  shows "int (posc c xs) \<le> cost c xs + 2 * int (length xs - 1)"
  using assms by (induction xs rule: induct_list012) auto

lemma cost_le_posc: "cost c xs \<le> int (posc c xs)"
  by (induction xs rule: induct_list012) auto

section \<open>Restricted graphs and shortest walks\<close>

text \<open>
  \<open>restricted E c\<close>: every closed walk costs at least its length. Without a negative cycle,
  the code's costs \<open>\<lfloor>W\<^sub>e / 2\<^sup>j\<rfloor> + 2\<close> (capped at \<open>4n + 4\<close>) have this property at every scale.
\<close>

definition restricted :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> bool" where
  "restricted E c \<longleftrightarrow>
     (\<forall>xs. walk E xs \<and> 2 \<le> length xs \<and> hd xs = last xs \<longrightarrow> int (length xs - 1) \<le> cost c xs)"

text \<open>A walk with a repeated vertex can drop the loop between the repeats, which costs more than zero.\<close>

lemma drop_loop:
  assumes "restricted E c" "walk E xs" "\<not> distinct xs"
  shows "\<exists>ys. walk E ys \<and> set ys \<subseteq> set xs \<and> last ys = last xs \<and> length ys < length xs
             \<and> cost c ys < cost c xs"
proof -
  obtain as y bs zs where xs: "xs = as @ [y] @ bs @ [y] @ zs"
    using not_distinct_decomp[OF assms(3)] by blast
  have xs': "xs = as @ y # (bs @ y # zs)"
    using xs by simp
  have w1: "walk E (as @ [y])" and w2: "walk E (y # bs @ y # zs)"
    using assms(2) walk_append[of E as y "bs @ y # zs"] xs' by simp_all
  have w3: "walk E ((y # bs) @ [y])" and w4: "walk E (y # zs)"
    using w2 walk_append[of E "y # bs" y zs] by simp_all
  have "int (length ((y # bs) @ [y]) - 1) \<le> cost c ((y # bs) @ [y])"
    using assms(1) w3 unfolding restricted_def by auto
  then have pos: "0 < cost c ((y # bs) @ [y])"
    by simp
  have "cost c xs = cost c (as @ [y]) + cost c (y # bs @ y # zs)"
    using cost_append[of c as y "bs @ y # zs"] xs' by simp
  also have "cost c (y # bs @ y # zs) = cost c ((y # bs) @ [y]) + cost c (y # zs)"
    using cost_append[of c "y # bs" y zs] by simp
  finally have cx: "cost c xs = cost c (as @ [y]) + cost c ((y # bs) @ [y]) + cost c (y # zs)"
    by simp
  define ys where "ys = as @ y # zs"
  have w: "walk E ys"
    unfolding ys_def using w1 w4 walk_append[of E as y zs] by simp
  have "cost c ys = cost c (as @ [y]) + cost c (y # zs)"
    unfolding ys_def by (rule cost_append)
  then have "cost c ys < cost c xs"
    using pos cx by simp
  moreover have "last ys = last xs" "set ys \<subseteq> set xs" "length ys < length xs"
    unfolding ys_def xs by auto
  ultimately show ?thesis
    using w by blast
qed

text \<open>Walks in \<open>G[P]\<close> that end at \<open>v\<close>; the start is free, as from a virtual source.\<close>

definition walks_to :: "('v \<times> 'v) set \<Rightarrow> 'v set \<Rightarrow> 'v \<Rightarrow> 'v list set" where
  "walks_to E P v = {xs. walk E xs \<and> set xs \<subseteq> P \<and> last xs = v}"

lemma shorter_walk:
  assumes "restricted E c" "finite P" "xs \<in> walks_to E P v"
  shows "\<exists>ys \<in> walks_to E P v. length ys \<le> card P \<and> cost c ys \<le> cost c xs"
  using assms(3)
proof (induction "length xs" arbitrary: xs rule: less_induct)
  case less
  show ?case
  proof (cases "distinct xs")
    case True
    have "set xs \<subseteq> P"
      using less.prems unfolding walks_to_def by simp
    then have "card (set xs) \<le> card P"
      by (rule card_mono[OF assms(2)])
    then have "length xs \<le> card P"
      using True by (simp add: distinct_card)
    then show ?thesis
      using less.prems by blast
  next
    case False
    then obtain ys where ys: "walk E ys" "set ys \<subseteq> set xs" "last ys = last xs"
      "length ys < length xs" "cost c ys < cost c xs"
      using drop_loop[OF assms(1)] less.prems unfolding walks_to_def by blast
    then have "ys \<in> walks_to E P v"
      using less.prems unfolding walks_to_def by auto
    with less.hyps[OF ys(4)] ys(5) show ?thesis
      by fastforce
  qed
qed

lemma shortest_walk:
  assumes "restricted E c" "finite P" "v \<in> P"
  obtains Q where "Q \<in> walks_to E P v" "length Q \<le> card P"
    "\<And>xs. xs \<in> walks_to E P v \<Longrightarrow> cost c Q \<le> cost c xs"
proof -
  define F where "F = {xs \<in> walks_to E P v. length xs \<le> card P}"
  have "F \<subseteq> {xs. set xs \<subseteq> P \<and> length xs \<le> card P}"
    unfolding F_def walks_to_def by auto
  then have fin: "finite F"
    using finite_lists_length_le[OF assms(2)] by (rule finite_subset)
  have "card P \<noteq> 0"
    using assms(2,3) by auto
  then have "1 \<le> card P"
    by simp
  then have "[v] \<in> F"
    using assms(3) unfolding F_def walks_to_def by auto
  then have ne: "cost c ` F \<noteq> {}" by blast
  have "Min (cost c ` F) \<in> cost c ` F"
    using fin ne by (intro Min_in) auto
  then obtain Q where Qm': "Min (cost c ` F) = cost c Q" and Q1: "Q \<in> F"
    by (rule imageE)
  note Qm = Qm'[symmetric]
  have Qle: "cost c Q \<le> cost c xs" if "xs \<in> F" for xs
  proof -
    have "Min (cost c ` F) \<le> cost c xs"
      using that fin by (intro Min_le) auto
    then show ?thesis
      using Qm by simp
  qed
  show ?thesis
  proof
    show "Q \<in> walks_to E P v" "length Q \<le> card P"
      using Q1 unfolding F_def by auto
    fix xs assume xs: "xs \<in> walks_to E P v"
    obtain ys where ys: "ys \<in> walks_to E P v" "length ys \<le> card P" "cost c ys \<le> cost c xs"
      using shorter_walk[OF assms(1,2) xs] by blast
    then have "ys \<in> F"
      unfolding F_def by simp
    then show "cost c Q \<le> cost c xs"
      using Qle ys(3) by fastforce
  qed
qed

text \<open>
  The weak diameter of \<open>P\<close> is at most \<open>d\<close>: every vertex of \<open>P\<close> reaches every other by a walk
  in the whole graph whose positive part is at most \<open>d\<close>.
\<close>

definition wd_le :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> nat \<Rightarrow> bool" where
  "wd_le E c P d \<longleftrightarrow>
     (\<forall>x\<in>P. \<forall>y\<in>P. \<exists>R. walk E R \<and> hd R = x \<and> last R = y \<and> posc c R \<le> d)"

lemma wd_le_mono: "wd_le E c P d \<Longrightarrow> Q \<subseteq> P \<Longrightarrow> d \<le> d' \<Longrightarrow> wd_le E c Q d'"
  unfolding wd_le_def by (meson order_trans subsetD)

text \<open>The invariant of every call \<open>potential(P, d)\<close>, with \<open>d = d\<^sub>P\<close>.\<close>

definition call_inv :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> nat \<Rightarrow> bool" where
  "call_inv E c P d \<longleftrightarrow> wd_le E c P d \<or> 2 * (card P - 1) \<le> d"

lemma call_inv_mono:
  assumes "call_inv E c P d" "Q \<subseteq> P" "finite P" "d \<le> d'"
  shows "call_inv E c Q d'"
proof -
  have "card Q \<le> card P"
    by (rule card_mono[OF assms(3,2)])
  then show ?thesis
    using assms wd_le_mono unfolding call_inv_def by (meson diff_le_mono le_trans mult_le_mono2)
qed

text \<open>
  A shortest walk is short. Close it with a walk of positive part at most \<open>d\<close> back to its
  start; the closed walk costs at most \<open>d\<close>, so by \<open>restricted\<close> it has fewer than \<open>d\<close> edges,
  and each costs at least \<open>-2\<close>.
\<close>

lemma short_shortest_walk:
  assumes R: "restricted E c" and lower: "\<forall>(u, v) \<in> E. -2 \<le> c u v"
    and P: "finite P" "v \<in> P" and inv: "call_inv E c P d" and d: "1 \<le> d"
  obtains Q where "Q \<in> walks_to E P v" "\<And>xs. xs \<in> walks_to E P v \<Longrightarrow> cost c Q \<le> cost c xs"
    "posc c Q < 2 * d" "length Q \<le> card P"
proof -
  obtain Q where Q: "Q \<in> walks_to E P v" "length Q \<le> card P"
    "\<And>xs. xs \<in> walks_to E P v \<Longrightarrow> cost c Q \<le> cost c xs"
    using shortest_walk[OF R P] by blast
  have wQ: "walk E Q" and sQ: "set Q \<subseteq> P" and lQ: "last Q = v"
    using Q(1) unfolding walks_to_def by auto
  have "[v] \<in> walks_to E P v"
    using P unfolding walks_to_def by auto
  then have c0: "cost c Q \<le> 0"
    using Q(3) by fastforce
  have "\<forall>(a, b) \<in> set (edges_of Q). -2 \<le> c a b"
    using wQ lower unfolding walk_def by auto
  then have pc: "int (posc c Q) \<le> cost c Q + 2 * int (length Q - 1)"
    by (rule len_cost_pos)
  have "posc c Q < 2 * d"
  proof (cases "wd_le E c P d")
    case False
    then have "2 * (card P - 1) \<le> d"
      using inv unfolding call_inv_def by simp
    then show ?thesis
      using pc c0 Q(2) d by linarith
  next
    case True
    show ?thesis
    proof (cases "length Q \<le> 1")
      case True
      then have "posc c Q = 0"
        by (cases Q) auto
      then show ?thesis using d by simp
    next
      case False
      have hP: "hd Q \<in> P"
        using sQ wQ by (auto simp: walk_def)
      have vP: "last Q \<in> P"
        using lQ P(2) by simp
      obtain Rw where Rw: "walk E Rw" "hd Rw = last Q" "last Rw = hd Q" "posc c Rw \<le> d"
        using True hP vP unfolding wd_le_def by blast
      have ne: "hd Q \<noteq> last Q"
      proof
        assume "hd Q = last Q"
        then have "int (length Q - 1) \<le> cost c Q"
          using R wQ False unfolding restricted_def by auto
        then show False using c0 False by simp
      qed
      obtain qs y where qs: "Q = qs @ [y]" "qs \<noteq> []"
        using False wQ by (cases Q rule: rev_cases) (auto simp: walk_def)
      define rs where "rs = tl Rw"
      have Rw_eq: "Rw = y # rs"
        using Rw(1,2) qs(1) unfolding rs_def by (cases Rw) (auto simp: walk_def)
      have "rs \<noteq> []"
      proof
        assume "rs = []"
        then have "last Rw = last Q"
          using Rw_eq qs(1) by simp
        then show False
          using Rw(3) ne by simp
      qed
      note rs = Rw_eq this
      define C where "C = qs @ y # rs"
      have wC: "walk E C"
        unfolding C_def using wQ Rw(1) qs(1) rs(1) walk_append[of E qs y rs] by simp
      have costC: "cost c C = cost c Q + cost c Rw"
        unfolding C_def using qs(1) rs(1) cost_append[of c qs y rs] by simp
      have lenC: "length C - 1 = (length Q - 1) + (length Rw - 1)"
        unfolding C_def using qs rs by (cases qs) auto
      have "hd C = hd Q"
        unfolding C_def using qs by simp
      moreover have "last C = last Rw"
        unfolding C_def using rs by simp
      ultimately have closed: "hd C = last C"
        using Rw(3) by simp
      have "2 \<le> length C"
        unfolding C_def using qs rs by (cases qs) auto
      then have "int (length C - 1) \<le> cost c C"
        using R wC closed unfolding restricted_def by auto
      moreover have "cost c Rw \<le> int d"
        using cost_le_posc[of c Rw] Rw(4) by linarith
      ultimately have "int (length Q - 1) + int (length Rw - 1) \<le> int d"
        using costC lenC c0 by linarith
      then have "int (length Q - 1) < int d"
        using rs by (cases rs) auto
      then show ?thesis
        using pc c0 by linarith
    qed
  qed
  then show ?thesis
    using Q that by blast
qed

section \<open>Segments of a cover\<close>

text \<open>
  A cover is a list of pieces, and a piece's index is its color. A walk is a segment when
  its vertices can take non-increasing colors, each vertex lying in the piece of its color.
  \<open>merge\<close> builds one copy of a vertex per piece that contains it, and gives each copy one arc
  per out-edge, to the largest color at the head that is at most its own (lines 371--380).
  So one round of Dijkstra relaxes every segment, and the Bellman--Ford pass after it
  crosses one more edge.
\<close>

fun seg_from :: "'v set list \<Rightarrow> nat \<Rightarrow> 'v list \<Rightarrow> bool" where
  "seg_from cs k [] \<longleftrightarrow> True"
| "seg_from cs k (x # xs) \<longleftrightarrow> (\<exists>j\<le>k. j < length cs \<and> x \<in> cs ! j \<and> seg_from cs j xs)"

definition segment :: "'v set list \<Rightarrow> 'v list \<Rightarrow> bool" where
  "segment cs xs \<longleftrightarrow> xs \<noteq> [] \<and> seg_from cs (length cs - 1) xs"

lemma seg_from_mono: "seg_from cs k xs \<Longrightarrow> k \<le> k' \<Longrightarrow> seg_from cs k' xs"
  by (cases xs) (auto intro: le_trans)

text \<open>The largest color at most \<open>k\<close> whose piece contains \<open>x\<close>, as the copy-graph arcs choose.\<close>

definition gmax :: "'v set list \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> nat option" where
  "gmax cs k x = (if \<exists>j\<le>k. j < length cs \<and> x \<in> cs ! j
                 then Some (GREATEST j. j \<le> k \<and> j < length cs \<and> x \<in> cs ! j) else None)"

lemma gmax_SomeD:
  assumes "gmax cs k x = Some j"
  shows "j \<le> k" "j < length cs" "x \<in> cs ! j"
    "\<And>i. i \<le> k \<Longrightarrow> i < length cs \<Longrightarrow> x \<in> cs ! i \<Longrightarrow> i \<le> j"
proof -
  define Q where "Q i \<longleftrightarrow> i \<le> k \<and> i < length cs \<and> x \<in> cs ! i" for i
  have c: "\<exists>i\<le>k. i < length cs \<and> x \<in> cs ! i"
    using assms unfolding gmax_def by (cases "\<exists>i\<le>k. i < length cs \<and> x \<in> cs ! i") simp_all
  then have ex: "\<exists>i. Q i"
    unfolding Q_def by blast
  have j: "j = Greatest Q"
    using assms c unfolding gmax_def Q_def by simp
  have b: "\<And>y. Q y \<Longrightarrow> y \<le> k"
    unfolding Q_def by simp
  have "Q j"
    unfolding j by (rule GreatestI_ex_nat[OF ex b])
  then show "j \<le> k" "j < length cs" "x \<in> cs ! j"
    unfolding Q_def by simp_all
  show "i \<le> j" if "i \<le> k" "i < length cs" "x \<in> cs ! i" for i
  proof -
    have "Q i"
      unfolding Q_def using that by simp
    then show ?thesis
      unfolding j by (rule Greatest_le_nat[OF _ b])
  qed
qed

lemma gmax_None: "gmax cs k x = None \<longleftrightarrow> (\<forall>j\<le>k. j < length cs \<longrightarrow> x \<notin> cs ! j)"
  unfolding gmax_def by auto

lemma seg_from_Cons_gmax:
  "seg_from cs k (x # xs) \<longleftrightarrow> (\<exists>j. gmax cs k x = Some j \<and> seg_from cs j xs)"
proof
  assume "seg_from cs k (x # xs)"
  then obtain i where i: "i \<le> k" "i < length cs" "x \<in> cs ! i" "seg_from cs i xs"
    by auto
  then obtain j where j: "gmax cs k x = Some j"
    by (cases "gmax cs k x") (auto simp: gmax_None)
  then have "i \<le> j"
    using gmax_SomeD(4)[OF j] i by blast
  then show "\<exists>j. gmax cs k x = Some j \<and> seg_from cs j xs"
    using j i(4) seg_from_mono by blast
next
  assume "\<exists>j. gmax cs k x = Some j \<and> seg_from cs j xs"
  then show "seg_from cs k (x # xs)"
    using gmax_SomeD by fastforce
qed

text \<open>The greedy run: the color after reading a walk, or \<open>None\<close> once no color is left.\<close>

fun grun :: "'v set list \<Rightarrow> nat \<Rightarrow> 'v list \<Rightarrow> nat option" where
  "grun cs k [] = Some k"
| "grun cs k (x # xs) = (case gmax cs k x of None \<Rightarrow> None | Some j \<Rightarrow> grun cs j xs)"

lemma seg_from_grun: "seg_from cs k xs \<longleftrightarrow> grun cs k xs \<noteq> None"
proof (induction xs arbitrary: k)
  case (Cons x xs)
  show ?case
    by (cases "gmax cs k x") (simp_all add: seg_from_Cons_gmax Cons.IH del: seg_from.simps(2))
qed simp

lemma grun_snoc:
  "grun cs k (xs @ [x]) = (case grun cs k xs of None \<Rightarrow> None | Some j \<Rightarrow> gmax cs j x)"
  by (induction xs arbitrary: k) (auto split: option.splits)

abbreviation "gtop cs \<equiv> length cs - 1"

text \<open>
  To bound the cost of a break, a cover supplies an invariant \<open>I\<close> of the greedy run. It
  holds after the first vertex and after every step, and wherever the run cannot go on, it
  gives the walk a positive part of at least \<open>t\<close>.
\<close>

definition breaks_cost ::
  "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> 'v set list \<Rightarrow> nat \<Rightarrow> bool" where
  "breaks_cost E c P cs t \<longleftrightarrow>
     (\<forall>xs x. walk E (xs @ [x]) \<and> set (xs @ [x]) \<subseteq> P \<and> segment cs xs \<and> \<not> segment cs (xs @ [x])
        \<longrightarrow> t \<le> posc c (xs @ [x]))"

lemma breaks_costI:
  fixes I :: "'v list \<Rightarrow> nat \<Rightarrow> bool"
  assumes start: "\<And>x j. x \<in> P \<Longrightarrow> gmax cs (gtop cs) x = Some j \<Longrightarrow> I [x] j"
    and step: "\<And>ys x j j'. I ys j \<Longrightarrow> ys \<noteq> [] \<Longrightarrow> walk E (ys @ [x]) \<Longrightarrow> set (ys @ [x]) \<subseteq> P
                 \<Longrightarrow> last ys \<in> cs ! j \<Longrightarrow> j < length cs
                 \<Longrightarrow> gmax cs j x = Some j' \<Longrightarrow> I (ys @ [x]) j'"
    and stop: "\<And>ys x j. I ys j \<Longrightarrow> ys \<noteq> [] \<Longrightarrow> walk E (ys @ [x]) \<Longrightarrow> set (ys @ [x]) \<subseteq> P
                 \<Longrightarrow> last ys \<in> cs ! j \<Longrightarrow> j < length cs
                 \<Longrightarrow> gmax cs j x = None \<Longrightarrow> t \<le> posc c (ys @ [x])"
  shows "breaks_cost E c P cs t"
proof -
  have inv: "I ys j \<and> last ys \<in> cs ! j \<and> j < length cs"
    if "walk E ys" "set ys \<subseteq> P" "grun cs (gtop cs) ys = Some j" for ys j
    using that
  proof (induction ys arbitrary: j rule: rev_induct)
    case Nil
    then show ?case by simp
  next
    case (snoc x ys)
    show ?case
    proof (cases "ys = []")
      case True
      then have "gmax cs (gtop cs) x = Some j"
        using snoc.prems(3) by (simp split: option.splits)
      then show ?thesis
        using start snoc.prems(2) True gmax_SomeD by fastforce
    next
      case False
      have w: "walk E ys"
        using snoc.prems(1) False walk_appendD by blast
      obtain i where i: "grun cs (gtop cs) ys = Some i" and t: "gmax cs i x = Some j"
        using snoc.prems(3) by (auto simp: grun_snoc split: option.splits)
      have IH: "I ys i \<and> last ys \<in> cs ! i \<and> i < length cs"
        using snoc.IH[OF w _ i] snoc.prems(2) by simp
      then show ?thesis
        using step[OF _ False snoc.prems(1,2) _ _ t] gmax_SomeD[OF t] by simp
    qed
  qed
  show ?thesis
    unfolding breaks_cost_def
  proof (intro allI impI, elim conjE)
    fix xs x
    assume w: "walk E (xs @ [x])" and P: "set (xs @ [x]) \<subseteq> P"
      and s: "segment cs xs" and ns: "\<not> segment cs (xs @ [x])"
    have ne: "xs \<noteq> []"
      using s by (simp add: segment_def)
    obtain j where j: "grun cs (gtop cs) xs = Some j"
      using s by (auto simp: segment_def seg_from_grun)
    have "gmax cs j x = None"
      using ns j by (auto simp: segment_def seg_from_grun grun_snoc)
    moreover have "I xs j \<and> last xs \<in> cs ! j \<and> j < length cs"
      using inv[OF walk_appendD[OF w ne] _ j] P by simp
    ultimately show "t \<le> posc c (xs @ [x])"
      using stop ne w P by blast
  qed
qed

text \<open>Walks that split into \<open>k\<close> segments joined by single edges; \<open>X\<close> is the last one.\<close>

inductive nseg :: "'v set list \<Rightarrow> 'v list \<Rightarrow> nat \<Rightarrow> 'v list \<Rightarrow> bool" for cs where
  one: "segment cs xs \<Longrightarrow> nseg cs xs 1 xs"
| more: "nseg cs ys k Y \<Longrightarrow> segment cs xs \<Longrightarrow> nseg cs (ys @ xs) (Suc k) xs"

lemma nseg_extend:
  assumes "nseg cs Q k X" "segment cs (X @ [x])"
  shows "nseg cs (Q @ [x]) k (X @ [x])"
  using assms(1)
proof cases
  case one
  then show ?thesis using assms(2) nseg.one by simp
next
  case (more ys k' Y)
  then show ?thesis using assms(2) nseg.more[of cs ys k' Y "X @ [x]"] by simp
qed

lemma nseg_suffix: "nseg cs Q k X \<Longrightarrow> \<exists>pre. Q = pre @ X"
  by (induction rule: nseg.induct) auto

lemma nseg_pos: "nseg cs Q k X \<Longrightarrow> 1 \<le> k"
  by (induction rule: nseg.induct) auto

lemma nseg_segment: "nseg cs Q k X \<Longrightarrow> segment cs X"
  by (induction rule: nseg.induct) auto

definition covers :: "'v set \<Rightarrow> 'v set list \<Rightarrow> bool" where
  "covers P cs \<longleftrightarrow> (\<forall>x\<in>P. \<exists>j<length cs. x \<in> cs ! j)"

lemma segment_single:
  assumes "covers P cs" "x \<in> P"
  shows "segment cs [x]"
proof -
  obtain j where "j < length cs" "x \<in> cs ! j"
    using assms unfolding covers_def by blast
  then show ?thesis
    unfolding segment_def by (auto intro!: exI[of _ j])
qed

text \<open>Every vertex alone is a segment, so a walk on \<open>m\<close> vertices has at most \<open>m\<close> segments.\<close>

lemma nseg_trivial:
  "covers P cs \<Longrightarrow> xs \<noteq> [] \<Longrightarrow> set xs \<subseteq> P \<Longrightarrow> \<exists>X. nseg cs xs (length xs) X"
proof (induction xs rule: rev_induct)
  case (snoc x xs)
  show ?case
  proof (cases "xs = []")
    case True
    then show ?thesis
      using snoc.prems nseg.one[of cs "[x]"] segment_single[of P cs x] by auto
  next
    case False
    then obtain X where "nseg cs xs (length xs) X"
      using snoc by auto
    then show ?thesis
      using nseg.more[of cs xs "length xs" X "[x]"] segment_single[of P cs x] snoc.prems by auto
  qed
qed simp

text \<open>
  Split a walk greedily: extend the last segment while possible. Each break costs at least
  \<open>t\<close>, so a walk with positive part \<open>p\<close> has at most \<open>p / t + 1\<close> segments.
\<close>

lemma nseg_by_cost:
  assumes bc: "breaks_cost E c P cs t" and cov: "covers P cs"
    and w: "walk E Q" and P: "set Q \<subseteq> P"
  shows "\<exists>k X. nseg cs Q k X \<and> (k - 1) * t + posc c X \<le> posc c Q"
  using w P
proof (induction Q rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc x Q)
  show ?case
  proof (cases "Q = []")
    case True
    then show ?thesis
      using snoc.prems(2) cov nseg.one segment_single by fastforce
  next
    case False
    obtain k X where IH: "nseg cs Q k X" "(k - 1) * t + posc c X \<le> posc c Q"
      using snoc.IH[OF walk_appendD[OF snoc.prems(1) False]] snoc.prems(2) by auto
    obtain pre where pre: "Q = pre @ X"
      using nseg_suffix[OF IH(1)] by blast
    have sX: "segment cs X"
      by (rule nseg_segment[OF IH(1)])
    have Xne: "X \<noteq> []"
      using sX by (simp add: segment_def)
    have lastX: "last Q = last X"
      using pre Xne by simp
    have pQ: "posc c (Q @ [x]) = posc c Q + nat (c (last X) x)"
      using posc_snoc[OF False] lastX by simp
    have pX: "posc c (X @ [x]) = posc c X + nat (c (last X) x)"
      using posc_snoc[OF Xne] by simp
    show ?thesis
    proof (cases "segment cs (X @ [x])")
      case True
      then show ?thesis
        using nseg_extend[OF IH(1) True] IH(2) pQ pX by (intro exI[of _ k] exI[of _ "X @ [x]"]) auto
    next
      case False
      have wX: "walk E (X @ [x])"
        using snoc.prems(1) pre walk_appendD2[of E pre "X @ [x]"] by simp
      have sXx: "set (X @ [x]) \<subseteq> P"
        using snoc.prems(2) pre by auto
      have "t \<le> posc c (X @ [x])"
        using bc wX sXx sX False unfolding breaks_cost_def by blast
      moreover have "nseg cs (Q @ [x]) (Suc k) [x]"
        using nseg.more[OF IH(1) segment_single[OF cov]] snoc.prems(2) by auto
      moreover have "1 \<le> k"
        by (rule nseg_pos[OF IH(1)])
      ultimately show ?thesis
        using IH(2) pQ pX by (intro exI[of _ "Suc k"] exI[of _ "[x]"]) (auto simp: algebra_simps)
    qed
  qed
qed

section \<open>Rounds of merge\<close>

text \<open>
  One round of \<open>merge\<close> (lines 393--428). Its Dijkstra on the copy graph lowers every label
  to the best segment ending there (\<open>closure_ok\<close>). Its Bellman--Ford pass then crosses
  one edge (\<open>sweep_ok\<close>). The round returns when the pass changes nothing.
\<close>

definition closure_ok ::
  "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> 'v set list \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> bool"
where
  "closure_ok E c P cs l m \<longleftrightarrow>
     (\<forall>X. walk E X \<and> set X \<subseteq> P \<and> segment cs X \<longrightarrow> m (last X) \<le> l (hd X) + cost c X) \<and>
     (\<forall>v\<in>P. \<exists>X. walk E X \<and> set X \<subseteq> P \<and> last X = v \<and> l (hd X) + cost c X \<le> m v)"

definition sweep_ok ::
  "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> bool"
where
  "sweep_ok E c P m l \<longleftrightarrow>
     (\<forall>v\<in>P. l v \<le> m v \<and> (\<forall>u\<in>P. (u, v) \<in> E \<longrightarrow> l v \<le> m u + c u v) \<and>
            (l v = m v \<or> (\<exists>u\<in>P. (u, v) \<in> E \<and> l v = m u + c u v)))"

text \<open>Rounds \<open>0 .. K-1\<close>: labels \<open>L r\<close> enter round \<open>r\<close>, and Dijkstra turns them into \<open>M r\<close>.\<close>

definition rounds ::
  "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> 'v set list \<Rightarrow> nat
     \<Rightarrow> (nat \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> bool"
where
  "rounds E c P cs K L M \<longleftrightarrow> (\<forall>v\<in>P. L 0 v = 0) \<and>
     (\<forall>r<K. closure_ok E c P cs (L r) (M r) \<and> sweep_ok E c P (M r) (L (Suc r)))"

lemma glue_walk:
  assumes "walk E W" "walk E X" "last W = hd X"
  shows "walk E (W @ tl X)" "cost c (W @ tl X) = cost c W + cost c X"
    "last (W @ tl X) = last X" "set (W @ tl X) \<subseteq> set W \<union> set X"
proof -
  obtain ws w where W: "W = ws @ [w]"
    using assms(1) by (cases W rule: rev_cases) auto
  obtain xs where X: "X = w # xs"
    using assms(2,3) W by (cases X) auto
  have eq: "W @ tl X = ws @ w # xs"
    using W X by simp
  show "walk E (W @ tl X)"
    unfolding eq using walk_append[of E ws w xs] assms(1,2) W X by simp
  show "cost c (W @ tl X) = cost c W + cost c X"
    unfolding eq using cost_append[of c ws w xs] W X by simp
  show "last (W @ tl X) = last X"
    unfolding eq using X by simp
  show "set (W @ tl X) \<subseteq> set W \<union> set X"
    unfolding eq using W X by auto
qed

text \<open>Every label is the cost of some walk in \<open>G[P]\<close>, so no label goes below a shortest walk.\<close>

definition realized :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> bool" where
  "realized E c P l \<longleftrightarrow> (\<forall>v\<in>P. \<exists>W \<in> walks_to E P v. cost c W \<le> l v)"

lemma realized_closure:
  assumes "realized E c P l" "closure_ok E c P cs l m"
  shows "realized E c P m"
  unfolding realized_def
proof
  fix v assume v: "v \<in> P"
  obtain X where X: "walk E X" "set X \<subseteq> P" "last X = v" "l (hd X) + cost c X \<le> m v"
    using assms(2) v unfolding closure_ok_def by blast
  have "hd X \<in> P"
    using X(1,2) by (cases X) auto
  then obtain W where W: "W \<in> walks_to E P (hd X)" "cost c W \<le> l (hd X)"
    using assms(1) unfolding realized_def by blast
  have w: "walk E W" "set W \<subseteq> P" "last W = hd X"
    using W(1) unfolding walks_to_def by auto
  have "W @ tl X \<in> walks_to E P v"
    using glue_walk[OF w(1) X(1) w(3)] w(2) X(2,3) unfolding walks_to_def by auto
  moreover have "cost c (W @ tl X) \<le> m v"
    using glue_walk(2)[OF w(1) X(1) w(3), of c] W(2) X(4) by simp
  ultimately show "\<exists>W \<in> walks_to E P v. cost c W \<le> m v"
    by blast
qed

lemma realized_sweep:
  assumes "realized E c P m" "sweep_ok E c P m l"
  shows "realized E c P l"
  unfolding realized_def
proof
  fix v assume v: "v \<in> P"
  have "l v = m v \<or> (\<exists>u\<in>P. (u, v) \<in> E \<and> l v = m u + c u v)"
    using assms(2) v unfolding sweep_ok_def by blast
  then show "\<exists>W \<in> walks_to E P v. cost c W \<le> l v"
  proof
    assume "l v = m v"
    then show ?thesis
      using assms(1) v unfolding realized_def by simp
  next
    assume "\<exists>u\<in>P. (u, v) \<in> E \<and> l v = m u + c u v"
    then obtain u where u: "u \<in> P" "(u, v) \<in> E" "l v = m u + c u v"
      by blast
    obtain W where W: "W \<in> walks_to E P u" "cost c W \<le> m u"
      using assms(1) u(1) unfolding realized_def by blast
    have w: "walk E W" "set W \<subseteq> P" "last W = u"
      using W(1) unfolding walks_to_def by auto
    then have ne: "W \<noteq> []"
      by (auto simp: walk_def)
    have "W @ [v] \<in> walks_to E P v"
      using w u v ne walk_snoc[OF ne] unfolding walks_to_def by auto
    moreover have "cost c (W @ [v]) \<le> l v"
      using cost_snoc[OF ne] w(3) W(2) u(3) by simp
    ultimately show ?thesis
      by blast
  qed
qed

lemma rounds_realized:
  assumes "rounds E c P cs K L M"
  shows "r \<le> K \<Longrightarrow> realized E c P (L r)" "r < K \<Longrightarrow> realized E c P (M r)"
proof -
  show L: "realized E c P (L r)" if "r \<le> K" for r
    using that
  proof (induction r)
    case 0
    show ?case
      unfolding realized_def
    proof
      fix v assume v: "v \<in> P"
      then have "[v] \<in> walks_to E P v" "cost c [v] \<le> L 0 v"
        using assms unfolding walks_to_def rounds_def by simp_all
      then show "\<exists>W\<in>walks_to E P v. cost c W \<le> L 0 v"
        by blast
    qed
  next
    case (Suc r)
    then have r: "r < K" "r \<le> K"
      by simp_all
    have step: "closure_ok E c P cs (L r) (M r)" "sweep_ok E c P (M r) (L (Suc r))"
      using assms r(1) unfolding rounds_def by blast+
    have "realized E c P (M r)"
      using realized_closure[OF Suc.IH[OF r(2)] step(1)] .
    then show ?case
      using realized_sweep step(2) by blast
  qed
  show "realized E c P (M r)" if "r < K" for r
  proof -
    have "closure_ok E c P cs (L r) (M r)"
      using assms that unfolding rounds_def by blast
    then show ?thesis
      using realized_closure L[of r] that by simp
  qed
qed

text \<open>Labels only go down, round after round.\<close>

lemma rounds_mono:
  assumes "rounds E c P cs K L M" "covers P cs" "Suc r < K" "v \<in> P"
  shows "M (Suc r) v \<le> M r v"
proof -
  have cl: "closure_ok E c P cs (L (Suc r)) (M (Suc r))" and sw: "sweep_ok E c P (M r) (L (Suc r))"
    using assms(1,3) unfolding rounds_def by auto
  have "M (Suc r) (last [v]) \<le> L (Suc r) (hd [v]) + cost c [v]"
    using cl[unfolded closure_ok_def, THEN conjunct1, rule_format, of "[v]"]
      segment_single[OF assms(2,4)] assms(4) by simp
  moreover have "L (Suc r) v \<le> M r v"
    using sw assms(4) unfolding sweep_ok_def by blast
  ultimately show ?thesis
    by simp
qed

lemma rounds_mono_le:
  assumes "rounds E c P cs K L M" "covers P cs" "r \<le> r'" "r' < K" "v \<in> P"
  shows "M r' v \<le> M r v"
  using assms(3,4)
proof (induction r' rule: dec_induct)
  case (step r')
  then show ?case
    using rounds_mono[OF assms(1,2) _ assms(5), of r'] by simp
qed simp

text \<open>A walk of \<open>k\<close> segments is paid for by round \<open>k - 1\<close>.\<close>

lemma rounds_nseg:
  assumes R: "rounds E c P cs K L M" and "nseg cs Q k X" "walk E Q" "set Q \<subseteq> P" "k \<le> K"
  shows "M (k - 1) (last Q) \<le> cost c Q"
  using assms(2-5)
proof (induction rule: nseg.induct)
  case (one xs)
  have "hd xs \<in> P"
    using one.prems(1,2) by (cases xs) auto
  then have "L 0 (hd xs) = 0"
    using R unfolding rounds_def by blast
  moreover have "closure_ok E c P cs (L 0) (M 0)"
    using R one.prems(3) unfolding rounds_def by simp
  ultimately show ?case
    using one unfolding closure_ok_def by fastforce
next
  case (more ys k Y xs)
  have k: "1 \<le> k"
    by (rule nseg_pos[OF more.hyps(1)])
  have ys: "ys \<noteq> []"
  proof -
    obtain pre where "ys = pre @ Y"
      using nseg_suffix[OF more.hyps(1)] by blast
    moreover have "Y \<noteq> []"
      using nseg_segment[OF more.hyps(1)] by (simp add: segment_def)
    ultimately show ?thesis by simp
  qed
  have xs: "xs \<noteq> []"
    using more.hyps(2) by (simp add: segment_def)
  obtain x xt where xs_eq: "xs = x # xt"
    using xs by (cases xs) auto
  have w: "walk E (ys @ [x])" "walk E xs"
    using more.prems(1) walk_append[of E ys x xt] xs_eq by simp_all
  have wy: "walk E ys"
    using walk_appendD[OF w(1) ys] .
  have e: "(last ys, x) \<in> E"
    using w(1) walk_snoc[OF ys] by simp
  have sy: "set ys \<subseteq> P"
    using more.prems(2) by simp
  have IH: "M (k - 1) (last ys) \<le> cost c ys"
    using more.IH[OF wy sy] more.prems(3) by simp
  have Pin: "last ys \<in> P" "x \<in> P" "set xs \<subseteq> P"
    using more.prems(2) ys xs_eq by auto
  have "k - 1 < K" "k < K"
    using more.prems(3) k by simp_all
  then have "sweep_ok E c P (M (k - 1)) (L (Suc (k - 1)))" and cl: "closure_ok E c P cs (L k) (M k)"
    using R unfolding rounds_def by blast+
  then have sw: "sweep_ok E c P (M (k - 1)) (L k)"
    using k by simp
  have "L k x \<le> M (k - 1) (last ys) + c (last ys) x"
    using sw Pin e unfolding sweep_ok_def by blast
  moreover have "M k (last xs) \<le> L k (hd xs) + cost c xs"
    using cl w(2) Pin(3) more.hyps(2) unfolding closure_ok_def by blast
  moreover have "cost c (ys @ xs) = cost c (ys @ [x]) + cost c xs"
    using cost_append[of c ys x xt] xs_eq by simp
  moreover have "cost c (ys @ [x]) = cost c ys + c (last ys) x"
    by (rule cost_snoc[OF ys])
  ultimately show ?case
    using IH xs_eq xs by simp
qed

text \<open>
  If every vertex has a shortest walk of at most \<open>K\<close> segments, the round with index
  \<open>K - 1\<close> returns: its labels are the distances, and the pass after it changes nothing.
\<close>

theorem rounds_return:
  assumes R: "rounds E c P cs K L M" and cov: "covers P cs" and K: "1 \<le> K"
    and short: "\<And>v. v \<in> P \<Longrightarrow> \<exists>Q k X. Q \<in> walks_to E P v
                  \<and> (\<forall>xs \<in> walks_to E P v. cost c Q \<le> cost c xs) \<and> nseg cs Q k X \<and> k \<le> K"
  shows "\<forall>v\<in>P. L K v = M (K - 1) v"
proof
  fix v assume v: "v \<in> P"
  have dist: "M (K - 1) u = cost c Q"
    if u: "u \<in> P" and Qw: "Q \<in> walks_to E P u"
      and Qm: "\<forall>xs \<in> walks_to E P u. cost c Q \<le> cost c xs" for u Q
  proof -
    obtain Q' k X where Q': "Q' \<in> walks_to E P u" "\<forall>xs \<in> walks_to E P u. cost c Q' \<le> cost c xs"
      "nseg cs Q' k X" "k \<le> K"
      using short[OF u] by blast
    have eq: "cost c Q' = cost c Q"
      using Q'(1,2) Qw Qm by force
    have wQ': "walk E Q'" "set Q' \<subseteq> P" "last Q' = u"
      using Q'(1) unfolding walks_to_def by auto
    have "M (k - 1) u \<le> cost c Q'"
      using rounds_nseg[OF R Q'(3) wQ'(1,2) Q'(4)] wQ'(3) by simp
    moreover have "M (K - 1) u \<le> M (k - 1) u"
      using rounds_mono_le[OF R cov _ _ u, of "k - 1" "K - 1"] Q'(4) K by simp
    moreover obtain W where "W \<in> walks_to E P u" "cost c W \<le> M (K - 1) u"
      using rounds_realized(2)[OF R, of "K - 1"] K u unfolding realized_def by fastforce
    ultimately show ?thesis
      using Q'(2) eq by fastforce
  qed
  obtain Q k X where Q: "Q \<in> walks_to E P v" "\<forall>xs \<in> walks_to E P v. cost c Q \<le> cost c xs"
    using short[OF v] by blast
  have Mv: "M (K - 1) v = cost c Q"
    by (rule dist[OF v Q])
  have "K - 1 < K"
    using K by simp
  then have "sweep_ok E c P (M (K - 1)) (L (Suc (K - 1)))"
    using R unfolding rounds_def by blast
  then have sw: "sweep_ok E c P (M (K - 1)) (L K)"
    using K by simp
  have "L K v \<le> M (K - 1) v"
    using sw v unfolding sweep_ok_def by blast
  moreover have "cost c Q \<le> L K v"
  proof -
    have "L K v = M (K - 1) v \<or> (\<exists>u\<in>P. (u, v) \<in> E \<and> L K v = M (K - 1) u + c u v)"
      using sw v unfolding sweep_ok_def by blast
    then show ?thesis
    proof
      assume "\<exists>u\<in>P. (u, v) \<in> E \<and> L K v = M (K - 1) u + c u v"
      then obtain u where u: "u \<in> P" "(u, v) \<in> E" "L K v = M (K - 1) u + c u v"
        by blast
      obtain Qu where Qu: "Qu \<in> walks_to E P u" "\<forall>xs \<in> walks_to E P u. cost c Qu \<le> cost c xs"
        using short[OF u(1)] by blast
      have wu: "walk E Qu" "set Qu \<subseteq> P" "last Qu = u" "Qu \<noteq> []"
        using Qu(1) unfolding walks_to_def walk_def by auto
      have "Qu @ [v] \<in> walks_to E P v"
        using wu u v walk_snoc[OF wu(4)] unfolding walks_to_def by auto
      then have "cost c Q \<le> cost c (Qu @ [v])"
        using Q(2) by blast
      also have "\<dots> = cost c Qu + c u v"
        using cost_snoc[OF wu(4)] wu(3) by simp
      also have "\<dots> = L K v"
        using dist[OF u(1) Qu] u(3) by simp
      finally show ?thesis .
    qed (use Mv in simp)
  qed
  ultimately show "L K v = M (K - 1) v"
    using Mv by simp
qed

text \<open>
  With \<open>restricted\<close> costs and the call invariant, the shortest walks of \<open>short_shortest_walk\<close>
  need at most \<open>min B |P|\<close> segments, when every break costs \<open>t\<close> and \<open>2d \<le> B t\<close>.
\<close>

lemma few_segments:
  assumes R: "restricted E c" and lower: "\<forall>(u, v) \<in> E. -2 \<le> c u v"
    and P: "finite P" "v \<in> P" and inv: "call_inv E c P d" and d: "1 \<le> d"
    and cov: "covers P cs" and bc: "breaks_cost E c P cs t" and t: "1 \<le> t" and B: "2 * d \<le> B * t"
  shows "\<exists>Q k X. Q \<in> walks_to E P v \<and> (\<forall>xs \<in> walks_to E P v. cost c Q \<le> cost c xs)
           \<and> nseg cs Q k X \<and> k \<le> min B (card P)"
proof -
  obtain Q where Q: "Q \<in> walks_to E P v" "\<And>xs. xs \<in> walks_to E P v \<Longrightarrow> cost c Q \<le> cost c xs"
    "posc c Q < 2 * d" "length Q \<le> card P"
    using short_shortest_walk[OF R lower P inv d] by blast
  have w: "walk E Q" "set Q \<subseteq> P" "Q \<noteq> []"
    using Q(1) unfolding walks_to_def walk_def by auto
  obtain k X where kX: "nseg cs Q k X" "(k - 1) * t + posc c X \<le> posc c Q"
    using nseg_by_cost[OF bc cov w(1,2)] by blast
  have "(k - 1) * t < B * t"
    using kX(2) Q(3) B by linarith
  then have kB: "k \<le> B"
    using t nseg_pos[OF kX(1)] by (metis Suc_diff_1 Suc_leI less_le_trans mult_less_cancel2 not_less
        zero_less_one)
  obtain X' where X': "nseg cs Q (length Q) X'"
    using nseg_trivial[OF cov w(3,2)] by blast
  show ?thesis
  proof (cases "k \<le> length Q")
    case True
    then show ?thesis
      using Q(1,2,4) kX(1) kB by (intro exI[of _ Q] exI[of _ k] exI[of _ X]) auto
  next
    case False
    then show ?thesis
      using Q(1,2,4) X' kB by (intro exI[of _ Q] exI[of _ "length Q"] exI[of _ X']) auto
  qed
qed

text \<open>
  So \<open>merge\<close> returns by round \<open>min B |P| - 1\<close>. The code allows rounds up to
  \<open>min(bound, |P| - 1)\<close> with \<open>bound = 128 S \<ge> B - 1\<close> (line 393), so it never reaches the
  \<open>NegativeCycle\<close> after the loop (line 430).
\<close>

theorem merge_returns:
  assumes R: "restricted E c" and lower: "\<forall>(u, v) \<in> E. -2 \<le> c u v"
    and P: "finite P" "P \<noteq> {}" and inv: "call_inv E c P d" and d: "1 \<le> d"
    and cov: "covers P cs" and bc: "breaks_cost E c P cs t" and t: "1 \<le> t" and B: "2 * d \<le> B * t"
    and B1: "1 \<le> B" and run: "rounds E c P cs (min B (card P)) L M"
  shows "\<forall>v\<in>P. L (min B (card P)) v = M (min B (card P) - 1) v"
proof (rule rounds_return[OF run cov])
  show "1 \<le> min B (card P)"
    using B1 P by (simp add: Suc_leI card_gt_0_iff)
  show "\<exists>Q k X. Q \<in> walks_to E P v \<and> (\<forall>xs\<in>walks_to E P v. cost c Q \<le> cost c xs)
          \<and> nseg cs Q k X \<and> k \<le> min B (card P)" if "v \<in> P" for v
    using few_segments[OF R lower P(1) that inv d cov bc t B] .
qed

section \<open>Breaks cost a shell\<close>

text \<open>
  A light cover (lines 296--318) is a list of balls grown one after another. Ball \<open>i\<close> lives
  in \<open>region i\<close>, the piece minus the earlier cores, and measures the positive part of walks
  from its center (\<open>out\<close> side, line 303) or to it (\<open>in\<close> side). Its core and pad are the
  vertices within radii \<open>\<kappa> i\<close> and \<open>\<rho> i\<close>, and the shell between them is at least \<open>t - 1\<close>
  wide (line 258). The ball's distances are exact up to the pad (line 259). The cover lists
  the pads and the rest; the in side lists them in reverse (line 316).
\<close>

locale light_balls =
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and P :: "'v set"
    and cores pads :: "'v set list" and \<delta> :: "nat \<Rightarrow> 'v \<Rightarrow> enat" and \<kappa> \<rho> :: "nat \<Rightarrow> nat"
    and t :: nat
  assumes len: "length pads = length cores"
    and core: "\<And>i. i < length cores \<Longrightarrow>
               cores ! i = {v \<in> P - \<Union>(set (take i cores)). \<delta> i v \<le> enat (\<kappa> i)}"
    and pad: "\<And>i. i < length cores \<Longrightarrow>
               pads ! i = {v \<in> P - \<Union>(set (take i cores)). \<delta> i v \<le> enat (\<rho> i)}"
    and width: "\<And>i. i < length cores \<Longrightarrow> \<kappa> i + t \<le> \<rho> i + 1"
    and t: "1 \<le> t"
begin

abbreviation "k \<equiv> length cores"

definition region :: "nat \<Rightarrow> 'v set" where
  "region i = P - \<Union>(set (take i cores))"

definition rest :: "'v set" where
  "rest = P - \<Union>(set cores)"

lemma in_region: "x \<in> region i \<longleftrightarrow> x \<in> P \<and> (\<forall>l<min i k. x \<notin> cores ! l)"
proof -
  have "y \<in> set (take i cores) \<longleftrightarrow> (\<exists>l<min i k. cores ! l = y)" for y
    by (auto simp: in_set_conv_nth)
  then show ?thesis
    unfolding region_def by blast
qed

lemma core_region: "i < k \<Longrightarrow> x \<in> cores ! i \<Longrightarrow> x \<in> region i \<and> \<delta> i x \<le> enat (\<kappa> i)"
  using core unfolding region_def by auto

lemma pad_region: "i < k \<Longrightarrow> x \<in> pads ! i \<longleftrightarrow> x \<in> region i \<and> \<delta> i x \<le> enat (\<rho> i)"
  using pad unfolding region_def by auto

lemma core_pad:
  assumes "i < k" "x \<in> cores ! i"
  shows "x \<in> pads ! i"
proof -
  have "\<kappa> i \<le> \<rho> i"
    using width[OF assms(1)] t by simp
  then have "\<delta> i x \<le> enat (\<rho> i)"
    using core_region[OF assms] by (meson enat_ord_simps(1) order_trans)
  then show ?thesis
    using pad_region[OF assms(1)] core_region[OF assms] by simp
qed

lemma core_later: "i < k \<Longrightarrow> x \<in> cores ! i \<Longrightarrow> i < l \<Longrightarrow> x \<notin> region l"
  unfolding in_region by auto

lemma rest_iff: "x \<in> rest \<longleftrightarrow> x \<in> P \<and> (\<forall>l<k. x \<notin> cores ! l)"
proof -
  have "y \<in> set cores \<longleftrightarrow> (\<exists>l<k. cores ! l = y)" for y
    by (auto simp: in_set_conv_nth)
  then show ?thesis
    unfolding rest_def by blast
qed

lemma P_cases: "x \<in> P \<Longrightarrow> x \<in> rest \<or> (\<exists>i<k. x \<in> cores ! i)"
  unfolding rest_iff by blast

text \<open>Crossing a shell: from within the core radius to beyond the pad radius costs \<open>t\<close>.\<close>

lemma shell_cost:
  assumes "\<delta> i y \<le> enat (\<kappa> i + p)" "\<not> \<delta> i y \<le> enat (\<rho> i)" "i < k"
  shows "t \<le> p"
proof -
  have "enat (\<rho> i) < enat (\<kappa> i + p)"
    using assms(1,2) by (meson le_less_trans not_le)
  then show ?thesis
    using width[OF assms(3)] by simp
qed

end

lemma enat_tri: "a \<le> enat x \<Longrightarrow> b \<le> a + enat p \<Longrightarrow> b \<le> enat (x + p)"
  by (metis add_right_mono order_trans plus_enat_simps(1))

lemma enat_tri_in: "enat r < a + enat q \<Longrightarrow> a \<le> enat p + b \<Longrightarrow> enat r < b + enat (p + q)"
proof -
  assume 1: "enat r < a + enat q" and 2: "a \<le> enat p + b"
  have "a + enat q \<le> enat p + b + enat q"
    using 2 by (rule add_right_mono)
  also have "\<dots> = b + enat (p + q)"
    by (cases b) (simp_all add: algebra_simps)
  finally show ?thesis
    using 1 by simp
qed

subsection \<open>The out side\<close>

locale light_out = light_balls +
  assumes tri: "\<And>i x y. i < length cores \<Longrightarrow> x \<in> region i \<Longrightarrow> y \<in> region i \<Longrightarrow> (x, y) \<in> E
                \<Longrightarrow> \<delta> i y \<le> \<delta> i x + enat (nat (c x y))"
begin

definition cs where
  "cs = pads @ [rest]"

lemma cs_len: "length cs = Suc k" "gtop cs = k"
  unfolding cs_def using len by simp_all

lemma cs_nth: "i < k \<Longrightarrow> cs ! i = pads ! i" "cs ! k = rest"
  unfolding cs_def using len by (simp_all add: nth_append)

lemma covers_cs: "covers P cs"
  unfolding covers_def cs_len
proof
  fix x assume "x \<in> P"
  then show "\<exists>j<Suc k. x \<in> cs ! j"
    using P_cases core_pad cs_nth by (metis less_Suc_eq)
qed

text \<open>
  Invariant of the greedy run at a pad color \<open>j\<close>: either a whole shell was already paid for,
  or the walk's positive part covers the distance from the core radius.
\<close>

lemma breaks: "breaks_cost E c P cs t"
proof (rule breaks_costI[where I = "\<lambda>ys j. j < k \<longrightarrow> t \<le> posc c ys \<or> \<delta> j (last ys) \<le> enat (\<kappa> j + posc c ys)"])
  text \<open>A run that starts at a pad color starts in that pad's core.\<close>
  fix x j assume x: "x \<in> P" and g: "gmax cs (gtop cs) x = Some j"
  show "j < k \<longrightarrow> t \<le> posc c [x] \<or> \<delta> j (last [x]) \<le> enat (\<kappa> j + posc c [x])"
  proof
    assume j: "j < k"
    have xj: "x \<in> pads ! j"
      using gmax_SomeD(3)[OF g] cs_nth(1)[OF j] by simp
    have "\<exists>i<k. x \<in> cores ! i"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      then have "x \<in> cs ! k"
        using x cs_nth(2) rest_iff by simp
      then have "k \<le> j"
        using gmax_SomeD(4)[OF g, of k] cs_len by simp
      then show False using j by simp
    qed
    then obtain i where i: "i < k" "x \<in> cores ! i" by blast
    have "i = j"
    proof (rule ccontr)
      assume "i \<noteq> j"
      then consider "i < j" | "j < i" by linarith
      then show False
      proof cases
        case 1
        then show False using core_later[OF i 1] xj pad_region j by blast
      next
        case 2
        have "x \<in> cs ! i"
          using core_pad[OF i] cs_nth(1)[OF i(1)] by simp
        then have "i \<le> j"
          using gmax_SomeD(4)[OF g, of i] cs_len i(1) by simp
        then show False using 2 by simp
      qed
    qed
    then show "t \<le> posc c [x] \<or> \<delta> j (last [x]) \<le> enat (\<kappa> j + posc c [x])"
      using core_region i by simp
  qed
next
  fix ys x j j'
  assume I: "j < k \<longrightarrow> t \<le> posc c ys \<or> \<delta> j (last ys) \<le> enat (\<kappa> j + posc c ys)"
    and ne: "ys \<noteq> []" and w: "walk E (ys @ [x])" and sP: "set (ys @ [x]) \<subseteq> P"
    and ly: "last ys \<in> cs ! j" and jl: "j < length cs" and g: "gmax cs j x = Some j'"
  have e: "(last ys, x) \<in> E"
    using w walk_snoc[OF ne] by simp
  have pp: "posc c (ys @ [x]) = posc c ys + nat (c (last ys) x)"
    by (rule posc_snoc[OF ne])
  have j'j: "j' \<le> j" and xj': "x \<in> cs ! j'"
    using gmax_SomeD[OF g] by auto
  have none: "\<And>i. j' < i \<Longrightarrow> i \<le> j \<Longrightarrow> x \<notin> cs ! i"
    using gmax_SomeD(4)[OF g] jl by fastforce
  show "j' < k \<longrightarrow> t \<le> posc c (ys @ [x]) \<or> \<delta> j' (last (ys @ [x])) \<le> enat (\<kappa> j' + posc c (ys @ [x]))"
  proof
    assume j': "j' < k"
    show "t \<le> posc c (ys @ [x]) \<or> \<delta> j' (last (ys @ [x])) \<le> enat (\<kappa> j' + posc c (ys @ [x]))"
    proof (cases "j' = j")
      case True
      have "last ys \<in> region j" "x \<in> region j"
        using ly xj' True j' cs_nth pad_region by auto
      then have tr: "\<delta> j x \<le> \<delta> j (last ys) + enat (nat (c (last ys) x))"
        using tri True j' e by blast
      show ?thesis
      proof (cases "t \<le> posc c ys")
        case True
        then show ?thesis using pp by simp
      next
        case False
        then have "\<delta> j (last ys) \<le> enat (\<kappa> j + posc c ys)"
          using I True j' by simp
        from enat_tri[OF this tr] show ?thesis
          using pp True by (simp add: add.assoc)
      qed
    next
      case False
      then have lt: "j' < j" using j'j by simp
      show ?thesis
      proof (cases "x \<in> cores ! j'")
        case True
        have "\<delta> j' x \<le> enat (\<kappa> j')"
          using core_region[OF j' True] by simp
        also have "\<dots> \<le> enat (\<kappa> j' + posc c (ys @ [x]))"
          by simp
        finally show ?thesis by simp
      next
        case nc: False
        text \<open>The run entered pad \<open>j'\<close> at its shell, so it left pad \<open>j\<close>, crossing a shell.\<close>
        have xr': "x \<in> region j'"
          using xj' cs_nth(1)[OF j'] pad_region[OF j'] by simp
        have nocore: "x \<notin> cores ! i" if "i < k" "i \<le> j" for i
        proof
          assume xi: "x \<in> cores ! i"
          consider "i < j'" | "i = j'" | "j' < i" by linarith
          then show False
          proof cases
            case 1 then show False using core_later[OF that(1) xi 1] xr' by blast
          next
            case 2 then show False using nc xi by simp
          next
            case 3 then show False
              using none[OF 3 that(2)] core_pad[OF that(1) xi] cs_nth(1)[OF that(1)] by simp
          qed
        qed
        have jk: "j < k"
        proof (rule ccontr)
          assume "\<not> j < k"
          then have "j = k" using jl cs_len by simp
          then have "x \<in> rest"
            using nocore sP rest_iff by auto
          then show False
            using none[of k] lt \<open>j = k\<close> cs_nth(2) by simp
        qed
        have xr: "x \<in> region j"
          using xr' nocore jk unfolding in_region by auto
        have xnp: "x \<notin> pads ! j"
          using none[OF lt] cs_nth(1)[OF jk] by simp
        have lr: "last ys \<in> region j"
          using ly cs_nth(1)[OF jk] pad_region[OF jk] by simp
        have tr: "\<delta> j x \<le> \<delta> j (last ys) + enat (nat (c (last ys) x))"
          using tri[OF jk lr xr e] .
        have "t \<le> posc c (ys @ [x])"
        proof (cases "t \<le> posc c ys")
          case True then show ?thesis using pp by simp
        next
          case False
          then have "\<delta> j (last ys) \<le> enat (\<kappa> j + posc c ys)"
            using I jk by simp
          from enat_tri[OF this tr] have "\<delta> j x \<le> enat (\<kappa> j + posc c (ys @ [x]))"
            using pp by (simp add: add.assoc)
          then show ?thesis
            using shell_cost[OF _ _ jk] xnp pad_region[OF jk] xr by blast
        qed
        then show ?thesis by simp
      qed
    qed
  qed
next
  fix ys x j
  assume I: "j < k \<longrightarrow> t \<le> posc c ys \<or> \<delta> j (last ys) \<le> enat (\<kappa> j + posc c ys)"
    and ne: "ys \<noteq> []" and w: "walk E (ys @ [x])" and sP: "set (ys @ [x]) \<subseteq> P"
    and ly: "last ys \<in> cs ! j" and jl: "j < length cs" and g: "gmax cs j x = None"
  have e: "(last ys, x) \<in> E"
    using w walk_snoc[OF ne] by simp
  have pp: "posc c (ys @ [x]) = posc c ys + nat (c (last ys) x)"
    by (rule posc_snoc[OF ne])
  have none: "\<And>i. i \<le> j \<Longrightarrow> x \<notin> cs ! i"
    using g jl unfolding gmax_None by auto
  have xP: "x \<in> P" using sP by simp
  have nocore: "x \<notin> cores ! i" if "i < k" "i \<le> j" for i
    using none[OF that(2)] core_pad[OF that(1)] cs_nth(1)[OF that(1)] by blast
  have jk: "j < k"
  proof (rule ccontr)
    assume "\<not> j < k"
    then have "j = k" using jl cs_len by simp
    then have "x \<in> rest" using nocore xP rest_iff by auto
    then show False using none[of k] \<open>j = k\<close> cs_nth(2) by simp
  qed
  have xr: "x \<in> region j"
    using xP nocore jk unfolding in_region by auto
  have xnp: "x \<notin> pads ! j"
    using none[of j] cs_nth(1)[OF jk] by simp
  have lr: "last ys \<in> region j"
    using ly cs_nth(1)[OF jk] pad_region[OF jk] by simp
  have tr: "\<delta> j x \<le> \<delta> j (last ys) + enat (nat (c (last ys) x))"
    using tri[OF jk lr xr e] .
  show "t \<le> posc c (ys @ [x])"
  proof (cases "t \<le> posc c ys")
    case True then show ?thesis using pp by simp
  next
    case False
    then have "\<delta> j (last ys) \<le> enat (\<kappa> j + posc c ys)"
      using I jk by simp
    from enat_tri[OF this tr] have "\<delta> j x \<le> enat (\<kappa> j + posc c (ys @ [x]))"
      using pp by (simp add: add.assoc)
    then show ?thesis
      using shell_cost[OF _ _ jk] xnp pad_region[OF jk] xr by blast
  qed
qed

end

lemma (in light_balls) region_anti:
  assumes "i \<le> l"
  shows "region l \<subseteq> region i"
proof
  fix x assume "x \<in> region l"
  then have "x \<in> P" "\<forall>m<min l k. x \<notin> cores ! m"
    unfolding in_region by auto
  moreover have "min i k \<le> min l k"
    using assms by simp
  ultimately show "x \<in> region i"
    unfolding in_region by auto
qed

lemma enat_less_add: "enat r < a \<Longrightarrow> enat r < a + enat q"
  by (cases a) auto

lemma enat_shell: "enat r < a + enat q \<Longrightarrow> a \<le> enat p + enat x \<Longrightarrow> x + t \<le> r + 1 \<Longrightarrow> t \<le> p + q"
proof -
  assume 1: "enat r < a + enat q" and 2: "a \<le> enat p + enat x" and 3: "x + t \<le> r + 1"
  have "a + enat q \<le> enat (p + x + q)"
    using 2 by (metis add_right_mono plus_enat_simps(1))
  then have "r < p + x + q"
    using 1 by (meson enat_ord_simps(2) less_le_trans)
  then show ?thesis using 3 by linarith
qed

subsection \<open>The in side\<close>

locale light_in = light_balls +
  assumes tri: "\<And>i x y. i < length cores \<Longrightarrow> x \<in> region i \<Longrightarrow> y \<in> region i \<Longrightarrow> (x, y) \<in> E
                \<Longrightarrow> \<delta> i x \<le> enat (nat (c x y)) + \<delta> i y"
begin

text \<open>Colors: the rest is 0, and the pad accepted \<open>i\<close>-th has color \<open>k - i\<close>.\<close>

definition cs where
  "cs = rest # rev pads"

lemma cs_len: "length cs = Suc k" "gtop cs = k"
  unfolding cs_def using len by simp_all

lemma cs_nth: "cs ! 0 = rest" "i < k \<Longrightarrow> cs ! (k - i) = pads ! i"
  unfolding cs_def using len by (simp_all add: rev_nth Suc_diff_Suc)

lemma cs_cases:
  assumes "j < Suc k"
  shows "j = 0 \<and> cs ! j = rest \<or> (0 < j \<and> cs ! j = pads ! (k - j))"
proof (cases "j = 0")
  case True
  then show ?thesis using cs_nth(1) by simp
next
  case False
  then have "k - j < k" "k - (k - j) = j"
    using assms by auto
  then show ?thesis
    using cs_nth(2)[of "k - j"] False by simp
qed

lemma covers_cs: "covers P cs"
  unfolding covers_def cs_len
proof
  fix x assume "x \<in> P"
  then show "\<exists>j<Suc k. x \<in> cs ! j"
    using P_cases core_pad cs_nth by (metis diff_less_Suc zero_less_Suc)
qed

text \<open>A vertex at a color below pad \<open>i\<close>'s lies in ball \<open>i\<close>'s region.\<close>

lemma below_region:
  assumes "j < Suc k" "x \<in> cs ! j" "i < k" "j < k - i"
  shows "x \<in> region i"
proof -
  consider "j = 0" "cs ! j = rest" | "0 < j" "cs ! j = pads ! (k - j)"
    using cs_cases[OF assms(1)] by blast
  then show ?thesis
  proof cases
    case 1
    then show ?thesis using assms(2) rest_iff in_region by auto
  next
    case 2
    have "k - j < k" "i \<le> k - j"
      using 2(1) assms(1,4) by linarith+
    then show ?thesis
      using assms(2) 2(2) pad_region region_anti by blast
  qed
qed

lemma breaks: "breaks_cost E c P cs t"
proof (rule breaks_costI[where I = "\<lambda>ys j. \<forall>i<k. j < k - i \<longrightarrow>
                                    t \<le> posc c ys \<or> enat (\<rho> i) < \<delta> i (last ys) + enat (posc c ys)"])
  fix x j assume x: "x \<in> P" and g: "gmax cs (gtop cs) x = Some j"
  show "\<forall>i<k. j < k - i \<longrightarrow> t \<le> posc c [x] \<or> enat (\<rho> i) < \<delta> i (last [x]) + enat (posc c [x])"
  proof (intro allI impI)
    fix i assume i: "i < k" and ji: "j < k - i"
    have "x \<notin> pads ! i"
    proof
      assume "x \<in> pads ! i"
      then have "k - i \<le> j"
        using gmax_SomeD(4)[OF g, of "k - i"] cs_nth(2)[OF i] cs_len by simp
      then show False using ji by simp
    qed
    moreover have "x \<in> region i"
      using below_region[OF _ gmax_SomeD(3)[OF g] i ji] gmax_SomeD(2)[OF g] cs_len by simp
    ultimately show "t \<le> posc c [x] \<or> enat (\<rho> i) < \<delta> i (last [x]) + enat (posc c [x])"
      using pad_region[OF i] by (simp add: not_le)
  qed
next
  fix ys x j j'
  assume I: "\<forall>i<k. j < k - i \<longrightarrow> t \<le> posc c ys \<or> enat (\<rho> i) < \<delta> i (last ys) + enat (posc c ys)"
    and ne: "ys \<noteq> []" and w: "walk E (ys @ [x])" and sP: "set (ys @ [x]) \<subseteq> P"
    and ly: "last ys \<in> cs ! j" and jl: "j < length cs" and g: "gmax cs j x = Some j'"
  have e: "(last ys, x) \<in> E"
    using w walk_snoc[OF ne] by simp
  have pp: "posc c (ys @ [x]) = posc c ys + nat (c (last ys) x)"
    by (rule posc_snoc[OF ne])
  have j'j: "j' \<le> j" and xj': "x \<in> cs ! j'" and j'l: "j' < length cs"
    using gmax_SomeD[OF g] by auto
  show "\<forall>i<k. j' < k - i \<longrightarrow> t \<le> posc c (ys @ [x]) \<or>
          enat (\<rho> i) < \<delta> i (last (ys @ [x])) + enat (posc c (ys @ [x]))"
  proof (intro allI impI)
    fix i assume i: "i < k" and ji: "j' < k - i"
    have xr: "x \<in> region i"
      using below_region[OF _ xj' i ji] j'l cs_len by simp
    show "t \<le> posc c (ys @ [x]) \<or> enat (\<rho> i) < \<delta> i (last (ys @ [x])) + enat (posc c (ys @ [x]))"
    proof (cases "j < k - i")
      case True
      have lr: "last ys \<in> region i"
        using below_region[OF _ ly i True] jl cs_len by simp
      have tr: "\<delta> i (last ys) \<le> enat (nat (c (last ys) x)) + \<delta> i x"
        using tri[OF i lr xr e] .
      show ?thesis
      proof (cases "t \<le> posc c ys")
        case True then show ?thesis using pp by simp
      next
        case False
        then have "enat (\<rho> i) < \<delta> i (last ys) + enat (posc c ys)"
          using I i \<open>j < k - i\<close> by blast
        from enat_tri_in[OF this tr] show ?thesis
          using pp by (simp add: add.commute)
      qed
    next
      case False
      have "x \<notin> pads ! i"
      proof
        assume "x \<in> pads ! i"
        then have "k - i \<le> j'"
          using gmax_SomeD(4)[OF g, of "k - i"] cs_nth(2)[OF i] cs_len False by simp
        then show False using ji by simp
      qed
      then have "enat (\<rho> i) < \<delta> i x"
        using pad_region[OF i] xr by (simp add: not_le)
      then show ?thesis
        using enat_less_add by simp
    qed
  qed
next
  fix ys x j
  assume I: "\<forall>i<k. j < k - i \<longrightarrow> t \<le> posc c ys \<or> enat (\<rho> i) < \<delta> i (last ys) + enat (posc c ys)"
    and ne: "ys \<noteq> []" and w: "walk E (ys @ [x])" and sP: "set (ys @ [x]) \<subseteq> P"
    and ly: "last ys \<in> cs ! j" and jl: "j < length cs" and g: "gmax cs j x = None"
  have e: "(last ys, x) \<in> E"
    using w walk_snoc[OF ne] by simp
  have pp: "posc c (ys @ [x]) = posc c ys + nat (c (last ys) x)"
    by (rule posc_snoc[OF ne])
  have none: "\<And>l. l \<le> j \<Longrightarrow> x \<notin> cs ! l"
    using g jl unfolding gmax_None by auto
  have xP: "x \<in> P" using sP by simp
  have "x \<notin> rest"
    using none[of 0] cs_nth(1) by simp
  then obtain i where i: "i < k" "x \<in> cores ! i"
    using P_cases[OF xP] by blast
  have ji: "j < k - i"
  proof (rule ccontr)
    assume "\<not> j < k - i"
    then show False
      using none[of "k - i"] core_pad[OF i] cs_nth(2)[OF i(1)] by simp
  qed
  have lr: "last ys \<in> region i"
    using below_region[OF _ ly i(1) ji] jl cs_len by simp
  have xr: "x \<in> region i" and xk: "\<delta> i x \<le> enat (\<kappa> i)"
    using core_region[OF i] by auto
  have tr: "\<delta> i (last ys) \<le> enat (nat (c (last ys) x)) + \<delta> i x"
    using tri[OF i(1) lr xr e] .
  then have tr': "\<delta> i (last ys) \<le> enat (nat (c (last ys) x)) + enat (\<kappa> i)"
    using xk by (meson add_left_mono order_trans)
  show "t \<le> posc c (ys @ [x])"
  proof (cases "t \<le> posc c ys")
    case True then show ?thesis using pp by simp
  next
    case False
    then have "enat (\<rho> i) < \<delta> i (last ys) + enat (posc c ys)"
      using I i(1) ji by blast
    from enat_shell[OF this tr' width[OF i(1)]] show ?thesis
      using pp by simp
  qed
qed

end

subsection \<open>The heavy cover\<close>

text \<open>
  A heavy cover (lines 322--337) uses one center with an out-ball and an in-ball, both
  over the whole piece. Its pieces are \<open>out.pad - in.core\<close>, \<open>out.pad \<inter> in.pad\<close> and
  \<open>P - out.core\<close>, in this order.
\<close>

locale heavy_balls =
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and P :: "'v set"
    and \<delta>o \<delta>i :: "'v \<Rightarrow> enat" and \<kappa>o \<rho>o \<kappa>i \<rho>i t :: nat
  assumes width: "\<kappa>o + t \<le> \<rho>o + 1" "\<kappa>i + t \<le> \<rho>i + 1" and t: "1 \<le> t"
    and tri_o: "\<And>x y. x \<in> P \<Longrightarrow> y \<in> P \<Longrightarrow> (x, y) \<in> E \<Longrightarrow> \<delta>o y \<le> \<delta>o x + enat (nat (c x y))"
    and tri_i: "\<And>x y. x \<in> P \<Longrightarrow> y \<in> P \<Longrightarrow> (x, y) \<in> E \<Longrightarrow> \<delta>i x \<le> enat (nat (c x y)) + \<delta>i y"
begin

definition "oc = {v \<in> P. \<delta>o v \<le> enat \<kappa>o}"
definition "op = {v \<in> P. \<delta>o v \<le> enat \<rho>o}"
definition "ic = {v \<in> P. \<delta>i v \<le> enat \<kappa>i}"
definition "ip = {v \<in> P. \<delta>i v \<le> enat \<rho>i}"
definition "cs = [op - ic, op \<inter> ip, P - oc]"

lemma sub: "oc \<subseteq> op" "ic \<subseteq> ip"
  using width t unfolding oc_def op_def ic_def ip_def
  by (auto intro: order_trans[of _ "enat _"])

lemma cs_simps: "length cs = 3" "gtop cs = 2" "cs ! 0 = op - ic" "cs ! 1 = op \<inter> ip" "cs ! 2 = P - oc"
  unfolding cs_def by simp_all

lemma covers_cs: "covers P cs"
  unfolding covers_def cs_simps
proof
  fix x assume x: "x \<in> P"
  show "\<exists>j<3. x \<in> cs ! j"
  proof (cases "x \<in> oc")
    case False then show ?thesis using x cs_simps(5) by (intro exI[of _ 2]) auto
  next
    case True
    then have xo: "x \<in> op" using sub by blast
    show ?thesis
    proof (cases "x \<in> ic")
      case True
      then have "x \<in> cs ! 1" using xo sub cs_simps(4) by blast
      then show ?thesis by (intro exI[of _ 1]) simp
    next
      case False
      then have "x \<in> cs ! 0" using xo cs_simps(3) by blast
      then show ?thesis by (intro exI[of _ 0]) simp
    qed
  qed
qed

lemma breaks: "breaks_cost E c P cs t"
proof (rule breaks_costI[where I = "\<lambda>ys j. (j \<le> 1 \<longrightarrow> t \<le> posc c ys \<or> \<delta>o (last ys) \<le> enat (\<kappa>o + posc c ys))
                                   \<and> (j = 0 \<longrightarrow> t \<le> posc c ys \<or> enat \<rho>i < \<delta>i (last ys) + enat (posc c ys))"])
  fix x j assume x: "x \<in> P" and g: "gmax cs (gtop cs) x = Some j"
  have j: "j \<le> 2" "x \<in> cs ! j" and mx: "\<And>i. i \<le> 2 \<Longrightarrow> x \<in> cs ! i \<Longrightarrow> i \<le> j"
    using gmax_SomeD[OF g] cs_simps by auto
  have o: "\<delta>o x \<le> enat \<kappa>o" if "j \<le> 1"
  proof -
    have "x \<notin> P - oc" using mx[of 2] that cs_simps by auto
    then show ?thesis using x unfolding oc_def by simp
  qed
  have i: "enat \<rho>i < \<delta>i x" if "j = 0"
  proof -
    have "x \<notin> op \<inter> ip" using mx[of 1] that cs_simps by auto
    moreover have "x \<in> op" using j that cs_simps by auto
    ultimately show ?thesis using x unfolding ip_def by (auto simp: not_le)
  qed
  show "(j \<le> 1 \<longrightarrow> t \<le> posc c [x] \<or> \<delta>o (last [x]) \<le> enat (\<kappa>o + posc c [x]))
      \<and> (j = 0 \<longrightarrow> t \<le> posc c [x] \<or> enat \<rho>i < \<delta>i (last [x]) + enat (posc c [x]))"
    using o i by simp
next
  fix ys x j j'
  assume I: "(j \<le> 1 \<longrightarrow> t \<le> posc c ys \<or> \<delta>o (last ys) \<le> enat (\<kappa>o + posc c ys))
           \<and> (j = 0 \<longrightarrow> t \<le> posc c ys \<or> enat \<rho>i < \<delta>i (last ys) + enat (posc c ys))"
    and ne: "ys \<noteq> []" and w: "walk E (ys @ [x])" and sP: "set (ys @ [x]) \<subseteq> P"
    and ly: "last ys \<in> cs ! j" and jl: "j < length cs" and g: "gmax cs j x = Some j'"
  have e: "(last ys, x) \<in> E"
    using w walk_snoc[OF ne] by simp
  have pp: "posc c (ys @ [x]) = posc c ys + nat (c (last ys) x)"
    by (rule posc_snoc[OF ne])
  have xP: "x \<in> P" and lP: "last ys \<in> P"
    using sP ne by auto
  have j': "j' \<le> j" "x \<in> cs ! j'" and mx: "\<And>i. i \<le> j \<Longrightarrow> i < 3 \<Longrightarrow> x \<in> cs ! i \<Longrightarrow> i \<le> j'"
    using gmax_SomeD[OF g] cs_simps by auto
  have A: "t \<le> posc c (ys @ [x]) \<or> \<delta>o x \<le> enat (\<kappa>o + posc c (ys @ [x]))" if "j' \<le> 1"
  proof (cases "j \<le> 1")
    case True
    have tr: "\<delta>o x \<le> \<delta>o (last ys) + enat (nat (c (last ys) x))"
      using tri_o[OF lP xP e] .
    show ?thesis
    proof (cases "t \<le> posc c ys")
      case True then show ?thesis using pp by simp
    next
      case False
      then have "\<delta>o (last ys) \<le> enat (\<kappa>o + posc c ys)"
        using I \<open>j \<le> 1\<close> by simp
      from enat_tri[OF this tr] show ?thesis
        using pp by (simp add: add.assoc)
    qed
  next
    case False
    have "x \<notin> P - oc" using mx[of 2] False that jl cs_simps by auto
    then have "\<delta>o x \<le> enat \<kappa>o" using xP unfolding oc_def by simp
    then have "\<delta>o x \<le> enat (\<kappa>o + posc c (ys @ [x]))"
      by (rule order_trans) simp
    then show ?thesis by simp
  qed
  have B: "t \<le> posc c (ys @ [x]) \<or> enat \<rho>i < \<delta>i x + enat (posc c (ys @ [x]))" if "j' = 0"
  proof (cases "j = 0")
    case True
    have tr: "\<delta>i (last ys) \<le> enat (nat (c (last ys) x)) + \<delta>i x"
      using tri_i[OF lP xP e] .
    show ?thesis
    proof (cases "t \<le> posc c ys")
      case True then show ?thesis using pp by simp
    next
      case False
      then have "enat \<rho>i < \<delta>i (last ys) + enat (posc c ys)"
        using I \<open>j = 0\<close> by simp
      from enat_tri_in[OF this tr] show ?thesis
        using pp by (simp add: add.commute)
    qed
  next
    case False
    have "x \<notin> op \<inter> ip" using mx[of 1] False that cs_simps by auto
    moreover have "x \<in> op" using j' that cs_simps by auto
    ultimately have "enat \<rho>i < \<delta>i x" using xP unfolding ip_def by (auto simp: not_le)
    then show ?thesis using enat_less_add by simp
  qed
  show "(j' \<le> 1 \<longrightarrow> t \<le> posc c (ys @ [x]) \<or> \<delta>o (last (ys @ [x])) \<le> enat (\<kappa>o + posc c (ys @ [x])))
      \<and> (j' = 0 \<longrightarrow> t \<le> posc c (ys @ [x]) \<or> enat \<rho>i < \<delta>i (last (ys @ [x])) + enat (posc c (ys @ [x])))"
    using A B by simp
next
  fix ys x j
  assume I: "(j \<le> 1 \<longrightarrow> t \<le> posc c ys \<or> \<delta>o (last ys) \<le> enat (\<kappa>o + posc c ys))
           \<and> (j = 0 \<longrightarrow> t \<le> posc c ys \<or> enat \<rho>i < \<delta>i (last ys) + enat (posc c ys))"
    and ne: "ys \<noteq> []" and w: "walk E (ys @ [x])" and sP: "set (ys @ [x]) \<subseteq> P"
    and ly: "last ys \<in> cs ! j" and jl: "j < length cs" and g: "gmax cs j x = None"
  have e: "(last ys, x) \<in> E"
    using w walk_snoc[OF ne] by simp
  have pp: "posc c (ys @ [x]) = posc c ys + nat (c (last ys) x)"
    by (rule posc_snoc[OF ne])
  have xP: "x \<in> P" and lP: "last ys \<in> P"
    using sP ne by auto
  have none: "\<And>i. i \<le> j \<Longrightarrow> x \<notin> cs ! i"
    using g jl cs_simps unfolding gmax_None by auto
  have j1: "j \<le> 1"
  proof (rule ccontr)
    assume "\<not> j \<le> 1"
    then have "x \<notin> cs ! 0" "x \<notin> cs ! 1" "x \<notin> cs ! 2" using none by auto
    then show False using xP sub unfolding cs_simps by blast
  qed
  show "t \<le> posc c (ys @ [x])"
  proof (cases "t \<le> posc c ys")
    case True then show ?thesis using pp by simp
  next
    case F: False
    show ?thesis
    proof (cases "x \<in> op")
      case False
      have tr: "\<delta>o x \<le> \<delta>o (last ys) + enat (nat (c (last ys) x))"
        using tri_o[OF lP xP e] .
      have "\<delta>o (last ys) \<le> enat (\<kappa>o + posc c ys)"
        using I j1 F by simp
      from enat_tri[OF this tr] have "\<delta>o x \<le> enat (\<kappa>o + posc c (ys @ [x]))"
        using pp by (simp add: add.assoc)
      moreover have "\<not> \<delta>o x \<le> enat \<rho>o" using False xP unfolding op_def by simp
      ultimately have "enat \<rho>o < enat (\<kappa>o + posc c (ys @ [x]))"
        by (meson le_less_trans not_le)
      then show ?thesis using width(1) by simp
    next
      case True
      have x0: "x \<notin> op - ic"
        using none[of 0] cs_simps(3) by simp
      then have xic: "x \<in> ic"
        using True by simp
      have "j = 0"
      proof (rule ccontr)
        assume "j \<noteq> 0"
        then have "x \<notin> op \<inter> ip"
          using none[of 1] j1 cs_simps(4) by simp
        then show False
          using True xic sub by blast
      qed
      note this xic
      then have xk: "\<delta>i x \<le> enat \<kappa>i" using xic unfolding ic_def by simp
      have tr: "\<delta>i (last ys) \<le> enat (nat (c (last ys) x)) + enat \<kappa>i"
        using tri_i[OF lP xP e] xk by (meson add_left_mono order_trans)
      have "enat \<rho>i < \<delta>i (last ys) + enat (posc c ys)"
        using I \<open>j = 0\<close> F by simp
      from enat_shell[OF this tr width(2)] show ?thesis
        using pp by simp
    qed
  qed
qed

end

section \<open>The scaled costs are restricted\<close>

text \<open>
  At scale \<open>j\<close> the code sets \<open>c(u, v) = min(4n + 4, \<lfloor>W(u, v) / 2\<^sup>j\<rfloor> + 2 + p u - p v)\<close>
  (line 511), where \<open>W\<close> is the weight shifted left. Without a negative closed walk in \<open>W\<close>,
  every closed walk then costs at least its length. A cycle without a capped edge loses
  less than one per edge to rounding and gains two. A simple cycle with a capped edge has
  at most \<open>n\<close> edges, and the others cost at least \<open>-2\<close> each (line 512).
\<close>

lemma cost_add: "cost (\<lambda>u v. f u v + g u v) xs = cost f xs + cost g xs"
  by (induction xs rule: induct_list012) auto

lemma cost_const: "cost (\<lambda>u v. k) xs = k * int (length xs - 1)"
  by (induction xs rule: induct_list012) (auto simp: algebra_simps)

lemma cost_telescope: "xs \<noteq> [] \<Longrightarrow> cost (\<lambda>u v. p u - p v) xs = p (hd xs) - p (last xs)"
  by (induction xs rule: induct_list012) auto

lemma cost_cong: "(\<And>u v. (u, v) \<in> set (edges_of xs) \<Longrightarrow> f u v = g u v) \<Longrightarrow> cost f xs = cost g xs"
  by (induction xs rule: induct_list012) auto

lemma cost_lower: "(\<And>u v. (u, v) \<in> set (edges_of xs) \<Longrightarrow> b \<le> f u v) \<Longrightarrow> b * int (length xs - 1) \<le> cost f xs"
  by (induction xs rule: induct_list012) (auto simp: algebra_simps add_mono)

lemma cost_one_big:
  assumes "(u0, v0) \<in> set (edges_of xs)" "a \<le> f u0 v0" "\<And>u v. (u, v) \<in> set (edges_of xs) \<Longrightarrow> b \<le> f u v"
  shows "a + b * int (length xs - 2) \<le> cost f xs"
  using assms
proof (induction xs rule: induct_list012)
  case (3 x y zs)
  show ?case
  proof (cases "(u0, v0) = (x, y)")
    case True
    have "b * int (length (y # zs) - 1) \<le> cost f (y # zs)"
      using 3(5) by (intro cost_lower) auto
    then show ?thesis
      using True 3(4) by simp
  next
    case False
    then have "a + b * int (length (y # zs) - 2) \<le> cost f (y # zs)"
      using 3 by auto
    moreover have "b \<le> f x y"
      using 3(5) by simp
    moreover have "length (y # zs) \<ge> 2"
      using 3(3) False by (cases zs) auto
    ultimately show ?thesis
      by (simp add: algebra_simps of_nat_diff)
  qed
qed auto

lemma div_lower: "a - (2 ^ j - 1) \<le> 2 ^ j * (a div 2 ^ j)" for a :: int
proof -
  have "a = 2 ^ j * (a div 2 ^ j) + a mod 2 ^ j"
    by simp
  moreover have "a mod 2 ^ j \<le> 2 ^ j - 1"
    using pos_mod_bound[of "2 ^ j" a] by simp
  ultimately show ?thesis
    by linarith
qed

lemma cost_div_lower:
  "cost W xs - int (length xs - 1) * (2 ^ j - 1) \<le> 2 ^ j * cost (\<lambda>u v. W u v div 2 ^ j) xs"
proof (induction xs rule: induct_list012)
  case (3 x y zs)
  have IH: "cost W (y # zs) - int (length zs) * (2 ^ j - 1)
              \<le> 2 ^ j * cost (\<lambda>u v. W u v div 2 ^ j) (y # zs)"
    using 3(2) by simp
  have d: "W x y - (2 ^ j - 1) \<le> 2 ^ j * (W x y div 2 ^ j)"
    by (rule div_lower)
  have l: "cost W (x # y # zs) - int (length (x # y # zs) - 1) * (2 ^ j - 1)
             = (W x y - (2 ^ j - 1)) + (cost W (y # zs) - int (length zs) * (2 ^ j - 1))"
    by (simp add: algebra_simps)
  have r: "2 ^ j * cost (\<lambda>u v. W u v div 2 ^ j) (x # y # zs)
             = 2 ^ j * (W x y div 2 ^ j) + 2 ^ j * cost (\<lambda>u v. W u v div 2 ^ j) (y # zs)"
    by (simp add: algebra_simps)
  show ?case
    unfolding l r using IH d by linarith
qed auto

lemma walk_set_E:
  "walk E xs \<Longrightarrow> 2 \<le> length xs \<Longrightarrow> E \<subseteq> V \<times> V \<Longrightarrow> set xs \<subseteq> V"
proof (induction xs rule: induct_list012)
  case (3 x y zs)
  then have "x \<in> V" "y \<in> V"
    by auto
  moreover have "set zs \<subseteq> V"
  proof (cases zs)
    case (Cons z zs')
    then show ?thesis using 3 by auto
  qed simp
  ultimately show ?case by simp
qed auto

theorem scaled_restricted:
  fixes W p :: "'v \<Rightarrow> 'v \<Rightarrow> int" and pr :: "'v \<Rightarrow> int" and limit :: int
  assumes V: "finite V" "E \<subseteq> V \<times> V"
    and nonneg: "\<And>C. walk E C \<Longrightarrow> 2 \<le> length C \<Longrightarrow> hd C = last C \<Longrightarrow> 0 \<le> cost W C"
    and c: "\<And>u v. c u v = min limit (W u v div 2 ^ j + 2 + pr u - pr v)"
    and lower: "\<And>u v. (u, v) \<in> E \<Longrightarrow> -2 \<le> c u v"
    and lim: "3 * int (card V) \<le> limit + 2"
  shows "restricted E c"
  unfolding restricted_def
proof (intro allI impI, elim conjE)
  fix C assume "walk E C" "2 \<le> length C" "hd C = last C"
  then show "int (length C - 1) \<le> cost c C"
  proof (induction "length C" arbitrary: C rule: less_induct)
    case less
    obtain x0 T where C: "C = x0 # T"
      using less.prems(2) by (cases C) auto
    have Tne: "T \<noteq> []"
      using less.prems(2) C by auto
    show ?case
    proof (cases "distinct T")
      case True
      have "set T \<subseteq> V"
        using walk_set_E[OF less.prems(1,2) V(2)] C by auto
      then have lenT: "length T \<le> card V"
        using True V(1) by (metis card_mono distinct_card)
      show ?thesis
      proof (cases "\<forall>(u, v) \<in> set (edges_of C). W u v div 2 ^ j + 2 + pr u - pr v \<le> limit")
        case True
        then have "cost c C = cost (\<lambda>u v. W u v div 2 ^ j) C + cost (\<lambda>u v. 2) C + cost (\<lambda>u v. pr u - pr v) C"
          by (subst cost_cong[where g = "\<lambda>u v. W u v div 2 ^ j + 2 + (pr u - pr v)"])
            (auto simp: c cost_add)
        also have "cost (\<lambda>u v. pr u - pr v) C = 0"
          using cost_telescope[of C pr] less.prems(3) C by simp
        also have "cost (\<lambda>u v. 2) C = 2 * int (length C - 1)"
          by (simp add: cost_const)
        finally have eq: "cost c C = cost (\<lambda>u v. W u v div 2 ^ j) C + 2 * int (length C - 1)"
          by simp
        have "0 \<le> cost W C"
          using nonneg less.prems by blast
        then have "- int (length C - 1) * (2 ^ j - 1) \<le> 2 ^ j * cost (\<lambda>u v. W u v div 2 ^ j) C"
          using cost_div_lower[of W C j] by linarith
        then have "- int (length C - 1) < cost (\<lambda>u v. W u v div 2 ^ j) C"
        proof -
          assume a: "- int (length C - 1) * (2 ^ j - 1) \<le> 2 ^ j * cost (\<lambda>u v. W u v div 2 ^ j) C"
          have "0 < int (length C - 1)"
            using less.prems(2) by simp
          then have "2 ^ j * (- int (length C - 1)) < - int (length C - 1) * (2 ^ j - 1)"
            by (simp add: algebra_simps)
          then have h: "(2::int) ^ j * (- int (length C - 1)) < 2 ^ j * cost (\<lambda>u v. W u v div 2 ^ j) C"
            using a by linarith
          have "(0::int) < 2 ^ j"
            by simp
          then show ?thesis
            using h mult_less_cancel_left_pos by blast
        qed
        then show ?thesis
          using eq by linarith
      next
        case False
        then obtain u0 v0 where e0: "(u0, v0) \<in> set (edges_of C)" "limit \<le> c u0 v0"
          by (auto simp: c)
        have "limit + (-2) * int (length C - 2) \<le> cost c C"
          using cost_one_big[of u0 v0 C limit c "-2"] e0 lower less.prems(1) unfolding walk_def
          by auto
        moreover have "length C - 1 \<le> card V"
          using lenT C by simp
        ultimately show ?thesis
          using lim less.prems(2) by linarith
      qed
    next
      case False
      then obtain as y bs zs where T: "T = as @ [y] @ bs @ [y] @ zs"
        using not_distinct_decomp by blast
      define C1 where "C1 = y # bs @ [y]"
      define C2 where "C2 = x0 # as @ y # zs"
      have C_eq: "C = (x0 # as) @ y # (bs @ y # zs)"
        using C T by simp
      have w1: "walk E ((x0 # as) @ [y])" and w2: "walk E (y # bs @ y # zs)"
        using less.prems(1) walk_append[of E "x0 # as" y "bs @ y # zs"] C_eq by simp_all
      have w3: "walk E ((y # bs) @ [y])" and w4: "walk E (y # zs)"
        using w2 walk_append[of E "y # bs" y zs] by simp_all
      have wC1: "walk E C1" using w3 by (simp add: C1_def)
      have wC2: "walk E C2"
        using w1 w4 walk_append[of E "x0 # as" y zs] by (simp add: C2_def)
      have cC: "cost c C = cost c C2 + cost c C1"
      proof -
        have "cost c C = cost c ((x0 # as) @ [y]) + cost c (y # bs @ y # zs)"
          using cost_append[of c "x0 # as" y "bs @ y # zs"] C_eq by simp
        also have "cost c (y # bs @ y # zs) = cost c ((y # bs) @ [y]) + cost c (y # zs)"
          using cost_append[of c "y # bs" y zs] by simp
        also have "cost c C2 = cost c ((x0 # as) @ [y]) + cost c (y # zs)"
          using cost_append[of c "x0 # as" y zs] by (simp add: C2_def)
        ultimately show ?thesis
          by (simp add: C1_def)
      qed
      have lC: "length C - 1 = (length C2 - 1) + (length C1 - 1)"
        using C T by (simp add: C1_def C2_def)
      have "last C2 = last C"
        using C T by (simp add: C2_def)
      then have h2: "hd C2 = last C2"
        using less.prems(3) C by (simp add: C2_def)
      have h1: "hd C1 = last C1"
        by (simp add: C1_def)
      have "length C1 < length C" "length C2 < length C" "2 \<le> length C1" "2 \<le> length C2"
        using C T by (auto simp: C1_def C2_def)
      then have "int (length C1 - 1) \<le> cost c C1" "int (length C2 - 1) \<le> cost c C2"
        using less.hyps wC1 wC2 h1 h2 by blast+
      then show ?thesis
        using cC lC by linarith
    qed
  qed
qed

section \<open>Empty pieces\<close>

text \<open>
  \<open>potential\<close> skips empty pieces (line 462), so the colors of \<open>merge\<close> are the non-empty
  pieces in order. Dropping empty pieces changes no segment.
\<close>

lemma seg_from_iff:
  "seg_from cs k xs \<longleftrightarrow> (\<exists>f. (\<forall>i<length xs. f i \<le> k \<and> f i < length cs \<and> xs ! i \<in> cs ! f i)
                         \<and> (\<forall>i. Suc i < length xs \<longrightarrow> f (Suc i) \<le> f i))"
proof (induction xs arbitrary: k)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof
    assume "seg_from cs k (x # xs)"
    then obtain j where j: "j \<le> k" "j < length cs" "x \<in> cs ! j" "seg_from cs j xs"
      by auto
    then obtain f where f: "\<forall>i<length xs. f i \<le> j \<and> f i < length cs \<and> xs ! i \<in> cs ! f i"
      "\<forall>i. Suc i < length xs \<longrightarrow> f (Suc i) \<le> f i"
      using Cons.IH by blast
    define g where "g i = (if i = 0 then j else f (i - 1))" for i
    have "\<forall>i<length (x # xs). g i \<le> k \<and> g i < length cs \<and> (x # xs) ! i \<in> cs ! g i"
    proof (intro allI impI)
      fix i assume "i < length (x # xs)"
      then show "g i \<le> k \<and> g i < length cs \<and> (x # xs) ! i \<in> cs ! g i"
        using j f(1) by (cases i) (auto simp: g_def intro: le_trans)
    qed
    moreover have "\<forall>i. Suc i < length (x # xs) \<longrightarrow> g (Suc i) \<le> g i"
    proof (intro allI impI)
      fix i assume "Suc i < length (x # xs)"
      then show "g (Suc i) \<le> g i"
        using f by (cases i) (auto simp: g_def)
    qed
    ultimately show "\<exists>f. (\<forall>i<length (x # xs). f i \<le> k \<and> f i < length cs \<and> (x # xs) ! i \<in> cs ! f i)
                         \<and> (\<forall>i. Suc i < length (x # xs) \<longrightarrow> f (Suc i) \<le> f i)"
      by blast
  next
    assume "\<exists>f. (\<forall>i<length (x # xs). f i \<le> k \<and> f i < length cs \<and> (x # xs) ! i \<in> cs ! f i)
                \<and> (\<forall>i. Suc i < length (x # xs) \<longrightarrow> f (Suc i) \<le> f i)"
    then obtain f where f: "\<forall>i<length (x # xs). f i \<le> k \<and> f i < length cs \<and> (x # xs) ! i \<in> cs ! f i"
      "\<forall>i. Suc i < length (x # xs) \<longrightarrow> f (Suc i) \<le> f i"
      by blast
    have down: "f i \<le> f 0" if "i < length (x # xs)" for i
      using that
    proof (induction i)
      case (Suc i)
      then show ?case using f(2) by (meson Suc_lessD le_trans)
    qed simp
    have "seg_from cs (f 0) xs"
      unfolding Cons.IH
      using f down by (intro exI[of _ "\<lambda>i. f (Suc i)"]) auto
    then show "seg_from cs k (x # xs)"
      using f(1) by (auto intro!: exI[of _ "f 0"])
  qed
qed

definition nonempty :: "'v set list \<Rightarrow> 'v set list" where
  "nonempty cs = filter (\<lambda>X. X \<noteq> {}) cs"

definition rk :: "'v set list \<Rightarrow> nat \<Rightarrow> nat" where
  "rk cs i = length (nonempty (take i cs))"

lemma rk_nth:
  assumes "i < length cs" "cs ! i \<noteq> {}"
  shows "rk cs i < length (nonempty cs)" "nonempty cs ! rk cs i = cs ! i"
proof -
  have cs: "cs = take i cs @ cs ! i # drop (Suc i) cs"
    using assms(1) by (simp add: id_take_nth_drop)
  have "nonempty cs = nonempty (take i cs) @ cs ! i # nonempty (drop (Suc i) cs)"
    using assms(2) by (subst cs) (simp add: nonempty_def)
  then show "rk cs i < length (nonempty cs)" "nonempty cs ! rk cs i = cs ! i"
    by (simp_all add: rk_def nth_append)
qed

lemma rk_mono: "i \<le> i' \<Longrightarrow> rk cs i \<le> rk cs i'"
proof -
  assume "i \<le> i'"
  then have "take i' cs = take i cs @ take (i' - i) (drop i cs)"
    by (metis le_add_diff_inverse take_add)
  then show ?thesis
    by (simp add: rk_def nonempty_def)
qed

lemma rk_strict:
  assumes "i < i'" "i < length cs" "cs ! i \<noteq> {}"
  shows "rk cs i < rk cs i'"
proof -
  have "take (Suc i) cs = take i cs @ [cs ! i]"
    using assms(2) by (simp add: take_Suc_conv_app_nth)
  then have "rk cs (Suc i) = Suc (rk cs i)"
    using assms(3) by (simp add: rk_def nonempty_def)
  moreover have "rk cs (Suc i) \<le> rk cs i'"
    using assms(1) by (intro rk_mono) simp
  ultimately show ?thesis by simp
qed

lemma rk_onto: "p < length (nonempty cs) \<Longrightarrow> \<exists>i<length cs. cs ! i \<noteq> {} \<and> rk cs i = p"
proof (induction cs arbitrary: p)
  case Nil
  then show ?case by (simp add: nonempty_def)
next
  case (Cons X cs)
  show ?case
  proof (cases "X = {}")
    case True
    have "p < length (nonempty cs)"
      using Cons.prems True by (simp add: nonempty_def)
    then obtain i where "i < length cs" "cs ! i \<noteq> {}" "rk cs i = p"
      using Cons.IH by blast
    then show ?thesis
      using True by (intro exI[of _ "Suc i"]) (auto simp: rk_def nonempty_def)
  next
    case False
    show ?thesis
    proof (cases p)
      case 0
      then show ?thesis
        using False by (intro exI[of _ 0]) (auto simp: rk_def nonempty_def)
    next
      case (Suc p')
      have "p' < length (nonempty cs)"
        using Cons.prems False Suc by (simp add: nonempty_def)
      then obtain i where "i < length cs" "cs ! i \<noteq> {}" "rk cs i = p'"
        using Cons.IH by blast
      then show ?thesis
        using False Suc by (intro exI[of _ "Suc i"]) (auto simp: rk_def nonempty_def)
    qed
  qed
qed

lemma segment_nonempty: "segment (nonempty cs) xs \<longleftrightarrow> segment cs xs"
proof -
  have fwd: "seg_from (nonempty cs) (gtop (nonempty cs)) xs" if sx: "seg_from cs (gtop cs) xs" for xs
  proof -
    obtain f where f: "\<forall>i<length xs. f i \<le> gtop cs \<and> f i < length cs \<and> xs ! i \<in> cs ! f i"
      "\<forall>i. Suc i < length xs \<longrightarrow> f (Suc i) \<le> f i"
      using sx[unfolded seg_from_iff] by blast
    have ne: "cs ! f i \<noteq> {}" if "i < length xs" for i
      using f(1) that by blast
    show ?thesis
      unfolding seg_from_iff
    proof (intro exI[of _ "\<lambda>i. rk cs (f i)"] conjI allI impI)
      fix i assume i: "i < length xs"
      have fl: "f i < length cs" and xi: "xs ! i \<in> cs ! f i"
        using f(1) i by blast+
      note r = rk_nth[OF fl ne[OF i]]
      show "rk cs (f i) < length (nonempty cs)"
        using r(1) .
      show "xs ! i \<in> nonempty cs ! rk cs (f i)"
        using r(2) xi by simp
      show "rk cs (f i) \<le> gtop (nonempty cs)"
        using r(1) by simp
    next
      fix i assume "Suc i < length xs"
      then show "rk cs (f (Suc i)) \<le> rk cs (f i)"
        using f(2) rk_mono by blast
    qed
  qed
  have bwd: "seg_from cs (gtop cs) xs" if sx: "seg_from (nonempty cs) (gtop (nonempty cs)) xs" for xs
  proof -
    obtain g where g: "\<forall>i<length xs. g i \<le> gtop (nonempty cs) \<and> g i < length (nonempty cs)
                         \<and> xs ! i \<in> nonempty cs ! g i"
      "\<forall>i. Suc i < length xs \<longrightarrow> g (Suc i) \<le> g i"
      using sx[unfolded seg_from_iff] by blast
    define f where "f i = (SOME l. l < length cs \<and> cs ! l \<noteq> {} \<and> rk cs l = g i)" for i
    have fi: "f i < length cs \<and> cs ! f i \<noteq> {} \<and> rk cs (f i) = g i" if i: "i < length xs" for i
    proof -
      have "g i < length (nonempty cs)"
        using g(1) i by blast
      then have "\<exists>l. l < length cs \<and> cs ! l \<noteq> {} \<and> rk cs l = g i"
        using rk_onto by blast
      then show ?thesis
        unfolding f_def by (rule someI_ex)
    qed
    show ?thesis
      unfolding seg_from_iff
    proof (intro exI[of _ f] conjI allI impI)
      fix i assume i: "i < length xs"
      have fl: "f i < length cs" and fne: "cs ! f i \<noteq> {}" and fr: "rk cs (f i) = g i"
        using fi[OF i] by simp_all
      show "f i < length cs" using fl .
      then show "f i \<le> gtop cs" by simp
      have "xs ! i \<in> nonempty cs ! g i"
        using g(1) i by blast
      then show "xs ! i \<in> cs ! f i"
        using rk_nth(2)[OF fl fne] fr by simp
    next
      fix i assume si: "Suc i < length xs"
      show "f (Suc i) \<le> f i"
      proof (rule ccontr)
        assume "\<not> f (Suc i) \<le> f i"
        then have lt: "f i < f (Suc i)" by simp
        have i: "i < length xs" using si by simp
        have "rk cs (f i) < rk cs (f (Suc i))"
          using rk_strict[OF lt] fi[OF i] by blast
        moreover have "rk cs (f i) = g i" "rk cs (f (Suc i)) = g (Suc i)"
          using fi[OF i] fi[OF si] by simp_all
        moreover have "g (Suc i) \<le> g i"
          using g(2) si by blast
        ultimately show False by simp
      qed
    qed
  qed
  show ?thesis
    unfolding segment_def using fwd bwd by blast
qed

lemma covers_nonempty: "covers P cs \<Longrightarrow> covers P (nonempty cs)"
  unfolding covers_def using rk_nth by (metis empty_iff)

lemma breaks_cost_nonempty: "breaks_cost E c P cs t \<Longrightarrow> breaks_cost E c P (nonempty cs) t"
  unfolding breaks_cost_def segment_nonempty .

section \<open>Bellman--Ford passes\<close>

definition feasible :: "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> bool" where
  "feasible E c P l \<longleftrightarrow> (\<forall>u\<in>P. \<forall>v\<in>P. (u, v) \<in> E \<longrightarrow> l v \<le> l u + c u v)"

text \<open>
  One pass of \<open>potential\<close> (lines 441--457) updates labels in place. So each label ends at
  most the value one more edge would give; each label stays the cost of a walk; and the pass
  changes something exactly when the labels were not feasible.
\<close>

definition gs_ok ::
  "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> ('v \<Rightarrow> int) \<Rightarrow> bool \<Rightarrow> bool"
where
  "gs_ok E c P l l' ch \<longleftrightarrow> (\<forall>v\<in>P. l' v \<le> l v) \<and> (\<forall>u\<in>P. \<forall>v\<in>P. (u, v) \<in> E \<longrightarrow> l' v \<le> l u + c u v)
     \<and> (realized E c P l \<longrightarrow> realized E c P l') \<and> (ch \<longleftrightarrow> \<not> feasible E c P l)"

definition passes ::
  "('v \<times> 'v) set \<Rightarrow> ('v \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> 'v set \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'v \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool"
where
  "passes E c P np L ch \<longleftrightarrow> (\<forall>v\<in>P. L 0 v = 0) \<and> (\<forall>r<np. gs_ok E c P (L r) (L (Suc r)) (ch r))"

lemma passes_bound:
  assumes "passes E c P np L ch" "r \<le> np" "walk E W" "set W \<subseteq> P" "length W \<le> Suc r"
  shows "L r (last W) \<le> cost c W"
  using assms(2-5)
proof (induction r arbitrary: W)
  case 0
  then obtain v where "W = [v]" by (cases W) (auto simp: walk_def)
  then show ?case using assms(1) 0 unfolding passes_def by simp
next
  case (Suc r)
  have g: "gs_ok E c P (L r) (L (Suc r)) (ch r)"
    using assms(1) Suc.prems(1) unfolding passes_def by simp
  have lW: "last W \<in> P"
    using Suc.prems(2,3) by (cases W rule: rev_cases) (auto simp: walk_def)
  show ?case
  proof (cases "length W \<le> Suc r")
    case True
    then have "L r (last W) \<le> cost c W"
      using Suc by simp
    moreover have "L (Suc r) (last W) \<le> L r (last W)"
      using g lW unfolding gs_ok_def by blast
    ultimately show ?thesis by simp
  next
    case False
    obtain W' v where W0: "W = W' @ [v]"
      using Suc.prems(2) by (cases W rule: rev_cases) (auto simp: walk_def)
    have "W' \<noteq> []"
      using False W0 by auto
    note W = W0 this
    have w': "walk E W'" "set W' \<subseteq> P" "length W' \<le> Suc r" "(last W', v) \<in> E" "v \<in> P"
      using Suc.prems W walk_snoc[OF W(2)] by auto
    then have "L r (last W') \<le> cost c W'"
      using Suc.IH[of W'] Suc.prems(1) by simp
    moreover have "L (Suc r) v \<le> L r (last W') + c (last W') v"
      using g w' W(2) unfolding gs_ok_def by (meson last_in_set subsetD)
    ultimately show ?thesis
      using W cost_snoc[OF W(2)] by simp
  qed
qed

lemma passes_realized:
  assumes "passes E c P np L ch" "r \<le> np"
  shows "realized E c P (L r)"
  using assms(2)
proof (induction r)
  case 0
  show ?case
    unfolding realized_def
  proof
    fix v assume v: "v \<in> P"
    have "[v] \<in> walks_to E P v" "cost c [v] \<le> L 0 v"
      using v assms(1) unfolding walks_to_def passes_def by simp_all
    then show "\<exists>W \<in> walks_to E P v. cost c W \<le> L 0 v" by blast
  qed
next
  case (Suc r)
  then show ?case
    using assms(1) unfolding passes_def gs_ok_def by simp
qed

text \<open>A walk in \<open>G[P]\<close> costs at least \<open>-2(|P| - 1)\<close>, so the floors at \<open>-2|P|\<close> never fire.\<close>

lemma walk_floor:
  assumes R: "restricted E c" and lower: "\<forall>(u, v) \<in> E. -2 \<le> c u v" and P: "finite P"
    and W: "walk E W" "set W \<subseteq> P"
  shows "-2 * int (card P - 1) \<le> cost c W"
proof -
  have v: "last W \<in> P"
    using W by (cases W rule: rev_cases) (auto simp: walk_def)
  obtain Q where Q: "Q \<in> walks_to E P (last W)" "length Q \<le> card P"
    "\<And>xs. xs \<in> walks_to E P (last W) \<Longrightarrow> cost c Q \<le> cost c xs"
    using shortest_walk[OF R P v] by blast
  have "W \<in> walks_to E P (last W)"
    using W unfolding walks_to_def by simp
  then have "cost c Q \<le> cost c W"
    using Q(3) by blast
  moreover have "-2 * int (length Q - 1) \<le> cost c Q"
    using cost_lower[of Q "-2" c] Q(1) lower unfolding walks_to_def walk_def by auto
  ultimately show ?thesis
    using Q(2) by linarith
qed

lemma shortest_feasible:
  assumes R: "restricted E c" and P: "finite P"
    and D: "\<And>v. v \<in> P \<Longrightarrow> \<exists>Q \<in> walks_to E P v. D v = cost c Q \<and> (\<forall>xs \<in> walks_to E P v. cost c Q \<le> cost c xs)"
  shows "feasible E c P D"
  unfolding feasible_def
proof (intro ballI impI)
  fix u v assume u: "u \<in> P" and v: "v \<in> P" and e: "(u, v) \<in> E"
  obtain Qu where Qu: "Qu \<in> walks_to E P u" "D u = cost c Qu"
    using D[OF u] by blast
  obtain Qv where Qv: "D v = cost c Qv" "\<forall>xs \<in> walks_to E P v. cost c Qv \<le> cost c xs"
    using D[OF v] by blast
  have w: "walk E Qu" "set Qu \<subseteq> P" "last Qu = u" "Qu \<noteq> []"
    using Qu(1) unfolding walks_to_def walk_def by auto
  have "Qu @ [v] \<in> walks_to E P v"
    using w e v walk_snoc[OF w(4)] unfolding walks_to_def by auto
  then have "cost c Qv \<le> cost c (Qu @ [v])"
    using Qv(2) by blast
  then show "D v \<le> D u + c u v"
    using Qu(2) Qv(1) cost_snoc[OF w(4)] w(3) by simp
qed

text \<open>So \<open>|P|\<close> passes converge: after \<open>|P| - 1\<close> passes the labels are the distances.\<close>

lemma passes_converge:
  assumes R: "restricted E c" and P: "finite P" "P \<noteq> {}"
    and run: "passes E c P (card P) L ch"
  shows "\<exists>r<card P. \<not> ch r"
proof -
  define r where "r = card P - 1"
  have r: "r < card P" "r \<le> card P" "Suc r = card P"
    using P by (simp_all add: r_def card_gt_0_iff)
  have D: "\<exists>Q \<in> walks_to E P v. L r v = cost c Q \<and> (\<forall>xs \<in> walks_to E P v. cost c Q \<le> cost c xs)"
    if v: "v \<in> P" for v
  proof -
    obtain Q where Q: "Q \<in> walks_to E P v" "length Q \<le> card P"
      "\<And>xs. xs \<in> walks_to E P v \<Longrightarrow> cost c Q \<le> cost c xs"
      using shortest_walk[OF R P(1) v] by blast
    have wQ: "walk E Q" "set Q \<subseteq> P" "last Q = v"
      using Q(1) unfolding walks_to_def by auto
    have "L r v \<le> cost c Q"
      using passes_bound[OF run r(2) wQ(1,2)] Q(2) r(3) wQ(3) by simp
    moreover obtain W where "W \<in> walks_to E P v" "cost c W \<le> L r v"
      using passes_realized[OF run r(2)] v unfolding realized_def by blast
    ultimately have "L r v = cost c Q"
      using Q(3) by fastforce
    then show ?thesis
      using Q by blast
  qed
  have "feasible E c P (L r)"
    by (rule shortest_feasible[OF R P(1) D])
  moreover have "ch r \<longleftrightarrow> \<not> feasible E c P (L r)"
    using run r(1) unfolding passes_def gs_ok_def by blast
  ultimately show ?thesis
    using r(1) by blast
qed

text \<open>
  A piece of weak diameter at most one has no negative edge: one would close, through a walk
  of positive part at most one, into a closed walk of cost at most zero.
\<close>

lemma wd1_nonneg:
  assumes R: "restricted E c" and wd: "wd_le E c P 1" and uv: "u \<in> P" "v \<in> P" "(u, v) \<in> E"
  shows "0 \<le> c u v"
proof (rule ccontr)
  assume neg: "\<not> 0 \<le> c u v"
  obtain Rw where Rw: "walk E Rw" "hd Rw = v" "last Rw = u" "posc c Rw \<le> 1"
    using wd uv unfolding wd_le_def by blast
  obtain rs where rs: "Rw = v # rs"
    using Rw(1,2) by (cases Rw) (auto simp: walk_def)
  define C where "C = u # Rw"
  have "walk E C" "2 \<le> length C" "hd C = last C"
    using Rw rs uv(3) by (auto simp: C_def)
  then have "int (length C - 1) \<le> cost c C"
    using R unfolding restricted_def by blast
  moreover have "cost c C = c u v + cost c Rw"
    using rs by (simp add: C_def)
  moreover have "cost c Rw \<le> 1"
    using cost_le_posc[of c Rw] Rw(4) by linarith
  moreover have "1 \<le> int (length C - 1)"
    using rs by (simp add: C_def)
  ultimately show False
    using neg by linarith
qed

section \<open>One call of potential\<close>

text \<open>
  A model of the ways one call \<open>potential(P, d)\<close> (lines 433--470) can throw
  \<open>NegativeCycle\<close>. The code's choices, such as vertex order and the cover, are left free; the
  cover only has to have the properties checked above. \<open>S\<close> is the shell count.
\<close>

locale calls =
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and S :: nat
  assumes S: "1 \<le> S"
begin

definition dP :: "'v set \<Rightarrow> nat \<Rightarrow> nat" where "dP P d = min d (4 * card P)"
definition np :: "'v set \<Rightarrow> nat" where "np P = (if card P \<le> 16 then card P else 2)"
definition B :: nat where "B = 128 * S"

text \<open>The rounds \<open>merge\<close> may run: indices up to \<open>min(B, |P| - 1)\<close> (line 393).\<close>

definition cap :: "'v set \<Rightarrow> nat" where "cap P = min (Suc B) (card P)"

text \<open>
  A cover's pieces lie in \<open>P\<close> and cover it, every break costs a shell of width
  \<open>\<lfloor>d\<^sub>P / 64S\<rfloor>\<close>, and each child keeps \<open>d\<^sub>P\<close> or gets half of it with weak diameter to match.
\<close>

definition valid_cover :: "'v set \<Rightarrow> nat \<Rightarrow> 'v set list \<Rightarrow> nat list \<Rightarrow> bool" where
  "valid_cover P d cs ds \<longleftrightarrow> (\<forall>X\<in>set cs. X \<subseteq> P) \<and> length ds = length cs \<and> covers P cs
     \<and> breaks_cost E c P cs (dP P d div (64 * S) + 1)
     \<and> (\<forall>i<length cs. ds ! i = dP P d \<or> (ds ! i = dP P d div 2 \<and> wd_le E c (cs ! i) (dP P d div 2)))"

definition floor_hit :: "'v set \<Rightarrow> bool" where
  "floor_hit P \<longleftrightarrow> (\<exists>W. walk E W \<and> set W \<subseteq> P \<and> cost c W < -2 * int (card P))"

inductive throws :: "'v set \<Rightarrow> nat \<Rightarrow> bool" where
  in_pass: "passes E c P r L ch \<Longrightarrow> r < np P \<Longrightarrow> floor_hit P \<Longrightarrow> throws P d"
| exit: "passes E c P (np P) L ch \<Longrightarrow> \<forall>r<np P. ch r \<Longrightarrow> card P \<le> 16 \<or> dP P d < 2 \<Longrightarrow> throws P d"
| child: "passes E c P (np P) L ch \<Longrightarrow> \<forall>r<np P. ch r \<Longrightarrow> \<not> (card P \<le> 16 \<or> dP P d < 2)
    \<Longrightarrow> valid_cover P d cs ds \<Longrightarrow> i < length cs \<Longrightarrow> cs ! i \<noteq> {} \<Longrightarrow> throws (cs ! i) (ds ! i)
    \<Longrightarrow> throws P d"
| merge_floor: "passes E c P (np P) L ch \<Longrightarrow> \<forall>r<np P. ch r \<Longrightarrow> \<not> (card P \<le> 16 \<or> dP P d < 2)
    \<Longrightarrow> valid_cover P d cs ds \<Longrightarrow> floor_hit P \<Longrightarrow> throws P d"
| merge_cap: "passes E c P (np P) L ch \<Longrightarrow> \<forall>r<np P. ch r \<Longrightarrow> \<not> (card P \<le> 16 \<or> dP P d < 2)
    \<Longrightarrow> valid_cover P d cs ds \<Longrightarrow> rounds E c P (nonempty cs) (cap P) L' M
    \<Longrightarrow> \<forall>r<cap P. \<exists>v\<in>P. L' (Suc r) v \<noteq> M r v \<Longrightarrow> throws P d"

lemma call_inv_min: "call_inv E c P d \<Longrightarrow> call_inv E c P (min d (4 * card P))"
  unfolding call_inv_def min_def by auto

theorem never_throws:
  assumes "throws P d" and R: "restricted E c" and lower: "\<forall>(u, v) \<in> E. -2 \<le> c u v"
    and "finite P" "P \<noteq> {}" "1 \<le> d" "call_inv E c P (dP P d)"
  shows False
  using assms(1,4-)
proof (induction rule: throws.induct)
  case (in_pass P r L ch d)
  obtain W where W: "walk E W" "set W \<subseteq> P" "cost c W < -2 * int (card P)"
    using in_pass.hyps(3) unfolding floor_hit_def by blast
  have "-2 * int (card P - 1) \<le> cost c W"
    using walk_floor[OF R lower in_pass.prems(1) W(1,2)] .
  then show False
    using W(3) by linarith
next
  case (exit P L ch d)
  show ?case
  proof (cases "card P \<le> 16")
    case True
    then have "np P = card P" by (simp add: np_def)
    then have run: "passes E c P (card P) L ch"
      using exit.hyps(1) by simp
    obtain r where "r < card P" "\<not> ch r"
      using passes_converge[OF R exit.prems(1,2) run] by blast
    then show False
      using exit.hyps(2) \<open>np P = card P\<close> by simp
  next
    case False
    then have d2: "dP P d < 2" using exit.hyps(3) by simp
    have "\<not> 2 * (card P - 1) \<le> dP P d"
      using False d2 by simp
    then have "wd_le E c P (dP P d)"
      using exit.prems(4) unfolding call_inv_def by simp
    then have wd: "wd_le E c P 1"
      using wd_le_mono[of E c P "dP P d" P 1] d2 by simp
    have L0: "\<forall>v\<in>P. L 0 v = 0"
      using exit.hyps(1) unfolding passes_def by simp
    have "feasible E c P (L 0)"
      unfolding feasible_def
    proof (intro ballI impI)
      fix u v assume "u \<in> P" "v \<in> P" "(u, v) \<in> E"
      then show "L 0 v \<le> L 0 u + c u v"
        using wd1_nonneg[OF R wd] L0 by simp
    qed
    moreover have np: "np P = 2" using False by (simp add: np_def)
    moreover have "ch 0 \<longleftrightarrow> \<not> feasible E c P (L 0)"
      using exit.hyps(1) np unfolding passes_def gs_ok_def by simp
    moreover have "ch 0"
      using exit.hyps(2) np by simp
    ultimately show False by simp
  qed
next
  case (child P L ch d cs ds i)
  have vc: "\<forall>X\<in>set cs. X \<subseteq> P" "length ds = length cs"
    "\<forall>i<length cs. ds ! i = dP P d \<or> (ds ! i = dP P d div 2 \<and> wd_le E c (cs ! i) (dP P d div 2))"
    using child.hyps(4) unfolding valid_cover_def by auto
  have sub: "cs ! i \<subseteq> P"
    using vc(1) child.hyps(5) by simp
  have fin: "finite (cs ! i)"
    using sub child.prems(1) finite_subset by blast
  have big: "2 \<le> dP P d" "16 < card P"
    using child.hyps(3) by auto
  have d1: "1 \<le> ds ! i"
    using vc(3) child.hyps(5) big by auto
  have "call_inv E c (cs ! i) (ds ! i)"
  proof (cases "ds ! i = dP P d")
    case True
    then show ?thesis
      using call_inv_mono[OF child.prems(4) sub child.prems(1)] by simp
  next
    case False
    then show ?thesis
      using vc(3) child.hyps(5) unfolding call_inv_def by auto
  qed
  then have "call_inv E c (cs ! i) (dP (cs ! i) (ds ! i))"
    unfolding dP_def by (rule call_inv_min)
  then show False
    using child.IH fin child.hyps(6) d1 by blast
next
  case (merge_floor P L ch d cs ds)
  obtain W where W: "walk E W" "set W \<subseteq> P" "cost c W < -2 * int (card P)"
    using merge_floor.hyps(5) unfolding floor_hit_def by blast
  have "-2 * int (card P - 1) \<le> cost c W"
    using walk_floor[OF R lower merge_floor.prems(1) W(1,2)] .
  then show False
    using W(3) by linarith
next
  case (merge_cap P L ch d cs ds L' M)
  define t where "t = dP P d div (64 * S) + 1"
  have vc: "covers P cs" "breaks_cost E c P cs t"
    using merge_cap.hyps(4) unfolding valid_cover_def t_def by auto
  have big: "2 \<le> dP P d"
    using merge_cap.hyps(3) by auto
  then have d1: "1 \<le> dP P d" by simp
  have t1: "1 \<le> t" by (simp add: t_def)
  have "dP P d = 64 * S * (dP P d div (64 * S)) + dP P d mod (64 * S)"
    by simp
  moreover have "dP P d mod (64 * S) < 64 * S"
    using S by simp
  ultimately have "dP P d < 64 * S * t"
    unfolding t_def by (simp add: algebra_simps)
  then have Bt: "2 * dP P d \<le> B * t"
    unfolding B_def by simp
  define K where "K = min B (card P)"
  have KB: "1 \<le> B" using S by (simp add: B_def)
  have cP: "1 \<le> card P"
    using merge_cap.prems(1,2) by (simp add: Suc_le_eq card_gt_0_iff)
  have Kc: "K \<le> cap P" "1 \<le> K"
    using KB cP by (simp_all add: K_def cap_def)
  have run: "rounds E c P (nonempty cs) K L' M"
    using merge_cap.hyps(5) Kc(1) unfolding rounds_def by auto
  have eq: "\<forall>v\<in>P. L' K v = M (K - 1) v"
    using merge_returns[OF R lower merge_cap.prems(1,2) merge_cap.prems(4) d1 covers_nonempty[OF vc(1)]
        breaks_cost_nonempty[OF vc(2)] t1 Bt KB] run unfolding K_def by simp
  have "K - 1 < cap P"
    using Kc by simp
  then obtain v where "v \<in> P" "L' (Suc (K - 1)) v \<noteq> M (K - 1) v"
    using merge_cap.hyps(6) by blast
  then show False
    using eq Kc(2) by simp
qed

end

end
