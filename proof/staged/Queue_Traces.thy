section \<open>Producing the residual divider's traces with a graph search\<close>
theory Queue_Traces imports Trace_Divider Ball_Queue begin

locale queue_view =
  Q: ball_queue N st to eid cst "\<lambda>v. v\<in>U" mass s "int(2*D)" 1 arrange
  for N st to eid cst U mass s D arrange +
  fixes E :: "(nat\<times>nat) set" and c :: "nat\<Rightarrow>nat\<Rightarrow>int" and outward :: bool
  assumes region: "U\<subseteq>{..<N}" and source: "s\<in>U"
    and degrees: "\<And>v. v<N \<Longrightarrow> deg st v<mass!v"
    and arcs: "\<And>x y k. x\<in>U \<Longrightarrow> ((x,y,k)\<in>set Q.A) =
      (y\<in>U \<and> (if outward then (x,y)\<in>E else (y,x)\<in>E) \<and>
       k=int(nat(if outward then c x y else c y x)))"
begin

abbreviation "ovol \<equiv> sum ((!) mass) U"
abbreviation "qinit \<equiv> ((replicate N (0::int))[s:=0],(replicate N (0::nat))[s:=1],[(0::int,s)],[]::helem list,ovol,None::int option)"
definition points where "points = fst (snd (snd (snd (the (Q.queue_search qinit)))))"

lemma arc_walk_in_ball:
  assumes w: "is_arc_walk Q.A x p y" and x: "x\<in>U"
  shows "y\<in>oriented_ball E c U x outward (nat(walk_weight p))"
  using w x
proof (induction p arbitrary: x)
  case Nil then show ?case using ball_contains_center[where E=E and c=c] by simp
next
  case (Cons a p)
  obtain u v k where a: "a=(u,v,k)" by (cases a)
  have uv: "u=x" "(u,v,k)\<in>set Q.A" "is_arc_walk Q.A v p y" using Cons.prems by (auto simp: a)
  note arc=arcs[OF Cons.prems(2), of v k]
  have v: "v\<in>U" and k: "k=int(nat(if outward then c x v else c v x))" using arc uv by auto
  have tail: "y\<in>oriented_ball E c U v outward (nat(walk_weight p))" using Cons.IH[OF uv(3) v] .
  have wt: "nat(walk_weight (a#p))=nat k+nat(walk_weight p)" using k Q.A_walk_nonneg[OF uv(3)] by (simp add: a weight_Cons nat_add_distrib)
  interpret V: directed_balls "walk_radius E c U" by (rule walk_radius_directed)
  have edge: "walk_radius E c U i (nat(c i j)) j" if "i\<in>U" "j\<in>U" "(i,j)\<in>E" for i j
    unfolding walk_radius_def by (intro exI[of _ "[i,j]"]) (use that in auto)
  show ?case
  proof (cases outward)
    case True
    have step: "walk_radius E c U x (nat k) v" using edge[OF Cons.prems(2) v] uv arc k True by auto
    show ?thesis using tail V.compose[OF step] by (auto simp: wt oriented_ball_def True)
  next
    case False
    have step: "walk_radius E c U v (nat k) x" using edge[OF v Cons.prems(2)] uv arc k False by auto
    have yr: "walk_radius E c U y (nat(walk_weight p)) v" using tail by (simp add: oriented_ball_def False)
    have reach: "walk_radius E c U y (nat(walk_weight p)+nat k) x" by (rule V.compose[OF yr step])
    show ?thesis using tail reach by (auto simp: wt oriented_ball_def False add.commute)
  qed
qed

lemma ball_has_arc_walk:
  assumes walk: "Correctness.walk E R" and inU: "set R\<subseteq>U"
  shows "\<exists>p. (if outward then is_arc_walk Q.A (hd R) p (last R)
           else is_arc_walk Q.A (last R) p (hd R)) \<and> walk_weight p=int(posc c R)"
  using walk inU
proof (induction R rule: induct_list012)
  case (2 x) then show ?case by (intro exI[of _ "[]"]) (simp add: walk_weight_def)
next
  case (3 x y ys)
  obtain p where p: "(if outward then is_arc_walk Q.A y p (last(y#ys)) else is_arc_walk Q.A (last(y#ys)) p y)"
    "walk_weight p=int(posc c (y#ys))" using 3 by (auto simp only: walk_simps list.sel set_ConsD; force)
  let ?k="int(nat(c x y))"
  have u: "x\<in>U" "y\<in>U" and e: "(x,y)\<in>E" using "3.prems" by auto
  have last: "last(x#y#ys)=last(y#ys)" by simp
  show ?case
  proof (cases outward)
    case True
    have arc: "(x,y,?k)\<in>set Q.A" using arcs[OF u(1), of y ?k] True e u by simp
    show ?thesis by (intro exI[of _ "(x,y,?k)#p"]) (use p True arc in \<open>simp add: weight_Cons last\<close>)
  next
    case False
    have arc: "(y,x,?k)\<in>set Q.A" using arcs[OF u(2), of x ?k] False e u by simp
    show ?thesis by (intro exI[of _ "p@[(y,x,?k)]"]) (use p False arc in \<open>simp add: walk_snoc_iff weight_snoc walk_weight_def last add.commute\<close>)
  qed
qed simp

lemma ball_distance:
  "oriented_ball E c U s outward r = {y\<in>U. Q.\<delta> y\<le>enat r}"
proof (rule set_eqI)
  fix y
  show "(y\<in>oriented_ball E c U s outward r)=(y\<in>{y\<in>U. Q.\<delta> y\<le>enat r})"
  proof
    assume ball: "y\<in>oriented_ball E c U s outward r"
    then obtain R where R: "Correctness.walk E R" "set R\<subseteq>U" "posc c R\<le>r"
      "if outward then hd R=s \<and> last R=y else hd R=y \<and> last R=s"
      by (auto simp: oriented_ball_def walk_radius_def split: if_splits)
    obtain p where p: "is_arc_walk Q.A s p y" "walk_weight p=int(posc c R)"
      using ball_has_arc_walk[OF R(1,2)] R(4) by (cases outward) auto
    have "Q.\<delta> y\<le>enat(posc c R)" using Q.\<delta>_le[OF p(1)] p(2) by simp
    also have "\<dots>\<le>enat r" using R(3) by simp
    finally show "y\<in>{y\<in>U. Q.\<delta> y\<le>enat r}" using ball by (simp add: oriented_ball_def)
  next
    assume y: "y\<in>{y\<in>U. Q.\<delta> y\<le>enat r}"
    then obtain k where k: "Q.\<delta> y=enat k" "k\<le>r" by (cases "Q.\<delta> y") auto
    obtain p where p: "is_arc_walk Q.A s p y" "nat(walk_weight p)=k" using Q.\<delta>_attained[OF k(1)] by blast
    show "y\<in>oriented_ball E c U s outward r" using arc_walk_in_ball[OF p(1) source] p(2) k(2) radius_mono unfolding oriented_ball_def by auto
  qed
qed

lemma completed_prefix:
  assumes post: "Q.ball_post b ps inc" and r: "r\<le>2*D" and ok: "\<not>inc_le inc (int r)"
  shows "set(map snd (upto (int r) ps))=oriented_ball E c U s outward r"
proof -
  note props=post[unfolded Q.ball_post_def]
  have upto: "set(upto (int r) ps)={p\<in>set ps. fst p\<le>int r}" by (rule sorted_upto) (use props in blast)
  have exact: "x<N" "0\<le>k" "Q.\<delta> x=enat(nat k)" if "(k,x)\<in>set ps" for k x using props that by auto
  have vertex: "x\<in>U" if "(k,x)\<in>set ps" for k x
    using Q.\<delta>_attained[OF exact(3)[OF that]] arc_walk_in_ball[OF _ source] unfolding oriented_ball_def by blast
  show ?thesis
  proof (unfold ball_distance, rule set_eqI, rule iffI)
    fix x assume "x\<in>set(map snd (upto (int r) ps))"
    then obtain k where k: "(k,x)\<in>set ps" "k\<le>int r" using upto by force
    show "x\<in>{y\<in>U. Q.\<delta> y\<le>enat r}" using exact(3)[OF k(1)] k(2) vertex[OF k(1)] by simp
  next
    fix x assume x: "x\<in>{y\<in>U. Q.\<delta> y\<le>enat r}"
    then obtain k where k: "Q.\<delta> x=enat k" "k\<le>r" by (cases "Q.\<delta> x") auto
    have xn: "x<N" using x region by auto
    have seen: "\<forall>x<N. \<forall>j. Q.\<delta> x=enat j \<longrightarrow> int j\<le>int(2*D) \<longrightarrow>
      (\<forall>K. inc=Some K \<longrightarrow> int j<K) \<longrightarrow> x\<in>image snd (set ps)" using props by blast
    have layer: "\<forall>K. inc=Some K \<longrightarrow> int k<K" using ok k(2) by (auto simp: inc_le_def)
    obtain l where l: "(l,x)\<in>set ps" using seen[rule_format, OF xn k(1)] k(2) r layer by force
    have "l=int k" using exact(2,3)[OF l] k(1) by simp
    then show "x\<in>set(map snd (upto (int r) ps))" using l k(2) upto by force
  qed
qed

theorem points_correct:
  "settled_balls E c U s outward D mass points" "vol_pts mass points\<le>ovol"
proof -
  have I: "Q.binv ovol qinit" by (rule Q.binit) simp_all
  have finite: "finite U" using finite_subset[OF region] by simp
  obtain z where z: "Q.queue_search qinit=Some z" and post: "Q.ball_post ovol (fst(snd(snd(snd z)))) (snd(snd(snd(snd(snd z)))))"
    using Q.queue_search_post[OF I degrees] by blast
  have complete: "snd(snd(snd(snd(snd z))))=None"
    using Q.queue_search_complete[OF I degrees finite source] z by auto
  have pp: "Q.ball_post ovol points None" using post by (simp only: points_def z option.sel complete)
  note props=pp[unfolded Q.ball_post_def]
  show "vol_pts mass points\<le>ovol" using props by (simp add: vol_pts_def)
  show "settled_balls E c U s outward D mass points"
  proof
    show "s\<in>U" using source .
    show "0<mass!s" using degrees[OF Q.c] by arith
    show "finite U" by (rule finite)
    show "distinct(map snd points)" using props by blast
    fix r assume r: "r\<le>2*D"
    show "set(map snd (upto (int r) points))=oriented_ball E c U s outward r"
      by (rule completed_prefix[OF pp r]) (simp add: inc_le_def)
  qed
qed

end

text \<open>Use the same pair of CSR arrays for every residual subgraph.
  Only the vertex-membership predicate and center change. The search
  below uses its full local budget to specify the structural divider.\<close>

locale csr_regions =
  G: recursion V "(!) mass" L
  for V :: "nat set" and mass L +
  fixes N :: nat and st to eid :: "bool\<Rightarrow>nat list" and cst :: "int list"
    and E :: "(nat\<times>nat) set" and c :: "nat\<Rightarrow>nat\<Rightarrow>int" and D d :: nat
    and arrange :: "nat\<Rightarrow>helem list\<Rightarrow>helem list"
  assumes region: "V\<subseteq>{..<N}" and diam: "2\<le>d" "d\<le>4*card V"
    and csr: "\<And>out. length(st out)=Suc N" "\<And>out. sorted(st out)"
      "\<And>out. st out!N=length(to out)" "\<And>out. length(eid out)=length(to out)"
      "\<And>out i. i<length(to out) \<Longrightarrow> to out!i<N \<and> eid out!i<length cst"
    and degree: "\<And>out x. x<N \<Longrightarrow> deg(st out) x<mass!x"
    and entries: "\<And>out x y k. x\<in>V \<Longrightarrow> y\<in>V \<Longrightarrow>
      (\<exists>i\<in>set(out_edges (st out) x). y=(to out)!i \<and> k=max 0 (cst!((eid out)!i))) =
      ((if out then (x,y)\<in>E else (y,x)\<in>E) \<and> k=int(nat(if out then c x y else c y x)))"
    and arrange: "\<And>k h. mset(arrange k h)=mset h" "\<And>k h. heap_ok h \<Longrightarrow> heap_ok(arrange k h)"
begin

lemma view:
  assumes U: "U\<subseteq>V" and s: "s\<in>U"
  shows "queue_view N (st out) (to out) (eid out) cst U mass s D arrange E c out"
proof -
  have us: "U\<subseteq>{..<N}" using U region by blast
  have sn: "s<N" using us s by auto
  interpret B: bsearch N "st out" "to out" "eid out" cst "\<lambda>v. v\<in>U" mass s "int(2*D)" 1
    by unfold_locales (use csr sn in auto)
  show ?thesis
  proof
    show "mset (arrange k h)=mset h" "heap_ok h \<Longrightarrow> heap_ok(arrange k h)" for k h using arrange by blast+
    show "U\<subseteq>{..<N}" by (rule us)
    show "s\<in>U" by (rule s)
    show "deg(st out) x<mass!x" if "x<N" for x by (rule degree[OF that])
    fix x y k assume x: "x\<in>U"
    have xv: "x\<in>V" and xn: "x<N" using U us x by auto
    show "((x,y,k)\<in>set B.A)=(y\<in>U \<and> (if out then (x,y)\<in>E else (y,x)\<in>E) \<and>
      k=int(nat(if out then c x y else c y x)))"
    proof (cases "y\<in>U")
      case True
      have yv: "y\<in>V" using U True by blast
      show ?thesis using entries[OF xv yv, where out=out and k=k] True xn unfolding B.in_A B.blen_def by blast
    next
      case False then show ?thesis unfolding B.in_A by blast
    qed
  qed
qed

abbreviation "points out U s \<equiv> queue_view.points N (st out) (to out) (eid out) cst U mass s D arrange"

lemma region_points:
  assumes "U\<subseteq>V" "s\<in>U"
  shows "settled_balls E c U s out D mass (points out U s)"
    "vol_pts mass (points out U s)\<le>G.vol U"
proof -
  interpret B: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF assms])
  show "settled_balls E c U s out D mass (points out U s)" by (rule B.points_correct(1))
  show "vol_pts mass (points out U s)\<le>G.vol U" using B.points_correct(2) unfolding G.vol_def .
qed

sublocale divider: trace_divider V mass L E c D d points
  apply (rule trace_divider.intro[OF G.recursion_axioms])
  by (rule trace_divider_axioms.intro; (rule diam | rule region_points; assumption)+)

end

end
