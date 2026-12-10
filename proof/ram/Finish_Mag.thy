section \<open>Magnitudes: the final Dijkstra pass\<close>
theory Finish_Mag
  imports Finish_RAM Search_Mag
begin

text \<open>The heap only moves its entries, so its sifts store what it holds and positions below its
  length, which stays at most \<open>m + 1\<close> for the \<open>m = st ! n\<close> arcs. A key that a settling
  step pops is the length of a shortest walk, which has at most \<open>n - 1\<close> arcs of reduced length at
  most \<open>S + 2 + 2P\<close> when \<open>|sc| \<le> S\<close> and \<open>|pr| \<le> P\<close>; every label and heap key is such a key plus
  one reduced length, so it lies in \<open>[0, n (S + 2) + 4 P]\<close>.\<close>

subsection \<open>The heap\<close>

lemma mag_swap: "i < length h \<Longrightarrow> j < length h \<Longrightarrow> mag h \<le> B \<Longrightarrow> mag (swap h i j) \<le> B"
proof -
  assume ij: "i < length h" "j < length h" and m: "mag h \<le> B"
  have "set (swap h i j) = set h" using mset_swap[OF ij] by (rule mset_eq_setD)
  then show ?thesis using m by (intro mag_subset[of "swap h i j" h]) simp_all
qed

text \<open>A sift also stores the index it moves to, which lies below the length of the heap.\<close>

lemma tsift_up_mag: "mag h \<le> B \<Longrightarrow> length h \<le> Suc B \<Longrightarrow> tmag (tsift_up h i) \<le> B \<and> mag (tval (tsift_up h i)) \<le> B"
proof (induction h i rule: tsift_up.induct)
  case (1 h i)
  show ?case
  proof (cases "i = 0 \<or> length h \<le> i")
    case True then show ?thesis using "1.prems" by (simp add: tsift_up.simps[of h i])
  next
    case F: False
    show ?thesis
    proof (cases "fst (h ! i) < fst (h ! parent i)")
      case True
      have pl: "parent i < i" using F by (intro parent_less) simp
      have pi: "parent i < length h" using F pl by simp
      have pB: "parent i \<le> B" using F pl "1.prems"(2) by linarith
      have ms: "mag (swap h i (parent i)) \<le> B" by (rule mag_swap) (use F pi "1.prems" in simp_all)
      have IH: "tmag (tsift_up (swap h i (parent i)) (parent i)) \<le> B \<and> mag (tval (tsift_up (swap h i (parent i)) (parent i))) \<le> B"
        using "1.IH"[OF F True refl] ms "1.prems"(2) by simp
      then show ?thesis using F True ms pB by (simp add: tsift_up.simps[of h i])
    next
      case False then show ?thesis using F "1.prems" by (simp add: tsift_up.simps[of h i])
    qed
  qed
qed

lemma tsift_down_mag: "mag h \<le> B \<Longrightarrow> length h \<le> Suc B \<Longrightarrow> tmag (tsift_down h i) \<le> B \<and> mag (tval (tsift_down h i)) \<le> B"
proof (induction h i rule: tsift_down.induct)
  case (1 h i)
  show ?case
  proof (cases "length h \<le> lchild i")
    case True then show ?thesis using "1.prems" by (simp add: tsift_down.simps[of h i])
  next
    case F: False
    show ?thesis
    proof (cases "fst (h ! min_child h i) < fst (h ! i)")
      case True
      have lc: "lchild i < length h" using F by simp
      have mc: "min_child h i < length h" "i < min_child h i" using min_child_props[OF lc] by blast+
      have mB: "min_child h i \<le> B" using mc "1.prems"(2) by linarith
      have ms: "mag (swap h i (min_child h i)) \<le> B" by (rule mag_swap) (use mc "1.prems" in simp_all)
      have IH: "tmag (tsift_down (swap h i (min_child h i)) (min_child h i)) \<le> B \<and>
          mag (tval (tsift_down (swap h i (min_child h i)) (min_child h i))) \<le> B"
        using "1.IH"[OF F True refl refl] ms "1.prems"(2) by simp
      then show ?thesis using F True ms mB by (simp add: tsift_down.simps[of h i])
    next
      case False then show ?thesis using F "1.prems" by (simp add: tsift_down.simps[of h i])
    qed
  qed
qed

lemma tpush_mag: "mag h \<le> B \<Longrightarrow> mag x \<le> B \<Longrightarrow> length h \<le> B \<Longrightarrow> tmag (tpush h x) \<le> B \<and> mag (tval (tpush h x)) \<le> B"
proof -
  assume h: "mag h \<le> B" and x: "mag x \<le> B" and l: "length h \<le> B"
  have a: "mag (h @ [x]) \<le> B" using h x by simp
  have la: "length (h @ [x]) \<le> Suc B" using l by simp
  show ?thesis unfolding tpush_def using tsift_up_mag[OF a la, of "length h"] a l by simp
qed

lemma tpop_mag: "mag h \<le> B \<Longrightarrow> length h \<le> Suc B \<Longrightarrow> tmag (tpop h) \<le> B \<and> mag (tval (tpop h)) \<le> B"
proof -
  assume h: "mag h \<le> B" and lh: "length h \<le> Suc B"
  show ?thesis
  proof (cases "length h \<le> 1")
    case True then show ?thesis by (simp add: tpop_def)
  next
    case False
    then have ne: "h \<noteq> []" by auto
    have l: "mag (last h) \<le> B" using mag_list_elem[OF last_in_set[OF ne]] h by linarith
    have a: "mag ((butlast h)[0 := last h]) \<le> B" using h l by simp
    have la: "length ((butlast h)[0 := last h]) \<le> Suc B" using lh by simp
    show ?thesis using False tsift_down_mag[OF a la, of 0] a by (simp add: tpop_def)
  qed
qed

subsection \<open>One round\<close>

lemma trelax_mag:
  assumes s: "mag s \<le> B" and v: "to ! e \<le> B" and k: "mag (k + red to sc pr u e) \<le> B"
    and l: "length (snd (snd s)) \<le> B"
  shows "tmag (trelax to sc pr u k e s) \<le> B \<and> mag (tval (trelax to sc pr u k e s)) \<le> B"
proof -
  obtain lab fin h where e: "s = (lab, fin, h)" by (cases s)
  have m: "mag lab \<le> B" "mag h \<le> B" using s e by simp_all
  have lh: "length h \<le> B" using l e by simp
  let ?v = "to ! e" and ?nk = "k + red to sc pr u e"
  have kv: "mag (?nk, ?v) \<le> B" using v k by simp
  note P = tpush_mag[OF m(2) kv lh]
  have l: "mag (lab[?v := ?nk]) \<le> B" using m(1) k by simp
  show ?thesis
  proof (cases "\<not> fin ! ?v \<or> ?nk < lab ! ?v")
    case True
    have t: "tmag (trelax to sc pr u k e s) = max (to ! e) (max (mag ?nk) (max (tmag (tpush h (?nk, ?v)))
        (mag (lab[?v := ?nk], fin[?v := True], tval (tpush h (?nk, ?v))))))"
      using True unfolding trelax_def e by simp
    have r: "tval (trelax to sc pr u k e s) = (lab[?v := ?nk], fin[?v := True], tval (tpush h (?nk, ?v)))"
      using True unfolding trelax_def e by simp
    show ?thesis unfolding t r using v k P l by simp
  next
    case False
    have t: "tmag (trelax to sc pr u k e s) = max (to ! e) (max (mag ?nk) (mag (lab, fin, h)))"
      using False unfolding trelax_def e by simp
    have r: "tval (trelax to sc pr u k e s) = (lab, fin, h)" using False unfolding trelax_def e by simp
    show ?thesis unfolding t r using v k s e by simp
  qed
qed

lemma tfold_mag:
  assumes E: "\<forall>e\<in>set es. to ! e \<le> B \<and> mag (k + red to sc pr u e) \<le> B"
  shows "mag s \<le> B \<Longrightarrow> length (snd (snd s)) + length es \<le> Suc B \<Longrightarrow>
    tmag (tfold (trelax to sc pr u k) es s) \<le> B \<and> mag (tval (tfold (trelax to sc pr u k) es s)) \<le> B"
  using E
proof (induction es arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons e es)
  have e: "to ! e \<le> B" "mag (k + red to sc pr u e) \<le> B" using Cons.prems(3) by simp_all
  have l: "length (snd (snd s)) \<le> B" using Cons.prems(2) by simp
  note R = trelax_mag[OF Cons.prems(1) e l]
  have l': "length (snd (snd (tval (trelax to sc pr u k e s)))) + length es \<le> Suc B"
    using trelax(1,3)[of to sc pr u k e s] Cons.prems(2) by simp
  have I: "tmag (tfold (trelax to sc pr u k) es (tval (trelax to sc pr u k e s))) \<le> B \<and>
      mag (tval (tfold (trelax to sc pr u k) es (tval (trelax to sc pr u k e s)))) \<le> B"
    using Cons.IH[OF conjunct2[OF R] l'] Cons.prems(3) by simp
  show ?case using R I by simp
qed

lemma tdstep_mag:
  assumes s: "mag (lab, fin, h) \<le> B" and ne: "h \<noteq> []" and st: "mag st \<le> B" "Suc (snd (h ! 0)) < length st"
    and E: "fst (h ! 0) = lab ! snd (h ! 0) \<Longrightarrow>
      \<forall>e\<in>set (out_edges st (snd (h ! 0))). to ! e \<le> B \<and> mag (fst (h ! 0) + red to sc pr (snd (h ! 0)) e) \<le> B"
    and L: "length h \<le> Suc B" "fst (h ! 0) = lab ! snd (h ! 0) \<Longrightarrow> length h - 1 + deg st (snd (h ! 0)) \<le> Suc B"
  shows "tmag (tdstep st to sc pr (lab, fin, h)) \<le> B \<and> mag (tval (tdstep st to sc pr (lab, fin, h))) \<le> B"
proof -
  obtain k u where hk: "h ! 0 = (k, u)" by (cases "h ! 0")
  have m: "mag lab \<le> B" "mag h \<le> B" using s by simp_all
  have h0: "mag (h ! 0) \<le> B" using mag_list_elem[OF nth_mem[of 0 h]] ne m(2) by simp
  note P = tpop_mag[OF m(2) L(1)]
  have s': "mag (lab, fin, tval (tpop h)) \<le> B" using m(1) P by simp
  show ?thesis
  proof (cases "k = lab ! u")
    case True
    have a: "st ! u \<le> B" "st ! Suc u \<le> B" using mag_list_elem[OF nth_mem, of u st] mag_list_elem[OF nth_mem, of "Suc u" st] st hk by simp_all
    have E': "\<forall>e\<in>set [st ! u..<st ! Suc u]. to ! e \<le> B \<and> mag (k + red to sc pr u e) \<le> B"
      using E True hk unfolding out_edges_def by simp
    have lp: "length (tval (tpop h)) = length h - 1" by (simp add: tpop(1) pop_def length_sift_down)
    have ld: "length (snd (snd (lab, fin, tval (tpop h)))) + length [st ! u..<st ! Suc u] \<le> Suc B"
      using L(2) True hk lp by (simp add: deg_def out_edges_def)
    note F = tfold_mag[OF E' s' ld]
    have t: "tmag (tdstep st to sc pr (lab, fin, h)) = max (mag (h ! 0)) (max (tmag (tpop h)) (max (st ! u) (max (st ! Suc u)
        (tmag (tfold (trelax to sc pr u k) [st ! u..<st ! Suc u] (lab, fin, tval (tpop h)))))))"
      using True hk unfolding tdstep_def by simp
    have r: "tval (tdstep st to sc pr (lab, fin, h)) = tval (tfold (trelax to sc pr u k) [st ! u..<st ! Suc u] (lab, fin, tval (tpop h)))"
      using True hk unfolding tdstep_def by simp
    show ?thesis unfolding t r using h0 P a F by simp
  next
    case False
    have t: "tmag (tdstep st to sc pr (lab, fin, h)) = max (mag (h ! 0)) (max (tmag (tpop h)) (mag (lab, fin, tval (tpop h))))"
      using False hk unfolding tdstep_def by simp
    have r: "tval (tdstep st to sc pr (lab, fin, h)) = (lab, fin, tval (tpop h))" using False hk unfolding tdstep_def by simp
    show ?thesis unfolding t r using h0 P s' by simp
  qed
qed

subsection \<open>Keys\<close>

lemma walk_red_weight_gen:
  assumes pre: "nonnegative_csr n st to sc pr" and S: "\<forall>e<length to. sc ! e \<le> int S"
  shows "SSSP_Spec.walk (rarcs n st to sc pr) x p y \<Longrightarrow> SSSP_Spec.weight p \<le> int (length p) * (int S + 2) + pr ! x - pr ! y"
proof (induction p arbitrary: x)
  case Nil then show ?case by (simp add: weight_def)
next
  case (Cons q p)
  obtain a b c where q: "q = (a, b, c)" by (cases q)
  have w: "(a, b, c) \<in> set (rarcs n st to sc pr)" "a = x" "SSSP_Spec.walk (rarcs n st to sc pr) b p y"
    using Cons.prems unfolding q by auto
  then obtain e where e: "a < n" "e \<in> set (out_edges st a)" "b = to ! e" "c = red to sc pr a e"
    by (auto simp: in_rarcs)
  have "e < length to" using dpre_head_unbounded[OF pre e(1,2)] by simp
  then have "sc ! e \<le> int S" using S by blast
  then have "c \<le> int S + 2 + pr ! x - pr ! b" using e w(2) by (simp add: red_def)
  moreover have "SSSP_Spec.weight p \<le> int (length p) * (int S + 2) + pr ! b - pr ! y" by (rule Cons.IH[OF w(3)])
  ultimately show ?case by (simp add: q weight_Cons algebra_simps)
qed

lemma settle_key_gen:
  assumes pre: "nonnegative_csr n st to sc pr" and S: "\<forall>e<length to. sc ! e \<le> int S" and P: "\<forall>v<n. \<bar>pr ! v\<bar> \<le> int P"
    and I: "dinv n st to sc pr (lab, fin, h)" and ne: "h \<noteq> []" and hk: "h ! 0 = (k, u)" and ku: "k = lab ! u"
  shows "0 \<le> k" "k \<le> int (n - 1) * (int S + 2) + 2 * int P"
proof -
  note F = dinv_facts[OF I]
  have mem: "(k, u) \<in> set h" using ne hk nth_mem[of 0 h] by auto
  then have u: "u < n" "fin ! u" using F(4) by auto
  obtain p where p: "SSSP_Spec.walk (rarcs n st to sc pr) 0 p u" "SSSP_Spec.weight p = k" using F(5) u ku by auto
  show "0 \<le> k" using walk_nonneg_unbounded[OF pre p(1)] p(2) by simp
  have n: "0 < n" using pre by (simp add: nonnegative_csr_def)
  have heads: "\<forall>(a, b, c) \<in> set (rarcs n st to sc pr). b < n" using rarcs_props_unbounded[OF pre] by auto
  obtain q where q: "SSSP_Spec.walk (rarcs n st to sc pr) 0 q u" "length q < n" using short_walk[OF p(1) n heads] by blast
  have "k \<le> SSSP_Spec.weight q" by (rule settle_min_unbounded[OF pre I ne hk ku q(1)])
  also have "\<dots> \<le> int (length q) * (int S + 2) + pr ! 0 - pr ! u" by (rule walk_red_weight_gen[OF pre S q(1)])
  also have "\<dots> \<le> int (n - 1) * (int S + 2) + 2 * int P"
  proof -
    have "int (length q) * (int S + 2) \<le> int (n - 1) * (int S + 2)"
      using q(2) by (intro mult_right_mono) simp_all
    moreover have "\<bar>pr ! 0\<bar> \<le> int P" "\<bar>pr ! u\<bar> \<le> int P" using P n u by auto
    ultimately show ?thesis unfolding abs_le_iff by linarith
  qed
  finally show "k \<le> int (n - 1) * (int S + 2) + 2 * int P" .
qed

subsection \<open>The loop\<close>

theorem tdrun_run_mag:
  assumes pre: "nonnegative_csr n st to sc pr" and S: "\<forall>e<length to. \<bar>sc ! e\<bar> \<le> int S" and P: "\<forall>v<n. \<bar>pr ! v\<bar> \<le> int P"
    and B: "n * (S + 2) + 4 * P \<le> B" "n \<le> B" "mag st \<le> B"
  shows "tmag (tdrun_run n st to sc pr) \<le> B" "mag (tval (tdrun_run n st to sc pr)) \<le> B"
proof -
  let ?b = "\<lambda>s::dstate. snd (snd s) \<noteq> []"
  let ?m = "length to"
  let ?P = "\<lambda>s. dinv n st to sc pr s \<and> mag s \<le> B \<and> length (snd (snd s)) + Dijkstra_Model.usum n st s \<le> ?m + 1"
  let ?\<mu> = "\<lambda>s. length (snd (snd s)) + Dijkstra_Model.usum n st s"
  have S': "\<forall>e<length to. sc ! e \<le> int S" using S by (simp add: abs_le_iff)
  have c: "csr n st to sc" and n: "0 < n" using pre by (simp_all add: nonnegative_csr_def)
  have lst: "length st = Suc n" using c by (simp add: csr_def)
  have mB: "?m \<le> B"
  proof -
    have "st ! n \<in> set st" using lst by simp
    then have "mag (st ! n) \<le> mag st" by (rule mag_list_elem)
    then show ?thesis using c B(3) by (simp add: csr_def)
  qed
  have m0: "mag (dstate0 n) \<le> B" by (simp add: dstate0_def)
  have P0: "?P (dstate0 n)" using dinv_init_unbounded[OF pre] m0 usum_init_unbounded[OF pre] by (simp add: dstate0_def)
  have body: "?P (tval (tdstep st to sc pr s)) \<and> ?\<mu> (tval (tdstep st to sc pr s)) < ?\<mu> s \<and> tmag (tdstep st to sc pr s) \<le> B"
    if Ps: "?P s" and bs: "?b s" for s
  proof -
    obtain lab fin h where s: "s = (lab, fin, h)" by (cases s)
    have I: "dinv n st to sc pr (lab, fin, h)" and ms: "mag (lab, fin, h) \<le> B" and ne: "h \<noteq> []"
      and bd: "length h + Dijkstra_Model.usum n st (lab, fin, h) \<le> ?m + 1"
      using Ps bs by (simp_all add: s)
    obtain k u where hk: "h ! 0 = (k, u)" by (cases "h ! 0")
    note F = dinv_facts[OF I]
    have mem: "(k, u) \<in> set h" using ne hk nth_mem[of 0 h] by auto
    have u: "u < n" using F(4) mem by auto
    have su: "Suc (snd (h ! 0)) < length st" using u hk lst by simp
    have E: "\<forall>e\<in>set (out_edges st (snd (h ! 0))). to ! e \<le> B \<and> mag (fst (h ! 0) + red to sc pr (snd (h ! 0)) e) \<le> B"
      if v: "fst (h ! 0) = lab ! snd (h ! 0)"
    proof
      fix e assume e: "e \<in> set (out_edges st (snd (h ! 0)))"
      then have e': "e \<in> set (out_edges st u)" using hk by simp
      note H = dpre_head_unbounded[OF pre u e']
      have ku: "k = lab ! u" using v hk by simp
      note K = settle_key_gen[OF pre S' P I ne hk ku]
      have r0: "0 \<le> red to sc pr u e" by (rule dpre_red_unbounded[OF pre u e'])
      have r1: "red to sc pr u e \<le> int S + 2 + 2 * int P"
      proof -
        have "\<bar>sc ! e\<bar> \<le> int S" "\<bar>pr ! u\<bar> \<le> int P" "\<bar>pr ! (to ! e)\<bar> \<le> int P" using S P H u by auto
        then show ?thesis unfolding red_def abs_le_iff by linarith
      qed
      have nn: "int (n - 1) * (int S + 2) + (int S + 2) = int n * (int S + 2)"
        using n by (simp add: of_nat_diff algebra_simps)
      have cv: "int (n * (S + 2) + 4 * P) = int n * (int S + 2) + 4 * int P" by (simp add: algebra_simps)
      have up: "k + red to sc pr u e \<le> int (n * (S + 2) + 4 * P)" using K(2) r1 nn cv by linarith
      have z: "0 \<le> int (n * (S + 2) + 4 * P)" by simp
      have "mag (k + red to sc pr u e) \<le> n * (S + 2) + 4 * P"
        by (simp only: mag_int_le) (use K(1) r0 up z in linarith)
      then show "to ! e \<le> B \<and> mag (fst (h ! 0) + red to sc pr (snd (h ! 0)) e) \<le> B" using H(2) B hk by simp
    qed
    define cc where "cc = (case h ! 0 of (k, u) \<Rightarrow> if k = lab ! u then deg st u else 0)"
    note D = dstep_correct_unbounded[OF pre I ne, folded cc_def]
    have cu: "cc \<le> Dijkstra_Model.usum n st (lab, fin, h)" using D(3) by linarith
    have c': "(if fst (h ! 0) = lab ! snd (h ! 0) then deg st (snd (h ! 0)) else 0) = cc"
      by (simp add: cc_def split: prod.split)
    have L1: "length h \<le> Suc B" using bd mB by linarith
    have L2: "length h - 1 + deg st (snd (h ! 0)) \<le> Suc B" if t: "fst (h ! 0) = lab ! snd (h ! 0)"
    proof -
      have "deg st (snd (h ! 0)) = cc" using c' t by simp
      then show ?thesis using cu bd mB by linarith
    qed
    note T = tdstep_mag[OF ms ne B(3) su E L1 L2]
    have v: "tval (tdstep st to sc pr (lab, fin, h)) = dstep st to sc pr (lab, fin, h)" by (rule tdstep_val)
    have mu: "?\<mu> (dstep st to sc pr (lab, fin, h)) < ?\<mu> (lab, fin, h)" using D(2) D(3) by simp
    have p: "length (snd (snd (dstep st to sc pr (lab, fin, h)))) + Dijkstra_Model.usum n st (dstep st to sc pr (lab, fin, h)) \<le> ?m + 1"
      using D(2) D(3) bd by linarith
    show ?thesis using D(1) T mu v s p by simp
  qed
  note W = twhile_mag[where P = ?P and b = ?b and f = "tdstep st to sc pr" and \<mu> = ?\<mu> and c = 2 and B = B, OF P0 body]
  have e: "tmag (tdrun_run n st to sc pr) = max (mag (dstate0 n)) (tmag (twhile 2 ?b (tdstep st to sc pr) (dstate0 n)))"
    unfolding tdrun_run_def tmag_simps tick_simps by (rule refl)
  show "tmag (tdrun_run n st to sc pr) \<le> B" unfolding e using m0 W(2) by simp
  have r: "tval (tdrun_run n st to sc pr) = tval (twhile 2 ?b (tdstep st to sc pr) (dstate0 n))"
    unfolding tdrun_run_def tick_simps by (rule refl)
  show "mag (tval (tdrun_run n st to sc pr)) \<le> B" unfolding r using W(1) by simp
qed


theorem tdrun_mag:
  assumes pre: "nonnegative_csr n st to sc pr" and S: "\<forall>e<length to. \<bar>sc ! e\<bar> \<le> int S" and P: "\<forall>v<n. \<bar>pr ! v\<bar> \<le> int P"
    and B: "n * (S + 2) + 4 * P \<le> B" "n \<le> B" "mag st \<le> B"
  shows "tmag (tdrun n st to sc pr) \<le> B" "mag (tval (tdrun n st to sc pr)) \<le> B"
  using tdrun_run_mag[OF assms] by (simp_all add: tdrun_def tmag_simps)

end
