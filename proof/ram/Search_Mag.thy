section \<open>Magnitudes: Search RAM\<close>
theory Search_Mag
  imports Search_RAM
begin

lemma mag_fst_le: "mag p \<le> B \<Longrightarrow> mag (fst p) \<le> B" by (cases p) simp
lemma mag_snd_le: "mag p \<le> B \<Longrightarrow> mag (snd p) \<le> B" by (cases p) simp

text \<open>Rules that split a bound on a program's magnitudes into bounds on its steps.\<close>

lemma tbind_magI: "tmag m \<le> B \<Longrightarrow> tmag (f (tval m)) \<le> B \<Longrightarrow> tmag (tbind m f) \<le> B" by simp
lemma step_magI: "mag x \<le> B \<Longrightarrow> tmag (step n x) \<le> B" by simp
lemma tret_magI: "mag x \<le> B \<Longrightarrow> tmag (tret x) \<le> B" by simp
lemma tval_bind_magI: "mag (tval (f (tval m))) \<le> B \<Longrightarrow> mag (tval (tbind m f)) \<le> B" by simp
lemma tval_step_magI: "mag x \<le> B \<Longrightarrow> mag (tval (step n x)) \<le> B" by simp
lemma tval_tret_magI: "mag x \<le> B \<Longrightarrow> mag (tval (tret x)) \<le> B" by simp
lemma pair_magI: "mag a \<le> B \<Longrightarrow> mag b \<le> B \<Longrightarrow> mag (a, b) \<le> B" by simp
lemma cons_magI: "mag x \<le> B \<Longrightarrow> mag xs \<le> B \<Longrightarrow> mag (x # xs) \<le> B" by simp
lemma nil_magI: "mag [] \<le> B" by simp
lemma some_magI: "mag x \<le> B \<Longrightarrow> mag (Some x) \<le> B" by simp
lemma none_magI: "mag None \<le> B" by simp

context search_ram
begin

subsection \<open>Magnitudes\<close>

text \<open>A search stores vertices, edge indices, distances of at most \<open>cap\<close> plus one edge length,
  epoch marks of at most \<open>t\<close>, budgets of at most its budget and the numbers of the queue, whose
  keys are below \<open>2^w\<close>. So a bound \<open>B\<close> on all of these bounds every number it stores.\<close>

definition sconst :: "nat \<Rightarrow> bool" where
  "sconst B \<longleftrightarrow> Suc K \<le> B \<and> 2^w \<le> B \<and> N \<le> B \<and> length to \<le> B \<and> t \<le> B \<and> nat cap + mag cst \<le> B"

lemma tag_mag: "sconst B \<Longrightarrow> x < 2^w \<Longrightarrow> y < 2^w \<Longrightarrow> tmag (tagn r lt x y) \<le> B"
proof -
  assume "sconst B" "x < 2^w" "y < 2^w"
  then have "tmag (tagn r lt x y) \<le> max (2^w) K" "max (2^w) K \<le> B"
    using tagn_mag[of x y] by (simp_all add: sconst_def)
  then show ?thesis by (rule le_trans)
qed

lemma blen_mag:
  assumes "e < length to" shows "blen e \<le> int (mag cst)"
proof -
  have "eid ! e < length cst" using heads[OF assms] by simp
  then have "mag (cst ! (eid ! e)) \<le> mag cst" by (intro mag_list_elem nth_mem)
  then show ?thesis unfolding blen_def by auto
qed

lemma rrelax_mag:
  assumes inv: "rq_inv (l, bk, hp)" and la: "l \<le> a" and ac: "a \<le> nat cap" and e: "e < length to"
    and M: "mag lab \<le> B" "mag seen \<le> B" "mag (l, bk, hp) \<le> B" and C: "sconst B"
  defines "x \<equiv> rrelax a e (lab, seen, (l, bk, hp))"
  shows "tmag x \<le> B \<and> mag (tval x) \<le> B \<and> rq_inv (snd (snd (tval x))) \<and> fst (snd (snd (tval x))) = l"
proof -
  let ?u = "to ! e" and ?nk = "int a + blen e"
  let ?g = "ok ?u \<and> ?nk \<le> cap \<and> (seen ! ?u \<noteq> t \<or> ?nk < lab ! ?u)"
  let ?A = "do { q' \<leftarrow> rq_push (nat ?nk, ?u) (l, bk, hp); step 2 (lab[?u := ?nk], seen[?u := t], q') }"
  let ?Z = "tret (lab, seen, (l, bk, hp))"
  have uN: "?u < N" using heads[OF e] by simp
  have nk0: "0 \<le> ?nk" using blen_nonneg[of e] by simp
  have nkB: "?nk \<le> int B" using blen_mag[OF e] ac C by (simp add: sconst_def)
  have cB: "N \<le> B" "t \<le> B" "Suc K \<le> B" "2^w \<le> B" using C by (simp_all add: sconst_def)
  have uB: "mag ?u \<le> B" using uN cB by simp
  have nkm: "mag ?nk \<le> B" using nk0 nkB by simp
  have gm: "mag ?g \<le> B" by simp
  have tm: "tmag x = max (mag ?u) (max (mag ?nk) (max (mag ?g) (tmag (if ?g then ?A else ?Z))))"
    unfolding x_def rrelax_def prod.case tmag_simps tick_simps by (rule refl)
  have tv: "tval x = tval (if ?g then ?A else ?Z)"
    unfolding x_def rrelax_def prod.case tick_simps by (rule refl)
  show ?thesis
  proof (cases ?g)
    case True
    have kv: "nat ?nk < 2^w" using True cap_w by linarith
    have lq: "l \<le> nat ?nk" using la blen_nonneg[of e] by simp
    have kv': "fst (nat ?nk, ?u) < 2^w" using kv by simp
    have lq': "l \<le> fst (nat ?nk, ?u)" using lq by simp
    note P = rq_push_spec[OF inv kv' lq']
    have qB: "mag l \<le> B" "mag bk \<le> B" using M(3) by simp_all
    have pB: "mag (nat ?nk, ?u) \<le> B" using nkB uN cB by simp
    have l2: "l < 2^w" using inv by (simp add: rq_inv_def)
    note Q = rq_push_mag[OF inv kv' lq' cB(3) qB pB tag_mag[OF C l2 kv']]
    let ?q1 = "tval (rq_push (nat ?nk, ?u) (l, bk, hp))"
    have tm2: "tmag x = max (mag ?u) (max (mag ?nk) (max (mag ?g) (max (tmag (rq_push (nat ?nk, ?u) (l, bk, hp)))
        (mag (lab[?u := ?nk], seen[?u := t], ?q1)))))"
      unfolding tm if_P[OF True] tmag_simps tick_simps by (rule refl)
    have tv2: "tval x = (lab[?u := ?nk], seen[?u := t], ?q1)"
      unfolding tv if_P[OF True] tick_simps by (rule refl)
    have lab1: "mag (lab[?u := ?nk]) \<le> B" using M(1) nkm by simp
    have seen1: "mag (seen[?u := t]) \<le> B" using M(2) cB by simp
    have mt: "mag (lab[?u := ?nk], seen[?u := t], ?q1) \<le> B" using lab1 seen1 Q(2) by simp
    have A: "tmag x \<le> B" unfolding tm2 max.bounded_iff using uB nkm gm Q(1) mt by blast
    show ?thesis unfolding tv2 using A mt P(1,2) by simp
  next
    case False
    have tm2: "tmag x = max (mag ?u) (max (mag ?nk) (max (mag ?g) (mag (lab, seen, (l, bk, hp)))))"
      unfolding tm if_not_P[OF False] tmag_simps by (rule refl)
    have tv2: "tval x = (lab, seen, (l, bk, hp))"
      unfolding tv if_not_P[OF False] tick_simps by (rule refl)
    have mt: "mag (lab, seen, (l, bk, hp)) \<le> B" using M by simp
    have A: "tmag x \<le> B" unfolding tm2 max.bounded_iff using uB nkm gm mt by blast
    show ?thesis unfolding tv2 using A mt inv by simp
  qed
qed

lemma rfold_mag:
  assumes "rq_inv q" "fst q \<le> a" "a \<le> nat cap" "\<forall>e\<in>set es. e < length to"
    "mag lab \<le> B" "mag seen \<le> B" "mag q \<le> B" and C: "sconst B"
  shows "tmag (rfold a es (lab, seen, q)) \<le> B \<and> mag (tval (rfold a es (lab, seen, q))) \<le> B \<and>
    rq_inv (snd (snd (tval (rfold a es (lab, seen, q))))) \<and> fst (snd (snd (tval (rfold a es (lab, seen, q))))) = fst q"
  using assms(1-7)
proof (induction es arbitrary: lab seen q)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
  let ?x = "rrelax a e (lab, seen, q)"
  have e: "e < length to" using Cons.prems(4) by simp
  have es: "\<forall>e\<in>set es. e < length to" using Cons.prems(4) by simp
  have R: "tmag ?x \<le> B \<and> mag (tval ?x) \<le> B \<and> rq_inv (snd (snd (tval ?x))) \<and> fst (snd (snd (tval ?x))) = l"
    unfolding q by (rule rrelax_mag) (use Cons.prems q e C in simp_all)
  obtain lab1 seen1 q1 where s1: "tval ?x = (lab1, seen1, q1)" by (cases "tval ?x") auto
  have m1: "mag lab1 \<le> B" "mag seen1 \<le> B" "mag q1 \<le> B" using R s1 by simp_all
  have i1: "rq_inv q1" "fst q1 = fst q" using R s1 q by simp_all
  have a1: "fst q1 \<le> a" using i1(2) Cons.prems(2) by simp
  note ih = Cons.IH[OF i1(1) a1 Cons.prems(3) es m1]
  have tv: "tval (rfold a (e # es) (lab, seen, q)) = tval (rfold a es (lab1, seen1, q1))" using s1 by simp
  have tm: "tmag (rfold a (e # es) (lab, seen, q)) = max (tmag ?x) (tmag (rfold a es (lab1, seen1, q1)))"
    using s1 by simp
  have A: "tmag ?x \<le> B" using R by blast
  show ?case unfolding tv tm max.bounded_iff using A ih i1(2) by (elim conjE) (intro conjI; simp only:)
qed

definition smag :: "nat \<Rightarrow> rstate \<Rightarrow> bool" where
  "smag B s \<longleftrightarrow> (case s of (lab, seen, q, pts, bud, inc) \<Rightarrow>
     mag lab \<le> B \<and> mag seen \<le> B \<and> mag q \<le> B \<and> mag pts \<le> B \<and> bud \<le> B \<and> mag inc \<le> B)"

lemma smag_mag: "smag B s \<Longrightarrow> mag s \<le> B"
  by (cases s) (simp add: smag_def)

lemma rrel_recs:
  assumes R: "rrel b (lab, seen, (l, bk, hp), pts, bud, None)" and p: "p \<in># recs bk"
  shows "int (fst p) \<le> cap" "snd p < N"
proof -
  obtain h where I: "binv b (lab, seen, h, pts, bud, None)" and m: "mset h = image_mset hrec (recs bk)"
    using R by (auto simp: rrel_def)
  have "hrec p \<in># mset h" using m p by simp
  then have "(int (fst p), snd p) \<in> set h" by (simp add: hrec_def)
  then show "int (fst p) \<le> cap" "snd p < N" using binv_facts(5)[OF I] by auto
qed

lemma rstep_mag:
  assumes R: "rrel b s" and L: "rlive s" and M: "smag B s" and C: "sconst B" and bB: "b \<le> B"
  shows "tmag (rstep s) \<le> B" "smag B (tval (rstep s))"
proof -
  obtain lab seen q pts bud inc where s: "s = (lab, seen, q, pts, bud, inc)" by (cases s)
  obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
  have inc: "inc = None" and hp: "hp \<noteq> Leaf" using L by (simp_all add: rlive_def s q)
  have inv: "rq_inv (l, bk, hp)" using R by (simp add: rrel_def s q)
  have ne: "recs bk \<noteq> {#}" using empty_heap[OF inv] hp by simp
  have cB: "N \<le> B" "t \<le> B" "Suc K \<le> B" "2^w \<le> B" "length to \<le> B" "nat cap \<le> B" using C by (simp_all add: sconst_def)
  have mB: "mag lab \<le> B" "mag seen \<le> B" "mag l \<le> B" "mag bk \<le> B" "mag pts \<le> B" "bud \<le> B"
    using M by (simp_all add: smag_def s q)
  have tb: "\<And>x y. x < 2^w \<Longrightarrow> y < 2^w \<Longrightarrow> tmag (tagn r lt x y) \<le> B" by (rule tag_mag[OF C])
  note PM = rq_pop_mag[OF inv ne cB(3) mB(3,4) tb]
  note P = rq_pop_spec[OF inv ne]
  obtain a v q' where res: "tval (rq_pop (l, bk, hp)) = ((a, v), q')" by (metis prod.exhaust)
  have mem: "(a, v) \<in># recs bk" and inv': "rq_inv q'" and lq': "fst q' = a" using P by (simp_all add: res)
  have aC: "int a \<le> cap" and vN: "v < N" using rrel_recs[OF R[unfolded s q inc] mem] by simp_all
  have aB: "a \<le> nat cap" using aC by linarith
  have rB: "mag ((a, v), q') \<le> B" using PM(2) res by simp
  have q'B: "mag q' \<le> B" using rB by simp
  have ia: "mag (int a) \<le> B" using aB cB(6) by simp
  have mb: "\<And>x::bool. mag x \<le> B" by simp
  consider (stale) "int a \<noteq> lab ! v" | (stop) "int a = lab ! v" "bud < mass ! v"
    | (settle) "int a = lab ! v" "mass ! v \<le> bud" by linarith
  then have "tmag (rstep s) \<le> B \<and> smag B (tval (rstep s))"
  proof cases
    case stale
    have tm: "tmag (rstep s) = max (tmag (rq_pop (l, bk, hp))) (max (mag (int a \<noteq> lab ! v))
        (mag (lab, seen, q', pts, bud, None :: int option)))"
      unfolding rstep_def s q inc prod.case tmag_simps tick_simps res if_P[OF stale] by (rule refl)
    have tv: "tval (rstep s) = (lab, seen, q', pts, bud, None)"
      unfolding rstep_def s q inc prod.case tick_simps res if_P[OF stale] by (rule refl)
    have sm: "smag B (lab, seen, q', pts, bud, None)" using mB q'B by (simp add: smag_def)
    then have "mag (lab, seen, q', pts, bud, None :: int option) \<le> B" by (rule smag_mag)
    then have "tmag (rstep s) \<le> B" unfolding tm max.bounded_iff using PM(1) mb by blast
    then show ?thesis unfolding tv using sm by blast
  next
    case stop
    have ns: "\<not> (int a \<noteq> lab ! v)" using stop by simp
    have tm: "tmag (rstep s) = max (tmag (rq_pop (l, bk, hp))) (max (mag (int a \<noteq> lab ! v))
        (max (mag (bud < mass ! v)) (mag (lab, seen, q', pts, bud, Some (int a)))))"
      unfolding rstep_def s q inc prod.case tmag_simps tick_simps res if_not_P[OF ns] if_P[OF stop(2)] by (rule refl)
    have tv: "tval (rstep s) = (lab, seen, q', pts, bud, Some (int a))"
      unfolding rstep_def s q inc prod.case tick_simps res if_not_P[OF ns] if_P[OF stop(2)] by (rule refl)
    have sm: "smag B (lab, seen, q', pts, bud, Some (int a))" using mB q'B ia by (simp add: smag_def)
    then have "mag (lab, seen, q', pts, bud, Some (int a)) \<le> B" by (rule smag_mag)
    then have "tmag (rstep s) \<le> B" unfolding tm max.bounded_iff using PM(1) mb by blast
    then show ?thesis unfolding tv using sm by blast
  next
    case settle
    let ?es = "out_edges st v"
    have stv: "st ! Suc v \<le> length to"
    proof -
      have "st ! Suc v \<le> st ! N" using csr(1,2) vN by (simp add: sorted_iff_nth_mono)
      then show ?thesis using csr(3) by simp
    qed
    have esL: "\<forall>e\<in>set ?es. e < length to" using stv by (auto simp: out_edges_def)
    have esB: "mag ?es \<le> B" using stv cB(5) by (simp add: out_edges_def mag_upt_le)
    note F = rfold_mag[OF inv' _ aB esL mB(1,2) q'B C] 
    have F': "tmag (rfold a ?es (lab, seen, q')) \<le> B \<and> mag (tval (rfold a ?es (lab, seen, q'))) \<le> B"
      using F lq' by simp
    let ?r = "tval (rfold a ?es (lab, seen, q'))"
    have pts': "mag (pts @ [(int a, v)]) \<le> B" using mB(5) ia vN cB(1) by simp
    have bud': "bud - mass ! v \<le> B" using mB(6) by simp
    have ns: "\<not> (int a \<noteq> lab ! v)" and nb: "\<not> bud < mass ! v" using settle by simp_all
    have tm: "tmag (rstep s) = max (tmag (rq_pop (l, bk, hp))) (max (mag (int a \<noteq> lab ! v))
        (max (mag (bud < mass ! v)) (max (mag (st ! v)) (max (mag (st ! Suc v)) (max (tmag (rfold a ?es (lab, seen, q')))
        (mag (fst ?r, fst (snd ?r), snd (snd ?r), pts @ [(int a, v)], bud - mass ! v, None :: int option)))))))"
      unfolding rstep_def s q inc prod.case tmag_simps tick_simps res if_not_P[OF ns] if_not_P[OF nb] rfoldr_out by (rule refl)
    have tv: "tval (rstep s) = (fst ?r, fst (snd ?r), snd (snd ?r), pts @ [(int a, v)], bud - mass ! v, None)"
      unfolding rstep_def s q inc prod.case tick_simps res if_not_P[OF ns] if_not_P[OF nb] rfoldr_out by (rule refl)
    have stB: "mag (st ! v) \<le> B" "mag (st ! Suc v) \<le> B"
    proof -
      have "st ! v \<le> st ! Suc v" using csr(1,2) vN by (simp add: sorted_iff_nth_mono)
      then show "mag (st ! v) \<le> B" "mag (st ! Suc v) \<le> B" using stv cB(5) by simp_all
    qed
    obtain r1 r2 r3 where r: "?r = (r1, r2, r3)" by (cases ?r) auto
    have rB: "mag r1 \<le> B" "mag r2 \<le> B" "mag r3 \<le> B" using F' r by simp_all
    have sm: "smag B (fst ?r, fst (snd ?r), snd (snd ?r), pts @ [(int a, v)], bud - mass ! v, None)"
      unfolding r smag_def prod.case fst_conv snd_conv using rB pts' bud' by simp
    then have "mag (fst ?r, fst (snd ?r), snd (snd ?r), pts @ [(int a, v)], bud - mass ! v, None :: int option) \<le> B"
      by (rule smag_mag)
    then have "tmag (rstep s) \<le> B" unfolding tm max.bounded_iff using PM(1) mb stB F' by blast
    then show ?thesis unfolding tv using sm by blast
  qed
  then show "tmag (rstep s) \<le> B" "smag B (tval (rstep s))" by blast+
qed

lemma rdrain_mag:
  assumes inv: "rq_inv q" and M: "mag q \<le> B" and C: "sconst B"
  shows "tmag (rdrain q) \<le> B" "mag (tval (rdrain q)) \<le> B"
proof -
  define f :: "(nat, nat) rq \<Rightarrow> (nat, nat) rq tick" where "f = (\<lambda>q. do { res \<leftarrow> rq_pop q; tret (snd res) })"
  have cB: "Suc K \<le> B" using C by (simp add: sconst_def)
  have tb: "\<And>x y. x < 2^w \<Longrightarrow> y < 2^w \<Longrightarrow> tmag (tagn r lt x y) \<le> B" by (rule tag_mag[OF C])
  have body: "(rq_inv (tval (f q)) \<and> mag (tval (f q)) \<le> B) \<and> size (recs (fst (snd (tval (f q))))) < size (recs (fst (snd q)))
      \<and> tmag (f q) \<le> B" if I: "rq_inv q \<and> mag q \<le> B" and ne: "snd (snd q) \<noteq> Leaf" for q
  proof -
    obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
    have inv: "rq_inv (l, bk, hp)" using I q by simp
    have nr: "recs bk \<noteq> {#}" using empty_heap[OF inv] ne q by simp
    note P = rq_pop_spec[OF inv nr]
    have mB: "mag l \<le> B" "mag bk \<le> B" using I q by simp_all
    note PM = rq_pop_mag[OF inv nr cB mB tb]
    have v: "tval (f q) = snd (tval (rq_pop (l, bk, hp)))" by (simp add: f_def q)
    have sz: "size (recs (fst (snd (snd (tval (rq_pop (l, bk, hp))))))) < size (recs bk)"
      using arg_cong[OF P(5), of size] by simp
    have "tmag (f q) = max (tmag (rq_pop (l, bk, hp))) (mag (snd (tval (rq_pop (l, bk, hp)))))" by (simp add: f_def q)
    then show ?thesis using v P(3) PM sz q by (cases "tval (rq_pop (l, bk, hp))") simp
  qed
  note W = twhile_mag[of "\<lambda>q. rq_inv q \<and> mag q \<le> B" q "\<lambda>q. snd (snd q) \<noteq> Leaf" f "\<lambda>q. size (recs (fst (snd q)))" B 2, OF _ body]
  show "tmag (rdrain q) \<le> B" "mag (tval (rdrain q)) \<le> B" using W inv M by (simp_all add: rdrain_def f_def)
qed

theorem rsearch_mag:
  assumes len: "length lab = N" "length seen = N" and old: "\<forall>v<N. seen ! v < t"
    and Q: "rq_inv q" "recs (fst (snd q)) = {#}" "fst q = 0"
    and M: "mag lab \<le> B" "mag seen \<le> B" "mag q \<le> B" and C: "sconst B" and bB: "b \<le> B"
  shows "tmag (rsearch b lab seen q) \<le> B" "mag (tval (rsearch b lab seen q)) \<le> B"
proof -
  obtain l0 bk0 hp0 where q: "q = (l0, bk0, hp0)" by (cases q)
  have inv0: "rq_inv (l0, bk0, hp0)" and e0: "recs bk0 = {#}" and l0: "l0 = 0" using Q q by simp_all
  have cB: "N \<le> B" "t \<le> B" "Suc K \<le> B" "2^w \<le> B" "nat cap \<le> B" using C by (simp_all add: sconst_def)
  have kv0: "fst (0::nat, c) < 2^w" by simp
  have le0: "l0 \<le> fst (0::nat, c)" using l0 by simp
  note P = rq_push_spec[OF inv0 kv0 le0]
  have qB: "mag l0 \<le> B" "mag bk0 \<le> B" using M(3) q by simp_all
  have pB: "mag (0::nat, c) \<le> B" using c cB(1) by simp
  have l2: "l0 < 2^w" using inv0 by (simp add: rq_inv_def)
  note PM = rq_push_mag[OF inv0 kv0 le0 cB(3) qB pB tag_mag[OF C l2 kv0]]
  let ?q1 = "tval (rq_push (0, c) (l0, bk0, hp0))"
  let ?s0 = "(lab[c := 0], seen[c := t], ?q1, [] :: helem list, b, None :: int option)"
  have S0: "smag B ?s0" using M(1,2) PM(2) cB(2) bB by (simp add: smag_def)
  have nt: "\<forall>v<N. seen ! v \<noteq> t" using old by (simp add: less_imp_neq)
  have r1: "recs (fst (snd ?q1)) = {#(0, c)#}" using P(3) e0 by simp
  have R0: "rrel b ?s0"
  proof -
    have B0: "binv b (lab[c := 0], seen[c := t], [(0, c)], [], b, None)" by (rule binit[OF len nt])
    have mk0: "\<forall>v<N. seen[c := t] ! v \<le> t"
    proof (intro allI impI)
      fix v assume v: "v < N"
      show "seen[c := t] ! v \<le> t"
      proof (cases "c = v")
        case True then show ?thesis using v len(2) by simp
      next
        case False then show ?thesis using old v by (simp add: less_imp_le)
      qed
    qed
    show ?thesis unfolding rrel_def prod.case option.case using P(1) len mk0 B0 r1 by (auto intro!: exI[of _ "[(0, c)]"])
  qed
  have body: "(rrel b (tval (rstep s)) \<and> smag B (tval (rstep s))) \<and> rmeas (tval (rstep s)) < rmeas s \<and> tmag (rstep s) \<le> B"
    if "rrel b s \<and> smag B s" "rlive s" for s
    using rstep_spec(1,2)[of b s] rstep_mag[of b s B] that C bB by blast
  note W = twhile_mag[of "\<lambda>s. rrel b s \<and> smag B s" ?s0 rlive rstep rmeas B 3, OF conjI[OF R0 S0] body]
  define sF where "sF = tval (twhile 3 rlive rstep ?s0)"
  have RF: "rrel b sF" and SF: "smag B sF" using W(1) unfolding sF_def by simp_all
  obtain labF seenF qF ptsF budF incF where sFe: "sF = (labF, seenF, qF, ptsF, budF, incF)" by (cases sF)
  have invF: "rq_inv qF" using RF sFe by (simp add: rrel_def)
  have qFB: "mag qF \<le> B" using SF sFe by (simp add: smag_def)
  note D = rdrain_mag[OF invF qFB C]
  have q3: "mag (0::nat, snd (tval (rdrain qF))) \<le> B" using D(2) by (cases "tval (rdrain qF)") simp
  have sw: "tval (twhile 3 rlive rstep ?s0) = (labF, seenF, qF, ptsF, budF, incF)" using sFe unfolding sF_def .
  have tv: "tval (rsearch b lab seen q) = (labF, seenF, (0, snd (tval (rdrain qF))), ptsF, incF)"
    unfolding rsearch_def q tick_simps sw fst_conv snd_conv by (rule refl)
  have mv: "mag (labF, seenF, (0::nat, snd (tval (rdrain qF))), ptsF, incF) \<le> B" using SF sFe q3 by (simp add: smag_def)
  show "mag (tval (rsearch b lab seen q)) \<le> B" unfolding tv by (rule mv)
  have tm: "tmag (rsearch b lab seen q) = max (mag (lab[c := 0])) (max (mag (seen[c := t])) (max (tmag (rq_push (0, c) (l0, bk0, hp0)))
      (max (tmag (twhile 3 rlive rstep ?s0)) (max (tmag (rdrain qF)) (max (mag (0::nat, snd (tval (rdrain qF))))
      (mag (labF, seenF, (0::nat, snd (tval (rdrain qF))), ptsF, incF)))))))"
    unfolding rsearch_def q tmag_simps tick_simps sw fst_conv snd_conv by (rule refl)
  have m0: "mag (lab[c := 0]) \<le> B" "mag (seen[c := t]) \<le> B" using S0 by (simp_all add: smag_def)
  show "tmag (rsearch b lab seen q) \<le> B" unfolding tm max.bounded_iff using m0 PM(1) W(2) D(1) q3 mv by blast
qed

end

end
