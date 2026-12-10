section \<open>Magnitudes: the front end\<close>
theory Front_Mag
  imports Front_RAM Finish_Mag
begin

text \<open>The front end stores vertex numbers below \<open>n\<close>, positions and counts below the number of
  arcs, and input weights. The search keeps vertices below \<open>n\<close> on its stack and in its lists.
  The compaction writes, for each record, its row, its compact head, a least weight and its
  position, which stays below the number of arcs read so far. The certificate scan stores bit
  counts below \<open>h\<close> and potentials \<open>take_bit b x \<in> [0, 2\<^sup>b)\<close>.\<close>

subsection \<open>Loops\<close>

text \<open>A loop invariant that bounds each round bounds the loop; no measure is needed, since a
  loop that does not stop records nothing.\<close>

lemma twhile_mag_inv:
  assumes P0: "P s0" and body: "\<And>s. P s \<Longrightarrow> b s \<Longrightarrow> P (tval (f s)) \<and> tmag (f s) \<le> B"
  shows "tmag (twhile c b f s0) \<le> B" "P (tval (twhile c b f s0))"
proof -
  let ?g = "\<lambda>p. (tval (f (fst p)), fst (snd p) + c + ttime (f (fst p)), max (snd (snd p)) (tmag (f (fst p))))"
  have "tmag (twhile c b f s0) \<le> B \<and> P (tval (twhile c b f s0))"
  proof (cases "while_option (\<lambda>p. b (fst p)) ?g (s0, 0, 0)")
    case None then show ?thesis using P0 by (simp add: twhile_def)
  next
    case (Some p)
    have st: "P (fst (?g q)) \<and> snd (snd (?g q)) \<le> B" if "P (fst q) \<and> snd (snd q) \<le> B" "b (fst q)" for q
      using body[of "fst q"] that by simp
    have "P (fst p) \<and> snd (snd p) \<le> B"
      by (rule while_option_rule[where P = "\<lambda>p. P (fst p) \<and> snd (snd p) \<le> B", OF _ Some]) (use st P0 in auto)
    then show ?thesis using Some by (simp add: twhile_def)
  qed
  then show "tmag (twhile c b f s0) \<le> B" "P (tval (twhile c b f s0))" by simp_all
qed

lemma tfold_mag_gen:
  assumes F: "\<forall>x\<in>set xs. \<forall>a. mag a \<le> B \<longrightarrow> tmag (f x a) \<le> B \<and> mag (tval (f x a)) \<le> B"
  shows "mag s \<le> B \<Longrightarrow> tmag (tfold f xs s) \<le> B \<and> mag (tval (tfold f xs s)) \<le> B"
  using F
proof (induction xs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have a: "tmag (f x s) \<le> B \<and> mag (tval (f x s)) \<le> B" using Cons.prems by simp
  have b: "tmag (tfold f xs (tval (f x s))) \<le> B \<and> mag (tval (tfold f xs (tval (f x s)))) \<le> B"
    by (rule Cons.IH) (use a Cons.prems(2) in auto)
  show ?case using a b by simp
qed

lemma mag_update_any: "mag a \<le> B \<Longrightarrow> (k < length a \<Longrightarrow> mag x \<le> B) \<Longrightarrow> mag (a[k := x]) \<le> B"
  by (cases "k < length a") simp_all

subsection \<open>Buckets, ids, rows\<close>

lemma tbucket_mag:
  assumes f: "\<forall>x\<in>set xs. mag (f x) \<le> B" and xs: "mag xs \<le> B"
  shows "tmag (tbucket kf f N xs) \<le> B \<and> mag (tval (tbucket kf f N xs)) \<le> B"
proof -
  have body: "\<forall>x\<in>set (rev xs). \<forall>a::'b list list. mag a \<le> B \<longrightarrow>
      tmag (step 6 (a[kf x := f x # a ! kf x])) \<le> B \<and> mag (tval (step 6 (a[kf x := f x # a ! kf x]))) \<le> B"
  proof (intro ballI allI impI)
    fix x and a :: "'b list list" assume x: "x \<in> set (rev xs)" and a: "mag a \<le> B"
    have "mag (a[kf x := f x # a ! kf x]) \<le> B"
    proof (rule mag_update_any[OF a])
      assume k: "kf x < length a"
      have "mag (a ! kf x) \<le> B" using mag_list_elem[OF nth_mem[OF k]] a by linarith
      then show "mag (f x # a ! kf x) \<le> B" using f x by simp
    qed
    then show "tmag (step 6 (a[kf x := f x # a ! kf x])) \<le> B \<and> mag (tval (step 6 (a[kf x := f x # a ! kf x]))) \<le> B" by simp
  qed
  have a0: "mag (replicate N ([] :: 'b list)) \<le> B" by simp
  note T = tfold_mag_gen[OF body a0]
  show ?thesis unfolding tbucket_def using T xs by simp
qed

lemma tcid_mag: "length ns \<le> B \<Longrightarrow> tmag (tcid n ns) \<le> B \<and> mag (tval (tcid n ns)) \<le> B"
proof -
  assume l: "length ns \<le> B"
  have body: "\<forall>i\<in>set [0..<length ns]. \<forall>c. mag c \<le> B \<longrightarrow>
      tmag (step 3 (c[ns ! i := i])) \<le> B \<and> mag (tval (step 3 (c[ns ! i := i]))) \<le> B"
    using l by auto
  have c0: "mag (replicate n (0::nat)) \<le> B" by simp
  show ?thesis unfolding tcid_def using tfold_mag_gen[OF body c0] by simp
qed

lemma mag_pref: "mag (pref a rows) \<le> a + length (concat rows)"
proof (induction rows arbitrary: a)
  case Nil then show ?case by simp
next
  case (Cons r rs)
  have "mag (pref (a + length r) rs) \<le> a + length r + length (concat rs)" by (rule Cons.IH)
  then show ?case by simp
qed

lemma set_concat_update: "set (concat (a[k := v])) \<subseteq> set (concat a) \<union> set v"
  using set_update_subset_insert[of a k v] by auto

lemma bucket_set: "set (concat (bucket kf f N xs)) \<subseteq> f ` set xs"
proof (induction xs)
  case Nil show ?case by (simp add: bucket_def)
next
  case (Cons x xs)
  let ?a = "bucket kf f N xs"
  have e: "bucket kf f N (x # xs) = ?a[kf x := f x # ?a ! kf x]" by (simp add: bucket_def)
  have "set (concat (?a[kf x := f x # ?a ! kf x])) \<subseteq> Set.insert (f x) (set (concat ?a))"
  proof (cases "kf x < length ?a")
    case True
    have s2: "set (?a ! kf x) \<subseteq> set (concat ?a)" using nth_mem[OF True] by auto
    show ?thesis using set_concat_update[of ?a "kf x" "f x # ?a ! kf x"] s2 by auto
  next
    case False
    then have "?a[kf x := f x # ?a ! kf x] = ?a" by (intro list_update_beyond) simp
    then show ?thesis by auto
  qed
  then show ?case using e Cons.IH by auto
qed

lemma trows_mag:
  assumes k: "\<And>i. i < length keys \<Longrightarrow> keys ! i < N" and o: "length other = length keys" "mag other \<le> B"
    and B: "length keys \<le> B"
  shows "tmag (trows N keys other) \<le> B \<and> mag (tval (trows N keys other)) \<le> B"
proof -
  let ?xs = "[0..<length keys]"
  have mx: "mag ?xs \<le> B" by (rule mag_upt_le) (use B in simp)
  have fx: "\<forall>x\<in>set ?xs. mag (id x) \<le> B" using B by auto
  note TB = tbucket_mag[OF fx mx, of "(!) keys" N]
  let ?rows = "tval (tbucket ((!) keys) id N ?xs)"
  have rb: "?rows = bucket ((!) keys) id N ?xs" by (rule tbucket(1))
  have rv: "?rows = edge_rows N keys" unfolding rb by (rule bucket_rows[OF k])
  have lc: "length (concat ?rows) \<le> length keys" unfolding rv by (rule length_concat_rows)
  have ids: "\<forall>i\<in>set (concat ?rows). i < length keys"
  proof
    fix i assume "i \<in> set (concat ?rows)"
    then have "i \<in> id ` set ?xs" using bucket_set[of "(!) keys" id N ?xs] unfolding rb by blast
    then show "i < length keys" by simp
  qed
  have m1: "mag (concat ?rows) \<le> B"
  proof -
    have "\<forall>i\<in>set (concat ?rows). i \<le> B"
    proof
      fix i assume "i \<in> set (concat ?rows)"
      then have "i < length keys" using ids by blast
      then show "i \<le> B" using B by linarith
    qed
    then show ?thesis unfolding mag_nat_list_le .
  qed
  have m2: "mag (pref 0 ?rows) \<le> B" using mag_pref[of 0 ?rows] lc B by linarith
  have m3: "mag (map ((!) other) (concat ?rows)) \<le> B"
  proof (rule mag_map_le)
    fix i assume "i \<in> set (concat ?rows)"
    then have "i < length keys" using ids by blast
    then have il: "i < length other" using o(1) by linarith
    have "mag (other ! i) \<le> mag other" by (rule mag_list_elem[OF nth_mem[OF il]])
    then show "mag (other ! i) \<le> B" using o(2) by linarith
  qed
  have tm: "tmag (trows N keys other) = max (mag ?xs) (max (tmag (tbucket ((!) keys) id N ?xs)) (max (mag (concat ?rows))
      (max (mag (pref 0 ?rows)) (max (mag (map ((!) other) (concat ?rows)))
      (mag (pref 0 ?rows, map ((!) other) (concat ?rows), concat ?rows))))))"
    unfolding trows_def tmag_simps tick_simps by (rule refl)
  have tv: "tval (trows N keys other) = (pref 0 ?rows, map ((!) other) (concat ?rows), concat ?rows)"
    unfolding trows_def tick_simps by (rule refl)
  show ?thesis unfolding tm tv mag_simps(5) max.bounded_iff using mx TB m1 m2 m3 by blast
qed

subsection \<open>Depth-first search\<close>

lemma mag_map_Discover: "mag (map Discover xs) = mag xs"
  by (induction xs) simp_all

context input_graph
begin

lemma tdfs_mag:
  assumes adj: "length adj = n" "\<And>u. u < n \<Longrightarrow> adj ! u = heads u" and B: "n \<le> B"
  shows "tmag (tdfs adj n source) \<le> B" "mag (fst (tval (tdfs adj n source))) \<le> n"
proof -
  let ?b = "\<lambda>s::dfs_state \<times> bool list. fst (fst s) \<noteq> []"
  let ?f = "\<lambda>s. step (rdfs_cost adj s) (rdfs_step adj s)"
  let ?s0 = "((map Discover (adj ! source) @ [Finish source], [source], []), (replicate n False)[source := True]) :: dfs_state \<times> bool list"
  let ?Q = "\<lambda>s::dfs_state \<times> bool list. dfs_ok s \<and> mag (fst s) \<le> n"
  have hv: "mag (adj ! u) \<le> n" if "u < n" for u
    using head_valid adj(2)[OF that] by (auto simp: mag_nat_list_le less_imp_le)
  have hs: "adj ! source = heads source" by (rule adj(2)[OF valid])
  have Q0: "?Q ?s0"
  proof
    show "dfs_ok ?s0" unfolding dfs_ok_def using valid head_valid by (auto simp: hs nth_list_update)
    show "mag (fst ?s0) \<le> n" using hv[OF valid] valid by (simp add: mag_map_Discover)
  qed
  have st: "?Q (rdfs_step adj s)" if Q: "?Q s" for s
  proof -
    obtain evs seen ord mk where s: "s = ((evs, seen, ord), mk)" by (metis prod.collapse)
    have ok: "dfs_ok (rdfs_step adj s)" using dfs_simulates(2)[OF adj(2)] Q by blast
    have m: "mag evs \<le> n" "mag seen \<le> n" "mag ord \<le> n" using Q s by simp_all
    have ev: "\<forall>e\<in>set evs. ev_vertex e < n" using Q s by (simp add: dfs_ok_def)
    have "mag (fst (rdfs_step adj s)) \<le> n"
    proof (cases evs)
      case Nil then show ?thesis using s m by simp
    next
      case (Cons e xs)
      have mx: "mag xs \<le> n" using m(1) Cons by simp
      show ?thesis
      proof (cases e)
        case (Discover v)
        have v: "v < n" using ev Cons Discover by simp
        show ?thesis using s Cons Discover m mx v hv[OF v] by (simp add: mag_map_Discover)
      next
        case (Finish v)
        have v: "v < n" using ev Cons Finish by simp
        show ?thesis using s Cons Finish m mx v by simp
      qed
    qed
    then show ?thesis using ok by simp
  qed
  have body: "?Q (tval (?f s)) \<and> tmag (?f s) \<le> B" if "?Q s" "?b s" for s
  proof -
    have q: "?Q (rdfs_step adj s)" by (rule st[OF that(1)])
    obtain a mk where e: "rdfs_step adj s = (a, mk)" by (cases "rdfs_step adj s")
    have "mag (rdfs_step adj s) \<le> B" using q B e by simp
    then show ?thesis using q by simp
  qed
  note W = twhile_mag_inv[where P = ?Q and b = ?b and f = ?f and c = 2 and B = B, OF Q0 body]
  have m0: "mag ?s0 \<le> B" using Q0 B by simp
  have e: "tmag (tdfs adj n source) = max (mag ?s0) (tmag (twhile 2 ?b ?f ?s0))"
    unfolding tdfs_def tmag_simps tick_simps by (rule refl)
  show "tmag (tdfs adj n source) \<le> B" unfolding e using m0 W(1) by simp
  have r: "tval (tdfs adj n source) = tval (twhile 2 ?b ?f ?s0)" unfolding tdfs_def tick_simps by (rule refl)
  show "mag (fst (tval (tdfs adj n source))) \<le> n" unfolding r using W(2) by simp
qed

end

subsection \<open>Compaction\<close>

lemma cstep_mag:
  assumes st: "mag st \<le> B" and c: "mag (cid ! fst p) \<le> B" and z: "mag (snd p) \<le> B" and i: "i \<le> B" "Suc i \<le> B"
    and l: "length (fst st) \<le> B"
  shows "mag (cstep i cid p st) \<le> B \<and> length (fst (cstep i cid p st)) \<le> Suc (length (fst st))"
proof -
  obtain v z' where p: "p = (v, z')" by (cases p)
  obtain acc sp po where s: "st = (acc, sp, po)" by (cases st) auto
  have m: "mag acc \<le> B" "mag sp \<le> B" "mag po \<le> B" using st s by simp_all
  show ?thesis
  proof (cases "sp ! v = Suc i")
    case True
    have "mag (acc[po ! v := (i, cid ! v, min z' (snd (snd (acc ! (po ! v)))))]) \<le> B"
    proof (rule mag_update_any[OF m(1)])
      assume k: "po ! v < length acc"
      have a: "mag (acc ! (po ! v)) \<le> B" using mag_list_elem[OF nth_mem[OF k]] m(1) by linarith
      have w: "mag (snd (snd (acc ! (po ! v)))) \<le> B" using a by (metis mag_snd_le)
      have z': "mag z' \<le> B" using z p by simp
      have mx: "max (mag z') (mag (snd (snd (acc ! (po ! v))))) \<le> B" using z' w by simp
      have mm: "mag (min z' (snd (snd (acc ! (po ! v))))) \<le> B" by (rule le_trans[OF mag_min_le mx])
      show "mag (i, cid ! v, min z' (snd (snd (acc ! (po ! v))))) \<le> B" using i c p mm by simp
    qed
    then show ?thesis using True p s m by simp
  next
    case False
    have a: "mag (acc @ [(i, cid ! v, z')]) \<le> B" using m i c z p by simp
    have b: "mag (sp[v := Suc i]) \<le> B" "mag (po[v := length acc]) \<le> B" using m i l s by simp_all
    show ?thesis using False p s a b by simp
  qed
qed

lemma tinner_mag:
  assumes P: "\<forall>p\<in>set ps. mag (cid ! fst p) \<le> B \<and> mag (snd p) \<le> B" and i: "Suc i \<le> B"
  shows "mag st \<le> B \<Longrightarrow> length (fst st) + length ps \<le> B \<Longrightarrow>
    tmag (tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st) \<le> B \<and> mag (tval (tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st)) \<le> B"
  using P
proof (induction ps arbitrary: st)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  have pp: "mag (cid ! fst p) \<le> B" "mag (snd p) \<le> B" using Cons.prems(3) by simp_all
  have l: "length (fst st) \<le> B" using Cons.prems(2) by simp
  note C = cstep_mag[OF Cons.prems(1) pp _ i l]
  have C': "mag (cstep i cid p st) \<le> B \<and> length (fst (cstep i cid p st)) \<le> Suc (length (fst st))" by (rule C) (use i in simp)
  have l': "length (fst (cstep i cid p st)) + length ps \<le> B" using C' Cons.prems(2) by simp
  have I: "tmag (tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps (cstep i cid p st)) \<le> B \<and>
      mag (tval (tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps (cstep i cid p st))) \<le> B"
    by (rule Cons.IH) (use C' l' Cons.prems(3) in auto)
  show ?case using C' I by simp
qed

lemma tcompact_mag:
  assumes ns: "length ns + 1 \<le> B" and aw: "mag adjw \<le> B" "\<forall>i<length ns. ns ! i < length adjw"
    and cid: "mag cid \<le> B" "\<forall>i<length ns. \<forall>p\<in>set (adjw ! (ns ! i)). fst p < length cid"
    and sm: "sum_list (map (\<lambda>i. length (adjw ! (ns ! i))) [0..<length ns]) \<le> B"
  shows "tmag (tcompact n ns cid adjw) \<le> B"
proof -
  let ?F = "\<lambda>i st. do { ps \<leftarrow> step 2 (adjw ! (ns ! i)); tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st }"
  have row: "mag (adjw ! (ns ! i)) \<le> B" if "i < length ns" for i
    using mag_list_elem[OF nth_mem[OF aw(2)[rule_format, OF that]]] aw(1) by linarith
  have pp: "\<forall>p\<in>set (adjw ! (ns ! i)). mag (cid ! fst p) \<le> B \<and> mag (snd p) \<le> B" if "i < length ns" for i
  proof
    fix p assume p: "p \<in> set (adjw ! (ns ! i))"
    have "mag p \<le> B" using mag_list_elem[OF p] row[OF that] by linarith
    then have z: "mag (snd p) \<le> B" by (rule mag_snd_le)
    have "mag (cid ! fst p) \<le> B" using mag_list_elem[OF nth_mem[OF cid(2)[rule_format, OF that p]]] cid(1) by linarith
    then show "mag (cid ! fst p) \<le> B \<and> mag (snd p) \<le> B" using z by simp
  qed
  have outer: "set js \<subseteq> {..<length ns} \<Longrightarrow> mag st \<le> B \<Longrightarrow>
      length (fst st) + sum_list (map (\<lambda>i. length (adjw ! (ns ! i))) js) \<le> B \<Longrightarrow>
      tmag (tfold ?F js st) \<le> B \<and> mag (tval (tfold ?F js st)) \<le> B" for js st
  proof (induction js arbitrary: st)
    case Nil then show ?case by simp
  next
    case (Cons i js)
    have i: "i < length ns" using Cons.prems(1) by simp
    have si: "Suc i \<le> B" using i ns by simp
    have l: "length (fst st) + length (adjw ! (ns ! i)) \<le> B" using Cons.prems(3) by simp
    note T = tinner_mag[OF pp[OF i] si Cons.prems(2) l]
    let ?st' = "tval (tfold (\<lambda>p st. step 9 (cstep i cid p st)) (adjw ! (ns ! i)) st)"
    have len: "length (fst ?st') \<le> length (fst st) + length (adjw ! (ns ! i))"
    proof -
      have "\<And>ps st. length (fst (tval (tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st))) \<le> length (fst st) + length ps"
      proof -
        fix ps st show "length (fst (tval (tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st))) \<le> length (fst st) + length ps"
        proof (induction ps arbitrary: st)
          case Nil then show ?case by simp
        next
          case (Cons p ps)
          obtain v z where p: "p = (v, z)" by (cases p)
          obtain acc sp po where s: "st = (acc, sp, po)" by (cases st) auto
          have "length (fst (cstep i cid p st)) \<le> Suc (length (fst st))" using p s by simp
          then show ?case using Cons.IH[of "cstep i cid p st"] by simp
        qed
      qed
      then show ?thesis .
    qed
    have I: "tmag (tfold ?F js ?st') \<le> B \<and> mag (tval (tfold ?F js ?st')) \<le> B"
      by (rule Cons.IH) (use Cons.prems(1,3) T len in auto)
    show ?case using T I row[OF i] by simp
  qed
  have s0: "mag ([] :: arc list, replicate n (0::nat), replicate n (0::nat)) \<le> B" by simp
  have sub: "set [0..<length ns] \<subseteq> {..<length ns}" by auto
  have l0: "length (fst ([] :: arc list, replicate n (0::nat), replicate n (0::nat))) + sum_list (map (\<lambda>i. length (adjw ! (ns ! i))) [0..<length ns]) \<le> B"
    using sm by simp
  have O: "tmag (tfold ?F [0..<length ns] ([], replicate n 0, replicate n 0)) \<le> B"
    using outer[OF sub s0 l0] by simp
  show ?thesis unfolding tcompact_def using O s0 by simp
qed

subsection \<open>The certificate scan\<close>

lemma mag_take_bit: "mag (take_bit b (x::int)) \<le> 2 ^ b"
proof -
  have t: "0 \<le> take_bit b x" "take_bit b x < 2 ^ b" by (rule take_bit_nonnegative, rule take_bit_int_less_exp)
  have e: "int (2 ^ b) = 2 ^ b" by simp
  show ?thesis unfolding mag_int_le e using t by linarith
qed

lemma tscan_mag: "h \<le> B \<Longrightarrow> 2 ^ b \<le> B \<Longrightarrow> mag ta \<le> B \<Longrightarrow>
    tmag (tscan b es h sn ta) \<le> B \<and> mag (tval (tscan b es h sn ta)) \<le> B"
proof (induction es arbitrary: h sn ta)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain u v z where e: "e = (u, v, z)" by (cases e)
  show ?case
  proof (cases "h = 0")
    case True then show ?thesis using Cons.prems e by simp
  next
    case h: False
    let ?sn = "sn[u := True]"
    show ?thesis
    proof (cases "?sn ! v")
      case True
      let ?h = "fst (trim_bits h (z + ta ! u - ta ! v))"
      have hle: "?h \<le> h" using trim_bits_spec[OF prod.collapse[symmetric]] by blast
      have I: "tmag (tscan b es ?h ?sn ta) \<le> B \<and> mag (tval (tscan b es ?h ?sn ta)) \<le> B"
        by (rule Cons.IH) (use hle Cons.prems in simp_all)
      show ?thesis using h True I hle Cons.prems(1) e by simp
    next
      case False
      let ?ta = "ta[v := take_bit b (z + ta ! u)]"
      have tb: "mag (take_bit b (z + ta ! u)) \<le> B" using mag_take_bit[of b "z + ta ! u"] Cons.prems(2) by linarith
      have mt: "mag ?ta \<le> B" by (rule mag_update_le[OF Cons.prems(3) tb])
      have I: "tmag (tscan b es h (?sn[v := True]) ?ta) \<le> B \<and> mag (tval (tscan b es h (?sn[v := True]) ?ta)) \<le> B"
        by (rule Cons.IH) (use mt Cons.prems in simp_all)
      show ?thesis using h False I mt e by simp
    qed
  qed
qed

end
