section \<open>Magnitudes: Merge RAM\<close>
theory Merge_Mag
  imports Merge_RAM
begin

lemma fold_inv: "P s \<Longrightarrow> (\<And>x a. x \<in> set xs \<Longrightarrow> P a \<Longrightarrow> P (f x a)) \<Longrightarrow> P (fold f xs s)"
  by (induction xs arbitrary: s) simp_all

lemma int_mag_le: "- int B \<le> (z::int) \<Longrightarrow> z \<le> int B \<Longrightarrow> mag z \<le> B"
  by (simp add: nat_le_iff abs_le_iff)

lemma cmin_fold_mag:
  "\<forall>i \<in> set xs. i < length key \<and> i < length ofs \<Longrightarrow> mag r \<le> M \<Longrightarrow> mag key + mag ofs \<le> M \<Longrightarrow>
    mag (fold (\<lambda>i r. r[og ! i := min (r ! (og ! i)) ((key :: int list) ! i + ofs ! i)]) xs (r :: int list)) \<le> M"
proof (induction xs arbitrary: r)
  case (Cons i xs)
  have a: "mag (key ! i + ofs ! i) \<le> M" using mag_add_le[of "key ! i" "ofs ! i"] Cons.prems
    mag_list_elem[of "key ! i" key] mag_list_elem[of "ofs ! i" ofs] by (simp add: nth_mem)
  have "mag (r[og ! i := min (r ! (og ! i)) (key ! i + ofs ! i)]) \<le> M"
  proof (cases "og ! i < length r")
    case True
    have h: "mag (r ! (og ! i)) \<le> M" by (rule mag_nth_le[OF Cons.prems(2) True])
    have "mag (min (r ! (og ! i)) (key ! i + ofs ! i)) \<le> M" by (rule le_trans[OF mag_min_le max.boundedI[OF h a]])
    then show ?thesis by (rule mag_update_le[OF Cons.prems(2)])
  qed (simp add: Cons.prems(2))
  then show ?case using Cons.IH[of "r[og ! i := min (r ! (og ! i)) (key ! i + ofs ! i)]"] Cons.prems by simp
qed simp

lemma sweep_mag:
  "\<forall>x \<in> set es. fst x < length l0 \<Longrightarrow> mag nx \<le> M \<Longrightarrow> mag l0 + mag es \<le> M \<Longrightarrow>
    mag (fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) ((l0 :: int list) ! u + w)]) es (nx :: int list)) \<le> M"
proof (induction es arbitrary: nx)
  case (Cons x es)
  obtain u v w where x: "x = (u, v, w)" by (cases x)
  have u: "u < length l0" using Cons.prems(1) x by simp
  have w: "mag w \<le> mag (x # es)" using x by (simp add: le_max_iff_disj)
  have a: "mag (l0 ! u + w) \<le> M"
    using mag_add_le[of "l0 ! u" w] Cons.prems(3) mag_list_elem[OF nth_mem[OF u]] w by linarith
  have nx: "mag (nx[v := min (nx ! v) (l0 ! u + w)]) \<le> M"
  proof (cases "v < length nx")
    case True
    have h: "mag (nx ! v) \<le> M" by (rule mag_nth_le[OF Cons.prems(2) True])
    have "mag (min (nx ! v) (l0 ! u + w)) \<le> M" by (rule le_trans[OF mag_min_le max.boundedI[OF h a]])
    then show ?thesis by (rule mag_update_le[OF Cons.prems(2)])
  qed (simp add: Cons.prems(2))
  have "mag l0 + mag es \<le> M" using Cons.prems(3) by simp
  then show ?case using Cons.IH[OF _ nx] Cons.prems(1) x by simp
qed simp

context dial
begin

text \<open>Magnitudes: the keys stay in \<open>[low, low + nb)\<close>, the buckets hold copies, and the
  index is at most \<open>nb\<close>.\<close>

lemma mag_map_rev: "mag (map rev xs) = mag xs"
  by (induction xs) simp_all

lemma mag_stk: "mag (stk s) = mag s"
  by (cases s) (simp add: stk_def mag_map_rev)

lemma dinv_mag:
  assumes I: "dinv s" and B: "nat \<bar>low\<bar> + nb \<le> B" "K \<le> B"
  shows "mag s \<le> B"
proof -
  obtain key bk i where e: "s = (key, bk, i)" by (cases s)
  have d: "length key = K" "length bk = nb" "i \<le> nb" "\<forall>j<nb. \<forall>v \<in> set (bk ! j). v < K"
    "\<forall>v<K. low \<le> key ! v \<and> key ! v \<le> key0 ! v" using I e by (simp_all add: dinv_def)
  have k: "mag (key ! v) \<le> B" if "v < K" for v
  proof -
    have "low \<le> key ! v" "key ! v < low + int nb" using d(5) key0_rng[OF that] that by force+
    moreover have "int (nat \<bar>low\<bar>) = \<bar>low\<bar>" by simp
    ultimately show ?thesis using B(1) by (simp only: mag_int_le) linarith
  qed
  have km: "mag key \<le> B" unfolding mag_list_le using k d(1) by (auto simp: in_set_conv_nth)
  have bm: "mag bk \<le> B" unfolding mag_list_le[of bk]
  proof
    fix l assume "l \<in> set bk"
    then obtain j where "j < nb" "l = bk ! j" using d(2) by (auto simp: in_set_conv_nth)
    then have "\<forall>v\<in>set l. v < K" using d(4) by blast
    then show "mag l \<le> B" unfolding mag_nat_list_le using B(2) by (meson le_trans less_imp_le_nat)
  qed
  show ?thesis using km bm d(3) B(1) e by simp
qed

lemma dstep_st_ok:
  assumes I: "dinv (stk s)" and g: "case s of (key, bk, i) \<Rightarrow> i < nb"
  shows "dinv (stk (dstep_st s)) \<and> dmeasure (stk (dstep_st s)) < dmeasure (stk s)"
proof -
  obtain k b i where e: "s = (k, b, i)" by (cases s)
  have i: "i < nb" using g e by simp
  have st: "stk s = (k, map rev b, i)" using e by (simp add: stk_def)
  have I': "dinv (k, map rev b, i)" using I st by simp
  have lb: "i < length b" using I' i by (simp add: dinv_def)
  have ds: "stk (dstep_st s) = dstep (k, map rev b, i)" using dstep_st_rev[OF lb] e by simp
  show ?thesis unfolding ds st using dstep_inv[OF I' i] dstep_measure[OF I' i] by simp
qed

text \<open>Magnitudes of one round.\<close>

definition kbinv :: "int list \<times> nat list list \<Rightarrow> bool" where
  "kbinv p \<longleftrightarrow> length (fst p) = K \<and> (\<forall>v<K. low \<le> fst p ! v \<and> fst p ! v < low + int nb)
     \<and> (\<forall>x \<in> set (snd p). \<forall>v \<in> set x. v < K)"

lemma kbinv_mag:
  assumes I: "kbinv p" and B: "nat \<bar>low\<bar> + nb \<le> B" "K \<le> B"
  shows "mag p \<le> B"
proof -
  have k: "mag x \<le> B" if x: "x \<in> set (fst p)" for x
  proof -
    obtain v where v: "v < length (fst p)" "x = fst p ! v" using x by (auto simp: in_set_conv_nth)
    have "low \<le> x" "x < low + int nb" using I v unfolding kbinv_def by auto
    moreover have "int (nat \<bar>low\<bar>) = \<bar>low\<bar>" by simp
    ultimately show ?thesis using B(1) by (simp only: mag_int_le) linarith
  qed
  have b: "mag x \<le> B" if "x \<in> set (snd p)" for x
    using that I B(2) unfolding kbinv_def mag_nat_list_le by (meson le_trans less_imp_le_nat)
  show ?thesis using k b by (simp add: mag_prod_def mag_list_le)
qed

lemma relax_kbinv:
  assumes I: "kbinv p" and u: "u < K" and a: "a \<in> set (down ! u)"
  shows "kbinv (relax_st (low + int i) a p)"
proof -
  obtain v l where al: "a = (v, l)" by (cases a)
  obtain key bk where p: "p = (key, bk)" by (cases p)
  have vl: "v < K" "0 \<le> l" using arcs_ok[OF u a[unfolded al]] by simp_all
  have I': "length key = K" "\<forall>v<K. low \<le> key ! v \<and> key ! v < low + int nb" "\<forall>x \<in> set bk. \<forall>v \<in> set x. v < K"
    using I p by (simp_all add: kbinv_def)
  show ?thesis
  proof (cases "low + int i + l < key ! v")
    case True
    have k: "\<forall>w<K. low \<le> key[v := low + int i + l] ! w \<and> key[v := low + int i + l] ! w < low + int nb"
      using I'(1,2) True vl by (auto simp: nth_list_update)
    have b: "\<forall>x \<in> set (bk[bucket_of (low + int i + l) := v # bk ! bucket_of (low + int i + l)]). \<forall>w \<in> set x. w < K"
    proof (intro ballI)
      fix x w assume x: "x \<in> set (bk[bucket_of (low + int i + l) := v # bk ! bucket_of (low + int i + l)])" and w: "w \<in> set x"
      show "w < K"
      proof (cases "bucket_of (low + int i + l) < length bk")
        case False
        then have "x \<in> set bk" using x by simp
        then show ?thesis using I'(3) w by blast
      next
        case True
        have "x \<in> insert (v # bk ! bucket_of (low + int i + l)) (set bk)" using x set_update_subset_insert by fast
        then show ?thesis using w vl(1) I'(3) nth_mem[OF True] by auto
      qed
    qed
    show ?thesis using True k b I'(1) by (simp add: kbinv_def relax_st_def p al)
  next
    case False then show ?thesis using I by (simp add: relax_st_def p al)
  qed
qed

lemma dbody_mag:
  assumes I: "dinv (stk s)" and g: "case s of (key, bk, i) \<Rightarrow> i < nb" and B: "nat \<bar>low\<bar> + nb \<le> B" "K \<le> B"
  shows "tmag (dbody s) \<le> B"
proof -
  obtain k b i where e: "s = (k, b, i)" by (cases s)
  have i: "i < nb" using g e by simp
  have st: "stk s = (k, map rev b, i)" using e by (simp add: stk_def)
  have I': "dinv (k, map rev b, i)" using I st by simp
  have d0: "length k = K" "length (map rev b) = nb" "\<forall>j<nb. \<forall>v \<in> set (map rev b ! j). v < K"
    "\<forall>v<K. low \<le> k ! v \<and> k ! v \<le> key0 ! v" using I' unfolding dinv_def by auto
  have d: "length k = K" "length b = nb" "\<forall>j<nb. \<forall>v \<in> set (b ! j). v < K"
    "\<forall>v<K. low \<le> k ! v \<and> k ! v \<le> key0 ! v" using d0 by auto
  have ms: "mag (k, b, i) \<le> B" using dinv_mag[OF I B] e by (simp add: mag_stk)
  have mb1: "mag (b[i := tl (b ! i)]) \<le> B"
    using ms i d(2) by (intro mag_update_le mag_tl_le mag_nth_le) simp_all
  show ?thesis
  proof (cases "b ! i = []")
    case True
    then show ?thesis using ms i B by (simp add: dbody_def e)
  next
    case ne: False
    let ?u = "hd (b ! i)"
    have u: "?u < K" using d(3) i ne by simp
    let ?p = "(k, b[i := tl (b ! i)])"
    have p0: "kbinv ?p"
    proof -
      have "\<forall>x \<in> set (b[i := tl (b ! i)]). \<forall>v \<in> set x. v < K"
      proof (intro ballI)
        fix x v assume x: "x \<in> set (b[i := tl (b ! i)])" and v: "v \<in> set x"
        have "x \<in> set b \<or> x = tl (b ! i)" using x set_update_subset_insert[of b i] by auto
        then show "v < K"
        proof
          assume "x \<in> set b"
          then obtain j where "j < nb" "x = b ! j" using d(2) by (auto simp: in_set_conv_nth)
          then show ?thesis using d(3) v by blast
        next
          assume "x = tl (b ! i)"
          then have "v \<in> set (b ! i)" using v by (cases "b ! i") auto
          then show ?thesis using d(3) i by blast
        qed
      qed
      moreover have "\<forall>v<K. low \<le> k ! v \<and> k ! v < low + int nb"
        using d(4) key0_rng by fastforce
      ultimately show ?thesis using d(1) by (simp add: kbinv_def)
    qed
    have pres: "\<And>x a. x \<in> set (down ! ?u) \<Longrightarrow> kbinv a \<Longrightarrow> kbinv (relax_st (low + int i) x a)"
      using relax_kbinv[OF _ u] by blast
    have F: "fmid (relax_st (low + int i)) (down ! ?u) ?p \<le> B"
      by (rule fmid_inv[where P = kbinv, OF p0 pres kbinv_mag[OF _ B]])
    have G: "mag (fold (relax_st (low + int i)) (down ! ?u) ?p) \<le> B"
      by (rule kbinv_mag[OF fold_inv[where P = kbinv, OF p0 pres] B])
    have uB: "mag ?u \<le> B" unfolding mag_simps using u B(2) by linarith
    show ?thesis using ms mb1 F G i B ne uB by (simp add: dbody_def e tfoldl_parts mag_prod_def)
  qed
qed

theorem dial_ram_mag:
  assumes B: "nat \<bar>low\<bar> + nb \<le> B" "K \<le> B"
  shows "tmag dial_ram \<le> B" "mag (tval dial_ram) \<le> B"
proof -
  let ?b = "\<lambda>s::dial_state. case s of (key, bk, i) \<Rightarrow> i < nb"
  let ?s0 = "(key0, buckets0_st, 0) :: dial_state"
  have s0: "stk ?s0 = (key0, buckets0, 0)" by (simp add: stk_def buckets0_st_rev)
  have P0: "dinv (stk ?s0)" using s0 dinit by simp
  have m0: "mag buckets0_st \<le> B" using dinv_mag[OF P0 B] by (simp add: mag_stk)
  have body: "dinv (stk (tval (dbody s))) \<and> dmeasure (stk (tval (dbody s))) < dmeasure (stk s) \<and> tmag (dbody s) \<le> B"
    if "dinv (stk s)" "?b s" for s
    using dstep_st_ok[OF that] dbody_mag[OF that B] by (simp add: dbody_val)
  note W = twhile_mag[where P = "\<lambda>s. dinv (stk s)" and \<mu> = "\<lambda>s. dmeasure (stk s)", OF P0 body]
  have "mag (tval (twhile 1 ?b dbody ?s0)) \<le> B" using dinv_mag[OF W(1) B] by (simp add: mag_stk)
  then show "tmag dial_ram \<le> B" "mag (tval dial_ram) \<le> B" using W(2) m0 by (simp_all add: dial_ram_def)
qed

end

context merge_graph
begin

subsection \<open>Magnitudes\<close>

text \<open>The merge stores copies (fewer than \<open>K\<close>), vertices of the piece (fewer than \<open>n\<close>),
  colours, offsets in \<open>[2, 2K + 2m]\<close>, keys in \<open>[low, 1)\<close>, the costs of the piece's
  edges and arcs, and labels: those of a closure lie within the keys and offsets, those of a
  sweep within a closure's labels and the edge costs.\<close>

definition mconst :: "nat \<Rightarrow> bool" where "mconst B \<longleftrightarrow> mag cst + 5 * n + 16 * K + 4 \<le> B"

lemma low_eq: "nat \<bar>low\<bar> = 2 * n + 2 * K + 2 * m" "nbk = 2 * n + 2 * K + 2 * m + 1"
  using total_shift_eq by (simp_all add: low_def floor_def nbk_def nat_add_distrib)

lemma off_mag: "mag off \<le> 2 * K + 2 * m"
proof -
  have "mag (off ! i) \<le> 2 * K + 2 * m" if "i < K" for i
    using off_range[OF that] total_shift_eq by (intro int_mag_le) simp_all
  then show ?thesis unfolding mag_list_le using len_off by (auto simp: in_set_conv_nth)
qed

lemma cost_mag: "u < n \<Longrightarrow> e \<in> set (region_edges u) \<Longrightarrow> mag (cst ! (eid ! e)) \<le> mag cst \<and> index ! (to ! e) < n"
proof -
  assume u: "u < n" and e: "e \<in> set (region_edges u)"
  have R: "e \<in> set (out_edges st (vs ! u))" "to ! e \<in> set vs" using region_edge[OF u e] by simp_all
  have "vs ! u \<in> set vs" using u by (simp add: n_def)
  then have x: "vs ! u < N" using vsN by blast
  have "e < st ! N" by (rule edge_lt[OF csr(2) csr(1) x R(1)])
  then have "eid ! e < length cst" using heads csr(3) by simp
  then show ?thesis using mag_list_elem[of "cst ! (eid ! e)" cst] vs_index[OF R(2)] by (simp add: nth_mem)
qed

lemma edges_mag: "mag edges \<le> n + mag cst" "\<forall>x \<in> set edges. fst x < n"
proof -
  have "mag x \<le> n + mag cst \<and> fst x < n" if "x \<in> set edges" for x
  proof -
    have "\<exists>u e. u < n \<and> e \<in> set (region_edges u) \<and> x = (u, index ! (to ! e), cst ! (eid ! e))"
      using that by (auto simp: edges_def)
    then obtain u e where ue: "u < n" "e \<in> set (region_edges u)" "x = (u, index ! (to ! e), cst ! (eid ! e))"
      by blast
    then show ?thesis using cost_mag[OF ue(1,2)] by simp
  qed
  then show "mag edges \<le> n + mag cst" "\<forall>x \<in> set edges. fst x < n" unfolding mag_list_le by blast+
qed

lemma down_mag: "mag down \<le> mag cst + 4 * K + 4 * m"
proof -
  have "mag a \<le> mag cst + 4 * K + 4 * m" if f: "fr < K" and a: "a \<in> set (arcs_of fr)" for fr a
  proof -
    obtain t l where tl: "a = (t, l)" by (cases a)
    note A = arcs_of_props[OF f a[unfolded tl]]
    obtain e where e: "e \<in> set (region_edges (orig ! fr))" "l = cst ! (eid ! e) + off ! fr - off ! t"
      using A(3) by blast
    have o: "orig ! fr < n" using copy_vertex[OF f] by simp
    have c: "mag (cst ! (eid ! e)) \<le> mag cst" using cost_mag[OF o e(1)] by simp
    have of: "mag (off ! fr) \<le> 2 * K + 2 * m" "mag (off ! t) \<le> 2 * K + 2 * m"
      using off_range[OF f] off_range[OF A(1)] total_shift_eq by (intro int_mag_le; simp)+
    have "mag (cst ! (eid ! e) + off ! fr - off ! t) \<le> mag cst + 4 * K + 4 * m"
      using mag_diff_le[of "cst ! (eid ! e) + off ! fr" "off ! t"] mag_add_le[of "cst ! (eid ! e)" "off ! fr"] c of
      by linarith
    then have "mag l \<le> mag cst + 4 * K + 4 * m" by (simp only: e(2))
    then show ?thesis using A(1) tl by simp
  qed
  then show ?thesis unfolding down_def mag_list_le by auto
qed

lemma copies_mag: "mag orig \<le> n" "mag col \<le> K"
proof -
  have "orig ! i < n \<and> col ! i < m" if "i < K" for i using copy_vertex[OF that] by simp
  then show "mag orig \<le> n" "mag col \<le> K" using len_col m_le_K unfolding K_def mag_nat_list_le
    by (auto simp: in_set_conv_nth K_def less_imp_le dest!: spec[of _ "_ :: nat"]) (metis K_def le_trans less_imp_le_nat)
qed

lemma rclosure_mag:
  assumes l: "length l = n" and r: "\<And>u. u < n \<Longrightarrow> floor \<le> l ! u \<and> l ! u \<le> 0" and B: "mconst B"
  shows "tmag (rclosure orig off down low nbk l) \<le> B" "mag (tval (rclosure orig off down low nbk l)) \<le> 4 * n + 12 * K + 1"
proof -
  interpret D: dial K down "key0_of l" low nbk using dial_ok[OF l r] by (simp add: key0_of_def)
  have mK: "m \<le> K" by (rule m_le_K)
  have lB: "nat \<bar>low\<bar> + nbk \<le> B" "K \<le> B" using low_eq B mK by (simp_all add: mconst_def)
  note DM = D.dial_ram_mag[OF lB]
  have k0: "map (\<lambda>i. l ! (orig ! i) - off ! i) [0..<K] = key0_of l" by (simp add: key0_of_def)
  have lm: "mag l \<le> 2 * n" unfolding mag_list_le
  proof
    fix x assume "x \<in> set l"
    then obtain i where "i < n" "x = l ! i" using l by (auto simp: in_set_conv_nth)
    then show "mag x \<le> 2 * n" using r[of i] by (intro int_mag_le) (simp_all add: floor_def)
  qed
  have k0m: "mag (key0_of l) \<le> B"
  proof -
    have "mag (key0_of l ! i) \<le> B" if "i < K" for i
    proof -
      have "low \<le> key0_of l ! i" "key0_of l ! i < low + int nbk" using D.key0_rng[OF that] by simp_all
      moreover have "int (nat \<bar>low\<bar>) = \<bar>low\<bar>" by simp
      ultimately show ?thesis using lB(1) by (simp only: mag_int_le) linarith
    qed
    then show ?thesis unfolding mag_list_le using D.key0_len by (auto simp: in_set_conv_nth)
  qed
  obtain key bk i where e: "tval D.dial_ram = (key, bk, i)" by (cases "tval D.dial_ram")
  have lB': "nat \<bar>low\<bar> + nbk \<le> nat \<bar>low\<bar> + nbk" "K \<le> nat \<bar>low\<bar> + nbk" using low_eq by simp_all
  have km: "mag key \<le> nat \<bar>low\<bar> + nbk" using D.dial_ram_mag(2)[OF lB'] e by simp
  have kl: "length key = K"
  proof -
    obtain key' bk' j where dr: "D.drun = Some (key', bk', j)" "length key' = K" using D.drun_result by blast
    have "D.drun = Some (key, map rev bk, i)" using D.dial_ram_spec(1) e by (simp add: D.stk_def)
    then show ?thesis using dr by simp
  qed
  have v: "tval (rclosure orig off down low nbk l) = cmin orig off key l"
    by (simp add: rclosure_def tupt_eq tcmin_fold tfoldl_parts cmin_def k0 K_def[symmetric] e)
  have cm: "mag (cmin orig off key l) \<le> 4 * n + 12 * K + 1"
    unfolding cmin_def
  proof (rule cmin_fold_mag)
    show "\<forall>i \<in> set [0..<length orig]. i < length key \<and> i < length off" using kl len_off by (simp add: K_def)
    show "mag l \<le> 4 * n + 12 * K + 1" using lm by simp
    show "mag key + mag off \<le> 4 * n + 12 * K + 1" using km off_mag low_eq mK by simp
  qed
  show "mag (tval (rclosure orig off down low nbk l)) \<le> 4 * n + 12 * K + 1" unfolding v by (rule cm)
  have fm: "fmid (\<lambda>i r. r[orig ! i := min (r ! (orig ! i)) (key ! i + off ! i)]) [0..<K] l \<le> 4 * n + 12 * K + 1"
  proof (rule fmid_inv[where P = "\<lambda>r. mag r \<le> 4 * n + 12 * K + 1"])
    show "mag l \<le> 4 * n + 12 * K + 1" using lm by simp
  next
    fix i and r :: "int list" assume i: "i \<in> set [0..<K]" and r: "mag r \<le> 4 * n + 12 * K + 1"
    have "mag (fold (\<lambda>i r. r[orig ! i := min (r ! (orig ! i)) (key ! i + off ! i)]) [i] r) \<le> 4 * n + 12 * K + 1"
    proof (rule cmin_fold_mag)
      show "\<forall>j \<in> set [i]. j < length key \<and> j < length off" using i kl len_off by simp
      show "mag r \<le> 4 * n + 12 * K + 1" by (rule r)
      show "mag key + mag off \<le> 4 * n + 12 * K + 1" using km off_mag low_eq mK by simp
    qed
    then show "mag (r[orig ! i := min (r ! (orig ! i)) (key ! i + off ! i)]) \<le> 4 * n + 12 * K + 1" by simp
  qed simp
  have "4 * n + 12 * K + 1 \<le> B" using B by (simp add: mconst_def)
  then show "tmag (rclosure orig off down low nbk l) \<le> B"
    using k0m DM(1) cm fm by (simp add: rclosure_def tupt_eq tcmin_fold tfoldl_parts cmin_def k0 K_def[symmetric] e)
qed

lemma rrounds_mag:
  assumes B: "mconst B"
  shows "length l = n \<Longrightarrow> (\<forall>u<n. floor \<le> l ! u \<and> l ! u \<le> 0) \<Longrightarrow>
    tmag (rrounds orig off down edges low nbk k l) \<le> B \<and> mag (tval (rrounds orig off down edges low nbk k l)) \<le> B"
proof (induction k arbitrary: l)
  case 0 then show ?case by simp
next
  case (Suc k)
  have r: "\<And>u. u < n \<Longrightarrow> floor \<le> l ! u \<and> l ! u \<le> 0" using Suc.prems(2) by blast
  note C = rclosure_spec[OF Suc.prems(1) r]
  note CM = rclosure_mag[OF Suc.prems(1) r B]
  let ?l1 = "closure l"
  obtain key where cp: "length ?l1 = n" "\<And>u. u < n \<Longrightarrow> ?l1 ! u \<le> l ! u"
    using closure_props[OF Suc.prems(1) r] by metis
  have l1m: "mag ?l1 \<le> 4 * n + 12 * K + 1" using CM(2) C(1) by simp
  have l1B: "mag ?l1 \<le> B" using l1m B by (simp add: mconst_def)
  let ?l2 = "fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (?l1 ! u + w)]) edges ?l1"
  have l2m: "mag ?l2 \<le> B"
  proof (rule sweep_mag)
    show "\<forall>x \<in> set edges. fst x < length ?l1" using edges_mag(2) cp(1) by simp
    show "mag ?l1 \<le> B" by (rule l1B)
    show "mag ?l1 + mag edges \<le> B" using l1m edges_mag(1) B by (simp add: mconst_def)
  qed
  have fm: "fmid (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (?l1 ! u + w)]) edges ?l1 \<le> B"
  proof (rule fmid_inv[where P = "\<lambda>nx. mag nx \<le> B"])
    show "mag ?l1 \<le> B" by (rule l1B)
  next
    fix x and a :: "int list" assume x: "x \<in> set edges" and a: "mag a \<le> B"
    have "mag (fold (\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (?l1 ! u + w)]) [x] a) \<le> B"
    proof (rule sweep_mag)
      show "\<forall>y \<in> set [x]. fst y < length ?l1" using edges_mag(2) cp(1) x by simp
      show "mag a \<le> B" by (rule a)
      show "mag ?l1 + mag [x] \<le> B" using l1m edges_mag(1) B mag_list_elem[OF x] by (simp add: mconst_def)
    qed
    then show "mag ((\<lambda>(u, v, w) nx. nx[v := min (nx ! v) (?l1 ! u + w)]) x a) \<le> B" by simp
  qed simp
  note S = sweep_fold_le[of ?l1 edges ?l1]
  show ?case
  proof (cases "\<exists>u<n. ?l1 ! u < floor")
    case True
    have h: "(\<exists>u<n. ?l1 ! u < floor) = True" using True by simp
    show ?thesis using CM(1) by (simp only: rrounds.simps tick_simps tmag_simps C(1) h if_True below_floor) simp
  next
    case f1: False
    show ?thesis
    proof (cases "\<exists>u<n. ?l2 ! u < floor")
      case True
      then show ?thesis using f1 CM(1) l1B l2m fm by (simp add: C(1) tfoldl_parts tmap_eq)
    next
      case f2: False
      show ?thesis
      proof (cases "?l2 = ?l1")
        case True
        then show ?thesis using f1 f2 CM(1) l1B l2m fm by (simp add: C(1) tfoldl_parts tmap_eq)
      next
        case ne: False
        have l2: "length ?l2 = n" "\<forall>u<n. floor \<le> ?l2 ! u \<and> ?l2 ! u \<le> 0"
        proof -
          show "length ?l2 = n" using S cp(1) by simp
          show "\<forall>u<n. floor \<le> ?l2 ! u \<and> ?l2 ! u \<le> 0"
          proof (intro allI impI)
            fix u assume u: "u < n"
            have "?l2 ! u \<le> ?l1 ! u" using S cp(1) u by simp
            moreover have "?l1 ! u \<le> l ! u" by (rule cp(2)[OF u])
            moreover have "floor \<le> ?l2 ! u" using f2 u not_less by blast
            ultimately show "floor \<le> ?l2 ! u \<and> ?l2 ! u \<le> 0" using r[OF u] by simp
          qed
        qed
        note IH = Suc.IH[OF l2]
        have h: "(\<exists>u<n. ?l1 ! u < floor) = False" "(\<exists>u<n. ?l2 ! u < floor) = False" "(?l2 = ?l1) = False"
          using f1 f2 ne by simp_all
        have "tmag (rrounds orig off down edges low nbk (Suc k) l) \<le> B"
          using IH CM(1) l1B l2m fm by (simp add: C(1) h tfoldl_parts tmap_eq)
        moreover have "tval (rrounds orig off down edges low nbk (Suc k) l) = tval (rrounds orig off down edges low nbk k ?l2)"
          by (simp add: C(1) h tfoldl_parts tmap_eq)
        ultimately show ?thesis using IH by simp
      qed
    qed
  qed
qed

theorem rmerge_mag:
  assumes mb: "length mb = N" "\<forall>w<N. \<not> mb ! w" and B: "mconst B"
  shows "tmag (rmerge mb) \<le> B" "mag (tval (rmerge mb)) \<le> B"
proof -
  let ?mb1 = "fold (\<lambda>v a. a[v := True]) vs mb"
  note M1 = fold_set_marks[OF mb(1) vsN, of True]
  have mk: "marks ?mb1" using M1 mb(2) by (auto simp: marks_def)
  have l0: "length (replicate n (0::int)) = n" "\<forall>u<n. floor \<le> replicate n (0::int) ! u \<and> replicate n (0::int) ! u \<le> 0"
    by (simp_all add: floor_def)
  note R = rrounds_mag[OF B l0, of "Suc (min bound (n - 1))"]
  have mK: "m \<le> K" by (rule m_le_K)
  have c: "mag orig \<le> B" "mag col \<le> B" "mag off \<le> B" "nat \<bar>low\<bar> \<le> B" "nbk \<le> B" "mag down \<le> B" "mag edges \<le> B"
    using copies_mag off_mag low_eq down_mag edges_mag(1) B mK by (simp_all add: mconst_def)
  have v: "tval (rmerge mb) = (tval (rrounds orig off down edges low nbk (Suc (min bound (n - 1))) (replicate n 0)),
      fold (\<lambda>v a. a[v := False]) vs ?mb1)"
    by (simp add: rmerge_def cpass_all down_lt_eq[OF mk] edges_mb_eq[OF mk] del: rrounds.simps)
  show "mag (tval (rmerge mb)) \<le> B" unfolding v using R by simp
  then show "tmag (rmerge mb) \<le> B" using R c unfolding v
    by (simp add: rmerge_def cpass_all down_lt_eq[OF mk] edges_mb_eq[OF mk] del: rrounds.simps)
qed

end

end
