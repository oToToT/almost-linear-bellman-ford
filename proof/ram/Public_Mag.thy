section \<open>Magnitudes: the public solver\<close>
theory Public_Mag
  imports Public_RAM Core_Mag Front_Mag
begin

text \<open>Every number \<open>rpublic n A s\<close> stores is at most \<open>2\<^sup>6\<^sup>2 (n + |A| + U + 2)\<^sup>4\<close>, where \<open>U\<close> is
  the magnitude of the input (its vertex numbers and the absolute values of its weights). A word
  of \<open>O(log (n + |A| + U))\<close> bits therefore holds every value, and the unit-cost step count of
  \<open>rpublic_correct\<close> is a word-RAM count, under the convention of \<open>Tick\<close> that the arithmetic
  inside one step fits in a constant number of such words.\<close>

subsection \<open>Small loops\<close>

lemma tbits_mag: "tmag (tbits x) \<le> x"
proof (induction x rule: tbits.induct)
  case 1 then show ?case by simp
next
  case (2 x)
  have d: "Suc x div 2 \<le> x" by presburger
  have b: "bits (Suc x div 2) \<le> Suc x div 2" by (rule bits_le)
  have "tmag (tbits (Suc x div 2)) \<le> Suc x div 2" by (rule 2) simp
  then show ?case using b d by (simp add: tbits_val)
qed

lemma tcount_mag: "c + length xs \<le> B \<Longrightarrow> tmag (tfold (\<lambda>t c. step k (if P t then Suc c else c)) xs c) \<le> B"
proof (induction xs arbitrary: c)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have a: "(if P x then Suc c else c) + length xs \<le> B" using Cons.prems by simp
  have "tmag (tfold (\<lambda>t c. step k (if P t then Suc c else c)) xs (if P x then Suc c else c)) \<le> B" by (rule Cons.IH[OF a])
  then show ?case using Cons.prems by simp
qed

lemma tsqrt_mag: "tmag (tsqrt y) \<le> y" unfolding tsqrt_def by (rule tcount_mag) simp

lemma tpow2_mag: "tmag (tpow2 k) \<le> 2 ^ k"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have "(2::nat) ^ k \<le> 2 ^ Suc k" by simp
  then show ?case using Suc by (simp add: tpow2_val)
qed

text \<open>The two tables are dynamic programs whose entry \<open>i\<close> is at most \<open>i\<close>.\<close>

lemma dp_step:
  assumes a: "length a = n" "\<forall>i<n. a ! i \<le> i" and x: "x \<le> n"
  shows "length (a @ [x]) = Suc n \<and> (\<forall>i<Suc n. (a @ [x]) ! i \<le> i) \<and> mag (a @ [x]) \<le> n"
proof -
  have e: "\<forall>i<Suc n. (a @ [x]) ! i \<le> i"
  proof (intro allI impI)
    fix i assume i: "i < Suc n"
    show "(a @ [x]) ! i \<le> i"
    proof (cases "i < n")
      case True then show ?thesis using a by (simp add: nth_append)
    next
      case False then have "i = n" using i by simp
      then show ?thesis using a x by (simp add: nth_append)
    qed
  qed
  have m: "\<forall>y\<in>set (a @ [x]). y \<le> n"
  proof
    fix y assume y: "y \<in> set (a @ [x])"
    have l: "length (a @ [x]) = Suc n" using a(1) by simp
    obtain i where i: "i < Suc n" "(a @ [x]) ! i = y" using y unfolding in_set_conv_nth l by blast
    show "y \<le> n" using e i by fastforce
  qed
  show ?thesis using a(1) e m unfolding mag_nat_list_le by simp
qed

lemma tlev_mag: "length (tval (tlev r n)) = n \<and> (\<forall>i<n. tval (tlev r n) ! i \<le> i) \<and> tmag (tlev r n) \<le> n"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  let ?a = "tval (tlev r n)"
  let ?x = "if n = 0 \<or> r = 0 then 0 else Suc (?a ! drop_bit r n)"
  have x: "?x \<le> n"
  proof (cases "n = 0 \<or> r = 0")
    case True then show ?thesis by simp
  next
    case False
    have r0: "0 < r" using False by simp
    have r1: "1 < (2::nat) ^ r" by (rule one_less_power) (use r0 in simp_all)
    have d: "drop_bit r n < n" unfolding drop_bit_eq_div by (rule div_less_dividend[OF r1]) (use False in simp)
    then have "?a ! drop_bit r n \<le> drop_bit r n" using Suc.IH by blast
    then show ?thesis using d False by simp
  qed
  note D = dp_step[of ?a n ?x]
  have D': "length (?a @ [?x]) = Suc n \<and> (\<forall>i<Suc n. (?a @ [?x]) ! i \<le> i) \<and> mag (?a @ [?x]) \<le> n"
    by (rule D) (use Suc.IH x in simp_all)
  have t: "tmag (tlev r n) \<le> n" using Suc.IH by simp
  show ?case using D' t by simp
qed

lemma tbt_mag: "length (tval (tbt y)) = y \<and> (\<forall>i<y. tval (tbt y) ! i \<le> i) \<and> tmag (tbt y) \<le> y"
proof (induction y)
  case 0 then show ?case by simp
next
  case (Suc y)
  let ?a = "tval (tbt y)"
  let ?x = "if y = 0 then 0 else Suc (?a ! (y div 2))"
  have x: "?x \<le> y"
  proof (cases "y = 0")
    case True then show ?thesis by simp
  next
    case False
    have d: "y div 2 < y" using False by simp
    then have "?a ! (y div 2) \<le> y div 2" using Suc.IH by blast
    then show ?thesis using d False by simp
  qed
  have D': "length (?a @ [?x]) = Suc y \<and> (\<forall>i<Suc y. (?a @ [?x]) ! i \<le> i) \<and> mag (?a @ [?x]) \<le> y"
    by (rule dp_step) (use Suc.IH x in simp_all)
  have t: "tmag (tbt y) \<le> y" using Suc.IH by simp
  show ?case using D' t by simp
qed

lemma tcert_mag: "tmag (tcert N H es) \<le> 2 ^ H \<and> mag (tval (tcert N H es)) \<le> 2 ^ H"
proof -
  have H: "H \<le> 2 ^ H" by (rule less_imp_le, rule less_exp)
  have z: "mag (replicate N (0::int)) \<le> 2 ^ H" by simp
  note T = tscan_mag[OF H order_refl z, of es "(replicate N False)[0 := True]"]
  show ?thesis unfolding tcert_def using T z by simp
qed

lemma mag_rrestore:
  assumes c: "\<And>ds v. r = Distances ds \<Longrightarrow> v < n \<Longrightarrow> mk ! v \<Longrightarrow> cid ! v < length ds"
  shows "mag (rrestore n mk cid r) \<le> mag r"
proof (cases r)
  case (Distances ds)
  have "mag (map (\<lambda>v. if mk ! v then ds ! (cid ! v) else None) [0..<n]) \<le> mag ds"
  proof (rule mag_map_le)
    fix v assume v: "v \<in> set [0..<n]"
    show "mag (if mk ! v then ds ! (cid ! v) else None) \<le> mag ds"
    proof (cases "mk ! v")
      case True
      have "cid ! v < length ds" using c[OF Distances _ True] v by simp
      then show ?thesis using True mag_list_elem[OF nth_mem] by simp
    qed simp
  qed
  then show ?thesis using Distances by (simp add: rrestore_def)
qed (simp_all add: rrestore_def)

lemma (in band_scaling_ram) rcore_len: "tval (rcore Tl) = Distances ds \<Longrightarrow> length ds = N"
  unfolding rcore_def by (auto split: option.splits)

subsection \<open>The band constants\<close>

text \<open>The constants of the band divider depend on its parameters only; their kernel definitions,
  which code generation also uses, unfold them.\<close>

setup \<open>fn thy => fold (fn (b, c) => fn thy => snd (Global_Theory.store_thm (Binding.name b, kernel_def thy c) thy))
  [("bG_kernel", @{const_name band_divider.bG}), ("bN_kernel", @{const_name band_divider.bN}),
   ("bS_kernel", @{const_name band_divider.bS}), ("bH_kernel", @{const_name band_divider.bH}),
   ("hS_kernel", @{const_name band_divider.hS})] thy\<close>

lemma band_consts:
  fixes L b :: nat
  assumes b: "1 \<le> b" and L: "L = (2 ^ b) ^ 8"
  shows "band_divider.bG b \<le> 16 * L" "band_divider.bN L b \<le> 10 * (L * L)" "band_divider.bS L b \<le> 640 * (L * (L * L))"
    "band_divider.bH L b \<le> 400 * L" "band_divider.hS L b \<le> 25600 * (L * L)"
proof -
  let ?p = "(2::nat) ^ b"
  have p1: "1 \<le> ?p" by simp
  have pL: "?p \<le> L" unfolding L using power_increasing[of 1 8 ?p] p1 by simp
  have p2L: "?p ^ 2 \<le> L" unfolding L by (rule power_increasing) (use p1 in simp_all)
  have p7L: "(2::nat) ^ (7 * b) \<le> L"
  proof -
    have "(2::nat) ^ (7 * b) = ?p ^ 7" by (simp add: power_mult[symmetric] mult.commute)
    also have "\<dots> \<le> L" unfolding L by (rule power_increasing) (use p1 in simp_all)
    finally show ?thesis .
  qed
  have L1: "1 \<le> L" using p1 pL by linarith
  have bL: "b \<le> L" using less_exp[of b] pL by linarith
  have G: "band_divider.bG b = 16 * ?p ^ 2" unfolding bG_kernel by (rule refl)
  show G16: "band_divider.bG b \<le> 16 * L" unfolding G using p2L by simp
  have pp: "1 \<le> ?p ^ 2" using p1 by (simp add: one_le_power)
  have G12: "12 \<le> band_divider.bG b" unfolding G using pp by linarith
  have Gp: "0 < band_divider.bG b" using G12 by linarith
  have q: "12 * L div band_divider.bG b \<le> L"
  proof -
    have "12 * L div band_divider.bG b \<le> 12 * L div 12" by (rule div_le_mono2) (use G12 in simp_all)
    then show ?thesis by simp
  qed
  have N: "band_divider.bN L b = Suc (L div b) + 2 ^ (7 * b) + 7 * b * (12 * L div band_divider.bG b)"
    unfolding bN_kernel band_blocks_def by (rule refl)
  have m: "7 * b * (12 * L div band_divider.bG b) \<le> 7 * L * L" using mult_le_mono[OF mult_le_mono2[OF bL, of 7] q] by simp
  have LL: "L \<le> L * L" "1 \<le> L * L" using L1 by simp_all
  have dv: "L div b \<le> L" by (rule div_le_dividend)
  show N10: "band_divider.bN L b \<le> 10 * (L * L)" unfolding N using dv p7L m LL by linarith
  have S: "band_divider.bS L b = 4 * band_divider.bG b * band_divider.bN L b" unfolding bS_kernel by (rule refl)
  have "4 * band_divider.bG b * band_divider.bN L b \<le> 4 * (16 * L) * (10 * (L * L))"
    by (intro mult_le_mono order_refl G16 N10)
  then show "band_divider.bS L b \<le> 640 * (L * (L * L))" unfolding S by simp
  have H: "band_divider.bH L b = (384 * L + band_divider.bG b - 1) div band_divider.bG b" unfolding bH_kernel by (rule refl)
  have H4: "band_divider.bH L b \<le> 400 * L"
  proof -
    have "band_divider.bH L b \<le> 384 * L + band_divider.bG b - 1" unfolding H by (rule div_le_dividend)
    then show ?thesis using G16 by linarith
  qed
  then show "band_divider.bH L b \<le> 400 * L" .
  have hS: "band_divider.hS L b = 4 * band_divider.bG b * band_divider.bH L b" unfolding hS_kernel by (rule refl)
  have "4 * band_divider.bG b * band_divider.bH L b \<le> 4 * (16 * L) * (400 * L)"
    by (intro mult_le_mono order_refl G16 H4)
  then show "band_divider.hS L b \<le> 25600 * (L * L)" unfolding hS by simp
qed

text \<open>Products of bounds of the form \<open>c Y\<^sup>i\<close>.\<close>

lemma pmul: "(a::nat) \<le> c * Y ^ i \<Longrightarrow> b \<le> d * Y ^ j \<Longrightarrow> c * d = e \<Longrightarrow> i + j = k \<Longrightarrow> a * b \<le> e * Y ^ k"
proof -
  assume "a \<le> c * Y ^ i" "b \<le> d * Y ^ j" and e: "c * d = e" and k: "i + j = k"
  then have "a * b \<le> (c * Y ^ i) * (d * Y ^ j)" by (intro mult_le_mono)
  also have "\<dots> = (c * d) * Y ^ (i + j)" by (simp add: power_add ac_simps)
  finally show ?thesis unfolding e k .
qed

lemma pup: "1 \<le> (Y::nat) \<Longrightarrow> i \<le> 4 \<Longrightarrow> a \<le> c * Y ^ i \<Longrightarrow> a \<le> c * Y ^ 4"
proof -
  assume Y: "1 \<le> Y" and i: "i \<le> 4" and a: "a \<le> c * Y ^ i"
  have "Y ^ i \<le> Y ^ 4" by (rule power_increasing[OF i Y])
  then have "c * Y ^ i \<le> c * Y ^ 4" by (rule mult_le_mono2)
  then show ?thesis by (rule le_trans[OF a])
qed

subsection \<open>The core on the compact arcs\<close>

context unbounded_compaction
begin

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT by (rule band_rows_staged)

interpretation R: band_scaling_ram rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT rr rr rkw "level_table rr (2 ^ rkw)"
    "btab_dp (Suc rvol)" rvol "weights C" "word_rows.masses rN rst" rvol "band_levels rvol" "band_bits rvol"
    S.H.G.saved "rH - S.H.G.saved" "bits rW + (rH - S.H.G.saved)"
proof (intro band_scaling_ram.intro[OF band_rows_staged] nat_keys.intro band_scaling_ram_axioms.intro)
  show "0 < rr" by simp
  show "rkw \<le> rr * rr" using Suc_sqrt_power2_gt[of rkw] by (simp add: power2_eq_square)
  show "rN < 2 ^ rkw" by (rule less_two_power_bits)
  show "\<And>x. x \<le> rvol \<Longrightarrow> btab_dp (Suc rvol) ! x = bits x" using btab_dp[of "Suc rvol"] by simp
  show "S.volume \<le> rvol" using rvol by simp
  show "rr = Discrete.sqrt rkw + 1" "rr = Discrete.sqrt rkw + 1" by simp_all
  have "rkw \<le> bits S.volume" using n_le_vol rvol by (intro bits_mono) simp
  also have "\<dots> \<le> S.bandL" by (rule bits_le_levels)
  finally show "rkw \<le> S.bandL" .
  show "length (weights C) = length (tails C)" by simp
  show "\<And>i. i < length (tails C) \<Longrightarrow> weights C ! i = edgeweight (tails C ! i) (targets C ! i)"
  proof -
    fix i assume i: "i < length (tails C)"
    obtain u v z where c: "C ! i = (u, v, z)" by (cases "C ! i")
    have "(u, v, z) \<in> set C" using nth_mem[of i C] i c by simp
    then show "weights C ! i = edgeweight (tails C ! i) (targets C ! i)" using arc_rep c i by simp
  qed
qed (use rvol in simp_all)

text \<open>\<open>rY\<close> bounds the compact vertex count, the number of compact arcs and their weights.\<close>
abbreviation "rY \<equiv> rN + length C + mag (weights C) + 2"

lemma weights_mag: "mag (weights C) \<le> mag A"
proof -
  interpret D: compact_graph n "erase_weights A" source ns "records ns" by (rule cg)
  have sub: "set (weights C) \<subseteq> set (weights A)"
  proof
    fix z assume "z \<in> set (weights C)"
    then obtain i j where e: "(i, j, z) \<in> set C" by auto
    obtain x where x: "(i, j, x) \<in> set (records ns)" and z: "z = least_weight A (ns ! i) (ns ! j)" using e arc_rep by blast
    obtain w' where "(ns ! i, ns ! j, w') \<in> set A" using D.lift_edge[OF x] by (auto simp: erased_edge)
    then have "(ns ! i, ns ! j, z) \<in> set A" unfolding z by (rule minimum_arc(1))
    then show "z \<in> set (weights A)" by force
  qed
  have wA: "mag (weights A) \<le> mag A"
  proof (rule mag_map_le)
    fix x assume x: "x \<in> set A"
    have "mag x \<le> mag A" by (rule mag_list_elem[OF x])
    then show "mag ((snd \<circ> snd) x) \<le> mag A" by (metis comp_apply mag_snd_le)
  qed
  show ?thesis by (rule mag_subset[OF sub wA])
qed

lemma rW_le: "rW \<le> rY"
proof -
  have "rW \<le> max 1 (mag (weights C))" unfolding weight_bound_def
  proof (rule Max.boundedI)
    fix x assume "x \<in> Set.insert 1 (set (map (\<lambda>z. nat (- z)) (weights C)))"
    then show "x \<le> max 1 (mag (weights C))"
    proof
      assume "x = 1" then show ?thesis by simp
    next
      assume "x \<in> set (map (\<lambda>z. nat (- z)) (weights C))"
      then obtain z where z: "z \<in> set (weights C)" "x = nat (- z)" by auto
      have "mag z \<le> mag (weights C)" by (rule mag_list_elem[OF z(1)])
      then have "- int (mag (weights C)) \<le> z" by simp
      then have "x \<le> mag (weights C)" using z(2) by (simp add: nat_le_iff)
      then show ?thesis by simp
    qed
  qed simp_all
  moreover have "max 1 (mag (weights C)) \<le> rY" by simp
  ultimately show ?thesis by (rule le_trans)
qed

lemma ends_mag: "mag (tails C) \<le> rN" "mag (targets C) \<le> rN"
proof -
  have a: "x \<le> rN" if "x \<in> set (tails C)" for x
  proof -
    have "\<exists>i<length (tails C). tails C ! i = x" using that by (simp only: in_set_conv_nth)
    then obtain i where i: "i < length C" "fst (C ! i) = x" by auto
    show ?thesis using compact_ends[OF i(1)] i(2) by simp
  qed
  have b: "x \<le> rN" if "x \<in> set (targets C)" for x
  proof -
    have "\<exists>i<length (targets C). targets C ! i = x" using that by (simp only: in_set_conv_nth)
    then obtain i where i: "i < length C" "fst (snd (C ! i)) = x" by auto
    show ?thesis using compact_ends[OF i(1)] i(2) by simp
  qed
  show "mag (tails C) \<le> rN" unfolding mag_nat_list_le using a by blast
  show "mag (targets C) \<le> rN" unfolding mag_nat_list_le using b by blast
qed

lemma st_mag: "mag (rst out) \<le> length C"
proof -
  have "\<forall>x\<in>set (rst out). x \<le> length C"
  proof
    fix x assume "x \<in> set (rst out)"
    then obtain i where i: "i < length (rst out)" "rst out ! i = x" by (auto simp: in_set_conv_nth)
    have iN: "i \<le> rN" using i(1) S.csr(1)[of out] by simp
    have "rst out ! i \<le> rst out ! rN" using S.csr(2)[of out] iN S.csr(1)[of out] by (simp add: sorted_nth_mono)
    also have "\<dots> = length (rto out)" by (rule S.csr(3))
    also have "\<dots> \<le> length C" by (rule len_to)
    finally show "x \<le> length C" using i(2) by simp
  qed
  then show ?thesis unfolding mag_nat_list_le .
qed

lemma raw_mag: "mag rraw \<le> mag (weights C)"
proof (rule mag_map_le)
  fix i assume i: "i \<in> set (rid True)"
  obtain j where j: "j < length (rid True)" "rid True ! j = i" using i by (auto simp: in_set_conv_nth)
  have jl: "j < length (rto True)" using j(1) S.csr(4)[of True] by simp
  have "rid True ! j < length (tails C)" using S.csr(5)[OF jl] by blast
  then have il: "i < length (weights C)" using j(2) by simp
  show "mag (weights C ! i) \<le> mag (weights C)" by (rule mag_list_elem[OF nth_mem[OF il]])
qed

lemma es_mag: "mag (arcs rN (rst True) (rto True) rraw) \<le> rY"
proof -
  have "mag x \<le> rY" if x: "x \<in> set (arcs rN (rst True) (rto True) rraw)" for x
  proof -
    obtain a b c where e: "x = (a, b, c)" by (cases x)
    obtain i where i: "a < rN" "i \<in> set (out_edges (rst True) a)" "b = rto True ! i" "c = rraw ! i"
      using x unfolding e in_arcs by blast
    have il: "i < length (rto True)" by (rule out_edges_bound[OF S.H.rows i(1,2)])
    have bN: "b < rN" using S.csr(5)[OF il] i(3) by simp
    have il2: "i < length rraw" using il S.csr(4)[of True] by simp
    have "mag c \<le> mag rraw" unfolding i(4) by (rule mag_list_elem[OF nth_mem[OF il2]])
    then have mc: "mag c \<le> rY" using raw_mag by linarith
    have ma: "mag a \<le> rY" using i(1) by simp
    have mb: "mag b \<le> rY" using bN by simp
    show ?thesis unfolding e mag_simps(5) max.bounded_iff using ma mb mc by blast
  qed
  then show ?thesis unfolding mag_list_le by blast
qed

lemma lam_rows: "(\<lambda>out. if out then rst True else rst False) = rst" "(\<lambda>out. if out then rto True else rto False) = rto"
  "(\<lambda>out. if out then rid True else rid False) = rid"
  by (rule ext, simp)+

text \<open>The answer on the compact arcs stores numbers below \<open>2\<^sup>6\<^sup>2 rY\<^sup>4\<close>. The largest are the
  band budgets, of order \<open>volume \<sdot> bandL\<^sup>2\<close>, and the sizes of the band divider, of order
  \<open>bandL\<^sup>3\<close>, with \<open>bandL \<le> 256 (volume + 1)\<close>.\<close>

lemma band_bits_le: "band_bits v \<le> Suc v"
proof -
  have a: "bits (bits v - 1) \<le> bits v - 1" by (rule bits_le)
  have b: "bits v \<le> v" by (rule bits_le)
  have c: "(bits (bits v - 1) - 1) div 8 \<le> bits (bits v - 1) - 1" by (rule div_le_dividend)
  show ?thesis unfolding band_bits_def using a b c by linarith
qed

lemma rcore_answer_mag:
  "tmag (rcore_answer C rN) \<le> 2 ^ 62 * rY ^ 4"
  "mag (tval (rcore_answer C rN)) \<le> 2 ^ 62 * rY ^ 4"
  "tval (rcore_answer C rN) = Distances ds \<Longrightarrow> length ds = rN"
proof -
  let ?es = "arcs rN (rst True) (rto True) rraw"
  let ?c = "tcert rN rH ?es"
  let ?Tl = "snd (snd (tval ?c))"
  define Y where "Y = rY"
  define y4 where "y4 = Y ^ 4"
  let ?M = "4611686018427387904 * Y ^ 4"
  have e62: "(2::nat) ^ 62 = 4611686018427387904" by simp
  have N0: "0 < rN" using ns by simp
  have Y1: "1 \<le> Y" unfolding Y_def by simp
  have Y2: "1 \<le> Y ^ 2" using Y1 by simp
  have Yy: "Y \<le> y4" unfolding y4_def using power_increasing[of 1 4 Y] Y1 by simp
  have y1: "1 \<le> y4" using Y1 Yy by linarith
  have pw: "a \<le> c * Y ^ i \<Longrightarrow> i \<le> 4 \<Longrightarrow> a \<le> c * y4" for a c i unfolding y4_def using pup[OF Y1] by blast
  have nY: "rN \<le> Y" "length C \<le> Y" "mag (weights C) \<le> Y" unfolding Y_def by simp_all
  have nN: "rN \<le> y4" using nY Yy by linarith
  have WY: "rW \<le> Y" unfolding Y_def by (rule rW_le)
  have Wp: "0 < rW" by (rule weight_extent(1))
  have kwN: "bits rN \<le> rN" by (rule bits_le)
  have p4: "2 ^ rH \<le> 4 * rN" by (rule bits_pow_le[OF N0])
  have p2: "2 ^ rkw \<le> 2 * rN" by (rule two_power_bits[OF N0])
  have rrb: "rr \<le> rH" using sqrt_le[of rkw] by simp
  have rrY: "rr \<le> Y" using rrb kwN nY(1) Y1 unfolding Y_def by simp
  have prr0: "2 ^ rr \<le> (2::nat) ^ rH" by (rule power_increasing[OF rrb]) simp
  have prr: "2 ^ rr \<le> 4 * rN" using prr0 p4 by linarith
  have vY: "rvol + 1 \<le> 2 * Y" using vol_le unfolding Y_def by simp
  have vS: "S.volume = rvol" by (rule rvol[symmetric])

  text \<open>The band divider.\<close>
  have Lb: "S.bandL = (2 ^ S.bandb) ^ 8" by (simp add: band_levels_def)
  have b1: "1 \<le> S.bandb" by (simp add: band_bits_def)
  note BC = band_consts[OF b1 Lb]
  have LY: "S.bandL \<le> 512 * Y ^ 1"
  proof -
    have l1: "S.bandL \<le> 256 * Suc (bits S.volume)" by (rule band_levels_le)
    have l2: "bits S.volume \<le> S.volume" by (rule bits_le)
    have l3: "bits S.volume + 1 \<le> 2 * Y" using l2 vY unfolding vS by linarith
    have "256 * Suc (bits S.volume) \<le> 512 * Y"
    proof -
      obtain x where x: "x = bits S.volume" by blast
      have "x + 1 \<le> 2 * Y" using l3 unfolding x .
      then have "256 * Suc x \<le> 512 * Y" by simp
      then show ?thesis unfolding x .
    qed
    then show ?thesis using l1 by simp
  qed
  have L2: "S.bandL * S.bandL \<le> 262144 * Y ^ 2" by (rule pmul[OF LY LY]) simp_all
  have L3: "S.bandL * (S.bandL * S.bandL) \<le> 134217728 * Y ^ 3" by (rule pmul[OF LY L2]) simp_all
  have LL: "S.bandL ^ 2 \<le> 262144 * Y ^ 2" using L2 by (simp add: power2_eq_square)
  have G: "R.bGs \<le> 8192 * Y ^ 1" using BC(1) LY by linarith
  have NN: "Suc R.bNs \<le> 2621441 * Y ^ 2" using BC(2) L2 Y2 by linarith
  have "R.bNs \<le> 2621440 * Y ^ 2" using BC(2) L2 by linarith
  then have NN0: "R.bNs \<le> 2621440 * y4" by (rule pw) simp
  have "band_divider.bS S.bandL S.bandb \<le> 85899345920 * Y ^ 3" using BC(3) L3 by linarith
  then have SS: "band_divider.bS S.bandL S.bandb \<le> 85899345920 * y4" by (rule pw) simp
  have "band_divider.bH S.bandL S.bandb \<le> 204800 * Y ^ 1" using BC(4) LY by linarith
  then have HH: "band_divider.bH S.bandL S.bandb \<le> 204800 * y4" by (rule pw) simp
  have "band_divider.hS S.bandL S.bandb \<le> 6710886400 * Y ^ 2" using BC(5) L2 by linarith
  then have hh: "band_divider.hS S.bandL S.bandb \<le> 6710886400 * y4" by (rule pw) simp

  text \<open>The terms of \<open>Bc\<close>.\<close>
  have f1: "Suc (rr * 2 ^ rr) \<le> 5 * y4"
  proof -
    have a: "rr \<le> 1 * Y ^ 1" "2 ^ rr \<le> 4 * Y ^ 1" using rrY prr nY by simp_all
    have "rr * 2 ^ rr \<le> 4 * Y ^ 2" by (rule pmul[OF a]) simp_all
    then have "rr * 2 ^ rr \<le> 4 * y4" using pw[of _ 4 2] by simp
    then show ?thesis using y1 by linarith
  qed
  have f2: "2 ^ rkw \<le> 2 * y4" using p2 nN by linarith
  have f3: "length (rto True) \<le> y4" "length (rto False) \<le> y4" using len_to[of True] len_to[of False] nY Yy by linarith+
  have f5: "4 * (rvol + 1) * (rvol + 1) \<le> 16 * y4"
  proof -
    have a: "4 * (rvol + 1) \<le> 8 * Y ^ 1" "rvol + 1 \<le> 2 * Y ^ 1" using vY by simp_all
    have "4 * (rvol + 1) * (rvol + 1) \<le> 16 * Y ^ 2" by (rule pmul[OF a]) simp_all
    then show ?thesis using pw[of _ 16 2] by simp
  qed
  have f6: "Suc rN * (4 * R.bGs * Suc R.bNs) \<le> 171798757376 * y4"
  proof -
    have a1: "Suc rN \<le> 2 * Y ^ 1" using nY Y1 by simp
    have a2: "4 * R.bGs \<le> 32768 * Y ^ 1" using G by linarith
    have a3: "4 * R.bGs * Suc R.bNs \<le> 85899378688 * Y ^ 3" by (rule pmul[OF a2 NN]) simp_all
    show ?thesis unfolding y4_def by (rule pmul[OF a1 a3]) simp_all
  qed
  have hBc: "R.Bc \<le> 17592186044416 * y4" unfolding R.Bc_def using f1 f2 f3 f5 f6 NN0 SS HH hh nN y1 by linarith

  text \<open>The band budgets.\<close>
  have hAb: "R.Ab \<le> 144607769285099520 * y4"
  proof -
    have c1: "3 * 2 ^ 25 * S.volume \<le> (3 * 2 ^ 25 * 2) * Y ^ 1" using vS vY by simp
    have c2: "3 * 2 ^ 25 * S.volume * S.bandL ^ 2 \<le> 52776558133248 * Y ^ 3" by (rule pmul[OF c1 LL]) simp_all
    have c3: "3 * 2 ^ 25 * S.volume * S.bandL ^ 2 \<le> 52776558133248 * y4" by (rule pw[OF c2]) simp
    show ?thesis unfolding R.Ab_def using c3 by linarith
  qed
  have hTb: "R.Tb \<le> 2313724308561593100 * y4" unfolding R.Tb_def distrib_left using hAb nN f2 y1 by linarith

  text \<open>The scaling loop and the decoding.\<close>
  have sh: "R.sh \<le> rH" by simp
  have psh0: "2 ^ R.sh \<le> (2::nat) ^ rH" by (rule power_increasing[OF sh]) simp
  have psh: "2 ^ R.sh \<le> 4 * Y ^ 1" using psh0 p4 nY by simp
  have pW: "2 ^ bits rW \<le> 2 * Y ^ 1" using two_power_bits[OF Wp] WY by simp
  have J: "2 ^ R.Sb.J \<le> 8 * Y ^ 2"
  proof -
    show ?thesis unfolding power_add R.shE by (rule pmul[OF pW psh]) simp_all
  qed
  have J4: "2 ^ R.Sb.J \<le> 8 * y4" by (rule pw[OF J]) simp
  have wsh: "mag (weights C) * 2 ^ R.sh \<le> 4 * y4"
  proof -
    have a: "mag (weights C) \<le> 1 * Y ^ 1" using nY by simp
    have b: "mag (weights C) * 2 ^ R.sh \<le> 4 * Y ^ 2" by (rule pmul[OF a psh]) simp_all
    show ?thesis by (rule pw[OF b]) simp
  qed
  have QJ: "2 * rN * 2 ^ R.Sb.J \<le> 16 * y4"
  proof -
    have a: "2 * rN \<le> 2 * Y ^ 1" using nY by simp
    have b: "2 * rN * 2 ^ R.Sb.J \<le> 16 * Y ^ 3" by (rule pmul[OF a J]) simp_all
    show ?thesis by (rule pw[OF b]) simp
  qed
  have hBsc: "R.Bsc \<le> 2331316494607000000 * y4" unfolding R.Bsc_def using hBc hTb J4 nN wsh QJ y1 by linarith
  have Sd: "rN * (R.Sd + 2) \<le> 6 * y4"
  proof -
    have r: "mag rraw \<le> 1 * Y ^ 1" using raw_mag nY by simp
    have a: "2 ^ R.sh * mag rraw \<le> 4 * Y ^ 2" by (rule pmul[OF psh r]) simp_all
    have b: "R.Sd + 2 \<le> 6 * Y ^ 2" using a Y2 unfolding R.Sd_def by linarith
    have c: "rN \<le> 1 * Y ^ 1" using nY by simp
    have d: "rN * (R.Sd + 2) \<le> 6 * Y ^ 3" by (rule pmul[OF c b]) simp_all
    show ?thesis by (rule pw[OF d]) simp
  qed
  have stm: "mag (rst True) \<le> y4" using st_mag[of True] nY Yy by linarith
  have hBd: "R.Bd \<le> 100 * y4" unfolding R.Bd_def R.QJ_def using Sd QJ nN stm y1 by linarith
  have MT: "2 ^ rH \<le> 4 * y4" using p4 nN by linarith
  have hcore: "R.Bcore (2 ^ rH) \<le> ?M" unfolding R.Bcore_def R.QJ_def y4_def[symmetric] using hBsc hBd QJ MT nN y1 by linarith

  text \<open>The certificate and the band call.\<close>
  note Cc = tcert[OF cert_ends N0, of rH]
  have TM: "tmag ?c \<le> 2 ^ rH \<and> mag (tval ?c) \<le> 2 ^ rH" by (rule tcert_mag)
  have TlB: "\<forall>v<rN. \<bar>?Tl ! v\<bar> \<le> int (2 ^ rH)"
  proof (intro allI impI)
    fix v assume v: "v < rN"
    have m: "mag ?Tl \<le> 2 ^ rH" by (rule mag_snd_le[OF mag_snd_le[OF conjunct2[OF TM]]])
    have l: "v < length ?Tl" using Cc(2) v by simp
    have "mag (?Tl ! v) \<le> 2 ^ rH" by (rule mag_nth_le[OF m l])
    then have "- int (2 ^ rH) \<le> ?Tl ! v \<and> ?Tl ! v \<le> int (2 ^ rH)" by (simp only: mag_int_le)
    then show "\<bar>?Tl ! v\<bar> \<le> int (2 ^ rH)" unfolding abs_le_iff by linarith
  qed
  note RM = R.rcore_mag[OF TlB hcore]

  text \<open>The steps before the band call.\<close>
  have YM: "4 * Y \<le> ?M" using Yy unfolding y4_def by linarith
  have k: "\<And>i. i < length (tails C) \<Longrightarrow> tails C ! i < rN" "\<And>i. i < length (targets C) \<Longrightarrow> targets C ! i < rN"
    using compact_ends by simp_all
  have em: "mag (tails C) \<le> Y" "mag (targets C) \<le> Y" using ends_mag nY by linarith+
  note R1 = trows_mag[where keys = "tails C" and N = rN and other = "targets C" and B = Y, OF k(1) _ em(2)]
  note R2 = trows_mag[where keys = "targets C" and N = rN and other = "tails C" and B = Y, OF k(2) _ em(1)]
  have F1: "mag (tails C) \<le> ?M" "mag (targets C) \<le> ?M" "mag (weights C) \<le> ?M" using em nY YM by linarith+
  have F4: "tmag (trows rN (tails C) (targets C)) \<le> ?M" "tmag (trows rN (targets C) (tails C)) \<le> ?M"
    using R1 R2 nY YM by simp_all
  have F6: "mag rraw \<le> ?M" using raw_mag nY YM by linarith
  have F7: "tmag (tbits rN) \<le> ?M" using tbits_mag[of rN] nY YM by linarith
  have F8: "mag rH \<le> ?M"
  proof -
    have "rH \<le> 4 * Y" using kwN nY Y1 by simp
    then show ?thesis using YM by simp
  qed
  have F9: "mag ?es \<le> ?M" using es_mag[folded Y_def] YM by linarith
  have F10: "tmag ?c \<le> ?M" using TM p4 nY YM by linarith
  have F11: "mag rW \<le> ?M" using WY YM by simp
  have F12: "tmag (tsqrt rkw) \<le> ?M" using tsqrt_mag[of rkw] kwN nY YM by linarith
  have F13: "mag rr \<le> ?M" using rrY YM by simp
  have F14: "tmag (tpow2 rkw) \<le> ?M" using tpow2_mag[of rkw] p2 nY YM by linarith
  have F15: "tmag (tlev rr (2 ^ rkw)) \<le> ?M" using tlev_mag[of rr "2 ^ rkw"] p2 nY YM by linarith
  have Fv: "mag rvol \<le> ?M" using vY YM by simp
  have F17: "tmag (tbt (Suc rvol)) \<le> ?M" using tbt_mag[of "Suc rvol"] vY YM by linarith
  have F18: "tmag (R.rcore ?Tl) \<le> ?M" using RM by blast
  have F19: "tmag (tbits rW) \<le> ?M" using tbits_mag[of rW] WY YM by linarith
  have sbH: "Suc (bits rN) - S.H.G.saved \<le> Suc (bits rN)" by (rule diff_le_self)
  have F20: "mag (Suc (bits rN) - S.H.G.saved) \<le> ?M" using sbH kwN nY Y1 YM by simp
  have bWY: "bits rW \<le> Y" using bits_le[of rW] WY by linarith
  have F21: "mag (bits rW + (Suc (bits rN) - S.H.G.saved)) \<le> ?M" using bWY sbH kwN nY Y1 YM by simp
  have F16: "mag (word_rows.masses rN rst, rvol) \<le> ?M"
  proof -
    have "\<forall>x\<in>set (word_rows.masses rN rst). mag x \<le> ?M"
    proof
      fix x assume "x \<in> set (word_rows.masses rN rst)"
      then have "x \<le> rvol" by (rule member_le_sum_list)
      then show "mag x \<le> ?M" using vY YM by simp
    qed
    then have "mag (word_rows.masses rN rst) \<le> ?M" by (simp only: mag_list_le)
    then show ?thesis using Fv by simp
  qed
  have F22: "mag (bits rvol) \<le> ?M" using bits_le[of rvol] vY YM by simp
  have pv: "pdec (bits rvol) \<le> rvol" by (rule pdec_le)
  have F23: "mag (bits (pdec (bits rvol))) \<le> ?M" using bits_le[of "pdec (bits rvol)"] pv vY YM by simp
  have F24: "mag (band_bits rvol) \<le> ?M" using band_bits_le[of rvol] vY YM by simp
  have F25: "mag (band_levels rvol) \<le> ?M"
  proof -
    have "band_levels rvol = S.bandL" unfolding vS ..
    then have "band_levels rvol \<le> 512 * Y" using LY by simp
    then show ?thesis using Yy YM unfolding y4_def by simp
  qed
  note cs = Cc(1) cert_saved
  have tm: "tmag (rcore_answer C rN) \<le> ?M"
    unfolding rcore_answer_def
    apply (simp only: tmag_simps tick_simps max.bounded_iff rows_val fst_conv snd_conv tbits_val tsqrt(1) tpow2_val tbt_val
        tlev_val lam_rows cs bt_look band_bits_bsz[symmetric] band_levels_pow[symmetric])
    apply (insert F1 F4 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 F17 F18 F19 F20 F21 F22 F23 F24 F25)
    by (intro conjI; assumption)
  have tv: "tval (rcore_answer C rN) = tval (R.rcore ?Tl)"
    unfolding rcore_answer_def by (simp only: tick_simps rows_val fst_conv snd_conv tbits_val tsqrt(1) tpow2_val tbt_val
        tlev_val lam_rows cs bt_look band_bits_bsz[symmetric] band_levels_pow[symmetric])
  show "tmag (rcore_answer C rN) \<le> 2 ^ 62 * rY ^ 4" unfolding e62 Y_def[symmetric] by (rule tm)
  show "mag (tval (rcore_answer C rN)) \<le> 2 ^ 62 * rY ^ 4" unfolding e62 tv Y_def[symmetric] using RM by blast
  show "tval (rcore_answer C rN) = Distances ds \<Longrightarrow> length ds = rN" unfolding tv by (rule R.rcore_len)
qed

end

subsection \<open>The public solver\<close>

lemma length_fold_update: "length (fold (\<lambda>i c. c[f i := g i]) xs c) = length c"
  by (induction xs arbitrary: c) simp_all

text \<open>The word size: with \<open>U = mag A\<close>, every value \<open>rpublic\<close> writes is below
  \<open>2\<^sup>6\<^sup>2 (n + |A| + U + 2)\<^sup>4\<close>.\<close>

theorem rpublic_mag: "tmag (rpublic n A s) \<le> 2 ^ 62 * (n + length A + mag A + 2) ^ 4"
proof (cases "word_input n A s")
  case False
  then show ?thesis by (simp add: rpublic_def)
next
  case valid: True
  let ?X = "n + length A + mag A + 2"
  let ?M = "2 ^ 62 * ?X ^ 4"
  have ends: "\<And>x. x \<in> set A \<Longrightarrow> fst x < n \<and> fst (snd x) < n" using valid by (auto simp: word_input_def list_all_iff)
  have kf: "\<And>x. x \<in> set A \<Longrightarrow> fst x < n" using ends by blast
  interpret G: input_graph n "erase_weights A" s
    by unfold_locales (use valid in \<open>auto simp: wf_graph_def word_input_def erased_edge list_all_iff in_int64_def int64_min_def int64_max_def\<close>)
  let ?adj = "bucket fst (\<lambda>(_, v, _). v) n A" and ?adjw = "bucket fst (\<lambda>(_, v, z). (v, z)) n A"
  have adj: "length ?adj = n" "\<And>u. u < n \<Longrightarrow> ?adj ! u = G.heads u"
    by (simp_all add: bucket_length bucket_nth[OF kf] dfs_data.heads_def erase_weights_def filter_map comp_def case_prod_unfold)
  obtain seen ord mk where D: "G.dfs = Some ([], seen, ord)" "G.dfs_inv ([], seen, ord)"
    "tval (tdfs ?adj n s) = (([], seen, ord), mk)" "length mk = n" "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set seen"
    by (rule G.tdfs_spec[OF adj]) blast+
  note g = G.dfs_reachable[OF D(2)]
  interpret C: unbounded_compaction n A s "rev seen"
    by (rule unbounded_compaction.intro[OF G.input_graph_axioms], rule unbounded_compaction_axioms.intro)
       (use g in \<open>simp_all add: rev_nth last_conv_nth\<close>)
  let ?ns = "rev seen"
  have rng: "\<And>v. v \<in> set ?ns \<Longrightarrow> v < n" using D(2) by (auto simp: G.dfs_inv_def)
  have nsn: "length ?ns \<le> n"
  proof -
    have "length ?ns = card (set ?ns)" using distinct_card[OF C.ns(1)] by simp
    also have "\<dots> \<le> card {..<n}" by (rule card_mono) (use rng in auto)
    finally show ?thesis by simp
  qed
  let ?cid = "fold (\<lambda>i c. c[?ns ! i := i]) [0..<length ?ns] (replicate n 0)"
  have cid: "\<And>j. j < length ?ns \<Longrightarrow> ?cid ! (?ns ! j) = j" by (rule cid_nth[OF C.ns(1) rng])
  have adjw: "\<And>u. u < n \<Longrightarrow> ?adjw ! u = map (\<lambda>(_, v, z). (v, z)) (filter (\<lambda>x. fst x = u) A)" by (rule bucket_nth[OF kf])
  have cf: "fst (compact_fold n ?ns ?cid ?adjw) = C.C" by (rule C.weighted_records_ram[OF adjw cid rng])
  have mk: "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ?ns" using D(5) by simp
  have heads: "fst p < n" if i: "i < length ?ns" and p: "p \<in> set (?adjw ! (?ns ! i))" for i p
  proof -
    have "?ns ! i < n" using rng nth_mem[OF i] by blast
    then obtain x where x: "x \<in> set A" "p = (fst (snd x), snd (snd x))" using p adjw by (auto split: prod.splits)
    then show "fst p < n" using ends by simp
  qed
  have lenC: "length C.C = sum_list (map (\<lambda>i. length (dd (map fst (?adjw ! (?ns ! i))))) [0..<length ?ns])"
  proof -
    have "length C.C = length (fst (compact_fold n ?ns ?cid ?adjw))" by (simp only: cf)
    also have "\<dots> = sum_list (map (\<lambda>i. length (dd (map fst (?adjw ! (?ns ! i))))) [0..<length ?ns])"
      by (simp only: compact_fold[where cid = ?cid, OF heads] length_concat map_map comp_def length_map)
    finally show ?thesis .
  qed
  have sumA: "sum_list (map (\<lambda>i. length (?adjw ! (?ns ! i))) [0..<length ?ns]) \<le> length A"
  proof -
    have "map (\<lambda>i. length (?adjw ! (?ns ! i))) [0..<length ?ns] = map (\<lambda>u. length (?adjw ! u)) ?ns" by (rule map_nth_comp)
    also have "\<dots> = map (\<lambda>u. length (filter (\<lambda>x. fst x = u) A)) ?ns" by (rule map_cong[OF refl]) (simp only: adjw[OF rng] length_map)
    finally show ?thesis using bucket_count_distinct[OF C.ns(1), where kf = fst and xs = A] by simp
  qed
  have lC1: "length C.C \<le> length A"
  proof -
    have "length C.C \<le> sum_list (map (\<lambda>i. length (?adjw ! (?ns ! i))) [0..<length ?ns])"
      unfolding lenC by (rule sum_list_mono, simp only: dd_def length_rev, rule order_trans[OF length_remdups_leq], simp)
    then show ?thesis using sumA by linarith
  qed

  text \<open>The bound \<open>?X\<close> covers every value of the front end.\<close>
  have X1: "1 \<le> ?X" by simp
  have XM: "?X \<le> ?M"
  proof -
    have "?X ^ 1 \<le> ?X ^ 4" by (rule power_increasing) (use X1 in simp_all)
    then show ?thesis by simp
  qed
  have nX: "n \<le> ?X" "length A \<le> ?X" "mag A \<le> ?X" by simp_all
  have f1: "\<forall>x\<in>set A. mag ((\<lambda>(_, v, _). v) x) \<le> ?X"
  proof
    fix x assume x: "x \<in> set A"
    have "fst (snd x) < n" using ends[OF x] by blast
    then show "mag ((\<lambda>(_, v, _). v) x) \<le> ?X" by (simp add: case_prod_unfold)
  qed
  have f2: "\<forall>x\<in>set A. mag ((\<lambda>(_, v, z). (v, z)) x) \<le> ?X"
  proof
    fix x assume x: "x \<in> set A"
    obtain u v z where e: "x = (u, v, z)" by (cases x) auto
    have "mag (u, v, z) \<le> mag A" using mag_list_elem[OF x] unfolding e .
    then have "mag (v, z) \<le> mag A" by simp
    then show "mag ((\<lambda>(_, v, z). (v, z)) x) \<le> ?X" unfolding e by simp
  qed
  note B1 = tbucket_mag[OF f1 nX(3), of fst n]
  note B2 = tbucket_mag[OF f2 nX(3), of fst n]
  note DF = G.tdfs_mag[OF adj nX(1)]
  have ms: "mag seen \<le> n" using DF(2) D(3) by simp
  note CI = tcid_mag[of ?ns ?X n]
  have CI': "tmag (tcid n ?ns) \<le> ?X" "mag ?cid \<le> ?X" using CI nsn nX(1) by (simp_all add: tcid(1))
  have lcid: "length ?cid = n" by (simp add: length_fold_update)
  have TP: "tmag (tcompact n ?ns ?cid ?adjw) \<le> ?X"
  proof (rule tcompact_mag)
    show "length ?ns + 1 \<le> ?X" using nsn by simp
    show "mag ?adjw \<le> ?X" using B2 by (simp add: tbucket(1))
    show "\<forall>i<length ?ns. ?ns ! i < length ?adjw"
    proof (intro allI impI)
      fix i assume i: "i < length ?ns"
      have "?ns ! i < n" by (rule rng[OF nth_mem[OF i]])
      then show "?ns ! i < length ?adjw" by (simp only: bucket_length)
    qed
    show "mag ?cid \<le> ?X" by (rule CI'(2))
    show "\<forall>i<length ?ns. \<forall>p\<in>set (?adjw ! (?ns ! i)). fst p < length ?cid" using heads lcid by simp
    show "sum_list (map (\<lambda>i. length (?adjw ! (?ns ! i))) [0..<length ?ns]) \<le> ?X" using sumA by simp
  qed

  text \<open>The answer on the compact arcs and the renaming back.\<close>
  let ?r = "tval (rcore_answer C.C (length ?ns))"
  have YX: "C.rY \<le> ?X" using nsn lC1 C.weights_mag by simp
  have Y4: "C.rY ^ 4 \<le> ?X ^ 4" by (rule power_mono[OF YX]) simp
  have m4: "2 ^ 62 * C.rY ^ 4 \<le> ?M" by (rule mult_le_mono2[OF Y4])
  have RA: "tmag (rcore_answer C.C (length ?ns)) \<le> ?M" "mag ?r \<le> ?M"
    by (rule le_trans[OF C.rcore_answer_mag(1) m4], rule le_trans[OF C.rcore_answer_mag(2) m4])
  have rs: "mag (rrestore n mk ?cid ?r) \<le> mag ?r"
  proof (rule mag_rrestore)
    fix ds v assume r: "?r = Distances ds" and v: "v < n" and m: "mk ! v"
    have l: "length ds = length ?ns" by (rule C.rcore_answer_mag(3)[OF r])
    have "v \<in> set ?ns" using mk[OF v] m by blast
    then have "\<exists>j<length ?ns. ?ns ! j = v" by (simp only: in_set_conv_nth)
    then obtain j where j: "j < length ?ns" "?ns ! j = v" by blast
    show "?cid ! v < length ds" using cid[OF j(1)] j l by simp
  qed
  have G1: "mag (word_input n A s) \<le> ?M" by simp
  have G2: "tmag (tbucket fst (\<lambda>(_, v, _). v) n A) \<le> ?M" "tmag (tbucket fst (\<lambda>(_, v, z). (v, z)) n A) \<le> ?M"
    using B1 B2 XM by linarith+
  have G3: "tmag (tdfs ?adj n s) \<le> ?M" using DF(1) XM by linarith
  have G4: "mag ?ns \<le> ?M" using ms nX(1) XM by simp
  have G5: "tmag (tcid n ?ns) \<le> ?M" using CI'(1) XM by linarith
  have G6: "tmag (tcompact n ?ns ?cid ?adjw) \<le> ?M" using TP XM by linarith
  have G7: "mag (Some (rrestore n mk ?cid ?r)) \<le> ?M" using rs RA(2) by simp
  show ?thesis
    unfolding rpublic_def
    apply (simp only: tmag_simps tick_simps if_P[OF valid] max.bounded_iff tbucket(1) D(3) tcid(1) tcompact(1) fst_conv snd_conv cf)
    apply (insert G1 G2 G3 G4 G5 G6 RA(1) G7)
    by (intro conjI; assumption)
qed

text \<open>The RAM program meets the public contract of \<open>band_public\<close> within \<open>public_bound\<close> steps,
  and every value it writes has \<open>O(log (n + |A| + U))\<close> bits.\<close>

corollary rpublic_word_ram:
  "(\<exists>r. tval (rpublic n A s) = Some r) \<longleftrightarrow> word_input n A s"
  "tval (rpublic n A s) = Some r \<Longrightarrow> word_result n A s r"
  "word_input n A s \<Longrightarrow> real (ttime (rpublic n A s)) \<le> public_bound n (length A) (weight_bound A)"
  "tmag (rpublic n A s) \<le> 2 ^ 62 * (n + length A + mag A + 2) ^ 4"
  using rpublic_correct[of n A s] rpublic_mag[of n A s] by blast+

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms rpublic_word_ram rpublic_mag}) then ()
  else error "The word-size theorems depend on an oracle"
\<close>

end
