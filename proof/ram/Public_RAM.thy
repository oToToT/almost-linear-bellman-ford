section \<open>The public band solver on the RAM\<close>
theory Public_RAM
  imports Core_RAM Front_RAM "Mikan_Band.Band_Public"
begin

text \<open>
  \<open>rpublic\<close> runs \<open>band_public\<close> on the unit-cost RAM: the front end of \<open>Front_RAM\<close>, the rows
  and the certificate, the tables of the band searches (bit lengths up to the volume, radix
  levels up to \<open>2^w\<close>), the scaling loop with one Dijkstra pass (\<open>Core_RAM\<close>) and the renaming
  back. \<open>rpublic_spec\<close> shows it returns \<open>band_public n A s\<close> and bounds its steps.
\<close>

lemma bits_mono: "x \<le> y \<Longrightarrow> bits x \<le> bits y"
proof (cases "x = 0")
  case False
  assume xy: "x \<le> y"
  have "(2::nat) ^ (bits x - 1) \<le> x" by (rule two_power_bits_le) (use False in simp)
  also have "x \<le> y" by (rule xy)
  also have "y < 2 ^ bits y" by (rule less_two_power_bits)
  finally have "bits x - 1 < bits y" using power_less_imp_less_exp[of 2] by simp
  then show ?thesis using False by (simp add: bits_pos)
qed simp

lemma length_arcs:
  assumes s: "sorted st" "length st = Suc N"
  shows "length (arcs N st to w) = st ! N - st ! 0"
proof -
  have "k \<le> N \<Longrightarrow> sum_list (map (\<lambda>u. length (out_edges st u)) [0..<k]) = st ! k - st ! 0" for k
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have m: "st ! 0 \<le> st ! k" "st ! k \<le> st ! Suc k" using s Suc.prems by (simp_all add: sorted_nth_mono)
    show ?case using Suc m by (simp add: out_edges_def)
  qed
  then show ?thesis by (simp add: arcs_def length_concat comp_def)
qed

context unbounded_compaction
begin

interpretation D: compact_graph n "erase_weights A" source ns "records ns" by (rule records_rep[OF ns reached])

lemma compact_ends: "i < length C \<Longrightarrow> fst (C ! i) < length ns \<and> fst (snd (C ! i)) < length ns"
proof -
  assume i: "i < length C"
  obtain u v z where pair: "C ! i = (u, v, z)" by (cases "C ! i")
  have mem: "(u, v, z) \<in> set C" using nth_mem[OF i] by (simp only: pair)
  obtain x where arc: "(u, v, x) \<in> set (records ns)" using mem[unfolded arc_rep] by blast
  show ?thesis using D.lift_edge[OF arc] by (simp only: pair fst_conv snd_conv; blast)
qed

lemma band_rows_staged:
  "staged_sssp (length ns) (row_offsets (length ns) C) (row_heads (length ns) C) (row_ids (length ns) C) (tails C) (targets C)
     (weight_bound C) (map ((!) (weights C)) (row_ids (length ns) C True)) edgeweight"
proof -
  let ?n="length ns" and ?f="tails C" and ?t="targets C" and ?w="weights C"
  let ?st="row_offsets ?n C" and ?to="row_heads ?n C" and ?eid="row_ids ?n C"
  let ?raw="map ((!) ?w) (?eid True)" and ?B="weight_bound C"
  have nz: "0<?n" using ns by simp
  have facts: "fst(C!i)<?n \<and> fst(snd(C!i))<?n" if i: "i<length C" for i by (rule compact_ends[OF i])
  interpret F: adjacency ?n ?f ?t by unfold_locales (use facts in auto)
  interpret B: adjacency ?n ?t ?f by unfold_locales (use facts in auto)
  have forward: "?st True=F.st" "?to True=F.dest" "?eid True=F.ids" and
    backward: "?st False=B.st" "?to False=B.dest" "?eid False=B.ids"
    by (simp_all add: row_offsets_def row_heads_def row_ids_def)
  interpret G: word_rows ?n ?st ?to ?eid ?f ?t
  proof
    show "0<?n" by fact
    show "length ?t=length ?f" by simp
    show "length(?st out)=Suc ?n" "sorted(?st out)" "?st out!?n=length(?to out)" "length(?eid out)=length(?to out)"
      for out by (cases out; simp_all only: forward backward F.layout B.layout)+
    show "?to out!i<?n \<and> ?eid out!i<length ?f" if "i<length(?to out)" for out i
      using that F.heads[of i] B.heads[of i] by (cases out; simp_all add: forward backward)
    show "(?f!(?eid out!i),?t!(?eid out!i))=(if out then (u,?to out!i) else (?to out!i,u))"
      if u: "u<?n" and i: "i\<in>set(out_edges(?st out) u)" for out u i
      using i F.member[OF u, of i] B.member[OF u, of i] by (cases out; simp_all only: forward backward if_True if_False; blast)
    show "(let u=if out then ?f!i else ?t!i in u<?n \<and> (\<exists>e\<in>set(out_edges(?st out) u). ?eid out!e=i))"
      if i: "i<length ?f" for out i
      using F.covers[OF i] B.covers[of i] facts[of i] i by (cases out; simp_all add: forward backward Let_def)
  qed
  have heads: "\<forall>e<length F.dest. F.dest!e<?n" by (intro allI impI, drule F.heads, erule conjunct1)
  have count: "length ?raw=length F.dest" by (simp add: forward)
  have rows: "csr ?n (?st True) (?to True) ?raw"
    unfolding csr_def forward by (intro conjI; (rule F.layout | rule count[unfolded forward] | rule heads))
  let ?es="arcs ?n (?st True) (?to True) ?raw"
  have costs: "set ?es=set C"
  proof (intro set_eqI)
    fix a :: arc obtain u v z where a: "a=(u,v,z)" by (cases a)
    show "(a\<in>set ?es)=(a\<in>set C)"
    proof
      assume "a\<in>set ?es"
      then obtain i where i: "u<?n" "i\<in>set(out_edges(?st True) u)" "v=?to True!i" "z=?raw!i"
        by (simp only: a in_arcs; blast)
      have b: "i<length(?to True)" by (rule out_edges_bound[OF rows i(1,2)])
      have ix: "?eid True!i<length C" using F.heads[of i] b by (simp add: forward)
      have xy: "?f!(?eid True!i)=u" "?t!(?eid True!i)=v" using G.row[OF i(1,2)] by (simp_all add: i)
      have w: "z=?w!(?eid True!i)" using i(4) b by (simp add: forward)
      obtain x y t where e: "C!(?eid True!i)=(x,y,t)" by (cases "C!(?eid True!i)")
      have "a=C!(?eid True!i)" using xy w by (simp add: a e ix)
      then show "a\<in>set C" using nth_mem[OF ix] by simp
    next
      assume "a\<in>set C" then obtain i where i: "i<length C" "C!i=a" by (auto simp: in_set_conv_nth)
      have uv: "?f!i=u" "?t!i=v" "?w!i=z" using i by (simp_all add: a)
      have u: "u<?n" using i facts[OF i(1)] by (simp add: a)
      obtain e where e: "e\<in>set(out_edges(?st True) u)" "?eid True!e=i" using F.covers[of i] i(1) uv(1) by (simp only: forward length_map; blast)
      have b: "e<length(?to True)" by (rule out_edges_bound[OF rows u e(1)])
      show "a\<in>set ?es" unfolding a in_arcs
        using u e uv b G.row[OF u e(1)] by (intro exI[of _ e]; simp add: forward)
    qed
  qed
  have walks: "\<And>u p v. SSSP_Spec.walk ?es u p v=SSSP_Spec.walk C u p v" by (rule same_arc_walk[OF costs])
  show ?thesis
  proof (rule staged_sssp.intro[OF G.word_rows_axioms], rule residue_csr.intro, rule compact_integer_graph.intro)
    show "0<?n" by fact
    show "0<?B" by (rule weight_extent)
    show "u<?n \<and> v<?n \<and> z=edgeweight u v \<and> -int ?B\<le>z" if a: "(u,v,z)\<in>set ?es" for u v z
    proof -
      obtain x where x: "(u,v,x)\<in>set(records ns)" "z=edgeweight u v" using a[unfolded costs] arc_rep by blast
      show ?thesis using D.lift_edge[OF x(1)] weight_extent(2)[OF a[unfolded costs]] x(2) by blast
    qed
    show "reachable ?es 0 i" if "i<?n" for i using compact_live[OF that] by (simp only: reachable_def walks)
    show "residue_csr_axioms ?n (?st True) (?to True) ?raw" by (rule residue_csr_axioms.intro, rule rows)
  qed
qed


end

subsection \<open>The answer on the compact arcs\<close>

text \<open>The scan starts from the array that marks the source only: an allocation and one write.\<close>

definition tcert :: "nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> (nat \<times> bool list \<times> int list) tick" where
  tcert_flat: "tcert N H es = do {
     sn0 \<leftarrow> step (N + 1) (replicate N False);
     sn \<leftarrow> step 1 (sn0[0 := True]);
     ta \<leftarrow> step (N + 1) (replicate N 0);
     tscan H es H sn ta }"

lemma tcert_def: "tcert N H es = do {
     sn \<leftarrow> step (N + 2) ((replicate N False)[0 := True]);
     ta \<leftarrow> step (N + 1) (replicate N 0);
     tscan H es H sn ta }"
  unfolding tcert_flat by (rule tick_eqI) simp_all

lemma tcert:
  assumes es: "\<forall>(u, v, z)\<in>set es. u < N \<and> v < N" and N: "0 < N"
  shows "fst (tval (tcert N H es)) = fst (row_certificate H H es)" "length (snd (snd (tval (tcert N H es)))) = N"
    "\<forall>x<N. snd (snd (tval (tcert N H es))) ! x = snd (row_certificate H H es) x"
    "ttime (tcert N H es) \<le> 2 * N + 3 * H + 11 * length es + 4"
proof -
  have s: "\<forall>x<N. (replicate N False)[0 := True] ! x = (x = 0)" using N by (simp add: nth_list_update)
  have t: "\<forall>x<N. replicate N (0::int) ! x = (\<lambda>_. 0) x" by simp
  note S = tscan_spec[OF es _ _ s t, of H H, simplified]
  show "fst (tval (tcert N H es)) = fst (row_certificate H H es)" "length (snd (snd (tval (tcert N H es)))) = N"
    "\<forall>x<N. snd (snd (tval (tcert N H es))) ! x = snd (row_certificate H H es) x"
    using S by (simp_all add: tcert_def row_certificate_def)
  show "ttime (tcert N H es) \<le> 2 * N + 3 * H + 11 * length es + 4" using S by (simp add: tcert_def)
qed

subsection \<open>Small loops: bit lengths, square roots, powers of two and the two tables\<close>

lemma bits_le: "bits x \<le> x"
proof (induction x rule: less_induct)
  case (less x)
  show ?case
  proof (cases "x = 0")
    case False
    have "bits (x div 2) \<le> x div 2" using less.IH[of "x div 2"] False by simp
    then show ?thesis using False by (simp add: bits_pos)
  qed simp
qed

lemma two_power_bits: "0 < x \<Longrightarrow> 2 ^ bits x \<le> 2 * x"
proof -
  assume x: "0 < x"
  obtain k where k: "bits x = Suc k" using bits_pos[OF x] by blast
  show ?thesis using two_power_bits_le[OF x] by (simp add: k)
qed

text \<open>\<open>tbits\<close> halves in a step of its own and recurses on the half.\<close>

declare tbind_cong [fundef_cong]

fun tbits :: "nat \<Rightarrow> nat tick" where
  "tbits 0 = step 1 0"
| "tbits (Suc x) = do { h \<leftarrow> step 1 (Suc x div 2); b \<leftarrow> tbits h; tret (Suc b) }"

declare tbind_cong [fundef_cong del]

lemma tbits_val: "tval (tbits x) = bits x"
proof (induction x rule: tbits.induct)
  case (2 x)
  have "tval (tbits (Suc x div 2)) = bits (Suc x div 2)" by (rule 2) simp
  then show ?case using bits_pos[of "Suc x"] by simp
qed simp

lemma tbits_time: "ttime (tbits x) = bits x + 1"
proof (induction x rule: tbits.induct)
  case (2 x)
  have "ttime (tbits (Suc x div 2)) = bits (Suc x div 2) + 1" by (rule 2) simp
  then show ?case using bits_pos[of "Suc x"] by simp
qed simp

text \<open>\<open>tsqrt y\<close> counts the \<open>t \<le> y\<close> with \<open>t\<^sup>2 \<le> y\<close>, counting \<open>t\<close> up from 1; it is the fold
  \<open>tsqrt_def\<close> over \<open>[1..<Suc y]\<close>.\<close>

function tsq :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat tick" where
  "tsq y t c = (if t \<le> y then do { c' \<leftarrow> step 3 (if t * t \<le> y then Suc c else c); tsq y (Suc t) c' }
     else step 1 c)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(y, t, c). Suc y - t)") auto

declare tsq.simps [simp del]

lemma tsq_fold: "tsq y t c = tfold (\<lambda>t c. step 3 (if t * t \<le> y then Suc c else c)) [t..<Suc y] c"
proof (induction "Suc y - t" arbitrary: t c)
  case 0
  then have "\<not> t \<le> y" by simp
  then show ?case by (subst tsq.simps) simp
next
  case (Suc k)
  then have t: "t \<le> y" and k: "Suc y - Suc t = k" by simp_all
  have u: "[t..<Suc y] = t # [Suc t..<Suc y]" using t by (simp only: upt_conv_Cons less_Suc_eq_le)
  have IH: "tsq y (Suc t) = tfold (\<lambda>t c. step 3 (if t * t \<le> y then Suc c else c)) [Suc t..<Suc y]"
    by (rule ext) (rule Suc.hyps(1)[OF k[symmetric]])
  show ?case using t by (subst tsq.simps) (simp only: u IH if_True tfold.simps)
qed

definition tsqrt :: "nat \<Rightarrow> nat tick" where
  tsqrt_flat: "tsqrt y = tsq y 1 0"

lemma tsqrt_def: "tsqrt y = tfold (\<lambda>t c. step 3 (if t * t \<le> y then Suc c else c)) [1..<Suc y] 0"
  unfolding tsqrt_flat by (rule tsq_fold)

lemma fold_count: "fold (\<lambda>t c. if P t then Suc c else c) xs c0 = c0 + length (filter P xs)"
  by (induction xs arbitrary: c0) simp_all

lemma count_upto: "q \<le> y \<Longrightarrow> length (filter (\<lambda>t. t \<le> q) [1..<Suc y]) = q"
proof (induction y)
  case 0 then show ?case by simp
next
  case (Suc y)
  show ?case
  proof (cases "q \<le> y")
    case True then show ?thesis using Suc by simp
  next
    case False
    then have q: "q = Suc y" using Suc.prems by simp
    have "filter (\<lambda>t. t \<le> q) [1..<Suc (Suc y)] = [1..<Suc (Suc y)]" by (rule filter_True) (auto simp: q)
    then show ?thesis using q by simp
  qed
qed

lemma tsqrt: "tval (tsqrt y) = Discrete.sqrt y" "ttime (tsqrt y) \<le> 3 * y + 1"
proof -
  have "tval (tsqrt y) = fold (\<lambda>t c. if t * t \<le> y then Suc c else c) [1..<Suc y] 0"
    unfolding tsqrt_def by (simp add: tfold_val[of _ "\<lambda>t c. if t * t \<le> y then Suc c else c"])
  also have "\<dots> = length (filter (\<lambda>t. t * t \<le> y) [1..<Suc y])" by (simp add: fold_count)
  also have "filter (\<lambda>t. t * t \<le> y) [1..<Suc y] = filter (\<lambda>t. t \<le> Discrete.sqrt y) [1..<Suc y]"
    by (rule filter_cong) (simp_all add: le_sqrt_iff power2_eq_square)
  also have "length \<dots> = Discrete.sqrt y" by (rule count_upto[OF sqrt_le])
  finally show "tval (tsqrt y) = Discrete.sqrt y" .
  have "ttime (tsqrt y) \<le> 3 * length [1..<Suc y] + 1" unfolding tsqrt_def by (rule tfold_time) simp
  then show "ttime (tsqrt y) \<le> 3 * y + 1" by (simp only: length_upt diff_Suc_1)
qed

primrec tpow2 :: "nat \<Rightarrow> nat tick" where
  "tpow2 0 = step 1 1"
| "tpow2 (Suc k) = do { x \<leftarrow> tpow2 k; step 2 (2 * x) }"

lemma tpow2_val: "tval (tpow2 k) = 2 ^ k" by (induction k) simp_all
lemma tpow2_time: "ttime (tpow2 k) = 2 * k + 1" by (induction k) simp_all

text \<open>The radix levels \<open>level_table r n\<close> and the bit lengths \<open>btab_dp y\<close> are dynamic programs
  over their own prefix: each entry reads one earlier entry.\<close>

primrec tlev :: "nat \<Rightarrow> nat \<Rightarrow> nat list tick" where
  "tlev r 0 = step 1 []"
| "tlev r (Suc n) = do { a \<leftarrow> tlev r n; step 4 (a @ [if n = 0 \<or> r = 0 then 0 else Suc (a ! drop_bit r n)]) }"

lemma tlev_val: "tval (tlev r n) = level_table r n" by (induction n) (simp_all add: Let_def)
lemma tlev_time: "ttime (tlev r n) = 4 * n + 1" by (induction n) simp_all

primrec tbt :: "nat \<Rightarrow> nat list tick" where
  "tbt 0 = step 1 []"
| "tbt (Suc y) = do { a \<leftarrow> tbt y; step 4 (a @ [if y = 0 then 0 else Suc (a ! (y div 2))]) }"

lemma tbt_val: "tval (tbt y) = btab_dp y" by (induction y) (simp_all add: Let_def)
lemma tbt_time: "ttime (tbt y) = 4 * y + 1" by (induction y) simp_all

subsection \<open>The core on the compact arcs\<close>

text \<open>Three loops of \<open>rcore_answer\<close>. \<open>tarcs\<close> lists the arcs of the forward rows: row by row,
  each arc appended to the end of the list. It is charged as if every one of the \<open>m\<close> compact arcs
  were in a row; \<open>tarcs_eq\<close> needs only that at most \<open>m\<close> are.\<close>

function tarc_row :: "nat \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> arc list tick" where
  "tarc_row u to w e b acc = (if e < b then do {
       acc' \<leftarrow> step 4 (acc @ [(u, to ! e, w ! e)]);
       tarc_row u to w (Suc e) b acc' }
     else step 1 acc)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(u, to, w, e, b, acc). b - e)") auto

declare tarc_row.simps [simp del]

lemma tarc_row_eq: "tarc_row u to w e b acc = step (4 * (b - e) + 1) (acc @ map (\<lambda>i. (u, to ! i, w ! i)) [e..<b])"
proof (induction "b - e" arbitrary: e acc)
  case 0
  then have "\<not> e < b" by simp
  then show ?case by (subst tarc_row.simps) (rule tick_eqI; simp)
next
  case (Suc k)
  then have e: "e < b" and k: "b - Suc e = k" "b - e = Suc k" by simp_all
  have u: "[e..<b] = e # [Suc e..<b]" using e by (rule upt_conv_Cons)
  have IH: "\<And>acc. tarc_row u to w (Suc e) b acc = step (4 * k + 1) (acc @ map (\<lambda>i. (u, to ! i, w ! i)) [Suc e..<b])"
    using Suc.hyps(1)[OF k(1)[symmetric]] unfolding k(1) .
  show ?case unfolding k(2) using e
    by (subst tarc_row.simps) (rule tick_eqI; simp add: u IH max.assoc max.left_commute max.commute)
qed

function tarcs_go :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> arc list tick" where
  "tarcs_go N st to w u acc = (if u < N then do {
       acc' \<leftarrow> tarc_row u to w (st ! u) (st ! Suc u) acc;
       _ \<leftarrow> step 1 ();
       tarcs_go N st to w (Suc u) acc' }
     else step 1 acc)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(N, st, to, w, u, acc). N - u)") auto

declare tarcs_go.simps [simp del]

lemma tarcs_go_eq: "tarcs_go N st to w u acc =
    step (2 * (N - u) + 4 * length (concat (map (\<lambda>v. map (\<lambda>e. (v, to ! e, w ! e)) (out_edges st v)) [u..<N])) + 1)
      (acc @ concat (map (\<lambda>v. map (\<lambda>e. (v, to ! e, w ! e)) (out_edges st v)) [u..<N]))"
proof (induction "N - u" arbitrary: u acc)
  case 0
  then have "\<not> u < N" by simp
  then show ?case by (subst tarcs_go.simps) (rule tick_eqI; simp)
next
  case (Suc k)
  then have u: "u < N" and k: "N - Suc u = k" "N - u = Suc k" by simp_all
  have r: "[u..<N] = u # [Suc u..<N]" using u by (rule upt_conv_Cons)
  have IH: "\<And>acc. tarcs_go N st to w (Suc u) acc =
      step (2 * k + 4 * length (concat (map (\<lambda>v. map (\<lambda>e. (v, to ! e, w ! e)) (out_edges st v)) [Suc u..<N])) + 1)
        (acc @ concat (map (\<lambda>v. map (\<lambda>e. (v, to ! e, w ! e)) (out_edges st v)) [Suc u..<N]))"
    using Suc.hyps(1)[OF k(1)[symmetric]] unfolding k(1) .
  show ?case unfolding k(2) using u
    by (subst tarcs_go.simps)
       (rule tick_eqI; simp add: r IH tarc_row_eq out_edges_def add_mult_distrib2 max.assoc max.left_commute max.commute)
qed

definition tarcs :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> arc list tick" where
  "tarcs N st to w m = do {
     es \<leftarrow> tarcs_go N st to w 0 [];
     _ \<leftarrow> step (4 * (m - length es) + 1) ();
     tret es }"

lemma tarcs_eq:
  assumes m: "length (arcs N st to w) \<le> m"
  shows "tarcs N st to w m = step (2 * N + 4 * m + 2) (arcs N st to w)"
proof (rule tick_eqI)
  show "tval (tarcs N st to w m) = tval (step (2 * N + 4 * m + 2) (arcs N st to w))"
    by (simp add: tarcs_def tarcs_go_eq arcs_def)
  show "ttime (tarcs N st to w m) = ttime (step (2 * N + 4 * m + 2) (arcs N st to w))"
    using m by (simp add: tarcs_def tarcs_go_eq arcs_def)
  show "tmag (tarcs N st to w m) = tmag (step (2 * N + 4 * m + 2) (arcs N st to w))"
    by (simp add: tarcs_def tarcs_go_eq arcs_def)
qed

text \<open>\<open>tweight\<close> takes the largest negated weight, starting from 1.\<close>

definition tweight :: "arc list \<Rightarrow> nat tick" where
  "tweight cs = do { _ \<leftarrow> step 1 (); tfoldl 3 (\<lambda>a m. max (nat (- snd (snd a))) m) cs 1 }"

lemma fold_max_ge: "s \<le> fold (\<lambda>a m. max (f a) m) xs (s :: nat)"
proof (induction xs arbitrary: s)
  case (Cons x xs)
  have "max (f x) s \<le> fold (\<lambda>a m. max (f a) m) xs (max (f x) s)" by (rule Cons.IH)
  then show ?case by simp
qed simp

lemma fmid_max: "fmid (\<lambda>a m. max (f a) m) xs (s :: nat) \<le> mag (fold (\<lambda>a m. max (f a) m) xs s)"
proof (induction xs arbitrary: s)
  case (Cons x xs)
  have "fmid (\<lambda>a m. max (f a) m) xs (max (f x) s) \<le> mag (fold (\<lambda>a m. max (f a) m) xs (max (f x) s))" by (rule Cons.IH)
  moreover have "max (f x) s \<le> fold (\<lambda>a m. max (f a) m) xs (max (f x) s)" by (rule fold_max_ge)
  ultimately show ?case by simp
qed simp

lemma tweight_eq: "tweight cs = step (3 * length cs + 2) (weight_bound cs)"
proof -
  let ?f = "\<lambda>a m. max (nat (- snd (snd a))) m"
  have "weight_bound cs = Max (set (1 # map (\<lambda>z. nat (- z)) (weights cs)))" by (simp add: weight_bound_def)
  also have "\<dots> = fold max (map (\<lambda>z. nat (- z)) (weights cs)) 1" by (rule Max.set_eq_fold)
  also have "\<dots> = fold ?f cs 1" by (simp add: fold_map comp_def)
  finally have w: "fold ?f cs 1 = weight_bound cs" by (rule sym)
  have F: "tfoldl 3 ?f cs 1 = step (3 * length cs + 1) (fold ?f cs 1)" by (rule tfoldl_eq[OF fmid_max])
  show ?thesis unfolding tweight_def F step_pad w by simp
qed

text \<open>The masses of \<open>word_rows\<close> depend on the rows only; the kernel definition unfolds them.\<close>

ML \<open>
fun kernel_def thy c =
  (case map_filter #def (Defs.specifications_of (Theory.defs_of thy) (Defs.Const, c)) of
     [name] => Thm.axiom thy name
   | _ => error ("Expected one kernel definition for " ^ c))
\<close>

setup \<open>fn thy => snd (Global_Theory.store_thm (Binding.name "masses_kernel", kernel_def thy @{const_name word_rows.masses}) thy)\<close>

text \<open>\<open>tvol\<close> lists the masses \<open>1 + deg\<^sup>+ u + deg\<^sup>- u\<close> and sums them.\<close>

definition tvol :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat) tick" where
  "tvol N sf sb = do {
     ms \<leftarrow> tupt 3 (\<lambda>u. Suc (sf ! Suc u - sf ! u + (sb ! Suc u - sb ! u))) 0 N;
     v \<leftarrow> Tick.tsum 1 (\<lambda>x. x) ms 0;
     tret (ms, v) }"

lemma mag_sum_list: "mag (xs :: nat list) \<le> sum_list xs"
  by (induction xs) simp_all

lemma tvol_eq: "tvol N sf sb = step (5 * N + 2) (word_rows.masses N (\<lambda>out. if out then sf else sb),
    sum_list (word_rows.masses N (\<lambda>out. if out then sf else sb)))"
proof -
  have m: "map (\<lambda>u. Suc (sf ! Suc u - sf ! u + (sb ! Suc u - sb ! u))) [0..<N] = word_rows.masses N (\<lambda>out. if out then sf else sb)"
    by (simp add: masses_kernel deg_def out_edges_def)
  have l: "length (word_rows.masses N (\<lambda>out. if out then sf else sb)) = N" by (simp add: masses_kernel)
  show ?thesis unfolding tvol_def
    by (rule tick_eqI) (simp_all add: tupt_eq Tick.tsum_eq m l max_absorb2 mag_sum_list)
qed

text \<open>\<open>rcore_answer\<close> builds the rows both ways, the certificate, the weight bound and the tables,
  then runs the scaling loop and Dijkstra of \<open>Core_RAM\<close>. Every pass over a list is a loop of
  steps: the three projections and the weights in row order are \<open>tmap\<close>, the arcs \<open>tarcs\<close>, the
  weight bound \<open>tweight\<close> and the volume \<open>tvol\<close>. On the compact arcs it is the program
  \<open>rcore_answer_def\<close> below, which charges each pass in one step. The table \<open>tlev\<close> builds is read
  by every band search through \<open>level_table r (2^w)\<close>; the certificate \<open>T\<close>, which the
  specification names as a function, is the array \<open>snd (snd c)\<close>.\<close>

text \<open>The two parameters of the band: \<open>b = band_bits vol\<close> from two lookups in the bit table, and
  \<open>L = 2\<^sup>8\<^sup>b\<close> as one shift.\<close>

definition pdec :: "nat \<Rightarrow> nat" where "pdec x = x - 1"
definition bsz :: "nat \<Rightarrow> nat" where "bsz x = Suc ((x - 1) div 8)"

lemma band_bits_bsz: "band_bits v = bsz (bits (pdec (bits v)))" by (simp add: band_bits_def bsz_def pdec_def)

definition rcore_answer :: "arc list \<Rightarrow> nat \<Rightarrow> result tick" where
  rcore_answer_flat: "rcore_answer cs N = do {
     ef \<leftarrow> tmap 1 fst cs;
     et \<leftarrow> tmap 1 (fst \<circ> snd) cs;
     wl \<leftarrow> tmap 1 (snd \<circ> snd) cs;
     fw \<leftarrow> trows N ef et;
     bw \<leftarrow> trows N et ef;
     raw \<leftarrow> tmap 1 ((!) wl) (snd (snd fw));
     kw \<leftarrow> tbits N;
     H \<leftarrow> step 1 (Suc kw);
     es \<leftarrow> tarcs N (fst fw) (fst (snd fw)) raw (length cs);
     c \<leftarrow> tcert N H es;
     W \<leftarrow> tweight cs;
     bW \<leftarrow> tbits W;
     sb \<leftarrow> step 1 (H - fst c);
     J \<leftarrow> step 1 (bW + sb);
     q \<leftarrow> tsqrt kw;
     r \<leftarrow> step 1 (q + 1);
     p \<leftarrow> tpow2 kw;
     lt \<leftarrow> tlev r p;
     mv \<leftarrow> tvol N (fst fw) (fst bw);
     bt \<leftarrow> tbt (Suc (snd mv));
     b1 \<leftarrow> step 1 (bt ! snd mv);
     b2 \<leftarrow> step 1 (bt ! pdec b1);
     bb \<leftarrow> step 1 (bsz b2);
     bL \<leftarrow> step 1 (2 ^ (8 * bb));
     band_scaling_ram.rcore N (\<lambda>out. if out then fst fw else fst bw) (\<lambda>out. if out then fst (snd fw) else fst (snd bw))
       (\<lambda>out. if out then snd (snd fw) else snd (snd bw)) ef et raw r r lt bt wl (fst mv) (snd mv) bL bb (fst c) sb J
       (snd (snd c)) }"

lemma band_levels_pow: "band_levels v = 2 ^ (8 * band_bits v)"
  by (simp add: band_levels_def power_mult[symmetric] mult.commute)

definition band_bill :: "nat \<Rightarrow> real" where
  "band_bill v = 3 * 2^25 * real v * real (band_levels v)^2 / real (band_bits v)"

lemma deg_tele: "sorted st \<Longrightarrow> k < length st \<Longrightarrow> sum_list (map (deg st) [0..<k]) = st ! k - st ! 0"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have "st ! 0 \<le> st ! k" "st ! k \<le> st ! Suc k" using Suc.prems by (simp_all add: sorted_nth_mono)
  then show ?case using Suc by (simp add: deg_def out_edges_def)
qed

lemma sum_suc_split: "sum_list (map (\<lambda>u. Suc (f u + g u)) [0..<k]) = k + sum_list (map f [0..<k]) + sum_list (map g [0..<k])"
  by (induction k) auto

lemma band_bill_nonneg: "0 \<le> band_bill v" by (simp add: band_bill_def)

lemma dijkstra_mono: "a \<le> b \<Longrightarrow> (2 * a + 1) * (14 * Discrete.log (a + 2) + 32) \<le> (2 * b + 1) * (14 * Discrete.log (b + 2) + 32)"
  by (intro mult_le_mono add_le_mono mult_le_mono2 order_refl Discrete.log_le_iff) simp_all

lemma walk_into:
  assumes "SSSP_Spec.walk es u p v" "u \<noteq> v"
  shows "\<exists>x z. (x, v, z) \<in> set es"
  using assms
proof (induction p arbitrary: u)
  case Nil then show ?case by simp
next
  case (Cons e p)
  obtain a b w where e: "e = (a, b, w)" by (cases e)
  have ab: "(a, b, w) \<in> set es" "SSSP_Spec.walk es b p v" using Cons.prems(1) unfolding e by auto
  show ?case
  proof (cases "b = v")
    case True then show ?thesis using ab(1) by blast
  next
    case False then show ?thesis using Cons.IH[OF ab(2) False] by blast
  qed
qed

context unbounded_compaction
begin

abbreviation "rN \<equiv> length ns"
abbreviation "rst \<equiv> row_offsets rN C"
abbreviation "rto \<equiv> row_heads rN C"
abbreviation "rid \<equiv> row_ids rN C"
abbreviation "rraw \<equiv> map ((!) (weights C)) (rid True)"
abbreviation "rW \<equiv> weight_bound C"
abbreviation "rkw \<equiv> bits rN"
abbreviation "rr \<equiv> Discrete.sqrt rkw + 1"
abbreviation "rvol \<equiv> sum_list (word_rows.masses rN rst)"
abbreviation "rH \<equiv> Suc (bits rN)"
abbreviation "rT \<equiv> snd (row_certificate rH rH (arcs rN (rst True) (rto True) rraw))"

interpretation S: staged_sssp rN rst rto rid "tails C" "targets C" rW rraw edgeweight rT by (rule band_rows_staged)

lemma rvol: "rvol = S.volume" by (rule S.mass_sum)

lemma n_le_vol: "rN \<le> rvol"
proof -
  have "rN = sum (\<lambda>_. 1::nat) S.V" by simp
  also have "\<dots> \<le> S.volume" by (rule sum_mono) (simp add: S.masses_def)
  finally show ?thesis using rvol by simp
qed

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


lemma bill_eq: "R.bill = band_bill rvol" unfolding rvol band_bill_def by (rule refl)

lemma len_to: "length (rto out) \<le> length C"
  using length_concat_rows[of rN "if out then tails C else targets C"] by (cases out) (simp_all add: row_heads_def row_ids_def)

lemma len_input: "length (arcs rN (rst True) (rto True) rraw) \<le> length C"
proof -
  have "length (arcs rN (rst True) (rto True) rraw) = rst True ! rN - rst True ! 0" by (rule length_arcs) (simp_all add: S.csr)
  also have "\<dots> \<le> rst True ! rN" by simp
  also have "\<dots> = length (rto True)" by (rule S.csr(3))
  also have "\<dots> \<le> length C" by (rule len_to)
  finally show ?thesis .
qed

lemma vol_le: "rvol \<le> rN + 2 * length C"
proof -
  have d: "sum_list (map (deg (rst out)) [0..<rN]) \<le> length C" for out
  proof -
    have "sum_list (map (deg (rst out)) [0..<rN]) = rst out ! rN - rst out ! 0" by (rule deg_tele) (simp_all add: S.csr)
    also have "\<dots> \<le> rst out ! rN" by simp
    also have "\<dots> = length (rto out)" by (rule S.csr(3))
    finally show ?thesis using len_to[of out] by simp
  qed
  have "rvol = rN + sum_list (map (deg (rst True)) [0..<rN]) + sum_list (map (deg (rst False)) [0..<rN])"
    by (simp only: S.masses_def sum_suc_split)
  then show ?thesis using d[of True] d[of False] by linarith
qed

text \<open>Every compact vertex but the source has an incoming compact arc.\<close>
lemma n_le_arcs: "rN \<le> length C + 1"
proof -
  have sub: "{1..<rN} \<subseteq> set (targets C)"
  proof
    fix i assume i: "i \<in> {1..<rN}"
    obtain p where w: "SSSP_Spec.walk C 0 p i" using compact_live[of i] i unfolding reachable_def by auto
    have "0 \<noteq> i" using i by simp
    then obtain x z where "(x, i, z) \<in> set C" using walk_into[OF w] by blast
    then show "i \<in> set (targets C)" by force
  qed
  have "card {1..<rN} \<le> card (set (targets C))" by (rule card_mono[OF _ sub]) simp
  also have "\<dots> \<le> length (targets C)" by (rule card_length)
  finally show ?thesis by simp
qed

lemma rows_val:
  "tval (trows rN (tails C) (targets C)) = (rst True, rto True, rid True)"
  "tval (trows rN (targets C) (tails C)) = (rst False, rto False, rid False)"
  "ttime (trows rN (tails C) (targets C)) \<le> 5 * rN + 13 * length C + 8"
  "ttime (trows rN (targets C) (tails C)) \<le> 5 * rN + 13 * length C + 8"
proof -
  have e: "\<And>i. i < length (tails C) \<Longrightarrow> tails C ! i < rN" "\<And>i. i < length (targets C) \<Longrightarrow> targets C ! i < rN"
    using compact_ends by simp_all
  note f = trows[where keys = "tails C" and N = rN and other = "targets C", OF e(1)]
  note b = trows[where keys = "targets C" and N = rN and other = "tails C", OF e(2)]
  show "tval (trows rN (tails C) (targets C)) = (rst True, rto True, rid True)"
    using f(1) by (simp add: row_offsets_def row_heads_def row_ids_def)
  show "tval (trows rN (targets C) (tails C)) = (rst False, rto False, rid False)"
    using b(1) by (simp add: row_offsets_def row_heads_def row_ids_def)
  show "ttime (trows rN (tails C) (targets C)) \<le> 5 * rN + 13 * length C + 8" using f(2) by simp
  show "ttime (trows rN (targets C) (tails C)) \<le> 5 * rN + 13 * length C + 8" using b(2) by simp
qed

lemma rH_le: "rH \<le> rN + 1" using bits_le[of rN] by simp

lemma cert_ends: "\<forall>(u, v, z)\<in>set (arcs rN (rst True) (rto True) rraw). u < rN \<and> v < rN"
  using S.H.G.arcs by blast

text \<open>The bit count the scaling loop starts from is the first component of the certificate scan.\<close>
lemma cert_saved: "fst (row_certificate rH rH (arcs rN (rst True) (rto True) rraw)) = S.H.G.saved"
proof -
  obtain k T' where scan: "row_certificate rH rH (arcs rN (rst True) (rto True) rraw) = (k, T')" by fastforce
  have T': "rT = T'" using scan by simp
  have "k = fst (scan_bits rH (map (\<lambda>(u, v, z). z + T' u - T' v) (arcs rN (rst True) (rto True) rraw)))"
    by (rule row_certificate_exact(2)[OF order_refl scan])
  also have "\<dots> = S.H.G.saved" unfolding S.H.G.saved_def unfolding T' by (rule refl)
  finally show ?thesis using scan by simp
qed

lemma len_rid: "length (rid True) = length C"
proof -
  have k: "\<And>i. i < length (tails C) \<Longrightarrow> tails C ! i < rN" using compact_ends by simp
  show ?thesis using edge_ids(2)[OF k] by (simp add: row_ids_def)
qed

text \<open>On the compact arcs, \<open>rcore_answer\<close> is the program that charges each pass over a list in
  one step: every compact arc is in a forward row once.\<close>

lemma rcore_answer_def: "rcore_answer C rN = do {
     ef \<leftarrow> step (2 * length C + 1) (tails C);
     et \<leftarrow> step (2 * length C + 1) (targets C);
     wl \<leftarrow> step (2 * length C + 1) (weights C);
     fw \<leftarrow> trows rN ef et;
     bw \<leftarrow> trows rN et ef;
     raw \<leftarrow> step (2 * length C + 1) (map ((!) wl) (snd (snd fw)));
     kw \<leftarrow> tbits rN;
     H \<leftarrow> step 1 (Suc kw);
     es \<leftarrow> step (2 * rN + 4 * length C + 2) (arcs rN (fst fw) (fst (snd fw)) raw);
     c \<leftarrow> tcert rN H es;
     W \<leftarrow> step (3 * length C + 2) (weight_bound C);
     bW \<leftarrow> tbits W;
     sb \<leftarrow> step 1 (H - fst c);
     J \<leftarrow> step 1 (bW + sb);
     q \<leftarrow> tsqrt kw;
     r \<leftarrow> step 1 (q + 1);
     p \<leftarrow> tpow2 kw;
     lt \<leftarrow> tlev r p;
     mv \<leftarrow> step (5 * rN + 2) (word_rows.masses rN (\<lambda>out. if out then fst fw else fst bw),
       sum_list (word_rows.masses rN (\<lambda>out. if out then fst fw else fst bw)));
     bt \<leftarrow> tbt (Suc (snd mv));
     b1 \<leftarrow> step 1 (bt ! snd mv);
     b2 \<leftarrow> step 1 (bt ! pdec b1);
     bb \<leftarrow> step 1 (bsz b2);
     bL \<leftarrow> step 1 (2 ^ (8 * bb));
     band_scaling_ram.rcore rN (\<lambda>out. if out then fst fw else fst bw) (\<lambda>out. if out then fst (snd fw) else fst (snd bw))
       (\<lambda>out. if out then snd (snd fw) else snd (snd bw)) ef et raw r r lt bt wl (fst mv) (snd mv) bL bb (fst c) sb J
       (snd (snd c)) }"
proof -
  have m: "\<And>f xs. tmap 1 f xs = step (2 * length xs + 1) (map f xs)" by (simp only: tmap_eq one_add_one)
  show ?thesis unfolding rcore_answer_flat
    by (simp only: m tweight_eq tvol_eq tarcs_eq len_input rows_val len_rid fst_conv snd_conv tick_simps
        cong: tbind_cong)
qed

text \<open>The two lookups of \<open>band_bits\<close> in the bit table.\<close>

lemma pdec_le: "pdec (bits v) \<le> v" using bits_le[of v] by (simp add: pdec_def)

lemma bt_look: "btab_dp (Suc rvol) ! rvol = bits rvol" "btab_dp (Suc rvol) ! pdec (bits rvol) = bits (pdec (bits rvol))"
  using btab_dp[of "Suc rvol"] pdec_le[of rvol] by simp_all

lemma rcore_answer:
  "Some (tval (rcore_answer C rN)) = band_core_answer C rN edgeweight"
  "real (ttime (rcore_answer C rN)) \<le>
     (log 2 (real rN * real rW) + 3) * (2740 * band_bill rvol + real (34 * rN + 13 * length C + 27))
     + real (72 * rN + 66 * length C + bits rW + 70) + real ((2 * length C + 1) * (14 * Discrete.log (length C + 2) + 32))"
proof -
  let ?es = "arcs rN (rst True) (rto True) rraw"
  let ?c = "tcert rN rH ?es"
  let ?Tl = "snd (snd (tval ?c))"
  have N0: "0 < rN" using ns by simp
  note Cc = tcert[OF cert_ends N0, of rH]
  have Tl: "\<And>v. v < rN \<Longrightarrow> ?Tl ! v = rT v" using Cc(3) by (simp add: row_certificate_def)
  note RC = R.rcore_spec[of ?Tl, OF Tl]
  let ?fw = "tval (trows rN (tails C) (targets C))" and ?bw = "tval (trows rN (targets C) (tails C))"
  have lam: "(\<lambda>out. if out then fst ?fw else fst ?bw) = rst" "(\<lambda>out. if out then fst (snd ?fw) else fst (snd ?bw)) = rto"
    "(\<lambda>out. if out then snd (snd ?fw) else snd (snd ?bw)) = rid" by (rule ext; simp add: rows_val)+
  note cs = Cc(1) cert_saved
  have tv: "tval (rcore_answer C rN) = tval (R.rcore ?Tl)"
    unfolding rcore_answer_def
    by (simp add: rows_val tbits_val tsqrt(1) tpow2_val tbt_val tlev_val lam cs bt_look band_bits_bsz[symmetric]
        band_levels_pow[symmetric] del: btab_dp.simps tbt.simps tlev.simps tpow2.simps)
  have band: "band_core_answer C rN edgeweight = S.band_answer"
    unfolding band_core_answer_def by (simp add: Let_def split_def)
  show "Some (tval (rcore_answer C rN)) = band_core_answer C rN edgeweight" using RC(1) tv band by simp
  have bN: "bits rN \<le> rN" by (rule bits_le)
  have pN: "2 ^ bits rN \<le> 2 * rN" by (rule two_power_bits[OF N0])
  have cE: "ttime ?c \<le> 2 * rN + 3 * rH + 11 * length C + 4" using Cc(4) len_input by linarith
  have sq: "ttime (tsqrt (bits rN)) \<le> 3 * bits rN + 1" by (rule tsqrt(2))
  have T1: "ttime (trows rN (tails C) (targets C)) \<le> 5 * rN + 13 * length C + 8" by (rule rows_val(3))
  have T2: "ttime (trows rN (targets C) (tails C)) \<le> 5 * rN + 13 * length C + 8" by (rule rows_val(4))
  have vl: "rvol \<le> rN + 2 * length C" by (rule vol_le)
  have HH: "S.H.G.H \<le> rN + 1" using bits_le[of rN] by simp
  have H3: "3 * S.H.G.H = 3 * bits rN + 3" by simp
  have front: "ttime (rcore_answer C rN) \<le> 41 * rN + 60 * length C + bits rW + 57 + ttime (R.rcore ?Tl)"
    unfolding rcore_answer_def
    apply (simp add: rows_val tbits_val tbits_time tsqrt(1) tpow2_val tpow2_time tbt_val tbt_time tlev_time tlev_val lam cs bt_look
        band_bits_bsz[symmetric] band_levels_pow[symmetric] del: btab_dp.simps tbt.simps tlev.simps tpow2.simps)
    using T1 T2 bN pN cE vl sq H3 by linarith
  have sh: "R.sh \<le> rN + 1" using bits_le[of rN] by simp
  have Wp: "0 < rW" by (rule weight_extent(1))
  have lpos: "0 \<le> log 2 (real rN * real rW) + 3"
  proof -
    have n1: "1 \<le> rN" "1 \<le> rW" using N0 Wp by simp_all
    have "real 1 * real 1 \<le> real rN * real rW" by (intro mult_mono) (simp_all only: of_nat_le_iff n1 of_nat_0_le_iff)
    then show ?thesis by simp
  qed
  let ?X = "log 2 (real rN * real rW) + 3"
  let ?B = "2740 * R.bill + real (16 * rN + 8 * 2^rkw + 13 * length (tails C) + 25)"
  let ?B' = "2740 * band_bill rvol + real (34 * rN + 13 * length C + 27)"
  have nB: "16 * rN + 8 * 2^rkw + 13 * length (tails C) + 25 \<le> 34 * rN + 13 * length C + 27"
    using pN by simp
  have BB: "?B \<le> ?B'" unfolding bill_eq using nB by (simp only: add_le_cancel_left of_nat_le_iff)
  have B0: "0 \<le> ?B" using band_bill_nonneg[of rvol] bill_eq by simp
  have XB: "(?X - real S.H.G.saved) * ?B \<le> ?X * ?B'" by (rule mult_mono) (use BB B0 lpos in simp_all)
  have dm: "(2 * length (rto True) + 1) * (14 * Discrete.log (length (rto True) + 2) + 32) \<le>
      (2 * length C + 1) * (14 * Discrete.log (length C + 2) + 32)" by (rule dijkstra_mono[OF len_to])
  have outer: "4 * length S.H.input + 2 * rN + 4 +
      (24 * rN + 10 + 2 * length (rto True) + (2 * length (rto True) + 1) * (14 * Discrete.log (length (rto True) + 2) + 32))
      \<le> 26 * rN + 6 * length C + 14 + (2 * length C + 1) * (14 * Discrete.log (length C + 2) + 32)"
    using len_input len_to[of True] dm by linarith
  have outer_r: "real (4 * length S.H.input + 2 * rN + 4) +
      real (24 * rN + 10 + 2 * length (rto True) + (2 * length (rto True) + 1) * (14 * Discrete.log (length (rto True) + 2) + 32))
      \<le> real (26 * rN + 6 * length C + 14) + real ((2 * length C + 1) * (14 * Discrete.log (length C + 2) + 32))"
    using outer by (simp only: of_nat_add[symmetric] of_nat_le_iff)
  have front_r: "real (ttime (rcore_answer C rN)) \<le> real (41 * rN + 60 * length C + bits rW + 57) + real (ttime (R.rcore ?Tl))"
    using front by (simp only: of_nat_add[symmetric] of_nat_le_iff)
  have sum_n: "41 * rN + 60 * length C + bits rW + 57 + (26 * rN + 6 * length C + 14) \<le> 72 * rN + 66 * length C + bits rW + 70"
    using N0 by linarith
  have sum_r: "real (41 * rN + 60 * length C + bits rW + 57) + real (26 * rN + 6 * length C + 14) \<le> real (72 * rN + 66 * length C + bits rW + 70)"
    using sum_n by (simp only: of_nat_add[symmetric] of_nat_le_iff)
  show "real (ttime (rcore_answer C rN)) \<le> ?X * ?B' + real (72 * rN + 66 * length C + bits rW + 70) +
      real ((2 * length C + 1) * (14 * Discrete.log (length C + 2) + 32))"
    using front_r RC(2) XB outer_r sum_r by linarith
qed


lemma cg: "compact_graph n (erase_weights A) source ns (records ns)" by (rule records_rep[OF ns reached])

lemma wb_le: "weight_bound C \<le> weight_bound A"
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
  have sub2: "set (map (\<lambda>z. nat (- z)) (weights C)) \<subseteq> set (map (\<lambda>z. nat (- z)) (weights A))"
    using image_mono[OF sub, of "\<lambda>z. nat (- z)"] by (simp only: set_map)
  show ?thesis unfolding weight_bound_def by (rule Max_mono[OF insert_mono[OF sub2]]) simp_all
qed

end

subsection \<open>The public solver\<close>

lemma band_bits_mono: "v \<le> v' \<Longrightarrow> band_bits v \<le> band_bits v'"
  unfolding band_bits_def by (intro Suc_le_mono[THEN iffD2] div_le_mono diff_le_mono bits_mono) simp

definition band_rate :: "nat \<Rightarrow> real" where "band_rate v = real (band_levels v)^2 / real (band_bits v)"

lemma band_bill_rate: "band_bill v = 3 * 2^25 * real v * band_rate v" by (simp add: band_bill_def band_rate_def)

lemma band_rate_nonneg: "0 \<le> band_rate v" by (simp add: band_rate_def)

lemma band_rate_mono:
  assumes vv: "v \<le> v'"
  shows "band_rate v \<le> band_rate v'"
proof -
  let ?b = "band_bits v" and ?b' = "band_bits v'"
  have bb: "?b \<le> ?b'" by (rule band_bits_mono[OF vv])
  have b1: "1 \<le> ?b" by (simp add: band_bits_def)
  obtain d where d: "?b' = ?b + d" using le_Suc_ex[OF bb] by blast
  have "?b + d \<le> ?b * Suc d" using mult_le_mono1[OF b1, of d] by simp
  also have "Suc d \<le> 2 ^ (16 * d)"
  proof -
    have "Suc d \<le> 2 ^ d" by (rule Suc_leI, rule less_exp)
    also have "(2::nat) ^ d \<le> 2 ^ (16 * d)" by (rule power_increasing) simp_all
    finally show ?thesis .
  qed
  then have "?b * Suc d \<le> ?b * 2 ^ (16 * d)" by (rule mult_le_mono2)
  finally have bd: "?b' \<le> ?b * 2 ^ (16 * d)" using d by simp
  have key: "(2::nat) ^ (16 * ?b) * ?b' \<le> 2 ^ (16 * ?b') * ?b"
  proof -
    have "(2::nat) ^ (16 * ?b) * ?b' \<le> 2 ^ (16 * ?b) * (?b * 2 ^ (16 * d))" by (rule mult_le_mono2[OF bd])
    also have "\<dots> = 2 ^ (16 * ?b') * ?b" by (simp add: d power_add add_mult_distrib2)
    finally show ?thesis .
  qed
  have L: "band_levels x ^ 2 = 2 ^ (16 * band_bits x)" for x
    by (simp add: band_levels_def power_mult[symmetric] mult.commute)
  have k: "real (2 ^ (16 * ?b)) * real ?b' \<le> real (2 ^ (16 * ?b')) * real ?b"
    using key by (simp only: of_nat_mult[symmetric] of_nat_le_iff)
  have p: "0 < real ?b" "0 < real ?b'" using b1 bb by simp_all
  have q: "real (2 ^ (16 * ?b)) / real ?b \<le> real (2 ^ (16 * ?b')) / real ?b'"
    using k p by (simp add: field_simps)
  have e: "band_rate x = real (2 ^ (16 * band_bits x)) / real (band_bits x)" for x
  proof -
    have "real (band_levels x) ^ 2 = real (2 ^ (16 * band_bits x))" unfolding L[symmetric] by simp
    then show ?thesis unfolding band_rate_def by simp
  qed
  show ?thesis unfolding e by (rule q)
qed

lemma band_bill_mono:
  assumes vv: "v \<le> v'"
  shows "band_bill v \<le> band_bill v'"
  unfolding band_bill_rate
  by (rule mult_mono[OF mult_left_mono band_rate_mono[OF vv]]) (use vv band_rate_nonneg in simp_all)

text \<open>\<open>tinput\<close> checks the input arc by arc; \<open>trestore\<close> renames the distances back, vertex by vertex.\<close>

definition tinput :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool tick" where
  "tinput n A s = do { a \<leftarrow> tall 3 (\<lambda>(u, v, z). u < n \<and> v < n) A; step 1 (s < n \<and> a) }"

lemma tinput_eq: "tinput n A s = step (3 * length A + 2) (word_input n A s)"
  unfolding tinput_def by (rule tick_eqI) (simp_all add: tall_eq word_input_def)

definition trestore :: "nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> result \<Rightarrow> result option tick" where
  "trestore n mk cid r = (case r of
     Distances ds \<Rightarrow> do { l \<leftarrow> tupt 2 (\<lambda>v. if mk ! v then ds ! (cid ! v) else None) 0 n; tret (Some (Distances l)) }
   | Negative_Cycle \<Rightarrow> do { _ \<leftarrow> step (3 * n) (); step 1 (Some Negative_Cycle) }
   | Overflow \<Rightarrow> do { _ \<leftarrow> step (3 * n) (); step 1 (Some Overflow) })"

lemma trestore_eq: "trestore n mk cid r = step (3 * n + 1) (Some (rrestore n mk cid r))"
  by (cases r) (rule tick_eqI; simp add: trestore_def rrestore_def tupt_eq)+

definition rpublic :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> result option tick" where
  rpublic_flat: "rpublic n A s = do {
     ok \<leftarrow> tinput n A s;
     if ok then do {
       adj \<leftarrow> tbucket fst (\<lambda>(_, v, _). v) n A;
       adjw \<leftarrow> tbucket fst (\<lambda>(_, v, z). (v, z)) n A;
       d \<leftarrow> tdfs adj n s;
       ns \<leftarrow> trev 2 (fst (snd (fst d))) [];
       cid \<leftarrow> tcid n ns;
       cf \<leftarrow> tcompact n ns cid adjw;
       r \<leftarrow> rcore_answer (fst cf) (length ns);
       trestore n (snd d) cid r }
     else tret None }"

lemma rpublic_def: "rpublic n A s = do {
     ok \<leftarrow> step (3 * length A + 2) (word_input n A s);
     if ok then do {
       adj \<leftarrow> tbucket fst (\<lambda>(_, v, _). v) n A;
       adjw \<leftarrow> tbucket fst (\<lambda>(_, v, z). (v, z)) n A;
       d \<leftarrow> tdfs adj n s;
       ns \<leftarrow> step (2 * length (fst (snd (fst d))) + 1) (rev (fst (snd (fst d))));
       cid \<leftarrow> tcid n ns;
       cf \<leftarrow> tcompact n ns cid adjw;
       r \<leftarrow> rcore_answer (fst cf) (length ns);
       step (3 * n + 1) (Some (rrestore n (snd d) cid r)) }
     else tret None }"
  unfolding rpublic_flat tinput_eq trev_eq append_Nil2 trestore_eq ..

definition public_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "public_bound n m W = (log 2 (real n * real W) + 3) * (2740 * band_bill (3 * min m (n * n) + 1) + real (47 * min m (n * n) + 61))
     + real (32 * n + 40 * m + 138 * min m (n * n) + bits W + 170) + real ((2 * min m (n * n) + 1) * (14 * Discrete.log (min m (n * n) + 2) + 32))"

lemma map_nth_comp: "map (\<lambda>i. f (xs ! i)) [0..<length xs] = map f xs"
  by (rule nth_equalityI) simp_all

theorem rpublic_spec:
  "tval (rpublic n A s) = band_public n A s"
  "word_input n A s \<Longrightarrow> real (ttime (rpublic n A s)) \<le> public_bound n (length A) (weight_bound A)"
proof -
  have main: "tval (rpublic n A s) = band_public n A s \<and> real (ttime (rpublic n A s)) \<le> public_bound n (length A) (weight_bound A)"
    if valid: "word_input n A s"
  proof -
    have ends: "\<And>x. x \<in> set A \<Longrightarrow> fst x < n \<and> fst (snd x) < n" using valid by (auto simp: word_input_def list_all_iff)
    have kf: "\<And>x. x \<in> set A \<Longrightarrow> fst x < n" using ends by blast
    interpret G: input_graph n "erase_weights A" s
      by unfold_locales (use valid in \<open>auto simp: wf_graph_def word_input_def erased_edge list_all_iff in_int64_def int64_min_def int64_max_def\<close>)
    let ?adj = "bucket fst (\<lambda>(_, v, _). v) n A" and ?adjw = "bucket fst (\<lambda>(_, v, z). (v, z)) n A"
    have adj: "length ?adj = n" "\<And>u. u < n \<Longrightarrow> ?adj ! u = G.heads u"
      by (simp_all add: bucket_length bucket_nth[OF kf] dfs_data.heads_def erase_weights_def filter_map comp_def case_prod_unfold)
    obtain seen ord mk where D: "G.dfs = Some ([], seen, ord)" "G.dfs_inv ([], seen, ord)"
      "tval (tdfs ?adj n s) = (([], seen, ord), mk)" "length mk = n" "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set seen"
      "ttime (tdfs ?adj n s) \<le> 15 * n + 14 * length (erase_weights A) + 13"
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
    let ?r = "tval (rcore_answer C.C (length ?ns))"
    have RA: "Some ?r = band_core_answer C.C (length ?ns) C.edgeweight" by (rule C.rcore_answer(1))
    have bp: "band_public n A s = Some (compact_graph.restore n ?ns ?r)"
      by (simp only: band_public_def if_P[OF valid] D(1) option.case prod.case Let_def RA[symmetric] option.map)
    have rr: "rrestore n mk ?cid ?r = compact_graph.restore n ?ns ?r" by (rule rrestore[OF C.cg C.ns(1) mk cid])
    have tv: "tval (rpublic n A s) = Some (rrestore n mk ?cid ?r)"
      unfolding rpublic_def using valid by (simp add: tbucket(1) D(3) tcid(1) tcompact(1) cf[simplified])
    have val: "tval (rpublic n A s) = band_public n A s" using tv rr bp by simp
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
    have lC2: "length C.C \<le> n * n"
    proof -
      have each: "length (dd (map fst (?adjw ! (?ns ! i)))) \<le> n" if i: "i \<in> set [0..<length ?ns]" for i
      proof -
        have "length (dd (map fst (?adjw ! (?ns ! i)))) = card (set (dd (map fst (?adjw ! (?ns ! i)))))"
          by (rule distinct_card[OF dd_distinct, symmetric])
        also have "\<dots> \<le> card {..<n}" by (rule card_mono) (use heads i in auto)
        finally show ?thesis by simp
      qed
      have "length C.C \<le> sum_list (map (\<lambda>_. n) [0..<length ?ns])" unfolding lenC by (rule sum_list_mono[OF each])
      also have "\<dots> = length ?ns * n" by (simp add: sum_list_triv)
      also have "\<dots> \<le> n * n" by (rule mult_le_mono1[OF nsn])
      finally show ?thesis .
    qed
    have sl: "length seen \<le> n" using nsn by simp
    have ew: "length (erase_weights A) = length A" by (simp add: erase_weights_def)
    note B1 = tbucket(2)[where kf = fst and f = "\<lambda>(_, v, _). v" and N = n and xs = A]
    note B2 = tbucket(2)[where kf = fst and f = "\<lambda>(_, v, z). (v, z)" and N = n and xs = A]
    note TC = tcid(2)[where n = n and ns = ?ns]
    note TP = tcompact(2)[where n = n and ns = ?ns and cid = ?cid and adjw = ?adjw]
    let ?R = "rcore_answer C.C (length ?ns)"
    have front: "ttime (rpublic n A s) \<le> 32 * n + 40 * length A + 28 + ttime ?R"
      unfolding rpublic_def
      apply (simp only: tick_simps if_P[OF valid] tbucket(1) D(3) tcid(1) tcompact(1) fst_conv snd_conv cf)
      using B1 B2 D(6) ew sl nsn TC TP sumA by linarith
    note RC2 = C.rcore_answer(2)
    have N0: "0 < length ?ns" using C.ns(2) by simp
    have Wp: "0 < C.rW" by (rule weight_extent(1))
    have WW: "C.rW \<le> weight_bound A" by (rule C.wb_le)
    have bW: "bits C.rW \<le> bits (weight_bound A)" by (rule bits_mono[OF WW])
    let ?m = "min (length A) (n * n)"
    have lCm: "length C.C \<le> ?m" using lC1 lC2 by simp
    have rNm: "length ?ns \<le> ?m + 1" using C.n_le_arcs lCm by linarith
    have vb: "C.rvol \<le> 3 * ?m + 1" using C.vol_le rNm lCm by linarith
    have bb: "band_bill C.rvol \<le> band_bill (3 * ?m + 1)" by (rule band_bill_mono[OF vb])
    have pos: "0 < real (length ?ns) * real C.rW" using N0 Wp by simp
    have nn: "real (length ?ns) * real C.rW \<le> real n * real (weight_bound A)"
      by (intro mult_mono) (use nsn WW in simp_all)
    let ?X = "log 2 (real (length ?ns) * real C.rW) + 3" and ?X' = "log 2 (real n * real (weight_bound A)) + 3"
    have XX: "?X \<le> ?X'" using pos nn by simp
    have X0: "0 \<le> ?X"
    proof -
      have n1: "1 \<le> length ?ns" "1 \<le> C.rW" using N0 Wp by simp_all
      have "real 1 * real 1 \<le> real (length ?ns) * real C.rW" by (intro mult_mono) (simp_all only: of_nat_le_iff n1 of_nat_0_le_iff)
      then show ?thesis by simp
    qed
    let ?B = "2740 * band_bill C.rvol + real (34 * length ?ns + 13 * length C.C + 27)"
    let ?B' = "2740 * band_bill (3 * ?m + 1) + real (47 * ?m + 61)"
    have nB: "34 * length ?ns + 13 * length C.C + 27 \<le> 47 * ?m + 61"
      using rNm lCm bW by linarith
    have nBr: "real (34 * length ?ns + 13 * length C.C + 27) \<le> real (47 * ?m + 61)"
      using nB by (simp only: of_nat_le_iff)
    have BB: "?B \<le> ?B'" using bb nBr by linarith
    have B0: "0 \<le> ?B" using band_bill_nonneg[of C.rvol] by simp
    have X0': "0 \<le> ?X'" using X0 XX by linarith
    have XB: "?X * ?B \<le> ?X' * ?B'" by (rule mult_mono[OF XX BB X0' B0])
    have dm: "(2 * length C.C + 1) * (14 * Discrete.log (length C.C + 2) + 32) \<le> (2 * ?m + 1) * (14 * Discrete.log (?m + 2) + 32)"
      by (rule dijkstra_mono) (use lC1 lC2 in simp)
    have lin: "32 * n + 40 * length A + 28 + (72 * length ?ns + 66 * length C.C + bits C.rW + 70) +
        (2 * length C.C + 1) * (14 * Discrete.log (length C.C + 2) + 32)
        \<le> 32 * n + 40 * length A + 138 * ?m + bits (weight_bound A) + 170 + (2 * ?m + 1) * (14 * Discrete.log (?m + 2) + 32)"
      using rNm lCm bW dm by linarith
    have lin_r: "real (32 * n + 40 * length A + 28) + real (72 * length ?ns + 66 * length C.C + bits C.rW + 70) +
        real ((2 * length C.C + 1) * (14 * Discrete.log (length C.C + 2) + 32))
        \<le> real (32 * n + 40 * length A + 138 * ?m + bits (weight_bound A) + 170) + real ((2 * ?m + 1) * (14 * Discrete.log (?m + 2) + 32))"
      using lin by (simp only: of_nat_add[symmetric] of_nat_le_iff)
    have front_r: "real (ttime (rpublic n A s)) \<le> real (32 * n + 40 * length A + 28) + real (ttime ?R)"
      using front by (simp only: of_nat_add[symmetric] of_nat_le_iff)
    have "real (ttime (rpublic n A s)) \<le> public_bound n (length A) (weight_bound A)"
      unfolding public_bound_def using front_r RC2 XB lin_r by linarith
    then show ?thesis using val by blast
  qed
  show "tval (rpublic n A s) = band_public n A s"
  proof (cases "word_input n A s")
    case True then show ?thesis using main by blast
  next
    case False then show ?thesis by (simp add: rpublic_def band_public_def)
  qed
  show "word_input n A s \<Longrightarrow> real (ttime (rpublic n A s)) \<le> public_bound n (length A) (weight_bound A)" using main by blast
qed

subsection \<open>The bound in elementary terms\<close>

text \<open>\<open>band_levels v\<close> is at most \<open>256 (bits v + 1)\<close> and \<open>band_bits v\<close> is at least an eighth of
  \<open>bits (bits v - 1)\<close>, so a band call pays \<open>O(v log\<^sup>2 v / log log v)\<close>. On the public input the volume
  is at most \<open>n + 2 min m n\<^sup>2\<close>, which gives the closing corollary.\<close>

lemma bits_le_of_less: "z < 2 ^ k \<Longrightarrow> bits z \<le> k"
proof (cases "z = 0")
  case False
  assume zk: "z < 2 ^ k"
  have "(2::nat) ^ (bits z - 1) < 2 ^ k" using two_power_bits_le[of z] False zk by linarith
  then have "bits z - 1 < k" using power_less_imp_less_exp[of 2 "bits z - 1" k] by simp
  then show ?thesis using False by (simp add: bits_pos)
qed simp

lemma bits_mult: "bits (x * y) \<le> bits x + bits y"
proof -
  have "x * y < 2 ^ bits x * 2 ^ bits y"
  proof (cases "x = 0 \<or> y = 0")
    case True then show ?thesis by auto
  next
    case False
    then show ?thesis using less_two_power_bits[of x] less_two_power_bits[of y] by (intro mult_strict_mono) simp_all
  qed
  then show ?thesis by (intro bits_le_of_less) (simp add: power_add)
qed

lemma band_bits_ge: "bits (bits v - 1) \<le> 8 * band_bits v"
proof -
  have "bits (bits v - 1) - 1 < 8 * band_bits v" unfolding band_bits_def by (rule lt_mult_suc_div) simp
  then show ?thesis by arith
qed

lemma band_levels_le: "band_levels v \<le> 256 * Suc (bits v)"
proof -
  let ?x = "bits v - 1"
  let ?k = "bits ?x"
  have e: "8 * band_bits v \<le> 8 + (?k - 1)"
    using div_mult_mod_eq[of "?k - 1" 8] unfolding band_bits_def mult_Suc_right by linarith
  have L: "band_levels v = 2 ^ (8 * band_bits v)" by (simp add: band_levels_def power_mult[symmetric] mult.commute)
  show ?thesis
  proof (cases "?k = 0")
    case True
    then have "band_bits v = 1" by (simp add: band_bits_def)
    then show ?thesis using L by simp
  next
    case False
    then have x0: "0 < ?x" by (cases "?x = 0") auto
    have "band_levels v \<le> 2 ^ (8 + (?k - 1))" unfolding L by (rule power_increasing[OF e]) simp
    also have "\<dots> = 256 * 2 ^ (?k - 1)" by (simp add: power_add)
    also have "\<dots> \<le> 256 * ?x" using two_power_bits_le[OF x0] by simp
    also have "\<dots> \<le> 256 * Suc (bits v)" by simp
    finally show ?thesis .
  qed
qed

lemma band_rate_le: "band_rate v \<le> 2^19 * real (Suc (bits v))^2 / real (max 1 (bits (bits v - 1)))"
proof -
  let ?b = "band_bits v" and ?L = "band_levels v" and ?S = "Suc (bits v)" and ?k = "max 1 (bits (bits v - 1))"
  have b1: "1 \<le> ?b" by (simp add: band_bits_def)
  have kb: "?k \<le> 8 * ?b" using band_bits_ge[of v] b1 by simp
  have LS: "?L ^ 2 \<le> (256 * ?S) ^ 2" by (rule power_mono[OF band_levels_le]) simp
  have "?L ^ 2 * ?k \<le> (256 * ?S) ^ 2 * (8 * ?b)" by (rule mult_le_mono[OF LS kb])
  also have "\<dots> = 2^19 * ?S^2 * ?b" by (simp only: power_mult_distrib) simp
  finally have nat: "?L ^ 2 * ?k \<le> 2^19 * ?S^2 * ?b" .
  have r: "real ?L ^ 2 * real ?k \<le> 2^19 * real ?S ^ 2 * real ?b"
  proof -
    have "real (?L ^ 2 * ?k) \<le> real (2^19 * ?S^2 * ?b)" using nat by (simp only: of_nat_le_iff)
    then show ?thesis by simp
  qed
  have p: "0 < real ?b" "0 < real ?k" using b1 by simp_all
  have q: "real ?L ^ 2 / real ?b \<le> 2^19 * real ?S ^ 2 / real ?k" using r p by (simp add: field_simps)
  then show ?thesis unfolding band_rate_def .
qed

text \<open>With \<open>m = |A|\<close> and \<open>W\<close> the weight bound: \<open>bits n\<close> is \<open>\<lfloor>log\<^sub>2 n\<rfloor> + 1\<close> and
  \<open>bits (bits n - 1)\<close> is \<open>\<lfloor>log\<^sub>2 \<lfloor>log\<^sub>2 n\<rfloor>\<rfloor> + 1\<close> for \<open>n \<ge> 2\<close>, so the run takes
  \<open>O(n + m + (min(m, n\<^sup>2) + 1) log\<^sup>2 n / log log n \<sdot> log (nW))\<close> unit-cost steps.\<close>

corollary public_bound_explicit:
  assumes n: "1 \<le> n" and W: "1 \<le> W"
  shows "public_bound n m W \<le> (log 2 (real n * real W) + 3) *
      (2740 * (3 * 2^44 * real (3 * min m (n * n) + 1) * real (2 * bits n + 4)^2 / real (max 1 (bits (bits n - 1))))
       + real (47 * min m (n * n) + 61))
    + real (32 * n + 40 * m + 138 * min m (n * n) + bits W + 170) + real ((2 * min m (n * n) + 1) * (14 * Discrete.log (min m (n * n) + 2) + 32))"
proof -
  let ?V = "3 * min m (n * n) + 1" and ?U = "4 * (n * n)"
  have nn: "n \<le> n * n" "1 \<le> n * n" using n by simp_all
  have mn: "min m (n * n) \<le> n * n" by simp
  have VU: "?V \<le> ?U" using nn mn by linarith
  have nU: "n \<le> ?U" using nn by linarith
  have b4: "bits 4 \<le> 3" by (rule bits_le_of_less) simp
  have "bits ?U \<le> bits 4 + (bits n + bits n)" using bits_mult[of 4 "n * n"] bits_mult[of n n] by linarith
  then have bU: "Suc (bits ?U) \<le> 2 * bits n + 4" using b4 by linarith
  have kU: "max 1 (bits (bits n - 1)) \<le> max 1 (bits (bits ?U - 1))"
    by (intro max.mono order_refl bits_mono diff_le_mono) (rule nU)
  have rate: "band_rate ?U \<le> 2^19 * real (2 * bits n + 4)^2 / real (max 1 (bits (bits n - 1)))"
  proof -
    have "band_rate ?U \<le> 2^19 * real (Suc (bits ?U))^2 / real (max 1 (bits (bits ?U - 1)))" by (rule band_rate_le)
    also have "\<dots> \<le> 2^19 * real (2 * bits n + 4)^2 / real (max 1 (bits (bits n - 1)))"
    proof (rule frac_le)
      show "0 \<le> 2^19 * real (2 * bits n + 4)^2" by simp
      have "real (Suc (bits ?U))^2 \<le> real (2 * bits n + 4)^2"
        by (rule power_mono) (use bU in \<open>simp_all only: of_nat_le_iff of_nat_0_le_iff\<close>)
      then show "2^19 * real (Suc (bits ?U))^2 \<le> 2^19 * real (2 * bits n + 4)^2" by simp
      show "0 < real (max 1 (bits (bits n - 1)))" by simp
      show "real (max 1 (bits (bits n - 1))) \<le> real (max 1 (bits (bits ?U - 1)))" using kU by (simp only: of_nat_le_iff)
    qed
    finally show ?thesis .
  qed
  have bill: "band_bill ?V \<le> 3 * 2^44 * real ?V * real (2 * bits n + 4)^2 / real (max 1 (bits (bits n - 1)))"
  proof -
    have "band_bill ?V = 3 * 2^25 * real ?V * band_rate ?V" by (rule band_bill_rate)
    also have "\<dots> \<le> 3 * 2^25 * real ?V * band_rate ?U" by (rule mult_left_mono[OF band_rate_mono[OF VU]]) simp
    also have "\<dots> \<le> 3 * 2^25 * real ?V * (2^19 * real (2 * bits n + 4)^2 / real (max 1 (bits (bits n - 1))))"
      by (rule mult_left_mono[OF rate]) simp
    also have "\<dots> = 3 * 2^44 * real ?V * real (2 * bits n + 4)^2 / real (max 1 (bits (bits n - 1)))" by simp
    finally show ?thesis .
  qed
  have X0: "0 \<le> log 2 (real n * real W) + 3"
  proof -
    have "real 1 * real 1 \<le> real n * real W" by (intro mult_mono) (simp_all only: of_nat_le_iff n W of_nat_0_le_iff)
    then show ?thesis by simp
  qed
  show ?thesis unfolding public_bound_def
    using mult_left_mono[OF add_right_mono[OF mult_left_mono[OF bill]] X0, of 2740 "real (47 * min m (n * n) + 61)"]
    by simp
qed

text \<open>The RAM program meets the public contract of \<open>band_public\<close> within \<open>public_bound\<close> steps.\<close>

corollary rpublic_correct:
  "(\<exists>r. tval (rpublic n A s) = Some r) \<longleftrightarrow> word_input n A s"
  "tval (rpublic n A s) = Some r \<Longrightarrow> word_result n A s r"
  "word_input n A s \<Longrightarrow> real (ttime (rpublic n A s)) \<le> public_bound n (length A) (weight_bound A)"
  using band_public_correct[of n A s] rpublic_spec[of n A s] by auto

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms rpublic_correct rpublic_spec public_bound_explicit}) then ()
  else error "The public RAM theorems depend on an oracle"
\<close>

end
