section \<open>The scaling loop of the band solver, step by step\<close>
theory Scale_RAM
  imports Band_RAM "Mikan_Band.Band_Cost"
begin

text \<open>
  The loop of \<open>word_scaling.run\<close> with the band oracle: each round computes the capped costs
  of all edges from a weight table by edge id, checks them, runs one scale (\<open>Band_RAM\<close>) and
  doubles the potential. A round costs one scale plus \<open>O(m + N)\<close>, and the loop makes at
  most \<open>J \<le> lg(NW) + 3\<close> rounds. The powers of two a round needs are one shift each: they are
  stored values, so \<open>Public_Mag\<close> bounds them with the rest.

  The band program of a round takes its cost function \<open>c\<close> only through the list
  \<open>costs c\<close>, which the round has just written; the oracle likewise reads \<open>c\<close> only through
  \<open>costs c\<close> (\<open>band_correct_costs\<close>).
\<close>

context word_rows
begin

lemma band_shape_at_costs: "costs c1 = costs c2 \<Longrightarrow> band_shape_at c1 = band_shape_at c2"
  by (intro ext) (simp add: band_shape_at_def)

lemma band_correct_costs: "costs c1 = costs c2 \<Longrightarrow> band_correct c1 = band_correct c2"
proof -
  assume h: "costs c1 = costs c2"
  have s: "band_shape_at c1 = band_shape_at c2" by (rule band_shape_at_costs[OF h])
  show ?thesis unfolding band_correct_def h s ..
qed

lemma costs_cong: "(\<And>i. i < length ef \<Longrightarrow> c1 (ef ! i) (et ! i) = c2 (ef ! i) (et ! i)) \<Longrightarrow> costs c1 = costs c2"
  unfolding costs_def by simp

lemma ends_lt: "i < length ef \<Longrightarrow> ef ! i < N \<and> et ! i < N"
  using present[of i True] present[of i False] by (simp add: Let_def)

end

text \<open>The check that every input arc \<open>(u, v, z)\<close> has \<open>0 \<le> a z + 2\<close> walks the rows: one step
  per vertex and a pass over its out-edges.\<close>

function tcheck_rows :: "int \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool tick" where
  "tcheck_rows a ss ws u n = (if u < n then do {
       bad \<leftarrow> texr 4 (\<lambda>e. a * ws ! e + 2 < 0) (ss ! u) (ss ! Suc u);
       r \<leftarrow> tcheck_rows a ss ws (Suc u) n;
       step 0 (\<not> bad \<and> r) }
     else step 1 True)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(a, ss, ws, u, n). n - u)") auto

declare tcheck_rows.simps [simp del]

lemma tcheck_rows_eq: "tcheck_rows a ss ws u n =
    step (sum_list (map (\<lambda>x. 4 * length (out_edges ss x) + 1) [u..<n]) + 1)
      (list_all (\<lambda>x. list_all (\<lambda>e. 0 \<le> a * ws ! e + 2) (out_edges ss x)) [u..<n])"
proof (induction "n - u" arbitrary: u)
  case 0
  then have nu: "\<not> u < n" and e: "[u..<n] = []" by simp_all
  show ?case by (subst tcheck_rows.simps) (rule tick_eqI; simp add: nu e)
next
  case (Suc k)
  then have i: "u < n" and k: "n - Suc u = k" by simp_all
  have up: "[u..<n] = u # [Suc u..<n]" using i by (rule upt_conv_Cons)
  have IH: "tcheck_rows a ss ws (Suc u) n =
      step (sum_list (map (\<lambda>x. 4 * length (out_edges ss x) + 1) [Suc u..<n]) + 1)
        (list_all (\<lambda>x. list_all (\<lambda>e. 0 \<le> a * ws ! e + 2) (out_edges ss x)) [Suc u..<n])"
    using Suc.hyps(1)[OF k[symmetric]] .
  have t: "texr 4 (\<lambda>e. a * ws ! e + 2 < 0) (ss ! u) (ss ! Suc u) =
      step (4 * length (out_edges ss u) + 1) (\<not> list_all (\<lambda>e. 0 \<le> a * ws ! e + 2) (out_edges ss u))"
    unfolding texr_eq by (rule tick_eqI) (auto simp: out_edges_def list_all_iff not_le)
  show ?case unfolding tcheck_rows.simps[of a ss ws u n] if_P[OF i] t IH by (rule tick_eqI; simp add: up)
qed

lemma sum_rows: "sum_list (map (\<lambda>x. 4 * f x + 1) [0..<n]) = 4 * sum_list (map f [0..<n]) + (n::nat)"
  by (induction n) (simp_all add: algebra_simps)

text \<open>Besides the band values of \<open>Band_RAM\<close>, the loop reads the saved bits \<open>sv\<close>, the shift
  \<open>sb = H - sv\<close> and the number of rounds \<open>Jv = bits W + sb\<close> as stored values.\<close>

locale band_scaling_ram = staged_sssp N st to eid ef et W raw w T + RK: nat_keys r k kw lt
  for N st to eid ef et W raw w T r k kw lt +
  fixes btab :: "nat list" and Tm :: nat and wid :: "int list"
    and ms :: "nat list" and vo bL bb sv sb Jv :: nat
  assumes cap_w: "N < 2^kw" and btab: "\<And>x. x \<le> Tm \<Longrightarrow> btab ! x = bits x" and Tm: "volume \<le> Tm"
    and rk: "r = Discrete.sqrt kw + 1" "k = Discrete.sqrt kw + 1" and kwL: "kw \<le> bandL"
    and wid: "length wid = length ef" "\<And>i. i < length ef \<Longrightarrow> wid ! i = w (ef ! i) (et ! i)"
    and ms: "masses = ms" and vo: "sum ((!) ms) V = vo" and bL: "band_levels vo = bL" and bb: "band_bits vo = bb"
    and sv: "H.G.saved = sv" and sb: "Suc (bits N) - sv = sb" and Jv: "bits W + sb = Jv"
begin

sublocale Sb: word_scaling V H.G.E w W H.G.saved band_tagged
proof
  show "finite V" by simp
  show "H.G.E\<subseteq>V\<times>V" using H.G.arcs by fastforce
  show "H.G.saved\<le>Suc(bits(card V))" using H.G.certified_bits(1) by simp
  show "0<card V" using npos by simp
  show "0<W" by (rule H.G.wpos)
  show "-int W\<le>w u v" if "(u,v)\<in>H.G.E" for u v using H.G.arcs[of u v "w u v"] that by simp
  show "\<And>c h t. band_tagged c=(Some h,t) \<Longrightarrow> feasible H.G.E c V h" by (rule band_sound)
  show "\<And>c. restricted H.G.E c \<Longrightarrow> (\<And>u v. (u,v)\<in>H.G.E \<Longrightarrow> -2\<le>c u v) \<Longrightarrow> fst(band_tagged c)\<noteq>None"
    by (rule band_complete)
qed

lemma word_at:
  assumes "\<And>u v. (u, v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "band_word_ram N st to eid ef et r k kw lt c (costs c) ms vo bL bb btab Tm"
proof (rule band_word_ram.intro[OF word_rows_axioms RK.nat_keys_axioms], rule band_word_ram_axioms.intro)
  show "\<And>u v. (u, v) \<in> edges \<Longrightarrow> -2 \<le> c u v" by (rule assms)
  show "costs c = costs c" ..
  show "masses = ms" by (rule ms)
  show "sum ((!) ms) V = vo" by (rule vo)
  show "band_levels vo = bL" by (rule bL)
  show "band_bits vo = bb" by (rule bb)
  show "N < 2^kw" by (rule cap_w)
  show "\<And>x. x \<le> Tm \<Longrightarrow> btab ! x = bits x" by (rule btab)
  show "volume \<le> Tm" by (rule Tm)
qed

text \<open>The stored shift and round count are the ones of \<open>word_scaling\<close>.\<close>

abbreviation "sh \<equiv> sb"

lemma shE: "Sb.shift_bits = sb" using sv sb by simp
lemma sbH: "H.G.H - H.G.saved = sb" using sv sb by simp
lemma JE: "Sb.J = Jv" using shE Jv by simp
lemma aE: "H.G.a = (2::int) ^ sb" unfolding sbH ..
abbreviation "price q \<equiv> map q [0..<N]"
abbreviation "bill \<equiv> 3 * 2^25 * real volume * real bandL^2 / real bandb"

text \<open>One band scale on the cost list \<open>cs\<close> of the round.\<close>

definition band_call :: "int list \<Rightarrow> _" where
  "band_call cs = band_word_ram.bscale N st to eid r k lt cs ms vo bL bb btab"

lemma band_call:
  assumes "\<And>u v. (u, v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
  shows "fst (tval (band_call (costs c))) = band_solve c"
    "real (ttime (band_call (costs c))) \<le> 2740 * bill + real (13 * N + 8 * 2^kw + 14)"
proof -
  interpret Bw: band_word_ram N st to eid ef et r k kw lt c "costs c" ms vo bL bb btab Tm by (rule word_at[OF assms])
  note S = Bw.band_scale_ram_sqrt[OF rk kwL]
  show "fst (tval (band_call (costs c))) = band_solve c" using S(1) unfolding band_call_def by simp
  show "real (ttime (band_call (costs c))) \<le> 2740 * bill + real (13 * N + 8 * 2^kw + 14)" using S(2) unfolding band_call_def by simp
qed

text \<open>A round computes the capped costs edge by edge and checks them in a second pass; the new
  potential is written vertex by vertex. \<open>rrun_Suc\<close> states a round with each pass as one step.\<close>

primrec rrun :: "nat \<Rightarrow> int list \<Rightarrow> int list option tick" where
  "rrun 0 q = tret (Some q)"
| "rrun (Suc j) q = do {
     a1 \<leftarrow> step 1 ((2::int) ^ sh);
     a2 \<leftarrow> step 1 ((2::int) ^ j);
     cs \<leftarrow> tupt 11 (\<lambda>i. min (4 * int N + 4) (wid ! i * a1 div a2 + 2 + 2 * q ! (ef ! i) - 2 * q ! (et ! i))) 0 (length ef);
     ok \<leftarrow> tall 1 (\<lambda>z. -2 \<le> z) cs;
     if \<not> ok then tret None else do {
       b \<leftarrow> band_call cs;
       (case fst b of NegCycle \<Rightarrow> tret None
        | Return ys \<Rightarrow> do {
            q' \<leftarrow> tupt 2 (\<lambda>v. 2 * q ! v + ys ! v) 0 N;
            rrun j q' }) } }"

declare rrun.simps(2)[simp del]

lemma rrun_Suc: "rrun (Suc j) q = do {
     a1 \<leftarrow> step 1 ((2::int) ^ sh);
     a2 \<leftarrow> step 1 ((2::int) ^ j);
     cs \<leftarrow> step (12 * length ef + 1)
       (map (\<lambda>i. min (4 * int N + 4) (wid ! i * a1 div a2 + 2 + 2 * q ! (ef ! i) - 2 * q ! (et ! i))) [0..<length ef]);
     ok \<leftarrow> step (length ef + 1) (list_all (\<lambda>z. -2 \<le> z) cs);
     if \<not> ok then tret None else do {
       b \<leftarrow> band_call cs;
       (case fst b of NegCycle \<Rightarrow> tret None
        | Return ys \<Rightarrow> do {
            q' \<leftarrow> step (3 * N + 1) (map (\<lambda>v. 2 * q ! v + ys ! v) [0..<N]);
            rrun j q' }) } }"
proof -
  have e1: "\<And>g. tupt 11 g 0 (length ef) = step (12 * length ef + 1) (map g [0..<length ef])" by (simp add: tupt_eq)
  have e2: "\<And>g. tupt 2 g 0 N = step (3 * N + 1) (map g [0..<N])" by (simp add: tupt_eq)
  show ?thesis unfolding rrun.simps(2) e1 e2 by (intro tbind_cong refl) (simp add: tall_eq)
qed

lemma capped_costs: "map (\<lambda>i. min (4 * int N + 4) (wid ! i * 2 ^ sh div 2 ^ j + 2 + 2 * q ! (ef ! i) - 2 * q ! (et ! i))) [0..<length ef]
    = costs (Sb.capped j ((!) q))"
  unfolding costs_def shE[symmetric] by (rule map_cong[OF refl]) (simp add: Sb.capped_def wid)

lemma run_cong:
  "(\<And>v. v < N \<Longrightarrow> p1 v = p2 v) \<Longrightarrow>
    map_option price (fst (Sb.run j p1)) = map_option price (fst (Sb.run j p2)) \<and>
    length (Sb.visited_costs j p1) = length (Sb.visited_costs j p2)"
  proof (induction j arbitrary: p1 p2)
  case 0 then show ?case by simp
next
  case (Suc j)
  have cc: "costs (Sb.capped j p1) = costs (Sb.capped j p2)"
  proof (rule costs_cong)
    fix i assume i: "i < length ef"
    have "ef ! i < N" "et ! i < N" using ends_lt[OF i] by simp_all
    then show "Sb.capped j p1 (ef ! i) (et ! i) = Sb.capped j p2 (ef ! i) (et ! i)"
      unfolding Sb.capped_def using Suc.prems by simp
  qed
  have bc: "band_correct (Sb.capped j p1) = band_correct (Sb.capped j p2)" by (rule band_correct_costs[OF cc])
  show ?case
  proof (cases "band_correct (Sb.capped j p2)")
    case None then show ?thesis using bc by (simp add: Let_def)
  next
    case (Some h)
    have "map_option price (fst (Sb.run j (\<lambda>u. 2 * p1 u + h u))) = map_option price (fst (Sb.run j (\<lambda>u. 2 * p2 u + h u))) \<and>
        length (Sb.visited_costs j (\<lambda>u. 2 * p1 u + h u)) = length (Sb.visited_costs j (\<lambda>u. 2 * p2 u + h u))"
      by (rule Suc.IH) (use Suc.prems in simp)
    then show ?thesis using bc Some by (simp add: Let_def case_prod_unfold)
  qed
qed


lemma mult_succ: "(b::real) + x * b = (x + 1) * b" by (simp add: algebra_simps)

theorem rrun_spec:
  "length q = N \<Longrightarrow> j \<le> jm \<Longrightarrow>
   tval (rrun j q) = map_option price (fst (Sb.run j ((!) q))) \<and>
   real (ttime (rrun j q)) \<le> real (length (Sb.visited_costs j ((!) q))) *
     (2740 * bill + real (16 * N + 8 * 2^kw + 13 * length ef + 25))"
proof (induction j arbitrary: q)
  case 0
  have "map ((!) q) [0..<N] = q" using 0 map_nth[of q] by simp
  then show ?case by simp
next
  case (Suc j)
  let ?c = "Sb.capped j ((!) q)"
  let ?B = "2740 * bill + real (16 * N + 8 * 2^kw + 13 * length ef + 25)"
  let ?q' = "\<lambda>ys. map (\<lambda>v. 2 * q ! v + ys ! v) [0..<N]"
  have bpos: "0 \<le> bill" by (simp del: of_nat_sum)
  have tv: "tval (rrun (Suc j) q) = (if list_all (\<lambda>z. -2 \<le> z) (costs ?c) then
      (case fst (tval (band_call (costs ?c))) of NegCycle \<Rightarrow> None | Return ys \<Rightarrow> tval (rrun j (?q' ys))) else None)"
    by (simp only: rrun_Suc tick_simps capped_costs) (simp split: mresult.split)
  have tt: "ttime (rrun (Suc j) q) = 1 + 1 + (12 * length ef + 1) + (length ef + 1) +
      (if list_all (\<lambda>z. -2 \<le> z) (costs ?c) then ttime (band_call (costs ?c)) +
        (case fst (tval (band_call (costs ?c))) of NegCycle \<Rightarrow> 0 | Return ys \<Rightarrow> (3 * N + 1) + ttime (rrun j (?q' ys))) else 0)"
    by (simp only: rrun_Suc tick_simps capped_costs) (simp split: mresult.split)
  have vis: "length (Sb.visited_costs (Suc j) ((!) q)) = Suc (case band_correct ?c of None \<Rightarrow> 0
      | Some h \<Rightarrow> length (Sb.visited_costs j (\<lambda>v. 2 * q ! v + h v)))"
    by (simp add: Let_def split: option.split)
  have run: "fst (Sb.run (Suc j) ((!) q)) = (case band_correct ?c of None \<Rightarrow> None
      | Some h \<Rightarrow> fst (Sb.run j (\<lambda>u. 2 * q ! u + h u)))"
    by (simp add: case_prod_unfold split: option.split)
  have base: "real (1 + 1 + (12 * length ef + 1) + (length ef + 1)) + (2740 * bill + real (13 * N + 8 * 2^kw + 14)) +
      real (3 * N + 1) \<le> ?B" using Suc.prems(2) by simp
  show ?case
  proof (cases "list_all (\<lambda>z. -2 \<le> z) (costs ?c)")
    case False
    have bc: "band_correct ?c = None" using False by (simp add: band_correct_def)
    have t1: "ttime (rrun (Suc j) q) = 1 + 1 + (12 * length ef + 1) + (length ef + 1)" using tt False by simp
    have t2: "ttime (rrun (Suc j) q) \<le> 16 * N + 8 * 2^kw + 13 * length ef + 25" using t1 Suc.prems(2) by linarith
    have "real (ttime (rrun (Suc j) q)) \<le> real (16 * N + 8 * 2^kw + 13 * length ef + 25)" using t2 by (simp only: of_nat_le_iff)
    then have "real (ttime (rrun (Suc j) q)) \<le> ?B" using bpos by linarith
    then show ?thesis using tv False run vis bc by simp
  next
    case True
    have low: "\<And>u v. (u, v) \<in> edges \<Longrightarrow> -2 \<le> ?c u v" using True checked_costs by blast
    have BC1: "fst (tval (band_call (costs ?c))) = band_solve ?c" by (rule band_call(1)) (rule low)
    have BC2: "real (ttime (band_call (costs ?c))) \<le> 2740 * bill + real (13 * N + 8 * 2^kw + 14)" by (rule band_call(2)) (rule low)
    note BC = BC1 BC2
    have bc: "band_correct ?c = map_option (!) (done_labels (band_solve ?c))" using True by (simp add: band_correct_def)
    show ?thesis
    proof (cases "band_solve ?c")
      case NegCycle
      have t1: "ttime (rrun (Suc j) q) = (1 + 1 + (12 * length ef + 1) + (length ef + 1)) + ttime (band_call (costs ?c))"
        using tt True BC(1) NegCycle by simp
      have n1: "(1 + 1 + (12 * length ef + 1) + (length ef + 1)) + (13 * N + 8 * 2^kw + 14) \<le>
          16 * N + 8 * 2^kw + 13 * length ef + 25" using Suc.prems(2) by linarith
      have r1: "real (ttime (rrun (Suc j) q)) = real (1 + 1 + (12 * length ef + 1) + (length ef + 1)) + real (ttime (band_call (costs ?c)))"
        unfolding t1 by (simp only: of_nat_add)
      have r2: "real (1 + 1 + (12 * length ef + 1) + (length ef + 1)) + real (13 * N + 8 * 2^kw + 14) \<le>
          real (16 * N + 8 * 2^kw + 13 * length ef + 25)" using n1 by (simp only: of_nat_add[symmetric] of_nat_le_iff)
      have "real (ttime (rrun (Suc j) q)) \<le> ?B" using r1 r2 BC(2) by linarith
      then show ?thesis using tv True run vis bc BC(1) NegCycle by simp
    next
      case (Return ys)
      have lq: "length (?q' ys) = N" by simp
      note IH = Suc.IH[OF lq] Suc.prems(2)
      have ih: "tval (rrun j (?q' ys)) = map_option price (fst (Sb.run j ((!) (?q' ys)))) \<and>
          real (ttime (rrun j (?q' ys))) \<le> real (length (Sb.visited_costs j ((!) (?q' ys)))) * ?B"
        using Suc.IH[OF lq] Suc.prems(2) by simp
      have cg: "map_option price (fst (Sb.run j ((!) (?q' ys)))) = map_option price (fst (Sb.run j (\<lambda>u. 2 * q ! u + ys ! u))) \<and>
          length (Sb.visited_costs j ((!) (?q' ys))) = length (Sb.visited_costs j (\<lambda>u. 2 * q ! u + ys ! u))"
        by (rule run_cong) simp
      have hb: "band_correct ?c = Some ((!) ys)" using bc Return by simp
      have val: "tval (rrun (Suc j) q) = map_option price (fst (Sb.run (Suc j) ((!) q)))"
        using tv True BC(1) Return ih cg run hb by simp
      have "real (ttime (rrun (Suc j) q)) = real (1 + 1 + (12 * length ef + 1) + (length ef + 1)) +
          real (ttime (band_call (costs ?c))) + real (3 * N + 1) + real (ttime (rrun j (?q' ys)))"
        using tt True BC(1) Return by simp
      also have "\<dots> \<le> ?B + real (length (Sb.visited_costs j ((!) (?q' ys)))) * ?B" using BC(2) base ih by linarith
      also have "\<dots> = real (length (Sb.visited_costs (Suc j) ((!) q))) * ?B"
      proof -
        have e: "real (length (Sb.visited_costs (Suc j) ((!) q))) = real (length (Sb.visited_costs j ((!) (?q' ys)))) + 1"
          using vis hb cg by simp
        show ?thesis unfolding e by (rule mult_succ)
      qed
      finally show ?thesis using val by simp
    qed
  qed
qed


lemma input_check: "tcheck_rows a (st True) raw 0 N =
    step (4 * length H.input + N + 1) (list_all (\<lambda>(u, v, z). 0 \<le> a * z + 2) H.input)"
proof -
  have l: "length H.input = sum_list (map (\<lambda>x. length (out_edges (st True) x)) [0..<N])"
    by (simp add: arcs_def length_concat comp_def)
  have s: "sum_list (map (\<lambda>x. 4 * length (out_edges (st True) x) + 1) [0..<N]) = 4 * length H.input + N"
    unfolding l by (rule sum_rows)
  have v: "list_all (\<lambda>x. list_all (\<lambda>e. 0 \<le> a * raw ! e + 2) (out_edges (st True) x)) [0..<N] =
      list_all (\<lambda>(u, v, z). 0 \<le> a * z + 2) H.input"
    by (auto simp: arcs_def list_all_iff)
  show ?thesis unfolding tcheck_rows_eq s v ..
qed

definition rresult :: "int list option tick" where
  rresult_flat: "rresult = do {
     a \<leftarrow> step 1 ((2::int) ^ sb);
     ok \<leftarrow> tcheck_rows a (st True) raw 0 N;
     if ok then do { z \<leftarrow> step (N + 1) (replicate N 0); tret (Some z) }
     else do { j \<leftarrow> step 1 Jv; q0 \<leftarrow> step (N + 1) (replicate N 0); rrun j q0 } }"

lemma rresult_def: "rresult = do {
     a \<leftarrow> step 1 ((2::int) ^ sb);
     ok \<leftarrow> step (4 * length H.input + N + 1) (list_all (\<lambda>(u, v, z). 0 \<le> a * z + 2) H.input);
     if ok then step (N + 1) (Some (replicate N 0))
     else do { j \<leftarrow> step 1 Jv; q0 \<leftarrow> step (N + 1) (replicate N 0); rrun j q0 } }"
proof -
  have z: "do { z \<leftarrow> step (N + 1) (replicate N (0::int)); tret (Some z) } = step (N + 1) (Some (replicate N 0))"
    by (rule tick_eqI) simp_all
  show ?thesis unfolding rresult_flat input_check z by (rule refl)
qed

text \<open>The scaling loop on the RAM: it returns the potential of \<open>compact_integer_graph.result\<close> with
  the band oracle, in at most \<open>lg(NW) + 3 - saved\<close> rounds of one band scale plus
  \<open>O(m + N + 2\<^sup>w)\<close> each.\<close>

theorem rresult_spec:
  shows "tval rresult = map_option price (fst (H.G.result band_tagged))"
    "real (ttime rresult) \<le> (log 2 (real N * real W) + 3 - real H.G.saved) *
       (2740 * bill + real (16 * N + 8 * 2^kw + 13 * length ef + 25)) + real (4 * length H.input + 2 * N + 4)"
proof -
  let ?B = "2740 * bill + real (16 * N + 8 * 2^kw + 13 * length ef + 25)"
  have bpos: "0 \<le> bill" by (simp del: of_nat_sum)
  have Bpos: "0 \<le> ?B" using bpos by simp
  have z: "\<And>v. v < N \<Longrightarrow> replicate N (0::int) ! v = (\<lambda>_. 0) v" by simp
  note R = rrun_spec[of "replicate N 0" Sb.J Sb.J, OF length_replicate order_refl, unfolded JE]
  note C = run_cong[of "(!) (replicate N 0)" "\<lambda>_. 0" Sb.J, OF z, unfolded JE]
  have tv: "tval rresult = (if \<forall>(u, v, z)\<in>set H.input. 0 \<le> H.G.a * z + 2 then Some (replicate N 0) else tval (rrun Jv (replicate N 0)))"
    unfolding rresult_def aE by (simp add: list_all_iff)
  have tt: "ttime rresult = 1 + (4 * length H.input + N + 1) +
      (if \<forall>(u, v, z)\<in>set H.input. 0 \<le> H.G.a * z + 2 then N + 1 else 1 + (N + 1) + ttime (rrun Jv (replicate N 0)))"
    unfolding rresult_def aE by (simp add: list_all_iff)
  have res: "H.G.result band_tagged = (if \<forall>(u, v, z)\<in>set H.input. 0 \<le> H.G.a * z + 2 then (Some (\<lambda>_. 0), [])
      else Sb.run Sb.J (\<lambda>_. 0))"
  proof -
    have rd: "H.G.result band_tagged = (if \<forall>(u, v, z)\<in>set H.input. 0 \<le> H.G.a * z + 2 then (Some (\<lambda>_. 0), [])
        else Sb.run (bits W + (H.G.H - H.G.saved)) (\<lambda>_. 0))"
      by (rule H.G.result_def; (rule band_sound | rule band_complete | assumption)+)
    show ?thesis unfolding rd JE sbH Jv by simp
  qed
  show "tval rresult = map_option price (fst (H.G.result band_tagged))"
  proof (cases "\<forall>(u, v, z)\<in>set H.input. 0 \<le> H.G.a * z + 2")
    case True
    show ?thesis unfolding res tv JE if_P[OF True] by (simp add: map_replicate_const)
  next
    case False
    show ?thesis unfolding res tv JE if_not_P[OF False] using R C by simp
  qed
  have vis: "real (length (Sb.visited_costs Jv (\<lambda>_. 0))) \<le> log 2 (real N * real W) + 3 - real H.G.saved"
  proof -
    have "length (Sb.visited_costs Sb.J (\<lambda>_. 0)) \<le> Sb.J" using Sb.visited_scales[OF Sb.first_scale] by blast
    then have "real (length (Sb.visited_costs Sb.J (\<lambda>_. 0))) \<le> real Sb.J" by (simp only: of_nat_le_iff)
    also have "\<dots> \<le> log 2 (real N * real W) + 3 - real H.G.saved" using Sb.rounds_log by simp
    finally show ?thesis unfolding JE .
  qed
  have loop: "real (ttime (rrun Jv (replicate N 0))) \<le> (log 2 (real N * real W) + 3 - real H.G.saved) * ?B"
  proof -
    have "real (ttime (rrun Jv (replicate N 0))) \<le> real (length (Sb.visited_costs Jv (\<lambda>_. 0))) * ?B" using R C by simp
    also have "\<dots> \<le> (log 2 (real N * real W) + 3 - real H.G.saved) * ?B" by (rule mult_right_mono[OF vis Bpos])
    finally show ?thesis .
  qed
  have lpos: "0 \<le> (log 2 (real N * real W) + 3 - real H.G.saved) * ?B"
    using vis Bpos by (intro mult_nonneg_nonneg) linarith+
  show "real (ttime rresult) \<le> (log 2 (real N * real W) + 3 - real H.G.saved) * ?B + real (4 * length H.input + 2 * N + 4)"
  proof (cases "\<forall>(u, v, z)\<in>set H.input. 0 \<le> H.G.a * z + 2")
    case True
    have "ttime rresult \<le> 4 * length H.input + 2 * N + 4" using tt True by simp
    then have "real (ttime rresult) \<le> real (4 * length H.input + 2 * N + 4)" by (simp only: of_nat_le_iff)
    then show ?thesis using lpos by linarith
  next
    case False
    have "ttime rresult \<le> (4 * length H.input + 2 * N + 4) + ttime (rrun Jv (replicate N 0))"
      using tt False by simp
    then have "real (ttime rresult) \<le> real (4 * length H.input + 2 * N + 4) + real (ttime (rrun Jv (replicate N 0)))"
      by (simp only: of_nat_le_iff of_nat_add[symmetric])
    then show ?thesis using loop by linarith
  qed
qed

end

end
