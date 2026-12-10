section \<open>The heavy node, step by step\<close>
theory Heavy_RAM
  imports Collect_RAM
begin

text \<open>When a center has large balls on both sides, the node is cut around it by the two full
  searches of the piece. \<open>heavy_pick\<close> picks the shell of each search: first a block of
  shells whose mass is at most \<open>T / H\<close>, then a thin shell inside it. Both are scans for the
  first index where the mass between two radii stays below a threshold. A cursor walks the
  records once per scan; a failed test means the mass grew, so the cursor passed a record.
  Each scan takes \<open>O(q + 1)\<close> steps on \<open>q\<close> records, however many indices it scans.\<close>

subsection \<open>Nodes with sorted vertex lists\<close>

text \<open>A node of \<open>Band_Execution\<close> with every set given as a strictly increasing list, which
  is how the solver orders a set.\<close>

datatype rnode = RNode "nat list" "(nat list \<times> nat) list" nat nat "(nat option \<times> nat list) list" nat nat

instantiation rnode :: mag begin
fun mag_rnode :: "rnode \<Rightarrow> nat" where
  "mag_rnode (RNode P ks t bi outs w bo) = max (max (mag P) (mag ks)) (max (max t bi) (max (mag outs) (max w bo)))"
instance ..
end

definition nabs :: "rnode \<Rightarrow> band_node" where
  "nabs x = (case x of RNode P ks t bi outs w bo \<Rightarrow>
     Band_Node (set P) (map (\<lambda>(l, e). (set l, e)) ks) t bi (map (\<lambda>(q, l). (q, set l)) outs) w bo)"

definition nsorted :: "rnode \<Rightarrow> bool" where
  "nsorted x = (case x of RNode P ks t bi outs w bo \<Rightarrow> sorted_wrt (<) P \<and>
     (\<forall>z \<in> set ks. sorted_wrt (<) (fst z)) \<and> (\<forall>z \<in> set outs. sorted_wrt (<) (snd z)))"

lemma fold_mark:
  "length ua = n \<Longrightarrow> set vs \<subseteq> {..<n} \<Longrightarrow> length (fold (\<lambda>v a. a[v := x]) vs ua) = n \<and>
    (\<forall>u<n. fold (\<lambda>v a. a[v := x]) vs ua ! u = (if u \<in> set vs then x else ua ! u))"
proof (induction vs arbitrary: ua)
  case Nil then show ?case by simp
next
  case (Cons v vs)
  have l: "length (ua[v := x]) = n" "set vs \<subseteq> {..<n}" "v < n" using Cons.prems by auto
  note IH = Cons.IH[OF l(1,2)]
  have "fold (\<lambda>v a. a[v := x]) (v # vs) ua ! u = (if u \<in> set (v # vs) then x else ua ! u)" if "u < n" for u
    using IH that l(3) Cons.prems(1) by (cases "u = v") simp_all
  then show ?case using IH by simp
qed

text \<open>The passes over a piece run the loops of \<open>Tick\<close>, one flat step per vertex; each equals
  the single step that charges the whole pass.\<close>

lemma tmark_eq [simp]: "tfoldl 3 (\<lambda>v a. a[v := x]) vs (ua :: bool list) = step (3 * length vs + 1) (fold (\<lambda>v a. a[v := x]) vs ua)"
  by (rule tfoldl_eq) simp

lemma tsum0_eq [simp]: "Tick.tsum 2 g xs 0 = step (2 * length xs + 1) (sum_list (map g xs))"
  using tsum_eq[of 2 g xs 0] by simp

lemma tfilter8_eq [simp]: "tfilter 7 P xs = step (8 * length xs + 1) (filter P xs)"
  using tfilter_eq[of 7 P xs] by simp

lemma tfilter12_eq [simp]: "tfilter 11 P xs = step (12 * length xs + 1) (filter P xs)"
  using tfilter_eq[of 11 P xs] by simp

subsection \<open>Scanning for a small step of mass\<close>

lemma cnt_grows:
  assumes "rr \<le> rr'" "prefix_weight mass ps rr < prefix_weight mass ps rr'"
  shows "cnt ps rr < cnt ps rr'"
  using cnt_mono[OF assms(1), of ps] weight_grows_count[of ps rr rr' mass] assms(2)
  by (cases "cnt ps rr = cnt ps rr'") simp_all

definition gbody :: "nat list \<Rightarrow> helem list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow>
    nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat option) tick" where
  "gbody mass ps \<rho> \<theta> x = (case x of (i, p, s, res) \<Rightarrow> do {
     rr \<leftarrow> step 8 (\<rho> (Suc i));
     cu \<leftarrow> adv mass ps rr (p, s);
     hit \<leftarrow> step 4 (snd cu - s \<le> \<theta>);
     if hit then step 1 (i, fst cu, snd cu, Some i) else step 1 (Suc i, fst cu, snd cu, None) })"

definition gpass :: "nat list \<Rightarrow> helem list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> (nat \<times> nat \<times> nat \<times> nat option) tick" where
  "gpass mass ps \<rho> \<theta> e = twhile 3 (\<lambda>(i, p, s, res). res = None \<and> i < e) (gbody mass ps \<rho> \<theta>)"

definition GI :: "nat list \<Rightarrow> helem list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    nat \<times> nat \<times> nat \<times> nat option \<Rightarrow> bool" where
  "GI mass ps \<rho> \<theta> a e x = (case x of (i, p, s, res) \<Rightarrow> p \<le> length ps \<and> a \<le> i \<and>
     (\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> prefix_weight mass ps (\<rho> (Suc j)) - prefix_weight mass ps (\<rho> j) \<le> \<theta>) \<and>
     (res = None \<longrightarrow> i \<le> e \<and> p = cnt ps (\<rho> i) \<and> s = prefix_weight mass ps (\<rho> i)) \<and>
     (\<forall>j. res = Some j \<longrightarrow> j = i \<and> i < e \<and> prefix_weight mass ps (\<rho> (Suc i)) - prefix_weight mass ps (\<rho> i) \<le> \<theta>))"

lemma gpass_spec:
  fixes mass :: "nat list" and ps :: "helem list"
  assumes mono: "\<And>i. \<rho> i \<le> \<rho> (Suc i)" and ae: "a \<le> e"
    and p0: "p0 = cnt ps (\<rho> a)" and s0: "s0 = prefix_weight mass ps (\<rho> a)"
  shows "snd (snd (snd (tval (gpass mass ps \<rho> \<theta> e (a, p0, s0, None))))) =
      List.find (\<lambda>i. prefix_weight mass ps (\<rho> (Suc i)) - prefix_weight mass ps (\<rho> i) \<le> \<theta>) [a..<e]"
    "ttime (gpass mass ps \<rho> \<theta> e (a, p0, s0, None)) \<le> 40 * length ps + 43"
proof -
  let ?x0 = "(a, p0, s0, None :: nat option)"
  let ?q = "length ps"
  let ?wt = "\<lambda>i. prefix_weight mass ps (\<rho> i)" and ?ct = "\<lambda>i. cnt ps (\<rho> i)"
  let ?t = "\<lambda>i. ?wt (Suc i) - ?wt i \<le> \<theta>"
  define \<Phi> where "\<Phi> = (\<lambda>x::nat \<times> nat \<times> nat \<times> nat option. case x of (i, p, s, res) \<Rightarrow>
    40 * int ?q - 40 * int p + (if res = None then 40 else 0))"
  define \<mu> where "\<mu> = (\<lambda>x::nat \<times> nat \<times> nat \<times> nat option. case x of (i, p, s, res) \<Rightarrow> (e - i) + (if res = None then 1 else 0))"
  let ?b = "\<lambda>(i, p, s, res). res = None \<and> i < e"
  let ?I = "GI mass ps \<rho> \<theta> a e"
  have body: "?I (tval (gbody mass ps \<rho> \<theta> x)) \<and> \<mu> (tval (gbody mass ps \<rho> \<theta> x)) < \<mu> x \<and>
      int (ttime (gbody mass ps \<rho> \<theta> x)) + int 3 + \<Phi> (tval (gbody mass ps \<rho> \<theta> x)) \<le> \<Phi> x" if I: "?I x" and live: "?b x" for x
  proof -
    obtain i p s res where x: "x = (i, p, s, res)" by (cases x)
    have rn: "res = None" "i < e" using live by (simp_all add: x)
    have pk: "p = ?ct i" "s = ?wt i" "a \<le> i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> ?t j"
      using I rn by (simp_all add: x GI_def)
    have pc: "p \<le> cnt ps (\<rho> (Suc i))" using pk(1) cnt_mono[OF mono[of i]] by simp
    have sc: "s = vol_pts mass (take p ps)" using pk(1,2) prefix_weight_cnt by simp
    note A = adv_spec[OF pc sc]
    have cu: "tval (adv mass ps (\<rho> (Suc i)) (p, s)) = (?ct (Suc i), ?wt (Suc i))" using A(1) by simp
    have tm: "ttime (gbody mass ps \<rho> \<theta> x) = 13 + ttime (adv mass ps (\<rho> (Suc i)) (p, s))"
      by (simp add: gbody_def x cu)
    have tmb: "ttime (adv mass ps (\<rho> (Suc i)) (p, s)) \<le> 6 * (?ct (Suc i) - p) + 3" using A(2) by simp
    have ql: "?ct (Suc i) \<le> ?q" by (rule cnt_le)
    have t1: "int (ttime (gbody mass ps \<rho> \<theta> x)) = 13 + int (ttime (adv mass ps (\<rho> (Suc i)) (p, s)))" using tm by simp
    have t2: "int (ttime (adv mass ps (\<rho> (Suc i)) (p, s))) \<le> 6 * int (?ct (Suc i)) - 6 * int p + 3"
      using tmb pc by (simp add: of_nat_diff)
    have P0: "\<Phi> x = 40 * int ?q - 40 * int p + 40" by (simp add: x \<Phi>_def rn(1))
    have M0: "\<mu> x = e - i + 1" by (simp add: x \<mu>_def rn(1))
    have i3: "int (3::nat) = 3" by simp
    show ?thesis
    proof (cases "?t i")
      case True
      have v: "tval (gbody mass ps \<rho> \<theta> x) = (i, ?ct (Suc i), ?wt (Suc i), Some i)"
      proof -
        have h: "?wt (Suc i) - s \<le> \<theta>" using True pk(2) by simp
        show ?thesis by (simp add: gbody_def x cu h)
      qed
      have "?I (tval (gbody mass ps \<rho> \<theta> x))" unfolding v GI_def using pk(3,4) rn(2) True ql by simp
      moreover have "\<Phi> (tval (gbody mass ps \<rho> \<theta> x)) = 40 * int ?q - 40 * int (?ct (Suc i))" by (simp add: v \<Phi>_def)
      then have "int (ttime (gbody mass ps \<rho> \<theta> x)) + int 3 + \<Phi> (tval (gbody mass ps \<rho> \<theta> x)) \<le> \<Phi> x"
        using t1 t2 P0 pc i3 by linarith
      moreover have "\<mu> (tval (gbody mass ps \<rho> \<theta> x)) = e - i" by (simp add: v \<mu>_def)
      ultimately show ?thesis using M0 by simp
    next
      case False
      have v: "tval (gbody mass ps \<rho> \<theta> x) = (Suc i, ?ct (Suc i), ?wt (Suc i), None)"
      proof -
        have h: "\<not> ?wt (Suc i) - s \<le> \<theta>" using False pk(2) by simp
        show ?thesis by (simp add: gbody_def x cu h)
      qed
      have grow: "?wt i < ?wt (Suc i)" using False by simp
      have adv1: "p < ?ct (Suc i)" using cnt_grows[OF mono[of i] grow] pk(1) by simp
      have "?I (tval (gbody mass ps \<rho> \<theta> x))" unfolding v GI_def using pk(3,4) rn(2) False ql
        by (simp add: less_Suc_eq)
      moreover have "\<Phi> (tval (gbody mass ps \<rho> \<theta> x)) = 40 * int ?q - 40 * int (?ct (Suc i)) + 40" by (simp add: v \<Phi>_def)
      then have "int (ttime (gbody mass ps \<rho> \<theta> x)) + int 3 + \<Phi> (tval (gbody mass ps \<rho> \<theta> x)) \<le> \<Phi> x"
        using t1 t2 P0 adv1 i3 by linarith
      moreover have "\<mu> (tval (gbody mass ps \<rho> \<theta> x)) = e - Suc i + 1" by (simp add: v \<mu>_def)
      ultimately show ?thesis using M0 rn(2) by simp
    qed
  qed
  have I0: "?I ?x0" using ae by (simp add: GI_def cnt_le p0 s0)
  note W = twhile_rule[where P = ?I and b = ?b and f = "gbody mass ps \<rho> \<theta>" and \<mu> = \<mu> and c = 3 and \<Phi> = \<Phi>, OF I0 body]
  obtain i p s res where ex: "tval (gpass mass ps \<rho> \<theta> e ?x0) = (i, p, s, res)" by (metis prod.exhaust)
  have Ie: "?I (i, p, s, res)" and stop: "\<not> (res = None \<and> i < e)" using W(1,2) ex by (simp_all add: gpass_def)
  show "snd (snd (snd (tval (gpass mass ps \<rho> \<theta> e (a, p0, s0, None))))) = List.find ?t [a..<e]"
  proof (cases res)
    case None
    then have "i = e" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> ?t j" using Ie stop by (simp_all add: GI_def)
    then show ?thesis using ex None by (simp add: find_upt_none)
  next
    case (Some j)
    have "j = i" "a \<le> i" "i < e" "?t i" "\<forall>j. a \<le> j \<longrightarrow> j < i \<longrightarrow> \<not> ?t j"
      using Ie Some by (simp_all add: GI_def)
    then show ?thesis using ex Some by (simp add: find_upt_first)
  qed
  have "int (ttime (gpass mass ps \<rho> \<theta> e ?x0)) + \<Phi> (tval (gpass mass ps \<rho> \<theta> e ?x0)) \<le> \<Phi> ?x0 + 3"
    using W(3) by (simp add: gpass_def)
  moreover have "0 \<le> \<Phi> (tval (gpass mass ps \<rho> \<theta> e ?x0))" using Ie ex by (simp add: \<Phi>_def GI_def)
  moreover have "\<Phi> ?x0 \<le> 40 * int ?q + 40" by (simp add: \<Phi>_def)
  ultimately show "ttime (gpass mass ps \<rho> \<theta> e (a, p0, s0, None)) \<le> 40 * length ps + 43" by linarith
qed

subsection \<open>Positions of records\<close>

text \<open>A zeroed array of length \<open>N\<close> records the position of each vertex of a search, plus one.
  A vertex lies in the first \<open>n\<close> records iff its entry is in \<open>1..n\<close>. Writing and clearing
  the positions take a few steps per record.\<close>

definition posw :: "helem list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "posw ps n pa = fold (\<lambda>i a. a[snd (ps ! i) := Suc i]) [0..<n] pa"

definition posc :: "helem list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "posc ps n pa = fold (\<lambda>i a. a[snd (ps ! i) := 0]) [0..<n] pa"

definition inpos :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "inpos pa n v \<longleftrightarrow> 0 < pa ! v \<and> pa ! v \<le> n"

lemma posw_facts:
  assumes dis: "distinct (map snd ps)" and inN: "\<forall>x \<in> set (map snd ps). x < length pa" and n: "n \<le> length ps"
  shows "length (posw ps n pa) = length pa \<and> (\<forall>i<n. posw ps n pa ! snd (ps ! i) = Suc i) \<and>
    (\<forall>v. v \<notin> set (map snd (take n ps)) \<longrightarrow> posw ps n pa ! v = pa ! v)"
  using n
proof (induction n)
  case 0 then show ?case by (simp add: posw_def)
next
  case (Suc n)
  have n: "n < length ps" using Suc.prems by simp
  note IH = Suc.IH[OF Suc_leD[OF Suc.prems]]
  let ?x = "snd (ps ! n)"
  have e: "posw ps (Suc n) pa = (posw ps n pa)[?x := Suc n]" by (simp add: posw_def)
  have xm: "?x \<in> set (map snd ps)" using nth_mem[OF n] by auto
  have xl: "?x < length (posw ps n pa)" using bspec[OF inN xm] IH by simp
  have ne: "snd (ps ! i) \<noteq> ?x" if "i < n" for i
  proof
    assume "snd (ps ! i) = ?x"
    then have "map snd ps ! i = map snd ps ! n" using that n by simp
    moreover have "i < length (map snd ps)" "n < length (map snd ps)" using that n by simp_all
    ultimately have "i = n" using nth_eq_iff_index_eq[OF dis] by blast
    then show False using that by simp
  qed
  have tk: "set (map snd (take (Suc n) ps)) = Set.insert ?x (set (map snd (take n ps)))"
    using n by (simp add: take_Suc_conv_app_nth)
  have p1: "length ((posw ps n pa)[?x := Suc n]) = length pa" using IH by simp
  have p2: "(posw ps n pa)[?x := Suc n] ! snd (ps ! i) = Suc i" if i: "i < Suc n" for i
  proof (cases "i = n")
    case True then show ?thesis using xl by simp
  next
    case False
    then have "i < n" using i by simp
    then show ?thesis using ne[of i] IH by simp
  qed
  have p3: "(posw ps n pa)[?x := Suc n] ! v = pa ! v" if v: "v \<notin> set (map snd (take (Suc n) ps))" for v
  proof -
    have "v \<noteq> ?x" "v \<notin> set (map snd (take n ps))" using v tk by auto
    then show ?thesis using IH by simp
  qed
  show ?case unfolding e using p1 p2 p3 by blast
qed

lemma posw_full:
  assumes dis: "distinct (map snd ps)" and inN: "\<forall>x \<in> set (map snd ps). x < length pa" and z: "\<forall>v < length pa. pa ! v = 0"
  shows "length (posw ps (length ps) pa) = length pa"
    "\<And>v m. v < length pa \<Longrightarrow> inpos (posw ps (length ps) pa) m v \<longleftrightarrow> v \<in> set (map snd (take m ps))"
proof -
  note F = posw_facts[OF dis inN order_refl]
  show "length (posw ps (length ps) pa) = length pa" using F by blast
  fix v m assume v: "v < length pa"
  show "inpos (posw ps (length ps) pa) m v \<longleftrightarrow> v \<in> set (map snd (take m ps))"
  proof (cases "v \<in> set (map snd ps)")
    case True
    then obtain i where i: "i < length ps" "v = snd (ps ! i)" by (auto simp: in_set_conv_nth)
    have at: "posw ps (length ps) pa ! v = Suc i" using F i by blast
    have "v \<in> set (map snd (take m ps)) \<longleftrightarrow> i < m"
    proof
      assume "v \<in> set (map snd (take m ps))"
      then obtain i' where i': "i' < length (take m ps)" "v = snd (take m ps ! i')" by (auto simp: in_set_conv_nth)
      have "map snd ps ! i' = map snd ps ! i" using i i' by simp
      moreover have "i' < length (map snd ps)" "i < length (map snd ps)" using i i' by simp_all
      ultimately have "i' = i" using nth_eq_iff_index_eq[OF dis] by blast
      then show "i < m" using i' by simp
    next
      assume im: "i < m"
      have "take m ps ! i = ps ! i" "i < length (take m ps)" using im i by simp_all
      then have "ps ! i \<in> set (take m ps)" by (metis nth_mem)
      then show "v \<in> set (map snd (take m ps))" using i by simp
    qed
    then show ?thesis using at by (simp add: inpos_def Suc_le_eq)
  next
    case False
    have "posw ps (length ps) pa ! v = 0" using F z v False by simp
    moreover have "v \<notin> set (map snd (take m ps))" using False in_set_takeD by (metis take_map)
    ultimately show ?thesis by (simp add: inpos_def)
  qed
qed

lemma posc_facts:
  assumes "\<forall>x \<in> set (map snd ps). x < length pa" "n \<le> length ps"
  shows "length (posc ps n pa) = length pa \<and> (\<forall>v. posc ps n pa ! v = (if v \<in> set (map snd (take n ps)) then 0 else pa ! v))"
  using assms(2)
proof (induction n)
  case 0 then show ?case by (simp add: posc_def)
next
  case (Suc n)
  have n: "n < length ps" using Suc.prems by simp
  note IH = Suc.IH[OF Suc_leD[OF Suc.prems]]
  let ?x = "snd (ps ! n)"
  have e: "posc ps (Suc n) pa = (posc ps n pa)[?x := 0]" by (simp add: posc_def)
  have xm: "?x \<in> set (map snd ps)" using nth_mem[OF n] by auto
  have xl: "?x < length (posc ps n pa)" using bspec[OF assms(1) xm] IH by simp
  have tk: "set (map snd (take (Suc n) ps)) = Set.insert ?x (set (map snd (take n ps)))"
    using n by (simp add: take_Suc_conv_app_nth)
  have p1: "length ((posc ps n pa)[?x := 0]) = length pa" using IH by simp
  have p2: "(posc ps n pa)[?x := 0] ! v = (if v \<in> set (map snd (take (Suc n) ps)) then 0 else pa ! v)" for v
  proof (cases "v = ?x")
    case True then show ?thesis using xl tk by simp
  next
    case False then show ?thesis using IH tk by simp
  qed
  show ?case unfolding e using p1 p2 by blast
qed

lemma posc_clears:
  assumes dis: "distinct (map snd ps)" and inN: "\<forall>x \<in> set (map snd ps). x < length pa" and z: "\<forall>v < length pa. pa ! v = 0"
  shows "length (posc ps (length ps) (posw ps (length ps) pa)) = length pa"
    "\<forall>v < length pa. posc ps (length ps) (posw ps (length ps) pa) ! v = 0"
proof -
  note F = posw_facts[OF dis inN order_refl]
  have inN': "\<forall>x \<in> set (map snd ps). x < length (posw ps (length ps) pa)" using inN F by simp
  note C = posc_facts[OF inN' order_refl]
  show "length (posc ps (length ps) (posw ps (length ps) pa)) = length pa" using C F by simp
  show "\<forall>v < length pa. posc ps (length ps) (posw ps (length ps) pa) ! v = 0"
    using C F z by simp
qed

text \<open>Both passes walk the records with a counter, four steps per record. The intermediate
  arrays hold the old entries and numbers up to the count, so each pass first observes those
  with a free step.\<close>

function twrite :: "helem list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "twrite ps f i n a = (if i < n then do { b \<leftarrow> step 4 (a[snd (ps ! i) := f i]); twrite ps f (Suc i) n b }
     else step 1 a)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(ps, f, i, n, a). n - i)") auto

declare twrite.simps [simp del]

lemma twrite_fold: "twrite ps f i n a = tfoldl 4 (\<lambda>j a. a[snd (ps ! j) := f j]) [i..<n] a"
proof (induction "n - i" arbitrary: i a)
  case 0 then show ?case by (simp add: twrite.simps)
next
  case (Suc k)
  then have i: "i < n" and k: "k = n - Suc i" by simp_all
  have IH: "twrite ps f (Suc i) n = tfoldl 4 (\<lambda>j a. a[snd (ps ! j) := f j]) [Suc i..<n]"
    by (intro ext) (rule Suc.hyps(1)[OF k])
  show ?case using i by (subst twrite.simps) (simp add: upt_conv_Cons IH)
qed

definition rposw :: "helem list \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "rposw ps pa = do { _ \<leftarrow> step 0 (pa, length ps); twrite ps Suc 0 (length ps) pa }"

definition rposc :: "helem list \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "rposc ps pa = do { _ \<leftarrow> step 0 pa; twrite ps (\<lambda>_. 0) 0 (length ps) pa }"

lemma rposw_eq [simp]: "rposw ps pa = do { _ \<leftarrow> step 0 (pa, length ps); step (4 * length ps + 1) (posw ps (length ps) pa) }"
proof -
  let ?f = "\<lambda>j a. a[snd (ps ! j) := Suc j]"
  have m: "fmid ?f [0..<length ps] pa \<le> max (mag pa) (length ps)"
  proof (rule fmid_inv[where P = "\<lambda>a. mag a \<le> max (mag pa) (length ps)"])
    fix x and a :: "nat list" assume "x \<in> set [0..<length ps]" "mag a \<le> max (mag pa) (length ps)"
    then show "mag (a[snd (ps ! x) := Suc x]) \<le> max (mag pa) (length ps)" by (intro mag_update_le) auto
  qed simp_all
  have e: "max X (max F R) = max X R" if "F \<le> X" for X F R :: nat using that by (simp add: max_def)
  show ?thesis unfolding rposw_def twrite_fold
    by (rule tick_eqI) (simp_all add: tfoldl_parts posw_def e[OF m])
qed

lemma rposc_eq [simp]: "rposc ps pa = do { _ \<leftarrow> step 0 pa; step (4 * length ps + 1) (posc ps (length ps) pa) }"
proof -
  let ?f = "\<lambda>j a. a[snd (ps ! j) := 0::nat]"
  have m: "fmid ?f [0..<length ps] pa \<le> mag pa"
    by (rule fmid_inv[where P = "\<lambda>a. mag a \<le> mag pa"]) simp_all
  then have o: "fmid ?f [0..<length ps] pa \<le> max (mag pa) (mag (fold ?f [0..<length ps] pa))" by simp
  show ?thesis unfolding rposc_def twrite_fold tfoldl_obs[OF o] by (simp add: posc_def)
qed

subsection \<open>The pick on any full search\<close>

context band_divider
begin

lemma heavy_pick_range: "heavy_pick T ps + bG \<le> hS"
proof -
  let ?s = "\<lambda>j. prefix_weight mass ps (hvrad j)"
  have g: "bG \<le> hS" using params_pos(4) by (simp add: hS_def)
  show ?thesis
  proof (cases "List.find (\<lambda>k. ?s (4*bG*Suc k) - ?s (4*bG*k) \<le> T div bH) [0..<bH]")
    case None then show ?thesis using g by (simp add: heavy_pick_def Let_def)
  next
    case (Some k)
    note kf = Some
    have k: "k < bH" using kf by (auto simp: find_Some_iff)
    have top: "4*bG*Suc k \<le> hS" unfolding hS_def by (rule mult_le_mono2) (use k in simp)
    show ?thesis
    proof (cases "List.find (\<lambda>j. ?s (Suc j) - ?s j \<le> T div bH div (2*bG)) [4*bG*k+bG..<4*bG*k+3*bG]")
      case None then show ?thesis using g kf by (simp add: heavy_pick_def Let_def)
    next
      case (Some j)
      have "j < 4*bG*k+3*bG" using Some by (auto simp: find_Some_iff)
      then have "j + bG \<le> hS" using top by simp
      then show ?thesis using kf Some by (simp add: heavy_pick_def Let_def)
    qed
  qed
qed

lemma heavy_pick_cong:
  assumes same: "\<And>j. j \<le> hS \<Longrightarrow> prefix_weight mass ps1 (hvrad j) = prefix_weight mass ps2 (hvrad j)"
  shows "heavy_pick T ps1 = heavy_pick T ps2"
proof -
  let ?s1 = "\<lambda>j. prefix_weight mass ps1 (hvrad j)" and ?s2 = "\<lambda>j. prefix_weight mass ps2 (hvrad j)"
  have f1: "List.find (\<lambda>k. ?s1 (4*bG*Suc k) - ?s1 (4*bG*k) \<le> T div bH) [0..<bH] =
      List.find (\<lambda>k. ?s2 (4*bG*Suc k) - ?s2 (4*bG*k) \<le> T div bH) [0..<bH]"
  proof (rule find_cong[OF refl])
    fix k assume "k \<in> set [0..<bH]"
    then have k: "k < bH" by simp
    have top: "4*bG*Suc k \<le> hS" unfolding hS_def by (rule mult_le_mono2) (use k in simp)
    have low: "4*bG*k \<le> hS" using top by simp
    show "(?s1 (4*bG*Suc k) - ?s1 (4*bG*k) \<le> T div bH) = (?s2 (4*bG*Suc k) - ?s2 (4*bG*k) \<le> T div bH)"
      using same[OF top] same[OF low] by simp
  qed
  show ?thesis
  proof (cases "List.find (\<lambda>k. ?s2 (4*bG*Suc k) - ?s2 (4*bG*k) \<le> T div bH) [0..<bH]")
    case None then show ?thesis using f1 by (simp add: heavy_pick_def Let_def)
  next
    case (Some k)
    have k: "k < bH" using Some by (auto simp: find_Some_iff)
    have top: "4*bG*Suc k \<le> hS" unfolding hS_def by (rule mult_le_mono2) (use k in simp)
    have f2: "List.find (\<lambda>j. ?s1 (Suc j) - ?s1 j \<le> T div bH div (2*bG)) [4*bG*k+bG..<4*bG*k+3*bG] =
        List.find (\<lambda>j. ?s2 (Suc j) - ?s2 j \<le> T div bH div (2*bG)) [4*bG*k+bG..<4*bG*k+3*bG]"
    proof (rule find_cong[OF refl])
      fix j assume "j \<in> set [4*bG*k+bG..<4*bG*k+3*bG]"
      then have j: "Suc j \<le> hS" "j \<le> hS" using top by simp_all
      show "(?s1 (Suc j) - ?s1 j \<le> T div bH div (2*bG)) = (?s2 (Suc j) - ?s2 j \<le> T div bH div (2*bG))"
        using same[OF j(1)] same[OF j(2)] by simp
    qed
    show ?thesis using f1 f2 Some by (simp add: heavy_pick_def Let_def)
  qed
qed

end

context band_csr
begin

text \<open>A search of \<open>U\<close> with budget \<open>vol U\<close> never stops early, and it settles the same balls
  and weights as \<open>points\<close>, the full search of the abstract solver.\<close>

lemma full_agree:
  assumes UV: "U \<subseteq> V" and s: "s \<in> U"
    and post: "bsearch.ball_post N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s (int (2*D)) (G.vol U) ps inc"
    and lay: "\<forall>z. inc = Some z \<longrightarrow> G.vol U < bsearch.layer_volume N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s z"
    and r: "r \<le> 2*D"
  shows "prefix_ball ps r = prefix_ball (points out U s) r \<and>
    prefix_weight mass ps r = prefix_weight mass (points out U s) r"
proof -
  interpret Q: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF UV s])
  let ?bud = "G.vol U"
  let ?qs = "qrec out U s ?bud" and ?cut = "qcut out U s ?bud"
  have postq: "Q.Q.ball_post ?bud ?qs ?cut" by (rule Q.budget_post(2))
  have layq: "\<forall>z. ?cut = Some z \<longrightarrow> ?bud < Q.Q.layer_volume z" by (rule Q.cutoff_layer)
  have none: "?cut = None" by (rule Q.budget_at_cap) (simp add: G.vol_def)
  have incs: "\<forall>R\<ge>0. inc_le inc R \<longleftrightarrow> inc_le ?cut R" using Q.Q.inc_agree[OF post lay postq layq] by blast
  have ok: "\<not> inc_le inc (int r)" using incs none by (simp add: inc_le_def)
  have ok2: "\<not> inc_le ?cut (int r)" using none by (simp add: inc_le_def)
  have dis1: "distinct (map snd ps)" using post unfolding Q.Q.ball_post_def by blast
  have dis2: "distinct (map snd ?qs)" using postq unfolding Q.Q.ball_post_def by blast
  have p1: "set (map snd (upto (int r) ps)) = oriented_ball E c U s out r" by (rule Q.completed_prefix[OF post r ok])
  have p2: "set (map snd (upto (int r) ?qs)) = oriented_ball E c U s out r" by (rule Q.completed_prefix[OF postq r ok2])
  have a: "prefix_ball ps r = prefix_ball ?qs r \<and> prefix_weight mass ps r = prefix_weight mass ?qs r"
    unfolding prefix_ball_def prefix_weight_def
    using p1 p2 complete_prefix_count(2)[OF dis1 p1, of mass] complete_prefix_count(2)[OF dis2 p2, of mass] by simp
  show ?thesis using a trace_agree[OF UV s r ok2] by simp
qed

end

context band_ram
begin

definition rpick :: "nat \<Rightarrow> helem list \<Rightarrow> nat tick" where
  rpick_flat: "rpick T ps = do {
     g \<leftarrow> step 1 (2^(2*b+4));
     h \<leftarrow> step 1 (bhf L g);
     hs \<leftarrow> step 1 (4*g*h);
     r0 \<leftarrow> step 1 (hvr D hs 0);
     c0 \<leftarrow> adv mass ps r0 (0, 0);
     th \<leftarrow> step 1 (T div h);
     r1 \<leftarrow> gpass mass ps (\<lambda>i. hvr D hs (4*g*i)) th h (0, fst c0, snd c0, None);
     (case snd (snd (snd r1)) of None \<Rightarrow> step 1 0
      | Some k0 \<Rightarrow> do {
          a \<leftarrow> step 1 (4*g*k0+g);
          ra \<leftarrow> step 1 (hvr D hs a);
          c1 \<leftarrow> adv mass ps ra (0, 0);
          th2 \<leftarrow> step 1 (T div h div (2*g));
          e \<leftarrow> step 1 (4*g*k0+3*g);
          r2 \<leftarrow> gpass mass ps (hvr D hs) th2 e (a, fst c1, snd c1, None);
          step 1 (case snd (snd (snd r2)) of None \<Rightarrow> 0 | Some j \<Rightarrow> j) }) }"

text \<open>The same program with the band constants in place of the values its steps compute.\<close>

lemma rpick_band: "rpick T ps = do {
     g \<leftarrow> step 1 B.bG;
     h \<leftarrow> step 1 B.bH;
     hs \<leftarrow> step 1 B.hS;
     r0 \<leftarrow> step 1 (B.hvrad 0);
     c0 \<leftarrow> adv mass ps (B.hvrad 0) (0, 0);
     th \<leftarrow> step 1 (T div B.bH);
     r1 \<leftarrow> gpass mass ps (\<lambda>i. B.hvrad (4*B.bG*i)) (T div B.bH) B.bH (0, fst c0, snd c0, None);
     (case snd (snd (snd r1)) of None \<Rightarrow> step 1 0
      | Some k0 \<Rightarrow> do {
          a \<leftarrow> step 1 (4*B.bG*k0+B.bG);
          ra \<leftarrow> step 1 (B.hvrad (4*B.bG*k0+B.bG));
          c1 \<leftarrow> adv mass ps (B.hvrad (4*B.bG*k0+B.bG)) (0, 0);
          th2 \<leftarrow> step 1 (T div B.bH div (2*B.bG));
          e \<leftarrow> step 1 (4*B.bG*k0+3*B.bG);
          r2 \<leftarrow> gpass mass ps B.hvrad (T div B.bH div (2*B.bG)) (4*B.bG*k0+3*B.bG) (4*B.bG*k0+B.bG, fst c1, snd c1, None);
          step 1 (case snd (snd (snd r2)) of None \<Rightarrow> 0 | Some j \<Rightarrow> j) }) }"
  unfolding rpick_flat by (simp only: tick_simps band_flat cong: tbind_cong option.case_cong)

lemma rpick_spec: "tval (rpick T ps) = B.heavy_pick T ps" "ttime (rpick T ps) \<le> 92 * length ps + 110"
proof -
  let ?r1 = "\<lambda>i. B.hvrad (4*B.bG*i)"
  have m1: "?r1 i \<le> ?r1 (Suc i)" for i by (rule B.hvrad_mono) simp
  have m2: "B.hvrad i \<le> B.hvrad (Suc i)" for i by (rule B.hvrad_mono) simp
  obtain p0 s0 where c0: "tval (adv mass ps (B.hvrad 0) (0, 0)) = (p0, s0)" by (metis prod.exhaust)
  have ps0: "p0 = cnt ps (?r1 0)" "s0 = prefix_weight mass ps (?r1 0)" using adv0(1)[of mass ps "B.hvrad 0"] c0 by simp_all
  have t0: "ttime (adv mass ps (B.hvrad 0) (0, 0)) \<le> 6 * length ps + 3"
    using adv0(2)[of mass ps "B.hvrad 0"] cnt_le[of ps "B.hvrad 0"] by linarith
  note G1 = gpass_spec[where \<rho> = ?r1 and a = 0 and e = B.bH and \<theta> = "T div B.bH", OF m1 le0 ps0]
  let ?f1 = "List.find (\<lambda>i. prefix_weight mass ps (?r1 (Suc i)) - prefix_weight mass ps (?r1 i) \<le> T div B.bH) [0..<B.bH]"
  let ?g1 = "gpass mass ps ?r1 (T div B.bH) B.bH (0, p0, s0, None)"
  have "tval (rpick T ps) = B.heavy_pick T ps \<and> ttime (rpick T ps) \<le> 92 * length ps + 110"
  proof (cases ?f1)
    case None
    have v: "tval (rpick T ps) = 0" and t: "ttime (rpick T ps) = ttime (adv mass ps (B.hvrad 0) (0, 0)) + ttime ?g1 + 6"
      using G1(1) None by (simp_all add: rpick_band c0)
    have "B.heavy_pick T ps = 0" using None by (simp add: B.heavy_pick_def Let_def)
    then show ?thesis using v t t0 G1(2) by simp
  next
    case (Some k0)
    have k0: "k0 < B.bH" using Some by (auto simp: find_Some_iff)
    obtain p1 s1 where c1: "tval (adv mass ps (B.hvrad (4*B.bG*k0+B.bG)) (0, 0)) = (p1, s1)" by (metis prod.exhaust)
    have ps1: "p1 = cnt ps (B.hvrad (4*B.bG*k0+B.bG))" "s1 = prefix_weight mass ps (B.hvrad (4*B.bG*k0+B.bG))"
      using adv0(1)[of mass ps "B.hvrad (4*B.bG*k0+B.bG)"] c1 by simp_all
    have t1: "ttime (adv mass ps (B.hvrad (4*B.bG*k0+B.bG)) (0, 0)) \<le> 6 * length ps + 3"
      using adv0(2)[of mass ps "B.hvrad (4*B.bG*k0+B.bG)"] cnt_le[of ps "B.hvrad (4*B.bG*k0+B.bG)"] by linarith
    have ae: "4*B.bG*k0+B.bG \<le> 4*B.bG*k0+3*B.bG" by simp
    note G2 = gpass_spec[where \<rho> = B.hvrad and \<theta> = "T div B.bH div (2*B.bG)", OF m2 ae ps1]
    let ?g2 = "gpass mass ps B.hvrad (T div B.bH div (2*B.bG)) (4*B.bG*k0+3*B.bG) (4*B.bG*k0+B.bG, p1, s1, None)"
    let ?f2 = "List.find (\<lambda>i. prefix_weight mass ps (B.hvrad (Suc i)) - prefix_weight mass ps (B.hvrad i)
        \<le> T div B.bH div (2*B.bG)) [4*B.bG*k0+B.bG..<4*B.bG*k0+3*B.bG]"
    have v: "tval (rpick T ps) = (case ?f2 of None \<Rightarrow> 0 | Some j \<Rightarrow> j)"
      and t: "ttime (rpick T ps) = ttime (adv mass ps (B.hvrad 0) (0, 0)) + ttime ?g1 +
         (ttime (adv mass ps (B.hvrad (4*B.bG*k0+B.bG)) (0, 0)) + ttime ?g2 + 10)"
      using G1(1) G2(1) Some by (simp_all add: rpick_band c0 c1)
    have "B.heavy_pick T ps = (case ?f2 of None \<Rightarrow> 0 | Some j \<Rightarrow> j)"
      using Some by (simp add: B.heavy_pick_def Let_def)
    then show ?thesis using v t t0 t1 G1(2) G2(2) by simp
  qed
  then show "tval (rpick T ps) = B.heavy_pick T ps" "ttime (rpick T ps) \<le> 92 * length ps + 110" by blast+
qed


subsection \<open>The sets of the heavy node\<close>

lemma points_ball:
  assumes "P \<subseteq> V" "s \<in> P" "rr \<le> 2*D"
  shows "prefix_ball (points out P s) rr \<subseteq> P"
proof -
  interpret S: settled_balls E c P s out D mass "points out P s" by (rule region_points(1)[OF assms(1,2)])
  show ?thesis unfolding prefix_ball_def S.prefix[OF assms(3)] by (auto simp: oriented_ball_def)
qed

text \<open>From the records of the two full searches: the picks, the positions, the counts at the
  radii the node uses, and one pass over the piece for each set.\<close>

definition rhsets :: "nat list \<Rightarrow> nat \<Rightarrow> helem list \<Rightarrow> helem list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow>
    (rnode \<times> nat list \<times> nat list) tick" where
  rhsets_flat: "rhsets Ps T ps qs pa qa = do {
     i \<leftarrow> rpick T ps;
     j \<leftarrow> rpick T qs;
     pa1 \<leftarrow> rposw ps pa;
     qa1 \<leftarrow> rposw qs qa;
     g \<leftarrow> step 1 (2^(2*b+4));
     h \<leftarrow> step 1 (bhf L g);
     hs \<leftarrow> step 1 (4*g*h);
     hw \<leftarrow> step 1 (D div (4*h));
     ri \<leftarrow> step 1 (hvr D hs i);
     ri1 \<leftarrow> step 1 (hvr D hs (Suc i));
     rih \<leftarrow> step 1 (ri + hw);
     ril \<leftarrow> step 1 (ri - hw);
     rj \<leftarrow> step 1 (hvr D hs j);
     rj1 \<leftarrow> step 1 (hvr D hs (Suc j));
     rjh \<leftarrow> step 1 (rj + hw);
     rjl \<leftarrow> step 1 (rj - hw);
     coc \<leftarrow> adv mass ps ri (0, 0);
     cop \<leftarrow> adv mass ps ri1 (0, 0);
     cph \<leftarrow> adv mass ps rih (0, 0);
     cpl \<leftarrow> adv mass ps ril (0, 0);
     cic \<leftarrow> adv mass qs rj (0, 0);
     cip \<leftarrow> adv mass qs rj1 (0, 0);
     cqh \<leftarrow> adv mass qs rjh (0, 0);
     cql \<leftarrow> adv mass qs rjl (0, 0);
     nl \<leftarrow> step 4 (if hw \<le> ri then fst cpl else 0);
     ml \<leftarrow> step 4 (if hw \<le> rj then fst cql else 0);
     k1 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst cop) v \<and> \<not> inpos qa1 (fst cic) v) Ps;
     k2 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst cop) v \<and> inpos qa1 (fst cip) v) Ps;
     k3 \<leftarrow> tfilter 7 (\<lambda>v. \<not> inpos pa1 (fst coc) v) Ps;
     o1 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst coc) v \<and> \<not> inpos qa1 (fst cic) v) Ps;
     o2 \<leftarrow> tfilter 11 (\<lambda>v. inpos pa1 (fst coc) v \<and> inpos qa1 (fst cqh) v \<and> \<not> inpos qa1 ml v) Ps;
     o3 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst coc) v \<and> inpos qa1 (fst cic) v) Ps;
     o4 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst cph) v \<and> \<not> inpos pa1 nl v) Ps;
     pa2 \<leftarrow> rposc ps pa1;
     qa2 \<leftarrow> rposc qs qa1;
     nd \<leftarrow> step 1 (RNode Ps [(k1, d), (k2, d div 2), (k3, d)] (Suc (D div hs)) (128*hs)
        [(Some 0, o1), (None, o2), (Some 1, o3), (None, o4), (Some 2, k3)] hw (512*h));
     tret (nd, pa2, qa2) }"

text \<open>The same program with each pass as the single step that charges it, after the free step
  that observes the pass's input.\<close>

lemma rhsets_band: "rhsets Ps T ps qs pa qa = do {
     i \<leftarrow> rpick T ps;
     j \<leftarrow> rpick T qs;
     pa1 \<leftarrow> rposw ps pa;
     qa1 \<leftarrow> rposw qs qa;
     g \<leftarrow> step 1 B.bG;
     h \<leftarrow> step 1 B.bH;
     hs \<leftarrow> step 1 B.hS;
     hw \<leftarrow> step 1 B.hw;
     ri \<leftarrow> step 1 (B.hvrad i);
     ri1 \<leftarrow> step 1 (B.hvrad (Suc i));
     rih \<leftarrow> step 1 (B.hvrad i + B.hw);
     ril \<leftarrow> step 1 (B.hvrad i - B.hw);
     rj \<leftarrow> step 1 (B.hvrad j);
     rj1 \<leftarrow> step 1 (B.hvrad (Suc j));
     rjh \<leftarrow> step 1 (B.hvrad j + B.hw);
     rjl \<leftarrow> step 1 (B.hvrad j - B.hw);
     coc \<leftarrow> adv mass ps (B.hvrad i) (0, 0);
     cop \<leftarrow> adv mass ps (B.hvrad (Suc i)) (0, 0);
     cph \<leftarrow> adv mass ps (B.hvrad i + B.hw) (0, 0);
     cpl \<leftarrow> adv mass ps (B.hvrad i - B.hw) (0, 0);
     cic \<leftarrow> adv mass qs (B.hvrad j) (0, 0);
     cip \<leftarrow> adv mass qs (B.hvrad (Suc j)) (0, 0);
     cqh \<leftarrow> adv mass qs (B.hvrad j + B.hw) (0, 0);
     cql \<leftarrow> adv mass qs (B.hvrad j - B.hw) (0, 0);
     nl \<leftarrow> step 4 (if B.hw \<le> B.hvrad i then fst cpl else 0);
     ml \<leftarrow> step 4 (if B.hw \<le> B.hvrad j then fst cql else 0);
     k1 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst cop) v \<and> \<not> inpos qa1 (fst cic) v) Ps;
     k2 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst cop) v \<and> inpos qa1 (fst cip) v) Ps;
     k3 \<leftarrow> tfilter 7 (\<lambda>v. \<not> inpos pa1 (fst coc) v) Ps;
     o1 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst coc) v \<and> \<not> inpos qa1 (fst cic) v) Ps;
     o2 \<leftarrow> tfilter 11 (\<lambda>v. inpos pa1 (fst coc) v \<and> inpos qa1 (fst cqh) v \<and> \<not> inpos qa1 ml v) Ps;
     o3 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst coc) v \<and> inpos qa1 (fst cic) v) Ps;
     o4 \<leftarrow> tfilter 7 (\<lambda>v. inpos pa1 (fst cph) v \<and> \<not> inpos pa1 nl v) Ps;
     pa2 \<leftarrow> rposc ps pa1;
     qa2 \<leftarrow> rposc qs qa1;
     nd \<leftarrow> step 1 (RNode Ps [(k1, d), (k2, d div 2), (k3, d)] B.ht (128*B.hS)
        [(Some 0, o1), (None, o2), (Some 1, o3), (None, o4), (Some 2, k3)] B.hw (512*B.bH));
     tret (nd, pa2, qa2) }"
  unfolding rhsets_flat by (simp only: tick_simps band_flat cong: tbind_cong)

lemmas rhsets_def = rhsets_band[unfolded rposw_eq rposc_eq tfilter8_eq tfilter12_eq]

lemma rhsets_spec:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and Ps: "sorted_wrt (<) Ps" "set Ps = P" and T: "T = G.vol P"
    and ag1: "\<And>rr. rr \<le> 2*D \<Longrightarrow> prefix_ball ps rr = prefix_ball (points True P s) rr \<and>
        prefix_weight mass ps rr = prefix_weight mass (points True P s) rr"
    and ag2: "\<And>rr. rr \<le> 2*D \<Longrightarrow> prefix_ball qs rr = prefix_ball (points False P s) rr \<and>
        prefix_weight mass qs rr = prefix_weight mass (points False P s) rr"
    and d1: "distinct (map snd ps)" "\<forall>x \<in> set (map snd ps). x < N"
    and d2: "distinct (map snd qs)" "\<forall>x \<in> set (map snd qs). x < N"
    and pa: "length pa = N" "\<forall>v<N. pa ! v = 0" and qa: "length qa = N" "\<forall>v<N. qa ! v = 0"
  defines "x \<equiv> rhsets Ps T ps qs pa qa"
  shows "nabs (fst (tval x)) = B.band_heavy_node P s" "nsorted (fst (tval x))"
    "length (fst (snd (tval x))) = N" "\<forall>v<N. fst (snd (tval x)) ! v = 0"
    "length (snd (snd (tval x))) = N" "\<forall>v<N. snd (snd (tval x)) ! v = 0"
    "ttime x \<le> 68 * length Ps + 124 * length ps + 124 * length qs + 280"
proof -
  let ?PS = "points True P s" and ?QS = "points False P s"
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have i: "B.heavy_pick T ps = B.heavy_pick T ?PS"
    by (rule B.heavy_pick_cong) (use ag1 B.hvrad_le in blast)
  have j: "B.heavy_pick T qs = B.heavy_pick T ?QS"
    by (rule B.heavy_pick_cong) (use ag2 B.hvrad_le in blast)
  define iv where "iv = B.heavy_pick T ?PS"
  define jv where "jv = B.heavy_pick T ?QS"
  have ir: "iv + B.bG \<le> B.hS" "jv + B.bG \<le> B.hS" unfolding iv_def jv_def by (rule B.heavy_pick_range)+
  have g1: "1 \<le> B.bG" using B.params_pos(1) by simp
  have rad: "B.hvrad iv \<le> 2*D" "B.hvrad (Suc iv) \<le> 2*D" "B.hvrad iv + B.hw \<le> 2*D" "B.hvrad iv - B.hw \<le> 2*D"
    "B.hvrad jv \<le> 2*D" "B.hvrad (Suc jv) \<le> 2*D" "B.hvrad jv + B.hw \<le> 2*D" "B.hvrad jv - B.hw \<le> 2*D"
  proof -
    have a: "B.hvrad iv \<le> 2*D" "B.hvrad (Suc iv) \<le> 2*D" "B.hvrad (iv + B.bG) \<le> 2*D"
      "B.hvrad jv \<le> 2*D" "B.hvrad (Suc jv) \<le> 2*D" "B.hvrad (jv + B.bG) \<le> 2*D"
      using ir g1 by (intro B.hvrad_le; simp)+
    show "B.hvrad iv \<le> 2*D" "B.hvrad (Suc iv) \<le> 2*D" "B.hvrad jv \<le> 2*D" "B.hvrad (Suc jv) \<le> 2*D"
      "B.hvrad iv - B.hw \<le> 2*D" "B.hvrad jv - B.hw \<le> 2*D" using a by simp_all
    show "B.hvrad iv + B.hw \<le> 2*D" "B.hvrad jv + B.hw \<le> 2*D"
      using a B.hvrad_band[of iv] B.hvrad_band[of jv] by simp_all
  qed
  let ?pa1 = "posw ps (length ps) pa" and ?qa1 = "posw qs (length qs) qa"
  have dz1: "\<forall>x \<in> set (map snd ps). x < length pa" using d1(2) pa(1) by simp
  have dz2: "\<forall>x \<in> set (map snd qs). x < length qa" using d2(2) qa(1) by simp
  have mp: "inpos ?pa1 (cnt ps rr) v \<longleftrightarrow> v \<in> prefix_ball ?PS rr" if "v \<in> P" "rr \<le> 2*D" for v rr
  proof -
    have "v < length pa" using that PN pa(1) by auto
    then have "inpos ?pa1 (cnt ps rr) v \<longleftrightarrow> v \<in> prefix_ball ps rr"
      using posw_full(2)[OF d1(1) dz1] pa prefix_ball_cnt[of ps rr] by simp
    then show ?thesis using ag1[OF that(2)] by simp
  qed
  have mq: "inpos ?qa1 (cnt qs rr) v \<longleftrightarrow> v \<in> prefix_ball ?QS rr" if "v \<in> P" "rr \<le> 2*D" for v rr
  proof -
    have "v < length qa" using that PN qa(1) by auto
    then have "inpos ?qa1 (cnt qs rr) v \<longleftrightarrow> v \<in> prefix_ball qs rr"
      using posw_full(2)[OF d2(1) dz2] qa prefix_ball_cnt[of qs rr] by simp
    then show ?thesis using ag2[OF that(2)] by simp
  qed
  have z0: "\<not> inpos a 0 v" for a v unfolding inpos_def by linarith
  have sp: "prefix_ball ?PS rr \<subseteq> P" "prefix_ball ?QS rr \<subseteq> P" if "rr \<le> 2*D" for rr
    using points_ball[OF P s that] by blast+
  define oc where "oc = prefix_ball ?PS (B.hvrad iv)"
  define op where "op = prefix_ball ?PS (B.hvrad (Suc iv))"
  define ic where "ic = prefix_ball ?QS (B.hvrad jv)"
  define ip where "ip = prefix_ball ?QS (B.hvrad (Suc jv))"
  define bp where "bp = prefix_band ?PS (B.hvrad iv) B.hw"
  define bq where "bq = prefix_band ?QS (B.hvrad jv) B.hw"
  define nl where "nl = (if B.hw \<le> B.hvrad iv then cnt ps (B.hvrad iv - B.hw) else 0)"
  define ml where "ml = (if B.hw \<le> B.hvrad jv then cnt qs (B.hvrad jv - B.hw) else 0)"
  have m_oc: "v \<in> P \<Longrightarrow> inpos ?pa1 (cnt ps (B.hvrad iv)) v \<longleftrightarrow> v \<in> oc" for v using mp rad by (simp add: oc_def)
  have m_op: "v \<in> P \<Longrightarrow> inpos ?pa1 (cnt ps (B.hvrad (Suc iv))) v \<longleftrightarrow> v \<in> op" for v using mp rad by (simp add: op_def)
  have m_ic: "v \<in> P \<Longrightarrow> inpos ?qa1 (cnt qs (B.hvrad jv)) v \<longleftrightarrow> v \<in> ic" for v using mq rad by (simp add: ic_def)
  have m_ip: "v \<in> P \<Longrightarrow> inpos ?qa1 (cnt qs (B.hvrad (Suc jv))) v \<longleftrightarrow> v \<in> ip" for v using mq rad by (simp add: ip_def)
  have m_bp: "v \<in> P \<Longrightarrow> (inpos ?pa1 (cnt ps (B.hvrad iv + B.hw)) v \<and> \<not> inpos ?pa1 nl v) \<longleftrightarrow> v \<in> bp" for v
    using mp[of v "B.hvrad iv + B.hw"] mp[of v "B.hvrad iv - B.hw"] rad z0 by (simp add: bp_def nl_def prefix_band_def)
  have m_bq: "v \<in> P \<Longrightarrow> (inpos ?qa1 (cnt qs (B.hvrad jv + B.hw)) v \<and> \<not> inpos ?qa1 ml v) \<longleftrightarrow> v \<in> bq" for v
    using mq[of v "B.hvrad jv + B.hw"] mq[of v "B.hvrad jv - B.hw"] rad z0 by (simp add: bq_def ml_def prefix_band_def)
  have ss: "oc \<subseteq> P" "op \<subseteq> P" "ic \<subseteq> P" "ip \<subseteq> P" "bp \<subseteq> P"
    using sp rad unfolding oc_def op_def ic_def ip_def bp_def prefix_band_def by blast+
  have fs: "set (filter f Ps) = {v \<in> P. f v}" for f using Ps(2) by auto
  let ?k1 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad (Suc iv))) v \<and> \<not> inpos ?qa1 (cnt qs (B.hvrad jv)) v) Ps"
  let ?k2 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad (Suc iv))) v \<and> inpos ?qa1 (cnt qs (B.hvrad (Suc jv))) v) Ps"
  let ?k3 = "filter (\<lambda>v. \<not> inpos ?pa1 (cnt ps (B.hvrad iv)) v) Ps"
  let ?o1 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad iv)) v \<and> \<not> inpos ?qa1 (cnt qs (B.hvrad jv)) v) Ps"
  let ?o2 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad iv)) v \<and> inpos ?qa1 (cnt qs (B.hvrad jv + B.hw)) v \<and> \<not> inpos ?qa1 ml v) Ps"
  let ?o3 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad iv)) v \<and> inpos ?qa1 (cnt qs (B.hvrad jv)) v) Ps"
  let ?o4 = "filter (\<lambda>v. inpos ?pa1 (cnt ps (B.hvrad iv + B.hw)) v \<and> \<not> inpos ?pa1 nl v) Ps"
  have e1: "set ?k1 = op - ic" unfolding fs using m_op m_ic ss by blast
  have e2: "set ?k2 = op \<inter> ip" unfolding fs using m_op m_ip ss by blast
  have e3: "set ?k3 = P - oc" unfolding fs using m_oc by blast
  have e4: "set ?o1 = oc - ic" unfolding fs using m_oc m_ic ss by blast
  have e5: "set ?o2 = oc \<inter> bq" unfolding fs using m_oc m_bq ss by blast
  have e6: "set ?o3 = oc \<inter> ic" unfolding fs using m_oc m_ic ss by blast
  have e7: "set ?o4 = bp" unfolding fs using m_bp ss by blast
  have cnt0: "\<And>qq rr. fst (tval (adv mass qq rr (0, 0))) = cnt qq rr" using adv0(1) by simp
  have nlr: "(if B.hw \<le> B.hvrad iv then fst (tval (adv mass ps (B.hvrad iv - B.hw) (0, 0))) else 0) = nl"
    by (simp add: nl_def cnt0)
  have mlr: "(if B.hw \<le> B.hvrad jv then fst (tval (adv mass qs (B.hvrad jv - B.hw) (0, 0))) else 0) = ml"
    by (simp add: ml_def cnt0)
  have pk: "tval (rpick T ps) = iv" "tval (rpick T qs) = jv" using rpick_spec(1) i j by (simp_all add: iv_def jv_def)
  have v: "tval x = (RNode Ps [(?k1, d), (?k2, d div 2), (?k3, d)] B.ht (128*B.hS)
        [(Some 0, ?o1), (None, ?o2), (Some 1, ?o3), (None, ?o4), (Some 2, ?k3)] B.hw (512*B.bH),
      posc ps (length ps) ?pa1, posc qs (length qs) ?qa1)"
    unfolding x_def rhsets_def by (simp add: pk cnt0 nlr mlr split del: if_split)
  have node: "B.band_heavy_node P s = Band_Node P [(op - ic, d), (op \<inter> ip, d div 2), (P - oc, d)] B.ht (128*B.hS)
      [(Some 0, oc - ic), (None, oc \<inter> bq), (Some 1, oc \<inter> ic), (None, bp), (Some 2, P - oc)] B.hw (512*B.bH)"
    by (simp add: B.band_heavy_node_def Let_def oc_def op_def ic_def ip_def bp_def bq_def iv_def jv_def T)
  show "nabs (fst (tval x)) = B.band_heavy_node P s"
    unfolding v node nabs_def by (simp only: fst_conv rnode.case list.map case_prod_conv e1 e2 e3 e4 e5 e6 e7 Ps(2))
  show "nsorted (fst (tval x))" unfolding v using Ps(1) by (simp add: nsorted_def sorted_wrt_filter)
  note C1 = posc_clears[OF d1(1) dz1] and C2 = posc_clears[OF d2(1) dz2]
  show "length (fst (snd (tval x))) = N" "\<forall>v<N. fst (snd (tval x)) ! v = 0"
    "length (snd (snd (tval x))) = N" "\<forall>v<N. snd (snd (tval x)) ! v = 0"
    unfolding v using C1 C2 pa qa by simp_all
  have ta: "ttime (adv mass qq rr (0, 0)) \<le> 6 * length qq + 3" for qq rr
    using adv0(2)[of mass qq rr] cnt_le[of qq rr] by linarith
  have tp: "ttime (rpick T qq) \<le> 92 * length qq + 110" for qq by (rule rpick_spec(2))
  have t: "ttime x = ttime (rpick T ps) + ttime (rpick T qs) + (4 * length ps + 1) + (4 * length qs + 1) +
      ttime (adv mass ps (B.hvrad iv) (0, 0)) + ttime (adv mass ps (B.hvrad (Suc iv)) (0, 0)) +
      ttime (adv mass ps (B.hvrad iv + B.hw) (0, 0)) + ttime (adv mass ps (B.hvrad iv - B.hw) (0, 0)) +
      ttime (adv mass qs (B.hvrad jv) (0, 0)) + ttime (adv mass qs (B.hvrad (Suc jv)) (0, 0)) +
      ttime (adv mass qs (B.hvrad jv + B.hw) (0, 0)) + ttime (adv mass qs (B.hvrad jv - B.hw) (0, 0)) +
      8 + (8 * length Ps + 1) * 6 + (12 * length Ps + 1) + (4 * length ps + 1) + (4 * length qs + 1) + 13"
    unfolding x_def rhsets_def by (simp add: pk)
  have e6: "(8 * length Ps + 1) * 6 = 48 * length Ps + 6" by simp
  show "ttime x \<le> 68 * length Ps + 124 * length ps + 124 * length qs + 280"
    using t tp[of ps] tp[of qs] ta[of ps "B.hvrad iv"] ta[of ps "B.hvrad (Suc iv)"] ta[of ps "B.hvrad iv + B.hw"]
      ta[of ps "B.hvrad iv - B.hw"] ta[of qs "B.hvrad jv"] ta[of qs "B.hvrad (Suc jv)"] ta[of qs "B.hvrad jv + B.hw"]
      ta[of qs "B.hvrad jv - B.hw"] e6 by linarith
qed


subsection \<open>The two full searches and the node\<close>

lemma card_le_vol: "P \<subseteq> {..<N} \<Longrightarrow> card P \<le> G.vol P"
proof -
  assume PN: "P \<subseteq> {..<N}"
  have f: "finite P" using PN finite_subset by blast
  have "card P = (\<Sum>x\<in>P. 1::nat)" by simp
  also have "\<dots> \<le> (\<Sum>x\<in>P. mass ! x)" by (rule sum_mono) (use PN mass_pos in auto)
  finally show ?thesis by (simp add: G.vol_def)
qed

lemma full_search:
  fixes out :: bool
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and ua: "marked ua = P" and T: "T = G.vol P"
    and lab: "length lab = N" and seen: "length seen = N" "\<forall>v<N. seen ! v < t"
    and Q: "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}" "fst q = 0"
  defines "res \<equiv> tval (search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       T lab seen q)"
  shows "\<And>rr. rr \<le> 2*D \<Longrightarrow> prefix_ball (fst (snd (snd (snd res)))) rr = prefix_ball (points out P s) rr \<and>
      prefix_weight mass (fst (snd (snd (snd res)))) rr = prefix_weight mass (points out P s) rr"
    "distinct (map snd (fst (snd (snd (snd res)))))" "\<forall>x \<in> set (map snd (fst (snd (snd (snd res))))). x < N"
    "length (fst (snd (snd (snd res)))) \<le> T"
    "length (fst res) = N" "length (fst (snd res)) = N" "\<forall>v<N. fst (snd res) ! v \<le> t"
    "RK.rq_inv (fst (snd (snd res)))" "RK.recs (fst (snd (fst (snd (snd res))))) = {#}" "fst (fst (snd (snd res))) = 0"
    "ttime (search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       T lab seen q) \<le> SC * (T + 1)"
proof -
  have okU: "(\<lambda>v. v < N \<and> ua ! v) = (\<lambda>v. v \<in> P)" using ua by (auto simp: marked_def)
  interpret S: search_ram N "st out" "to out" "eid out" cst "\<lambda>v. v \<in> P" mass s "int (2*D)" t r k w ltb
    by (rule ram_search[OF P s])
  note F = S.rsearch_spec[OF lab seen Q, of T]
  let ?R = "tval (S.rsearch T lab seen q)"
  have rs: "res = ?R" unfolding res_def okU ..
  let ?ps = "fst (snd (snd (snd ?R)))"
  show "prefix_ball (fst (snd (snd (snd res)))) rr = prefix_ball (points out P s) rr \<and>
      prefix_weight mass (fst (snd (snd (snd res)))) rr = prefix_weight mass (points out P s) rr" if "rr \<le> 2*D" for rr
    unfolding rs using full_agree[OF P s _ _ that] F(1,2) T by simp
  show "distinct (map snd (fst (snd (snd (snd res)))))" "\<forall>x \<in> set (map snd (fst (snd (snd (snd res))))). x < N"
    using F(1) unfolding rs S.ball_post_def by auto
  show "length (fst (snd (snd (snd res)))) \<le> T" unfolding rs by (rule S.ball_post_length[OF F(1) mass_pos])
  show "length (fst res) = N" "length (fst (snd res)) = N" "\<forall>v<N. fst (snd res) ! v \<le> t"
    "RK.rq_inv (fst (snd (snd res)))" "RK.recs (fst (snd (fst (snd (snd res))))) = {#}" "fst (fst (snd (snd res))) = 0"
    using F(3-8) unfolding rs by simp_all
  have ca: "S.CA = 25 + 5 * RK.hc" and cd: "S.CD = 53 + 15 * k + 7 * RK.hc"
    by (simp_all add: S.CA_def S.CD_def S.CB_def)
  have "ttime (S.rsearch T lab seen q) \<le> 21 + 15 * k + 2 * RK.hc + (25 + 5 * RK.hc) + (53 + 15 * k + 7 * RK.hc) * T"
    using F(9) unfolding ca cd .
  then show "ttime (search_ram.rsearch (st out) (to out) (eid out) cst (\<lambda>v. v < N \<and> ua ! v) mass s (int (2*D)) t r ltb
       T lab seen q) \<le> SC * (T + 1)" unfolding okU by (rule search_bound)
qed

definition rheavy :: "nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> wstate \<Rightarrow>
    (rnode \<times> bool list \<times> nat list \<times> nat list \<times> wstate) tick" where
  rheavy_flat: "rheavy Ps s ua pa qa ws = (case ws of (lab, seen, q, t) \<Rightarrow> do {
     T \<leftarrow> Tick.tsum 2 ((!) mass) Ps 0;
     ua1 \<leftarrow> tfoldl 3 (\<lambda>v a. a[v := True]) Ps ua;
     cd \<leftarrow> step 1 (int (2*D));
     r1 \<leftarrow> search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ua1 ! v) mass s cd t r ltb
       T lab seen q;
     t1 \<leftarrow> step 1 (Suc t);
     r2 \<leftarrow> search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> ua1 ! v) mass s cd t1
       r ltb T (fst r1) (fst (snd r1)) (fst (snd (snd r1)));
     x \<leftarrow> rhsets Ps T (fst (snd (snd (snd r1)))) (fst (snd (snd (snd r2)))) pa qa;
     ua2 \<leftarrow> tfoldl 3 (\<lambda>v a. a[v := False]) Ps ua1;
     t2 \<leftarrow> step 1 (Suc t1);
     tret (fst x, ua2, fst (snd x), snd (snd x), (fst r2, fst (snd r2), fst (snd (snd r2)), t2)) })"

lemmas rheavy_def = rheavy_flat[unfolded tsum0_eq tmark_eq]

abbreviation "HC \<equiv> 2 * SC + 330"

definition zeroed :: "nat list \<Rightarrow> bool" where "zeroed a \<longleftrightarrow> length a = N \<and> (\<forall>v<N. a ! v = 0)"
definition cleared :: "bool list \<Rightarrow> bool" where "cleared a \<longleftrightarrow> length a = N \<and> (\<forall>v<N. \<not> a ! v)"

theorem rheavy_spec:
  assumes P: "P \<subseteq> V" and s: "s \<in> P" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
    and ua: "cleared ua" and pa: "zeroed pa" and qa: "zeroed qa" and ws: "ws_ok ws"
  defines "x \<equiv> rheavy Ps s ua pa qa ws"
  shows "nabs (fst (tval x)) = B.band_heavy_node P s" "nsorted (fst (tval x))"
    "cleared (fst (snd (tval x)))" "zeroed (fst (snd (snd (tval x))))" "zeroed (fst (snd (snd (snd (tval x)))))"
    "ws_ok (snd (snd (snd (snd (tval x)))))" "ttime x \<le> HC * (G.vol P + 1)"
proof -
  obtain lab seen q t where e: "ws = (lab, seen, q, t)" by (cases ws)
  have w0: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v < t" "RK.rq_inv q" "RK.recs (fst (snd q)) = {#}"
    "fst q = 0" using ws e by (simp_all add: ws_ok_def)
  have PN: "P \<subseteq> {..<N}" using P region by blast
  have dis: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have TT: "sum_list (map ((!) mass) Ps) = G.vol P" using sum_list_distinct_conv_sum_set[OF dis] Ps(2) by (simp add: G.vol_def)
  have lP: "length Ps \<le> G.vol P" using card_le_vol[OF PN] distinct_card[OF dis] Ps(2) by simp
  let ?T = "G.vol P"
  let ?ua1 = "fold (\<lambda>v a. a[v := True]) Ps ua"
  have u0: "length ua = N" "\<forall>v<N. \<not> ua ! v" using ua by (simp_all add: cleared_def)
  have PsN: "set Ps \<subseteq> {..<N}" using PN Ps(2) by simp
  note M1 = fold_mark[OF u0(1) PsN, of True]
  have m1: "marked ?ua1 = P" using M1 u0(2) PN Ps(2) by (auto simp: marked_def)
  note A = full_search[where out = True, OF P s m1 refl w0]
  let ?r1 = "tval (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D)) t r ltb
       ?T lab seen q)"
  have mk: "\<forall>v<N. fst (snd ?r1) ! v < Suc t" using A(7) by (simp add: le_imp_less_Suc)
  note B = full_search[where out = False, OF P s m1 refl A(5,6) mk A(8,9,10)]
  let ?r2 = "tval (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D))
       (Suc t) r ltb ?T (fst ?r1) (fst (snd ?r1)) (fst (snd (snd ?r1))))"
  let ?ps = "fst (snd (snd (snd ?r1)))" and ?qs = "fst (snd (snd (snd ?r2)))"
  have p0: "length pa = N" "\<forall>v<N. pa ! v = 0" using pa by (simp_all add: zeroed_def)
  have q0: "length qa = N" "\<forall>v<N. qa ! v = 0" using qa by (simp_all add: zeroed_def)
  note H = rhsets_spec[OF P s Ps refl A(1) B(1) A(2,3) B(2,3) p0 q0]
  let ?h = "tval (rhsets Ps ?T ?ps ?qs pa qa)"
  let ?ua2 = "fold (\<lambda>v a. a[v := False]) Ps ?ua1"
  note M2 = fold_mark[OF conjunct1[OF M1] PsN, of False]
  have v: "tval x = (fst ?h, ?ua2, fst (snd ?h), snd (snd ?h), (fst ?r2, fst (snd ?r2), fst (snd (snd ?r2)), Suc (Suc t)))"
    unfolding x_def rheavy_def e by (simp add: TT)
  show "nabs (fst (tval x)) = B.band_heavy_node P s" "nsorted (fst (tval x))" unfolding v using H(1,2) by simp_all
  show "cleared (fst (snd (tval x)))" unfolding v cleared_def using M1 M2 u0(2) by auto
  show "zeroed (fst (snd (snd (tval x))))" "zeroed (fst (snd (snd (snd (tval x)))))"
    unfolding v zeroed_def using H(3-6) by simp_all
  have m2: "\<forall>v<N. fst (snd ?r2) ! v < Suc (Suc t)" using B(7) by (simp add: le_imp_less_Suc)
  show "ws_ok (snd (snd (snd (snd (tval x)))))" unfolding v using B(5,6,8,9,10) m2 by (simp add: ws_ok_def)
  have t: "ttime x = (2 * length Ps + 1) + (3 * length Ps + 1) +
      ttime (search_ram.rsearch (st True) (to True) (eid True) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D)) t r ltb
       ?T lab seen q) +
      ttime (search_ram.rsearch (st False) (to False) (eid False) cst (\<lambda>v. v < N \<and> ?ua1 ! v) mass s (int (2*D))
       (Suc t) r ltb ?T (fst ?r1) (fst (snd ?r1)) (fst (snd (snd ?r1)))) +
      ttime (rhsets Ps ?T ?ps ?qs pa qa) + (3 * length Ps + 1) + 3"
    unfolding x_def rheavy_def e by (simp add: TT)
  have ex: "HC * (?T + 1) = 2 * (SC * (?T + 1)) + 330 * ?T + 330" by (simp add: algebra_simps)
  show "ttime x \<le> HC * (G.vol P + 1)" using t A(4,11) B(4,11) H(7) lP ex by linarith
qed

end

end
