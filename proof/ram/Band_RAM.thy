section \<open>The band solver of one scale, step by step\<close>
theory Band_RAM
  imports Exec_RAM "Mikan_Band.Band_Bill"
begin

text \<open>
  The recursion of \<open>band_regions\<close> on the unit-cost RAM. A call sorts nothing: its region
  arrives as a sorted list, it runs the trial, builds its node with \<open>rshape\<close> (one instance of
  \<open>band_ram\<close> per diameter \<open>d\<close>), solves the children and merges twice.

  Its steps are charged to the bill of \<open>Band_Bill\<close>: a call pays its trial and its node from
  \<open>17 vol + band_bill_at\<close>, and keeps \<open>CK vol\<close> of its own bill for its parent, which reads
  each child's labels a constant number of times.
\<close>

lemma double_spent: "2 * (b::nat) \<le> snd (snd (double_until T att (Suc k) b))"
  by (cases "att b") (auto split: prod.split)

context band_csr
begin

lemma allowance_pos:
  assumes P: "P \<subseteq> V" "P \<noteq> {}" and Ps: "sorted_wrt (<) Ps" "set Ps = P"
  shows "2 \<le> band_allowance P Ps P P"
proof -
  obtain s ss where e: "Ps = s # ss" using Ps P(2) by (cases Ps) auto
  have s: "s \<in> P" using Ps(2) e by auto
  have v: "1 \<le> G.vol P" by (rule G.vol_pos[OF P])
  have sp: "2 \<le> band_spent P P P s" unfolding band_run_def using double_spent[of 1] by simp
  have "band_allowance P (s # ss) P P = band_spent P P P s + (case budget_trial P P P s of Band_Heavy \<Rightarrow> 2 * G.vol P
      | Band_Cut out A B Z \<Rightarrow> (if out then band_allowance P ss (P - A) P else band_allowance P ss P (P - A)))"
    using v s by (simp add: band_allowance.simps[of P "s # ss"])
  then show ?thesis using sp e by simp
qed

end

text \<open>The programs read the costs, the masses, the volume and the two band parameters as stored
  values (\<open>cl\<close>, \<open>ms\<close>, \<open>vo\<close>, \<open>bL\<close>, \<open>bb\<close>), which the caller computes once. The
  equations \<open>pf\<close> rewrite the defined values into them, never the other way, so that the
  programs, whose arguments are these names, keep their definitions.\<close>

locale band_word_ram = word_rows N st to eid ef et + RK: nat_keys r k w lt
  for N st to eid ef et r k w lt +
  fixes c :: "nat \<Rightarrow> nat \<Rightarrow> int" and cl :: "int list" and ms :: "nat list" and vo bL bb :: nat
    and btab :: "nat list" and Tm :: nat
  assumes low: "\<And>u v. (u, v) \<in> edges \<Longrightarrow> -2 \<le> c u v"
    and cl: "costs c = cl" and ms: "masses = ms" and vo: "sum ((!) ms) V = vo"
    and bL: "band_levels vo = bL" and bb: "band_bits vo = bb"
    and cap_w: "N < 2^w" and btab: "\<And>x. x \<le> Tm \<Longrightarrow> btab ! x = bits x" and Tm: "volume \<le> Tm"
begin

abbreviation "cst \<equiv> cl"

lemmas pf = cl ms vo bL bb

lemma ram_at:
  assumes d: "2 \<le> d" "d \<le> 4 * N"
  shows "band_ram V ms bL N st to eid cl edges c (d div 64) d (\<lambda>_ h. h) bb r k w lt btab Tm"
proof -
  have dn: "d \<le> 4 * N" by (rule d(2))
  have cr: "csr_regions V ms bL N st to eid cl edges c d (\<lambda>_ h. h)"
    by (rule band_search_context[where c = c, OF low d(1) dn, unfolded pf])
  have Bc: "band_csr V ms bL N st to eid cl edges c (d div 64) d (\<lambda>_ h. h) bb"
    by (rule band_csr.intro[OF cr], rule band_csr_axioms.intro) (simp_all add: bL[symmetric] bb[symmetric] band_levels_def band_bits_def)
  interpret Bc: band_csr V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb by (rule Bc)
  show ?thesis
  proof (rule band_ram.intro[OF Bc RK.nat_keys_axioms], rule band_ram_axioms.intro)
    have "2 * (d div 64) \<le> N" using d by linarith
    then show "2 * (d div 64) < 2 ^ w" using cap_w by linarith
    show "\<And>x. x \<le> Tm \<Longrightarrow> btab ! x = bits x" by (rule btab)
    show "Bc.G.vol V \<le> Tm" using Tm unfolding ms by (simp add: Bc.G.vol_def)
  qed
qed

sublocale Bs: band_region_solver V masses bandL N "st True" "to True" "eid True" "st False" "to False" "eid False"
    cst edges c "band_shape_at c"
proof (rule band_region_solver.intro)
  show "recursion V ((!) masses) bandL" by (rule band_recursion)
  show "pot_ctx N (st True) (to True) (eid True) (st False) (to False) (eid False) cst masses 1 384 edges c"
    by (rule signed_context[where c = c, OF low, unfolded cl])
  show "band_region_solver_axioms V masses N edges c (band_shape_at c)"
  proof (rule band_region_solver_axioms.intro)
    show "V \<subseteq> {..<N}" by simp
    fix X d assume "X \<subseteq> V" "X \<noteq> {}" "call_inv edges c X d" "2 \<le> d" "d \<le> 4 * card X"
    then show "node_domain (band_shape_at c X d) = X \<and> band_lawful edges c d (band_shape_at c X d) \<and>
        (\<forall>(B, e)\<in>set (node_kids (band_shape_at c X d)). call_inv edges c B e \<and> B \<subseteq> X \<and> 1 \<le> e \<and>
          recursion.vol ((!) masses) B + e < recursion.vol ((!) masses) X + d)"
      using band_layout[OF low] by (simp add: recursion.vol_def[OF band_recursion])
  qed
qed

subsection \<open>Workspace\<close>

type_synonym bws = "(bool list \<times> bool list \<times> nat list \<times> nat list \<times> nat list list \<times> wstate) \<times>
  bool list \<times> nat list \<times> nat list list \<times> int list"

definition bws_ok :: "bws \<Rightarrow> bool" where
  "bws_ok W \<longleftrightarrow> (case W of (xw, mb, ix, mm, sq) \<Rightarrow> band_ram.rws_ok N r k w xw \<and>
     mb = replicate N False \<and> ix = replicate N 0 \<and> mm = replicate N [] \<and> length sq = N)"

fun ret_of :: "mresult \<Rightarrow> int list" where
  "ret_of (Return ys) = ys"
| "ret_of NegCycle = []"


primrec rsolve_kids :: "(nat list \<Rightarrow> nat \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick) \<Rightarrow> (nat list \<times> nat) list \<Rightarrow> bws \<Rightarrow>
    (mresult list \<times> bws) tick" where
  "rsolve_kids solve [] W = tret ([], W)"
| "rsolve_kids solve (z # zs) W = do {
     a \<leftarrow> solve (fst z) (snd z) W;
     rs \<leftarrow> rsolve_kids solve zs (snd a);
     step 1 (fst a # fst rs, snd rs) }"

lemma rsolve_kids_len: "length (fst (tval (rsolve_kids solve ks W))) = length ks"
  by (induction ks arbitrary: W) simp_all

lemma rsolve_kids_spec:
  assumes "\<And>Ks e W. (Ks, e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow> fst (tval (solve Ks e W)) = S (set Ks) e \<and>
      bws_ok (snd (tval (solve Ks e W))) \<and> ttime (solve Ks e W) \<le> F Ks e"
  shows "bws_ok W \<Longrightarrow> fst (tval (rsolve_kids solve ks W)) = map (\<lambda>(Ks, e). S (set Ks) e) ks \<and>
    bws_ok (snd (tval (rsolve_kids solve ks W))) \<and> ttime (rsolve_kids solve ks W) \<le> sum_list (map (\<lambda>(Ks, e). F Ks e + 1) ks)"
  using assms
proof (induction ks arbitrary: W)
  case Nil then show ?case by simp
next
  case (Cons z zs)
  obtain Ks e where z: "z = (Ks, e)" by (cases z)
  have h: "fst (tval (solve Ks e W)) = S (set Ks) e" "bws_ok (snd (tval (solve Ks e W)))" "ttime (solve Ks e W) \<le> F Ks e"
    using Cons.prems(2)[of Ks e W] Cons.prems(1) z by simp_all
  have pr: "\<And>Ks e W. (Ks, e) \<in> set zs \<Longrightarrow> bws_ok W \<Longrightarrow> fst (tval (solve Ks e W)) = S (set Ks) e \<and>
      bws_ok (snd (tval (solve Ks e W))) \<and> ttime (solve Ks e W) \<le> F Ks e" using Cons.prems(2) by simp
  note IH = Cons.IH[OF h(2) pr]
  show ?case using IH h z by simp
qed


subsection \<open>Helpers\<close>

lemma card_vol_masses: "X \<subseteq> V \<Longrightarrow> card X \<le> sum ((!) masses) X"
proof -
  assume X: "X \<subseteq> V"
  have "card X = sum (\<lambda>_. 1::nat) X" by simp
  also have "\<dots> \<le> sum ((!) masses) X" by (rule sum_mono) (use X in \<open>auto simp: masses_def\<close>)
  finally show ?thesis .
qed

lemma vol_list: "distinct l \<Longrightarrow> set l \<subseteq> {..<N} \<Longrightarrow> length l + sum_list (map (deg (st True)) l) \<le> sum ((!) masses) (set l)"
proof -
  assume d: "distinct l" and l: "set l \<subseteq> {..<N}"
  have "length l + sum_list (map (deg (st True)) l) = sum_list (map (\<lambda>v. Suc (deg (st True) v)) l)" by (induction l) auto
  also have "\<dots> \<le> sum_list (map ((!) masses) l)" by (rule sum_list_mono) (use l in \<open>auto simp: masses_def\<close>)
  also have "\<dots> = sum ((!) masses) (set l)" using d by (simp add: sum_list_distinct_conv_sum_set)
  finally show ?thesis .
qed

end

lemma lin_tm:
  fixes t a b e f s l :: nat
  assumes  "t \<le> 15 * (a + b + e + f + 1)" "a = s" "b \<le> s" "e = l" "f = l"
  shows "t \<le> 15 * (2 * s + 2 * l + 1)" using assms[unfolded distrib_left] unfolding distrib_left by linarith
lemma lin_tc:
  fixes t p u l q P K :: nat
  assumes  "t \<le> p + 4 * u + l + 4" "p \<le> q" "u \<le> P" "l = K"
  shows "t \<le> q + 4 * P + K + 4" using assms[unfolded distrib_left] unfolding distrib_left by linarith
lemma lin_tr:
  fixes t a u so ls lo p lp sk lk q :: nat
  assumes  "t \<le> 15 * (a + u + so + ls + lo + 2) + p + 4 * lp + 3 * lo + 6" "a = sk" "u \<le> lp" "ls = lk" "p \<le> q"
  shows "t \<le> 15 * (sk + lp + so + lk + lo + 2) + q + 4 * lp + 3 * lo + 6" using assms[unfolded distrib_left] unfolding distrib_left by linarith
lemma lin_fin:
  fixes t lk so lo lp sk x1 x2 x3 a1 a2 :: nat
  assumes  "t = (2 * lk + 1) + (so + lo + 1) + (lp + 1) + (2 * sk + 4 * lk + 1) + (so + lo + 1) + x1 + x2 + x3" "x1 \<le> 15 * (2 * sk + 2 * lk + 1)" "x2 \<le> 180 * a1 + 4 * lp + lk + 4" "x3 \<le> 15 * (sk + lp + so + lk + lo + 2) + 180 * a2 + 4 * lp + 3 * lo + 6"
  shows "t \<le> 180 * (a1 + a2) + 50 * sk + 20 * so + 30 * lp + 60 * lk + 20 * lo + 80" using assms[unfolded distrib_left] unfolding distrib_left by linarith

lemma lin_ex:
  fixes t a b A m sk so lp lk lo :: nat
  assumes "t = a + (lk + 1) + b" "a \<le> A" "b \<le> 180 * m + 50 * sk + 20 * so + 30 * lp + 60 * lk + 20 * lo + 80"
  shows "t \<le> A + 180 * m + 50 * sk + 20 * so + 30 * lp + 61 * lk + 20 * lo + 81" using assms by linarith

lemma sorted_set_eq: "sorted_wrt (<) xs \<Longrightarrow> sorted_list_of_set (set xs) = xs"
  by (simp add: sorted_list_of_set_sort_remdups strict_sorted_iff distinct_remdups_id sorted_sort_id)

lemma sorted_filter_set: "sorted_wrt (<) Ps \<Longrightarrow> U \<subseteq> set Ps \<Longrightarrow> sorted_list_of_set U = filter (\<lambda>v. v \<in> U) Ps"
proof -
  assume s: "sorted_wrt (<) Ps" and U: "U \<subseteq> set Ps"
  have f: "sorted_wrt (<) (filter (\<lambda>v. v \<in> U) Ps)" using s by (rule sorted_wrt_filter)
  have e: "set (filter (\<lambda>v. v \<in> U) Ps) = U" using U by auto
  show ?thesis using sorted_set_eq[OF f] e by simp
qed

lemma fold_outs_mark:
  "length a = n \<Longrightarrow> \<forall>z\<in>set outs. set (snd z) \<subseteq> {..<n} \<Longrightarrow>
    length (fold (\<lambda>z a. if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) a else a) outs a) = n \<and>
    (\<forall>u<n. fold (\<lambda>z a. if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) a else a) outs a ! u =
       (if \<exists>z\<in>set outs. fst z = None \<and> u \<in> set (snd z) then x else a ! u))"
proof (induction outs arbitrary: a)
  case Nil then show ?case by simp
next
  case (Cons z zs)
  let ?a1 = "if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) a else a"
  have A1: "length ?a1 = n \<and> (\<forall>u<n. ?a1 ! u = (if fst z = None \<and> u \<in> set (snd z) then x else a ! u))"
    using fold_mark[of a n "snd z" x] Cons.prems by auto
  have pr: "\<forall>z\<in>set zs. set (snd z) \<subseteq> {..<n}" using Cons.prems(2) by simp
  note IH = Cons.IH[OF conjunct1[OF A1] pr]
  show ?case using IH A1 by auto
qed

lemma lawful_outs: "band_lawful E c d (Band_Node P ks t bi outs w bo) \<Longrightarrow> (q, A) \<in> set outs \<Longrightarrow> A \<subseteq> P"
proof -
  assume l: "band_lawful E c d (Band_Node P ks t bi outs w bo)" and m: "(q, A) \<in> set outs"
  obtain tr where tr: "verts tr = P" "map snd outs = pieces w tr" using l unfolding band_lawful_def by auto
  have "A \<in> set (pieces w tr)" using imageI[OF m, of snd] tr(2) by (metis set_map snd_conv)
  then show "A \<subseteq> P" using pieces_union[of w tr] tr(1) by blast
qed

lemma lawful_src: "band_lawful E c d (Band_Node P ks t bi outs w bo) \<Longrightarrow> (Some i, A) \<in> set outs \<Longrightarrow>
    i < length ks \<and> A \<subseteq> fst (ks ! i)"
  unfolding band_lawful_def by auto

text \<open>A filter that tests and keeps an element in one step, and the length of a list read in
  one step and padded to the charge of a pass over the list.\<close>

primrec tfilt :: "('a::mag \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list tick" where
  "tfilt P [] = step 1 []"
| "tfilt P (x # xs) = do { ys \<leftarrow> tfilt P xs; step 1 (if P x then x # ys else ys) }"

lemma tfilt_eq: "tfilt P xs = step (length xs + 1) (filter P xs)"
proof (induction xs)
  case Nil show ?case by (rule tick_eqI) simp_all
next
  case (Cons x xs)
  show ?case unfolding tfilt.simps Cons.IH by (rule tick_eqI) (simp_all add: max_def)
qed

definition tlen :: "'a list \<Rightarrow> nat tick" where
  "tlen xs = do { n \<leftarrow> step 1 (length xs); _ \<leftarrow> step n (); tret n }"

lemma tlen_eq [simp]: "tlen xs = step (length xs + 1) (length xs)"
  by (rule tick_eqI) (simp_all add: tlen_def)

context band_word_ram
begin

subsection \<open>The outer merge\<close>

abbreviation "rcomb \<equiv> signed_rows.rcombine (st True) (to True) (eid True) cst"

text \<open>The targets are mapped one per step; appending the source \<open>(Us, yu)\<close> is one more step.\<close>

definition router :: "nat list \<Rightarrow> nat \<Rightarrow> (nat option \<times> nat list) list \<Rightarrow> nat \<Rightarrow> (nat list \<times> int list) list \<Rightarrow>
    nat list \<Rightarrow> int list \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick" where
  router_flat: "router Ps m outs bo srcs Us yu W = (case W of (xw, mb, ix, mm, sq) \<Rightarrow> do {
     tgo \<leftarrow> tmap 1 (\<lambda>z. (case fst z of None \<Rightarrow> m | Some i \<Rightarrow> i, snd z)) outs;
     S \<leftarrow> step 1 (srcs @ [(Us, yu)]);
     ro \<leftarrow> rmany S tgo mm sq;
     rp \<leftarrow> rcomb Ps (fst ro) bo mb ix;
     tret (fst rp, (xw, fst (snd rp), snd (snd rp), fst (snd ro), snd (snd ro))) })"

lemma router_def: "router Ps m outs bo srcs Us yu W = (case W of (xw, mb, ix, mm, sq) \<Rightarrow> do {
     tgo \<leftarrow> step (2 * length outs + 1) (map (\<lambda>z. (case fst z of None \<Rightarrow> m | Some i \<Rightarrow> i, snd z)) outs);
     S \<leftarrow> step 1 (srcs @ [(Us, yu)]);
     ro \<leftarrow> rmany S tgo mm sq;
     rp \<leftarrow> rcomb Ps (fst ro) bo mb ix;
     tret (fst rp, (xw, fst (snd rp), snd (snd rp), fst (snd ro), snd (snd ro))) })"
  unfolding router_flat tmap_eq one_add_one ..

definition out_ok :: "nat list \<Rightarrow> (nat list \<times> int list) list \<Rightarrow> nat list \<Rightarrow> nat option \<times> nat list \<Rightarrow> bool" where
  "out_ok Ps srcs Us z \<longleftrightarrow> distinct (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
     (case fst z of None \<Rightarrow> set (snd z) \<subseteq> set Us | Some i \<Rightarrow> i < length srcs \<and> set (snd z) \<subseteq> set (fst (srcs ! i)))"

definition good_src :: "nat list \<times> int list \<Rightarrow> bool" where
  "good_src z \<longleftrightarrow> src_ok N z \<and> valid_region edges c (set (fst z)) (fst z) (snd z)"

lemma valid_src: "valid_region edges c (set us) us ys \<Longrightarrow> set us \<subseteq> {..<N} \<Longrightarrow> good_src (us, ys)"
  unfolding good_src_def src_ok_def valid_region_def by (auto simp: in_set_conv_nth)

lemma router_spec:
  fixes bo :: nat
  assumes srcs: "\<forall>z\<in>set srcs. good_src z" and U: "good_src (Us, yu)"
    and Ps: "distinct Ps" "set Ps \<subseteq> {..<N}" and outs: "\<forall>z\<in>set outs. out_ok Ps srcs Us z" and W: "bws_ok W"
  defines "x \<equiv> router Ps (length srcs) outs bo srcs Us yu W"
  shows "fst (tval x) = Bs.rows.combine Ps (map (\<lambda>z. restrict_to (case fst z of None \<Rightarrow> (Us, yu) | Some i \<Rightarrow> srcs ! i) (snd z)) outs) bo"
    "bws_ok (snd (tval x))"
    "ttime x \<le> 15 * (sum_list (map (length \<circ> fst) srcs) + length Us + sum_list (map (length \<circ> snd) outs) + length srcs + length outs + 2) +
      180 * Suc bo * (length Ps + sum_list (map (deg (st True)) Ps) +
        sum_list (map (\<lambda>z. length (snd z) + sum_list (map (deg (st True)) (snd z))) outs)) + 4 * length Ps + 3 * length outs + 6"
proof -
  obtain xw mb ix mm sq where Wd: "W = (xw, mb, ix, mm, sq)" by (cases W) auto
  have w: "band_ram.rws_ok N r k w xw" "mb = replicate N False" "ix = replicate N 0" "mm = replicate N []" "length sq = N"
    using W Wd by (simp_all add: bws_ok_def)
  let ?tg = "map (\<lambda>z. (case fst z of None \<Rightarrow> length srcs | Some i \<Rightarrow> i, snd z)) outs"
  let ?S = "srcs @ [(Us, yu)]"
  have S: "\<forall>z\<in>set ?S. src_ok N z" using srcs U by (auto simp: good_src_def)
  have T: "\<forall>t\<in>set ?tg. fst t < length ?S \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (?S ! fst t))"
  proof
    fix t assume "t \<in> set ?tg"
    then obtain z where z: "z \<in> set outs" "t = (case fst z of None \<Rightarrow> length srcs | Some i \<Rightarrow> i, snd z)" by auto
    have o: "out_ok Ps srcs Us z" using outs z(1) by blast
    show "fst t < length ?S \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (?S ! fst t))"
      using o z(2) by (cases "fst z") (auto simp: out_ok_def nth_append)
  qed
  note M = rmany_spec[OF S T w(5)]
  let ?ro = "tval (rmany ?S ?tg (replicate N []) sq)"
  let ?src = "\<lambda>z. case fst z of None \<Rightarrow> (Us, yu) | Some i \<Rightarrow> srcs ! i"
  have ro: "fst ?ro = map (\<lambda>z. restrict_to (?src z) (snd z)) outs"
  proof -
    have "fst ?ro = map (\<lambda>t. restrict_to (?S ! fst t) (snd t)) ?tg" by (rule M(1))
    also have "\<dots> = map (\<lambda>z. restrict_to (?src z) (snd z)) outs" unfolding map_map comp_def
      by (rule map_cong[OF refl]) (use outs in \<open>auto simp: out_ok_def nth_append split: option.splits\<close>)
    finally show ?thesis .
  qed
  have srcv: "valid_region edges c (set (fst (?src z))) (fst (?src z)) (snd (?src z))" "set (snd z) \<subseteq> set (fst (?src z))"
    if z: "z \<in> set outs" for z
  proof -
    have o: "out_ok Ps srcs Us z" using outs z by blast
    show "valid_region edges c (set (fst (?src z))) (fst (?src z)) (snd (?src z))"
      using o U srcs by (cases "fst z") (auto simp: out_ok_def good_src_def)
    show "set (snd z) \<subseteq> set (fst (?src z))" using o by (cases "fst z") (auto simp: out_ok_def)
  qed
  have kv: "\<forall>y\<in>set (fst ?ro). valid_region edges c (set (fst y)) (fst y) (snd y) \<and> set (fst y) \<subseteq> set Ps"
  proof
    fix y assume "y \<in> set (fst ?ro)"
    then obtain z where z: "z \<in> set outs" "y = restrict_to (?src z) (snd z)" using ro by auto
    have o: "out_ok Ps srcs Us z" using outs z(1) by blast
    have v: "valid_region edges c (set (fst (?src z))) (fst (?src z)) (snd (?src z))" by (rule srcv(1)[OF z(1)])
    have "valid_region edges c (set (snd z)) (snd z) (snd (restrict_to (fst (?src z), snd (?src z)) (snd z)))"
      by (rule restrict_valid[OF v _ srcv(2)[OF z(1)] low]) (use o in \<open>simp add: out_ok_def\<close>)
    then show "valid_region edges c (set (fst y)) (fst y) (snd y) \<and> set (fst y) \<subseteq> set Ps"
      using z(2) o by (simp add: restrict_to_def out_ok_def)
  qed
  note C = Bs.rows.rcombine_spec[OF Ps kv, of bo]
  have xv: "tval x = (fst (tval (rcomb Ps (fst ?ro) bo (replicate N False) (replicate N 0))),
      (xw, fst (snd (tval (rcomb Ps (fst ?ro) bo (replicate N False) (replicate N 0)))),
        snd (snd (tval (rcomb Ps (fst ?ro) bo (replicate N False) (replicate N 0)))), fst (snd ?ro), snd (snd ?ro)))"
    by (simp add: x_def router_def Wd w(2,3,4))
  show "fst (tval x) = Bs.rows.combine Ps (map (\<lambda>z. restrict_to (?src z) (snd z)) outs) bo"
    using xv C(1) ro by simp
  show "bws_ok (snd (tval x))" using xv C(1) M(2,3) w(1) by (simp add: bws_ok_def)
  have kw: "Bs.rows.kid_work (fst ?ro) = sum_list (map (\<lambda>z. length (snd z) + sum_list (map (deg (st True)) (snd z))) outs)"
    unfolding ro Bs.rows.kid_work_def by (simp add: restrict_to_def comp_def)
  have tx: "ttime x = (2 * length outs + 1) + 1 + ttime (rmany ?S ?tg (replicate N []) sq) +
      ttime (rcomb Ps (fst ?ro) bo (replicate N False) (replicate N 0))"
    by (simp add: x_def router_def Wd w(2,3,4))
  have tm: "ttime (rmany ?S ?tg (replicate N []) sq) \<le>
      15 * (sum_list (map (length \<circ> fst) srcs) + length Us + sum_list (map (length \<circ> snd) outs) + length srcs + length outs + 2)"
    using M(4) by (simp add: comp_def)
  have lro: "length (fst ?ro) = length outs" using ro by simp
  show "ttime x \<le> 15 * (sum_list (map (length \<circ> fst) srcs) + length Us + sum_list (map (length \<circ> snd) outs) + length srcs + length outs + 2) +
      180 * Suc bo * (length Ps + sum_list (map (deg (st True)) Ps) +
        sum_list (map (\<lambda>z. length (snd z) + sum_list (map (deg (st True)) (snd z))) outs)) + 4 * length Ps + 3 * length outs + 6"
    using tx tm C(2) kw lro by simp
qed


subsection \<open>The inner merge\<close>

definition mark_none :: "bool \<Rightarrow> (nat option \<times> nat list) list \<Rightarrow> bool list \<Rightarrow> bool list" where
  "mark_none x outs a = fold (\<lambda>z a. if fst z = None then fold (\<lambda>v a. a[v := x]) (snd z) a else a) outs a"

text \<open>Marking passes over every target set and writes the cells of those of the inner merge;
  the targets of the inner merge are filtered one source at a time.\<close>

primrec tmark_none :: "bool \<Rightarrow> (nat option \<times> nat list) list \<Rightarrow> bool list \<Rightarrow> bool list tick" where
  "tmark_none x [] a = step 1 a"
| "tmark_none x (z # zs) a = do {
     a1 \<leftarrow> tfoldl 1 (\<lambda>v a. if fst z = None then a[v := x] else a) (snd z) a;
     tmark_none x zs a1 }"

lemma fold_if_none: "fold (\<lambda>v a. if b then g v a else a) xs a = (if b then fold g xs a else a)"
  by (induction xs arbitrary: a) auto

lemma tmark_none_eq:
  "tmark_none x outs a = step (sum_list (map (length \<circ> snd) outs) + length outs + 1) (mark_none x outs a)"
proof (induction outs arbitrary: a)
  case Nil show ?case by (rule tick_eqI) (simp_all add: mark_none_def)
next
  case (Cons z zs)
  show ?case unfolding tmark_none.simps Cons.IH
    by (rule tick_eqI) (simp_all add: tfoldl_parts mark_none_def fold_if_none comp_def)
qed

function ttgi :: "(nat list \<times> int list) list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list) list tick" where
  "ttgi srcs mb i = (if i < length srcs then do {
       f \<leftarrow> tfilter 1 (\<lambda>v. mb ! v) (fst (srcs ! i));
       ys \<leftarrow> ttgi srcs mb (Suc i);
       step 3 ((i, f) # ys) }
     else step 1 [])"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(srcs, mb, i). length srcs - i)") auto

declare ttgi.simps [simp del]

lemma ttgi_eq: "ttgi srcs mb i = step (2 * sum_list (map (\<lambda>j. length (fst (srcs ! j))) [i..<length srcs]) + 4 * (length srcs - i) + 1)
    (map (\<lambda>j. (j, filter (\<lambda>v. mb ! v) (fst (srcs ! j)))) [i..<length srcs])"
proof (induction "length srcs - i" arbitrary: i)
  case 0 then show ?case by (subst ttgi.simps) (rule tick_eqI; simp)
next
  case (Suc n)
  then have i: "i < length srcs" and n: "length srcs - Suc i = n" "length srcs - i = Suc n" by simp_all
  have u: "[i..<length srcs] = i # [Suc i..<length srcs]" using i by (rule upt_conv_Cons)
  have IH: "ttgi srcs mb (Suc i) = step (2 * sum_list (map (\<lambda>j. length (fst (srcs ! j))) [Suc i..<length srcs]) + 4 * n + 1)
      (map (\<lambda>j. (j, filter (\<lambda>v. mb ! v) (fst (srcs ! j)))) [Suc i..<length srcs])"
    using Suc.hyps(1)[OF n(1)[symmetric]] unfolding n(1) .
  show ?case unfolding n(2) using i
    by (subst ttgi.simps) (rule tick_eqI; simp add: u IH tfilter_eq max_def)
qed

lemma ttgi_zip:
  assumes "length rs = length ks"
  shows "ttgi (zip (map fst ks) (map ret_of rs)) mb 0 = step (2 * sum_list (map (length \<circ> fst) ks) + 4 * length ks + 1)
    (map (\<lambda>i. (i, filter (\<lambda>v. mb ! v) (fst (zip (map fst ks) (map ret_of rs) ! i)))) [0..<length (zip (map fst ks) (map ret_of rs))])"
proof -
  have e1: "map (\<lambda>j. length (fst (zip (map fst ks) (map ret_of rs) ! j))) [0..<length (zip (map fst ks) (map ret_of rs))] =
      map (length \<circ> fst) ks" using assms by (intro nth_equalityI) auto
  have e2: "length (zip (map fst ks) (map ret_of rs)) - 0 = length ks" using assms by simp
  show ?thesis unfolding ttgi_eq[of _ _ 0] e1 e2 ..
qed

definition rinner :: "nat list \<Rightarrow> (nat list \<times> nat) list \<Rightarrow> nat \<Rightarrow> (nat option \<times> nat list) list \<Rightarrow> nat \<Rightarrow>
    mresult list \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick" where
  rinner_flat: "rinner Ps ks bi outs bo rs W = (case W of (xw, mb, ix, mm, sq) \<Rightarrow> do {
     srcs \<leftarrow> tupt 1 (\<lambda>i. (fst (ks ! i), ret_of (rs ! i))) 0 (length ks);
     mb1 \<leftarrow> tmark_none True outs mb;
     Us \<leftarrow> tfilt (\<lambda>v. mb1 ! v) Ps;
     tgi \<leftarrow> ttgi srcs mb1 0;
     mb2 \<leftarrow> tmark_none False outs mb1;
     ri \<leftarrow> rmany srcs tgi mm sq;
     ru \<leftarrow> rcomb Us (fst ri) bi mb2 ix;
     (case fst ru of NegCycle \<Rightarrow> tret (NegCycle, (xw, fst (snd ru), snd (snd ru), fst (snd ri), snd (snd ri)))
      | Return yu \<Rightarrow> router Ps (length srcs) outs bo srcs Us yu (xw, fst (snd ru), snd (snd ru), fst (snd ri), snd (snd ri))) })"

text \<open>With one result per kid, the loops equal the steps that charge their passes.\<close>

lemma rinner_def:
  assumes "length rs = length ks"
  shows "rinner Ps ks bi outs bo rs W = (case W of (xw, mb, ix, mm, sq) \<Rightarrow> do {
     srcs \<leftarrow> step (2 * length ks + 1) (zip (map fst ks) (map ret_of rs));
     mb1 \<leftarrow> step (sum_list (map (length \<circ> snd) outs) + length outs + 1) (mark_none True outs mb);
     Us \<leftarrow> step (length Ps + 1) (filter (\<lambda>v. mb1 ! v) Ps);
     tgi \<leftarrow> step (2 * sum_list (map (length \<circ> fst) ks) + 4 * length ks + 1)
       (map (\<lambda>i. (i, filter (\<lambda>v. mb1 ! v) (fst (srcs ! i)))) [0..<length srcs]);
     mb2 \<leftarrow> step (sum_list (map (length \<circ> snd) outs) + length outs + 1) (mark_none False outs mb1);
     ri \<leftarrow> rmany srcs tgi mm sq;
     ru \<leftarrow> rcomb Us (fst ri) bi mb2 ix;
     (case fst ru of NegCycle \<Rightarrow> tret (NegCycle, (xw, fst (snd ru), snd (snd ru), fst (snd ri), snd (snd ri)))
      | Return yu \<Rightarrow> router Ps (length srcs) outs bo srcs Us yu (xw, fst (snd ru), snd (snd ru), fst (snd ri), snd (snd ri))) })"
proof -
  have z: "map (\<lambda>i. (fst (ks ! i), ret_of (rs ! i))) [0..<length ks] = zip (map fst ks) (map ret_of rs)"
    using assms by (intro nth_equalityI) auto
  obtain xw mb ix mm sq where Wd: "W = (xw, mb, ix, mm, sq)" by (cases W) auto
  show ?thesis unfolding rinner_flat Wd prod.case tupt_eq tmark_none_eq tfilt_eq z one_add_one diff_zero
    by (rule tbind_cong[OF refl], simp only: tick_simps ttgi_zip[OF assms])
qed

definition none_union :: "(nat option \<times> nat list) list \<Rightarrow> nat set" where
  "none_union outs = \<Union>(set (map (set \<circ> snd) (filter (\<lambda>z. fst z = None) outs)))"

lemma mark_none_true:
  assumes "length a = N" "\<forall>v<N. \<not> a ! v" "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "length (mark_none True outs a) = N" "\<And>v. v < N \<Longrightarrow> mark_none True outs a ! v = (v \<in> none_union outs)"
proof -
  note F = fold_outs_mark[OF assms(1,3), of True, folded mark_none_def]
  show "length (mark_none True outs a) = N" using F by blast
  fix v assume "v < N"
  then show "mark_none True outs a ! v = (v \<in> none_union outs)" using F assms(2) by (auto simp: none_union_def)
qed

lemma mark_none_false:
  assumes "length a = N" "\<And>v. v < N \<Longrightarrow> a ! v = (v \<in> none_union outs)" "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}"
  shows "mark_none False outs a = replicate N False"
proof -
  note F = fold_outs_mark[OF assms(1,3), of False, folded mark_none_def]
  show ?thesis
  proof (rule nth_equalityI)
    show "length (mark_none False outs a) = length (replicate N False)" using F by simp
    fix v assume "v < length (mark_none False outs a)"
    then have v: "v < N" using F by simp
    show "mark_none False outs a ! v = replicate N False ! v" using F v assms(2)[OF v] by (auto simp: none_union_def)
  qed
qed

lemma len_filter_vol: "distinct l \<Longrightarrow> set l \<subseteq> {..<N} \<Longrightarrow>
    length (filter Q l) + sum_list (map (deg (st True)) (filter Q l)) \<le> sum ((!) masses) (set l \<inter> {v. Q v})"
proof -
  assume d: "distinct l" and l: "set l \<subseteq> {..<N}"
  have "length (filter Q l) + sum_list (map (deg (st True)) (filter Q l)) \<le> sum ((!) masses) (set (filter Q l))"
    by (rule vol_list) (use d l in auto)
  then show ?thesis by (simp add: Int_def conj_commute)
qed

lemma map_upt_nth: "map (\<lambda>i. f (xs ! i)) [0..<length xs] = map f xs"
  by (rule nth_equalityI) auto

lemma sum_list_le_map: "(\<And>x. x \<in> set l \<Longrightarrow> f x \<le> g x) \<Longrightarrow> sum_list (map f l) \<le> sum_list (map (g::'a \<Rightarrow> nat) l)"
  by (rule sum_list_mono) auto

lemma rinner_spec:
  fixes bi bo :: nat
  assumes Ps: "sorted_wrt (<) Ps" "set Ps \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
    and outs: "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
        (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
    and rs: "length rs = length ks" "\<forall>i<length ks. \<exists>ys. rs ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    and W: "bws_ok W"
  defines "x \<equiv> rinner Ps ks bi outs bo rs W" and "srcs \<equiv> zip (map fst ks) (map ret_of rs)" and "U \<equiv> none_union outs"
  shows "fst (tval x) = (case Bs.rows.combine (filter (\<lambda>v. v \<in> U) Ps) (map (\<lambda>z. restrict_to z (filter (\<lambda>v. v \<in> U) (fst z))) srcs) bi of
      NegCycle \<Rightarrow> NegCycle
    | Return ys \<Rightarrow> Bs.rows.combine Ps (map (\<lambda>z. restrict_to (case fst z of None \<Rightarrow> (filter (\<lambda>v. v \<in> U) Ps, ys) | Some i \<Rightarrow> srcs ! i) (snd z)) outs) bo)"
    "bws_ok (snd (tval x))"
    "ttime x \<le> 180 * (Suc bi * (sum ((!) masses) U + sum_list (map (\<lambda>z. sum ((!) masses) (set (fst z) \<inter> U)) ks)) +
        Suc bo * (sum ((!) masses) (set Ps) + sum_list (map (\<lambda>z. sum ((!) masses) (set (snd z))) outs))) +
      50 * sum_list (map (length \<circ> fst) ks) + 20 * sum_list (map (length \<circ> snd) outs) + 30 * length Ps + 60 * length ks + 20 * length outs + 80"
proof -
  obtain xw mb ix mm sq where Wd: "W = (xw, mb, ix, mm, sq)" by (cases W) auto
  have w: "band_ram.rws_ok N r k w xw" "mb = replicate N False" "ix = replicate N 0" "mm = replicate N []" "length sq = N"
    using W Wd by (simp_all add: bws_ok_def)
  have dPs: "distinct Ps" using Ps(1) by (simp add: strict_sorted_iff)
  have oN: "\<forall>z\<in>set outs. set (snd z) \<subseteq> {..<N}" using outs Ps(2) by blast
  have UP: "U \<subseteq> set Ps" using outs unfolding U_def none_union_def by auto
  have ls: "length srcs = length ks" using rs(1) by (simp add: srcs_def)
  have sn: "srcs ! i = (fst (ks ! i), ret_of (rs ! i))" if "i < length ks" for i using that rs(1) by (simp add: srcs_def)
  have fs: "map fst srcs = map fst ks" using rs(1) by (simp add: srcs_def)
  have kN: "set (fst (ks ! i)) \<subseteq> {..<N}" "distinct (fst (ks ! i))" if "i < length ks" for i
  proof -
    have "sorted_wrt (<) (fst (ks ! i)) \<and> set (fst (ks ! i)) \<subseteq> set Ps" using ks nth_mem[OF that] by blast
    then show "set (fst (ks ! i)) \<subseteq> {..<N}" "distinct (fst (ks ! i))" using Ps(2) by (blast, simp add: strict_sorted_iff)
  qed
  have sv: "valid_region edges c (set (fst (srcs ! i))) (fst (srcs ! i)) (snd (srcs ! i))" if "i < length ks" for i
    using rs(2) that sn[OF that] by auto
  have good: "\<forall>z\<in>set srcs. good_src z"
  proof
    fix z assume "z \<in> set srcs"
    then obtain i where i: "i < length ks" "z = srcs ! i" using ls by (auto simp: in_set_conv_nth)
    show "good_src z" using valid_src[OF sv[OF i(1)]] kN(1)[OF i(1)] sn[OF i(1)] i(2) by (cases z) simp
  qed
  let ?mb1 = "mark_none True outs (replicate N False)"
  have nf: "\<forall>v<N. \<not> replicate N False ! v" by simp
  note M1 = mark_none_true[OF length_replicate nf oN]
  have m1: "?mb1 ! v = (v \<in> U)" if "v < N" for v using M1(2)[OF that] by (simp add: U_def)
  have Us: "filter (\<lambda>v. ?mb1 ! v) Ps = filter (\<lambda>v. v \<in> U) Ps"
    by (rule filter_cong[OF refl]) (use m1 Ps(2) in auto)
  have Fi: "filter (\<lambda>v. ?mb1 ! v) (fst (srcs ! i)) = filter (\<lambda>v. v \<in> U) (fst (srcs ! i))" if "i < length srcs" for i
    by (rule filter_cong[OF refl]) (use m1 kN(1) that ls sn in auto)
  let ?tg = "map (\<lambda>i. (i, filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))) [0..<length srcs]"
  have tg: "map (\<lambda>i. (i, filter (\<lambda>v. ?mb1 ! v) (fst (srcs ! i)))) [0..<length srcs] = ?tg"
    by (rule map_cong[OF refl]) (use Fi in auto)
  have mb2: "mark_none False outs ?mb1 = replicate N False"
    by (rule mark_none_false[OF M1(1) _ oN]) (use m1 in \<open>simp add: U_def\<close>)
  have S: "\<forall>z\<in>set srcs. src_ok N z" using good by (simp add: good_src_def)
  have T: "\<forall>t\<in>set ?tg. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    using kN(2) ls sn by auto
  note R = rmany_spec[OF S T w(5)]
  let ?ri = "tval (rmany srcs ?tg (replicate N []) sq)"
  have ri: "fst ?ri = map (\<lambda>z. restrict_to z (filter (\<lambda>v. v \<in> U) (fst z))) srcs"
    using R(1) map_upt_nth[of "\<lambda>z. restrict_to z (filter (\<lambda>v. v \<in> U) (fst z))" srcs] by (simp add: comp_def)
  let ?Us = "filter (\<lambda>v. v \<in> U) Ps"
  have dUs: "distinct ?Us" "set ?Us \<subseteq> {..<N}" using dPs Ps(2) by auto
  have sUs: "set ?Us = U" using UP by auto
  have kv: "\<forall>y\<in>set (fst ?ri). valid_region edges c (set (fst y)) (fst y) (snd y) \<and> set (fst y) \<subseteq> set ?Us"
  proof
    fix y assume "y \<in> set (fst ?ri)"
    then obtain i where i: "i < length ks" "y = restrict_to (srcs ! i) (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))"
      using ri ls by (auto simp: in_set_conv_nth)
    have d: "distinct (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))" using kN(2)[OF i(1)] sn[OF i(1)] by simp
    have "valid_region edges c (set (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))) (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))
        (snd (restrict_to (fst (srcs ! i), snd (srcs ! i)) (filter (\<lambda>v. v \<in> U) (fst (srcs ! i)))))"
      by (rule restrict_valid[OF sv[OF i(1)] d _ low]) auto
    moreover have "set (filter (\<lambda>v. v \<in> U) (fst (srcs ! i))) \<subseteq> set ?Us" using sUs by auto
    ultimately show "valid_region edges c (set (fst y)) (fst y) (snd y) \<and> set (fst y) \<subseteq> set ?Us"
      using i(2) by (simp add: restrict_to_def)
  qed
  note C = Bs.rows.rcombine_spec[OF dUs kv, of bi]
  let ?ru = "tval (rcomb ?Us (fst ?ri) bi (replicate N False) (replicate N 0))"
  let ?W1 = "(xw, fst (snd ?ru), snd (snd ?ru), fst (snd ?ri), snd (snd ?ri))"
  have W1: "bws_ok ?W1" using C(1) R(2,3) w(1) by (simp add: bws_ok_def)
  let ?rt = "\<lambda>yu. router Ps (length srcs) outs bo srcs ?Us yu ?W1"
  have tv: "tval x = (case fst ?ru of NegCycle \<Rightarrow> (NegCycle, ?W1) | Return yu \<Rightarrow> tval (?rt yu))"
    unfolding x_def rinner_def[OF rs(1)] Wd w(2,3,4) prod.case by (simp add: srcs_def[symmetric] Us tg mb2 split: mresult.split)
  have tt: "ttime x = (2 * length ks + 1) + (sum_list (map (length \<circ> snd) outs) + length outs + 1) + (length Ps + 1) +
      (2 * sum_list (map (length \<circ> fst) ks) + 4 * length ks + 1) + (sum_list (map (length \<circ> snd) outs) + length outs + 1) +
      ttime (rmany srcs ?tg (replicate N []) sq) + ttime (rcomb ?Us (fst ?ri) bi (replicate N False) (replicate N 0)) +
      (case fst ?ru of NegCycle \<Rightarrow> 0 | Return yu \<Rightarrow> ttime (?rt yu))"
    unfolding x_def rinner_def[OF rs(1)] Wd w(2,3,4) prod.case by (simp add: srcs_def[symmetric] Us tg mb2 split: mresult.split)
  have fru: "fst ?ru = Bs.rows.combine ?Us (map (\<lambda>z. restrict_to z (filter (\<lambda>v. v \<in> U) (fst z))) srcs) bi"
    using C(1) ri by simp
  have outok: "\<forall>z\<in>set outs. out_ok Ps srcs ?Us z"
  proof
    fix z assume z: "z \<in> set outs"
    have o: "sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
        (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))" using outs z by blast
    have nu: "fst z = None \<Longrightarrow> set (snd z) \<subseteq> U" using z unfolding U_def none_union_def by auto
    show "out_ok Ps srcs ?Us z"
    proof (cases "fst z")
      case None then show ?thesis using o nu sUs by (simp add: out_ok_def strict_sorted_iff)
    next
      case (Some i) then show ?thesis using o ls sn by (simp add: out_ok_def strict_sorted_iff)
    qed
  qed
  have rt: "fst (tval (?rt yu)) = Bs.rows.combine Ps (map (\<lambda>z. restrict_to (case fst z of None \<Rightarrow> (?Us, yu) | Some i \<Rightarrow> srcs ! i) (snd z)) outs) bo"
      "bws_ok (snd (tval (?rt yu)))"
      "ttime (?rt yu) \<le> 15 * (sum_list (map (length \<circ> fst) srcs) + length ?Us + sum_list (map (length \<circ> snd) outs) + length srcs + length outs + 2) +
        180 * Suc bo * (length Ps + sum_list (map (deg (st True)) Ps) +
          sum_list (map (\<lambda>z. length (snd z) + sum_list (map (deg (st True)) (snd z))) outs)) + 4 * length Ps + 3 * length outs + 6"
    if r: "fst ?ru = Return yu" for yu
  proof -
    have "valid_region edges c (set ?Us) ?Us yu" by (rule Bs.rows.combine_valid[OF dUs kv]) (use r C(1) in simp)
    then have gu: "good_src (?Us, yu)" using valid_src dUs(2) by blast
    note RT = router_spec[OF good gu dPs Ps(2) outok W1, of bo]
    show "fst (tval (?rt yu)) = Bs.rows.combine Ps (map (\<lambda>z. restrict_to (case fst z of None \<Rightarrow> (?Us, yu) | Some i \<Rightarrow> srcs ! i) (snd z)) outs) bo"
      "bws_ok (snd (tval (?rt yu)))" using RT(1,2) by simp_all
    show "ttime (?rt yu) \<le> 15 * (sum_list (map (length \<circ> fst) srcs) + length ?Us + sum_list (map (length \<circ> snd) outs) + length srcs + length outs + 2) +
        180 * Suc bo * (length Ps + sum_list (map (deg (st True)) Ps) +
          sum_list (map (\<lambda>z. length (snd z) + sum_list (map (deg (st True)) (snd z))) outs)) + 4 * length Ps + 3 * length outs + 6"
      by (rule RT(3))
  qed
  show "fst (tval x) = (case Bs.rows.combine ?Us (map (\<lambda>z. restrict_to z (filter (\<lambda>v. v \<in> U) (fst z))) srcs) bi of
      NegCycle \<Rightarrow> NegCycle
    | Return ys \<Rightarrow> Bs.rows.combine Ps (map (\<lambda>z. restrict_to (case fst z of None \<Rightarrow> (?Us, ys) | Some i \<Rightarrow> srcs ! i) (snd z)) outs) bo)"
  proof (cases "fst ?ru")
    case NegCycle then show ?thesis using tv fru by simp
  next
    case (Return yu) then show ?thesis using tv fru rt(1)[OF Return] by simp
  qed
  show "bws_ok (snd (tval x))"
  proof (cases "fst ?ru")
    case NegCycle then show ?thesis using tv W1 by simp
  next
    case (Return yu) then show ?thesis using tv rt(2)[OF Return] by simp
  qed
  let ?SK = "sum_list (map (length \<circ> fst) ks)" and ?SO = "sum_list (map (length \<circ> snd) outs)"
  have skf: "sum_list (map (length \<circ> fst) srcs) = ?SK"
    using arg_cong[OF fs, of "\<lambda>l. sum_list (map length l)"] by (simp only: map_map)
  have tgs: "sum_list (map (length \<circ> snd) ?tg) \<le> ?SK"
  proof -
    have e: "map (length \<circ> snd) ?tg = map (\<lambda>z. length (filter (\<lambda>v. v \<in> U) (fst z))) srcs"
      using map_upt_nth[of "\<lambda>z. length (filter (\<lambda>v. v \<in> U) (fst z))" srcs] by (simp add: comp_def)
    have "sum_list (map (\<lambda>z. length (filter (\<lambda>v. v \<in> U) (fst z))) srcs) \<le> sum_list (map (length \<circ> fst) srcs)"
      by (rule sum_list_le_map) simp
    then show ?thesis using e skf by simp
  qed
  have ltg: "length ?tg = length ks" using ls by simp
  have tm: "ttime (rmany srcs ?tg (replicate N []) sq) \<le> 15 * (2 * ?SK + 2 * length ks + 1)"
    by (rule lin_tm[OF R(4) skf tgs ls ltg])
  have kw: "Bs.rows.kid_work (fst ?ri) \<le> sum_list (map (\<lambda>z. sum ((!) masses) (set (fst z) \<inter> U)) ks)"
  proof -
    have "Bs.rows.kid_work (fst ?ri) = sum_list (map (\<lambda>z. length (filter (\<lambda>v. v \<in> U) (fst z)) +
        sum_list (map (deg (st True)) (filter (\<lambda>v. v \<in> U) (fst z)))) srcs)"
      unfolding Bs.rows.kid_work_def ri by (simp add: restrict_to_def comp_def)
    also have "\<dots> \<le> sum_list (map (\<lambda>z. sum ((!) masses) (set (fst z) \<inter> U)) srcs)"
    proof (rule sum_list_le_map)
      fix z assume z: "z \<in> set srcs"
      then obtain i where i: "i < length ks" "z = srcs ! i" using ls by (auto simp: in_set_conv_nth)
      have dz: "distinct (fst z)" "set (fst z) \<subseteq> {..<N}" using kN[OF i(1)] sn[OF i(1)] i(2) by simp_all
      show "length (filter (\<lambda>v. v \<in> U) (fst z)) + sum_list (map (deg (st True)) (filter (\<lambda>v. v \<in> U) (fst z)))
          \<le> sum ((!) masses) (set (fst z) \<inter> U)"
        using len_filter_vol[OF dz, of "\<lambda>v. v \<in> U"] by simp
    qed
    also have "\<dots> = sum_list (map (\<lambda>z. sum ((!) masses) (set (fst z) \<inter> U)) ks)"
      using arg_cong[OF fs, of "\<lambda>l. sum_list (map (\<lambda>K. sum ((!) masses) (set K \<inter> U)) l)"] by (simp only: map_map comp_def)
    finally show ?thesis .
  qed
  have uv: "length ?Us + sum_list (map (deg (st True)) ?Us) \<le> sum ((!) masses) U"
    using len_filter_vol[OF dPs Ps(2), of "\<lambda>v. v \<in> U"] UP by (simp add: Int_absorb1)
  define Y1 where "Y1 = sum ((!) masses) U + sum_list (map (\<lambda>z. sum ((!) masses) (set (fst z) \<inter> U)) ks)"
  define Y2 where "Y2 = sum ((!) masses) (set Ps) + sum_list (map (\<lambda>z. sum ((!) masses) (set (snd z))) outs)"
  define A1 where "A1 = Suc bi * Y1"
  define A2 where "A2 = Suc bo * Y2"
  have q1: "length ?Us + sum_list (map (deg (st True)) ?Us) + Bs.rows.kid_work (fst ?ri) \<le> Y1" using uv kw unfolding Y1_def by linarith
  have p1: "180 * Suc bi * (length ?Us + sum_list (map (deg (st True)) ?Us) + Bs.rows.kid_work (fst ?ri)) \<le> 180 * A1"
    using mult_le_mono2[OF mult_le_mono2[OF q1, of "Suc bi"], of 180] unfolding A1_def by (simp only: mult.assoc)
  have lUs: "length ?Us \<le> length Ps" by simp
  have lri: "length (fst ?ri) = length ks" using ri ls by simp
  have tc: "ttime (rcomb ?Us (fst ?ri) bi (replicate N False) (replicate N 0)) \<le> 180 * A1 + 4 * length Ps + length ks + 4"
    by (rule lin_tc[OF C(2) p1 lUs lri])
  have q2: "length Ps + sum_list (map (deg (st True)) Ps) +
      sum_list (map (\<lambda>z. length (snd z) + sum_list (map (deg (st True)) (snd z))) outs) \<le> Y2"
  proof -
    have a: "length Ps + sum_list (map (deg (st True)) Ps) \<le> sum ((!) masses) (set Ps)" by (rule vol_list[OF dPs Ps(2)])
    have b: "sum_list (map (\<lambda>z. length (snd z) + sum_list (map (deg (st True)) (snd z))) outs) \<le>
        sum_list (map (\<lambda>z. sum ((!) masses) (set (snd z))) outs)"
    proof (rule sum_list_le_map)
      fix z assume z: "z \<in> set outs"
      have "sorted_wrt (<) (snd z)" "set (snd z) \<subseteq> {..<N}" using outs z oN by blast+
      then show "length (snd z) + sum_list (map (deg (st True)) (snd z)) \<le> sum ((!) masses) (set (snd z))"
        by (intro vol_list) (simp_all add: strict_sorted_iff)
    qed
    show ?thesis using a b unfolding Y2_def by linarith
  qed
  have p2: "180 * Suc bo * (length Ps + sum_list (map (deg (st True)) Ps) +
      sum_list (map (\<lambda>z. length (snd z) + sum_list (map (deg (st True)) (snd z))) outs)) \<le> 180 * A2"
    using mult_le_mono2[OF mult_le_mono2[OF q2, of "Suc bo"], of 180] unfolding A2_def by (simp only: mult.assoc)
  have tr: "(case fst ?ru of NegCycle \<Rightarrow> 0 | Return yu \<Rightarrow> ttime (?rt yu)) \<le>
      15 * (?SK + length Ps + ?SO + length ks + length outs + 2) + 180 * A2 + 4 * length Ps + 3 * length outs + 6"
  proof (cases "fst ?ru")
    case NegCycle then show ?thesis by simp
  next
    case (Return yu)
    have "ttime (?rt yu) \<le> 15 * (?SK + length Ps + ?SO + length ks + length outs + 2) + 180 * A2 + 4 * length Ps + 3 * length outs + 6"
      by (rule lin_tr[OF rt(3)[OF Return] skf lUs ls p2])
    then show ?thesis using Return by simp
  qed
  have fin: "ttime x \<le> 180 * (A1 + A2) + 50 * ?SK + 20 * ?SO + 30 * length Ps + 60 * length ks + 20 * length outs + 80"
    by (rule lin_fin[OF tt tm tc tr])
  then show "ttime x \<le> 180 * (Suc bi * (sum ((!) masses) U + sum_list (map (\<lambda>z. sum ((!) masses) (set (fst z) \<inter> U)) ks)) +
        Suc bo * (sum ((!) masses) (set Ps) + sum_list (map (\<lambda>z. sum ((!) masses) (set (snd z))) outs))) +
      50 * ?SK + 20 * ?SO + 30 * length Ps + 60 * length ks + 20 * length outs + 80"
    by (simp only: A1_def A2_def Y1_def Y2_def)
qed


subsection \<open>One node\<close>

definition rexec :: "(nat list \<Rightarrow> nat \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick) \<Rightarrow> rnode \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick" where
  rexec_flat: "rexec solve nd W = (case nd of RNode Ps ks t bi outs wd bo \<Rightarrow> do {
     a \<leftarrow> rsolve_kids solve ks W;
     neg \<leftarrow> texr 1 (\<lambda>i. fst a ! i = NegCycle) 0 (length (fst a));
     if neg then tret (NegCycle, snd a) else rinner Ps ks bi outs bo (fst a) (snd a) })"

lemma rexec_def: "rexec solve nd W = (case nd of RNode Ps ks t bi outs wd bo \<Rightarrow> do {
     a \<leftarrow> rsolve_kids solve ks W;
     neg \<leftarrow> step (length ks + 1) (NegCycle \<in> set (fst a));
     if neg then tret (NegCycle, snd a) else rinner Ps ks bi outs bo (fst a) (snd a) })"
proof (cases nd)
  case (RNode Ps ks t bi outs wd bo)
  have e: "(\<exists>u. 0 \<le> u \<and> u < length l \<and> l ! u = NegCycle) = (NegCycle \<in> set l)" for l :: "mresult list"
    by (auto simp: in_set_conv_nth)
  show ?thesis unfolding rexec_flat RNode rnode.case texr_eq e
    by (rule tbind_cong[OF refl]) (simp add: rsolve_kids_len)
qed

lemma done_none: "(None = done_labels q) = (NegCycle = q)"
  by (cases q) simp_all

lemma none_done: "(None \<in> set (map done_labels rl)) = (NegCycle \<in> set rl)"
  by (induction rl) (simp_all add: done_none)

lemma map_ks_done: "map (\<lambda>(K, e). done_labels (S K e)) (map (\<lambda>(l, e). (set l, e)) ks) = map done_labels (map (\<lambda>(Ks, e). S (set Ks) e) ks)"
  by (simp add: case_prod_unfold)

lemma the_done: "q \<noteq> NegCycle \<Longrightarrow> the (done_labels q) = ret_of q"
  by (cases q) simp_all

lemma map_the_done: "NegCycle \<notin> set rl \<Longrightarrow> map the (map done_labels rl) = map ret_of rl"
  by (induction rl) (auto simp: the_done)

lemma band_union_none: "band_union (map (\<lambda>(q, l). (q, set l)) outs) = none_union outs"
  by (induction outs) (auto simp: band_union_def none_union_def)

lemma merge_bill_rnode: "merge_bill (sum ((!) masses)) (nabs (RNode Ps ks t bi outs wd bo)) =
    Suc bi * (sum ((!) masses) (none_union outs) + sum_list (map (\<lambda>z. sum ((!) masses) (set (fst z) \<inter> none_union outs)) ks)) +
    Suc bo * (sum ((!) masses) (set Ps) + sum_list (map (\<lambda>z. sum ((!) masses) (set (snd z))) outs))"
proof -
  have u: "band_union (map (\<lambda>p. (fst p, set (snd p))) outs) = none_union outs"
    using band_union_none[of outs] by (simp add: case_prod_unfold)
  show ?thesis by (simp add: merge_bill_def nabs_def u comp_def case_prod_unfold del: mult_Suc)
qed

theorem rexec_spec:
  fixes S :: "nat set \<Rightarrow> nat \<Rightarrow> mresult" and F :: "nat list \<Rightarrow> nat \<Rightarrow> nat"
  assumes nd: "nsorted (RNode Ps ks t bi outs wd bo)" and law: "band_lawful edges c d (nabs (RNode Ps ks t bi outs wd bo))"
    and dom: "set Ps \<subseteq> V"
    and kids: "\<And>Ks e W. (Ks, e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow> fst (tval (solve Ks e W)) = S (set Ks) e \<and>
      bws_ok (snd (tval (solve Ks e W))) \<and> ttime (solve Ks e W) \<le> F Ks e"
    and ans: "\<And>Ks e. (Ks, e) \<in> set ks \<Longrightarrow> region_answer edges c (set Ks) Ks (S (set Ks) e)"
    and W: "bws_ok W"
  defines "x \<equiv> rexec solve (RNode Ps ks t bi outs wd bo) W"
  shows "fst (tval x) = execute_band sorted_list_of_set Bs.rows.combine S (nabs (RNode Ps ks t bi outs wd bo))"
    "bws_ok (snd (tval x))"
    "ttime x \<le> sum_list (map (\<lambda>(Ks, e). F Ks e + 1) ks) + 180 * merge_bill (sum ((!) masses)) (nabs (RNode Ps ks t bi outs wd bo)) +
      50 * sum_list (map (length \<circ> fst) ks) + 20 * sum_list (map (length \<circ> snd) outs) + 30 * length Ps + 61 * length ks + 20 * length outs + 81"
proof -
  let ?ksA = "map (\<lambda>(l, e). (set l, e)) ks" and ?outsA = "map (\<lambda>(q, l). (q, set l)) outs"
  have nab: "nabs (RNode Ps ks t bi outs wd bo) = Band_Node (set Ps) ?ksA t bi ?outsA wd bo" by (simp add: nabs_def)
  have so: "sorted_wrt (<) Ps" "\<forall>z\<in>set ks. sorted_wrt (<) (fst z)" "\<forall>z\<in>set outs. sorted_wrt (<) (snd z)"
    using nd by (simp_all add: nsorted_def)
  have PsN: "set Ps \<subseteq> {..<N}" using dom by simp
  have lw: "padded_refinement edges c t (set Ps) (map fst ?ksA)" "\<forall>i A. (Some i, A) \<in> set ?outsA \<longrightarrow> i < length ?ksA \<and> A \<subseteq> fst (?ksA ! i)"
  proof -
    have L: "padded_refinement edges c t (set Ps) (map fst ?ksA) \<and> 1 \<le> t \<and> 2*d \<le> Suc bi * t \<and> 2*d \<le> Suc bo * Suc wd \<and>
        (\<exists>tr. cut_ok edges c tr \<and> verts tr = set Ps \<and> map snd ?outsA = pieces wd tr) \<and>
        (\<forall>i A. (Some i, A) \<in> set ?outsA \<longrightarrow> i < length ?ksA \<and> A \<subseteq> fst (?ksA ! i))"
      using law unfolding nab band_lawful_def band_node.case .
    then show "padded_refinement edges c t (set Ps) (map fst ?ksA)"
      "\<forall>i A. (Some i, A) \<in> set ?outsA \<longrightarrow> i < length ?ksA \<and> A \<subseteq> fst (?ksA ! i)" by blast+
  qed
  have ku: "\<Union>(set (map fst ?ksA)) = set Ps" by (rule refinement_union[OF lw(1)])
  have ksub: "\<forall>z\<in>set ks. sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps"
  proof
    fix z assume z: "z \<in> set ks"
    have "set (fst z) \<in> set (map fst ?ksA)" using z by (auto simp: case_prod_unfold)
    then show "sorted_wrt (<) (fst z) \<and> set (fst z) \<subseteq> set Ps" using ku so(2) z by blast
  qed
  have osub: "\<forall>z\<in>set outs. sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))"
  proof
    fix z assume z: "z \<in> set outs"
    have m: "(fst z, set (snd z)) \<in> set ?outsA" using z by (auto simp: case_prod_unfold)
    have a: "set (snd z) \<subseteq> set Ps" by (rule lawful_outs[OF law[unfolded nab] m])
    have b: "case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i))"
    proof (cases "fst z")
      case (Some i)
      have m': "(Some i, set (snd z)) \<in> set ?outsA" using m Some by simp
      have h: "i < length ?ksA \<and> set (snd z) \<subseteq> fst (?ksA ! i)" by (rule lw(2)[rule_format, OF m'])
      then have il: "i < length ks" by simp
      have "fst (?ksA ! i) = set (fst (ks ! i))" using il by (simp add: case_prod_unfold)
      then show ?thesis using Some h il by simp
    qed simp
    show "sorted_wrt (<) (snd z) \<and> set (snd z) \<subseteq> set Ps \<and>
      (case fst z of None \<Rightarrow> True | Some i \<Rightarrow> i < length ks \<and> set (snd z) \<subseteq> set (fst (ks ! i)))" using so(3) z a b by blast
  qed
  have pk: "\<And>Ks e W. (Ks, e) \<in> set ks \<Longrightarrow> bws_ok W \<Longrightarrow> fst (tval (solve Ks e W)) = S (set Ks) e \<and>
      bws_ok (snd (tval (solve Ks e W))) \<and> ttime (solve Ks e W) \<le> F Ks e" by (rule kids)
  note K = rsolve_kids_spec[where solve=solve and ks=ks and S=S and F=F, OF pk W]
  let ?a = "tval (rsolve_kids solve ks W)"
  let ?rl = "map (\<lambda>(Ks, e). S (set Ks) e) ks"
  have fa: "fst ?a = ?rl" using K by blast
  have ex: "execute_band sorted_list_of_set Bs.rows.combine S (Band_Node (set Ps) ?ksA t bi ?outsA wd bo) =
      (if NegCycle \<in> set ?rl then NegCycle else
       let kl = zip (map (sorted_list_of_set \<circ> fst) ?ksA) (map the (map done_labels ?rl)); U = band_union ?outsA in
       case Bs.rows.combine (sorted_list_of_set U) (map (\<lambda>z. restrict_to z (sorted_list_of_set (set (fst z) \<inter> U))) kl) bi of
         NegCycle \<Rightarrow> NegCycle
       | Return ys \<Rightarrow> Bs.rows.combine (sorted_list_of_set (set Ps))
           (map (\<lambda>(src, A). restrict_to (case src of None \<Rightarrow> (sorted_list_of_set U, ys) | Some i \<Rightarrow> kl ! i) (sorted_list_of_set A)) ?outsA) bo)"
    by (simp only: execute_band.simps Let_def map_ks_done[of S ks] none_done)
  have Wa: "bws_ok (snd ?a)" and ta: "ttime (rsolve_kids solve ks W) \<le> sum_list (map (\<lambda>(Ks, e). F Ks e + 1) ks)" using K by blast+
  have tx: "tval x = (if NegCycle \<in> set ?rl then (NegCycle, snd ?a) else tval (rinner Ps ks bi outs bo ?rl (snd ?a)))"
    unfolding x_def rexec_def rnode.case by (simp add: fa)
  have ttx: "ttime x = ttime (rsolve_kids solve ks W) + (length ks + 1) +
      (if NegCycle \<in> set ?rl then 0 else ttime (rinner Ps ks bi outs bo ?rl (snd ?a)))"
    unfolding x_def rexec_def rnode.case by (simp add: fa)
  let ?B = "sum_list (map (\<lambda>(Ks, e). F Ks e + 1) ks) + 180 * merge_bill (sum ((!) masses)) (nabs (RNode Ps ks t bi outs wd bo)) +
      50 * sum_list (map (length \<circ> fst) ks) + 20 * sum_list (map (length \<circ> snd) outs) + 30 * length Ps + 61 * length ks + 20 * length outs + 81"
  have all: "fst (tval x) = execute_band sorted_list_of_set Bs.rows.combine S (nabs (RNode Ps ks t bi outs wd bo)) \<and>
    bws_ok (snd (tval x)) \<and> ttime x \<le> ?B"
  proof (cases "NegCycle \<in> set ?rl")
    case True
    have "ttime x \<le> ?B"
      by (rule lin_ex[OF _ ta, where b=0]) (use ttx True in simp_all)
    then show ?thesis using tx ex True Wa unfolding nab by simp
  next
    case neg: False
    have rl1: "length ?rl = length ks" by simp
    have rl2: "\<forall>i<length ks. \<exists>ys. ?rl ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
    proof (intro allI impI)
      fix i assume i: "i < length ks"
      have m: "(fst (ks ! i), snd (ks ! i)) \<in> set ks" using i by simp
      have e: "?rl ! i = S (set (fst (ks ! i))) (snd (ks ! i))" using i by (simp add: case_prod_unfold)
      have "?rl ! i \<noteq> NegCycle" using neg i by (metis length_map nth_mem)
      then obtain ys where ys: "?rl ! i = Return ys" by (cases "?rl ! i") auto
      have "region_answer edges c (set (fst (ks ! i))) (fst (ks ! i)) (S (set (fst (ks ! i))) (snd (ks ! i)))" by (rule ans[OF m])
      then show "\<exists>ys. ?rl ! i = Return ys \<and> valid_region edges c (set (fst (ks ! i))) (fst (ks ! i)) ys"
        using ys e by (simp add: region_answer_def)
    qed
    note RI = rinner_spec[where bi=bi and bo=bo, OF so(1) PsN ksub osub rl1 rl2 Wa]
    let ?srcs = "zip (map fst ks) (map ret_of ?rl)" and ?U = "none_union outs"
    let ?Ub = "band_union ?outsA" and ?klb = "zip (map (sorted_list_of_set \<circ> fst) ?ksA) (map the (map done_labels ?rl))"
    have ex2: "execute_band sorted_list_of_set Bs.rows.combine S (nabs (RNode Ps ks t bi outs wd bo)) =
       (case Bs.rows.combine (sorted_list_of_set ?Ub) (map (\<lambda>z. restrict_to z (sorted_list_of_set (set (fst z) \<inter> ?Ub))) ?klb) bi of
         NegCycle \<Rightarrow> NegCycle
       | Return ys \<Rightarrow> Bs.rows.combine (sorted_list_of_set (set Ps))
           (map (\<lambda>(src, A). restrict_to (case src of None \<Rightarrow> (sorted_list_of_set ?Ub, ys) | Some i \<Rightarrow> ?klb ! i) (sorted_list_of_set A)) ?outsA) bo)"
      using ex[unfolded Let_def] unfolding nab by (simp only: neg if_False)
    have Ub: "?Ub = ?U" by (rule band_union_none)
    have UP: "?U \<subseteq> set Ps" using osub unfolding none_union_def by auto
    have e1: "map (sorted_list_of_set \<circ> fst) ?ksA = map fst ks"
    proof -
      have "map (sorted_list_of_set \<circ> fst) ?ksA = map (\<lambda>z. sorted_list_of_set (set (fst z))) ks" by (simp add: case_prod_unfold comp_def)
      also have "\<dots> = map fst ks" by (rule map_cong[OF refl], rule sorted_set_eq) (use so(2) in blast)
      finally show ?thesis .
    qed
    have e2: "map the (map done_labels ?rl) = map ret_of ?rl"
      by (rule map_the_done[OF neg])
    have kl: "?klb = ?srcs" by (simp only: e1 e2)
    have A1: "sorted_list_of_set ?Ub = filter (\<lambda>v. v \<in> ?U) Ps" unfolding Ub by (rule sorted_filter_set[OF so(1) UP])
    have A2: "map (\<lambda>z. restrict_to z (sorted_list_of_set (set (fst z) \<inter> ?Ub))) ?klb = map (\<lambda>z. restrict_to z (filter (\<lambda>v. v \<in> ?U) (fst z))) ?srcs"
      unfolding kl Ub
    proof (rule map_cong[OF refl])
      fix z assume z: "z \<in> set ?srcs"
      have fz: "fst z \<in> set (map fst ks)" using set_zip_leftD[of "fst z" "snd z" "map fst ks" "map ret_of ?rl"] z by simp
      have sz: "sorted_wrt (<) (fst z)" using so(2) fz by auto
      have "sorted_list_of_set (set (fst z) \<inter> ?U) = filter (\<lambda>v. v \<in> set (fst z) \<inter> ?U) (fst z)" by (rule sorted_filter_set[OF sz]) blast
      also have "\<dots> = filter (\<lambda>v. v \<in> ?U) (fst z)" by (rule filter_cong) auto
      finally show "restrict_to z (sorted_list_of_set (set (fst z) \<inter> ?U)) = restrict_to z (filter (\<lambda>v. v \<in> ?U) (fst z))" by simp
    qed
    have A3: "sorted_list_of_set (set Ps) = Ps" by (rule sorted_set_eq[OF so(1)])
    have A4: "map (\<lambda>(src, A). restrict_to (case src of None \<Rightarrow> (filter (\<lambda>v. v \<in> ?U) Ps, ys) | Some i \<Rightarrow> ?klb ! i) (sorted_list_of_set A)) ?outsA =
        map (\<lambda>z. restrict_to (case fst z of None \<Rightarrow> (filter (\<lambda>v. v \<in> ?U) Ps, ys) | Some i \<Rightarrow> ?srcs ! i) (snd z)) outs" for ys
      unfolding kl unfolding map_map comp_def by (rule map_cong[OF refl]) (simp add: case_prod_unfold sorted_set_eq so(3))
    have val: "execute_band sorted_list_of_set Bs.rows.combine S (nabs (RNode Ps ks t bi outs wd bo)) = fst (tval x)"
      using ex2 unfolding A1 A2 A3 A4 using RI(1) tx neg by simp
    have r3: "ttime (rinner Ps ks bi outs bo ?rl (snd ?a)) \<le> 180 * merge_bill (sum ((!) masses)) (nabs (RNode Ps ks t bi outs wd bo)) +
        50 * sum_list (map (length \<circ> fst) ks) + 20 * sum_list (map (length \<circ> snd) outs) + 30 * length Ps + 60 * length ks + 20 * length outs + 80"
      using RI(3) unfolding merge_bill_rnode .
    have "ttime x \<le> ?B"
      by (rule lin_ex[OF _ ta r3]) (use ttx neg in simp)
    then show ?thesis using val RI(2) tx neg by simp
  qed
  then show "fst (tval x) = execute_band sorted_list_of_set Bs.rows.combine S (nabs (RNode Ps ks t bi outs wd bo))"
    "bws_ok (snd (tval x))" "ttime x \<le> ?B" by blast+
qed


end

subsection \<open>The recursion\<close>

fun ntsum :: "('v call \<Rightarrow> nat) \<Rightarrow> 'v call \<Rightarrow> nat" where
  "ntsum f (Call P d cs) = f (Call P d cs) + sum_list (map (ntsum f) cs)"

lemma real_sum_list_map: "(\<And>x. x \<in> set xs \<Longrightarrow> real (f x) = g x) \<Longrightarrow> real (sum_list (map f xs)) = sum_list (map g xs)"
  by (induction xs) auto

lemma sum_list_filter_zero: "(\<And>x. x \<in> set xs \<Longrightarrow> \<not> P x \<Longrightarrow> g x = 0) \<Longrightarrow>
    sum_list (map g (filter P xs)) = sum_list (map (g :: 'a \<Rightarrow> nat) xs)"
  by (induction xs) auto

lemma bits_le_levels: "bits v \<le> band_levels v"
proof -
  let ?k = "bits (bits v - 1)"
  have "?k - 1 < 8 * band_bits v" unfolding band_bits_def by (rule lt_mult_suc_div) simp
  then have k: "?k \<le> 8 * band_bits v" by arith
  have "bits v - 1 < 2^?k" by (rule less_two_power_bits)
  then have "bits v \<le> 2^?k" by arith
  also have "\<dots> \<le> 2^(8 * band_bits v)" by (rule power_increasing) (use k in simp_all)
  also have "\<dots> = band_levels v" by (simp add: band_levels_def power_mult[symmetric] mult.commute)
  finally show ?thesis .
qed

text \<open>With \<open>r = k = \<lfloor>\<surd>w\<rfloor> + 1\<close> digits the radix queue is \<open>O(\<surd>w)\<close> per operation, so a band
  node's search constant is at most \<open>1270 (\<surd>L + 1)\<close> once the key width is at most \<open>L\<close>.\<close>

lemma radix_shape_bound:
  fixes w L :: nat
  assumes wL: "w \<le> L"
  shows "4 * (53 + 15 * (Discrete.sqrt w + 1) + 7 * (Discrete.log ((Discrete.sqrt w + 1) * 2^(Discrete.sqrt w + 1) + 2) + 3)) + 840
    \<le> 1270 * Suc (Discrete.sqrt L)"
proof -
  let ?s = "Discrete.sqrt w"
  have a: "?s + 1 < 2^(?s + 1)" by (rule less_exp)
  have "(?s + 1) * 2^(?s + 1) \<le> 2^(?s + 1) * 2^(?s + 1)" using a by (intro mult_le_mono1) simp
  also have "\<dots> = 2^(2 * ?s + 2)" by (simp only: power_add[symmetric]) (simp add: algebra_simps)
  finally have b: "(?s + 1) * 2^(?s + 1) \<le> 2^(2 * ?s + 2)" .
  have e2: "(2::nat)^(2 * ?s + 2) = 4 * 2^(2 * ?s)" by (simp add: power_add)
  have e3: "(2::nat)^(2 * ?s + 3) = 8 * 2^(2 * ?s)" by (simp add: power_add)
  have p1: "1 \<le> (2::nat)^(2 * ?s)" by simp
  have "(?s + 1) * 2^(?s + 1) + 2 \<le> 2^(2 * ?s + 3)" using b e2 e3 p1 by linarith
  then have lg: "Discrete.log ((?s + 1) * 2^(?s + 1) + 2) \<le> 2 * ?s + 3"
    using monoD[OF Discrete.log_mono, of _ "2^(2 * ?s + 3)"] by simp
  have sL: "?s \<le> Discrete.sqrt L" using wL by (rule Discrete.mono_sqrt')
  show ?thesis
  proof (cases "?s = 0")
    case True
    have "Discrete.log 4 = 2" using Discrete.log_exp[of 2] by simp
    then show ?thesis using True by simp
  next
    case False
    then have "1 \<le> ?s" by (cases ?s) simp_all
    then show ?thesis using lg sL unfolding distrib_left mult_Suc_right by linarith
  qed
qed

lemma radix_keys_fit: "w \<le> (Discrete.sqrt w + 1) * (Discrete.sqrt w + 1)"
  using Discrete.Suc_sqrt_power2_gt[of w] by (simp add: power2_eq_square)

lemma radix_buckets:
  fixes w :: nat
  shows "(Discrete.sqrt w + 1) * 2^(Discrete.sqrt w + 1) + 2 \<le> 8 * 2^w"
proof -
  let ?s = "Discrete.sqrt w"
  have a: "?s + 1 + 1 \<le> 2^(?s + 1)" using less_exp[of "?s + 1"] by linarith
  have "(?s + 1) * 2^(?s + 1) + 2 \<le> (?s + 1) * 2^(?s + 1) + 2^(?s + 1)" using a by linarith
  also have "\<dots> = (?s + 1 + 1) * 2^(?s + 1)" by (simp add: algebra_simps)
  also have "\<dots> \<le> 2^(?s + 1) * 2^(?s + 1)" using a by (rule mult_le_mono1)
  also have "\<dots> = 2^(2 * ?s + 2)" by (simp only: power_add[symmetric]) (simp add: algebra_simps)
  also have "\<dots> \<le> 2^(w + 3)"
  proof (rule power_increasing)
    have sq: "?s * ?s \<le> w" using Discrete.sqrt_power2_le[of w] by (simp add: power2_eq_square)
    have "2 * ?s \<le> ?s * ?s + 1" by (cases ?s) (simp_all add: algebra_simps)
    then show "2 * ?s + 2 \<le> w + 3" using sq by linarith
  qed simp
  also have "\<dots> = 8 * 2^w" by (simp add: power_add)
  finally show ?thesis .
qed

lemma leaf_cost:
  fixes T v Q :: nat
  assumes "T \<le> 205 * v"
  shows "T + 50 * v \<le> (2 * Q + 200) * (17 * v) + 4"
proof -
  have "255 * v \<le> 200 * (17 * v)" by simp
  also have "\<dots> \<le> (2 * Q + 200) * (17 * v)" by (rule mult_le_mono1) simp
  finally show ?thesis using assms by linarith
qed

lemma sh_le:
  fixes H Q S a :: nat
  assumes "H \<le> Q * S" "2 \<le> a"
  shows "H * (a + 1) \<le> 2 * (Q * (a * S))"
proof -
  have "H * (a + 1) \<le> H * (2 * a)" using assms(2) by (intro mult_le_mono2) linarith
  also have "\<dots> = 2 * (H * a)" by simp
  also have "\<dots> \<le> 2 * (Q * S * a)" using assms(1) by (intro mult_le_mono2 mult_le_mono1)
  also have "\<dots> = 2 * (Q * (a * S))" by (simp add: mult_ac)
  finally show ?thesis .
qed

lemma node_expand:
  fixes Q v m Z Snt :: nat
  shows "(2 * Q + 200) * (17 * v + (m + Z + v) + Snt) = 2 * (Q * Z) + 200 * Z + 36 * (Q * v) + 3600 * v + 2 * (Q * m) + 200 * m + (2 * Q + 200) * Snt"
  by (simp add: algebra_simps)

lemma node_cost:
  fixes T v m Z n Tt Ts Te H QZ SF SK SO lp lk lo ASnt AW Qv Qm :: nat
  assumes "T = (n + 1) + 3 + Tt + (1 + Ts) + Te" "Tt \<le> 100 * v + 100" "Ts \<le> H + 81 * v + 30" "H \<le> 2 * QZ"
    "Te \<le> SF + 180 * m + 50 * SK + 20 * SO + 30 * lp + 61 * lk + 20 * lo + 81"
    "SF + 50 * SK \<le> ASnt + 5 * lk" "lk \<le> n + 3" "lo \<le> 2 * n + 5" "lp = n" "n \<le> v" "17 \<le> v" "SO \<le> m"
    "AW = 2 * QZ + 200 * Z + 36 * Qv + 3600 * v + 2 * Qm + 200 * m + ASnt"
  shows "T + 50 * v \<le> AW + 4"
  using assms by linarith

lemma kids_sum:
  fixes g h p :: "'a \<Rightarrow> nat"
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> g x + 50 * h x \<le> A * p x + 5"
  shows "sum_list (map g xs) + 50 * sum_list (map h xs) \<le> A * sum_list (map p xs) + 5 * length xs"
  using assms
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  have a: "g a + 50 * h a \<le> A * p a + 5" using Cons.prems by simp
  have i: "sum_list (map g xs) + 50 * sum_list (map h xs) \<le> A * sum_list (map p xs) + 5 * length xs" using Cons by simp
  show ?case unfolding list.map sum_list.Cons distrib_left length_Cons mult_Suc_right using a i by linarith
qed

lemma le_sub_nat: "(t::nat) + a \<le> b \<Longrightarrow> t \<le> b - a" by linarith

context band_word_ram
begin

definition nwork :: "nat call \<Rightarrow> nat" where
  "nwork s = 17 * sum ((!) masses) (piece s) + (if children s = [] then 0 else band_bill_at c (piece s) (dpar s))"

lemma ntsum_real: "real (ntsum nwork s) = tsum (call_work c) s"
proof (induction s)
  case (Call P d cs)
  have "real (sum_list (map (ntsum nwork) cs)) = sum_list (map (tsum (call_work c)) cs)"
    by (rule real_sum_list_map) (rule Call.IH)
  moreover have "real (nwork (Call P d cs)) = call_work c (Call P d cs)" by (simp add: nwork_def call_work_def)
  ultimately show ?case by (simp only: ntsum.simps tsum.simps of_nat_add)
qed

lemma ntsum_empty: "ntsum nwork (band_calls c f {} e) = 0"
  by (cases f) (simp_all add: nwork_def Let_def)

abbreviation "SHw \<equiv> 4 * (53 + 15 * k + 7 * RK.hc) + 840"

abbreviation "bsolve \<equiv> band_regions sorted_list_of_set (trial_region N (st True) (to True) (eid True) cst) (band_shape_at c) Bs.rows.combine"

primrec rband :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bws \<Rightarrow> (mresult \<times> bws) tick" where
  "rband 0 vs inc W = step 1 (NegCycle, W)"
| "rband (Suc f) vs inc W = (case W of (xw, mb, ix, mm, sq) \<Rightarrow> do {
     n \<leftarrow> tlen vs;
     d \<leftarrow> step 3 (min inc (4 * n));
     if n = 0 then tret (Return [], W) else do {
       tr \<leftarrow> rtrial (st True) (to True) (eid True) cst vs mb ix;
       (case fst tr of
         potential_ops.GNeg \<Rightarrow> tret (NegCycle, (xw, fst (snd tr), snd (snd tr), mm, sq))
       | potential_ops.GDone ys \<Rightarrow> tret (Return ys, (xw, fst (snd tr), snd (snd tr), mm, sq))
       | potential_ops.GMore \<Rightarrow> (if n \<le> 16 \<or> d < 2 then tret (NegCycle, (xw, fst (snd tr), snd (snd tr), mm, sq)) else do {
           dd \<leftarrow> step 1 (d div 64);
           sh \<leftarrow> band_ram.rshape ms bL N st to eid cl dd d bb r lt btab vs xw;
           rexec (rband f) (fst sh) (snd sh, fst (snd tr), snd (snd tr), mm, sq) })) } })"


lemma rshape_at:
  assumes d: "2 \<le> d" "d \<le> 4 * N" and X: "set vs \<subseteq> V" "sorted_wrt (<) vs" and xw: "band_ram.rws_ok N r k w xw"
  defines "x \<equiv> band_ram.rshape ms bL N st to eid cl (d div 64) d bb r lt btab vs xw"
    and "al \<equiv> band_csr.band_allowance masses bandL N st to eid cst (d div 64) (\<lambda>_ h. h) bandb (set vs) vs (set vs) (set vs)"
  shows "nabs (fst (tval x)) = band_shape_at c (set vs) d" "nsorted (fst (tval x))" "band_ram.rws_ok N r k w (snd (tval x))"
    "ttime x \<le> SHw * (al + 1) + 81 * sum ((!) masses) (set vs) + 30"
    "length (node_kids (band_shape_at c (set vs) d)) \<le> length vs + 3"
    "length (node_outer (band_shape_at c (set vs) d)) \<le> 2 * length vs + 5"
    "set vs \<noteq> {} \<Longrightarrow> 2 \<le> al"
proof -
  interpret Rd: band_ram V ms bL N st to eid cl edges c "d div 64" d "\<lambda>_ h. h" bb r k w lt btab Tm by (rule ram_at[OF d])
  have sh: "Rd.B.band_shape Rd.budget_trial (set vs) = band_shape_at c (set vs) d" by (simp add: band_shape_at_def pf)
  have vol: "recursion.vol ((!) ms) (set vs) = sum ((!) masses) (set vs)" by (simp add: recursion.vol_def[OF band_recursion[unfolded pf]] ms)
  have SH: "Rd.SH = SHw" by simp
  note R = Rd.rshape_spec[OF X(1) X(2) refl xw]
  show "nabs (fst (tval x)) = band_shape_at c (set vs) d" "nsorted (fst (tval x))" "band_ram.rws_ok N r k w (snd (tval x))"
    "length (node_kids (band_shape_at c (set vs) d)) \<le> length vs + 3"
    "length (node_outer (band_shape_at c (set vs) d)) \<le> 2 * length vs + 5"
    using R(1,2,3,6,7) sh unfolding x_def by simp_all
  show "ttime x \<le> SHw * (al + 1) + 81 * sum ((!) masses) (set vs) + 30" using R(5) vol SH unfolding x_def al_def pf by simp
  show "set vs \<noteq> {} \<Longrightarrow> 2 \<le> al" unfolding al_def pf by (rule Rd.allowance_pos[OF X(1) _ X(2) refl])
qed


theorem rband_spec:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)"
  shows "sorted_wrt (<) vs \<Longrightarrow> set vs \<subseteq> V \<Longrightarrow> 1 \<le> inc \<Longrightarrow> call_inv edges c (set vs) inc \<Longrightarrow>
    sum ((!) masses) (set vs) + inc < f \<Longrightarrow> bws_ok W \<Longrightarrow>
    fst (tval (rband f vs inc W)) = bsolve f (set vs) inc \<and> bws_ok (snd (tval (rband f vs inc W))) \<and>
    ttime (rband f vs inc W) + 50 * sum ((!) masses) (set vs) \<le> (2 * Q + 200) * ntsum nwork (band_calls c f (set vs) inc) + 4"
proof (induction f arbitrary: vs inc W)
  case 0
  then show ?case by simp
next
  case (Suc f)
  note so = Suc.prems(1) and XV = Suc.prems(2) and inc1 = Suc.prems(3) and inv0 = Suc.prems(4) and fuel = Suc.prems(5) and W = Suc.prems(6)
  obtain xw mb ix mm sq where Wd: "W = (xw, mb, ix, mm, sq)" by (cases W) auto
  have w: "band_ram.rws_ok N r k w xw" "mb = replicate N False" "ix = replicate N 0" "mm = replicate N []" "length sq = N"
    using W Wd by (simp_all add: bws_ok_def)
  let ?X = "set vs" and ?n = "length vs" and ?d = "min inc (4 * length vs)"
  let ?v = "sum ((!) masses) (set vs)"
  have dis: "distinct vs" using so by (simp add: strict_sorted_iff)
  have vN: "set vs \<subseteq> {..<N}" using XV by simp
  have cX: "card ?X = ?n" by (rule distinct_card[OF dis])
  have ov: "sorted_list_of_set ?X = vs" by (rule sorted_set_eq[OF so])
  have nv: "?n \<le> ?v" using card_vol_masses[OF XV] cX by simp
  show ?case
  proof (cases "vs = []")
    case True
    have "tval (rband (Suc f) vs inc W) = (Return [], W)" "ttime (rband (Suc f) vs inc W) = 4"
      unfolding rband.simps Wd prod.case using True by simp_all
    moreover have "bsolve (Suc f) (set vs) inc = Return []" using True by simp
    ultimately show ?thesis using W True by simp
  next
    case ne: False
    have Xne: "?X \<noteq> {}" using ne by simp
    have v1: "1 \<le> ?v" using nv ne by (cases vs) auto
    let ?g = "trial_region N (st True) (to True) (eid True) cst vs"
    let ?tr = "rtrial (st True) (to True) (eid True) cst vs (replicate N False) (replicate N 0)"
    have TR1: "tval ?tr = (?g, replicate N False, replicate N 0)"
      by (rule rtrial_spec(1)[OF csr(1)[of True] csr(2)[of True] csr(3)[of True] _ dis vN]) (use csr(5) in blast)
    have TR2: "ttime ?tr \<le> 100 * (?n + sum_list (map (deg (st True)) vs) + 1)"
      by (rule rtrial_spec(2)[OF csr(1)[of True] csr(2)[of True] csr(3)[of True] _ dis vN]) (use csr(5) in blast)
    note TR = TR1 TR2
    have tt: "ttime ?tr \<le> 100 * ?v + 100"
    proof -
      have "?n + sum_list (map (deg (st True)) vs) \<le> ?v" by (rule vol_list[OF dis vN])
      then show ?thesis using TR(2)[unfolded distrib_left] by linarith
    qed
    let ?W1 = "(xw, replicate N False, replicate N 0, mm, sq) :: bws"
    have W1: "bws_ok ?W1" using w by (simp add: bws_ok_def)
    let ?sh = "band_ram.rshape ms bL N st to eid cl (?d div 64) ?d bb r lt btab vs xw"
    let ?ex = "rexec (rband f) (fst (tval ?sh)) (snd (tval ?sh), replicate N False, replicate N 0, mm, sq)"
    have n0: "(length vs = 0) = False" using ne by simp
    have tv0: "tval (rband (Suc f) vs inc W) = (case ?g of potential_ops.GNeg \<Rightarrow> (NegCycle, ?W1)
        | potential_ops.GDone ys \<Rightarrow> (Return ys, ?W1)
        | potential_ops.GMore \<Rightarrow> (if ?n \<le> 16 \<or> ?d < 2 then (NegCycle, ?W1) else tval ?ex))"
      unfolding rband.simps(2) Wd prod.case w(2,3)
      by (simp only: tlen_eq tick_simps n0 if_False TR(1) fst_conv snd_conv) (simp split: potential_ops.gres.split del: band_regions.simps)
    have tt0: "ttime (rband (Suc f) vs inc W) = (?n + 1) + 3 + ttime ?tr + (case ?g of potential_ops.GNeg \<Rightarrow> 0
        | potential_ops.GDone ys \<Rightarrow> 0
        | potential_ops.GMore \<Rightarrow> (if ?n \<le> 16 \<or> ?d < 2 then 0 else 1 + (ttime ?sh + ttime ?ex)))"
      unfolding rband.simps(2) Wd prod.case w(2,3)
      by (simp only: tlen_eq tick_simps n0 if_False TR(1) fst_conv snd_conv) (simp split: potential_ops.gres.split del: band_regions.simps)
    have bs: "bsolve (Suc f) ?X inc = (case ?g of potential_ops.GNeg \<Rightarrow> NegCycle | potential_ops.GDone ys \<Rightarrow> Return ys
        | potential_ops.GMore \<Rightarrow> (if ?n \<le> 16 \<or> ?d < 2 then NegCycle
           else execute_band sorted_list_of_set Bs.rows.combine (bsolve f) (band_shape_at c ?X ?d)))"
      using ne unfolding band_regions.simps(2) Let_def ov by simp
    show ?thesis
    proof (cases "?g = potential_ops.GMore \<and> \<not> (?n \<le> 16 \<or> ?d < 2)")
      case False
      have tv: "tval (rband (Suc f) vs inc W) = (bsolve (Suc f) ?X inc, ?W1)"
        unfolding tv0 bs using False by (cases ?g rule: potential_ops.gres.exhaust) simp_all
      have ti: "ttime (rband (Suc f) vs inc W) = (?n + 1) + 3 + ttime ?tr"
        unfolding tt0 using False by (cases ?g rule: potential_ops.gres.exhaust) simp_all
      have bc: "band_calls c (Suc f) ?X inc = Call ?X ?d []" unfolding band_calls.simps(2) Let_def ov cX using False by (auto simp: cl)
      have "ttime (rband (Suc f) vs inc W) \<le> 205 * ?v" using ti tt nv v1 by linarith
      then have "ttime (rband (Suc f) vs inc W) + 50 * ?v \<le> (2 * Q + 200) * (17 * ?v) + 4" by (rule leaf_cost)
      then show ?thesis using tv W1 bc by (simp add: nwork_def)
    next
      case True
      then have gm: "?g = potential_ops.GMore" and big: "16 < ?n" and two: "2 \<le> ?d" by auto
      have dN: "?d \<le> 4 * N"
      proof -
        have "?n \<le> N" using card_mono[OF _ vN] cX by simp
        then show ?thesis by linarith
      qed
      have dX: "?d \<le> 4 * card ?X" using cX by simp
      have inv: "call_inv edges c ?X ?d" using call_inv_clip[OF inv0] cX by simp
      note lay = band_layout[OF low XV Xne inv two dX]
      note RS = rshape_at[OF two dN XV so w(1)]
      obtain Ps ks t bi outs wd bo where nd: "fst (tval ?sh) = RNode Ps ks t bi outs wd bo" by (cases "fst (tval ?sh)")
      have nab: "nabs (RNode Ps ks t bi outs wd bo) = band_shape_at c ?X ?d" using RS(1) nd by simp
      have nsr: "nsorted (RNode Ps ks t bi outs wd bo)" using RS(2) nd by simp
      have dom: "set Ps = ?X"
      proof -
        have a: "node_domain (nabs (RNode Ps ks t bi outs wd bo)) = set Ps" by (simp add: nabs_def)
        have b: "node_domain (band_shape_at c ?X ?d) = ?X" using lay by blast
        show ?thesis using a b nab by simp
      qed
      have dPs: "sorted_wrt (<) Ps" using nsr by (simp add: nsorted_def)
      have lPs: "length Ps = ?n" using dom dPs cX distinct_card[of Ps] by (simp add: strict_sorted_iff)
      have kidsA: "node_kids (band_shape_at c ?X ?d) = map (\<lambda>(l, e). (set l, e)) ks" using nab[symmetric] by (simp add: nabs_def)
      have outsA: "node_outer (band_shape_at c ?X ?d) = map (\<lambda>(q, l). (q, set l)) outs" using nab[symmetric] by (simp add: nabs_def)
      have law: "band_lawful edges c ?d (nabs (RNode Ps ks t bi outs wd bo))" using lay nab by simp
      have Lk: "\<forall>(B, e)\<in>set (node_kids (band_shape_at c ?X ?d)). call_inv edges c B e \<and> B \<subseteq> ?X \<and> 1 \<le> e \<and>
          sum ((!) masses) B + e < ?v + ?d" using lay by blast
      have kid: "sorted_wrt (<) Ks \<and> set Ks \<subseteq> V \<and> 1 \<le> e \<and> call_inv edges c (set Ks) e \<and> sum ((!) masses) (set Ks) + e < f"
        if m: "(Ks, e) \<in> set ks" for Ks e
      proof -
        have m': "(set Ks, e) \<in> set (node_kids (band_shape_at c ?X ?d))" using m unfolding kidsA by force
        have l: "call_inv edges c (set Ks) e \<and> set Ks \<subseteq> ?X \<and> 1 \<le> e \<and> sum ((!) masses) (set Ks) + e < ?v + ?d"
          using bspec[OF Lk m'] by simp
        have sK: "sorted_wrt (<) Ks" using nsr m by (auto simp: nsorted_def)
        have "?d \<le> inc" by simp
        then show ?thesis using l sK XV fuel by auto
      qed
      have IHk: "fst (tval (rband f Ks e W')) = bsolve f (set Ks) e \<and> bws_ok (snd (tval (rband f Ks e W'))) \<and>
          ttime (rband f Ks e W') + 50 * sum ((!) masses) (set Ks) \<le> (2 * Q + 200) * ntsum nwork (band_calls c f (set Ks) e) + 4"
        if m: "(Ks, e) \<in> set ks" and w': "bws_ok W'" for Ks e W'
      proof -
        note k = kid[OF m]
        show ?thesis by (rule Suc.IH) (use k w' in auto)
      qed
      define F where "F = (\<lambda>Ks e. (2 * Q + 200) * ntsum nwork (band_calls c f (set Ks) e) + 4 - 50 * sum ((!) masses) (set Ks))"
      have kids: "fst (tval (rband f Ks e W')) = bsolve f (set Ks) e \<and> bws_ok (snd (tval (rband f Ks e W'))) \<and> ttime (rband f Ks e W') \<le> F Ks e"
        if m: "(Ks, e) \<in> set ks" and w': "bws_ok W'" for Ks e W'
        using IHk[OF m w'] le_sub_nat unfolding F_def by blast
      have ans: "region_answer edges c (set Ks) Ks (bsolve f (set Ks) e)" if m: "(Ks, e) \<in> set ks" for Ks e
      proof -
        note k = kid[OF m]
        have "region_answer edges c (set Ks) (sorted_list_of_set (set Ks)) (Bs.run_bands f (set Ks) e)"
          by (rule Bs.band_region_answer) (use k in \<open>auto simp: recursion.vol_def[OF band_recursion]\<close>)
        moreover have "sorted_list_of_set (set Ks) = Ks" by (rule sorted_set_eq) (use k in blast)
        ultimately show ?thesis by simp
      qed
      have W2: "bws_ok (snd (tval ?sh), replicate N False, replicate N 0, mm, sq)" using RS(3) w by (simp add: bws_ok_def)
      have PsV: "set Ps \<subseteq> V" using dom XV by simp
      note EX = rexec_spec[where S = "bsolve f" and F = F, OF nsr law PsV kids ans W2]
      have exe: "?ex = rexec (rband f) (RNode Ps ks t bi outs wd bo) (snd (tval ?sh), replicate N False, replicate N 0, mm, sq)"
        using nd by simp
      have tve: "tval (rband (Suc f) vs inc W) = tval ?ex"
      proof -
        have nb: "(?n \<le> 16) = False" and nd2: "(?d < 2) = False" using big two by simp_all
        show ?thesis unfolding tv0 gm potential_ops.gres.case nb nd2 by simp
      qed
      have bse: "bsolve (Suc f) ?X inc = execute_band sorted_list_of_set Bs.rows.combine (bsolve f) (band_shape_at c ?X ?d)"
      proof -
        have nb: "(?n \<le> 16) = False" and nd2: "(?d < 2) = False" using big two by simp_all
        show ?thesis unfolding bs gm potential_ops.gres.case nb nd2 by simp
      qed
      have val: "fst (tval (rband (Suc f) vs inc W)) = bsolve (Suc f) ?X inc"
        unfolding tve bse exe using EX(1) nab by (simp del: band_regions.simps)
      have wok: "bws_ok (snd (tval (rband (Suc f) vs inc W)))" unfolding tve exe by (rule EX(2))
      let ?A = "2 * Q + 200"
      let ?nt = "\<lambda>z. ntsum nwork (band_calls c f (set (fst z)) (snd z))"
      let ?ch = "map (\<lambda>(K, e). band_calls c f K e) (filter (\<lambda>(K, e). K \<noteq> {}) (node_kids (band_shape_at c ?X ?d)))"
      let ?al = "band_csr.band_allowance masses bandL N st to eid cst (?d div 64) (\<lambda>_ h. h) bandb (set vs) vs (set vs) (set vs)"
      let ?S = "Suc (Discrete.sqrt bandL)"
      let ?m = "merge_bill (sum ((!) masses)) (band_shape_at c ?X ?d)"
      have dsum: "sum_list (map (\<lambda>(Ks, e). F Ks e + 1) ks) + 50 * sum_list (map (length \<circ> fst) ks) \<le>
          ?A * sum_list (map ?nt ks) + 5 * length ks"
      proof (rule kids_sum)
        fix z assume z: "z \<in> set ks"
        obtain Ks e where ze: "z = (Ks, e)" by (cases z)
        have m: "(Ks, e) \<in> set ks" using z ze by simp
        have b: "50 * sum ((!) masses) (set Ks) \<le> ?A * ntsum nwork (band_calls c f (set Ks) e) + 4" using IHk[OF m W] by linarith
        have k: "sorted_wrt (<) Ks \<and> set Ks \<subseteq> V" using kid[OF m] by blast
        have "length Ks \<le> sum ((!) masses) (set Ks)" using card_vol_masses[of "set Ks"] distinct_card[of Ks] k
          by (simp add: strict_sorted_iff)
        then show "(case z of (Ks, e) \<Rightarrow> F Ks e + 1) + 50 * (length \<circ> fst) z \<le> ?A * ?nt z + 5"
          using b ze unfolding F_def by simp
      qed
      have esum: "sum_list (map (ntsum nwork) ?ch) = sum_list (map ?nt ks)"
      proof -
        have "sum_list (map (ntsum nwork) ?ch) = sum_list (map (\<lambda>(K, e). ntsum nwork (band_calls c f K e))
            (filter (\<lambda>(K, e). K \<noteq> {}) (node_kids (band_shape_at c ?X ?d))))"
          by (simp add: comp_def case_prod_unfold)
        also have "\<dots> = sum_list (map (\<lambda>(K, e). ntsum nwork (band_calls c f K e)) (node_kids (band_shape_at c ?X ?d)))"
          by (rule sum_list_filter_zero) (auto simp: ntsum_empty)
        also have "\<dots> = sum_list (map ?nt ks)" unfolding kidsA by (simp add: comp_def case_prod_unfold)
        finally show ?thesis .
      qed
      have chne: "?ch \<noteq> []"
      proof
        assume "?ch = []"
        then have "\<forall>z\<in>set (node_kids (band_shape_at c ?X ?d)). fst z = {}" by (auto simp: filter_empty_conv)
        moreover have "\<Union>(set (map fst (node_kids (band_shape_at c ?X ?d)))) = ?X"
        proof -
          have "padded_refinement edges c t (set Ps) (map fst (map (\<lambda>(l, e). (set l, e)) ks))"
            using law unfolding nabs_def band_lawful_def by simp
          then have "\<Union>(set (map fst (map (\<lambda>(l, e). (set l, e)) ks))) = set Ps" by (rule refinement_union)
          then show ?thesis using kidsA dom by simp
        qed
        ultimately show False using Xne by auto
      qed
      have bc: "band_calls c (Suc f) ?X inc = Call ?X ?d ?ch"
      proof -
        have nb: "(length vs \<le> 16) = False" and nd2: "(?d < 2) = False" using big two by simp_all
        have xne: "(set vs = {}) = False" using Xne by simp
        have gm': "(?g \<noteq> potential_ops.GMore) = False" using gm by simp
        show ?thesis unfolding band_calls.simps(2) Let_def ov cX xne cl gm' nb nd2 by simp
      qed
      have nts: "ntsum nwork (band_calls c (Suc f) ?X inc) = 17 * ?v + (?m + ?al * ?S + ?v) + sum_list (map ?nt ks)"
        unfolding bc ntsum.simps esum using chne by (simp add: nwork_def band_bill_at_def ov cl)
      have mm: "merge_bill (sum ((!) masses)) (nabs (RNode Ps ks t bi outs wd bo)) = ?m" using nab by simp
      have SOm: "sum_list (map (length \<circ> snd) outs) \<le> ?m"
      proof -
        have "sum_list (map (length \<circ> snd) outs) \<le> sum_list (map (\<lambda>z. sum ((!) masses) (set (snd z))) outs)"
        proof (rule sum_list_le_map)
          fix z assume z: "z \<in> set outs"
          have zm: "(fst z, set (snd z)) \<in> set (map (\<lambda>(q, l). (q, set l)) outs)" using z by (auto simp: case_prod_unfold)
          have sub: "set (snd z) \<subseteq> set Ps" by (rule lawful_outs[OF law[unfolded nabs_def rnode.case] zm])
          have so': "sorted_wrt (<) (snd z)" using nsr z by (auto simp: nsorted_def)
          have "card (set (snd z)) \<le> sum ((!) masses) (set (snd z))" by (rule card_vol_masses) (use sub PsV in blast)
          then show "(length \<circ> snd) z \<le> sum ((!) masses) (set (snd z))" using distinct_card[of "snd z"] so'
            by (simp add: strict_sorted_iff)
        qed
        also have "\<dots> \<le> merge_bill (sum ((!) masses)) (nabs (RNode Ps ks t bi outs wd bo))"
          unfolding merge_bill_rnode by simp
        finally show ?thesis using mm by simp
      qed
      have lk: "length ks \<le> ?n + 3" using RS(5) kidsA by simp
      have lo: "length outs \<le> 2 * ?n + 5" using RS(6) outsA by simp
      have v17: "17 \<le> ?v" using big nv by linarith
      have al2: "2 \<le> ?al" by (rule RS(7)[OF Xne])
      have H: "SHw * (?al + 1) \<le> 2 * (Q * (?al * ?S))" by (rule sh_le[OF SQ al2])
      have T: "ttime (rband (Suc f) vs inc W) = (?n + 1) + 3 + ttime ?tr + (1 + ttime ?sh) + ttime ?ex"
      proof -
        have nb: "(?n \<le> 16) = False" and nd2: "(?d < 2) = False" using big two by simp_all
        show ?thesis unfolding tt0 gm potential_ops.gres.case nb nd2 by simp
      qed
      have Te: "ttime ?ex \<le> sum_list (map (\<lambda>(Ks, e). F Ks e + 1) ks) + 180 * ?m +
          50 * sum_list (map (length \<circ> fst) ks) + 20 * sum_list (map (length \<circ> snd) outs) + 30 * length Ps + 61 * length ks + 20 * length outs + 81"
        using EX(3) mm exe by simp
      have cost: "ttime (rband (Suc f) vs inc W) + 50 * ?v \<le> ?A * (17 * ?v + (?m + ?al * ?S + ?v) + sum_list (map ?nt ks)) + 4"
        by (rule node_cost[OF T tt RS(4) H Te dsum lk lo lPs nv v17 SOm node_expand])
      show ?thesis using val wok cost nts by simp
    qed
  qed
qed


subsection \<open>One scale\<close>

text \<open>The workspace: eleven arrays of \<open>N\<close> cells and the \<open>k 2\<^sup>r + 1\<close> buckets of an empty radix
  queue, one allocation step each, padded to \<open>13 N + k 2\<^sup>r + 12\<close> steps.\<close>

definition bws_init :: "bws tick" where
  bws_init_flat: "bws_init = do {
     p \<leftarrow> step 1 (2 ^ r);
     bk \<leftarrow> step (Suc (Suc (k * p))) (replicate (Suc (k * p)) []);
     a1 \<leftarrow> step (N + 1) (replicate N False);
     a2 \<leftarrow> step (N + 1) (replicate N False);
     a3 \<leftarrow> step (N + 1) (replicate N 0);
     a4 \<leftarrow> step (N + 1) (replicate N 0);
     a5 \<leftarrow> step (N + 1) (replicate N []);
     a6 \<leftarrow> step (N + 1) (replicate N 0);
     a7 \<leftarrow> step (N + 1) (replicate N 0);
     a8 \<leftarrow> step (N + 1) (replicate N False);
     a9 \<leftarrow> step (N + 1) (replicate N 0);
     a10 \<leftarrow> step (N + 1) (replicate N []);
     a11 \<leftarrow> step (N + 1) (replicate N 0);
     _ \<leftarrow> step (2 * N - 2) ();
     tret ((a1, a2, a3, a4, a5, (a6, a7, (0, bk, Tree.Leaf), 1)), a8, a9, a10, a11) }"

lemma bws_init_val: "tval bws_init = ((replicate N False, replicate N False, replicate N 0, replicate N 0, replicate N [],
       (replicate N 0, replicate N 0, RK.rq_empty 0, 1)), replicate N False, replicate N 0, replicate N [], replicate N 0)"
  by (simp add: bws_init_flat RK.rq_empty_def del: replicate_Suc)

lemma k_pos: "0 < k"
proof (rule ccontr)
  assume "\<not> 0 < k"
  then have "w = 0" using RK.w by simp
  then show False using cap_w npos by simp
qed

lemma bws_init: "bws_ok (tval bws_init)" "ttime bws_init = 13 * N + k * 2^r + 12" "tmag bws_init \<le> ttime bws_init"
proof -
  have two: "2 \<le> (2::nat)" and tN: "2 \<le> 4 * N" using npos by simp_all
  interpret Rd: band_ram V ms bL N st to eid cl edges c "2 div 64" 2 "\<lambda>_ h. h" bb r k w lt btab Tm
    by (rule ram_at[OF two tN])
  have kv: "(0::nat) < 2^w" by simp
  note E = RK.rq_empty[of 0]
  have "Rd.ws_ok (replicate N 0, replicate N 0, RK.rq_empty 0, 1)"
    unfolding Rd.ws_ok_def prod.case using E by (simp add: RK.rq_empty_def)
  then have "Rd.rws_ok (replicate N False, replicate N False, replicate N 0, replicate N 0, replicate N [],
       (replicate N 0, replicate N 0, RK.rq_empty 0, 1))"
    unfolding Rd.rws_ok_def prod.case by (simp add: Rd.cleared_def Rd.zeroed_def emptied_def)
  then show "bws_ok (tval bws_init)" by (simp add: bws_ok_def bws_init_val)
  show t: "ttime bws_init = 13 * N + k * 2^r + 12" using npos by (simp add: bws_init_flat)
  have m: "tmag bws_init \<le> max (2^r) 1" by (simp add: bws_init_flat)
  have "1 * 2^r \<le> k * (2::nat)^r" by (rule mult_le_mono1) (use k_pos in simp)
  then have p: "2^r \<le> ttime bws_init" unfolding t by linarith
  have "max (2^r) 1 \<le> ttime bws_init" by (rule max.boundedI) (use p t in simp_all)
  then show "tmag bws_init \<le> ttime bws_init" using m by (rule order.trans[rotated])
qed

text \<open>One scale: the workspace, the fuel \<open>vol(V) + 4N + 1\<close> and the vertex list, then the
  band program on all vertices.\<close>

definition bscale :: "(mresult \<times> bws) tick" where
  "bscale = do {
     W \<leftarrow> bws_init;
     n4 \<leftarrow> step 1 (4 * N);
     f \<leftarrow> step 1 (Suc (vo + n4));
     vs \<leftarrow> step (N + 1) [0..<N];
     rband f vs n4 W }"

theorem band_scale_ram:
  assumes SQ: "SHw \<le> Q * Suc (Discrete.sqrt bandL)"
  defines "x \<equiv> bscale"
  shows "fst (tval x) = band_solve c"
    "real (ttime x) \<le> real (2 * Q + 200) * (3 * 2^25 * real volume * real bandL^2 / real bandb) + real (13 * N + k * 2^r + 16)"
proof -
  have so: "sorted_wrt (<) [0..<N]" by (simp add: sorted_wrt_upt)
  have sv: "set [0..<N] = V" by auto
  have inc: "1 \<le> 4 * N" using npos by simp
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have fuel: "sum ((!) masses) V + 4 * N < Suc (volume + 4 * N)"
    using mass_sum sum_list_distinct_conv_sum_set[of "[0..<N]" "(!) masses"] by (simp add: masses_def atLeast0LessThan)
  have XV: "set [0..<N] \<subseteq> V" by auto
  have inv': "call_inv edges c (set [0..<N]) (4*N)" using inv sv by simp
  have fuel': "sum ((!) masses) (set [0..<N]) + 4 * N < Suc (volume + 4 * N)" using fuel sv by simp
  note R = rband_spec[OF SQ so XV inc inv' fuel' bws_init(1)]
  have vv: "volume = vo" unfolding ms by (rule vo)
  let ?r = "rband (Suc (vo + 4 * N)) [0..<N] (4 * N) (tval bws_init)"
  let ?T = "band_calls c (Suc (volume + 4 * N)) V (4 * N)"
  have v: "fst (tval ?r) = bsolve (Suc (volume + 4 * N)) V (4 * N)" using conjunct1[OF R] unfolding sv vv .
  have xv: "fst (tval x) = fst (tval ?r)" unfolding x_def bscale_def by (simp only: tick_simps)
  show "fst (tval x) = band_solve c" unfolding xv v cl ..
  have t: "ttime x = (13 * N + k * 2^r + 12) + (N + 3) + ttime ?r" unfolding x_def bscale_def tick_simps using bws_init(2) by (simp del: rband.simps)
  have nV: "N \<le> volume" using card_vol_masses[of V] by simp
  have tr: "ttime ?r + 50 * volume \<le> (2 * Q + 200) * ntsum nwork ?T + 4" using conjunct2[OF conjunct2[OF R]] unfolding sv vv .
  have "real (ttime x) \<le> real (2 * Q + 200) * real (ntsum nwork ?T) + real (13 * N + k * 2^r + 16)"
  proof -
    have "ttime x \<le> (2 * Q + 200) * ntsum nwork ?T + (13 * N + k * 2^r + 16)" using t tr nV npos by linarith
    then have "real (ttime x) \<le> real ((2 * Q + 200) * ntsum nwork ?T + (13 * N + k * 2^r + 16))" by (simp only: of_nat_le_iff)
    also have "\<dots> = real (2 * Q + 200) * real (ntsum nwork ?T) + real (13 * N + k * 2^r + 16)"
      by (simp only: of_nat_add of_nat_mult)
    finally show ?thesis .
  qed
  also have "\<dots> \<le> real (2 * Q + 200) * (3 * 2^25 * real volume * real bandL^2 / real bandb) + real (13 * N + k * 2^r + 16)"
    unfolding ntsum_real by (intro add_right_mono mult_left_mono band_scale_bill) (simp_all add: low)
  finally show "real (ttime x) \<le> real (2 * Q + 200) * (3 * 2^25 * real volume * real bandL^2 / real bandb) + real (13 * N + k * 2^r + 16)" .
qed


lemma SHw_bound:
  assumes "r = Discrete.sqrt w + 1" "k = Discrete.sqrt w + 1" "w \<le> bandL"
  shows "SHw \<le> 1270 * Suc (Discrete.sqrt bandL)"
  unfolding RK.hc_def using radix_shape_bound[OF assms(3)] assms(1,2) by simp

text \<open>One scale of the band solver on the unit-cost RAM, with \<open>\<lfloor>\<surd>w\<rfloor>+1\<close> radix digits of
  \<open>\<lfloor>\<surd>w\<rfloor>+1\<close> bits: it returns what \<open>band_solve\<close> returns, in
  \<open>O(volume \<cdot> L\<^sup>2 / b + N + 2\<^sup>w)\<close> steps, where \<open>L = bandL\<close> and \<open>b = bandb\<close> as in \<open>Band_Bill\<close>.\<close>

corollary band_scale_ram_sqrt:
  assumes "r = Discrete.sqrt w + 1" "k = Discrete.sqrt w + 1" "w \<le> bandL"
  defines "x \<equiv> bscale"
  shows "fst (tval x) = band_solve c"
    "real (ttime x) \<le> 2740 * (3 * 2^25 * real volume * real bandL^2 / real bandb) + real (13 * N + 8 * 2^w + 14)"
proof -
  note S = band_scale_ram[OF SHw_bound[OF assms(1-3)]]
  show "fst (tval x) = band_solve c" unfolding x_def by (rule S(1))
  have K: "k * 2^r + 2 \<le> 8 * 2^w" using radix_buckets[of w] assms(1,2) by simp
  have "real (ttime x) \<le> real (2 * 1270 + 200) * (3 * 2^25 * real volume * real bandL^2 / real bandb) + real (13 * N + k * 2^r + 16)"
    unfolding x_def by (rule S(2))
  also have "\<dots> \<le> 2740 * (3 * 2^25 * real volume * real bandL^2 / real bandb) + real (13 * N + 8 * 2^w + 14)"
  proof -
    have e: "real (2 * 1270 + 200 :: nat) = (2740::real)" by simp
    have "13 * N + k * 2^r + 16 \<le> 13 * N + 8 * 2^w + 14" using K by linarith
    then have "real (13 * N + k * 2^r + 16) \<le> real (13 * N + 8 * 2^w + 14)" by (simp only: of_nat_le_iff)
    then show ?thesis unfolding e by (rule add_left_mono)
  qed
  finally show "real (ttime x) \<le> 2740 * (3 * 2^25 * real volume * real bandL^2 / real bandb) + real (13 * N + 8 * 2^w + 14)" .
qed

end

end
