section \<open>Reconstruction with a separate width for each stage\<close>
theory Staged_Merge
  imports "Mikan_Math.Merge_Valid" "Mikan_Math.Recursion_Cost"
begin

subsection \<open>Composing directed padded splits\<close>

text \<open>In the forward order [A,B], a descending segment may start
  in B and finish in A. The walk length counts only positive edge costs.\<close>

definition padded_split where
  "padded_split E c t P A B \<longleftrightarrow> A \<union> B = P \<and>
    (\<forall>Q. Correctness.walk E Q \<and> set Q \<subseteq> P \<and> hd Q \<in> A-B \<and> last Q \<in> B-A
      \<longrightarrow> t \<le> posc c Q)"

text \<open>A distance label on the pad can certify its width by local edge
  inequalities. Vertices outside the pad have the maximum label t, so only
  edges whose tail belongs to the pad need to be inspected.\<close>

lemma padded_split_by_labels:
  fixes h :: "'a \<Rightarrow> nat"
  assumes union: "A \<union> B = P"
    and range: "\<And>x. x \<in> P \<Longrightarrow> h x \<le> t"
    and core: "\<And>x. x \<in> A-B \<Longrightarrow> h x = 0"
    and outside: "\<And>x. x \<in> B-A \<Longrightarrow> h x = t"
    and edge: "\<And>x y. x \<in> A \<Longrightarrow> y \<in> P \<Longrightarrow> (x,y) \<in> E \<Longrightarrow> h y \<le> h x + nat (c x y)"
  shows "padded_split E c t P A B"
proof -
  have step: "h y \<le> h x + nat (c x y)" if "x\<in>P" "y\<in>P" "(x,y)\<in>E" for x y
  proof (cases "x\<in>A")
    case True then show ?thesis using edge that by simp
  next
    case False then have "x\<in>B-A" using union that by blast
    then show ?thesis using outside range[OF that(2)] by simp
  qed
  have path: "h (last Q) \<le> h (hd Q) + posc c Q"
    if "Correctness.walk E Q" "set Q \<subseteq> P" for Q
    using that
  proof (induction Q rule: induct_list012)
    case (3 x y rest)
    have h: "h (last (y#rest)) \<le> h y + posc c (y#rest)" using 3 by auto
    have xy: "h y \<le> h x + nat (c x y)" using "3.prems" by (intro step) auto
    have eq: "last (x#y#rest) = last (y#rest)" by simp
    show ?case unfolding eq posc_simps list.sel using h xy by linarith
  qed auto
  show ?thesis unfolding padded_split_def using union core outside path by fastforce
qed

lemma prefix_posc: "posc c xs \<le> posc c (xs @ ys)"
proof (induction ys rule: rev_induct)
  case (snoc y ys)
  have one: "posc c Z \<le> posc c (Z@[y])" for Z
  proof (cases "Z=[]")
    case False then show ?thesis by (subst posc_snoc[OF False]) simp
  qed simp
  show ?case using order_trans[OF snoc.IH one] by simp
qed simp

lemma suffix_posc: "posc c ys \<le> posc c (xs @ ys)"
proof (cases ys)
  case (Cons y ts) show ?thesis using posc_append[of c xs y ts] by (simp only: Cons; linarith)
qed simp

lemma split_short_walk:
  assumes split: "padded_split E c t P A B"
    and Q: "Correctness.walk E Q" "set Q \<subseteq> P" "posc c Q < t"
  obtains ys zs where "Q = ys @ zs" "set ys \<subseteq> B" "set zs \<subseteq> A"
proof -
  let ?ys = "takeWhile (\<lambda>x. x \<in> B) Q"
  let ?zs = "dropWhile (\<lambda>x. x \<in> B) Q"
  have eq: "Q = ?ys @ ?zs" by simp
  have ys: "set ?ys \<subseteq> B" by (auto dest: set_takeWhileD)
  have zs: "set ?zs \<subseteq> A"
  proof
    fix v assume "v \<in> set ?zs"
    then obtain pre post where part: "?zs = pre @ v # post" by (meson split_list)
    let ?q = "pre @ [v]"
    have nq: "?zs \<noteq> []" using part by simp
    have first: "hd ?zs \<notin> B" using hd_dropWhile[OF nq] .
    have path: "Q = ?ys @ ?q @ post" using eq part by (metis append.assoc append_Cons append_Nil)
    have suffix: "Correctness.walk E (?q @ post)" proof (rule walk_appendD2[where xs="?ys"])
      show "Correctness.walk E (?ys @ ?q @ post)" by (subst path[symmetric]) (rule Q(1))
      show "?q @ post \<noteq> []" by simp
    qed
    have sub: "Correctness.walk E ?q" by (rule walk_appendD[OF suffix]) simp
    have mem: "set ?q \<subseteq> P" using path Q(2) by (metis set_append Un_subset_iff)
    have small: "posc c ?q < t" using prefix_posc[of c ?q post] suffix_posc[of c "?q @ post" ?ys]
      Q(3) arg_cong[OF path, of "posc c"] by linarith
    have hd: "hd ?q \<in> A-B" using first part mem split
      by (cases pre) (auto simp: padded_split_def)
    have endpt: "last ?q \<notin> B-A"
      using sub mem hd small split unfolding padded_split_def by fastforce
    show "v \<in> A" using endpt mem split by (auto simp: padded_split_def)
  qed
  show thesis by (rule that[OF eq ys zs])
qed

inductive padded_refinement where
  leaf: "padded_refinement E c t P [P]"
| split: "padded_split E c t P A B \<Longrightarrow> padded_refinement E c t A ls \<Longrightarrow>
    padded_refinement E c t B rs \<Longrightarrow> padded_refinement E c t P (ls@rs)"

text \<open>In a fixed vertex order a cheap forward edge forbids every cut
  between its endpoints. The remaining cuts partition the order, without
  duplicating vertices. A left-to-right scan can find these cuts by tracking
  the largest head of any cheap edge whose tail has already been visited.\<close>

lemma rank_cut:
  fixes rank :: "'a \<Rightarrow> nat"
  assumes cheap: "\<And>x y. x \<in> P \<Longrightarrow> y \<in> P \<Longrightarrow> (x,y) \<in> E \<Longrightarrow>
    rank x < rank y \<Longrightarrow> t \<le> nat (c x y)"
  shows "padded_split E c t P {x\<in>P. rank x < k} {x\<in>P. k \<le> rank x}"
  by (rule padded_split_by_labels[where h="\<lambda>x. if rank x < k then 0 else t"])
     (auto intro: cheap)

lemma rank_blocks_padded:
  fixes rank :: "'a \<Rightarrow> nat"
  assumes cheap: "\<And>x y. x \<in> P \<Longrightarrow> y \<in> P \<Longrightarrow> (x,y) \<in> E \<Longrightarrow>
      rank x < rank y \<Longrightarrow> t \<le> nat (c x y)"
  shows "padded_refinement E c t {x\<in>P. rank x \<le> k}
      (map (\<lambda>j. {x\<in>P. rank x=j}) [0..<Suc k])"
proof (induction k)
  case 0 then show ?case by (simp add: padded_refinement.leaf)
next
  case (Suc k)
  let ?X = "{x\<in>P. rank x \<le> Suc k}"
  have cuts: "padded_split E c t ?X {x\<in>P. rank x \<le> k} {x\<in>P. rank x=Suc k}"
  proof -
    have left: "{x\<in>?X. rank x < Suc k} = {x\<in>P. rank x \<le> k}" by auto
    have right: "{x\<in>?X. Suc k \<le> rank x} = {x\<in>P. rank x=Suc k}" by auto
    show ?thesis unfolding left[symmetric] right[symmetric]
      by (rule rank_cut) (auto intro: cheap)
  qed
  show ?case using padded_refinement.split[OF cuts Suc.IH padded_refinement.leaf] by simp
qed

lemma seg_from_left:
  "seg_from ls k xs \<Longrightarrow> seg_from (ls@rs) k xs"
  by (induction xs arbitrary: k) (auto simp: nth_append)

lemma seg_from_concat:
  assumes "seg_from rs k xs" "seg_from ls (length ls - 1) ys"
  shows "seg_from (ls@rs) (length ls+k) (xs@ys)"
  using assms
proof (induction xs arbitrary: k)
  case Nil then show ?case using seg_from_left[of ls "length ls - 1" ys rs]
    by (auto intro: seg_from_mono)
next
  case (Cons x xs)
  then obtain j where j: "j \<le> k" "j < length rs" "x \<in> rs!j" "seg_from rs j xs" by auto
  have tail: "seg_from (ls@rs) (length ls+j) (xs@ys)" by (rule Cons.IH[OF j(4) Cons.prems(2)])
  show ?case using j tail by (auto simp: nth_append intro!: exI[of _ "length ls+j"])
qed

lemma padded_refinement_nonempty: "padded_refinement E c t P cs \<Longrightarrow> cs \<noteq> []"
  by (induction rule: padded_refinement.induct) auto

theorem padded_refinement_segment:
  assumes "padded_refinement E c t P cs" "Correctness.walk E Q" "set Q \<subseteq> P" "posc c Q < t"
  shows "segment cs Q"
  using assms
proof (induction arbitrary: Q rule: padded_refinement.induct)
  case (leaf E c t P)
  have "seg_from [P] 0 Q" using leaf.prems(2) by (induction Q) auto
  then show ?case using leaf.prems(1) by (auto simp: segment_def walk_def)
next
  case (split E c t P A B ls rs)
  obtain xs ys where eq: "Q = xs@ys" and parts: "set xs \<subseteq> B" "set ys \<subseteq> A"
    by (rule split_short_walk[OF split.hyps(1) split.prems])
  have xs: "seg_from rs (length rs-1) xs"
  proof (cases "xs=[]")
    case False
    have w: "Correctness.walk E xs" using walk_appendD split.prems(1) eq False by blast
    have "posc c xs < t" using prefix_posc[of c xs ys] split.prems(3) eq by simp
    then show ?thesis using split.IH(2)[OF w parts(1)] unfolding segment_def by blast
  qed simp
  have ys: "seg_from ls (length ls-1) ys"
  proof (cases "ys=[]")
    case False
    have w: "Correctness.walk E ys" using walk_appendD2 split.prems(1) eq False by blast
    have "posc c ys < t" using suffix_posc[of c ys xs] split.prems(3) eq by simp
    then show ?thesis using split.IH(1)[OF w parts(2)] unfolding segment_def by blast
  qed simp
  have "rs \<noteq> []" using split.hyps padded_refinement_nonempty by blast
  then have "length (ls@rs)-1 = length ls+(length rs-1)" by (cases rs) simp_all
  then show ?case using seg_from_concat[OF xs ys] eq split.prems(1)
    by (auto simp: segment_def walk_def)
qed

text \<open>
  A stage merges an induced subset of the parent at the parent's distance scale.
  The parent invariant holds on this subset even when a path witnessing weak
  diameter leaves the subset. A short walk that fits one descending segment
  therefore suffices to use the existing ordered merge with a stage-local cap.
\<close>

theorem stage_merge_returns:
  assumes R: "restricted E c" and lower: "\<forall>(u,v)\<in>E. -2 \<le> c u v"
    and P: "finite P" "call_inv E c P d" and A: "A \<subseteq> P" "A \<noteq> {}"
    and d: "1 \<le> d" and width: "1 \<le> t"
    and cov: "covers A cs"
    and padded: "\<And>Q. Correctness.walk E Q \<Longrightarrow> set Q \<subseteq> A \<Longrightarrow> posc c Q < t \<Longrightarrow> segment cs Q"
    and cap: "2*d \<le> B*t"
    and run: "rounds E c A cs (min B (card A)) labels after_closure"
  shows "\<forall>v\<in>A. labels (min B (card A)) v = after_closure (min B (card A) - 1) v"
proof -
  have bc: "breaks_cost E c A cs t" using padded unfolding breaks_cost_def by fastforce
  have fin: "finite A" using P(1) A(1) by (rule finite_subset[rotated])
  have inv: "call_inv E c A d" by (rule call_inv_mono[OF P(2) A(1) P(1) order_refl])
  have B: "1 \<le> B" using cap d by (cases B) auto
  show ?thesis by (rule merge_returns[OF R lower fin A(2) inv d cov bc width cap B run])
qed

context merge_graph
begin

theorem padded_stage_potential:
  assumes R: "restricted E cw" and parent: "finite X" "call_inv E cw X d" "P \<subseteq> X"
    and size: "1 \<le> n" "1 \<le> d" and t: "1 \<le> t" "2*d \<le> Suc bound*t"
    and ref: "padded_refinement E cw t P cs'"
  obtains lab where "merge = Return lab" "length lab = n"
    "\<forall>u<n. -2 * int n \<le> lab!u \<and> lab!u \<le> 0" "feasible E cw P (lf lab)"
proof -
  have lower: "\<forall>(u,v)\<in>E. -2 \<le> cw u v" using lowc by auto
  have fin: "finite P" by (simp add: P_def)
  have ne: "P \<noteq> {}" using card_P size by auto
  have padded: "segment cs' Q" if "Correctness.walk E Q" "set Q \<subseteq> P" "posc cw Q < t" for Q
    by (rule padded_refinement_segment[OF ref that])
  have cov: "covers P cs'"
  proof (unfold covers_def, intro ballI)
    fix x assume "x \<in> P"
    then have "segment cs' [x]" using padded[of "[x]"] t(1) by simp
    then show "\<exists>j<length cs'. x \<in> cs' ! j" by (auto simp: segment_def)
  qed
  show thesis
  proof (cases merge)
    case (Return lab) then show thesis using merge_valid(1)[OF size(1) Return] that by blast
  next
    case NegCycle
    have nf: "\<not> below_floor"
      using walk_floor[OF R lower fin] unfolding below_floor_iff by fastforce
    let ?k = "min (Suc bound) n"
    obtain l f where run: "rounds E cw P cs' ?k l f"
      and changing: "\<forall>r<?k. \<exists>v\<in>P. l (Suc r) v \<noteq> f r v"
      using merge_valid(2)[OF size(1) NegCycle] nf by blast
    have settled: "\<forall>v\<in>P. l ?k v = f (?k-1) v"
      by (rule stage_merge_returns[OF R lower parent ne size(2) t(1) cov _ t(2), unfolded card_P];
          fact)
    have k: "Suc (?k-1) = ?k" using size(1) by simp
    have "?k-1 < ?k" using k by (metis lessI)
    with changing settled k show thesis by metis
  qed
qed

end

text \<open>
  Stages are listed widest first. A merge at stage j sees its own core mass
  and the still-active suffix, including the final residual. Thus every unit
  of mass pays the sum of a geometric prefix of round budgets. Empty stages
  and an empty residual need no exceptional treatment.
\<close>

fun staged_work :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "staged_work q [] r = 0"
| "staged_work q (b#bs) r = q*(b + sum_list bs + r) + staged_work (2*q) bs r"

fun core_charge :: "nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "core_charge q [] = 0"
| "core_charge q (b#bs) = q*b + core_charge (2*q) bs"

lemma geometric_stage_work:
  "staged_work q bs r + q*(sum_list bs + r) = 2*core_charge q bs + q*2^(length bs)*r"
proof (induction bs arbitrary: q)
  case Nil then show ?case by simp
next
  case (Cons b bs)
  show ?case using Cons.IH[of "2*q"] by (simp add: algebra_simps; linarith)
qed

text \<open>
  Put h = floor(log2 L). For h at least four, choose the largest power of
  two at most h/4. This keeps the residual width proportional to d/(L log L)
  and leaves room for a logarithmic-in-L queue operation on each search.
\<close>

definition stage_cutoff :: "nat \<Rightarrow> nat" where
  "stage_cutoff L = 2^(bits ((bits L - 1) div 4) - 1)"

lemma cutoff_bounds:
  assumes large: "16 \<le> L"
  defines "t \<equiv> stage_cutoff L"
  shows "1 \<le> t" "2^(4*t) \<le> L" "bits L \<le> 8*t"
proof -
  define h where "h = bits L - 1"
  have L: "0 < L" using large by simp
  have hL: "2^h \<le> L" using two_power_bits_le[OF L] unfolding h_def .
  have bL: "bits L = Suc h" using bits_pos[OF L] unfolding h_def by simp
  have h4: "4 \<le> h"
  proof (rule ccontr)
    assume "\<not> 4 \<le> h"
    then have "(2::nat)^bits L \<le> 2^4" using bL by (intro power_increasing) auto
    then show False using less_two_power_bits[of L] large by simp
  qed
  let ?a = "h div 4"
  have a: "0 < ?a" using h4 by simp
  have t: "t = 2^(bits ?a - 1)" unfolding t_def stage_cutoff_def h_def by simp
  show "1 \<le> t" by (simp add: t)
  have lo: "t \<le> ?a" unfolding t by (rule two_power_bits_le[OF a])
  have hi: "?a < 2*t"
  proof -
    have "2^(bits ?a) = 2*t" using bits_pos[OF a] by (simp add: t)
    then show ?thesis using less_two_power_bits[of ?a] by simp
  qed
  have "4*t \<le> h" using lo by presburger
  then show "2^(4*t) \<le> L" by (meson hL order_trans power_increasing one_le_numeral)
  show "bits L \<le> 8*t" using hi bL by presburger
qed

text \<open>
  The two terms are the search and center-rescan counts of Duong's Lemma
  4.15, charging bits L per queue operation and overestimating the number
  of peeling stages by t. Mass counts incidences plus one per vertex.
\<close>

theorem construction_budget:
  fixes L M n :: nat
  assumes large: "16 \<le> L" and n: "n \<le> M"
  defines "t \<equiv> stage_cutoff L"
  shows "M * 2^t * t * bits L + n * (2^t)^2 * t \<le> 9*M*L"
proof -
  have q: "bits L \<le> 8*t" and lim: "2^(4*t) \<le> L"
    using cutoff_bounds[OF large] unfolding t_def by blast+
  have exp: "t \<le> (2::nat)^t" by (rule less_imp_le) simp
  have cube: "(2^t)^3 \<le> L"
  proof -
    have "(2::nat)^(3*t) \<le> 2^(4*t)" by (intro power_increasing) auto
    then show ?thesis using lim by (simp add: power_mult mult.commute)
  qed
  have q': "bits L \<le> 8*2^t" using q exp by linarith
  have left: "M*2^t*t*bits L \<le> M*2^t*2^t*(8*2^t)"
    by (intro mult_mono exp q' order_refl) simp_all
  have right: "n*(2^t)^2*t \<le> M*(2^t)^2*2^t"
    by (intro mult_mono n exp order_refl) simp_all
  have "M*2^t*t*bits L + n*(2^t)^2*t \<le> 9*M*(2^t)^3"
    using add_mono[OF left right] by (simp add: power3_eq_cube power2_eq_square algebra_simps)
  also have "\<dots> \<le> 9*M*L" using cube by simp
  finally show ?thesis .
qed

text \<open>The scalar accounting applies to the actual recursion tree: repeated
  or overlapping children are separate occurrences in its list. If a constructor
  pays each call from the decrease of its potential, the remaining credits at
  the root bound the whole scale. The constructor must establish this local
  inequality, including its unsuccessful attempts and the work at leaves.\<close>

theorem staged_scale_work:
  fixes work potential :: "'v call \<Rightarrow> real"
  assumes local: "\<And>s. s \<in> subtrees tree \<Longrightarrow>
    work s + (\<Sum>c\<leftarrow>children s. rate * potential c) \<le> rate * potential s"
    and root: "potential tree \<le> M*L" and rate: "rate = K*L" "0 \<le> rate"
  shows "tsum work tree \<le> K*M*L^2"
proof -
  have telescope: "tsum work t \<le> rate * potential t" if "subtrees t \<subseteq> subtrees tree" for t
    using that
  proof (induction t)
    case (Call P d cs)
    have bound: "tsum work c \<le> rate * potential c" if "c\<in>set cs" for c
    proof -
      have "subtrees c \<subseteq> subtrees (Call P d cs)" by (rule subtrees_child) (use that in simp)
      then show ?thesis using Call that by blast
    qed
    have "sum_list (map (tsum work) cs) \<le> (\<Sum>c\<leftarrow>cs. rate * potential c)"
      by (rule sum_list_mono[OF bound])
    moreover have "Call P d cs \<in> subtrees tree" using Call.prems subtrees_self by blast
    ultimately show ?case using local[of "Call P d cs"] by (simp add: tsum.simps)
  qed
  have "tsum work tree \<le> rate * potential tree" by (intro telescope) simp
  also have "\<dots> \<le> rate * (M*L)" by (rule mult_left_mono[OF root rate(2)])
  finally show ?thesis by (simp add: rate power2_eq_square algebra_simps)
qed

end
