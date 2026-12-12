section \<open>Budgeted band searches\<close>
theory Band_Budget
  imports Band_Split "Mikan_Staged.Budgeted_Divider"
begin

text \<open>
  The band trial of a center reads its two directed searches under doubling budgets, as the
  staged divider does. A search with budget \<open>b\<close> stops inside a distance layer, and every
  smaller radius is complete. The block test has decided once the block end of its choice lies
  below the stopping layer. Its choice and its sets then agree with the complete search. A
  retry is needed only while the budget is below the mass of the ball at the block end, which
  is at most \<open>1 + G\<close> times the pad. So a light trial costs \<open>O(G)\<close> times its pad, a heavy
  one \<open>O(T)\<close>, and the cuts of one side have disjoint cores.
\<close>

subsection \<open>The block choice reads a prefix\<close>

lemma find_upt_local:
  assumes f: "List.find p [a..<b] = Some k" and same: "\<And>j. a \<le> j \<Longrightarrow> j \<le> k \<Longrightarrow> q j = p j"
  shows "List.find q [a..<b] = Some k"
proof -
  obtain i where i: "i < b - a" "p ([a..<b] ! i)" "k = [a..<b] ! i" "\<forall>j<i. \<not> p ([a..<b] ! j)"
    using f unfolding find_Some_iff by auto
  have nth: "[a..<b] ! j = a + j" if "j \<le> i" for j by (rule nth_upt) (use that i(1) in arith)
  have ki: "k = a + i" using i(3) nth[of i] by simp
  have yes: "q ([a..<b] ! i)" using same[of "a+i"] i(2) nth[of i] ki by simp
  have no: "\<not> q ([a..<b] ! j)" if "j < i" for j
  proof -
    have e: "[a..<b] ! j = a + j" by (rule nth) (use that in simp)
    have "q (a+j) = p (a+j)" by (rule same) (use that ki in simp_all)
    then show ?thesis using i(4)[rule_format, OF that] e by simp
  qed
  show ?thesis unfolding find_Some_iff using i(1,3) yes no by auto
qed

definition block_of :: "band_choice \<Rightarrow> nat" where
  "block_of z = (case z of Heavy_Block k \<Rightarrow> k | Light_Cut k i \<Rightarrow> k)"

lemma choose_band_parts:
  assumes ch: "choose_band L T G s n = Some z"
  obtains k where "List.find (\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k) [0..<n] = Some k"
    "block_of z = k" "k < n"
    "(T+7) div 8 \<le> s (4*G*Suc k) \<longrightarrow> z = Heavy_Block k"
    "\<not> (T+7) div 8 \<le> s (4*G*Suc k) \<longrightarrow> (\<exists>i. List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i \<and>
       z = Light_Cut k i)"
proof -
  let ?p = "\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k"
  obtain k where fk: "List.find ?p [0..<n] = Some k"
    and rest: "(if (T+7) div 8 \<le> s (4*G*Suc k) then Some (Heavy_Block k)
      else map_option (Light_Cut k) (List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G])) = Some z"
    using ch unfolding choose_band_def by (cases "List.find ?p [0..<n]") auto
  have kn: "k < n" using fk by (auto simp: find_Some_iff)
  have bk: "block_of z = k" using rest by (auto simp: block_of_def split: if_splits)
  show ?thesis by (rule that[OF fk bk kn]) (use rest in \<open>auto split: if_splits\<close>)
qed

lemma choose_band_local:
  assumes ch: "choose_band L T G s n = Some z"
    and same: "\<And>j. j \<le> 4*G*Suc (block_of z) \<Longrightarrow> s' j = s j"
  shows "choose_band L T G s' n = Some z"
proof -
  let ?p = "\<lambda>s k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k"
  obtain k where fk: "List.find (?p s) [0..<n] = Some k" and bk: "block_of z = k" and "k < n"
    and hv: "(T+7) div 8 \<le> s (4*G*Suc k) \<longrightarrow> z = Heavy_Block k"
    and lt: "\<not> (T+7) div 8 \<le> s (4*G*Suc k) \<longrightarrow> (\<exists>i. List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i \<and>
       z = Light_Cut k i)"
    by (rule choose_band_parts[OF ch])
  have eq: "s' j = s j" if "j \<le> 4*G*Suc k" for j using same that bk by simp
  have blk: "?p s' j = ?p s j" if "0 \<le> j" "j \<le> k" for j
  proof -
    have "4*G*Suc j \<le> 4*G*Suc k" "4*G*j \<le> 4*G*Suc k"
      using that(2) mult_le_mono2[of "Suc j" "Suc k" "4*G"] mult_le_mono2[of j "Suc k" "4*G"] by simp_all
    then show ?thesis using eq by (simp add: dy_block_def)
  qed
  have fk': "List.find (?p s') [0..<n] = Some k" by (rule find_upt_local[OF fk blk])
  have top: "s' (4*G*Suc k) = s (4*G*Suc k)" by (rule eq) simp
  show ?thesis
  proof (cases "(T+7) div 8 \<le> s (4*G*Suc k)")
    case True then show ?thesis using fk' top hv unfolding choose_band_def by simp
  next
    case False
    obtain i where fi: "List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i" and z: "z = Light_Cut k i"
      using lt False by blast
    have i: "i < 4*G*k+3*G" using fi by (auto simp: find_Some_iff)
    have tst: "band_cut_test L T G s' j = band_cut_test L T G s j" if "4*G*k+G \<le> j" "j \<le> i" for j
    proof -
      have "j + G \<le> 4*G*Suc k" "Suc j \<le> 4*G*Suc k" "j - G \<le> 4*G*Suc k" "j \<le> 4*G*Suc k" using that i by auto
      then show ?thesis using eq by (simp add: band_cut_test_def dy_shell_def)
    qed
    have fi': "List.find (band_cut_test L T G s') [4*G*k+G..<4*G*k+3*G] = Some i" by (rule find_upt_local[OF fi tst])
    show ?thesis using fk' fi' False top z unfolding choose_band_def by simp
  qed
qed

lemma choose_band_light:
  assumes ch: "choose_band L T G s n = Some (Light_Cut k i)"
  shows "dy_block L T G s k" "k < n" "4*G*k+G \<le> i" "i < 4*G*k+3*G"
proof -
  let ?p = "\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k"
  obtain k' where fk: "List.find ?p [0..<n] = Some k'" and bk: "block_of (Light_Cut k i) = k'" and kn: "k' < n"
    and hv: "(T+7) div 8 \<le> s (4*G*Suc k') \<longrightarrow> Light_Cut k i = Heavy_Block k'"
    and lt: "\<not> (T+7) div 8 \<le> s (4*G*Suc k') \<longrightarrow> (\<exists>i'. List.find (band_cut_test L T G s) [4*G*k'+G..<4*G*k'+3*G] = Some i' \<and>
       Light_Cut k i = Light_Cut k' i')"
    by (rule choose_band_parts[OF ch])
  have k: "k' = k" using bk by (simp add: block_of_def)
  have nh: "\<not> (T+7) div 8 \<le> s (4*G*Suc k)" using hv k by auto
  have "?p k" using fk k by (auto simp: find_Some_iff)
  then show "dy_block L T G s k" using nh by blast
  show "k < n" using kn k by simp
  obtain i' where fi: "List.find (band_cut_test L T G s) [4*G*k+G..<4*G*k+3*G] = Some i'" and ii: "i' = i"
    using lt nh k by auto
  have "i \<in> set [4*G*k+G..<4*G*k+3*G]" using fi ii by (auto dest: find_Some_iff[THEN iffD1] simp: in_set_conv_nth)
  then show "4*G*k+G \<le> i" "i < 4*G*k+3*G" by simp_all
qed

lemma deficit_le:
  assumes T: "T \<le> 2^L" shows "deficit T x \<le> L"
proof (cases "T div x = 0")
  case True then show ?thesis by (simp add: deficit_def)
next
  case False
  have "(2::nat)^(bits (T div x)-1) \<le> T div x" by (rule two_power_bits_le) (use False in simp)
  also have "\<dots> \<le> T" by simp
  also have "\<dots> \<le> 2^L" by (rule T)
  finally show ?thesis by (simp add: deficit_def)
qed

text \<open>A light block grows by at most a factor \<open>1 + G\<close>.\<close>
lemma light_block_growth:
  assumes blk: "dy_block L T G s k" and T: "T \<le> 2^L" and L: "0 < L"
  shows "s (4*G*Suc k) \<le> Suc G * s (4*G*k)"
proof -
  let ?a = "s (4*G*k)"
  have d: "deficit T (s (4*G*Suc k)) \<le> L" by (rule deficit_le[OF T])
  have "?a * (deficit T (s (4*G*Suc k)) * G) div (12*L) \<le> ?a * (L * G) div (12*L)"
    by (rule div_le_mono, rule mult_le_mono2, rule mult_le_mono1[OF d])
  also have "\<dots> \<le> ?a * G"
  proof -
    have "?a * (L * G) = (?a * G) * L" by (simp add: mult_ac)
    then have "?a * (L * G) div (12*L) = (?a * G) * L div (L*12)" by (simp add: mult_ac)
    also have "\<dots> = (?a * G) div 12" using L by (simp add: div_mult2_eq)
    also have "\<dots> \<le> ?a * G" by simp
    finally show ?thesis .
  qed
  finally have "s (4*G*Suc k) - ?a \<le> ?a * G" using blk unfolding dy_block_def by linarith
  then have "s (4*G*Suc k) \<le> ?a + ?a * G" by arith
  then show ?thesis by (simp add: mult.commute)
qed

subsection \<open>Doubling budgets over two directions\<close>

datatype 'v band_side = Side_More | Side_Heavy | Side_Light "'v set" "'v set" "'v set"

fun band_early :: "'v band_side \<Rightarrow> 'v band_side \<Rightarrow> 'v band_trial option" where
  "band_early (Side_Light A B N) z = Some (Band_Cut True A B N)"
| "band_early Side_Heavy Side_Heavy = Some Band_Heavy"
| "band_early Side_Heavy (Side_Light A B N) = Some (Band_Cut False A B N)"
| "band_early Side_More (Side_Light A B N) = Some (Band_Cut False A B N)"
| "band_early _ _ = None"

text \<open>The charging of the staged \<open>center_doubling\<close>, for answers that also carry a band.\<close>

locale band_doubling =
  fixes T :: nat and g :: "bool\<Rightarrow>nat\<Rightarrow>'v band_side" and vol :: "'v set\<Rightarrow>nat"
  assumes positive: "0<T" and at_cap: "\<And>out. g out T\<noteq>Side_More"
    and stable: "\<And>out b z. g out b=z \<Longrightarrow> z\<noteq>Side_More \<Longrightarrow> g out T=z"
    and insufficient: "\<And>out b A B N. g out b=Side_More \<Longrightarrow> g out T=Side_Light A B N \<Longrightarrow> b<vol B"
    and pad: "\<And>out A B N. g out T=Side_Light A B N \<Longrightarrow> 1\<le>vol B"
begin

abbreviation "result b \<equiv> band_early (g True b) (g False b)"

definition run where "run = double_until T result"

lemma run_eqs[simp]:
  "run 0 b=(None,b,0)"
  "run (Suc k) b=(case result b of Some r \<Rightarrow> (Some r,b,2*b)
    | None \<Rightarrow> (case run k (min (2*b) T) of (a,last_budget,spent) \<Rightarrow> (a,last_budget,2*b+spent)))"
  by (simp_all only: run_def double_until.simps)

lemma capped: "result T\<noteq>None" using at_cap[of True] at_cap[of False] by (cases "g True T"; cases "g False T") auto

lemma valid_answer:
  "result b=Some Band_Heavy \<Longrightarrow> g True T=Side_Heavy \<and> g False T=Side_Heavy"
  "result b=Some(Band_Cut out A B N) \<Longrightarrow> g out T=Side_Light A B N"
  using stable[where b=b] by (cases "g True b"; cases "g False b"; auto)+

lemma earlier_budget:
  assumes miss: "result b=None" and win: "g out T=Side_Light A B N"
  shows "b<vol B"
proof -
  have "g out b=Side_More" using stable[where b=b] miss win by (cases out; cases "g True b"; cases "g False b"; auto)
  then show ?thesis by (rule insufficient[OF _ win])
qed

lemma run_post:
  assumes b: "1\<le>b" "b\<le>T" "T\<le>b*2^k"
  shows "\<exists>r last_budget spent. run (Suc k) b=(Some r,last_budget,spent) \<and> result last_budget=Some r \<and> last_budget\<le>T \<and>
    spent+2*b\<le>6*last_budget \<and> (\<forall>out A B N. r=Band_Cut out A B N \<longrightarrow> last_budget\<le>max b (2*vol B))"
  using b
proof (induction k arbitrary: b)
  case 0
  have eq: "b=T" using "0.prems" by simp
  obtain r where r: "result b=Some r" using capped eq by (cases "result b") auto
  show ?case by (intro exI[of _ r] exI[of _ b] exI[of _ "2*b"]) (use r eq in auto)
next
  case (Suc k)
  show ?case
  proof (cases "result b")
    case (Some r) then show ?thesis by (intro exI[of _ r] exI[of _ b] exI[of _ "2*b"]) (use Suc.prems in auto)
  next
    case None
    have lt: "b<T" using None capped Suc.prems(2) by (cases "b=T") auto
    let ?b="min (2*b) T"
    have budget: "T\<le>?b*2^k" using Suc.prems(3) by (cases "T\<le>2*b") (simp_all add: min_absorb1 min_absorb2 algebra_simps)
    obtain r last_budget spent where rec: "run (Suc k) ?b=(Some r,last_budget,spent)" and hit: "result last_budget=Some r" "last_budget\<le>T"
      and bound: "spent+2*?b\<le>6*last_budget"
      and max: "\<forall>out A B N. r=Band_Cut out A B N \<longrightarrow> last_budget\<le>max ?b (2*vol B)"
      using Suc.IH[OF _ _ budget] Suc.prems(1) positive by auto
    have shrink: "last_budget\<le>2*vol B" if r: "r=Band_Cut out A B N" for out A B N
    proof -
      have w: "g out T=Side_Light A B N" using valid_answer(2)[of last_budget out A B N] hit(1) r by simp
      have p: "b<vol B" by (rule earlier_budget[OF None w])
      show ?thesis using max[rule_format, OF r] p by simp
    qed
    have total: "(2*b+spent)+2*b\<le>6*last_budget"
    proof (cases "2*b\<le>T")
      case True then show ?thesis using bound by (simp add: min_absorb1 algebra_simps)
    next
      case False
      have at: "?b=T" using False by simp
      obtain u where rt: "result T=Some u" using capped by (cases "result T") auto
      have last_budget: "last_budget=T" "spent=2*T" using rec by (simp_all add: at rt)
      show ?thesis using lt last_budget by arith
    qed
    show ?thesis by (intro exI[of _ r] exI[of _ last_budget] exI[of _ "2*b+spent"])
      (use rec None hit total shrink in auto)
  qed
qed

theorem budgeted_center:
  "\<exists>r last_budget spent. run (Suc(bits T)) 1=(Some r,last_budget,spent) \<and> result last_budget=Some r \<and>
    spent\<le>6*T \<and> (\<forall>out A B N. r=Band_Cut out A B N \<longrightarrow> spent\<le>12*vol B)"
proof -
  obtain r last_budget spent where run: "run (Suc(bits T)) 1=(Some r,last_budget,spent)" and hit: "result last_budget=Some r" "last_budget\<le>T"
    and a: "spent+2*1\<le>6*last_budget" and m: "\<forall>out A B N. r=Band_Cut out A B N \<longrightarrow> last_budget\<le>max 1 (2*vol B)"
    using run_post[where b=1 and k="bits T"] positive less_two_power_bits[of T] by auto
  have light: "spent\<le>12*vol B" if r: "r=Band_Cut out A B N" for out A B N
  proof -
    have "1\<le>vol B" using pad[of out A B N] valid_answer(2)[of last_budget out A B N] hit(1) r by simp
    then show ?thesis using m[rule_format, OF r] a by arith
  qed
  show ?thesis using run hit a light by (intro exI[of _ r] exI[of _ last_budget] exI[of _ spent]) auto
qed

end

subsection \<open>Reading one direction\<close>

definition block_end :: "nat \<Rightarrow> band_choice \<Rightarrow> nat" where "block_end G z = 4*G*Suc (block_of z)"

text \<open>The answer of one direction from a trace prefix that stops at \<open>inc\<close>. It is \<open>Side_More\<close>
  until the block end of the choice lies below the stopping layer.\<close>

definition read_band :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    helem list \<Rightarrow> int option \<Rightarrow> nat band_side" where
  "read_band mass L G n rad w T ps inc = (case choose_band L T G (\<lambda>i. prefix_weight mass ps (rad i)) n of
      None \<Rightarrow> Side_More
    | Some z \<Rightarrow> if inc_le inc (int (rad (block_end G z))) then Side_More else
        (case z of Heavy_Block k \<Rightarrow> Side_Heavy
         | Light_Cut k i \<Rightarrow> Side_Light (prefix_ball ps (rad i)) (prefix_ball ps (rad (Suc i)))
             (prefix_band ps (rad i) w)))"

lemma inc_le_mono: "inc_le inc r \<Longrightarrow> r \<le> r' \<Longrightarrow> inc_le inc r'"
  unfolding inc_le_def by auto

locale band_csr = csr_regions V mass L N st to eid cst E c D d arrange
  for V mass L N st to eid cst E c D d arrange +
  fixes b :: nat
  assumes b_pos: "1 \<le> b" and L_band: "L = (2^b)^8" and D_scale: "D = d div 64"
begin

sublocale B: band_divider V mass L E c D d points b
  by (rule band_divider.intro[OF divider.trace_divider_axioms], rule band_divider_axioms.intro)
    (rule b_pos L_band D_scale)+

abbreviation "qrec out U s bud \<equiv> fst(snd(snd(snd(queue_view.settled N (st out) (to out) (eid out) cst U mass s D arrange bud))))"
abbreviation "qcut out U s bud \<equiv> snd(snd(snd(snd(snd(queue_view.settled N (st out) (to out) (eid out) cst U mass s D arrange bud)))))"
abbreviation "read_at T ps inc \<equiv> read_band mass L B.bG B.bN B.lrad B.lw T ps inc"

definition side_at :: "nat set \<Rightarrow> bool \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat band_side" where
  "side_at P out U s bud = read_at (G.vol P) (qrec out U s bud) (qcut out U s bud)"

abbreviation "full_side P out U s \<equiv> read_at (G.vol P) (points out U s) None"

lemma trace_agree:
  assumes UV: "U\<subseteq>V" and s: "s\<in>U" and r: "r\<le>2*D" and ok: "\<not> inc_le (qcut out U s bud) (int r)"
  shows "prefix_ball (qrec out U s bud) r = prefix_ball (points out U s) r"
    "prefix_weight mass (qrec out U s bud) r = prefix_weight mass (points out U s) r"
proof -
  interpret Q: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF UV s])
  interpret F: settled_balls E c U s out D mass "points out U s" by (rule Q.points_correct(1))
  have p: "set (map snd (upto (int r) (qrec out U s bud))) = F.ball r"
    by (rule Q.completed_prefix[OF Q.budget_post(2) r ok])
  have dis: "distinct (map snd (qrec out U s bud))" using Q.budget_post(2)[of bud] unfolding Q.Q.ball_post_def by blast
  show "prefix_ball (qrec out U s bud) r = prefix_ball (points out U s) r"
    unfolding prefix_ball_def using p F.prefix[OF r] by simp
  show "prefix_weight mass (qrec out U s bud) r = prefix_weight mass (points out U s) r"
    unfolding prefix_weight_def
    using complete_prefix_count(2)[OF dis p, of mass] complete_prefix_count(2)[OF F.distinct F.prefix[OF r], of mass]
    by simp
qed

text \<open>The complete search always decides, and its choice ends within the \<open>S\<close> shells.\<close>
lemma full_choice:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" and s: "s\<in>U"
  obtains z where "choose_band L (G.vol P) B.bG (\<lambda>i. prefix_weight mass (points out U s) (B.lrad i)) B.bN = Some z"
    "block_end B.bG z \<le> B.bS"
proof -
  have UV: "U\<subseteq>V" using U P by blast
  interpret S: settled_balls E c U s out D mass "points out U s" by (rule divider.traces[OF UV s])
  let ?s = "\<lambda>i. prefix_weight mass (points out U s) (B.lrad i)"
  have mono: "?s i \<le> ?s (Suc i)" for i by (rule prefix_weight_mono[OF B.lrad_mono]) simp
  have sv: "?s 0 = G.vol (S.ball (B.lrad 0))"
    using S.prefix_facts(2)[of "B.lrad 0"] B.lrad_le[of 0] by (simp add: G.vol_def)
  have pos: "0 < ?s 0" using sv S.center_mass[of "B.lrad 0"] by (simp add: G.vol_def)
  have T: "G.vol P \<le> 2^L" by (rule G.vol_le[OF P])
  have b: "0 < b" using b_pos by simp
  obtain z where ch: "choose_band L (G.vol P) B.bG ?s B.bN = Some z"
    using choose_band_total[OF B.params_pos(6) B.params_pos(1) b T pos mono B.jump] unfolding B.bN_def[symmetric]
    by blast
  have "block_of z < B.bN" using choose_band_parts[OF ch] by metis
  then have "block_end B.bG z \<le> B.bS" unfolding block_end_def B.bS_def by (intro mult_le_mono2) simp
  then show ?thesis using that ch by blast
qed

lemma side_facts:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" and s: "s\<in>U"
  shows "full_side P out U s \<noteq> Side_More"
    "side_at P out U s bud \<noteq> Side_More \<Longrightarrow> side_at P out U s bud = full_side P out U s"
    "G.vol U \<le> bud \<Longrightarrow> side_at P out U s bud = full_side P out U s"
    "side_at P out U s bud = Side_More \<Longrightarrow> full_side P out U s = Side_Light A B Z \<Longrightarrow> bud < Suc B.bG * G.vol B"
    "full_side P out U s = Side_Light A B Z \<Longrightarrow> B.side_trial (G.vol P) (points out U s) = Some (A,B,Z)"
    "full_side P out U s = Side_Heavy \<Longrightarrow> B.side_trial (G.vol P) (points out U s) = None"
proof -
  have UV: "U\<subseteq>V" using U P by blast
  interpret Q: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF UV s])
  interpret F: settled_balls E c U s out D mass "points out U s" by (rule Q.points_correct(1))
  let ?T = "G.vol P" and ?ps = "points out U s" and ?qs = "qrec out U s bud" and ?cut = "qcut out U s bud"
  let ?f = "\<lambda>i. prefix_weight mass ?ps (B.lrad i)" and ?g = "\<lambda>i. prefix_weight mass ?qs (B.lrad i)"
  obtain z where fz: "choose_band L ?T B.bG ?f B.bN = Some z" and ze: "block_end B.bG z \<le> B.bS"
    by (rule full_choice[OF P U s])
  have rad: "B.lrad j \<le> 2*D" if "j \<le> B.bS" for j using B.lrad_le[OF that] by simp
  text \<open>Below the stopping layer the prefix and the complete trace agree.\<close>
  have agree: "?g j = ?f j \<and> prefix_ball ?qs (B.lrad j) = prefix_ball ?ps (B.lrad j)"
    if j: "j \<le> e" and e: "e \<le> B.bS" and ok: "\<not> inc_le ?cut (int (B.lrad e))" for j e
  proof -
    have le: "B.lrad j \<le> B.lrad e" by (rule B.lrad_mono[OF j])
    have okj: "\<not> inc_le ?cut (int (B.lrad j))" using ok inc_le_mono[of ?cut "int (B.lrad j)" "int (B.lrad e)"] le by auto
    note t = trace_agree[OF UV s rad[OF order_trans[OF j e]] okj]
    show ?thesis using t by simp
  qed
  have band_agree: "prefix_band ?qs (B.lrad i) B.lw = prefix_band ?ps (B.lrad i) B.lw"
    if i: "i + B.bG \<le> e" and e: "e \<le> B.bS" and ok: "\<not> inc_le ?cut (int (B.lrad e))" for i e
  proof -
    have w: "B.lrad i + B.lw \<le> B.lrad e" using B.lrad_band[of i] B.lrad_mono[OF i] by linarith
    have ok1: "\<not> inc_le ?cut (int (B.lrad i + B.lw))" using ok inc_le_mono[of ?cut "int (B.lrad i + B.lw)" "int (B.lrad e)"] w by auto
    have le2: "int (B.lrad i - B.lw) \<le> int (B.lrad i + B.lw)" by (subst of_nat_le_iff) simp
    have ok2: "\<not> inc_le ?cut (int (B.lrad i - B.lw))" using ok1 inc_le_mono[OF _ le2] by blast
    have r1: "B.lrad i + B.lw \<le> 2*D" using w B.lrad_le[OF e] by linarith
    have r2: "B.lrad i - B.lw \<le> 2*D" using r1 by linarith
    show ?thesis unfolding prefix_band_def using trace_agree(1)[OF UV s r1 ok1] trace_agree(1)[OF UV s r2 ok2] by simp
  qed
  text \<open>A light answer of the complete search.\<close>
  have light_parts: "\<exists>k i. z = Light_Cut k i \<and> A = prefix_ball ?ps (B.lrad i) \<and> B = prefix_ball ?ps (B.lrad (Suc i)) \<and>
      Z = prefix_band ?ps (B.lrad i) B.lw" if "full_side P out U s = Side_Light A B Z"
    using that fz by (cases z) (auto simp: read_band_def inc_le_def)
  have full_eq: "full_side P out U s = (case z of Heavy_Block k \<Rightarrow> Side_Heavy
      | Light_Cut k i \<Rightarrow> Side_Light (prefix_ball ?ps (B.lrad i)) (prefix_ball ?ps (B.lrad (Suc i))) (prefix_band ?ps (B.lrad i) B.lw))"
    using fz by (simp add: read_band_def inc_le_def)
  show "full_side P out U s \<noteq> Side_More" unfolding full_eq by (cases z) simp_all
  text \<open>If the prefix decides, it decides as the complete search.\<close>
  have decided: "side_at P out U s bud = full_side P out U s"
    if ok: "\<not> inc_le ?cut (int (B.lrad (block_end B.bG z)))"
  proof -
    have same: "?g j = ?f j" if "j \<le> 4*B.bG*Suc (block_of z)" for j
      using agree[OF that[folded block_end_def] ze ok] by blast
    have gz: "choose_band L ?T B.bG ?g B.bN = Some z" by (rule choose_band_local[OF fz same])
    show ?thesis
    proof (cases z)
      case (Heavy_Block k) then show ?thesis using gz ok fz by (simp add: side_at_def read_band_def inc_le_def)
    next
      case (Light_Cut k i)
      note ki = choose_band_light[OF fz[unfolded Light_Cut]]
      have e: "block_end B.bG z = 4*B.bG*Suc k" by (simp add: block_end_def block_of_def Light_Cut)
      have i1: "i \<le> block_end B.bG z" "Suc i \<le> block_end B.bG z" "i + B.bG \<le> block_end B.bG z" using ki(4) e by simp_all
      have balls: "prefix_ball ?qs (B.lrad i) = prefix_ball ?ps (B.lrad i)"
        "prefix_ball ?qs (B.lrad (Suc i)) = prefix_ball ?ps (B.lrad (Suc i))"
        using agree[OF i1(1) ze ok] agree[OF i1(2) ze ok] by blast+
      have bnd: "prefix_band ?qs (B.lrad i) B.lw = prefix_band ?ps (B.lrad i) B.lw" by (rule band_agree[OF i1(3) ze ok])
      show ?thesis using gz ok fz balls bnd by (simp add: side_at_def read_band_def inc_le_def Light_Cut)
    qed
  qed
  show "side_at P out U s bud \<noteq> Side_More \<Longrightarrow> side_at P out U s bud = full_side P out U s"
  proof -
    assume nm: "side_at P out U s bud \<noteq> Side_More"
    obtain y where gy: "choose_band L ?T B.bG ?g B.bN = Some y" and oky: "\<not> inc_le ?cut (int (B.lrad (block_end B.bG y)))"
      using nm by (auto simp: side_at_def read_band_def split: option.splits if_splits)
    have ye: "block_end B.bG y \<le> B.bS"
    proof -
      have "block_of y < B.bN" using choose_band_parts[OF gy] by metis
      then show ?thesis unfolding block_end_def B.bS_def by (intro mult_le_mono2) simp
    qed
    have same: "?f j = ?g j" if "j \<le> 4*B.bG*Suc (block_of y)" for j
      using agree[OF that[folded block_end_def] ye oky] by simp
    have "choose_band L ?T B.bG ?f B.bN = Some y" by (rule choose_band_local[OF gy same])
    then have "y = z" using fz by simp
    then show ?thesis using decided oky by simp
  qed
  show "G.vol U \<le> bud \<Longrightarrow> side_at P out U s bud = full_side P out U s"
  proof -
    assume cap: "G.vol U \<le> bud"
    have "?cut = None" by (rule Q.budget_at_cap) (use cap in \<open>simp add: G.vol_def\<close>)
    then show ?thesis by (intro decided) (simp add: inc_le_def)
  qed
  show "full_side P out U s = Side_Light A B Z \<Longrightarrow> B.side_trial ?T ?ps = Some (A,B,Z)"
    using light_parts fz by (auto simp: B.side_trial_def B.light_pick_def)
  show "full_side P out U s = Side_Heavy \<Longrightarrow> B.side_trial ?T ?ps = None"
    using fz full_eq by (cases z) (simp_all add: B.side_trial_def B.light_pick_def)
  assume more: "side_at P out U s bud = Side_More" and light: "full_side P out U s = Side_Light A B Z"
  obtain k i where z: "z = Light_Cut k i" and AB: "A = prefix_ball ?ps (B.lrad i)" "B = prefix_ball ?ps (B.lrad (Suc i))"
    using light_parts[OF light] by blast
  note ki = choose_band_light[OF fz[unfolded z]]
  let ?e = "4*B.bG*Suc k"
  have e: "block_end B.bG z = ?e" by (simp add: block_end_def block_of_def z)
  have hit: "inc_le ?cut (int (B.lrad ?e))"
  proof (rule ccontr)
    assume "\<not> inc_le ?cut (int (B.lrad ?e))"
    then have "side_at P out U s bud = full_side P out U s" using decided e by simp
    then show False using more light by simp
  qed
  obtain a where cut: "?cut = Some a" "a \<le> int (B.lrad ?e)" using hit unfolding inc_le_def by blast
  have I: "Q.Q.binv bud (Q.start bud)" by (rule Q.Q.binit) simp_all
  obtain lab seen h ps' bud' where zs: "Q.settled bud = (lab,seen,h,ps',bud',Some a)" using cut(1) by (cases "Q.settled bud") auto
  have less: "bud < Q.Q.layer_volume a" by (rule Q.Q.queue_stopped_layer[OF I]) (simp only: Q.budget_post(1) zs)
  have ee: "?e \<le> B.bS" using ze e by simp
  have re: "B.lrad ?e \<le> 2*D" by (rule rad[OF ee])
  have mono_layer: "Q.Q.layer_volume a \<le> Q.Q.layer_volume (int r)" if "a \<le> int r" for r
  proof -
    have "nat a \<le> r" using that by (simp add: nat_le_iff)
    then show ?thesis unfolding Q.Q.layer_volume_def
      by (intro sum_mono2) (auto intro: finite_subset[of _ "{..<N}"] order_trans[OF _ enat_ord_simps(1)[THEN iffD2]])
  qed
  have larger: "Q.Q.layer_volume a \<le> Q.Q.layer_volume (int (B.lrad ?e))" by (rule mono_layer[OF cut(2)])
  have whole: "vol_pts mass (upto (int (B.lrad ?e)) ?ps) = Q.Q.layer_volume (int (B.lrad ?e))"
    by (rule Q.Q.complete_layer_volume[OF Q.full_post]) (use re in \<open>simp_all add: inc_le_def\<close>)
  have fe: "bud < ?f ?e" using less larger whole by (simp add: prefix_weight_def)
  have T: "?T \<le> 2^L" by (rule G.vol_le[OF P])
  have grow: "?f ?e \<le> Suc B.bG * ?f (4*B.bG*k)" by (rule light_block_growth[OF ki(1) T]) (use B.params_pos(6) in simp)
  have mono: "?f (4*B.bG*k) \<le> ?f (Suc i)" by (rule prefix_weight_mono[OF B.lrad_mono]) (use ki(3) in simp)
  have si: "Suc i \<le> B.bS" using ki(4) ee by simp
  have vb: "?f (Suc i) = G.vol B" using F.prefix_facts[OF rad[OF si]] AB(2) by (simp add: G.vol_def)
  have "Suc B.bG * ?f (4*B.bG*k) \<le> Suc B.bG * G.vol B" by (rule mult_le_mono2) (use mono vb in simp)
  then show "bud < Suc B.bG * G.vol B" using fe grow by linarith
qed

abbreviation "at_band P U W s out \<equiv> side_at P out (if out then U else W) s"

lemma band_budget_instance:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  shows "band_doubling (G.vol P) (at_band P U W s) (\<lambda>B. Suc B.bG * G.vol B)"
proof
  show "0<G.vol P" using G.vol_pos[OF P] s U by force
  have sub: "(if out then U else W)\<subseteq>P" and elt: "s\<in>(if out then U else W)" for out using U s by simp_all
  have vol_side: "G.vol (if out then U else W) \<le> G.vol P" for out by (rule G.vol_mono[OF sub P])
  have at: "at_band P U W s out (G.vol P) = full_side P out (if out then U else W) s" for out
    by (rule side_facts(3)[OF P sub elt vol_side])
  show "at_band P U W s out (G.vol P)\<noteq>Side_More" for out unfolding at by (rule side_facts(1)[OF P sub elt])
  show "at_band P U W s out bud=z \<Longrightarrow> z\<noteq>Side_More \<Longrightarrow> at_band P U W s out (G.vol P)=z" for out bud z
    using side_facts(2)[OF P sub[of out] elt[of out], of out bud] at[of out] by simp
  show "at_band P U W s out bud=Side_More \<Longrightarrow> at_band P U W s out (G.vol P)=Side_Light A B Z \<Longrightarrow>
      bud<Suc B.bG * G.vol B" for out bud A B Z
    using side_facts(4)[OF P sub[of out] elt[of out], of out bud A B Z] at[of out] by simp
  fix out A B Z assume cut: "at_band P U W s out (G.vol P)=Side_Light A B Z"
  have tr: "B.side_trial (G.vol P) (points out (if out then U else W) s) = Some (A,B,Z)"
    using side_facts(5)[OF P sub[of out] elt[of out]] cut at[of out] by simp
  have inc: "s\<in>A" "A\<subseteq>B" "B\<subseteq>(if out then U else W)"
    using B.band_direction[OF sub[of out] P elt[of out], of out] by (simp_all only: tr option.case prod.case; blast)+
  have "1\<le>G.vol B" by (rule G.vol_pos) (use inc sub[of out] P in blast)+
  then show "1\<le>Suc B.bG * G.vol B" by simp
qed

definition band_run :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial option \<times> nat \<times> nat" where
  "band_run P U W s = double_until (G.vol P) (\<lambda>bud. band_early (side_at P True U s bud) (side_at P False W s bud))
     (Suc (bits (G.vol P))) 1"

definition budget_trial :: "nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat band_trial" where
  "budget_trial P U W s = (case fst (band_run P U W s) of Some r \<Rightarrow> r | None \<Rightarrow> Band_Heavy)"

abbreviation "band_spent P U W s \<equiv> snd (snd (band_run P U W s))"

lemma band_measured:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  shows "band_spent P U W s \<le> 6*G.vol P"
    "budget_trial P U W s = Band_Cut out A B Z \<Longrightarrow> band_spent P U W s \<le> 12*(Suc B.bG * G.vol B)"
    "budget_trial P U W s = Band_Cut out A B Z \<Longrightarrow> full_side P out (if out then U else W) s = Side_Light A B Z"
    "budget_trial P U W s = Band_Heavy \<Longrightarrow> full_side P True U s = Side_Heavy \<and> full_side P False W s = Side_Heavy"
proof -
  interpret C: band_doubling "G.vol P" "at_band P U W s" "\<lambda>B. Suc B.bG * G.vol B" by (rule band_budget_instance[OF P U s])
  have same: "band_run P U W s = C.run (Suc (bits (G.vol P))) 1" by (simp add: band_run_def C.run_def)
  obtain r last n where run: "band_run P U W s = (Some r,last,n)" and hit: "C.result last = Some r"
    and bill: "n \<le> 6*G.vol P" "\<forall>out A B Z. r = Band_Cut out A B Z \<longrightarrow> n \<le> 12*(Suc B.bG * G.vol B)"
    using C.budgeted_center unfolding same[symmetric] by blast
  have pick: "budget_trial P U W s = r" by (simp add: budget_trial_def run)
  show "band_spent P U W s \<le> 6*G.vol P" using bill(1) by (simp add: run)
  show "budget_trial P U W s = Band_Cut out A B Z \<Longrightarrow> band_spent P U W s \<le> 12*(Suc B.bG * G.vol B)"
    using bill(2) by (simp add: run pick)
  have sub: "(if out then U else W)\<subseteq>P" and elt: "s\<in>(if out then U else W)" for out using U s by simp_all
  have vol_side: "G.vol (if out then U else W) \<le> G.vol P" for out by (rule G.vol_mono[OF sub P])
  have at: "at_band P U W s out (G.vol P) = full_side P out (if out then U else W) s" for out
    by (rule side_facts(3)[OF P sub elt vol_side])
  show "budget_trial P U W s = Band_Cut out A B Z \<Longrightarrow> full_side P out (if out then U else W) s = Side_Light A B Z"
    using C.valid_answer(2)[of last out A B Z] hit at[of out] by (simp add: pick)
  show "budget_trial P U W s = Band_Heavy \<Longrightarrow> full_side P True U s = Side_Heavy \<and> full_side P False W s = Side_Heavy"
    using C.valid_answer(1)[of last] hit at[of True] at[of False] by (simp add: pick)
qed

theorem budget_trial_ok:
  assumes P: "P\<subseteq>V"
  shows "B.trial_ok P (budget_trial P)"
  unfolding B.trial_ok_def
proof (intro allI impI, rule conjI)
  fix U W s assume U: "U\<subseteq>P" and W: "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  have u: "s\<in>U" "s\<in>W" using s by auto
  show "budget_trial P U W s = Band_Heavy \<longrightarrow> divider.large_balls P s"
  proof
    assume h: "budget_trial P U W s = Band_Heavy"
    have hv: "full_side P True U s = Side_Heavy" "full_side P False W s = Side_Heavy"
      using band_measured(4)[OF P U W s h] by blast+
    have n: "B.side_trial (G.vol P) (points True U s) = None" "B.side_trial (G.vol P) (points False W s) = None"
      using side_facts(6)[OF P U u(1) hv(1)] side_facts(6)[OF P W u(2) hv(2)] by blast+
    have o: "G.vol P\<le>8*G.vol (divider.ball P s True)" using B.band_direction[OF U P u(1), of True] by (simp only: n(1) option.case)
    have i: "G.vol P\<le>8*G.vol (divider.ball P s False)" using B.band_direction[OF W P u(2), of False] by (simp only: n(2) option.case)
    show "divider.large_balls P s" using o i by (intro allI, rename_tac out, case_tac out) auto
  qed
next
  fix U W s assume U: "U\<subseteq>P" and W: "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  show "\<forall>out A B Z. budget_trial P U W s = Band_Cut out A B Z \<longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c B.lt U B (U-A) else padded_split E c B.lt W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> Z = band B.lw h r (if out then U else W))"
  proof (intro allI impI)
    fix out A B Z assume cut: "budget_trial P U W s = Band_Cut out A B Z"
    let ?side = "if out then U else W"
    have sub: "?side\<subseteq>P" and elt: "s\<in>?side" using U W s by auto
    have full: "full_side P out ?side s = Side_Light A B Z" by (rule band_measured(3)[OF P U W s cut])
    have tr: "B.side_trial (G.vol P) (points out ?side s) = Some (A,B,Z)" by (rule side_facts(5)[OF P sub elt full])
    show "s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c B.lt U B (U-A) else padded_split E c B.lt W (W-A) B) \<and>
      (\<exists>h r. rises E c (if out then U else W) h \<and>
         (if out then A = {v\<in>U. h v \<le> r} \<and> U - A = {v\<in>U. r < h v}
          else A = {v\<in>W. r < h v} \<and> W - A = {v\<in>W. h v \<le> r}) \<and> Z = band B.lw h r (if out then U else W))"
      using B.band_direction[OF sub P elt, of out] by (simp only: tr option.case prod.case; cases out; simp)
  qed
qed

abbreviation "budget_shape \<equiv> B.band_shape budget_trial"

theorem budget_shape_correct:
  assumes P: "P\<subseteq>V" and inv: "call_inv E c P d"
  shows "node_domain (budget_shape P) = P \<and> band_lawful E c d (budget_shape P) \<and>
    B.kids_ok P (node_kids (budget_shape P))"
  by (rule B.band_shape_correct[where btr=budget_trial, OF P inv budget_trial_ok[OF P]])

subsection \<open>The searches of one constructor\<close>

text \<open>Count the allowance of every attempted center, including the cuts of the side that
  loses. The cores of one side are disjoint, so their pads sum to at most \<open>25/24\<close> of the side.\<close>

fun band_allowance where
  "band_allowance P cs U W =
    (if 4*G.vol U\<le>3*G.vol P \<or> 4*G.vol W\<le>3*G.vol P then 0
     else case cs of [] \<Rightarrow> 0 | s#ss \<Rightarrow>
       if s\<notin>U\<inter>W then band_allowance P ss U W
       else band_spent P U W s+(case budget_trial P U W s of Band_Heavy \<Rightarrow> 2*G.vol P
        | Band_Cut out A B Z \<Rightarrow> (if out then band_allowance P ss (U-A) W else band_allowance P ss U (W-A))))"

declare band_allowance.simps[simp del]

lemma band_allowance_bound:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" "W\<subseteq>P"
  shows "band_allowance P cs U W \<le> 13*Suc B.bG*(G.vol U+G.vol W)+8*G.vol P"
  using U
proof (induction cs arbitrary: U W)
  case Nil then show ?case by (subst band_allowance.simps) simp
next
  case (Cons s cs)
  define K where "K = 13*Suc B.bG"
  show ?case unfolding K_def[symmetric]
  proof (cases "4*G.vol U\<le>3*G.vol P \<or> 4*G.vol W\<le>3*G.vol P")
    case True then show "band_allowance P (s#cs) U W \<le> K*(G.vol U+G.vol W)+8*G.vol P"
      by (subst band_allowance.simps) simp
  next
    case cont: False
    show "band_allowance P (s#cs) U W \<le> K*(G.vol U+G.vol W)+8*G.vol P"
    proof (cases "s\<in>U\<inter>W")
      case False
      have "band_allowance P (s#cs) U W = band_allowance P cs U W"
        by (subst band_allowance.simps) (simp only: if_not_P[OF cont] list.case if_P[OF False])
      then show ?thesis using Cons.IH[OF Cons.prems] by (simp add: K_def)
    next
      case s: True
      note spent = band_measured[OF P Cons.prems s]
      show ?thesis
      proof (cases "budget_trial P U W s")
        case Band_Heavy
        have "band_allowance P (s#cs) U W = band_spent P U W s + 2*G.vol P"
          by (subst band_allowance.simps) (use cont s Band_Heavy in simp)
        then show ?thesis using spent(1) by simp
      next
        case cut: (Band_Cut out A B Z)
        note ok = budget_trial_ok[OF P]
        note a = B.trial_ok_cases(2)[OF ok Cons.prems s cut]
        let ?side = "if out then U else W"
        have sub: "A\<subseteq>?side" "?side\<subseteq>V" using a Cons.prems P by (auto split: if_splits)
        have gain: "24*G.vol B\<le>25*G.vol A" by (rule integer_light_pad[OF G.vol_le[OF P] G.L_pos]) (use a in blast)
        have g12: "12*G.vol B \<le> 13*G.vol A" using gain by linarith
        have "band_spent P U W s \<le> 12*(Suc B.bG*G.vol B)" by (rule spent(2)[OF cut])
        also have "\<dots> = Suc B.bG*(12*G.vol B)" by (simp only: mult.left_commute)
        also have "\<dots> \<le> Suc B.bG*(13*G.vol A)" by (rule mult_le_mono2[OF g12])
        also have "\<dots> = K*G.vol A" unfolding K_def by (simp only: mult.assoc mult.left_commute)
        finally have budget: "band_spent P U W s\<le>K*G.vol A" .
        have diff: "G.vol (?side-A)=G.vol ?side-G.vol A" by (rule G.vol_diff[OF sub])
        have le: "G.vol A\<le>G.vol ?side" by (rule G.vol_mono[OF sub])
        have lt: "U-A\<subseteq>P" "W-A\<subseteq>P" using Cons.prems by auto
        note lo = Cons.IH[OF lt(1) Cons.prems(2), folded K_def] and hi = Cons.IH[OF Cons.prems(1) lt(2), folded K_def]
        have balance: "G.vol(?side-A)+G.vol A=G.vol ?side" using diff le by arith
        have eq: "band_allowance P (s#cs) U W=band_spent P U W s+
          (if out then band_allowance P cs (U-A) W else band_allowance P cs U (W-A))"
          by (subst band_allowance.simps) (use cont s cut in simp)
        show ?thesis
        proof (cases out)
          case True
          have bal: "G.vol(U-A)+G.vol A=G.vol U" using balance by (simp only: True if_True)
          have "K*(G.vol U+G.vol W) = K*G.vol A + K*(G.vol(U-A)+G.vol W)" unfolding bal[symmetric] by (simp only: distrib_left add_ac)
          then show ?thesis using eq budget lo True by simp
        next
          case False
          have bal: "G.vol(W-A)+G.vol A=G.vol W" using balance by (simp only: False if_False)
          have "K*(G.vol U+G.vol W) = K*G.vol A + K*(G.vol U+G.vol(W-A))" unfolding bal[symmetric] by (simp only: distrib_left add_ac)
          then show ?thesis using eq budget hi False by simp
        qed
      qed
    qed
  qed
qed

corollary constructor_allowance:
  "P\<subseteq>V \<Longrightarrow> band_allowance P (sorted_list_of_set P) P P \<le> (26*Suc B.bG+8)*G.vol P"
  using band_allowance_bound[where cs="sorted_list_of_set P" and P=P and U=P and W=P] by (simp add: algebra_simps)

end

end
