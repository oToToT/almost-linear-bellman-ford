theory Split_Model
  imports Ball_Model Shell_Model
begin

text \<open>
  \<open>split\<close> of \<open>src/almost_linear.cpp\<close> (lines 286--341), step for step. The banned marks of one
  call are sets here; the implementation keeps them as epoch arrays. The search labels and
  \<open>seen\<close> marks are threaded through as in the C++, so that the program refines this function.
  The budget loop gets fuel \<open>bits T + 2\<close>, which the proof shows is never exhausted.
\<close>

datatype outcome = Accept nat "nat list" "nat list" | BothHeavy | Stuck

type_synonym marks = "int list \<times> nat list \<times> nat"

locale split_data =
  fixes N :: nat and st0 to0 eid0 st1 to1 eid1 :: "nat list" and cst :: "int list" and mass :: "nat list"
    and L S :: nat
begin

definition sst :: "nat \<Rightarrow> nat list" where "sst s = (if s = 0 then st0 else st1)"
definition sto :: "nat \<Rightarrow> nat list" where "sto s = (if s = 0 then to0 else to1)"
definition seid :: "nat \<Rightarrow> nat list" where "seid s = (if s = 0 then eid0 else eid1)"

text \<open>
  \<open>renew\<close> (line 188): a fresh epoch, clearing the marks only when the counter is exhausted. The
  counter stops below \<open>2^63\<close> so that it fits a signed 64-bit word.
\<close>

definition renew :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<times> nat" where
  "renew marks e = (if e = 2 ^ 63 - 1 then (replicate N 0, 1) else (marks, Suc e))"

definition ball :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> marks
                     \<Rightarrow> marks \<times> helem list \<times> int option" where
  "ball s ok cap budget c m = (case m of (lab, seen, be) \<Rightarrow> case renew seen be of (seen1, t) \<Rightarrow>
     case bsearch.brun (sst s) (sto s) (seid s) cst ok mass cap t
            (lab[c := 0], seen1[c := t], [(0, c)], [], budget, None) of
       Some (lab', seen', h', pts, bud', inc) \<Rightarrow> ((lab', seen', t), pts, inc)
     | None \<Rightarrow> ((lab, seen1, t), [], None))"

end

locale split_ctx = split_data +
  assumes csr0: "length st0 = Suc N" "sorted st0" "st0 ! N = length to0" "length eid0 = length to0"
      "\<And>e. e < length to0 \<Longrightarrow> to0 ! e < N \<and> eid0 ! e < length cst"
    and csr1: "length st1 = Suc N" "sorted st1" "st1 ! N = length to1" "length eid1 = length to1"
      "\<And>e. e < length to1 \<Longrightarrow> to1 ! e < N \<and> eid1 ! e < length cst"
    and mdeg: "\<And>v. v < N \<Longrightarrow> deg st0 v + deg st1 v < mass ! v"
    and mlen: "length mass = N"
    and S: "S = 384 * L" and L: "1 \<le> L" "L \<le> 64"
begin

lemma side_csr:
  "length (sst s) = Suc N" "sorted (sst s)" "sst s ! N = length (sto s)" "length (seid s) = length (sto s)"
  "e < length (sto s) \<Longrightarrow> sto s ! e < N \<and> seid s ! e < length cst"
  using csr0 csr1 by (auto simp: sst_def sto_def seid_def)

lemma side_deg: "v < N \<Longrightarrow> deg (sst s) v < mass ! v"
  using mdeg[of v] by (auto simp: sst_def)

definition marks_ok :: "marks \<Rightarrow> bool" where
  "marks_ok m \<longleftrightarrow> (case m of (lab, seen, be) \<Rightarrow> length lab = N \<and> length seen = N \<and> (\<forall>v<N. seen ! v \<le> be)
     \<and> be < 2 ^ 63)"

lemma renew_fresh:
  assumes "marks_ok (lab, seen, be)"
  shows "length (fst (renew seen be)) = N" "\<forall>v<N. fst (renew seen be) ! v < snd (renew seen be)"
    "snd (renew seen be) < 2 ^ 63"
  using assms by (auto simp: renew_def marks_ok_def less_Suc_eq_le)

text \<open>One ball search: the marks stay well formed and the result satisfies \<open>ball_post\<close>.\<close>

lemma ball_call:
  assumes m: "marks_ok m" and c: "c < N" and cap: "0 \<le> cap"
    and r: "ball s ok cap budget c m = (m', pts, inc)"
  shows "marks_ok m'" "bsearch.ball_post N (sst s) (sto s) (seid s) cst ok mass c cap budget pts inc"
proof -
  obtain lab seen be where m0: "m = (lab, seen, be)" by (cases m)
  obtain seen1 t where rn: "renew seen be = (seen1, t)" by (cases "renew seen be")
  have ml: "length lab = N" "length seen = N" "\<forall>v<N. seen ! v \<le> be" using m by (simp_all add: m0 marks_ok_def)
  have fr: "length seen1 = N" "\<forall>v<N. seen1 ! v < t" "t < 2 ^ 63"
    using renew_fresh[of lab seen be] m rn by (simp_all add: m0)
  interpret B: bsearch N "sst s" "sto s" "seid s" cst ok mass c cap t
    by unfold_locales (use side_csr c cap in auto)
  define s0 where "s0 = (lab[c := 0], seen1[c := t], [(0::int, c)], [] :: helem list, budget, None :: int option)"
  have I0: "B.binv budget s0"
    unfolding s0_def by (rule B.binit) (use ml fr in auto)
  obtain s' where s': "B.brun s0 = Some s'" "B.ball_post budget (fst (snd (snd (snd s')))) (snd (snd (snd (snd (snd s')))))"
    using B.brun_post[OF I0 side_deg] by blast
  have upd: "\<forall>v<N. seen1[c := t] ! v \<le> t"
  proof (intro allI impI)
    fix v assume "v < N" then show "seen1[c := t] ! v \<le> t" using fr by (cases "c = v") (auto intro: less_imp_le)
  qed
  have "B.marks_le s0" using ml fr upd by (simp add: B.marks_le_def s0_def)
  then have ms: "B.marks_le s'" by (rule B.brun_marks[OF s'(1)])
  obtain lab' seen' h' pts' bud' inc' where e: "s' = (lab', seen', h', pts', bud', inc')" by (cases s')
  have res: "m' = (lab', seen', t)" "pts = pts'" "inc = inc'"
    using r s'(1) rn unfolding ball_def m0 s0_def e by auto
  show "marks_ok m'" using ms fr(3) by (simp add: res B.marks_le_def marks_ok_def e)
  show "bsearch.ball_post N (sst s) (sto s) (seid s) cst ok mass c cap budget pts inc"
    using s'(2) by (simp add: res e)
qed

lemma ball_call_complete:
  assumes m: "marks_ok m" and c: "c < N" and cap: "0 \<le> cap"
    and Q: "finite Q" "c \<in> Q" "\<And>u. u < N \<Longrightarrow> ok u \<Longrightarrow> u \<in> Q" "sum (\<lambda>v. mass ! v) Q \<le> budget"
    and r: "ball s ok cap budget c m = (m', pts, inc)"
  shows "inc = None"
proof -
  obtain lab seen be where m0: "m = (lab, seen, be)" by (cases m)
  obtain seen1 t where rn: "renew seen be = (seen1, t)" by (cases "renew seen be")
  have ml: "length lab = N" "length seen = N" using m by (simp_all add: m0 marks_ok_def)
  have fr: "length seen1 = N" "\<forall>v<N. seen1 ! v < t" "t < 2 ^ 63"
    using renew_fresh[of lab seen be] m rn by (simp_all add: m0)
  interpret B: bsearch N "sst s" "sto s" "seid s" cst ok mass c cap t
    by unfold_locales (use side_csr c cap in auto)
  define s0 where "s0 = (lab[c := 0], seen1[c := t], [(0::int, c)], [] :: helem list, budget, None :: int option)"
  have I0: "B.binv budget s0"
    unfolding s0_def by (rule B.binit) (use ml fr in auto)
  obtain s' where s': "B.brun s0 = Some s'" "snd (snd (snd (snd (snd s')))) = None"
    using B.brun_complete[OF I0 side_deg Q] by blast
  obtain lab' seen' h' pts' bud' inc' where e: "s' = (lab', seen', h', pts', bud', inc')" by (cases s')
  show "inc = None" using r s' rn unfolding ball_def m0 s0_def e by auto
qed

end

locale split_ops = split_data +
  fixes vs :: "nat list" and d :: nat
begin

definition P :: "nat set" where "P = set vs"
definition vol :: "nat list \<Rightarrow> nat" where "vol xs = sum_list (map (\<lambda>v. mass ! v) xs)"
definition T :: nat where "T = vol vs"

definition sh_light :: "nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> marks \<Rightarrow> lresult \<times> helem list \<times> marks" where
  "sh_light s B budget c m = (case ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) budget c m of
     (m', pts, inc) \<Rightarrow> (shells.lsearch mass pts inc d S L T 0, pts, m'))"

fun try_center :: "nat \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> marks \<Rightarrow> outcome \<times> marks" where
  "try_center 0 h0 h1 b c B0 B1 m = (Stuck, m)"
| "try_center (Suc f) h0 h1 b c B0 B1 m =
    (case (if h0 then (Heavy, [], m) else sh_light 0 B0 b c m) of (r0, p0, m) \<Rightarrow>
     case r0 of Light cn pn \<Rightarrow> (Accept 0 (map snd (take cn p0)) (map snd (take pn p0)), m)
     | Fail \<Rightarrow> (Stuck, m)
     | _ \<Rightarrow> (case (if h1 then (Heavy, [], m) else sh_light 1 B1 b c m) of (r1, p1, m) \<Rightarrow>
        case r1 of Light cn pn \<Rightarrow> (Accept 1 (map snd (take cn p1)) (map snd (take pn p1)), m)
        | Fail \<Rightarrow> (Stuck, m)
        | _ \<Rightarrow> (if (h0 \<or> r0 = Heavy) \<and> (h1 \<or> r1 = Heavy) then (BothHeavy, m)
               else try_center f (h0 \<or> r0 = Heavy) (h1 \<or> r1 = Heavy) (min (2 * b) T) c B0 B1 m)))"

definition light_cover :: "nat \<Rightarrow> nat set \<Rightarrow> nat list list \<Rightarrow> (nat list \<times> bool) list" where
  "light_cover s B pads = (let cover = map (\<lambda>p. (p, False)) (pads @ [filter (\<lambda>v. v \<notin> B) vs])
     in if s = 1 then rev cover else cover)"

definition heavy_cover :: "nat \<Rightarrow> marks \<Rightarrow> (nat list \<times> bool) list option \<times> marks" where
  "heavy_cover c m = (case ball 0 (\<lambda>u. u \<in> P) (int (d div 32)) T c m of (m, pso, _) \<Rightarrow>
     case hshells.hsearch mass pso d (384 * L) T 1 of None \<Rightarrow> (None, m) | Some (oc, op) \<Rightarrow>
     case ball 1 (\<lambda>u. u \<in> P) (int (d div 32)) T c m of (m, psi, _) \<Rightarrow>
     case hshells.hsearch mass psi d (384 * L) T 1 of None \<Rightarrow> (None, m) | Some (ic, ip) \<Rightarrow>
       (let ocv = map snd (take oc pso); opv = map snd (take op pso);
            icv = map snd (take ic psi); ipv = map snd (take ip psi)
        in (Some [(filter (\<lambda>v. v \<notin> set icv) opv, False), (filter (\<lambda>v. v \<in> set ipv) opv, True),
                  (filter (\<lambda>v. v \<notin> set ocv) vs, False)], m)))"

type_synonym sides = "nat set \<times> nat set \<times> nat \<times> nat \<times> nat list list \<times> nat list list"

fun split_loop :: "nat list \<Rightarrow> sides \<Rightarrow> marks \<Rightarrow> (nat list \<times> bool) list option \<times> marks" where
  "split_loop [] q m = (None, m)"
| "split_loop (c # cs) (B0, B1, r0, r1, p0, p1) m =
    (if c \<in> B0 \<or> c \<in> B1 then split_loop cs (B0, B1, r0, r1, p0, p1) m else
     case try_center (bits T + 2) False False 1 c B0 B1 m of
       (Accept s core pad, m') \<Rightarrow>
         if s = 0 then
           (if (T + 3) div 4 \<le> r0 + vol core then (Some (light_cover 0 (B0 \<union> set core) (p0 @ [pad])), m')
            else split_loop cs (B0 \<union> set core, B1, r0 + vol core, r1, p0 @ [pad], p1) m')
         else
           (if (T + 3) div 4 \<le> r1 + vol core then (Some (light_cover 1 (B1 \<union> set core) (p1 @ [pad])), m')
            else split_loop cs (B0, B1 \<union> set core, r0, r1 + vol core, p0, p1 @ [pad]) m')
     | (BothHeavy, m') \<Rightarrow> heavy_cover c m'
     | (Stuck, m') \<Rightarrow> (None, m'))"

definition split :: "marks \<Rightarrow> (nat list \<times> bool) list option \<times> marks" where
  "split m = split_loop vs ({}, {}, 0, 0, [], []) m"

end

locale split_call = split_ctx + split_ops
begin

lemma vol_eq_sum: "distinct xs \<Longrightarrow> vol xs = sum (\<lambda>v. mass ! v) (set xs)"
  unfolding vol_def by (rule sum_list_distinct_conv_sum_set)

lemma upto_mem:
  "sorted (map fst ps) \<Longrightarrow> (k, x) \<in> set ps \<Longrightarrow> k \<le> r \<Longrightarrow> (k, x) \<in> set (upto r ps)"
proof (induction ps)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  obtain k' x' where p: "p = (k', x')" by (cases p)
  show ?case
  proof (cases "(k, x) = p")
    case True then show ?thesis using Cons.prems by (simp add: upto_def p)
  next
    case False
    then have mem: "(k, x) \<in> set ps" using Cons.prems(2) by simp
    have "k' \<le> k" using Cons.prems(1) mem p by auto
    then show ?thesis using Cons mem p by (simp add: upto_def)
  qed
qed

lemma mem_vol_pts: "(k, x) \<in> set ps \<Longrightarrow> mass ! x \<le> vol_pts mass ps"
  unfolding vol_pts_def by (rule member_le_sum_list) force

text \<open>The centre is the first point of its ball, so the radius-0 ball has positive mass.\<close>

lemma centre_point:
  assumes post: "bsearch.ball_post N (sst s) (sto s) (seid s) cst ok mass c cap b0 pts inc"
    and c: "c < N" and cap: "0 \<le> cap" and inc: "\<not> inc_le inc 0" and t: "True"
  shows "1 \<le> vol_pts mass (upto 0 pts)"
proof -
  interpret B: bsearch N "sst s" "sto s" "seid s" cst ok mass c cap 0
    by unfold_locales (use side_csr c cap in auto)
  have d0: "B.\<delta> c = enat 0"
  proof -
    have "B.\<delta> c \<le> enat (nat (weight []))" by (rule B.\<delta>_le) simp
    then show ?thesis by (simp add: weight_def zero_enat_def[symmetric])
  qed
  note pp = post[unfolded B.ball_post_def]
  have iK: "\<forall>K. inc = Some K \<longrightarrow> int 0 < K" using inc by (auto simp: inc_le_def)
  have compl: "\<forall>x<N. \<forall>d. B.\<delta> x = enat d \<longrightarrow> int d \<le> cap \<longrightarrow> (\<forall>K. inc = Some K \<longrightarrow> int d < K)
      \<longrightarrow> x \<in> snd ` set pts" using pp by (elim conjE) assumption
  have "c \<in> snd ` set pts" using compl[rule_format, OF c d0] cap iK by simp
  then obtain k where kc: "(k, c) \<in> set pts" by force
  have "0 \<le> k" "B.\<delta> c = enat (nat k)" using pp kc by auto
  then have k0: "k = 0" using d0 by simp
  have sorted: "sorted (map fst pts)" using pp by simp
  have "(0, c) \<in> set (upto 0 pts)" using upto_mem[OF sorted, of 0 c 0] kc k0 by simp
  then have "mass ! c \<le> vol_pts mass (upto 0 pts)" by (rule mem_vol_pts)
  moreover have "1 \<le> mass ! c" using side_deg[OF c, of s] by simp
  ultimately show ?thesis by simp
qed

lemma sh_light_props:
  assumes m: "marks_ok m" and c: "c < N" and Tl: "T \<le> 2 ^ L"
    and r: "sh_light s B b c m = (res, pts, m')"
  shows "marks_ok m'" "res \<noteq> Fail"
proof -
  obtain inc where bl: "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m = (m', pts, inc)"
    and res: "res = shells.lsearch mass pts inc d S L T 0"
    using r by (cases "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m") (simp add: sh_light_def)
  note bc = ball_call[OF m c _ bl]
  show "marks_ok m'" using bc by simp
  interpret Sh: shells mass pts inc d S L T .
  have c0: "1 \<le> Sh.sz 0" if "\<not> inc_le inc (Sh.rad 0)"
  proof -
    have "Sh.rad 0 = 0" by (simp add: Sh.rad_def fraction_eq)
    then show ?thesis using centre_point[OF bc(2) c _ _ TrueI] that by (simp add: Sh.sz_def)
  qed
  show "res \<noteq> Fail" using Sh.lsearch_not_fail[OF c0 Tl L S] res by simp
qed

lemma sh_light_full:
  assumes m: "marks_ok m" and c: "c < N" and cP: "c \<in> P" and dvs: "distinct vs" and PN: "P \<subseteq> {..<N}"
    and b: "T \<le> b" and r: "sh_light s B b c m = (res, pts, m')"
  shows "res \<noteq> Unfinished"
proof -
  obtain inc where bl: "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m = (m', pts, inc)"
    and res: "res = shells.lsearch mass pts inc d S L T 0"
    using r by (cases "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m") (simp add: sh_light_def)
  have "sum (\<lambda>v. mass ! v) P \<le> b" using b vol_eq_sum[OF dvs] by (simp add: T_def P_def)
  then have inc: "inc = None"
    using ball_call_complete[OF m c _ _ cP _ _ bl] by (simp add: P_def)
  interpret Sh: shells mass pts inc d S L T .
  have "Sh.lsearch j \<noteq> Unfinished" for j
  proof (induction j rule: Sh.lsearch.induct)
    case (1 j) then show ?case using inc by (subst Sh.lsearch.simps) (auto simp: inc_le_def)
  qed
  then show ?thesis using res by simp
qed

lemma side_step:
  assumes m: "marks_ok m" and c: "c < N" "c \<in> P" and dvs: "distinct vs" and PN: "P \<subseteq> {..<N}"
    and Tl: "T \<le> 2 ^ L"
    and e: "(if hs then (Heavy, [], m) else sh_light s B b c m) = (r, p, m1)"
  shows "marks_ok m1" "r \<noteq> Fail" "hs \<Longrightarrow> r = Heavy" "T \<le> b \<Longrightarrow> r \<noteq> Unfinished"
proof -
  show "marks_ok m1" using e sh_light_props(1)[OF m c(1) Tl] m by (cases hs) auto
  show "r \<noteq> Fail" using e sh_light_props(2)[OF m c(1) Tl] by (cases hs) auto
  show "hs \<Longrightarrow> r = Heavy" using e by simp
  show "T \<le> b \<Longrightarrow> r \<noteq> Unfinished" using e sh_light_full[OF m c(1) c(2) dvs PN] by (cases hs) auto
qed

lemma try_iter:
  assumes m: "marks_ok m" and c: "c < N" "c \<in> P" and dvs: "distinct vs" and PN: "P \<subseteq> {..<N}"
    and Tl: "T \<le> 2 ^ L" and bT: "b \<le> T"
  shows "(fst (try_center (Suc f) h0 h1 b c B0 B1 m) \<noteq> Stuck \<and> marks_ok (snd (try_center (Suc f) h0 h1 b c B0 B1 m)))
    \<or> (b < T \<and> (\<exists>h0' h1' m'. marks_ok m'
          \<and> try_center (Suc f) h0 h1 b c B0 B1 m = try_center f h0' h1' (min (2 * b) T) c B0 B1 m'))"
proof -
  obtain r0 p0 m1 where e0: "(if h0 then (Heavy, [], m) else sh_light 0 B0 b c m) = (r0, p0, m1)"
    by (cases "if h0 then (Heavy, [], m) else sh_light 0 B0 b c m")
  note s0 = side_step[OF m c dvs PN Tl e0]
  show ?thesis
  proof (cases "\<exists>cn pn. r0 = Light cn pn")
    case True
    then obtain cn pn where r0: "r0 = Light cn pn" by blast
    show ?thesis using e0 r0 s0(1) by simp
  next
    case nl0: False
    obtain r1 p1 m2 where e1: "(if h1 then (Heavy, [], m1) else sh_light 1 B1 b c m1) = (r1, p1, m2)"
      by (cases "if h1 then (Heavy, [], m1) else sh_light 1 B1 b c m1")
    note s1 = side_step[OF s0(1) c dvs PN Tl e1]
    have X: "try_center (Suc f) h0 h1 b c B0 B1 m
        = (case r1 of Light cn pn \<Rightarrow> (Accept 1 (map snd (take cn p1)) (map snd (take pn p1)), m2)
           | Fail \<Rightarrow> (Stuck, m2)
           | _ \<Rightarrow> (if (h0 \<or> r0 = Heavy) \<and> (h1 \<or> r1 = Heavy) then (BothHeavy, m2)
                  else try_center f (h0 \<or> r0 = Heavy) (h1 \<or> r1 = Heavy) (min (2 * b) T) c B0 B1 m2))"
    proof (cases r0)
      case Heavy then show ?thesis using e0 e1 unfolding Heavy by simp
    next
      case Unfinished
      then have h0F: "h0 = False" using s0(3) by auto
      show ?thesis using e0 e1 unfolding Unfinished h0F by simp
    qed (use nl0 s0(2) in auto)
    show ?thesis
    proof (cases "\<exists>cn pn. r1 = Light cn pn")
      case True
      then obtain cn pn where "r1 = Light cn pn" by blast
      then show ?thesis unfolding X using s1(1) by simp
    next
      case nl1: False
      show ?thesis
      proof (cases "(h0 \<or> r0 = Heavy) \<and> (h1 \<or> r1 = Heavy)")
        case True
        then show ?thesis unfolding X using s1(1,2) nl1 by (cases r1) simp_all
      next
        case False
        have "b < T"
        proof (rule ccontr)
          assume "\<not> b < T"
          then have "T \<le> b" by simp
          then have "r0 \<noteq> Unfinished" "r1 \<noteq> Unfinished" using s0(4) s1(4) by auto
          then have "r0 = Heavy" "r1 = Heavy" using nl0 nl1 s0(2) s1(2) by (cases r0; cases r1; auto)+
          then show False using False by simp
        qed
        moreover have "try_center (Suc f) h0 h1 b c B0 B1 m
            = try_center f (h0 \<or> r0 = Heavy) (h1 \<or> r1 = Heavy) (min (2 * b) T) c B0 B1 m2"
          unfolding X using False nl1 s1(2,3) by (cases r1) auto
        ultimately show ?thesis using s1(1) by blast
      qed
    qed
  qed
qed

theorem try_center_ok:
  assumes c: "c < N" "c \<in> P" and dvs: "distinct vs" and PN: "P \<subseteq> {..<N}" and Tl: "T \<le> 2 ^ L"
  shows "1 \<le> b \<Longrightarrow> b \<le> T \<Longrightarrow> T \<le> b * 2 ^ f \<Longrightarrow> marks_ok m
    \<Longrightarrow> fst (try_center (Suc f) h0 h1 b c B0 B1 m) \<noteq> Stuck \<and> marks_ok (snd (try_center (Suc f) h0 h1 b c B0 B1 m))"
proof (induction f arbitrary: h0 h1 b m)
  case 0
  then have "\<not> b < T" by simp
  then show ?case using try_iter[OF 0(4) c dvs PN Tl 0(2), of 0 h0 h1 B0 B1] by blast
next
  case (Suc f)
  note it = try_iter[OF Suc.prems(4) c dvs PN Tl Suc.prems(2), of "Suc f" h0 h1 B0 B1]
  show ?case
  proof (cases "fst (try_center (Suc (Suc f)) h0 h1 b c B0 B1 m) \<noteq> Stuck
      \<and> marks_ok (snd (try_center (Suc (Suc f)) h0 h1 b c B0 B1 m))")
    case True then show ?thesis by blast
  next
    case False
    then obtain h0' h1' m' where r: "b < T" "marks_ok m'"
      "try_center (Suc (Suc f)) h0 h1 b c B0 B1 m = try_center (Suc f) h0' h1' (min (2 * b) T) c B0 B1 m'"
      using it by blast
    have b': "1 \<le> min (2 * b) T" "min (2 * b) T \<le> T" using Suc.prems(1) r(1) by auto
    have "T \<le> min (2 * b) T * 2 ^ f"
    proof (cases "T \<le> 2 * b")
      case True then show ?thesis by (simp add: min_absorb2)
    next
      case False then show ?thesis using Suc.prems(3) by (simp add: min_absorb1 mult.assoc)
    qed
    then show ?thesis using Suc.IH[OF b' _ r(2)] r(3) by simp
  qed
qed

lemma ball_points_ok:
  assumes post: "bsearch.ball_post N (sst s) (sto s) (seid s) cst ok mass c cap b0 pts inc"
    and c: "c < N" and cap: "0 \<le> cap" and kx: "(k, x) \<in> set pts"
  shows "x = c \<or> ok x" "x < N"
proof -
  interpret B: bsearch N "sst s" "sto s" "seid s" cst ok mass c cap 0
    by unfold_locales (use side_csr c cap in auto)
  have e: "B.\<delta> x = enat (nat k)" "x < N" using post[unfolded B.ball_post_def] kx by auto
  then obtain p where p: "walk B.A c p x" using B.\<delta>_attained by blast
  show "x = c \<or> ok x"
  proof (cases p)
    case Nil then show ?thesis using p by simp
  next
    case (Cons _ _) then show ?thesis using B.A_walk_ok[OF p] by simp
  qed
  show "x < N" by (rule e(2))
qed

lemma take_upto: "take (length (upto r ps)) ps = upto r ps"
  unfolding upto_def by (rule takeWhile_eq_take[symmetric])

text \<open>An accepted light core contains the centre and avoids the banned vertices.\<close>

lemma sh_light_light:
  assumes m: "marks_ok m" and c: "c < N" "c \<in> P" "c \<notin> B" and PN: "P \<subseteq> {..<N}"
    and r: "sh_light s B b c m = (Light cn pn, pts, m')"
  shows "c \<in> set (map snd (take cn pts))" "set (map snd (take pn pts)) \<subseteq> P - B"
    "distinct (map snd (take cn pts))" "set (map snd (take cn pts)) \<subseteq> set (map snd (take pn pts))"
proof -
  obtain inc where bl: "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m = (m', pts, inc)"
    and res: "Light cn pn = shells.lsearch mass pts inc d S L T 0"
    using r by (cases "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m") (simp add: sh_light_def)
  have cap0: "0 \<le> int (d div 64)" by simp
  note bc = ball_call[OF m c(1) cap0 bl]
  interpret B: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>u. u \<in> P \<and> u \<notin> B" mass c "int (d div 64)" 0
    by unfold_locales (use side_csr c in auto)
  note pp = bc(2)[unfolded B.ball_post_def]
  interpret Sh: shells mass pts inc d S L T .
  obtain j where j: "j \<le> S" "Sh.light_at j" "\<not> inc_le inc (Sh.rad j)" "cn = Sh.cnt (j - 1)" "pn = Sh.cnt j"
    using Sh.lsearch_light[OF res[symmetric]] by auto
  have r0: "0 \<le> Sh.rad (j - 1)" by (simp add: Sh.rad_def)
  have "\<not> inc_le inc 0"
  proof
    assume "inc_le inc 0"
    then have "inc_le inc (Sh.rad j)" using Sh.rad_mono[of 0 j] by (auto simp: inc_le_def Sh.rad_def fraction_eq)
    then show False using j(3) by simp
  qed
  have sorted: "sorted (map fst pts)" "distinct (map snd pts)" using pp by simp_all
  have d0: "B.\<delta> c = enat 0"
  proof -
    have "B.\<delta> c \<le> enat (nat (weight []))" by (rule B.\<delta>_le) simp
    then show ?thesis by (simp add: weight_def zero_enat_def[symmetric])
  qed
  have compl: "\<forall>x<N. \<forall>d'. B.\<delta> x = enat d' \<longrightarrow> int d' \<le> int (d div 64) \<longrightarrow> (\<forall>K. inc = Some K \<longrightarrow> int d' < K)
      \<longrightarrow> x \<in> snd ` set pts" using pp by (elim conjE) assumption
  have "\<forall>K. inc = Some K \<longrightarrow> int 0 < K" using \<open>\<not> inc_le inc 0\<close> by (auto simp: inc_le_def)
  then have "c \<in> snd ` set pts" using compl[rule_format, OF c(1) d0] by simp
  then obtain k where kc: "(k, c) \<in> set pts" by force
  have "0 \<le> k" "B.\<delta> c = enat (nat k)" using pp kc by auto
  then have k0: "k = 0" using d0 by simp
  have "(0, c) \<in> set (upto (Sh.rad (j - 1)) pts)" using upto_mem[OF sorted(1) kc] k0 r0 by simp
  then show "c \<in> set (map snd (take cn pts))" using j(4) take_upto by (force simp: Sh.cnt_def)
  show "set (map snd (take pn pts)) \<subseteq> P - B"
  proof
    fix x assume "x \<in> set (map snd (take pn pts))"
    then obtain k' where "(k', x) \<in> set pts" by (auto dest: in_set_takeD)
    then show "x \<in> P - B" using ball_points_ok[OF bc(2) c(1) _] c by auto
  qed
  show "distinct (map snd (take cn pts))" using sorted(2) by (simp add: take_map[symmetric])
  have "cn \<le> pn"
  proof -
    obtain zs where "upto (Sh.rad j) pts = upto (Sh.rad (j - 1)) pts @ zs"
      using upto_mono[OF Sh.rad_mono[of "j - 1" j]] by auto
    then show ?thesis using j(4,5) by (simp add: Sh.cnt_def)
  qed
  then show "set (map snd (take cn pts)) \<subseteq> set (map snd (take pn pts))"
    by (simp add: take_map[symmetric] set_take_subset_set_take)
qed

lemma try_accept:
  assumes c: "c < N" "c \<in> P" and dvs: "distinct vs" and PN: "P \<subseteq> {..<N}" and Tl: "T \<le> 2 ^ L"
  shows "marks_ok m \<Longrightarrow> try_center f h0 h1 b c B0 B1 m = (Accept s core pad, m')
    \<Longrightarrow> \<exists>b' cn pn pts m0. marks_ok m0 \<and> (s = 0 \<or> s = 1)
          \<and> sh_light s (if s = 0 then B0 else B1) b' c m0 = (Light cn pn, pts, m')
          \<and> core = map snd (take cn pts) \<and> pad = map snd (take pn pts)"
proof (induction f arbitrary: h0 h1 b m)
  case 0 then show ?case by simp
next
  case (Suc f)
  note m = Suc.prems(1)
  obtain r0 p0 m1 where e0: "(if h0 then (Heavy, [], m) else sh_light 0 B0 b c m) = (r0, p0, m1)"
    by (cases "if h0 then (Heavy, [], m) else sh_light 0 B0 b c m")
  note s0 = side_step[OF m c dvs PN Tl e0]
  show ?case
  proof (cases "\<exists>cn pn. r0 = Light cn pn")
    case True
    then obtain cn pn where r0: "r0 = Light cn pn" by blast
    have h0: "\<not> h0" using s0(3) r0 by auto
    have "s = 0" "core = map snd (take cn p0)" "pad = map snd (take pn p0)" "m' = m1"
      using Suc.prems(2) e0 r0 by simp_all
    then show ?thesis using e0 h0 r0 m by (intro exI[of _ b] exI[of _ cn] exI[of _ pn] exI[of _ p0] exI[of _ m]) simp
  next
    case nl0: False
    obtain r1 p1 m2 where e1: "(if h1 then (Heavy, [], m1) else sh_light 1 B1 b c m1) = (r1, p1, m2)"
      by (cases "if h1 then (Heavy, [], m1) else sh_light 1 B1 b c m1")
    note s1 = side_step[OF s0(1) c dvs PN Tl e1]
    have X: "try_center (Suc f) h0 h1 b c B0 B1 m
        = (case r1 of Light cn pn \<Rightarrow> (Accept 1 (map snd (take cn p1)) (map snd (take pn p1)), m2)
           | Fail \<Rightarrow> (Stuck, m2)
           | _ \<Rightarrow> (if (h0 \<or> r0 = Heavy) \<and> (h1 \<or> r1 = Heavy) then (BothHeavy, m2)
                  else try_center f (h0 \<or> r0 = Heavy) (h1 \<or> r1 = Heavy) (min (2 * b) T) c B0 B1 m2))"
    proof (cases r0)
      case Heavy then show ?thesis using e0 e1 unfolding Heavy by simp
    next
      case Unfinished
      then have h0F: "h0 = False" using s0(3) by auto
      show ?thesis using e0 e1 unfolding Unfinished h0F by simp
    qed (use nl0 s0(2) in auto)
    show ?thesis
    proof (cases "\<exists>cn pn. r1 = Light cn pn")
      case True
      then obtain cn pn where r1: "r1 = Light cn pn" by blast
      have h1: "\<not> h1" using s1(3) r1 by auto
      have "s = 1" "core = map snd (take cn p1)" "pad = map snd (take pn p1)" "m' = m2"
        using Suc.prems(2) unfolding X r1 by simp_all
      then show ?thesis using e1 h1 r1 s0(1)
        by (intro exI[of _ b] exI[of _ cn] exI[of _ pn] exI[of _ p1] exI[of _ m1]) simp
    next
      case nl1: False
      have rec: "try_center f (h0 \<or> r0 = Heavy) (h1 \<or> r1 = Heavy) (min (2 * b) T) c B0 B1 m2 = (Accept s core pad, m')"
        using Suc.prems(2) unfolding X using nl1 s1(2) by (cases r1) (auto split: if_splits)
      show ?thesis by (rule Suc.IH[OF s1(1) rec])
    qed
  qed
qed

text \<open>The loop over centres never runs out: each tried centre is banned on some side, and a
  side whose banned mass reaches a quarter returns. Running out would ban all of \<open>T\<close> while
  each side holds less than a quarter.\<close>

lemma heavy_search_found:
  assumes m: "marks_ok m" and c: "c < N" and r: "ball s (\<lambda>u. u \<in> P) (int (d div 32)) T c m = (m', pts, inc)"
  shows "marks_ok m'" "hshells.hsearch mass pts d (384 * L) T 1 \<noteq> None"
proof -
  have cap0: "0 \<le> int (d div 32)" by simp
  note bc = ball_call[OF m c cap0 r]
  show "marks_ok m'" by (rule bc(1))
  interpret B: bsearch N "sst s" "sto s" "seid s" cst "\<lambda>u. u \<in> P" mass c "int (d div 32)" 0
    by unfold_locales (use side_csr c in auto)
  have "vol_pts mass pts \<le> T" using bc(2)[unfolded B.ball_post_def] by (simp add: vol_pts_def)
  then show "hshells.hsearch mass pts d (384 * L) T 1 \<noteq> None"
    using hshells.hsearch_found[of "384 * L" mass pts T d] L by simp
qed

lemma heavy_cover_some:
  assumes m: "marks_ok m" and c: "c < N"
  shows "fst (heavy_cover c m) \<noteq> None \<and> marks_ok (snd (heavy_cover c m))"
proof -
  obtain m1 pso inco where b0: "ball 0 (\<lambda>u. u \<in> P) (int (d div 32)) T c m = (m1, pso, inco)"
    by (cases "ball 0 (\<lambda>u. u \<in> P) (int (d div 32)) T c m")
  note h0 = heavy_search_found[OF m c b0]
  obtain oc op where o: "hshells.hsearch mass pso d (384 * L) T 1 = Some (oc, op)" using h0(2) by auto
  obtain m2 psi inci where b1: "ball 1 (\<lambda>u. u \<in> P) (int (d div 32)) T c m1 = (m2, psi, inci)"
    by (cases "ball 1 (\<lambda>u. u \<in> P) (int (d div 32)) T c m1")
  note h1 = heavy_search_found[OF h0(1) c b1]
  obtain ic ip where i: "hshells.hsearch mass psi d (384 * L) T 1 = Some (ic, ip)" using h1(2) by auto
  show ?thesis using b0 o b1 i h1(1) by (simp add: heavy_cover_def Let_def)
qed

lemma split_loop_some:
  assumes dvs: "distinct vs" and PN: "P \<subseteq> {..<N}" and Tl: "T \<le> 2 ^ L" and T1: "1 \<le> T"
  shows "marks_ok m \<Longrightarrow> set cs \<subseteq> P \<Longrightarrow> P - set cs \<subseteq> B0 \<union> B1 \<Longrightarrow> B0 \<subseteq> P \<Longrightarrow> B1 \<subseteq> P
    \<Longrightarrow> r0 = sum (\<lambda>v. mass ! v) B0 \<Longrightarrow> r1 = sum (\<lambda>v. mass ! v) B1
    \<Longrightarrow> r0 < (T + 3) div 4 \<Longrightarrow> r1 < (T + 3) div 4
    \<Longrightarrow> fst (split_loop cs (B0, B1, r0, r1, p0, p1) m) \<noteq> None"
proof (induction cs arbitrary: B0 B1 r0 r1 p0 p1 m)
  case Nil
  have fin: "finite B0" "finite B1" using Nil.prems(4,5) finite_subset[of _ P] by (auto simp: P_def)
  have "T = sum (\<lambda>v. mass ! v) P" using vol_eq_sum[OF dvs] by (simp add: T_def P_def)
  also have "\<dots> \<le> sum (\<lambda>v. mass ! v) (B0 \<union> B1)"
    using Nil.prems(3) fin by (intro sum_mono2) auto
  also have "\<dots> \<le> r0 + r1" using Nil.prems(6,7) by (simp add: sum_Un_nat fin)
  finally have "T \<le> r0 + r1" .
  then show ?case using Nil.prems(8,9) by linarith
next
  case (Cons c cs)
  have cP: "c \<in> P" "c < N" using Cons.prems(2) PN by auto
  show ?case
  proof (cases "c \<in> B0 \<or> c \<in> B1")
    case True
    then show ?thesis using Cons.IH[of m B0 B1 r0 r1 p0 p1] Cons.prems by auto
  next
    case nb: False
    have fuel: "T \<le> 1 * 2 ^ (bits T + 1)" using less_two_power_bits[of T] by simp
    note tc = try_center_ok[OF cP(2,1) dvs PN Tl _ _ fuel Cons.prems(1), of False False B0 B1]
    obtain res m' where e: "try_center (bits T + 2) False False 1 c B0 B1 m = (res, m')"
      by (cases "try_center (bits T + 2) False False 1 c B0 B1 m")
    have ns: "res \<noteq> Stuck" "marks_ok m'" using tc e T1 by (simp_all add: numeral_2_eq_2)
    show ?thesis
    proof (cases res)
      case (Accept s core pad)
      obtain b' cn pn pts m0 where a: "marks_ok m0" "s = 0 \<or> s = 1"
        "sh_light s (if s = 0 then B0 else B1) b' c m0 = (Light cn pn, pts, m')"
        "core = map snd (take cn pts)" "pad = map snd (take pn pts)"
        using try_accept[OF cP(2,1) dvs PN Tl Cons.prems(1)] e Accept by blast
      have cB: "c \<notin> (if s = 0 then B0 else B1)" using nb by auto
      note ll = sh_light_light[OF a(1) cP(2,1) cB PN a(3)]
      have core: "c \<in> set core" "set core \<subseteq> P - (if s = 0 then B0 else B1)" "distinct core"
        using ll a(4) by auto
      have vc: "vol core = sum (\<lambda>v. mass ! v) (set core)" by (rule vol_eq_sum[OF core(3)])
      have fin: "finite B0" "finite B1" using Cons.prems(4,5) finite_subset[of _ P] by (auto simp: P_def)
      show ?thesis
      proof (cases "s = 0")
        case s0: True
        have disj: "B0 \<inter> set core = {}" using core(2) s0 by auto
        have "sum (\<lambda>v. mass ! v) (B0 \<union> set core) = sum (\<lambda>v. mass ! v) B0 + sum (\<lambda>v. mass ! v) (set core)"
          by (rule sum.union_disjoint) (use fin disj in auto)
        then have r0': "r0 + vol core = sum (\<lambda>v. mass ! v) (B0 \<union> set core)"
          using Cons.prems(6) vc by simp
        show ?thesis
        proof (cases "(T + 3) div 4 \<le> r0 + vol core")
          case True then show ?thesis using e Accept s0 nb by simp
        next
          case False
          have cs: "set cs \<subseteq> P" using Cons.prems(2) by simp
          have cov: "P - set cs \<subseteq> (B0 \<union> set core) \<union> B1" using Cons.prems(3) core(1) by auto
          have sub: "B0 \<union> set core \<subseteq> P" using Cons.prems(4) core(2) s0 by auto
          have "fst (split_loop cs (B0 \<union> set core, B1, r0 + vol core, r1, p0 @ [pad], p1) m') \<noteq> None"
            using False by (intro Cons.IH[OF ns(2) cs cov sub Cons.prems(5) r0' Cons.prems(7) _ Cons.prems(9)]) simp
          then show ?thesis using e Accept s0 nb False by simp
        qed
      next
        case s1: False
        then have s1': "s = 1" using a(2) by simp
        have disj: "B1 \<inter> set core = {}" using core(2) s1 by auto
        have "sum (\<lambda>v. mass ! v) (B1 \<union> set core) = sum (\<lambda>v. mass ! v) B1 + sum (\<lambda>v. mass ! v) (set core)"
          by (rule sum.union_disjoint) (use fin disj in auto)
        then have r1': "r1 + vol core = sum (\<lambda>v. mass ! v) (B1 \<union> set core)"
          using Cons.prems(7) vc by simp
        show ?thesis
        proof (cases "(T + 3) div 4 \<le> r1 + vol core")
          case True then show ?thesis using e Accept s1' nb by simp
        next
          case False
          have cs: "set cs \<subseteq> P" using Cons.prems(2) by simp
          have cov: "P - set cs \<subseteq> B0 \<union> (B1 \<union> set core)" using Cons.prems(3) core(1) by auto
          have sub: "B1 \<union> set core \<subseteq> P" using Cons.prems(5) core(2) s1 by auto
          have "fst (split_loop cs (B0, B1 \<union> set core, r0, r1 + vol core, p0, p1 @ [pad]) m') \<noteq> None"
            using False by (intro Cons.IH[OF ns(2) cs cov Cons.prems(4) sub Cons.prems(6) r1' Cons.prems(8)]) simp
          then show ?thesis using e Accept s1' nb False by simp
        qed
      qed
    next
      case BothHeavy
      have "fst (heavy_cover c m') \<noteq> None" using heavy_cover_some[OF ns(2) cP(2)] by simp
      then show ?thesis using e BothHeavy nb by simp
    next
      case Stuck then show ?thesis using ns by simp
    qed
  qed
qed

theorem split_some:
  assumes "marks_ok m" "distinct vs" "P \<subseteq> {..<N}" "T \<le> 2 ^ L" "1 \<le> T"
  shows "fst (split m) \<noteq> None"
proof -
  have "(1 + 3) div 4 \<le> (T + 3) div 4" using assms(5) by (intro div_le_mono) simp
  then have "(T + 3) div 4 > 0" by simp
  then show ?thesis unfolding split_def
    using split_loop_some[OF assms(2-5) assms(1), of vs "{}" "{}" 0 0] by (simp add: P_def)
qed

end

end
