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

locale split_ctx =
  fixes N :: nat and st0 to0 eid0 st1 to1 eid1 :: "nat list" and cst :: "int list" and mass :: "nat list"
    and L S :: nat
  assumes csr0: "length st0 = Suc N" "sorted st0" "st0 ! N = length to0" "length eid0 = length to0"
      "\<And>e. e < length to0 \<Longrightarrow> to0 ! e < N \<and> eid0 ! e < length cst"
    and csr1: "length st1 = Suc N" "sorted st1" "st1 ! N = length to1" "length eid1 = length to1"
      "\<And>e. e < length to1 \<Longrightarrow> to1 ! e < N \<and> eid1 ! e < length cst"
    and mdeg: "\<And>v. v < N \<Longrightarrow> deg st0 v + deg st1 v < mass ! v"
    and mlen: "length mass = N"
    and S: "S = 384 * L * max 1 (bits (L - 1))" and L: "1 \<le> L" "L \<le> 64"
begin

definition sst :: "nat \<Rightarrow> nat list" where "sst s = (if s = 0 then st0 else st1)"
definition sto :: "nat \<Rightarrow> nat list" where "sto s = (if s = 0 then to0 else to1)"
definition seid :: "nat \<Rightarrow> nat list" where "seid s = (if s = 0 then eid0 else eid1)"

lemma side_csr:
  "length (sst s) = Suc N" "sorted (sst s)" "sst s ! N = length (sto s)" "length (seid s) = length (sto s)"
  "e < length (sto s) \<Longrightarrow> sto s ! e < N \<and> seid s ! e < length cst"
  using csr0 csr1 by (auto simp: sst_def sto_def seid_def)

lemma side_deg: "v < N \<Longrightarrow> deg (sst s) v < mass ! v"
  using mdeg[of v] by (auto simp: sst_def)

text \<open>\<open>renew\<close> (line 188): a fresh epoch, clearing the marks only when the counter is exhausted.\<close>

definition renew :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<times> nat" where
  "renew marks e = (if e = 2 ^ 64 - 1 then (replicate N 0, 1) else (marks, Suc e))"

definition ball :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> marks
                     \<Rightarrow> marks \<times> helem list \<times> int option" where
  "ball s ok cap budget c m = (case m of (lab, seen, be) \<Rightarrow> case renew seen be of (seen1, t) \<Rightarrow>
     case bsearch.brun (sst s) (sto s) (seid s) cst ok mass cap t
            (lab[c := 0], seen1[c := t], [(0, c)], [], budget, None) of
       Some (lab', seen', h', pts, bud', inc) \<Rightarrow> ((lab', seen', t), pts, inc)
     | None \<Rightarrow> ((lab, seen1, t), [], None))"

definition marks_ok :: "marks \<Rightarrow> bool" where
  "marks_ok m \<longleftrightarrow> (case m of (lab, seen, be) \<Rightarrow> length lab = N \<and> length seen = N \<and> (\<forall>v<N. seen ! v \<le> be))"

lemma renew_fresh:
  assumes "marks_ok (lab, seen, be)"
  shows "length (fst (renew seen be)) = N" "\<forall>v<N. fst (renew seen be) ! v < snd (renew seen be)"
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
  have fr: "length seen1 = N" "\<forall>v<N. seen1 ! v < t"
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
  show "marks_ok m'" using ms by (simp add: res B.marks_le_def marks_ok_def e)
  show "bsearch.ball_post N (sst s) (sto s) (seid s) cst ok mass c cap budget pts inc"
    using s'(2) by (simp add: res e)
qed

end

locale split_call = split_ctx +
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

end
