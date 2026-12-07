theory Potential_Model
  imports Split_Valid Merge_Valid
begin

text \<open>
  \<open>potential\<close> of \<open>src/almost_linear.cpp\<close> (lines 432--470). A call on the piece \<open>vs\<close> runs up
  to \<open>np\<close> Gauss--Seidel passes from zero labels, splits the piece, recurses on the non-empty
  pieces and merges their labels. Region membership is the set \<open>set vs\<close> here; the index array
  is threaded, since the children overwrite it and \<open>merge\<close> sets it again. Besides the result
  and the state, a call returns its tree of calls, which \<open>Recursion_Cost\<close> prices.
\<close>

subsection \<open>Two more facts about \<open>split\<close>\<close>

context split_call
begin

lemma ball_distinct:
  assumes "marks_ok m" "c < N" "0 \<le> cap" "ball s ok cap b c m = (m', pts, inc)"
  shows "distinct (map snd pts)"
proof -
  interpret B: bsearch N "sst s" "sto s" "seid s" cst ok mass c cap 0
    by unfold_locales (use side_csr assms(2,3) in auto)
  show ?thesis using ball_call(2)[OF assms] unfolding B.ball_post_def by simp
qed

lemma sh_light_distinct:
  assumes "marks_ok m" "c < N" "sh_light s B b c m = (res, pts, m')"
  shows "distinct (map snd pts)"
proof -
  obtain inc where "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m = (m', pts, inc)"
    using assms(3) by (cases "ball s (\<lambda>u. u \<in> P \<and> u \<notin> B) (int (d div 64)) b c m") (simp add: sh_light_def)
  then show ?thesis by (rule ball_distinct[OF assms(1,2), rotated]) simp
qed

lemma heavy_cover_distinct:
  assumes m: "marks_ok m" and c: "c < N" and r: "fst (heavy_cover c m) = Some cover" and dvs: "distinct vs"
  shows "\<forall>x \<in> set cover. distinct (fst x)"
proof -
  obtain m1 pso inco where b0: "ball 0 (\<lambda>u. u \<in> P) (int (d div 32)) T c m = (m1, pso, inco)"
    by (cases "ball 0 (\<lambda>u. u \<in> P) (int (d div 32)) T c m")
  have m1: "marks_ok m1" using ball_call(1)[OF m c _ b0] by simp
  have d0: "distinct (map snd pso)" using ball_distinct[OF m c _ b0] by simp
  obtain oc op where o: "hshells.hsearch mass pso d (384 * L) T 1 = Some (oc, op)"
    using r b0 by (cases "hshells.hsearch mass pso d (384 * L) T 1") (auto simp: heavy_cover_def)
  obtain m2 psi inci where b1: "ball 1 (\<lambda>u. u \<in> P) (int (d div 32)) T c m1 = (m2, psi, inci)"
    by (cases "ball 1 (\<lambda>u. u \<in> P) (int (d div 32)) T c m1")
  obtain ic ip where i: "hshells.hsearch mass psi d (384 * L) T 1 = Some (ic, ip)"
    using r b0 o b1 by (cases "hshells.hsearch mass psi d (384 * L) T 1") (auto simp: heavy_cover_def)
  have "distinct (map snd (take op pso))" using d0 by (simp add: take_map[symmetric] distinct_take)
  then show ?thesis using r b0 o b1 i dvs by (auto simp: heavy_cover_def Let_def)
qed

lemma split_loop_inv:
  assumes dvs: "distinct vs" and PN: "P \<subseteq> {..<N}" and Tl: "T \<le> 2 ^ L" and T1: "1 \<le> T"
  shows "marks_ok m \<Longrightarrow> set cs \<subseteq> P \<Longrightarrow> (\<forall>p \<in> set p0 \<union> set p1. distinct p) \<Longrightarrow>
    marks_ok (snd (split_loop cs (B0, B1, r0, r1, p0, p1) m)) \<and>
    (\<forall>cover. fst (split_loop cs (B0, B1, r0, r1, p0, p1) m) = Some cover \<longrightarrow> (\<forall>x \<in> set cover. distinct (fst x)))"
proof (induction cs arbitrary: B0 B1 r0 r1 p0 p1 m)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  have cP: "c \<in> P" "c < N" using Cons.prems(2) PN by auto
  have cs: "set cs \<subseteq> P" using Cons.prems(2) by simp
  show ?case
  proof (cases "c \<in> B0 \<or> c \<in> B1")
    case True then show ?thesis using Cons.IH[OF Cons.prems(1) cs Cons.prems(3)] by auto
  next
    case nb: False
    have fuel: "T \<le> 1 * 2 ^ (bits T + 1)" using less_two_power_bits[of T] by simp
    note tc = try_center_ok[OF cP(2,1) dvs PN Tl _ _ fuel Cons.prems(1), of False False B0 B1]
    obtain res m' where e: "try_center (bits T + 2) False False 1 c B0 B1 m = (res, m')"
      by (cases "try_center (bits T + 2) False False 1 c B0 B1 m")
    have m': "marks_ok m'" using tc e T1 by (simp add: numeral_2_eq_2)
    show ?thesis
    proof (cases res)
      case (Accept s core pad)
      obtain b' cn pn pts m0 where a: "marks_ok m0"
        "sh_light s (if s = 0 then B0 else B1) b' c m0 = (Light cn pn, pts, m')" "pad = map snd (take pn pts)"
        using try_accept[OF cP(2,1) dvs PN Tl Cons.prems(1)] e Accept by blast
      have "distinct (map snd pts)" by (rule sh_light_distinct[OF a(1) cP(2) a(2)])
      then have dp: "distinct pad" using a(3) by (simp add: take_map[symmetric] distinct_take)
      have dl: "\<forall>x \<in> set (light_cover s' B' (ps @ [pad])). distinct (fst x)"
        if "\<forall>p \<in> set ps. distinct p" for s' B' ps
        using that dp dvs by (auto simp: light_cover_def Let_def)
      show ?thesis
      proof (cases "s = 0")
        case True
        have p0: "\<forall>p \<in> set (p0 @ [pad]) \<union> set p1. distinct p" using Cons.prems(3) dp by auto
        show ?thesis using Cons.IH[OF m' cs p0] dl[of p0] Cons.prems(3) e Accept True nb m' by auto
      next
        case False
        have p1: "\<forall>p \<in> set p0 \<union> set (p1 @ [pad]). distinct p" using Cons.prems(3) dp by auto
        show ?thesis using Cons.IH[OF m' cs p1] dl[of p1] Cons.prems(3) e Accept False nb m' by auto
      qed
    next
      case BothHeavy
      have h: "marks_ok (snd (heavy_cover c m'))" using heavy_cover_some[OF m' cP(2)] by simp
      have "\<forall>cover. fst (heavy_cover c m') = Some cover \<longrightarrow> (\<forall>x \<in> set cover. distinct (fst x))"
        using heavy_cover_distinct[OF m' cP(2) _ dvs] by blast
      then show ?thesis using h e BothHeavy nb by simp
    next
      case Stuck then show ?thesis using e m' nb by simp
    qed
  qed
qed

lemma split_inv:
  assumes "distinct vs" "P \<subseteq> {..<N}" "T \<le> 2 ^ L" "1 \<le> T" "marks_ok m"
  shows "marks_ok (snd (split m))" "fst (split m) = Some cover \<Longrightarrow> \<forall>x \<in> set cover. distinct (fst x)"
  using split_loop_inv[OF assms(1-5), of vs "[]" "[]" "{}" "{}" 0 0] by (simp_all add: split_def P_def)

end

type_synonym pst = "nat list \<times> marks"

text \<open>The children so far: their vertices and labels, and their call trees (empty pieces included).\<close>

datatype kres = KOk "(nat list \<times> int list) list" "nat call list" | KNeg "nat call list"

fun kcons :: "(nat list \<times> int list) option \<Rightarrow> nat call \<Rightarrow> kres \<Rightarrow> kres" where
  "kcons c t (KOk chs ts) = KOk (case c of None \<Rightarrow> chs | Some x \<Rightarrow> x # chs) (t # ts)"
| "kcons c t (KNeg ts) = KNeg (t # ts)"

text \<open>The loop over the cover (lines 459--463): empty pieces are skipped, a throw propagates.\<close>

text \<open>When a child throws, the siblings that follow it contribute leaves to the cost
  bound. The search never visits these siblings. Including their pieces lets the bound use
  the same complete cover on an early exit as on a normal return.\<close>

definition cover_leaves :: "nat \<Rightarrow> (nat list \<times> bool) list \<Rightarrow> nat call list" where
  "cover_leaves d = map (\<lambda>(p,h). Call (set p) (if h then d div 2 else d) [])"

primrec kids :: "(nat list \<Rightarrow> nat \<Rightarrow> pst \<Rightarrow> (mresult \<times> nat call \<times> pst) option) \<Rightarrow> nat
                  \<Rightarrow> (nat list \<times> bool) list \<Rightarrow> pst \<Rightarrow> (kres \<times> pst) option" where
  "kids f d [] s = Some (KOk [] [], s)"
| "kids f d (p # ps) s = (let d' = if snd p then d div 2 else d in
     if fst p = [] then Option.bind (kids f d ps s) (\<lambda>(kr, s'). Some (kcons None (Call {} d' []) kr, s'))
     else Option.bind (f (fst p) d' s) (\<lambda>(r, t, s1). case r of NegCycle \<Rightarrow> Some (KNeg (t # cover_leaves d ps), s1)
       | Return lab \<Rightarrow> Option.bind (kids f d ps s1) (\<lambda>(kr, s2). Some (kcons (Some (fst p, lab)) t kr, s2))))"

lemma kids_mono [partial_function_mono]:
  assumes "\<And>a b c. mono_option (\<lambda>f. g f a b c)"
  shows "mono_option (\<lambda>f. kids (g f) d ps s)"
proof (induction ps arbitrary: s)
  case Nil then show ?case by (simp add: option.const_mono)
next
  case (Cons p ps)
  note Cons[partial_function_mono] assms[partial_function_mono]
  show ?case unfolding kids.simps Let_def by (tactic \<open>Partial_Function.mono_tac @{context} 1\<close>)
qed

locale potential_ops = split_data
begin

text \<open>\<open>region\<close> (line 195) as far as the index array goes.\<close>

definition region :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "region vs ix = fold (\<lambda>i a. a[vs ! i := i]) [0..<length vs] ix"

lemma region_props:
  assumes "distinct vs" "set vs \<subseteq> {..<N}" "length ix = N"
  shows "length (region vs ix) = N" "\<And>i. i < length vs \<Longrightarrow> region vs ix ! (vs ! i) = i"
proof -
  have "length (fold (\<lambda>i a. a[vs ! i := i]) [0..<k] ix) = N \<and>
        (\<forall>i<k. fold (\<lambda>i a. a[vs ! i := i]) [0..<k] ix ! (vs ! i) = i)" if "k \<le> length vs" for k
    using that
  proof (induction k)
    case 0 then show ?case using assms(3) by simp
  next
    case (Suc k)
    have vk: "vs ! k < N" using assms(2) Suc.prems by (simp add: subset_iff)
    have ne: "vs ! k \<noteq> vs ! i" if "i < k" for i
      using assms(1) that Suc.prems by (simp add: nth_eq_iff_index_eq)
    show ?case using Suc vk ne by (auto simp: less_Suc_eq nth_list_update)
  qed
  from this[OF order_refl] show "length (region vs ix) = N" "\<And>i. i < length vs \<Longrightarrow> region vs ix ! (vs ! i) = i"
    by (simp_all add: region_def)
qed

subsection \<open>The Gauss--Seidel passes\<close>

definition gs_edges :: "nat list \<Rightarrow> (nat \<times> nat) list" where
  "gs_edges vs = concat (map (\<lambda>i. map (\<lambda>e. (i, e)) (out_edges st0 (vs ! i))) [0..<length vs])"

lemma gs_edges_mem: "(i, e) \<in> set (gs_edges vs) \<longleftrightarrow> i < length vs \<and> e \<in> set (out_edges st0 (vs ! i))"
  by (auto simp: gs_edges_def)

text \<open>One pass (lines 442--454), updating the labels in place; \<open>None\<close> is the throw at the floor.\<close>

fun gs_steps :: "nat list \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> int list \<times> bool \<Rightarrow> (int list \<times> bool) option" where
  "gs_steps vs ix [] s = Some s"
| "gs_steps vs ix ((i, e) # ps) (lab, ch) = (let v = to0 ! e in
     if v \<notin> set vs then gs_steps vs ix ps (lab, ch) else
     let nx = lab ! i + cst ! (eid0 ! e); t = ix ! v in
     if nx < lab ! t then (if nx < - 2 * int (length vs) then None else gs_steps vs ix ps (lab[t := nx], True))
     else gs_steps vs ix ps (lab, ch))"

definition gpass :: "nat list \<Rightarrow> nat list \<Rightarrow> int list \<Rightarrow> (int list \<times> bool) option" where
  "gpass vs ix lab = gs_steps vs ix (gs_edges vs) (lab, False)"

datatype gres = GNeg | GDone "int list" | GMore

fun gs_loop :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> gres" where
  "gs_loop vs ix 0 lab = GMore"
| "gs_loop vs ix (Suc k) lab = (case gpass vs ix lab of None \<Rightarrow> GNeg
     | Some (lab', ch) \<Rightarrow> if ch then gs_loop vs ix k lab' else GDone lab')"

text \<open>The call (lines 432--470), with its tree. \<open>None\<close> is a \<open>logic_error\<close> of \<open>split\<close>.\<close>

partial_function (option) potential :: "nat list \<Rightarrow> nat \<Rightarrow> pst \<Rightarrow> (mresult \<times> nat call \<times> pst) option" where
  "potential vs d0 s = (case s of (ix0, m) \<Rightarrow>
     let n = length vs; d = min d0 (4 * n); ix = region vs ix0 in
     case gs_loop vs ix (if n \<le> 16 then n else 2) (replicate n 0) of
       GNeg \<Rightarrow> Some (NegCycle, Call (set vs) d [], (ix, m))
     | GDone lab \<Rightarrow> Some (Return lab, Call (set vs) d [], (ix, m))
     | GMore \<Rightarrow> if n \<le> 16 \<or> d < 2 then Some (NegCycle, Call (set vs) d [], (ix, m)) else
       (case split_ops.split N st0 to0 eid0 st1 to1 eid1 cst mass L S vs d m of
         (None, _) \<Rightarrow> None
       | (Some cover, m1) \<Rightarrow> Option.bind (kids potential d cover (ix, m1)) (\<lambda>(kr, ix2, m2).
           case kr of
             KNeg ts \<Rightarrow> Some (NegCycle, Call (set vs) d ts, (ix2, m2))
           | KOk chs ts \<Rightarrow> let ix3 = region vs ix2 in
               Some (merge_ctx.merge st0 to0 eid0 cst vs ix3 chs (128 * S), Call (set vs) d ts, (ix3, m2)))))"

end

locale pot_ctx = split_ctx N st0 to0 eid0 st1 to1 eid1 cst mass L S + potential_ops N st0 to0 eid0 st1 to1 eid1 cst mass L S
  for N st0 to0 eid0 st1 to1 eid1 cst mass L S +
  fixes E :: "(nat \<times> nat) set" and cw :: "nat \<Rightarrow> nat \<Rightarrow> int"
  assumes E0: "\<And>x e. x < N \<Longrightarrow> e \<in> set (out_edges st0 x) \<Longrightarrow> (x, to0 ! e) \<in> E \<and> cst ! (eid0 ! e) = cw x (to0 ! e)"
    and E1: "\<And>y e. y < N \<Longrightarrow> e \<in> set (out_edges st1 y) \<Longrightarrow> (to1 ! e, y) \<in> E \<and> cst ! (eid1 ! e) = cw (to1 ! e) y"
    and E0': "\<And>x y. (x, y) \<in> E \<Longrightarrow> x < N \<and> (\<exists>e \<in> set (out_edges st0 x). to0 ! e = y)"
    and E1': "\<And>x y. (x, y) \<in> E \<Longrightarrow> y < N \<and> (\<exists>e \<in> set (out_edges st1 y). to1 ! e = x)"
    and lowc: "\<And>x y. (x, y) \<in> E \<Longrightarrow> -2 \<le> cw x y"

text \<open>The facts about one piece: its vertices are distinct, and the index array points into it.\<close>

locale pot_piece = pot_ctx +
  fixes vs :: "nat list" and ix :: "nat list"
  assumes dvs: "distinct vs" and vsN: "set vs \<subseteq> {..<N}"
    and ix: "\<And>i. i < length vs \<Longrightarrow> ix ! (vs ! i) = i"
begin

definition P :: "nat set" where "P = set vs"
definition n :: nat where "n = length vs"
definition lf :: "int list \<Rightarrow> nat \<Rightarrow> int" where "lf lab v = lab ! (ix ! v)"

lemma card_P: "card P = n" using dvs by (simp add: P_def n_def distinct_card)

lemma ixP: "v \<in> P \<Longrightarrow> ix ! v < n \<and> vs ! (ix ! v) = v"
proof -
  assume "v \<in> P"
  then obtain i where i: "i < n" "vs ! i = v" by (auto simp: P_def n_def in_set_conv_nth)
  then show ?thesis using ix[of i] by (simp add: n_def)
qed

lemma vsP: "i < n \<Longrightarrow> vs ! i \<in> P \<and> vs ! i < N"
proof -
  assume "i < n"
  then have "vs ! i \<in> set vs" by (simp add: n_def)
  then show ?thesis using vsN by (auto simp: P_def)
qed

definition floor_hit :: bool where
  "floor_hit \<longleftrightarrow> (\<exists>W. Correctness.walk E W \<and> set W \<subseteq> P \<and> cost cw W < -2 * int (card P))"

definition step_inv :: "int list \<Rightarrow> int list \<Rightarrow> bool \<Rightarrow> bool" where
  "step_inv lab cur ch \<longleftrightarrow> length cur = n \<and> (\<forall>i<n. - 2 * int n \<le> cur ! i \<and> cur ! i \<le> lab ! i)
     \<and> realized E cw P (lf cur) \<and> (ch \<longrightarrow> \<not> feasible E cw P (lf lab)) \<and> (\<not> ch \<longrightarrow> cur = lab)"

lemma realized_snoc:
  assumes "realized E cw P l" "u \<in> P" "v \<in> P" "(u, v) \<in> E"
  shows "\<exists>W \<in> walks_to E P v. cost cw W \<le> l u + cw u v"
proof -
  obtain W where W: "W \<in> walks_to E P u" "cost cw W \<le> l u" using assms(1,2) unfolding realized_def by blast
  have ne: "W \<noteq> []" using W(1) by (auto simp: walks_to_def Correctness.walk_def)
  have "W @ [v] \<in> walks_to E P v"
    using W(1) ne assms(3,4) by (auto simp: walks_to_def walk_snoc)
  moreover have "cost cw (W @ [v]) = cost cw W + cw u v" using cost_snoc[OF ne] W(1) by (simp add: walks_to_def)
  ultimately show ?thesis using W(2) by (intro bexI[of _ "W @ [v]"]) auto
qed

lemma gs_steps_ok:
  "step_inv lab cur ch \<Longrightarrow> (\<forall>(i, e) \<in> set ps. i < n \<and> e \<in> set (out_edges st0 (vs ! i))) \<Longrightarrow>
   (case gs_steps vs ix ps (cur, ch) of None \<Rightarrow> floor_hit
    | Some (cur', ch') \<Rightarrow> step_inv lab cur' ch' \<and> (\<forall>i<n. cur' ! i \<le> cur ! i)
        \<and> (\<forall>(i, e) \<in> set ps. to0 ! e \<in> P \<longrightarrow> cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)))"
proof (induction ps arbitrary: cur ch)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  obtain i e where p: "p = (i, e)" by (cases p)
  have ie: "i < n" "e \<in> set (out_edges st0 (vs ! i))" using Cons.prems(2) p by auto
  have ps: "\<forall>(i, e) \<in> set ps. i < n \<and> e \<in> set (out_edges st0 (vs ! i))" using Cons.prems(2) by auto
  note I = Cons.prems(1)[unfolded step_inv_def]
  define v where "v = to0 ! e"
  have uP: "vs ! i \<in> P" "vs ! i < N" "ix ! (vs ! i) = i" using vsP[OF ie(1)] ix ie(1) by (auto simp: n_def)
  have Ec: "(vs ! i, v) \<in> E" "cst ! (eid0 ! e) = cw (vs ! i) v" using E0[OF uP(2) ie(2)] by (simp_all add: v_def)
  show ?case
  proof (cases "v \<in> P")
    case False
    then have g: "gs_steps vs ix (p # ps) (cur, ch) = gs_steps vs ix ps (cur, ch)"
      by (simp add: p v_def[symmetric] P_def)
    show ?thesis using Cons.IH[OF Cons.prems(1) ps] False unfolding g v_def
      by (auto split: option.splits simp: p)
  next
    case vP: True
    define t where "t = ix ! v"
    have t: "t < n" "vs ! t = v" using ixP[OF vP] by (simp_all add: t_def)
    define nx where "nx = cur ! i + cst ! (eid0 ! e)"
    have nx: "nx = lf cur (vs ! i) + cw (vs ! i) v" using Ec(2) uP(3) by (simp add: nx_def lf_def)
    obtain W where W: "W \<in> walks_to E P v" "cost cw W \<le> nx"
      using realized_snoc[OF _ uP(1) vP Ec(1)] I nx by blast
    show ?thesis
    proof (cases "nx < cur ! t")
      case lt: True
      show ?thesis
      proof (cases "nx < - 2 * int n")
        case True
        then have "gs_steps vs ix (p # ps) (cur, ch) = None"
          using lt vP by (simp add: p v_def[symmetric] t_def[symmetric] nx_def[symmetric] P_def n_def Let_def)
        moreover have floor_hit
          using W True card_P unfolding floor_hit_def walks_to_def by (intro exI[of _ W]) auto
        ultimately show ?thesis by simp
      next
        case nf: False
        have g: "gs_steps vs ix (p # ps) (cur, ch) = gs_steps vs ix ps (cur[t := nx], True)"
          using lt nf vP by (simp add: p v_def[symmetric] t_def[symmetric] nx_def[symmetric] P_def n_def Let_def)
        have upd: "lf (cur[t := nx]) w = (if w = v then nx else lf cur w)" if "w \<in> P" for w
          using ixP[OF that] t I by (auto simp: lf_def t_def nth_list_update)
        have re: "realized E cw P (lf (cur[t := nx]))"
          unfolding realized_def
        proof
          fix w assume w: "w \<in> P"
          show "\<exists>W \<in> walks_to E P w. cost cw W \<le> lf (cur[t := nx]) w"
          proof (cases "w = v")
            case True then show ?thesis using W upd[OF w] by auto
          next
            case False then show ?thesis using I w upd[OF w] unfolding realized_def by auto
          qed
        qed
        have nfe: "\<not> feasible E cw P (lf lab)"
        proof (cases ch)
          case True then show ?thesis using I by simp
        next
          case False
          then have "cur = lab" using I by simp
          then have "lf lab (vs ! i) + cw (vs ! i) v < lf lab v" using lt nx by (simp add: lf_def t_def)
          then show ?thesis using uP(1) vP Ec(1) unfolding feasible_def by fastforce
        qed
        have S1: "step_inv lab (cur[t := nx]) True"
          unfolding step_inv_def using I t lt nf re nfe by (auto simp: nth_list_update)
        note IH = Cons.IH[OF S1 ps]
        show ?thesis
        proof (cases "gs_steps vs ix ps (cur[t := nx], True)")
          case None then show ?thesis using IH g by simp
        next
          case (Some r)
          obtain cur' ch' where r: "r = (cur', ch')" by (cases r)
          have R: "step_inv lab cur' ch'" "\<forall>j<n. cur' ! j \<le> cur[t := nx] ! j"
            "\<forall>(i, e) \<in> set ps. to0 ! e \<in> P \<longrightarrow> cur' ! (ix ! (to0 ! e)) \<le> cur[t := nx] ! i + cw (vs ! i) (to0 ! e)"
            using IH Some r by simp_all
          have mono: "\<forall>j<n. cur' ! j \<le> cur ! j"
            using R(2) lt I t by (auto simp: nth_list_update split: if_splits)
          have ln: "length cur = n" using I by simp
          have "cur[t := nx] ! t = nx" using t(1) ln by simp
          then have "cur' ! t \<le> nx" using R(2) t(1) by metis
          moreover have "nx = cur ! i + cw (vs ! i) (to0 ! e)" using Ec(2) by (simp add: nx_def v_def)
          ultimately have here: "cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)"
            by (simp add: t_def v_def)
          have rest: "\<forall>(i, e) \<in> set ps. to0 ! e \<in> P \<longrightarrow> cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)"
          proof (intro ballI impI, clarify)
            fix j e' assume a: "(j, e') \<in> set ps" "to0 ! e' \<in> P"
            have "j < n" using ps a(1) by auto
            then have "cur[t := nx] ! j \<le> cur ! j" using lt t I by (auto simp: nth_list_update)
            then show "cur' ! (ix ! (to0 ! e')) \<le> cur ! j + cw (vs ! j) (to0 ! e')" using R(3) a by fastforce
          qed
          have G: "gs_steps vs ix (p # ps) (cur, ch) = Some (cur', ch')" using g Some r by simp
          show ?thesis unfolding G using R(1) mono here rest by (simp add: p)
        qed
      qed
    next
      case ge: False
      have g: "gs_steps vs ix (p # ps) (cur, ch) = gs_steps vs ix ps (cur, ch)"
        using ge vP by (simp add: p v_def[symmetric] t_def[symmetric] nx_def[symmetric] P_def Let_def)
      have here: "cur ! t \<le> cur ! i + cw (vs ! i) v" using ge nx uP(3) by (simp add: lf_def)
      note IH = Cons.IH[OF Cons.prems(1) ps]
      show ?thesis
      proof (cases "gs_steps vs ix ps (cur, ch)")
        case None then show ?thesis using IH g by simp
      next
        case (Some r)
        obtain cur' ch' where r: "r = (cur', ch')" by (cases r)
        have R: "step_inv lab cur' ch'" "\<forall>j<n. cur' ! j \<le> cur ! j"
          "\<forall>(i, e) \<in> set ps. to0 ! e \<in> P \<longrightarrow> cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)"
          using IH Some r by simp_all
        have "cur' ! t \<le> cur ! t" using R(2) t(1) by blast
        then have "cur' ! (ix ! (to0 ! e)) \<le> cur ! i + cw (vs ! i) (to0 ! e)"
          using here by (simp add: t_def v_def)
        moreover have G: "gs_steps vs ix (p # ps) (cur, ch) = Some (cur', ch')" using g Some r by simp
        ultimately show ?thesis unfolding G using R by (simp add: p)
      qed
    qed
  qed
qed

lemma gpass_ok:
  assumes l: "length lab = n" "\<forall>i<n. - 2 * int n \<le> lab ! i" and re: "realized E cw P (lf lab)"
  shows "case gpass vs ix lab of None \<Rightarrow> floor_hit
    | Some (lab', ch) \<Rightarrow> length lab' = n \<and> (\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> lab ! i)
        \<and> gs_ok E cw P (lf lab) (lf lab') ch \<and> (\<not> ch \<longrightarrow> lab' = lab)"
proof -
  have S0: "step_inv lab lab False" using l re by (simp add: step_inv_def)
  have ps: "\<forall>(i, e) \<in> set (gs_edges vs). i < n \<and> e \<in> set (out_edges st0 (vs ! i))"
    by (auto simp: gs_edges_mem n_def)
  note G = gs_steps_ok[OF S0 ps]
  show ?thesis
  proof (cases "gpass vs ix lab")
    case None then show ?thesis using G by (simp add: gpass_def)
  next
    case (Some r)
    obtain lab' ch where r: "r = (lab', ch)" by (cases r)
    have R: "step_inv lab lab' ch"
      "\<forall>(i, e) \<in> set (gs_edges vs). to0 ! e \<in> P \<longrightarrow> lab' ! (ix ! (to0 ! e)) \<le> lab ! i + cw (vs ! i) (to0 ! e)"
      using G Some r by (simp_all add: gpass_def)
    note I = R(1)[unfolded step_inv_def]
    have edge: "lf lab' v \<le> lf lab u + cw u v" if uv: "u \<in> P" "v \<in> P" "(u, v) \<in> E" for u v
    proof -
      obtain e where e: "e \<in> set (out_edges st0 u)" "to0 ! e = v" using E0'[OF uv(3)] by blast
      have u: "ix ! u < n" "vs ! (ix ! u) = u" using ixP[OF uv(1)] by simp_all
      have "(ix ! u, e) \<in> set (gs_edges vs)" using u e(1) by (simp add: gs_edges_mem n_def)
      then show ?thesis using R(2) e(2) uv(2) u(2) by (fastforce simp: lf_def)
    qed
    have g: "gs_ok E cw P (lf lab) (lf lab') ch"
      unfolding gs_ok_def
    proof (intro conjI ballI impI)
      fix v assume "v \<in> P"
      then show "lf lab' v \<le> lf lab v" using I ixP by (simp add: lf_def)
    next
      fix u v assume "u \<in> P" "v \<in> P" "(u, v) \<in> E"
      then show "lf lab' v \<le> lf lab u + cw u v" by (rule edge)
    next
      show "realized E cw P (lf lab')" using I by simp
    next
      show "ch \<longleftrightarrow> \<not> feasible E cw P (lf lab)"
      proof
        assume "ch" then show "\<not> feasible E cw P (lf lab)" using I by simp
      next
        assume nf: "\<not> feasible E cw P (lf lab)"
        show ch
        proof (rule ccontr)
          assume "\<not> ch"
          then have "lab' = lab" using I by simp
          then have "feasible E cw P (lf lab)" using edge unfolding feasible_def by simp
          then show False using nf by simp
        qed
      qed
    qed
    show ?thesis using Some r I g by simp
  qed
qed

lemma gs_loop_cases:
  "passes E cw P r Ls chs \<Longrightarrow> (\<forall>r'<r. chs r') \<Longrightarrow> Ls r = lf lab \<Longrightarrow> length lab = n
   \<Longrightarrow> (\<forall>i<n. - 2 * int n \<le> lab ! i \<and> lab ! i \<le> 0) \<Longrightarrow>
   (gs_loop vs ix k lab = GNeg \<longrightarrow> (\<exists>r' Ls' chs'. r' < r + k \<and> passes E cw P r' Ls' chs' \<and> floor_hit))
 \<and> (gs_loop vs ix k lab = GMore \<longrightarrow> (\<exists>Ls' chs'. passes E cw P (r + k) Ls' chs' \<and> (\<forall>r'<r + k. chs' r')))
 \<and> (\<forall>lab'. gs_loop vs ix k lab = GDone lab' \<longrightarrow> length lab' = n
      \<and> (\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> 0) \<and> feasible E cw P (lf lab'))"
proof (induction k arbitrary: r Ls chs lab)
  case 0 then show ?case by auto
next
  case (Suc k)
  have re: "realized E cw P (lf lab)" using passes_realized[OF Suc.prems(1) order_refl] Suc.prems(3) by simp
  have lo: "\<forall>i<n. - 2 * int n \<le> lab ! i" using Suc.prems(5) by simp
  note G = gpass_ok[OF Suc.prems(4) lo re]
  show ?case
  proof (cases "gpass vs ix lab")
    case None
    then have "floor_hit" using G by simp
    moreover have "r < r + Suc k" by simp
    ultimately show ?thesis using None Suc.prems(1) by (auto intro!: exI[of _ r])
  next
    case (Some x)
    obtain lab' ch where x: "x = (lab', ch)" by (cases x)
    have R: "length lab' = n" "\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> lab ! i"
      "gs_ok E cw P (lf lab) (lf lab') ch" "\<not> ch \<longrightarrow> lab' = lab" using G Some x by simp_all
    show ?thesis
    proof (cases ch)
      case False
      have fe: "feasible E cw P (lf lab)" using R(3) False unfolding gs_ok_def by simp
      have "gs_loop vs ix (Suc k) lab = GDone lab" using Some x False R(4) by simp
      then show ?thesis using fe Suc.prems(4,5) by simp
    next
      case True
      define Ls' where "Ls' = Ls(Suc r := lf lab')"
      define chs' where "chs' = chs(r := True)"
      have pa: "passes E cw P (Suc r) Ls' chs'"
        using Suc.prems(1,3) R(3) True unfolding passes_def Ls'_def chs'_def by (auto simp: less_Suc_eq)
      have ch': "\<forall>r'<Suc r. chs' r'" using Suc.prems(2) by (simp add: chs'_def less_Suc_eq)
      have b': "\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> 0" using R(2) Suc.prems(5) by fastforce
      note IH = Suc.IH[OF pa ch' _ R(1) b'] 
      have eq: "gs_loop vs ix (Suc k) lab = gs_loop vs ix k lab'" using Some x True by simp
      show ?thesis unfolding eq using IH by (simp add: Ls'_def)
    qed
  qed
qed

end

subsection \<open>Correctness of a call\<close>

text \<open>
  Calls are on pieces of a root set \<open>U\<close>. A returned labelling is feasible on its piece and
  within \<open>[-2|P|, 0]\<close>, as \<open>merge\<close> requires of a child, and comes with a well-formed tree
  for \<open>Recursion_Cost\<close>; a throw is a case of \<open>Correctness.throws\<close>.
\<close>

locale pot_root = pot_ctx +
  fixes U :: "nat set"
  assumes U: "finite U" "U \<subseteq> {..<N}" "sum (\<lambda>v. mass ! v) U \<le> 2 ^ L"
begin

definition labels_ok :: "nat list \<Rightarrow> int list \<Rightarrow> bool" where
  "labels_ok vs lab \<longleftrightarrow> length lab = length vs \<and> (\<forall>i<length vs. - 2 * int (length vs) \<le> lab ! i \<and> lab ! i \<le> 0)
     \<and> (\<forall>a<length vs. \<forall>b<length vs. (vs ! a, vs ! b) \<in> E \<longrightarrow> lab ! b \<le> lab ! a + cw (vs ! a) (vs ! b))"

definition pre :: "nat list \<Rightarrow> nat \<Rightarrow> pst \<Rightarrow> bool" where
  "pre vs d0 s \<longleftrightarrow> distinct vs \<and> set vs \<subseteq> U \<and> vs \<noteq> [] \<and> 1 \<le> d0 \<and> marks_ok (snd s) \<and> length (fst s) = N"

definition post :: "nat list \<Rightarrow> nat \<Rightarrow> mresult \<Rightarrow> nat call \<Rightarrow> pst \<Rightarrow> bool" where
  "post vs d0 r t s' \<longleftrightarrow> marks_ok (snd s') \<and> length (fst s') = N \<and> piece t = set vs
     \<and> (r = NegCycle \<longrightarrow> calls.throws E cw S (set vs) d0)
     \<and> recursion.wf U (\<lambda>v. mass ! v) L t \<and> dpar t = min d0 (4 * length vs)
     \<and> (\<forall>lab. r = Return lab \<longrightarrow> labels_ok vs lab)"

definition kids_post :: "nat \<Rightarrow> (nat list \<times> bool) list \<Rightarrow> kres \<Rightarrow> bool" where
  "kids_post d cover kr \<longleftrightarrow> (case kr of
     KOk chs ts \<Rightarrow> list_all2 (\<lambda>t x. piece t = set (fst x) \<and> dpar t \<le> (if snd x then d div 2 else d)) ts cover
        \<and> (\<forall>t \<in> set ts. recursion.wf U (\<lambda>v. mass ! v) L t)
        \<and> map fst chs = filter (\<lambda>p. p \<noteq> []) (map fst cover)
        \<and> (\<forall>x \<in> set chs. labels_ok (fst x) (snd x))
   | KNeg ts \<Rightarrow> list_all2 (\<lambda>t x. piece t = set (fst x) \<and> dpar t \<le> (if snd x then d div 2 else d)) ts cover
        \<and> (\<forall>t \<in> set ts. recursion.wf U (\<lambda>v. mass ! v) L t)
        \<and> (\<exists>i<length cover. fst (cover ! i) \<noteq> []
        \<and> calls.throws E cw S (set (fst (cover ! i))) (if snd (cover ! i) then d div 2 else d)))"

lemma leaf_wf: "P \<subseteq> U \<Longrightarrow> 1 \<le> d \<Longrightarrow> d \<le> 4 * card U \<Longrightarrow> recursion.wf U (\<lambda>v. mass ! v) L (Call P d [])"
proof -
  assume a: "P \<subseteq> U" "1 \<le> d" "d \<le> 4 * card U"
  have m1: "1 \<le> mass ! v" if "v \<in> U" for v
    using side_deg[of v 0] that U(2) by fastforce
  interpret R: recursion U "\<lambda>v. mass ! v" L by unfold_locales (use U L m1 in auto)
  show ?thesis using a by (intro R.wf.intros) auto
qed

lemma kids_ok:
  assumes d: "2 \<le> d" and dU: "d \<le> 4 * card U"
  shows "(\<And>p h s. (p, h) \<in> set cover \<Longrightarrow> p \<noteq> [] \<Longrightarrow> pre p (if h then d div 2 else d) s
            \<Longrightarrow> \<exists>r t s'. potential p (if h then d div 2 else d) s = Some (r, t, s')
                  \<and> post p (if h then d div 2 else d) r t s')
    \<Longrightarrow> (\<forall>x \<in> set cover. distinct (fst x) \<and> set (fst x) \<subseteq> U) \<Longrightarrow> marks_ok (snd s) \<Longrightarrow> length (fst s) = N
    \<Longrightarrow> \<exists>kr s'. kids potential d cover s = Some (kr, s') \<and> marks_ok (snd s') \<and> length (fst s') = N
          \<and> kids_post d cover kr"
proof (induction cover arbitrary: s)
  case Nil then show ?case by (simp add: kids_post_def)
next
  case (Cons x cover)
  obtain p h where x: "x = (p, h)" by (cases x)
  define d' where "d' = (if h then d div 2 else d)"
  have d': "1 \<le> d'" "d' \<le> d" using d by (auto simp: d'_def)
  have IH: "\<exists>kr s'. kids potential d cover s0 = Some (kr, s') \<and> marks_ok (snd s') \<and> length (fst s') = N
          \<and> kids_post d cover kr" if "marks_ok (snd s0)" "length (fst s0) = N" for s0
    using Cons.IH[OF Cons.prems(1) _ that] Cons.prems(2) by auto
  have pU: "distinct p" "set p \<subseteq> U" using Cons.prems(2) x by auto
  show ?case
  proof (cases "p = []")
    case True
    obtain kr s' where k: "kids potential d cover s = Some (kr, s')" "marks_ok (snd s')" "length (fst s') = N"
      "kids_post d cover kr" using IH[OF Cons.prems(3,4)] by blast
    have lw: "recursion.wf U (\<lambda>v. mass ! v) L (Call {} d' [])" using leaf_wf d' dU by simp
    have ks: "kids potential d (x # cover) s = Some (kcons None (Call {} d' []) kr, s')"
      using k(1) True by (simp add: x d'_def)
    have "kids_post d (x # cover) (kcons None (Call {} d' []) kr)"
    proof (cases kr)
      case (KOk chs ts) then show ?thesis using k(4) lw True by (simp add: kids_post_def x d'_def)
    next
      case (KNeg ts)
      then obtain i where "i < length cover" "fst (cover ! i) \<noteq> []"
        "calls.throws E cw S (set (fst (cover ! i))) (if snd (cover ! i) then d div 2 else d)"
        using k(4) by (auto simp: kids_post_def)
      then show ?thesis using KNeg k(4) lw True by (auto simp: kids_post_def x d'_def intro!: exI[of _ "Suc i"])
    qed
    then show ?thesis using ks k(2,3) by blast
  next
    case ne: False
    have "pre p d' s" using pU ne d' Cons.prems(3,4) by (simp add: pre_def)
    then obtain r t s1 where c: "potential p d' s = Some (r, t, s1)" "post p d' r t s1"
      using Cons.prems(1)[of p h s] x ne by (auto simp: d'_def)
    have s1: "marks_ok (snd s1)" "length (fst s1) = N" using c(2) by (simp_all add: post_def)
    show ?thesis
    proof (cases r)
      case NegCycle
      have leaves: "list_all2 (\<lambda>t x. piece t = set (fst x) \<and> dpar t \<le> (if snd x then d div 2 else d))
              (cover_leaves d cover) cover"
        unfolding cover_leaves_def by (simp add: list_all2_conv_all_nth case_prod_beta)
      have wleaves: "\<forall>t \<in> set (cover_leaves d cover). recursion.wf U (\<lambda>v. mass ! v) L t"
        proof (intro ballI)
        fix t assume "t \<in> set (cover_leaves d cover)"
        then obtain a b where ab: "(a,b) \<in> set cover" "t = Call (set a) (if b then d div 2 else d) []"
          by (auto simp: cover_leaves_def)
        have "set a \<subseteq> U" using Cons.prems(2) ab(1) by (auto dest!: bspec[where x="(a,b)"])
        then show "recursion.wf U (\<lambda>v. mass ! v) L t" using d dU unfolding ab(2)
          by (intro leaf_wf) auto
      qed
      have "kids potential d (x # cover) s = Some (KNeg (t # cover_leaves d cover), s1)" using c(1) ne NegCycle by (simp add: x d'_def)
      moreover have "kids_post d (x # cover) (KNeg (t # cover_leaves d cover))"
        using c(2) NegCycle ne leaves wleaves by (auto simp: kids_post_def post_def x d'_def intro!: exI[of _ 0])
      ultimately show ?thesis using s1 by blast
    next
      case (Return lab)
      have pl: "labels_ok p lab" "recursion.wf U (\<lambda>v. mass ! v) L t" "dpar t = min d' (4 * length p)" "piece t = set p"
        using c(2) Return by (simp_all add: post_def)
      obtain kr s2 where k: "kids potential d cover s1 = Some (kr, s2)" "marks_ok (snd s2)" "length (fst s2) = N"
        "kids_post d cover kr" using IH[OF s1] by blast
      have ks: "kids potential d (x # cover) s = Some (kcons (Some (p, lab)) t kr, s2)"
        using c(1) k(1) ne Return by (simp add: x d'_def)
      have "kids_post d (x # cover) (kcons (Some (p, lab)) t kr)"
      proof (cases kr)
        case (KOk chs ts) then show ?thesis using k(4) pl ne by (simp add: kids_post_def x d'_def)
      next
        case (KNeg ts)
        then obtain i where "i < length cover" "fst (cover ! i) \<noteq> []"
          "calls.throws E cw S (set (fst (cover ! i))) (if snd (cover ! i) then d div 2 else d)"
          using k(4) by (auto simp: kids_post_def)
        then show ?thesis using KNeg k(4) pl by (auto simp: kids_post_def x d'_def intro!: exI[of _ "Suc i"])
      qed
      then show ?thesis using ks k(2,3) by blast
    qed
  qed
qed

lemma mass_pos: "v \<in> U \<Longrightarrow> 1 \<le> mass ! v"
  using side_deg[of v 0] U(2) by fastforce

lemma rec_U: "recursion U (\<lambda>v. mass ! v) L"
  by unfold_locales (use U L mass_pos in auto)

lemma calls_S: "calls S" using S L by unfold_locales simp

definition meas :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "meas vs d0 = min d0 (4 * length vs) * (2 ^ L + 1) + sum_list (map (\<lambda>v. mass ! v) vs)"

lemma vol_list: "distinct xs \<Longrightarrow> sum_list (map (\<lambda>v. mass ! v) xs) = sum (\<lambda>v. mass ! v) (set xs)"
  by (rule sum_list_distinct_conv_sum_set)

lemma vol_U_le: "set xs \<subseteq> U \<Longrightarrow> sum (\<lambda>v. mass ! v) (set xs) \<le> 2 ^ L"
  using sum_mono2[OF U(1), of "set xs" "\<lambda>v. mass ! v"] U(3) by simp

text \<open>A child has less mass, or at most half the parameter; either way the measure drops.\<close>

lemma meas_lt:
  assumes vs: "distinct vs" "set vs \<subseteq> U" "vs \<noteq> []" and p: "distinct p" "set p \<subseteq> U"
    and D2: "2 \<le> min d0 (4 * length vs)"
    and sh: "(8 * sum (\<lambda>v. mass ! v) (set p) \<le> 7 * sum (\<lambda>v. mass ! v) (set vs) \<and> d' \<le> min d0 (4 * length vs))
      \<or> (sum (\<lambda>v. mass ! v) (set p) \<le> sum (\<lambda>v. mass ! v) (set vs) \<and> 2 * d' \<le> min d0 (4 * length vs))"
  shows "meas p d' < meas vs d0"
proof -
  define D where "D = min d0 (4 * length vs)"
  define D' where "D' = min d' (4 * length p)"
  define B :: nat where "B = 2 ^ L + 1"
  define a where "a = sum (\<lambda>v. mass ! v) (set p)"
  define b where "b = sum (\<lambda>v. mass ! v) (set vs)"
  have mp: "meas p d' = D' * B + a" "meas vs d0 = D * B + b"
    using vol_list[OF p(1)] vol_list[OF vs(1)] by (simp_all add: meas_def D_def D'_def B_def a_def b_def)
  have b1: "1 \<le> b"
  proof -
    obtain v where v: "v \<in> set vs" using vs(3) by (cases vs) auto
    have "mass ! v \<le> b" unfolding b_def by (rule member_le_sum) (use v in auto)
    then show ?thesis using mass_pos v vs(2) by fastforce
  qed
  have aL: "a < B" using vol_U_le[OF p(2)] by (simp add: a_def B_def)
  have Dd: "D' \<le> d'" by (simp add: D'_def)
  have sh': "(8 * a \<le> 7 * b \<and> d' \<le> D) \<or> (a \<le> b \<and> 2 * d' \<le> D)" using sh by (simp add: a_def b_def D_def)
  have D2': "2 \<le> D" using D2 by (simp add: D_def)
  from sh' show ?thesis
  proof
    assume c: "8 * a \<le> 7 * b \<and> d' \<le> D"
    then have "a < b" using b1 by linarith
    moreover have "D' * B \<le> D * B" using c Dd by (intro mult_le_mono1) linarith
    ultimately show ?thesis using mp by linarith
  next
    assume c: "a \<le> b \<and> 2 * d' \<le> D"
    then have "D' \<le> D - 1" using Dd D2' by linarith
    then have "D' * B \<le> (D - 1) * B" by (rule mult_le_mono1)
    moreover have "(D - 1) * B + B = D * B" using D2' by (cases D) auto
    ultimately show ?thesis using mp aL by linarith
  qed
qed

lemma filter_set: "map set (filter (\<lambda>p. p \<noteq> []) xs) = filter (\<lambda>X. X \<noteq> {}) (map set xs)"
  by (induction xs) auto

theorem potential_correct:
  "pre vs d0 s \<Longrightarrow> \<exists>r t s'. potential vs d0 s = Some (r, t, s') \<and> post vs d0 r t s'"
proof (induction "meas vs d0" arbitrary: vs d0 s rule: less_induct)
  case less
  obtain ix0 m where s: "s = (ix0, m)" by (cases s)
  have pr: "distinct vs" "set vs \<subseteq> U" "vs \<noteq> []" "1 \<le> d0" "marks_ok m" "length ix0 = N"
    using less.prems by (simp_all add: pre_def s)
  have vsN: "set vs \<subseteq> {..<N}" using pr(2) U(2) by blast
  define n where "n = length vs"
  define d where "d = min d0 (4 * n)"
  define ix where "ix = region vs ix0"
  define k where "k = (if n \<le> 16 then n else 2)"
  have n1: "1 \<le> n" using pr(3) by (cases vs) (simp_all add: n_def)
  have d1: "1 \<le> d" using pr(4) n1 by (simp add: d_def)
  have cardP: "card (set vs) = n" using pr(1) by (simp add: n_def distinct_card)
  have cU: "n \<le> card U" using card_mono[OF U(1) pr(2)] cardP by simp
  have dU: "d \<le> 4 * card U" using cU by (simp add: d_def)
  have rp: "length ix = N" "\<And>i. i < length vs \<Longrightarrow> ix ! (vs ! i) = i"
    using region_props[OF pr(1) vsN pr(6)] by (simp_all add: ix_def)
  interpret Pc: pot_piece N st0 to0 eid0 st1 to1 eid1 cst mass L S E cw vs ix
    by unfold_locales (use pr(1) vsN rp(2) in auto)
  interpret C: calls E cw S by (rule calls_S)
  interpret R: recursion U "\<lambda>v. mass ! v" L by (rule rec_U)
  have Pn: "Pc.P = set vs" "Pc.n = n" by (simp_all add: Pc.P_def Pc.n_def n_def)
  have npP: "C.np (set vs) = k" by (simp add: C.np_def cardP k_def)
  have dP: "C.dP (set vs) d0 = d" by (simp add: C.dP_def cardP d_def)
  have fh: "Pc.floor_hit \<longleftrightarrow> C.floor_hit (set vs)" by (simp add: Pc.floor_hit_def C.floor_hit_def Pc.P_def)
  have pos: "labels_ok vs lab" if "length lab = n" "\<forall>i<n. - 2 * int n \<le> lab ! i \<and> lab ! i \<le> 0"
    "\<forall>a<n. \<forall>b<n. (vs ! a, vs ! b) \<in> E \<longrightarrow> lab ! b \<le> lab ! a + cw (vs ! a) (vs ! b)" for lab
    using that by (simp add: labels_ok_def n_def)
  note pot = potential.simps[of vs d0 s, unfolded s prod.case Let_def, folded n_def, folded d_def, folded ix_def, folded k_def, folded s]
  have pa0: "passes E cw (set vs) 0 (\<lambda>_. Pc.lf (replicate n 0)) (\<lambda>_. False)"
    unfolding passes_def using Pc.ixP by (simp add: Pc.lf_def Pc.P_def Pc.n_def n_def)
  have gl: "(gs_loop vs ix k (replicate n 0) = GNeg \<longrightarrow> (\<exists>r' Ls' chs'. r' < k \<and> passes E cw (set vs) r' Ls' chs' \<and> Pc.floor_hit))
    \<and> (gs_loop vs ix k (replicate n 0) = GMore \<longrightarrow> (\<exists>Ls' chs'. passes E cw (set vs) k Ls' chs' \<and> (\<forall>r'<k. chs' r')))
    \<and> (\<forall>lab'. gs_loop vs ix k (replicate n 0) = GDone lab' \<longrightarrow> length lab' = n
      \<and> (\<forall>i<n. - 2 * int n \<le> lab' ! i \<and> lab' ! i \<le> 0) \<and> feasible E cw (set vs) (Pc.lf lab'))"
    using Pc.gs_loop_cases[of 0 "\<lambda>_. Pc.lf (replicate n 0)" "\<lambda>_. False" "replicate n 0" k] pa0
    by (simp add: Pn)
  have fpos: "\<forall>a<n. \<forall>b<n. (vs ! a, vs ! b) \<in> E \<longrightarrow> lab ! b \<le> lab ! a + cw (vs ! a) (vs ! b)"
    if "feasible E cw (set vs) (Pc.lf lab)" for lab
  proof (intro allI impI)
    fix a b assume ab: "a < n" "b < n" "(vs ! a, vs ! b) \<in> E"
    have "vs ! a \<in> set vs" "vs ! b \<in> set vs" using ab by (simp_all add: n_def)
    then have "lab ! (ix ! (vs ! b)) \<le> lab ! (ix ! (vs ! a)) + cw (vs ! a) (vs ! b)"
      using that ab(3) unfolding feasible_def Pc.lf_def by blast
    then show "lab ! b \<le> lab ! a + cw (vs ! a) (vs ! b)" using rp(2) ab by (simp add: n_def)
  qed
  have post_triv: "marks_ok (snd (ix, m)) \<and> length (fst (ix, m)) = N" using pr(5) rp(1) by simp
  have leaf: "R.wf (Call (set vs) d [])" by (rule leaf_wf[OF pr(2) d1 dU])
  show ?case
  proof (cases "gs_loop vs ix k (replicate n 0)")
    case GNeg
    then obtain r' Ls' chs' where g: "r' < k" "passes E cw (set vs) r' Ls' chs'" "Pc.floor_hit" using gl by blast
    have "C.throws (set vs) d0" using g npP fh by (intro C.in_pass[of "set vs" r' Ls' chs']) simp_all
    then show ?thesis using GNeg pot post_triv leaf by (simp add: post_def d_def n_def)
  next
    case (GDone lab)
    have g: "length lab = n" "\<forall>i<n. - 2 * int n \<le> lab ! i \<and> lab ! i \<le> 0" "feasible E cw (set vs) (Pc.lf lab)"
      using gl GDone by simp_all
    have l: "labels_ok vs lab" by (rule pos[OF g(1,2) fpos[OF g(3)]])
    show ?thesis using leaf GDone pot post_triv l by (simp add: post_def d_def n_def)
  next
    case GMore
    obtain Ls chs where pk: "passes E cw (set vs) (C.np (set vs)) Ls chs" "\<forall>r'<C.np (set vs). chs r'"
      using gl GMore npP by auto
    show ?thesis
    proof (cases "n \<le> 16 \<or> d < 2")
      case True
      have "C.throws (set vs) d0" using pk True cardP dP by (intro C.exit) simp_all
      then show ?thesis using GMore True pot post_triv leaf by (simp add: post_def d_def n_def)
    next
      case big: False
      have d2: "2 \<le> d" "16 < n" using big by auto
      have nb: "\<not> (card (set vs) \<le> 16 \<or> C.dP (set vs) d0 < 2)" using big cardP dP by simp
      have Tl: "sum_list (map (\<lambda>v. mass ! v) vs) \<le> 2 ^ L" using vol_list[OF pr(1)] vol_U_le[OF pr(2)] by simp
      have T1: "1 \<le> sum_list (map (\<lambda>v. mass ! v) vs)"
      proof -
        obtain v where v: "v \<in> set vs" using pr(3) by (cases vs) auto
        have "mass ! v \<le> sum_list (map (\<lambda>v. mass ! v) vs)" using v by (simp add: member_le_sum_list)
        then show ?thesis using mass_pos v pr(2) by fastforce
      qed
      have scl: "split_call N st0 to0 eid0 st1 to1 eid1 cst mass L S"
        by unfold_locales (use csr0 csr1 mdeg mlen S L in auto)
      interpret Sp: split_graph N st0 to0 eid0 st1 to1 eid1 cst mass L S vs d E cw
        by unfold_locales (use E0 E1 E0' E1' vsN pr(1) Tl T1 in
          \<open>auto simp: split_ops.P_def split_ops.T_def split_ops.vol_def\<close>)
      have Sp_P: "Sp.P = set vs" by (simp add: Sp.P_def)
      obtain cover m1 where sp: "Sp.split m = (Some cover, m1)"
        using Sp.split_some[OF pr(5) Sp.dvs Sp.PN Sp.Tl Sp.T1] by (cases "Sp.split m") auto
      have si: "marks_ok m1" "\<forall>x \<in> set cover. distinct (fst x)"
        using Sp.split_inv[OF Sp.dvs Sp.PN Sp.Tl Sp.T1 pr(5)] sp by simp_all
      have cok: "Sp.cover_ok d0 U cover"
        by (rule Sp.split_ok[OF pr(5) sp]) (use calls_S in \<open>simp_all add: d_def cardP Sp_P calls_def\<close>)
      have vc: "C.valid_cover (set vs) d0 (map (set \<circ> fst) cover) (map (\<lambda>(_, half). if half then d div 2 else d) cover)"
        using cok unfolding Sp.cover_ok_def Sp_P by simp
      have pcP: "\<forall>x \<in> set cover. set (fst x) \<subseteq> set vs" using vc unfolding C.valid_cover_def by auto
      have pcs: "\<forall>x \<in> set cover. distinct (fst x) \<and> set (fst x) \<subseteq> U" using si(2) pcP pr(2) by blast
      have spl: "R.light_split (set vs) d cs \<or> R.heavy_split (set vs) d cs"
        if "map piece cs = map (set \<circ> fst) cover"
          "\<forall>i<length cover. dpar (cs ! i) \<le> (if snd (cover ! i) then d div 2 else d)" for cs
        using cok that rec_U unfolding Sp.cover_ok_def Sp_P by blast
      define dm where "dm = map (\<lambda>x. Call (set (fst x)) (if snd x then d div 2 else d) []) cover"
      have wf_dm: "R.wf (Call (set vs) d dm)"
      proof (intro R.wf.intros)
        show "set vs \<subseteq> U" "1 \<le> d" "d \<le> 4 * card U" by (rule pr(2), rule d1, rule dU)
        show "dm = [] \<or> 2 \<le> d \<and> set vs \<noteq> {} \<and> (R.light_split (set vs) d dm \<or> R.heavy_split (set vs) d dm)"
          using spl[of dm] d2 pr(3) by (simp add: dm_def comp_def)
        show "\<forall>c\<in>set dm. R.wf c"
          using pcs d2 dU by (auto simp: dm_def intro!: leaf_wf)
      qed
      have IHk: "\<exists>r t s'. potential p (if h then d div 2 else d) s0 = Some (r, t, s')
                  \<and> post p (if h then d div 2 else d) r t s'"
        if x: "(p, h) \<in> set cover" "p \<noteq> []" "pre p (if h then d div 2 else d) s0" for p h s0
      proof (rule less.hyps[OF _ x(3)])
        have "Call (set p) (if h then d div 2 else d) [] \<in> set dm" using x(1) by (force simp: dm_def)
        then have sh: "(8 * R.vol (set p) \<le> 7 * R.vol (set vs) \<and> (if h then d div 2 else d) \<le> d)
            \<or> (R.vol (set p) \<le> R.vol (set vs) \<and> 2 * (if h then d div 2 else d) \<le> d)"
          using R.child_shrinks[OF wf_dm] by fastforce
        show "meas p (if h then d div 2 else d) < meas vs d0"
          using meas_lt[OF pr(1-3), of p d0] pcs x(1) d2 sh by (fastforce simp: R.vol_def d_def n_def)
      qed
      obtain kr s2 where kk: "kids potential d cover (ix, m1) = Some (kr, s2)" "marks_ok (snd s2)"
        "length (fst s2) = N" "kids_post d cover kr"
      proof -
        have kp: "marks_ok (snd (ix, m1))" "length (fst (ix, m1)) = N" using si(1) rp(1) by simp_all
        show ?thesis using kids_ok[OF d2(1) dU IHk pcs kp] that by blast
      qed
      obtain ix2 m2 where s2: "s2 = (ix2, m2)" by (cases s2)
      have pot2: "potential vs d0 s = (case kr of
             KNeg ts \<Rightarrow> Some (NegCycle, Call (set vs) d ts, (ix2, m2))
           | KOk chs ts \<Rightarrow> Some (merge_ctx.merge st0 to0 eid0 cst vs (region vs ix2) chs (128 * S),
               Call (set vs) d ts, (region vs ix2, m2)))"
        using pot GMore big sp kk(1) s2 by (simp add: Let_def)
      have full: "R.wf (Call (set vs) d ts)"
        if shape: "list_all2 (\<lambda>t x. piece t = set (fst x) \<and> dpar t \<le> (if snd x then d div 2 else d)) ts cover"
          and sub: "\<forall>c\<in>set ts. R.wf c" for ts
      proof (intro R.wf.intros)
        show "set vs \<subseteq> U" "1 \<le> d" "d \<le> 4 * card U" by (rule pr(2), rule d1, rule dU)
        have tl: "map piece ts = map (set \<circ> fst) cover"
          "\<forall>i<length cover. dpar (ts ! i) \<le> (if snd (cover ! i) then d div 2 else d)"
          using shape by (simp_all add: list_all2_conv_all_nth list_eq_iff_nth_eq)
        show "ts = [] \<or> 2 \<le> d \<and> set vs \<noteq> {} \<and> (R.light_split (set vs) d ts \<or> R.heavy_split (set vs) d ts)"
          using spl[OF tl] d2 pr(3) by simp
        show "\<forall>c\<in>set ts. R.wf c" by (rule sub)
      qed
      show ?thesis
      proof (cases kr)
        case (KNeg ts)
        obtain i where i: "i < length cover" "fst (cover ! i) \<noteq> []"
          "C.throws (set (fst (cover ! i))) (if snd (cover ! i) then d div 2 else d)"
          using kk(4) KNeg by (auto simp: kids_post_def)
        have "C.throws (set vs) d0"
        proof (rule C.child[OF pk nb vc])
          show "i < length (map (set \<circ> fst) cover)" using i(1) by simp
          show "map (set \<circ> fst) cover ! i \<noteq> {}" using i(1,2) by simp
          show "C.throws (map (set \<circ> fst) cover ! i) (map (\<lambda>(_, half). if half then d div 2 else d) cover ! i)"
            using i(1,3) by (simp add: case_prod_beta)
        qed
        moreover have "R.wf (Call (set vs) d ts)" using kk(4) KNeg full[of ts] by (auto simp: kids_post_def)
        ultimately show ?thesis using pot2 KNeg kk(2,3) s2 by (simp add: post_def d_def n_def)
      next
        case (KOk chs ts)
        have ko: "list_all2 (\<lambda>t x. piece t = set (fst x) \<and> dpar t \<le> (if snd x then d div 2 else d)) ts cover"
          "\<forall>t \<in> set ts. R.wf t" "map fst chs = filter (\<lambda>p. p \<noteq> []) (map fst cover)"
          "\<forall>x \<in> set chs. labels_ok (fst x) (snd x)"
          using kk(4) KOk by (simp_all add: kids_post_def)
        define ix3 where "ix3 = region vs ix2"
        have rp3: "length ix3 = N" "\<And>i. i < length vs \<Longrightarrow> ix3 ! (vs ! i) = i"
          using region_props[OF pr(1) vsN] kk(3) s2 by (simp_all add: ix3_def)
        have chv: "distinct (fst x) \<and> set (fst x) \<subseteq> set vs \<and> fst x \<noteq> []" if "x \<in> set chs" for x
        proof -
          have "fst x \<in> set (map fst chs)" using that by simp
          then have "fst x \<in> set (filter (\<lambda>p. p \<noteq> []) (map fst cover))" using ko(3) by simp
          then obtain y where y: "y \<in> set cover" "fst y = fst x" "fst x \<noteq> []" by auto
          show ?thesis using si(2) pcP y by metis
        qed
        interpret M: merge_graph N st0 to0 eid0 cst vs ix3 chs "128 * S" E cw
        proof unfold_locales
          show "length st0 = Suc N" "sorted st0" "st0 ! N = length to0" "length eid0 = length to0"
            using csr0 by simp_all
          show "\<And>e. e < length to0 \<Longrightarrow> to0 ! e < N \<and> eid0 ! e < length cst" using csr0 by simp
          show "\<And>x e. x < N \<Longrightarrow> e \<in> set (out_edges st0 x) \<Longrightarrow> (x, to0 ! e) \<in> E \<and> cst ! (eid0 ! e) = cw x (to0 ! e)"
            by (rule E0)
          show "\<And>x y. (x, y) \<in> E \<Longrightarrow> x < N \<and> (\<exists>e\<in>set (out_edges st0 x). to0 ! e = y)" by (rule E0')
          show "\<And>x y. (x, y) \<in> E \<Longrightarrow> - 2 \<le> cw x y" by (rule lowc)
          show "distinct vs" "set vs \<subseteq> {..<N}" "length ix3 = N" by (rule pr(1), rule vsN, rule rp3(1))
          show "\<And>i. i < merge_ctx.n vs \<Longrightarrow> ix3 ! (vs ! i) = i" using rp3(2) by (simp add: merge_ctx.n_def)
          show "\<And>j. j < merge_ctx.m chs \<Longrightarrow> length (merge_ctx.cys chs j) = length (merge_ctx.cvs chs j)
              \<and> distinct (merge_ctx.cvs chs j) \<and> set (merge_ctx.cvs chs j) \<subseteq> set vs \<and> merge_ctx.cvs chs j \<noteq> []"
            using chv ko(4) by (auto simp: merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def labels_ok_def)
          show "\<And>j a. j < merge_ctx.m chs \<Longrightarrow> a < length (merge_ctx.cvs chs j)
              \<Longrightarrow> - 2 * int (length (merge_ctx.cvs chs j)) \<le> merge_ctx.cys chs j ! a \<and> merge_ctx.cys chs j ! a \<le> 0"
            using ko(4) by (auto simp: merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def labels_ok_def)
          show "\<And>j a b. j < merge_ctx.m chs \<Longrightarrow> a < length (merge_ctx.cvs chs j) \<Longrightarrow> b < length (merge_ctx.cvs chs j)
              \<Longrightarrow> (merge_ctx.cvs chs j ! a, merge_ctx.cvs chs j ! b) \<in> E
              \<Longrightarrow> merge_ctx.cys chs j ! b \<le> merge_ctx.cys chs j ! a + cw (merge_ctx.cvs chs j ! a) (merge_ctx.cvs chs j ! b)"
            using ko(4) by (auto simp: merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def labels_ok_def)
        qed
        have Mn: "M.n = n" "M.P = set vs" by (simp_all add: M.n_def M.P_def n_def)
        have pot3: "potential vs d0 s = Some (M.merge, Call (set vs) d ts, (ix3, m2))"
          using pot2 KOk by (simp add: ix3_def)
        note tree = full[OF ko(1,2)]
        show ?thesis
        proof (cases M.merge)
          case (Return lab)
          note mv = M.merge_valid(1)[OF _ Return, unfolded Mn]
          have lab: "labels_ok vs lab"
          proof (rule pos)
            show "length lab = n" "\<forall>i<n. - 2 * int n \<le> lab ! i \<and> lab ! i \<le> 0" using mv n1 by simp_all
            show "\<forall>a<n. \<forall>b<n. (vs ! a, vs ! b) \<in> E \<longrightarrow> lab ! b \<le> lab ! a + cw (vs ! a) (vs ! b)"
            proof (intro allI impI)
              fix a b assume ab: "a < n" "b < n" "(vs ! a, vs ! b) \<in> E"
              have "vs ! a \<in> set vs" "vs ! b \<in> set vs" using ab by (simp_all add: n_def)
              then have "lab ! (ix3 ! (vs ! b)) \<le> lab ! (ix3 ! (vs ! a)) + cw (vs ! a) (vs ! b)"
                using mv n1 ab(3) unfolding feasible_def M.lf_def Mn by blast
              then show "lab ! b \<le> lab ! a + cw (vs ! a) (vs ! b)" using rp3(2) ab by (simp add: n_def)
            qed
          qed
          show ?thesis using tree pot3 Return kk(2) s2 rp3(1) lab by (simp add: post_def d_def n_def)
        next
          case NegCycle
          have cs': "M.cs' = nonempty (map (set \<circ> fst) cover)"
          proof -
            have "M.cs' = map (set \<circ> fst) chs"
              by (rule nth_equalityI) (simp_all add: M.cs'_def M.cvs_def M.m_def)
            also have "\<dots> = map set (map fst chs)" by simp
            also have "\<dots> = nonempty (map (set \<circ> fst) cover)"
              unfolding ko(3) filter_set nonempty_def by (simp add: comp_def)
            finally show ?thesis .
          qed
          have cap: "min (Suc (128 * S)) M.n = C.cap (set vs)" by (simp add: C.cap_def C.B_def cardP Mn)
          have mv2: "M.below_floor \<or> (\<exists>L M'. rounds E cw M.P M.cs' (min (Suc (128 * S)) M.n) L M'
                \<and> (\<forall>r<min (Suc (128 * S)) M.n. \<exists>v\<in>M.P. L (Suc r) v \<noteq> M' r v))"
            using M.merge_valid(2)[OF _ NegCycle] n1 Mn by simp
          have "C.throws (set vs) d0"
            using mv2
          proof (elim disjE)
            assume "M.below_floor"
            then show ?thesis using M.below_floor_iff Mn
              by (intro C.merge_floor[OF pk nb vc]) (simp add: C.floor_hit_def)
          next
            assume "\<exists>L M'. rounds E cw M.P M.cs' (min (Suc (128 * S)) M.n) L M'
                \<and> (\<forall>r<min (Suc (128 * S)) M.n. \<exists>v\<in>M.P. L (Suc r) v \<noteq> M' r v)"
            then obtain L' M' where r: "rounds E cw M.P M.cs' (min (Suc (128 * S)) M.n) L' M'"
              "\<forall>r<min (Suc (128 * S)) M.n. \<exists>v\<in>M.P. L' (Suc r) v \<noteq> M' r v" by blast
            have r': "rounds E cw (set vs) (nonempty (map (set \<circ> fst) cover)) (C.cap (set vs)) L' M'"
              using r(1) unfolding cs' cap Mn(2) .
            have c': "\<forall>r<C.cap (set vs). \<exists>v\<in>set vs. L' (Suc r) v \<noteq> M' r v"
              using r(2) unfolding cap Mn(2) .
            show ?thesis by (rule C.merge_cap[OF pk nb vc r' c'])
          qed
          then show ?thesis using tree pot3 NegCycle kk(2) s2 rp3(1) by (simp add: post_def d_def n_def)
        qed
      qed
    qed
  qed
qed

text \<open>
  At the root, with every cycle costing at least its length (\<open>restricted\<close>, which the scaled
  costs have), \<open>never_throws\<close> rules the throw out: the call returns feasible labels.
\<close>

corollary potential_root:
  assumes R: "restricted E cw" and vs: "distinct vs" "set vs = U" "vs \<noteq> []"
    and s: "marks_ok m" "length ix = N"
  shows "\<exists>lab t s'. potential vs (4 * length vs) (ix, m) = Some (Return lab, t, s') \<and> labels_ok vs lab
    \<and> recursion.wf U (\<lambda>v. mass ! v) L t \<and> piece t = U \<and> marks_ok (snd s') \<and> length (fst s') = N"
proof -
  interpret C: calls E cw S by (rule calls_S)
  have "pre vs (4 * length vs) (ix, m)" using vs s by (cases vs) (auto simp: pre_def)
  then obtain r t s' where r: "potential vs (4 * length vs) (ix, m) = Some (r, t, s')"
    "post vs (4 * length vs) r t s'" using potential_correct by blast
  have cP: "card (set vs) = length vs" using vs(1) by (simp add: distinct_card)
  have nt: "\<not> C.throws (set vs) (4 * length vs)"
  proof
    assume th: "C.throws (set vs) (4 * length vs)"
    have ci: "call_inv E cw (set vs) (C.dP (set vs) (4 * length vs))"
      unfolding call_inv_def C.dP_def cP by (intro disjI2) linarith
    have l1: "1 \<le> length vs" using vs(3) by (cases vs) auto
    show False
      by (rule C.never_throws[OF th R _ _ _ _ ci]) (use lowc vs l1 in \<open>auto simp: C.dP_def\<close>)
  qed
  show ?thesis
  proof (cases r)
    case NegCycle then show ?thesis using r(2) nt by (simp add: post_def)
  next
    case (Return lab) then show ?thesis using r vs(2) by (auto simp: post_def)
  qed
qed

end

end
