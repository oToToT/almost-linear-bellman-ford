section \<open>Directed padding of the computed peeling stages\<close>
theory Peel_Padding imports Peeling begin

definition oriented_ball where
  "oriented_ball E c X s outward r = {v\<in>X.
    if outward then walk_radius E c X s r v else walk_radius E c X v r s}"

lemma ball_contains_center:
  assumes "s\<in>X"
  shows "s\<in>oriented_ball E c X s outward r"
proof -
  have "walk_radius E c X s r s" unfolding walk_radius_def by (intro exI[of _ "[s]"]) (use assms in simp)
  then show ?thesis using assms by (simp add: oriented_ball_def)
qed

lemma radius_mono:
  "walk_radius E c X x a y \<Longrightarrow> a\<le>b \<Longrightarrow> walk_radius E c X x b y"
  unfolding walk_radius_def by fastforce

lemma oriented_split:
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and s :: "'v" and outward :: bool
  assumes U: "U\<subseteq>X" and r: "r\<le>r'" "r+w\<le>Suc r'"
  defines "A \<equiv> U\<inter>oriented_ball E c X s outward r"
    and "B \<equiv> U\<inter>oriented_ball E c X s outward r'"
  shows "if outward then padded_split E c w U B (U-A) else padded_split E c w U (U-A) B"
proof -
  interpret D: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  have ab: "A\<subseteq>B" unfolding A_def B_def oriented_ball_def using radius_mono[OF _ r(1)] by auto
  have part: "B\<union>(U-A)=U" using ab A_def B_def by blast
  have path: "walk_radius E c X (hd Q) (posc c Q) (last Q)"
    if q: "Correctness.walk E Q" "set Q\<subseteq>U" for Q
    unfolding walk_radius_def by (intro exI[of _ Q]) (use q U in blast)
  have width: "r+h\<le>r'" if "h<w" for h using r(2) that by arith
  show ?thesis
  proof (cases outward)
    case True
    have cross: "w \<le> posc c Q" if q: "Correctness.walk E Q" "set Q\<subseteq>U"
      "hd Q\<in>B-(U-A)" "last Q\<in>(U-A)-B" for Q
    proof (rule ccontr)
      assume bad: "\<not>w \<le> posc c Q"
      have start: "walk_radius E c X s r (hd Q)" using q(3) by (auto simp: A_def B_def oriented_ball_def True)
      have "walk_radius E c X s r' (last Q)" by (rule radius_mono[OF D.compose[OF start path[OF q(1,2)]] width]) (use bad in simp)
      then show False using q(4) U by (auto simp: B_def oriented_ball_def True)
    qed
    then show ?thesis using True part by (auto simp: padded_split_def)
  next
    case False
    have cross: "w \<le> posc c Q" if q: "Correctness.walk E Q" "set Q\<subseteq>U"
      "hd Q\<in>(U-A)-B" "last Q\<in>B-(U-A)" for Q
    proof (rule ccontr)
      assume bad: "\<not>w \<le> posc c Q"
      have finish: "walk_radius E c X (last Q) r s" using q(4) by (auto simp: A_def B_def oriented_ball_def False)
      have len: "posc c Q+r\<le>r'" using width[of "posc c Q"] bad by arith
      have "walk_radius E c X (hd Q) r' s" by (rule radius_mono[OF D.compose[OF path[OF q(1,2)] finish] len])
      then show False using q(3) U by (auto simp: B_def oriented_ball_def False)
    qed
    then show ?thesis using False part by (auto simp: padded_split_def sup_commute)
  qed
qed

text \<open>The local heavy divider first takes the outward split and then
  splits its pad inward. Its middle child retains the center needed by a
  residual restart. All balls use the same ambient graph.\<close>

lemma heavy_padded_division:
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int" and s :: "'v" and X :: "'v set"
  assumes widths: "ro\<le>po" "ro+w\<le>Suc po" "ri\<le>pin" "ri+w\<le>Suc pin"
    and radii: "po\<le>2*D" "pin\<le>2*D"
  defines "ocore \<equiv> oriented_ball E c X s True ro" and "opad \<equiv> oriented_ball E c X s True po"
    and "icore \<equiv> oriented_ball E c X s False ri" and "ipad \<equiv> oriented_ball E c X s False pin"
  shows "padded_refinement E c w X [opad-icore,opad\<inter>ipad,X-ocore]"
    "directed_balls.compact_at (walk_radius E c X) D s (opad\<inter>ipad)"
proof -
  have subs: "ocore\<subseteq>X" "opad\<subseteq>X" "icore\<subseteq>X" "ipad\<subseteq>X" by (auto simp: ocore_def opad_def icore_def ipad_def oriented_ball_def)
  have out: "padded_split E c w X opad (X-ocore)"
    using oriented_split[where s=s and c=c and E=E and outward=True, OF subset_refl[of X] widths(1,2)]
    subs by (simp add: opad_def ocore_def inf_absorb2)
  have diff: "opad-(opad\<inter>oriented_ball E c X s False ri) = opad-icore" unfolding icore_def by blast
  have inward: "padded_split E c w opad (opad-icore) (opad\<inter>ipad)"
    using oriented_split[where s=s and c=c and E=E and outward=False, OF subs(2) widths(3,4)]
    by (simp add: ipad_def diff)
  have splitB: "padded_refinement E c w opad [opad-icore,opad\<inter>ipad]"
    using padded_refinement.split[OF inward padded_refinement.leaf padded_refinement.leaf] by simp
  show "padded_refinement E c w X [opad-icore,opad\<inter>ipad,X-ocore]"
    using padded_refinement.split[OF out splitB padded_refinement.leaf] by simp
  interpret balls: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  show "balls.compact_at D s (opad\<inter>ipad)" unfolding balls.compact_at_def opad_def ipad_def oriented_ball_def
    using radius_mono[OF _ radii(1)] radius_mono[OF _ radii(2)] by auto
qed

fun peel_order where
  "peel_order out R [] = [R]"
| "peel_order out R ((p,A,B)#ps) =
     (if out p then B#peel_order out R ps else peel_order out R ps@[B])"

context peel_stage
begin

theorem peel_padded:
  fixes E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int"
  assumes U: "U\<subseteq>X" and run: "peel U cs=(R,ps)"
    and balls: "\<And>p i. ball p i = oriented_ball E c X (src p) (out p) (rad p i)"
    and width: "\<And>p i. i<100*L \<Longrightarrow> rad p i\<le>rad p (Suc i)"
      "\<And>p i. i<100*L \<Longrightarrow> rad p i+w\<le>Suc (rad p (Suc i))"
  shows "padded_refinement E c w U (peel_order out R ps)"
  using U run
proof (induction cs arbitrary: U R ps)
  case Nil then show ?case by (simp add: padded_refinement.leaf)
next
  case (Cons p cs)
  show ?case
  proof (cases "pick_core U p")
    case None then show ?thesis using Cons by simp
  next
    case (Some i)
    let ?A = "U\<inter>ball p i"
    let ?B = "U\<inter>ball p (Suc i)"
    obtain qs where rec: "peel (U-?A) cs=(R,qs)" and ps: "ps=(p,?A,?B)#qs"
      using Cons.prems(2) Some by (auto simp: Let_def split: prod.splits)
    have i: "i<100*L" using pick_spec(2)[OF Cons.prems(1) Some] by simp
    have rest: "padded_refinement E c w (U-?A) (peel_order out R qs)"
      by (rule Cons.IH[OF _ rec]) (use Cons.prems(1) in blast)
    have leaf: "padded_refinement E c w ?B [?B]" by (rule padded_refinement.leaf)
    have cut: "if out p then padded_split E c w U ?B (U-?A) else padded_split E c w U (U-?A) ?B"
      unfolding balls by (rule oriented_split[OF Cons.prems(1) width(1)[OF i] width(2)[OF i]])
    show ?thesis using cut padded_refinement.split[OF _ leaf rest] padded_refinement.split[OF _ rest leaf]
      by (cases "out p") (simp_all add: ps)
  qed
qed

end

end
