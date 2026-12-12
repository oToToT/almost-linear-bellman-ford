section \<open>Integer peeling around stored centers\<close>
theory Peeling imports Staged_Merge "Mikan_Math.Shell_Model" begin

text \<open>A stage uses t bits of mass deficit. Its test ball has
  mass at least M/2^t. The first small shell then occurs within 100L
  trials, independent of t, including the effects of rounding.\<close>

definition peel_test where
  "peel_test L t (s::nat \<Rightarrow> nat) i \<longleftrightarrow> s (Suc i)-s i \<le> s i*t div (48*L)"

definition peel_radius where
  "peel_radius L t s = List.find (peel_test L t s) [0..<100*L]"

lemma peel_radius_found:
  fixes M L t :: nat and s :: "nat \<Rightarrow> nat"
  assumes t: "0<t" "t\<le>L" and start: "0<s 0" "M\<le>2^t*s 0"
    and mono: "\<And>i. s i \<le> s (Suc i)" and bound: "\<And>i. s i \<le> M"
  shows "\<exists>i<100*L. peel_radius L t s=Some i \<and> peel_test L t s i"
proof -
  let ?m = "Suc ((48*L) div t)"
  let ?k = "Suc t*?m"
  have d: "(48*L) div t*t \<le> 48*L" by simp
  have "t*?m = t+(48*L div t)*t" by (simp add: mult.commute)
  then have one: "t*?m \<le> 49*L" using d t by linarith
  have "1*?m \<le> t*?m" by (rule mult_le_mono1) (use t in simp)
  then have room: "?k \<le> 100*L" using one by (simp only: mult_1_left mult_Suc; linarith)
  have den: "48*L \<le> ?m*t" using div_less_iff_less_mult[of t "48*L" ?m] t(1) by simp
  have exists: "\<exists>i<100*L. peel_test L t s i"
  proof (rule ccontr)
    assume no: "\<not>(\<exists>i<100*L. peel_test L t s i)"
    have step: "s i + (s i+?m-1) div ?m \<le> s (Suc i)" if i: "i<?k" for i
    proof -
      let ?g = "s (Suc i)-s i"
      have "i<100*L" using i room by linarith
      then have "\<not>peel_test L t s i" using no by blast
      then have "s i*t div (48*L) < ?g" by (simp add: peel_test_def)
      then have "s i*t < ?g*(48*L)" using t by (simp add: div_less_iff_less_mult)
      also have "\<dots> \<le> (?g*?m)*t" unfolding mult.assoc by (intro mult_le_mono2 den)
      finally have "s i \<le> ?g*?m" using t(1) by simp
      then have "s i+?m-1 < Suc ?g*?m" by simp
      then have "(s i+?m-1) div ?m \<le> ?g" by (simp flip: less_Suc_eq_le add: div_less_iff_less_mult)
      then show ?thesis using mono[of i] by linarith
    qed
    have exact: "?k div ?m = Suc t" by (rule nonzero_mult_div_cancel_right) simp
    have "2^(Suc t)*s 0 \<le> s ?k"
      using shells.doubling[where k="?k" and m="?m" and s=s, OF _ step] by (simp only: exact; simp)
    then have "(2::nat)^(Suc t)*s 0 \<le> 2^t*s 0" using bound[of ?k] start(2) by linarith
    then show False using start(1) by simp
  qed
  then obtain i where res: "peel_radius L t s=Some i"
    unfolding peel_radius_def by (cases "List.find (peel_test L t s) [0..<100*L]") (auto simp: find_None_iff)
  have "i<100*L \<and> peel_test L t s i" using res by (auto simp: peel_radius_def dest: find_Some_iff[THEN iffD1])
  then show ?thesis using res by blast
qed

fun disjoint_cores where
  "disjoint_cores [] = True"
| "disjoint_cores (A#As) = (A \<inter> \<Union>(set As) = {} \<and> disjoint_cores As)"

fun peel_centers where
  "peel_centers pick_core ball U [] = (U, [])"
| "peel_centers pick_core ball U (c#cs) = (case pick_core U c of None \<Rightarrow> peel_centers pick_core ball U cs
     | Some i \<Rightarrow> (let core=U \<inter> ball c i; pad=U \<inter> ball c (Suc i);
        (R,ps)=peel_centers pick_core ball (U-core) cs in (R,(c,core,pad)#ps)))"

locale peel_stage =
  fixes X :: "'v set" and mass :: "'v \<Rightarrow> nat" and ball :: "'c \<Rightarrow> nat \<Rightarrow> 'v set"
    and L t :: nat
  assumes finite_X: "finite X" and positive: "0 < sum mass X" and t: "0<t" "t\<le>L"
    and nested: "\<And>c i j. i\<le>j \<Longrightarrow> ball c i \<subseteq> ball c j"
begin

abbreviation "bmass U c i \<equiv> sum mass (U \<inter> ball c i)"
abbreviation "test_mass \<equiv> sum mass X"

definition pick_core where
  "pick_core U c = (if 2^t*bmass U c 0 < test_mass then None
    else peel_radius L t (bmass U c))"

definition peel where "peel = peel_centers pick_core ball"

lemma peel_eqs[simp]:
  "peel U [] = (U, [])"
  "peel U (c#cs) = (case pick_core U c of None \<Rightarrow> peel U cs
     | Some i \<Rightarrow> (let core=U \<inter> ball c i; pad=U \<inter> ball c (Suc i);
        (R,ps)=peel (U-core) cs in (R,(c,core,pad)#ps)))"
  by (simp_all only: peel_def peel_centers.simps)

lemma pick_spec:
  assumes U: "U\<subseteq>X"
  shows "(pick_core U c = None) = (2^t*bmass U c 0 < test_mass)"
    "\<And>i. pick_core U c = Some i \<Longrightarrow> i<100*L \<and>
      bmass U c (Suc i)-bmass U c i \<le> bmass U c i*t div (48*L)"
proof -
  have f: "finite U" using U finite_X finite_subset by blast
  have mono: "bmass U c i \<le> bmass U c (Suc i)" for i
    by (rule sum_mono2) (use f nested[of i "Suc i" c] in auto)
  have bound: "bmass U c i \<le> test_mass" for i by (rule sum_mono2) (use finite_X U in auto)
  have found: "\<exists>i<100*L. peel_radius L t (bmass U c) = Some i \<and> peel_test L t (bmass U c) i"
    if big: "\<not> 2^t*bmass U c 0 < test_mass"
  proof (rule peel_radius_found[where s="bmass U c" and M=test_mass and t=t and L=L, OF t _ _ mono bound])
    show "0 < bmass U c 0" using big positive by (cases "bmass U c 0=0") auto
    show "test_mass \<le> 2^t*bmass U c 0" using big by simp
  qed
  show "(pick_core U c = None) = (2^t*bmass U c 0 < test_mass)"
    using found by (auto simp: pick_core_def)
  show "\<And>i. pick_core U c = Some i \<Longrightarrow> i<100*L \<and>
      bmass U c (Suc i)-bmass U c i \<le> bmass U c i*t div (48*L)"
    using found by (auto simp: pick_core_def peel_test_def split: if_splits)
qed

lemma peel_properties:
  assumes U: "U\<subseteq>X" and run: "peel U cs=(R,ps)"
  shows "R \<subseteq> U \<and> (\<forall>c\<in>set cs. 2^t*bmass R c 0 \<le> test_mass) \<and>
    R \<union> \<Union>(set (map (fst o snd) ps))=U \<and>
    (\<forall>(c,A,B)\<in>set ps. c\<in>set cs \<and> A\<subseteq>B \<and> B\<subseteq>U \<and> B\<subseteq>ball c (100*L) \<and>
        sum mass B-sum mass A \<le> sum mass A*t div (48*L))"
  using U run
proof (induction cs arbitrary: U R ps)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  show ?case
  proof (cases "pick_core U c")
    case None
    have rec: "peel U cs=(R,ps)" using Cons.prems None by simp
    note ih = Cons.IH[OF Cons.prems(1) rec]
    have m: "bmass R c 0 \<le> bmass U c 0"
      by (rule sum_mono2) (use finite_subset[OF Cons.prems(1) finite_X] ih in auto)
    have "2^t*bmass R c 0 \<le> test_mass" using mult_le_mono2[OF m, of "2^t"]
      pick_spec(1)[OF Cons.prems(1), of c] None by linarith
    then show ?thesis using ih by (auto split: prod.splits)
  next
    case (Some i)
    let ?A = "U \<inter> ball c i"
    let ?B = "U \<inter> ball c (Suc i)"
    obtain qs where rec: "peel (U-?A) cs=(R,qs)" and ps: "ps=(c,?A,?B)#qs"
      using Some Cons.prems(2) by (auto simp: Let_def split: prod.splits)
    have U': "U-?A \<subseteq> X" using Cons.prems by blast
    note ih = Cons.IH[OF U' rec]
    have ab: "?A \<subseteq> ?B" using nested[of i "Suc i" c] by auto
    have empty: "R \<inter> ball c 0={}" using nested[of 0 i c] ih by auto
    have budget: "sum mass ?B-sum mass ?A \<le> sum mass ?A*t div (48*L)"
      using pick_spec(2)[OF Cons.prems(1) Some] by simp
    have rad: "Suc i \<le> 100*L" using pick_spec(2)[OF Cons.prems(1) Some] by simp
    show ?thesis using ih ab empty budget nested[OF rad, of c] by (auto simp: ps)
  qed
qed

lemma peel_entropy:
  assumes U: "U\<subseteq>X" and run: "peel U cs=(R,ps)" and picked: "(c,A,B)\<in>set ps"
    and prev: "\<And>k. k\<in>set cs \<Longrightarrow> 2^h*bmass U k (100*L) \<le> test_mass" and stage: "t=2*h"
  shows "(sum mass B-sum mass A)*(24*L) \<le> sum mass A*(bits (test_mass div sum mass A)-1)"
proof -
  let ?a = "sum mass A"
  let ?g = "sum mass B-?a"
  have in_cs: "c\<in>set cs" and core: "A\<subseteq>U\<inter>ball c (100*L)" and gain: "?g\<le>?a*t div (48*L)"
    using peel_properties[OF U run] picked by fastforce+
  have g: "?g*(48*L) \<le> ?a*t" using gain t by (simp add: less_eq_div_iff_mult_less_eq)
  have bound: "?g*(24*L) \<le> ?a*h" using g stage by (simp add: algebra_simps)
  show ?thesis
  proof (cases "?a=0")
    case True then show ?thesis using bound by simp
  next
    case False
    have "?a \<le> bmass U c (100*L)" by (rule sum_mono2) (use core finite_subset[OF U finite_X] in auto)
    from mult_le_mono2[OF this, of "2^h"] prev[OF in_cs] have "2^h*?a \<le> test_mass" by linarith
    then have "2^h \<le> test_mass div ?a" using False by (simp add: less_eq_div_iff_mult_less_eq)
    then have "(2::nat)^h < 2^bits (test_mass div ?a)" using less_two_power_bits[of "test_mass div ?a"] by linarith
    then have "h \<le> bits (test_mass div ?a)-1" by (simp add: power_strict_increasing_iff)
    from mult_le_mono2[OF this, of ?a] bound show ?thesis by linarith
  qed
qed

lemma peel_disjoint:
  assumes "U\<subseteq>X" "peel U cs=(R,ps)"
  shows "disjoint_cores (map (fst o snd) ps @ [R])"
  using assms
proof (induction cs arbitrary: U R ps)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  show ?case
  proof (cases "pick_core U c")
    case None then show ?thesis using Cons by simp
  next
    case (Some i)
    let ?A = "U \<inter> ball c i"
    obtain qs where rec: "peel (U-?A) cs=(R,qs)" and ps: "ps=(c,?A,U \<inter> ball c (Suc i))#qs"
      using Some Cons.prems(2) by (auto simp: Let_def split: prod.splits)
    have U': "U-?A \<subseteq> X" using Cons.prems by blast
    have tail: "disjoint_cores (map (fst o snd) qs @ [R])" by (rule Cons.IH[OF U' rec])
    have union: "R \<union> \<Union>(set (map (fst o snd) qs)) = U-?A" using peel_properties[OF U' rec] by blast
    show ?thesis using union tail by (auto simp: ps comp_def)
  qed
qed

end

text \<open>If a new compact piece meets a previous compact piece, the entire
  new piece lies in both six-radius balls around the old center. This is
  the step that makes the restart count depend on the mass cutoff.\<close>

locale directed_balls =
  fixes reaches_in :: "'v \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool"
  assumes compose: "\<And>x y z a b. reaches_in x a y \<Longrightarrow> reaches_in y b z \<Longrightarrow> reaches_in x (a+b) z"
begin

definition compact_at where
  "compact_at D s A \<longleftrightarrow> (\<forall>v\<in>A. reaches_in s (2*D) v \<and> reaches_in v (2*D) s)"

lemma compact_meeting:
  assumes old: "compact_at D a A" and new: "compact_at D b B" and meet: "A\<inter>B \<noteq> {}"
  shows "\<forall>y\<in>B. reaches_in a (6*D) y \<and> reaches_in y (6*D) a"
proof -
  obtain x where x: "x\<in>A" "x\<in>B" using meet by blast
  have hops: "reaches_in a (2*D) x" "reaches_in x (2*D) a" "reaches_in b (2*D) x" "reaches_in x (2*D) b"
    using x old new by (auto simp: compact_at_def)
  have len: "(2*D+2*D)+2*D=6*D" by arith
  show ?thesis
  proof (intro ballI conjI)
    fix y assume "y\<in>B"
    then have "reaches_in b (2*D) y" using new by (simp add: compact_at_def)
    then have "reaches_in a ((2*D+2*D)+2*D) y" by (rule compose[OF compose[OF hops(1,4)]])
    then show "reaches_in a (6*D) y" by (simp only: len)
  next
    fix y assume "y\<in>B"
    then have "reaches_in y (2*D) b" using new by (simp add: compact_at_def)
    from compose[OF this hops(3)] hops(2) have "reaches_in y ((2*D+2*D)+2*D) a" by (rule compose)
    then show "reaches_in y (6*D) a" by (simp only: len)
  qed
qed

theorem residual_disjoint:
  fixes mass :: "'v \<Rightarrow> nat"
  assumes old: "compact_at D a A" and new: "compact_at D b B"
    and res: "B\<subseteq>R" "finite R" and big: "M<2^t*sum mass B"
    and cap: "2^t*sum mass (R\<inter>{y. if outward then reaches_in a (6*D) y else reaches_in y (6*D) a}) \<le> M"
  shows "A\<inter>B={}"
proof (rule ccontr)
  assume "\<not> A\<inter>B={}"
  then have "B\<subseteq>R\<inter>{y. if outward then reaches_in a (6*D) y else reaches_in y (6*D) a}"
    using compact_meeting[OF old new] res(1) by auto
  then have "sum mass B \<le> sum mass (R\<inter>{y. if outward then reaches_in a (6*D) y else reaches_in y (6*D) a})"
    by (intro sum_mono2) (use res(2) in auto)
  from mult_le_mono2[OF this, of "2^t"] cap big show False by linarith
qed

end

definition walk_radius where
  "walk_radius E c X x r y \<longleftrightarrow> (\<exists>p. Correctness.walk E p \<and> set p\<subseteq>X
    \<and> hd p=x \<and> last p=y \<and> posc c p \<le> r)"

lemma walk_radius_directed: "directed_balls (walk_radius E c X)"
proof
  fix x y z a b
  assume xy: "walk_radius E c X x a y" and yz: "walk_radius E c X y b z"
  obtain p where p: "Correctness.walk E p" "set p\<subseteq>X" "hd p=x" "last p=y" "posc c p\<le>a"
    using xy unfolding walk_radius_def by blast
  obtain q where q: "Correctness.walk E q" "set q\<subseteq>X" "hd q=y" "last q=z" "posc c q\<le>b"
    using yz unfolding walk_radius_def by blast
  obtain ps where ps: "p=ps@[y]" using p(1,4) by (cases p rule: rev_cases) auto
  obtain qs where qs: "q=y#qs" using q(1,3) by (cases q) auto
  have steps: "posc c (ps@y#qs) \<le> a+b" by (subst posc_append, rule add_mono) (use p(5) q(5) in \<open>simp_all only: ps qs\<close>)
  have path: "Correctness.walk E (ps@y#qs)" by (subst walk_append) (use p(1) q(1) in \<open>simp only: ps qs\<close>)
  have head: "hd (ps@y#qs)=x" using p(3) ps by (cases ps) auto
  have endpt: "last (ps@y#qs)=z" using q(4) qs by simp
  show "walk_radius E c X x (a+b) z" unfolding walk_radius_def
    using p(2) q(2) ps qs steps path head endpt by (intro exI[of _ "ps@y#qs"]) auto
qed

lemma core_mass_total:
  fixes mass :: "'a \<Rightarrow> nat"
  assumes finite: "finite X" and inside: "\<Union>(set As) \<subseteq> X" and disj: "disjoint_cores As"
  shows "sum_list (map (sum mass) As) = sum mass (\<Union>(set As))"
  using inside disj
proof (induction As)
  case (Cons A As)
  have small: "A\<subseteq>X" "\<Union>(set As)\<subseteq>X" using Cons.prems by auto
  have fs: "finite A" "finite (\<Union>(set As))" using small finite by (auto intro: finite_subset)
  show ?case using Cons.IH[OF small(2)] Cons.prems fs by (simp add: sum.union_disjoint)
qed simp

theorem restart_count:
  fixes mass :: "'a \<Rightarrow> nat"
  assumes finite: "finite X" and M: "M=sum mass X" "0<M"
    and inside: "\<Union>(set As)\<subseteq>X" and disj: "disjoint_cores As"
    and big: "\<And>A. A\<in>set As \<Longrightarrow> M < 2^t*sum mass A"
  shows "length As < 2^t"
proof (cases "As=[]")
  case True then show ?thesis by simp
next
  case False
  have min: "length As * Suc M \<le> 2^t*sum_list (map (sum mass) As)"
    using big
  proof (induction As)
    case Nil show ?case by simp
  next
    case (Cons A As)
    have head: "Suc M \<le> 2^t*sum mass A" using Cons.prems[of A] by simp
    have tail: "length As * Suc M \<le> 2^t*sum_list (map (sum mass) As)"
      by (rule Cons.IH) (use Cons.prems in auto)
    show ?case using add_mono[OF head tail] by (simp only: length_Cons mult_Suc list.map sum_list.Cons distrib_left)
  qed
  have mass: "sum_list (map (sum mass) As) \<le> M" unfolding M(1) core_mass_total[OF finite inside disj]
    by (rule sum_mono2) (use finite inside in auto)
  have "length As * M < length As * Suc M" using False by simp
  also have "\<dots> \<le> 2^t*sum_list (map (sum mass) As)" by (rule min)
  also have "\<dots> \<le> 2^t*M" by (rule mult_le_mono2[OF mass])
  finally show ?thesis using M(2) by simp
qed

end
