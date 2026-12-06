section \<open>Discovering padded cuts by scanning adjacency rows\<close>
theory Ordered_Cuts imports Staged_Merge begin

text \<open>Each row supplies its furthest cheap head. Before visiting a row,
  high is the furthest such head seen so far. A cut is indexed by the
  first vertex on its right, including the boundary after the last row.\<close>

fun scan_cuts :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "scan_cuts i high [] = []"
| "scan_cuts i high (r#rs) =
     (let h = max high r in (if h \<le> i then [Suc i] else []) @ scan_cuts (Suc i) h rs)"

lemma scan_cuts_exact:
  "z \<in> set (scan_cuts i high rs) \<longleftrightarrow>
     i < z \<and> z \<le> i+length rs \<and> high < z \<and> (\<forall>k<z-i. rs!k < z)"
proof (induction rs arbitrary: i high z)
  case Nil then show ?case by simp
next
  case (Cons r rs)
  have pref: "(\<forall>k<z-i. (r#rs)!k < z) \<longleftrightarrow> r<z \<and> (\<forall>j<z-Suc i. rs!j<z)"
    if "i<z" for i
  proof
    assume h: "\<forall>k<z-i. (r#rs)!k < z"
    have "r<z" using h[rule_format, of 0] that by simp
    moreover have "rs!j<z" if "j<z-Suc i" for j
      using h[rule_format, of "Suc j"] that by simp
    ultimately show "r<z \<and> (\<forall>j<z-Suc i. rs!j<z)" by blast
  next
    assume h: "r<z \<and> (\<forall>j<z-Suc i. rs!j<z)"
    show "\<forall>k<z-i. (r#rs)!k < z"
    proof (intro allI impI)
      fix k assume k: "k<z-i"
      show "(r#rs)!k < z"
      proof (cases k)
        case (Suc j)
        then have "j<z-Suc i" using k by arith
        then show ?thesis using h Suc by simp
      qed (use h in simp)
    qed
  qed
  show ?case using pref[of i] by (cases "z=Suc i") (auto simp: Cons.IH Let_def split: if_splits)
qed

fun furthest_cheap :: "(nat \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "furthest_cheap c t [] high = high"
| "furthest_cheap c t (y#ys) high = furthest_cheap c t ys (if nat (c y)<t then max high y else high)"

lemma cheap_head_bound:
  "high \<le> furthest_cheap c t ys high \<and> (\<forall>y\<in>set ys. nat (c y)<t \<longrightarrow> y \<le> furthest_cheap c t ys high)"
proof (induction ys arbitrary: high)
  case Nil then show ?case by simp
next
  case (Cons a ys)
  show ?case using Cons.IH[of "max high a"] Cons.IH[of high]
    by (cases "nat (c a)<t") auto
qed

definition row_ends where
  "row_ends rows c t = map (\<lambda>x. furthest_cheap (c x) t (rows!x) x) [0..<length rows]"

definition block_rank :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "block_rank cuts x = length (filter (\<lambda>z. z\<le>x) cuts)"

lemma block_rank_ascends:
  "block_rank cuts x < block_rank cuts y \<Longrightarrow> \<exists>z\<in>set cuts. x < z \<and> z \<le> y"
  unfolding block_rank_def by (induction cuts) (auto split: if_splits)

lemma scan_cuts_increasing: "sorted_wrt (<) (scan_cuts i high rs)"
proof (induction rs arbitrary: i high)
  case (Cons r rs)
  have "\<forall>z\<in>set (scan_cuts (Suc i) (max high r) rs). Suc i<z" using scan_cuts_exact by blast
  then show ?case using Cons.IH by (simp add: Let_def)
qed simp

lemma rank_at_cut:
  "sorted_wrt (<) cuts \<Longrightarrow> i<length cuts \<Longrightarrow> block_rank cuts (cuts!i) = Suc i"
proof (induction cuts arbitrary: i)
  case (Cons a cs)
  then have above: "\<forall>x\<in>set cs. a<x" and ord: "sorted_wrt (<) cs" by simp_all
  show ?case
  proof (cases i)
    case 0
    have "filter (\<lambda>x. x\<le>a) cs = []" using above by (auto simp: filter_empty_conv)
    then show ?thesis by (simp add: 0 block_rank_def)
  next
    case (Suc k)
    have inrange: "k<length cs" using Cons.prems Suc by simp
    have "a<cs!k" using nth_mem[OF inrange] above by simp
    then show ?thesis using Cons.IH[OF ord inrange] by (simp add: Suc block_rank_def)
  qed
qed simp

lemma nonempty_blocks:
  assumes pos: "0<n" and sorted: "sorted_wrt (<) cuts"
    and interior: "\<And>z. z\<in>set cuts \<Longrightarrow> 0<z \<and> z<n" and j: "j\<le>length cuts"
  shows "\<exists>x<n. block_rank cuts x=j"
proof (cases j)
  case 0
  have "filter (\<lambda>x. x\<le>0) cuts=[]" using interior by (auto simp: filter_empty_conv)
  then show ?thesis using pos by (intro exI[of _ 0]) (simp add: 0 block_rank_def)
next
  case (Suc k)
  have ix: "k<length cuts" using Suc j by simp
  show ?thesis using interior[OF nth_mem[OF ix]] rank_at_cut[OF sorted ix] Suc by auto
qed

theorem scan_padded:
  fixes rows :: "nat list list" and c :: "nat \<Rightarrow> nat \<Rightarrow> int" and t :: nat
  assumes arcs: "\<And>x y. (x,y)\<in>E \<Longrightarrow> x<length rows \<Longrightarrow> y\<in>set (rows!x)"
  defines "cuts \<equiv> filter (\<lambda>z. z < length rows) (scan_cuts 0 0 (row_ends rows c t))"
    and "P \<equiv> {..<length rows}"
  shows "padded_refinement E c t P
     (map (\<lambda>j. {x\<in>P. block_rank cuts x=j}) [0..<Suc (length cuts)])"
proof -
  have cheap: "t \<le> nat (c x y)" if xy: "x\<in>P" "y\<in>P" "(x,y)\<in>E"
    and rise: "block_rank cuts x < block_rank cuts y" for x y
  proof (rule ccontr)
    assume small: "\<not>t \<le> nat (c x y)"
    obtain z where z: "z\<in>set cuts" "x<z" "z\<le>y" using block_rank_ascends[OF rise] by blast
    have row: "x<length rows" using xy by (simp add: P_def)
    have "y \<le> row_ends rows c t ! x" using cheap_head_bound[of x "c x" t "rows!x"]
      row arcs[OF xy(3) row] small by (simp add: row_ends_def)
    moreover have "row_ends rows c t ! x < z" using scan_cuts_exact z unfolding cuts_def by fastforce
    ultimately show False using z by linarith
  qed
  have all: "{x\<in>P. block_rank cuts x \<le> length cuts} = P"
    by (auto simp: block_rank_def intro: length_filter_le)
  show ?thesis using rank_blocks_padded[where rank="block_rank cuts" and k="length cuts" and P=P and E=E and c=c and t=t, OF cheap] by (simp only: all)
qed

end
