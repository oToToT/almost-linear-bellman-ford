section \<open>Budgeted ball searches with arbitrary ties\<close>
theory Ball_Queue imports Radix_Encoding "Mikan_Math.Ball_Model" begin

text \<open>The binary heap is an abstract witness for the contents of the
  queue. Before a step, any chosen minimum can be made its root by swapping
  two records with the same key. Indexing the choice by the strictly decreasing
  search measure allows a different tie choice at each step. The swap is a
  mathematical witness.\<close>

lemma choose_heap_min:
  assumes ok: "heap_ok h" and i: "i<length h" and least: "\<And>j. j<length h \<Longrightarrow> fst (h!i) \<le> fst (h!j)"
  shows "heap_ok (swap h 0 i)" "mset (swap h 0 i) = mset h" "(swap h 0 i)!0 = h!i"
proof -
  have z: "0<length h" using i by arith
  have eq: "fst (h!0) = fst (h!i)" using heap_root_min[OF ok i] least[OF z] by simp
  have keys: "fst ((swap h 0 i)!j) = fst (h!j)" for j
    using eq nth_swap[OF z i, of j] by auto
  show "heap_ok (swap h 0 i)" using ok unfolding heap_ok_def
    by (simp add: keys)
  show "mset (swap h 0 i) = mset h" using z i by simp
  show "(swap h 0 i)!0 = h!i" using nth_swap[OF z i, of 0] by simp
qed

lemma radix_heap_choice:
  fixes h :: "helem list" and digits :: "helem \<Rightarrow> nat list"
  assumes ok: "heap_ok h" and i: "i<length h" and base: "0<b"
    and last: "\<forall>d\<in>set ls. d<b"
    and width: "\<And>p. p\<in>set h \<Longrightarrow> length (digits p)=length ls"
    and valid: "\<And>p. p\<in>set h \<Longrightarrow> \<forall>d\<in>set (digits p). d<b"
    and decoded: "\<And>p. p\<in>set h \<Longrightarrow> int (digit_value b (digits p)) = fst p"
    and ordered: "\<And>p. p\<in>set h \<Longrightarrow> digit_value b ls \<le> digit_value b (digits p)"
    and bucket: "\<And>p. p\<in>set h \<Longrightarrow> digit_tag b ls (digits (h!i)) \<le> digit_tag b ls (digits p)"
    and within: "\<And>p. p\<in>set h \<Longrightarrow> digit_tag b ls (digits p) = digit_tag b ls (digits (h!i))
      \<Longrightarrow> digit_value b (digits (h!i)) \<le> digit_value b (digits p)"
  shows "heap_ok (swap h 0 i) \<and> mset (swap h 0 i)=mset h \<and> (swap h 0 i)!0=h!i"
proof -
  have xi: "h!i \<in> set h" by (rule nth_mem[OF i])
  have least: "\<forall>y\<in>digits ` set h. digit_value b (digits (h!i)) \<le> digit_value b y"
    by (rule minimum_in_lowest_bucket[OF base last]) (use xi width valid ordered bucket within in auto)
  have min_key: "fst (h!i) \<le> fst (h!j)" if j: "j<length h" for j
    using least[rule_format, OF imageI[OF nth_mem[OF j]]]
    by (simp flip: decoded[OF xi] decoded[OF nth_mem[OF j]])
  show ?thesis using choose_heap_min[OF ok i min_key] by simp
qed

locale ball_queue = bsearch +
  fixes arrange :: "nat \<Rightarrow> helem list \<Rightarrow> helem list"
  assumes contents: "\<And>k h. mset (arrange k h) = mset h"
    and order: "\<And>k h. heap_ok h \<Longrightarrow> heap_ok (arrange k h)"
begin

definition select_queue :: "bstate \<Rightarrow> bstate" where
  "select_queue = (\<lambda>(lab,seen,h,pts,bud,inc). (lab,seen,arrange (length h+bud) h,pts,bud,inc))"

abbreviation "queue_step s \<equiv> bstep (select_queue s)"
abbreviation "queue_search \<equiv> while_option (\<lambda>s. \<not> bdone s) queue_step"

lemma select_inv:
  assumes inv: "binv b0 s"
  shows "binv b0 (select_queue s)"
proof -
  obtain lab seen h pts bud inc where eq: "s=(lab,seen,h,pts,bud,inc)" by (cases s)
  have same: "set (arrange (length h+bud) h) = set h" using contents[where h=h and k="length h+bud"] by (rule mset_eq_setD)
  have ok: "heap_ok h" using inv by (simp add: eq binv_def core_inv_def)
  have arranged: "heap_ok (arrange (length h+bud) h)" by (rule order[OF ok])
  show ?thesis using inv
    by (simp add: eq select_queue_def binv_def core_inv_def bsettled_def contents same ok arranged)
qed

lemma select_facts[simp]: "bmeasure (select_queue s) = bmeasure s"
  "bdone (select_queue s) = bdone s" "marks_le (select_queue s) = marks_le s"
proof -
  obtain lab seen h pts bud inc where eq: "s=(lab,seen,h,pts,bud,inc)" by (cases s)
  have len: "length (arrange (length h+bud) h) = length h" using arg_cong[OF contents[where h=h and k="length h+bud"], of size] by simp
  have emp: "(arrange (length h+bud) h = []) = (h=[])" using len by (cases h; cases "arrange (length h+bud) h") auto
  show "bmeasure (select_queue s) = bmeasure s" "bdone (select_queue s) = bdone s"
       "marks_le (select_queue s) = marks_le s"
    by (simp_all add: eq select_queue_def bmeasure_def bdone_def marks_le_def len emp)
qed

lemma queue_step_live:
  assumes I: "binv b0 s" and nd: "\<not> bdone s" and md: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
  shows "(binv b0 (queue_step s) \<or> (\<exists>K. snd (snd (snd (snd (snd (queue_step s))))) = Some K
            \<and> ball_post b0 (fst (snd (snd (snd (queue_step s))))) (Some K)))
         \<and> bmeasure (queue_step s) < bmeasure s"
  using bstep_live[OF select_inv[OF I] _ md] nd by simp

theorem queue_search_post:
  assumes I: "binv b0 s0" and md: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
  shows "\<exists>s'. queue_search s0 = Some s' \<and> ball_post b0 (fst (snd (snd (snd s')))) (snd (snd (snd (snd (snd s')))))"
proof -
  define P where "P = (\<lambda>s. binv b0 s \<or> (\<exists>K. snd (snd (snd (snd (snd s)))) = Some K
                              \<and> ball_post b0 (fst (snd (snd (snd s)))) (Some K)))"
  have live: "binv b0 s" if "P s" "\<not> bdone s" for s
  proof -
    obtain lab seen h pts bud inc where s: "s = (lab, seen, h, pts, bud, inc)" by (cases s)
    show ?thesis using that by (auto simp: P_def s bdone_def)
  qed
  have step: "P (queue_step s)" if "P s" "\<not> bdone s" for s
    using queue_step_live[OF live[OF that] that(2) md] by (simp add: P_def)
  have dec: "bmeasure (queue_step s) < bmeasure s" if "P s" "\<not> bdone s" for s
    using queue_step_live[OF live[OF that] that(2) md] by simp
  have wf: "wf {(t, s). (P s \<and> \<not> bdone s) \<and> t = queue_step s}"
    by (rule wf_subset[OF wf_measure[of bmeasure]]) (auto intro: dec)
  obtain s' where s': "queue_search s0 = Some s'"
    using wf_while_option_Some[OF wf, of s0] step I by (auto simp: P_def)
  have Ps': "P s' \<and> bdone s'"
    using while_option_rule[of P "\<lambda>s. \<not> bdone s" queue_step s0 s'] s' step I
      while_option_stop[of "\<lambda>s. \<not> bdone s" queue_step s0 s'] by (auto simp: P_def)
  obtain lab seen h pts bud inc where e: "s' = (lab, seen, h, pts, bud, inc)" by (cases s')
  have "ball_post b0 pts inc"
  proof (cases "binv b0 s'")
    case True
    then have "inc = None" "h = []" using Ps' by (auto simp: e binv_def bdone_def)
    then show ?thesis using bfinal True by (simp add: e)
  next
    case False then show ?thesis using Ps' by (auto simp: P_def e)
  qed
  then show ?thesis using s' e by simp
qed

theorem queue_search_complete:
  assumes I: "binv b0 s0" and md: "\<And>v. v < N \<Longrightarrow> deg st v < mass ! v"
    and Q: "finite Q" "c \<in> Q" "\<And>u. u < N \<Longrightarrow> ok u \<Longrightarrow> u \<in> Q"
      "sum (\<lambda>v. mass ! v) Q \<le> b0"
  shows "\<exists>s'. queue_search s0 = Some s' \<and> snd (snd (snd (snd (snd s')))) = None"
proof -
  obtain s' where run: "queue_search s0 = Some s'" using queue_search_post[OF I md] by blast
  have step: "binv b0 (queue_step s)" if inv: "binv b0 s" and live: "\<not> bdone s" for s
    by (rule bstep_full[OF select_inv[OF inv] _ Q]) (use live in simp)
  have "binv b0 s'"
    using while_option_rule[of "binv b0" "\<lambda>s. \<not> bdone s" queue_step s0 s'] run I step by auto
  then show ?thesis using run by (auto simp: binv_def)
qed

lemma queue_search_marks:
  assumes "queue_search s = Some z" "marks_le s"
  shows "marks_le z"
  using while_option_rule[of marks_le "\<lambda>s. \<not> bdone s" queue_step s z] assms bstep_marks
  by auto

end

end
