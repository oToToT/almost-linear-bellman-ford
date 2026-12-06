section \<open>Bucket order and construction work for bounded integer searches\<close>
theory Radix_Search imports Staged_Merge begin

text \<open>Keys are written most significant digit first, padded to a common width.
  Tag zero holds keys equal to the current minimum. Every other tag consists of
  the position and value of the first differing digit. The integer implementation
  finds this position from the xor of the two keys.\<close>

fun digit_tag :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat" where
  "digit_tag b (l#ls) (x#xs) =
     (if l=x then digit_tag b ls xs else Suc (length ls*b+x))"
| "digit_tag b _ _ = 0"

fun digit_le :: "nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "digit_le (x#xs) (y#ys) = (x<y \<or> (x=y \<and> digit_le xs ys))"
| "digit_le [] ys = True"
| "digit_le (x#xs) [] = False"

fun digit_value :: "nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "digit_value b [] = 0"
| "digit_value b (x#xs) = x*b^length xs + digit_value b xs"

lemma leading_digit_less:
  fixes x y p a d :: nat
  assumes "x<y" "a<p"
  shows "x*p+a < y*p+d"
proof -
  have "x*p+a < Suc x*p" using assms by simp
  also have "\<dots> \<le> y*p" using assms by (intro mult_le_mono1) simp
  finally show ?thesis by arith
qed

lemma digits_bounded:
  "0<b \<Longrightarrow> (\<forall>x\<in>set xs. x<b) \<Longrightarrow> digit_value b xs < b^length xs"
proof (induction xs)
  case (Cons x xs)
  have "x*b^length xs + digit_value b xs < b*b^length xs + 0"
    using Cons by (intro leading_digit_less) auto
  then show ?case by simp
qed simp

lemma digit_order_value:
  assumes "length xs=length ys" "0<b" "\<forall>x\<in>set xs. x<b" "\<forall>y\<in>set ys. y<b"
  shows "digit_le xs ys \<longleftrightarrow> digit_value b xs \<le> digit_value b ys"
  using assms
proof (induction xs arbitrary: ys)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain y yt where ys: "ys=y#yt" using Cons.prems by (cases ys) auto
  have len: "length xs=length yt" using Cons.prems by (simp add: ys)
  have tails: "digit_value b xs < b^length xs" "digit_value b yt < b^length xs"
    using digits_bounded[of b xs] digits_bounded[of b yt] Cons.prems len by (simp_all add: ys)
  have xy: "x<y \<Longrightarrow> x*b^length xs + digit_value b xs < y*b^length xs + digit_value b yt"
    by (rule leading_digit_less[OF _ tails(1)], assumption)
  have yx: "y<x \<Longrightarrow> y*b^length xs + digit_value b yt < x*b^length xs + digit_value b xs"
    by (rule leading_digit_less[OF _ tails(2)], assumption)
  have ih: "digit_le xs yt \<longleftrightarrow> digit_value b xs \<le> digit_value b yt"
    using Cons.IH[of yt] Cons.prems len by (simp add: ys)
  consider "x<y" | "x=y" | "y<x" by arith
  then show ?case
  proof cases
    case 1 then show ?thesis using xy[OF 1] by (simp add: ys len)
  next
    case 2 then show ?thesis by (simp add: ys len ih)
  next
    case 3 then show ?thesis using yx[OF 3] by (simp add: ys len)
  qed
qed

lemma digit_tag_bound:
  "length xs = length ls \<Longrightarrow> (\<forall>x\<in>set xs. x<b) \<Longrightarrow> digit_tag b ls xs \<le> length ls*b"
proof (induction ls arbitrary: xs)
  case (Cons l ls)
  obtain x xt where xs: "xs=x#xt" using Cons.prems by (cases xs) auto
  have "digit_tag b ls xt \<le> length ls*b" using Cons by (intro Cons.IH) (simp_all add: xs)
  then show ?case using Cons.prems by (auto simp: xs)

qed simp

theorem radix_advance:
  assumes sizes: "length xs = length ls" "length ys = length ls"
    and digits: "\<forall>x\<in>set xs. x<b" "\<forall>y\<in>set ys. y<b"
    and order: "digit_le ls xs" "digit_le xs ys"
  shows "digit_tag b ls xs \<le> digit_tag b ls ys \<and>
    (digit_tag b ls xs < digit_tag b ls ys \<longrightarrow> digit_tag b xs ys = digit_tag b ls ys) \<and>
    (0 < digit_tag b ls xs \<and> digit_tag b ls xs = digit_tag b ls ys \<longrightarrow>
       digit_tag b xs ys < digit_tag b ls ys)"
  using assms
proof (induction ls arbitrary: xs ys)
  case Nil then show ?case by simp
next
  case (Cons l ls)
  obtain x xt y yt where xy: "xs=x#xt" "ys=y#yt" using Cons.prems by (cases xs; cases ys) auto
  have lens: "length xt=length ls" "length yt=length ls" using Cons.prems by (simp_all add: xy)
  have bs: "\<forall>a\<in>set xt. a<b" "\<forall>a\<in>set yt. a<b" using Cons.prems by (simp_all add: xy)
  have bounds: "digit_tag b ls xt \<le> length ls*b" "digit_tag b ls yt \<le> length ls*b"
    "digit_tag b xt yt \<le> length ls*b"
    using digit_tag_bound lens bs by metis+
  show ?case using Cons.IH[OF lens bs] Cons.prems bounds
    by (auto simp: xy lens split: if_splits)
qed

theorem minimum_in_lowest_bucket:
  assumes b: "0<b" and ls: "\<forall>d\<in>set ls. d<b" and x: "x\<in>keys"
    and width: "\<And>y. y\<in>keys \<Longrightarrow> length y=length ls"
    and digits: "\<And>y. y\<in>keys \<Longrightarrow> \<forall>d\<in>set y. d<b"
    and monotone: "\<And>y. y\<in>keys \<Longrightarrow> digit_value b ls \<le> digit_value b y"
    and bucket: "\<And>y. y\<in>keys \<Longrightarrow> digit_tag b ls x \<le> digit_tag b ls y"
    and within: "\<And>y. y\<in>keys \<Longrightarrow> digit_tag b ls y=digit_tag b ls x \<Longrightarrow> digit_value b x \<le> digit_value b y"
  shows "\<forall>y\<in>keys. digit_value b x \<le> digit_value b y"
proof (intro ballI)
  fix y assume y: "y\<in>keys"
  show "digit_value b x \<le> digit_value b y"
  proof (rule ccontr)
    assume bad: "\<not>digit_value b x \<le> digit_value b y"
    have len: "length y=length x" using width[OF x] width[OF y] by simp
    have ord: "digit_le ls y" "digit_le y x"
      using digit_order_value[OF width[OF y, symmetric] b ls digits[OF y]] monotone[OF y]
        digit_order_value[OF len b digits[OF y] digits[OF x]] bad by auto
    have "digit_tag b ls y \<le> digit_tag b ls x"
      using radix_advance[OF width[OF y] width[OF x] digits[OF y] digits[OF x] ord] by blast
    then have "digit_tag b ls y = digit_tag b ls x" using bucket[OF y] by simp
    then show False using within[OF y] bad by simp
  qed
qed

lemma redistributed_level:
  assumes b: "0<b" and sizes: "length xs = length ls" "length ys = length ls"
    and digits: "\<forall>x\<in>set xs. x<b" "\<forall>y\<in>set ys. y<b"
    and tag: "0 < digit_tag b ls xs" "digit_tag b ls xs = digit_tag b ls ys"
  shows "digit_tag b xs ys \<le> ((digit_tag b ls ys - 1) div b)*b"
  using sizes digits tag
proof (induction ls arbitrary: xs ys)
  case Nil then show ?case by simp
next
  case (Cons l ls)
  obtain x xt y yt where xy: "xs=x#xt" "ys=y#yt" using Cons.prems by (cases xs; cases ys) auto
  have lens: "length xt=length ls" "length yt=length ls" using Cons.prems by (simp_all add: xy)
  have bs: "\<forall>a\<in>set xt. a<b" "\<forall>a\<in>set yt. a<b" using Cons.prems by (simp_all add: xy)
  have bounds: "digit_tag b ls xt \<le> length ls*b" "digit_tag b ls yt \<le> length ls*b"
    "digit_tag b xt yt \<le> length ls*b"
    using digit_tag_bound lens bs by metis+
  show ?case using Cons.IH[OF lens bs] Cons.prems bounds b
    by (auto simp: xy lens div_add1_eq split: if_splits)
qed

text \<open>The stage cutoff leaves room for square-root-logarithmic search work.
  Each of the at most ceil(sqrt(L)) digit levels can process a record once.
  A bucket removal extracts at least one record, so the binary heap of live
  tags changes only O(number of inserted records) times in a whole search,
  including discarding any buckets still live at the end.\<close>

theorem radix_construction_budget:
  fixes L M n Q :: nat
  assumes large: "16 \<le> L" and vertices: "n \<le> M" and queue: "Q^2 \<le> L"
  defines "t \<equiv> stage_cutoff L"
  shows "M*2^t*t*Q + n*(2^t)^2*t \<le> 2*M*L"
proof -
  let ?a = "(2::nat)^t"
  have limit: "(?a^2)^2 \<le> L" using cutoff_bounds(2)[OF large]
    by (simp add: t_def power_mult[symmetric] mult.commute)
  have "((?a^2)*Q)^2 \<le> L^2"
    unfolding power_mult_distrib power2_eq_square[of L] by (rule mult_le_mono[OF limit queue])
  then have pay: "(?a^2)*Q \<le> L" by simp
  have t: "t \<le> ?a" by (rule less_imp_le) simp
  have sq: "?a \<le> ?a^2" by (simp add: power2_eq_square)
  have cube: "?a^2*?a \<le> L"
  proof -
    have "?a^2*?a \<le> ?a^2*?a^2" by (rule mult_le_mono2[OF sq])
    also have "\<dots> \<le> L" using limit by (simp only: power2_eq_square)
    finally show ?thesis .
  qed
  have left: "M*?a*t*Q \<le> M*L"
  proof -
    have "M*(?a*t*Q) \<le> M*(?a*?a*Q)" by (intro mult_le_mono t order_refl)
    also have "\<dots> \<le> M*L" using pay by (simp add: power2_eq_square)
    finally show ?thesis by (simp add: mult.assoc)
  qed
  have "n*(?a^2*t) \<le> M*(?a^2*?a)" by (intro mult_le_mono vertices t order_refl)
  also have "\<dots> \<le> M*L" using cube by simp
  finally show ?thesis using left by (simp add: mult.assoc; linarith)
qed
end
