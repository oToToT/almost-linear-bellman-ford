section \<open>Integer representation of radix bucket indices\<close>
theory Radix_Encoding imports Radix_Search begin

unbundle bit_operations_syntax

fun key_digits :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "key_digits r 0 x = []"
| "key_digits r (Suc k) x = key_digits r k (drop_bit r x) @ [take_bit r x]"

lemma key_digits_width[simp]: "length (key_digits r k x)=k"
  by (induction k arbitrary: x) simp_all

lemma key_digits_valid: "\<forall>a\<in>set (key_digits r k x). a<2^r"
  by (induction k arbitrary: x) (simp_all add: take_bit_eq_mod)

lemma digit_value_snoc:
  "digit_value b (xs@[x]) = digit_value b xs*b + x"
  by (induction xs) (simp_all add: algebra_simps)

lemma key_digits_value:
  assumes "x < ((2::nat)^r)^k"
  shows "digit_value (2^r) (key_digits r k x)=x"
  using assms
proof (induction k arbitrary: x)
  case 0 then show ?case by simp
next
  case (Suc k)
  have small: "drop_bit r x<(2^r)^k" using Suc.prems
    by (simp add: drop_bit_eq_div div_less_iff_less_mult mult.commute)
  show ?case by (simp only: key_digits.simps digit_value_snoc Suc.IH[OF small]; simp add: take_bit_eq_mod drop_bit_eq_div div_mult_mod_eq)
qed

lemma tag_same[simp]: "digit_tag b xs xs=0" by (induction xs) simp_all

lemma digit_tag_snoc:
  assumes "length ls=length xs"
  shows "digit_tag b (ls@[l]) (xs@[x]) = (if ls=xs then if l=x then 0 else Suc x else b+digit_tag b ls xs)"
  using assms
proof (induction ls arbitrary: xs)
  case Nil then show ?case by simp
next
  case (Cons a ls)
  obtain y ys where xs: "xs=y#ys" using Cons.prems by (cases xs) auto
  have len: "length ls=length ys" using Cons.prems by (simp add: xs)
  show ?case by (simp only: xs append_Cons digit_tag.simps list.inject length_append list.size; simp only: Cons.IH[OF len]; auto split: if_splits)
qed

lemma shift_smaller: "drop_bit r x < (x::nat)" if "0<r" "0<x"
proof -
  have "1 < (2::nat)^r" by (rule one_less_power[OF _ that(1)]) simp
  then show ?thesis unfolding drop_bit_eq_div by (rule div_less_dividend[OF _ that(2)])
qed

function radix_level :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "radix_level r x = (if r=0 \<or> x=0 then 0 else Suc (radix_level r (drop_bit r x)))"
  by auto
termination by (relation "measure snd") (auto intro!: shift_smaller)
declare radix_level.simps[simp del]

lemma radix_level_zero[simp]: "radix_level r 0=0" by (subst radix_level.simps) simp
lemma radix_level_pos: "0<r \<Longrightarrow> x\<noteq>0 \<Longrightarrow> 0<radix_level r x" by (subst radix_level.simps) simp

text \<open>The table is initialized in increasing index order. Each new cell
  reads a smaller index and uses one addition. A search uses the cell at
  the xor of its key and its last extracted key.\<close>

fun level_table where
  "level_table r 0=[]"
| "level_table r (Suc n)=(let a=level_table r n in
     a@[if n=0 \<or> r=0 then 0 else Suc (a!drop_bit r n)])"

lemma level_table_length[simp]: "length (level_table r n)=n" by (induction n) (simp_all add: Let_def)

lemma level_table_correct: "x<n \<Longrightarrow> level_table r n!x=radix_level r x"
proof (induction n arbitrary: x)
  case (Suc n)
  have small: "drop_bit r n<n" if "0<r" "n\<noteq>0" using that by (intro shift_smaller) auto
  show ?case
  proof (cases "x=n")
    case True
    show ?thesis unfolding True using Suc.IH[of "drop_bit r n"] small by (subst radix_level.simps) (auto simp: nth_append Let_def)
  next
    case False then have "x<n" using Suc.prems by simp
    then show ?thesis by (simp add: nth_append Suc.IH Let_def)
  qed
qed simp

lemma xor_zero_keys[simp]: "((l::nat) XOR x = 0) \<longleftrightarrow> l=x"
  by (simp add: bit_eq_iff bit_xor_iff)

definition integer_tag where
  "integer_tag r l x = (if l=x then 0 else
     let j=radix_level r (l XOR x)-1 in Suc (j*2^r+take_bit r (drop_bit (r*j) x)))"

theorem integer_tag_correct:
  assumes r: "0<r" and range: "l<((2::nat)^r)^k" "x<(2^r)^k"
  shows "digit_tag (2^r) (key_digits r k l) (key_digits r k x)=integer_tag r l x"
  using range
proof (induction k arbitrary: l x)
  case 0 then show ?case by (simp add: integer_tag_def)
next
  case (Suc k)
  let ?l = "drop_bit r l" and ?x = "drop_bit r x"
  have bounds: "?l<(2^r)^k" "?x<(2^r)^k" using Suc.prems
    by (simp_all add: drop_bit_eq_div div_less_iff_less_mult mult.commute)
  have same: "(key_digits r k ?l=key_digits r k ?x) = (?l=?x)"
    using key_digits_value[OF bounds(1)] key_digits_value[OF bounds(2)] by metis
  have hi: "drop_bit r (l XOR x)=(?l XOR ?x)" by simp
  have step: "radix_level r (l XOR x)=Suc (radix_level r (?l XOR ?x))" if "l\<noteq>x"
    using r that by (subst radix_level.simps) (simp add: hi)
  show ?case
  proof (cases "l=x")
    case True then show ?thesis by (simp add: integer_tag_def)
  next
    case neq: False
    show ?thesis
    proof (cases "?l=?x")
      case True
      have low: "take_bit r l \<noteq> take_bit r x"
        using True neq div_mult_mod_eq[of l "2^r"] div_mult_mod_eq[of x "2^r"]
        by (simp add: drop_bit_eq_div take_bit_eq_mod; metis)
      show ?thesis by (simp add: digit_tag_snoc same True low integer_tag_def neq step[OF neq])
    next
      case False
      let ?h = "radix_level r (?l XOR ?x)"
      have pos: "0<?h" by (rule radix_level_pos[OF r]) (simp add: False)
      have offset: "r*?h = r*(?h-1)+r" using pos by (cases ?h) (simp_all add: algebra_simps)
      have level: "2^r+(?h-1)*2^r = ?h*2^r" using pos by (cases ?h) simp_all
      have shift: "drop_bit (r*(?h-1)) ?x = drop_bit (r*?h) x"
        by (simp only: drop_bit_drop_bit offset[symmetric])
      have tags: "digit_tag (2^r) (key_digits r (Suc k) l) (key_digits r (Suc k) x)
        = 2^r + integer_tag r ?l ?x" by (simp add: digit_tag_snoc same False Suc.IH[OF bounds])
      show ?thesis unfolding tags integer_tag_def
        by (simp only: neq False if_False Let_def step[OF neq] diff_Suc_1 shift;
            simp only: add_Suc_right add.assoc[symmetric] level)
    qed
  qed
qed


definition lookup_tag where
  "lookup_tag r table l x = (if l=x then 0 else
    let j=table!(l XOR x)-1 in Suc (j*2^r + take_bit r (drop_bit (r*j) x)))"

theorem lookup_tag_correct:
  assumes r: "0<r" and width: "w\<le>r*k" and keys: "l<(2::nat)^w" "x<2^w"
  defines "table \<equiv> level_table r (2^w)"
  shows "(l XOR x)<length table"
    "lookup_tag r table l x = digit_tag (2^r) (key_digits r k l) (key_digits r k x)"
    "lookup_tag r table l x \<le> k*2^r"
proof -
  have bounded: "take_bit w (l XOR x) = l XOR x"
    by (simp only: take_bit_xor take_bit_nat_eq_self[OF keys(1)] take_bit_nat_eq_self[OF keys(2)])
  have ix: "(l XOR x)<2^w" using bounded by (simp only: take_bit_nat_eq_self_iff)
  then show "(l XOR x)<length table" by (simp add: table_def)
  have code: "lookup_tag r table l x = integer_tag r l x"
    by (simp only: table_def lookup_tag_def integer_tag_def level_table_correct[OF ix])
  have room: "(2::nat)^w \<le> (2^r)^k" unfolding power_mult[symmetric] by (intro power_increasing width) simp
  show tag_eq: "lookup_tag r table l x = digit_tag (2^r) (key_digits r k l) (key_digits r k x)"
    unfolding code by (rule integer_tag_correct[symmetric, OF r less_le_trans[OF keys(1) room] less_le_trans[OF keys(2) room]])
  show "lookup_tag r table l x \<le> k*2^r"
    unfolding tag_eq using digit_tag_bound[of "key_digits r k x" "key_digits r k l" "2^r"] key_digits_valid by simp
qed

end
