section \<open>Radix keys: integers below a power of two\<close>
theory Radix_Keys imports Radix_RAM begin

text \<open>Integer keys below \<open>2^w\<close>, \<open>w \<le> r k\<close>, written as \<open>k\<close> digits of \<open>r\<close> bits. The tag of two
  keys is one xor, one read of the level table (\<open>2^w\<close> entries, built once) and constant
  arithmetic (\<open>lookup_tag_correct\<close>).\<close>

definition tagn :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat tick" where
  tagn_flat: "tagn r tb l x = do {
     z \<leftarrow> step 1 (l XOR x);
     if z = 0 then tret 0 else do {
       j \<leftarrow> step 2 (tb ! z - 1);
       h \<leftarrow> step 1 (push_bit r j);
       step 5 (Suc (h + take_bit r (drop_bit (r * j) x))) } }"

text \<open>The shift \<open>push_bit r j\<close> is \<open>j * 2^r\<close>, a value of its own step; it is at most the
  tag, so the two steps are the one step below.\<close>

lemma step_shift_absorb: "do { h \<leftarrow> step 1 (y::nat); step 5 (Suc (h + e)) } = step 6 (Suc (y + e))"
  by (simp add: tbind_def step_def mag_nat_def max_def)

lemma tagn_def: "tagn r tb l x = do {
     z \<leftarrow> step 1 (l XOR x);
     if z = 0 then tret 0 else do {
       j \<leftarrow> step 2 (tb ! z - 1);
       step 6 (Suc (j * 2^r + take_bit r (drop_bit (r * j) x))) } }"
  unfolding tagn_flat push_bit_eq_mult step_shift_absorb ..

lemma tagn_spec:
  assumes r: "0 < r" and w: "w \<le> r * k" and keys: "l < 2^w" "x < 2^w"
  shows "tval (tagn r (level_table r (2^w)) l x) = digit_tag (2^r) (key_digits r k l) (key_digits r k x)"
    "ttime (tagn r (level_table r (2^w)) l x) \<le> 9"
proof -
  have "tval (tagn r (level_table r (2^w)) l x) = lookup_tag r (level_table r (2^w)) l x"
    by (simp add: tagn_def lookup_tag_def Let_def)
  then show "tval (tagn r (level_table r (2^w)) l x) = digit_tag (2^r) (key_digits r k l) (key_digits r k x)"
    using lookup_tag_correct(2)[OF r w keys] by simp
  show "ttime (tagn r (level_table r (2^w)) l x) \<le> 9" by (simp add: tagn_def)
qed

lemma key_digits_order:
  assumes "x < 2^w" "y < 2^w" "w \<le> r * k"
  shows "digit_le (key_digits r k x) (key_digits r k y) \<longleftrightarrow> x \<le> y"
    "key_digits r k x = key_digits r k y \<longleftrightarrow> x = y"
proof -
  have room: "(2::nat)^w \<le> (2^r)^k" unfolding power_mult[symmetric] by (rule power_increasing) (use assms in simp_all)
  have vx: "digit_value (2^r) (key_digits r k x) = x" by (rule key_digits_value) (use assms room in linarith)
  have vy: "digit_value (2^r) (key_digits r k y) = y" by (rule key_digits_value) (use assms room in linarith)
  have "digit_le (key_digits r k x) (key_digits r k y) \<longleftrightarrow>
      digit_value (2^r) (key_digits r k x) \<le> digit_value (2^r) (key_digits r k y)"
    by (rule digit_order_value) (simp_all add: key_digits_valid)
  then show "digit_le (key_digits r k x) (key_digits r k y) \<longleftrightarrow> x \<le> y" using vx vy by simp
  show "key_digits r k x = key_digits r k y \<longleftrightarrow> x = y" using vx vy by metis
qed

lemma radix_level_le: "radix_level r x \<le> x"
proof (induction x rule: less_induct)
  case (less x)
  show ?case
  proof (cases "r = 0 \<or> x = 0")
    case True then show ?thesis by (subst radix_level.simps) simp
  next
    case False
    then have "drop_bit r x < x" by (intro shift_smaller) auto
    then show ?thesis using less[of "drop_bit r x"] False by (subst radix_level.simps) simp
  qed
qed

lemma xor_below: "(l::nat) < 2^w \<Longrightarrow> x < 2^w \<Longrightarrow> l XOR x < 2^w"
  by (metis take_bit_nat_eq_self_iff take_bit_xor)

text \<open>The level table is a parameter: the program builds it once (\<open>tlev\<close> in \<open>Public_RAM\<close>) and
  passes it to every search.\<close>

locale nat_keys =
  fixes r k w :: nat and lt :: "nat list"
  assumes r_pos: "0 < r" and w: "w \<le> r * k" and lt: "lt = level_table r (2^w)"
begin

sublocale radix_ram r k "\<lambda>x. x < 2^w" "key_digits r k" "tagn r lt" 9
  unfolding lt
proof
  show "0 < r" by (rule r_pos)
  show "length (key_digits r k x) = k \<and> (\<forall>d\<in>set (key_digits r k x). d < 2^r)" for x
    using key_digits_valid[of r k x] by simp
  show "digit_le (key_digits r k x) (key_digits r k y) \<longleftrightarrow> x \<le> y" if "x < 2^w" "y < 2^w" for x y
    by (rule key_digits_order(1)[OF that w])
  show "tval (tagn r (level_table r (2^w)) l x) = digit_tag (2^r) (key_digits r k l) (key_digits r k x) \<and>
      ttime (tagn r (level_table r (2^w)) l x) \<le> 9" if "l < 2^w" "x < 2^w" for l x
    using tagn_spec[OF r_pos w that] by simp
qed

text \<open>A tag computation stores the xor of two keys, a level below it and the tag.\<close>

lemma tagn_mag0:
  assumes keys: "l < 2^w" "x < 2^w"
  shows "tmag (tagn r (level_table r (2^w)) l x) \<le> max (2^w) K"
proof -
  let ?z = "l XOR x" and ?tb = "level_table r (2^w)"
  have z: "?z < 2^w" by (rule xor_below[OF keys])
  have j: "?tb ! ?z - 1 \<le> 2^w" using level_table_correct[OF z] radix_level_le[of r ?z] z by simp
  show ?thesis
  proof (cases "?z = 0")
    case True then show ?thesis by (simp add: tagn_def lt)
  next
    case False
    have "tval (tagn r ?tb l x) = Suc ((?tb ! ?z - 1) * 2^r + take_bit r (drop_bit (r * (?tb ! ?z - 1)) x))"
      using False by (simp add: tagn_def)
    then have t: "Suc ((?tb ! ?z - 1) * 2^r + take_bit r (drop_bit (r * (?tb ! ?z - 1)) x)) \<le> K"
      using tg_le[OF keys] tagc_spec(1)[OF keys] by (simp add: lt)
    have a: "?z \<le> max (2^w) K" "?tb ! ?z - Suc 0 \<le> max (2^w) K" using z j by simp_all
    have c: "Suc ((?tb ! ?z - Suc 0) * 2^r + take_bit r (drop_bit (r * (?tb ! ?z - Suc 0)) x)) \<le> max (2^w) K"
      using t by simp
    show ?thesis using False a c by (simp add: tagn_def lt)
  qed
qed


lemma tagn_mag: "l < 2^w \<Longrightarrow> x < 2^w \<Longrightarrow> tmag (tagn r lt l x) \<le> max (2^w) K"
  using tagn_mag0 by (simp add: lt)

end

end
