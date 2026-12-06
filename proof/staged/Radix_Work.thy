section \<open>Amortized redistribution of all live radix-queue records\<close>
theory Radix_Work imports Queue_Work begin

definition tag_height :: "nat\<Rightarrow>nat\<Rightarrow>nat" where
  "tag_height b t=(if t=0 then 0 else Suc((t-1) div b))"

lemma tag_height_bound:
  "0<b \<Longrightarrow> t\<le>k*b \<Longrightarrow> tag_height b t\<le>k"
  unfolding tag_height_def by (cases "t=0"; simp add: Suc_le_eq less_Suc_eq_le div_less_iff_less_mult)

lemma zero_tag_key:
  "length xs=length ls \<Longrightarrow> digit_tag b ls xs=0 \<Longrightarrow> xs=ls"
proof (induction ls arbitrary: xs)
  case Nil then show ?case by simp
next
  case (Cons l ls) then show ?case by (cases xs) (auto split: if_splits)
qed

context
  fixes b k :: nat assumes base: "0<b"
begin

abbreviation "valid_key x \<equiv> length x=k \<and> (\<forall>a\<in>set x. a<b)"
abbreviation "key_height l x \<equiv> tag_height b (digit_tag b l x)"
abbreviation "stock l hs \<equiv> sum_list(map (key_height l) hs)"
abbreviation "moved l x y \<equiv> (0<digit_tag b l x \<and> digit_tag b l x=digit_tag b l y)"

lemma moved_record_paid:
  assumes keys: "valid_key l" "valid_key x" "valid_key y" and ord: "digit_le l x" "digit_le x y"
  shows "key_height x y+(if moved l x y then 1 else 0)\<le>key_height l y"
proof (cases "digit_tag b l x=0")
  case True
  have "x=l" by (rule zero_tag_key[OF _ True]) (use keys in simp)
  then show ?thesis using True by simp
next
  case False
  have len: "length x=length l" "length y=length l" using keys by simp_all
  note order=radix_advance[OF len _ _ ord, where b=b]
  show ?thesis
  proof (cases "digit_tag b l x=digit_tag b l y")
    case True
    have pos: "0<digit_tag b l x" using False by simp
    have prev: "tag_height b (digit_tag b l y)=Suc((digit_tag b l y-1) div b)" using pos True by (simp add: tag_height_def)
    have cap: "digit_tag b x y\<le>((digit_tag b l y-1) div b)*b" by (rule redistributed_level[OF base len _ _ pos True]) (use keys in auto)
    have hit: "moved l x y" using pos True by simp
    show ?thesis by (subst if_P[OF hit], subst prev, use tag_height_bound[OF base cap] in arith)
  next
    case ne: False
    have "digit_tag b x y=digit_tag b l y" using order keys ne by (elim conjE; auto)
    then show ?thesis using ne by simp
  qed
qed

lemma pop_stock:
  assumes valid: "valid_key l" "valid_key x" "\<And>y. y\<in>set hs \<Longrightarrow> valid_key y"
    and min: "digit_le l x" "\<And>y. y\<in>set hs \<Longrightarrow> digit_le x y"
  shows "stock x hs + length(filter (moved l x) hs)\<le>stock l hs"
proof -
  have each: "key_height x y+(if moved l x y then 1 else 0)\<le>key_height l y" if "y\<in>set hs" for y
    by (rule moved_record_paid[OF valid(1,2) valid(3)[OF that] min(1) min(2)[OF that]])
  have count: "(\<Sum>y\<leftarrow>ys. key_height x y+(if moved l x y then 1 else 0))=stock x ys+length(filter (moved l x) ys)" for ys
    by (induction ys) (auto simp: add_ac)
  show ?thesis by (subst count[symmetric], rule sum_list_mono, rule each, assumption)
qed

definition occupied_tags where
  "occupied_tags l hs=digit_tag b l ` set hs - {0}"

lemma occupied_size:
  "finite(occupied_tags l hs)" "card(occupied_tags l hs)\<le>length hs"
proof -
  show "finite(occupied_tags l hs)" by (simp add: occupied_tags_def)
  have "card(occupied_tags l hs)\<le>card(digit_tag b l ` set hs)" unfolding occupied_tags_def by (rule card_mono) auto
  also have "\<dots>\<le>card(set hs)" by (rule card_image_le) simp
  also have "\<dots>\<le>length hs" by (rule card_length)
  finally show "card(occupied_tags l hs)\<le>length hs" .
qed

lemma change_of_tags:
  assumes "finite A" "finite B"
  shows "card A+card(B-A)=card B+card(A-B)"
proof -
  have "card A+card(B-A)=card(A\<union>(B-A))" by (rule card_Un_disjoint[symmetric]) (use assms in auto)
  also have "\<dots>=card(B\<union>(A-B))" by (rule arg_cong[where f=card]) blast
  also have "\<dots>=card B+card(A-B)" by (rule card_Un_disjoint) (use assms in auto)
  finally show ?thesis .
qed

lemma only_popped_tag_vanishes:
  assumes x: "x\<in>set hs" and valid: "valid_key l" "\<And>y. y\<in>set hs \<Longrightarrow> valid_key y"
    and min: "digit_le l x" "\<And>y. y\<in>set hs \<Longrightarrow> digit_le x y"
  shows "occupied_tags l hs - occupied_tags x (remove1 x hs) \<subseteq> {digit_tag b l x}"
proof
  fix t assume t: "t\<in>occupied_tags l hs-occupied_tags x (remove1 x hs)"
  obtain y where y: "y\<in>set hs" "digit_tag b l y=t" "t\<noteq>0" using t by (auto simp: occupied_tags_def)
  show "t\<in>{digit_tag b l x}"
  proof (rule ccontr)
    assume ne: "t\<notin>{digit_tag b l x}"
    have lens: "length x=length l" "length y=length l" using valid(2)[OF x] valid(1) valid(2)[OF y(1)] by simp_all
    have order: "digit_tag b x y=t" using radix_advance[OF lens _ _ min(1) min(2)[OF y(1)], where b=b] valid(2)[OF x] valid(2)[OF y(1)] ne y(2) by auto
    have diff: "x\<noteq>y" using ne y(2) by auto
    have "y\<in>set(remove1 x hs)" using diff y(1) by simp
    then have "digit_tag b x y\<in>digit_tag b x ` set(remove1 x hs)" by (rule imageI)
    then show False using t y(3) by (simp only: order occupied_tags_def; blast)
  qed
qed

text \<open>Push and pop count duplicate keys separately. A pop debits
  every record of the chosen bucket before removing the minimum. A
  search may finish with live records still in the queue.\<close>

inductive queue_history :: "nat list\<Rightarrow>nat list list\<Rightarrow>nat\<Rightarrow>nat\<Rightarrow>nat\<Rightarrow>bool" where
  start: "valid_key l \<Longrightarrow> queue_history l [] 0 0 0"
| push: "queue_history l hs n w a \<Longrightarrow> valid_key x \<Longrightarrow> digit_le l x \<Longrightarrow>
      queue_history l (x#hs) (Suc n) w (a+card(occupied_tags l (x#hs)-occupied_tags l hs))"
| pop: "queue_history l hs n w a \<Longrightarrow> x\<in>set hs \<Longrightarrow> digit_le l x \<Longrightarrow> (\<And>y. y\<in>set hs \<Longrightarrow> digit_le x y) \<Longrightarrow>
      queue_history x (remove1 x hs) n (w+length(filter (moved l x) hs)) (a+card(occupied_tags x (remove1 x hs)-occupied_tags l hs))"

theorem radix_redistributions:
  assumes run: "queue_history l hs n w a"
  shows "valid_key l \<and> (\<forall>y\<in>set hs. valid_key y) \<and> stock l hs+w\<le>n*k \<and> a+length hs\<le>n+card(occupied_tags l hs)"
  using run
proof induction
  case (start l) then show ?case by (simp add: occupied_tags_def)
next
  case (push l hs n w a x)
  have ht: "key_height l x\<le>k" by (rule tag_height_bound[OF base])
    (use digit_tag_bound[where ls=l and xs=x and b=b] push in simp)
  have empty: "occupied_tags l hs-occupied_tags l (x#hs)={}" by (auto simp: occupied_tags_def)
  have delta: "card(occupied_tags l hs)+card(occupied_tags l (x#hs)-occupied_tags l hs)=card(occupied_tags l (x#hs))"
    using change_of_tags[OF occupied_size(1)[of l hs] occupied_size(1)[of l "x#hs"]] by (simp only: empty card.empty add_0_right)
  show ?case using ht delta push by (simp only: list.set list.size list.map sum_list.Cons mult_Suc; intro conjI; (auto | arith))
next
  case (pop l hs n w a x)
  have ht: "stock x hs+length(filter (moved l x) hs)\<le>stock l hs"
    by (rule pop_stock) (use pop in auto)
  have rem: "stock x (remove1 x ys)\<le>stock x ys" for ys by (induction ys) auto
  have sub: "set(remove1 x hs)\<subseteq>set hs" by (rule set_remove1_subset)
  let ?A="occupied_tags l hs" and ?B="occupied_tags x (remove1 x hs)"
  have vanish: "?A-?B\<subseteq>{digit_tag b l x}" by (rule only_popped_tag_vanishes) (use pop in auto)
  have one: "card(?A-?B)\<le>1" using card_mono[of "{digit_tag b l x}", OF _ vanish] by simp
  have delta: "card ?A+card(?B-?A)=card ?B+card(?A-?B)" by (rule change_of_tags[OF occupied_size(1) occupied_size(1)])
  have len: "Suc(length(remove1 x hs))=length hs" using length_pos_if_in_set[OF pop.hyps(2)] by (simp only: length_remove1 if_P[OF pop.hyps(2)]; arith)
  have valid: "valid_key x" "\<forall>y\<in>set(remove1 x hs). valid_key y" using sub pop.IH pop.hyps(2) by blast+
  have moves: "stock x (remove1 x hs)+(w+length(filter (moved l x) hs))\<le>n*k"
    using pop.IH[THEN conjunct2, THEN conjunct2, THEN conjunct1] ht rem[of hs] by arith
  have tags: "(a+card(?B-?A))+length(remove1 x hs)\<le>n+card ?B"
    using pop.IH[THEN conjunct2, THEN conjunct2, THEN conjunct2] delta one len by arith
  show ?case by (intro conjI valid moves tags)
qed

lemma history_pop_lowest_bucket:
  assumes run: "queue_history l hs n w a" and x: "x\<in>set hs"
    and mono: "\<And>y. y\<in>set hs \<Longrightarrow> digit_value b l\<le>digit_value b y"
    and tag: "\<And>y. y\<in>set hs \<Longrightarrow> digit_tag b l x\<le>digit_tag b l y"
    and within: "\<And>y. y\<in>set hs \<Longrightarrow> digit_tag b l y=digit_tag b l x \<Longrightarrow> digit_value b x\<le>digit_value b y"
  shows "queue_history x (remove1 x hs) n (w+length(filter (moved l x) hs))
    (a+card(occupied_tags x (remove1 x hs)-occupied_tags l hs))"
proof -
  have l: "valid_key l" and keys: "\<And>y. y\<in>set hs \<Longrightarrow> valid_key y" using radix_redistributions[OF run] by blast+
  have vx: "valid_key x" by (rule keys[OF x])
  have amin: "\<forall>y\<in>set hs. digit_value b x\<le>digit_value b y"
    by (rule minimum_in_lowest_bucket[OF base _ x _ _ mono tag within]) (use l keys in auto)
  have ord: "digit_le p q" if "valid_key p" "valid_key q" "digit_value b p\<le>digit_value b q" for p q
    using digit_order_value[where xs=p and ys=q and b=b] that base by simp
  show ?thesis by (rule queue_history.pop[OF run x ord[OF l vx mono[OF x]]])
    (use ord[OF vx] keys amin in blast)
qed

corollary radix_record_budget:
  assumes "queue_history l hs n w a"
  shows "w\<le>n*k" "a\<le>n"
  using radix_redistributions[OF assms] occupied_size(2)[of l hs] by arith+

end
end
