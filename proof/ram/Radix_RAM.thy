section \<open>A radix queue that counts its steps\<close>
theory Radix_RAM
  imports Tick "Mikan_Staged.Radix_Work" "Mikan_Staged.Radix_Encoding"
    "HOL-Data_Structures.Leftist_Heap" "HOL-Library.Discrete"
begin

text \<open>A monotone priority queue. Keys of any linear order are written as \<open>k\<close> digits of \<open>r\<close> bits,
  most significant first, so that the digit order is the key order (\<open>dig_le\<close>). A record lives in
  the bucket of its tag relative to the last extracted key \<open>l\<close>: tag zero holds keys equal to
  \<open>l\<close>, and every other tag names the highest digit where the key differs from \<open>l\<close> and the
  key's value there. The tag is computed by \<open>tagc\<close> in at most \<open>ct\<close> steps; for integer keys this
  is a table read at the xor of the keys (\<open>lookup_tag\<close>). A leftist heap holds the occupied tags.
  Extraction takes the least tag. A tag above zero is emptied by moving its records to their
  tags relative to their least key, which becomes \<open>l\<close>; every move lowers a record by at least
  one digit level (\<open>moved_record_paid\<close>). So a push costs \<open>O(ct + k + log(k 2^r))\<close> amortized and
  an extraction \<open>O(log(k 2^r))\<close>; with \<open>r, k \<approx> \<surd>L\<close> and constant \<open>ct\<close> both are \<open>O(\<surd>L)\<close>.
  The analysis reuses the digit lemmas of the staged radix queue.\<close>


instantiation tree :: (mag) mag begin
primrec mag_tree :: "'a tree \<Rightarrow> nat" where
  "mag_tree Leaf = 0"
| "mag_tree (Node l x r) = max (mag_tree l) (max (mag x) (mag_tree r))"
instance ..
end

type_synonym ('k, 'a) bks = "('k \<times> 'a) list list \<times> nat lheap"
type_synonym ('k, 'a) rq = "'k \<times> ('k \<times> 'a) list list \<times> nat lheap"

locale radix_ram =
  fixes r k :: nat and kv :: "'key::{linorder, mag} \<Rightarrow> bool" and dig :: "'key \<Rightarrow> nat list"
    and tagc :: "'key \<Rightarrow> 'key \<Rightarrow> nat tick" and ct :: nat
  assumes r_pos: "0 < r"
    and dig_valid: "\<And>x. kv x \<Longrightarrow> length (dig x) = k \<and> (\<forall>d\<in>set (dig x). d < 2^r)"
    and dig_le: "\<And>x y. kv x \<Longrightarrow> kv y \<Longrightarrow> digit_le (dig x) (dig y) \<longleftrightarrow> x \<le> y"
    and tagc: "\<And>l x. kv l \<Longrightarrow> kv x \<Longrightarrow> tval (tagc l x) = digit_tag (2^r) (dig l) (dig x) \<and> ttime (tagc l x) \<le> ct"
begin

abbreviation "K \<equiv> k*2^r"
abbreviation "cp \<equiv> ct + 6"

definition tg :: "'key \<Rightarrow> 'key \<Rightarrow> nat" where "tg l x = digit_tag (2^r) (dig l) (dig x)"
definition hgt :: "'key \<Rightarrow> 'key \<Rightarrow> nat" where "hgt l x = tag_height (2^r) (tg l x)"

lemma tagc_spec:
  assumes "kv l" "kv x"
  shows "tval (tagc l x) = tg l x" "ttime (tagc l x) \<le> ct"
  using tagc[OF assms] unfolding tg_def by blast+

lemma tg_le:
  assumes "kv l" "kv x"
  shows "tg l x \<le> K"
  unfolding tg_def using digit_tag_bound[of "dig x" "dig l" "2^r"] dig_valid[OF assms(1)] dig_valid[OF assms(2)] by simp

lemma digit_le_refl: "digit_le xs xs"
  by (induction xs) auto

lemma tg_zero:
  assumes a: "kv l" "kv x"
  shows "tg l x = 0 \<longleftrightarrow> l = x"
proof
  assume "tg l x = 0"
  then have e: "dig x = dig l"
    using zero_tag_key[of "dig x" "dig l" "2^r"] dig_valid[OF a(1)] dig_valid[OF a(2)] unfolding tg_def by simp
  have "x \<le> l" using dig_le[OF a(2) a(1)] e digit_le_refl by simp
  moreover have "l \<le> x" using dig_le[OF a(1) a(2)] e digit_le_refl by simp
  ultimately show "l = x" by simp
next
  assume "l = x" then show "tg l x = 0" by (simp add: tg_def)
qed

lemma tg_advance:
  assumes w: "kv l" "kv x" "kv y" and o: "l \<le> x" "x \<le> y"
  shows "tg l x \<le> tg l y" "tg l x < tg l y \<Longrightarrow> tg x y = tg l y"
    "0 < tg l x \<Longrightarrow> tg l x = tg l y \<Longrightarrow> tg x y < tg l y"
proof -
  have d: "digit_le (dig l) (dig x)" "digit_le (dig x) (dig y)" using dig_le w o by simp_all
  have a: "digit_tag (2^r) (dig l) (dig x) \<le> digit_tag (2^r) (dig l) (dig y) \<and>
    (digit_tag (2^r) (dig l) (dig x) < digit_tag (2^r) (dig l) (dig y) \<longrightarrow> digit_tag (2^r) (dig x) (dig y) = digit_tag (2^r) (dig l) (dig y)) \<and>
    (0 < digit_tag (2^r) (dig l) (dig x) \<and> digit_tag (2^r) (dig l) (dig x) = digit_tag (2^r) (dig l) (dig y) \<longrightarrow>
       digit_tag (2^r) (dig x) (dig y) < digit_tag (2^r) (dig l) (dig y))"
    by (rule radix_advance) (use dig_valid[OF w(1)] dig_valid[OF w(2)] dig_valid[OF w(3)] d in simp_all)
  show "tg l x \<le> tg l y" "tg l x < tg l y \<Longrightarrow> tg x y = tg l y"
    "0 < tg l x \<Longrightarrow> tg l x = tg l y \<Longrightarrow> tg x y < tg l y"
    using a by (simp_all add: tg_def)
qed

lemma tg_lowest:
  assumes S: "\<forall>y\<in>S. kv y \<and> l \<le> y" and l: "kv l" and x: "x \<in> S"
    and bucket: "\<forall>y\<in>S. tg l x \<le> tg l y" and within: "\<forall>y\<in>S. tg l y = tg l x \<longrightarrow> x \<le> y"
  shows "\<forall>y\<in>S. x \<le> y"
proof (intro ballI, rule ccontr)
  fix y assume y: "y \<in> S" and "\<not> x \<le> y"
  then have yx: "y \<le> x" by simp
  have "tg l y \<le> tg l x" by (rule tg_advance(1)) (use S y x l yx in auto)
  then have "tg l y = tg l x" using bucket y by (simp add: le_antisym)
  then show False using within y \<open>\<not> x \<le> y\<close> by blast
qed

lemma hgt_paid:
  assumes w: "kv l" "kv x" "kv y" and o: "l \<le> x" "x \<le> y"
  shows "hgt x y + (if 0 < tg l x \<and> tg l x = tg l y then 1 else 0) \<le> hgt l y"
proof -
  have d: "digit_le (dig l) (dig x)" "digit_le (dig x) (dig y)" using dig_le w o by simp_all
  have "tag_height (2^r) (digit_tag (2^r) (dig x) (dig y)) +
      (if 0 < digit_tag (2^r) (dig l) (dig x) \<and> digit_tag (2^r) (dig l) (dig x) = digit_tag (2^r) (dig l) (dig y) then 1 else 0)
      \<le> tag_height (2^r) (digit_tag (2^r) (dig l) (dig y))"
    by (rule moved_record_paid[where b="2^r" and k=k])
      (use dig_valid[OF w(1)] dig_valid[OF w(2)] dig_valid[OF w(3)] d in simp_all)
  then show ?thesis unfolding hgt_def tg_def .
qed

lemma hgt_le: "kv l \<Longrightarrow> kv x \<Longrightarrow> hgt l x \<le> k"
  unfolding hgt_def by (rule tag_height_bound) (simp_all add: tg_le)

lemma hgt_self: "hgt l l = 0"
  unfolding hgt_def tg_def by (simp add: tag_height_def)

subsection \<open>The heap of occupied tags\<close>

definition hc :: nat where "hc = Discrete.log (K + 2) + 3"

lemma size_mset_tree: "size (mset_tree t) = size t"
  by (induction t) auto

lemma min_height_log:
  assumes "size t \<le> K + 1"
  shows "min_height t \<le> Discrete.log (K + 2)"
proof -
  have "2 ^ min_height t \<le> size1 t" by (rule min_height_size1)
  also have "\<dots> \<le> K + 2" using assms by (simp add: size1_size)
  finally have "Discrete.log (2 ^ min_height t) \<le> Discrete.log (K + 2)" by (rule Discrete.log_le_iff)
  then show ?thesis by simp
qed

lemma min_height_size: "min_height t \<le> Discrete.log (size t + 1)"
proof -
  have "2 ^ min_height t \<le> size1 t" by (rule min_height_size1)
  also have "\<dots> = size t + 1" by (simp add: size1_size)
  finally have "Discrete.log (2 ^ min_height t) \<le> Discrete.log (size t + 1)" by (rule Discrete.log_le_iff)
  then show ?thesis by simp
qed

lemma T_insert_size: "ltree t \<Longrightarrow> T_insert x t \<le> Discrete.log (size t + 1) + 3"
  using T_merge_min_height[of "Node Leaf (x, 1::nat) Leaf" t] min_height_size[of t] by (simp add: T_insert_def)

lemma T_del_min_size:
  assumes lt: "ltree t"
  shows "T_del_min t \<le> 2 * Discrete.log (size t + 1) + 2"
proof (cases t)
  case Leaf then show ?thesis by simp
next
  case (Node l a r)
  have lr: "ltree l" "ltree r" using lt Node by (cases a; simp)+
  have "Discrete.log (size l + 1) \<le> Discrete.log (size t + 1)" "Discrete.log (size r + 1) \<le> Discrete.log (size t + 1)"
    using Node by (simp_all add: Discrete.log_le_iff)
  then show ?thesis using T_merge_min_height[OF lr] min_height_size[of l] min_height_size[of r] Node by simp
qed

lemma log_size_hc: "size t \<le> K + 1 \<Longrightarrow> Discrete.log (size t + 1) + 3 \<le> hc"
  unfolding hc_def by (simp add: Discrete.log_le_iff)

lemma T_insert_hc:
  assumes "ltree t" "size t \<le> K + 1"
  shows "T_insert x t \<le> hc"
proof -
  have "T_merge (Node Leaf (x, 1) Leaf) t \<le> min_height (Node Leaf (x, 1::nat) Leaf) + min_height t + 1"
    by (rule T_merge_min_height) (simp_all add: assms(1))
  then show ?thesis using min_height_log[OF assms(2)] unfolding T_insert_def hc_def by simp
qed

lemma T_del_min_hc:
  assumes "ltree t" "size t \<le> K + 1"
  shows "T_del_min t \<le> 2 * hc"
proof (cases t)
  case Leaf then show ?thesis by (simp add: hc_def)
next
  case (Node l a r)
  have lr: "ltree l" "ltree r" using assms(1) Node by (cases a; simp)+
  have sz: "size l \<le> K + 1" "size r \<le> K + 1" using assms(2) Node by simp_all
  have "T_merge l r \<le> min_height l + min_height r + 1" by (rule T_merge_min_height[OF lr])
  then show ?thesis using min_height_log[OF sz(1)] min_height_log[OF sz(2)] Node unfolding hc_def by simp
qed

text \<open>The heap operations run the merge of the leftist heap one node at a time, so their counts
  are the library's time functions \<open>T_insert\<close> and \<open>T_del_min\<close>. Each then idles up to a
  bound in the size \<open>s\<close> of the heap, \<open>log (s + 1) + 3\<close> for an insertion and
  \<open>2 log (s + 1) + 2\<close> for a deletion, which the merge meets on every leftist heap
  (\<open>T_insert_size\<close>, \<open>T_del_min_size\<close>). A charge that depends only on the size lets a
  machine keep the tags in any heap with logarithmic operations, such as a binary heap in an
  array.\<close>

fun tmerge :: "nat lheap \<Rightarrow> nat lheap \<Rightarrow> nat lheap tick" where
  "tmerge Leaf t = step 1 t"
| "tmerge t Leaf = step 1 t"
| "tmerge (Node l1 (a1, n1) r1) (Node l2 (a2, n2) r2) =
     (if a1 \<le> a2 then do { m \<leftarrow> tmerge r1 (Node l2 (a2, n2) r2); step 1 (node l1 a1 m) }
      else do { m \<leftarrow> tmerge (Node l1 (a1, n1) r1) r2; step 1 (node l2 a2 m) })"

lemma mag_node_sub: "mag m \<le> mag (node l (a::nat) m)"
  by (simp add: node_def Let_def le_max_iff_disj)

lemma tmerge_eq: "tmerge t1 t2 = Tick (merge t1 t2) (T_merge t1 t2) (mag (merge t1 t2))"
  by (induction t1 t2 rule: tmerge.induct) (simp_all add: tbind_def step_def max_absorb2 mag_node_sub)

definition hins :: "nat \<Rightarrow> nat lheap \<Rightarrow> nat lheap tick" where
  hins_flat: "hins t h = do {
     _ \<leftarrow> step 1 ();
     m \<leftarrow> tmerge (Node Leaf (t, 1) Leaf) h;
     _ \<leftarrow> step (Discrete.log (size h + 1) + 3 - T_insert t h) ();
     tret m }"
definition hdel :: "nat lheap \<Rightarrow> nat lheap tick" where
  hdel_flat: "hdel h = (case h of Leaf \<Rightarrow> step 2 Leaf | Node l _ r \<Rightarrow> do {
     _ \<leftarrow> step 1 ();
     m \<leftarrow> tmerge l r;
     _ \<leftarrow> step (2 * Discrete.log (size h + 1) + 2 - T_del_min h) ();
     tret m })"

lemma hins_def: "hins t h = Tick (Leftist_Heap.insert t h) (max (T_insert t h) (Discrete.log (size h + 1) + 3))
    (mag (Leftist_Heap.insert t h))"
  by (simp add: hins_flat tmerge_eq tbind_def step_def tret_def Leftist_Heap.insert_def T_insert_def mag_unit_def max_def)

lemma hdel_def: "hdel h = Tick (del_min h) (max (T_del_min h) (2 * Discrete.log (size h + 1) + 2)) (mag (del_min h))"
  by (cases h) (simp_all add: hdel_flat tmerge_eq tbind_def step_def tret_def mag_unit_def max_def)

lemma heap_ops [simp]:
  "tval (hins t h) = Leftist_Heap.insert t h" "ttime (hins t h) = max (T_insert t h) (Discrete.log (size h + 1) + 3)"
  "tval (hdel h) = del_min h" "ttime (hdel h) = max (T_del_min h) (2 * Discrete.log (size h + 1) + 2)"
  "tmag (hins t h) = mag (Leftist_Heap.insert t h)" "tmag (hdel h) = mag (del_min h)"
  by (simp_all add: hins_def hdel_def)

subsection \<open>Buckets\<close>


definition occ :: "('key \<times> 'a::mag) list list \<Rightarrow> nat set" where "occ bk = {t. t < Suc K \<and> bk!t \<noteq> []}"

definition bk_ok :: "('key \<times> 'a::mag) list list \<Rightarrow> nat lheap \<Rightarrow> bool" where
  "bk_ok bk hp \<longleftrightarrow> length bk = Suc K \<and> ltree hp \<and> heap hp \<and> mset_tree hp = mset_set (occ bk)"

lemma occ_finite: "finite (occ bk)" "card (occ bk) \<le> Suc K"
proof -
  have sub: "occ bk \<subseteq> {..<Suc K}" by (auto simp: occ_def)
  show "finite (occ bk)" by (rule finite_subset[OF sub]) simp
  show "card (occ bk) \<le> Suc K" using card_mono[OF _ sub] by simp
qed

lemma heap_size: "bk_ok bk hp \<Longrightarrow> size hp \<le> K + 1"
  unfolding bk_ok_def using occ_finite[of bk] size_mset_tree[of hp] by simp

definition put :: "nat \<Rightarrow> 'key \<times> 'a::mag \<Rightarrow> ('key, 'a::mag) bks \<Rightarrow> ('key, 'a::mag) bks tick" where
  "put t p s = (case s of (bk, hp) \<Rightarrow> do {
     b \<leftarrow> step 2 (bk ! t);
     hp' \<leftarrow> (if b = [] then hins t hp else tret hp);
     bk' \<leftarrow> step 2 (bk[t := p # b]);
     tret (bk', hp') })"

lemma put_spec:
  assumes ok: "bk_ok bk hp" and t: "t < Suc K"
  shows "tval (put t p (bk, hp)) = (bk[t := p # bk!t], if bk!t = [] then Leftist_Heap.insert t hp else hp)"
    "bk_ok (fst (tval (put t p (bk, hp)))) (snd (tval (put t p (bk, hp))))"
    "occ (fst (tval (put t p (bk, hp)))) = Set.insert t (occ bk)"
    "ttime (put t p (bk, hp)) \<le> 4 + (if bk!t = [] then hc else 0)"
proof -
  have len: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  show v: "tval (put t p (bk, hp)) = (bk[t := p # bk!t], if bk!t = [] then Leftist_Heap.insert t hp else hp)"
    by (simp add: put_def)
  show o: "occ (fst (tval (put t p (bk, hp)))) = Set.insert t (occ bk)"
    unfolding v using len t by (auto simp: occ_def nth_list_update)
  have fin: "finite (occ bk)" by (rule occ_finite)
  show "bk_ok (fst (tval (put t p (bk, hp)))) (snd (tval (put t p (bk, hp))))"
  proof (cases "bk!t = []")
    case True
    have "t \<notin> occ bk" using True by (simp add: occ_def)
    then have "mset_set (Set.insert t (occ bk)) = mset_set (occ bk) + {#t#}" using fin by simp
    then show ?thesis using ok o True len unfolding v bk_ok_def
      by (simp add: mset_insert ltree_insert heap_insert)
  next
    case False
    have "t \<in> occ bk" using False t by (simp add: occ_def)
    then have "Set.insert t (occ bk) = occ bk" by blast
    then show ?thesis using ok o False len unfolding v bk_ok_def by simp
  qed
  show "ttime (put t p (bk, hp)) \<le> 4 + (if bk!t = [] then hc else 0)"
    using T_insert_hc[of hp t] ok heap_size[OF ok] log_size_hc[OF heap_size[OF ok]] by (simp add: put_def bk_ok_def)
qed

fun spread :: "'key \<Rightarrow> ('key \<times> 'a::mag) list \<Rightarrow> ('key, 'a::mag) bks \<Rightarrow> ('key, 'a::mag) bks tick" where
  "spread l [] s = step 1 s"
| "spread l (p # ps) s = do { t \<leftarrow> tagc l (fst p); s' \<leftarrow> put t p s; spread l ps s' }"

lemma spread_all:
  assumes "bk_ok bk hp" "kv l" "\<forall>p\<in>set ps. kv (fst p)"
  shows "bk_ok (fst (tval (spread l ps (bk, hp)))) (snd (tval (spread l ps (bk, hp)))) \<and>
    (\<forall>t<Suc K. mset (fst (tval (spread l ps (bk, hp))) ! t) = mset (bk!t) + filter_mset (\<lambda>p. tg l (fst p) = t) (mset ps)) \<and>
    occ bk \<subseteq> occ (fst (tval (spread l ps (bk, hp)))) \<and>
    ttime (spread l ps (bk, hp)) \<le> 1 + (ct + 4) * length ps + hc * card (occ (fst (tval (spread l ps (bk, hp)))) - occ bk)"
  using assms
proof (induction ps arbitrary: bk hp)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  let ?t = "tg l (fst p)"
  have kp: "kv (fst p)" using Cons.prems(3) by simp
  have t: "?t < Suc K" using tg_le[OF Cons.prems(2) kp] by simp
  note tc = tagc_spec[OF Cons.prems(2) kp]
  let ?s = "tval (put ?t p (bk, hp))"
  obtain bk1 hp1 where s: "?s = (bk1, hp1)" by (cases ?s)
  have ok1: "bk_ok bk1 hp1" using put_spec(2)[OF Cons.prems(1) t, of p] s by simp
  have occ1: "occ bk1 = Set.insert ?t (occ bk)" using put_spec(3)[OF Cons.prems(1) t, of p] s by simp
  have bk1: "bk1 = bk[?t := p # bk!?t]" using put_spec(1)[OF Cons.prems(1) t, of p] s by simp
  have len: "length bk = Suc K" using Cons.prems(1) by (simp add: bk_ok_def)
  have keys: "\<forall>q\<in>set ps. kv (fst q)" using Cons.prems(3) by simp
  note ih = Cons.IH[OF ok1 Cons.prems(2) keys]
  have v: "tval (spread l (p # ps) (bk, hp)) = tval (spread l ps (bk1, hp1))" by (simp add: s tc(1))
  have tm: "ttime (spread l (p # ps) (bk, hp)) = ttime (tagc l (fst p)) + ttime (put ?t p (bk, hp)) + ttime (spread l ps (bk1, hp1))"
    by (simp add: s tc(1))
  let ?e = "fst (tval (spread l ps (bk1, hp1)))"
  have mono: "occ bk1 \<subseteq> occ ?e" using ih by blast
  have c2: "\<forall>u<Suc K. mset (fst (tval (spread l (p # ps) (bk, hp))) ! u) = mset (bk!u) + filter_mset (\<lambda>q. tg l (fst q) = u) (mset (p # ps))"
  proof (intro allI impI)
    fix u assume u: "u < Suc K"
    have "mset (bk1 ! u) = mset (bk!u) + (if ?t = u then {#p#} else {#})"
      unfolding bk1 using len u by (auto simp: nth_list_update)
    then show "mset (fst (tval (spread l (p # ps) (bk, hp))) ! u) = mset (bk!u) + filter_mset (\<lambda>q. tg l (fst q) = u) (mset (p # ps))"
      unfolding v using ih u by simp
  qed
  have fin: "finite (occ ?e)" by (rule occ_finite)
  have split: "card (occ ?e - occ bk) = card (occ ?e - occ bk1) + card (occ bk1 - occ bk)"
  proof -
    have "occ ?e - occ bk = (occ ?e - occ bk1) \<union> (occ bk1 - occ bk)" using mono occ1 by blast
    moreover have "card ((occ ?e - occ bk1) \<union> (occ bk1 - occ bk)) = card (occ ?e - occ bk1) + card (occ bk1 - occ bk)"
      by (rule card_Un_disjoint) (simp_all add: occ_finite, blast)
    ultimately show ?thesis by simp
  qed
  have mem: "?t \<in> occ bk \<longleftrightarrow> bk!?t \<noteq> []" using t by (simp add: occ_def)
  have "occ bk1 - occ bk = (if bk!?t = [] then {?t} else {})" unfolding occ1 using mem by auto
  then have new: "card (occ bk1 - occ bk) = (if bk!?t = [] then 1 else 0)" by simp
  have p1: "ttime (put ?t p (bk, hp)) \<le> 4 + (if bk!?t = [] then hc else 0)" by (rule put_spec(4)[OF Cons.prems(1) t])
  have r1: "ttime (spread l ps (bk1, hp1)) \<le> 1 + (ct + 4) * length ps + hc * card (occ ?e - occ bk1)" using ih by blast
  have c4: "ttime (spread l (p # ps) (bk, hp)) \<le> 1 + (ct + 4) * length (p # ps) + hc * card (occ (fst (tval (spread l (p # ps) (bk, hp)))) - occ bk)"
    unfolding tm v split new using p1 r1 tc(2) by (simp add: algebra_simps split: if_splits)
  show ?case using ih c2 c4 mono occ1 unfolding v by blast
qed

lemmas spread_spec = spread_all[THEN conjunct1] spread_all[THEN conjunct2, THEN conjunct1]
  spread_all[THEN conjunct2, THEN conjunct2, THEN conjunct1] spread_all[THEN conjunct2, THEN conjunct2, THEN conjunct2]

subsection \<open>The queue and its potential\<close>

definition recs :: "('key \<times> 'a::mag) list list \<Rightarrow> ('key \<times> 'a::mag) multiset" where
  "recs bk = (\<Sum>t<Suc K. mset (bk ! t))"

definition rq_inv :: "('key, 'a::mag) rq \<Rightarrow> bool" where
  "rq_inv q \<longleftrightarrow> (case q of (l, bk, hp) \<Rightarrow> kv l \<and> bk_ok bk hp \<and>
     (\<forall>t<Suc K. \<forall>p\<in>set (bk ! t). kv (fst p) \<and> l \<le> fst p \<and> tg l (fst p) = t))"

lemma sum_buckets_mem: "p \<in># (\<Sum>t<n. mset (bk ! t)) \<longleftrightarrow> (\<exists>t<n. p \<in> set (bk ! t))"
  by (induction n) (auto simp: less_Suc_eq)

lemma recs_mem: "p \<in># recs bk \<longleftrightarrow> (\<exists>t<Suc K. p \<in> set (bk ! t))"
  unfolding recs_def by (rule sum_buckets_mem)

lemma recs_update:
  assumes len: "length bk = Suc K" and t: "t < Suc K"
  shows "recs (bk[t := x]) + mset (bk ! t) = recs bk + mset x"
proof -
  let ?A = "{..<Suc K}"
  have fin: "finite ?A" and mem: "t \<in> ?A" using t by simp_all
  have r1: "recs (bk[t := x]) = mset (bk[t := x] ! t) + (\<Sum>u\<in>?A - {t}. mset (bk[t := x] ! u))"
    unfolding recs_def by (rule sum.remove[OF fin mem])
  have r2: "recs bk = mset (bk ! t) + (\<Sum>u\<in>?A - {t}. mset (bk ! u))"
    unfolding recs_def by (rule sum.remove[OF fin mem])
  have eq: "(\<Sum>u\<in>?A - {t}. mset (bk[t := x] ! u)) = (\<Sum>u\<in>?A - {t}. mset (bk ! u))"
    by (rule sum.cong) auto
  have nt: "bk[t := x] ! t = x" using len t by simp
  show ?thesis using r1 r2 eq nt by (simp add: add_ac)
qed

lemma inv_recs:
  assumes inv: "rq_inv (l, bk, hp)" and p: "p \<in># recs bk"
  shows "kv (fst p)" "l \<le> fst p" "tg l (fst p) < Suc K" "p \<in> set (bk ! tg l (fst p))"
proof -
  obtain t where t: "t < Suc K" "p \<in> set (bk ! t)" using p recs_mem by blast
  have f: "kv (fst p) \<and> l \<le> fst p \<and> tg l (fst p) = t" using inv t by (simp add: rq_inv_def)
  show "kv (fst p)" "l \<le> fst p" "tg l (fst p) < Suc K" "p \<in> set (bk ! tg l (fst p))" using f t by simp_all
qed

lemma bucket_sum_filter:
  assumes "\<forall>u<n. \<forall>p\<in>set (bk ! u). f p = u"
  shows "filter_mset (\<lambda>p. f p = t) (\<Sum>u<n. mset (bk ! u)) = (if t < n then mset (bk ! t) else {#})"
  using assms
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have ih: "filter_mset (\<lambda>p. f p = t) (\<Sum>u<n. mset (bk ! u)) = (if t < n then mset (bk ! t) else {#})"
    using Suc by simp
  have all: "\<forall>p\<in>set (bk ! n). f p = n" using Suc.prems by simp
  have last: "filter_mset (\<lambda>p. f p = t) (mset (bk ! n)) = (if t = n then mset (bk ! n) else {#})"
  proof (cases "t = n")
    case True
    have "filter (\<lambda>p. f p = t) (bk ! n) = bk ! n" using all True by (intro filter_True) simp
    then show ?thesis using True by (simp flip: mset_filter)
  next
    case False
    have "filter (\<lambda>p. f p = t) (bk ! n) = []" using all False by (intro filter_False) simp
    then show ?thesis using False by (simp flip: mset_filter)
  qed
  show ?case using ih last by (auto simp: less_Suc_eq)
qed

lemma bucket_filter:
  assumes inv: "rq_inv (l, bk, hp)" and t: "t < Suc K"
  shows "filter_mset (\<lambda>p. tg l (fst p) = t) (recs bk) = mset (bk ! t)"
proof -
  have "\<forall>u<Suc K. \<forall>p\<in>set (bk ! u). tg l (fst p) = u" using inv by (simp add: rq_inv_def)
  then have "filter_mset (\<lambda>p. tg l (fst p) = t) (\<Sum>u<Suc K. mset (bk ! u)) = (if t < Suc K then mset (bk ! t) else {#})"
    by (rule bucket_sum_filter)
  then show ?thesis by (simp only: recs_def if_P[OF t])
qed

definition onz :: "'key \<Rightarrow> ('key \<times> 'a::mag) multiset \<Rightarrow> nat set" where
  "onz l M = (\<lambda>p. tg l (fst p)) ` set_mset M - {0}"

lemma onz_finite: "finite (onz l M)" by (simp add: onz_def)

lemma card_set_mset_size: "card (set_mset M) \<le> size M"
proof (induction M)
  case empty then show ?case by simp
next
  case (add x M)
  have "card (set_mset (add_mset x M)) \<le> Suc (card (set_mset M))" by (simp add: card_insert_if)
  then show ?case using add by simp
qed

lemma onz_card: "card (onz l M) \<le> size M"
proof -
  have "card (onz l M) \<le> card ((\<lambda>p. tg l (fst p)) ` set_mset M)" unfolding onz_def by (rule card_mono) auto
  also have "\<dots> \<le> card (set_mset M)" by (rule card_image_le) simp
  also have "\<dots> \<le> size M" by (rule card_set_mset_size)
  finally show ?thesis .
qed

text \<open>The potential is \<open>cp = ct + 6\<close> per digit level of height over all records, plus \<open>hc\<close>
  (the cost bound of one heap operation) for every record beyond the number of occupied nonzero
  tags. A push adds at most \<open>k\<close> levels and one surplus record. Extraction at tag zero lowers
  nothing and removes one surplus record. Extraction at a nonzero tag \<open>t\<close> scans, minimizes and
  redistributes the \<open>B\<close> records of bucket \<open>t\<close> for \<open>cp B + O(1)\<close> steps; each of them drops by
  at least one level (\<open>hgt_paid\<close>), which pays for that. Redistribution inserts a heap entry for
  each tag it newly occupies. Apart from tag zero these tags are new in the record set's tags
  relative to the new minimum, while the only tag that leaves that set is \<open>t\<close>
  (\<open>tg_advance\<close>); by \<open>change_of_tags\<close> the surplus term pays for all of them but two.\<close>

definition pot :: "('key, 'a::mag) rq \<Rightarrow> int" where
  "pot q = (case q of (l, bk, hp) \<Rightarrow> int cp * int (\<Sum>p\<in>#recs bk. hgt l (fst p)) +
     int hc * (int (size (recs bk)) - int (card (onz l (recs bk)))))"

lemma pot_nonneg: "0 \<le> pot q"
proof -
  obtain l bk hp where q: "q = (l, bk, hp)" by (cases q)
  have "0 \<le> int (size (recs bk)) - int (card (onz l (recs bk)))" using onz_card[of l "recs bk"] by simp
  then have "0 \<le> int hc * (int (size (recs bk)) - int (card (onz l (recs bk))))" by simp
  then show ?thesis unfolding q pot_def by (simp del: of_nat_sum_mset)
qed

lemma heap_min:
  assumes ok: "bk_ok bk hp" and ne: "occ bk \<noteq> {}"
  shows "hp \<noteq> Leaf" "get_min hp = Min (occ bk)"
proof -
  have m: "mset_tree hp = mset_set (occ bk)" using ok by (simp add: bk_ok_def)
  have fin: "finite (occ bk)" by (rule occ_finite)
  show nl: "hp \<noteq> Leaf"
  proof
    assume "hp = Leaf"
    then have "mset_set (occ bk) = {#}" using m by simp
    then show False using ne fin by (simp add: mset_set_empty_iff)
  qed
  have "set_tree hp = occ bk" using m fin by (simp add: set_tree_mset)
  then show "get_min hp = Min (occ bk)" using get_min[OF _ nl] ok by (simp add: bk_ok_def)
qed

fun min_rec :: "'key \<times> 'a::mag \<Rightarrow> ('key \<times> 'a::mag) list \<Rightarrow> ('key \<times> 'a::mag) tick" where
  "min_rec m [] = step 1 m"
| "min_rec m (p # ps) = do { m' \<leftarrow> step 2 (if fst p < fst m then p else m); min_rec m' ps }"

lemma min_rec_spec:
  "tval (min_rec m ps) \<in> set (m # ps) \<and> (\<forall>p\<in>set (m # ps). fst (tval (min_rec m ps)) \<le> fst p) \<and>
    ttime (min_rec m ps) = 2 * length ps + 1"
proof (induction ps arbitrary: m)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  let ?m = "if fst p < fst m then p else m"
  have ih: "tval (min_rec ?m ps) \<in> set (?m # ps) \<and> (\<forall>q\<in>set (?m # ps). fst (tval (min_rec ?m ps)) \<le> fst q) \<and>
    ttime (min_rec ?m ps) = 2 * length ps + 1" by (rule Cons.IH)
  have le: "fst ?m \<le> fst m" "fst ?m \<le> fst p" by auto
  have v: "tval (min_rec m (p # ps)) = tval (min_rec ?m ps)" by simp
  have t: "ttime (min_rec m (p # ps)) = 2 + ttime (min_rec ?m ps)" by simp
  have mem: "tval (min_rec ?m ps) \<in> set (m # p # ps)" using ih by (auto split: if_splits)
  have least: "\<forall>q\<in>set (m # p # ps). fst (tval (min_rec ?m ps)) \<le> fst q"
    using ih le by (auto intro: order_trans)
  show ?case unfolding v t using mem least ih by simp
qed

definition take0 :: "('key, 'a::mag) rq \<Rightarrow> (('key \<times> 'a::mag) \<times> ('key, 'a::mag) rq) tick" where
  "take0 q = (case q of (l, bk, hp) \<Rightarrow> do {
     b \<leftarrow> step 1 (bk ! 0);
     x \<leftarrow> step 1 (hd b);
     e \<leftarrow> step 1 (tl b = []);
     bk' \<leftarrow> step 1 (bk[0 := tl b]);
     hp' \<leftarrow> (if e then hdel hp else tret hp);
     tret (x, (l, bk', hp')) })"

lemma take0_spec:
  assumes inv: "rq_inv (l, bk, hp)" and ne: "bk ! 0 \<noteq> []"
  shows "fst (tval (take0 (l, bk, hp))) = hd (bk ! 0)" "fst (hd (bk ! 0)) = l" "hd (bk ! 0) \<in># recs bk"
    "fst (snd (tval (take0 (l, bk, hp)))) = l"
    "fst (snd (snd (tval (take0 (l, bk, hp))))) = bk[0 := tl (bk ! 0)]"
    "rq_inv (snd (tval (take0 (l, bk, hp))))"
    "recs (bk[0 := tl (bk ! 0)]) + {#hd (bk ! 0)#} = recs bk"
    "ttime (take0 (l, bk, hp)) \<le> 4 + 2 * hc"
proof -
  let ?b = "bk ! 0" and ?p = "hd (bk ! 0)"
  have ok: "bk_ok bk hp" and l: "kv l" and bkt: "\<forall>t<Suc K. \<forall>p\<in>set (bk ! t). kv (fst p) \<and> l \<le> fst p \<and> tg l (fst p) = t"
    using inv by (simp_all add: rq_inv_def)
  have len: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  have pm: "?p \<in> set ?b" using ne by simp
  have pf: "kv (fst ?p)" "tg l (fst ?p) = 0" using bkt pm by auto
  show "fst (tval (take0 (l, bk, hp))) = ?p" by (simp add: take0_def)
  show pl: "fst ?p = l" using tg_zero[OF l pf(1)] pf(2) by simp
  have r: "recs (bk[0 := tl ?b]) + mset ?b = recs bk + mset (tl ?b)" by (rule recs_update[OF len]) simp
  have b: "mset ?b = mset (tl ?b) + {#?p#}" using ne by (cases ?b) simp_all
  show rr: "recs (bk[0 := tl ?b]) + {#?p#} = recs bk" using r b by (simp add: add_ac)
  show "?p \<in># recs bk" using recs_mem pm by blast
  show "fst (snd (tval (take0 (l, bk, hp)))) = l" by (simp add: take0_def)
  show "fst (snd (snd (tval (take0 (l, bk, hp))))) = bk[0 := tl ?b]" by (simp add: take0_def)
  have fin: "finite (occ bk)" by (rule occ_finite)
  have z: "0 \<in> occ bk" using ne by (simp add: occ_def)
  have hmin: "get_min hp = 0" using heap_min(2)[OF ok] z by (metis Min_le empty_iff fin le_zero_eq)
  have sz: "size hp \<le> K + 1" by (rule heap_size[OF ok])
  have lt: "ltree hp" and hh: "heap hp" and mt: "mset_tree hp = mset_set (occ bk)" using ok by (simp_all add: bk_ok_def)
  have ok': "bk_ok (bk[0 := tl ?b]) (if tl ?b = [] then del_min hp else hp)"
  proof (cases "tl ?b = []")
    case True
    have o: "occ (bk[0 := tl ?b]) = occ bk - {0}" using True len by (auto simp: occ_def nth_list_update)
    have "mset_tree (del_min hp) = mset_set (occ bk) - {#0#}" using mset_del_min[of hp] hmin mt by simp
    also have "\<dots> = mset_set (occ bk - {0})" using mset_set_Diff[OF fin, of "{0}"] z by simp
    finally show ?thesis using True o len lt hh by (simp add: bk_ok_def ltree_del_min heap_del_min)
  next
    case False
    have o: "occ (bk[0 := tl ?b]) = occ bk" using False ne len by (auto simp: occ_def nth_list_update)
    show ?thesis using False o len ok by (simp add: bk_ok_def)
  qed
  have bk': "\<forall>t<Suc K. \<forall>p\<in>set (bk[0 := tl ?b] ! t). kv (fst p) \<and> l \<le> fst p \<and> tg l (fst p) = t"
  proof (intro allI impI ballI)
    fix t p assume t: "t < Suc K" and p: "p \<in> set (bk[0 := tl ?b] ! t)"
    have "p \<in> set (bk ! t)"
    proof (cases "t = 0")
      case True
      then have "p \<in> set (tl ?b)" using p len by simp
      then show ?thesis using True ne by (cases ?b) auto
    next
      case False then show ?thesis using p by simp
    qed
    then show "kv (fst p) \<and> l \<le> fst p \<and> tg l (fst p) = t" using bkt t by blast
  qed
  have v: "snd (tval (take0 (l, bk, hp))) = (l, bk[0 := tl ?b], if tl ?b = [] then del_min hp else hp)"
    by (simp add: take0_def)
  show "rq_inv (snd (tval (take0 (l, bk, hp))))" unfolding v rq_inv_def prod.case using ok' bk' l by blast
  have "T_del_min hp \<le> 2 * hc" by (rule T_del_min_hc[OF lt sz])
  then show "ttime (take0 (l, bk, hp)) \<le> 4 + 2 * hc" using log_size_hc[OF sz] by (simp add: take0_def)
qed

definition rq_push :: "'key \<times> 'a::mag \<Rightarrow> ('key, 'a::mag) rq \<Rightarrow> ('key, 'a::mag) rq tick" where
  "rq_push p q = (case q of (l, bk, hp) \<Rightarrow> do {
     t \<leftarrow> tagc l (fst p);
     s \<leftarrow> put t p (bk, hp);
     tret (l, fst s, snd s) })"

theorem rq_push_spec:
  assumes inv: "rq_inv (l, bk, hp)" and p: "kv (fst p)" "l \<le> fst p"
  shows "rq_inv (tval (rq_push p (l, bk, hp)))" "fst (tval (rq_push p (l, bk, hp))) = l"
    "recs (fst (snd (tval (rq_push p (l, bk, hp))))) = recs bk + {#p#}"
    "int (ttime (rq_push p (l, bk, hp))) + pot (tval (rq_push p (l, bk, hp)))
      \<le> pot (l, bk, hp) + int ct + 4 + int cp * int k + 2 * int hc"
proof -
  let ?t = "tg l (fst p)"
  have ok: "bk_ok bk hp" and l: "kv l" and bkt: "\<forall>t<Suc K. \<forall>q\<in>set (bk ! t). kv (fst q) \<and> l \<le> fst q \<and> tg l (fst q) = t"
    using inv by (simp_all add: rq_inv_def)
  have len: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  have t: "?t < Suc K" using tg_le[OF l p(1)] by simp
  note tc = tagc_spec[OF l p(1)]
  let ?bk = "bk[?t := p # bk ! ?t]" and ?hp = "if bk ! ?t = [] then Leftist_Heap.insert ?t hp else hp"
  have v0: "tval (rq_push p (l, bk, hp)) = (l, fst (tval (put ?t p (bk, hp))), snd (tval (put ?t p (bk, hp))))"
    by (simp add: rq_push_def tc(1))
  have v: "tval (rq_push p (l, bk, hp)) = (l, ?bk, ?hp)" unfolding v0 put_spec(1)[OF ok t, of p] by simp
  have ok': "bk_ok ?bk ?hp" using put_spec(2)[OF ok t, of p] unfolding put_spec(1)[OF ok t, of p] by simp
  have bk': "\<forall>u<Suc K. \<forall>q\<in>set (?bk ! u). kv (fst q) \<and> l \<le> fst q \<and> tg l (fst q) = u"
  proof (intro allI impI ballI)
    fix u q assume u: "u < Suc K" and q: "q \<in> set (?bk ! u)"
    show "kv (fst q) \<and> l \<le> fst q \<and> tg l (fst q) = u"
    proof (cases "u = ?t")
      case True
      have "?bk ! u = p # bk ! ?t" using True len t by simp
      then have "q = p \<or> q \<in> set (bk ! u)" using q True by simp
      then show ?thesis using True p bkt u by auto
    next
      case False
      then have "q \<in> set (bk ! u)" using q by simp
      then show ?thesis using bkt u by blast
    qed
  qed
  show "rq_inv (tval (rq_push p (l, bk, hp)))" unfolding v rq_inv_def prod.case using ok' bk' l by blast
  show "fst (tval (rq_push p (l, bk, hp))) = l" unfolding v by simp
  have rr: "recs ?bk + mset (bk ! ?t) = recs bk + mset (p # bk ! ?t)" by (rule recs_update[OF len t])
  then have rec: "recs ?bk = recs bk + {#p#}" by (simp add: add_ac)
  show "recs (fst (snd (tval (rq_push p (l, bk, hp))))) = recs bk + {#p#}" unfolding v using rec by simp
  let ?M = "recs bk"
  have c: "card (onz l ?M) \<le> card (onz l (?M + {#p#}))"
    by (rule card_mono[OF onz_finite]) (auto simp: onz_def)
  have h: "hgt l (fst p) \<le> k" by (rule hgt_le[OF l p(1)])
  have pt: "ttime (put ?t p (bk, hp)) \<le> 4 + hc"
    using put_spec(4)[OF ok t, of p] by (cases "bk ! ?t = []") simp_all
  have tm0: "ttime (rq_push p (l, bk, hp)) = ttime (tagc l (fst p)) + ttime (put ?t p (bk, hp))"
    by (simp add: rq_push_def tc(1))
  have "ttime (rq_push p (l, bk, hp)) \<le> ct + 4 + hc" using pt tc(2) unfolding tm0 by linarith
  then have "int (ttime (rq_push p (l, bk, hp))) \<le> int (ct + 4 + hc)" by (simp only: of_nat_le_iff)
  then have tm: "int (ttime (rq_push p (l, bk, hp))) \<le> int ct + 4 + int hc" by simp
  have s0: "int (\<Sum>q\<in>#?M + {#p#}. hgt l (fst q)) \<le> int (\<Sum>q\<in>#?M. hgt l (fst q)) + int k" using h by simp
  have "int cp * int (\<Sum>q\<in>#?M + {#p#}. hgt l (fst q)) \<le> int cp * (int (\<Sum>q\<in>#?M. hgt l (fst q)) + int k)"
    by (rule mult_left_mono[OF s0]) simp
  then have s1: "int cp * int (\<Sum>q\<in>#?M + {#p#}. hgt l (fst q)) \<le> int cp * int (\<Sum>q\<in>#?M. hgt l (fst q)) + int cp * int k"
    by (simp only: distrib_left)
  have s2: "int hc * (int (size (?M + {#p#})) - int (card (onz l (?M + {#p#}))))
      \<le> int hc * (int (size ?M) - int (card (onz l ?M))) + int hc"
  proof -
    have "int hc * (int (size (?M + {#p#})) - int (card (onz l (?M + {#p#}))))
        \<le> int hc * ((int (size ?M) - int (card (onz l ?M))) + 1)"
      by (rule mult_left_mono) (use c in simp_all)
    then show ?thesis by (simp add: algebra_simps)
  qed
  have e1: "pot (l, ?bk, ?hp) = int cp * int (\<Sum>q\<in>#?M + {#p#}. hgt l (fst q)) +
      int hc * (int (size (?M + {#p#})) - int (card (onz l (?M + {#p#}))))"
    by (simp only: pot_def prod.case rec)
  have e0: "pot (l, bk, hp) = int cp * int (\<Sum>q\<in>#?M. hgt l (fst q)) + int hc * (int (size ?M) - int (card (onz l ?M)))"
    by (simp only: pot_def prod.case)
  show "int (ttime (rq_push p (l, bk, hp))) + pot (tval (rq_push p (l, bk, hp))) \<le> pot (l, bk, hp) + int ct + 4 + int cp * int k + 2 * int hc"
    unfolding v e1 e0 using tm s1 s2 by linarith
qed


lemma sum_filter_all:
  "(\<forall>y\<in>#M. f y < (n::nat)) \<Longrightarrow> (\<Sum>u<n. filter_mset (\<lambda>y. f y = u) M) = M"
proof (induction M)
  case empty then show ?case by simp
next
  case (add y M)
  have ih: "(\<Sum>u<n. filter_mset (\<lambda>z. f z = u) M) = M" using add by simp
  have d0: "(\<Sum>u<n. if f y = u then {#y#} else {#}) = (if f y \<in> {..<n} then {#y#} else {#})"
    by (rule sum.delta'[OF finite_lessThan])
  have d: "(\<Sum>u<n. if f y = u then {#y#} else {#}) = {#y#}" using d0 add.prems by simp
  have "(\<Sum>u<n. filter_mset (\<lambda>z. f z = u) (add_mset y M)) = (\<Sum>u<n. filter_mset (\<lambda>z. f z = u) M + (if f y = u then {#y#} else {#}))"
    by (rule sum.cong) auto
  also have "\<dots> = (\<Sum>u<n. filter_mset (\<lambda>z. f z = u) M) + (\<Sum>u<n. if f y = u then {#y#} else {#})"
    by (rule sum.distrib)
  also have "\<dots> = M + {#y#}" unfolding ih d ..
  finally show ?case by simp
qed

lemma sum_ind_size: "(\<Sum>y\<in>#M. if P y then 1 else 0) = size (filter_mset P M)"
  by (induction M) auto

lemma onz_add0: "tg l (fst p) = 0 \<Longrightarrow> onz l (M + {#p#}) = onz l M"
  by (auto simp: onz_def)

definition rq_pop :: "('key, 'a::mag) rq \<Rightarrow> (('key \<times> 'a::mag) \<times> ('key, 'a::mag) rq) tick" where
  "rq_pop q = (case q of (l, bk, hp) \<Rightarrow> do {
     t \<leftarrow> step 2 (get_min hp);
     if t = 0 then take0 (l, bk, hp) else do {
       b \<leftarrow> step 3 (bk ! t);
       m \<leftarrow> min_rec (hd b) (tl b);
       bk' \<leftarrow> step 1 (bk[t := []]);
       hp' \<leftarrow> hdel hp;
       s \<leftarrow> spread (fst m) b (bk', hp');
       take0 (fst m, fst s, snd s) } })"

theorem rq_pop_spec:
  assumes inv: "rq_inv (l, bk, hp)" and ne: "recs bk \<noteq> {#}"
  defines "res \<equiv> tval (rq_pop (l, bk, hp))"
  shows "fst res \<in># recs bk" "\<forall>p\<in>#recs bk. fst (fst res) \<le> fst p"
    "rq_inv (snd res)" "fst (snd res) = fst (fst res)"
    "recs (fst (snd (snd res))) + {#fst res#} = recs bk"
    "int (ttime (rq_pop (l, bk, hp))) + pot (snd res) \<le> pot (l, bk, hp) + 11 + 5 * int hc"
proof -
  have ok: "bk_ok bk hp" and l: "kv l" and bkt: "\<forall>t<Suc K. \<forall>q\<in>set (bk ! t). kv (fst q) \<and> l \<le> fst q \<and> tg l (fst q) = t"
    using inv by (simp_all add: rq_inv_def)
  have len: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  let ?M = "recs bk"
  obtain p0 where p0: "p0 \<in># ?M" using ne by (meson multiset_nonemptyE)
  have occne: "occ bk \<noteq> {}" using inv_recs(3,4)[OF inv p0] by (auto simp: occ_def)
  have fin: "finite (occ bk)" by (rule occ_finite)
  define t0 where "t0 = Min (occ bk)"
  have t0occ: "t0 \<in> occ bk" unfolding t0_def by (rule Min_in[OF fin occne])
  have t0min: "\<forall>u\<in>occ bk. t0 \<le> u" unfolding t0_def using fin by simp
  have gm: "get_min hp = t0" using heap_min(2)[OF ok occne] t0_def by simp
  have t0K: "t0 < Suc K" and bt0: "bk ! t0 \<noteq> []" using t0occ by (simp_all add: occ_def)
  have sz: "size hp \<le> K + 1" by (rule heap_size[OF ok])
  have lt: "ltree hp" and hh: "heap hp" and mt: "mset_tree hp = mset_set (occ bk)" using ok by (simp_all add: bk_ok_def)
  have e0: "pot (l, bk, hp) = int cp * int (\<Sum>q\<in>#?M. hgt l (fst q)) + int hc * (int (size ?M) - int (card (onz l ?M)))"
    by (simp only: pot_def prod.case)
  have all: "fst res \<in># ?M \<and> (\<forall>p\<in>#?M. fst (fst res) \<le> fst p) \<and> rq_inv (snd res) \<and> fst (snd res) = fst (fst res) \<and>
    recs (fst (snd (snd res))) + {#fst res#} = ?M \<and>
    int (ttime (rq_pop (l, bk, hp))) + pot (snd res) \<le> pot (l, bk, hp) + 11 + 5 * int hc"
  proof (cases "t0 = 0")
    case True
    have b0: "bk ! 0 \<noteq> []" using bt0 True by simp
    have rv: "res = tval (take0 (l, bk, hp))" unfolding res_def rq_pop_def using gm True by simp
    have rt: "ttime (rq_pop (l, bk, hp)) = 2 + ttime (take0 (l, bk, hp))" unfolding rq_pop_def using gm True by simp
    note T = take0_spec[OF inv b0]
    let ?p = "hd (bk ! 0)" and ?bk = "bk[0 := tl (bk ! 0)]"
    define hp' where "hp' = snd (snd (snd res))"
    have s1: "fst (snd res) = l" using T(4) unfolding rv .
    have s2: "fst (snd (snd res)) = ?bk" using T(5) unfolding rv .
    have sres: "snd res = (l, ?bk, hp')" unfolding hp'_def using s1 s2 by (simp add: prod_eq_iff)
    have fres: "fst res = ?p" using T(1) unfolding rv .
    let ?M' = "recs ?bk"
    have MM: "?M = ?M' + {#?p#}" using T(7) by simp
    have h0: "hgt l (fst ?p) = 0" using T(2) hgt_self[of l] by simp
    have tz: "tg l (fst ?p) = 0" using T(2) tg_zero[OF l l] by simp
    have S: "(\<Sum>q\<in>#?M. hgt l (fst q)) = (\<Sum>q\<in>#?M'. hgt l (fst q))" unfolding MM using h0 by simp
    have O: "onz l ?M = onz l ?M'" unfolding MM by (rule onz_add0[OF tz])
    have Z: "size ?M = size ?M' + 1" unfolding MM by simp
    have e1: "pot (snd res) = int cp * int (\<Sum>q\<in>#?M'. hgt l (fst q)) + int hc * (int (size ?M') - int (card (onz l ?M')))"
      unfolding sres by (simp only: pot_def prod.case)
    have n: "ttime (rq_pop (l, bk, hp)) \<le> 6 + 2 * hc" using T(8) unfolding rt by linarith
    have "int (ttime (rq_pop (l, bk, hp))) \<le> int (6 + 2 * hc)" using n by (simp only: of_nat_le_iff)
    then have tm: "int (ttime (rq_pop (l, bk, hp))) \<le> 6 + 2 * int hc" by simp
    have d: "int hc * (int (size ?M' + 1) - int (card (onz l ?M'))) = int hc * (int (size ?M') - int (card (onz l ?M'))) + int hc"
      by (simp add: algebra_simps)
    have cost: "int (ttime (rq_pop (l, bk, hp))) + pot (snd res) \<le> pot (l, bk, hp) + 11 + 5 * int hc"
      unfolding e0 e1 S O Z d using tm by linarith
    have least: "\<forall>p\<in>#?M. fst (fst res) \<le> fst p" using inv_recs(2)[OF inv] T(2) fres by simp
    have ir: "rq_inv (snd res)" using T(6) unfolding rv .
    have f2: "fst (snd res) = fst (fst res)" using s1 fres T(2) by simp
    have inres: "fst res \<in># ?M" using T(3) fres by simp
    have rec: "recs (fst (snd (snd res))) + {#fst res#} = ?M" using s2 fres T(7) by simp
    show ?thesis using inres least ir f2 rec cost by blast
  next
    case False
    let ?b = "bk ! t0"
    define m where "m = tval (min_rec (hd ?b) (tl ?b))"
    define x where "x = fst m"
    have mr0: "m \<in> set (hd ?b # tl ?b) \<and> (\<forall>y\<in>set (hd ?b # tl ?b). fst m \<le> fst y) \<and>
        ttime (min_rec (hd ?b) (tl ?b)) = 2 * length (tl ?b) + 1"
      unfolding m_def by (rule min_rec_spec)
    have ht: "hd ?b # tl ?b = ?b" using bt0 by simp
    have mr: "m \<in> set ?b" "\<forall>y\<in>set ?b. fst m \<le> fst y" "ttime (min_rec (hd ?b) (tl ?b)) = 2 * length (tl ?b) + 1"
      using mr0 unfolding ht by simp_all
    have xb: "kv x" "l \<le> x" "tg l x = t0" using bkt t0K mr(1) unfolding x_def by auto
    have xmin: "\<forall>q\<in>#?M. x \<le> fst q"
    proof -
      have S: "\<forall>y\<in>fst ` set_mset ?M. kv y \<and> l \<le> y" using inv_recs(1,2)[OF inv] by blast
      have xS: "x \<in> fst ` set_mset ?M" using mr(1) recs_mem t0K unfolding x_def by blast
      have bucket: "\<forall>y\<in>fst ` set_mset ?M. tg l x \<le> tg l y"
      proof
        fix y assume "y \<in> fst ` set_mset ?M"
        then obtain q where q: "q \<in># ?M" "y = fst q" by blast
        have "tg l (fst q) \<in> occ bk" using inv_recs(3,4)[OF inv q(1)] by (auto simp: occ_def)
        then show "tg l x \<le> tg l y" using t0min xb(3) q(2) by simp
      qed
      have within: "\<forall>y\<in>fst ` set_mset ?M. tg l y = tg l x \<longrightarrow> x \<le> y"
      proof (intro ballI impI)
        fix y assume y: "y \<in> fst ` set_mset ?M" and e: "tg l y = tg l x"
        then obtain q where q: "q \<in># ?M" "y = fst q" by blast
        have "q \<in> set ?b" using inv_recs(4)[OF inv q(1)] e q(2) xb(3) by simp
        then show "x \<le> y" using mr(2) q(2) unfolding x_def by blast
      qed
      have "\<forall>y\<in>fst ` set_mset ?M. x \<le> y" by (rule tg_lowest[OF S l xS bucket within])
      then show ?thesis by blast
    qed
    define bk1 where "bk1 = bk[t0 := []]"
    define hp1 where "hp1 = del_min hp"
    have o1: "occ bk1 = occ bk - {t0}" unfolding bk1_def using len t0K by (auto simp: occ_def nth_list_update)
    have ok1: "bk_ok bk1 hp1"
    proof -
      have "mset_tree hp1 = mset_set (occ bk) - {#t0#}" unfolding hp1_def using mset_del_min[of hp] gm mt by simp
      also have "\<dots> = mset_set (occ bk - {t0})" using mset_set_Diff[OF fin, of "{t0}"] t0occ by simp
      finally have m1: "mset_tree hp1 = mset_set (occ bk1)" using o1 by simp
      have l1: "length bk1 = Suc K" by (simp add: bk1_def len)
      have h1: "ltree hp1" "heap hp1" by (simp_all add: hp1_def ltree_del_min[OF lt] heap_del_min[OF hh])
      show ?thesis unfolding bk_ok_def using m1 l1 h1 by blast
    qed
    have bf: "\<forall>q\<in>set ?b. kv (fst q) \<and> l \<le> fst q \<and> tg l (fst q) = t0" using bkt t0K by blast
    have keys: "\<forall>q\<in>set ?b. tg x (fst q) < Suc K" using tg_le[OF xb(1)] bf by (simp add: le_imp_less_Suc)
    have kb: "\<forall>q\<in>set ?b. kv (fst q)" using bf by blast
    define s2 where "s2 = tval (spread x ?b (bk1, hp1))"
    define bk2 where "bk2 = fst s2"
    define hp2 where "hp2 = snd s2"
    have ok2: "bk_ok bk2 hp2" using spread_spec(1)[OF ok1 xb(1) kb] unfolding bk2_def hp2_def s2_def .
    have m2: "\<forall>u<Suc K. mset (bk2 ! u) = mset (bk1 ! u) + filter_mset (\<lambda>q. tg x (fst q) = u) (mset ?b)"
      using spread_spec(2)[OF ok1 xb(1) kb] unfolding bk2_def s2_def .
    have tsp: "ttime (spread x ?b (bk1, hp1)) \<le> 1 + (ct + 4) * length ?b + hc * card (occ bk2 - occ bk1)"
      using spread_spec(4)[OF ok1 xb(1) kb] unfolding bk2_def s2_def .
    have below: "\<forall>q\<in>set ?b. tg x (fst q) < t0"
    proof
      fix q assume q: "q \<in> set ?b"
      have qf: "kv (fst q)" "l \<le> fst q" "tg l (fst q) = t0" using bf q by auto
      have xq: "x \<le> fst q" using mr(2) q unfolding x_def by blast
      have "0 < tg l x" using xb(3) False by simp
      then have "tg x (fst q) < tg l (fst q)" using tg_advance(3)[OF l xb(1) qf(1) xb(2) xq] xb(3) qf(3) by simp
      then show "tg x (fst q) < t0" using qf(3) by simp
    qed
    have e2: "bk2 ! t0 = []"
    proof -
      have a: "mset (bk2 ! t0) = mset (bk1 ! t0) + filter_mset (\<lambda>q. tg x (fst q) = t0) (mset ?b)" using m2 t0K by blast
      have b1: "bk1 ! t0 = []" unfolding bk1_def using len t0K by simp
      have "filter (\<lambda>q. tg x (fst q) = t0) ?b = []" by (rule filter_False) (use below in auto)
      then have "filter_mset (\<lambda>q. tg x (fst q) = t0) (mset ?b) = {#}" by (simp flip: mset_filter)
      then show ?thesis using a b1 by simp
    qed
    have bkt2: "\<forall>u<Suc K. \<forall>q\<in>set (bk2 ! u). kv (fst q) \<and> x \<le> fst q \<and> tg x (fst q) = u"
    proof (intro allI impI ballI)
      fix u q assume u: "u < Suc K" and q: "q \<in> set (bk2 ! u)"
      have mu: "mset (bk2 ! u) = mset (bk1 ! u) + filter_mset (\<lambda>q. tg x (fst q) = u) (mset ?b)" using m2 u by blast
      have "q \<in># mset (bk2 ! u)" using q by simp
      then have "q \<in># mset (bk1 ! u) + filter_mset (\<lambda>q. tg x (fst q) = u) (mset ?b)" by (simp only: mu)
      then consider "q \<in> set (bk1 ! u)" | "q \<in> set ?b" "tg x (fst q) = u" by auto
      then show "kv (fst q) \<and> x \<le> fst q \<and> tg x (fst q) = u"
      proof cases
        case 1
        have ut: "u \<noteq> t0" using 1 unfolding bk1_def using len t0K by auto
        have qb: "q \<in> set (bk ! u)" using 1 ut unfolding bk1_def by simp
        have qf: "kv (fst q)" "l \<le> fst q" "tg l (fst q) = u" using bkt u qb by auto
        have uocc: "u \<in> occ bk" using qb u by (auto simp: occ_def)
        have tu: "t0 < u" using t0min uocc ut by fastforce
        have xq: "x \<le> fst q" using xmin recs_mem qb u by blast
        have "tg x (fst q) = tg l (fst q)" using tg_advance(2)[OF l xb(1) qf(1) xb(2) xq] xb(3) qf(3) tu by simp
        then show ?thesis using qf xq by simp
      next
        case 2
        have "x \<le> fst q" using mr(2) 2(1) unfolding x_def by blast
        then show ?thesis using 2 bf by auto
      qed
    qed
    have inv2: "rq_inv (x, bk2, hp2)" unfolding rq_inv_def prod.case using xb(1) ok2 bkt2 by blast
    have r1: "recs bk1 + mset ?b = ?M" using recs_update[OF len t0K, of "[]"] unfolding bk1_def by simp
    have r2: "recs bk2 = recs bk1 + mset ?b"
    proof -
      have "recs bk2 = (\<Sum>u<Suc K. mset (bk1 ! u) + filter_mset (\<lambda>q. tg x (fst q) = u) (mset ?b))"
        unfolding recs_def by (rule sum.cong) (use m2 in auto)
      also have "\<dots> = recs bk1 + (\<Sum>u<Suc K. filter_mset (\<lambda>q. tg x (fst q) = u) (mset ?b))"
        by (simp add: sum.distrib recs_def)
      also have "(\<Sum>u<Suc K. filter_mset (\<lambda>q. tg x (fst q) = u) (mset ?b)) = mset ?b"
        by (rule sum_filter_all) (use keys in auto)
      finally show ?thesis .
    qed
    have r: "recs bk2 = ?M" using r1 r2 by simp
    have tx: "tg x x = 0" using tg_zero[OF xb(1) xb(1)] by simp
    have z2: "bk2 ! 0 \<noteq> []"
    proof -
      have "m \<in># filter_mset (\<lambda>q. tg x (fst q) = 0) (mset ?b)" using mr(1) tx unfolding x_def by simp
      then have "m \<in># mset (bk2 ! 0)" using m2 by simp
      then show ?thesis by auto
    qed
    note T = take0_spec[OF inv2 z2]
    have rv: "res = tval (take0 (x, bk2, hp2))"
      unfolding res_def rq_pop_def using gm False
      by (simp add: x_def m_def bk1_def hp1_def s2_def bk2_def hp2_def)
    have rt: "ttime (rq_pop (l, bk, hp)) = 6 + ttime (min_rec (hd ?b) (tl ?b)) + max (T_del_min hp) (2 * Discrete.log (size hp + 1) + 2) +
        ttime (spread x ?b (bk1, hp1)) + ttime (take0 (x, bk2, hp2))"
      unfolding rq_pop_def using gm False
      by (simp add: x_def m_def bk1_def hp1_def s2_def bk2_def hp2_def)
    let ?p = "hd (bk2 ! 0)" and ?bk3 = "bk2[0 := tl (bk2 ! 0)]"
    define hp3 where "hp3 = snd (snd (snd res))"
    have s1: "fst (snd res) = x" using T(4) unfolding rv .
    have s2: "fst (snd (snd res)) = ?bk3" using T(5) unfolding rv .
    have sres: "snd res = (x, ?bk3, hp3)" unfolding hp3_def using s1 s2 by (simp add: prod_eq_iff)
    have fres: "fst res = ?p" using T(1) unfolding rv .
    let ?M3 = "recs ?bk3"
    have MM: "?M = ?M3 + {#?p#}" using T(7) r by simp
    have px: "fst ?p = x" using T(2) .
    have Sx: "(\<Sum>q\<in>#?M. hgt x (fst q)) = (\<Sum>q\<in>#?M3. hgt x (fst q))" unfolding MM using px hgt_self[of x] by simp
    have Ox: "onz x ?M = onz x ?M3" unfolding MM by (rule onz_add0) (simp add: px tx)
    have Z: "size ?M = size ?M3 + 1" unfolding MM by simp
    let ?B = "length ?b"
    have stock: "(\<Sum>q\<in>#?M. hgt x (fst q)) + ?B \<le> (\<Sum>q\<in>#?M. hgt l (fst q))"
    proof -
      let ?ind = "\<lambda>q. if 0 < tg l x \<and> tg l x = tg l (fst q) then 1 else 0 :: nat"
      have a: "(\<Sum>q\<in>#?M. hgt x (fst q) + ?ind q) \<le> (\<Sum>q\<in>#?M. hgt l (fst q))"
      proof (rule sum_mset_mono)
        fix q assume q: "q \<in># ?M"
        show "hgt x (fst q) + ?ind q \<le> hgt l (fst q)"
          by (rule hgt_paid[OF l xb(1) inv_recs(1)[OF inv q] xb(2) xmin[rule_format, OF q]])
      qed
      have b: "(\<Sum>q\<in>#?M. ?ind q) = ?B"
      proof -
        have "(\<Sum>q\<in>#?M. ?ind q) = size (filter_mset (\<lambda>q. 0 < tg l x \<and> tg l x = tg l (fst q)) ?M)" by (rule sum_ind_size)
        also have "filter_mset (\<lambda>q. 0 < tg l x \<and> tg l x = tg l (fst q)) ?M = filter_mset (\<lambda>q. tg l (fst q) = t0) ?M"
          using xb(3) False by (intro filter_mset_cong) auto
        also have "\<dots> = mset ?b" by (rule bucket_filter[OF inv t0K])
        finally show ?thesis by simp
      qed
      have c: "(\<Sum>q\<in>#?M. hgt x (fst q) + ?ind q) = (\<Sum>q\<in>#?M. hgt x (fst q)) + (\<Sum>q\<in>#?M. ?ind q)"
        by (rule sum_mset.distrib)
      show ?thesis using a b c by linarith
    qed
    let ?A = "onz l ?M" and ?C = "onz x ?M"
    have act: "card (occ bk2 - occ bk1) \<le> card (?C - ?A) + 1"
    proof -
      have sub: "occ bk2 - occ bk1 \<subseteq> Set.insert 0 (?C - ?A)"
      proof
        fix u assume u: "u \<in> occ bk2 - occ bk1"
        show "u \<in> Set.insert 0 (?C - ?A)"
        proof (cases "u = 0")
          case True then show ?thesis by simp
        next
          case nz: False
          have uK: "u < Suc K" and ne2: "bk2 ! u \<noteq> []" using u by (simp_all add: occ_def)
          obtain q where q: "q \<in> set (bk2 ! u)" using ne2 by (cases "bk2 ! u") auto
          have tq: "tg x (fst q) = u" using bkt2 uK q by blast
          have "q \<in># recs bk2" using recs_mem uK q by blast
          then have qM: "q \<in># ?M" using r by simp
          have "u \<in> (\<lambda>p. tg x (fst p)) ` set_mset ?M" using tq qM by blast
          then have uC: "u \<in> ?C" using nz unfolding onz_def by blast
          have uA: "u \<notin> ?A"
          proof
            assume "u \<in> ?A"
            then obtain q' where q': "q' \<in># ?M" "tg l (fst q') = u" unfolding onz_def by blast
            have "q' \<in> set (bk ! u)" using inv_recs(4)[OF inv q'(1)] q'(2) by simp
            then have "u \<in> occ bk" using uK by (auto simp: occ_def)
            moreover have "u \<noteq> t0" using e2 ne2 by auto
            ultimately have "u \<in> occ bk1" using o1 by simp
            then show False using u by simp
          qed
          show ?thesis using uC uA by simp
        qed
      qed
      have "card (occ bk2 - occ bk1) \<le> card (Set.insert 0 (?C - ?A))"
        by (rule card_mono) (use onz_finite sub in auto)
      also have "\<dots> \<le> card (?C - ?A) + 1" by (simp add: card_insert_if onz_finite)
      finally show ?thesis .
    qed
    have vanish: "card (?A - ?C) \<le> 1"
    proof -
      have "?A - ?C \<subseteq> {t0}"
      proof
        fix u assume u: "u \<in> ?A - ?C"
        then obtain q where q: "q \<in># ?M" "tg l (fst q) = u" "u \<noteq> 0" unfolding onz_def by blast
        show "u \<in> {t0}"
        proof (rule ccontr)
          assume "u \<notin> {t0}"
          have "q \<in> set (bk ! u)" using inv_recs(4)[OF inv q(1)] q(2) by simp
          then have "u \<in> occ bk" using inv_recs(3)[OF inv q(1)] q(2) by (auto simp: occ_def)
          then have tu: "t0 < u" using t0min \<open>u \<notin> {t0}\<close> by fastforce
          have "tg x (fst q) = tg l (fst q)"
            using tg_advance(2)[OF l xb(1) inv_recs(1)[OF inv q(1)] xb(2) xmin[rule_format, OF q(1)]] xb(3) q(2) tu by simp
          then have "u \<in> ?C" using q unfolding onz_def by force
          then show False using u by simp
        qed
      qed
      then show ?thesis using card_mono[of "{t0}" "?A - ?C"] by simp
    qed
    have chg: "card ?A + card (?C - ?A) = card ?C + card (?A - ?C)"
      by (rule change_of_tags[OF zero_less_one onz_finite onz_finite])
    have e1: "pot (snd res) = int cp * int (\<Sum>q\<in>#?M3. hgt x (fst q)) + int hc * (int (size ?M3) - int (card (onz x ?M3)))"
      unfolding sres by (simp only: pot_def prod.case)
    have tdm: "max (T_del_min hp) (2 * Discrete.log (size hp + 1) + 2) \<le> 2 * hc"
      using T_del_min_hc[OF lt sz] log_size_hc[OF sz] by simp
    have lb: "length (tl ?b) + 1 = ?B" using bt0 by (cases ?b) auto
    have tm: "int (ttime (rq_pop (l, bk, hp))) \<le> 11 + int cp * int ?B + 4 * int hc + int hc * int (card (occ bk2 - occ bk1))"
    proof -
      have "ttime (rq_pop (l, bk, hp)) \<le> 6 + (2 * length (tl ?b) + 1) + 2 * hc +
          (1 + (ct + 4) * ?B + hc * card (occ bk2 - occ bk1)) + (4 + 2 * hc)"
        unfolding rt mr(3) using tdm tsp T(8) by linarith
      moreover have "cp * ?B = (ct + 4) * ?B + 2 * ?B" by (simp add: algebra_simps)
      ultimately have "ttime (rq_pop (l, bk, hp)) \<le> 11 + cp * ?B + 4 * hc + hc * card (occ bk2 - occ bk1)" using lb by linarith
      then have "int (ttime (rq_pop (l, bk, hp))) \<le> int (11 + cp * ?B + 4 * hc + hc * card (occ bk2 - occ bk1))"
        by (simp only: of_nat_le_iff)
      then show ?thesis by simp
    qed
    let ?act = "card (occ bk2 - occ bk1)"
    have i1: "int ?act \<le> int (card (?C - ?A)) + 1" using act by simp
    have i2: "int (card (?A - ?C)) \<le> 1" using vanish by simp
    have i3: "int (card ?A) + int (card (?C - ?A)) = int (card ?C) + int (card (?A - ?C))"
      using arg_cong[OF chg, of int] by simp
    have i4: "int (size ?M) = int (size ?M3) + 1" using arg_cong[OF Z, of int] by simp
    have cc: "int ?act + (int (size ?M3) - int (card ?C)) \<le> (int (size ?M) - int (card ?A)) + 1"
      using i1 i2 i3 i4 by linarith
    have hcm: "int hc * int ?act + int hc * (int (size ?M3) - int (card ?C)) \<le> int hc * (int (size ?M) - int (card ?A)) + int hc"
    proof -
      have "int hc * (int ?act + (int (size ?M3) - int (card ?C))) \<le> int hc * ((int (size ?M) - int (card ?A)) + 1)"
        by (rule mult_left_mono[OF cc]) simp
      then show ?thesis by (simp only: distrib_left mult_1_right)
    qed
    have st0: "(\<Sum>q\<in>#?M3. hgt x (fst q)) + ?B \<le> (\<Sum>q\<in>#?M. hgt l (fst q))"
      using stock unfolding Sx .
    have "int ((\<Sum>q\<in>#?M3. hgt x (fst q)) + ?B) \<le> int (\<Sum>q\<in>#?M. hgt l (fst q))"
      using st0 by (simp only: of_nat_le_iff)
    then have st1: "int (\<Sum>q\<in>#?M3. hgt x (fst q)) + int ?B \<le> int (\<Sum>q\<in>#?M. hgt l (fst q))"
      by (simp only: of_nat_add)
    have "int cp * (int (\<Sum>q\<in>#?M3. hgt x (fst q)) + int ?B) \<le> int cp * int (\<Sum>q\<in>#?M. hgt l (fst q))"
      by (rule mult_left_mono[OF st1]) simp
    then have st: "int cp * int (\<Sum>q\<in>#?M3. hgt x (fst q)) + int cp * int ?B \<le> int cp * int (\<Sum>q\<in>#?M. hgt l (fst q))"
      by (simp only: distrib_left)
    have cost: "int (ttime (rq_pop (l, bk, hp))) + pot (snd res) \<le> pot (l, bk, hp) + 11 + 5 * int hc"
      unfolding e0 e1 Ox[symmetric] using tm hcm st by linarith
    have least: "\<forall>q\<in>#?M. fst (fst res) \<le> fst q" using xmin px fres by simp
    have inres: "fst res \<in># ?M" using T(3) r fres by simp
    have rec3: "recs (fst (snd (snd res))) + {#fst res#} = ?M" using MM s2 fres by simp
    have ir: "rq_inv (snd res)" using T(6) unfolding rv .
    have f2: "fst (snd res) = fst (fst res)" using s1 fres px by simp
    show ?thesis using inres least ir f2 rec3 cost by blast
  qed
  then show "fst res \<in># recs bk" "\<forall>p\<in>#recs bk. fst (fst res) \<le> fst p"
    "rq_inv (snd res)" "fst (snd res) = fst (fst res)"
    "recs (fst (snd (snd res))) + {#fst res#} = recs bk"
    "int (ttime (rq_pop (l, bk, hp))) + pot (snd res) \<le> pot (l, bk, hp) + 11 + 5 * int hc"
    by blast+
qed


definition rq_empty :: "'key \<Rightarrow> ('key, 'a::mag) rq" where "rq_empty l = (l, replicate (Suc K) [], Leaf)"

lemma occ_empty: "occ (replicate (Suc K) []) = {}"
  by (auto simp: occ_def simp del: replicate_Suc)

lemma recs_empty: "recs (replicate (Suc K) []) = {#}"
  unfolding recs_def by (rule sum.neutral) (simp del: replicate_Suc)

lemma bk_ok_empty: "bk_ok (replicate (Suc K) []) Leaf"
  unfolding bk_ok_def occ_empty by (simp del: replicate_Suc)

lemma rq_empty:
  assumes "kv l"
  shows "rq_inv (rq_empty l)" "recs (fst (snd (rq_empty l))) = {#}" "pot (rq_empty l) = 0"
proof -
  show "rq_inv (rq_empty l)" unfolding rq_empty_def rq_inv_def prod.case
    using assms bk_ok_empty by (simp del: replicate_Suc)
  show "recs (fst (snd (rq_empty l))) = {#}" by (simp add: rq_empty_def recs_empty del: replicate_Suc)
  show "pot (rq_empty l) = 0" by (simp add: rq_empty_def pot_def onz_def recs_empty del: replicate_Suc)
qed

subsection \<open>Magnitudes\<close>

text \<open>The queue stores the keys and payloads of its records, tags of at most \<open>K\<close> and heap
  ranks. A rank is at most the size of its heap, and the heap holds each occupied tag once, so
  ranks are at most \<open>K + 1\<close>. So a bound \<open>B \<ge> K + 1\<close> on the records bounds every number
  the queue stores, provided the tag computation stays below \<open>B\<close> as well.\<close>

lemma mag_lheap: "ltree (h :: nat lheap) \<Longrightarrow> (\<forall>a\<in>#mset_tree h. a \<le> B) \<Longrightarrow> size h \<le> B \<Longrightarrow> mag h \<le> B"
proof (induction h)
  case Leaf then show ?case by simp
next
  case (Node l x r)
  obtain a n where x: "x = (a, n)" by fastforce
  have lr: "n = min_height r + 1" "ltree l" "ltree r" using Node.prems(1) by (simp_all add: x)
  have "min_height r \<le> size r" using min_height_le_height[of r] height_le_size_tree[of r] by linarith
  then have "n \<le> B" using lr(1) Node.prems(3) by simp
  moreover have "mag l \<le> B" using Node.IH(1)[OF lr(2)] Node.prems(2,3) by (simp add: x)
  moreover have "mag r \<le> B" using Node.IH(2)[OF lr(3)] Node.prems(2,3) by (simp add: x)
  ultimately show ?case using Node.prems(2) by (simp add: x)
qed

lemma heap_bound:
  assumes ok: "bk_ok bk hp"
  shows "ltree hp" "\<forall>a\<in>#mset_tree hp. a \<le> K" "size hp \<le> Suc K"
proof -
  show "ltree hp" using ok by (simp add: bk_ok_def)
  have "mset_tree hp = mset_set (occ bk)" using ok by (simp add: bk_ok_def)
  then show "\<forall>a\<in>#mset_tree hp. a \<le> K" using occ_finite(1)[of bk] by (auto simp: occ_def)
  show "size hp \<le> Suc K" using heap_size[OF ok] by simp
qed

lemma heap_mag: "bk_ok bk hp \<Longrightarrow> mag hp \<le> Suc K"
  using heap_bound[of bk hp] by (intro mag_lheap) auto

lemma del_min_mag: "bk_ok bk hp \<Longrightarrow> mag (del_min hp) \<le> Suc K"
proof -
  assume ok: "bk_ok bk hp"
  note h = heap_bound[OF ok]
  have m: "mset_tree (del_min hp) \<subseteq># mset_tree hp" by (simp add: mset_del_min)
  have "size (del_min hp) \<le> size hp"
  proof -
    have "size (mset_tree (del_min hp)) \<le> size (mset_tree hp)" using m by (rule size_mset_mono)
    then show ?thesis by (simp add: size_mset_tree)
  qed
  moreover have "\<forall>a\<in>#mset_tree (del_min hp). a \<le> Suc K"
  proof
    fix a assume "a \<in># mset_tree (del_min hp)"
    then have "a \<in># mset_tree hp" by (rule mset_subset_eqD[OF m])
    then show "a \<le> Suc K" using h(2) by fastforce
  qed
  ultimately show ?thesis using h ltree_del_min[OF h(1)] by (intro mag_lheap) auto
qed

lemma recs_mag:
  assumes len: "length bk = Suc K"
  shows "mag bk \<le> B \<longleftrightarrow> (\<forall>p\<in>#recs bk. mag p \<le> B)"
proof -
  have "mag bk \<le> B \<longleftrightarrow> (\<forall>t<Suc K. mag (bk ! t) \<le> B)"
    unfolding mag_list_le[of bk] using len by (metis in_set_conv_nth)
  also have "\<dots> \<longleftrightarrow> (\<forall>t<Suc K. \<forall>p\<in>set (bk ! t). mag p \<le> B)" by (simp only: mag_list_le)
  finally have "mag bk \<le> B \<longleftrightarrow> (\<forall>t<Suc K. \<forall>p\<in>set (bk ! t). mag p \<le> B)" .
  then show ?thesis using recs_mem by blast
qed

lemma put_mag:
  assumes ok: "bk_ok bk hp" and t: "t < Suc K" and B: "Suc K \<le> B" "mag bk \<le> B" "mag p \<le> B"
  shows "tmag (put t p (bk, hp)) \<le> B" "mag (fst (tval (put t p (bk, hp)))) \<le> B"
proof -
  have len: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  have b: "mag (bk ! t) \<le> B" using B(2) len t by simp
  have ok1: "bk_ok (fst (tval (put t p (bk, hp)))) (snd (tval (put t p (bk, hp))))" by (rule put_spec(2)[OF ok t])
  have h1: "mag (snd (tval (put t p (bk, hp)))) \<le> Suc K" by (rule heap_mag[OF ok1])
  have h0: "mag hp \<le> Suc K" by (rule heap_mag[OF ok])
  have u: "mag (bk[t := p # bk ! t]) \<le> B" using B b by simp
  show "mag (fst (tval (put t p (bk, hp)))) \<le> B" using u by (simp add: put_def)
  show "tmag (put t p (bk, hp)) \<le> B"
  proof (cases "bk ! t = []")
    case True
    have "mag (Leftist_Heap.insert t hp) \<le> Suc K" using h1 True by (simp add: put_def)
    then show ?thesis using True u b B(1) by (simp add: put_def)
  next
    case False
    then show ?thesis using h0 u b B(1) by (simp add: put_def)
  qed
qed

lemma spread_mag:
  assumes "bk_ok bk hp" "kv l" "\<forall>p\<in>set ps. kv (fst p)" "Suc K \<le> B" "mag bk \<le> B" "mag ps \<le> B"
    and tb: "\<And>x. kv x \<Longrightarrow> tmag (tagc l x) \<le> B"
  shows "tmag (spread l ps (bk, hp)) \<le> B \<and> mag (fst (tval (spread l ps (bk, hp)))) \<le> B"
  using assms(1-6)
proof (induction ps arbitrary: bk hp)
  case Nil then show ?case using heap_mag[OF Nil.prems(1)] by simp
next
  case (Cons p ps)
  let ?t = "tg l (fst p)"
  have kp: "kv (fst p)" using Cons.prems(3) by simp
  have t: "?t < Suc K" using tg_le[OF Cons.prems(2) kp] by simp
  note tc = tagc_spec[OF Cons.prems(2) kp]
  obtain bk1 hp1 where s: "tval (put ?t p (bk, hp)) = (bk1, hp1)" by (cases "tval (put ?t p (bk, hp))")
  have ok1: "bk_ok bk1 hp1" using put_spec(2)[OF Cons.prems(1) t, of p] s by simp
  have mp: "mag p \<le> B" "mag ps \<le> B" using Cons.prems(6) by simp_all
  have pm: "tmag (put ?t p (bk, hp)) \<le> B" "mag bk1 \<le> B"
    using put_mag[OF Cons.prems(1) t Cons.prems(4,5) mp(1)] s by simp_all
  have ih: "tmag (spread l ps (bk1, hp1)) \<le> B \<and> mag (fst (tval (spread l ps (bk1, hp1)))) \<le> B"
    using Cons.IH[OF ok1 Cons.prems(2)] Cons.prems(3,4) pm(2) mp(2) by simp
  have v: "tval (spread l (p # ps) (bk, hp)) = tval (spread l ps (bk1, hp1))" by (simp add: s tc(1))
  have m: "tmag (spread l (p # ps) (bk, hp)) =
      max (tmag (tagc l (fst p))) (max (tmag (put ?t p (bk, hp))) (tmag (spread l ps (bk1, hp1))))"
    by (simp add: s tc(1))
  show ?case unfolding m v using ih pm(1) tb[OF kp] by simp
qed

lemma min_rec_mag: "mag m \<le> B \<Longrightarrow> mag ps \<le> B \<Longrightarrow> tmag (min_rec m ps) \<le> B"
  by (induction ps arbitrary: m) auto

lemma take0_mag:
  assumes ok: "bk_ok bk hp" and B: "Suc K \<le> B" "mag bk \<le> B" and out: "mag (tval (take0 (l, bk, hp))) \<le> B"
  shows "tmag (take0 (l, bk, hp)) \<le> B"
proof -
  have len: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  have b: "mag (bk ! 0) \<le> B" using B(2) len by simp
  have u: "mag (bk[0 := tl (bk ! 0)]) \<le> B" using B(2) b by simp
  have h: "mag hp \<le> B" "mag (del_min hp) \<le> B" using heap_mag[OF ok] del_min_mag[OF ok] B(1) by simp_all
  have x: "mag (hd (bk ! 0)) \<le> B" using out by (simp add: take0_def)
  have "tmag (take0 (l, bk, hp)) = max (mag (bk ! 0)) (max (mag (hd (bk ! 0))) (max (mag (bk[0 := tl (bk ! 0)]))
      (max (if tl (bk ! 0) = [] then mag (del_min hp) else mag hp) (mag (tval (take0 (l, bk, hp)))))))"
    by (simp add: take0_def)
  then show ?thesis using b x u h out by simp
qed

lemma rq_heap_mag: "rq_inv q \<Longrightarrow> mag (snd (snd q)) \<le> Suc K"
  by (cases q) (auto simp: rq_inv_def intro: heap_mag)

lemma rq_push_mag:
  assumes inv: "rq_inv (l, bk, hp)" and p: "kv (fst p)" "l \<le> fst p"
    and B: "Suc K \<le> B" "mag l \<le> B" "mag bk \<le> B" "mag p \<le> B" and tb: "tmag (tagc l (fst p)) \<le> B"
  shows "tmag (rq_push p (l, bk, hp)) \<le> B" "mag (tval (rq_push p (l, bk, hp))) \<le> B"
proof -
  have ok: "bk_ok bk hp" and l: "kv l" using inv by (simp_all add: rq_inv_def)
  let ?t = "tg l (fst p)"
  have t: "?t < Suc K" using tg_le[OF l p(1)] by simp
  note tc = tagc_spec[OF l p(1)]
  note pm = put_mag[OF ok t B(1,3,4)]
  have v: "tval (rq_push p (l, bk, hp)) = (l, fst (tval (put ?t p (bk, hp))), snd (tval (put ?t p (bk, hp))))"
    by (simp add: rq_push_def tc(1))
  have h: "mag (snd (tval (put ?t p (bk, hp)))) \<le> Suc K" by (rule heap_mag[OF put_spec(2)[OF ok t]])
  show o: "mag (tval (rq_push p (l, bk, hp))) \<le> B" unfolding v using pm(2) h B(1,2)
    by (cases "tval (put ?t p (bk, hp))") simp
  have "tmag (rq_push p (l, bk, hp)) = max (tmag (tagc l (fst p))) (max (tmag (put ?t p (bk, hp))) (mag (tval (rq_push p (l, bk, hp)))))"
    unfolding v by (simp add: rq_push_def tc(1))
  then show "tmag (rq_push p (l, bk, hp)) \<le> B" using tb pm(1) o by simp
qed

lemma pop_bucket_ok:
  assumes ok: "bk_ok bk hp" and t0: "t0 \<in> occ bk" and gm: "get_min hp = t0"
  shows "bk_ok (bk[t0 := []]) (del_min hp)"
proof -
  have len: "length bk = Suc K" and lt: "ltree hp" and hh: "heap hp" and mt: "mset_tree hp = mset_set (occ bk)"
    using ok by (simp_all add: bk_ok_def)
  have t0K: "t0 < Suc K" using t0 by (simp add: occ_def)
  have fin: "finite (occ bk)" by (rule occ_finite)
  have o1: "occ (bk[t0 := []]) = occ bk - {t0}" using len t0K by (auto simp: occ_def nth_list_update)
  have "mset_tree (del_min hp) = mset_set (occ bk) - {#t0#}" using mset_del_min[of hp] gm mt by simp
  also have "\<dots> = mset_set (occ bk - {t0})" using mset_set_Diff[OF fin, of "{t0}"] t0 by simp
  finally show ?thesis unfolding bk_ok_def o1 using len ltree_del_min[OF lt] heap_del_min[OF hh] by simp
qed

theorem rq_pop_mag:
  assumes inv: "rq_inv (l, bk, hp)" and ne: "recs bk \<noteq> {#}"
    and B: "Suc K \<le> B" "mag l \<le> B" "mag bk \<le> B" and tb: "\<And>x y. kv x \<Longrightarrow> kv y \<Longrightarrow> tmag (tagc x y) \<le> B"
  shows "tmag (rq_pop (l, bk, hp)) \<le> B" "mag (tval (rq_pop (l, bk, hp))) \<le> B"
proof -
  have ok: "bk_ok bk hp" and l: "kv l" and bkt: "\<forall>t<Suc K. \<forall>q\<in>set (bk ! t). kv (fst q) \<and> l \<le> fst q \<and> tg l (fst q) = t"
    using inv by (simp_all add: rq_inv_def)
  have len: "length bk = Suc K" using ok by (simp add: bk_ok_def)
  have rB: "\<forall>p\<in>#recs bk. mag p \<le> B" using recs_mag[OF len] B(3) by simp
  define res where "res = tval (rq_pop (l, bk, hp))"
  note S = rq_pop_spec[OF inv ne, folded res_def]
  have f: "mag (fst res) \<le> B" using rB S(1) by blast
  obtain l3 bk3 hp3 where s3: "snd res = (l3, bk3, hp3)" by (cases "snd res")
  have l3: "mag l3 \<le> B" using f S(4) s3 by (cases "fst res") simp
  have len3: "length bk3 = Suc K" using S(3) s3 by (simp add: rq_inv_def bk_ok_def)
  have "\<forall>p\<in>#recs bk3. mag p \<le> B" using rB S(5) s3 by (metis fst_conv snd_conv union_iff)
  then have b3: "mag bk3 \<le> B" using recs_mag[OF len3] by simp
  have h3: "mag hp3 \<le> B" using rq_heap_mag[OF S(3)] s3 B(1) by simp
  show out: "mag (tval (rq_pop (l, bk, hp))) \<le> B" unfolding res_def[symmetric] using f l3 b3 h3 s3
    by (cases res) simp
  obtain p0 where p0: "p0 \<in># recs bk" using ne by (meson multiset_nonemptyE)
  have occne: "occ bk \<noteq> {}" using inv_recs(3,4)[OF inv p0] by (auto simp: occ_def)
  define t0 where "t0 = Min (occ bk)"
  have t0occ: "t0 \<in> occ bk" unfolding t0_def by (rule Min_in[OF occ_finite(1) occne])
  have gm: "get_min hp = t0" using heap_min(2)[OF ok occne] t0_def by simp
  have t0K: "t0 < Suc K" and bt0: "bk ! t0 \<noteq> []" using t0occ by (simp_all add: occ_def)
  have g: "mag t0 \<le> B" using t0K B(1) by simp
  show "tmag (rq_pop (l, bk, hp)) \<le> B"
  proof (cases "t0 = 0")
    case True
    have "tmag (rq_pop (l, bk, hp)) = max (mag t0) (tmag (take0 (l, bk, hp)))"
      by (simp add: rq_pop_def gm True)
    moreover have "mag (tval (take0 (l, bk, hp))) \<le> B" using out by (simp add: rq_pop_def gm True)
    ultimately show ?thesis using take0_mag[OF ok B(1,3)] g by simp
  next
    case False
    let ?b = "bk ! t0"
    define m where "m = tval (min_rec (hd ?b) (tl ?b))"
    have mr: "m \<in> set ?b" using min_rec_spec[of "hd ?b" "tl ?b"] bt0 unfolding m_def by simp
    have bB: "mag ?b \<le> B" using B(3) len t0K by simp
    have mB: "mag m \<le> B" using mr bB by (simp add: mag_list_le)
    have kx: "kv (fst m)" using bkt t0K mr by blast
    have kb: "\<forall>q\<in>set ?b. kv (fst q)" using bkt t0K by blast
    have rm: "tmag (min_rec (hd ?b) (tl ?b)) \<le> B" by (rule min_rec_mag) (use bB bt0 in simp_all)
    define bk1 where "bk1 = bk[t0 := []]"
    define hp1 where "hp1 = del_min hp"
    have ok1: "bk_ok bk1 hp1" unfolding bk1_def hp1_def by (rule pop_bucket_ok[OF ok t0occ gm])
    have b1: "mag bk1 \<le> B" unfolding bk1_def using B(3) by simp
    have h1: "mag hp1 \<le> B" unfolding hp1_def using del_min_mag[OF ok] B(1) by simp
    have sp: "tmag (spread (fst m) ?b (bk1, hp1)) \<le> B \<and> mag (fst (tval (spread (fst m) ?b (bk1, hp1)))) \<le> B"
      by (rule spread_mag[OF ok1 kx kb B(1) b1 bB]) (rule tb[OF kx])
    define s2 where "s2 = tval (spread (fst m) ?b (bk1, hp1))"
    have ok2: "bk_ok (fst s2) (snd s2)" unfolding s2_def by (rule spread_spec(1)[OF ok1 kx kb])
    have v: "res = tval (take0 (fst m, fst s2, snd s2))"
      unfolding res_def rq_pop_def using gm False by (simp add: m_def bk1_def hp1_def s2_def)
    have tk: "tmag (take0 (fst m, fst s2, snd s2)) \<le> B"
      by (rule take0_mag[OF ok2 B(1)]) (use sp out v in \<open>simp_all add: s2_def res_def\<close>)
    have "tmag (rq_pop (l, bk, hp)) = max (mag t0) (max (mag ?b) (max (tmag (min_rec (hd ?b) (tl ?b)))
        (max (mag bk1) (max (mag hp1) (max (tmag (spread (fst m) ?b (bk1, hp1))) (tmag (take0 (fst m, fst s2, snd s2))))))))"
      unfolding rq_pop_def using gm False by (simp add: m_def bk1_def hp1_def s2_def)
    then show ?thesis using g bB rm b1 h1 sp tk by simp
  qed
qed

lemma rq_empty_mag: "mag l \<le> B \<Longrightarrow> mag (rq_empty l) \<le> B"
  by (simp add: rq_empty_def del: replicate_Suc)

end

end
