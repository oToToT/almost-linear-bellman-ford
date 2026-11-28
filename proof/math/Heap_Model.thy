theory Heap_Model
  imports "HOL-Library.Multiset" "HOL-Library.Discrete"
begin

text \<open>
  A binary min-heap on a list, ordered by the key \<open>fst\<close>. It replaces the
  \<open>std::priority_queue\<close> of \<open>src/almost_linear.cpp\<close> in the ball searches (line 216) and the
  final Dijkstra (line 519). Both only need some element of least key, so ties are
  broken arbitrarily. Position \<open>i\<close> has parent \<open>(i - 1) div 2\<close>.
\<close>

type_synonym helem = "int \<times> nat"

definition parent :: "nat \<Rightarrow> nat" where "parent i = (i - 1) div 2"

definition heap_ok :: "helem list \<Rightarrow> bool" where
  "heap_ok h \<longleftrightarrow> (\<forall>i<length h. 0 < i \<longrightarrow> fst (h ! parent i) \<le> fst (h ! i))"

definition swap :: "'a list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a list" where
  "swap h i j = h[i := h ! j, j := h ! i]"

lemma parent_less: "0 < i \<Longrightarrow> parent i < i"
  by (simp add: parent_def)

lemma length_swap [simp]: "length (swap h i j) = length h"
  by (simp add: swap_def)

lemma mset_swap [simp]: "i < length h \<Longrightarrow> j < length h \<Longrightarrow> mset (swap h i j) = mset h"
  by (simp add: swap_def mset_swap)

lemma nth_swap: "i < length h \<Longrightarrow> j < length h \<Longrightarrow>
    swap h i j ! k = (if k = i then h ! j else if k = j then h ! i else h ! k)"
  by (auto simp: swap_def nth_list_update)

subsection \<open>Sift up\<close>

function sift_up :: "helem list \<Rightarrow> nat \<Rightarrow> helem list" where
  "sift_up h i = (if i = 0 \<or> length h \<le> i then h
     else if fst (h ! i) < fst (h ! parent i) then sift_up (swap h i (parent i)) (parent i) else h)"
  by auto
termination
  by (relation "measure snd") (auto simp: parent_less)

declare sift_up.simps [simp del]

text \<open>
  While moving up from \<open>i\<close>, every edge is ordered except the one into \<open>i\<close>, and the parent of
  \<open>i\<close> is no larger than the children of \<open>i\<close>.
\<close>

definition up_inv :: "helem list \<Rightarrow> nat \<Rightarrow> bool" where
  "up_inv h i \<longleftrightarrow> i < length h
     \<and> (\<forall>k<length h. 0 < k \<longrightarrow> k \<noteq> i \<longrightarrow> fst (h ! parent k) \<le> fst (h ! k))
     \<and> (\<forall>k<length h. 0 < k \<longrightarrow> parent k = i \<longrightarrow> 0 < i \<longrightarrow> fst (h ! parent i) \<le> fst (h ! k))"

lemma parent_parent_ne: "0 < k \<Longrightarrow> parent k = i \<Longrightarrow> k \<noteq> i"
proof -
  assume "0 < k" "parent k = i"
  then have "i < k" using parent_less by blast
  then show "k \<noteq> i" by simp
qed

lemma sift_up_correct:
  assumes "up_inv h i"
  shows "heap_ok (sift_up h i) \<and> mset (sift_up h i) = mset h \<and> length (sift_up h i) = length h"
  using assms
proof (induction h i rule: sift_up.induct)
  case (1 h i)
  have i: "i < length h" using "1.prems" by (simp add: up_inv_def)
  show ?case
  proof (cases "i = 0")
    case True
    then show ?thesis
      using "1.prems" by (simp add: sift_up.simps heap_ok_def up_inv_def)
  next
    case False
    define p where "p = parent i"
    have pi: "p < i"
      using False parent_less by (simp add: p_def)
    then have p: "p < i" "p < length h"
      using i by simp_all
    show ?thesis
    proof (cases "fst (h ! i) < fst (h ! p)")
      case less: True
      define h' where "h' = swap h i p"
      have nth': "h' ! k = (if k = i then h ! p else if k = p then h ! i else h ! k)" if "k < length h" for k
        using that i p by (simp add: h'_def nth_swap)
      have inv': "up_inv h' p"
        unfolding up_inv_def
      proof (intro conjI allI impI)
        show "p < length h'" using p by (simp add: h'_def)
      next
        fix k assume k: "k < length h'" "0 < k" "k \<noteq> p"
        then have kl: "k < length h" by (simp add: h'_def)
        have pk: "parent k < length h" using kl k(2) parent_less by (meson less_trans)
        have hp: "h' ! p = h ! i" "h' ! i = h ! p"
          using nth'[of p] nth'[of i] p pi i by auto
        show "fst (h' ! parent k) \<le> fst (h' ! k)"
        proof (cases "k = i")
          case True
          then show ?thesis using hp less p_def by simp
        next
          case ki: False
          show ?thesis
          proof (cases "parent k = i")
            case True
            text \<open>A child of \<open>i\<close>: it now hangs under the old parent value.\<close>
            have "fst (h ! p) \<le> fst (h ! k)"
              using "1.prems" kl k(2) True False unfolding up_inv_def p_def by blast
            then show ?thesis using nth' kl pk True ki k(3) by simp
          next
            case pki: False
            show ?thesis
            proof (cases "parent k = p")
              case True
              text \<open>A sibling of \<open>i\<close>: it now hangs under the smaller value from \<open>i\<close>.\<close>
              have "fst (h ! p) \<le> fst (h ! k)"
                using "1.prems" kl k(2) ki True unfolding up_inv_def by auto
              then show ?thesis using nth' kl pk True ki k(3) less by simp
            next
              case False
              have "fst (h ! parent k) \<le> fst (h ! k)"
                using "1.prems" kl k(2) ki unfolding up_inv_def by auto
              then show ?thesis using nth' kl pk False pki ki k(3) by simp
            qed
          qed
        qed
      next
        fix k assume k: "k < length h'" "0 < k" "parent k = p" "0 < p"
        then have kl: "k < length h" by (simp add: h'_def)
        have ppl: "parent p < p"
          using parent_less k(4) by blast
        then have pp: "parent p < length h" "parent p \<noteq> i" "parent p \<noteq> p"
          using p by auto
        have gp: "fst (h ! parent p) \<le> fst (h ! p)"
          using "1.prems" p k(4) unfolding up_inv_def by auto
        show "fst (h' ! parent p) \<le> fst (h' ! k)"
        proof (cases "k = i")
          case True
          then show ?thesis using nth' kl pp gp by simp
        next
          case False
          have "fst (h ! p) \<le> fst (h ! k)"
            using "1.prems" kl k(2,3) False unfolding up_inv_def by auto
          then show ?thesis using nth' kl pp gp False k(3) parent_parent_ne[OF k(2,3)] by simp
        qed
      qed
      have "sift_up h i = sift_up h' p"
        using False i less by (simp add: sift_up.simps h'_def p_def)
      moreover have "heap_ok (sift_up h' p) \<and> mset (sift_up h' p) = mset h' \<and> length (sift_up h' p) = length h'"
        using "1.IH" False i less inv' by (simp add: h'_def p_def)
      ultimately show ?thesis
        using i p by (simp add: h'_def)
    next
      case False
      have "heap_ok h"
        unfolding heap_ok_def
      proof (intro allI impI)
        fix k assume k: "k < length h" "0 < k"
        show "fst (h ! parent k) \<le> fst (h ! k)"
          using "1.prems" k False p_def unfolding up_inv_def by (cases "k = i") auto
      qed
      then show ?thesis
        using False \<open>i \<noteq> 0\<close> i by (simp add: sift_up.simps p_def)
    qed
  qed
qed

definition push :: "helem list \<Rightarrow> helem \<Rightarrow> helem list" where
  "push h x = sift_up (h @ [x]) (length h)"

lemma push_correct:
  assumes "heap_ok h"
  shows "heap_ok (push h x) \<and> mset (push h x) = mset h + {#x#} \<and> length (push h x) = Suc (length h)"
proof -
  have "up_inv (h @ [x]) (length h)"
    unfolding up_inv_def
  proof (intro conjI allI impI)
    show "length h < length (h @ [x])" by simp
  next
    fix k assume k: "k < length (h @ [x])" "0 < k" "k \<noteq> length h"
    then have kl: "k < length h" by simp
    then have "parent k < length h" using parent_less k(2) by (meson less_trans)
    then show "fst ((h @ [x]) ! parent k) \<le> fst ((h @ [x]) ! k)"
      using assms kl k(2) unfolding heap_ok_def by (simp add: nth_append)
  next
    fix k assume k: "k < length (h @ [x])" "0 < k" "parent k = length h"
    then have "length h < k" using parent_less by metis
    then show "fst ((h @ [x]) ! parent (length h)) \<le> fst ((h @ [x]) ! k)"
      using k(1) by simp
  qed
  then show ?thesis
    using sift_up_correct unfolding push_def by auto
qed

subsection \<open>Sift down\<close>

definition lchild :: "nat \<Rightarrow> nat" where "lchild i = 2 * i + 1"

definition min_child :: "helem list \<Rightarrow> nat \<Rightarrow> nat" where
  "min_child h i = (if Suc (lchild i) < length h \<and> fst (h ! Suc (lchild i)) < fst (h ! lchild i)
                    then Suc (lchild i) else lchild i)"

lemma parent_child: "parent k = i \<longleftrightarrow> 0 < k \<and> (k = lchild i \<or> k = Suc (lchild i)) \<or> (k = 0 \<and> i = 0)"
  by (auto simp: parent_def lchild_def)

lemma min_child_props:
  assumes "lchild i < length h"
  shows "min_child h i < length h" "parent (min_child h i) = i" "i < min_child h i"
    "\<And>k. k < length h \<Longrightarrow> 0 < k \<Longrightarrow> parent k = i \<Longrightarrow> fst (h ! min_child h i) \<le> fst (h ! k)"
proof -
  show "min_child h i < length h" "parent (min_child h i) = i" "i < min_child h i"
    using assms by (auto simp: min_child_def parent_def lchild_def)
  show "fst (h ! min_child h i) \<le> fst (h ! k)" if "k < length h" "0 < k" "parent k = i" for k
    using that assms unfolding parent_child min_child_def by auto
qed

function sift_down :: "helem list \<Rightarrow> nat \<Rightarrow> helem list" where
  "sift_down h i = (if length h \<le> lchild i then h
     else if fst (h ! min_child h i) < fst (h ! i) then sift_down (swap h i (min_child h i)) (min_child h i)
     else h)"
  by auto
termination
proof (relation "measure (\<lambda>(h, i). length h - i)")
  fix h :: "helem list" and i assume "\<not> length h \<le> lchild i"
  then have "lchild i < length h" by simp
  then have "min_child h i < length h" "i < min_child h i"
    using min_child_props by blast+
  then show "((swap h i (min_child h i), min_child h i), h, i) \<in> measure (\<lambda>(h, i). length h - i)"
    by simp
qed simp

declare sift_down.simps [simp del]

text \<open>
  While moving down from \<open>i\<close>, every edge is ordered except those from \<open>i\<close> to its children, and
  the parent of \<open>i\<close> is no larger than the children of \<open>i\<close>.
\<close>

definition down_inv :: "helem list \<Rightarrow> nat \<Rightarrow> bool" where
  "down_inv h i \<longleftrightarrow> i < length h
     \<and> (\<forall>k<length h. 0 < k \<longrightarrow> parent k \<noteq> i \<longrightarrow> fst (h ! parent k) \<le> fst (h ! k))
     \<and> (\<forall>k<length h. 0 < k \<longrightarrow> parent k = i \<longrightarrow> 0 < i \<longrightarrow> fst (h ! parent i) \<le> fst (h ! k))"

lemma sift_down_correct:
  assumes "down_inv h i"
  shows "heap_ok (sift_down h i) \<and> mset (sift_down h i) = mset h \<and> length (sift_down h i) = length h"
  using assms
proof (induction h i rule: sift_down.induct)
  case (1 h i)
  have i: "i < length h" using "1.prems" by (simp add: down_inv_def)
  show ?case
  proof (cases "length h \<le> lchild i")
    case True
    text \<open>No children, so no edge leaves \<open>i\<close>.\<close>
    have "heap_ok h"
      unfolding heap_ok_def
    proof (intro allI impI)
      fix k assume k: "k < length h" "0 < k"
      have "parent k \<noteq> i" using k True unfolding parent_child by auto
      then show "fst (h ! parent k) \<le> fst (h ! k)"
        using "1.prems" k unfolding down_inv_def by blast
    qed
    then show ?thesis using True by (simp add: sift_down.simps)
  next
    case False
    define c where "c = min_child h i"
    have c: "c < length h" "parent c = i" "i < c"
      "\<And>k. k < length h \<Longrightarrow> 0 < k \<Longrightarrow> parent k = i \<Longrightarrow> fst (h ! c) \<le> fst (h ! k)"
      using min_child_props[of i h] False by (simp_all add: c_def)
    show ?thesis
    proof (cases "fst (h ! c) < fst (h ! i)")
      case less: True
      define h' where "h' = swap h i c"
      have nth': "h' ! k = (if k = i then h ! c else if k = c then h ! i else h ! k)" if "k < length h" for k
        using that i c(1) by (simp add: h'_def nth_swap)
      have hc: "h' ! i = h ! c" "h' ! c = h ! i"
        using nth'[of i] nth'[of c] i c by auto
      have inv': "down_inv h' c"
        unfolding down_inv_def
      proof (intro conjI allI impI)
        show "c < length h'" using c by (simp add: h'_def)
      next
        fix k assume k: "k < length h'" "0 < k" "parent k \<noteq> c"
        then have kl: "k < length h" by (simp add: h'_def)
        have pk: "parent k < k" using parent_less k(2) by blast
        show "fst (h' ! parent k) \<le> fst (h' ! k)"
        proof (cases "k = c")
          case True
          then show ?thesis using hc c(2) less by simp
        next
          case kc: False
          show ?thesis
          proof (cases "parent k = i")
            case True
            text \<open>Another child of \<open>i\<close>: \<open>c\<close> was the smaller child.\<close>
            have "k \<noteq> i" using pk True by auto
            then show ?thesis using hc nth' kl True kc c(4)[OF kl k(2) True] by simp
          next
            case pki: False
            show ?thesis
            proof (cases "k = i")
              case True
              text \<open>The edge into \<open>i\<close>: the old parent of \<open>i\<close> bounds the children of \<open>i\<close>.\<close>
              have "0 < i" using True k(2) by simp
              then have "fst (h ! parent i) \<le> fst (h ! c)"
                using "1.prems" c(1,2,3) unfolding down_inv_def by auto
              moreover have "parent i \<noteq> c" "parent i \<noteq> i" "parent i < length h"
                using parent_less[OF \<open>0 < i\<close>] c(3) i by auto
              ultimately show ?thesis using True hc nth' by simp
            next
              case ki: False
              have "fst (h ! parent k) \<le> fst (h ! k)"
                using "1.prems" kl k(2) pki unfolding down_inv_def by blast
              moreover have "parent k < length h" using pk kl by simp
              ultimately show ?thesis using nth' kl ki kc pki k(3) by simp
            qed
          qed
        qed
      next
        fix k assume k: "k < length h'" "0 < k" "parent k = c" "0 < c"
        then have kl: "k < length h" by (simp add: h'_def)
        have "k \<noteq> c" "k \<noteq> i" using parent_less[OF k(2)] k(3) c(3) by auto
        moreover have "fst (h ! c) \<le> fst (h ! k)"
          using "1.prems" kl k(2,3) c(3) unfolding down_inv_def by (metis less_irrefl)
        ultimately show "fst (h' ! parent c) \<le> fst (h' ! k)"
          using hc nth' kl c(2) by simp
      qed
      have "sift_down h i = sift_down h' c"
        using False less by (simp add: sift_down.simps h'_def c_def)
      moreover have "heap_ok (sift_down h' c) \<and> mset (sift_down h' c) = mset h' \<and> length (sift_down h' c) = length h'"
        using "1.IH" False less inv' by (simp add: h'_def c_def)
      ultimately show ?thesis
        using i c by (simp add: h'_def)
    next
      case False
      have "heap_ok h"
        unfolding heap_ok_def
      proof (intro allI impI)
        fix k assume k: "k < length h" "0 < k"
        show "fst (h ! parent k) \<le> fst (h ! k)"
        proof (cases "parent k = i")
          case True
          then show ?thesis using c(4)[OF k True] False by simp
        next
          case False
          then show ?thesis using "1.prems" k unfolding down_inv_def by blast
        qed
      qed
      then show ?thesis
        using False \<open>\<not> length h \<le> lchild i\<close> by (simp add: sift_down.simps c_def)
    qed
  qed
qed

subsection \<open>Pop\<close>

lemma heap_root_min:
  assumes "heap_ok h" "k < length h"
  shows "fst (h ! 0) \<le> fst (h ! k)"
  using assms(2)
proof (induction k rule: less_induct)
  case (less k)
  show ?case
  proof (cases "k = 0")
    case False
    then have "parent k < k" by (simp add: parent_less)
    then have "fst (h ! 0) \<le> fst (h ! parent k)"
      using less by simp
    also have "\<dots> \<le> fst (h ! k)"
      using assms(1) less.prems False unfolding heap_ok_def by simp
    finally show ?thesis .
  qed simp
qed

definition pop :: "helem list \<Rightarrow> helem list" where
  "pop h = (if length h \<le> 1 then [] else sift_down ((butlast h)[0 := last h]) 0)"

lemma pop_correct:
  assumes "heap_ok h" "h \<noteq> []"
  shows "heap_ok (pop h) \<and> mset (pop h) = mset h - {#h ! 0#} \<and> length (pop h) = length h - 1
         \<and> (\<forall>x\<in>set h. fst (h ! 0) \<le> fst x)"
proof -
  have min: "\<forall>x\<in>set h. fst (h ! 0) \<le> fst x"
    using heap_root_min[OF assms(1)] by (metis in_set_conv_nth)
  show ?thesis
  proof (cases "length h \<le> 1")
    case True
    then obtain x where "h = [x]" using assms(2) by (cases h) auto
    then show ?thesis using min by (simp add: pop_def heap_ok_def)
  next
    case False
    define h' where "h' = (butlast h)[0 := last h]"
    have len: "length h' = length h - 1" "0 < length h'"
      using False by (auto simp: h'_def)
    have nth': "h' ! k = (if k = 0 then last h else h ! k)" if "k < length h'" for k
      using that len by (auto simp: h'_def nth_list_update nth_butlast)
    have "down_inv h' 0"
      unfolding down_inv_def
    proof (intro conjI allI impI)
      show "0 < length h'" by (rule len(2))
    next
      fix k assume k: "k < length h'" "0 < k" "parent k \<noteq> 0"
      then have "fst (h ! parent k) \<le> fst (h ! k)"
        using assms(1) len unfolding heap_ok_def by auto
      moreover have "parent k < length h'" using parent_less[OF k(2)] k(1) by simp
      ultimately show "fst (h' ! parent k) \<le> fst (h' ! k)"
        using nth' k by simp
    qed simp
    then have r: "heap_ok (sift_down h' 0) \<and> mset (sift_down h' 0) = mset h' \<and> length (sift_down h' 0) = length h'"
      by (rule sift_down_correct)
    have "mset h' = mset h - {#h ! 0#}"
    proof -
      have hb: "h = butlast h @ [last h]" using assms(2) by simp
      have m1: "mset h = mset (butlast h) + {#last h#}"
        by (subst hb) simp
      have b0: "butlast h ! 0 = h ! 0" "0 < length (butlast h)"
        using False by (simp_all add: nth_butlast)
      have m2: "mset h' = mset (butlast h) - {#h ! 0#} + {#last h#}"
        unfolding h'_def using b0 by (simp add: mset_update)
      have "h ! 0 \<in># mset (butlast h)"
        using b0 by (metis nth_mem set_mset_mset)
      then have "count (mset (butlast h)) (h ! 0) \<ge> 1"
        by (simp add: Suc_le_eq)
      then show ?thesis
        unfolding m1 m2 by (auto simp: multiset_eq_iff)
    qed
    then show ?thesis
      using r False min len by (simp add: pop_def h'_def)
  qed
qed

end
