section \<open>The binary heap\<close>
theory Heap
  imports Ordered_Scan "Mikan_Math.Heap_Model"
begin

text \<open>
  Two parallel arrays hold keys and values; the first \<open>n\<close> positions form \<open>Heap_Model\<close>'s list.
  Clients inline these programs, so one definition serves 64-bit and 256-bit keys.
\<close>

definition hlist :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> helem list" where
  "hlist ks vs n = take n (zip ks vs)"

lemma swap_zip: "i < length ks \<Longrightarrow> j < length ks \<Longrightarrow> length vs = length ks
    \<Longrightarrow> zip (swap ks i j) (swap vs i j) = swap (zip ks vs) i j"
  by (auto simp: swap_def zip_update intro!: nth_equalityI simp: nth_list_update)

lemma take_swap: "i < n \<Longrightarrow> j < n \<Longrightarrow> take n (swap h i j) = swap (take n h) i j"
  by (auto simp: swap_def take_update_swap nth_take)

subsection \<open>Swap\<close>

definition heap_swap :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (int list \<times> nat list, ecost) nrest" where
  "heap_swap ks vs i j \<equiv> doN {
    ki \<leftarrow> mop_array_nth ks i;
    kj \<leftarrow> mop_array_nth ks j;
    vi \<leftarrow> mop_array_nth vs i;
    vj \<leftarrow> mop_array_nth vs j;
    ks \<leftarrow> mop_array_upd ks i kj;
    ks \<leftarrow> mop_array_upd ks j ki;
    vs \<leftarrow> mop_array_upd vs i vj;
    vs \<leftarrow> mop_array_upd vs j vi;
    RETURN (ks, vs)
  }"

definition swap_cost :: "(char list, nat) acost" where
  "swap_cost = cost ''load'' 4 + cost ''store'' 4 + cost ''ofs_ptr'' 8"

lemma heap_swap_spec:
  assumes "i < length ks" "j < length ks" "length vs = length ks"
  shows "heap_swap ks vs i j
           \<le> SPECT (emb (\<lambda>r. r = (swap ks i j, swap vs i j)) (lift_acost swap_cost))"
  unfolding heap_swap_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms
  apply (simp_all add: emb'_def swap_def swap_cost_def lift_acost_propagate lift_acost_cost)
  by (sc_solve; simp add: one_enat_def numeral_eq_enat)+

subsection \<open>Sift up\<close>

definition sift_up_prog :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (int list \<times> nat list, ecost) nrest" where
  "sift_up_prog ks vs i\<^sub>0 \<equiv> doN {
    (ks, vs, _, _) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(ks, vs, i, go). RETURN go)
      (\<lambda>(ks, vs, i, go). doN {
        b \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 i;
        MIf b (doN {
          i1 \<leftarrow> SPECc2 ''sub'' (-) i 1;
          p \<leftarrow> SPECc2 ''udiv'' (div) i1 2;
          ki \<leftarrow> mop_array_nth ks i;
          kp \<leftarrow> mop_array_nth ks p;
          lt \<leftarrow> SPECc2 ''icmp_slt'' (<) ki kp;
          MIf lt (doN {
            (ks, vs) \<leftarrow> heap_swap ks vs i p;
            RETURN (ks, vs, p, True)
          }) (RETURN (ks, vs, i, False))
        }) (RETURN (ks, vs, i, False))
      }) (ks, vs, i\<^sub>0, True);
    RETURN (ks, vs)
  }"

definition up_body_cost :: "(char list, nat) acost" where
  "up_body_cost = cost ''icmp_slt'' 2 + cost ''if'' 2 + cost ''sub'' 1 + cost ''udiv'' 1
     + cost ''load'' 2 + cost ''ofs_ptr'' 2 + swap_cost"

definition up_iter_cost :: "(char list, nat) acost" where
  "up_iter_cost = up_body_cost + cost ''if'' 1 + cost ''call'' 1"

text \<open>One iteration of the loop is one step of \<open>Heap_Model.sift_up\<close>.\<close>

lemma sift_up_step:
  assumes "0 < i" "i < length h" "fst (h ! i) < fst (h ! parent i)"
  shows "sift_up h i = sift_up (swap h i (parent i)) (parent i)"
  using assms by (subst sift_up.simps) simp

lemma sift_up_stop:
  "i = 0 \<or> \<not> fst (h ! i) < fst (h ! parent i) \<Longrightarrow> sift_up h i = h"
  by (subst sift_up.simps) auto

lemma log_parent: "0 < i \<Longrightarrow> Discrete.log (parent i + 1) + 1 = Discrete.log (i + 1)"
proof -
  assume "0 < i"
  then have "parent i + 1 = (i + 1) div 2" by (simp add: parent_def)
  moreover have "Discrete.log (i + 1) = Suc (Discrete.log ((i + 1) div 2))"
    using \<open>0 < i\<close> log_rec[of "i + 1"] by (simp del: log_half)
  ultimately show ?thesis by simp
qed

lemma costmult_Suc: "(k :: nat) *m c + c = Suc k *m (c :: ('a, nat) acost)"
  by (cases c) (simp add: costmult_def plus_acost_alt algebra_simps)

lemma costmult_mono_nat: "(k :: nat) \<le> k' \<Longrightarrow> k *m (c :: ('a, nat) acost) \<le> k' *m c"
  by (cases c) (simp add: costmult_def less_eq_acost_def mult_right_mono)

lemma wfR2_costmult: "wfR2 (c :: ('a, nat) acost) \<Longrightarrow> wfR2 (k *m c)"
  unfolding wfR2_def costmult_def by (cases c) (auto elim!: finite_subset[rotated])

lemma hlist_nth: "i < n \<Longrightarrow> n \<le> length ks \<Longrightarrow> length vs = length ks \<Longrightarrow> hlist ks vs n ! i = (ks ! i, vs ! i)"
  by (simp add: hlist_def)

lemma length_hlist: "n \<le> length ks \<Longrightarrow> length vs = length ks \<Longrightarrow> length (hlist ks vs n) = n"
  by (simp add: hlist_def)

lemma hlist_swap: "i < n \<Longrightarrow> j < n \<Longrightarrow> n \<le> length ks \<Longrightarrow> length vs = length ks
    \<Longrightarrow> hlist (swap ks i j) (swap vs i j) n = swap (hlist ks vs n) i j"
  unfolding hlist_def by (simp add: swap_zip take_swap)

lemma drop_swap: "i < n \<Longrightarrow> j < n \<Longrightarrow> drop n (swap h i j) = drop n h"
  by (simp add: swap_def)

lemma sift_up_prog_spec:
  assumes len: "length vs = length ks" "i\<^sub>0 < n" "n \<le> length ks" "n < 2 ^ 62"
  shows "sift_up_prog ks vs i\<^sub>0
           \<le> SPECT (emb (\<lambda>(ks', vs'). length ks' = length ks \<and> length vs' = length ks
                              \<and> hlist ks' vs' n = sift_up (hlist ks vs n) i\<^sub>0
                              \<and> drop n ks' = drop n ks \<and> drop n vs' = drop n vs)
                         (lift_acost ((Discrete.log (i\<^sub>0 + 1) + 1) *m up_iter_cost + cost ''if'' 1 + cost ''call'' 1)))"
proof -
  define h0 where "h0 = hlist ks vs n"
  define I where "I = (\<lambda>(ks' :: int list, vs' :: nat list, i, go). length ks' = length ks \<and> length vs' = length ks
     \<and> i < n \<and> drop n ks' = drop n ks \<and> drop n vs' = drop n vs
     \<and> sift_up h0 i\<^sub>0 = (if go then sift_up (hlist ks' vs' n) i else hlist ks' vs' n))"
  define E where "E = (\<lambda>(ks' :: int list, vs' :: nat list, i :: nat, go).
     (if go then Discrete.log (i + 1) + 1 else 0) *m up_iter_cost)"
  define body where "body = (\<lambda>(ks :: int list, vs :: nat list, i :: nat, go :: bool). doN {
        b \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 i;
        MIf b (doN {
          i1 \<leftarrow> SPECc2 ''sub'' (-) i 1;
          p \<leftarrow> SPECc2 ''udiv'' (div) i1 2;
          ki \<leftarrow> mop_array_nth ks i;
          kp \<leftarrow> mop_array_nth ks p;
          lt \<leftarrow> SPECc2 ''icmp_slt'' (<) ki kp;
          MIf lt (doN {
            (ks, vs) \<leftarrow> heap_swap ks vs i p;
            RETURN (ks, vs, p, True)
          }) (RETURN (ks, vs, i, False))
        }) (RETURN (ks, vs, i, False))
      })"
  have wfC: "wfR2 up_iter_cost"
    by (simp add: up_iter_cost_def up_body_cost_def swap_cost_def)
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(ks, vs, i, go). RETURN go) body (ks, vs, i\<^sub>0, True)
      \<le> SPECT (emb (\<lambda>s. I s \<and> \<not> (\<lambda>(ks, vs, i, go). go) s)
                    (lift_acost (E (ks, vs, i\<^sub>0, True) + (0 + cost ''if'' 1 + cost ''call'' 1))))"
  proof (rule while_rule[where B = "\<lambda>_. up_body_cost"])
    show "I (ks, vs, i\<^sub>0, True)" using len by (simp add: I_def h0_def)
    show "wfR2 (E s)" for s by (cases s) (auto simp: E_def intro!: wfR2_costmult wfC)
    show "(case s of (ks, vs, i, go) \<Rightarrow> RETURN go) \<le> SPECT [(case s of (ks, vs, i, go) \<Rightarrow> go) \<mapsto> lift_acost 0]"
      for s by (cases s) (simp add: lift_acost_zero RETURNT_def le_fun_def)
    fix s assume Is: "I s" and gs: "case s of (ks, vs, i, go) \<Rightarrow> go"
    obtain ks' vs' i go where s: "s = (ks', vs', i, go)" by (cases s)
    have go: go using gs s by simp
    have I': "length ks' = length ks" "length vs' = length ks" "i < n" "drop n ks' = drop n ks"
      "drop n vs' = drop n vs" "sift_up h0 i\<^sub>0 = sift_up (hlist ks' vs' n) i"
      using Is go unfolding s I_def by auto
    show "body s \<le> SPECT (emb (\<lambda>s'. I s' \<and> E s' + (0 + up_body_cost + cost ''if'' 1 + cost ''call'' 1) \<le> E s)
                               (lift_acost up_body_cost))"
    proof -
      define h where "h = hlist ks' vs' n"
      have hl: "length h = n" using I' len by (simp add: h_def length_hlist)
      have hn: "\<And>j. j < n \<Longrightarrow> h ! j = (ks' ! j, vs' ! j)"
        using I' len by (simp add: h_def hlist_nth)
      have iC: "0 + up_body_cost + cost ''if'' 1 + cost ''call'' 1 = up_iter_cost"
        by (simp add: up_iter_cost_def add.assoc)
      have Eis: "E (ks', vs', i, go) = (Discrete.log (i + 1) + 1) *m up_iter_cost"
        using go by (simp add: E_def)
      have stopI: "I (ks', vs', i, False) \<and> E (ks', vs', i, False)
          + (0 + up_body_cost + cost ''if'' 1 + cost ''call'' 1) \<le> E (ks', vs', i, go)"
        if "i = 0 \<or> \<not> fst (h ! i) < fst (h ! parent i)"
      proof
        show "I (ks', vs', i, False)"
          using I' sift_up_stop[OF that] by (simp add: I_def h_def)
        have "0 *m up_iter_cost + up_iter_cost \<le> (Discrete.log (i + 1) + 1) *m up_iter_cost"
          unfolding costmult_Suc by (rule costmult_mono_nat) simp
        then show "E (ks', vs', i, False) + (0 + up_body_cost + cost ''if'' 1 + cost ''call'' 1)
            \<le> E (ks', vs', i, go)"
          unfolding iC Eis by (simp add: E_def)
      qed
      show ?thesis
        unfolding s body_def prod.case mop_array_nth_def mop_list_get_def SPECc2_def
        apply (rule gwp_specifies_I)
        apply (refine_vcg \<open>-\<close>)
        subgoal premises q
        proof -
          have p: "(i - 1) div 2 = parent i" "parent i < i" "parent i < n" "i < n"
            using q(1) I'(3) parent_less by (auto simp: parent_def)
          have lt: "fst (h ! i) < fst (h ! parent i)"
            using q(4) hn p by simp
          show ?thesis
            unfolding p(1)
            apply (rule gwp_use_spec[OF heap_swap_spec])
            using p I' len apply simp_all
            apply (rule gwp_RETURNT_I)
            apply (rule emb_leI)
            apply (intro conjI)
            subgoal
              unfolding I_def using p I' len
              by (simp add: drop_swap hlist_swap sift_up_step[of i h, OF q(1) _ lt, unfolded h_def] hl[unfolded h_def])
            subgoal
            proof -
              have "E (swap ks' i (parent i), swap vs' i (parent i), parent i, True)
                  + (0 + up_body_cost + cost ''if'' 1 + cost ''call'' 1)
                  = (Discrete.log (i + 1) + 1) *m up_iter_cost"
                unfolding iC by (simp only: E_def prod.case if_True costmult_Suc log_parent[OF q(1)] Suc_eq_plus1)
              then show ?thesis
                unfolding Eis by (simp add: less_eq_acost_def)
            qed
            subgoal
              by (simp add: up_body_cost_def swap_cost_def lift_acost_propagate lift_acost_cost;
                  sc_solve; simp add: one_enat_def)
            done
        qed
        subgoal premises q
        proof -
          have p: "(i - 1) div 2 = parent i" "parent i < n" "i < n"
            using q(1) I'(3) parent_less by (auto simp: parent_def)
          have "\<not> fst (h ! i) < fst (h ! parent i)"
            using q(4) hn p by simp
          then show ?thesis
            apply (intro emb_leI stopI disjI2, assumption)
            by (simp add: up_body_cost_def swap_cost_def lift_acost_propagate lift_acost_cost;
                sc_solve; simp add: one_enat_def)
        qed
        subgoal using I'(3) len by (simp add: parent_def)
        subgoal using I'(1,3) len by simp
        subgoal premises q
          apply (intro emb_leI stopI disjI1)
          using q apply simp
          by (simp add: up_body_cost_def swap_cost_def lift_acost_propagate lift_acost_cost;
              sc_solve; simp add: one_enat_def)
        done
    qed
  qed
  show ?thesis
    unfolding sift_up_prog_def body_def[symmetric]
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF loop])
    subgoal for x
    proof (cases x)
      case (fields ks' vs' i go)
      assume "I x \<and> \<not> (case x of (ks, vs, i, go) \<Rightarrow> go)"
      then have I': "length ks' = length ks" "length vs' = length ks" "drop n ks' = drop n ks"
        "drop n vs' = drop n vs" "sift_up h0 i\<^sub>0 = hlist ks' vs' n"
        unfolding fields I_def by auto
      show ?thesis
        unfolding fields prod.case
        apply (rule gwp_RETURNT_I)
        apply (rule emb_leI)
        subgoal using I' by (simp add: h0_def)
        subgoal by (simp add: E_def lift_acost_propagate lift_acost_cost one_enat_def add.assoc less_eq_acost_def)
        done
    qed
    done
qed

subsection \<open>Sift down\<close>

definition min_child_prog :: "int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat, ecost) nrest" where
  "min_child_prog ks n l \<equiv> doN {
    r \<leftarrow> SPECc2 ''add'' (+) l 1;
    hasr \<leftarrow> SPECc2 ''icmp_slt'' (<) r n;
    MIf hasr (doN {
      kr \<leftarrow> mop_array_nth ks r;
      kl \<leftarrow> mop_array_nth ks l;
      lt \<leftarrow> SPECc2 ''icmp_slt'' (<) kr kl;
      MIf lt (RETURN r) (RETURN l)
    }) (RETURN l)
  }"

definition child_cost :: "(char list, nat) acost" where
  "child_cost = cost ''add'' 1 + cost ''icmp_slt'' 2 + cost ''if'' 2 + cost ''load'' 2 + cost ''ofs_ptr'' 2"

lemma min_child_prog_spec:
  assumes "lchild i < n" "n \<le> length ks" "length vs = length ks"
  shows "min_child_prog ks n (lchild i)
           \<le> SPECT (emb (\<lambda>c. c = min_child (hlist ks vs n) i) (lift_acost child_cost))"
  unfolding min_child_prog_def mop_array_nth_def mop_list_get_def SPECc2_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms
  apply (simp_all add: emb'_def min_child_def length_hlist hlist_nth child_cost_def lift_acost_propagate
      lift_acost_cost)
  by (sc_solve; simp add: one_enat_def numeral_eq_enat)+

definition sift_down_prog :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (int list \<times> nat list, ecost) nrest" where
  "sift_down_prog ks vs n i\<^sub>0 \<equiv> doN {
    (ks, vs, _, _) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (\<lambda>(ks, vs, i, go). RETURN go)
      (\<lambda>(ks, vs, i, go). doN {
        ASSERT (i + i + 2 < max_snat 64);
        d \<leftarrow> SPECc2 ''add'' (+) i i;
        l \<leftarrow> SPECc2 ''add'' (+) d 1;
        hasl \<leftarrow> SPECc2 ''icmp_slt'' (<) l n;
        MIf hasl (doN {
          c \<leftarrow> min_child_prog ks n l;
          kc \<leftarrow> mop_array_nth ks c;
          ki \<leftarrow> mop_array_nth ks i;
          lt \<leftarrow> SPECc2 ''icmp_slt'' (<) kc ki;
          MIf lt (doN {
            (ks, vs) \<leftarrow> heap_swap ks vs i c;
            RETURN (ks, vs, c, True)
          }) (RETURN (ks, vs, i, False))
        }) (RETURN (ks, vs, i, False))
      }) (ks, vs, i\<^sub>0, True);
    RETURN (ks, vs)
  }"

definition down_body_cost :: "(char list, nat) acost" where
  "down_body_cost = cost ''add'' 3 + cost ''icmp_slt'' 4 + cost ''if'' 4
     + cost ''load'' 4 + cost ''ofs_ptr'' 4 + swap_cost"

definition down_iter_cost :: "(char list, nat) acost" where
  "down_iter_cost = down_body_cost + cost ''if'' 1 + cost ''call'' 1"

lemma sift_down_step:
  assumes "\<not> length h \<le> lchild i" "fst (h ! min_child h i) < fst (h ! i)"
  shows "sift_down h i = sift_down (swap h i (min_child h i)) (min_child h i)"
  using assms by (subst sift_down.simps) simp

lemma sift_down_stop:
  "length h \<le> lchild i \<or> \<not> fst (h ! min_child h i) < fst (h ! i) \<Longrightarrow> sift_down h i = h"
  by (subst sift_down.simps) auto

lemma log_child:
  assumes "c = lchild i \<or> c = Suc (lchild i)"
  shows "Discrete.log (c + 1) = Discrete.log (i + 1) + 1"
proof -
  have "2 \<le> c + 1" "(c + 1) div 2 = i + 1"
    using assms by (auto simp: lchild_def)
  then show ?thesis
    using log_rec[of "c + 1"] by (simp del: log_half)
qed

lemma lchild_bound: "i < n \<Longrightarrow> n < 2 ^ 62 \<Longrightarrow> i + i + 2 < max_snat 64"
  by (simp add: max_snat_def)

lemma sift_down_prog_spec:
  assumes len: "length vs = length ks" "i\<^sub>0 < n" "n \<le> length ks" "n < 2 ^ 62"
  shows "sift_down_prog ks vs n i\<^sub>0
           \<le> SPECT (emb (\<lambda>(ks', vs'). length ks' = length ks \<and> length vs' = length ks
                              \<and> hlist ks' vs' n = sift_down (hlist ks vs n) i\<^sub>0
                              \<and> drop n ks' = drop n ks \<and> drop n vs' = drop n vs)
                         (lift_acost ((Discrete.log n - Discrete.log (i\<^sub>0 + 1) + 1) *m down_iter_cost
                                      + cost ''if'' 1 + cost ''call'' 1)))"
proof -
  define h0 where "h0 = hlist ks vs n"
  define I where "I = (\<lambda>(ks' :: int list, vs' :: nat list, i, go). length ks' = length ks \<and> length vs' = length ks
     \<and> i < n \<and> drop n ks' = drop n ks \<and> drop n vs' = drop n vs
     \<and> sift_down h0 i\<^sub>0 = (if go then sift_down (hlist ks' vs' n) i else hlist ks' vs' n))"
  define E where "E = (\<lambda>(ks' :: int list, vs' :: nat list, i :: nat, go).
     (if go then Discrete.log n - Discrete.log (i + 1) + 1 else 0) *m down_iter_cost)"
  define body where "body = (\<lambda>(ks :: int list, vs :: nat list, i :: nat, go :: bool). doN {
        ASSERT (i + i + 2 < max_snat 64);
        d \<leftarrow> SPECc2 ''add'' (+) i i;
        l \<leftarrow> SPECc2 ''add'' (+) d 1;
        hasl \<leftarrow> SPECc2 ''icmp_slt'' (<) l n;
        MIf hasl (doN {
          c \<leftarrow> min_child_prog ks n l;
          kc \<leftarrow> mop_array_nth ks c;
          ki \<leftarrow> mop_array_nth ks i;
          lt \<leftarrow> SPECc2 ''icmp_slt'' (<) kc ki;
          MIf lt (doN {
            (ks, vs) \<leftarrow> heap_swap ks vs i c;
            RETURN (ks, vs, c, True)
          }) (RETURN (ks, vs, i, False))
        }) (RETURN (ks, vs, i, False))
      })"
  have wfC: "wfR2 down_iter_cost"
    by (simp add: down_iter_cost_def down_body_cost_def swap_cost_def)
  have loop: "monadic_WHILEIT (\<lambda>_. True) (\<lambda>(ks, vs, i, go). RETURN go) body (ks, vs, i\<^sub>0, True)
      \<le> SPECT (emb (\<lambda>s. I s \<and> \<not> (\<lambda>(ks, vs, i, go). go) s)
                    (lift_acost (E (ks, vs, i\<^sub>0, True) + (0 + cost ''if'' 1 + cost ''call'' 1))))"
  proof (rule while_rule[where B = "\<lambda>_. down_body_cost"])
    show "I (ks, vs, i\<^sub>0, True)" using len by (simp add: I_def h0_def)
    show "wfR2 (E s)" for s by (cases s) (auto simp: E_def intro!: wfR2_costmult wfC)
    show "(case s of (ks, vs, i, go) \<Rightarrow> RETURN go) \<le> SPECT [(case s of (ks, vs, i, go) \<Rightarrow> go) \<mapsto> lift_acost 0]"
      for s by (cases s) (simp add: lift_acost_zero RETURNT_def le_fun_def)
    fix s assume Is: "I s" and gs: "case s of (ks, vs, i, go) \<Rightarrow> go"
    obtain ks' vs' i go where s: "s = (ks', vs', i, go)" by (cases s)
    have go: go using gs s by simp
    have I': "length ks' = length ks" "length vs' = length ks" "i < n" "drop n ks' = drop n ks"
      "drop n vs' = drop n vs" "sift_down h0 i\<^sub>0 = sift_down (hlist ks' vs' n) i"
      using Is go unfolding s I_def by auto
    show "body s \<le> SPECT (emb (\<lambda>s'. I s' \<and> E s' + (0 + down_body_cost + cost ''if'' 1 + cost ''call'' 1) \<le> E s)
                               (lift_acost down_body_cost))"
    proof -
      define h where "h = hlist ks' vs' n"
      have hl: "length h = n" using I' len by (simp add: h_def length_hlist)
      have hn: "\<And>j. j < n \<Longrightarrow> h ! j = (ks' ! j, vs' ! j)"
        using I' len by (simp add: h_def hlist_nth)
      have iC: "0 + down_body_cost + cost ''if'' 1 + cost ''call'' 1 = down_iter_cost"
        by (simp add: down_iter_cost_def add.assoc)
      have Eis: "E (ks', vs', i, go) = (Discrete.log n - Discrete.log (i + 1) + 1) *m down_iter_cost"
        using go by (simp add: E_def)
      have stopI: "I (ks', vs', i, False) \<and> E (ks', vs', i, False)
          + (0 + down_body_cost + cost ''if'' 1 + cost ''call'' 1) \<le> E (ks', vs', i, go)"
        if "length h \<le> lchild i \<or> \<not> fst (h ! min_child h i) < fst (h ! i)"
      proof
        show "I (ks', vs', i, False)"
          using I' sift_down_stop[OF that] by (simp add: I_def h_def)
        have "0 *m down_iter_cost + down_iter_cost \<le> (Discrete.log n - Discrete.log (i + 1) + 1) *m down_iter_cost"
          unfolding costmult_Suc by (rule costmult_mono_nat) simp
        then show "E (ks', vs', i, False) + (0 + down_body_cost + cost ''if'' 1 + cost ''call'' 1)
            \<le> E (ks', vs', i, go)"
          unfolding iC Eis by (simp add: E_def)
      qed
      have swapI: "I (swap ks' i c, swap vs' i c, c, True) \<and> E (swap ks' i c, swap vs' i c, c, True)
          + (0 + down_body_cost + cost ''if'' 1 + cost ''call'' 1) \<le> E (ks', vs', i, go)"
        if c: "c = min_child h i" "\<not> length h \<le> lchild i" "fst (h ! c) < fst (h ! i)" for c
      proof
        have cp: "c < n" "i < c" "c = lchild i \<or> c = Suc (lchild i)"
          using min_child_props[of i h] c hl unfolding min_child_def by auto
        show "I (swap ks' i c, swap vs' i c, c, True)"
          unfolding I_def using cp I' len
          by (simp add: drop_swap hlist_swap sift_down_step[of h i, OF c(2), folded c(1), OF c(3), unfolded h_def]
              hl[unfolded h_def])
        have lc: "Discrete.log (c + 1) = Discrete.log (i + 1) + 1" by (rule log_child[OF cp(3)])
        have "Discrete.log (c + 1) \<le> Discrete.log n" using cp(1) by (intro log_le_iff) simp
        then have "Discrete.log n - Discrete.log (c + 1) + 1 + 1 = Discrete.log n - Discrete.log (i + 1) + 1"
          using lc by simp
        then have "E (swap ks' i c, swap vs' i c, c, True) + (0 + down_body_cost + cost ''if'' 1 + cost ''call'' 1)
            = (Discrete.log n - Discrete.log (i + 1) + 1) *m down_iter_cost"
          unfolding iC by (simp only: E_def prod.case if_True costmult_Suc Suc_eq_plus1)
        then show "E (swap ks' i c, swap vs' i c, c, True) + (0 + down_body_cost + cost ''if'' 1 + cost ''call'' 1)
            \<le> E (ks', vs', i, go)"
          unfolding Eis by (simp add: less_eq_acost_def)
      qed
      have lc: "i + i + 1 = lchild i" by (simp add: lchild_def)
      have mc: "min_child_prog ks' n (i + i + 1) \<le> SPECT (emb (\<lambda>c. c = min_child h i) (lift_acost child_cost))"
        if "i + i + 1 < n" using min_child_prog_spec[OF that[unfolded lc], of ks' vs'] I' len lc
        by (simp add: h_def)
      show ?thesis
        unfolding s body_def prod.case mop_array_nth_def mop_list_get_def SPECc2_def
        apply (rule gwp_specifies_I)
        apply (refine_vcg \<open>-\<close>)
        subgoal premises q
        proof -
          have nl: "\<not> length h \<le> lchild i" using q(2) hl lc by simp
          have cb: "min_child h i < n" using min_child_props[of i h] nl hl by auto
          show ?thesis
            apply (rule gwp_use_spec[OF mc[OF q(2)]])
            apply (refine_vcg \<open>-\<close>)
            subgoal for x
              apply (rule gwp_use_spec[OF heap_swap_spec])
              using cb I' len apply simp_all
              apply (rule gwp_RETURNT_I)
              apply (rule emb_leI)
              subgoal premises r
                using swapI[of x] r nl hn[of x] hn[of i] cb I'(3) by simp
              by (simp add: down_body_cost_def child_cost_def swap_cost_def lift_acost_propagate
                  lift_acost_cost; sc_solve; simp add: one_enat_def)
            subgoal for x
              apply (rule emb_leI)
              subgoal premises r
                using stopI r nl hn[of x] hn[of i] cb I'(3) by simp
              by (simp add: down_body_cost_def child_cost_def swap_cost_def lift_acost_propagate
                  lift_acost_cost; sc_solve; simp add: one_enat_def)
            subgoal using I'(1,3) len by simp
            subgoal using cb I'(1) len by simp
            done
        qed
        subgoal premises q
          apply (rule emb_leI)
          subgoal using stopI q(2) hl lc by simp
          by (simp add: down_body_cost_def swap_cost_def lift_acost_propagate lift_acost_cost;
              sc_solve; simp add: one_enat_def)
        subgoal using lchild_bound I'(3) len(4) by blast
        done
    qed
  qed
  show ?thesis
    unfolding sift_down_prog_def body_def[symmetric]
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF loop])
    subgoal for x
    proof (cases x)
      case (fields ks' vs' i go)
      assume "I x \<and> \<not> (case x of (ks, vs, i, go) \<Rightarrow> go)"
      then have I': "length ks' = length ks" "length vs' = length ks" "drop n ks' = drop n ks"
        "drop n vs' = drop n vs" "sift_down h0 i\<^sub>0 = hlist ks' vs' n"
        unfolding fields I_def by auto
      show ?thesis
        unfolding fields prod.case
        apply (rule gwp_RETURNT_I)
        apply (rule emb_leI)
        subgoal using I' by (simp add: h0_def)
        subgoal by (simp add: E_def lift_acost_propagate lift_acost_cost one_enat_def add.assoc less_eq_acost_def)
        done
    qed
    done
qed

subsection \<open>Push and pop\<close>

definition heap_push :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> (int list \<times> nat list \<times> nat, ecost) nrest" where
  "heap_push ks vs n k v \<equiv> doN {
    ASSERT (n + 1 < max_snat 64);
    ks \<leftarrow> mop_array_upd ks n k;
    vs \<leftarrow> mop_array_upd vs n v;
    (ks, vs) \<leftarrow> sift_up_prog ks vs n;
    n \<leftarrow> SPECc2 ''add'' (+) n 1;
    RETURN (ks, vs, n)
  }"

definition push_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "push_cost cap = cost ''store'' 2 + cost ''ofs_ptr'' 2 + cost ''add'' 1 + cost ''if'' 1 + cost ''call'' 1
     + (Discrete.log cap + 1) *m up_iter_cost"

lemma hlist_snoc:
  assumes "n < length ks" "length vs = length ks"
  shows "hlist (ks[n := k]) (vs[n := v]) (Suc n) = hlist ks vs n @ [(k, v)]"
proof -
  have l: "length (take n (zip ks vs)) = n" using assms by simp
  have "take (Suc n) ((zip ks vs)[n := (k, v)]) = (take n (zip ks vs) @ [zip ks vs ! n])[n := (k, v)]"
    using assms by (simp add: take_update_swap take_Suc_conv_app_nth)
  also have "\<dots> = take n (zip ks vs) @ [(k, v)]"
    using list_update_length[of "take n (zip ks vs)" "zip ks vs ! n" "[]" "(k, v)"] l by simp
  finally show ?thesis
    unfolding hlist_def by (simp add: zip_update)
qed

lemma heap_push_spec:
  assumes len: "length vs = length ks" "n < length ks" "length ks < 2 ^ 62"
  shows "heap_push ks vs n k v
           \<le> SPECT (emb (\<lambda>(ks', vs', n'). length ks' = length ks \<and> length vs' = length ks \<and> n' = Suc n
                                         \<and> hlist ks' vs' n' = push (hlist ks vs n) (k, v))
                         (lift_acost (push_cost (length ks))))"
proof -
  have su: "sift_up_prog (ks[n := k]) (vs[n := v]) n
      \<le> SPECT (emb (\<lambda>(ks', vs'). length ks' = length ks \<and> length vs' = length ks
                     \<and> hlist ks' vs' (Suc n) = sift_up (hlist (ks[n := k]) (vs[n := v]) (Suc n)) n
                     \<and> drop (Suc n) ks' = drop (Suc n) (ks[n := k]) \<and> drop (Suc n) vs' = drop (Suc n) (vs[n := v]))
             (lift_acost ((Discrete.log (n + 1) + 1) *m up_iter_cost + cost ''if'' 1 + cost ''call'' 1)))"
    using sift_up_prog_spec[of "vs[n := v]" "ks[n := k]" n "Suc n"] len by simp
  have hl: "length (hlist ks vs n) = n" using len by (simp add: length_hlist)
  have lg: "Suc (Discrete.log (Suc n)) *m up_iter_cost \<le> Suc (Discrete.log (length ks)) *m up_iter_cost"
    using len(2) by (intro costmult_mono_nat) (simp add: log_le_iff)
  show ?thesis
    unfolding heap_push_def mop_array_upd_def mop_list_set_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using len
    apply (simp_all add: max_snat_def)
    apply (rule gwp_use_spec[OF su])
    subgoal for x
      apply (cases x)
      apply simp
      apply (refine_vcg \<open>-\<close>)
      apply (rule emb_leI)
      subgoal using hl by (simp add: hlist_snoc push_def)
      apply (simp add: push_cost_def lift_acost_propagate lift_acost_cost)
      apply (rule ecost_le_replace_last[OF _ lift_acost_mono[OF lg]])
      apply sc_solve
      by (simp add: leq_sidecon_def add_ac one_enat_def)
    done
qed

definition heap_pop :: "int list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (int list \<times> nat list \<times> nat \<times> int \<times> nat, ecost) nrest" where
  "heap_pop ks vs n \<equiv> doN {
    k0 \<leftarrow> mop_array_nth ks 0;
    v0 \<leftarrow> mop_array_nth vs 0;
    ASSERT (1 \<le> n);
    m \<leftarrow> SPECc2 ''sub'' (-) n 1;
    km \<leftarrow> mop_array_nth ks m;
    vm \<leftarrow> mop_array_nth vs m;
    ks \<leftarrow> mop_array_upd ks 0 km;
    vs \<leftarrow> mop_array_upd vs 0 vm;
    more \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 m;
    (ks, vs) \<leftarrow> MIf more (sift_down_prog ks vs m 0) (RETURN (ks, vs));
    RETURN (ks, vs, m, k0, v0)
  }"

definition pop_cost :: "nat \<Rightarrow> (char list, nat) acost" where
  "pop_cost cap = cost ''load'' 4 + cost ''ofs_ptr'' 6 + cost ''store'' 2 + cost ''sub'' 1 + cost ''icmp_slt'' 1
     + cost ''if'' 2 + cost ''call'' 1 + (Discrete.log cap + 1) *m down_iter_cost"

lemma hlist_pop:
  assumes "1 < n" "n \<le> length ks" "length vs = length ks"
  shows "hlist (ks[0 := ks ! (n - 1)]) (vs[0 := vs ! (n - 1)]) (n - 1)
           = (butlast (hlist ks vs n))[0 := last (hlist ks vs n)]"
proof -
  have "butlast (take n (zip ks vs)) = take (n - 1) (zip ks vs)"
    using assms by (simp add: butlast_take)
  moreover have "last (take n (zip ks vs)) = (ks ! (n - 1), vs ! (n - 1))"
  proof -
    have "take n (zip ks vs) \<noteq> []" "length (take n (zip ks vs)) = n" using assms by auto
    then show ?thesis using assms by (subst last_conv_nth) simp_all
  qed
  ultimately show ?thesis
    unfolding hlist_def by (simp add: zip_update take_update_swap)
qed

lemma heap_pop_spec:
  assumes len: "length vs = length ks" "0 < n" "n \<le> length ks" "length ks < 2 ^ 62"
  shows "heap_pop ks vs n
           \<le> SPECT (emb (\<lambda>(ks', vs', n', k, v). length ks' = length ks \<and> length vs' = length ks \<and> n' = n - 1
                                             \<and> hlist ks' vs' n' = pop (hlist ks vs n)
                                             \<and> (k, v) = hlist ks vs n ! 0)
                         (lift_acost (pop_cost (length ks))))"
proof -
  have sd: "sift_down_prog (ks[0 := ks ! (n - 1)]) (vs[0 := vs ! (n - 1)]) (n - 1) 0
      \<le> SPECT (emb (\<lambda>(ks', vs'). length ks' = length ks \<and> length vs' = length ks
             \<and> hlist ks' vs' (n - 1) = sift_down (hlist (ks[0 := ks ! (n - 1)]) (vs[0 := vs ! (n - 1)]) (n - 1)) 0
             \<and> drop (n - 1) ks' = drop (n - 1) (ks[0 := ks ! (n - 1)])
             \<and> drop (n - 1) vs' = drop (n - 1) (vs[0 := vs ! (n - 1)]))
           (lift_acost ((Discrete.log (n - 1) + 1) *m down_iter_cost + cost ''if'' 1 + cost ''call'' 1)))"
    if "0 < n - 1"
    using sift_down_prog_spec[of "vs[0 := vs ! (n - 1)]" "ks[0 := ks ! (n - 1)]" 0 "n - 1"] len that by simp
  have lg: "Suc (Discrete.log (n - 1)) *m down_iter_cost \<le> Suc (Discrete.log (length ks)) *m down_iter_cost"
    using len by (intro costmult_mono_nat) (simp add: log_le_iff)
  have h0: "hlist ks vs n ! 0 = (ks ! 0, vs ! 0)" using len by (simp add: hlist_nth)
  have hl: "length (hlist ks vs n) = n" using len by (simp add: length_hlist)
  have ne: "ks \<noteq> []" "vs \<noteq> []" using len by auto
  show ?thesis
    unfolding heap_pop_def mop_array_nth_def mop_array_upd_def mop_list_get_def mop_list_set_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    subgoal premises q
      apply (rule gwp_use_spec[OF sd[OF q(8)]])
      subgoal for y
        apply (cases y)
        apply simp
        apply (refine_vcg \<open>-\<close>)
        apply (rule emb_leI)
        subgoal using q(8) len hl h0 hlist_pop[of n ks vs] by (simp add: pop_def)
        apply (simp add: pop_cost_def lift_acost_propagate lift_acost_cost)
        apply (rule ecost_le_replace_last[OF _ lift_acost_mono[OF lg]])
        apply sc_solve
        by (simp add: sym_cost_simps)
      done
    subgoal premises q
      apply (rule emb_leI)
      subgoal using q len h0 by (simp add: pop_def hlist_def)
      apply (simp add: pop_cost_def lift_acost_propagate lift_acost_cost)
      apply (rule acost_le_add_right)
      apply sc_solve
      by (simp add: one_enat_def numeral_eq_enat)
    using len ne by simp_all
qed

subsection \<open>Refinement to LLVM\<close>

text \<open>Keys are 256-bit, as in the final Dijkstra; values are 64-bit vertex ids.\<close>

abbreviation "key_assn \<equiv> sint_assn' TYPE(256)"
abbreviation "vid_assn \<equiv> snat_assn' TYPE(64)"

sepref_def heap_push_impl is "uncurry4 heap_push"
  :: "(array_assn key_assn)\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>d *\<^sub>a vid_assn\<^sup>k *\<^sub>a key_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a array_assn key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn"
  unfolding heap_push_def sift_up_prog_def heap_swap_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

sepref_def heap_pop_impl is "uncurry2 heap_pop"
  :: "(array_assn key_assn)\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>d *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a array_assn key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a key_assn \<times>\<^sub>a vid_assn"
  unfolding heap_pop_def sift_down_prog_def min_child_prog_def heap_swap_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

end
