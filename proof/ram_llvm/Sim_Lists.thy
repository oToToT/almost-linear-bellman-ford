section \<open>List combinators of counted programs on arrays\<close>
theory Sim_Lists
  imports Sim_Loops
begin

text \<open>A list of known length is an array. \<open>tmap\<close> allocates its result and fills it; the
  allocation and the exit are paid by the \<open>n + 1\<close> extra steps of \<open>tmap_eq\<close>.\<close>

lemma array_new_spec: "mop_array_new A d n \<le> SPECT (emb (\<lambda>r. r = replicate n d) (lift_acost (cost'_narray_new n)))"
  unfolding mop_array_new_def mop_list_init_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp_all add: emb'_def)

definition nmap :: "'l::len2 itself \<Rightarrow> ('b \<Rightarrow> 'c \<Rightarrow> assn) \<Rightarrow> 'b \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> ('b, ecost) nrest)
    \<Rightarrow> ('b list, ecost) nrest" where
  "nmap T A d n g = doN {
     out \<leftarrow> mop_array_new A d n;
     wfor T 0 n (\<lambda>i out. doN { y \<leftarrow> g i; mop_array_upd out i y }) out }"

lemma map_take_update:
  assumes "i < length xs"
  shows "(map f (take i xs) @ replicate (length xs - i) d)[i := f (xs ! i)]
      = map f (take (Suc i) xs) @ replicate (length xs - Suc i) d"
proof -
  have e: "length xs - i = Suc (length xs - Suc i)" using assms by (simp add: Suc_diff_Suc)
  have r: "replicate (length xs - i) d = d # replicate (length xs - Suc i) d" unfolding e by simp
  show ?thesis using assms unfolding r by (simp add: take_Suc_conv_app_nth list_update_append)
qed

lemma spec_bind:
  fixes A C :: "(char list, nat) acost"
  assumes m: "m \<le> SPECT (emb P (lift_acost A))" and f: "\<And>x. P x \<Longrightarrow> f x \<le> SPECT (emb Q (lift_acost C))"
  shows "bindT m f \<le> SPECT (emb Q (lift_acost (A + C)))"
proof -
  have m': "m \<le> SPECT (emb' P (\<lambda>_. lift_acost A))" using m by simp
  have "bindT m f \<le> SPECT (emb Q (lift_acost A + lift_acost C))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF m'])
    subgoal for x
      apply (rule gwp_use_spec[OF f[of x]])
      by (auto simp: emb'_def)
    done
  then show ?thesis by (simp add: lift_acost_propagate)
qed

lemma array_upd_spec: "i < length xs \<Longrightarrow> mop_array_upd xs i x \<le> SPECT (emb (\<lambda>r. r = xs[i := x]) (lift_acost mop_array_upd_cost))"
  unfolding mop_array_upd_def mop_list_set_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  by (simp_all add: emb'_def)

lemma acost_swap3: "(N :: ('x, nat) acost) + (S + E) = S + (N + E)"
  by (simp add: add_ac)

lemma tmap_sim:
  assumes len: "n = length xs" "n < max_snat LENGTH('l::len2)"
    and body: "\<And>i. i < n \<Longrightarrow> g i \<le> SPECT (emb (\<lambda>y. y = f (xs ! i)) (lift_acost B))" and wfB: "wfR2 B"
    and cost: "B + mop_array_upd_cost + for_it_cost \<le> c *m K" "cost'_narray_new n + for_exit_cost \<le> (n + 1) *m K"
  shows "sim K (tmap c f xs) (nmap TYPE('l) A d n g)"
proof (rule simI)
  define I where "I = (\<lambda>i out. out = map f (take i xs) @ replicate (n - i) d)"
  have L: "wfor TYPE('l) 0 n (\<lambda>i out. doN { y \<leftarrow> g i; mop_array_upd out i y }) (replicate n d)
      \<le> SPECT (emb (I n) (lift_acost (sum_list (map (\<lambda>i. (B + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost)))"
  proof (rule wfor_rule)
    show "0 \<le> n" "n < max_snat LENGTH('l)" using len by simp_all
    show "I 0 (replicate n d)" by (simp add: I_def)
    show "wfR2 (B + mop_array_upd_cost)" using wfB by simp
  next
    fix i out assume i: "0 \<le> i" "i < n" and inv: "I i out"
    have lo: "i < length out" using i inv len by (simp add: I_def)
    have nxt: "I (Suc i) (out[i := f (xs ! i)])" using inv i len by (simp add: I_def map_take_update)
    show "doN { y \<leftarrow> g i; mop_array_upd out i y } \<le> SPECT (emb (I (Suc i)) (lift_acost (B + mop_array_upd_cost)))"
      by (rule spec_bind[OF body[OF i(2)]]) (use lo nxt in \<open>auto intro: order_trans[OF array_upd_spec] simp: le_fun_def emb'_def\<close>)
  qed
  have t: "tval (tmap c f xs) = map f xs" "ttime (tmap c f xs) = (c + 1) * n + 1"
    using len by (simp_all add: tmap_eq)
  show "nmap TYPE('l) A d n g \<le> SPECT (emb (\<lambda>r. r = tval (tmap c f xs))
      (lift_acost (cost'_narray_new n + (sum_list (map (\<lambda>i. (B + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost))))"
    unfolding nmap_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF array_new_spec])
    subgoal for out
      apply hypsubst
      apply (rule gwp_use_spec[OF L])
      subgoal for r
        apply (rule emb_leI)
        subgoal using len by (simp add: I_def t(1))
        unfolding add_0_left lift_acost_propagate[of "cost'_narray_new n" "sum_list (map (\<lambda>i. (B + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost"]
        by (rule acost_le_refl)
      done
    done
  have e1: "sum_list (map (\<lambda>i. B + mop_array_upd_cost + for_it_cost) [0..<n]) = n *m (B + mop_array_upd_cost + for_it_cost)"
    by (simp only: sum_list_const_acost length_upt diff_zero)
  have e2: "(c + 1) * n + 1 = c * n + (n + 1)" by simp
  have e3: "cost'_narray_new n + (n *m (B + mop_array_upd_cost + for_it_cost) + for_exit_cost)
      = n *m (B + mop_array_upd_cost + for_it_cost) + (cost'_narray_new n + for_exit_cost)"
    by (rule acost_swap3)
  show "cost'_narray_new n + (sum_list (map (\<lambda>i. (B + mop_array_upd_cost) + for_it_cost) [0..<n]) + for_exit_cost)
      \<le> ttime (tmap c f xs) *m K"
    unfolding t(2) e1 e2 e3 by (rule linear_cost[OF cost])
qed

subsection \<open>Combinators that are folds or maps\<close>

text \<open>A relation to a counted program sees only its value and its time, so a combinator may be
  replaced by any other with the same two.\<close>

lemma simr_cong: "tval p = tval p' \<Longrightarrow> ttime p = ttime p' \<Longrightarrow> simr R K p q \<longleftrightarrow> simr R K p' q"
  by (simp add: simr_def)

lemma sim_cong: "tval p = tval p' \<Longrightarrow> ttime p = ttime p' \<Longrightarrow> sim K p q \<longleftrightarrow> sim K p' q"
  by (simp add: sim_def)

lemma tupt_as_tmap: "tval (tupt c g i n) = tval (tmap c g [i..<n])" "ttime (tupt c g i n) = ttime (tmap c g [i..<n])"
  by (simp_all add: tupt_eq tmap_eq)

lemma fold_add: "fold (\<lambda>x a. a + g x) xs a = a + sum_list (map g xs)"
  by (induction xs arbitrary: a) (simp_all add: add.assoc)

lemma tsum_as_fold: "tval (Tick.tsum c g xs a) = tval (tfoldl c (\<lambda>x a. a + g x) xs a)"
    "ttime (Tick.tsum c g xs a) = ttime (tfoldl c (\<lambda>x a. a + g x) xs a)"
  by (simp_all add: tsum_eq tfoldl_parts fold_add)

lemma fold_all: "fold (\<lambda>x b. b \<and> P x) xs b = (b \<and> list_all P xs)"
  by (induction xs arbitrary: b) auto

lemma tall_as_fold: "tval (tall c P xs) = tval (tfoldl c (\<lambda>x b. b \<and> P x) xs True)"
    "ttime (tall c P xs) = ttime (tfoldl c (\<lambda>x b. b \<and> P x) xs True)"
  by (simp_all add: tall_eq tfoldl_parts fold_all)

lemma fold_ex: "fold (\<lambda>u b. b \<or> P u) [i..<n] b = (b \<or> (\<exists>u. i \<le> u \<and> u < n \<and> P u))"
proof (induction "n - i" arbitrary: i b)
  case 0 then show ?case by auto
next
  case (Suc k)
  then have i: "i < n" by simp
  have "[i..<n] = i # [Suc i..<n]" using i by (simp add: upt_conv_Cons)
  moreover have "(\<exists>u. i \<le> u \<and> u < n \<and> P u) = (P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u))"
  proof
    assume "\<exists>u. i \<le> u \<and> u < n \<and> P u"
    then obtain u where u: "i \<le> u" "u < n" "P u" by blast
    show "P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)"
    proof (cases "u = i")
      case True then show ?thesis using u by simp
    next
      case False then show ?thesis using u by (auto simp: Suc_le_eq)
    qed
  next
    assume "P i \<or> (\<exists>u. Suc i \<le> u \<and> u < n \<and> P u)"
    then show "\<exists>u. i \<le> u \<and> u < n \<and> P u" using i Suc_leD by blast
  qed
  ultimately show ?case using Suc(1)[of "Suc i" "b \<or> P i"] Suc(2) by auto
qed

lemma texr_as_fold: "tval (texr c P i n) = tval (tfoldl c (\<lambda>u b. b \<or> P u) [i..<n] False)"
    "ttime (texr c P i n) = ttime (tfoldl c (\<lambda>u b. b \<or> P u) [i..<n] False)"
  by (simp_all add: texr_eq tfoldl_parts fold_ex)

lemma trev_as_fold: "tval (trev c xs acc) = tval (tfoldl c (#) xs acc)" "ttime (trev c xs acc) = ttime (tfoldl c (#) xs acc)"
  by (simp_all add: trev_eq tfoldl_parts fold_Cons_rev)

end
