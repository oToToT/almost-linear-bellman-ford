section \<open>Uniform credits for composed and recursive costs\<close>
theory Credits
  imports NREST_Loops
begin

text \<open>
  Component specifications name their exact costs per LLVM currency. To sum costs over the
  calls of a recursion, and to amortise counter resets with a potential, it is simpler to bound
  every currency by the same number: \<open>credits k\<close> allows \<open>k\<close> of each of the 37 currencies
  of the LLVM cost model, so its total is \<open>37 k\<close>. A cost with finite support in those currencies
  is at most the credits of its total, and \<open>credits\<close> is additive, so the bounds of a composed
  program become arithmetic on natural numbers.

  The recursive call of \<open>potential\<close> sits inside the loop over the pieces of a cover. Its body is
  a fixed point only if a while loop is monotone in the function it calls, in both the refinement
  order and the flat order. Both are proved here from the definition of \<open>monadic_WHILEIT\<close>.
\<close>

subsection \<open>Loops are monotone in their body\<close>

lemma WHILEIT_body_mono2:
  fixes f :: "'s \<Rightarrow> ('s, (char list, enat) acost) nrest" and b :: "'s \<Rightarrow> (bool, (char list, enat) acost) nrest"
  shows "mono2 (\<lambda>D s. doN { ASSERT (I s); bv \<leftarrow> b s;
    MIf bv (doN { s \<leftarrow> f s; SPECT [()\<mapsto> (cost ''call'' 1)]; D s }) (RETURNT s) })"
  by refine_mono

lemma WHILEIT_flat_mono[refine_mono]:
  fixes f f' :: "'s \<Rightarrow> ('s, (char list, enat) acost) nrest" and b :: "'s \<Rightarrow> (bool, (char list, enat) acost) nrest"
  assumes F: "\<And>s. flat_ge (f s) (f' s)"
  shows "flat_ge (monadic_WHILEIT I b f s) (monadic_WHILEIT I b f' s)"
  unfolding monadic_WHILEIT_def
  apply refine_mono
  unfolding RECT_flat_gfp_def
  apply (simp only: WHILEIT_body_mono2 if_True)
  apply (rule flatf_fp_mono)
  subgoal using WHILEIT_body_mono2[unfolded mono2_def] by blast
  subgoal using WHILEIT_body_mono2[unfolded mono2_def] by blast
  apply refine_mono
  by (rule F)

lemma WHILEIT_mono[refine_mono]:
  fixes f f' :: "'s \<Rightarrow> ('s, (char list, enat) acost) nrest" and b :: "'s \<Rightarrow> (bool, (char list, enat) acost) nrest"
  assumes F: "\<And>s. f s \<le> f' s"
  shows "monadic_WHILEIT I b f s \<le> monadic_WHILEIT I b f' s"
  unfolding monadic_WHILEIT_def
  apply refine_mono
  by (rule F)

subsection \<open>Credits\<close>

definition llvm_currencies :: "string set" where
  "llvm_currencies = {''add'', ''and'', ''ashr'', ''call'', ''extract_fst'', ''extract_snd'', ''free'',
    ''gep_fst'', ''gep_snd'', ''icmp_eq'', ''icmp_ne'', ''icmp_sle'', ''icmp_slt'', ''icmp_ule'',
    ''icmp_ult'', ''if'', ''insert_fst'', ''insert_snd'', ''load'', ''lshr'', ''malloc'', ''mul'',
    ''ofs_ptr'', ''or'', ''ptrcmp_eq'', ''ptrcmp_ne'', ''sdiv'', ''sext'', ''shl'', ''srem'', ''store'',
    ''sub'', ''trunc'', ''udiv'', ''urem'', ''xor'', ''zext''}"

lemma card_llvm_currencies: "card llvm_currencies = 37"
  by (simp add: llvm_currencies_def)

lemma finite_llvm_currencies[simp]: "finite llvm_currencies"
  by (simp add: llvm_currencies_def)

definition credits :: "nat \<Rightarrow> (string, nat) acost" where
  "credits k = acostC (\<lambda>c. if c \<in> llvm_currencies then k else 0)"

definition in_llvm :: "(string, nat) acost \<Rightarrow> bool" where
  "in_llvm a \<longleftrightarrow> (\<forall>c. the_acost a c \<noteq> 0 \<longrightarrow> c \<in> llvm_currencies)"

lemma in_llvm_cost[simp]: "n \<in> llvm_currencies \<Longrightarrow> in_llvm (cost n k)"
  by (simp add: in_llvm_def cost_def zero_acost_def)

lemma in_llvm_zero[simp]: "in_llvm 0"
  by (simp add: in_llvm_def zero_acost_def)

lemma in_llvm_add[simp]: "in_llvm a \<Longrightarrow> in_llvm b \<Longrightarrow> in_llvm (a + b)"
  by (cases a; cases b) (auto simp: in_llvm_def)

lemma in_llvm_mult[simp]: "in_llvm a \<Longrightarrow> in_llvm (k *m a)"
  by (cases a) (auto simp: in_llvm_def costmult_def)

lemma in_llvm_sum_list: "(\<And>x. x \<in> set xs \<Longrightarrow> in_llvm x) \<Longrightarrow> in_llvm (sum_list xs)"
  by (induction xs) auto

lemma in_llvm_credits[simp]: "in_llvm (credits k)"
  by (simp add: in_llvm_def credits_def)

lemma in_llvm_wfR2: "in_llvm a \<Longrightarrow> wfR2 a"
  unfolding wfR2_def in_llvm_def by (rule finite_subset[of _ llvm_currencies]) auto

lemma credits_add: "credits a + credits b = credits (a + b)"
  by (simp add: credits_def fun_eq_iff)

lemma credits_mono: "a \<le> b \<Longrightarrow> credits a \<le> credits b"
  by (simp add: credits_def less_eq_acost_def)

lemma credits_le_iff: "credits a \<le> credits b \<longleftrightarrow> a \<le> b"
proof
  assume "credits a \<le> credits b"
  then have "the_acost (credits a) ''add'' \<le> the_acost (credits b) ''add''" by (simp add: less_eq_acost_def)
  then show "a \<le> b" by (simp add: credits_def llvm_currencies_def)
qed (rule credits_mono)

lemma credits_zero[simp]: "credits 0 = 0"
  by (simp add: credits_def zero_acost_def)

lemma credits_minus: "credits a - credits b = credits (a - b)"
  by (simp add: credits_def fun_eq_iff)

lemma sum_credits_credits: "Sum_any (the_acost (credits k)) = 37 * k"
proof -
  have "Sum_any (the_acost (credits k)) = (\<Sum>c\<in>llvm_currencies. k)"
    unfolding credits_def by (simp add: Sum_any.expand_superset[of llvm_currencies] if_distrib cong: if_cong)
  then show ?thesis by (simp add: card_llvm_currencies)
qed

lemma to_credits:
  assumes "in_llvm a"
  shows "a \<le> credits (Sum_any (the_acost a))"
proof -
  have fin: "finite {c. the_acost a c \<noteq> 0}" using in_llvm_wfR2[OF assms] by (simp add: wfR2_def)
  have "the_acost a c \<le> Sum_any (the_acost a)" for c
  proof (cases "the_acost a c = 0")
    case False
    then show ?thesis using fin unfolding Sum_any.expand_set
      by (intro member_le_sum) auto
  qed simp
  then show ?thesis using assms by (cases a) (auto simp: credits_def less_eq_acost_def in_llvm_def)
qed

lemma cost_le_credits: "n \<in> llvm_currencies \<Longrightarrow> k \<le> j \<Longrightarrow> cost n k \<le> credits j"
  by (auto simp: cost_def credits_def less_eq_acost_def zero_acost_def)

abbreviation ecredits :: "nat \<Rightarrow> (string, enat) acost" where "ecredits k \<equiv> lift_acost (credits k)"

lemma ecredits_add: "ecredits a + ecredits b = ecredits (a + b)"
  by (simp add: lift_acost_propagate[symmetric] credits_add)

lemma ecredits_mono: "a \<le> b \<Longrightarrow> ecredits a \<le> ecredits b"
  by (rule lift_acost_mono[OF credits_mono])

lemma ecredits_zero[simp]: "ecredits 0 = 0"
  by (simp add: lift_acost_zero)

lemma ecost_le_ecredits: "n \<in> llvm_currencies \<Longrightarrow> k \<le> j \<Longrightarrow> cost n (enat k) \<le> ecredits j"
  using lift_acost_mono[OF cost_le_credits[of n k j]] by (simp add: lift_acost_cost)

lemma cost_one_le_ecredits: "n \<in> llvm_currencies \<Longrightarrow> cost n (1::enat) \<le> ecredits 1"
  using ecost_le_ecredits[of n 1 1] by (simp add: one_enat_def)

lemma ecredits_le_iff: "ecredits a \<le> ecredits b \<longleftrightarrow> a \<le> b"
  by (auto simp: credits_def lift_acost_def less_eq_acost_def llvm_currencies_def)

lemma spec_to_credits:
  assumes "m \<le> SPECT (emb Q (lift_acost a))" "in_llvm a" "Sum_any (the_acost a) \<le> k"
  shows "m \<le> SPECT (emb Q (ecredits k))"
proof -
  have "lift_acost a \<le> ecredits k"
    apply (rule lift_acost_mono)
    using to_credits[OF assms(2)] credits_mono[OF assms(3)] by (rule acost_le_trans)
  then have "SPECT (emb Q (lift_acost a)) \<le> SPECT (emb Q (ecredits k))" by (auto simp: le_fun_def emb'_def)
  then show ?thesis using assms(1) by (rule order.trans[rotated])
qed

text \<open>An amortised specification: the cost of a run is what it lowers the potential \<open>\<Phi>\<close>.\<close>

lemma spec_to_amortised:
  assumes run: "m \<le> SPECT (emb Q (lift_acost a))" and A: "in_llvm a"
    and pay: "\<And>r. Q r \<Longrightarrow> Sum_any (the_acost a) + \<Phi> r \<le> k"
  shows "m \<le> SPECT (emb' (\<lambda>r. Q r \<and> \<Phi> r \<le> k) (\<lambda>r. ecredits (k - \<Phi> r)))"
proof -
  have each: "lift_acost a \<le> ecredits (k - \<Phi> r)" if "Q r" for r
    apply (rule lift_acost_mono)
    apply (rule acost_le_trans[OF to_credits[OF A]])
    apply (rule credits_mono)
    using pay[OF that] by linarith
  have "SPECT (emb Q (lift_acost a)) \<le> SPECT (emb' (\<lambda>r. Q r \<and> \<Phi> r \<le> k) (\<lambda>r. ecredits (k - \<Phi> r)))"
    using each pay by (auto simp: le_fun_def emb'_def) fastforce
  then show ?thesis using run by (rule order.trans[rotated])
qed

subsection \<open>Atoms of the LLVM cost model\<close>

lemma in_llvm_atoms[simp]:
  "in_llvm (Abstract_Cost.cost ''add'' k)" "in_llvm (Abstract_Cost.cost ''and'' k)"
  "in_llvm (Abstract_Cost.cost ''call'' k)" "in_llvm (Abstract_Cost.cost ''free'' k)"
  "in_llvm (Abstract_Cost.cost ''icmp_eq'' k)" "in_llvm (Abstract_Cost.cost ''icmp_ne'' k)"
  "in_llvm (Abstract_Cost.cost ''icmp_sle'' k)" "in_llvm (Abstract_Cost.cost ''icmp_slt'' k)"
  "in_llvm (Abstract_Cost.cost ''icmp_ule'' k)" "in_llvm (Abstract_Cost.cost ''icmp_ult'' k)"
  "in_llvm (Abstract_Cost.cost ''if'' k)" "in_llvm (Abstract_Cost.cost ''load'' k)"
  "in_llvm (Abstract_Cost.cost ''malloc'' k)" "in_llvm (Abstract_Cost.cost ''mul'' k)"
  "in_llvm (Abstract_Cost.cost ''ofs_ptr'' k)" "in_llvm (Abstract_Cost.cost ''or'' k)"
  "in_llvm (Abstract_Cost.cost ''ptrcmp_eq'' k)" "in_llvm (Abstract_Cost.cost ''ptrcmp_ne'' k)"
  "in_llvm (Abstract_Cost.cost ''sdiv'' k)" "in_llvm (Abstract_Cost.cost ''sext'' k)"
  "in_llvm (Abstract_Cost.cost ''srem'' k)" "in_llvm (Abstract_Cost.cost ''store'' k)"
  "in_llvm (Abstract_Cost.cost ''sub'' k)" "in_llvm (Abstract_Cost.cost ''trunc'' k)"
  "in_llvm (Abstract_Cost.cost ''udiv'' k)" "in_llvm (Abstract_Cost.cost ''urem'' k)"
  "in_llvm (Abstract_Cost.cost ''xor'' k)" "in_llvm (Abstract_Cost.cost ''zext'' k)"
  "in_llvm (Abstract_Cost.cost ''shl'' k)" "in_llvm (Abstract_Cost.cost ''lshr'' k)"
  "in_llvm (Abstract_Cost.cost ''ashr'' k)"
  by (simp_all add: llvm_currencies_def)

lemma atom_le_ecredits[simp]:
  "Abstract_Cost.cost ''add'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''and'' (1::enat) \<le> ecredits 1"
  "Abstract_Cost.cost ''call'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''icmp_eq'' (1::enat) \<le> ecredits 1"
  "Abstract_Cost.cost ''icmp_slt'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''icmp_sle'' (1::enat) \<le> ecredits 1"
  "Abstract_Cost.cost ''if'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''or'' (1::enat) \<le> ecredits 1"
  "Abstract_Cost.cost ''sub'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''udiv'' (1::enat) \<le> ecredits 1"
  "Abstract_Cost.cost ''load'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''store'' (1::enat) \<le> ecredits 1"
  "Abstract_Cost.cost ''ofs_ptr'' (1::enat) \<le> ecredits 1" "Abstract_Cost.cost ''mul'' (1::enat) \<le> ecredits 1"
  by (rule cost_one_le_ecredits; simp add: llvm_currencies_def)+

text \<open>Bounding a sum of costs: give the total a schematic number, split it along the sum,
  and settle the arithmetic at the end.\<close>

lemma ecredits_sum_le: "a \<le> ecredits x \<Longrightarrow> b \<le> ecredits y \<Longrightarrow> a + b \<le> ecredits (x + y)"
  by (simp only: ecredits_add[symmetric]) (rule add_mono)

lemma ecredits_trans: "a \<le> ecredits x \<Longrightarrow> x \<le> y \<Longrightarrow> a \<le> ecredits y"
  using ecredits_mono order.trans by blast

lemma zero_le_ecredits: "(0::(string,enat) acost) \<le> ecredits 0"
  by (simp add: lift_acost_zero)

lemma lift_le_ecredits: "in_llvm a \<Longrightarrow> lift_acost a \<le> ecredits (Sum_any (the_acost a))"
  by (rule lift_acost_mono[OF to_credits])

method credits_bound = (rule ecredits_trans, (rule ecredits_sum_le | rule order_refl | rule zero_le_ecredits
  | rule atom_le_ecredits)+)


lemma emb'_leI: "Q x \<Longrightarrow> t \<le> Tc x \<Longrightarrow> Some t \<le> emb' Q Tc x"
  by (simp add: emb'_def)

subsection \<open>A while loop paid from a potential\<close>

lemma while_credits:
  fixes P :: "'s \<Rightarrow> nat" and Cc :: "(char list, nat) acost"
  assumes I0: "I s\<^sub>0"
    and cond: "\<And>s. I s \<Longrightarrow> c s \<le> SPECT [g s \<mapsto> lift_acost Cc]" and Cc: "Cc \<le> credits k"
    and body: "\<And>s. I s \<Longrightarrow> g s \<Longrightarrow> f s \<le> SPECT (emb' (\<lambda>s'. I s' \<and> P s' + (k + 2) \<le> P s)
                 (\<lambda>s'. ecredits (P s - P s' - (k + 2))))"
  shows "monadic_WHILEIT (\<lambda>_. True) c f s\<^sub>0
           \<le> SPECT (emb' (\<lambda>s. I s \<and> \<not> g s \<and> P s \<le> P s\<^sub>0) (\<lambda>s. ecredits (P s\<^sub>0 - P s + (k + 2))))"
proof -
  define E where "E = (\<lambda>s. credits (P s))"
  have over: "lift_acost Cc + cost ''if'' 1 + cost ''call'' 1 \<le> ecredits (k + 2)"
  proof -
    have i: "cost ''if'' (1::enat) \<le> ecredits 1" "cost ''call'' (1::enat) \<le> ecredits 1"
      by (rule cost_one_le_ecredits, simp add: llvm_currencies_def)+
    have "lift_acost Cc + cost ''if'' 1 + cost ''call'' 1 \<le> ecredits k + ecredits 1 + ecredits 1"
      by (intro add_mono lift_acost_mono Cc i)
    then show ?thesis by (simp add: ecredits_add)
  qed
  have W: "monadic_WHILEIT (\<lambda>_. True) c f s\<^sub>0 \<le> monadic_WHILEIET I E c f s\<^sub>0"
    unfolding monadic_WHILEIET_def by (rule WHILEIT_weaken) simp
  have L: "monadic_WHILEIET I E c f s\<^sub>0
      \<le> SPECT (emb' (\<lambda>s. I s \<and> \<not> g s \<and> P s \<le> P s\<^sub>0) (\<lambda>s. ecredits (P s\<^sub>0 - P s + (k + 2))))"
    apply (rule gwp_specifies_I)
    apply (rule gwp_monadic_WHILEIET)
    subgoal for s by (rule wfR2_If_if_wfR2) (simp add: E_def in_llvm_wfR2)
    subgoal for s
      apply (rule gwp_use_spec[OF cond[of s, unfolded SPECT_single_emb']], assumption)
      subgoal premises p for x
        apply (rule gwp_SPECT_I)
        apply (cases "g s")
        subgoal
          apply (simp only: p(2) if_True)
          apply (rule gwp_consume)
          apply (rule gwp_use_spec[OF body[OF p(1)]], assumption)
          subgoal premises q for s'
          proof (rule loop_body_conditionI)
            have le: "P s' + (k + 2) \<le> P s" using q by blast
            show "lift_acost (E s') \<le> lift_acost (E s)" unfolding E_def using le by (intro ecredits_mono) simp
            have "cost ''call'' 1 + (0 + lift_acost Cc + cost ''if'' 1) + ecredits (P s - P s' - (k + 2)) + ecredits (P s')
                \<le> ecredits (k + 2) + ecredits (P s - P s' - (k + 2)) + ecredits (P s')"
              using over by (intro add_mono order_refl) (simp add: add_ac)
            also have "\<dots> = ecredits (P s)" using le by (simp add: ecredits_add)
            finally show "cost ''call'' 1 + (0 + lift_acost Cc + cost ''if'' 1) + ecredits (P s - P s' - (k + 2))
                + lift_acost (E s') \<le> lift_acost (E s)" by (simp add: E_def)
            show "I s'" using q by blast
          qed
          done
        subgoal
          apply (simp only: p(2) if_False)
          apply (rule loop_exit_conditionI)
        proof -
          assume ng: "\<not> g s" and le: "E s \<le> E s\<^sub>0"
          have Ple: "P s \<le> P s\<^sub>0" using le by (simp add: E_def credits_le_iff)
          have "lift_acost (E s\<^sub>0 - E s) + (0 + lift_acost Cc + cost ''if'' 1 + (0 + cost ''call'' 1))
              \<le> ecredits (P s\<^sub>0 - P s) + ecredits (k + 2)"
            using over unfolding E_def credits_minus by (intro add_mono order_refl) (simp add: add_ac)
          also have "\<dots> = ecredits (P s\<^sub>0 - P s + (k + 2))" by (simp add: ecredits_add)
          finally show "Some (lift_acost (E s\<^sub>0 - E s) + (0 + lift_acost Cc + cost ''if'' 1 + (0 + cost ''call'' 1)))
              \<le> emb' (\<lambda>s. I s \<and> \<not> g s \<and> P s \<le> P s\<^sub>0) (\<lambda>s. ecredits (P s\<^sub>0 - P s + (k + 2))) s"
            using p(1) ng Ple by (simp add: emb'_def)
        qed
        done
      done
    subgoal by (rule I0)
    done
  show ?thesis by (rule order_trans[OF W L])
qed

end
