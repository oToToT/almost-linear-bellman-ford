section \<open>Residual division at a fixed inherited width\<close>
theory Residual imports Peeling begin

text \<open>Each local divider returns ordered children and optionally a center
  for its compact child. Compact children are terminal. After eight ordinary
  divisions a branch has at most half its starting mass, so eight times the
  cutoff exponent suffices at every input size.\<close>

lemma padded_refine_concat:
  assumes local: "padded_refinement E c t P As"
    and sub: "list_all2 (padded_refinement E c t) As Bss"
  shows "padded_refinement E c t P (concat Bss)"
  using local sub
proof (induction arbitrary: Bss rule: padded_refinement.induct)
  case (leaf P) then show ?case by (cases Bss) auto
next
  case (split E c t P A B ls rs)
  obtain xs ys where bs: "Bss=xs@ys" and refs: "list_all2 (padded_refinement E c t) ls xs"
    "list_all2 (padded_refinement E c t) rs ys"
    using split.prems by (auto simp: list_all2_append1)
  show ?case unfolding bs concat_append by (rule padded_refinement.split[OF split.hyps(1) split.IH(1)[OF refs(1)] split.IH(2)[OF refs(2)]])
qed

datatype 'v residual = Residual_Leaf "'v set" "'v option" | Residual_Split "'v set" "'v residual list"

fun frontier where
  "frontier (Residual_Leaf A s)=[(A,s)]"
| "frontier (Residual_Split A cs)=concat (map frontier cs)"

fun expanded_work where
  "expanded_work vol (Residual_Leaf A s)=0"
| "expanded_work vol (Residual_Split A cs)=vol A + sum_list (map (expanded_work vol) cs)"

definition frontier_mass where
  "frontier_mass vol tr = sum_list (map (vol o fst) (frontier tr))"

lemma mass_split[simp]:
  "frontier_mass vol (Residual_Split A cs) = sum_list (map (frontier_mass vol) cs)"
  unfolding frontier_mass_def by (induction cs) auto

fun divide_to_cutoff where
  "divide_to_cutoff X vol tau split_piece 0 A s = Residual_Leaf A s"
| "divide_to_cutoff X vol tau split_piece (Suc k) A s =
    (if s\<noteq>None \<or> 2^tau*vol A\<le>vol X then Residual_Leaf A s
     else Residual_Split A (map (\<lambda>(B,q). divide_to_cutoff X vol tau split_piece k B q) (split_piece A)))"

locale residual_division =
  fixes X :: "'v set" and vol :: "'v set \<Rightarrow> nat" and tau t :: nat
    and E :: "('v \<times> 'v) set" and c :: "'v \<Rightarrow> 'v \<Rightarrow> int"
    and compact :: "'v \<Rightarrow> 'v set \<Rightarrow> bool"
    and divide :: "'v set \<Rightarrow> ('v set \<times> 'v option) list"
  assumes parts: "\<And>A. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> padded_refinement E c t A (map fst (divide A))"
    and sub: "\<And>A B s. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> (B,s)\<in>set (divide A) \<Longrightarrow> B\<subseteq>A"
    and shrink: "\<And>A B. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> (B,None)\<in>set (divide A) \<Longrightarrow> 8*vol B\<le>7*vol A"
    and center: "\<And>A B s. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> (B,Some s)\<in>set (divide A) \<Longrightarrow> s\<in>B \<and> compact s B"
    and covers_mass: "\<And>A. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow> vol A\<le>sum_list (map (vol o fst) (divide A))"
begin

definition divide_residual where "divide_residual = divide_to_cutoff X vol tau divide"

lemma divide_residual_eqs[simp]:
  "divide_residual 0 A s = Residual_Leaf A s"
  "divide_residual (Suc k) A s =
    (if s\<noteq>None \<or> 2^tau*vol A\<le>vol X then Residual_Leaf A s
     else Residual_Split A (map (\<lambda>(B,q). divide_residual k B q) (divide A)))"
  by (simp_all only: divide_residual_def divide_to_cutoff.simps)

lemma divide_padded:
  assumes "A\<subseteq>X"
  shows "padded_refinement E c t A (map fst (frontier (divide_residual k A s)))"
  using assms
proof (induction k arbitrary: A s)
  case 0 show ?case by (simp add: padded_refinement.leaf)
next
  case (Suc k)
  show ?case
  proof (cases "s\<noteq>None \<or> 2^tau*vol A\<le>vol X")
    case True then show ?thesis by (simp add: padded_refinement.leaf)
  next
    case False
    have big: "vol X<2^tau*vol A" using False by simp
    let ?leaves = "\<lambda>(B,q). map fst (frontier (divide_residual k B q))"
    have pair: "list_all2 (padded_refinement E c t) (map fst (divide A)) (map ?leaves (divide A))"
      unfolding list_all2_map1 list_all2_map2 list_all2_same
      using Suc.IH sub[OF Suc.prems big] Suc.prems by (auto simp: list_all_iff split: prod.splits; meson subset_trans)
    have "padded_refinement E c t A (concat (map ?leaves (divide A)))"
      by (rule padded_refine_concat[OF parts[OF Suc.prems big] pair])
    then show ?thesis using False by (simp add: map_concat comp_def case_prod_unfold)
  qed
qed

lemma depth_cutoff:
  fixes m M :: nat
  assumes small: "8^(8*tau)*m \<le> 7^(8*tau)*M"
  shows "2^tau*m \<le> M"
proof -
  have eight: "(2::nat)*7^8 \<le> 8^8" by simp
  have "(7::nat)^(8*tau)*2^tau = (2*7^8)^tau" by (simp only: power_mult power_mult_distrib; rule mult.commute)
  also have "\<dots> \<le> (8^8::nat)^tau" by (intro power_mono eight) simp
  also have "\<dots> = (8::nat)^(8*tau)" by (simp only: power_mult)
  finally have "7^(8*tau)*2^tau \<le> (8::nat)^(8*tau)" .
  from mult_le_mono1[OF this, of m] small have "7^(8*tau)*(2^tau*m) \<le> 7^(8*tau)*M" by (simp only: mult.assoc; linarith)
  then show ?thesis by simp
qed

lemma residual_leaves:
  assumes A: "A\<subseteq>X" and levels: "k+j=8*tau"
    and budget: "s=None \<Longrightarrow> 8^j*vol A \<le> 7^j*vol X"
    and ctr: "\<And>u. s=Some u \<Longrightarrow> u\<in>A \<and> compact u A"
  shows "\<forall>(B,q)\<in>set (frontier (divide_residual k A s)).
    B\<subseteq>A \<and> (vol X<2^tau*vol B \<longrightarrow> (\<exists>u. q=Some u \<and> u\<in>B \<and> compact u B))"
  using A levels budget ctr
proof (induction k arbitrary: j A s)
  case 0
  have small: "2^tau*vol A \<le> vol X" if "s=None"
    by (rule depth_cutoff) (use "0.prems"(2,3) that in simp)
  show ?case using small "0.prems"(4) by (cases s) auto
next
  case (Suc k)
  show ?case
  proof (cases "s\<noteq>None \<or> 2^tau*vol A\<le>vol X")
    case True then show ?thesis using Suc.prems(4) by (cases s) auto
  next
    case False
    have big: "vol X<2^tau*vol A" and plain: "s=None" using False by auto
    have levels': "k+Suc j=8*tau" using Suc.prems(2) by simp
    have outer: "8^j*vol A \<le> 7^j*vol X" by (rule Suc.prems(3)[OF plain])
    have each: "D\<subseteq>A \<and> (vol X<2^tau*vol D \<longrightarrow> (\<exists>u. z=Some u \<and> u\<in>D \<and> compact u D))"
      if b: "(B,q)\<in>set (divide A)" and mem: "(D,z)\<in>set (frontier (divide_residual k B q))" for B q D z
    proof -
      have ba: "B\<subseteq>A" by (rule sub[OF Suc.prems(1) big b])
      have child: "8^(Suc j)*vol B \<le> 7^(Suc j)*vol X" if none: "q=None"
      proof -
        have bw: "8*vol B \<le> 7*vol A" by (rule shrink[OF Suc.prems(1) big]) (use b none in simp)
        have "(8^j)*(8*vol B) \<le> (8^j)*(7*vol A)" by (rule mult_le_mono2[OF bw])
        also have "\<dots> = 7*(8^j*vol A)" by (simp add: algebra_simps)
        also have "\<dots> \<le> 7*(7^j*vol X)" by (rule mult_le_mono2[OF outer])
        finally show ?thesis by (simp add: algebra_simps)
      qed
      have bx: "B\<subseteq>X" using ba Suc.prems by blast
      have center': "u\<in>B \<and> compact u B" if "q=Some u" for u by (rule center[OF Suc.prems(1) big]) (use b that in simp)
      show ?thesis using bspec[OF Suc.IH[where s=q, OF bx levels' child center'] mem] ba by auto
    qed
    show ?thesis using False each by (fastforce split: prod.splits)
  qed
qed

definition residual_result where
  "residual_result R = (let leaves=frontier (divide_residual (8*tau) R None) in
    case List.find (\<lambda>p. vol X<2^tau*vol (fst p)) leaves of
       None \<Rightarrow> Inr leaves
     | Some (B,q) \<Rightarrow> Inl (B,the q))"

theorem residual_result_correct:
  assumes R: "R\<subseteq>X" "vol R \<le> vol X"
  shows "case residual_result R of Inl (B,u) \<Rightarrow> B\<subseteq>R \<and> vol X<2^tau*vol B \<and> u\<in>B \<and> compact u B
    | Inr leaves \<Rightarrow> padded_refinement E c t R (map fst leaves) \<and>
        (\<forall>(B,q)\<in>set leaves. B\<subseteq>R \<and> 2^tau*vol B \<le> vol X)"
proof -
  let ?ls = "frontier (divide_residual (8*tau) R None)"
  have inv: "\<forall>(B,q)\<in>set ?ls. B\<subseteq>R \<and> (vol X<2^tau*vol B \<longrightarrow> (\<exists>u. q=Some u \<and> u\<in>B \<and> compact u B))"
    by (rule residual_leaves[where j=0, OF R(1)]) (use R(2) in auto)
  let ?test = "\<lambda>p. vol X<2^tau*vol (fst p)"
  show ?thesis
  proof (cases "List.find ?test ?ls")
    case None
    have small: "\<And>p. p\<in>set ?ls \<Longrightarrow> 2^tau*vol (fst p)\<le>vol X" using None by (auto simp: find_None_iff)
    show ?thesis using inv small divide_padded[OF R(1), of "8*tau" None]
      by (auto simp: residual_result_def None Let_def split: prod.splits)
  next
    case (Some p)
    obtain B q where p: "p=(B,q)" by (cases p)
    obtain i where ix: "i<length ?ls" "p=?ls!i" "?test (?ls!i)" using Some unfolding find_Some_iff by blast
    have mem: "(B,q)\<in>set ?ls" using nth_mem[OF ix(1)] ix(2) p by simp
    have big: "vol X<2^tau*vol B" using ix(3) by (simp only: ix(2)[symmetric] p fst_conv)
    then obtain u where u: "q=Some u" "u\<in>B" "compact u B" "B\<subseteq>R" using bspec[OF inv mem] by auto
    show ?thesis by (simp add: residual_result_def Let_def Some p u big)
  qed
qed

lemma residual_work:
  assumes A: "A\<subseteq>X"
  shows "vol A \<le> frontier_mass vol (divide_residual k A s) \<and>
    expanded_work vol (divide_residual k A s) \<le> k*frontier_mass vol (divide_residual k A s)"
  using A
proof (induction k arbitrary: A s)
  case 0 show ?case by (simp add: frontier_mass_def)
next
  case (Suc k)
  show ?case
  proof (cases "s\<noteq>None \<or> 2^tau*vol A\<le>vol X")
    case True then show ?thesis by (simp add: frontier_mass_def)
  next
    case False
    have big: "vol X<2^tau*vol A" using False by simp
    let ?kids = "divide A"
    let ?tree = "\<lambda>p. divide_residual k (fst p) (snd p)"
    let ?m = "\<lambda>p. frontier_mass vol (?tree p)"
    let ?w = "\<lambda>p. expanded_work vol (?tree p)"
    have bx: "fst p\<subseteq>X" if p: "p\<in>set ?kids" for p
    proof -
      have "fst p\<subseteq>A" by (rule sub[OF Suc.prems big, of "fst p" "snd p"]) (use p in simp)
      then show ?thesis using Suc.prems by blast
    qed
    have m: "sum_list (map (vol o fst) ?kids) \<le> sum_list (map ?m ?kids)"
      by (rule sum_list_mono) (use Suc.IH[OF bx] in auto)
    have w: "sum_list (map ?w ?kids) \<le> sum_list (map (\<lambda>p. k*?m p) ?kids)"
      by (rule sum_list_mono) (use Suc.IH[OF bx] in auto)
    have root: "vol A \<le> sum_list (map ?m ?kids)" using covers_mass[OF Suc.prems big] m by simp
    have tot: "vol A+sum_list (map ?w ?kids) \<le> sum_list (map ?m ?kids)+k*sum_list (map ?m ?kids)"
      using add_mono[OF root w] by (simp only: sum_list_const_mult)
    show ?thesis using root tot False by (simp add: comp_def case_prod_unfold)
  qed
qed

text \<open>Any local upper budget for the sum of child charges passes to
  the whole frontier. A charge consisting of potential plus a multiple
  of mass therefore pays for all duplication in the residual cover.\<close>

lemma frontier_charge:
  fixes charge :: "('v set \<times> 'v option) \<Rightarrow> real"
  assumes local: "\<And>A. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow>
    sum_list (map charge (divide A)) \<le> charge (A,None)" and A: "A\<subseteq>X"
  shows "sum_list (map charge (frontier (divide_residual k A s))) \<le> charge (A,s)"
  using A
proof (induction k arbitrary: A s)
  case 0 show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "s\<noteq>None \<or> 2^tau*vol A\<le>vol X")
    case True then show ?thesis by simp
  next
    case False
    have big: "vol X<2^tau*vol A" and none: "s=None" using False by auto
    let ?f = "\<lambda>p. sum_list (map charge (frontier (divide_residual k (fst p) (snd p))))"
    have each: "?f p \<le> charge p" if "p\<in>set (divide A)" for p
      using Suc.IH sub[OF Suc.prems big] Suc.prems that by (cases p) (auto; meson subset_trans)
    have "sum_list (map ?f (divide A)) \<le> sum_list (map charge (divide A))" by (rule sum_list_mono[OF each])
    also have "\<dots> \<le> charge (A,s)" unfolding none by (rule local[OF Suc.prems big])
    finally have budget: "sum_list (map ?f (divide A)) \<le> charge (A,s)" .
    have flat: "sum_list (concat zs) = sum_list (map sum_list zs)" for zs :: "real list list" by (induction zs) auto
    show ?thesis using budget False by (simp add: map_concat flat comp_def case_prod_unfold)
  qed
qed

theorem residual_incidence:
  fixes price :: "('v set \<times> 'v option) \<Rightarrow> real" and K H :: real
  assumes K: "0<K" and R: "R\<subseteq>X"
    and paid: "\<And>A. A\<subseteq>X \<Longrightarrow> vol X<2^tau*vol A \<Longrightarrow>
      sum_list (map (\<lambda>p. price p + K*real (vol (fst p))) (divide A)) \<le> price (A,None)+K*real (vol A)"
    and nonnegative: "\<And>p. 0\<le>price p" and root: "price (R,None) \<le> H*K*real (vol R)"
  defines "tr \<equiv> divide_residual (8*tau) R None"
  shows "real (frontier_mass vol tr) \<le> (1+H)*real (vol R)"
    "real (expanded_work vol tr) \<le> real (8*tau)*((1+H)*real (vol R))"
proof -
  have charge: "sum_list (map (\<lambda>p. price p+K*real (vol (fst p))) (frontier tr)) \<le> price (R,None)+K*real (vol R)"
    using frontier_charge[where charge="\<lambda>p. price p+K*real (vol (fst p))" and k="8*tau" and s=None and A=R, OF _ R] paid unfolding tr_def by simp
  have decomp: "sum_list (map (\<lambda>p. price p+K*real (vol (fst p))) ps)
    = sum_list (map price ps)+K*real (sum_list (map (vol o fst) ps))" for ps
    by (induction ps) (simp_all add: algebra_simps)
  have nonneg: "0\<le>sum_list (map price (frontier tr))" by (intro sum_list_nonneg) (use nonnegative in auto)
  have "K*real (frontier_mass vol tr) \<le> K*((1+H)*real (vol R))"
    using charge[unfolded decomp] root nonneg unfolding frontier_mass_def by (simp add: algebra_simps; linarith)
  then show incidence: "real (frontier_mass vol tr) \<le> (1+H)*real (vol R)" using K by simp
  have "real (expanded_work vol tr) \<le> real ((8*tau)*frontier_mass vol tr)"
    unfolding tr_def using residual_work[OF R, of "8*tau" None, THEN conjunct2] by (simp only: of_nat_le_iff)
  also have "\<dots> = real (8*tau)*real (frontier_mass vol tr)" by simp
  also have "\<dots> \<le> real (8*tau)*((1+H)*real (vol R))" by (intro mult_left_mono incidence) simp
  finally show "real (expanded_work vol tr) \<le> real (8*tau)*((1+H)*real (vol R))" .
qed

end

end
