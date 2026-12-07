section \<open>Summing the computed plans through recursive calls\<close>
theory Computed_Recursion imports Computed_Plan begin

fun sum_bills :: "nat option list \<Rightarrow> nat option" where
  "sum_bills []=Some 0"
| "sum_bills (x#xs)=Option.bind x (\<lambda>b. map_option ((+) b) (sum_bills xs))"

lemma sum_bills_bound:
  assumes one: "\<And>x. x\<in>set xs \<Longrightarrow> \<exists>b. f x=Some b \<and> real b\<le> p x"
  shows "\<exists>b. sum_bills (map f xs)=Some b \<and> real b\<le> sum_list(map p xs)"
using one proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  obtain a where a: "f x=Some a" "real a\<le> p x" using Cons.prems[of x] by auto
  obtain b where b: "sum_bills(map f xs)=Some b" "real b\<le> sum_list(map p xs)" using Cons by auto
  show ?case using add_mono[OF a(2) b(2)] by (simp add: a(1) b(1))
qed

text \<open>Enumerate every recursive child, including repeated pieces. Empty
  pieces contribute zero. The fuel detects an unfinished execution and is
  proved sufficient below. The leaf bill includes the preliminary passes.
  An early success or cycle report can discard the remaining work.\<close>
fun plan_cost where
  "plan_cost plan L vol 0 X d=None"
| "plan_cost plan L vol (Suc k) X incoming=
     (let d=min incoming (4* card X) in
      if X={} then Some 0 else if card X\<le>16 \<or> d<2 then Some (64* L* vol X)
      else case plan X d of (xs,bill) \<Rightarrow>
          map_option ((+) (64* L* vol X+bill)) (sum_bills (map (\<lambda>(B,e). plan_cost plan L vol k B e) xs)))"

locale priced_recursion = G: recursion V mass L
  for V :: "nat set" and mass L +
  fixes plan :: "nat set \<Rightarrow> nat \<Rightarrow> priced_children"
  assumes plan: "\<And>X d. X\<subseteq>V \<Longrightarrow> X\<noteq>{} \<Longrightarrow> 2\<le> d \<Longrightarrow> d\<le>4* card X \<Longrightarrow>
    plan_ok L G.vol X d (fst(plan X d)) (snd(plan X d))"
begin

abbreviation "potential X d \<equiv> (143/128)* reconstruction_price L (G.vol X) d + Phi L (G.vol X) d"
abbreviation "budget X d \<equiv> (800544* real L) * potential X d"

lemma potential_mono:
  assumes "1\<le> a" "a\<le> b"
  shows "budget X (real a) \<le> budget X (real b)"
proof -
  have l: "0<real L" using G.L_pos by simp
  have ph: "Phi L (G.vol X) a \<le> Phi L (G.vol X) b"
    unfolding Phi_def[of _ _ b] by (rule Phi_le[OF l]) (use assms in auto)
  show ?thesis unfolding reconstruction_price_def
    using ph l by (intro mult_left_mono add_mono diff_right_mono order_refl; simp)
qed

lemma leaf_budget:
  assumes X: "X\<subseteq>V" and d: "1\<le> d"
  shows "real (64* L* G.vol X) \<le> budget X (real d)"
proof -
  have l: "0<real L" using G.L_pos by simp
  have ph: "real(G.vol X)\<le> Phi L (G.vol X) d" by (rule Phi_ge[OF l]) (use d in auto)
  have pos: "0\<le> reconstruction_price L (G.vol X) d" unfolding reconstruction_price_def using ph by simp
  have "real(G.vol X)\<le> potential X d" using ph pos by linarith
  then have bnd: "800544* real L* real(G.vol X)\<le> budget X (real d)" by (rule mult_left_mono) simp
  have "real (64*L*G.vol X)\<le>real (800544*L*G.vol X)" by (rule of_nat_mono; intro mult_right_mono; simp)
  also have "\<dots> \<le> budget X (real d)" using bnd by simp
  finally show ?thesis .
qed

lemma node_budget:
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and d: "2\<le> d" "d\<le>4* card X" and pl: "plan X d=(xs,bill)"
  shows "real (64* L* G.vol X+bill) + (\<Sum>(B,e)\<leftarrow>xs. budget B (real e)) \<le> budget X (real d)"
    "\<And>B e. (B,e)\<in>set xs \<Longrightarrow> B\<subseteq>V \<and> 1\<le> e \<and> e\<le> d \<and> G.vol B+e<G.vol X+d"
proof -
  note ok=plan[OF X d, unfolded pl fst_conv snd_conv plan_ok_def]
  let ?m="real (G.vol X)" and ?y="\<lambda>p::nat set\<times>nat. real(G.vol(fst p))" and ?e="\<lambda>p::nat set\<times>nat. real(snd p)"
  let ?c="\<Sum>p\<leftarrow>xs. size_diameter_credit ?m d (?y p) (?e p)"
  have ge: "1\<le> G.vol X" using G.vol_pos[OF X] by simp
  have dv: "d\<le>4* card V" using d(2) card_mono[OF G.finite_U X(1)] by linarith
  have shape: "B\<subseteq>X \<and> 1\<le> e \<and> e\<le> d \<and> (8* G.vol B\<le>7* G.vol X \<or> 2* e\<le> d)" if "(B,e)\<in>set xs" for B e
    using ok that by (auto split: prod.splits)
  have child: "0\<le> ?y p \<and> ?y p\<le> ?m \<and> 1\<le> ?e p \<and> ?e p\<le> real d \<and>
       (8*(?y p)\<le>7* ?m \<or> 2*(?e p)\<le> real d)" if "p\<in>set xs" for p
  proof -
    obtain B e where p: "p=(B,e)" by (cases p)
    note s=shape[OF that[unfolded p]]
    have "G.vol B\<le> G.vol X" by (rule G.vol_mono[OF _ X(1)]) (use s in blast)
    then show ?thesis using s by (simp add: p; linarith)
  qed
  show "B\<subseteq>V \<and> 1\<le> e \<and> e\<le> d \<and> G.vol B+e<G.vol X+d" if mem: "(B,e)\<in>set xs" for B e
    using shape[OF mem] child[OF mem] X(1) ge d(1) by (auto; linarith)
  have cast: "real(sum_list(map (G.vol \<circ> fst) ys))=sum_list(map ?y ys)" for ys
    by (induction ys) auto
  have cover: "?m\<le> sum_list(map ?y xs)" using ok
    by (simp add: cast[symmetric] case_prod_unfold comp_def)
  have phi: "(\<Sum>p\<leftarrow>xs. Phi L (?y p) (?e p))\<le> Phi L ?m d" using ok by (simp add: case_prod_unfold)
  have bill: "real bill\<le>4* real L* ?m+800000* real L* ?c" using ok by (simp add: case_prod_unfold)
  have m: "?m\<le>8* ?c" by (rule construction_credit[OF cover child])
  have paid: "real (64* L* G.vol X+bill)\<le>800544* real L* ?c" using bill mult_left_mono[OF m, of "68* real L"] by (simp add: algebra_simps; linarith)
  have bs: "(?y p=0 \<or> 1\<le> ?y p) \<and> ?y p\<le> ?m \<and> 1\<le> ?e p \<and> ?e p\<le> real d" if "p\<in>set xs" for p using child[OF that] by auto
  have price: "?c \<le> (143/128)*(reconstruction_price L ?m d -
        (\<Sum>p\<leftarrow>xs. reconstruction_price L (?y p) (?e p)))"
    by (rule product_pays_reconstruction(1)[OF _ _ G.log_vol_le[OF X] _ _ bs cover phi])
       (use G.L_pos ge d G.log_d_le[OF _ dv] in auto)
  have local: "?c + ((143/128)*(\<Sum>p\<leftarrow>xs. reconstruction_price L (?y p) (?e p))+
        (\<Sum>p\<leftarrow>xs. Phi L (?y p) (?e p)))\<le> potential X d" using price phi by (simp only: algebra_simps; linarith)
  have sums: "(\<Sum>(B,e)\<leftarrow>ys. budget B (real e)) = 800544* real L*((143/128)*
      (\<Sum>p\<leftarrow>ys. reconstruction_price L (?y p) (?e p)) + (\<Sum>p\<leftarrow>ys. Phi L (?y p) (?e p)))" for ys
    by (induction ys) (simp_all add: algebra_simps case_prod_unfold)
  show "real (64* L* G.vol X+bill) + (\<Sum>(B,e)\<leftarrow>xs. budget B (real e)) \<le> budget X (real d)"
    unfolding sums
    apply (rule order_trans[OF add_right_mono[OF paid]])
    unfolding distrib_left[symmetric]
    by (rule mult_left_mono[OF local]) simp
qed

theorem complete_cost:
  assumes X: "X\<subseteq>V" and d: "1\<le> d" "d\<le>4* card V" and fuel: "G.vol X + d < k"
  shows "\<exists>b. plan_cost plan L G.vol k X d=Some b \<and> real b\<le> budget X (real d)"
using assms proof (induction k arbitrary: X d)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "X={}")
    case True then show ?thesis by (simp add: Let_def G.vol_def Phi_def reconstruction_price_def)
  next
    case ne: False
    let ?d="min d (4* card X)"
    have pos: "1\<le> ?d" using ne G.finite_sub[OF Suc.prems(1)] Suc.prems(2) by (simp add: Suc_le_eq card_gt_0_iff)
    have mono: "budget X (real ?d)\<le> budget X (real d)" by (rule potential_mono[OF pos]) simp
    show ?thesis
    proof (cases "card X\<le>16 \<or> ?d<2")
      case True then show ?thesis using order_trans[OF leaf_budget[OF Suc.prems(1) pos] mono] ne by (simp add: Let_def)
    next
      case False
      obtain xs b where pl: "plan X ?d=(xs,b)" by (cases "plan X ?d")
      have big: "2\<le> ?d" using False by arith
      note node=node_budget[OF Suc.prems(1) ne big min.cobounded2 pl]
      have per: "\<exists>a. (case p of (B,e) \<Rightarrow> plan_cost plan L G.vol k B e)=Some a \<and> real a\<le> budget (fst p) (real(snd p))" if "p\<in>set xs" for p
      proof -
        obtain B e where p: "p=(B,e)" by (cases p)
        note bounds=node(2)[OF that[unfolded p]]
        have fuel: "G.vol B+e<k" using bounds Suc.prems(4) by linarith
        have upto: "e\<le>4* card V" using bounds Suc.prems(3) by linarith
        then show ?thesis unfolding p prod.case fst_conv snd_conv by (intro Suc.IH[OF _ _ upto fuel]) (use bounds in auto)
      qed
      obtain total where total: "sum_bills(map (\<lambda>(B,e). plan_cost plan L G.vol k B e) xs)=Some total"
          "real total\<le>(\<Sum>p\<leftarrow>xs. budget (fst p) (real(snd p)))" using sum_bills_bound[where xs=xs and f="\<lambda>(B,e). plan_cost plan L G.vol k B e"
            and p="\<lambda>p. budget (fst p) (real(snd p))", OF per] by blast
      have "real(64* L* G.vol X+b+total)\<le> budget X (real d)" using node(1) total(2) mono by (simp add: case_prod_unfold; linarith)
      then show ?thesis using False ne by (simp add: Let_def pl total)
    qed
  qed
qed

corollary quadratic_budget:
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and d: "1\<le>d" "d\<le>4*card V"
  shows "\<exists>b. plan_cost plan L G.vol (Suc(G.vol X+d)) X d=Some b \<and>
      real b \<le> 3*800544*real(G.vol X)*(real L)^2"
proof -
  let ?m="real(G.vol X)"
  have l: "0<real L" "1\<le>real L" using G.L_pos by simp_all
  have m: "1\<le>?m" using G.vol_pos[OF X] by simp
  have dens: "density L ?m d \<le> 143/128" by (rule density_bounds(2)[OF l(1) m G.log_vol_le[OF X] _ G.log_d_le[OF d]]) (use d in simp)
  have ph: "Phi L ?m d \<le> (143/128)*?m"
    using mult_right_mono[OF dens, of ?m] by (simp only: Phi_def density_def mult_ac; simp)
  have rp: "reconstruction_price L ?m d \<le> (45/32)*real L*?m"
    unfolding reconstruction_price_def using mult_left_mono[OF ph, of "12*real L"] by (simp add: algebra_simps)
  have ml: "?m \<le> real L*?m" using mult_right_mono[OF l(2), of ?m] by simp
  have p: "potential X d \<le> (3*?m)*real L" using rp ph ml by (simp only: mult_ac; linarith)
  have bnd: "budget X d \<le> 3*800544*?m*(real L)^2"
    using mult_left_mono[OF p, of "800544*real L"] by (simp add: algebra_simps power2_eq_square)
  obtain b where "plan_cost plan L G.vol (Suc(G.vol X+d)) X d=Some b" "real b\<le>budget X d"
    using complete_cost[OF X(1) d, of "Suc(G.vol X+d)"] by auto
  then show ?thesis using bnd by auto
qed
end

context csr_regions
begin
context fixes j Q :: nat
  assumes s: "(2::nat)^Suc j\<le>L" "16\<le>L" "(2::nat)^Suc j=stage_cutoff L" "Q^2\<le>L"
begin

abbreviation "computed X e \<equiv> csr_regions.stage_plan mass L N st to eid cst E c (e div 32) e arrange X j Q"

theorem staged_recursive_work:
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and d: "1\<le>k" "k\<le>4*card V"
  shows "\<exists>b. plan_cost computed L G.vol (Suc(G.vol X+k)) X k=Some b \<and>
    real b \<le> 3*800544*real(G.vol X)*(real L)^2"
proof -
  interpret R: priced_recursion V "(!) mass" L computed
  proof
    fix B e assume B: "B\<subseteq>V" "B\<noteq>{}" and e: "2\<le>e" "e\<le>4*card B"
    have fit: "e\<le>4*card V" using card_mono[OF G.finite_U B(1)] e(2) by linarith
    interpret P: csr_regions V mass L N st to eid cst E c "e div 32" e arrange
      apply (rule csr_regions.intro[OF G.recursion_axioms], rule csr_regions_axioms.intro)
      by (rule region | rule e(1) | rule fit | rule csr | rule degree | rule entries | rule arrange | assumption)+
    show "plan_ok L G.vol B e (fst(computed B e)) (snd(computed B e))"
      by (rule P.computed_plan_ok[OF B s refl])
  qed
  show ?thesis by (rule R.quadratic_budget[OF X d])
qed
end
end
end
