section \<open>The reconstruction bill for all computed peeling stages\<close>
theory Reconstruction_Work imports Stage_Accounting begin

lemma padded_covers_mass:
  fixes mass :: "'v\<Rightarrow>nat"
  assumes ref: "padded_refinement E c w P cs" and f: "finite P"
  shows "sum mass P\<le>sum_list (map (sum mass) cs)"
  using ref f
proof (induction rule: padded_refinement.induct)
  case (split E c w P A B ls rs)
  have eq: "A\<union>B=P" using split.hyps(1) by (simp add: padded_split_def)
  have ab: "finite A" "finite B" using split.prems eq by auto
  have le: "sum mass P\<le>sum mass A+sum mass B" using sum_Un_nat[OF ab, of mass] by (simp only: eq; arith)
  show ?case using split.IH(1)[OF ab(1)] split.IH(2)[OF ab(2)] le by simp
qed simp

lemma peel_order_mass:
  "sum_list(map f (peel_order out R ps)) = (f R::nat) + sum_list(map (\<lambda>(p,A,B). f B) ps)"
  by (induction ps) (auto simp: add_ac split: prod.splits)

context staged_peeling
begin

abbreviation "peeled j \<equiv> snd(pass (Suc j) (active_set j))"
abbreviation "pad_mass j \<equiv> sum_list(map (\<lambda>(p,A,B). sum mass B) (peeled j))"
abbreviation "active_mass j \<equiv> sum mass (active_set j)"
abbreviation "pad_price d j \<equiv> sum_list(map (\<lambda>(p,A,B). size_diameter_credit (sum mass X) d (sum mass B) d) (peeled j))"

fun reconstruction_units where
  "reconstruction_units j 0=0"
| "reconstruction_units j (Suc h)=deficit j*(active_mass j + active_mass (Suc j)+pad_mass j)+reconstruction_units (Suc j) h"

fun peeled_price where
  "peeled_price d j 0=0"
| "peeled_price d j (Suc h)=pad_price d j + peeled_price d (Suc j) h"

lemma stage_mass_covered:
  assumes s: "deficit(Suc j)\<le>L"
  shows "active_mass j\<le>active_mass (Suc j)+pad_mass j"
proof -
  have run: "pass (Suc j) (active_set j)=(active_set (Suc j),peeled j)" by simp
  have fin: "finite(active_set j)" using active_bounds[of j] s finite by (auto intro: finite_subset)
  show ?thesis using padded_covers_mass[OF computed_stage(1)[OF s run] fin, where mass=mass]
    by (simp only: peel_order_mass)
qed

lemma stage_price_paid:
  assumes s: "deficit(Suc j)\<le>L" and d: "1\<le>d"
  shows "real(deficit j*pad_mass j)\<le>pad_price d j"
proof -
  have run: "pass (Suc j) (active_set j)=(active_set (Suc j),peeled j)" by simp
  have add: "real(deficit j*sum_list(map (\<lambda>(p,A,B). sum mass B) ps))=
    sum_list(map (\<lambda>(p,A,B). real(deficit j*sum mass B)) ps)" for ps :: "('k\<times>'v set\<times>'v set) list"
    by (induction ps) (auto simp: distrib_left split: prod.splits)
  show ?thesis unfolding add by (rule sum_list_mono)
    (use computed_pad_credit[OF s run _ d order_refl] in \<open>auto split: prod.splits\<close>)
qed

text \<open>Charge the parent's and the children's full incidence at every
  stage. An active vertex may survive many stages. The term carried to
  the next stage doubles, so its earlier visits cost a geometric sum.\<close>

theorem all_stages_paid:
  assumes limit: "deficit(j+h)\<le>L" and d: "1\<le>d"
  shows "real(reconstruction_units j h + 2*deficit j*active_mass j) \<le>
    4*peeled_price d j h + real(2*deficit(j+h)*active_mass(j+h))"
  using limit
proof (induction h arbitrary: j)
  case 0 then show ?case by simp
next
  case (Suc h)
  have s: "deficit(Suc j)\<le>L" using Suc.prems power_increasing[of "Suc(Suc j)" "Suc(j+Suc h)" "2::nat"] by arith
  let ?q="deficit j" and ?m="active_mass j" and ?r="active_mass(Suc j)" and ?b="pad_mass j"
  have mass: "3*?m+?r+?b\<le>4*?r+4*?b" using stage_mass_covered[OF s] by arith
  have local: "?q*(?m+?r+?b)+2*?q*?m\<le>2*deficit(Suc j)*?r+4*(?q*?b)"
    using mult_le_mono2[OF mass, of ?q] by (simp only: power_Suc; simp only: algebra_simps; linarith)
  have ih: "real(reconstruction_units (Suc j) h+2*deficit(Suc j)*?r) \<le>
    4*peeled_price d (Suc j) h + real(2*deficit(j+Suc h)*active_mass(j+Suc h))"
    using Suc.IH[of "Suc j"] Suc.prems by simp
  have bill: "real(reconstruction_units j (Suc h)+2*?q*?m) \<le>
    real(reconstruction_units (Suc j) h+2*deficit(Suc j)*?r)+4*real(?q*?b)"
    using of_nat_mono[OF add_le_mono1[OF local, of "reconstruction_units (Suc j) h"], where 'a=real]
    by (simp only: reconstruction_units.simps of_nat_add of_nat_mult of_nat_numeral; linarith)
  have four: "4*real(?q*?b)\<le>4*pad_price d j" by (rule mult_left_mono[OF stage_price_paid[OF s d]]) simp
  have step: "real(reconstruction_units j (Suc h)+2*?q*?m)\<le>
     (4*peeled_price d (Suc j) h+real(2*deficit(j+Suc h)*active_mass(j+Suc h)))+4*pad_price d j"
    by (rule order_trans[OF bill add_mono[OF ih four]])
  show ?case by (simp only: peeled_price.simps distrib_left; use step in \<open>simp only: add_ac\<close>)
qed

theorem finished_reconstruction:
  fixes children :: "'v set list"
  assumes limit: "deficit(j+h)\<le>L" and d: "1\<le>d" and cover: "active_mass(j+h)\<le>sum_list(map (sum mass) children)"
    and small: "\<And>B. B\<in>set children \<Longrightarrow> 2^(deficit(j+h))*sum mass B\<le>sum mass X"
  defines "residual_price \<equiv> sum_list(map (\<lambda>B. size_diameter_credit (sum mass X) d (sum mass B) d) children)"
  shows "real (reconstruction_units j h) \<le> 4*peeled_price d j h + 2*residual_price"
    "real (deficit(j+h)*active_mass(j+h))\<le>residual_price"
    "real (deficit(j+h)*sum_list(map (sum mass) children))\<le>residual_price"
proof -
  let ?q="deficit(j+h)"
  have per: "real(?q*sum mass B)\<le>size_diameter_credit (sum mass X) d (sum mass B) d" if mem: "B\<in>set children" for B
  proof -
    have y: "real(sum mass B)=0 \<or> 1\<le>real(sum mass B)" by (cases "sum mass B") simp_all
    have fit: "(2::real)^?q*real(sum mass B)\<le>real(sum mass X)"
      using of_nat_mono[OF small[OF mem], where 'a=real] by (simp only: of_nat_mult of_nat_power of_nat_numeral)
    show ?thesis using stage_credit[OF y fit d order_refl] by (simp only: of_nat_mult)
  qed
  have sum: "real(?q*sum_list(map (sum mass) cs))=sum_list(map (\<lambda>B. real(?q*sum mass B)) cs)" for cs
    by (induction cs) (simp_all add: distrib_left)
  have "real(?q*active_mass(j+h))\<le>real(?q*sum_list(map (sum mass) children))"
    using mult_le_mono2[OF cover, of ?q] by (simp only: of_nat_le_iff)
  also have child: "\<dots>\<le>residual_price" unfolding sum residual_price_def by (rule sum_list_mono[OF per])
  finally show res: "real(?q*active_mass(j+h))\<le>residual_price" .
  show "real(?q*sum_list(map (sum mass) children))\<le>residual_price" by (rule child)
  have twice: "real(2*?q*active_mass(j+h))=2*real(?q*active_mass(j+h))" by (simp only: mult.assoc of_nat_mult of_nat_numeral)
  show "real(reconstruction_units j h)\<le>4*peeled_price d j h+2*residual_price" using all_stages_paid[OF limit d] res
    by (simp only: of_nat_add twice; linarith)
qed

text \<open>One unit here represents one round of work on one incidence.
  The residual round cap uses the entire inherited shell count, while
  the earlier stages use their own widths.\<close>

theorem reconstruction_round_volume:
  fixes children :: "'v set list" and d :: real
  assumes large: "16\<le>L" and limit: "deficit(j+h)\<le>L" and d: "1\<le>d"
    and cutoff: "deficit(j+h)=stage_cutoff L"
    and cover: "active_mass(j+h)\<le>sum_list(map (sum mass) children)"
    and small: "\<And>B. B\<in>set children \<Longrightarrow> 2^(deficit(j+h))*sum mass B\<le>sum mass X"
  defines "S\<equiv>max (384*L) (25*L*bits(L-1))"
    and "C\<equiv>sum_list(map (\<lambda>B. size_diameter_credit (sum mass X) d (sum mass B) d) children)"
  shows "real(6400*L*reconstruction_units j h + 64*S*(active_mass(j+h)+sum_list(map (sum mass) children))) \<le>
    real L*(25600*peeled_price d j h + 61952*C)"
proof -
  let ?q="deficit(j+h)" and ?b="sum_list(map (sum mass) children)" and ?r="active_mass(j+h)"
  have mono: "bits(L-1)\<le>bits L"
  proof (rule ccontr)
    assume "\<not>bits(L-1)\<le>bits L"
    then have step: "bits L\<le>bits(L-1)-1" by arith
    have "(2::nat)^bits L\<le>2^(bits(L-1)-1)" by (intro power_increasing step) simp
    also have "\<dots>\<le>L-1" by (rule two_power_bits_le) (use large in arith)
    finally show False using less_two_power_bits[of L] by arith
  qed
  have bits: "bits(L-1)\<le>8*?q" using mono cutoff_bounds(3)[OF large] cutoff by simp
  have rate: "S\<le>384*L*?q"
  proof -
    have x: "384*L\<le>384*L*?q" using mult_le_mono2[of 1 ?q "384*L"] by simp
    have y: "25*L*bits(L-1)\<le>25*L*(8*?q)" by (rule mult_le_mono2[OF bits])
    have z: "25*L*(8*?q)\<le>384*L*?q" by (simp add: algebra_simps)
    show ?thesis unfolding S_def by (rule max.boundedI[OF x order_trans[OF y z]])
  qed
  have both: "64*S*(?r+?b)\<le>24576*L*((?q*?r)+(?q*?b))"
    using mult_le_mono1[OF mult_le_mono2[OF rate, of 64], of "?r+?b"] by (simp add: algebra_simps)
  note paid=finished_reconstruction[OF limit d cover small, folded C_def]
  have sum: "real(?q*?r)+real(?q*?b)\<le>2*C" using paid(2,3) by linarith
  have prior: "real(6400*L*reconstruction_units j h) \<le> (6400*real L)*(4*peeled_price d j h+2*C)"
    using mult_left_mono[OF paid(1), of "real(6400*L)"] by (simp only: of_nat_mult of_nat_numeral; simp)
  have res: "real(64*S*(?r+?b))\<le>(24576*real L)*(2*C)"
  proof -
    have "real(64*S*(?r+?b))\<le>real(24576*L)*real((?q*?r)+(?q*?b))"
      using of_nat_mono[OF both, where 'a=real] by (simp only: of_nat_mult)
    also have "\<dots>\<le>(24576*real L)*(2*C)" using mult_left_mono[OF sum, of "real(24576*L)"]
      by (simp only: of_nat_add of_nat_mult of_nat_numeral; simp)
    finally show ?thesis .
  qed
  show ?thesis using add_mono[OF prior res] by (simp only: of_nat_add; simp add: algebra_simps)
qed

end

end
