section \<open>The product potential of a computed peeling cascade\<close>
theory Stage_Conservation imports Reconstruction_Work begin

text \<open>The entropy test alone pays for a pad, including a core
  with a quarter of the parent mass in the first peeling stage.\<close>

lemma thin_pad_potential:
  fixes M a b L :: nat and d :: real
  assumes L: "1\<le>L" and d: "1\<le>d" and M: "log 2 (real M)\<le>real L"
    and mass: "a\<le>b" "b\<le>M"
    and thin: "(b-a)*(24*L)\<le>a*(bits(M div a)-1)"
  shows "Phi L b d\<le>real a*density L M d"
proof (cases "a=0")
  case True then have "b=0" using L thin by simp
  then show ?thesis using True by (simp add: Phi_def)
next
  case False
  have a: "1\<le>a" using False by simp
  have quot: "0<M div a" using mass a by (simp add: div_greater_zero_iff)
  have "real(bits(M div a)-1)\<le>log 2 (real(M div a))" by (rule bits_minus_one_le_log[OF quot])
  also have "\<dots>\<le>log 2 (real M/real a)" using quot a real_of_nat_div4[of M a] by (subst log_le_cancel_iff) auto
  finally have log: "real(bits(M div a)-1)\<le>log 2 (real M/real a)" .
  have g: "(real b-real a)*(24*real L)\<le>real a*real(bits(M div a)-1)"
    using of_nat_mono[OF thin, where 'a=real] by (simp only: of_nat_mult of_nat_numeral of_nat_diff[OF mass(1)])
  have growth: "real b-real a\<le>real a*log 2 (real M/real a)/(24*real L)"
    using order_trans[OF g mult_left_mono[OF log, of "real a"]] L by (simp add: le_divide_eq)
  have pad: "real b*(1+log 2 (real b)/(12*real L))\<le>real a*(1+log 2 (real M)/(12*real L))"
    by (rule light_pad_arith(1)[OF _ _ _ M _ growth]) (use L a mass in simp_all)
  have nonneg: "0\<le>1+log 2 d/(96*real L)" using d L by simp
  show ?thesis using mult_right_mono[OF pad nonneg] by (simp only: Phi_def density_def mult.assoc)
qed

text \<open>A construction bill linear in parent mass is affordable even
  for heavy splits where the middle child keeps nearly all the mass.\<close>

lemma child_pays_mass:
  fixes M d y e :: real
  assumes child: "0\<le>y" "y\<le>M" "1\<le>e" "e\<le>d" and progress: "8*y\<le>7*M \<or> 2*e\<le>d"
  shows "y/8\<le>size_diameter_credit M d y e"
proof (cases "y=0")
  case True then show ?thesis by (simp add: size_diameter_credit_def)
next
  case False
  have y: "0<y" and m: "0<M" and e: "0<e" using child False by linarith+
  have lm: "log 2 y\<le>log 2 M" and ld: "log 2 e\<le>log 2 d" using child y by simp_all
  have one: "1/8\<le>(log 2 M-log 2 y)+(log 2 d-log 2 e)/8"
  proof (cases "8*y\<le>7*M")
    case True
    have ratio: "(8/7::real)\<le>M/y" using True y by (simp add: le_divide_eq; linarith)
    have lo: "(2::real)\<le>(8/7)^8" by (simp add: power_divide le_divide_eq)
    have log: "log 2 (2::real)\<le>log 2 ((8/7::real)^8)" using lo by (subst log_le_cancel_iff) simp_all
    have delta: "log 2 (8/7::real)\<le>log 2 (M/y)" using ratio m y by (subst log_le_cancel_iff) auto
    have power: "log 2 ((8/7::real)^8)=8*log 2 (8/7)" by (subst log_nat_power) simp_all
    have base: "log 2 (2::real)=1" by simp
    have div: "log 2 (M/y)=log 2 M-log 2 y" by (rule log_divide) (use m y in simp_all)
    have gain: "1/8\<le>log 2 (8/7::real)" using log[unfolded power base] by (simp add: divide_le_eq mult.commute)
    have diam: "0\<le>(log 2 d-log 2 e)/8" using ld by simp
    show ?thesis using order_trans[OF gain delta[unfolded div]] diam by linarith
  next
    case False
    then have double: "2*e\<le>d" using progress by blast
    have "log 2 (2*e)\<le>log 2 d" using double e by (subst log_le_cancel_iff) auto
    then have l: "1\<le>log 2 d-log 2 e" using e by (simp add: log_mult; linarith)
    have part: "1/8\<le>(log 2 d-log 2 e)/8" using l by simp
    show ?thesis using part lm by linarith
  qed
  show ?thesis using mult_left_mono[OF one child(1)] by (simp add: size_diameter_credit_def)
qed

theorem construction_credit:
  fixes M d :: real and y e :: "'a\<Rightarrow>real"
  assumes cover: "M\<le>sum_list(map y cs)"
    and child: "\<And>c. c\<in>set cs \<Longrightarrow> 0\<le>y c \<and> y c\<le>M \<and> 1\<le>e c \<and> e c\<le>d \<and> (8*y c\<le>7*M \<or> 2*e c\<le>d)"
  shows "M\<le>8*(\<Sum>c\<leftarrow>cs. size_diameter_credit M d (y c) (e c))"
proof -
  have each: "y c\<le>8*size_diameter_credit M d (y c) (e c)" if "c\<in>set cs" for c
    using child_pays_mass[where y="y c" and M=M and d=d and e="e c"] child[OF that] by (elim conjE; linarith)
  show ?thesis using order_trans[OF cover sum_list_mono[OF each]] by (simp only: sum_list_const_mult)
qed

context staged_peeling
begin

fun stage_pads where
  "stage_pads j 0=[]"
| "stage_pads j (Suc h)=map (snd o snd) (peeled j) @ stage_pads (Suc j) h"

lemma stage_potential_balance:
  assumes lim: "deficit(Suc j)\<le>L" and d: "(1::real)\<le>d" and size: "log 2 (real(sum mass X))\<le>real L"
  defines "rho\<equiv>density L (sum mass X) d"
  shows "(\<Sum>B\<leftarrow>map (snd o snd) (peeled j). Phi L (sum mass B) d) + real(active_mass(Suc j))*rho
      \<le> real(active_mass j)*rho"
proof -
  let ?U="active_set j" and ?R="active_set(Suc j)" and ?ps="peeled j"
  have prev: "deficit j\<le>L" using lim by simp
  have U: "?U\<subseteq>X" using active_bounds[OF prev] by simp
  interpret P: peel_stage X mass "balls (Suc j)" L "deficit(Suc j)" by (rule stage_context[OF lim])
  have run: "pass (Suc j) ?U=(?R,?ps)" by simp
  note parts=P.peel_properties[OF U run]
  let ?cores="map (fst o snd) ?ps @ [?R]"
  have union: "\<Union>(set ?cores)=?U" using parts by auto
  have inside: "\<Union>(set ?cores)\<subseteq>X" by (simp only: union; rule U)
  have cores: "sum_list(map (sum mass) ?cores)=sum mass ?U"
    using core_mass_total[OF finite inside P.peel_disjoint[OF U run], where mass=mass] by (simp only: union)
  have bill: "Phi L (sum mass B) d\<le>real(sum mass A)*rho" if mem: "(p,A,B)\<in>set ?ps" for p A B
  proof -
    have ab: "A\<subseteq>B" "B\<subseteq>X" using parts mem U by force+
    have m: "sum mass A\<le>sum mass B" "sum mass B\<le>sum mass X" by (rule sum_mono2[OF finite_subset[OF ab(2) finite] ab(1)], simp, rule sum_mono2[OF finite ab(2)], simp)
    have l: "1\<le>L" using order_trans[OF _ lim, of 1] by simp
    show ?thesis unfolding rho_def by (rule thin_pad_potential[OF l d size m computed_stage(2)[OF lim run mem]])
  qed
  have comp: "sum_list(map (\<lambda>p. Phi L (sum mass(snd(snd p))) d) ?ps)\<le>
    sum_list(map (\<lambda>p. real(sum mass(fst(snd p)))*rho) ?ps)"
    by (rule sum_list_mono) (use bill in \<open>auto split: prod.splits\<close>)
  have price: "sum_list(map (\<lambda>p. real(sum mass(fst(snd p)))*rho) ps)=
       real(sum_list(map (sum mass o fst o snd) ps))*rho" for ps :: "('k\<times>'v set\<times>'v set) list"
    by (induction ps) (simp_all add: distrib_right)
  have eq: "real(sum_list(map (sum mass o fst o snd) ?ps))+real(active_mass(Suc j))=real(active_mass j)"
    using arg_cong[OF cores, where f=real] by (simp add: comp_def)
  have tot: "real(sum_list(map (sum mass o fst o snd) ?ps))*rho + real(active_mass(Suc j))*rho=real(active_mass j)*rho"
    by (simp only: distrib_right[symmetric] eq)
  show ?thesis using add_right_mono[OF comp, of "real(active_mass(Suc j))*rho"]
    by (simp only: map_map comp_def price[simplified comp_def] tot[simplified comp_def])
qed

theorem peeling_cascade_potential:
  assumes lim: "deficit(j+h)\<le>L" and d: "(1::real)\<le>d" and size: "log 2 (real(sum mass X))\<le>real L"
  shows "(\<Sum>B\<leftarrow>stage_pads j h. Phi L (sum mass B) d) + real(active_mass(j+h))*density L (sum mass X) d
      \<le> real(active_mass j)*density L (sum mass X) d"
  using lim
proof (induction h arbitrary: j)
  case 0 then show ?case by simp
next
  case (Suc h)
  have fit: "deficit(Suc j)\<le>L" using Suc.prems power_increasing[of "Suc(Suc j)" "Suc(j+Suc h)" "2::nat"] by arith
  have rest: "deficit(Suc j+h)\<le>L" using Suc.prems by simp
  have idx: "j+Suc h=Suc j+h" by simp
  show ?case using stage_potential_balance[OF fit d size] Suc.IH[OF rest]
    by (simp only: stage_pads.simps map_append sum_list_append idx; linarith)
qed

end
end
