section \<open>Linear scanning of stored records at a peeling stage\<close>
theory Peel_Cursor imports Restart_Driver "Mikan_Verified.Shell_Cursor" begin

text \<open>One failed thin-shell test must consume at least one new record.
  Thus even if L greatly exceeds the size of the current piece, at most
  one more test than there are records is needed. The verified LLVM
  cursor reads the records themselves only once across these tests.\<close>

context shell_points
begin

context fixes rad :: "nat\<Rightarrow>int" assumes radii: "mono rad" begin

abbreviation "cnt i \<equiv> prefix_count(rad i)"
abbreviation "volume_at i \<equiv> prefix_volume(rad i)"

lemma failed_peel_advances:
  assumes fail: "\<not>peel_test L t volume_at i"
  shows "cnt i<cnt(Suc i)"
proof -
  have mono: "cnt i\<le>cnt(Suc i)" by (rule count_mono[OF monoD[OF radii]]) simp
  have neq: "cnt i\<noteq>cnt(Suc i)" using fail by (auto simp: peel_test_def radius_vol)
  show ?thesis using mono neq by simp
qed

lemma failed_peel_prefix:
  assumes "\<And>i. i<h \<Longrightarrow> \<not>peel_test L t volume_at i"
  shows "cnt 0+h\<le>cnt h"
  using assms
proof (induction h)
  case 0 then show ?case by simp
next
  case (Suc h)
  have ih: "cnt 0+h\<le>cnt h" by (rule Suc.IH) (use Suc.prems in auto)
  have inc: "cnt h<cnt(Suc h)" by (rule failed_peel_advances[OF Suc.prems]) simp
  show ?case using ih inc by arith
qed

theorem peel_scan_cutoff:
  "peel_radius L t volume_at=List.find (peel_test L t volume_at) [0..<min(100*L) (Suc q)]"
proof -
  let ?f="peel_test L t volume_at"
  let ?n="100*L"
  show ?thesis
  proof (cases "peel_radius L t volume_at")
    case None
    have "List.find ?f [0..<min ?n (Suc q)]=None" using None by (auto simp: peel_radius_def find_None_iff)
    then show ?thesis using None by simp
  next
    case (Some i)
    obtain j where j: "j<?n" "?f j" "i=j" "\<forall>k<j. \<not>?f k"
      using Some by (auto simp: peel_radius_def find_Some_iff)
    have cnt: "cnt 0+j\<le>cnt j" by (rule failed_peel_prefix) (use j in blast)
    have lim: "j<min ?n (Suc q)" using j(1) cnt count_bound[of "rad j"] by arith
    have found: "List.find ?f [0..<min ?n (Suc q)]=Some j"
      unfolding find_Some_iff by (intro exI[of _ j]) (use j lim in auto)
    show ?thesis using Some j(3) found by simp
  qed
qed

theorem peeling_cursor_cost:
  assumes hit: "peel_radius L t volume_at=Some i"
  shows "(\<Sum>j\<leftarrow>[0..<i+2]. Sum_any (the_acost(shell_cursor_cost
    (cnt j-(if j=0 then 0 else cnt(j-1))))))\<le>20*q+14"
proof -
  have found: "List.find (peel_test L t volume_at) [0..<min(100*L) (Suc q)]=Some i"
    using hit peel_scan_cutoff by simp
  have i: "i\<le>q" using found by (auto simp: find_Some_iff)
  have nz: "i+2\<noteq>0" and pred: "i+2-1=i+1" by simp_all
  have a: "13*cnt(i+1)\<le>13*q" by (rule mult_le_mono2[OF count_bound])
  have b: "7*(i+2)\<le>7*(q+2)" by (rule mult_le_mono2[OF add_right_mono[OF i]])
  have end_cost: "13*q+7*(q+2)=20*q+14" by (simp add: algebra_simps)
  have lim: "13*cnt(i+1)+7*(i+2)\<le>20*q+14" using add_mono[OF a b] by (simp only: end_cost)
  note eq=radii_cursor_credits[where radius=rad and k="i+2", OF radii]
  show ?thesis by (simp only: eq if_not_P[OF nz] pred; rule lim)
qed

end
end

text \<open>Filtering the stored distance records by the active vertices
  gives exactly the masses used by the set-level peeling algorithm.\<close>

lemma filtered_ball_mass:
  fixes U :: "nat set"
  assumes sorted: "sorted(map fst ps)" and distinct: "distinct(map snd ps)"
    and prefix: "set(map snd(upto r ps))=B"
  defines "active\<equiv>filter (\<lambda>p. snd p\<in>U) ps"
  shows "vol_pts mass (upto r active)=sum ((!) mass) (U\<inter>B)"
proof -
  have order: "sorted(map fst active)" unfolding active_def using sorted by (induction ps) auto
  have exact: "set(map snd(upto r active))=U\<inter>B" using prefix sorted_upto[OF sorted, of r] sorted_upto[OF order, of r]
    by (auto simp only: set_map active_def set_filter; blast)
  have d: "distinct(map snd active)" unfolding active_def by (rule distinct_map_filter[OF distinct])
  have cut: "upto r active@dropWhile (\<lambda>(k,x). k\<le>r) active=active" by (simp add: upto_def)
  have unique: "distinct(map snd(upto r active))" using d by (subst (asm) cut[symmetric]; simp only: map_append distinct_append; blast)
  have val: "vol_pts mass xs=sum_list(map ((!) mass) (map snd xs))" for xs by (induction xs) (auto simp: vol_pts_def)
  show ?thesis using sum_list_distinct_conv_sum_set[OF unique, of "(!) mass"] by (simp only: exact val)
qed

context queue_view
begin

lemma active_record_mass:
  assumes r: "r\<le>2*D"
  shows "vol_pts mass (upto (int r) (filter (\<lambda>p. snd p\<in>A) points))
    =sum ((!) mass) (A\<inter>oriented_ball E c U s outward r)"
proof -
  interpret F: settled_balls E c U s outward D mass points by (rule points_correct(1))
  have eq: "points=records ovol" by (simp only: points_def settled_def)
  have order: "sorted(map fst points)" using budget_post(2)[of ovol, unfolded Q.ball_post_def] by (simp only: eq; blast)
  show ?thesis by (rule filtered_ball_mass[OF order F.distinct F.prefix[OF r]])
qed

end

context csr_regions
begin

lemma stage_radius_fits:
  assumes i: "i\<le>100*L"
  shows "stage_radius D (100*L) j i\<le>8*D"
proof -
  let ?n="100*L"
  have n: "0<?n" using G.L_pos by simp
  have den: "?n\<le>2^j*?n" by (simp add: leD)
  have "D*(?n+i) div (2^j*?n)\<le>D*(?n+i) div ?n" by (rule div_le_mono2[OF n den])
  also have "\<dots>\<le>D*(?n+?n) div ?n" by (intro div_le_mono mult_le_mono2 add_left_mono i)
  also have "\<dots>=2*D" using n by (simp add: algebra_simps div_add1_eq)
  finally show ?thesis by (simp add: stage_radius_def; arith)
qed

theorem stored_peel_test:
  fixes A :: "nat set" and out :: bool and j :: nat
    and ps :: "(int\<times>nat) list" and radius :: "nat\<Rightarrow>nat"
  assumes X: "X\<subseteq>V" and s: "s\<in>X"
  defines "ps\<equiv>filter (\<lambda>p. snd p\<in>A) (outer_points X s out)"
    and "radius\<equiv>stage_radius D (100*L) j"
    and "record_vol\<equiv>\<lambda>i. vol_pts mass (upto (int(radius i)) ps)"
    and "set_vol\<equiv>\<lambda>i. G.vol (A\<inter>oriented_ball E c X s out (radius i))"
  shows "record_vol 0=set_vol 0" "peel_radius L t record_vol=peel_radius L t set_vol"
proof -
  interpret Wide: csr_regions V mass L N st to eid cst E c "4*D" d arrange by (rule csr_regions_axioms)
  interpret Q: queue_view N "st out" "to out" "eid out" cst X mass s "4*D" arrange E c out by (rule Wide.view[OF X s])
  have sum: "record_vol i=set_vol i" if "i\<le>100*L" for i
    using Q.active_record_mass[where r="radius i" and A=A] stage_radius_fits[OF that, where j=j]
    by (simp only: record_vol_def set_vol_def ps_def G.vol_def radius_def; simp)
  show "record_vol 0=set_vol 0" by (rule sum) simp
  show "peel_radius L t record_vol=peel_radius L t set_vol" unfolding peel_radius_def
    by (rule find_cong[OF refl]) (auto simp: peel_test_def sum)
qed

end
end
