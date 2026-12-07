section \<open>Charging the widths of the computed peeling stages\<close>
theory Stage_Accounting imports Stage_Radii Reconstruction_Potential begin

context staged_peeling
begin

lemma computed_pad_bounds:
  assumes size: "deficit (Suc j)\<le>L" and run: "pass (Suc j) (active_set j)=(R,ps)"
    and piece: "(p,A,B)\<in>set ps"
  shows "B \<subseteq> X" "2^(deficit j)*sum mass B \<le> sum mass X"
proof -
  interpret P: peel_stage X mass "balls (Suc j)" L "deficit (Suc j)" by (rule stage_context[OF size])
  have prev: "deficit j\<le>L" using size by simp
  note bounds = active_bounds[OF prev]
  have U: "active_set j\<subseteq>X" using bounds by simp
  have center: "p\<in>set centers" and B: "B\<subseteq>active_set j" "B\<subseteq>balls (Suc j) p trials"
    using P.peel_properties[OF U run] piece by force+
  have inside: "B\<subseteq>active_set j\<inter>balls j p 0" using B by (simp add: stages_meet)
  have m: "sum mass B\<le>sum mass (active_set j\<inter>balls j p 0)"
    by (rule sum_mono2) (use inside finite_subset[OF U finite] in auto)
  have "2^(deficit j)*sum mass B \<le> 2^(deficit j)*sum mass (active_set j\<inter>balls j p 0)"
    by (rule mult_le_mono2[OF m])
  also have "\<dots>\<le>sum mass X" using bounds center by blast
  finally show "2^(deficit j)*sum mass B\<le>sum mass X" .
  show "B \<subseteq> X" using B U by blast
qed

theorem computed_pad_credit:
  assumes size: "deficit (Suc j)\<le>L" and run: "pass (Suc j) (active_set j)=(R,ps)"
    and piece: "(p,A,B)\<in>set ps" and d: "1\<le>e" "e\<le>d"
  shows "real (deficit j * sum mass B) \<le> size_diameter_credit (sum mass X) d (sum mass B) e"
proof -
  note nat = computed_pad_bounds(2)[OF size run piece]
  have small: "(2::real)^(deficit j)*real (sum mass B)\<le>real (sum mass X)"
    using of_nat_mono[OF nat, where 'a=real] by simp
  have y: "sum mass B=0 \<or> 1\<le>sum mass B" by arith
  have cases: "real (sum mass B)=0 \<or> 1\<le>real (sum mass B)" using y by (metis of_nat_0 of_nat_1 of_nat_mono)
  show ?thesis using stage_credit[OF cases small d] by (simp only: of_nat_mult)
qed

corollary computed_pad_rounds:
  assumes size: "deficit (Suc j)\<le>L" and run: "pass (Suc j) (active_set j)=(R,ps)"
    and piece: "(p,A,B)\<in>set ps" and d: "1\<le>e" "e\<le>d"
  shows "real ((64*(2^(Suc j)*trials))*sum mass B) \<le>
      6400*real L*size_diameter_credit (sum mass X) d (sum mass B) e"
  using mult_left_mono[OF computed_pad_credit[OF size run piece d], of "6400*real L"]
  by (simp add: algebra_simps)

end

end
