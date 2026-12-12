section \<open>Signed CSR correction instances on growing words\<close>
theory Word_Row_Data imports Computed_Recursion "Mikan_Residue.Adaptive_Heap" begin

definition stage_index where "stage_index L=bits((bits L-1) div 4)-2"

lemma stage_index_correct:
  assumes big: "256\<le>L"
  shows "(2::nat)^Suc(stage_index L)\<le>L" "16\<le>L" "(2::nat)^Suc(stage_index L)=stage_cutoff L"
proof -
  show large: "16\<le>L" using big by arith
  have bl: "8<bits L"
  proof (rule ccontr)
    assume "\<not>8<bits L"
    then have "(2::nat)^bits L\<le>2^8" by (intro power_increasing) auto
    then show False using big less_two_power_bits[of L] by simp
  qed
  have k: "1< stage_cutoff L" using cutoff_bounds(3)[OF large] bl by arith
  obtain j where j: "bits((bits L-1) div 4)-1=Suc j"
    using k by (cases "bits((bits L-1) div 4)-1") (auto simp: stage_cutoff_def)
  have idx: "stage_index L=j" unfolding stage_index_def using j by arith
  show eq: "(2::nat)^Suc(stage_index L)=stage_cutoff L" by (simp only: stage_cutoff_def j idx)
  have "stage_cutoff L \<le> (2::nat)^(4*stage_cutoff L)"
    by (rule order_trans[of _ "4*stage_cutoff L"]) (simp_all add: less_imp_le)
  then show "2^Suc(stage_index L)\<le>L" using cutoff_bounds(2)[OF large] eq by linarith
qed

locale word_rows =
  fixes N :: nat and st to eid :: "bool\<Rightarrow>nat list" and ef et :: "nat list"
  assumes npos: "0<N" and ends_len: "length et=length ef"
    and csr: "\<And>out. length(st out)=Suc N" "\<And>out. sorted(st out)" "\<And>out. st out!N=length(to out)"
      "\<And>out. length(eid out)=length(to out)"
      "\<And>out i. i<length(to out) \<Longrightarrow> to out!i<N \<and> eid out!i<length ef"
    and row: "\<And>out u i. u<N \<Longrightarrow> i\<in>set(out_edges (st out) u) \<Longrightarrow>
      (ef!(eid out!i),et!(eid out!i))=(if out then (u,to out!i) else (to out!i,u))"
    and present: "\<And>out i. i<length ef \<Longrightarrow> (let u=(if out then ef!i else et!i) in u<N \<and>
      (\<exists>e\<in>set(out_edges(st out) u). eid out!e=i))"
begin

abbreviation "V \<equiv> {..<N}"
definition edges where "edges=set(zip ef et)"
definition masses where "masses=map (\<lambda>u. Suc(deg(st True) u+deg(st False) u)) [0..<N]"
definition levels where "levels=max 256 (bits(sum_list masses))"
definition costs where "costs c=map (\<lambda>i. c (ef!i) (et!i)) [0..<length ef]"
abbreviation "volume \<equiv> sum ((!) masses) V"
lemma mass_sum: "sum_list masses=volume"
  by (simp add: masses_def sum_list_sum_nth atLeast0LessThan)

sublocale G: recursion V "(!) masses" levels
proof
  show "finite V" by simp
  show "\<And>v. v\<in>V \<Longrightarrow> 1\<le>masses!v" by (simp add: masses_def)
  show "1\<le>levels" by (simp add: levels_def)
  have "(2::nat)^bits(sum_list masses)\<le>2^levels" by (rule power_increasing) (simp_all add: levels_def)
  then show "volume\<le>2^levels" using less_two_power_bits[of "sum_list masses"] mass_sum by linarith
qed

lemma entry:
  assumes u: "u<N" and m: "i\<in>set(out_edges(st out) u)"
  shows "eid out!i<length ef"
    "(if out then (u,to out!i) else (to out!i,u))\<in>edges"
    "costs c!(eid out!i)=(if out then c u (to out!i) else c (to out!i) u)"
proof -
  have b: "i<length(to out)" using m u csr(1-3)[of out] sorted_nth_mono[where xs="st out" and i="Suc u" and j=N]
    by (auto simp: out_edges_def)
  show id: "eid out!i<length ef" using csr(5)[OF b] by blast
  have edge: "(ef!(eid out!i),et!(eid out!i))\<in>edges" unfolding edges_def
    using nth_mem[of "eid out!i" "zip ef et"] id ends_len by simp
  show "(if out then (u,to out!i) else (to out!i,u))\<in>edges" using edge row[OF u m] by simp
  have val: "costs c!(eid out!i)=c (ef!(eid out!i)) (et!(eid out!i))" by (simp add: costs_def id)
  show "costs c!(eid out!i)=(if out then c u (to out!i) else c (to out!i) u)"
    using row[OF u m] val by (cases out; simp)
qed

lemma find_arc:
  assumes "(x,y)\<in>edges"
  shows "x<N" "y<N" "\<And>out. \<exists>e\<in>set(out_edges (st out) (if out then x else y)). to out!e=(if out then y else x)"
proof -
  obtain i where i: "i<length ef" "ef!i=x" "et!i=y"
    using assms unfolding edges_def set_zip by auto
  show x: "x<N" and y: "y<N" using present[OF i(1), of True] present[OF i(1), of False] by (simp_all add: i Let_def)
  fix out
  let ?u="if out then x else y"
  obtain e where e: "e\<in>set(out_edges(st out) ?u)" "eid out!e=i" using present[OF i(1), of out] by (simp only: Let_def i; blast)
  have "?u<N" using x y by simp
  then have ends: "(ef!i,et!i)=(if out then (?u,to out!e) else (to out!e,?u))"
    using row[OF _ e(1)] by (simp only: e(2))
  show "\<exists>e\<in>set(out_edges (st out) ?u). to out!e=(if out then y else x)"
    by (rule bexI[OF _ e(1)]) (use ends in \<open>cases out; simp add: i\<close>)
qed

lemma checked_costs: "list_all (\<lambda>z. -2\<le>z) (costs c) \<longleftrightarrow> (\<forall>(u,v)\<in>edges. -2\<le>c u v)"
  by (auto simp: list_all_iff costs_def edges_def set_zip ends_len; blast)

context fixes c :: "nat\<Rightarrow>nat\<Rightarrow>int" assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v"
begin

lemma signed_context: "pot_ctx N (st True) (to True) (eid True) (st False) (to False) (eid False) (costs c) masses 1 384 edges c"
  by unfold_locales (auto simp: costs_def masses_def intro: csr entry[where out=True, simplified] entry[where out=False, simplified] low
     dest: find_arc(1,2) find_arc(3)[where out=True, simplified] find_arc(3)[where out=False, simplified] csr(5))

lemma search_context: "csr_regions V masses levels N st to eid (costs c) edges c (4*N) (\<lambda>_ h. h)"
proof (rule csr_regions.intro[OF G.recursion_axioms], rule csr_regions_axioms.intro)
  show "V\<subseteq>{..<N}" by simp
  show "2\<le>4*N" using npos by arith
  show "4*N\<le>4*card V" by simp
  show "\<And>out. length(st out)=Suc N" "\<And>out. sorted(st out)" "\<And>out. st out!N=length(to out)"
    "\<And>out. length(eid out)=length(to out)" by (rule csr)+
  show "\<And>out i. i<length(to out) \<Longrightarrow> to out!i<N \<and> eid out!i<length(costs c)"
    using csr(5) by (simp add: costs_def)
  show "\<And>out x. x<N \<Longrightarrow> deg(st out) x<masses!x" by (case_tac out; simp add: masses_def)
  fix out x y k assume x: "x\<in>V" and y: "y\<in>V"
  show "(\<exists>i\<in>set(out_edges(st out) x). y=to out!i \<and> k=max 0 (costs c!(eid out!i))) =
    ((if out then (x,y)\<in>edges else (y,x)\<in>edges) \<and> k=int(nat(if out then c x y else c y x)))"
    using entry(2)[where u=x and out=out] entry(3)[where u=x and out=out and c=c] find_arc(3)[where out=out and x=x and y=y] find_arc(3)[where out=out and x=y and y=x] x y
    by (cases out; auto simp: max_def)
next
  show "\<And>k h. mset ((\<lambda>_ h. h) k h)=mset h" "\<And>k h. heap_ok h \<Longrightarrow> heap_ok ((\<lambda>_ h. h) k h)" by simp_all
qed

end
end
end
