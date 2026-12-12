section \<open>The band correction oracle on word rows\<close>
theory Band_Rows
  imports Band_Budget "Mikan_Adaptive.Word_Row_Data"
begin

text \<open>
  The band scale is \<open>L = x\<^sup>8\<close> with \<open>x = 2\<^sup>b\<close>. The recursion needs \<open>vol V \<le> 2\<^sup>L\<close>, so \<open>b\<close> is
  the least positive value with \<open>bits vol \<le> 2\<^sup>8\<^sup>b\<close>. Then \<open>L \<le> 256 \<cdot> bits vol\<close>, so
  \<open>L = \<Theta>(log vol)\<close>, and every volume below \<open>2\<^sup>2\<^sup>5\<^sup>6\<close> gets \<open>b = 1\<close> and \<open>L = 256\<close>.
\<close>

definition band_bits :: "nat \<Rightarrow> nat" where "band_bits v = Suc ((bits (bits v - 1) - 1) div 8)"
definition band_levels :: "nat \<Rightarrow> nat" where "band_levels v = (2^band_bits v)^8"

lemma band_levels_bound: "v \<le> 2^band_levels v" "1 \<le> band_bits v"
proof -
  let ?k = "bits (bits v - 1)"
  have "?k - 1 < 8 * band_bits v" unfolding band_bits_def by (rule lt_mult_suc_div) simp
  then have k: "?k \<le> 8 * band_bits v" by arith
  have "bits v - 1 < 2^?k" by (rule less_two_power_bits)
  then have "bits v \<le> 2^?k" by arith
  also have "\<dots> \<le> 2^(8 * band_bits v)" by (rule power_increasing) (use k in simp_all)
  also have "\<dots> = band_levels v" by (simp add: band_levels_def power_mult[symmetric] mult.commute)
  finally have "bits v \<le> band_levels v" .
  then have "(2::nat)^bits v \<le> 2^band_levels v" by (rule power_increasing) simp
  then show "v \<le> 2^band_levels v" using less_two_power_bits[of v] by linarith
  show "1 \<le> band_bits v" by (simp add: band_bits_def)
qed

context word_rows
begin

abbreviation "bandb \<equiv> band_bits volume"
abbreviation "bandL \<equiv> band_levels volume"
abbreviation "band_points c D \<equiv> (\<lambda>out U s. queue_view.points N (st out) (to out) (eid out) (costs c) U masses s D (\<lambda>_ h. h))"

text \<open>The shape reads its searches under doubling budgets (\<open>Band_Budget\<close>).\<close>

definition band_shape_at :: "(nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> band_node" where
  "band_shape_at c X d = band_divider.band_shape masses bandL (d div 64) d (band_points c (d div 64)) bandb
     (band_csr.budget_trial masses bandL N st to eid (costs c) (d div 64) (\<lambda>_ h. h) bandb) X"

abbreviation "band_solve c \<equiv> band_regions sorted_list_of_set (trial_region N (st True) (to True) (eid True) (costs c))
   (band_shape_at c) (signed_rows.combine N (st True) (to True) (eid True) (costs c)) (Suc(volume+4*N)) V (4*N)"

definition band_correct where
  "band_correct c=(if list_all (\<lambda>z. -2\<le>z) (costs c) then map_option (!) (done_labels(band_solve c)) else None)"

lemma band_recursion: "recursion V ((!) masses) bandL"
proof
  show "finite V" by simp
  show "\<And>v. v\<in>V \<Longrightarrow> 1\<le>masses!v" by (simp add: masses_def)
  show "1\<le>bandL" by (simp add: band_levels_def)
  show "volume\<le>2^bandL" by (rule band_levels_bound(1))
qed

context fixes c :: "nat\<Rightarrow>nat\<Rightarrow>int" assumes low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v"
begin

lemma band_search_context:
  assumes d: "2\<le>d" "d\<le>4*N"
  shows "csr_regions V masses bandL N st to eid (costs c) edges c d (\<lambda>_ h. h)"
proof (rule csr_regions.intro[OF band_recursion], rule csr_regions_axioms.intro)
  show "V\<subseteq>{..<N}" by simp
  show "2\<le>d" by (rule d(1))
  show "d\<le>4*card V" using d(2) by simp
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

text \<open>One call of the band recursion. Its divider uses the ball radius \<open>D = d/64\<close>.
  Every child is either a padded side piece with at most \<open>7/8\<close> of the volume, or the
  compact middle piece with half the diameter bound, so the pair \<open>(vol, d)\<close> decreases.\<close>
lemma band_layout:
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and inv: "call_inv edges c X d" and d: "2\<le>d" "d\<le>4*card X"
  shows "node_domain (band_shape_at c X d)=X \<and> band_lawful edges c d (band_shape_at c X d) \<and>
    (\<forall>(B,e)\<in>set(node_kids(band_shape_at c X d)). call_inv edges c B e \<and> B\<subseteq>X \<and> 1\<le>e \<and>
      sum ((!) masses) B+e < sum ((!) masses) X+d)"
proof -
  have "card X\<le>N" using card_mono[OF _ X(1)] by simp
  then have dn: "d\<le>4*N" using d(2) by linarith
  interpret Cr: csr_regions V masses bandL N st to eid "costs c" edges c "d div 64" d "\<lambda>_ h. h"
    by (rule band_search_context[OF d(1) dn])
  interpret Bb: band_csr V masses bandL N st to eid "costs c" edges c "d div 64" d "\<lambda>_ h. h" bandb
    by (rule band_csr.intro[OF band_search_context[OF d(1) dn]], rule band_csr_axioms.intro)
      (simp_all add: band_levels_def band_bits_def)
  have shape: "band_shape_at c X d = Bb.budget_shape X" by (simp add: band_shape_at_def)
  note sc = Bb.budget_shape_correct[OF X(1) inv]
  have pos: "1\<le>Cr.G.vol X" by (rule Cr.G.vol_pos[OF X])
  have each: "call_inv edges c B e \<and> B\<subseteq>X \<and> 1\<le>e \<and> sum ((!) masses) B+e < sum ((!) masses) X+d"
    if m: "(B,e)\<in>set(node_kids(Bb.budget_shape X))" for B e
  proof -
    have k: "B\<subseteq>X" "1\<le>e" "e\<le>d" "8*Cr.G.vol B\<le>7*Cr.G.vol X \<or> 2*e\<le>d" "call_inv edges c B e"
      using sc m by blast+
    have le: "Cr.G.vol B\<le>Cr.G.vol X" by (rule Cr.G.vol_mono[OF k(1) X(1)])
    have "Cr.G.vol B+e<Cr.G.vol X+d" using k(3,4) le pos d(1) by linarith
    then show ?thesis using k by (simp add: Cr.G.vol_def)
  qed
  show ?thesis unfolding shape using sc each by blast
qed

interpretation Bs: band_region_solver V masses bandL N "st True" "to True" "eid True" "st False" "to False" "eid False"
    "costs c" edges c "band_shape_at c"
proof (rule band_region_solver.intro)
  show "recursion V ((!) masses) bandL" by (rule band_recursion)
  show "pot_ctx N (st True) (to True) (eid True) (st False) (to False) (eid False) (costs c) masses 1 384 edges c"
    by (rule signed_context[OF low])
  show "band_region_solver_axioms V masses N edges c (band_shape_at c)"
  proof (rule band_region_solver_axioms.intro)
  show "V\<subseteq>{..<N}" by simp
  fix X d assume "X\<subseteq>V" "X\<noteq>{}" "call_inv edges c X d" "2\<le>d" "d\<le>4*card X"
  then show "node_domain(band_shape_at c X d)=X \<and> band_lawful edges c d (band_shape_at c X d) \<and>
      (\<forall>(B,e)\<in>set(node_kids(band_shape_at c X d)). call_inv edges c B e \<and> B\<subseteq>X \<and> 1\<le>e \<and>
        recursion.vol ((!) masses) B+e<recursion.vol ((!) masses) X+d)"
    using band_layout by (simp add: recursion.vol_def[OF band_recursion])
  qed
qed

lemma band_root_answer: "region_answer edges c V [0..<N] (band_solve c)"
proof -
  have four: "1\<le>4*N" using npos by arith
  have inv: "call_inv edges c V (4*N)" by (simp add: call_inv_def; arith)
  have o: "sorted_list_of_set V=[0..<N]" by (simp add: lessThan_atLeast0)
  have fuel: "Bs.R.vol V+4*N<Suc(volume+4*N)" by (simp add: Bs.R.vol_def)
  show ?thesis using Bs.band_region_answer[OF subset_refl four inv fuel] by (simp only: o)
qed
end

lemma band_oracle_sound: "band_correct c=Some p \<Longrightarrow> feasible edges c V p"
proof -
  assume got: "band_correct c=Some p"
  then have low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v" using checked_costs by (auto simp: band_correct_def split: if_splits)
  obtain ys where a: "band_solve c=Return ys" "p=(!) ys"
    using got by (cases "band_solve c"; auto simp: band_correct_def split: if_splits)
  have ans: "region_answer edges c V [0..<N] (band_solve c)" by (rule band_root_answer; rule low; assumption)
  have "valid_region edges c V [0..<N] ys" using ans by (simp only: region_answer_def a mresult.case)
  then show ?thesis by (auto simp: feasible_def valid_region_def a)
qed

lemma band_oracle_complete:
  assumes r: "restricted edges c" and low: "\<And>u v. (u,v)\<in>edges \<Longrightarrow> -2\<le>c u v"
  shows "band_correct c\<noteq>None"
proof -
  have ok: "list_all (\<lambda>z. -2\<le>z) (costs c)" unfolding checked_costs by (auto intro: low)
  have ans: "region_answer edges c V [0..<N] (band_solve c)" by (rule band_root_answer; rule low; assumption)
  show ?thesis using ans r unfolding band_correct_def
    by (cases "band_solve c"; simp only: ok if_True region_answer_def mresult.case done_labels.simps option.map option.distinct; blast)
qed

end

end
