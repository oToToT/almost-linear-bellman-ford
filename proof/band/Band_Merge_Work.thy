section \<open>Volume and work of the two merges\<close>
theory Band_Merge_Work
  imports Band_Block_Bound Band_Levels "Mikan_Adaptive.Adaptive_Driver"
begin

text \<open>The next radius can coincide with the previous one. The first
  integer height strictly beyond the pad still costs one extra unit.\<close>

lemma integral_padded_split:
  assumes h: "rises E c P h" and r: "lo \<le> hi"
  shows "padded_split E c (Suc (nat (hi-lo))) P {v \<in> P. h v \<le> hi} {v \<in> P. lo < h v}"
proof (unfold padded_split_def, intro conjI allI impI)
  show "{v \<in> P. h v \<le> hi} \<union> {v \<in> P. lo < h v} = P" using r by auto
  fix Q assume Q: "Correctness.walk E Q \<and> set Q \<subseteq> P \<and>
    hd Q \<in> {v \<in> P. h v \<le> hi} - {v \<in> P. lo < h v} \<and>
    last Q \<in> {v \<in> P. lo < h v} - {v \<in> P. h v \<le> hi}"
  have "h (last Q) \<le> h (hd Q) + int (posc c Q)" using rises_walk[OF h] Q by blast
  moreover have "h (hd Q) \<le> lo" "hi < h (last Q)" using Q by auto
  ultimately show "Suc (nat (hi-lo)) \<le> posc c Q" using r by linarith
qed

lemma inner_cover_incidence:
  fixes mass :: "'v \<Rightarrow> nat"
  assumes ref: "padded_refinement E c t P cs" and f: "finite P"
  shows "sum_list (map (\<lambda>K. sum mass (K \<inter> U)) cs) + sum mass P
    \<le> sum mass (P \<inter> U) + sum_list (map (sum mass) cs)"
proof -
  let ?inside = "\<lambda>K. sum mass (K \<inter> U)"
  let ?outside = "\<lambda>K. sum mass (K \<inter> -U)"
  have split: "?inside K + ?outside K = sum mass K" if "finite K" for K
  proof -
    have un: "K \<inter> U \<union> (K \<inter> -U) = K" by blast
    have fin: "finite (K \<inter> U)" "finite (K \<inter> -U)" using that by auto
    have dj: "(K \<inter> U) \<inter> (K \<inter> -U) = {}" by blast
    show ?thesis using sum.union_disjoint[OF fin dj, of mass] by (simp only: un)
  qed
  have all: "finite K" if "K \<in> set cs" for K
    using adaptive_padded_union[OF ref] f that by (meson Union_upper finite_subset)
  have total: "sum_list (map ?inside ks) + sum_list (map ?outside ks) =
      sum_list (map (sum mass) ks)" if "\<forall>K\<in>set ks. finite K" for ks
    using that
  proof (induction ks)
    case Nil then show ?case by simp
  next
    case (Cons K ks)
    have fK: "finite K" and fs: "\<forall>K\<in>set ks. finite K" using Cons.prems by auto
    show ?case using split[OF fK] Cons.IH[OF fs] by (simp only: list.map sum_list.Cons; arith)
  qed
  have rest: "?outside P \<le> sum_list (map ?outside cs)"
    using padded_covers_mass[OF padded_refinement_inside[OF ref, of "-U"], of mass] f
    by (simp add: comp_def)
  have fcs: "\<forall>K\<in>set cs. finite K" using all by blast
  show ?thesis using total[OF fcs] rest split[OF f] by linarith
qed

text \<open>D counts the bands with multiplicity. X counts the extra padded
  copies. These are the only terms paid at the higher round rate.\<close>

lemma two_merge_charge:
  fixes D X G M U I C K :: real
  assumes nn: "0 \<le> D" "0 \<le> G" and G: "1 \<le> G"
    and band: "G*D \<le> K*C" and extra: "G*X \<le> K*C" and parent: "M \<le> 8*C"
    and region: "U \<le> D" and inner: "I \<le> U+X"
  shows "G*(U+I) + 2*M+D \<le> (16+4*K)*C"
proof -
  have "G*(U+I) \<le> G*(2*D+X)"
    by (rule mult_left_mono) (use region inner nn in linarith)+
  moreover have "1*D \<le> G*D" by (rule mult_right_mono[OF G nn(1)])
  ultimately show ?thesis using band extra parent by (simp only: algebra_simps; linarith)
qed

theorem band_tree_work:
  fixes L N b A :: real and mass diam work :: "'v call \<Rightarrow> real"
  assumes L: "1 \<le> L" and N: "0 \<le> N" and b: "0 < b" and A: "0 \<le> A"
    and blocks: "b*N \<le> 87*L"
    and sizes: "\<And>s. s\<in>subtrees tree \<Longrightarrow> 1\<le>mass s \<and> log 2 (mass s)\<le>L \<and>
      1\<le>diam s \<and> log 2 (diam s)\<le>3*L"
    and smaller: "\<And>s i. s\<in>subtrees tree \<Longrightarrow> i\<in>set (children s) \<Longrightarrow>
      mass i\<le>mass s \<and> diam i\<le>diam s"
    and cover: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s\<noteq>[] \<Longrightarrow> mass s\<le> sum_list (map mass (children s))"
    and conserve: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s\<noteq>[] \<Longrightarrow>
      (\<Sum>i\<leftarrow>children s. Phi L (mass i) (diam i)) \<le> Phi L (mass s) (diam s)"
    and leaf: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s=[] \<Longrightarrow> work s\<le>A*N * mass s"
    and merge: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s\<noteq>[] \<Longrightarrow>
      work s\<le>A*N*(\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i))"
  shows "tsum work tree \<le> 261*A * mass tree*L^2/b"
proof -
  let ?K = "A*N/L"
  have pos: "0 < L" using L by simp
  have cost: "tsum work tree \<le> 3*?K * mass tree*L^2"
    by (rule product_tree_budget[OF L _ sizes smaller cover conserve])
       (use A N pos leaf merge in simp_all)
  have root: "0 \<le> mass tree" using sizes[OF subtrees_self] by linarith
  have "b*N*(3*A * mass tree*L) \<le> 87*L*(3*A * mass tree*L)"
    by (rule mult_right_mono[OF blocks]) (use A root pos in simp)
  then have "3*?K * mass tree*L^2 \<le> 261*A * mass tree*L^2/b"
    using pos b by (simp add: le_divide_eq power2_eq_square field_simps; algebra)
  with cost show ?thesis by linarith
qed

end
