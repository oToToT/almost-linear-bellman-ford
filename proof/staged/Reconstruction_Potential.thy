section \<open>Reconstruction from the solver's product potential\<close>
theory Reconstruction_Potential imports Residual begin

definition density where
  "density L M d = (1+log 2 M/(12*L))*(1+log 2 d/(96*L))"

definition reconstruction_price where
  "reconstruction_price L M d = 12*L*(Phi L M d-M)"

definition size_diameter_credit where
  "size_diameter_credit M d y e = y*((log 2 M-log 2 y)+(log 2 d-log 2 e)/8)"

lemma density_bounds:
  fixes L M d :: real
  assumes L: "0<L" and mass: "1\<le>M" "log 2 M\<le>L" and diam: "1\<le>d" "log 2 d\<le>3*L"
  shows "1\<le>density L M d" "density L M d\<le>143/128"
proof -
  have a: "1\<le>1+log 2 M/(12*L)" and b: "1\<le>1+log 2 d/(96*L)" using L mass diam by simp_all
  show "1\<le>density L M d" unfolding density_def using mult_mono[OF a b] a by simp
  have m: "log 2 M/(12*L) \<le> L/(12*L)" by (rule divide_right_mono[OF mass(2)]) (use L in simp)
  have d: "log 2 d/(96*L) \<le> (3*L)/(96*L)" by (rule divide_right_mono[OF diam(2)]) (use L in simp)
  have t1: "1+log 2 M/(12*L)\<le>13/12" using m L by (simp; linarith)
  have t2: "1+log 2 d/(96*L)\<le>33/32" using d L by (simp; linarith)
  have "(1+log 2 M/(12*L))*(1+log 2 d/(96*L)) \<le> (13/12)*(33/32)"
    by (rule mult_mono[OF t1 t2]) (use a b in auto)
  then show "density L M d\<le>143/128" unfolding density_def by linarith
qed

lemma piece_credit:
  fixes L M d y e :: real
  assumes L: "0<L" and y: "y=0 \<or> 1\<le>y" "y\<le>M" and e: "1\<le>e" "e\<le>d"
  shows "size_diameter_credit M d y e \<le> 12*L*(density L M d*y-Phi L y e)"
proof (cases "y=0")
  case True then show ?thesis by (simp add: size_diameter_credit_def Phi_def)
next
  case False
  have y1: "1\<le>y" using False y by blast
  have logs: "0\<le>log 2 y" "0\<le>log 2 d" "log 2 y\<le>log 2 M" "log 2 e\<le>log 2 d"
    using y1 y(2) e by simp_all
  have residual: "0 \<le> y*((log 2 M-log 2 y)*log 2 d + (log 2 d-log 2 e)*log 2 y)/(96*L)"
    using logs y1 L by (intro divide_nonneg_nonneg mult_nonneg_nonneg add_nonneg_nonneg) auto
  have identity: "12*L*(density L M d*y-Phi L y e)-size_diameter_credit M d y e =
    y*((log 2 M-log 2 y)*log 2 d + (log 2 d-log 2 e)*log 2 y)/(96*L)"
    unfolding density_def Phi_def size_diameter_credit_def using L by (simp add: field_simps)
  show ?thesis using residual identity by linarith
qed

text \<open>The local split need only conserve the original product
  potential. The price above pays both the extra copies and the work
  associated with children of small mass or halved diameter.\<close>

theorem product_pays_reconstruction:
  fixes L M d :: real and kids :: "'a list" and y e :: "'a \<Rightarrow> real"
  assumes L: "0<L" and mass: "1\<le>M" "log 2 M\<le>L" and diam: "1\<le>d" "log 2 d\<le>3*L"
    and bounds: "\<And>i. i\<in>set kids \<Longrightarrow> (y i=0 \<or> 1\<le>y i) \<and> y i\<le>M \<and> 1\<le>e i \<and> e i\<le>d"
    and cover: "M\<le>sum_list (map y kids)"
    and conserve: "(\<Sum>i\<leftarrow>kids. Phi L (y i) (e i)) \<le> Phi L M d"
  defines "price_drop \<equiv> reconstruction_price L M d - (\<Sum>i\<leftarrow>kids. reconstruction_price L (y i) (e i))"
  shows "(\<Sum>i\<leftarrow>kids. size_diameter_credit M d (y i) (e i)) \<le> (143/128)*price_drop"
    "12*L*(sum_list (map y kids)-M)\<le>price_drop"
    "reconstruction_price L M d \<le> (45/32)*L*M"
proof -
  let ?rho = "density L M d"
  let ?Y = "sum_list (map y kids)"
  let ?P = "\<lambda>i. Phi L (y i) (e i)"
  let ?A = "sum_list (map ?P kids)"
  have rho: "1\<le>?rho" "?rho\<le>143/128" using density_bounds[OF L mass diam] by auto
  have root: "Phi L M d=?rho*M" unfolding Phi_def density_def by (simp only: mult_ac)
  have prices: "(\<Sum>i\<leftarrow>ks. reconstruction_price L (y i) (e i)) =
    12*L*(sum_list (map ?P ks)-sum_list (map y ks))" for ks
    by (induction ks) (simp_all add: reconstruction_price_def algebra_simps)
  have change: "price_drop = 12*L*((Phi L M d-?A)+(?Y-M))"
    by (simp only: price_drop_def prices; simp add: reconstruction_price_def algebra_simps)
  have nonneg: "0\<le>12*L*(Phi L M d-?A)" using L conserve by simp
  show copies: "12*L*(?Y-M)\<le>price_drop" using nonneg unfolding change by (simp add: distrib_left)
  have d0: "0\<le>price_drop" unfolding change using cover conserve L by simp
  have local: "size_diameter_credit M d (y i) (e i)\<le>12*L*(?rho*y i-?P i)" if "i\<in>set kids" for i
    by (rule piece_credit[OF L]) (use bounds[OF that] in auto)
  have sum: "(\<Sum>i\<leftarrow>ks. 12*L*(?rho*y i-?P i)) =
    12*L*(?rho*sum_list (map y ks)-sum_list (map ?P ks))" for ks
    by (induction ks) (simp_all add: algebra_simps)
  have budget: "(\<Sum>i\<leftarrow>kids. size_diameter_credit M d (y i) (e i)) \<le>12*L*(?rho*?Y-?A)"
    unfolding sum[symmetric] by (rule sum_list_mono[OF local])
  have identity: "?rho*price_drop - 12*L*(?rho*?Y-?A) = 12*L*(?rho-1)*(Phi L M d-?A)"
    unfolding change root by (simp add: algebra_simps)
  have "0\<le>12*L*(?rho-1)*(Phi L M d-?A)" using L rho(1) conserve by simp
  then have "12*L*(?rho*?Y-?A) \<le> ?rho*price_drop" using identity by linarith
  also have "\<dots>\<le>(143/128)*price_drop" by (rule mult_right_mono[OF rho(2) d0])
  finally show "(\<Sum>i\<leftarrow>kids. size_diameter_credit M d (y i) (e i)) \<le>(143/128)*price_drop" using budget by linarith
  have "?rho-1\<le>15/128" using rho(2) by linarith
  then have "12*L*((?rho-1)*M)\<le>12*L*((15/128)*M)"
    by (intro mult_left_mono mult_right_mono) (use mass(1) L in auto)
  then show "reconstruction_price L M d\<le>(45/32)*L*M"
    unfolding reconstruction_price_def root by (simp add: algebra_simps)
qed

lemma stage_credit:
  fixes M d y e :: real
  assumes y: "y=0 \<or> 1\<le>y" and small: "2^j*y\<le>M" and e: "1\<le>e" "e\<le>d"
  shows "real j*y \<le> size_diameter_credit M d y e"
proof (cases "y=0")
  case True then show ?thesis by (simp add: size_diameter_credit_def)
next
  case False
  have y1: "1\<le>y" using y False by simp
  have pos: "0<(2::real)^j*y" using y1 by simp
  have le: "log 2 ((2::real)^j*y)\<le>log 2 M"
    using small pos by (subst log_le_cancel_iff) auto
  have amt: "real j \<le> log 2 M-log 2 y" using le y1 by (simp add: log_mult log_nat_power)
  have gain: "0\<le>log 2 d-log 2 e" using e by simp
  have "0\<le>(log 2 d-log 2 e)/8" using gain by simp
  then have "real j \<le> (log 2 M-log 2 y)+(log 2 d-log 2 e)/8" using amt by linarith
  from mult_right_mono[OF this, of y] y1 show ?thesis unfolding size_diameter_credit_def by (simp add: mult.commute)
qed

text \<open>A cover may overlap and child occurrences may repeat. The
  product term left alongside the reconstruction price also covers leaf
  work when the leaf's logarithmic size and diameter are both zero.\<close>

theorem product_tree_budget:
  fixes L K :: real and mass diam work :: "'v call \<Rightarrow> real"
  assumes L: "1\<le>L" and K: "0\<le>K"
    and sizes: "\<And>s. s\<in>subtrees tree \<Longrightarrow> 1\<le>mass s \<and> log 2 (mass s)\<le>L \<and>
      1\<le>diam s \<and> log 2 (diam s)\<le>3*L"
    and smaller: "\<And>s c. s\<in>subtrees tree \<Longrightarrow> c\<in>set (children s) \<Longrightarrow> mass c\<le>mass s \<and> diam c\<le>diam s"
    and cover: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s\<noteq>[] \<Longrightarrow> mass s\<le>sum_list (map mass (children s))"
    and conserve: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s\<noteq>[] \<Longrightarrow>
      (\<Sum>i\<leftarrow>children s. Phi L (mass i) (diam i)) \<le> Phi L (mass s) (diam s)"
    and leaf: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s=[] \<Longrightarrow> work s\<le>K*L*mass s"
    and merge: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s\<noteq>[] \<Longrightarrow>
      work s\<le>K*L*(\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i))"
  shows "tsum work tree \<le> 3*K*mass tree*L^2"
proof -
  let ?g = "\<lambda>s. Phi L (mass s) (diam s)"
  let ?f = "\<lambda>s. reconstruction_price L (mass s) (diam s)"
  let ?p = "\<lambda>s. (143/128)*?f s+?g s"
  let ?rate = "K*L"
  have pos: "0<L" and rate: "0\<le>?rate" using L K by simp_all
  have y: "mass s\<le>?g s" if "s\<in>subtrees tree" for s by (rule Phi_ge[OF pos]) (use sizes[OF that] in auto)
  have nonnegative: "0\<le>?f s" if "s\<in>subtrees tree" for s using y[OF that] L unfolding reconstruction_price_def by simp
  have sum: "(\<Sum>i\<leftarrow>cs. ?rate*?p i) =
     ?rate*((143/128)*sum_list (map ?f cs)+sum_list (map ?g cs))" for cs
    by (induction cs) (simp_all add: algebra_simps)
  have local: "work s+(\<Sum>i\<leftarrow>children s. ?rate*?p i)\<le>?rate*?p s" if at: "s\<in>subtrees tree" for s
  proof (cases "children s=[]")
    case True
    have "mass s\<le>?p s" using nonnegative[OF at] y[OF at] by linarith
    from mult_left_mono[OF this rate] leaf[OF at True] show ?thesis unfolding True by simp
  next
    case False
    have nesting: "subtrees s\<subseteq>subtrees t" if "s\<in>subtrees t" for t
      using that by (induction t) (auto simp: subtrees.simps)
    have inc: "i\<in>subtrees tree" if "i\<in>set (children s)" for i
      using subtrees_child[OF that] subtrees_self[of i] nesting[OF at] by blast
    have bs: "(mass i=0 \<or> 1\<le>mass i) \<and> mass i\<le>mass s \<and> 1\<le>diam i \<and> diam i\<le>diam s"
      if "i\<in>set (children s)" for i using sizes[OF inc[OF that]] smaller[OF at that] by auto
    have paid: "(\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i)) \<le>
        (143/128)*(?f s-sum_list (map ?f (children s)))"
      by (rule product_pays_reconstruction(1)[OF pos _ _ _ _ bs cover[OF at False] conserve[OF at False]])
        (use sizes[OF at] in auto)
    let ?sub = "(143/128)*sum_list (map ?f (children s))+sum_list (map ?g (children s))"
    have budget: "(\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i)) + ?sub \<le> ?p s"
      using paid conserve[OF at False] by (simp only: right_diff_distrib; linarith)
    let ?C = "(\<Sum>i\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass i) (diam i))"
    have "work s+?rate*?sub \<le> ?rate*?C+?rate*?sub" by (rule add_right_mono[OF merge[OF at False]])
    also have "\<dots>=?rate*(?C+?sub)" by (rule distrib_left[symmetric])
    also have "\<dots>\<le>?rate*?p s" by (rule mult_left_mono[OF budget rate])
    finally show ?thesis by (simp only: sum)
  qed
  note root = sizes[OF subtrees_self[of tree]]
  have dens: "density L (mass tree) (diam tree) \<le> 143/128"
    by (rule density_bounds(2)[OF pos]) (use root in auto)
  have rphi: "?g tree \<le> (143/128)*mass tree"
    using mult_right_mono[OF dens, of "mass tree"] root by (simp only: Phi_def density_def mult_ac; simp)
  have rf: "?f tree \<le> (45/32)*L*mass tree"
    unfolding reconstruction_price_def using mult_left_mono[OF rphi, of "12*L"] pos by (simp add: algebra_simps)
  have ml: "mass tree\<le>L*mass tree" using mult_right_mono[OF L, of "mass tree"] root by simp
  have total: "?p tree\<le>(3*mass tree)*L" using rf rphi ml root by (simp only: mult_ac; linarith)
  have "tsum work tree\<le>K*(3*mass tree)*L^2" by (rule staged_scale_work[OF local total refl rate])
  then show ?thesis by (simp only: mult_ac)
qed

end
