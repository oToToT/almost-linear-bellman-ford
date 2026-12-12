section \<open>Charging an unsuccessful short-shell attempt\<close>
theory Adaptive_Work imports "Mikan_Staged.Completed_Work" "Mikan_Residue.Word_Scaling" begin

text \<open>The same accounting covers a local success, an ambient heavy
  split after restarts, and a peeling frontier. The fixed per-mass toll
  includes constructing and discarding the speculative local split. The
  remaining reconstruction charge depends on the children actually returned.
  No assumption on the size of a machine word occurs here.\<close>

theorem adaptive_tree_work:
  fixes L A B :: real and mass diam work :: "'v call \<Rightarrow> real"
  assumes L: "1 \<le> L" and A: "0 \<le> A" and B: "0 \<le> B"
    and sizes: "\<And>s. s\<in>subtrees tree \<Longrightarrow> 1 \<le> mass s \<and> log 2 (mass s) \<le> L \<and>
      1 \<le> diam s \<and> log 2 (diam s) \<le> 3 * L"
    and child: "\<And>s c. s\<in>subtrees tree \<Longrightarrow> c\<in>set(children s) \<Longrightarrow>
      mass c \<le> mass s \<and> diam c \<le> diam s \<and> (8 * mass c \<le> 7 * mass s \<or> 2 * diam c \<le> diam s)"
    and cover: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s\<noteq>[] \<Longrightarrow> mass s \<le> sum_list(map mass (children s))"
    and conserve: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s\<noteq>[] \<Longrightarrow>
      (\<Sum>c\<leftarrow>children s. Phi L (mass c) (diam c)) \<le> Phi L (mass s) (diam s)"
    and leaf: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s=[] \<Longrightarrow> work s \<le> A * L * mass s"
    and bill: "\<And>s. s\<in>subtrees tree \<Longrightarrow> children s\<noteq>[] \<Longrightarrow> work s  \<le>  A * L * mass s +
      B * L * (\<Sum>c\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass c) (diam c))"
  shows "tsum work tree  \<le>  3 * (8 * A+B) * mass tree * L^2"
proof (rule product_tree_budget[OF L _ sizes _ cover conserve])
  show "0 \<le> 8 * A+B" using A B by linarith
  fix s c assume "s\<in>subtrees tree" "c\<in>set(children s)"
  then show "mass c \<le> mass s \<and> diam c \<le> diam s" using child by blast
next
  fix s assume at: "s\<in>subtrees tree" and tip: "children s=[]"
  have "A \<le> 8 * A+B" using A B by linarith
  then have "A * L \<le> (8 * A+B) * L" by (rule mult_right_mono) (use L in simp)
  then have "A * L * mass s \<le> (8 * A+B) * L * mass s" by (rule mult_right_mono) (use sizes[OF at] in simp)
  then show "work s \<le> (8 * A+B) * L * mass s" using leaf[OF at tip] by linarith
next
  fix s assume at: "s\<in>subtrees tree" and node: "children s\<noteq>[]"
  let ?C="(\<Sum>c\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass c) (diam c))"
  have nesting: "subtrees s\<subseteq>subtrees t" if "s\<in>subtrees t" for t
    using that by (induction t) (auto simp: subtrees.simps)
  have sub: "c\<in>subtrees tree" if "c\<in>set(children s)" for c
    using subtrees_child[OF that] subtrees_self[of c] nesting[OF at] by blast
  have bound: "mass s \<le> 8 * ?C"
    by (rule construction_credit[OF cover[OF at node]]) (use sizes sub child[OF at] in force)
  have "A * L * mass s \<le> A * L * (8 * ?C)" by (rule mult_left_mono[OF bound]) (use A L in simp)
  from add_right_mono[OF this, of "B * L * ?C"] bill[OF at node]
  show "work s \<le> (8 * A+B) * L * ?C" by (simp add: algebra_simps)
qed

context csr_regions
begin

text \<open>In addition to the budgeted residual searches and cached scans,
  a proposed center needs at most two fresh ambient searches, each with
  allowance equal to the whole parent mass. Include both even on a restart
  that keeps only one direction. This bound holds for either final answer.\<close>

theorem construction_with_ambient_searches:
  assumes X: "X \<subseteq> V" "X \<noteq> {}" and stages: "(2::nat)^Suc j \<le> L"
    and large: "16 \<le> L" and cut: "(2::nat)^Suc j = stage_cutoff L" and q: "Q^2 \<le> L"
  defines "a \<equiv> (2::nat)^(2^Suc j)"
  shows "restart_allowance (attempt_cost X j) a (next_stage X j) [] * Q +
    restart_allowance (visits X j) a (next_stage X j) [] + 2 * a * G.vol X * Q
    \<le> 616 * G.vol X * L"
proof -
  have budget: "G.vol X * a * (2^Suc j) * Q \<le> 2 * G.vol X * L"
    unfolding a_def cut
    using radix_construction_budget[OF large, of 0 "G.vol X" Q] q by simp
  have base: "G.vol X * a * 1 * Q \<le> G.vol X * a * (2^Suc j) * Q"
    by (intro mult_le_mono1 mult_le_mono2) simp
  have full: "2 * a * G.vol X * Q \<le> 4 * G.vol X * L"
    using mult_le_mono2[OF order_trans[OF base budget], of 2] by (simp add: algebra_simps)
  have res: "restart_allowance (attempt_cost X j) a (next_stage X j) [] * Q \<le> 608 * G.vol X * L"
    unfolding a_def by (rule all_residual_searches[OF X stages large cut q])
  have scans: "restart_allowance (visits X j) a (next_stage X j) [] \<le> 4 * G.vol X * L"
    unfolding a_def by (rule all_center_visits[OF X stages large cut])
  show ?thesis using add_mono[OF add_mono[OF res scans] full] by (simp add: algebra_simps)
qed

end

context word_scaling
begin

text \<open>All premises about time are now local to a returned plan. In particular
  neither a time bound for a complete correction nor a fixed round count is an
  input to this corollary. The node charges can include a discarded short probe.\<close>
theorem execution_work:
  fixes L A B V0 :: real and mass diam work :: "'v call \<Rightarrow> real"
  defines "ts \<equiv> snd (run J (\<lambda>_. 0))"
  assumes L: "1\<le>L" and A: "0\<le>A" and B: "0\<le>B" and V0: "0\<le>V0"
    and root: "\<And>t. t\<in>set ts \<Longrightarrow> mass t\<le>V0"
    and sizes: "\<And>t s. t\<in>set ts \<Longrightarrow> s\<in>subtrees t \<Longrightarrow> 1\<le>mass s \<and> log 2 (mass s)\<le>L \<and> 1\<le>diam s \<and> log 2 (diam s)\<le>3*L"
    and child: "\<And>t s c. t\<in>set ts \<Longrightarrow> s\<in>subtrees t \<Longrightarrow> c\<in>set(children s) \<Longrightarrow>
       mass c\<le>mass s \<and> diam c\<le>diam s \<and> (8* mass c\<le>7* mass s \<or> 2*diam c\<le>diam s)"
    and cover: "\<And>t s. t\<in>set ts \<Longrightarrow> s\<in>subtrees t \<Longrightarrow> children s\<noteq>[] \<Longrightarrow> mass s \<le> sum_list(map mass (children s))"
    and conserve: "\<And>t s. t\<in>set ts \<Longrightarrow> s\<in>subtrees t \<Longrightarrow> children s\<noteq>[] \<Longrightarrow>
       (\<Sum>c\<leftarrow>children s. Phi L (mass c) (diam c)) \<le> Phi L (mass s) (diam s)"
    and leaf: "\<And>t s. t\<in>set ts \<Longrightarrow> s\<in>subtrees t \<Longrightarrow> children s=[] \<Longrightarrow> work s\<le>A*L* mass s"
    and node: "\<And>t s. t\<in>set ts \<Longrightarrow> s\<in>subtrees t \<Longrightarrow> children s\<noteq>[] \<Longrightarrow>
       work s \<le> A*L* mass s + B*L*(\<Sum>c\<leftarrow>children s. size_diameter_credit (mass s) (diam s) (mass c) (diam c))"
  shows "sum_list(map (tsum work) ts) \<le>
      (log 2 (real(card V)*real W)+3-real saved_bits)*(3*(8*A+B)*V0*L^2)"
proof -
  have rate: "0\<le>3*(8*A+B)" using A B by (intro mult_nonneg_nonneg add_nonneg_nonneg) simp_all
  have cost: "tsum work t \<le> 3*(8*A+B)*V0*L^2" if t: "t\<in>set ts" for t
  proof -
    have "tsum work t \<le> 3*(8*A+B)* mass t*L^2"
      by (rule adaptive_tree_work[OF L A B sizes[OF t] child[OF t] cover[OF t] conserve[OF t] leaf[OF t] node[OF t]])
    also have "\<dots> \<le> 3*(8*A+B)*V0*L^2"
      by (rule mult_right_mono[OF mult_left_mono[OF root[OF t] rate]]) simp
    finally show ?thesis .
  qed
  show ?thesis by (rule scaled_tree_bill[folded ts_def, OF _ cost])
    (use rate V0 in \<open>intro mult_nonneg_nonneg; simp\<close>)
qed

end
end
