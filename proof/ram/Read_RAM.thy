section \<open>Any budgeted search reads like the queue search\<close>
theory Read_RAM
  imports Search_RAM "Mikan_Band.Band_Budget"
begin

text \<open>The band trial reads each search through \<open>read_band\<close>. The searches of \<open>Band_Budget\<close> run the
  queue search with one fixed tie order (\<open>arrange\<close>); the step-counted search of \<open>Search_RAM\<close>
  breaks ties as its queue does. Both results satisfy \<open>ball_post\<close> with the same budget and,
  if they stop at a key, the budget is below that key's layer volume. These facts fix every
  prefix strictly below the stopping key and fix the stopping key itself as seen from any
  nonnegative radius, and the reader looks at nothing else. So any such result is read exactly
  as the queue search is (\<open>read_any\<close>).\<close>

context bsearch
begin

lemma ball_post_volume:
  assumes p: "ball_post b ps inc" and S: "S \<subseteq> snd ` set ps"
  shows "sum ((!) mass) S \<le> b"
proof -
  have dis: "distinct (map snd ps)" and tot: "sum_list (map (\<lambda>(k, x). mass ! x) ps) \<le> b"
    using p unfolding ball_post_def by blast+
  have "sum ((!) mass) S \<le> sum ((!) mass) (set (map snd ps))" by (rule sum_mono2) (use S in auto)
  also have "\<dots> = sum_list (map ((!) mass) (map snd ps))" by (rule sum_list_distinct_conv_sum_set[symmetric, OF dis])
  also have "\<dots> = sum_list (map (\<lambda>(k, x). mass ! x) ps)" by (simp add: comp_def case_prod_unfold)
  finally show ?thesis using tot by linarith
qed

lemma stop_below:
  assumes p1: "ball_post b ps1 (Some K1)" and l1: "b < layer_volume K1"
    and p2: "ball_post b ps2 inc2" and R: "0 \<le> R" "K1 \<le> R" and n2: "\<not> inc_le inc2 R"
  shows False
proof -
  let ?S = "{v. v < N \<and> \<delta> v \<le> enat (nat K1)}"
  have K1cap: "K1 \<le> cap" using p1 unfolding ball_post_def by blast
  have nk: "int (nat K1) = max 0 K1" by simp
  have sub: "?S \<subseteq> snd ` set ps2"
  proof
    fix x assume "x \<in> ?S"
    then have x: "x < N" "\<delta> x \<le> enat (nat K1)" by auto
    then obtain d where d: "\<delta> x = enat d" "d \<le> nat K1" by (cases "\<delta> x") auto
    have di: "int d \<le> max 0 K1" using d(2) nk by linarith
    have dc: "int d \<le> cap" using di K1cap cap by linarith
    have dK: "\<forall>K. inc2 = Some K \<longrightarrow> int d < K" using n2 di R by (auto simp: inc_le_def)
    show "x \<in> snd ` set ps2" using p2 x(1) d(1) dc dK unfolding ball_post_def by blast
  qed
  have "layer_volume K1 = sum ((!) mass) ?S" by (simp add: layer_volume_def)
  then show False using ball_post_volume[OF p2 sub] l1 by simp
qed

lemma inc_agree:
  assumes p1: "ball_post b ps1 inc1" "\<forall>z. inc1 = Some z \<longrightarrow> b < layer_volume z"
    and p2: "ball_post b ps2 inc2" "\<forall>z. inc2 = Some z \<longrightarrow> b < layer_volume z" and R: "0 \<le> R"
  shows "inc_le inc1 R \<longleftrightarrow> inc_le inc2 R"
proof
  assume "inc_le inc1 R"
  then obtain K where K: "inc1 = Some K" "K \<le> R" by (auto simp: inc_le_def)
  show "inc_le inc2 R"
  proof (rule ccontr)
    assume "\<not> inc_le inc2 R"
    then show False using stop_below[of b ps1 K ps2 inc2 R] p1 p2(1) R K by simp
  qed
next
  assume "inc_le inc2 R"
  then obtain K where K: "inc2 = Some K" "K \<le> R" by (auto simp: inc_le_def)
  show "inc_le inc1 R"
  proof (rule ccontr)
    assume "\<not> inc_le inc1 R"
    then show False using stop_below[of b ps2 K ps1 inc1 R] p2 p1(1) R K by simp
  qed
qed

end

context queue_view
begin

lemma cutoff_layer: "\<forall>z. cutoff b = Some z \<longrightarrow> b < Q.layer_volume z"
proof (intro allI impI)
  fix z assume c: "cutoff b = Some z"
  have I: "Q.binv b (start b)" by (rule Q.binit) simp_all
  obtain lab seen h ps bud where zs: "settled b = (lab, seen, h, ps, bud, Some z)"
    using c by (cases "settled b") auto
  show "b < Q.layer_volume z" by (rule Q.queue_stopped_layer[OF I]) (simp only: budget_post(1) zs)
qed

end

context band_csr
begin

text \<open>Two search results agree below their cuts: they see the same cut from every nonnegative
  radius, and below it the same balls and weights.\<close>

definition same_below :: "helem list \<Rightarrow> int option \<Rightarrow> helem list \<Rightarrow> int option \<Rightarrow> bool" where
  "same_below ps1 inc1 ps2 inc2 \<longleftrightarrow> (\<forall>R\<ge>0. inc_le inc1 R \<longleftrightarrow> inc_le inc2 R) \<and>
     (\<forall>r. r \<le> 2*D \<longrightarrow> \<not> inc_le inc1 (int r) \<longrightarrow>
        prefix_ball ps1 r = prefix_ball ps2 r \<and> prefix_weight mass ps1 r = prefix_weight mass ps2 r)"

lemma same_below_sym:
  assumes "same_below ps1 inc1 ps2 inc2" shows "same_below ps2 inc2 ps1 inc1"
proof -
  have i: "\<forall>R\<ge>0. inc_le inc1 R \<longleftrightarrow> inc_le inc2 R" using assms by (simp add: same_below_def)
  have "\<not> inc_le inc1 (int r)" if "\<not> inc_le inc2 (int r)" for r using i that by simp
  then show ?thesis using assms unfolding same_below_def by metis
qed

lemma read_same_decided:
  assumes S: "same_below ps1 inc1 ps2 inc2" and nm: "read_at T ps1 inc1 \<noteq> Side_More"
  shows "read_at T ps2 inc2 = read_at T ps1 inc1"
proof -
  let ?f = "\<lambda>i. prefix_weight mass ps1 (B.lrad i)" and ?g = "\<lambda>i. prefix_weight mass ps2 (B.lrad i)"
  have incs: "inc_le inc1 R \<longleftrightarrow> inc_le inc2 R" if "0 \<le> R" for R using S that by (simp add: same_below_def)
  have pre: "prefix_ball ps1 r = prefix_ball ps2 r \<and> prefix_weight mass ps1 r = prefix_weight mass ps2 r"
    if "r \<le> 2*D" "\<not> inc_le inc1 (int r)" for r using S that unfolding same_below_def by blast
  obtain y where gy: "choose_band L T B.bG ?f B.bN = Some y"
    and oky: "\<not> inc_le inc1 (int (B.lrad (block_end B.bG y)))"
    using nm by (auto simp: read_band_def split: option.splits if_splits)
  have ye: "block_end B.bG y \<le> B.bS"
  proof -
    have "block_of y < B.bN" using choose_band_parts[OF gy] by metis
    then show ?thesis unfolding block_end_def B.bS_def by (intro mult_le_mono2) simp
  qed
  have below: "prefix_ball ps1 r = prefix_ball ps2 r \<and> prefix_weight mass ps1 r = prefix_weight mass ps2 r"
    if r: "r \<le> B.lrad (block_end B.bG y)" for r
  proof -
    have r2: "r \<le> 2*D" using r B.lrad_le[OF ye] by linarith
    have "\<not> inc_le inc1 (int r)" using oky inc_le_mono[of inc1 "int r" "int (B.lrad (block_end B.bG y))"] r by auto
    then show ?thesis by (rule pre[OF r2])
  qed
  have same: "?g j = ?f j" if "j \<le> 4*B.bG*Suc (block_of y)" for j
    using below[OF B.lrad_mono[OF that[folded block_end_def]]] by simp
  have gz: "choose_band L T B.bG ?g B.bN = Some y" by (rule choose_band_local[OF gy same])
  have ok2: "\<not> inc_le inc2 (int (B.lrad (block_end B.bG y)))" using oky incs[of "int (B.lrad (block_end B.bG y))"] by simp
  show ?thesis
  proof (cases y)
    case (Heavy_Block k) then show ?thesis using gy gz oky ok2 by (simp add: read_band_def)
  next
    case (Light_Cut k i)
    note ki = choose_band_light[OF gy[unfolded Light_Cut]]
    have e: "block_end B.bG y = 4*B.bG*Suc k" by (simp add: block_end_def block_of_def Light_Cut)
    have i1: "i \<le> block_end B.bG y" "Suc i \<le> block_end B.bG y" "i + B.bG \<le> block_end B.bG y" using ki(4) e by simp_all
    have b1: "prefix_ball ps1 (B.lrad i) = prefix_ball ps2 (B.lrad i)"
      using below[OF B.lrad_mono[OF i1(1)]] by blast
    have b2: "prefix_ball ps1 (B.lrad (Suc i)) = prefix_ball ps2 (B.lrad (Suc i))"
      using below[OF B.lrad_mono[OF i1(2)]] by blast
    have w: "B.lrad i + B.lw \<le> B.lrad (block_end B.bG y)" using B.lrad_band[of i] B.lrad_mono[OF i1(3)] by linarith
    have b3: "prefix_ball ps1 (B.lrad i + B.lw) = prefix_ball ps2 (B.lrad i + B.lw)" using below[OF w] by blast
    have b4: "prefix_ball ps1 (B.lrad i - B.lw) = prefix_ball ps2 (B.lrad i - B.lw)" using below w by simp
    have bnd: "prefix_band ps1 (B.lrad i) B.lw = prefix_band ps2 (B.lrad i) B.lw"
      unfolding prefix_band_def using b3 b4 by simp
    show ?thesis using gy gz oky ok2 b1 b2 bnd by (simp add: read_band_def Light_Cut)
  qed
qed

lemma read_same:
  assumes "same_below ps1 inc1 ps2 inc2"
  shows "read_at T ps1 inc1 = read_at T ps2 inc2"
proof (cases "read_at T ps1 inc1 = Side_More")
  case True
  show ?thesis
  proof (rule ccontr)
    assume ne: "read_at T ps1 inc1 \<noteq> read_at T ps2 inc2"
    then have "read_at T ps2 inc2 \<noteq> Side_More" using True by simp
    then have "read_at T ps1 inc1 = read_at T ps2 inc2"
      by (rule read_same_decided[OF same_below_sym[OF assms]])
    then show False using ne by simp
  qed
next
  case False then show ?thesis using read_same_decided[OF assms False] by simp
qed

theorem read_any:
  assumes UV: "U \<subseteq> V" and s: "s \<in> U"
    and post: "bsearch.ball_post N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s (int (2*D)) bud ps inc"
    and lay: "\<forall>z. inc = Some z \<longrightarrow> bud < bsearch.layer_volume N (st out) (to out) (eid out) cst (\<lambda>v. v \<in> U) mass s z"
  shows "read_at T ps inc = read_at T (qrec out U s bud) (qcut out U s bud)"
proof -
  interpret Q: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF UV s])
  let ?qs = "qrec out U s bud" and ?cut = "qcut out U s bud"
  have postq: "Q.Q.ball_post bud ?qs ?cut" by (rule Q.budget_post(2))
  have layq: "\<forall>z. ?cut = Some z \<longrightarrow> bud < Q.Q.layer_volume z" by (rule Q.cutoff_layer)
  have incs: "\<forall>R\<ge>0. inc_le inc R \<longleftrightarrow> inc_le ?cut R"
    using Q.Q.inc_agree[OF post lay postq layq] by blast
  have dis1: "distinct (map snd ps)" using post unfolding Q.Q.ball_post_def by blast
  have dis2: "distinct (map snd ?qs)" using postq unfolding Q.Q.ball_post_def by blast
  have pre: "prefix_ball ps r = prefix_ball ?qs r \<and> prefix_weight mass ps r = prefix_weight mass ?qs r"
    if r: "r \<le> 2*D" and ok: "\<not> inc_le inc (int r)" for r
  proof -
    have ok2: "\<not> inc_le ?cut (int r)" using ok incs by simp
    have p1: "set (map snd (upto (int r) ps)) = oriented_ball E c U s out r" by (rule Q.completed_prefix[OF post r ok])
    have p2: "set (map snd (upto (int r) ?qs)) = oriented_ball E c U s out r" by (rule Q.completed_prefix[OF postq r ok2])
    show ?thesis unfolding prefix_ball_def prefix_weight_def
      using p1 p2 complete_prefix_count(2)[OF dis1 p1, of mass] complete_prefix_count(2)[OF dis2 p2, of mass] by simp
  qed
  have "same_below ps inc ?qs ?cut" unfolding same_below_def using incs pre by blast
  then show ?thesis by (rule read_same)
qed

end

end
