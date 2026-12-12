section \<open>Reading a trace for the block test\<close>
theory Band_Cursor
  imports Band_Budget "Mikan_Verified.Shell_Cursor"
begin

text \<open>A side of a center answers from the distance records of its search (\<open>read_band\<close>). The
  records are read with the verified shell cursor that the staged solver uses for peeling
  (\<open>Peel_Cursor\<close>). A first pass reads block ends until a block is heavy or light. In a light block
  the width condition of \<open>band_cut_test\<close> holds at every middle shell (\<open>light_block_cut\<close>), so a
  second pass, which restarts the cursor, reads shells until one is thin. A block end or a shell
  that fails its test holds a new record. Each pass therefore makes at most one test more than
  there are records (\<open>stream_choice_eq\<close>), and its cursor costs at most \<open>20q+14\<close> LLVM credits on
  \<open>q\<close> records (\<open>block_pass_cost\<close>, \<open>shell_pass_cost\<close>), however many blocks and shells \<open>L\<close>
  allows.\<close>

lemma light_block_cut:
  fixes s :: "nat \<Rightarrow> nat"
  assumes mono: "\<And>i j. i \<le> j \<Longrightarrow> s i \<le> s j" and light: "dy_block L T G s k"
    and i: "4*G*k+G \<le> i" "i < 4*G*k+3*G"
  shows "band_cut_test L T G s i \<longleftrightarrow> dy_shell L T s i"
proof -
  let ?a = "s (4*G*k)" and ?b = "s (4*G*Suc k)"
  have lo: "4*G*k \<le> i-G" using i(1) by arith
  have hi: "i+G \<le> 4*G*Suc k" using i(2) by simp
  have w1: "s (i+G) - s (i-G) \<le> ?b - s (i-G)" by (rule diff_le_mono[OF mono[OF hi]])
  have w2: "?b - s (i-G) \<le> ?b - ?a" by (rule diff_le_mono2[OF mono[OF lo]])
  have grow: "?b - ?a \<le> ?a * (deficit T ?b * G) div (12*L)" using light unfolding dy_block_def .
  have ai: "?a \<le> s i" by (rule mono) (use i(1) in arith)
  have ib: "s i \<le> ?b" by (rule mono) (use i(2) in simp)
  have "?a * (deficit T ?b * G) div (12*L) \<le> s i * (deficit T (s i) * G) div (12*L)"
  proof (cases "s i = 0")
    case True
    then show ?thesis using ai by simp
  next
    case False
    have "deficit T ?b \<le> deficit T (s i)" by (rule deficit_antimono) (use False ib in simp_all)
    then show ?thesis by (intro div_le_mono mult_le_mono ai mult_le_mono1)
  qed
  then have "s (i+G) - s (i-G) \<le> s i * (deficit T (s i) * G) div (12*L)" using w1 w2 grow by linarith
  then show ?thesis unfolding band_cut_test_def by blast
qed

lemma find_upt_cutoff:
  assumes first: "\<And>j. j < n \<Longrightarrow> P (a+j) \<Longrightarrow> (\<forall>i<j. \<not> P (a+i)) \<Longrightarrow> j < m"
  shows "List.find P [a..<a+n] = List.find P [a..<a+min n m]"
proof (cases "List.find P [a..<a+n]")
  case None
  then have "\<forall>x\<in>set [a..<a+n]. \<not> P x" by (simp add: find_None_iff)
  then have "\<forall>x\<in>set [a..<a+min n m]. \<not> P x" by auto
  then have "List.find P [a..<a+min n m] = None" by (simp only: find_None_iff) blast
  then show ?thesis using None by simp
next
  case (Some x)
  then obtain j where j: "j < n" "P (a+j)" "x = a+j" "\<forall>i<j. \<not> P (a+i)"
    unfolding find_Some_iff by auto
  have "j < m" by (rule first[OF j(1,2,4)])
  then have "List.find P [a..<a+min n m] = Some (a+j)" unfolding find_Some_iff
    by (intro exI[of _ j]) (use j in auto)
  then show ?thesis using Some j(3) by simp
qed

text \<open>What the reader computes: at most \<open>q+1\<close> block ends and, in a light block, at most \<open>q+1\<close>
  shells, testing only their growth.\<close>

definition stream_choice :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> band_choice option" where
  "stream_choice L T G s n q = Option.bind
     (List.find (\<lambda>k. (T+7) div 8 \<le> s (4*G*Suc k) \<or> dy_block L T G s k) [0..<min n (Suc q)])
     (\<lambda>k. if (T+7) div 8 \<le> s (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (dy_shell L T s) [4*G*k+G..<4*G*k+G+min (2*G) (Suc q)]))"

context shell_points
begin

context fixes rad :: "nat \<Rightarrow> nat" assumes radii: "mono rad"
begin

abbreviation "wt i \<equiv> prefix_weight mass points (rad i)"
abbreviation "ct i \<equiv> prefix_count (int (rad i))"

lemma wt_mono: "i \<le> j \<Longrightarrow> wt i \<le> wt j"
  by (rule prefix_weight_mono) (rule monoD[OF radii])

lemma ct_mono: "i \<le> j \<Longrightarrow> ct i \<le> ct j"
  by (rule count_mono) (simp add: monoD[OF radii])

lemma grows_advances:
  assumes grow: "wt i < wt j" and ij: "i \<le> j"
  shows "ct i < ct j"
proof -
  have "ct i \<noteq> ct j"
  proof
    assume "ct i = ct j"
    then have "wt i = wt j" by (simp only: prefix_weight_def radius_vol)
    then show False using grow by simp
  qed
  then show ?thesis using ct_mono[OF ij] by simp
qed

lemma failed_block_advances: "\<not> dy_block L T G wt k \<Longrightarrow> ct (4*G*k) < ct (4*G*Suc k)"
  by (rule grows_advances) (auto simp: dy_block_def)

lemma failed_blocks_prefix:
  assumes "\<And>k. k<h \<Longrightarrow> \<not> dy_block L T G wt k"
  shows "ct 0 + h \<le> ct (4*G*h)"
  using assms
proof (induction h)
  case 0 then show ?case by simp
next
  case (Suc h)
  have ih: "ct 0 + h \<le> ct (4*G*h)" using Suc by simp
  have "ct (4*G*h) < ct (4*G*Suc h)" by (rule failed_block_advances[where L=L and T=T]) (use Suc.prems in simp)
  then show ?case using ih by simp
qed

lemma failed_shell_advances: "\<not> dy_shell L T wt i \<Longrightarrow> ct i < ct (Suc i)"
  by (rule grows_advances) (auto simp: dy_shell_def)

lemma failed_shells_prefix:
  assumes "\<And>j. j<h \<Longrightarrow> \<not> dy_shell L T wt (a+j)"
  shows "ct a + h \<le> ct (a+h)"
  using assms
proof (induction h)
  case 0 then show ?case by simp
next
  case (Suc h)
  have ih: "ct a + h \<le> ct (a+h)" using Suc by simp
  have "ct (a+h) < ct (Suc (a+h))" by (rule failed_shell_advances[where L=L and T=T]) (use Suc.prems in simp)
  then show ?case using ih by simp
qed

abbreviation "block_hit L T G n \<equiv> List.find (\<lambda>k. (T+7) div 8 \<le> wt (4*G*Suc k) \<or> dy_block L T G wt k) [0..<n]"

lemma block_hit_bound:
  assumes "block_hit L T G n = Some k"
  shows "k \<le> q" "k < n" "(T+7) div 8 \<le> wt (4*G*Suc k) \<or> dy_block L T G wt k"
proof -
  have k: "k < n" "(T+7) div 8 \<le> wt (4*G*Suc k) \<or> dy_block L T G wt k" "\<forall>i<k. \<not> dy_block L T G wt i"
    using assms unfolding find_Some_iff by auto
  have "ct 0 + k \<le> ct (4*G*k)" by (rule failed_blocks_prefix) (use k(3) in blast)
  then show "k \<le> q" using count_bound[of "int (rad (4*G*k))"] by arith
  show "k < n" "(T+7) div 8 \<le> wt (4*G*Suc k) \<or> dy_block L T G wt k" using k by blast+
qed

lemma block_miss_bound:
  assumes "block_hit L T G n = None"
  shows "n \<le> q"
proof -
  have "\<forall>k<n. \<not> dy_block L T G wt k" using assms by (auto simp: find_None_iff)
  then have "ct 0 + n \<le> ct (4*G*n)" by (intro failed_blocks_prefix) blast
  then show ?thesis using count_bound[of "int (rad (4*G*n))"] by arith
qed

lemma light_shells:
  assumes light: "dy_block L T G wt k"
  shows "List.find (band_cut_test L T G wt) [4*G*k+G..<4*G*k+3*G] =
    List.find (dy_shell L T wt) [4*G*k+G..<4*G*k+G+min (2*G) (Suc q)]"
proof -
  let ?a = "4*G*k+G"
  have e: "4*G*k+3*G = ?a+2*G" by simp
  have "List.find (band_cut_test L T G wt) [?a..<?a+2*G] = List.find (dy_shell L T wt) [?a..<?a+2*G]"
    by (rule find_cong[OF refl], rule light_block_cut[OF wt_mono light]) auto
  also have "\<dots> = List.find (dy_shell L T wt) [?a..<?a+min (2*G) (Suc q)]"
  proof (rule find_upt_cutoff)
    fix j assume j: "j < 2*G" "dy_shell L T wt (?a+j)" "\<forall>i<j. \<not> dy_shell L T wt (?a+i)"
    have "ct ?a + j \<le> ct (?a+j)" by (rule failed_shells_prefix) (use j(3) in blast)
    then show "j < Suc q" using count_bound[of "int (rad (?a+j))"] by arith
  qed
  finally show ?thesis unfolding e .
qed

theorem stream_choice_eq: "choose_band L T G wt n = stream_choice L T G wt n q"
proof -
  let ?f = "\<lambda>k. (T+7) div 8 \<le> wt (4*G*Suc k) \<or> dy_block L T G wt k"
  let ?g = "\<lambda>k. if (T+7) div 8 \<le> wt (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (band_cut_test L T G wt) [4*G*k+G..<4*G*k+3*G])"
  let ?h = "\<lambda>k. if (T+7) div 8 \<le> wt (4*G*Suc k) then Some (Heavy_Block k)
       else map_option (Light_Cut k) (List.find (dy_shell L T wt) [4*G*k+G..<4*G*k+G+min (2*G) (Suc q)])"
  have c: "choose_band L T G wt n = Option.bind (List.find ?f [0..<n]) ?g" unfolding choose_band_def ..
  have sc: "stream_choice L T G wt n q = Option.bind (List.find ?f [0..<min n (Suc q)]) ?h" unfolding stream_choice_def ..
  have "List.find ?f [0..<0+n] = List.find ?f [0..<0+min n (Suc q)]"
  proof (rule find_upt_cutoff)
    fix j assume j: "j < n" "?f (0+j)" "\<forall>i<j. \<not> ?f (0+i)"
    have "\<And>i. i<j \<Longrightarrow> \<not> dy_block L T G wt i" using j(3) by simp
    then have "ct 0 + j \<le> ct (4*G*j)" by (rule failed_blocks_prefix)
    then show "j < Suc q" using count_bound[of "int (rad (4*G*j))"] by arith
  qed
  then have blocks: "List.find ?f [0..<n] = List.find ?f [0..<min n (Suc q)]" by (simp only: add_0)
  show ?thesis
  proof (cases "List.find ?f [0..<n]")
    case None
    then show ?thesis unfolding c sc blocks[symmetric] by (simp only: Option.bind.simps)
  next
    case (Some k)
    have f: "?f k" using block_hit_bound(3)[OF Some] .
    have gh: "?g k = ?h k"
    proof (cases "(T+7) div 8 \<le> wt (4*G*Suc k)")
      case True
      then show ?thesis by (simp only: if_True)
    next
      case False
      then have light: "dy_block L T G wt k" using f by blast
      show ?thesis by (simp only: if_not_P[OF False] light_shells[OF light])
    qed
    show ?thesis unfolding c sc blocks[symmetric] Some by (simp only: Option.bind.simps gh)
  qed
qed

text \<open>The first pass reads the block ends \<open>0, 4G, \<dots>\<close> up to the end of the chosen block, or all
  of them when no block qualifies.\<close>

definition block_reads :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "block_reads L T G n = (case block_hit L T G n of Some k \<Rightarrow> k+2 | None \<Rightarrow> Suc n)"

theorem block_pass_cost:
  "block_reads L T G n \<le> q+2"
  "(\<Sum>j\<leftarrow>[0..<block_reads L T G n]. Sum_any (the_acost (shell_cursor_cost
      (ct (4*G*j) - (if j=0 then 0 else ct (4*G*(j-1))))))) \<le> 20*q+14"
proof -
  let ?r = "block_reads L T G n"
  have m: "mono (\<lambda>j. int (rad (4*G*j)))" by (rule monoI) (simp add: monoD[OF radii])
  have bound: "?r \<le> q+2"
  proof (cases "block_hit L T G n")
    case None
    then show ?thesis using block_miss_bound[OF None] unfolding block_reads_def by simp
  next
    case (Some k)
    then show ?thesis using block_hit_bound(1)[OF Some] unfolding block_reads_def by simp
  qed
  show "?r \<le> q+2" by (rule bound)
  have pos: "?r \<noteq> 0" unfolding block_reads_def by (cases "block_hit L T G n") auto
  have eq: "(\<Sum>j\<leftarrow>[0..<?r]. Sum_any (the_acost (shell_cursor_cost
      (ct (4*G*j) - (if j=0 then 0 else ct (4*G*(j-1))))))) = 13*ct (4*G*(?r-1)) + 7*?r"
    using radii_cursor_credits[OF m, of ?r] pos by simp
  have a: "13*ct (4*G*(?r-1)) \<le> 13*q" using count_bound[of "int (rad (4*G*(?r-1)))"] by simp
  have b: "7*?r \<le> 7*(q+2)" using bound by simp
  show "(\<Sum>j\<leftarrow>[0..<?r]. Sum_any (the_acost (shell_cursor_cost
      (ct (4*G*j) - (if j=0 then 0 else ct (4*G*(j-1))))))) \<le> 20*q+14"
    unfolding eq using add_mono[OF a b] by simp
qed

text \<open>The second pass restarts the cursor and reads the shells from \<open>4Gk+G\<close> through the chosen
  shell and the one after it.\<close>

theorem shell_pass_cost:
  assumes hit: "choose_band L T G wt n = Some (Light_Cut k i)"
  shows "i - (4*G*k+G) \<le> q"
    "(\<Sum>j\<leftarrow>[0..<i-(4*G*k+G)+2]. Sum_any (the_acost (shell_cursor_cost
      (ct (4*G*k+G+j) - (if j=0 then 0 else ct (4*G*k+G+(j-1))))))) \<le> 20*q+14"
proof -
  let ?a = "4*G*k+G"
  obtain k' where k': "block_hit L T G n = Some k'"
    and rest: "(if (T+7) div 8 \<le> wt (4*G*Suc k') then Some (Heavy_Block k')
       else map_option (Light_Cut k') (List.find (band_cut_test L T G wt) [4*G*k'+G..<4*G*k'+3*G])) = Some (Light_Cut k i)"
    using hit unfolding choose_band_def by (cases "block_hit L T G n") auto
  have nh: "\<not> (T+7) div 8 \<le> wt (4*G*Suc k')" using rest by (cases "(T+7) div 8 \<le> wt (4*G*Suc k')") auto
  then have kk: "k' = k" and found: "List.find (band_cut_test L T G wt) [4*G*k+G..<4*G*k+3*G] = Some i"
    using rest by auto
  have light: "dy_block L T G wt k" using block_hit_bound(3)[OF k'] nh kk by blast
  have "List.find (dy_shell L T wt) [?a..<?a+min (2*G) (Suc q)] = Some i"
    using found light_shells[OF light] by simp
  then obtain j where j: "j < min (2*G) (Suc q)" "i = ?a+j"
    unfolding find_Some_iff by auto
  have jq: "j \<le> q" using j(1) by simp
  show "i - ?a \<le> q" using jq j(2) by simp
  have m: "mono (\<lambda>j. int (rad (?a+j)))" by (rule monoI) (simp add: monoD[OF radii])
  have eq: "(\<Sum>t\<leftarrow>[0..<i-?a+2]. Sum_any (the_acost (shell_cursor_cost
      (ct (?a+t) - (if t=0 then 0 else ct (?a+(t-1))))))) = 13*ct (?a+(i-?a+1)) + 7*(i-?a+2)"
    using radii_cursor_credits[OF m, of "i-?a+2"] by simp
  have a: "13*ct (?a+(i-?a+1)) \<le> 13*q" using count_bound[of "int (rad (?a+(i-?a+1)))"] by simp
  have b: "7*(i-?a+2) \<le> 7*(q+2)" using jq j(2) by simp
  show "(\<Sum>t\<leftarrow>[0..<i-?a+2]. Sum_any (the_acost (shell_cursor_cost
      (ct (?a+t) - (if t=0 then 0 else ct (?a+(t-1))))))) \<le> 20*q+14"
    unfolding eq using add_mono[OF a b] by simp
qed

end

end

text \<open>The light-cut radii of a band divider are monotone, so the reader applies to them.\<close>

lemma (in band_divider) lrad_mono: "mono lrad"
  unfolding lrad_def by (rule monoI) (intro div_le_mono mult_le_mono2)

end
