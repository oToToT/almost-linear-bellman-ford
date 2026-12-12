section \<open>Charging an interrupted ball search to its distance layer\<close>
theory Ball_Budget
  imports Split_Model
begin

context shells
begin

lemma unfinished_before_light:
  assumes "lsearch i = Unfinished" "i \<le> j" "j \<le> S" "light_at j"
  shows "inc_le inc (rad j)"
  using assms
proof (induction i rule: lsearch.induct)
  case (1 i)
  show ?case
  proof (cases "inc_le inc (rad i)")
    case True then show ?thesis using rad_mono[OF "1.prems"(2)] by (auto simp: inc_le_def)
  next
    case False
    have step: "lsearch (Suc i) = Unfinished" "\<not> light_at i" "sz i < (T+7) div 8" "i \<le> S"
      using "1.prems" False lsearch.simps[of i] by (auto split: if_splits)
    then have "Suc i \<le> j" using "1.prems" by (cases "i=j") auto
    then show ?thesis using 1 False step by auto
  qed
qed

end

context bsearch
begin

definition layer_volume where
  "layer_volume r = sum ((!) mass) {v. v < N \<and> \<delta> v \<le> enat (nat r)}"

lemma stopped_layer:
  assumes I: "binv b (lab, seen, h, pts, bud, None)" and ne: "h \<noteq> []"
    and hk: "h ! 0 = (k,v)" and current: "k = lab ! v" and stop: "bud < mass ! v"
  shows "b < layer_volume k"
proof -
  let ?P = "set (map snd pts)"
  let ?Q = "{v. v < N \<and> \<delta> v \<le> enat (nat k)}"
  note F = binv_facts[OF I]
  note post = bstep_stop(2)[OF I ne hk current stop, unfolded ball_post_def]
  have finite: "finite ?Q" by (rule finite_subset[of _ "{..<N}"]) auto
  have mem: "(k,v) \<in> set h" using ne hk nth_mem[of 0 h] by auto
  have v: "v < N" "seen ! v = t" using F(5) mem by auto
  obtain p where p: "is_arc_walk A c p v" "walk_weight p = k" using current F(6) v by auto
  have vQ: "v \<in> ?Q" using \<delta>_le[OF p(1)] p(2) v by simp
  have fresh: "v \<notin> ?P" using current mem F(13) by (auto simp: bsettled_def)
  have incl: "?P \<subseteq> ?Q"
  proof
    fix x assume "x \<in> ?P"
    then obtain a where ax: "(a,x) \<in> set pts" by auto
    have d: "x < N" "\<delta> x = enat (nat a)" "a \<le> k" using post ax by auto
    then show "x \<in> ?Q" by simp
  qed
  have weight: "sum_list (map (\<lambda>(k,x). mass ! x) pts) = sum ((!) mass) ?P"
    proof -
    have "sum_list (map (\<lambda>(k,x). mass ! x) pts) = sum_list (map ((!) mass) (map snd pts))"
      by (induction pts) auto
    also have "\<dots> = sum ((!) mass) ?P" by (rule sum_list_distinct_conv_sum_set[OF F(12)])
    finally show ?thesis .
  qed
  have "sum ((!) mass) (insert v ?P) \<le> sum ((!) mass) ?Q"
    by (rule sum_mono2[OF finite]) (use vQ incl in auto)
  then show ?thesis using F(16) stop fresh weight by (simp add: layer_volume_def; linarith)
qed

lemma brun_layer:
  assumes I: "binv b s0" and run: "brun s0 = Some (lab',seen',h',pts',bud',Some k)"
  shows "b < layer_volume k"
proof -
  define P where "P s \<longleftrightarrow> binv b s \<or> (\<exists>r. snd (snd (snd (snd (snd s)))) = Some r \<and> b < layer_volume r)" for s
  have step: "P (bstep s)" if "P s" "\<not> bdone s" for s
  proof -
    obtain lab seen h pts bud inc where s: "s = (lab,seen,h,pts,bud,inc)" by (cases s)
    have inc: "inc = None" and ne: "h \<noteq> []" using that(2) by (auto simp: s bdone_def)
    have J: "binv b (lab,seen,h,pts,bud,None)" using that(1) by (simp add: P_def s inc)
    obtain a v where hk: "h ! 0 = (a,v)" by (cases "h ! 0")
    show ?thesis
    proof (cases "a = lab ! v")
      case False then show ?thesis using bstep_stale(1)[OF J ne hk] by (simp add: P_def s inc)
    next
      case True
      show ?thesis
      proof (cases "bud < mass ! v")
        case True with stopped_layer[OF J ne hk \<open>a = lab ! v\<close> True]
          bstep_stop(1)[OF J ne hk \<open>a = lab ! v\<close> True] show ?thesis by (simp add: P_def s inc)
      next
        case False then show ?thesis using bstep_settle(1)[OF J ne hk True] by (simp add: P_def s inc)
      qed
    qed
  qed
  have "P (lab',seen',h',pts',bud',Some k)" using run[unfolded brun_def]
    while_option_rule[where P=P] I step by (metis P_def)
  then show ?thesis by (simp add: P_def binv_def)
qed


lemma complete_layer_volume:
  assumes post: "ball_post b ps inc" and r: "0 \<le> r" "r \<le> cap" "\<not> inc_le inc r"
  shows "vol_pts mass (upto r ps) = layer_volume r"
proof -
  let ?Q = "{v. v < N \<and> \<delta> v \<le> enat (nat r)}"
  note p = post[unfolded ball_post_def]
  have eq: "set (upto r ps) = {p \<in> set ps. fst p \<le> r}" using p by (intro sorted_upto) simp
  have image: "set (map snd (upto r ps)) = ?Q"
  proof
    show "set (map snd (upto r ps)) \<subseteq> ?Q"
    proof
      fix v assume "v \<in> set (map snd (upto r ps))"
      then obtain k where k: "(k,v) \<in> set ps" "k \<le> r" using eq by auto
      have "v < N" "\<delta> v = enat (nat k)" using p k by auto
      then show "v \<in> ?Q" using k(2) by simp
    qed
    show "?Q \<subseteq> set (map snd (upto r ps))"
    proof
      fix v assume v: "v \<in> ?Q"
      then obtain d where d: "\<delta> v = enat d" "int d \<le> r" using r(1) by (cases "\<delta> v") auto
      have complete: "\<forall>K. inc = Some K \<longrightarrow> int d < K" using d(2) r(3) by (auto simp: inc_le_def)
      have dcap: "int d \<le> cap" using d r by linarith
      have reached: "\<forall>x<N. \<forall>d. \<delta> x = enat d \<longrightarrow> int d \<le> cap \<longrightarrow>
        (\<forall>K. inc = Some K \<longrightarrow> int d < K) \<longrightarrow> x \<in> image snd (set ps)" using p by (elim conjE) assumption
      have vN: "v < N" using v by simp
      have "v \<in> image snd (set ps)" using reached[rule_format, OF vN d(1) dcap complete[rule_format]] .
      then obtain k where k: "(k,v) \<in> set ps" by force
      have "0 \<le> k" "\<delta> v = enat (nat k)" using p k by auto
      then have "k = int d" using d(1) by simp
      then show "v \<in> set (map snd (upto r ps))" using k d(2) eq by force
    qed
  qed
  have prefix: "ps = upto r ps @ dropWhile (\<lambda>(k,x). k \<le> r) ps" by (simp add: upto_def)
  have distinct_ps: "distinct (map snd ps)" using p by blast
  have distinct: "distinct (map snd (upto r ps))" using distinct_ps
    by (subst (asm) prefix, simp only: map_append distinct_append)
  have "vol_pts mass xs = sum_list (map ((!) mass) (map snd xs))" for xs
    by (induction xs) (auto simp: vol_pts_def)
  then show ?thesis using sum_list_distinct_conv_sum_set[OF distinct, of "(!) mass"] image
    unfolding layer_volume_def by metis
qed

text \<open>All attempts at one center and side use the same distance function.
  A retry that ended unfinished spent less budget than the mass of the eventual pad.\<close>

theorem unfinished_budget_lt_pad:
  assumes prev: "binv b start" "brun start = Some (lab,seen,h,ps,bud,inc)"
    and old: "ball_post b ps inc" and new: "ball_post b' qs inc'"
    and scans: "shells.lsearch mass ps inc d S L T 0 = Unfinished"
       "shells.lsearch mass qs inc' d S L T 0 = Light cn pn"
    and cap: "int (d div 64) \<le> cap" and S: "0 < S"
  shows "b < vol_pts mass (take pn qs)"
proof -
  interpret P: shells mass ps inc d S L T .
  interpret Q: shells mass qs inc' d S L T .
  obtain j where j: "j \<le> S" "Q.light_at j" "\<not> inc_le inc' (Q.rad j)" "pn = Q.cnt j"
    using Q.lsearch_light[OF scans(2)] by auto
  have r: "0 \<le> Q.rad j" "Q.rad j \<le> cap"
  proof -
    have "d*j div (64*S) \<le> d*S div (64*S)" using j(1) by (intro div_le_mono) simp
    then show "Q.rad j \<le> cap" using cap S by (simp add: Q.rad_def fraction_eq)
    show "0 \<le> Q.rad j" by (simp add: Q.rad_def)
  qed
  have cut: "inc_le inc (Q.rad j)"
  proof (rule ccontr)
    assume ok: "\<not> inc_le inc (Q.rad j)"
    have same: "P.sz i = Q.sz i" if ij: "i \<le> j" for i
    proof -
      have mono: "Q.rad i \<le> Q.rad j" by (rule Q.rad_mono[OF ij])
      have ri: "0 \<le> Q.rad i" "Q.rad i \<le> cap" using mono r(2) by (simp_all add: Q.rad_def)
      have ok': "\<not> inc_le inc (Q.rad i)" "\<not> inc_le inc' (Q.rad i)" using mono ok j by (auto simp: inc_le_def)
      show ?thesis unfolding P.sz_def Q.sz_def
        using complete_layer_volume[OF old ri ok'(1)] complete_layer_volume[OF new ri ok'(2)] by simp
    qed
    have "P.light_at j" using j(2) same[of j] same[of "j-1"] by (simp add: P.light_at_def Q.light_at_def)
    then show False using P.unfinished_before_light[OF scans(1) _ j(1)] ok by simp
  qed
  obtain k where k: "inc = Some k" "k \<le> Q.rad j" using cut by (auto simp: inc_le_def)
  have less: "b < layer_volume k" by (rule brun_layer[OF prev(1) prev(2)[unfolded k(1)]])
  have "layer_volume k \<le> layer_volume (Q.rad j)"
  proof (unfold layer_volume_def, rule sum_mono2)
    show "finite {v. v < N \<and> \<delta> v \<le> enat (nat (Q.rad j))}" by (rule finite_subset[of _ "{..<N}"]) auto
    have "enat (nat k) \<le> enat (nat (Q.rad j))" using k(2) by simp
    then show "{v. v < N \<and> \<delta> v \<le> enat (nat k)} \<subseteq> {v. v < N \<and> \<delta> v \<le> enat (nat (Q.rad j))}"
      by (intro subsetI, simp only: mem_Collect_eq) (meson order_trans)
  qed simp
  moreover have "vol_pts mass (upto (Q.rad j) qs) = layer_volume (Q.rad j)" by (rule complete_layer_volume[OF new r j(3)])
  moreover have "take pn qs = upto (Q.rad j) qs" unfolding j(4) Q.cnt_def upto_def by (rule takeWhile_eq_take[symmetric])
  ultimately show ?thesis using less by (metis less_le_trans)
qed

end

context split_call
begin

corollary sh_light_retry_budget:
  assumes m: "marks_ok m" "marks_ok z" and c: "c < N"
    and old: "sh_light s banned b c m = (Unfinished,ps,m')"
    and new: "sh_light s banned b' c z = (Light cn pn,qs,z')"
  shows "b < vol_pts mass (take pn qs)"
proof -
  let ?ok = "\<lambda>u. u \<in> P \<and> u \<notin> banned"
  let ?cap = "int (d div 64)"
  obtain inc where bl: "ball s ?ok ?cap b c m = (m',ps,inc)"
    and sc: "shells.lsearch mass ps inc d S L T 0 = Unfinished"
    using old by (cases "ball s ?ok ?cap b c m") (simp add: sh_light_def)
  obtain inc' where bl': "ball s ?ok ?cap b' c z = (z',qs,inc')"
    and sc': "shells.lsearch mass qs inc' d S L T 0 = Light cn pn"
    using new by (cases "ball s ?ok ?cap b' c z") (simp add: sh_light_def)
  have cap: "0 \<le> ?cap" by simp
  obtain ls seen e where m0: "m = (ls,seen,e)" by (cases m)
  obtain marks t where epoch: "renew seen e = (marks,t)" by (cases "renew seen e")
  interpret B: bsearch N "sst s" "sto s" "seid s" cst ?ok mass c ?cap t
    by unfold_locales (use side_csr c cap in auto)
  let ?start = "(ls[c := 0], marks[c := t], [(0::int,c)], []::helem list, b, None::int option)"
  have fr: "length marks = N" "\<forall>v<N. marks ! v < t"
    using renew_fresh[of ls seen e] m(1) epoch by (simp_all add: m0)
  have init: "B.binv b ?start" by (rule B.binit) (use fr m(1) in \<open>auto simp: m0 marks_ok_def\<close>)
  obtain state where ran: "B.brun ?start = Some state" using B.brun_post[OF init side_deg] by blast
  obtain l' a' h' ps' u' i' where fields: "state = (l',a',h',ps',u',i')" by (cases state)
  note run = ran[unfolded fields]
  have output_eq: "ps' = ps" "i' = inc" using bl run epoch unfolding ball_def m0 by auto
  show ?thesis
    by (rule B.unfinished_budget_lt_pad[OF init run[unfolded output_eq] ball_call(2)[OF m(1) c cap bl]
      ball_call(2)[OF m(2) c cap bl'] sc sc']) (use S L in auto)
qed

end

end
