section \<open>Interrupted searches at the inherited residual radius\<close>
theory Budgeted_Trials imports Queue_Traces "Mikan_Math.Ball_Budget" begin

context ball_queue
begin

theorem queue_stopped_layer:
  assumes I: "binv b z" and run: "queue_search z=Some (lab',seen',h',pts',bud',Some k)"
  shows "b<layer_volume k"
proof -
  define P where "P z \<longleftrightarrow> binv b z \<or> (\<exists>k. snd(snd(snd(snd(snd z))))=Some k \<and> b<layer_volume k)" for z
  have step: "P (queue_step z)" if p: "P z" and live: "\<not>bdone z" for z
  proof -
    have sel: "P(select_queue z)" using p select_inv[of b z] by (cases z) (auto simp: P_def select_queue_def)
    obtain lab seen h ps bud inc where eq: "select_queue z=(lab,seen,h,ps,bud,inc)" by (cases "select_queue z")
    have active: "\<not>bdone (select_queue z)" using live by simp
    have ne: "h\<noteq>[]" and none: "inc=None" using active by (auto simp: eq bdone_def)
    have J: "binv b (lab,seen,h,ps,bud,None)" using sel by (simp add: eq none P_def)
    obtain a v where hk: "h!0=(a,v)" by (cases "h!0")
    show ?thesis
    proof (cases "a=lab!v")
      case False then show ?thesis using bstep_stale(1)[OF J ne hk] by (simp add: eq none P_def)
    next
      case hit: True
      show ?thesis
      proof (cases "bud<mass!v")
        case True then show ?thesis using stopped_layer[OF J ne hk hit True] bstep_stop(1)[OF J ne hk hit True] by (simp add: eq none P_def)
      next
        case False then show ?thesis using bstep_settle(1)[OF J ne hk hit] by (simp add: eq none P_def)
      qed
    qed
  qed
  have "P (lab',seen',h',pts',bud',Some k)" using run while_option_rule[where P=P] I step by (metis P_def)
  then show ?thesis by (simp add: P_def binv_def)
qed

end

lemma complete_prefix_count:
  assumes dist: "distinct(map snd ps)" and set: "set(map snd (upto r ps))=A"
  shows "length(upto r ps)=card A" "vol_pts mass (upto r ps)=sum ((!) mass) A"
proof -
  have prefix: "ps=upto r ps@dropWhile (\<lambda>(k,x). k\<le>r) ps" by (simp add: upto_def)
  have dis: "distinct(map snd (upto r ps))" using dist by (subst (asm) prefix; simp only: map_append distinct_append; blast)
  show "length(upto r ps)=card A" using distinct_card[OF dis] set by simp
  have eq: "vol_pts mass zs=sum_list(map ((!) mass) (map snd zs))" for zs by (induction zs) (auto simp: vol_pts_def)
  show "vol_pts mass (upto r ps)=sum ((!) mass) A" unfolding eq using sum_list_distinct_conv_sum_set[OF dis, of "(!) mass"] set by simp
qed

locale shell_prefixes =
  P: shells mass ps inc d S L T + F: shells mass qs None d S L T
  for mass ps inc d S L T qs +
  assumes matching: "\<And>j. j\<le>S \<Longrightarrow> \<not>inc_le inc (P.rad j) \<Longrightarrow>
    P.sz j=F.sz j \<and> P.cnt j=F.cnt j"
begin

lemma scan_agrees:
  "P.lsearch j\<noteq>Unfinished \<Longrightarrow> P.lsearch j=F.lsearch j"
proof (induction j rule: P.lsearch.induct)
  case (1 j)
  note p=P.lsearch.simps[of j] and f=F.lsearch.simps[of j]
  show ?case
  proof (cases "j\<le>S \<and> \<not>inc_le inc (P.rad j)")
    case False then show ?thesis using "1.prems" p f by (auto simp: inc_le_def split: if_splits)
  next
    case True
    have cur: "P.sz j=F.sz j" "P.cnt j=F.cnt j" using matching[of j] True by blast+
    have le: "P.rad (j-1)\<le>P.rad j" by (rule P.rad_mono) simp
    have pr: "j-1\<le>S" using True by arith
    have ok: "\<not>inc_le inc (P.rad (j-1))"
    proof
      assume "inc_le inc (P.rad (j-1))"
      then obtain k where a: "inc=Some k" "k\<le>P.rad(j-1)" unfolding inc_le_def by blast
      have seen: "inc_le inc (P.rad j)" unfolding inc_le_def by (rule exI[of _ k], rule conjI, rule a(1), rule order_trans[OF a(2) le])
      show False using seen True by blast
    qed
    have pred: "P.sz(j-1)=F.sz(j-1)" "P.cnt(j-1)=F.cnt(j-1)" using matching[OF pr ok] by blast+
    have same: "P.light_at j=F.light_at j" by (simp only: P.light_at_def F.light_at_def cur pred)
    have nS: "\<not>S<j" and nc: "\<not>inc_le inc (P.rad j)" using True by auto
    have nf: "\<not>inc_le None (F.rad j)" by (simp add: inc_le_def)
    have eqp: "P.lsearch j=(if P.light_at j then Light (P.cnt(j-1)) (P.cnt j) else if (T+7) div 8\<le>P.sz j then Heavy else P.lsearch(Suc j))"
      by (subst p) (simp only: nS nc if_False)
    have eqf: "F.lsearch j=(if P.light_at j then Light (P.cnt(j-1)) (P.cnt j) else if (T+7) div 8\<le>P.sz j then Heavy else F.lsearch(Suc j))"
      by (subst f) (simp only: nS nf if_False same cur pred)
    show ?thesis
    proof (cases "P.light_at j \<or> (T+7) div 8\<le>P.sz j")
      case True then show ?thesis by (simp only: eqp eqf; auto)
    next
      case False
      have n: "P.lsearch(Suc j)\<noteq>Unfinished" using "1.prems" False by (simp only: eqp; simp)
      have ih: "P.lsearch(Suc j)=F.lsearch(Suc j)" by (rule "1.IH"[OF nS nc _ _ n]) (use False in blast)+
      show ?thesis by (simp only: eqp eqf ih)
    qed
  qed
qed

end

context queue_view
begin

abbreviation "start b \<equiv> ((replicate N (0::int))[s:=0],(replicate N (0::nat))[s:=1],[(0::int,s)],[]::helem list,b,None::int option)"
definition settled where "settled b = the(Q.queue_search (start b))"
abbreviation "records b \<equiv> fst(snd(snd(snd(settled b))))"
abbreviation "cutoff b \<equiv> snd(snd(snd(snd(snd(settled b)))))"
abbreviation "scan b S L T \<equiv> shells.lsearch mass (records b) (cutoff b) (64*D) S L T 0"

lemma budget_post:
 "Q.queue_search(start b)=Some(settled b)" "Q.ball_post b (records b) (cutoff b)"
proof -
  have init: "Q.binv b (start b)" by (rule Q.binit) simp_all
  show "Q.queue_search(start b)=Some(settled b)" "Q.ball_post b (records b) (cutoff b)"
    using Q.queue_search_post[OF init degrees] unfolding settled_def by auto
qed

lemma budget_at_cap:
  assumes cap: "ovol\<le>b"
  shows "cutoff b=None"
proof -
  have init: "Q.binv b (start b)" by (rule Q.binit) simp_all
  have finite: "finite U" using finite_subset[OF region] by simp
  show ?thesis using Q.queue_search_complete[OF init degrees finite source _ cap] budget_post(1)[of b] by auto
qed

lemma match_full:
  "shell_prefixes mass (records b) (cutoff b) (64*D) S points"
proof
  interpret F: settled_balls E c U s outward D mass points by (rule points_correct(1))
  interpret P: shells mass "records b" "cutoff b" "64*D" S L T .
  interpret C: shells mass points None "64*D" S L T .
  fix j assume j: "j\<le>S" and ok: "\<not>inc_le (cutoff b) (P.rad j)"
  let ?r="D*j div S"
  have r: "P.rad j=int ?r" by (simp add: P.rad_def fraction_eq mult.assoc)
  have bound: "?r\<le>2*D" using div_le_mono[OF mult_le_mono2[OF j, of D], of S] by (cases "S=0") auto
  have p: "set(map snd (upto (int ?r) (records b)))=F.ball ?r" by (rule completed_prefix[OF budget_post(2) bound]) (use r ok in simp)
  have dis: "distinct(map snd (records b))" using budget_post(2)[of b, unfolded Q.ball_post_def] by blast
  note a=complete_prefix_count(1)[OF dis p] complete_prefix_count(2)[OF dis p, where mass=mass]
  note f=complete_prefix_count(1)[OF F.distinct F.prefix[OF bound]] complete_prefix_count(2)[OF F.distinct F.prefix[OF bound], where mass=mass]
  show "P.sz j=C.sz j \<and> P.cnt j=C.cnt j" by (simp only: P.sz_def C.sz_def P.cnt_def C.cnt_def r a f)
qed

abbreviation "full S L T \<equiv> shells.lsearch mass points None (64*D) S L T 0"

lemma full_post: "Q.ball_post ovol points None"
  using budget_post(2)[of ovol] budget_at_cap[OF order_refl] by (simp only: settled_def points_def)

theorem completed_trial:
  "scan b S L T\<noteq>Unfinished \<Longrightarrow> scan b S L T=full S L T"
  by (rule shell_prefixes.scan_agrees[OF match_full])

lemma matching_pads:
  assumes res: "scan b S L T=Light k l"
  shows "set(map snd (take k (records b)))=set(map snd (take k points))"
    "set(map snd (take l (records b)))=set(map snd (take l points))"
proof -
  interpret P: shells mass "records b" "cutoff b" "64*D" S L T .
  interpret F: shells mass points None "64*D" S L T .
  interpret C: shell_prefixes mass "records b" "cutoff b" "64*D" S L T points by (rule match_full)
  obtain j where j: "j\<le>S" "\<not>inc_le (cutoff b) (P.rad j)" "k=P.cnt(j-1)" "l=P.cnt j"
    using P.lsearch_light[OF res] by auto
  have parts: "set(map snd(take (P.cnt i) (records b)))=set(map snd(take (P.cnt i) points))" if le: "i\<le>j" for i
  proof -
    have cut: "\<not>inc_le (cutoff b) (P.rad i)" using P.rad_mono[OF le] j(2) unfolding inc_le_def by (metis order_trans)
    have i: "i\<le>S" using j le by simp
    have cnt: "P.cnt i=F.cnt i" using C.matching[OF i cut] by blast
    let ?r="D*i div S"
    have rad: "P.rad i=int ?r" by (simp add: P.rad_def fraction_eq mult.assoc)
    have bound: "?r\<le>2*D" using div_le_mono[OF mult_le_mono2[OF i, of D], of S] by (cases "S=0") auto
    have p: "set(map snd (upto (P.rad i) (records b)))=oriented_ball E c U s outward ?r"
      by (simp only: rad; rule completed_prefix[OF budget_post(2) bound]; use cut in \<open>simp only: rad; blast\<close>)
    have f: "set(map snd (upto (F.rad i) points))=oriented_ball E c U s outward ?r"
      by (simp only: rad; rule completed_prefix[OF full_post bound]; simp add: inc_le_def)
    have eq: "take (length(upto r xs)) xs=upto r xs" for r xs unfolding upto_def by (rule takeWhile_eq_take[symmetric])
    show ?thesis by (subst (2) cnt, simp only: P.cnt_def F.cnt_def eq p f)
  qed
  show "set(map snd (take k (records b)))=set(map snd (take k points))"
    unfolding j(3) by (rule parts) simp
  show "set(map snd (take l (records b)))=set(map snd (take l points))" unfolding j(4) by (rule parts[OF order_refl])
qed

theorem retry_below_pad:
  assumes scan: "scan b S L T=Unfinished" and final: "full S L T=Light k l" and S: "0<S"
  shows "b<vol_pts mass (take l points)"
proof -
  interpret P: shells mass "records b" "cutoff b" "64*D" S L T .
  interpret F: shells mass points None "64*D" S L T .
  interpret C: shell_prefixes mass "records b" "cutoff b" "64*D" S L T points by (rule match_full)
  obtain j where j: "j\<le>S" "F.light_at j" "l=F.cnt j" using F.lsearch_light[OF final] by auto
  have hit: "inc_le (cutoff b) (P.rad j)"
  proof (rule ccontr)
    assume ok: "\<not>inc_le (cutoff b) (P.rad j)"
    have pr: "j-1\<le>j" by simp
    have le: "P.rad (j-1)\<le>P.rad j" by (rule P.rad_mono[OF pr])
    have prev: "\<not>inc_le (cutoff b) (P.rad (j-1))" using ok le unfolding inc_le_def by (metis order_trans)
    have i: "j-1\<le>S" using j(1) by simp
    have light: "P.light_at j" using C.matching[OF j(1) ok] C.matching[OF i prev] j(2) by (simp only: P.light_at_def F.light_at_def; blast)
    show False using P.unfinished_before_light[OF scan zero_le j(1) light] ok by blast
  qed
  obtain a where cut: "cutoff b=Some a" "a\<le>P.rad j" using hit unfolding inc_le_def by blast
  have I: "Q.binv b (start b)" by (rule Q.binit) simp_all
  obtain lab seen h ps bud where z: "settled b=(lab,seen,h,ps,bud,Some a)" using cut(1) by (cases "settled b") auto
  have less: "b<Q.layer_volume a" by (rule Q.queue_stopped_layer[OF I]) (simp only: budget_post(1) z)
  have ru: "P.rad j=int(D*j div S)" by (simp add: P.rad_def fraction_eq mult.assoc)
  have rad: "0\<le>P.rad j" "P.rad j\<le>int(2*D)" using div_le_mono[OF mult_le_mono2[OF j(1), of D], of S] S by (simp_all add: ru)
  have larger: "Q.layer_volume a\<le>Q.layer_volume(P.rad j)" unfolding Q.layer_volume_def
    by (rule sum_mono2) (auto intro: finite_subset[of _ "{..<N}"] order_trans[OF _ enat_ord_simps(1)[THEN iffD2, OF nat_mono[OF cut(2)]]])
  have mass: "vol_pts mass (upto (F.rad j) points)=Q.layer_volume(F.rad j)"
    by (rule Q.complete_layer_volume[OF full_post rad]) (simp add: inc_le_def)
  have eq: "take l points=upto (F.rad j) points" unfolding j(3) F.cnt_def upto_def by (rule takeWhile_eq_take[symmetric])
  show ?thesis using less larger by (simp only: eq mass; arith)
qed

end

end
