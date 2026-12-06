section \<open>Using budgeted CSR trials in the residual divider\<close>
theory Budgeted_Divider imports Center_Doubling Residual_Price "ALBF_Math.Split_Budget" begin

fun decode_trial where
  "decode_trial ps Heavy=Large_Ball"
| "decode_trial ps (Light a b)=Cut_Ball (set(map snd (take a ps))) (set(map snd (take b ps)))"
| "decode_trial ps _=More_Points"

context queue_view
begin

definition read_side where "read_side S L T b=decode_trial (records b) (scan b S L T)"

lemma side_answer:
  assumes fit: "0<L" "T\<le>2^L" "0<S" "25*L*bits(L-1)\<le>S"
  defines "answer\<equiv>decode_trial points (full S L T)"
  shows "answer\<noteq>More_Points"
    "read_side S L T b\<noteq>More_Points \<Longrightarrow> read_side S L T b=answer"
    "ovol\<le>b \<Longrightarrow> read_side S L T b=answer"
    "read_side S L T b=More_Points \<Longrightarrow> answer=Cut_Ball A B \<Longrightarrow> b<sum ((!) mass) B"
proof -
  interpret F: settled_balls E c U s outward D mass points by (rule points_correct(1))
  have good: "full S L T=Heavy \<or> (\<exists>k l. full S L T=Light k l)" using F.light_or_heavy[OF fit] by blast
  show ok: "answer\<noteq>More_Points" using good by (auto simp: answer_def)
  have agree: "read_side S L T b=answer" if complete: "scan b S L T\<noteq>Unfinished"
  proof -
    have same: "scan b S L T=full S L T" by (rule completed_trial[OF complete])
    show ?thesis using good same matching_pads[where b=b and S=S and L=L and T=T]
      by (cases "scan b S L T") (auto simp only: answer_def read_side_def decode_trial.simps lresult.distinct)
  qed
  show "read_side S L T b\<noteq>More_Points \<Longrightarrow> read_side S L T b=answer" using agree by (cases "scan b S L T") (auto simp: read_side_def)
  show "ovol\<le>b \<Longrightarrow> read_side S L T b=answer"
  proof -
    assume cap: "ovol\<le>b"
    interpret P: shells mass "records b" None "64*D" S L T .
    have complete: "P.lsearch i\<noteq>Unfinished" for i by (induction i rule: P.lsearch.induct) (subst P.lsearch.simps, auto simp: inc_le_def)
    show ?thesis by (rule agree) (simp only: budget_at_cap[OF cap] complete; blast)
  qed
  assume retry: "read_side S L T b=More_Points" and cut: "answer=Cut_Ball A B"
  have unfinished: "scan b S L T=Unfinished" using agree retry ok by blast
  obtain k l where run: "full S L T=Light k l" and B: "B=set(map snd(take l points))" using good cut by (auto simp: answer_def)
  have less: "b<vol_pts mass (take l points)" by (rule retry_below_pad[OF unfinished run fit(3)])
  have dist: "distinct(map snd(take l points))" using F.distinct by (subst (asm) append_take_drop_id[of l points, symmetric]; simp only: map_append distinct_append; blast)
  have vol: "vol_pts mass xs=sum_list(map ((!) mass) (map snd xs))" for xs by (induction xs) (auto simp: vol_pts_def)
  show "b<sum ((!) mass) B" using less sum_list_distinct_conv_sum_set[OF dist, of "(!) mass"] by (simp only: B vol)
qed

end

context csr_regions
begin

abbreviation "side P out U s b \<equiv> queue_view.read_side N (st out) (to out) (eid out) cst U mass s D arrange divider.shells_limit L (G.vol P) b"
abbreviation "limit_answer P out U s \<equiv> case divider.core P out U s of None \<Rightarrow> Large_Ball | Some(A,B) \<Rightarrow> Cut_Ball A B"

lemma side_contract:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" and s: "s\<in>U"
  shows "side P out U s (G.vol P)=limit_answer P out U s"
    "side P out U s b\<noteq>More_Points \<Longrightarrow> side P out U s b=limit_answer P out U s"
    "side P out U s b=More_Points \<Longrightarrow> limit_answer P out U s=Cut_Ball A B \<Longrightarrow> b<G.vol B"
proof -
  interpret Q: queue_view N "st out" "to out" "eid out" cst U mass s D arrange E c out by (rule view[OF subset_trans[OF U P] s])
  interpret F: settled_balls E c U s out D mass "points out U s" by (rule Q.points_correct(1))
  have fit: "0<L" "G.vol P\<le>2^L" "0<divider.shells_limit" "25*L*bits(L-1)\<le>divider.shells_limit"
    using G.L_pos G.vol_le[OF P] by simp_all
  have valid: "Q.full divider.shells_limit L (G.vol P)=Heavy \<or> (\<exists>k l. Q.full divider.shells_limit L (G.vol P)=Light k l)"
    using F.light_or_heavy[OF fit] by blast
  have answer: "decode_trial (points out U s) (Q.full divider.shells_limit L (G.vol P))=limit_answer P out U s"
    using valid by (auto simp only: trace_cores_def lresult.case option.case decode_trial.simps prod.case)
  have cap: "Q.ovol\<le>G.vol P" using G.vol_mono[OF U P] unfolding G.vol_def .
  show "side P out U s (G.vol P)=limit_answer P out U s" by (rule Q.side_answer(3)[OF fit cap, unfolded answer])
  show "side P out U s b\<noteq>More_Points \<Longrightarrow> side P out U s b=limit_answer P out U s" by (rule Q.side_answer(2)[OF fit, unfolded answer])
  show "side P out U s b=More_Points \<Longrightarrow> limit_answer P out U s=Cut_Ball A B \<Longrightarrow> b<G.vol B"
    by (rule Q.side_answer(4)[OF fit, unfolded answer, folded G.vol_def])
qed

abbreviation "at_side P U W s out \<equiv> side P out (if out then U else W) s"

lemma budget_instance:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  shows "center_doubling (G.vol P) (at_side P U W s) G.vol"
proof
  show "0<G.vol P" using G.vol_pos[OF P] s U by force
  have sub: "(if out then U else W)\<subseteq>P" and elt: "s\<in>(if out then U else W)" for out using U s by simp_all
  have at: "at_side P U W s out (G.vol P)=limit_answer P out (if out then U else W) s" for out
    by (rule side_contract(1)[OF P sub elt])
  have agree: "at_side P U W s out b\<noteq>More_Points \<Longrightarrow> at_side P U W s out b=limit_answer P out (if out then U else W) s" for out b
    by (rule side_contract(2)[OF P sub elt])
  have retry: "at_side P U W s out b=More_Points \<Longrightarrow> limit_answer P out (if out then U else W) s=Cut_Ball A B \<Longrightarrow> b<G.vol B" for out b A B
    by (rule side_contract(3)[OF P sub elt])
  show "at_side P U W s out (G.vol P)\<noteq>More_Points" for out by (simp only: at; cases "divider.core P out (if out then U else W) s"; auto split: prod.splits)
  show "at_side P U W s out b=z \<Longrightarrow> z\<noteq>More_Points \<Longrightarrow> at_side P U W s out (G.vol P)=z" for out b z
    using agree[of out b] at[of out] by simp
  show "at_side P U W s out b=More_Points \<Longrightarrow> at_side P U W s out (G.vol P)=Cut_Ball A B \<Longrightarrow> b<G.vol B" for out b A B
    using retry[of out b A B] at[of out] by simp
  fix out A B assume cut: "at_side P U W s out (G.vol P)=Cut_Ball A B"
  have core: "divider.core P out (if out then U else W) s=Some(A,B)" using cut at[of out] by (auto split: option.splits prod.splits)
  have inc: "s\<in>A" "A\<subseteq>B" "B\<subseteq>(if out then U else W)" using divider.direction[OF sub[of out] P elt[of out], of out] by (simp_all only: core option.case prod.case; blast)+
  show "1\<le>G.vol B" by (rule G.vol_pos) (use inc sub[of out] P in blast)+
qed

definition budget_run where "budget_run P U W s = center_doubling.run (G.vol P) (at_side P U W s) (Suc(bits(G.vol P))) 1"
definition chosen where "chosen P U W s=the(fst(budget_run P U W s))"
abbreviation "spent P U W s \<equiv> snd(snd(budget_run P U W s))"

lemma measured_trial:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  shows "spent P U W s\<le>6*G.vol P"
    "chosen P U W s=Light_Direction out A B \<Longrightarrow> spent P U W s\<le>12*G.vol B"
    "chosen P U W s=Light_Direction out A B \<Longrightarrow> divider.core P out (if out then U else W) s=Some(A,B)"
    "chosen P U W s=Heavy_Directions \<Longrightarrow> divider.core P True U s=None \<and> divider.core P False W s=None"
proof -
  interpret C: center_doubling "G.vol P" "at_side P U W s" G.vol by (rule budget_instance[OF P U s])
  obtain r b n where run: "budget_run P U W s=(Some r,b,n)" and hit: "C.result b=Some r"
    and bill: "n\<le>6*G.vol P" "\<forall>out A B. r=Light_Direction out A B \<longrightarrow> n\<le>12*G.vol B"
    using C.budgeted_center unfolding budget_run_def by blast
  show "spent P U W s\<le>6*G.vol P" "chosen P U W s=Light_Direction out A B \<Longrightarrow> spent P U W s\<le>12*G.vol B"
    using bill by (simp_all only: run fst_conv snd_conv option.sel chosen_def; blast)+
  have sub: "(if out then U else W)\<subseteq>P" and elt: "s\<in>(if out then U else W)" for out using U s by simp_all
  have light: "at_side P U W s out (G.vol P)=Cut_Ball A B" if "chosen P U W s=Light_Direction out A B"
    using C.valid_answer(2)[of b out A B] hit that by (simp add: chosen_def run)
  show "chosen P U W s=Light_Direction out A B \<Longrightarrow> divider.core P out (if out then U else W) s=Some(A,B)"
    using side_contract(1)[OF P sub[of out] elt[of out], of out] light by (auto split: option.splits prod.splits)
  have heavy: "at_side P U W s True (G.vol P)=Large_Ball \<and> at_side P U W s False (G.vol P)=Large_Ball" if "chosen P U W s=Heavy_Directions"
    using C.valid_answer(1)[of b] hit that by (simp add: chosen_def run)
  show "chosen P U W s=Heavy_Directions \<Longrightarrow> divider.core P True U s=None \<and> divider.core P False W s=None"
    using side_contract(1)[OF P U(1) _ , of s True] side_contract(1)[OF P U(2) _, of s False] heavy s by (auto split: option.splits prod.splits)
qed

lemma budgeted_collector:
  assumes P: "P\<subseteq>V"
  shows "local_division V ((!) mass) L P E c d divider.width (chosen P) (divider.large_balls P)"
proof
  show "P\<subseteq>V" by (rule P)
  show "1\<le>d" using diam by arith
  fix U W s assume U: "U\<subseteq>P" and W: "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  have u: "s\<in>U" "s\<in>W" using s by auto
  show "chosen P U W s=Heavy_Directions \<Longrightarrow> divider.large_balls P s"
  proof -
    assume h: "chosen P U W s=Heavy_Directions"
    have a: "divider.core P True U s=None" "divider.core P False W s=None" using measured_trial(4)[OF P U W s h] by blast+
    have o: "G.vol P\<le>8*G.vol(divider.ball P s True)" using divider.direction[OF U P u(1), of True] by (simp only: a(1) option.case)
    have i: "G.vol P\<le>8*G.vol(divider.ball P s False)" using divider.direction[OF W P u(2), of False] by (simp only: a(2) option.case)
    show "divider.large_balls P s" using o i by (intro allI, rename_tac out, case_tac out) auto
  qed
  fix out A B
  assume pick: "chosen P U W s=Light_Direction out A B"
  let ?side="if out then U else W"
  have sub: "?side\<subseteq>P" and elt: "s\<in>?side" using U W s by auto
  have cut: "divider.core P out ?side s=Some(A,B)" by (rule measured_trial(3)[OF P U W s pick])
  show "s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>?side \<and> G.vol A<(G.vol P+7) div 8 \<and>
    G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
    (if out then padded_split E c divider.width U B (U-A) else padded_split E c divider.width W (W-A) B)"
    using divider.direction[OF sub P elt, of out] by (simp only: cut option.case prod.case; cases out; simp)
qed

abbreviation "budgeted_parts \<equiv> divider.from_trials chosen"
lemmas budgeted_residual = divider.residual_contract_by[where test=chosen, OF _ budgeted_collector]

text \<open>Count both budget allowances at every attempted center, even
  when the first direction already returns a cut. Discarded cuts on the
  losing side also consume their allowance.\<close>

fun search_allowance where
  "search_allowance P cs U W =
    (if 4*G.vol U\<le>3*G.vol P \<or> 4*G.vol W\<le>3*G.vol P then 0
     else case cs of [] \<Rightarrow> 0 | s#ss \<Rightarrow>
       if s\<notin>U\<inter>W then search_allowance P ss U W
       else spent P U W s+(case chosen P U W s of Heavy_Directions \<Rightarrow> 2*G.vol P
        | Light_Direction out A B \<Rightarrow> (if out then search_allowance P ss (U-A) W else search_allowance P ss U (W-A))))"

declare search_allowance.simps[simp del]

lemma search_allowance_bound:
  assumes P: "P\<subseteq>V" and U: "U\<subseteq>P" "W\<subseteq>P"
  shows "search_allowance P cs U W \<le>13*(G.vol U+G.vol W)+8*G.vol P"
  using U
proof (induction cs arbitrary: U W)
  case Nil then show ?case by (subst search_allowance.simps) simp
next
  case (Cons s cs)
  show ?case
  proof (cases "4*G.vol U\<le>3*G.vol P \<or> 4*G.vol W\<le>3*G.vol P")
    case True then show ?thesis by (subst search_allowance.simps) simp
  next
    case cont: False
    show ?thesis
    proof (cases "s\<in>U\<inter>W")
      case False
      show ?thesis by (subst search_allowance.simps, simp only: cont if_False list.case if_P[OF False], rule Cons.IH[OF Cons.prems])
    next
      case s: True
      note spent=measured_trial[OF P Cons.prems s]
      show ?thesis
      proof (cases "chosen P U W s")
        case Heavy_Directions then show ?thesis using spent(1) s cont by (subst search_allowance.simps) (simp; arith)
      next
        case cut: (Light_Direction out A B)
        interpret C: local_division V "(!) mass" L P E c d divider.width "chosen P" "divider.large_balls P"
          by (rule budgeted_collector[OF P])
        note a=C.accepted[OF Cons.prems s cut]
        let ?side="if out then U else W"
        have sub: "A\<subseteq>?side" "?side\<subseteq>V" using a Cons.prems P by (auto split: if_splits)
        have gain: "24*G.vol B\<le>25*G.vol A" by (rule integer_light_pad[OF G.vol_le[OF P] G.L_pos]) (use a in blast)
        have budget: "spent P U W s\<le>13*G.vol A" using spent(2)[OF cut] gain by linarith
        have diff: "G.vol (?side-A)=G.vol ?side-G.vol A" by (rule G.vol_diff[OF sub])
        have le: "G.vol A\<le>G.vol ?side" by (rule G.vol_mono[OF sub])
        have lt: "U-A\<subseteq>P" "W-A\<subseteq>P" using Cons.prems by auto
        note lo=Cons.IH[OF lt(1) Cons.prems(2)] and hi=Cons.IH[OF Cons.prems(1) lt(2)]
        have balance: "G.vol(?side-A)+G.vol A=G.vol ?side" using diff le by arith
        have eq: "search_allowance P (s#cs) U W=spent P U W s+
          (if out then search_allowance P cs (U-A) W else search_allowance P cs U (W-A))"
          by (subst search_allowance.simps) (simp only: if_not_P[OF cont] list.case s not_True_eq_False if_False cut local_trial.case)
        show ?thesis
        proof (cases out)
          case True
          have bal: "G.vol(U-A)+G.vol A=G.vol U" using balance by (simp only: True if_True)
          have rec: "spent P U W s+search_allowance P cs (U-A) W\<le>13*(G.vol U+G.vol W)+8*G.vol P"
            using add_mono[OF budget lo] by (simp only: bal[symmetric] distrib_left add_ac)
          show ?thesis by (subst eq, simp only: True if_True, rule rec)
        next
          case False
          have bal: "G.vol(W-A)+G.vol A=G.vol W" using balance by (simp only: False if_False)
          have rec: "spent P U W s+search_allowance P cs U (W-A)\<le>13*(G.vol U+G.vol W)+8*G.vol P"
            using add_mono[OF budget hi] by (simp only: bal[symmetric] distrib_left add_ac)
          show ?thesis by (subst eq, simp only: False if_False, rule rec)
        qed
      qed
    qed
  qed
qed

corollary full_division_allowance:
  "P\<subseteq>V \<Longrightarrow> search_allowance P (sorted_list_of_set P) P P\<le>34*G.vol P"
  using search_allowance_bound[where cs="sorted_list_of_set P" and P=P and U=P and W=P] by simp

abbreviation "local_allowance P \<equiv> search_allowance P (sorted_list_of_set P) P P"

theorem residual_search_allowance:
  assumes X: "X\<subseteq>V" and R: "R\<subseteq>X"
  fixes tau :: nat
  defines "tr\<equiv>residual_division.divide_residual X G.vol tau budgeted_parts (8*tau) R None"
  shows "real(expanded_work local_allowance tr)\<le>34*real(8*tau)*(143/128)*real(G.vol R)"
proof -
  interpret C: residual_division X G.vol tau divider.width E c "directed_balls.compact_at (walk_radius E c X) D" budgeted_parts
    by (rule budgeted_residual[OF X])
  have cost: "expanded_work local_allowance (C.divide_residual k A q)\<le>34*expanded_work G.vol (C.divide_residual k A q)"
    if A: "A\<subseteq>X" for k A q
    using A
  proof (induction k arbitrary: A q)
    case 0 then show ?case by simp
  next
    case (Suc k)
    show ?case
    proof (cases "q\<noteq>None \<or> 2^tau*G.vol A\<le>G.vol X")
      case True then show ?thesis by simp
    next
      case False
      have big: "G.vol X<2^tau*G.vol A" using False by simp
      let ?w="\<lambda>p. expanded_work local_allowance (C.divide_residual k (fst p) (snd p))"
      let ?m="\<lambda>p. expanded_work G.vol (C.divide_residual k (fst p) (snd p))"
      have inc: "fst p\<subseteq>X" if "p\<in>set(budgeted_parts A)" for p
        using C.sub[OF Suc.prems big] that Suc.prems by (cases p) auto
      have le: "sum_list(map ?w (budgeted_parts A))\<le>sum_list(map (\<lambda>p. 34*?m p) (budgeted_parts A))"
        by (rule sum_list_mono) (use Suc.IH inc in auto)
      note root=full_division_allowance[OF subset_trans[OF Suc.prems X]]
      show ?thesis using add_mono[OF root le] False by (simp only: C.divide_residual.simps False if_False expanded_work.simps
        map_map comp_def case_prod_unfold sum_list_const_mult distrib_left; simp)
    qed
  qed
  have int_bound: "expanded_work local_allowance tr\<le>34*expanded_work G.vol tr"
    unfolding tr_def by (rule cost[OF R])
  have a: "real(expanded_work local_allowance tr)\<le>34*real(expanded_work G.vol tr)"
    using of_nat_mono[OF int_bound, where 'a=real] by (simp only: tr_def of_nat_mult of_nat_numeral)
  have w: "real(expanded_work G.vol tr)\<le>real(8*tau)*(143/128)*real(G.vol R)"
    unfolding tr_def by (rule divider.computed_frontier_price(3)[where test=chosen, OF X R budgeted_collector])
  show ?thesis using a mult_left_mono[OF w, of 34] by (simp only: mult.assoc; linarith)
qed

end

end
