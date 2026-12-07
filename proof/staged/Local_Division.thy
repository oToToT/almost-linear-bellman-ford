section \<open>Collecting local residual cuts in two directions\<close>
theory Local_Division imports Fixed_Shells begin

datatype 'v local_trial = Heavy_Directions | Light_Direction bool "'v set" "'v set"
datatype 'v local_cover = Heavy_Center 'v | Light_Cover bool "'v set list"

fun join_pad where
  "join_pad out B (Light_Cover side xs) = Light_Cover side
     (if out=side then if out then B#xs else xs@[B] else xs)"
| "join_pad out B (Heavy_Center s) = Heavy_Center s"

fun collect_pads where
  "collect_pads volume P trial cs U W =
   (if 4*volume U\<le>3*volume P then Some(Light_Cover True [U])
    else if 4*volume W\<le>3*volume P then Some(Light_Cover False [W])
    else case cs of [] \<Rightarrow> None | s#ss \<Rightarrow>
      if s\<notin>U\<inter>W then collect_pads volume P trial ss U W else
      case trial U W s of Heavy_Directions \<Rightarrow> Some(Heavy_Center s)
       | Light_Direction out A B \<Rightarrow>
           map_option (join_pad out B) (if out then collect_pads volume P trial ss (U-A) W else collect_pads volume P trial ss U (W-A)))"

locale local_division = G: recursion V mass L
  for V :: "'v set" and mass L +
  fixes P :: "'v set" and E :: "('v\<times>'v) set" and c :: "'v\<Rightarrow>'v\<Rightarrow>int"
    and d w :: nat and trial :: "'v set\<Rightarrow>'v set\<Rightarrow>'v\<Rightarrow>'v local_trial"
    and heavy :: "'v\<Rightarrow>bool"
  assumes P: "P\<subseteq>V" and d: "1\<le>d"
    and two_heavy: "\<And>U W s. U\<subseteq>P \<Longrightarrow> W\<subseteq>P \<Longrightarrow> s\<in>U\<inter>W \<Longrightarrow> trial U W s=Heavy_Directions \<Longrightarrow> heavy s"
    and accepted: "\<And>U W s out A B. U\<subseteq>P \<Longrightarrow> W\<subseteq>P \<Longrightarrow> s\<in>U\<inter>W \<Longrightarrow> trial U W s=Light_Direction out A B \<Longrightarrow>
      s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A < (G.vol P+7) div 8 \<and>
      G.vol B-G.vol A \<le> fraction (G.vol A) (bits (G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c w U B (U-A) else padded_split E c w W (W-A) B)"
begin

definition collect where "collect = collect_pads G.vol P trial"

lemma collect_eqs[simp]:
  "collect cs U W =
   (if 4*G.vol U\<le>3*G.vol P then Some(Light_Cover True [U])
    else if 4*G.vol W\<le>3*G.vol P then Some(Light_Cover False [W])
    else case cs of [] \<Rightarrow> None | s#ss \<Rightarrow>
      if s\<notin>U\<inter>W then collect ss U W else
      case trial U W s of Heavy_Directions \<Rightarrow> Some(Heavy_Center s)
       | Light_Direction out A B \<Rightarrow>
           map_option (join_pad out B) (if out then collect ss (U-A) W else collect ss U (W-A)))"
  by (unfold collect_def; rule collect_pads.simps)

declare collect_eqs[simp del]

abbreviation "density_at_root \<equiv> (1+log 2 (G.vol P)/(12*real L))*(1+log 2 d/(96*real L))"
abbreviation "child_price A \<equiv> Phi L (G.vol A) d"

definition side_post where
  "side_post U xs \<longleftrightarrow> padded_refinement E c w U xs \<and>
    (\<forall>B\<in>set xs. B\<subseteq>U \<and> 8*G.vol B\<le>7*G.vol P) \<and>
    sum_list (map child_price xs) \<le> real (G.vol U)*density_at_root"

fun cover_post where
  "cover_post U W (Heavy_Center s) = (s\<in>P \<and> heavy s)"
| "cover_post U W (Light_Cover out xs) = side_post (if out then U else W) xs"

lemma side_base:
  assumes U: "U\<subseteq>P" and small: "4*G.vol U\<le>3*G.vol P"
  shows "side_post U [U]"
proof -
  have m: "G.vol U\<le>G.vol P" by (rule G.vol_mono[OF U P])
  have p: "child_price U\<le>real (G.vol U)*density_at_root"
    using Phi_le[where L="real L" and g="real (G.vol U)" and y="real (G.vol P)" and e="real d" and e'="real d"]
      G.L_pos m d G.nat_real_cases[of "G.vol U"] by (simp add: mult.assoc)
  show ?thesis using p small padded_refinement.leaf[of E c w U] by (simp add: side_post_def; arith)
qed

lemma side_add:
  assumes U: "U\<subseteq>P" and sub: "A\<subseteq>B" "B\<subseteq>U"
    and small: "G.vol A < (G.vol P+7) div 8"
    and thin: "G.vol B-G.vol A \<le> fraction (G.vol A) (bits (G.vol P div G.vol A)-1) (24*L)"
    and edge: "if out then padded_split E c w U B (U-A) else padded_split E c w U (U-A) B"
    and tail: "side_post (U-A) xs"
  shows "side_post U (if out then B#xs else xs@[B])"
proof -
  have bp: "B\<subseteq>P" using U sub by blast
  note p = G.pad_facts[OF sub(1) bp P small thin]
  have den: "0\<le>1+log 2 d/(96*real L)" using d G.L_pos by simp
  have budget: "child_price B\<le>real(G.vol A)*density_at_root"
    using mult_right_mono[OF p(1) den] by (simp only: Phi_def mult.assoc)
  have Uv: "G.vol A\<le>G.vol U" by (rule G.vol_mono) (use sub U P in blast)+
  have prev: "G.vol (U-A)=G.vol U-G.vol A" by (rule G.vol_diff) (use U sub P in blast)+
  have total: "child_price B+sum_list(map child_price xs)\<le>real(G.vol U)*density_at_root"
  proof -
    have "child_price B+sum_list(map child_price xs)\<le>
      real(G.vol A)*density_at_root+real(G.vol (U-A))*density_at_root"
      by (rule add_mono[OF budget]) (use tail in \<open>simp add: side_post_def\<close>)
    also have "\<dots>=real(G.vol U)*density_at_root" by (simp only: prev of_nat_diff[OF Uv] left_diff_distrib; simp)
    finally show ?thesis .
  qed
  have ref: "padded_refinement E c w (U-A) xs" using tail by (simp add: side_post_def)
  have inner: "\<forall>X\<in>set xs. X\<subseteq>U \<and> 8*G.vol X\<le>7*G.vol P" using tail unfolding side_post_def by blast
  show ?thesis
  proof (cases out)
    case True
    have cut: "padded_split E c w U B (U-A)" using edge True by simp
    have start: "padded_refinement E c w U ([B]@xs)" by (rule padded_refinement.split[OF cut padded_refinement.leaf ref])
    show ?thesis using start inner total sub p(2) by (simp add: True side_post_def)
  next
    case False
    have cut: "padded_split E c w U (U-A) B" using edge False by simp
    have start: "padded_refinement E c w U (xs@[B])" by (rule padded_refinement.split[OF cut ref padded_refinement.leaf])
    show ?thesis using start inner total sub p(2) by (simp add: False side_post_def add.commute)
  qed
qed

lemma common_center:
  assumes U: "U\<subseteq>P" "W\<subseteq>P" and size: "3*G.vol P<4*G.vol U" "3*G.vol P<4*G.vol W"
  shows "U\<inter>W\<noteq>{}"
proof
  assume disj: "U\<inter>W={}"
  have u: "U\<subseteq>V" and v: "W\<subseteq>V" using P U by blast+
  have "G.vol U + G.vol W = G.vol (U\<union>W)"
    unfolding G.vol_def by (rule sym, rule sum.union_disjoint[OF G.finite_sub[OF u] G.finite_sub[OF v] disj])
  also have "\<dots>\<le>G.vol P" by (rule G.vol_mono[OF _ P]) (use U in auto)
  finally show False using size by linarith
qed

theorem collect_correct:
  assumes U: "U\<subseteq>P" "W\<subseteq>P" and centers: "U\<inter>W\<subseteq>set cs"
  shows "\<exists>r. collect cs U W=Some r \<and> cover_post U W r"
  using U centers
proof (induction cs arbitrary: U W)
  case Nil
  show ?case using common_center[OF Nil.prems(1,2)] Nil.prems
    by (subst collect_eqs) (auto intro: side_base split: if_splits)
next
  case (Cons s ss)
  show ?case
  proof (cases "4*G.vol U\<le>3*G.vol P \<or> 4*G.vol W\<le>3*G.vol P")
    case True then show ?thesis using Cons.prems by (subst collect_eqs) (auto intro: side_base)
  next
    case False
    have step: "collect (s#ss) U W = (if s\<notin>U\<inter>W then collect ss U W else
      case trial U W s of Heavy_Directions \<Rightarrow> Some(Heavy_Center s) | Light_Direction out A B \<Rightarrow>
        map_option (join_pad out B) (if out then collect ss (U-A) W else collect ss U (W-A)))"
      by (subst collect_eqs) (use False in simp)
    show ?thesis
    proof (cases "s\<in>U\<inter>W")
      case False
      have rem: "U\<inter>W\<subseteq>set ss" using False Cons.prems(3) by auto
      show ?thesis using Cons.IH[OF Cons.prems(1,2) rem] by (simp only: step if_P[OF False])
    next
      case True
      show ?thesis
      proof (cases "trial U W s")
        case Heavy_Directions
        have h: "heavy s" by (rule two_heavy[OF Cons.prems(1,2) True Heavy_Directions])
        show ?thesis using True Cons.prems(1) h by (simp add: step Heavy_Directions; blast)
      next
        case cut: (Light_Direction out A B)
        note a = accepted[OF Cons.prems(1,2) True cut]
        let ?U = "if out then U-A else U" and ?W = "if out then W else W-A"
        have rem: "?U\<inter>?W\<subseteq>set ss" using Cons.prems(3) a by (auto split: if_splits)
        have subs: "?U\<subseteq>P" "?W\<subseteq>P" using Cons.prems by auto
        obtain r where rec: "collect ss ?U ?W=Some r" and ok: "cover_post ?U ?W r"
          using Cons.IH[OF subs rem] by blast
        have rs: "(if out then collect ss (U-A) W else collect ss U (W-A))=Some r" using rec by (cases out) simp_all
        have final: "cover_post U W (join_pad out B r)"
        proof (cases r)
          case (Heavy_Center u) then show ?thesis using ok by simp
        next
          case (Light_Cover side xs)
          have post: "side_post (if side then ?U else ?W) xs" using ok by (simp add: Light_Cover)
          show ?thesis
          proof (cases "side=out")
            case False then show ?thesis using post by (cases out; cases side) (simp_all add: Light_Cover)
          next
            case True
            have ups: "side_post (if out then U else W) (if out then B#xs else xs@[B])"
              by (rule side_add[where A=A]) (use post a True Cons.prems in \<open>auto split: if_splits\<close>)
            show ?thesis using ups True by (cases out) (simp_all add: Light_Cover)
          qed
        qed
        show ?thesis by (simp only: step if_not_P[OF not_not[THEN iffD2, OF True]] cut local_trial.case rs option.map; use final in blast)
      qed
    qed
  qed
qed

end
end
