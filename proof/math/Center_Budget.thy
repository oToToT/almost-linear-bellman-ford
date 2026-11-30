section \<open>Budget accounting for the two-sided center search\<close>
theory Center_Budget imports Ball_Budget begin

text \<open>The schedule records the budget of the last round and the sum of
  visited budgets. A round can consult both directions, skip a direction
  already known to be heavy, or stop after accepting the first direction.\<close>

datatype center_decision = Finish outcome marks | Retry bool bool marks

context split_call
begin

definition center_round where
  "center_round h0 h1 b c B0 B1 m = (case (if h0 then (Heavy, [], m) else sh_light 0 B0 b c m) of
     (r0,p0,m1) \<Rightarrow> (case r0 of
       Light cn pn \<Rightarrow> Finish (Accept 0 (map snd (take cn p0)) (map snd (take pn p0))) m1
     | Fail \<Rightarrow> Finish Stuck m1
     | _ \<Rightarrow> (case (if h1 then (Heavy, [], m1) else sh_light 1 B1 b c m1) of (r1,p1,m2) \<Rightarrow>
          (case r1 of Light cn pn \<Rightarrow> Finish (Accept 1 (map snd (take cn p1)) (map snd (take pn p1))) m2
        | Fail \<Rightarrow> Finish Stuck m2
        | _ \<Rightarrow> (if (h0 \<or> r0=Heavy) \<and> (h1 \<or> r1=Heavy) then Finish BothHeavy m2
                  else Retry (h0 \<or> r0=Heavy) (h1 \<or> r1=Heavy) m2)))))"

lemma try_center_round:
  "try_center (Suc f) h0 h1 b c B0 B1 m = (case center_round h0 h1 b c B0 B1 m of
     Finish r z \<Rightarrow> (r,z) | Retry a k z \<Rightarrow> try_center f a k (min (2*b) T) c B0 B1 z)"
proof -
  obtain r0 p0 m1 where side0: "(if h0 then (Heavy,[],m) else sh_light 0 B0 b c m)=(r0,p0,m1)"
    by (cases "if h0 then (Heavy,[],m) else sh_light 0 B0 b c m")
  obtain r1 p1 m2 where side1: "(if h1 then (Heavy,[],m1) else sh_light 1 B1 b c m1)=(r1,p1,m2)"
    by (cases "if h1 then (Heavy,[],m1) else sh_light 1 B1 b c m1")
  show ?thesis by (cases r0; cases r1; simp only: try_center.simps center_round_def side0 side1 prod.case lresult.case; simp)
qed

fun center_schedule where
  "center_schedule 0 h0 h1 b c B0 B1 m = ((Stuck,m),b,0)"
| "center_schedule (Suc f) h0 h1 b c B0 B1 m =
    (case center_round h0 h1 b c B0 B1 m of Finish r z \<Rightarrow> ((r,z),b,b)
     | Retry a k z \<Rightarrow> (case center_schedule f a k (min (2*b) T) c B0 B1 z of
         (ans,finalb,spent) \<Rightarrow> (ans,finalb,b+spent)))"

lemma center_schedule_result:
  "fst (center_schedule f h0 h1 b c B0 B1 m)=try_center f h0 h1 b c B0 B1 m"
proof (induction f arbitrary: h0 h1 b m)
  case 0 then show ?case by simp
next
  case (Suc f)
  show ?case
  proof (cases "center_round h0 h1 b c B0 B1 m")
    case (Finish r z) then show ?thesis by (simp only: try_center_round center_schedule.simps center_decision.case fst_conv)
  next
    case (Retry a k z)
    obtain ans finalb spent where rec: "center_schedule f a k (min (2*b) T) c B0 B1 z=(ans,finalb,spent)"
      by (cases "center_schedule f a k (min (2*b) T) c B0 B1 z")
    show ?thesis using Suc.IH[of a k "min (2*b) T" z]
      by (simp only: try_center_round center_schedule.simps Retry center_decision.case rec prod.case fst_conv)
  qed
qed

lemma center_retry_progress:
  assumes c: "c<N" "c\<in>P" and vs: "distinct vs" "P\<subseteq>{..<N}" and T: "T\<le>2^L"
    and m: "marks_ok m" and retry: "center_round h0 h1 b c B0 B1 m=Retry a k z"
  shows "b<T" "marks_ok z"
proof -
  obtain r0 p0 m1 where side0: "(if h0 then (Heavy,[],m) else sh_light 0 B0 b c m)=(r0,p0,m1)"
    by (cases "if h0 then (Heavy,[],m) else sh_light 0 B0 b c m")
  obtain r1 p1 m2 where side1: "(if h1 then (Heavy,[],m1) else sh_light 1 B1 b c m1)=(r1,p1,m2)"
    by (cases "if h1 then (Heavy,[],m1) else sh_light 1 B1 b c m1")
  note left=side_step[OF m c vs T side0]
  note right=side_step[OF left(1) c vs T side1]
  have dec: "z=m2 \<and> (r0=Unfinished \<or> r1=Unfinished)"
    using retry[unfolded center_round_def, unfolded side0 prod.case side1]
    by (cases r0; cases r1; simp_all split: if_splits)
  show "b<T" using dec left(4) right(4) by force
  show "marks_ok z" using dec right(1) by simp
qed


lemma schedule_at_cap:
  assumes c: "c<N" "c\<in>P" and vs: "distinct vs" "P\<subseteq>{..<N}" and fit: "T\<le>2^L"
    and m: "marks_ok m" and run: "center_schedule f h0 h1 T c B0 B1 m=(ans,finalb,spent)"
  shows "finalb=T \<and> spent\<le>T"
proof (cases f)
  case 0 then show ?thesis using run by simp
next
  case (Suc j)
  show ?thesis
  proof (cases "center_round h0 h1 T c B0 B1 m")
    case (Finish r z) then show ?thesis using run by (simp add: Suc)
  next
    case Retry then show ?thesis using center_retry_progress(1)[OF c vs fit m Retry] by simp
  qed
qed

text \<open>Each visited budget pays for at most two sides. The last budget
  can be capped by the volume, so its predecessor can exceed half of it.\<close>

theorem center_schedule_budget:
  assumes c: "c<N" "c\<in>P" and vs: "distinct vs" "P\<subseteq>{..<N}" and fit: "T\<le>2^L"
  shows "marks_ok m \<Longrightarrow> b\<le>T \<Longrightarrow> center_schedule f h0 h1 b c B0 B1 m=(ans,finalb,spent)
    \<Longrightarrow> b\<le>finalb \<and> finalb\<le>T \<and> spent+b\<le>2*finalb+(if finalb=T then finalb else 0)"
proof (induction f arbitrary: h0 h1 b m ans finalb spent)
  case 0
  have eq: "finalb=b \<and> spent=0" using 0(3) by (simp only: center_schedule.simps prod.inject; blast)
  show ?case using 0(2) eq by (elim conjE; simp)
next
  case (Suc f)
  show ?case
  proof (cases "center_round h0 h1 b c B0 B1 m")
    case (Finish r z)
    have out: "finalb=b \<and> spent=b" using Suc.prems(3) by (simp_all only: center_schedule.simps Finish center_decision.case prod.inject; blast)
    show ?thesis using Suc.prems(2) out by (elim conjE; simp)
  next
    case (Retry a k z)
    have b: "b<T" and m: "marks_ok z" using center_retry_progress[OF c vs fit Suc.prems(1) Retry] by auto
    let ?next="min (2*b) T"
    obtain answer u w where rec: "center_schedule f a k ?next c B0 B1 z=(answer,u,w)"
      by (cases "center_schedule f a k ?next c B0 B1 z")
    have out: "finalb=u \<and> spent=b+w" using Suc.prems(3) by (simp_all only: center_schedule.simps Retry center_decision.case rec prod.case prod.inject; blast)
    have ih: "?next\<le>u \<and> u\<le>T \<and> w+?next\<le>2*u+(if u=T then u else 0)"
      by (rule Suc.IH[OF m _ rec]) simp
    show ?thesis
    proof (cases "2*b\<le>T")
      case True
      have dbl: "?next=2*b" by (rule min_absorb1[OF True])
      show ?thesis unfolding out[THEN conjunct1] out[THEN conjunct2]
        using ih[unfolded dbl] by (elim conjE; intro conjI; linarith)
    next
      case False then have cap: "?next=T" by simp
      have "u=T \<and> w\<le>T" by (rule schedule_at_cap[OF c vs fit m rec[unfolded cap]])
      then show ?thesis unfolding out[THEN conjunct1] out[THEN conjunct2]
        using b by (elim conjE; simp only: if_True; intro conjI; presburger)
    qed
  qed
qed

corollary center_two_side_budget:
  assumes c: "c<N" "c\<in>P" and vs: "distinct vs" "P\<subseteq>{..<N}" and fit: "T\<le>2^L"
    and m: "marks_ok m" "b\<le>T" and run: "center_schedule f h0 h1 b c B0 B1 m=(ans,finalb,spent)"
  shows "2*spent\<le>6*finalb"
proof -
  have "(if finalb=T then finalb else 0)\<le>finalb" by simp
  then show ?thesis using center_schedule_budget[OF c vs fit m run] by linarith
qed

end
end
