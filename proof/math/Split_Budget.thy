section \<open>Charging center searches to their accepted cores\<close>
theory Split_Budget imports Center_Budget Split_Valid begin

context split_call
begin

lemma center_accept_open:
  assumes res: "center_round h0 h1 b c B0 B1 m = Finish (Accept s core pad) z"
  shows "\<not> (if s=0 then h0 else h1)"
proof -
  obtain r0 p0 m1 where e0: "(if h0 then (Heavy,[],m) else sh_light 0 B0 b c m)=(r0,p0,m1)"
    by (cases "if h0 then (Heavy,[],m) else sh_light 0 B0 b c m")
  obtain r1 p1 m2 where e1: "(if h1 then (Heavy,[],m1) else sh_light 1 B1 b c m1)=(r1,p1,m2)"
    by (cases "if h1 then (Heavy,[],m1) else sh_light 1 B1 b c m1")
  have flags: "h0 \<Longrightarrow> r0=Heavy" "h1 \<Longrightarrow> r1=Heavy" using e0 e1 by auto
  show ?thesis using res[unfolded center_round_def e0 prod.case e1] flags
    by (cases r0; cases r1; auto split: if_splits)
qed

lemma center_retry_side:
  assumes m: "marks_ok m" and c: "c<N" and fit: "T\<le>2^L"
    and retry: "center_round h0 h1 b c B0 B1 m = Retry a k z"
    and side: "s=0 \<or> s=1" and active: "\<not>(if s=0 then a else k)"
  shows "\<not>(if s=0 then h0 else h1) \<and> (\<exists>ps u v. marks_ok u \<and>
     sh_light s (if s=0 then B0 else B1) b c u = (Unfinished,ps,v))"
proof -
  obtain r0 p0 m1 where e0: "(if h0 then (Heavy,[],m) else sh_light 0 B0 b c m)=(r0,p0,m1)"
    by (cases "if h0 then (Heavy,[],m) else sh_light 0 B0 b c m")
  obtain r1 p1 m2 where e1: "(if h1 then (Heavy,[],m1) else sh_light 1 B1 b c m1)=(r1,p1,m2)"
    by (cases "if h1 then (Heavy,[],m1) else sh_light 1 B1 b c m1")
  have m1: "marks_ok m1" using e0 sh_light_props(1)[OF m c fit] m by (cases h0) auto
  have flags: "a=(h0 \<or> r0=Heavy) \<and> k=(h1 \<or> r1=Heavy) \<and>
       (r0=Unfinished \<or> r0=Heavy) \<and> (r1=Unfinished \<or> r1=Heavy)"
    using retry[unfolded center_round_def e0 prod.case e1] by (cases r0; cases r1; auto split: if_splits)
  show ?thesis
  proof (cases "s=0")
    case True
    then have "\<not>h0" "r0=Unfinished" using flags active by auto
    then show ?thesis using e0 m True by (intro conjI; (intro exI[of _ p0] exI[of _ m] exI[of _ m1])?; simp)
  next
    case False
    then have "s=1" "\<not>h1" "r1=Unfinished" using flags active side by auto
    then show ?thesis using e1 m1 by (intro conjI; (intro exI[of _ p1] exI[of _ m1] exI[of _ m2])?; simp)
  qed
qed


lemma center_final_pad:
  assumes c: "c<N" "c\<in>P" and vs: "distinct vs" "P\<subseteq>{..<N}" and fit: "T\<le>2^L"
  shows "marks_ok m \<Longrightarrow> center_schedule f h0 h1 b c B0 B1 m=((Accept s core pad,z'),finalb,spent)
    \<Longrightarrow> \<not>(if s=0 then h0 else h1) \<and> (finalb=b \<or> finalb\<le>2*vol pad)"
proof (induction f arbitrary: h0 h1 b m finalb spent)
  case 0 then show ?case by simp
next
  case (Suc f)
  show ?case
  proof (cases "center_round h0 h1 b c B0 B1 m")
    case (Finish r z)
    have eq: "r=Accept s core pad \<and> finalb=b" using Suc.prems(2)
      by (simp only: center_schedule.simps Finish center_decision.case prod.inject; blast)
    show ?thesis using center_accept_open[OF Finish[unfolded eq[THEN conjunct1]]] eq by blast
  next
    case (Retry a k z)
    let ?b="min (2*b) T"
    have mz: "marks_ok z" by (rule center_retry_progress(2)[OF c vs fit Suc.prems(1) Retry])
    obtain answer u w where rec: "center_schedule f a k ?b c B0 B1 z=(answer,u,w)"
      by (cases "center_schedule f a k ?b c B0 B1 z")
    have eq: "answer=(Accept s core pad,z') \<and> u=finalb" using Suc.prems(2)
      by (simp only: center_schedule.simps Retry center_decision.case rec prod.case prod.inject; blast)
    note run=rec[unfolded eq[THEN conjunct1] eq[THEN conjunct2]]
    note ih=Suc.IH[OF mz run]
    have accept: "try_center f a k ?b c B0 B1 z=(Accept s core pad,z')"
      using center_schedule_result[of f a k ?b c B0 B1 z] run by (simp only: fst_conv)
    obtain b' cn pn qs m0 where new: "marks_ok m0" "s=0 \<or> s=1"
      "sh_light s (if s=0 then B0 else B1) b' c m0=(Light cn pn,qs,z')" "pad=map snd (take pn qs)"
      using try_accept[OF c vs fit mz accept] by blast
    note old=center_retry_side[OF Suc.prems(1) c(1) fit Retry new(2) ih[THEN conjunct1]]
    obtain ps y v where prev: "marks_ok y" "sh_light s (if s=0 then B0 else B1) b c y=(Unfinished,ps,v)"
      using old by blast
    have "b<vol_pts mass (take pn qs)" by (rule sh_light_retry_budget[OF prev(1) new(1) c(1) prev(2) new(3)])
    moreover have "vol pad=vol_pts mass (take pn qs)" unfolding new(4)
      by (simp add: vol_def vol_pts_def case_prod_unfold comp_def)
    ultimately have "?b\<le>2*vol pad" by linarith
    then show ?thesis using ih old by auto
  qed
qed

end

lemma integer_light_pad:
  fixes T L core pad :: nat
  assumes fit: "T\<le>2^L" "1\<le>L"
    and gain: "pad-core \<le> fraction core (bits (T div core)-1) (24*L)"
  shows "24*pad\<le>25*core"
proof -
  let ?q="T div core"
  have exp: "bits ?q-1\<le>L"
  proof (cases "?q=0")
    case True then show ?thesis by simp
  next
    case False
    have "(2::nat)^(bits ?q-1)\<le>?q" by (rule two_power_bits_le) (use False in simp)
    also have "\<dots>\<le>T" by simp
    also have "\<dots>\<le>2^L" by (rule fit)
    finally show ?thesis by simp
  qed
  have num: "core*(bits ?q-1)\<le>core*L" by (rule mult_left_mono[OF exp]) simp
  have "(pad-core)*(24*L)\<le>(core*(bits ?q-1) div (24*L))*(24*L)"
    by (rule mult_right_mono[OF gain[unfolded fraction_eq]]) simp
  also have "\<dots>\<le>core*(bits ?q-1)" by (rule div_times_less_eq_dividend)
  also have "\<dots>\<le>core*L" by (rule num)
  finally have "(24*(pad-core))*L\<le>core*L" by (simp add: mult_ac)
  then have "24*(pad-core)\<le>core" using fit(2) by simp
  then show ?thesis by arith
qed

context split_graph
begin

theorem center_core_budget:
  assumes m: "marks_ok m" and c: "c\<in>P" "c\<notin>B0" "c\<notin>B1"
    and run: "center_schedule f False False 1 c B0 B1 m=((Accept s core pad,z),finalb,spent)"
  shows "2*spent\<le>13*vol core" "distinct core" "set core\<subseteq>P-(if s=0 then B0 else B1)"
proof -
  have cN: "c<N" using c PN by auto
  have accept: "try_center f False False 1 c B0 B1 m=(Accept s core pad,z)"
    using center_schedule_result[of f False False 1 c B0 B1 m] run by (simp only: fst_conv)
  obtain b' cn pn ps y where res: "marks_ok y" "sh_light s (if s=0 then B0 else B1) b' c y=(Light cn pn,ps,z)"
    "core=map snd (take cn ps)" "pad=map snd (take pn ps)"
    using try_accept[OF cN c(1) dvs PN Tl m accept] by blast
  have open_c: "c\<notin>(if s=0 then B0 else B1)" using c by simp
  note light=sh_light_light[OF res(1) cN c(1) open_c PN res(2), folded res(3,4)]
  show "distinct core" "set core\<subseteq>P-(if s=0 then B0 else B1)" using light by blast+
  have pos: "1\<le>vol pad"
  proof -
    have "mass!c\<le>vol pad" unfolding vol_def
      by (rule member_le_sum_list) (use light(1,4) in force)
    then show ?thesis using mdeg[OF cN] by arith
  qed
  have gain: "vol pad - vol core \<le> fraction (vol core) (bits (T div vol core)-1) (24*L)"
    using light_sets[OF res(1) c(1) open_c res(2), folded res(3,4)] by blast
  have pad: "24*vol pad\<le>25*vol core" by (rule integer_light_pad[OF Tl L(1) gain])
  note lastb=center_final_pad[OF cN c(1) dvs PN Tl m run]
  have "finalb\<le>2*vol pad" using lastb pos by arith
  then show "2*spent\<le>13*vol core" using pad center_two_side_budget[OF cN c(1) dvs PN Tl m T1 run] by linarith
qed

end

datatype split_action = Return_Cover "(nat list \<times> bool) list option" | Full_Balls | Next_Center split_call.sides

context split_call
begin

fun split_action where
  "split_action (Accept s core pad) (B0,B1,r0,r1,p0,p1) =
    (if s=0 then
       (if (T+3) div 4\<le>r0+vol core then Return_Cover (Some (light_cover 0 (B0\<union>set core) (p0@[pad])))
        else Next_Center (B0\<union>set core,B1,r0+vol core,r1,p0@[pad],p1))
     else
       (if (T+3) div 4\<le>r1+vol core then Return_Cover (Some (light_cover 1 (B1\<union>set core) (p1@[pad])))
        else Next_Center (B0,B1\<union>set core,r0,r1+vol core,p0,p1@[pad])))"
| "split_action BothHeavy q = Full_Balls"
| "split_action Stuck q = Return_Cover None"

text \<open>The counter allows both light trials in every visited round and
  two full-volume ball calls on the heavy exit. Skipped centers cost no ball budget.\<close>

fun measured_split where
  "measured_split [] state m = ((None,m),0::nat)"
| "measured_split (c#cs) (B0,B1,r0,r1,p0,p1) m =
    (if c\<in>B0 \<or> c\<in>B1 then measured_split cs (B0,B1,r0,r1,p0,p1) m else
     case center_schedule (bits T+2) False False 1 c B0 B1 m of ((res,z),finalb,spent) \<Rightarrow>
       (case split_action res (B0,B1,r0,r1,p0,p1) of
         Return_Cover cover \<Rightarrow> ((cover,z),2*spent)
       | Full_Balls \<Rightarrow> (heavy_cover c z,2*spent+2*T)
       | Next_Center state \<Rightarrow> (case measured_split cs state z of (answer,w) \<Rightarrow> (answer,2*spent+w))))"

lemma split_loop_action:
  assumes trial: "try_center (bits T+2) False False 1 c B0 B1 m=(res,z)"
    and fresh: "c\<notin>B0" "c\<notin>B1"
  shows "split_loop (c#cs) (B0,B1,r0,r1,p0,p1) m =
    (case split_action res (B0,B1,r0,r1,p0,p1) of Return_Cover cover \<Rightarrow> (cover,z)
       | Full_Balls \<Rightarrow> heavy_cover c z | Next_Center state \<Rightarrow> split_loop cs state z)"
  using trial fresh by (cases res; simp split: if_splits)

lemma measured_split_result:
  "fst (measured_split cs state m)=split_loop cs state m"
proof (induction cs arbitrary: state m)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  obtain B0 B1 r0 r1 p0 p1 where st: "state=(B0,B1,r0,r1,p0,p1)" by (cases state)
  show ?case
  proof (cases "c\<in>B0 \<or> c\<in>B1")
    case True then show ?thesis using Cons.IH by (simp add: st)
  next
    case False
    obtain res z u spent where run: "center_schedule (bits T+2) False False 1 c B0 B1 m=((res,z),u,spent)"
      by (metis prod.exhaust)
    have tr: "try_center (bits T+2) False False 1 c B0 B1 m=(res,z)"
      using center_schedule_result[of "bits T+2" False False 1 c B0 B1 m] run by (simp only: fst_conv)
    have fresh: "c\<notin>B0" "c\<notin>B1" using False by auto
    show ?thesis unfolding st
      apply (subst split_loop_action[OF tr fresh])
      apply (simp only: measured_split.simps if_not_P[OF False] run prod.case)
      subgoal
      proof (cases "split_action res (B0,B1,r0,r1,p0,p1)")
        case (Next_Center q)
        then show ?thesis using Cons.IH[of q z] by (cases "measured_split cs q z") simp
      qed simp_all
      done
  qed
qed

lemma measured_split_step:
  assumes fresh: "c\<notin>B0" "c\<notin>B1"
    and run: "center_schedule (bits T+2) False False 1 c B0 B1 m=((res,z),u,spent)"
  shows "snd (measured_split (c#cs) (B0,B1,r0,r1,p0,p1) m) = 2*spent +
     (case split_action res (B0,B1,r0,r1,p0,p1) of Return_Cover cover \<Rightarrow> 0
      | Full_Balls \<Rightarrow> 2*T | Next_Center q \<Rightarrow> snd (measured_split cs q z))"
proof (cases "split_action res (B0,B1,r0,r1,p0,p1)")
  case (Next_Center q) then show ?thesis using fresh run by (cases "measured_split cs q z") simp
qed (use fresh run in simp_all)

end

context split_graph
begin

lemma remaining_core_mass:
  assumes core: "distinct core" "set core\<subseteq>P-B"
  shows "vol core + vm (P-(B\<union>set core)) = vm (P-B)"
proof -
  have fin: "finite (P-(B\<union>set core))" by (simp add: P_def)
  have disj: "set core \<inter> (P-(B\<union>set core))={}" by auto
  have all: "set core \<union> (P-(B\<union>set core))=P-B" using core by auto
  show ?thesis using sum.union_disjoint[OF finite_set fin disj, of "\<lambda>v. mass!v"]
    by (simp only: all vm_def vol_eq_sum[OF core(1)])
qed

theorem measured_split_work:
  "marks_ok m \<Longrightarrow> set cs\<subseteq>P \<Longrightarrow>
    snd (measured_split cs (B0,B1,r0,r1,p0,p1) m) \<le> 13*(vm (P-B0)+vm (P-B1))+8*T"
proof (induction cs arbitrary: m B0 B1 r0 r1 p0 p1)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  have c: "c\<in>P" "c<N" and cs: "set cs\<subseteq>P" using Cons.prems(2) PN by auto
  show ?case
  proof (cases "c\<in>B0 \<or> c\<in>B1")
    case True then show ?thesis using Cons.IH[OF Cons.prems(1) cs] by simp
  next
    case False
    have fresh: "c\<notin>B0" "c\<notin>B1" using False by auto
    obtain res z u spent where run: "center_schedule (bits T+2) False False 1 c B0 B1 m=((res,z),u,spent)"
      by (metis prod.exhaust)
    note step=measured_split_step[OF fresh run]
    have tr: "try_center (bits T+2) False False 1 c B0 B1 m=(res,z)"
      using center_schedule_result[of "bits T+2" False False 1 c B0 B1 m] run by (simp only: fst_conv)
    have fuel: "T\<le>1*2^(bits T+1)" using less_two_power_bits[of T] by simp
    have m: "marks_ok z"
      using try_center_ok[OF c(2,1) dvs PN Tl _ T1 fuel Cons.prems(1), of False False B0 B1] tr
      by (simp add: numeral_2_eq_2)
    have full: "2*spent\<le>6*T" using center_schedule_budget[OF c(2,1) dvs PN Tl Cons.prems(1) T1 run]
      center_two_side_budget[OF c(2,1) dvs PN Tl Cons.prems(1) T1 run] by linarith
    show ?thesis
    proof (cases res)
      case BothHeavy then show ?thesis by (simp only: step split_action.simps split_action.case; use full in linarith)
    next
      case Stuck then show ?thesis by (simp only: step split_action.simps split_action.case; use full in linarith)
    next
      case (Accept s core pad)
      note core=center_core_budget[OF Cons.prems(1) c(1) fresh run[unfolded Accept]]
      note ih=Cons.IH[OF m cs]
      show ?thesis
      proof (cases "s=0")
        case True
        have mass: "vol core + vm (P-(B0\<union>set core))=vm (P-B0)"
          by (rule remaining_core_mass[OF core(2)]) (use core(3) True in simp)
        show ?thesis unfolding step Accept split_action.simps if_P[OF True]
          using ih[of "B0\<union>set core" B1 "r0+vol core" r1 "p0@[pad]" p1] mass core(1)
          by (cases "(T+3) div 4\<le>r0+vol core"; simp_all only: if_True if_False split_action.case distrib_left; presburger)
      next
        case False
        have mass: "vol core + vm (P-(B1\<union>set core))=vm (P-B1)"
          by (rule remaining_core_mass[OF core(2)]) (use core(3) False in simp)
        show ?thesis unfolding step Accept split_action.simps if_not_P[OF False]
          using ih[of B0 "B1\<union>set core" r0 "r1+vol core" p0 "p1@[pad]"] mass core(1)
          by (cases "(T+3) div 4\<le>r1+vol core"; simp only: if_True if_False split_action.case distrib_left; presburger)
      qed
    qed
  qed
qed

corollary split_ball_budgets:
  assumes m: "marks_ok m"
  defines "r \<equiv> measured_split vs ({},{},0,0,[],[]) m"
  shows "fst r=split m" "snd r\<le>34*T"
proof -
  show "fst r=split m" unfolding r_def split_def by (rule measured_split_result)
  have vol: "vm P=T" by (simp add: vm_def T_def P_def vol_eq_sum[OF dvs])
  show "snd r\<le>34*T" unfolding r_def using measured_split_work[OF m, of vs "{}" "{}" 0 0 "[]" "[]"] vol
    by (simp add: P_def[symmetric]; linarith)
qed
end
end
