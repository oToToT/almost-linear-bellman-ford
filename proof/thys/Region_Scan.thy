section \<open>In-place preliminary scans of a physical region\<close>
theory Region_Scan
  imports Merge_Region
begin

definition scan_signed_arc where
  "scan_signed_arc (floor0::int) = (\<lambda>(u,v,w) s. Option.bind s (\<lambda>(lab,ch).
      let nx=lab!u+w in if nx<lab!v then
        if nx<floor0 then None else Some(lab[v:=nx],True)
      else Some(lab,ch)))"

lemma scan_signed_arc_some:
  "scan_signed_arc f (u,v,w) (Some(lab,ch)) =
     (let nx=lab!u+w in if nx<lab!v then if nx<f then None else Some(lab[v:=nx],True) else Some(lab,ch))"
  by (simp add: scan_signed_arc_def)

lemma (in pot_ctx) gs_steps_packed:
  "gs_steps vs ix ps s = fold (scan_signed_arc (-2*int(length vs)))
     (map (\<lambda>(i,e). (i,ix!(to0!e),cst!(eid0!e))) (filter (\<lambda>(i,e). to0!e\<in>set vs) ps)) (Some s)"
proof -
  have stays: "fold (scan_signed_arc f) xs None=None" for xs f
    by (induction xs) (simp_all add: scan_signed_arc_def split: prod.splits)
  show ?thesis
    by (induction ps arbitrary: s) (auto simp: scan_signed_arc_some Let_def stays split: prod.splits if_splits)
qed

lemma (in pot_ctx) packed_gpass:
  "gpass vs ix lab = fold (scan_signed_arc (-2*int(length vs))) (merge_ctx.edges st0 to0 eid0 cst vs ix) (Some(lab,False))"
  unfolding gpass_def gs_steps_packed gs_edges_def merge_ctx.edges_def merge_ctx.region_edges_def merge_ctx.member_def
  by (simp add: merge_ctx.n_def map_concat filter_concat comp_def filter_map)

definition local_scan_edge where
  "local_scan_edge phys i = (\<lambda>(lab,bad,ch). MIf bad (RETURN (lab,True,ch)) (doN {
    (u,v,c) \<leftarrow> mop_array_nth phys i;
    x \<leftarrow> mop_array_nth lab u;
    t \<leftarrow> mop_array_nth lab v;
    ASSERT (t+2<max_snat 64);
    top \<leftarrow> SPECc2 ''add'' (+) t 2;
    possible \<leftarrow> SPECc2 ''icmp_slt'' (<) x top;
    MIf possible (doN {
      ASSERT (x\<le>top);
      gap \<leftarrow> SPECc2 ''sub'' (-) top x;
      better \<leftarrow> SPECc2 ''icmp_slt'' (<) c gap;
      MIf better (doN {
        ASSERT (x+c<max_snat 64);
        y \<leftarrow> SPECc2 ''add'' (+) x c;
        below \<leftarrow> SPECc2 ''icmp_slt'' (<) y 2;
        MIf below (RETURN (lab,True,ch)) (doN {
          ASSERT (2\<le>y);
          level \<leftarrow> SPECc2 ''sub'' (-) y 2;
          lab \<leftarrow> mop_array_upd lab v level;
          RETURN (lab,False,True)
        })
      }) (RETURN (lab,False,ch))
    }) (RETURN (lab,False,ch))
  }))"

definition local_scan_pass where
  "local_scan_pass phys h lab = for_loop 0 h (local_scan_edge phys) (lab,False,False)"

sepref_def local_scan_pass_impl is "uncurry2 local_scan_pass"
  :: "(array_assn physical_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>d \<rightarrow>\<^sub>a vbuf_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a bool1_assn"
  unfolding local_scan_pass_def local_scan_edge_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

definition scan_edge_charge where
  "scan_edge_charge = mop_array_nth_cost + mop_array_nth_cost + mop_array_nth_cost + mop_array_upd_cost +
    Abstract_Cost.cost ''if'' (4::nat) + Abstract_Cost.cost ''add'' 2 + Abstract_Cost.cost ''icmp_slt'' 3 + Abstract_Cost.cost ''sub'' 2"

definition next_local_scan :: "nat \<times> nat \<times> nat \<Rightarrow> nat list \<times> bool \<times> bool \<Rightarrow> nat list \<times> bool \<times> bool" where
  "next_local_scan = (\<lambda>(u,v,c) (lab,bad,ch).
      let y=lab!u+c in if bad \<or> lab!v+2\<le>y then (lab,bad,ch)
      else if y<2 then (lab,True,ch) else (lab[v:=y-2],False,True))"

lemma local_scan_edge_correct:
  assumes tab: "i<length phys" "phys!i=(u,v,c)" and len: "u<length lab" "v<length lab"
    and cap: "lab!v+2<max_snat 64"
  shows "local_scan_edge phys i (lab,bad,ch) \<le> SPECT (emb
    (\<lambda>r. r=next_local_scan (u,v,c) (lab,bad,ch)) (lift_acost scan_edge_charge))"
proof -
  have fit: "lab!u+c<max_snat 64" if "lab!u<lab!v+2" "c<lab!v+2-lab!u" using that cap by arith
  have test: "(lab!u<lab!v+2 \<and> c<lab!v+2-lab!u)=(lab!u+c<lab!v+2)" by arith
  show ?thesis unfolding local_scan_edge_def SPECc2_def mop_array_nth_def mop_list_get_def mop_array_upd_def mop_list_set_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    apply (simp_all only: tab prod.inject simp_thms)
    apply (elim conjE, hypsubst_thin)+
    using tab len cap fit test
    apply (simp_all add: next_local_scan_def Let_def emb'_def scan_edge_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps split: if_splits)
    by ((intro conjI)?; (sc_solve; simp add: sym_cost_simps) | arith)+
qed

lemma scan_level_bounds:
  assumes "length lab=n" "\<forall>i<n. lab!i\<le>z"
  shows "case next_local_scan edge (lab,bad,ch) of (xs,b,c) \<Rightarrow> length xs=n \<and> (\<forall>i<n. xs!i\<le>z)"
proof -
  obtain u v c where e: "edge=(u,v,c)" by (cases edge)
  have le: "lab!u+c-2\<le>z" if "v<n" "lab!u+c<lab!v+2" using assms(2)[rule_format, OF that(1)] that(2) by arith
  show ?thesis using assms le unfolding e next_local_scan_def Let_def
    by (cases "v<n") (auto simp: nth_list_update split: if_splits)
qed

lemma local_scan_pass_correct:
  assumes len: "length initial=n" and initial: "\<And>i. i<n \<Longrightarrow> initial!i\<le>z"
    and cap: "z+2<max_snat 64" "length phys<max_snat 64"
    and ends: "\<And>u v c. (u,v,c)\<in>set phys \<Longrightarrow> u<n \<and> v<n"
  shows "local_scan_pass phys (length phys) initial \<le>
    SPECT (emb (\<lambda>s. s=fold next_local_scan phys (initial,False,False))
      (lift_acost (row_loop_cost (length phys) scan_edge_charge)))"
proof -
  let ?start="(initial,False,False)"
  let ?run="\<lambda>i. fold next_local_scan (take i phys) ?start"
  have bounds: "case fold next_local_scan xs ?start of (lab,b,ch) \<Rightarrow> length lab=n \<and> (\<forall>i<n. lab!i\<le>z)" for xs
  proof (induction xs rule: rev_induct)
    case Nil then show ?case using initial len by simp
  next
    case (snoc edge xs)
    obtain lab b ch where r: "fold next_local_scan xs ?start=(lab,b,ch)" by (cases "fold next_local_scan xs ?start")
    show ?case using snoc.IH scan_level_bounds[of lab n z edge b ch] by (simp add: r)
  qed
  have step: "local_scan_edge phys i s \<le> SPECT (emb (\<lambda>r. r=?run (Suc i)) (lift_acost scan_edge_charge))"
    if i: "i<length phys" and s: "s=?run i" for i s
  proof -
    obtain u v c where e: "phys!i=(u,v,c)" by (cases "phys!i")
    obtain lab b ch where r: "s=(lab,b,ch)" by (cases s)
    have fit: "length lab=n" "\<forall>j<n. lab!j\<le>z" using bounds[of "take i phys"] by (auto simp only: s[symmetric] r prod.case)
    have uv: "u<n" "v<n" using ends[of u v c] nth_mem[OF i] e by simp_all
    have add: "lab!v+2<max_snat 64" using cap(1) fit(2)[rule_format, OF uv(2)] by arith
    show ?thesis using local_scan_edge_correct[OF i e _ _ add, of b ch]
      by (simp add: take_Suc_conv_app_nth[OF i] s[symmetric] r fit uv e)
  qed
  have run: "for_loop 0 (length phys) (local_scan_edge phys) ?start \<le>
     SPECT (emb (\<lambda>s. s=?run (length phys)) (lift_acost (row_loop_cost (length phys) scan_edge_charge)))"
    by (rule row_loop_rule[where I="\<lambda>i s. s=?run i", OF cap(2) _ _ step]) (simp_all add: scan_edge_charge_def)
  show ?thesis using run unfolding local_scan_pass_def by simp
qed

definition read_local_scan :: "nat \<Rightarrow> nat list \<times> bool \<times> bool \<Rightarrow> (int list \<times> bool) option" where
  "read_local_scan z = (\<lambda>(lab,bad,ch). if bad then None else Some(map (\<lambda>x. int x-int z) lab,ch))"

lemma signed_local_step:
  assumes cap: "-2\<le>w" and uv: "u<length lab" "v<length lab"
  shows "read_local_scan z (next_local_scan (u,v,nat(w+2)) (lab,bad,ch)) =
    scan_signed_arc (-int z) (u,v,w) (read_local_scan z (lab,bad,ch))"
proof -
  let ?y="lab!u+nat(w+2)"
  have code: "int(nat(w+2))=w+2" using cap by simp
  have take: "(lab!v+2\<le>?y)=(int(lab!v)\<le>int(lab!u)+w)" using code by linarith
  have floor: "(?y<2)=(int(lab!u)+w<0)" using code by linarith
  have new: "int(?y-2)-int z=(int(lab!u)-int z)+w" if "2\<le>?y"
    using that code by (simp add: of_nat_diff)
  have less: "(int(lab!u)-int z+w<int(lab!v)-int z) = (\<not>lab!v+2\<le>?y)" using take by linarith
  have low: "(int(lab!u)-int z+w< -int z)=(?y<2)" using floor by linarith
  have pos: "0\<le>w+2" using cap by linarith
  have exchange: "int(lab!u)+w-int z = int(lab!u)-int z+w" by simp
  show ?thesis
    by (cases bad; cases "lab!v+2\<le>?y"; cases "?y<2")
       (simp_all add: next_local_scan_def read_local_scan_def scan_signed_arc_def Let_def uv map_update less low new pos exchange)
qed


definition scan_round where
  "scan_round phys h = (\<lambda>i (lab,status). doN {
     pending \<leftarrow> SPECc2 ''icmp_eq'' (=) status (2::nat);
     MIf pending (doN {
       (lab,bad,ch) \<leftarrow> local_scan_pass phys h lab;
       MIf bad (RETURN (lab,0)) (MIf ch (RETURN (lab,2)) (RETURN (lab,1)))
     }) (RETURN (lab,status))
  })"

definition scan_parameters where
  "scan_parameters (n::nat) = doN {
    ASSERT (n+n<max_snat 64);
    z \<leftarrow> SPECc2 ''add'' (+) n n;
    small \<leftarrow> SPECc2 ''icmp_sle'' (\<le>) n 16;
    k \<leftarrow> MIf small (RETURN n) (RETURN 2);
    RETURN (z,small,k)
  }"

definition preliminary_scan where
  "preliminary_scan phys h n (d::nat) = doN {
    (z,small,k) \<leftarrow> scan_parameters n;
    buf \<leftarrow> mop_array_new vid_assn 0 n;
    buf \<leftarrow> for_loop 0 n (\<lambda>i a. mop_array_upd a i z) buf;
    (buf,status) \<leftarrow> for_loop 0 k (scan_round phys h) (buf,2);
    pending \<leftarrow> SPECc2 ''icmp_eq'' (=) status 2;
    short \<leftarrow> SPECc2 ''icmp_slt'' (<) d 2;
    stop \<leftarrow> SPECc2 ''or'' (\<or>) small short;
    MIf pending (MIf stop (RETURN (z,buf,0)) (RETURN (z,buf,2))) (RETURN (z,buf,status))
  }"

sepref_register local_scan_pass
sepref_def preliminary_scan_impl is "uncurry3 preliminary_scan"
  :: "(array_assn physical_arc_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a vbuf_assn \<times>\<^sub>a vid_assn"
  unfolding preliminary_scan_def scan_parameters_def scan_round_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

definition region_scan where
  "region_scan vs n ix st to eid cst d = doN {
     ix \<leftarrow> index_region vs n ix;
     (h,phys) \<leftarrow> gather_region vs n ix st to eid cst;
     result \<leftarrow> preliminary_scan phys h n d;
     RETURN (ix,result)
   }"
sepref_register preliminary_scan
sepref_def region_scan_impl is "uncurry7 region_scan"
  :: "vbuf_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>d *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k *\<^sub>a vbuf_assn\<^sup>k
    *\<^sub>a scale_costs_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vbuf_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a vbuf_assn \<times>\<^sub>a vid_assn"
  unfolding region_scan_def by sepref

definition encode_scan_edges where
  "encode_scan_edges es = map (\<lambda>(u,v,w::int). (u,v,nat(w+2))) es"

abbreviation "level_ok n z lab \<equiv> length lab=n \<and> (\<forall>i<n. lab!i\<le>z)"
abbreviation "level_labels z lab \<equiv> map (\<lambda>x. int x-int z) lab"

lemma scan_fold_bounds:
  assumes "level_ok n z (fst s)"
  shows "level_ok n z (fst (fold next_local_scan phys s))"
  using assms
proof (induction phys arbitrary: s)
  case (Cons e es)
  obtain lab b ch where s: "s=(lab,b,ch)" by (cases s)
  obtain xs a c where out: "next_local_scan e s=(xs,a,c)" by (cases "next_local_scan e s")
  have "level_ok n z xs" using scan_level_bounds[of lab n z e b ch] Cons.prems by (simp add: s out[unfolded s])
  then show ?case using Cons.IH[of "(xs,a,c)"] by (simp add: out)
qed simp

lemma signed_local_fold:
  assumes valid: "\<And>u v w. (u,v,w)\<in>set es \<Longrightarrow> u<n \<and> v<n \<and> -2\<le>w" and L: "length (fst s)=n"
  shows "read_local_scan z (fold next_local_scan (encode_scan_edges es) s) =
    fold (scan_signed_arc (-int z)) es (read_local_scan z s)"
  using valid L
proof (induction es arbitrary: s)
  case (Cons a es)
  obtain u v w where a: "a=(u,v,w)" by (cases a)
  obtain lab b ch where s: "s=(lab,b,ch)" by (cases s)
  let ?step="next_local_scan (u,v,nat(w+2)) s"
  have facts: "u<n" "v<n" "-2\<le>w" using Cons.prems(1)[of u v w] by (simp_all add: a)
  have len: "length lab=n" using Cons.prems(2) by (simp add: s)
  have step: "read_local_scan z ?step = scan_signed_arc (-int z) a (read_local_scan z s)"
    unfolding s a by (rule signed_local_step) (use len facts in auto)
  have next_len: "length (fst ?step)=n" using len by (simp add: s next_local_scan_def Let_def split: if_splits)
  have IH: "read_local_scan z (fold next_local_scan (encode_scan_edges es) ?step) =
      fold (scan_signed_arc (-int z)) es (read_local_scan z ?step)"
    by (rule Cons.IH[OF _ next_len]) (use Cons.prems in auto)
  show ?case using IH step by (simp add: a encode_scan_edges_def)
qed (simp add: encode_scan_edges_def)

definition scan_advance where
  "scan_advance phys = (\<lambda>(lab,status::nat). if status=2 then
     (case fold next_local_scan phys (lab,False,False) of (xs,bad,ch) \<Rightarrow>
        (xs,if bad then 0 else if ch then 2 else 1))
     else (lab,status))"

lemma advance_bounds: "level_ok n z (fst s) \<Longrightarrow> level_ok n z (fst (scan_advance phys s))"
  using scan_fold_bounds[where n=n and z=z and phys=phys and s="(fst s,False,False)"]
  by (cases s) (auto simp: scan_advance_def split: prod.splits)

definition scan_round_charge where
  "scan_round_charge h = row_loop_cost h scan_edge_charge + Abstract_Cost.cost ''icmp_eq'' 1 + Abstract_Cost.cost ''if'' 3"


lemma scan_round_correct:
  assumes fit: "level_ok n z lab" and cap: "z+2<max_snat 64" "length phys<max_snat 64"
    and ends: "\<And>u v c. (u,v,c)\<in>set phys \<Longrightarrow> u<n \<and> v<n"
  shows "scan_round phys (length phys) i (lab,status) \<le> SPECT (emb
    (\<lambda>s. s=scan_advance phys (lab,status)) (lift_acost (scan_round_charge (length phys))))"
proof -
  have pass: "local_scan_pass phys (length phys) lab \<le> SPECT (emb
      (\<lambda>s. s=fold next_local_scan phys (lab,False,False)) (lift_acost (row_loop_cost (length phys) scan_edge_charge)))"
    by (rule local_scan_pass_correct[where n=n and z=z]) (use fit cap ends in auto)
  let ?T="lift_acost (row_loop_cost (length phys) scan_edge_charge)"
  have idle: "Abstract_Cost.cost ''icmp_eq'' (1::enat)+Abstract_Cost.cost ''if'' 1 \<le>
      lift_acost (scan_round_charge (length phys))"
    unfolding scan_round_charge_def lift_acost_propagate lift_acost_cost
    apply (simp only: lift_acost_cost one_enat_def[symmetric] enat_numeral)
    apply (subst add.assoc, subst add.commute[of ?T])
    apply (rule acost_le_add_right)
    by (sc_solve; simp add: sym_cost_simps)
  have used: "?T + (Abstract_Cost.cost ''icmp_eq'' (1::enat)+Abstract_Cost.cost ''if'' j) \<le>
      lift_acost (scan_round_charge (length phys))" if "j\<le>3" for j
    unfolding scan_round_charge_def lift_acost_propagate lift_acost_cost
    apply (simp only: one_enat_def[symmetric] enat_numeral add.assoc)
    apply (rule acost_add_le_add[OF acost_le_refl])
    apply (rule acost_add_le_add[OF acost_le_refl])
    using that by (simp add: less_eq_acost_def Abstract_Cost.cost_def zero_acost_def)
  show ?thesis
  proof (cases "status=2")
    case False then show ?thesis unfolding scan_round_def prod.case SPECc2_def
      apply (intro gwp_specifies_I, refine_vcg \<open>-\<close>)
      using False idle by (simp_all add: scan_advance_def emb'_def add_ac)
  next
    case True
    obtain xs bad ch where f: "fold next_local_scan phys (lab,False,False)=(xs,bad,ch)" by (cases "fold next_local_scan phys (lab,False,False)")
    show ?thesis unfolding scan_round_def prod.case SPECc2_def
      apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
      apply (simp_all only: True simp_thms)
      apply (rule gwp_use_spec[OF pass])
      subgoal premises R for r
        unfolding R f prod.case apply (refine_vcg \<open>-\<close>)
        using used[of 2] used[of 3] True
        by (auto simp: scan_advance_def f emb'_def sym_cost_simps)
      done
  qed
qed

abbreviation "scan_limit n \<equiv> (if n\<le>16 then n else 2::nat)"
abbreviation "scan_status n d st \<equiv> (if st=2 \<and> (n\<le>16 \<or> d<2) then 0 else st::nat)"
definition preliminary_budget where
  "preliminary_budget n h =
    Abstract_Cost.cost ''add'' 1 + Abstract_Cost.cost ''icmp_sle'' 1 + Abstract_Cost.cost ''if'' 3 +
    cost'_narray_new n + row_loop_cost n mop_array_upd_cost + row_loop_cost (scan_limit n) (scan_round_charge h) +
    Abstract_Cost.cost ''icmp_eq'' 1 + Abstract_Cost.cost ''icmp_slt'' 1 + Abstract_Cost.cost ''or'' 1"

definition scan_run where
  "scan_run n phys = (scan_advance phys ^^ scan_limit n) (replicate n (2*n),2)"

lemma preliminary_scan_correct:
  assumes cap: "2*n+2<max_snat 64" "length phys<max_snat 64"
    and ends: "\<And>u v c. (u,v,c)\<in>set phys \<Longrightarrow> u<n \<and> v<n"
  shows "preliminary_scan phys (length phys) n d \<le> SPECT (emb
    (\<lambda>r. r=(2*n,fst(scan_run n phys),scan_status n d (snd(scan_run n phys)))) (lift_acost (preliminary_budget n (length phys))))"
proof -
  let ?z="2*n" and ?init="(replicate n (2*n),2::nat)" and ?k="scan_limit n"
  let ?run="\<lambda>j. (scan_advance phys ^^ j) ?init"
  have n: "n<max_snat 64" "n+n<max_snat 64" using cap by arith+
  have k: "?k<max_snat 64" using n by (simp add: max_snat_def)
  have fit: "level_ok n ?z (fst (?run j))" for j
    by (induction j) (simp, simp only: funpow.simps comp_apply, rule advance_bounds, assumption)
  have step: "scan_round phys (length phys) i s \<le> SPECT (emb (\<lambda>r. r=?run (Suc i)) (lift_acost (scan_round_charge (length phys))))"
    if s: "s=?run i" for i s
  proof -
    obtain lv st where t: "s=(lv,st)" by (cases s)
    have f: "level_ok n ?z lv" using fit[of i] by (auto simp only: s[symmetric] t fst_conv)
    show ?thesis using scan_round_correct[where i=i and status=st, OF f cap ends] by (simp add: s[symmetric] t)
  qed
  have loop: "for_loop 0 ?k (scan_round phys (length phys)) ?init \<le>
    SPECT (emb (\<lambda>s. s=scan_run n phys) (lift_acost (row_loop_cost ?k (scan_round_charge (length phys)))))"
    unfolding scan_run_def
    apply (rule row_loop_rule[where I="\<lambda>j s. s=?run j", OF k])
      apply simp
     apply (simp add: scan_round_charge_def row_loop_cost_def scan_edge_charge_def for_it_cost_def for_exit_cost_def wfR2_costmult)
    by (rule step) assumption
  have fill: "for_loop 0 n (\<lambda>i a. mop_array_upd a i (n+n)) (replicate n 0) \<le>
    SPECT (emb (\<lambda>r. r=replicate n ?z) (lift_acost (row_loop_cost n mop_array_upd_cost)))"
    using fill_merge_correct[OF n(1), of ?z] by (simp only: mult_2)
  have params: "scan_parameters n \<le> SPECT (emb (\<lambda>p. p=(n+n,n\<le>16,?k))
       (lift_acost (Abstract_Cost.cost ''add'' 1 + Abstract_Cost.cost ''icmp_sle'' 1 + Abstract_Cost.cost ''if'' 1)))"
    unfolding scan_parameters_def SPECc2_def apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    using n by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  show ?thesis unfolding preliminary_scan_def
    apply (rule gwp_specifies_I, rule gwp_bindT_I, rule gwp_use_spec[OF params])
    subgoal premises K for p
      unfolding K prod.case mop_array_new_def mop_list_init_def apply (refine_vcg \<open>-\<close>)
      apply (rule gwp_use_spec[OF fill])
      subgoal premises F for lv
        unfolding F apply (rule gwp_bindT_I, rule gwp_use_spec[OF loop])
        subgoal premises R for r
        proof -
          obtain ys st where run: "scan_run n phys=(ys,st)" by (cases "scan_run n phys")
          show ?thesis unfolding R run prod.case SPECc2_def
            apply (refine_vcg \<open>-\<close>)
            apply (simp_all add: run emb'_def preliminary_budget_def lift_acost_propagate lift_acost_cost sym_cost_simps)
            by (auto simp: less_eq_acost_def the_acost_propagate Abstract_Cost.cost_def zero_acost_def add_ac split: if_splits)
        qed
        done
      by simp
    done
qed


context pot_ctx
begin

abbreviation "scan_edges vs ix \<equiv> merge_ctx.edges st0 to0 eid0 cst vs ix"
definition scan_pending where
  "scan_pending vs ix k = (\<lambda>(lv,st::nat). if st=2 then gs_loop vs ix k (level_labels (2*length vs) lv)
      else if st=1 then GDone (level_labels (2*length vs) lv) else GNeg)"

lemma scan_advance_agrees:
  assumes L: "length (fst s)=length vs"
    and valid: "\<And>u v w. (u,v,w)\<in>set (scan_edges vs ix) \<Longrightarrow> u<length vs \<and> v<length vs \<and> -2\<le>w"
  shows "scan_pending vs ix k (scan_advance (encode_scan_edges (scan_edges vs ix)) s) =
         scan_pending vs ix (Suc k) s"
proof -
  obtain lv st where s: "s=(lv,st)" by (cases s)
  let ?z="2*length vs" and ?phys="encode_scan_edges (scan_edges vs ix)"
  obtain ys bad ch where f: "fold next_local_scan ?phys (lv,False,False)=(ys,bad,ch)"
    by (cases "fold next_local_scan ?phys (lv,False,False)")
  have refinement: "read_local_scan ?z (ys,bad,ch) = gpass vs ix (level_labels ?z lv)"
    using signed_local_fold[where es="scan_edges vs ix" and n="length vs" and s="(lv,False,False)" and z="?z", OF valid]
      L by (simp add: packed_gpass f s read_local_scan_def)
  have gp: "gpass vs ix (level_labels ?z lv)=(if bad then None else Some(level_labels ?z ys,ch))"
    using refinement by (simp add: read_local_scan_def)
  show ?thesis by (cases "st=2"; cases bad; cases ch) (simp_all add: scan_pending_def scan_advance_def s f gp[simplified])
qed

lemma scan_loop_agrees:
  assumes ok: "level_ok (length vs) (2*length vs) (fst s)"
    and valid: "\<And>u v w. (u,v,w)\<in>set (scan_edges vs ix) \<Longrightarrow> u<length vs \<and> v<length vs \<and> -2\<le>w"
  shows "scan_pending vs ix 0 ((scan_advance (encode_scan_edges (scan_edges vs ix)) ^^ k) s) = scan_pending vs ix k s"
  using ok
proof (induction k arbitrary: s)
  case (Suc k)
  let ?step="scan_advance (encode_scan_edges (scan_edges vs ix))"
  have I: "level_ok (length vs) (2*length vs) (fst (?step s))" using advance_bounds[OF Suc.prems] .
  have head: "scan_pending vs ix k (?step s)=scan_pending vs ix (Suc k) s"
    by (rule scan_advance_agrees) (use Suc.prems valid in auto)
  show ?case by (simp only: funpow_Suc_right comp_apply Suc.IH[OF I] head)
qed simp

definition scan_decision where
  "scan_decision n d expected = (\<lambda>(z,lv,st::nat). z=2*n \<and> level_ok n z lv \<and>
     (case expected of GNeg \<Rightarrow> st=0 | GDone lab \<Rightarrow> st=1 \<and> level_labels z lv=lab
        | GMore \<Rightarrow> st=(if n\<le>16 \<or> min d (4*n)<2 then 0 else 2)))"

abbreviation "initial_scan vs ix \<equiv> gs_loop vs ix (scan_limit (length vs)) (replicate (length vs) 0)"

lemma preliminary_agrees:
  assumes valid: "\<And>u v w. (u,v,w)\<in>set (scan_edges vs ix) \<Longrightarrow> u<length vs \<and> v<length vs \<and> -2\<le>w"
  shows "scan_decision (length vs) d (initial_scan vs ix)
     (2*length vs, fst(scan_run (length vs) (encode_scan_edges (scan_edges vs ix))),
       scan_status (length vs) d (snd(scan_run (length vs) (encode_scan_edges (scan_edges vs ix)))))"
proof -
  let ?n="length vs" and ?z="2*length vs" and ?p="encode_scan_edges (scan_edges vs ix)"
  let ?s="(replicate ?n ?z,2::nat)" and ?f="scan_advance ?p"
  have ok: "level_ok ?n ?z (fst ?s)" by simp
  have bounds: "level_ok ?n ?z (fst ((?f ^^ k) ?s))" for k
    by (induction k) (simp, simp only: funpow.simps comp_apply, rule advance_bounds, assumption)
  obtain lv st where r: "scan_run ?n ?p=(lv,st)" by (cases "scan_run ?n ?p")
  have agree: "scan_pending vs ix 0 (lv,st)=initial_scan vs ix"
    using scan_loop_agrees[where vs=vs and ix=ix and k="scan_limit ?n", OF ok valid]
    by (simp add: scan_run_def[symmetric] r scan_pending_def)
  have fit: "level_ok ?n ?z lv" using bounds[of "scan_limit ?n"] by (auto simp only: scan_run_def[symmetric] r fst_conv)
  have codes: "snd ((?f ^^ k) ?s)\<le>2" for k
    by (induction k) (auto simp: scan_advance_def split: prod.splits if_splits)
  have st: "st\<le>2" using codes[of "scan_limit ?n"] by (simp only: scan_run_def[symmetric] r snd_conv)
  show ?thesis using fit st unfolding r agree[symmetric] scan_pending_def scan_decision_def
    by (auto simp: min_def split: if_splits)
qed

lemma region_without_children:
  assumes vs: "distinct vs" "set vs\<subseteq>{..<N}" and len: "length old=N"
  shows "merge_graph N st0 to0 eid0 cst vs (region vs old) [] E cw"
  apply unfold_locales
  using csr0 E0 E0' lowc vs region_props[OF vs len]
  by (auto simp: merge_ctx.n_def merge_ctx.m_def)

abbreviation "scan_budget vs ix \<equiv> region_index_cost (length vs) + merge_graph.gather_cost st0 to0 eid0 cst vs ix +
     preliminary_budget (length vs) (length (scan_edges vs ix))"
theorem region_scan_correct:
  assumes vs: "distinct vs" "set vs\<subseteq>{..<N}" and len: "length old=N"
    and cap: "N<max_snat 64" "length to0<max_snat 64" "2*length vs+2<max_snat 64"
      "\<And>q. q<length cst \<Longrightarrow> cst!q+2\<in>sints 64"
  shows "region_scan vs (length vs) old st0 to0 eid0 cst d \<le> SPECT (emb
    (\<lambda>(idx,r). idx=region vs old \<and> scan_decision (length vs) d (initial_scan vs idx) r)
    (lift_acost (scan_budget vs (region vs old))))"
proof -
  let ?ix="region vs old" and ?n="length vs"
  interpret M: merge_graph N st0 to0 eid0 cst vs ?ix "[]" 0 E cw by (rule region_without_children[OF vs len])
  have valid: "u<?n \<and> v<?n \<and> -2\<le>w" if e: "(u,v,w)\<in>set M.edges" for u v w
    using M.edges_E[OF e] lowc[OF M.edges_E(3)[OF e]] by (simp add: M.n_def)
  have ends: "u<?n \<and> v<?n" if "(u,v,c)\<in>set M.physical_codes" for u v c
    using that valid by (auto split: prod.splits)
  have h: "length M.edges<max_snat 64"
  proof -
    have "length M.edges=length (concat (map M.region_edges [0..<M.n]))" by (simp add: M.edges_def length_concat comp_def)
    moreover have "set (concat (map M.region_edges [0..<M.n]))\<subseteq>{..<length to0}"
    proof -
      have hi: "st0!Suc(vs!i)\<le>length to0" if i: "i<M.n" for i
        using sorted_nth_mono[OF csr0(2), of "Suc(vs!i)" N] csr0 vs(2) nth_mem[OF i[unfolded M.n_def]] by auto
      show ?thesis using hi by (auto simp: M.region_edges_def out_edges_def intro: less_le_trans)
    qed
    ultimately show ?thesis using card_mono[of "{..<length to0}" "set(concat (map M.region_edges [0..<M.n]))"]
      distinct_card[OF M.region_indices_distinct] cap(2) by simp
  qed
  have n: "?n<max_snat 64" using cap(3) by arith
  have inp: "set vs\<subseteq>{..<length old}" using vs len by simp
  note init=index_region_correct[OF inp n, unfolded local_index_region]
  have collect: "gather_region vs ?n ?ix st0 to0 eid0 cst \<le> SPECT (emb (\<lambda>r. r=(length M.edges,M.physical_codes)) (lift_acost M.gather_cost))"
    unfolding M.n_def[symmetric] by (rule M.gather_region_correct) (use cap h n M.n_def in auto)
  have run: "preliminary_scan M.physical_codes (length M.edges) ?n d \<le> SPECT (emb
    (scan_decision ?n d (initial_scan vs ?ix)) (lift_acost (preliminary_budget ?n (length M.edges))))"
    apply (rule order.trans[OF preliminary_scan_correct[where n="?n" and d=d and phys=M.physical_codes, simplified length_map] SPECT_emb_mono])
       apply (rule cap(3))
      apply (rule h)
     apply (rule ends, assumption)
    using preliminary_agrees[where vs=vs and ix="?ix" and d=d, OF valid, unfolded encode_scan_edges_def] by auto
  show ?thesis unfolding region_scan_def
    apply (rule gwp_specifies_I, rule gwp_bindT_I, rule gwp_use_spec[OF init])
    subgoal premises I for ix
      unfolding I apply (rule gwp_bindT_I, rule gwp_use_spec[OF collect])
      subgoal premises C for pair
        unfolding C prod.case apply (rule gwp_bindT_I, rule gwp_use_spec[OF run])
        subgoal for r
          apply (refine_vcg \<open>-\<close>)
          by (simp add: emb'_def lift_acost_propagate sym_cost_simps)
        done
      done
    done
qed

lemmas region_scan_llvm = llvm_costed_refinement[OF region_scan_impl.refine[to_hnr, unfolded APP_def] region_scan_correct]

end


definition [llvm_code]: "region_scan_into vs n ix st to eid cst d out \<equiv> doM {
    r \<leftarrow> region_scan_impl vs n ix st to eid cst d;
    ll_store r out
  }"
lemmas (in pot_ctx) region_scan_into_correct =
  store_refined_result[OF region_scan_llvm, folded region_scan_into_def]

declare region_scan_impl_def[llvm_inline] preliminary_scan_impl_def[llvm_inline] local_scan_pass_impl_def[llvm_inline]

export_llvm region_scan_into is \<open>void mikan_region_scan(int64_t*,int64_t,int64_t*,int64_t*,int64_t*,int64_t*,int64_t*,int64_t,mikan_region_scan_result*)\<close>
  defines \<open>
    typedef struct {int64_t *index; struct {int64_t zero_level;
      struct {int64_t *levels; int64_t status;} answer;} output;} mikan_region_scan_result;
  \<close> file "../generated/mikan_region_scan.ll"

lemma preliminary_credits: "Sum_any(the_acost (preliminary_budget n h)) =
   7*n + scan_limit n*(23*h+11)+19"
  unfolding preliminary_budget_def scan_round_charge_def row_loop_cost_def scan_edge_charge_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_add wfR2_cost wfR2_costmult; simp add: algebra_simps)

context merge_graph
begin

theorem region_scan_volume_credits:
  "Sum_any(the_acost (region_setup_budget + preliminary_budget n (length edges) + Abstract_Cost.cost ''store'' 1))
    \<le> 415*(1+n+(\<Sum>v\<leftarrow>vs. deg st v))"
proof -
  have wf: "wfR2 region_setup_budget"
    unfolding region_index_cost_def gather_cost_def region_pass_cost_def region_row_charge_def region_arc_charge_def
      member_charge_def row_loop_cost_def for_it_cost_def for_exit_cost_def
    by (auto simp: wfR2_costmult intro!: wfR2_sum_list wfR2_add)
  have pre: "wfR2 (preliminary_budget n h)" for h
    unfolding preliminary_budget_def scan_round_charge_def row_loop_cost_def scan_edge_charge_def for_it_cost_def for_exit_cost_def
    by (simp add: wfR2_costmult)
  have rows: "map (\<lambda>u. deg st (vs!u)) [0..<n] = map (deg st) vs"
    by (rule nth_equalityI) (simp_all add: n_def)
  have lim: "scan_limit n\<le>16" by simp
  have rounds: "scan_limit n*(23*length edges+11)\<le>16*(23*(\<Sum>v\<leftarrow>vs. deg st v)+11)"
    by (intro mult_mono add_mono mult_le_mono2 order_refl lim region_edge_count) simp_all
  show ?thesis
    unfolding sum_credits_add[OF wfR2_add[OF wf pre] wfR2_cost] sum_credits_add[OF wf pre] sum_credits_single
      preliminary_credits region_setup_credits rows
    apply (rule order.trans[where b="36*n+46*(\<Sum>v\<leftarrow>vs. deg st v)+(\<Sum>v\<leftarrow>vs. deg st v)+19+
      (7*n+16*(23*(\<Sum>v\<leftarrow>vs. deg st v)+11)+19)+1"])
     apply (intro add_mono rounds region_edge_count order_refl)
    by (simp add: algebra_simps; linarith)
qed

end

end
