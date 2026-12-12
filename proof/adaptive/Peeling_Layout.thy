section \<open>Replaying the computed peeling stages in reconstruction order\<close>
theory Peeling_Layout imports Assembly "Mikan_Staged.Stage_Conservation" begin

fun attach_pads where
  "attach_pads out d inner []=[inner]"
| "attach_pads out d inner ((u,A,B)#ps)=(if out u then Region B d # attach_pads out d inner ps
    else attach_pads out d inner ps @ [Region B d])"

lemma pad_domains: "map domain (attach_pads out d tr ps)=peel_order out (domain tr) ps"
  by (induction ps) (auto split: prod.splits)
lemma pad_contents:
  "set(attach_pads out d tr ps) = insert tr ((\<lambda>(u,A,B). Region B d) ` set ps)"
  by (induction ps) (auto split: prod.splits)
lemma pad_requests:
  "mset(concat(map requests (attach_pads out d tr ps)))=
    mset(requests tr)+mset(map (\<lambda>(u,A,B). (B,d)) ps)"
  by (induction ps) (auto simp: ac_simps split: prod.splits)

fun replay_layers where
  "replay_layers peeled active D trials out d i 0 inner=inner"
| "replay_layers peeled active D trials out d i (Suc h) inner =
    (let tr=replay_layers peeled active D trials out d (Suc i) h inner; ps=peeled i
     in if ps=[] then tr else Reconstruct (active i) (stage_width D trials (Suc i))
          (64*(2^(Suc i)*trials)) (attach_pads out d tr ps))"

locale layout_peeling = staged_peeling X mass E c L D centers src out
  for X :: "nat set" and mass E c L D centers src out
begin

definition reconstruct_from where "reconstruct_from = replay_layers peeled active_set D trials out"

lemma reconstruct_from_eqs[simp]:
  "reconstruct_from d i 0 inner=inner"
  "reconstruct_from d i (Suc h) inner =
    (let tr=reconstruct_from d (Suc i) h inner; ps=peeled i
     in if ps=[] then tr else Reconstruct (active_set i) (stage_width D trials (Suc i))
          (64*(2^(Suc i)*trials)) (attach_pads out d tr ps))"
  by (simp_all only: reconstruct_from_def replay_layers.simps)

lemma reconstruction_layout:
  assumes lim: "deficit(i+h)\<le>L" and scale: "D=d div 32"
    and root: "domain inner=active_set(i+h)" and leaf: "lawful E c d inner"
  defines "tr\<equiv>reconstruct_from d i h inner"
  shows "domain tr=active_set i \<and> lawful E c d tr \<and>
    mset(requests tr)=mset(requests inner)+mset(map (\<lambda>B. (B,d)) (stage_pads i h))"
  unfolding tr_def using lim root
proof (induction h arbitrary: i)
  case 0 then show ?case using leaf by simp
next
  case (Suc h)
  let ?tr="reconstruct_from d (Suc i) h inner"
  let ?ps="peeled i"
  let ?xs="attach_pads out d ?tr ?ps"
  let ?w="stage_width D trials (Suc i)"
  have ih: "domain ?tr=active_set(Suc i)" "lawful E c d ?tr"
    "mset(requests ?tr)=mset(requests inner)+mset(map (\<lambda>B. (B,d)) (stage_pads (Suc i) h))"
    using Suc.IH[of "Suc i"] Suc.prems by simp_all
  have lim: "deficit(Suc i)\<le>L" by (rule order_trans[OF _ Suc.prems(1)], rule power_increasing) simp_all
  have pass: "pass (Suc i) (active_set i)=(active_set(Suc i),?ps)" by simp
  note cover=computed_stage(1)[OF lim pass]
  have pos: "0<L" by (rule less_le_trans[OF _ lim]) simp
  have cap: "2*d\<le>Suc(64*(2^Suc i*trials))*?w"
    by (rule order_trans[OF stage_cap[where N=trials and j="Suc i" and d=d, folded scale]]) (use pos in auto)
  have children: "lawful E c d x" if "x\<in>set ?xs" for x using that ih(2)
    by (auto simp: pad_contents intro: lawful.child split: prod.splits)
  have node: "lawful E c d (Reconstruct (active_set i) ?w (64*(2^Suc i*trials)) ?xs)"
    by (rule lawful.node[OF _ _ cap children]) (use cover ih(1) in \<open>simp_all add: pad_domains stage_width_def\<close>)
  show ?case
  proof (cases "?ps=[]")
    case True
    have U: "active_set(Suc i)=active_set i" proof -
      have "\<Union>(set(peel_order out (active_set(Suc i)) ?ps))=active_set i"
        using cover by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)
      then show ?thesis by (simp only: True peel_order.simps; simp)
    qed
    have tr: "reconstruct_from d i (Suc h) inner=?tr" by (simp only: reconstruct_from_eqs Let_def if_P[OF True])
    have pads: "stage_pads i (Suc h)=stage_pads (Suc i) h" by (simp only: stage_pads.simps True; simp)
    show ?thesis using ih U by (simp only: tr pads; blast)
  next
    case False
    have tr: "reconstruct_from d i (Suc h) inner=Reconstruct (active_set i) ?w (64*(2^Suc i*trials)) ?xs"
      by (simp only: reconstruct_from_eqs Let_def if_not_P[OF False])
    have count: "mset(requests(reconstruct_from d i (Suc h) inner))=
        mset(requests inner)+mset(map (\<lambda>B. (B,d)) (stage_pads i (Suc h)))"
      by (simp only: tr requests.simps pad_requests stage_pads.simps map_append map_map mset_append ih(3);
          simp add: ac_simps comp_def case_prod_unfold)
    show ?thesis using node count by (simp only: tr layout.sel; blast)
  qed
qed
end
end
