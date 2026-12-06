section \<open>Counting extractions and adjacency scans in a budgeted search\<close>
theory Queue_Work imports Budgeted_Trials begin

context ball_queue
begin

fun counted_search where
  "counted_search 0 z=(0::nat,z)"
| "counted_search (Suc k) z=(if bdone z then (0,z) else
     (let (n,r)=counted_search k (queue_step z) in (Suc n,r)))"

lemma counted_search_result:
  assumes live: "binv b z \<or> bdone z" and fuel: "bmeasure z\<le>k"
    and deg: "\<And>v. v<N \<Longrightarrow> deg st v<mass!v"
  shows "fst(counted_search k z)\<le>bmeasure z \<and> queue_search z=Some(snd(counted_search k z))"
  using live fuel
proof (induction k arbitrary: z)
  case 0
  have stop: "bdone z" using "0.prems"(2) by (cases z) (auto simp: bmeasure_def bdone_def)
  show ?case by (subst while_option_unfold) (simp add: stop)
next
  case (Suc k)
  show ?case
  proof (cases "bdone z")
    case True then show ?thesis by (subst while_option_unfold) simp
  next
    case False
    have I: "binv b z" using Suc.prems(1) False by blast
    note step=queue_step_live[OF I False deg]
    have dyn: "binv b (queue_step z) \<or> bdone (queue_step z)"
      using step by (cases "queue_step z") (auto simp: bdone_def)
    have limit: "bmeasure(queue_step z)\<le>k" using step Suc.prems(2) by arith
    obtain n r where res: "counted_search k (queue_step z)=(n,r)" by (cases "counted_search k (queue_step z)")
    have n: "Suc n\<le>bmeasure z" using Suc.IH[OF dyn limit, THEN conjunct1] step
      by (simp only: res fst_conv; arith)
    have ended: "queue_search(queue_step z)=Some r" using Suc.IH[OF dyn limit, THEN conjunct2] by (simp only: res snd_conv)
    have same: "queue_search z=queue_search(queue_step z)" by (subst while_option_unfold) (simp add: False)
    show ?thesis by (simp only: counted_search.simps if_not_P[OF False] res prod.case Let_def fst_conv snd_conv n same ended; simp)
  qed
qed

end

context queue_view
begin

abbreviation "extractions b \<equiv> fst(Q.counted_search (Suc b) (start b))"
abbreviation "row_scans b \<equiv> sum_list(map (\<lambda>p. deg st (snd p)) (records b))"

theorem budgeted_queue_work:
  "snd(Q.counted_search (Suc b) (start b))=settled b"
  "extractions b\<le>b+1" "row_scans b+length(records b)\<le>b"
proof -
  have init: "Q.binv b (start b)" by (rule Q.binit) simp_all
  have fuel: "Q.bmeasure(start b)=Suc b" by (simp add: Q.bmeasure_def)
  have limit: "Q.bmeasure(start b)\<le>Suc b" using fuel by simp
  note runs=Q.counted_search_result[OF disjI1[OF init] limit degrees]
  show "snd(Q.counted_search (Suc b) (start b))=settled b"
    using runs[THEN conjunct2] budget_post(1)[of b] by simp
  show "extractions b\<le>b+1" using runs[THEN conjunct1, unfolded fuel] by arith
  have ok: "snd p<N" if "p\<in>set(records b)" for p
    using budget_post(2)[of b, unfolded Q.ball_post_def] that by (cases p) auto
  have vol: "(\<Sum>(k,v)\<leftarrow>records b. mass!v)\<le>b" using budget_post(2)[of b, unfolded Q.ball_post_def] by blast
  have per: "Suc(deg st (snd p))\<le>mass!snd p" if "p\<in>set(records b)" for p
    using degrees[OF ok[OF that]] by simp
  have plus: "(\<Sum>p\<leftarrow>ps. Suc(deg st (snd p))) = (\<Sum>p\<leftarrow>ps. deg st (snd p))+length ps" for ps :: "helem list"
    by (induction ps) simp_all
  have bound: "(\<Sum>p\<leftarrow>records b. Suc(deg st (snd p)))\<le>(\<Sum>p\<leftarrow>records b. mass!snd p)" by (rule sum_list_mono[OF per])
  show "row_scans b+length(records b)\<le>b" using bound vol by (simp only: plus case_prod_unfold; linarith)
qed

end
end
