section \<open>The ball call used by the split\<close>
theory Split_Ball
  imports Ball_LLVM
begin

text \<open>At counter rollover, replace the old array with a cleared array before reusing
  epoch one. Between rollovers, only the counter changes.\<close>

abbreviation "epoch_last \<equiv> (9223372036854775807::nat)"

definition renew_prog where
  "renew_prog n marks e = doN {
    wrap \<leftarrow> SPECc2 ''icmp_eq'' (=) e epoch_last;
    MIf wrap (doN {
        marks \<leftarrow> mop_array_new vid_assn 0 n;
        RETURN (marks, 1)
      }) (doN {
        ASSERT (e + 1 < max_snat 64);
        t \<leftarrow> SPECc2 ''add'' (+) e 1;
        RETURN (marks,t)
      })
  }"

definition renew_cost :: "nat \<Rightarrow> nat \<Rightarrow> (string,nat) acost" where
  "renew_cost n e = cost ''icmp_eq'' 1 + cost ''if'' 1
    + (if e = epoch_last then cost'_narray_new n else cost ''add'' 1)"

lemma (in split_ctx) renew_prog_correct:
  assumes "e < 2^63"
  shows "renew_prog N seen e \<le> SPECT (emb (\<lambda>r. r = renew seen e) (lift_acost (renew_cost N e)))"
  unfolding renew_prog_def SPECc2_def mop_array_new_def mop_list_init_def
  apply (rule gwp_specifies_I)
  apply (refine_vcg \<open>-\<close>)
  using assms apply (simp_all add: renew_def max_snat_def emb'_def renew_cost_def
     lift_acost_propagate lift_acost_cost sym_cost_simps)
  done

lemma renew_amortized:
  assumes "n < epoch_last" "e \<le> epoch_last"
  shows "Sum_any (the_acost (renew_cost n e)) + (if e = epoch_last then 1 else Suc e) \<le> e + 8"
proof -
  have cost: "Sum_any (the_acost (renew_cost n e)) = (if e = epoch_last then n + 7 else 3)"
  proof (cases "e = epoch_last")
    case True show ?thesis
      unfolding renew_cost_def if_P[OF True]
      by (simp only: sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp add: add_ac)
  next
    case False show ?thesis
      unfolding renew_cost_def if_not_P[OF False]
      by (simp only: sum_credits_add sum_credits_single wfR2_add wfR2_cost; simp)
  qed
  show ?thesis using assms by (auto simp: cost)
qed

definition split_ball_prog where
  "split_ball_prog n st to eid cst mass cap e mem rid ban ex c b lab seen = doN {
    (seen,t) \<leftarrow> renew_prog n seen e;
    (lab, seen, pk, pv, pn, stop, ik) \<leftarrow>
      ball_arrays.ball_prog st to eid cst mass cap t mem rid ban ex c b lab seen;
    RETURN (lab, seen, t, pk, pv, pn, stop, ik)
  }"

context split_ctx
begin

theorem split_ball_prog_correct:
  assumes m: "marks_ok (lab,seen,e)" and c: "c<N" and pos: "0 \<le> cap"
    and classes: "length mem = N" "length ban = N"
      "\<forall>v<N. ok v \<longleftrightarrow> mem!v = rid \<and> ban!v \<noteq> ex"
    and range: "N < 2^62" "length (sto side) < 2^62" "cap < 2^62"
      "\<forall>i<length cst. \<bar>cst!i\<bar> < 2^62" "Suc b < 2^62"
  shows "split_ball_prog N (sst side) (sto side) (seid side) cst mass cap e mem rid ban ex c b lab seen
    \<le> SPECT (emb (\<lambda>(ls,ms,t,pk,pv,pn,stop,ik).
        ball side ok cap b c (lab,seen,e)
         = ((ls,ms,t), hlist pk pv pn, if stop then Some ik else None)
        \<and> marks_ok (ls,ms,t) \<and> pn \<le> b \<and> length pv = Suc b \<and> length pk = Suc b)
      (lift_acost (renew_cost N e + bsearch.ball_cost b)))"
proof -
  obtain seen1 t where rn: "renew seen e = (seen1,t)" by (cases "renew seen e")
  interpret B: bsearch N "sst side" "sto side" "seid side" cst ok mass c cap t
    by unfold_locales (use side_csr c pos in auto)
  have bounds: "B.sizes" "B.cbound" "B.okm mem rid ban ex"
    using range side_deg mlen classes by (auto simp: B.sizes_def B.cbound_def B.okm_def)
  have fresh: "length lab = N" "length seen1 = N" "\<forall>v<N. seen1 ! v \<noteq> t"
    using renew_fresh[OF m] m rn by (auto simp: marks_ok_def)
  have epoch: "e < 2^63" using m by (simp add: marks_ok_def)
  note raw = B.ball_prog_correct[OF bounds(3,2,1) range(5) fresh]
  show ?thesis
    unfolding split_ball_prog_def
    apply (rule gwp_specifies_I)
    apply (rule gwp_bindT_I)
    apply (rule gwp_use_spec[OF renew_prog_correct[OF epoch]])
    subgoal for pair
      apply (simp only: rn)
      subgoal premises eq
        unfolding eq prod.case
        apply (rule gwp_bindT_I)
        apply (rule gwp_use_spec[OF raw])
        subgoal for z
        proof -
          obtain ls ms pk pv pn stop ik where fields: "z = (ls,ms,pk,pv,pn,stop,ik)" by (cases z)
          assume res: "case z of (ls,ms,pk,pv,pn,stop,ik) \<Rightarrow> \<exists>h rem.
            B.brun (lab[c:=0],seen1[c:=t],[(0,c)],[],b,None) =
              Some (ls,ms,h,hlist pk pv pn,rem,if stop then Some ik else None) \<and>
            pn \<le> b \<and> length pk = Suc b \<and> length pv = Suc b"
          have answer: "ball side ok cap b c (lab,seen,e) = ((ls,ms,t),hlist pk pv pn,if stop then Some ik else None)"
            using res by (auto simp: ball_def rn fields)
          have marks: "marks_ok (ls,ms,t)" by (rule ball_call(1)[OF m c pos answer])
          show ?thesis
            unfolding fields prod.case
            apply (refine_vcg \<open>-\<close>)
            apply (rule emb_leI)
            subgoal using answer marks res by (auto simp: fields)
            by (simp add: lift_acost_propagate sym_cost_simps)
        qed
        done
      done
    done
qed
end
sepref_register ball_arrays.ball_prog

sepref_def split_ball_impl is "uncurry15 split_ball_prog"
  :: "vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k
       *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn ball_key_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k
       *\<^sub>a ball_key_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
       *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
       *\<^sub>a (array_assn ball_key_assn)\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>d
       \<rightarrow>\<^sub>a array_assn ball_key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn
       \<times>\<^sub>a array_assn ball_key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn
       \<times>\<^sub>a bool1_assn \<times>\<^sub>a ball_key_assn"
  unfolding split_ball_prog_def renew_prog_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

lemmas (in split_ctx) split_ball_impl_correct =
  llvm_costed_refinement[OF split_ball_impl.refine[to_hnr, unfolded APP_def] split_ball_prog_correct]

text \<open>The external function writes the result into a caller-owned slot so the
  calling convention uses a single pointer for the output.\<close>

definition [llvm_code]: "split_ball_into n st to eid cst mass cap e mem rid ban ex c b lab seen out \<equiv>
  doM {
    r \<leftarrow> split_ball_impl n st to eid cst mass cap e mem rid ban ex c b lab seen;
    ll_store r out
  }"

lemmas (in split_ctx) split_ball_into_correct =
  store_refined_result[OF split_ball_impl_correct, folded split_ball_into_def]

context bsearch
begin

corollary split_ball_credit_bound:
  assumes "N < epoch_last" "e \<le> epoch_last"
  defines "next \<equiv> if e = epoch_last then 1 else Suc e"
  shows "Sum_any (the_acost (renew_cost N e + ball_cost b + cost ''store'' 1)) + next
    \<le> e + 9 + 156 * Suc b * Suc (Discrete.log (Suc b))"
proof -
  have R: "wfR2 (renew_cost N e)" by (simp add: renew_cost_def)
  have B: "wfR2 (ball_cost b)"
    by (simp add: ball_cost_def bpop_charge_def bedge_charge_def bcond_cost_def bbody_fix_def
        settle_fix_def for_exit_cost_def for_it_cost_def wfR2_costmult wfR2_pop_cost wfR2_brelax_cost)
  have add: "Sum_any (the_acost (renew_cost N e + ball_cost b + cost ''store'' 1)) =
      Sum_any (the_acost (renew_cost N e)) + Sum_any (the_acost (ball_cost b)) + 1"
    by (simp only: sum_credits_add sum_credits_single R B wfR2_add wfR2_cost)
  show ?thesis using renew_amortized[OF assms(1,2)] ball_credit_bound[of b]
    unfolding add next_def by linarith
qed

end

declare split_ball_impl_def [llvm_inline]
export_llvm split_ball_into is "mikan_ball" file "../generated/mikan_ball.ll"

end
