section \<open>Budgeted search on 64-bit arrays\<close>
theory Ball_LLVM
  imports Ball
begin

abbreviation "ball_key_assn \<equiv> sint_assn' TYPE(64)"

sepref_def ball_push_impl is "uncurry4 heap_push"
  :: "(array_assn ball_key_assn)\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>d *\<^sub>a vid_assn\<^sup>k *\<^sub>a ball_key_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a array_assn ball_key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn"
  unfolding heap_push_def sift_up_prog_def heap_swap_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

sepref_def ball_pop_impl is "uncurry2 heap_pop"
  :: "(array_assn ball_key_assn)\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>d *\<^sub>a vid_assn\<^sup>k
      \<rightarrow>\<^sub>a array_assn ball_key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a ball_key_assn \<times>\<^sub>a vid_assn"
  unfolding heap_pop_def sift_down_prog_def min_child_prog_def heap_swap_def
  apply (annot_snat_const "TYPE(64)")
  by sepref

abbreviation "relax_state_assn \<equiv> array_assn ball_key_assn \<times>\<^sub>a array_assn vid_assn
  \<times>\<^sub>a array_assn ball_key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn"

sepref_def ball_settle_impl is "uncurry12 ball_arrays.bsettle_prog"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k
       *\<^sub>a (array_assn ball_key_assn)\<^sup>k *\<^sub>a ball_key_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
       *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
       *\<^sub>a vid_assn\<^sup>k *\<^sub>a ball_key_assn\<^sup>k *\<^sub>a relax_state_assn\<^sup>d \<rightarrow>\<^sub>a relax_state_assn"
  unfolding ball_arrays.bsettle_prog_def ball_arrays.brelax_prog_def for_loop_def
  apply (annot_snat_const "TYPE(64)")
  apply (annot_sint_const "TYPE(64)")

  by sepref_solver

sepref_register ball_arrays.bsettle_prog
lemma ball_guard:
  "ball_arrays.bcond = (\<lambda>(lab, seen, hk, hv, hn, pk, pv, pn, bud, stop, ik). doN {
    ne \<leftarrow> SPECc2 ''icmp_slt'' (<) 0 hn;
    go \<leftarrow> SPECc1 ''add'' Not stop;
    SPECc2 ''and'' (\<and>) ne go
  })"
  apply (rule ext)
  subgoal for s apply (cases s) subgoal for a b c d e f g
    by (cases g) (simp add: ball_arrays.bcond_def ball_arrays.bhn_def ball_arrays.bstopped_def)
    done
  done

sepref_def ball_impl is "uncurry14 ball_arrays.ball_prog"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k
       *\<^sub>a (array_assn ball_key_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a ball_key_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
       *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
       *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn ball_key_assn)\<^sup>d *\<^sub>a (array_assn vid_assn)\<^sup>d
       \<rightarrow>\<^sub>a array_assn ball_key_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a array_assn ball_key_assn
       \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a vid_assn \<times>\<^sub>a bool1_assn \<times>\<^sub>a ball_key_assn"
  unfolding ball_arrays.ball_prog_def ball_arrays.bloop_prog_def ball_guard ball_arrays.bbody_def
  apply (annot_snat_const "TYPE(64)")
  apply (annot_sint_const "TYPE(64)")
  by sepref_solver

declare ball_push_impl_def [llvm_inline] ball_pop_impl_def [llvm_inline] ball_settle_impl_def [llvm_inline]

lemmas (in bsearch) ball_impl_correct =
  llvm_costed_refinement[OF ball_impl.refine[to_hnr, unfolded APP_def] ball_search_correct]

declare ball_impl_def [llvm_inline]

end
