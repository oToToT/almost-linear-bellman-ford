section \<open>Public native answers after replaying proposed original edges\<close>
theory Hinted_Entry imports Entry "Mikan_Residue_LLVM.Proposed_Order" begin

definition [llvm_code]: "replay_dense ep ip m k t bp n s out \<equiv> doM {
  p \<leftarrow> ll_call (hint_fill_impl ep ip m k t bp); ll_call (mikan_dense_into p t n s out) }"
definition [llvm_code]: "replay_sparse ep ip m k t bp n s out \<equiv> doM {
  p \<leftarrow> ll_call (hint_fill_impl ep ip m k t bp); ll_call (mikan_sparse_into p t n s out) }"

context
  fixes es :: "arc list" and ids :: "nat list"
  assumes ne: "es\<noteq>[]" and fits: "length es+length ids<2^50"
begin

lemma hint_entry_checks:
  "input_ok n (hinted_arcs es ids) s=input_ok n es s"
  "check_status n (hinted_arcs es ids) s=check_status n es s"
  using fits by (auto simp: input_ok_def check_status_def hinted_wf[OF ne])
lemma hint_entry_post:
  "dense_entry_post n (hinted_arcs es ids) s = dense_entry_post n es s"
  "sparse_entry_post n (hinted_arcs es ids) s = sparse_entry_post n es s"
  by (auto intro!: ext simp: dense_entry_post_def sparse_entry_post_def hint_entry_checks
        hinted_result[OF ne] hinted_sparse_result[OF ne] split: prod.splits)

abbreviation "entry_args n ni s si \<equiv> index_vertex_assn n ni \<and>* index_vertex_assn s si"
abbreviation "entry_budget b old out \<equiv> ($ecredits b) \<and>* ($$ ''store'' 1) \<and>* \<upharpoonleft>ll_pto old out"
abbreviation "stored_answer pred repr out \<equiv>
  EXS r. (EXS x. \<up>(pred x) \<and>* repr x r) \<and>* \<upharpoonleft>ll_pto r out"

context fixes n s :: nat and buf :: "arc list"
  assumes space: "length buf=length(hinted_arcs es ids)"
begin

abbreviation "t \<equiv> length(hinted_arcs es ids)"

lemma buffer_sizes: "0<length es" "t=length es+length ids" "t<max_snat 64"
  using ne fits by (simp_all add: max_snat_def)

lemma checked_dense_consumer:
  "llvm_htriple
    ((entry_budget (dense_bound n t) old out \<and>* entry_args n ni s si)
      \<and>* array_assn index_arc_assn (hinted_arcs es ids) p \<and>* vid_assn t ti)
    (mikan_dense_into p ti ni si out)
    (\<lambda>_. (stored_answer (dense_entry_post n es s) (vid_assn \<times>\<^sub>a light_kbuf \<times>\<^sub>a array_assn bool1_assn) out
      \<and>* entry_args n ni s si) \<and>* array_assn index_arc_assn (hinted_arcs es ids) p \<and>* vid_assn t ti)"
  using mikan_dense_correct[where es="hinted_arcs es ids" and n=n and src=s and ep=p and mi=ti and ni=ni and si=si and out=out and old=old]
  by (simp only: hint_entry_post sep_conj_ac sep_conj_exists)

lemma checked_sparse_consumer:
  "llvm_htriple
    ((entry_budget (sparse_bound t) old out \<and>* entry_args n ni s si)
      \<and>* array_assn index_arc_assn (hinted_arcs es ids) p \<and>* vid_assn t ti)
    (mikan_sparse_into p ti ni si out)
    (\<lambda>_. (stored_answer (sparse_entry_post n es s) public_result_assn out \<and>* entry_args n ni s si)
      \<and>* array_assn index_arc_assn (hinted_arcs es ids) p \<and>* vid_assn t ti)"
  using mikan_sparse_correct[where es="hinted_arcs es ids" and n=n and src=s and ep=p and mi=ti and ni=ni and si=si and out=out and old=old]
  by (simp only: hint_entry_post sep_conj_ac sep_conj_exists)

lemma checked_sparse_hit_consumer:
  assumes hit: "n\<le>t+1" "dense_attempt n (hinted_arcs es ids) s \<noteq> None"
  shows "llvm_htriple
    ((entry_budget (180*t+200) old out \<and>* entry_args n ni s si)
      \<and>* array_assn index_arc_assn (hinted_arcs es ids) p \<and>* vid_assn t ti)
    (mikan_sparse_into p ti ni si out)
    (\<lambda>_. (stored_answer (sparse_entry_post n es s) public_result_assn out \<and>* entry_args n ni s si)
      \<and>* array_assn index_arc_assn (hinted_arcs es ids) p \<and>* vid_assn t ti)"
  using mikan_sparse_probe_correct[where es="hinted_arcs es ids" and n=n and src=s and ep=p and mi=ti and ni=ni and si=si and out=out and old=old, OF hit]
  by (simp only: hint_entry_post sep_conj_ac sep_conj_exists)

lemmas replay_dense_correct = replay_then_consume[OF refl buffer_sizes(1) refl buffer_sizes(2,3) space checked_dense_consumer, folded replay_dense_def]
lemmas replay_sparse_correct = replay_then_consume[OF refl buffer_sizes(1) refl buffer_sizes(2,3) space checked_sparse_consumer, folded replay_sparse_def]
lemmas replay_sparse_probe_correct = replay_then_consume[OF refl buffer_sizes(1) refl buffer_sizes(2,3) space checked_sparse_hit_consumer, folded replay_sparse_def]
end
end

export_llvm mikan_sparse_into is "mikan_sparse" mikan_dense_into is "mikan_dense"
  hint_fill_impl is "mikan_hint_fill" replay_dense is "mikan_replay_dense" replay_sparse is "mikan_replay_sparse"
  file "../generated/mikan_entry.ll"

end
