theory Mikan_Alloc_Width
  imports Mikan_RAM_LLVM.Band_W
begin

text \<open>The native target takes 64-bit allocation counts. A wide count
  can use the same allocation operation exactly when it fits unsigned;
  the exporter tests this with a truncate and zero-extend round trip.\<close>

lemma mikan_alloc_unat_cast:
  assumes "unat (n::'w::len word) < (2::nat)^64"
  shows "unat (ucast n :: 64 word) = unat n"
  using assms by (simp add: unat_ucast)

lemma mikan_alloc_roundtrip:
  fixes n :: "'w::len word"
  assumes "64 \<le> LENGTH('w)"
  shows "((ucast (ucast n :: 64 word) :: 'w word) = n)
      \<longleftrightarrow> unat n < (2::nat)^64"
proof -
  have up: "is_up (ucast :: 64 word \<Rightarrow> 'w word)"
    using assms unfolding is_up by simp
  have eq: "unat (ucast (ucast n :: 64 word) :: 'w word) = unat (ucast n :: 64 word)"
    by (rule unat_ucast_upcast[OF up])
  show ?thesis unfolding word_unat_eq_iff eq
  proof
    assume E: "unat (ucast n :: 64 word) = unat n"
    from unat_lt2p[of "ucast n :: 64 word"] show "unat n < (2::nat)^64" unfolding E by simp
  next
    assume "unat n < (2::nat)^64"
    then show "unat (ucast n :: 64 word) = unat n" by (rule mikan_alloc_unat_cast)
  qed
qed

lemma mikan_alloc_narrow_exact:
  fixes n :: "'w::len word"
  assumes "unat n < (2::nat)^64"
  shows "ll_malloc TYPE('a::llvm_rep) (ucast n :: 64 word) = ll_malloc TYPE('a) n"
  unfolding ll_malloc_def mikan_alloc_unat_cast[OF assms] by (rule refl)

lemma mikan_alloc_roundtrip_exact:
  fixes n :: "'w::len word"
  assumes "64 \<le> LENGTH('w)" "(ucast (ucast n :: 64 word) :: 'w word) = n"
  shows "ll_malloc TYPE('a::llvm_rep) (ucast n :: 64 word) = ll_malloc TYPE('a) n"
  by (rule mikan_alloc_narrow_exact, rule mikan_alloc_roundtrip[OF assms(1), THEN iffD1, OF assms(2)])

lemma mikan_alloc_checked_cost:
  fixes n :: "'w::len word"
  assumes L: "64 < LENGTH('w)" and N: "unat n < (2::nat)^64"
  shows "(doM {
     narrow \<leftarrow> ll_trunc n TYPE(64 word);
     restored \<leftarrow> ll_zext narrow TYPE('w word);
     fits \<leftarrow> ll_icmp_eq n restored;
     llc_if fits (ll_malloc TYPE('a::llvm_rep) narrow) on_failure
   }) = (doM {
     ll_consume (cost ''trunc'' 1);
     ll_consume (cost ''zext'' 1);
     ll_consume (cost ''icmp_eq'' 1);
     ll_consume (cost ''if'' 1);
     ll_malloc TYPE('a) n
   })"
proof -
  have D: "is_down' (ucast :: 'w word \<Rightarrow> 64 word)" using L by (simp add: is_down')
  have U: "is_up' (ucast :: 64 word \<Rightarrow> 'w word)" using L by (simp add: is_up')
  have R: "(ucast (ucast n :: 64 word) :: 'w word) = n"
    by (rule mikan_alloc_roundtrip[OF less_imp_le[OF L], THEN iffD2, OF N])
  show ?thesis by (simp add: llvm_prim_arith_setup.ll_trunc_simp[OF D]
    llvm_prim_arith_setup.ll_zext_simp[OF U] llvm_prim_arith_setup.ll_icmp_simps(1) R
    llvm_prim_ctrl_setup.llc_if_simps(1) mikan_alloc_narrow_exact[OF N] from_bool_def)
qed

ML_val \<open>
  if null (Thm_Deps.all_oracles @{thms mikan_alloc_roundtrip mikan_alloc_narrow_exact
      mikan_alloc_roundtrip_exact mikan_alloc_checked_cost})
  then writeln "The checked allocation-size round trip and narrowing are oracle-free"
  else error "Unexpected oracle dependency in allocation-size narrowing"
\<close>

end
