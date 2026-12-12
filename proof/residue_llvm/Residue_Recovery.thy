section \<open>Discharging the machine premises for every decoded vertex\<close>
theory Residue_Recovery imports Residue_Storage "Mikan_Residue.Residue_Scan" begin

unbundle bit_operations_syntax

lemma scan_registers:
  assumes init: "\<And>v. 0\<le>T v \<and> T v<2^b" and got: "residue_scan b h es seen T=(k,U)"
  shows "0\<le>U v \<and> U v<2^b"
using init got proof (induction es arbitrary: h seen T)
  case Nil then show ?case by simp
next
  case (Cons p es)
  obtain x y z where p: "p=(x,y,z)" by (cases p)
  show ?case
  proof (cases "h=0")
    case True then show ?thesis using Cons.prems by (simp add: p)
  next
    case more: False
    show ?thesis
    proof (cases "(seen(x:=True)) y")
      case True
      have rest: "residue_scan b (fst(trim_bits h (z+T x-T y))) es (seen(x:=True)) T=(k,U)"
        using Cons.prems(2) by (simp only: p residue_scan.simps Let_def if_not_P[OF more] if_P[OF True])
      show ?thesis by (rule Cons.IH[where T=T, OF Cons.prems(1) rest])
    next
      case False
      have val: "\<And>u. 0\<le>(T(y:=take_bit b (z+T x))) u \<and> (T(y:=take_bit b (z+T x))) u<2^b"
        using Cons.prems(1) by (simp add: take_bit_eq_mod)
      show ?thesis by (rule Cons.IH[where T="T(y:=take_bit b (z+T x))", OF val]) (use Cons.prems(2) in \<open>simp only: p residue_scan.simps Let_def if_not_P[OF more] if_not_P[OF False]\<close>)
    qed
  qed
qed

lemma shortest_heap_range:
  assumes dp: "dpre n st to sc pr" and v: "v<n" and ex: "is_shortest_distance (rarcs n st to sc pr) 0 v k"
  shows "0\<le>k" "k<2^252"
proof -
  let ?A="rarcs n st to sc pr"
  obtain p where p: "is_arc_walk ?A 0 p v" "walk_weight p=k" using ex unfolding is_shortest_distance_def by blast
  show "0\<le>k" using walk_nonneg[OF dp p(1)] p(2) by simp
  have n: "0<n" "int n\<le>2^62" using dp by (simp_all add: dpre_def)
  have heads: "\<forall>(a,b,c)\<in>set ?A. b<n" using rarcs_props[OF dp] by auto
  obtain q where q: "is_arc_walk ?A 0 q v" "length q<n" using short_walk[OF p(1) n(1) heads] by blast
  have k: "k\<le>walk_weight q" using ex q(1) unfolding is_shortest_distance_def by blast
  have l: "int(length q)\<le>2^62" using q(2) n(2) by linarith
  have m: "int(length q)*(2^128+2)\<le>(2::int)^62*(2^128+2)" by (rule mult_right_mono[OF l]) simp
  have prices: "\<bar>pr!0\<bar>\<le>2^250" "\<bar>pr!v\<bar>\<le>2^250" using dp n v unfolding dpre_def by auto
  show "k<2^252" using k walk_red_weight[OF dp q(1)] m prices by (simp add: abs_le_iff; linarith)
qed

context residue_execution
begin

lemma vertex_recovery:
  assumes got: "fst reduced_run=SPrice pr" and scan: "row_certificate H.G.H H.G.H W=(h,T)"
    and v: "v<N" and key: "is_shortest_distance (rarcs N st0 to0 H.scaled (H.price ((!) pr))) 0 v k"
  defines "q\<equiv>(k+pr!v-pr!0) div H.G.a" and "r\<equiv>T v-T 0"
  shows "recover_word q r (mask h)\<le>SPECT(emb (is_shortest_distance W 0 v) (ecredits 3))"
proof -
  have dp: "dpre N st0 to0 H.scaled (H.price ((!) pr))" by (rule retained_dpre[OF got])
  have h: "h=H.G.saved" using row_certificate_exact(2)[OF order_refl scan] by (simp only: H.G.saved_def)
  note keys=shortest_heap_range[OF dp v key]
  note p=retained_price_bound(2)[OF got]
  have mag: "\<bar>pr!v\<bar>\<le>2^250" "\<bar>pr!0\<bar>\<le>2^250" by (rule p[OF v], rule p[OF sizes(1)])
  have range: "-(2^253)\<le>k+pr!v-pr!0 \<and> k+pr!v-pr!0<2^253" using keys mag by (simp add: abs_le_iff; linarith)
  note sum=range[THEN conjunct1] range[THEN conjunct2]
  have a: "0<H.G.a" "1\<le>H.G.a" by simp_all
  have base: "-(2^253) div (1::int)\<le>-(2^253) div H.G.a"
    by (rule zdiv_mono2_neg[OF _ _ a(2)]) simp_all
  have lo: "-(2^253)\<le>q" using order_trans[OF base zdiv_mono1[OF sum(1) a(1)]] by (simp add: q_def)
  have up: "k+pr!v-pr!0\<le>2^253-1" using sum(2) by linarith
  have bound: "(2^253-1::int) div H.G.a\<le>(2^253-1) div 1" by (rule zdiv_mono2[OF _ _ a(2)]) simp_all
  have hi: "q<2^253" using order_trans[OF zdiv_mono1[OF up a(1)] bound] by (simp add: q_def)
  have pos: "0\<le>T u \<and> T u<2^H.G.H" for u by (rule scan_registers[OF _ scan[unfolded row_certificate_def]]) simp
  have size: "H.G.H\<le>65" using shift_le by (simp add: shift_def)
  have pow: "(2::int)^H.G.H\<le>2^65" by (rule power_increasing[OF size]) simp
  have r: "-(2^65)<r \<and> r<2^65" using pos[of v] pos[of 0] pow unfolding r_def by linarith
  have ex: "0\<le>((q-r) AND mask h)" "((q-r) AND mask h)<2^h" by (simp_all add: take_bit_eq_mask[symmetric] take_bit_eq_mod)
  have hp: "(2::int)^h\<le>2^65" by (rule power_increasing) (use h H.G.certified_bits(1) size in auto)
  have fit1: "q-r\<in>sints 256" by (rule sints_256) (use lo hi r in \<open>simp add: abs_less_iff; linarith\<close>)
  have fit2: "q-((q-r) AND mask h)\<in>sints 256" by (rule sints_256) (use lo hi ex hp in \<open>simp add: abs_less_iff; linarith\<close>)
  interpret R: residue_graph W N T "(!) pr" H.G.a H.G.g by (rule H.G.residue_model)
  have d: "is_shortest_distance R.rs 0 v k" using key by (simp only: H.heap_lengths)
  have ans: "is_shortest_distance W 0 v (q-((q-r) AND mask h))"
    using R.residue_distance[OF price_feasible[OF got] H.G.src d]
    by (simp add: R.decode_remainder q_def r_def h Let_def take_bit_eq_mask[symmetric] take_bit_eq_mod)
  show ?thesis by (rule order.trans[OF recover_word_correct[OF fit1 fit2] SPECT_emb_mono]) (use ans in simp)
qed

lemmas vertex_recovery_llvm = llvm_costed_refinement[OF
    recover_word_impl.refine[to_hnr, unfolded APP_def] vertex_recovery]

end
end
