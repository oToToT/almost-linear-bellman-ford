section \<open>Concrete final heap and original signed answers\<close>
theory Adaptive_Heap imports Adaptive_SSSP "Mikan_Math.Compact_Solver" begin

unbundle bit_operations_syntax

lemma map_reduced_rows:
  assumes row: "\<And>u e. u<n \<Longrightarrow> e\<in>set(out_edges st u) \<Longrightarrow>
      (u,to!e,red to sc pr u e)=f(u,to!e,raw!e)"
  shows "rarcs n st to sc pr=map f (arcs n st to raw)"
  unfolding rarcs_def arcs_def map_concat map_map
  by (intro arg_cong[where f=concat] map_cong refl; simp add: comp_def row)

text \<open>The native decoder keeps the low word of each tree sum. Masking a
  wrapped difference gives the same remainder for every retained width.\<close>
lemma wrapped_excess:
  fixes x r :: int assumes h: "h\<le>b"
  shows "(take_bit b (take_bit b x - take_bit b r) AND mask h) = (x-r) mod 2^h"
proof -
  have eq: "take_bit b (take_bit b x - take_bit b r)=take_bit b (x-r)" by (rule take_bit_diff)
  show ?thesis by (simp only: take_bit_eq_mask[symmetric] eq take_bit_take_bit min_absorb1[OF h];
      simp add: take_bit_eq_mod)
qed

definition decode_heap where
  "decode_heap n st to raw T p h =
    (let sh=Suc(bits n)-h; a=(2::int)^sh
     in map_option (\<lambda>(lab,fin,heap). map (\<lambda>v.
       let q=(lab!v+p v-p 0) div a in q - ((q-(T v-T 0)) AND mask h)) [0..<n])
       (drun n st to (map ((*) a) raw) (map p [0..<n])))"

locale residue_csr =
  G: compact_integer_graph "arcs n st to raw" n 0 W w T
  for n W :: nat and st to :: "nat list" and raw :: "int list"
    and w :: "nat \<Rightarrow> nat \<Rightarrow> int" and T :: "nat \<Rightarrow> int" +
  assumes rows: "csr n st to raw"
begin

abbreviation "input \<equiv> arcs n st to raw"
abbreviation "scaled \<equiv> map ((*) G.a) raw"
abbreviation "price p \<equiv> map p [0..<n]"

definition finish_heap where
  "finish_heap p = map_option (\<lambda>(lab,fin,h).
     map (\<lambda>v. residue_graph.decode T p G.a G.g 0 v (lab!v)) [0..<n])
     (drun n st to scaled (price p))"

lemma executable_heap: "decode_heap n st to raw T p G.saved = finish_heap p"
proof -
  interpret R: residue_graph input n T p G.a G.g by (rule G.residue_model)
  show ?thesis by (simp only: decode_heap_def Let_def finish_heap_def R.decode_remainder
    take_bit_eq_mask[symmetric] take_bit_eq_mod)
qed

lemma heap_lengths: "rarcs n st to scaled (price p)=map (residue_graph.tilt p G.a) input"
proof -
  interpret R: residue_graph input n T p G.a G.g by (rule G.residue_model)
  have entry: "red to scaled (price p) u e=G.a*(raw!e)+2+p u-p(to!e)"
    if u: "u<n" and e: "e\<in>set(out_edges st u)" for u e
  proof -
    have el: "e<length to" by (rule out_edges_bound[OF rows u e])
    have "e<length raw" "to!e<n" using rows el by (simp_all add: csr_def)
    then show ?thesis using u by (simp add: red_def)
  qed
  show ?thesis by (rule map_reduced_rows) (simp add: R.tilt_def entry)
qed

text \<open>Return the label vector produced by the same stale-entry heap loop
  as the verified entry. At this level costs and array indices are mathematical
  integers and naturals. Empty-heap termination follows from its step measure.\<close>
theorem finish_heap_exact:
  assumes feasible: "\<And>u v z. (u,v,z)\<in>set(map (residue_graph.tilt p G.a) input) \<Longrightarrow> 0\<le>z"
  obtains xs where "finish_heap p=Some xs" "length xs=n" "\<not>reachable_negative_cycle input 0"
    "\<And>v. v<n \<Longrightarrow> is_shortest_distance input 0 v (xs!v)"
proof -
  interpret R: residue_graph input n T p G.a G.g by (rule G.residue_model)
  have pre: "nonnegative_csr n st to scaled (price p)"
  proof -
    have csr: "csr n st to scaled" using rows by (simp add: csr_def)
    have nonneg: "0\<le>red to scaled (price p) u e" if "u<n" "e\<in>set(out_edges st u)" for u e
    proof -
      have "(u,to!e,red to scaled (price p) u e)\<in>set(rarcs n st to scaled (price p))"
        unfolding in_rarcs using that by blast
      then show ?thesis unfolding heap_lengths by (rule feasible)
    qed
    show ?thesis using nonneg csr G.src by (simp add: nonnegative_csr_def)
  qed
  obtain lab fin where run: "drun n st to scaled (price p)=Some(lab,fin,[])"
    and inv: "dinv n st to scaled (price p) (lab,fin,[])" by (rule drun_final_unbounded[OF pre])
  let ?xs="map (\<lambda>v. R.decode 0 v (lab!v)) [0..<n]"
  have answer: "finish_heap p=Some ?xs" by (simp add: finish_heap_def run)
  have exact: "is_shortest_distance input 0 v (?xs!v)" if v: "v<n" for v
  proof -
    obtain path where path: "is_arc_walk input 0 path v" using G.reach[OF v] unfolding reachable_def by blast
    have rr: "reachable R.rs 0 v" unfolding reachable_def by (rule exI, rule R.forward[OF path, THEN conjunct1])
    have flag: "fin!v" using dijkstra_final_unbounded(1)[OF pre inv v, unfolded heap_lengths] rr by simp
    have dist: "is_shortest_distance R.rs 0 v (lab!v)" by (rule dijkstra_final_unbounded(2)[OF pre inv v flag, unfolded heap_lengths])
    have "is_shortest_distance input 0 v (R.decode 0 v (lab!v))" by (rule R.residue_distance; (fact feasible | fact G.src | fact dist))
    then show ?thesis using v by simp
  qed
  have no: "\<not>reachable_negative_cycle input 0" by (rule R.original_cycles; (fact feasible | fact G.src))
  show thesis by (rule that[OF answer _ no exact]) simp
qed

theorem direct_heap:
  assumes small: "G.a * int W \<le> 2"
  obtains xs where "finish_heap (\<lambda>_.0)=Some xs" "length xs=n" "\<not>reachable_negative_cycle input 0"
    "\<And>v. v<n \<Longrightarrow> is_shortest_distance input 0 v (xs!v)"
proof -
  have nz: "0\<le>G.a*z+2+0-0" if "(u,v,z)\<in>set input" for u v z
  proof -
    have le: "-int W\<le>z" using G.arcs[OF that] by blast
    from mult_left_mono[OF le, of G.a] small show ?thesis by simp
  qed
  have f: "\<And>u v z. (u,v,z)\<in>set(map (residue_graph.tilt (\<lambda>_.0) G.a) input) \<Longrightarrow> 0\<le>z"
    by (rule G.tilted_nonnegative[OF nz])
  show thesis
    apply (rule finish_heap_exact[where p="\<lambda>_.0"])
     apply (fact f)
    by (rule that; assumption)
qed
end
end
