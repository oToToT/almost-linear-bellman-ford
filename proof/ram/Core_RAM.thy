section \<open>The band answer on the RAM: scaling, then one Dijkstra pass\<close>
theory Core_RAM
  imports Scale_RAM Finish_RAM
begin

text \<open>
  The answer of \<open>staged_sssp.band_answer\<close>: run the scaling loop (\<open>rresult\<close>); on a potential,
  scale the row lengths, run Dijkstra (\<open>tdrun\<close>) and decode every label with the
  certificate \<open>T\<close>, which the program holds as an array.
\<close>

context band_scaling_ram
begin

definition rcore :: "int list \<Rightarrow> shortest_path_result tick" where
  rcore_flat: "rcore Tl = do {
     qo \<leftarrow> rresult;
     (case qo of None \<Rightarrow> tret Negative_Cycle
      | Some q \<Rightarrow> do {
          a \<leftarrow> step 1 ((2::int) ^ sb);
          g \<leftarrow> step 1 ((2::int) ^ sv);
          sc \<leftarrow> tmap 1 ((*) a) raw;
          s \<leftarrow> tdrun N (st True) (to True) sc q;
          ds \<leftarrow> tupt 19 (\<lambda>v. Some (Tl ! v - Tl ! 0 + g * (((fst s ! v + q ! v - q ! 0) div a - (Tl ! v - Tl ! 0)) div g))) 0 N;
          tret (Distances ds) }) }"

text \<open>The same program with the scaling of the weights and the decoding each as one step.\<close>

lemma rcore_def: "rcore Tl = do {
     qo \<leftarrow> rresult;
     (case qo of None \<Rightarrow> tret Negative_Cycle
      | Some q \<Rightarrow> do {
          a \<leftarrow> step 1 ((2::int) ^ sb);
          g \<leftarrow> step 1 ((2::int) ^ sv);
          sc \<leftarrow> step (2 * length raw + 1) (map ((*) a) raw);
          s \<leftarrow> tdrun N (st True) (to True) sc q;
          step (20 * N + 1) (Distances (map (\<lambda>v. Some (Tl ! v - Tl ! 0 + g * (((fst s ! v + q ! v - q ! 0) div a - (Tl ! v - Tl ! 0)) div g)))
            [0..<N])) }) }"
proof -
  have m: "\<And>a. tmap 1 ((*) a) raw = step (2 * length raw + 1) (map ((*) a) raw)"
    unfolding tmap_eq by (rule tick_eqI) simp_all
  have d: "\<And>f. do { ds \<leftarrow> tupt 19 f 0 N; tret (Distances ds) } = step (20 * N + 1) (Distances (map f [0..<N]))"
    by (rule tick_eqI) (simp_all add: tupt_eq)
  show ?thesis unfolding rcore_flat m d by (rule refl)
qed

lemma gE: "H.G.g = (2::int) ^ sv" unfolding sv ..

lemma saved_le: "H.G.saved \<le> H.G.H"
proof -
  obtain h c where sc: "scan_bits H.G.H H.G.checks = (h, c)" by (cases "scan_bits H.G.H H.G.checks")
  have "h \<le> H.G.H" using scan_bits_spec[OF sc] by blast
  then show ?thesis using sc by (simp add: H.G.saved_def)
qed

lemma length_raw: "length raw = length (to True)"
  using H.rows by (simp add: csr_def)

theorem rcore_spec:
  assumes Tl: "\<And>v. v < N \<Longrightarrow> Tl ! v = T v"
  shows "Some (tval (rcore Tl)) = band_answer"
    "real (ttime (rcore Tl)) \<le> (log 2 (real N * real W) + 3 - real H.G.saved) *
       (2740 * bill + real (16 * N + 8 * 2^kw + 13 * length ef + 25)) + real (4 * length H.input + 2 * N + 4)
     + real (24 * N + 10 + 2 * length (to True) + (2 * length (to True) + 1) * (14 * Discrete.log (length (to True) + 2) + 32))"
proof -
  let ?run = "H.G.result band_tagged"
  let ?D = "24 * N + 10 + 2 * length (to True) + (2 * length (to True) + 1) * (14 * Discrete.log (length (to True) + 2) + 32)"
  note RR = rresult_spec
  have "Some (tval (rcore Tl)) = band_answer \<and> ttime (rcore Tl) \<le> ttime rresult + ?D"
  proof (cases "fst ?run")
    case None
    have "tval rresult = None" using RR(1) None by simp
    then show ?thesis using None by (simp add: rcore_def band_answer_def solve_with_correction_def)
  next
    case (Some p)
    have nz: "0\<le>z" if edge: "(u,v,z)\<in>set(map (residue_graph.tilt p H.G.a) H.input)" for u v z
      by (rule H.G.final_lengths[where correct=band_tagged]; (rule band_sound | rule band_complete | fact Some | fact edge | assumption)+)
    have pre: "nonnegative_csr N (st True) (to True) H.scaled (H.price p)"
    proof -
      have csr: "csr N (st True) (to True) H.scaled" using H.rows by (simp add: csr_def)
      have nonneg: "0\<le>red (to True) H.scaled (H.price p) u e" if "u<N" "e\<in>set(out_edges (st True) u)" for u e
      proof -
        have "(u,(to True)!e,red (to True) H.scaled (H.price p) u e)\<in>set(rarcs N (st True) (to True) H.scaled (H.price p))"
          unfolding in_rarcs using that by blast
        then show ?thesis unfolding H.heap_lengths by (rule nz)
      qed
      show ?thesis using nonneg csr H.G.src by (simp add: nonnegative_csr_def)
    qed
    note DR = tdrun_spec[OF pre]
    let ?s = "tval (tdrun N (st True) (to True) H.scaled (H.price p))"
    have q: "tval rresult = Some (H.price p)" using RR(1) Some by simp
    have fh: "H.finish_heap p = Some (map (\<lambda>v. residue_graph.decode T p H.G.a H.G.g 0 v (fst ?s ! v)) [0..<N])"
      unfolding H.finish_heap_def DR(1) by (simp add: case_prod_unfold)
    have dec: "map (\<lambda>v. Some (Tl ! v - Tl ! 0 + H.G.g * (((fst ?s ! v + H.price p ! v - H.price p ! 0) div H.G.a - (Tl ! v - Tl ! 0)) div H.G.g))) [0..<N]
        = map Some (map (\<lambda>v. residue_graph.decode T p H.G.a H.G.g 0 v (fst ?s ! v)) [0..<N])"
    proof -
      interpret R: residue_graph H.input N T p H.G.a H.G.g by (rule H.G.residue_model)
      show ?thesis using Tl npos by (simp add: R.decode_def)
    qed
    have val: "Some (tval (rcore Tl)) = band_answer"
      using q fh dec Some by (simp add: rcore_def band_answer_def solve_with_correction_def aE[symmetric] gE[symmetric])
    have "ttime (rcore Tl) = ttime rresult + (1 + 1 + (2 * length raw + 1) +
        ttime (tdrun N (st True) (to True) H.scaled (H.price p)) + (20 * N + 1))"
      using q by (simp add: rcore_def aE[symmetric])
    then have "ttime (rcore Tl) \<le> ttime rresult + ?D" using DR(2) length_raw by simp
    then show ?thesis using val by simp
  qed
  then have A: "Some (tval (rcore Tl)) = band_answer" and B: "ttime (rcore Tl) \<le> ttime rresult + ?D" by simp_all
  show "Some (tval (rcore Tl)) = band_answer" by (rule A)
  have "real (ttime (rcore Tl)) \<le> real (ttime rresult) + real ?D" using B by (simp only: of_nat_add[symmetric] of_nat_le_iff)
  then show "real (ttime (rcore Tl)) \<le> (log 2 (real N * real W) + 3 - real H.G.saved) *
       (2740 * bill + real (16 * N + 8 * 2^kw + 13 * length ef + 25)) + real (4 * length H.input + 2 * N + 4) + real ?D"
    using RR(2) by linarith
qed

end

end
