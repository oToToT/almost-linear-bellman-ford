section \<open>Magnitudes: the core solver\<close>
theory Core_Mag
  imports Core_RAM Scale_Mag Finish_Mag
begin

text \<open>After the scaling loop the core stores \<open>2\<^sup>s\<^sup>h\<close>, \<open>2\<^sup>s\<^sup>a\<^sup>v\<^sup>e\<^sup>d \<le> 4N\<close>, the scaled weights, what the
  final Dijkstra pass stores, and the decoded distances. A decoded distance is
  \<open>T v - T 0 + g \<lfloor>(\<lfloor>(d v + q v - q 0) / a\<rfloor> - (T v - T 0)) / g\<rfloor>\<close>, so it is at most
  \<open>4 |T| + |d| + 2 |q| + g\<close> in absolute value.\<close>

lemma mag_absI: "\<bar>z\<bar> \<le> int B \<Longrightarrow> mag (z::int) \<le> B"
proof -
  assume a: "\<bar>z\<bar> \<le> int B"
  have "z \<le> int B" "- int B \<le> z" using a unfolding abs_le_iff by linarith+
  then show ?thesis unfolding mag_int_le by simp
qed

lemma mag_mult_div_int: "0 < (g::int) \<Longrightarrow> mag (g * (z div g)) \<le> mag z + mag g"
proof -
  assume g: "0 < g"
  have e: "g * (z div g) + z mod g = z" by (rule mult_div_mod_eq)
  have m: "0 \<le> z mod g" "z mod g < g" using g by simp_all
  have i: "int (mag z + mag g) = \<bar>z\<bar> + \<bar>g\<bar>" by simp
  have a: "z \<le> \<bar>z\<bar>" "- \<bar>z\<bar> \<le> z" "\<bar>g\<bar> = g" using g by simp_all
  have h1: "- (\<bar>z\<bar> + \<bar>g\<bar>) \<le> g * (z div g)" using e m a by linarith
  have h2: "g * (z div g) \<le> \<bar>z\<bar> + \<bar>g\<bar>" using e m a by linarith
  show ?thesis unfolding mag_int_le i using h1 h2 by simp
qed

lemma dist_entry:
  assumes g: "0 < (g::int)" and a: "0 < (a::int)"
  shows "mag (tv - tz + g * (((x + y - z) div a - (tv - tz)) div g)) \<le>
    2 * mag tv + 2 * mag tz + mag x + mag y + mag z + mag g"
proof -
  let ?Z = "(x + y - z) div a - (tv - tz)"
  have m1: "mag (g * (?Z div g)) \<le> mag ?Z + mag g" by (rule mag_mult_div_int[OF g])
  have m2: "mag ?Z \<le> mag ((x + y - z) div a) + mag (tv - tz)" by (rule mag_diff_le)
  have m3: "mag ((x + y - z) div a) \<le> mag (x + y - z)" by (rule mag_div_int[OF a])
  have m4: "mag (x + y - z) \<le> mag x + mag y + mag z"
    using mag_diff_le[of "x + y" z] mag_add_le[of x y] by linarith
  have m5: "mag (tv - tz) \<le> mag tv + mag tz" by (rule mag_diff_le)
  have m6: "mag (tv - tz + g * (?Z div g)) \<le> mag (tv - tz) + mag (g * (?Z div g))" by (rule mag_add_le)
  show ?thesis using m1 m2 m3 m4 m5 m6 by linarith
qed

lemma bits_pow_le: "0 < n \<Longrightarrow> 2 ^ Suc (bits n) \<le> 4 * n"
proof -
  assume n: "0 < n"
  have "2 ^ (bits n - 1) \<le> n" by (rule two_power_bits_le[OF n])
  moreover have "bits n = Suc (bits n - 1)" using bits_pos[OF n] by simp
  ultimately show ?thesis by (metis mult_le_mono2 power_Suc mult.assoc numeral_Bit0 numeral_One mult_2)
qed

context band_scaling_ram
begin

definition QJ :: nat where "QJ = 2 * N * 2^Sb.J"
definition Sd :: nat where "Sd = 2^sh * mag raw"
definition Bd :: nat where "Bd = N * (Sd + 2) + 4 * QJ + N + mag (st True)"
definition Bcore :: "nat \<Rightarrow> nat" where "Bcore MT = Bsc + Bd + 4 * MT + 2 * QJ + 8 * N"

theorem rcore_mag:
  assumes TlB: "\<forall>v<N. \<bar>Tl ! v\<bar> \<le> int MT" and B: "Bcore MT \<le> B"
  shows "tmag (rcore Tl) \<le> B \<and> mag (tval (rcore Tl)) \<le> B"
proof -
  have Bs: "Bsc \<le> B" using B unfolding Bcore_def by linarith
  note RM = rresult_mag[OF Bs]
  show ?thesis
  proof (cases "tval rresult")
    case None
    have t: "tmag (rcore Tl) = max (tmag rresult) 0" "tval (rcore Tl) = Negative_Cycle"
      using None by (simp_all add: rcore_def)
    show ?thesis unfolding t using RM(1) by simp
  next
    case (Some q)
    obtain p where run: "fst (H.G.result band_tagged) = Some p" and qp: "q = price p"
      using rresult_spec(1) Some by (cases "fst (H.G.result band_tagged)") auto
    have lq: "length q = N" using qp by simp
    have mq: "mag q + 2 * N \<le> QJ" using RM(2)[OF Some] unfolding QJ_def .
    have nz: "0\<le>z" if edge: "(u,v,z)\<in>set(map (residue_graph.tilt p H.G.a) H.input)" for u v z
      by (rule H.G.final_lengths[where correct=band_tagged]; (rule band_sound | rule band_complete | fact run | fact edge | assumption)+)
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
    let ?a = "(2::int) ^ sb"
    let ?g = "(2::int) ^ sv"
    let ?sc = "map ((*) ?a) raw"
    have pre': "nonnegative_csr N (st True) (to True) ?sc q" using pre qp aE by simp
    have ma: "mag ?a = 2^sh" by (rule mag_pow2_int)
    have S: "\<forall>e<length (to True). \<bar>?sc ! e\<bar> \<le> int Sd"
    proof (intro allI impI)
      fix e assume e: "e < length (to True)"
      then have er: "e < length raw" using length_raw by simp
      have r: "mag (raw ! e) \<le> mag raw" by (rule mag_list_elem) (use er in simp)
      have "mag (?sc ! e) = 2^sh * mag (raw ! e)" using er ma mag_mult_int[of ?a "raw ! e"] by simp
      also have "\<dots> \<le> Sd" unfolding Sd_def by (rule mult_le_mono2[OF r])
      finally have "mag (?sc ! e) \<le> Sd" .
      then show "\<bar>?sc ! e\<bar> \<le> int Sd" unfolding mag_int_le abs_le_iff by linarith
    qed
    have P: "\<forall>v<N. \<bar>q ! v\<bar> \<le> int QJ"
    proof (intro allI impI)
      fix v assume v: "v < N"
      have "mag (q ! v) \<le> mag q" by (rule mag_list_elem) (use v lq in simp)
      then have "mag (q ! v) \<le> QJ" using mq by linarith
      then show "\<bar>q ! v\<bar> \<le> int QJ" unfolding mag_int_le abs_le_iff by linarith
    qed
    have BD: "N * (Sd + 2) + 4 * QJ \<le> Bd" "N \<le> Bd" "mag (st True) \<le> Bd" unfolding Bd_def by simp_all
    note D = tdrun_mag[OF pre' S P BD]
    let ?s = "tval (tdrun N (st True) (to True) ?sc q)"
    obtain lab fin where dr: "drun N (st True) (to True) ?sc q = Some (lab, fin, [])"
      and inv: "dinv N (st True) (to True) ?sc q (lab, fin, [])" by (rule drun_final_unbounded[OF pre'])
    have sres: "?s = (lab, fin, [])" using tdrun_spec(1)[OF pre'] dr by simp
    have ll: "length lab = N" using dinv_facts(1)[OF inv] .
    let ?ds = "map (\<lambda>v. Some (Tl ! v - Tl ! 0 + ?g * (((fst ?s ! v + q ! v - q ! 0) div ?a - (Tl ! v - Tl ! 0)) div ?g))) [0..<N]"
    have tm: "tmag (rcore Tl) = max (tmag rresult) (max (mag ?a) (max (mag ?g) (max (mag ?sc)
        (max (tmag (tdrun N (st True) (to True) ?sc q)) (mag (Distances ?ds))))))"
      unfolding rcore_def tmag_simps tick_simps Some option.simps by (rule refl)
    have tv: "tval (rcore Tl) = Distances ?ds" unfolding rcore_def tick_simps Some option.simps by (rule refl)
    have g4: "mag ?g \<le> 4 * N"
    proof -
      have "(2::nat) ^ sv \<le> 2 ^ H.G.H" by (rule power_increasing[OF saved_le[unfolded sv]]) simp
      moreover have "(2::nat) ^ H.G.H \<le> 4 * N" by (rule bits_pow_le[OF npos])
      ultimately show ?thesis unfolding mag_pow2_int by linarith
    qed
    have J: "2^sh \<le> Bsc"
    proof -
      have "(2::nat) ^ sh \<le> 2 ^ Sb.J" by (rule power_increasing) (use shE in simp_all)
      then show ?thesis unfolding Bsc_def by linarith
    qed
    have msc: "mag ?sc \<le> Sd"
    proof (rule mag_map_le)
      fix x assume x: "x \<in> set raw"
      have "mag x \<le> mag raw" by (rule mag_list_elem[OF x])
      then have m2: "2^sh * mag x \<le> Sd" unfolding Sd_def by (rule mult_le_mono2)
      show "mag (?a * x) \<le> Sd" unfolding mag_mult_int ma by (rule m2)
    qed
    have SdB: "Sd \<le> Bd"
    proof -
      have b: "Sd + 2 \<le> N * (Sd + 2)" using mult_le_mono1[of 1 N "Sd + 2"] npos by simp
      have a: "Sd \<le> N * (Sd + 2)" by (rule le_trans[OF le_add1 b])
      show ?thesis unfolding Bd_def by (rule le_trans[OF a]) simp
    qed
    have mds: "mag ?ds \<le> 4 * MT + Bd + 2 * QJ + 4 * N"
    proof (rule mag_map_le)
      fix v assume "v \<in> set [0..<N]"
      then have v: "v < N" by simp
      have g0: "0 < ?g" "0 < ?a" by simp_all
      note E = dist_entry[OF g0, where tv = "Tl ! v" and tz = "Tl ! 0" and x = "fst ?s ! v" and y = "q ! v" and z = "q ! 0"]
      have t: "mag (Tl ! v) \<le> MT" "mag (Tl ! 0) \<le> MT" by (rule mag_absI, use TlB v npos in blast)+
      have l: "mag (fst ?s ! v) \<le> Bd"
      proof -
        have "mag (lab ! v) \<le> mag lab" by (rule mag_list_elem) (use v ll in simp)
        moreover have "mag lab \<le> Bd" using D(2) sres by simp
        ultimately show ?thesis using sres by simp
      qed
      have qv: "mag (q ! v) \<le> QJ" "mag (q ! 0) \<le> QJ" by (rule mag_absI, use P v npos in blast)+
      show "mag (Some (Tl ! v - Tl ! 0 + ?g * (((fst ?s ! v + q ! v - q ! 0) div ?a - (Tl ! v - Tl ! 0)) div ?g)))
          \<le> 4 * MT + Bd + 2 * QJ + 4 * N"
        unfolding mag_simps(7) using E t l qv g4 by linarith
    qed
    have t6: "mag ?ds \<le> B" using mds B unfolding Bcore_def by linarith
    have v: "mag (tval (rcore Tl)) \<le> B" unfolding tv mag_shortest_path_result.simps by (rule t6)
    have t2: "mag ?a \<le> B" using ma J B unfolding Bcore_def by linarith
    have t3: "mag ?g \<le> B" using g4 B unfolding Bcore_def by linarith
    have t4: "mag ?sc \<le> B" using msc SdB B unfolding Bcore_def by linarith
    have t5: "tmag (tdrun N (st True) (to True) ?sc q) \<le> B" using D(1) B unfolding Bcore_def by linarith
    have t: "tmag (rcore Tl) \<le> B" unfolding tm max.bounded_iff mag_shortest_path_result.simps using RM(1) t2 t3 t4 t5 t6 by blast
    show ?thesis using t v by simp
  qed
qed

end

end
