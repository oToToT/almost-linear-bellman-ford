section \<open>Residue scaling with the concrete recursive correction solver\<close>
theory Residue_Execution imports Adaptive_Heap begin

context scaling_graph
begin

definition corrections_at where
  "corrections_at h = (if (2::int)^(shift-h)*int negative\<le>2 then (SPrice (replicate N 0),[])
    else sloop (rev [h..<scales]) (replicate N 0) state0)"

definition solve_at where
  "solve_at h T = (case fst (corrections_at h) of SBug \<Rightarrow> None | SNeg \<Rightarrow> Some Negative_Cycle
    | SPrice pr \<Rightarrow> map_option finish_labels (decode_heap N st0 to0 w0 T ((!) pr) h))"
end

locale residue_execution = scaling_graph +
  fixes T :: "nat \<Rightarrow> int"
  assumes reachable_input: "\<And>v. v<N \<Longrightarrow> reachable W 0 v"
begin

lemma original_edge:
  assumes a: "(u,v,z)\<in>set W"
  obtains i where "i<M" "ef!i=u" "et!i=v" "z=w!i"
proof -
  obtain e where e: "u<N" "e\<in>set(out_edges st0 u)" "v=to0!e" "z=w0!e" using a unfolding in_arcs by blast
  have el: "e<length to0" by (rule out_edges_bound[OF compact_csr e(1,2)])
  show thesis using that[of "eid0!e"] e0[OF e(1,2)] e el by (simp add: w0_def)
qed

sublocale H: residue_csr N "max 1 negative" st0 to0 w0 "\<lambda>u v. w!eix u v" T
proof unfold_locales
  show "0<N" using sizes(1) .
  show "0<max 1 negative" by simp
  fix u v z assume a: "(u,v,z)\<in>set W"
  obtain i where i: "i<M" "ef!i=u" "et!i=v" "z=w!i" by (rule original_edge[OF a])
  have "u<N" "v<N" using ends[of i] i by (simp_all add: M_def)
  then show "u<N \<and> v<N \<and> z=w!eix u v \<and> -int(max 1 negative)\<le>z"
    using eix[OF i(1)] i negative_ge[OF i(1)] by simp
next
  show "\<And>v. v<N \<Longrightarrow> reachable W 0 v" by (rule reachable_input)
  show "csr N st0 to0 w0" by (rule compact_csr)
qed

abbreviation "free_scale \<equiv> H.G.a * int negative \<le> 2"
definition reduced_run where
  "reduced_run = (if free_scale then (SPrice (replicate N 0),[])
    else sloop (rev [H.G.saved..<scales]) (replicate N 0) state0)"

lemma saved_shift: "H.G.saved\<le>shift"
  using H.G.certified_bits(1) by (simp add: shift_def)

lemma kept_rounds:
  "fst reduced_run\<noteq>SBug \<and> (nonneg \<longrightarrow> fst reduced_run\<noteq>SNeg) \<and>
    list_all round_tree (snd reduced_run) \<and>
    length(snd reduced_run)\<le>(if free_scale then 0 else scales-H.G.saved)"
  "(\<not>free_scale \<and> fst reduced_run=SPrice pr) \<Longrightarrow> red_ok H.G.saved pr \<and> length pr=N"
proof -
  have loop: "fst reduced_run\<noteq>SBug \<and> (nonneg \<longrightarrow> fst reduced_run\<noteq>SNeg) \<and>
    list_all round_tree (snd reduced_run) \<and> length(snd reduced_run)\<le>scales-H.G.saved \<and>
    (\<forall>p. fst reduced_run=SPrice p \<longrightarrow> red_ok H.G.saved p \<and> length p=N)" if needs: "\<not>free_scale"
  proof -
    have neg: "negative\<noteq>0" using needs by (cases negative) simp_all
    have room: "H.G.saved\<le>scales" using neg saved_shift by (simp add: scales_def)
    have eq: "H.G.saved+(scales-H.G.saved)=scales" using room by simp
    have pb: "pbound 0 (replicate N 0)" by (simp add: pbound_def)
    note run=sloop_interval[where h=H.G.saved and k="scales-H.G.saved", unfolded eq, OF red0 pb sok0]
    show ?thesis using run needs unfolding reduced_run_def pbound_def by auto
  qed
  show "fst reduced_run\<noteq>SBug \<and> (nonneg \<longrightarrow> fst reduced_run\<noteq>SNeg) \<and>
      list_all round_tree (snd reduced_run) \<and> length(snd reduced_run)\<le>(if free_scale then 0 else scales-H.G.saved)"
    using loop by (cases free_scale) (simp_all add: reduced_run_def)
  show "(\<not>free_scale \<and> fst reduced_run=SPrice pr) \<Longrightarrow> red_ok H.G.saved pr \<and> length pr=N" using loop by blast
qed

lemma price_feasible:
  assumes got: "fst reduced_run=SPrice pr"
    and arc: "(u,v,z)\<in>set(map (residue_graph.tilt ((!) pr) H.G.a) W)"
  shows "0\<le>z"
proof (rule H.G.tilted_nonnegative[OF _ arc])
  fix i j x assume edge: "(i,j,x)\<in>set W"
  obtain t where t: "t<M" "ef!t=i" "et!t=j" "x=w!t" by (rule original_edge[OF edge])
  have bounds: "i<N" "j<N" using ends[of t] t by (simp_all add: M_def)
  show "0\<le>H.G.a*x+2+pr!i-pr!j"
  proof (cases free_scale)
    case True
    have pr: "pr=replicate N 0" using True got by (simp add: reduced_run_def)
    have low: "- int negative\<le>x" using negative_ge[OF t(1)] t(4) by simp
    have "H.G.a * (-int negative)\<le>H.G.a*x" by (intro mult_left_mono low) simp
    then show ?thesis using True bounds by (simp add: pr; linarith)
  next
    case False
    have red: "red_ok H.G.saved pr" using kept_rounds(2) got False by simp
    have unit: "(2::int)^shift=2^(shift-H.G.saved)*2^H.G.saved"
      using saved_shift by (simp only: power_add[symmetric]; simp)
    have a: "H.G.a=2^(shift-H.G.saved)" by (simp add: shift_def)
    have sw: "sw!t=x*2^shift" using t by (simp add: sw_def M_def)
    have div: "sw!t div 2^H.G.saved=H.G.a*x"
      by (simp only: sw unit a mult.assoc[symmetric]; simp add: mult.commute)
    have "0\<le>sw!t div 2^H.G.saved + 2 + pr!(ef!t)-pr!(et!t)" using red t(1) by (simp add: red_ok_def)
    then show ?thesis using div t by simp
  qed
qed

definition solve where
  "solve=(case fst reduced_run of SBug \<Rightarrow> None | SNeg \<Rightarrow> Some Negative_Cycle
    | SPrice pr \<Rightarrow> map_option finish_labels (H.finish_heap ((!) pr)))"

lemma solve_at_saved: "solve_at H.G.saved T = solve"
  by (simp only: solve_at_def corrections_at_def solve_def reduced_run_def H.executable_heap shift_def;
      simp)

theorem solve_correct: "\<exists>r. solve=Some r \<and> correct_shortest_paths fits_signed_64_bits N W 0 r"
proof (cases "fst reduced_run")
  case SBug then show ?thesis using kept_rounds(1) by blast
next
  case SNeg
  have "reachable_negative_cycle W 0" using SNeg kept_rounds(1) nonneg_of[OF reachable_input] by blast
  then show ?thesis using SNeg by (simp add: solve_def correct_shortest_paths_def)
next
  case (SPrice pr)
  have f: "\<And>u v z. (u,v,z)\<in>set(map (residue_graph.tilt ((!) pr) H.G.a) W) \<Longrightarrow> 0\<le>z" using price_feasible[OF SPrice] by blast
  show ?thesis
  proof (rule H.finish_heap_exact[where p="(!) pr"], fact f)
    fix xs assume run: "H.finish_heap ((!) pr)=Some xs" and len: "length xs=N"
      and clean: "\<not>reachable_negative_cycle W 0" and dist: "\<And>v. v<N \<Longrightarrow> is_shortest_distance W 0 v (xs!v)"
    show ?thesis using finish_labels_correct[OF clean len dist] SPrice run by (simp add: solve_def)
  qed
qed
end
end
