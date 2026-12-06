section \<open>A residual divider using the local shell searches\<close>
theory Trace_Divider imports Local_Division Residual begin

definition trace_cores where
  "trace_cores mass pts D S L T =
    (case shells.lsearch mass pts None (64*D) S L T 0 of
       Light k l \<Rightarrow> Some (set (map snd (take k pts)),set (map snd (take l pts)))
     | _ \<Rightarrow> None)"

context settled_balls
begin

lemma trace_cores_post:
  assumes L: "0<L" and T: "T\<le>2^L" and S: "0<S" "25*L*bits(L-1)\<le>S"
  shows "case trace_cores mass pts D S L T of None \<Rightarrow> T\<le>8*vol (ball D)
    | Some (A,B) \<Rightarrow> s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>U \<and> vol A<(T+7) div 8 \<and>
       vol B-vol A\<le>fraction (vol A) (bits(T div vol A)-1) (24*L) \<and>
       (if outward then padded_split E c (Suc(D div S)) U B (U-A)
        else padded_split E c (Suc(D div S)) U (U-A) B)"
proof -
  let ?run = "shells.lsearch mass pts None (64*D) S L T 0"
  show ?thesis
  proof (cases "?run=Heavy")
    case True then show ?thesis using light_or_heavy[OF L T S] by (auto simp: trace_cores_def)
  next
    case False
    obtain k l r q where a: "?run=Light k l" "part k=ball r" "part l=ball q" "r\<le>q"
      "8*vol (ball r)<T"
      "vol (ball q)-vol (ball r)\<le>vol (ball r)*(bits(T div vol (ball r))-1) div (24*L)"
      "if outward then padded_split E c (Suc(D div S)) U (part l) (U-part k)
        else padded_split E c (Suc(D div S)) U (U-part k) (part l)"
      using light_or_heavy[OF L T S] False by blast
    have ab: "ball r\<subseteq>ball q" by (rule ball_mono[OF a(4)])
    have sub: "ball q\<subseteq>U" by (auto simp: oriented_ball_def)
    have small: "vol (ball r)<(T+7) div 8" using a(5) by presburger
    show ?thesis using a(6,7) ab sub small ball_contains_center[OF point(1), of E c outward r]
      by (simp only: trace_cores_def a(1-3) lresult.case option.case prod.case fraction_eq; blast)
  qed
qed

end

lemma oriented_ball_subgraph:
  "U\<subseteq>P \<Longrightarrow> oriented_ball E c U s out r\<subseteq>oriented_ball E c P s out r"
  unfolding oriented_ball_def walk_radius_def by fastforce

locale trace_divider = G: recursion V "(!) mass" L
  for V :: "nat set" and mass L +
  fixes E c D d and pts :: "bool\<Rightarrow>nat set\<Rightarrow>nat\<Rightarrow>helem list"
  assumes diam: "2\<le>d" "d\<le>4*card V"
    and traces: "\<And>U s out. U\<subseteq>V \<Longrightarrow> s\<in>U \<Longrightarrow> settled_balls E c U s out D mass (pts out U s)"
    and trace_mass: "\<And>U s out. U\<subseteq>V \<Longrightarrow> s\<in>U \<Longrightarrow> vol_pts mass (pts out U s)\<le>G.vol U"
begin

abbreviation "shells_limit \<equiv> max (384*L) (25*L*bits(L-1))"
abbreviation "width \<equiv> Suc(D div shells_limit)"
abbreviation "ball U s out \<equiv> oriented_ball E c U s out D"
abbreviation "core P out U s \<equiv> trace_cores mass (pts out U s) D shells_limit L (G.vol P)"
abbreviation "large_balls P s \<equiv> (\<forall>out. G.vol P\<le>8*G.vol (ball P s out))"

definition trial where
  "trial P U W s = (case core P True U s of Some(A,B) \<Rightarrow> Light_Direction True A B
   | None \<Rightarrow> (case core P False W s of Some(A,B) \<Rightarrow> Light_Direction False A B | None \<Rightarrow> Heavy_Directions))"

lemma direction:
  assumes U: "U\<subseteq>P" "P\<subseteq>V" and s: "s\<in>U"
  shows "case core P out U s of None \<Rightarrow> G.vol P\<le>8*G.vol (ball P s out)
    | Some(A,B) \<Rightarrow> s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>U \<and> G.vol A<(G.vol P+7) div 8 \<and>
      G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
      (if out then padded_split E c width U B (U-A) else padded_split E c width U (U-A) B)"
proof -
  have UV: "U\<subseteq>V" using U by blast
  interpret S: settled_balls E c U s out D mass "pts out U s" by (rule traces[OF UV s])
  have M: "G.vol P\<le>2^L" using G.vol_mono[OF U(2) subset_refl] G.mass_U by (simp add: G.vol_def)
  have L: "0<L" and cap: "0<shells_limit" using G.L_pos by simp_all
  have monotone: "G.vol (ball U s out)\<le>G.vol (ball P s out)"
    by (rule G.vol_mono[OF oriented_ball_subgraph[OF U(1)]]) (use U in \<open>auto simp: oriented_ball_def\<close>)
  show ?thesis using S.trace_cores_post[OF L M cap max.cobounded2] monotone
    by (cases "core P out U s") (auto simp: G.vol_def split: prod.splits)
qed

lemma collector:
  assumes P: "P\<subseteq>V"
  shows "local_division V ((!) mass) L P E c d width (trial P) (large_balls P)"
proof
  show "P\<subseteq>V" using P .
  show "1\<le>d" using diam by arith
  fix U W s assume U: "U\<subseteq>P" and W: "W\<subseteq>P" and s: "s\<in>U\<inter>W"
  have ds: "s\<in>U" "s\<in>W" using s by auto
  note both = direction[OF U P ds(1), of True] direction[OF W P ds(2), of False]
  show "trial P U W s=Heavy_Directions \<Longrightarrow> large_balls P s"
    using both by (auto simp: trial_def split: option.splits prod.splits bool.splits; metis (full_types))
  fix out A B
  show "trial P U W s=Light_Direction out A B \<Longrightarrow>
    s\<in>A \<and> A\<subseteq>B \<and> B\<subseteq>(if out then U else W) \<and> G.vol A<(G.vol P+7) div 8 \<and>
    G.vol B-G.vol A\<le>fraction (G.vol A) (bits(G.vol P div G.vol A)-1) (24*L) \<and>
    (if out then padded_split E c width U B (U-A) else padded_split E c width W (W-A) B)"
    using both by (auto simp: trial_def split: option.splits prod.splits)
qed

definition heavy_parts where
  "heavy_parts P s =
    (let ps=pts True P s; qs=pts False P s; h=384*L;
         (a,b)=the (hshells.hsearch mass ps (64*D) h (G.vol P) 1);
         (f,g)=the (hshells.hsearch mass qs (64*D) h (G.vol P) 1);
         outer=set(map snd (take b ps)) in
       [(outer-set(map snd (take f qs)),None),(outer\<inter>set(map snd (take g qs)),Some s),
        (P-set(map snd (take a ps)),None)])"

definition from_trials where
  "from_trials test P = (case local_division.collect ((!) mass) P (test P) (sorted_list_of_set P) P P of
      Some(Heavy_Center s) \<Rightarrow> heavy_parts P s
    | Some(Light_Cover out xs) \<Rightarrow> map (\<lambda>B. (B,None)) xs | None \<Rightarrow> [])"

abbreviation "local_parts \<equiv> from_trials trial"

abbreviation "param q \<equiv> if q=None then d else d div 2"

lemma heavy_parts_post:
  assumes P: "P\<subseteq>V" and s: "s\<in>P" and big: "large_balls P s"
  shows "padded_refinement E c width P (map fst (heavy_parts P s)) \<and>
    (\<forall>(B,q)\<in>set(heavy_parts P s). B\<subseteq>P \<and> (case q of None \<Rightarrow> 8*G.vol B\<le>7*G.vol P
     | Some u \<Rightarrow> u\<in>B \<and> directed_balls.compact_at (walk_radius E c P) D u B)) \<and>
    sum_list (map (\<lambda>(B,q). Phi L (G.vol B) (param q)) (heavy_parts P s))\<le>Phi L (G.vol P) d"
proof -
  interpret T: heavy_traces V mass L E c P s D "pts True P s" "pts False P s"
    by (unfold_locales; use traces[OF P s] in \<open>auto simp: settled_balls_def\<close>)
  let ?ps="pts True P s" and ?qs="pts False P s" and ?h="384*L"
  let ?o="\<lambda>k. set (map snd (take k ?ps))" and ?i="\<lambda>k. set (map snd (take k ?qs))"
  have cap: "384*L\<le>shells_limit" by simp
  note res=T.fixed_heavy_cover[OF P diam cap trace_mass[OF P s] trace_mass[OF P s] big[rule_format, of True] big[rule_format, of False]]
  obtain a b f g where runs:
    "hshells.hsearch mass ?ps (64*D) ?h (G.vol P) 1=Some(a,b)"
    "hshells.hsearch mass ?qs (64*D) ?h (G.vol P) 1=Some(f,g)"
    and inv: "padded_refinement E c width P [?o b-?i f,?o b\<inter>?i g,P-?o a]"
      "s\<in>?o b\<inter>?i g" "directed_balls.compact_at (walk_radius E c P) D s (?o b\<inter>?i g)"
      "8*G.vol (?o b-?i f)\<le>7*G.vol P" "8*G.vol (P-?o a)\<le>7*G.vol P"
      "Phi L (G.vol (?o b-?i f)) d+Phi L (G.vol (?o b\<inter>?i g)) (d div 2)+Phi L (G.vol (P-?o a)) d\<le>Phi L (G.vol P) d"
    using res by (simp only: Let_def; blast)
  have union: "\<Union>(set bs) = A" if "padded_refinement E c w A bs" for w A bs
    using that by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)
  have subsets: "?o b-?i f\<subseteq>P" "?o b\<inter>?i g\<subseteq>P" using union[OF inv(1)] by auto
  have shape: "heavy_parts P s=[(?o b-?i f,None),(?o b\<inter>?i g,Some s),(P-?o a,None)]"
    by (simp only: heavy_parts_def Let_def runs option.sel prod.case)
  show ?thesis using inv subsets by (simp add: shape add.assoc)
qed

theorem from_trials_correct:
  assumes P: "P\<subseteq>V"
    and test: "local_division V ((!) mass) L P E c d width (test P) (large_balls P)"
  shows "padded_refinement E c width P (map fst (from_trials test P)) \<and>
    (\<forall>(B,q)\<in>set(from_trials test P). B\<subseteq>P \<and> (case q of None \<Rightarrow> 8*G.vol B\<le>7*G.vol P
     | Some u \<Rightarrow> u\<in>B \<and> directed_balls.compact_at (walk_radius E c P) D u B)) \<and>
    sum_list (map (\<lambda>(B,q). Phi L (G.vol B) (param q)) (from_trials test P))\<le>Phi L (G.vol P) d"
proof -
  interpret C: local_division V "(!) mass" L P E c d width "test P" "large_balls P" by (rule test)
  have inc: "P\<inter>P\<subseteq>set(sorted_list_of_set P)" using G.finite_sub[OF P] by simp
  obtain r where r: "C.collect (sorted_list_of_set P) P P = Some r" and post: "C.cover_post P P r"
    using C.collect_correct[OF subset_refl subset_refl inc] by blast
  show ?thesis
  proof (cases r)
    case (Heavy_Center s)
    have h: "s\<in>P" "large_balls P s" using post by (simp only: Heavy_Center C.cover_post.simps; blast)+
    show ?thesis using heavy_parts_post[OF P h] unfolding from_trials_def by (simp only: r Heavy_Center option.case local_cover.case; blast)
  next
    case (Light_Cover out xs)
    have side: "C.side_post P xs" using post by (simp only: Light_Cover C.cover_post.simps if_cancel)
    have shape: "from_trials test P=map (\<lambda>B. (B,None)) xs" by (simp only: from_trials_def r Light_Cover option.case local_cover.case)
    show ?thesis using side unfolding C.side_post_def by (simp add: shape comp_def Phi_def mult.assoc)
  qed
qed

corollary local_parts_correct:
  assumes "P\<subseteq>V"
  shows "padded_refinement E c width P (map fst (local_parts P)) \<and>
    (\<forall>(B,q)\<in>set(local_parts P). B\<subseteq>P \<and> (case q of None \<Rightarrow> 8*G.vol B\<le>7*G.vol P
     | Some u \<Rightarrow> u\<in>B \<and> directed_balls.compact_at (walk_radius E c P) D u B)) \<and>
    sum_list (map (\<lambda>(B,q). Phi L (G.vol B) (param q)) (local_parts P))\<le>Phi L (G.vol P) d"
  by (rule from_trials_correct[where test=trial, OF assms collector[OF assms]])

lemma padded_mass:
  assumes ref: "padded_refinement E c w P cs" and P: "P\<subseteq>V"
  shows "G.vol P\<le>sum_list (map G.vol cs)"
  using ref P
proof (induction rule: padded_refinement.induct)
  case (split E c w P A B ls rs)
  have eq: "A\<union>B=P" using split.hyps(1) by (simp add: padded_split_def)
  have sub: "A\<subseteq>V" "B\<subseteq>V" using eq split.prems by blast+
  have le: "G.vol P\<le>G.vol A+G.vol B" using sum_Un_nat[OF G.finite_sub[OF sub(1)] G.finite_sub[OF sub(2)], of "(!) mass"]
    by (simp only: G.vol_def eq; arith)
  then show ?case using split.IH(1)[OF sub(1)] split.IH(2)[OF sub(2)] by simp
qed simp

lemma residual_contract_by:
  assumes X: "X\<subseteq>V"
    and test: "\<And>P. P\<subseteq>V \<Longrightarrow> local_division V ((!) mass) L P E c d width (test P) (large_balls P)"
  shows "residual_division X G.vol tau width E c (directed_balls.compact_at (walk_radius E c X) D) (from_trials test)"
proof
  fix A assume A: "A\<subseteq>X" and "G.vol X<2^tau*G.vol A"
  have sub: "A\<subseteq>V" using X A by blast
  note parts=from_trials_correct[where test=test, OF sub test[OF sub]]
  show ref: "padded_refinement E c width A (map fst (from_trials test A))" using parts by blast
  show "G.vol A\<le>sum_list (map (G.vol \<circ> fst) (from_trials test A))" using padded_mass[OF ref sub] by simp
  show "\<And>B q. (B,q)\<in>set(from_trials test A) \<Longrightarrow> B\<subseteq>A" using parts by blast
  show "\<And>B. (B,None)\<in>set(from_trials test A) \<Longrightarrow> 8*G.vol B\<le>7*G.vol A" using parts by force
  fix B u assume mem: "(B,Some u)\<in>set(from_trials test A)"
  have center: "u\<in>B" and small: "directed_balls.compact_at (walk_radius E c A) D u B" using parts mem by force+
  interpret BA: directed_balls "walk_radius E c A" by (rule walk_radius_directed)
  interpret BX: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  have mono: "walk_radius E c A x r y \<Longrightarrow> walk_radius E c X x r y" for x r y
    using A unfolding walk_radius_def by blast
  show "u\<in>B \<and> BX.compact_at D u B" using small center mono unfolding BA.compact_at_def BX.compact_at_def by blast
qed

lemmas residual_contract = residual_contract_by[where test=trial, OF _ collector]

end

end
