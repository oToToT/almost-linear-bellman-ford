section \<open>Local shell searches at the inherited radius\<close>
theory Fixed_Shells imports Peel_Padding begin

text \<open>A residual subdivision keeps its parent's distance scale even
  when the current set has few vertices. Both directions read settled
  distance records. The guarantees below use natural numbers at every
  graph size and the same integer shell tests as the verified solver.\<close>

locale settled_balls =
  fixes E :: "(nat \<times> nat) set" and c :: "nat \<Rightarrow> nat \<Rightarrow> int"
    and U :: "nat set" and s :: nat and outward :: bool and D :: nat
    and mass :: "nat list" and pts :: "helem list"
  assumes point: "s\<in>U" "0<mass!s" and finite: "finite U"
    and distinct: "distinct (map snd pts)"
    and prefix: "\<And>r. r\<le>2*D \<Longrightarrow> set (map snd (upto (int r) pts)) = oriented_ball E c U s outward r"
begin

abbreviation "ball r \<equiv> oriented_ball E c U s outward r"
abbreviation "vol A \<equiv> sum ((!) mass) A"
abbreviation "part k \<equiv> set (map snd (take k pts))"

lemma prefix_mass: "vol_pts mass (upto (int r) pts) = vol (ball r)" if "r\<le>2*D"
proof -
  define xs where "xs = upto (int r) pts"
  have cut: "xs @ dropWhile (\<lambda>(k,v). k\<le>int r) pts=pts" by (simp add: xs_def upto_def)
  have dist: "distinct (map snd xs)" using distinct by (subst (asm) cut[symmetric]) simp
  have "vol_pts mass xs = sum_list (map ((!) mass) (map snd xs))"
    by (simp add: vol_pts_def comp_def case_prod_unfold)
  also have "\<dots> = vol (set (map snd xs))" by (rule sum_list_distinct_conv_sum_set[OF dist])
  finally show ?thesis by (simp only: xs_def prefix[OF that])
qed

lemma ball_mono: "r\<le>r' \<Longrightarrow> ball r \<subseteq> ball r'" unfolding oriented_ball_def
  using radius_mono by auto

lemma center_mass: "0<vol (ball r)"
proof -
  have center: "s\<in>ball r" by (rule ball_contains_center[OF point(1)])
  have fin: "finite (ball r)" using finite by (simp add: oriented_ball_def)
  have "vol {s}\<le>vol (ball r)" by (rule sum_mono2[OF fin]) (use center in auto)
  then show ?thesis using point(2) by simp
qed

lemma prefix_count:
  "part (length (upto (int r) pts)) = ball r" if "r\<le>2*D"
proof -
  have "(upto (int r) pts) @ dropWhile (\<lambda>(k,v). k\<le>int r) pts=pts" by (simp add: upto_def)
  then have "take (length (upto (int r) pts)) pts = upto (int r) pts" by (metis append_eq_conv_conj)
  then show ?thesis using prefix[OF that] by simp
qed

text \<open>The light and heavy scans share an inherited width. S can be
  chosen as max(384 L, 25 L bits(L-1)).\<close>

theorem light_or_heavy:
  assumes L: "0<L" and T: "T\<le>2^L" and S: "0<S" "25*L*bits (L-1)\<le>S"
  defines "search \<equiv> shells.lsearch mass pts None (64*D) S L T 0"
  shows "(search=Heavy \<and> T\<le>8*vol (ball D)) \<or>
    (\<exists>k p r q. search=Light k p \<and> part k=ball r \<and> part p=ball q \<and>
       r\<le>q \<and> q\<le>D \<and> r + D div S \<le>q \<and> 8*vol (ball r)<T \<and>
       vol (ball q)-vol (ball r) \<le> vol (ball r)*(bits (T div vol (ball r))-1) div (24*L) \<and>
       (if outward then padded_split E c (Suc (D div S)) U (part p) (U-part k)
        else padded_split E c (Suc (D div S)) U (U-part k) (part p)))"
proof -
  interpret A: shells mass pts None "64*D" S L T .
  let ?r = "\<lambda>i. D*i div S"
  have rad: "A.rad i=int (?r i)" for i by (simp add: A.rad_def fraction_eq mult.assoc)
  have rS: "?r S=D" using S(1) by simp
  have le: "?r i\<le>D" if "i\<le>S" for i using A.rad_mono[OF that] by (simp only: rad rS of_nat_le_iff)
  have sz: "A.sz i=vol (ball (?r i))" if "i\<le>S" for i
    unfolding A.sz_def rad by (rule prefix_mass) (use le[OF that] in arith)
  have cnt: "part (A.cnt i)=ball (?r i)" if "i\<le>S" for i
    unfolding A.cnt_def rad by (rule prefix_count) (use le[OF that] in arith)
  have success: "A.lsearch 0\<noteq>Fail" by (rule A.lsearch_size_sensitive[OF _ T _ S(2)])
    (use center_mass[of 0] sz[of 0] L in auto)
  have complete: "A.lsearch i\<noteq>Unfinished" for i
    by (induction i rule: A.lsearch.induct) (subst A.lsearch.simps, auto simp: inc_le_def)
  show ?thesis
  proof (cases "A.lsearch 0")
    case Heavy
    obtain i where i: "i\<le>S" "(T+7) div 8 \<le> A.sz i" using A.lsearch_heavy[OF Heavy] by blast
    have "(T+7) div 8 \<le> A.sz S" using i A.sz_mono[OF i(1)] by simp
    then have "T\<le>8*vol (ball D)" by (simp only: sz[OF order_refl] rS; presburger)
    then show ?thesis using Heavy unfolding search_def by simp
  next
    case (Light k p)
    obtain i where i: "i\<le>S" "A.light_at i" "k=A.cnt(i-1)" "p=A.cnt i" "A.sz(i-1)<(T+7) div 8"
      using A.lsearch_light[OF Light] by auto
    have pos: "0<i" using i(2) by (simp add: A.light_at_def)
    have j: "i-1\<le>S" using i(1) by arith
    have add: "D*i=D*(i-1)+D" using pos by (cases i) (simp_all add: algebra_simps)
    have width: "?r (i-1)+D div S \<le> ?r i" unfolding add by (subst div_add1_eq) simp
    have pq: "part k=ball (?r (i-1))" "part p=ball (?r i)" using i cnt[OF j] cnt[OF i(1)] by simp_all
    have small: "8*vol (ball (?r (i-1)))<T" using i(5) by (simp only: sz[OF j]; presburger)
    have shell: "vol (ball (?r i))-vol (ball (?r (i-1))) \<le>
      vol (ball (?r (i-1)))*(bits (T div vol (ball (?r (i-1))))-1) div (24*L)"
      using i(2) by (simp only: A.light_at_def sz[OF j] sz[OF i(1)] fraction_eq; blast)
    have intersect: "U\<inter>ball z=ball z" for z by (auto simp: oriented_ball_def)
    have monotone: "?r (i-1) \<le> ?r i" using width by arith
    have sep: "?r (i-1) + Suc (D div S) \<le> Suc (?r i)" using width by simp
    have pad: "if outward then padded_split E c (Suc (D div S)) U (part p) (U-part k)
        else padded_split E c (Suc (D div S)) U (U-part k) (part p)"
      using oriented_split[OF subset_refl[of U] monotone sep, where E=E and c=c and s=s and outward=outward]
      by (simp only: pq intersect)
    show ?thesis unfolding search_def
      by (intro disjI2 exI[of _ k] exI[of _ p] exI[of _ "?r (i-1)"] exI[of _ "?r i"])
        (intro conjI, rule Light, rule pq(1), rule pq(2), rule monotone, rule le[OF i(1)], rule width,
          rule small, rule shell, rule pad)
  next
    case Unfinished then show ?thesis using complete[of 0] by contradiction
  next
    case Fail then show ?thesis using success by contradiction
  qed
qed

theorem thin_heavy_shell:
  assumes h: "0<h" and total: "vol_pts mass pts\<le>T"
  shows "\<exists>k p r q. hshells.hsearch mass pts (64*D) h T 1 = Some(k,p) \<and>
    part k=ball r \<and> part p=ball q \<and> D\<le>r \<and> r\<le>q \<and> q\<le>2*D \<and>
    r+D div h\<le>q \<and> vol (ball q)-vol (ball r)\<le>T div h"
proof -
  interpret H: hshells mass pts "64*D" h T .
  obtain k p where found: "H.hsearch 1=Some(k,p)" using H.hsearch_found[OF h total] by (cases "H.hsearch 1") auto
  obtain i where i: "1\<le>i" "i\<le>h" "k=H.hcnt(i-1)" "p=H.hcnt i" "H.hsz i-H.hsz(i-1)\<le>T div h"
    using H.hsearch_some[OF found] by blast
  let ?r = "\<lambda>j. D*(h+j) div h"
  have rad: "H.hrad j=int (?r j)" for j by (simp add: H.hrad_def fraction_eq mult.assoc)
  have endpoints: "?r 0=D" "?r h=2*D" using h by (simp_all add: algebra_simps div_add1_eq)
  have lo: "D\<le>?r j" for j using H.hrad_mono[of 0 j] by (simp only: rad endpoints of_nat_le_iff zero_le)
  have hi: "?r j\<le>2*D" if "j\<le>h" for j using H.hrad_mono[OF that] by (simp only: rad endpoints of_nat_le_iff)
  have j: "i-1\<le>h" using i(2) by arith
  have sz: "H.hsz j=vol (ball (?r j))" if "j\<le>h" for j by (simp only: H.hsz_def rad prefix_mass[OF hi[OF that]])
  have cnt: "part (H.hcnt j)=ball (?r j)" if "j\<le>h" for j by (simp only: H.hcnt_def rad prefix_count[OF hi[OF that]])
  have sum: "D*(h+i)=D*(h+(i-1))+D" using i(1) by (cases i) (simp_all add: algebra_simps)
  have width: "?r (i-1)+D div h\<le>?r i" unfolding sum by (subst div_add1_eq) simp
  have mono: "?r (i-1)\<le>?r i" using width by arith
  have shell: "vol (ball (?r i))-vol (ball (?r (i-1)))\<le>T div h" using i(5) by (simp only: sz[OF i(2)] sz[OF j])
  show ?thesis by (intro exI[of _ k] exI[of _ p] exI[of _ "?r (i-1)"] exI[of _ "?r i"] conjI,
    rule found, simp only: i(3) cnt[OF j], simp only: i(4) cnt[OF i(2)], rule lo, rule mono, rule hi[OF i(2)],
    rule width, rule shell)
qed

end

text \<open>The two heavy shell scans produce a local residual division.
  Its side children shrink and its middle child has a center. The
  existing product potential pays for this cover at the inherited d.\<close>

locale heavy_traces =
  G: recursion V "(!) mass" L +
  Out: settled_balls E c U s True D mass ps +
  In: settled_balls E c U s False D mass qs
  for V :: "nat set" and mass L E c U s D ps qs
begin

theorem fixed_heavy_cover:
  assumes U: "U\<subseteq>V" and d: "2\<le>d" "d\<le>4*card V" and S: "384*L\<le>S"
    and sizes: "vol_pts mass ps\<le>G.vol U" "vol_pts mass qs\<le>G.vol U"
    and out: "G.vol U\<le>8*G.vol (Out.ball D)" and inward: "G.vol U\<le>8*G.vol (In.ball D)"
  defines "h\<equiv>384*L" and "w\<equiv>Suc(D div S)"
  shows "\<exists>a b f g. hshells.hsearch mass ps (64*D) h (G.vol U) 1=Some(a,b) \<and>
    hshells.hsearch mass qs (64*D) h (G.vol U) 1=Some(f,g) \<and>
    (let A=Out.part b-In.part f; B=Out.part b \<inter> In.part g; C=U-Out.part a in
      padded_refinement E c w U [A,B,C] \<and> s\<in>B \<and>
      directed_balls.compact_at (walk_radius E c U) D s B \<and>
      8*G.vol A\<le>7*G.vol U \<and> 8*G.vol C\<le>7*G.vol U \<and>
      Phi L (G.vol A) d + Phi L (G.vol B) (d div 2) + Phi L (G.vol C) d \<le> Phi L (G.vol U) d)"
proof -
  have h: "0<h" using G.L_pos unfolding h_def by simp
  obtain a b r q where o: "hshells.hsearch mass ps (64*D) h (G.vol U) 1=Some(a,b)"
    "Out.part a=Out.ball r" "Out.part b=Out.ball q" "D\<le>r" "r\<le>q" "q\<le>2*D"
    "r+D div h\<le>q" "G.vol (Out.ball q)-G.vol (Out.ball r)\<le>G.vol U div h"
    using Out.thin_heavy_shell[OF h sizes(1)] by (auto simp only: G.vol_def)
  obtain f g v z where i: "hshells.hsearch mass qs (64*D) h (G.vol U) 1=Some(f,g)"
    "In.part f=In.ball v" "In.part g=In.ball z" "D\<le>v" "v\<le>z" "z\<le>2*D"
    "v+D div h\<le>z" "G.vol (In.ball z)-G.vol (In.ball v)\<le>G.vol U div h"
    using In.thin_heavy_shell[OF h sizes(2)] by (auto simp only: G.vol_def)
  let ?A = "Out.ball q-In.ball v" and ?B = "Out.ball q \<inter> In.ball z" and ?C = "U-Out.ball r"
  have narrow: "D div S\<le>D div h" by (rule div_le_mono2[OF h]) (use S in \<open>simp add: h_def\<close>)
  have rw: "r+w\<le>Suc q" "v+w\<le>Suc z" using narrow o(7) i(7) by (simp_all add: w_def)
  note shape = heavy_padded_division[OF o(5) rw(1) i(5) rw(2) o(6) i(6), where c=c and E=E and s=s and X=U]
  have center: "s\<in>?B" using ball_contains_center[OF Out.point(1), where E=E and c=c] by simp
  have subs: "Out.ball q\<subseteq>U" "In.ball z\<subseteq>U" by (auto simp: oriented_ball_def)
  have nests: "Out.ball r\<subseteq>Out.ball q" "In.ball v\<subseteq>In.ball z"
    by (rule Out.ball_mono[OF o(5)], rule In.ball_mono[OF i(5)])
  have inc: "G.vol (Out.ball D)\<le>G.vol (Out.ball r)" "G.vol (In.ball D)\<le>G.vol (In.ball v)"
    by (rule G.vol_mono[OF Out.ball_mono[OF o(4)]], use U nests subs in blast,
        rule G.vol_mono[OF In.ball_mono[OF i(4)]], use U nests subs in blast)
  have big: "(G.vol U+7) div 8\<le>G.vol (Out.ball r)" "(G.vol U+7) div 8\<le>G.vol (In.ball v)"
    using out inward inc by presburger+
  have diffs: "G.vol (U-Out.ball r)=G.vol U-G.vol (Out.ball r)"
    "G.vol (U-In.ball v)=G.vol U-G.vol (In.ball v)"
    by (rule G.vol_diff, use nests subs in blast, rule U, rule G.vol_diff, use nests subs in blast, rule U)
  have side1: "G.vol ?A\<le>G.vol (U-In.ball v)" by (rule G.vol_mono) (use U subs in auto)
  have compl: "8*(x-z)\<le>7*x" if "x\<le>8*z" for x z :: nat using that by arith
  have small_o: "8*(G.vol U-G.vol (Out.ball r))\<le>7*G.vol U" by (rule compl) (use out inc(1) in linarith)
  have small_i: "8*(G.vol U-G.vol (In.ball v))\<le>7*G.vol U" by (rule compl) (use inward inc(2) in linarith)
  have side: "8*G.vol ?A\<le>7*G.vol U" "8*G.vol ?C\<le>7*G.vol U"
    using side1[unfolded diffs(2)] small_i small_o by (simp only: diffs; linarith)+
  let ?kids = "[Call ?A d [], Call ?B (d div 2) [], Call ?C d []]"
  have hv: "G.heavy_split U d ?kids"
    unfolding G.heavy_split_def
    apply (rule exI[of _ "Out.ball r"], rule exI[of _ "Out.ball q"], rule exI[of _ "In.ball v"], rule exI[of _ "In.ball z"],
      rule exI[of _ "Call ?A d []"], rule exI[of _ "Call ?B (d div 2) []"], rule exI[of _ "Call ?C d []"])
    using nests subs big o(8) i(8) by (simp add: G.h_def h_def)
  have subpieces: "?A\<subseteq>V" "?B\<subseteq>V" "?C\<subseteq>V" using U subs by blast+
  have leaf: "G.wf (Call X j [])" if "X\<subseteq>V" "1\<le>j" "j\<le>4*card V" for X j
    by (rule G.wf.intros) (use that in auto)
  have child: "\<forall>k\<in>set ?kids. G.wf k" using subpieces d by (auto intro!: leaf)
  have wf: "G.wf (Call U d ?kids)" by (rule G.wf.intros) (use U d hv child Out.point(1) in auto)
  have price: "Phi L (G.vol ?A) d + Phi L (G.vol ?B) (d div 2) + Phi L (G.vol ?C) d \<le> Phi L (G.vol U) d"
    using G.children_phi[OF wf] by (simp add: G.phi_def add.assoc)
  show ?thesis by (rule exI[of _ a], rule exI[of _ b], rule exI[of _ f], rule exI[of _ g])
    (simp only: Let_def o i shape center side price simp_thms)
qed

end

end
