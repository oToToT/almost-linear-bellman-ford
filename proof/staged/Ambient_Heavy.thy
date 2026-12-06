section \<open>Reconstructing a heavy center in the ambient graph\<close>
theory Ambient_Heavy imports Queue_Traces begin

text \<open>Search only between radii 7D and 8D. Two paths through the
  center then have length at most 16D, allowing the child parameter to
  halve when D is the integer part of the parent parameter divided by 32.\<close>

definition ambient_radius :: "nat\<Rightarrow>nat\<Rightarrow>nat\<Rightarrow>nat" where
  "ambient_radius D h i=7*D+D*i div h"

definition thin_index where
  "thin_index h M f=List.find (\<lambda>i. f(Suc i)-f i\<le>M div h) [0..<h]"

lemma thin_index_found:
  fixes f :: "nat\<Rightarrow>nat"
  assumes h: "0<h" and total: "f h\<le>M"
  shows "\<exists>i. thin_index h M f=Some i \<and> i<h \<and> f(Suc i)-f i\<le>M div h"
proof (cases "thin_index h M f")
  case None
  have inc: "M div h < f(Suc i)-f i" if "i<h" for i
    using None that by (auto simp: thin_index_def find_None_iff)
  have grow: "i*Suc(M div h)\<le>f i" if "i\<le>h" for i using that
  proof (induction i)
    case 0 then show ?case by simp
  next
    case (Suc i)
    have j: "i<h" using Suc.prems by simp
    have a: "f i + Suc(M div h)\<le>f(Suc i)" using inc[OF j] by arith
    show ?case using add_le_mono1[OF Suc.IH[OF less_imp_le[OF j]], of "Suc(M div h)"] a by (simp add: add_ac)
  qed
  have "M < Suc(M div h)*h" using div_less_iff_less_mult[OF h, of M "Suc(M div h)"] by blast
  then show ?thesis using grow[OF order_refl] total by (simp only: mult.commute[of h]; linarith)
next
  case (Some i)
  show ?thesis using Some by (auto simp: thin_index_def find_Some_iff)
qed

definition ambient_shell where
  "ambient_shell mass pts D h M = (let
      rad=ambient_radius D h;
      prefix=\<lambda>i. upto (int(rad i)) pts;
      i=the(thin_index h M (\<lambda>j. vol_pts mass (prefix j)))
    in (set(map snd(prefix i)), set(map snd(prefix(Suc i)))))"

context settled_balls
begin

lemma ambient_shell_post:
  assumes scale: "D=4*gap" and h: "0<h" and total: "vol U\<le>M"
  defines "ab\<equiv>ambient_shell mass pts gap h M"
  shows "\<exists>r q. fst ab=ball r \<and> snd ab=ball q \<and> 7*gap\<le>r \<and> r\<le>q \<and> q\<le>8*gap \<and>
     r+gap div h\<le>q \<and> vol(snd ab)-vol(fst ab)\<le>M div h"
proof -
  let ?r="ambient_radius gap h" and ?f="\<lambda>j. vol_pts mass (upto (int(ambient_radius gap h j)) pts)"
  have last: "?r h=8*gap" using h by (simp add: ambient_radius_def)
  have bound: "?r i\<le>2*D" if "i\<le>h" for i
  proof -
    have "?r i\<le>?r h" unfolding ambient_radius_def by (intro add_left_mono div_le_mono mult_le_mono2 that)
    then show ?thesis by (simp add: last scale)
  qed
  have f: "?f i=vol(ball(?r i))" if "i\<le>h" for i by (rule prefix_mass[OF bound[OF that]])
  have small: "?f h\<le>M" by (simp only: f[OF order_refl]; rule order_trans[OF sum_mono2[OF finite] total]; auto simp: oriented_ball_def)
  obtain i where i: "thin_index h M ?f=Some i" "i<h" "?f(Suc i)-?f i\<le>M div h"
    using thin_index_found[where f="?f", OF h small] by blast
  have j: "i\<le>h" "Suc i\<le>h" using i(2) by simp_all
  have parts: "ab=(ball(?r i),ball(?r(Suc i)))" by (simp only: ab_def ambient_shell_def Let_def i(1) option.sel prefix[OF bound[OF j(1)]] prefix[OF bound[OF j(2)]])
  have diff: "gap*i div h+gap div h\<le>(gap*i+gap) div h" by (subst div_add1_eq) simp
  have space: "?r i+gap div h\<le>?r(Suc i)" using diff by (simp add: ambient_radius_def add_ac)
  show ?thesis using i(3) space bound[OF j(2)] by (intro exI[of _ "?r i"] exI[of _ "?r(Suc i)"])
    (simp only: parts fst_conv snd_conv f[OF j(1)] f[OF j(2)] scale; simp add: ambient_radius_def; arith)
qed

end

context csr_regions
begin

abbreviation "outer_points X s out \<equiv> queue_view.points N (st out) (to out) (eid out) cst X mass s (4*D) arrange"
abbreviation "outer_pair X s out \<equiv> ambient_shell mass (outer_points X s out) D (384*L) (G.vol X)"
abbreviation "outer_width \<equiv> Suc(D div (384*L))"

definition outer_pieces where
  "outer_pieces X s=(let (a,b)=outer_pair X s True; (f,g)=outer_pair X s False
    in [b-f,b\<inter>g,X-a])"

lemma outer_pair_geometry:
  assumes X: "X\<subseteq>V" and s: "s\<in>X"
  shows "\<exists>r q. fst(outer_pair X s out)=oriented_ball E c X s out r \<and>
    snd(outer_pair X s out)=oriented_ball E c X s out q \<and> 7*D\<le>r \<and> r\<le>q \<and> q\<le>8*D \<and>
    r+D div (384*L)\<le>q \<and> G.vol(snd(outer_pair X s out))-G.vol(fst(outer_pair X s out))\<le>G.vol X div (384*L)"
proof -
  interpret Wide: csr_regions V mass L N st to eid cst E c "4*D" d arrange by (rule csr_regions_axioms)
  interpret S: settled_balls E c X s out "4*D" mass "outer_points X s out" by (rule Wide.region_points(1)[OF X s])
  show ?thesis unfolding G.vol_def by (rule S.ambient_shell_post[OF refl]) (use G.L_pos in simp_all)
qed

theorem ambient_heavy_cover:
  assumes X: "X\<subseteq>V" and s: "s\<in>X" and scale: "32*D\<le>d"
    and heavy: "\<And>out. G.vol X<4*G.vol(oriented_ball E c X s out (7*D))"
  defines "xs\<equiv>outer_pieces X s"
  shows "padded_refinement E c outer_width X xs"
    "wd_le E c (xs!1) (d div 2)"
    "8*G.vol(xs!0)\<le>7*G.vol X" "8*G.vol(xs!2)\<le>7*G.vol X"
    "Phi L (G.vol(xs!0)) d+Phi L (G.vol(xs!1)) (d div 2)+Phi L (G.vol(xs!2)) d\<le>Phi L (G.vol X) d"
proof -
  let ?ball="oriented_ball E c X s" and ?h="384*L"
  obtain r q where o: "fst(outer_pair X s True)=?ball True r" "snd(outer_pair X s True)=?ball True q"
    "7*D\<le>r" "r\<le>q" "q\<le>8*D" "r+D div ?h\<le>q" "G.vol(?ball True q)-G.vol(?ball True r)\<le>G.vol X div ?h"
    using outer_pair_geometry[OF X s, of True] by auto
  obtain f g where i: "fst(outer_pair X s False)=?ball False f" "snd(outer_pair X s False)=?ball False g"
    "7*D\<le>f" "f\<le>g" "g\<le>8*D" "f+D div ?h\<le>g" "G.vol(?ball False g)-G.vol(?ball False f)\<le>G.vol X div ?h"
    using outer_pair_geometry[OF X s, of False] by auto
  let ?A="?ball True q-?ball False f" and ?B="?ball True q\<inter>?ball False g" and ?C="X-?ball True r"
  have xs: "xs=[?A,?B,?C]" by (simp only: xs_def outer_pieces_def case_prod_unfold Let_def o i)
  have width: "r+outer_width\<le>Suc q" "f+outer_width\<le>Suc g" using o(6) i(6) by simp_all
  have extent: "q\<le>2*(4*D)" "g\<le>2*(4*D)" using o(5) i(5) by simp_all
  note geom=heavy_padded_division[OF o(4) width(1) i(4) width(2) extent, where E=E and c=c and X=X and s=s]
  show "padded_refinement E c outer_width X xs" unfolding xs by (rule geom(1))
  interpret B: directed_balls "walk_radius E c X" by (rule walk_radius_directed)
  have weak: "wd_le E c ?B (d div 2)"
  proof (unfold wd_le_def, intro ballI)
    fix x y assume "x\<in>?B" "y\<in>?B"
    then have a: "walk_radius E c X x (2*(4*D)) s" "walk_radius E c X s (2*(4*D)) y" using geom(2) unfolding B.compact_at_def by blast+
    have len: "(2*(4*D))+(2*(4*D))\<le>d div 2" using scale by presburger
    show "\<exists>p. Correctness.walk E p \<and> hd p=x \<and> last p=y \<and> posc c p\<le>d div 2"
      using radius_mono[OF B.compose[OF a] len] unfolding walk_radius_def by blast
  qed
  show "wd_le E c (xs!1) (d div 2)" using weak by (simp add: xs)
  have sub: "?ball out z\<subseteq>X" for out z by (auto simp: oriented_ball_def)
  have nest: "?ball out a\<subseteq>?ball out b" if "a\<le>b" for out a b using radius_mono[OF _ that] by (auto simp: oriented_ball_def)
  have ge: "G.vol X\<le>8*G.vol(?ball out z)" if "7*D\<le>z" for out z
  proof -
    have inc: "G.vol(?ball out (7*D))\<le>G.vol(?ball out z)" by (rule G.vol_mono[OF nest[OF that] subset_trans[OF sub X]])
    show ?thesis using inc heavy[of out] by arith
  qed
  have side: "8*G.vol(X-?ball out z)\<le>7*G.vol X" if "7*D\<le>z" for out z
    unfolding G.vol_diff[OF sub X] using ge[OF that, of out] by arith
  have aa: "G.vol ?A\<le>G.vol(X-?ball False f)" by (rule G.vol_mono) (use sub X in blast)+
  show "8*G.vol(xs!0)\<le>7*G.vol X" using aa side[OF i(3), of False] by (simp add: xs; arith)
  show "8*G.vol(xs!2)\<le>7*G.vol X" using side[OF o(3), of True] by (simp add: xs)
  let ?kids="[Call ?A d [],Call ?B (d div 2) [],Call ?C d []]"
  have big: "(G.vol X+7) div 8\<le>G.vol(?ball True r)" "(G.vol X+7) div 8\<le>G.vol(?ball False f)"
    using ge[OF o(3), of True] ge[OF i(3), of False] by presburger+
  have split: "G.heavy_split X d ?kids" unfolding G.heavy_split_def
    apply (rule exI[of _ "?ball True r"], rule exI[of _ "?ball True q"], rule exI[of _ "?ball False f"], rule exI[of _ "?ball False g"],
      rule exI[of _ "Call ?A d []"], rule exI[of _ "Call ?B (d div 2) []"], rule exI[of _ "Call ?C d []"])
    using nest[OF o(4), of True] nest[OF i(4), of False] sub big o(7) i(7) by (simp add: G.h_def)
  have leaf: "G.wf(Call A k [])" if "A\<subseteq>V" "1\<le>k" "k\<le>4*card V" for A k
    by (rule G.wf.intros) (use that in auto)
  have kids: "\<forall>k\<in>set ?kids. G.wf k" using X sub diam by (auto intro!: leaf; blast)
  have wf: "G.wf(Call X d ?kids)" by (rule G.wf.intros) (use X s diam split kids in auto)
  show "Phi L (G.vol(xs!0)) d+Phi L (G.vol(xs!1)) (d div 2)+Phi L (G.vol(xs!2)) d\<le>Phi L (G.vol X) d"
    using G.children_phi[OF wf] by (simp add: xs G.phi_def add.assoc)
qed

end

end
