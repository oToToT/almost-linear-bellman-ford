section \<open>Executable finite balls by deterministic label setting\<close>
theory Finite_Ball imports "Mikan_Staged.Peel_Padding" begin

text \<open>A record stores one plus the remaining radius. Zero is an
  unreached vertex. Settling the largest record is Dijkstra's minimum-key
  step in these coordinates. Each vertex is settled at most once.\<close>

fun largest_record :: "('a \<times> nat) \<Rightarrow> ('a \<times> nat) list \<Rightarrow> 'a \<times> nat" where
  "largest_record p []=p"
| "largest_record p (x#xs)=largest_record (if snd p<snd x then x else p) xs"

lemma largest_member: "largest_record p xs\<in>insert p (set xs)"
  by (induction xs arbitrary: p) (auto split: if_splits)
lemma largest_bound: "b\<in>insert p (set xs) \<Longrightarrow> snd b\<le>snd(largest_record p xs)"
proof (induction xs arbitrary: p b)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  let ?q="if snd p<snd a then a else p"
  have q: "snd ?q\<le>snd(largest_record ?q xs)" by (rule Cons.IH) simp
  show ?case using Cons.prems Cons.IH[where p="?q" and b=b] q
    by (cases "b\<in>set xs"; auto split: if_splits; linarith)
qed

definition advance where "advance E c u m xs=map (\<lambda>(v,b). (v,max b (if (u,v)\<in>E then m-nat(c u v) else 0)))
      (filter (\<lambda>z. fst z\<noteq>u) xs)"
fun settle_ball where
  "settle_ball E c 0 xs=[]"
| "settle_ball E c (Suc k) []=[]"
| "settle_ball E c (Suc k) (p#ps)=(let (u,m)=largest_record p ps in
    if m=0 then [] else u#settle_ball E c k (advance E c u m (p#ps)))"

lemma settle_code [code]:
  "settle_ball E c k xs = (if k=0 then [] else case xs of [] \<Rightarrow> []
    | p#ps \<Rightarrow> (let (u,m)=largest_record p ps in if m=0 then []
          else u#settle_ball E c (k-1) (advance E c u m xs)))"
  by (cases k; cases xs; simp split: prod.splits)

definition seeded where
  "seeded E c xs t=(\<exists>a b p. (a,b)\<in>set xs \<and> Correctness.walk E p \<and> set p\<subseteq>fst ` set xs
    \<and> hd p=a \<and> last p=t \<and> posc c p<b)"

lemma advance_member:
  "(v,b)\<in>set(advance E c u m xs) \<longleftrightarrow> v\<noteq>u \<and>
      (\<exists>z. (v,z)\<in>set xs \<and> b=max z (if (u,v)\<in>E then m-nat(c u v) else 0))"
  by (auto simp: advance_def image_iff split: prod.splits)
lemma advance_vertices: "fst ` set(advance E c u m xs) = fst ` set xs - {u}"
  by (auto simp: advance_def image_iff split: prod.splits; force)

lemma advance_exact:
  assumes picked: "(u,m)\<in>set xs" and largest: "\<And>a b. (a,b)\<in>set xs \<Longrightarrow> b\<le>m" and pos: "0<m"
  shows "seeded E c xs t=(t=u \<or> seeded E c (advance E c u m xs) t)"
proof -
  let ?new="advance E c u m xs"
  let ?V="fst ` set xs"
  have uv: "u\<in>?V" using picked by force
  have stay: "(a,max b (if (u,a)\<in>E then m-nat(c u a) else 0))\<in>set ?new"
    if "a\<noteq>u" "(a,b)\<in>set xs" for a b using that by (simp add: advance_member; blast)
  show ?thesis
  proof
    assume "seeded E c xs t"
    then obtain a b p where p: "(a,b)\<in>set xs" "Correctness.walk E p" "set p\<subseteq>?V" "hd p=a" "last p=t" "posc c p<b"
      unfolding seeded_def by blast
    have nonempty: "p\<noteq>[]" using p(2) by (simp add: walk_def)
    show "t=u \<or> seeded E c ?new t"
    proof (cases "u\<in>set p")
      case False then have ne: "a\<noteq>u" using nonempty p(4) hd_in_set by blast
      have sub: "set p\<subseteq>fst ` set ?new" using p(3) False by (simp add: advance_vertices; blast)
      have len: "posc c p<max b (if (u,a)\<in>E then m-nat(c u a) else 0)" using p(6) by simp
      then show ?thesis using stay[OF ne p(1)] p sub unfolding seeded_def by blast
    next
      case True
      obtain q l where part: "p=q@u#l" "u\<notin>set l" using split_list_last[OF True] by blast
      show ?thesis
      proof (cases l)
        case Nil then show ?thesis using part p(5) by simp
      next
        case (Cons v vs)
        have path: "Correctness.walk E (u#v#vs)" using walk_appendD2[OF p(2)[unfolded part(1) Cons]] by simp
        have e: "(u,v)\<in>E" "Correctness.walk E (v#vs)" using path by (simp_all add: walk_def)
        have cap: "posc c (u#v#vs)<m" using p(6) largest[OF p(1)] by (simp only: part(1) Cons posc_append[of c q u "v#vs"]; arith)
        have avail: "posc c (v#vs)<m-nat(c u v)" using cap by simp
        have sub: "set(v#vs)\<subseteq>fst ` set ?new" using p(3) part by (simp only: advance_vertices part(1) Cons set_append list.set; blast)
        have "v\<in>?V" using p(3) part(1) Cons by auto
        then obtain z where z: "(v,z)\<in>set xs" by force
        have key: "(v,max z (m-nat(c u v)))\<in>set ?new" using stay[OF _ z] part(2) e(1) by (auto simp: Cons)
        have len: "posc c (v#vs)<max z (m-nat(c u v))" using avail by simp
        have t: "last(v#vs)=t" using p(5) by (simp add: part(1) Cons)
        show ?thesis unfolding seeded_def by (intro disjI2 exI[of _ v] exI[of _ "max z (m-nat(c u v))"] exI[of _ "v#vs"]) (use key e sub len t in simp)
      qed
    qed
  next
    assume "t=u \<or> seeded E c ?new t"
    then show "seeded E c xs t"
    proof
      assume "t=u" then show ?thesis unfolding seeded_def
        by (intro exI[of _ u] exI[of _ m] exI[of _ "[u]"]) (use picked pos uv in simp)
    next
      assume "seeded E c ?new t"
      then obtain v b p where p: "(v,b)\<in>set ?new" "Correctness.walk E p" "set p\<subseteq>fst ` set ?new" "hd p=v" "last p=t" "posc c p<b"
        unfolding seeded_def by blast
      obtain z where z: "(v,z)\<in>set xs" "b=max z (if (u,v)\<in>E then m-nat(c u v) else 0)" using p(1) unfolding advance_member by blast
      have sub: "set p\<subseteq>?V" using p(3)[unfolded advance_vertices] by blast
      show ?thesis
      proof (cases "posc c p<z")
        case True show ?thesis unfolding seeded_def by (intro exI[of _ v] exI[of _ z] exI[of _ p]) (use z(1) p sub True in simp)
      next
        case False
        have e: "(u,v)\<in>E" and cap: "nat(c u v)+posc c p<m" using p(6) z(2) False by (auto simp: max_def less_diff_conv add.commute split: if_splits)
        obtain ps where ps: "p=v#ps" using p(2,4) by (cases p; auto simp: walk_def)
        have w: "Correctness.walk E (u#p)" using e p(2) by (simp add: ps walk_def)
        show ?thesis unfolding seeded_def by (intro exI[of _ u] exI[of _ m] exI[of _ "u#p"])
          (use picked uv w sub p(5) cap in \<open>simp add: ps\<close>)
      qed
    qed
  qed
qed

lemma settle_exact:
  assumes "length xs\<le>k"
  shows "t\<in>set(settle_ball E c k xs) \<longleftrightarrow> seeded E c xs t"
using assms proof (induction k arbitrary: xs)
  case 0 then show ?case by (simp add: seeded_def)
next
  case (Suc k)
  show ?case
  proof (cases xs)
    case Nil then show ?thesis by (simp add: seeded_def)
  next
    case (Cons p ps)
    obtain u m where chosen: "largest_record p ps=(u,m)" by (cases "largest_record p ps")
    have picked: "(u,m)\<in>set xs" using largest_member[of p ps] by (simp add: Cons chosen)
    have large: "b\<le>m" if "(v,b)\<in>set xs" for v b using largest_bound[of "(v,b)" p ps] that by (simp add: Cons chosen)
    have shorter: "length(advance E c u m xs)<length xs" using picked length_filter_less[where P="\<lambda>z. fst z\<noteq>u" and xs=xs and x="(u,m)"]
      by (simp add: advance_def)
    have ih: "t\<in>set(settle_ball E c k (advance E c u m xs))=seeded E c (advance E c u m xs) t"
      by (rule Suc.IH) (use Suc.prems shorter in arith)
    show ?thesis
    proof (cases "m=0")
      case True then have "\<not>seeded E c xs t" unfolding seeded_def using large by force
      then show ?thesis by (simp add: Cons chosen True)
    next
      case False have eq: "seeded E c xs t=(t=u \<or> seeded E c (advance E c u m xs) t)"
        by (rule advance_exact[OF picked]) (use large False in auto)
      show ?thesis using eq ih by (simp only: Cons settle_ball.simps Let_def chosen prod.case if_not_P[OF False] list.set insert_iff)
    qed
  qed
qed

lemma reverse_edges: "edges_of(rev p)=map prod.swap (rev(edges_of p))"
proof (induction p rule: induct_list012)
  case (3 x y zs)
  have r: "rev(y#zs)\<noteq>[]" by simp
  show ?case using edges_of_snoc[OF r, of x] "3.IH"(2) by simp
qed simp_all
lemma reverse_ball_walk: "Correctness.walk (converse E) (rev p)=Correctness.walk E p"
  by (auto simp: walk_def reverse_edges subset_iff split_beta)
lemma reverse_ball_cost: "posc (\<lambda>u v. c v u) (rev p)=posc c p"
  by (simp add: posc_def reverse_edges map_map case_prod_unfold comp_def rev_map[symmetric] sum_list_rev)
lemma reverse_radius: "walk_radius (converse E) (\<lambda>u v. c v u) X s r v=walk_radius E c X v r s"
proof -
  have direction: "walk_radius (converse F) (\<lambda>u v. f v u) X y r x" if reach: "walk_radius F f X x r y" for F f x y
  proof -
    obtain p where p: "Correctness.walk F p" "set p\<subseteq>X" "hd p=x" "last p=y" "posc f p\<le>r"
      using reach unfolding walk_radius_def by blast
    have ne: "p\<noteq>[]" using p(1) unfolding walk_def by blast
    show ?thesis unfolding walk_radius_def
      by (intro exI[of _ "rev p"]) (use p ne in \<open>simp add: reverse_ball_walk reverse_ball_cost hd_rev last_rev\<close>)
  qed
  show ?thesis
  proof
    assume a: "walk_radius (converse E) (\<lambda>u v. c v u) X s r v"
    show "walk_radius E c X v r s" using direction[OF a] by simp
  next
    assume "walk_radius E c X v r s"
    then show "walk_radius (converse E) (\<lambda>u v. c v u) X s r v" by (rule direction)
  qed
qed

definition listed_ball where "listed_ball E c vs s r=set(settle_ball E c (length vs) (map (\<lambda>v. (v,if v=s then Suc r else 0)) vs))"
lemma listed_radius: "t\<in>listed_ball E c vs s r \<longleftrightarrow> walk_radius E c (set vs) s r t"
proof -
  let ?xs="map (\<lambda>v. (v,if v=s then Suc r else 0)) vs"
  have vs: "fst ` set ?xs=set vs" by (simp add: image_image)
  have reached: "t\<in>listed_ball E c vs s r \<longleftrightarrow> seeded E c ?xs t"
    unfolding listed_ball_def by (rule settle_exact) simp
  show ?thesis unfolding reached seeded_def walk_radius_def vs
    by (auto simp: image_iff split: if_splits; metis hd_in_set subsetD Correctness.walk_def)
qed

declare [[code drop: oriented_ball]]
lemma finite_oriented_ball [code]:
  "oriented_ball E c (set vs) s out r=(if out then listed_ball E c vs s r else listed_ball (converse E) (\<lambda>u v. c v u) vs s r)"
  unfolding oriented_ball_def by (rule set_eqI; simp add: listed_radius reverse_radius; metis walk_radius_def last_in_set hd_in_set walk_def subsetD)
end
