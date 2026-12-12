section \<open>Compaction for arbitrary signed edge weights\<close>
theory Word_Compaction imports "Mikan_Math.Solver" begin

text \<open>DFS uses only endpoints. Its existing termination proof can therefore
  run on exactly the same edge stream with every weight set to zero. Carry
  the original minima on the compact arcs.\<close>

definition erase_weights :: "arc list \<Rightarrow> arc list" where "erase_weights A=map (\<lambda>(u,v,z). (u,v,0::int)) A"
definition least_weight where "least_weight A u v=Min(set(map (snd o snd) (filter (\<lambda>(x,y,z). x=u \<and> y=v) A)))"
definition weighted_records where "weighted_records A ns=map (\<lambda>(i,j,z). (i,j,least_weight A (ns!i) (ns!j)))
    (input_graph.records (erase_weights A) ns)"

lemma erased_edge: "(x,y,z)\<in>set(erase_weights A) \<longleftrightarrow> z=0 \<and> (\<exists>w. (x,y,w)\<in>set A)"
  by (auto simp: erase_weights_def image_iff split: prod.splits)

lemma erased_input_graph:
  assumes "valid_unbounded_input vertex_count edge_list source"
  shows "input_graph vertex_count (erase_weights edge_list) source"
  by unfold_locales (use assms in
    \<open>auto simp: valid_unbounded_input_def list_all_iff valid_input_graph_def erased_edge fits_signed_64_bits_def\<close>)

lemma minimum_arc:
  assumes a: "(u,v,w)\<in>set A"
  shows "(u,v,least_weight A u v)\<in>set A" "least_weight A u v\<le>w"
proof -
  let ?ws="set(map (snd o snd) (filter (\<lambda>(x,y,z). x=u \<and> y=v) A))"
  have mem: "z\<in>?ws \<longleftrightarrow> (u,v,z)\<in>set A" for z by (force simp: image_iff split: prod.splits)
  have w: "w\<in>?ws" using mem a by blast
  have min: "Min ?ws\<in>?ws" by (rule Min_in) (use w in auto)
  show "(u,v,least_weight A u v)\<in>set A" using min unfolding least_weight_def mem .
  show "least_weight A u v\<le>w" unfolding least_weight_def by (rule Min_le[OF _ w]) simp
qed

lemma walk_simulation:
  assumes walk: "is_arc_walk A u p v" and start: "rel u i"
    and step: "\<And>x y z k. rel x k \<Longrightarrow> (x,y,z)\<in>set A \<Longrightarrow> \<exists>j w. (k,j,w)\<in>set B \<and> rel y j \<and> w\<le>z"
  shows "\<exists>j q. is_arc_walk B i q j \<and> rel v j \<and> walk_weight q\<le>walk_weight p"
using walk start proof (induction p arbitrary: u i)
  case Nil then show ?case by (intro exI[of _ i] exI[of _ "[]"]) simp
next
  case (Cons e p)
  obtain x y z where e: "e=(x,y,z)" by (cases e)
  have a: "(u,y,z)\<in>set A" "is_arc_walk A y p v" using Cons.prems(1) by (auto simp: e)
  obtain k w where k: "(i,k,w)\<in>set B" "rel y k" "w\<le>z" using step[OF Cons.prems(2) a(1)] by blast
  obtain j q where q: "is_arc_walk B k q j" "rel v j" "walk_weight q\<le>walk_weight p" using Cons.IH[OF a(2) k(2)] by blast
  show ?case by (intro exI[of _ j] exI[of _ "(i,k,w)#q"]) (use k q in \<open>simp add: e weight_Cons\<close>)
qed

locale unbounded_compaction = input_graph n "erase_weights A" source
  for n and A :: "arc list" and source +
  fixes ns :: "nat list"
  assumes ns: "distinct ns" "ns\<noteq>[]" "ns!0=source"
    and reached: "set ns={v. reachable (erase_weights A) source v}"
begin

interpretation D: compact_graph n "erase_weights A" source ns "records ns" by (rule records_rep[OF ns reached])

abbreviation "C \<equiv> weighted_records A ns"
lemma arc_rep: "(i,j,w)\<in>set C \<longleftrightarrow> (\<exists>x. (i,j,x)\<in>set(records ns)) \<and> w=least_weight A (ns!i) (ns!j)"
  by (auto simp: weighted_records_def image_iff split: prod.splits)

abbreviation "names i v \<equiv> i<length ns \<and> ns!i=v"
lemma lift_step: "names i u \<Longrightarrow> (i,j,w)\<in>set C \<Longrightarrow> \<exists>v z. (u,v,z)\<in>set A \<and> names j v \<and> z\<le>w"
proof -
  assume i: "names i u" and e: "(i,j,w)\<in>set C"
  obtain z where z: "(i,j,z)\<in>set(records ns)" "w=least_weight A (ns!i) (ns!j)" using arc_rep e by blast
  obtain w' where a: "(ns!i,ns!j,w')\<in>set A" and j: "j<length ns" using D.lift_edge[OF z(1)] by (auto simp: erased_edge)
  show ?thesis using minimum_arc(1)[OF a] i j z(2) by blast
qed
lemma lower_step: "names i u \<Longrightarrow> (u,v,w)\<in>set A \<Longrightarrow> \<exists>j z. (i,j,z)\<in>set C \<and> names j v \<and> z\<le>w"
proof -
  assume i: "names i u" and arc: "(u,v,w)\<in>set A"
  have a: "(ns!i,v,0)\<in>set(erase_weights A)" using arc i by (auto simp: erased_edge)
  obtain j x where j: "(i,j,x)\<in>set(records ns)" "ns!j=v" using D.min_edge[OF i[THEN conjunct1] a] by blast
  have B: "(i,j,least_weight A u v)\<in>set C" using i j by (simp add: arc_rep; blast)
  show ?thesis using B minimum_arc(2)[OF arc] D.lift_edge[OF j(1)] j(2) by blast
qed

lemma compact_live: "reachable C 0 i" if inside: "i<length ns"
proof -
  obtain p where p: "is_arc_walk (records ns) 0 p i" using D.all_compact_reachable[OF inside] unfolding reachable_def by blast
  have step: "\<exists>j w. (k,j,w)\<in>set C \<and> y=j" if "x=k" "(x,y,z)\<in>set(records ns)" for x k y z
    using that by (intro exI[of _ y] exI[of _ "least_weight A (ns!k) (ns!y)"]; simp add: arc_rep; blast)
  have path: "\<exists>q. is_arc_walk C u q v" if "is_arc_walk (records ns) u p v" for u p v
    using that proof (induction p arbitrary: u)
      case Nil then show ?case by (intro exI[of _ "[]"]) simp
    next
      case (Cons a ps)
      obtain x y z where a: "a=(x,y,z)" by (cases a)
      have e: "(u,y,z)\<in>set(records ns)" "is_arc_walk (records ns) y ps v" using Cons.prems by (auto simp: a)
      obtain w where w: "(u,y,w)\<in>set C" using step[OF refl e(1)] by blast
      obtain q where "is_arc_walk C y q v" using Cons.IH[OF e(2)] by blast
      then show ?case using w by (intro exI[of _ "(u,y,w)#q"]) simp
    qed
  show ?thesis using path[OF p] unfolding reachable_def by blast
qed

lemma source_name: "names 0 source" using ns by simp
lemma descend:
  assumes p: "is_arc_walk A u p v" and i: "names i u"
  shows "\<exists>j q. is_arc_walk C i q j \<and> names j v \<and> walk_weight q\<le>walk_weight p"
  by (rule walk_simulation[where rel="\<lambda>u i. names i u", OF p i]; rule lower_step; assumption)
lemma ascend:
  assumes p: "is_arc_walk C i p j" and i: "names i u"
  shows "\<exists>v q. is_arc_walk A u q v \<and> names j v \<and> walk_weight q\<le>walk_weight p"
  by (rule walk_simulation[where rel="\<lambda>i u. names i u", OF p i]; rule lift_step; assumption)

lemma reach_index: "reachable A source v \<Longrightarrow> \<exists>i. names i v \<and> reachable C 0 i"
  unfolding reachable_def using descend[OF _ source_name] by blast
lemma cycle_transfer: "reachable_negative_cycle A source=reachable_negative_cycle C 0"
proof
  assume "reachable_negative_cycle A source"
  then obtain v p where v: "reachable A source v" "is_arc_walk A v p v" "walk_weight p<0" unfolding reachable_negative_cycle_def by blast
  obtain i where i: "names i v" "reachable C 0 i" using reach_index[OF v(1)] by blast
  obtain j q where j: "is_arc_walk C i q j" "names j v" "walk_weight q\<le>walk_weight p" using descend[OF v(2) i(1)] by blast
  have "j=i" using i(1) j(2) D.name_unique by blast
  then show "reachable_negative_cycle C 0" using i j v(3) unfolding reachable_negative_cycle_def by (metis le_less_trans)
next
  assume "reachable_negative_cycle C 0"
  then obtain i p q where i: "is_arc_walk C 0 p i" "is_arc_walk C i q i" "walk_weight q<0" unfolding reachable_negative_cycle_def reachable_def by blast
  obtain x a where x: "is_arc_walk A source a x" "names i x" using ascend[OF i(1) source_name] by blast
  obtain y b where y: "is_arc_walk A x b y" "names i y" "walk_weight b\<le>walk_weight q" using ascend[OF i(2) x(2)] by blast
  show "reachable_negative_cycle A source" using i(3) x y unfolding reachable_negative_cycle_def reachable_def by (metis le_less_trans)
qed

lemma distance_transfer:
  assumes i: "names i v" and d: "is_shortest_distance C 0 i z"
  shows "is_shortest_distance A source v z"
proof -
  have lower: "z\<le>walk_weight p" if p: "is_arc_walk A source p v" for p
  proof -
    obtain j q where q: "is_arc_walk C 0 q j" "names j v" "walk_weight q\<le>walk_weight p" using descend[OF p source_name] by blast
    have "j=i" using i q(2) D.name_unique by blast
    then show ?thesis using d q unfolding is_shortest_distance_def by (meson order_trans)
  qed
  obtain p where p: "is_arc_walk C 0 p i" "walk_weight p=z" using d unfolding is_shortest_distance_def by blast
  obtain j q where q: "is_arc_walk A source q j" "names i j" "walk_weight q\<le>z" using ascend[OF p(1) source_name] p(2) by blast
  have "v=j" using q(2) i by simp
  then show ?thesis using q lower unfolding is_shortest_distance_def by (metis order_antisym)
qed
end
end
