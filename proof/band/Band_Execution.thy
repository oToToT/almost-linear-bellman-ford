section \<open>Executing a two-level band merge with concrete labels\<close>
theory Band_Execution
  imports Band_Levels "Mikan_Adaptive.Region_Execution"
begin

text \<open>
  One call of the band solver solves its padded children recursively and then merges twice.

  \<^item> The inner merge runs on the union \<open>U\<close> of the bands. Its pieces are the padded children
    cut down to \<open>U\<close>, so the padded-refinement theorem bounds its rounds by \<open>2d/t\<close>.
  \<^item> The outer merge runs on the whole piece. Its pieces are the exact leaves of a tree of
    cuts and the bands around the cuts, in tree order. A leaf takes its labels from its padded
    child and a band from the inner result. \<open>band_potential\<close> bounds its rounds by \<open>2d/(w+1)\<close>.

  A label vector restricted to a subset is feasible there, but its range can exceed what a
  merge accepts. \<open>squeeze_labels\<close> sorts the labels, caps every gap at two and puts the
  maximum at zero. Feasibility survives because every cost is at least \<open>-2\<close>.
\<close>

subsection \<open>Restricted labels\<close>

definition squeeze_labels :: "int list \<Rightarrow> int list" where
  "squeeze_labels zs = (let p = sort_key ((!) zs) [0..<length zs]; q = squeeze (map ((!) zs) p)
     in map (\<lambda>i. q ! index p i) [0..<length zs])"

lemma squeeze_labels_length [simp]: "length (squeeze_labels zs) = length zs"
  by (simp add: squeeze_labels_def Let_def)

lemma squeeze_labels_perm:
  fixes zs :: "int list"
  defines "p \<equiv> sort_key ((!) zs) [0..<length zs]"
  shows "distinct p" "set p = {..<length zs}" "length p = length zs" "sorted (map ((!) zs) p)"
    "\<And>i. i < length zs \<Longrightarrow> index p i < length p \<and> p ! index p i = i"
proof -
  show d: "distinct p" and s: "set p = {..<length zs}" and l: "length p = length zs"
    by (auto simp: p_def distinct_sort)
  show "sorted (map ((!) zs) p)" unfolding p_def by (rule sorted_sort_key)
  fix i assume "i < length zs"
  then have "i \<in> set p" using s by simp
  then show "index p i < length p \<and> p ! index p i = i" by simp
qed

lemma squeeze_labels_nth:
  assumes "i < length zs"
  shows "squeeze_labels zs ! i =
    squeeze (map ((!) zs) (sort_key ((!) zs) [0..<length zs])) ! index (sort_key ((!) zs) [0..<length zs]) i"
  using assms by (simp add: squeeze_labels_def Let_def)

lemma squeeze_labels_range:
  assumes i: "i < length zs"
  shows "-2 * int (length zs) \<le> squeeze_labels zs ! i \<and> squeeze_labels zs ! i \<le> 0"
proof -
  let ?p = "sort_key ((!) zs) [0..<length zs]"
  note pp = squeeze_labels_perm[where zs=zs]
  have k: "index ?p i < length (map ((!) zs) ?p)" using pp(5)[OF i] by simp
  have "-2 * int (length (map ((!) zs) ?p) - 1 - index ?p i) \<le> squeeze (map ((!) zs) ?p) ! index ?p i
      \<and> squeeze (map ((!) zs) ?p) ! index ?p i \<le> 0"
    by (rule squeeze_range[OF pp(4) k])
  moreover have "int (length (map ((!) zs) ?p) - 1 - index ?p i) \<le> int (length zs)" using pp(3) by simp
  ultimately show ?thesis unfolding squeeze_labels_nth[OF i] by linarith
qed

lemma squeeze_labels_feasible:
  assumes i: "i < length zs" and j: "j < length zs" and low: "-2 \<le> k" and feas: "zs ! j \<le> zs ! i + k"
  shows "squeeze_labels zs ! j \<le> squeeze_labels zs ! i + k"
proof -
  let ?p = "sort_key ((!) zs) [0..<length zs]"
  note pp = squeeze_labels_perm[where zs=zs]
  have a: "index ?p i < length ?p" "?p ! index ?p i = i" using pp(5)[OF i] by auto
  have b: "index ?p j < length ?p" "?p ! index ?p j = j" using pp(5)[OF j] by auto
  have "squeeze (map ((!) zs) ?p) ! index ?p j \<le> squeeze (map ((!) zs) ?p) ! index ?p i
      + (\<lambda>_ _. k) (?p ! index ?p i) (?p ! index ?p j)"
    by (rule squeeze_feasible[OF pp(4) a(1) b(1)]) (use low feas a(2) b(2) in simp_all)
  then show ?thesis unfolding squeeze_labels_nth[OF i] squeeze_labels_nth[OF j] by simp
qed

definition restrict_to :: "nat list \<times> int list \<Rightarrow> nat list \<Rightarrow> nat list \<times> int list" where
  "restrict_to z ws = (ws, squeeze_labels (map (\<lambda>v. snd z ! index (fst z) v) ws))"

lemma restrict_valid:
  assumes v: "valid_region E c (set us) us ys" and ws: "distinct ws" "set ws \<subseteq> set us"
    and low: "\<And>x y. (x,y) \<in> E \<Longrightarrow> -2 \<le> c x y"
  shows "valid_region E c (set ws) ws (snd (restrict_to (us,ys) ws))"
proof -
  let ?zs = "map (\<lambda>v. ys ! index us v) ws"
  have len: "length ?zs = length ws" by simp
  have at: "index us (ws ! i) < length us \<and> us ! index us (ws ! i) = ws ! i" if "i < length ws" for i
    using ws(2) nth_mem[OF that] by auto
  have feas: "squeeze_labels ?zs ! j \<le> squeeze_labels ?zs ! i + c (ws ! i) (ws ! j)"
    if ij: "i < length ws" "j < length ws" and e: "(ws ! i, ws ! j) \<in> E" for i j
  proof (rule squeeze_labels_feasible)
    show "i < length ?zs" "j < length ?zs" using ij by simp_all
    show "-2 \<le> c (ws ! i) (ws ! j)" by (rule low[OF e])
    have vv: "\<forall>a<length us. \<forall>b<length us. (us!a,us!b)\<in>E \<longrightarrow> ys!b \<le> ys!a+c (us!a) (us!b)"
      using v unfolding valid_region_def by blast
    have ab: "index us (ws!i) < length us" "index us (ws!j) < length us"
      "us ! index us (ws!i) = ws!i" "us ! index us (ws!j) = ws!j" using at[OF ij(1)] at[OF ij(2)] by auto
    have "(us ! index us (ws!i), us ! index us (ws!j)) \<in> E" using e ab(3,4) by simp
    then have "ys ! index us (ws ! j) \<le> ys ! index us (ws ! i) + c (us ! index us (ws ! i)) (us ! index us (ws ! j))"
      using vv ab(1,2) by blast
    then show "?zs ! j \<le> ?zs ! i + c (ws ! i) (ws ! j)" using at[OF ij(1)] at[OF ij(2)] ij by simp
  qed
  show ?thesis
    using ws(1) feas squeeze_labels_range[of _ ?zs] unfolding valid_region_def restrict_to_def snd_conv
    by (simp add: len)
qed

subsection \<open>The outer merge on a band cover\<close>

lemma pieces_union: "\<Union>(set (pieces w t)) = verts t"
proof
  show "\<Union>(set (pieces w t)) \<subseteq> verts t"
  proof
    fix x assume "x \<in> \<Union>(set (pieces w t))"
    then obtain j where "j < length (pieces w t)" "x \<in> pieces w t ! j" by (auto simp: in_set_conv_nth)
    then show "x \<in> verts t" using pieces_sub[where w=w and t=t] by blast
  qed
  show "verts t \<subseteq> \<Union>(set (pieces w t))"
  proof
    fix x assume "x \<in> verts t"
    then obtain j where "j < length (pieces w t)" "x \<in> pieces w t ! j" using pieces_cover[where x=x and t=t and w=w] by blast
    then show "x \<in> \<Union>(set (pieces w t))" using nth_mem by blast
  qed
qed

context signed_rows
begin

theorem combine_band_labels:
  assumes vs: "distinct vs" "set vs\<subseteq>{..<N}"
    and kids: "list_all2 (\<lambda>A (us,ys). valid_region E c A us ys) As ks"
    and tree: "cut_ok E c tr" "verts tr = set vs" "As = pieces w tr"
    and parent: "set vs\<subseteq>X" "finite X" "call_inv E c X d"
    and cap: "1\<le>d" "2*d \<le> Suc b * Suc w"
  shows "(\<forall>ys. combine vs ks b=Return ys \<longrightarrow> valid_region E c (set vs) vs ys) \<and>
    (restricted E c \<longrightarrow> (\<exists>ys. combine vs ks b=Return ys))"
proof (cases "vs=[]")
  case True then show ?thesis by (simp add: combine_def valid_region_def)
next
  case ne: False
  let ?ks="filter (\<lambda>z. fst z\<noteq>[]) ks"
  let ?ix="potential_ops.region vs (replicate N 0)"
  have ix: "length ?ix=N" "\<And>i. i<length vs \<Longrightarrow> ?ix!(vs!i)=i"
    by (rule potential_ops.region_props[OF vs]; simp)+
  have labels: "\<forall>(us,ys)\<in>set ks. valid_region E c (set us) us ys" using kids
    by (induction rule: list_all2_induct) (auto simp: valid_region_def split: prod.splits)
  have sets: "map (set o fst) ks=As" using kids
    by (induction rule: list_all2_induct) (auto simp: valid_region_def split: prod.splits)
  have un: "\<Union>(set As)=set vs" using pieces_union[of w tr] tree(2,3) by simp
  have sub: "set us\<subseteq>set vs" if "(us,ys)\<in>set ks" for us ys
  proof -
    have "set us\<in>set As" using imageI[OF that, of "set o fst"] by (simp only: sets[symmetric] set_map comp_apply fst_conv)
    then show ?thesis using un by blast
  qed
  have inside: "fst (?ks!j)\<noteq>[] \<and> set(fst(?ks!j))\<subseteq>set vs \<and>
      valid_region E c (set(fst(?ks!j))) (fst(?ks!j)) (snd(?ks!j))" if j: "j<length ?ks" for j
  proof -
    have mem: "?ks!j\<in>set ?ks" by (rule nth_mem[OF j])
    obtain us ys where pair: "?ks!j=(us,ys)" by (cases "?ks!j")
    from mem have k: "us\<noteq>[]" "(us,ys)\<in>set ks" by (simp_all add: pair)
    show ?thesis using k(1) bspec[OF labels k(2)] sub[OF k(2)] by (simp add: pair)
  qed
  interpret M: merge_graph N st to eid cst vs ?ix ?ks b E c
    apply unfold_locales
    apply (rule csr | rule heads | rule edge | rule incident | rule lower | rule vs | rule ix | assumption)+
    by (use inside in \<open>auto simp: merge_ctx.n_def merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def valid_region_def\<close>)
  have run: "combine vs ks b=M.merge" by (simp add: combine_def ne)
  have n: "1\<le>M.n" unfolding M.n_def using ne by (cases vs) auto
  have valid: "valid_region E c (set vs) vs ys" if "M.merge=Return ys" for ys
  proof -
    note labels=M.merge_valid(1)[OF n that]
    have feas: "ys!j\<le>ys!i+c (vs!i) (vs!j)" if ij: "i<length vs" "j<length vs" and arc: "(vs!i,vs!j)\<in>E" for i j
    proof -
      have "M.lf ys (vs!j)\<le>M.lf ys (vs!i)+c (vs!i) (vs!j)"
        using labels nth_mem[OF ij(1)] nth_mem[OF ij(2)] arc unfolding feasible_def M.P_def by blast
      then show ?thesis by (simp only: M.lf_def ix(2)[OF ij(1)] ix(2)[OF ij(2)])
    qed
    show ?thesis using labels vs(1) feas by (auto simp: valid_region_def M.n_def)
  qed
  have prune: "map (set o fst) ?ks = nonempty As" unfolding sets[symmetric] nonempty_def
    by (induction ks) auto
  have cs: "M.cs'=nonempty (pieces w tr)" unfolding tree(3)[symmetric] prune[symmetric] M.cs'_def M.cvs_def M.m_def
    by (rule nth_equalityI) simp_all
  have returns: "\<exists>ys. M.merge=Return ys" if "restricted E c"
    by (rule M.band_potential[OF that parent(2,3) parent(1)[folded M.P_def] n cap tree(1)
           tree(2)[folded M.P_def] cs]) blast
  show ?thesis unfolding run using valid returns by blast
qed

end

subsection \<open>One band node\<close>

text \<open>
  A node lists its padded children with their parameters, the pad width and round limit of
  the inner merge, and the outer pieces. An outer piece names its source: \<open>Some i\<close> is a
  leaf inside child \<open>i\<close>, and \<open>None\<close> is a band, labelled from the inner merge.
\<close>

datatype band_node = Band_Node
  (node_domain: "nat set") (node_kids: "(nat set \<times> nat) list")
  (pad_width: nat) (inner_limit: nat)
  (node_outer: "(nat option \<times> nat set) list") (band_width: nat) (outer_limit: nat)

definition band_union :: "(nat option \<times> nat set) list \<Rightarrow> nat set" where
  "band_union outs = \<Union>(set (map snd (filter (\<lambda>z. fst z = None) outs)))"

definition band_lawful :: "(nat\<times>nat) set \<Rightarrow> (nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat \<Rightarrow> band_node \<Rightarrow> bool" where
  "band_lawful E c d nd \<longleftrightarrow> (case nd of Band_Node P ks t bi outs w bo \<Rightarrow>
     padded_refinement E c t P (map fst ks) \<and> 1 \<le> t \<and> 2*d \<le> Suc bi * t \<and> 2*d \<le> Suc bo * Suc w \<and>
     (\<exists>tr. cut_ok E c tr \<and> verts tr = P \<and> map snd outs = pieces w tr) \<and>
     (\<forall>i A. (Some i, A) \<in> set outs \<longrightarrow> i < length ks \<and> A \<subseteq> fst (ks ! i)))"

fun execute_band where
  "execute_band order join solve (Band_Node P ks t bi outs w bo) =
    (let rs = map (\<lambda>(K,e). done_labels (solve K e)) ks in
     if None \<in> set rs then NegCycle else
     let kl = zip (map (order \<circ> fst) ks) (map the rs); U = band_union outs in
     case join (order U) (map (\<lambda>z. restrict_to z (order (set (fst z) \<inter> U))) kl) bi of
       NegCycle \<Rightarrow> NegCycle
     | Return ys \<Rightarrow> join (order P)
         (map (\<lambda>(src, A). restrict_to (case src of None \<Rightarrow> (order U, ys) | Some i \<Rightarrow> kl ! i) (order A)) outs) bo)"

context signed_rows
begin

theorem execute_band_correct:
  fixes order :: "nat set\<Rightarrow>nat list"
  assumes ok: "band_lawful E c d nd" and sub: "node_domain nd\<subseteq>X"
    and X: "X\<subseteq>{..<N}" "finite X" "call_inv E c X d" and d: "1\<le>d"
    and enumerate: "\<And>A. A\<subseteq>X \<Longrightarrow> distinct(order A) \<and> set(order A)=A"
    and kids: "\<And>K e. (K,e)\<in>set (node_kids nd) \<Longrightarrow> region_answer E c K (order K) (solve K e)"
  shows "region_answer E c (node_domain nd) (order (node_domain nd)) (execute_band order combine solve nd)"
proof (cases nd)
  case (Band_Node P ks t bi outs w bo)
  obtain tr where ref: "padded_refinement E c t P (map fst ks)" and t: "1 \<le> t" "2*d \<le> Suc bi * t"
    and wo: "2*d \<le> Suc bo * Suc w"
    and tree: "cut_ok E c tr" "verts tr = P" "map snd outs = pieces w tr"
    and src: "\<And>i A. (Some i, A) \<in> set outs \<Longrightarrow> i < length ks \<and> A \<subseteq> fst (ks ! i)"
    using ok unfolding Band_Node band_lawful_def by auto
  have px: "P\<subseteq>X" using sub by (simp add: Band_Node)
  have low: "\<And>x y. (x,y)\<in>E \<Longrightarrow> -2\<le>c x y" by (rule lower)
  have union: "\<Union>(set(map fst ks))=P" using ref
    by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)
  have outs_sub: "A\<subseteq>P" if "(q,A)\<in>set outs" for q A
  proof -
    have "A\<in>set (pieces w tr)" using imageI[OF that, of snd] tree(3) by (metis set_map snd_conv)
    then show ?thesis using pieces_union[of w tr] tree(2) by blast
  qed
  let ?U = "band_union outs"
  have UP: "?U\<subseteq>P" unfolding band_union_def using outs_sub by fastforce
  have kx: "fst z\<subseteq>X" if "z\<in>set ks" for z using union px that by fastforce
  let ?rs = "map (\<lambda>(K,e). done_labels (solve K e)) ks"
  have local: "region_answer E c (fst (ks!i)) (order (fst (ks!i))) (solve (fst (ks!i)) (snd (ks!i)))"
    if i: "i<length ks" for i using kids[of "fst (ks!i)" "snd (ks!i)"] nth_mem[OF i] by (simp add: Band_Node)
  show ?thesis
  proof (cases "None\<in>set ?rs")
    case True
    then obtain i where i: "i<length ks" "done_labels (solve (fst (ks!i)) (snd (ks!i)))=None"
      by (auto simp: in_set_conv_nth split: prod.splits)
    then have neg: "solve (fst (ks!i)) (snd (ks!i))=NegCycle" by (cases "solve (fst (ks!i)) (snd (ks!i))") auto
    have "\<not>restricted E c" using local[OF i(1)] neg by (simp add: region_answer_def)
    then show ?thesis using True by (simp add: Band_Node Let_def region_answer_def)
  next
    case False
    let ?kl = "zip (map (order \<circ> fst) ks) (map the ?rs)"
    have kl: "length ?kl = length ks" by simp
    have kid_valid: "valid_region E c (fst (ks!i)) (order (fst (ks!i))) (snd (?kl!i))" "fst (?kl!i) = order (fst (ks!i))"
      if i: "i<length ks" for i
    proof -
      have mem: "?rs!i\<in>set ?rs" using i by simp
      have nn: "?rs!i\<noteq>None" using False mem by metis
      have eq: "?rs!i = done_labels (solve (fst (ks!i)) (snd (ks!i)))" using i by (simp split: prod.splits)
      have sk: "snd (?kl!i) = the (done_labels (solve (fst (ks!i)) (snd (ks!i))))" using i eq by simp
      show "valid_region E c (fst (ks!i)) (order (fst (ks!i))) (snd (?kl!i))"
        unfolding sk using local[OF i] nn[unfolded eq]
        by (cases "solve (fst (ks!i)) (snd (ks!i))") (simp_all add: region_answer_def)
      show "fst (?kl!i) = order (fst (ks!i))" using i by simp
    qed
    have kid_set: "set (fst (?kl!i)) = fst (ks!i)" if "i<length ks" for i
      using kid_valid(2)[OF that] enumerate[OF kx[OF nth_mem[OF that]]] by simp
    have restricted_kid: "valid_region E c A (order A) (snd (restrict_to (?kl!i) (order A)))"
      if i: "i<length ks" and A: "A\<subseteq>fst (ks!i)" for i A
    proof -
      have ax: "A\<subseteq>X" using A kx[OF nth_mem[OF i]] by blast
      have pair: "?kl!i = (fst (?kl!i), snd (?kl!i))" by simp
      have v: "valid_region E c (set (fst (?kl!i))) (fst (?kl!i)) (snd (?kl!i))"
        using kid_valid[OF i] kid_set[OF i] by simp
      show ?thesis using restrict_valid[OF v _ _ low] enumerate[OF ax] A kid_set[OF i] pair by metis
    qed
    \<comment> \<open>The inner merge on the union of the bands.\<close>
    let ?inner = "combine (order ?U) (map (\<lambda>z. restrict_to z (order (set (fst z) \<inter> ?U))) ?kl) bi"
    have ux: "?U\<subseteq>X" using UP px by blast
    note uo = enumerate[OF ux]
    have inner_kids: "list_all2 (\<lambda>A (us,ys). valid_region E c A us ys) (map (\<lambda>S. S \<inter> ?U) (map fst ks))
        (map (\<lambda>z. restrict_to z (order (set (fst z) \<inter> ?U))) ?kl)"
      unfolding list_all2_conv_all_nth
    proof (intro conjI allI impI)
      show "length (map (\<lambda>S. S \<inter> ?U) (map fst ks)) = length (map (\<lambda>z. restrict_to z (order (set (fst z) \<inter> ?U))) ?kl)"
        by simp
      fix i assume "i < length (map (\<lambda>S. S \<inter> ?U) (map fst ks))"
      then have i: "i<length ks" by simp
      have "valid_region E c (fst (ks!i) \<inter> ?U) (order (fst (ks!i) \<inter> ?U))
          (snd (restrict_to (?kl!i) (order (fst (ks!i) \<inter> ?U))))"
        by (rule restricted_kid[OF i]) blast
      then show "(case map (\<lambda>z. restrict_to z (order (set (fst z) \<inter> ?U))) ?kl ! i of
          (us, ys) \<Rightarrow> valid_region E c (map (\<lambda>S. S \<inter> ?U) (map fst ks) ! i) us ys)"
        using i kid_set[OF i] by (simp add: restrict_to_def del: set_zip)
    qed
    have inner_ref: "padded_refinement E c t (set (order ?U)) (map (\<lambda>S. S \<inter> ?U) (map fst ks))"
      using padded_refinement_inside[OF ref, of ?U] UP uo by (simp add: Int_absorb1)
    note inner = combine_labels[OF conjunct1[OF uo] _ inner_kids inner_ref _ X(2,3) d t]
    have inner_ok: "\<forall>ys. ?inner=Return ys \<longrightarrow> valid_region E c ?U (order ?U) ys"
      "restricted E c \<longrightarrow> (\<exists>ys. ?inner=Return ys)"
      using inner uo ux X(1) by auto
    show ?thesis
    proof (cases ?inner)
      case NegCycle
      then have "\<not>restricted E c" using inner_ok(2) by auto
      then show ?thesis using False NegCycle by (simp add: Band_Node Let_def region_answer_def)
    next
      case (Return ys)
      have yv: "valid_region E c ?U (order ?U) ys" using inner_ok(1) Return by blast
      let ?lab = "\<lambda>(src, A). restrict_to (case src of None \<Rightarrow> (order ?U, ys) | Some i \<Rightarrow> ?kl ! i) (order A)"
      have outer_kids: "list_all2 (\<lambda>A (us,ys). valid_region E c A us ys) (map snd outs) (map ?lab outs)"
        unfolding list_all2_conv_all_nth
      proof (intro conjI allI impI)
        show "length (map snd outs) = length (map ?lab outs)" by simp
        fix j assume "j < length (map snd outs)"
        then have j: "j<length outs" by simp
        obtain q A where qa: "outs!j = (q,A)" by (cases "outs!j")
        have mem: "(q,A)\<in>set outs" using nth_mem[OF j] qa by simp
        have ax: "A\<subseteq>X" using outs_sub[OF mem] px by blast
        have "valid_region E c A (order A) (snd (?lab (q,A)))"
        proof (cases q)
          case None
          have au: "A\<subseteq>?U" using mem None unfolding band_union_def by force
          have yv': "valid_region E c (set (order ?U)) (order ?U) ys" using yv uo by simp
          have "valid_region E c (set (order A)) (order A) (snd (restrict_to (order ?U, ys) (order A)))"
            by (rule restrict_valid[OF yv' _ _ low]) (use enumerate[OF ax] au uo in auto)
          then show ?thesis using enumerate[OF ax] by (simp add: None)
        next
          case (Some i)
          have "i<length ks \<and> A\<subseteq>fst (ks!i)" using src mem Some by blast
          then show ?thesis using restricted_kid by (simp add: Some)
        qed
        then show "(case map ?lab outs ! j of (us, ys) \<Rightarrow> valid_region E c (map snd outs ! j) us ys)"
          using j qa by (simp add: restrict_to_def split: option.splits)
      qed
      note po = enumerate[OF px]
      have pv: "set (order P)\<subseteq>{..<N}" using po px X(1) by blast
      note outer = combine_band_labels[OF conjunct1[OF po] pv outer_kids tree(1) _ tree(3) _ X(2,3) d wo]
      have outer_ok: "\<forall>zs. combine (order P) (map ?lab outs) bo = Return zs \<longrightarrow> valid_region E c P (order P) zs"
        "restricted E c \<longrightarrow> (\<exists>zs. combine (order P) (map ?lab outs) bo = Return zs)"
        using outer tree(2) po px by auto
      have run: "execute_band order combine solve nd = combine (order P) (map ?lab outs) bo"
        by (simp only: Band_Node execute_band.simps Let_def False if_False Return mresult.case)
      show ?thesis unfolding run using outer_ok
        by (cases "combine (order P) (map ?lab outs) bo") (auto simp: region_answer_def Band_Node)
    qed
  qed
qed

end

subsection \<open>The recursive solver\<close>

primrec band_regions where
  "band_regions order trial shape join 0 = (\<lambda>X d. NegCycle)"
| "band_regions order trial shape join (Suc k) = (\<lambda>X incoming.
    let vs=order X; d=min incoming (4*length vs) in
    if vs=[] then Return [] else case trial vs of potential_ops.GNeg \<Rightarrow> NegCycle
      | potential_ops.GDone ys \<Rightarrow> Return ys | potential_ops.GMore \<Rightarrow>
        (if length vs\<le>16 \<or> d<2 then NegCycle
         else execute_band order join (band_regions order trial shape join k) (shape X d)))"

locale band_region_solver =
  R: recursion V "(!) mass" L +
  P: pot_ctx N st0 to0 eid0 st1 to1 eid1 cst mass 1 384 E c
  for V :: "nat set" and mass L N st0 to0 eid0 st1 to1 eid1 cst E c +
  fixes shape :: "nat set\<Rightarrow>nat\<Rightarrow>band_node"
  assumes indices: "V\<subseteq>{..<N}"
    and layout: "\<And>X d. X\<subseteq>V \<Longrightarrow> X\<noteq>{} \<Longrightarrow> call_inv E c X d \<Longrightarrow> 2\<le>d \<Longrightarrow> d\<le>4*card X \<Longrightarrow>
        node_domain(shape X d)=X \<and> band_lawful E c d (shape X d) \<and>
        (\<forall>(B,e)\<in>set(node_kids(shape X d)). call_inv E c B e \<and> B\<subseteq>X \<and> 1\<le>e \<and> R.vol B+e<R.vol X+d)"
begin

sublocale rows: signed_rows N st0 to0 eid0 cst E c
  by unfold_locales (rule P.csr0 | rule P.E0 | rule P.E0' | rule P.lowc | assumption)+

abbreviation "order_of \<equiv> sorted_list_of_set :: nat set\<Rightarrow>nat list"
abbreviation "run_bands \<equiv> band_regions order_of (trial_region N st0 to0 eid0 cst) shape rows.combine"

theorem band_region_answer:
  assumes X: "X\<subseteq>V" and d: "1\<le>incoming" "call_inv E c X incoming"
    and fuel: "R.vol X+incoming<k"
  shows "region_answer E c X (order_of X) (run_bands k X incoming)"
using assms proof (induction k arbitrary: X incoming)
  case 0 then show ?case by simp
next
  case (Suc k)
  let ?vs="order_of X"
  let ?d="min incoming (4*card X)"
  have f: "finite X" by (rule R.finite_sub[OF Suc.prems(1)])
  have order: "distinct ?vs" "set ?vs=X" "length ?vs=card X" using f by simp_all
  show ?case
  proof (cases "X={}")
    case True then show ?thesis by (simp add: region_answer_def valid_region_def)
  next
    case nonempty: False
    have vs: "?vs\<noteq>[]" "set ?vs\<subseteq>{..<N}" using order(2) nonempty Suc.prems(1) indices by auto
    have d: "1\<le>?d" using f nonempty Suc.prems(2) by (simp add: Suc_le_eq card_gt_0_iff)
    have inv: "call_inv E c X ?d" using Suc.prems(3) unfolding call_inv_def min_def by auto
    have vi: "call_inv E c (set ?vs) incoming" using Suc.prems(3) by (simp only: order)
    let ?trial="trial_region N st0 to0 eid0 cst ?vs"
    note init=P.trial_region_correct[OF order(1) vs(2,1) Suc.prems(2) vi]
    show ?thesis
    proof (cases ?trial)
      case GNeg then show ?thesis using init vs by (simp add: Let_def region_answer_def)
    next
      case (GDone ys) then show ?thesis using init vs order by (simp add: Let_def region_answer_def)
    next
      case more: GMore
      show ?thesis
      proof (cases "card X\<le>16 \<or> ?d<2")
        case True then show ?thesis using init vs order more by (auto simp: Let_def region_answer_def)
      next
        case big: False
        have two: "2\<le>?d" using big by arith
        let ?nd="shape X ?d"
        note sh=layout[OF Suc.prems(1) nonempty inv two min.cobounded2]
        have kids: "region_answer E c B (order_of B) (run_bands k B e)" if m: "(B,e)\<in>set(node_kids ?nd)" for B e
        proof -
          have b: "call_inv E c B e" "B\<subseteq>X" "1\<le>e" "R.vol B+e<R.vol X+?d" using sh m by auto
          have room: "R.vol B+e<k" using b(4) Suc.prems(4) by linarith
          show ?thesis by (rule Suc.IH[OF _ b(3,1) room]) (use b(2) Suc.prems(1) in blast)
        qed
        have root: "node_domain ?nd=X" and ok: "band_lawful E c ?d ?nd" using sh by blast+
        have parent: "X\<subseteq>{..<N}" using Suc.prems(1) indices by blast
        have en: "distinct(order_of A) \<and> set(order_of A)=A" if "A\<subseteq>X" for A
          using finite_subset[OF that f] by simp
        note joined=rows.execute_band_correct[where X=X and order=order_of, OF ok _ parent f inv d en kids]
        show ?thesis using joined[unfolded root, OF order_refl] big vs order more by (simp add: Let_def)
      qed
    qed
  qed
qed

end

end
