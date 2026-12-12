section \<open>Executing an ordered reconstruction at multiple widths\<close>
theory Assembly imports "Mikan_Staged.Staged_Merge" "Mikan_Math.Potential_Model" begin

context merge_graph
begin
theorem padded_nonempty_potential:
  assumes R: "restricted E cw" and parent: "finite X" "call_inv E cw X d" "P \<subseteq> X"
    and size: "1 \<le> n" "1 \<le> d" and t: "1 \<le> t" "2*d \<le> Suc bound*t"
    and ref: "padded_refinement E cw t P raw" "cs' = nonempty raw"
  obtains lab where "merge = Return lab" "length lab = n"
    "\<forall>u<n. -2 * int n \<le> lab!u \<and> lab!u \<le> 0" "feasible E cw P (lf lab)"
proof -
  have lower: "\<forall>(u,v)\<in>E. -2 \<le> cw u v" using lowc by auto
  have fin: "finite P" by (simp add: P_def)
  have ne: "P \<noteq> {}" using card_P size by auto
  have padded: "segment cs' Q" if "Correctness.walk E Q" "set Q \<subseteq> P" "posc cw Q < t" for Q
    unfolding ref(2) segment_nonempty by (rule padded_refinement_segment[OF ref(1) that])
  have cov: "covers P cs'"
  proof (unfold covers_def, intro ballI)
    fix x assume "x \<in> P"
    then have "segment cs' [x]" using padded[of "[x]"] t(1) by simp
    then show "\<exists>j<length cs'. x \<in> cs' ! j" by (auto simp: segment_def)
  qed
  show thesis
  proof (cases merge)
    case (Return lab) then show thesis using merge_valid(1)[OF size(1) Return] that by blast
  next
    case NegCycle
    have nf: "\<not> below_floor"
      using walk_floor[OF R lower fin] unfolding below_floor_iff by fastforce
    let ?k = "min (Suc bound) n"
    obtain l f where run: "rounds E cw P cs' ?k l f"
      and changing: "\<forall>r<?k. \<exists>v\<in>P. l (Suc r) v \<noteq> f r v"
      using merge_valid(2)[OF size(1) NegCycle] nf by blast
    have settled: "\<forall>v\<in>P. l ?k v = f (?k-1) v"
      by (rule stage_merge_returns[OF R lower parent ne size(2) t(1) cov _ t(2), unfolded card_P];
          fact)
    have k: "Suc (?k-1) = ?k" using size(1) by simp
    have "?k-1 < ?k" using k by (metis lessI)
    with changing settled k show thesis by metis
  qed
qed
end

type_synonym region_labels = "nat list \<times> int list"
definition valid_region where
  "valid_region E c P vs ys \<longleftrightarrow> distinct vs \<and> set vs=P \<and> length ys=length vs \<and>
    (\<forall>i<length vs. -2*int(length vs)\<le>ys!i \<and> ys!i\<le>0) \<and>
    (\<forall>i<length vs. \<forall>j<length vs. (vs!i,vs!j)\<in>E \<longrightarrow> ys!j\<le>ys!i+c (vs!i) (vs!j))"

locale signed_rows =
  fixes N :: nat and st to eid :: "nat list" and cst :: "int list"
    and E :: "(nat\<times>nat) set" and c :: "nat\<Rightarrow>nat\<Rightarrow>int"
  assumes csr: "length st = Suc N" "sorted st" "st!N=length to" "length eid=length to"
    and heads: "\<And>e. e<length to \<Longrightarrow> to!e<N \<and> eid!e<length cst"
    and edge: "\<And>x e. x<N \<Longrightarrow> e\<in>set(out_edges st x) \<Longrightarrow> (x,to!e)\<in>E \<and> cst!(eid!e)=c x (to!e)"
    and incident: "\<And>x y. (x,y)\<in>E \<Longrightarrow> x<N \<and> (\<exists>e\<in>set(out_edges st x). to!e=y)"
    and lower: "\<And>x y. (x,y)\<in>E \<Longrightarrow> -2\<le>c x y"
begin

definition combine where
  "combine vs ks bound = (if vs=[] then Return [] else
    merge_ctx.merge st to eid cst vs (potential_ops.region vs (replicate N 0))
       (filter (\<lambda>z. fst z\<noteq>[]) ks) bound)"

theorem combine_labels:
  assumes vs: "distinct vs" "set vs\<subseteq>{..<N}"
    and kids: "list_all2 (\<lambda>A (us,ys). valid_region E c A us ys) As ks"
    and ref: "padded_refinement E c t (set vs) As"
    and parent: "set vs\<subseteq>X" "finite X" "call_inv E c X d"
    and cap: "1\<le>d" "1\<le>t" "2*d\<le>Suc b*t"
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
  have un: "\<Union>(set As)=set vs" using ref by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)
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
  have cs: "M.cs'=nonempty As" unfolding prune[symmetric] M.cs'_def M.cvs_def M.m_def
    by (rule nth_equalityI) simp_all
  have solved: "\<exists>ys. M.merge=Return ys" if "restricted E c"
    by (rule M.padded_nonempty_potential[OF that parent(2,3) parent(1)[folded M.P_def] n cap
           ref[folded M.P_def] cs]) blast
  show ?thesis unfolding run using valid solved by blast
qed
end

datatype layout = Region (domain: "nat set") (child_scale: nat)
    | Reconstruct (domain: "nat set") (width: nat) (round_limit: nat) (subregions: "layout list")

fun requests where
  "requests (Region P d)=[(P,d)]"
| "requests (Reconstruct P t b cs)=concat (map requests cs)"

inductive lawful :: "(nat\<times>nat) set \<Rightarrow> (nat\<Rightarrow>nat\<Rightarrow>int) \<Rightarrow> nat \<Rightarrow> layout \<Rightarrow> bool"
  for E c d where
  child: "lawful E c d (Region P e)"
| node: "padded_refinement E c t P (map domain cs) \<Longrightarrow> 1\<le>t \<Longrightarrow> 2*d\<le>Suc b*t \<Longrightarrow>
    (\<And>x. x\<in>set cs \<Longrightarrow> lawful E c d x) \<Longrightarrow> lawful E c d (Reconstruct P t b cs)"

fun done_labels where "done_labels (Return ys)=Some ys" | "done_labels NegCycle=None"

fun execute_layout where
  "execute_layout order join solve (Region P e)=solve P e"
| "execute_layout order join solve (Reconstruct P t b cs)=
    (let rs=map (done_labels o execute_layout order join solve) cs
     in if None\<in>set rs then NegCycle
        else join (order P) (zip (map (order o domain) cs) (map the rs)) b)"

definition region_answer where
  "region_answer E c A vs r=(case r of NegCycle \<Rightarrow> \<not>restricted E c
    | Return ys \<Rightarrow> valid_region E c A vs ys)"

context signed_rows
begin

theorem execute_layout_correct:
  fixes order :: "nat set\<Rightarrow>nat list"
  assumes scheme: "lawful E c d tr" and sub: "domain tr\<subseteq>X"
    and X: "X\<subseteq>{..<N}" "finite X" "call_inv E c X d" and d: "1\<le>d"
    and enumerate: "\<And>A. A\<subseteq>X \<Longrightarrow> distinct(order A) \<and> set(order A)=A"
    and leaves: "\<And>A e. (A,e)\<in>set (requests tr) \<Longrightarrow> region_answer E c A (order A) (solve A e)"
  shows "region_answer E c (domain tr) (order (domain tr)) (execute_layout order combine solve tr)"
using scheme sub leaves proof (induction rule: lawful.induct)
  case (child P e) then show ?case by simp
next
  case (node t P cs b)
  let ?run="execute_layout order combine solve"
  let ?rs="map (done_labels o ?run) cs"
  let ?ks="zip (map (order o domain) cs) (map the ?rs)"
  have px: "P\<subseteq>X" using node.prems(1) by simp
  have dom: "distinct(order P)" "set(order P)=P" using enumerate[OF px] by blast+
  have union: "\<Union>(set(map domain cs))=P" using node.hyps(1)
    by (induction rule: padded_refinement.induct) (auto simp: padded_split_def)
  have local: "region_answer E c (domain z) (order(domain z)) (?run z)" if z: "z\<in>set cs" for z
  proof -
    have "domain z\<in>set(map domain cs)" using imageI[OF z, of domain] by simp
    then have zx: "domain z\<subseteq>X" using union px by blast
    show ?thesis by (rule node.IH[OF z zx]) (use node.prems(2) z in auto)
  qed
  show ?case
  proof (cases "None\<in>set ?rs")
    case True
    then obtain z where z: "z\<in>set cs" "done_labels(?run z)=None" by auto
    then have neg: "?run z=NegCycle" by (cases "?run z") auto
    have "\<not>restricted E c" using local[OF z(1)] neg by (simp add: region_answer_def)
    then show ?thesis using True by (simp add: Let_def region_answer_def)
  next
    case False
    have ok: "valid_region E c (domain z) (order(domain z)) (the(done_labels(?run z)))" if z: "z\<in>set cs" for z
    proof -
      have mem: "done_labels(?run z)\<in>set ?rs" using z by (auto simp: image_iff)
      have "done_labels(?run z)\<noteq>None" by (rule notI; drule subst[where P="\<lambda>x. x\<in>set ?rs", OF _ mem]; rule False[THEN notE]; assumption)
      then show ?thesis using local[OF z] by (cases "?run z") (simp_all add: region_answer_def)
    qed
    have ks: "list_all2 (\<lambda>A (us,ys). valid_region E c A us ys) (map domain cs) ?ks"
      unfolding list_all2_conv_all_nth by (simp add: ok)
    have vs: "set(order P)\<subseteq>{..<N}" using dom(2) px X(1) by blast
    have ref: "padded_refinement E c t (set(order P)) (map domain cs)" using node.hyps(1) by (simp only: dom(2))
    have part: "set(order P)\<subseteq>X" using px by (simp only: dom(2))
    note join=combine_labels[OF dom(1) vs ks ref part X(2,3) d node.hyps(2,3)]
    show ?thesis using join False dom(2) by (cases "combine (order P) ?ks b") (auto simp: Let_def region_answer_def)
  qed
qed
end

end
