section \<open>Array-backed stacks for Dial's multi-source closure\<close>
theory Dial_Buckets
  imports Build_Rows "Mikan_Math.Dial_Model"
begin

type_synonym bucket_arena = "nat \<times> nat list \<times> (nat \<times> nat) list"
abbreviation "arena_assn \<equiv> vid_assn \<times>\<^sub>a array_assn vid_assn \<times>\<^sub>a array_assn (vid_assn \<times>\<^sub>a vid_assn)"

text \<open>A zero head denotes an empty stack. Each other head is one plus
  the array index of its top node. A pop moves the head to the older node.
  An insertion writes the next unused node, preserving every older chain.\<close>
fun bucket_chain where
  "bucket_chain nodes used p [] = (p=0)"
| "bucket_chain nodes used p (v#vs) = (0<p \<and> p\<le>used \<and> fst (nodes!(p-1))=v \<and>
      bucket_chain nodes used (snd (nodes!(p-1))) vs)"

definition arena_rep where
  "arena_rep cap bk = (\<lambda>(used,heads,nodes). length heads=length bk \<and> length nodes=cap \<and> used\<le>cap \<and>
    (\<forall>b<length bk. bucket_chain nodes used (heads!b) (rev (bk!b))))"

lemma chain_extend:
  assumes "bucket_chain nodes used p xs"
  shows "bucket_chain (nodes[used:=x]) (Suc used) p xs"
  using assms by (induction xs arbitrary: p) (auto simp: nth_list_update)

lemma arena_empty:
  "arena_rep cap (replicate b []) (0,replicate b 0,replicate cap (0,0))"
  by (simp add: arena_rep_def)

lemma arena_push_rep:
  assumes R: "arena_rep cap bk (used,heads,nodes)" and b: "b<length bk" and free: "used<cap"
  shows "arena_rep cap (bk[b:=bk!b@[v]]) (Suc used,heads[b:=Suc used],nodes[used:=(v,heads!b)])"
proof -
  have L: "length heads=length bk" "length nodes=cap" and chain:
    "\<And>j. j<length bk \<Longrightarrow> bucket_chain nodes used (heads!j) (rev (bk!j))" using R by (auto simp: arena_rep_def)
  have ext: "bucket_chain (nodes[used:=(v,heads!b)]) (Suc used) (heads!j) (rev (bk!j))"
    if "j<length bk" for j using chain_extend[OF chain[OF that]] .
  show ?thesis using L b free ext by (auto simp: arena_rep_def nth_list_update)
qed

lemma arena_pop_rep:
  assumes R: "arena_rep cap bk (used,heads,nodes)" and b: "b<length bk" and xs: "bk!b=vs@[v]"
  defines "p \<equiv> heads!b - 1"
  shows "0 < heads!b" "p<length nodes" "fst (nodes!p)=v"
    "arena_rep cap (bk[b:=vs]) (used,heads[b:=snd (nodes!p)],nodes)"
proof -
  have ch: "bucket_chain nodes used (heads!b) (v#rev vs)" using R b xs by (auto simp: arena_rep_def)
  show "0 < heads!b" "p<length nodes" "fst (nodes!p)=v" using R ch by (auto simp: p_def arena_rep_def)
  show "arena_rep cap (bk[b:=vs]) (used,heads[b:=snd (nodes!p)],nodes)"
    using R b ch by (auto simp: arena_rep_def nth_list_update p_def)
qed

lemma arena_is_empty:
  assumes "arena_rep cap bk (used,heads,nodes)" "b<length bk"
  shows "(heads!b=0) = (bk!b=[])"
proof -
  have "bucket_chain nodes used (heads!b) (rev (bk!b))" using assms by (auto simp: arena_rep_def)
  thus ?thesis by (cases "bk!b" rule: rev_cases) simp_all
qed

definition bucket_push where
  "bucket_push b v = (\<lambda>(used,heads,nodes). doN {
    p \<leftarrow> mop_array_nth heads b;
    nodes \<leftarrow> mop_array_upd nodes used (v,p);
    ASSERT (used+1 < max_snat 64);
    next \<leftarrow> SPECc2 ''add'' (+) used 1;
    heads \<leftarrow> mop_array_upd heads b next;
    RETURN (next,heads,nodes)
  })"

abbreviation "bucket_push_charge \<equiv> mop_array_nth_cost + mop_array_upd_cost + Abstract_Cost.cost ''add'' (1::nat) + mop_array_upd_cost"

lemma bucket_push_correct:
  assumes R: "arena_rep cap bk s" and b: "b<length bk" and free: "fst s<cap" "cap<max_snat 64"
  shows "bucket_push b v s \<le> SPECT (emb (\<lambda>r. arena_rep cap (bk[b:=bk!b@[v]]) r \<and> fst r=Suc (fst s))
    (lift_acost bucket_push_charge))"
proof -
  obtain used heads nodes where s: "s=(used,heads,nodes)" by (cases s)
  have size: "used < cap" "used+1 < max_snat 64" "used<length nodes" "b<length heads"
    using R free b by (auto simp: s arena_rep_def)
  note rep = arena_push_rep[OF R[unfolded s] b size(1), of v]
  show ?thesis unfolding s bucket_push_def prod.case mop_array_nth_def mop_array_upd_def
      mop_list_get_def mop_list_set_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    using rep size by (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
qed

sepref_def bucket_push_impl is "uncurry2 bucket_push"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a arena_assn\<^sup>d \<rightarrow>\<^sub>a arena_assn"
  unfolding bucket_push_def apply (annot_snat_const "TYPE(64)") by sepref

definition initial_bucket where
  "initial_bucket lv i a = doN {
    b \<leftarrow> mop_array_nth lv i;
    bucket_push b i a
  }"

abbreviation "empty_node \<equiv> (snat_const TYPE(64) 0,snat_const TYPE(64) 0)"
lemma empty_node_init[sepref_gen_algo_rules]:
  "GEN_ALGO empty_node (is_init (vid_assn \<times>\<^sub>a vid_assn))"
  by (simp add: GEN_ALGO_def is_init_def snat_rel_def snat.rel_def snat_invar_0 in_br_conv)

definition init_buckets where
  "init_buckets lv k nb cap = doN {
    heads \<leftarrow> mop_array_new vid_assn 0 nb;
    nodes \<leftarrow> mop_array_new (vid_assn \<times>\<^sub>a vid_assn) empty_node cap;
    for_loop 0 k (initial_bucket lv) (0,heads,nodes)
  }"

abbreviation "seed_charge \<equiv> mop_array_nth_cost + bucket_push_charge"

definition seed_budget where
  "seed_budget k nb cap = cost'_narray_new nb + cost'_narray_new cap + row_loop_cost k seed_charge"

sepref_register bucket_push
sepref_def init_buckets_impl is "uncurry3 init_buckets"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a arena_assn"
  unfolding init_buckets_def initial_bucket_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

context dial
begin

lemma init_buckets_correct:
  assumes lv: "lv=map bucket_of key0" and cap: "K\<le>cap" "cap<max_snat 64"
  shows "init_buckets lv K nb cap \<le> SPECT (emb (\<lambda>a. arena_rep cap buckets0 a \<and> fst a=K)
    (lift_acost (seed_budget K nb cap)))"
proof -
  let ?bk = "\<lambda>i. fold push0 [0..<i] (replicate nb [])"
  let ?I = "\<lambda>i a. arena_rep cap (?bk i) a \<and> fst a=i"
  have len: "length (?bk i)=nb" for i by (induction i) (simp_all add: push0_def)
  have step: "initial_bucket lv i a \<le> SPECT (emb (?I (Suc i)) (lift_acost seed_charge))"
    if i: "i<K" and R: "?I i a" for i a
  proof -
    have b: "lv!i = bucket_of (key0!i)" "i<length lv" using lv i key0_len by simp_all
    have pos: "lv!i<length (?bk i)" using key0_rng[OF i] bucket_of_lt b(1) len by simp
    have free: "fst a<cap" using R cap i by arith
    note push = bucket_push_correct[OF conjunct1[OF R] pos free cap(2), of i]
    show ?thesis unfolding initial_bucket_def mop_array_nth_def mop_list_get_def
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply (rule gwp_use_spec[OF push])
      using R b by (simp_all add: push0_def emb'_def lift_acost_propagate add_ac)
  qed
  have loop: "for_loop 0 K (initial_bucket lv) (0,replicate nb 0,replicate cap (0,0))
      \<le> SPECT (emb (?I K) (lift_acost (row_loop_cost K seed_charge)))"
    apply (rule row_loop_rule[where I="?I"])
    using cap arena_empty[of cap nb] step by simp_all
  show ?thesis unfolding init_buckets_def mop_array_new_def mop_list_init_def snat_const_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF loop])
    by (simp_all add: buckets0_alt emb'_def seed_budget_def lift_acost_propagate add_ac Autoref_Tagging.PROTECT_def)
qed

end

type_synonym level_state = "nat list \<times> nat list list"
definition improve_level where
  "improve_level i = (\<lambda>(v,w) (lv,bk). if i+w < lv!v then
     (lv[v:=i+w],bk[i+w:=bk!(i+w)@[v]]) else (lv,bk))"

definition level_rep where
  "level_rep cap nb = (\<lambda>(lv,bk) (keys,a). keys=lv \<and> (\<forall>x\<in>set lv. x<nb) \<and>
      length bk=nb \<and> arena_rep cap bk a)"

abbreviation "level_assn \<equiv> array_assn vid_assn \<times>\<^sub>a arena_assn"

definition improve_entry where
  "improve_entry links i e = (\<lambda>(keys,a). doN {
     (v,w) \<leftarrow> mop_array_nth links e;
     old \<leftarrow> mop_array_nth keys v;
     ahead \<leftarrow> SPECc2 ''icmp_slt'' (<) i old;
     MIf ahead (doN {
       gap \<leftarrow> SPECc2 ''sub'' (-) old i;
       better \<leftarrow> SPECc2 ''icmp_slt'' (<) w gap;
       MIf better (doN {
         ASSERT (i+w < max_snat 64);
         next \<leftarrow> SPECc2 ''add'' (+) i w;
         keys \<leftarrow> mop_array_upd keys v next;
         a \<leftarrow> bucket_push next v a;
         RETURN (keys,a)
       }) (RETURN (keys,a))
     }) (RETURN (keys,a))
   })"

definition improve_charge where
  "improve_charge = mop_array_nth_cost + mop_array_nth_cost + Abstract_Cost.cost ''icmp_slt'' (2::nat) +
     Abstract_Cost.cost ''if'' 2 + Abstract_Cost.cost ''sub'' 1 + Abstract_Cost.cost ''add'' 1 +
     mop_array_upd_cost + bucket_push_charge"

sepref_def improve_entry_impl is "uncurry3 improve_entry"
  :: "(array_assn (vid_assn \<times>\<^sub>a vid_assn))\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a level_assn\<^sup>d \<rightarrow>\<^sub>a level_assn"
  unfolding improve_entry_def by sepref

lemma improve_entry_correct:
  assumes R: "level_rep cap nb (lv,bk) s" and pos: "e<length links" "links!e=(v,w)" "v<length lv"
    and size: "fst (snd s)<cap" "cap<max_snat 64" "nb<max_snat 64"
  shows "improve_entry links i e s \<le> SPECT (emb (\<lambda>r. level_rep cap nb (improve_level i (v,w) (lv,bk)) r
       \<and> fst (snd r)\<le>Suc (fst (snd s))) (lift_acost improve_charge))"
proof -
  obtain keys a where s: "s=(keys,a)" by (cases s)
  have L: "keys=lv" "\<forall>x\<in>set lv. x<nb" "length bk=nb" "arena_rep cap bk a"
    using R by (simp_all add: s level_rep_def)
  have free: "fst a<cap" using s size by simp
  have old: "lv!v<nb" using L(2) nth_mem[OF pos(3)] by blast
  show ?thesis
  proof (cases "i+w < lv!v")
    case yes: True
    have cmp: "i<lv!v" "w<lv!v-i" "i+w<length bk" "i+w<max_snat 64" using yes old L(3) size(3) by arith+
    note push = bucket_push_correct[OF L(4) cmp(3) free size(2), of v]
    have rng: "\<forall>x\<in>set (lv[v:=i+w]). x<nb" using set_update_subset_insert[of lv v "i+w"] L(2) yes old by auto
    show ?thesis unfolding s improve_entry_def prod.case mop_array_nth_def mop_list_get_def
        mop_array_upd_def mop_list_set_def SPECc2_def L(1)
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply (simp_all only: pos prod.case prod.inject)
      apply (all \<open>(solves \<open>use pos cmp in auto\<close>)?\<close>)
      apply clarify
      apply (rule gwp_use_spec[OF push])
      apply (refine_vcg \<open>-\<close>)
      using L rng yes by (simp add: level_rep_def improve_level_def improve_charge_def emb'_def
          lift_acost_propagate lift_acost_cost sym_cost_simps)
  next
    case False
    have same: "level_rep cap nb (improve_level i (v,w) (lv,bk)) (lv,a)" using R False
      by (simp add: s L(1) improve_level_def)
    show ?thesis unfolding s improve_entry_def prod.case mop_array_nth_def mop_list_get_def
        mop_array_upd_def mop_list_set_def SPECc2_def L(1)
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      apply (simp_all only: pos prod.case prod.inject)
      apply (all \<open>(solves \<open>use pos False in arith\<close>)?\<close>)
      using same False
      apply (simp_all add: emb'_def improve_charge_def lift_acost_propagate lift_acost_cost)
      by (sc_solve; simp add: sym_cost_simps)+
  qed
qed

lemma improve_length[simp]:
  "length (fst (improve_level i e z))=length (fst z)"
  by (cases z; cases e) (simp add: improve_level_def)

lemma level_fold_length[simp]:
  "length (fst (fold (improve_level i) xs z))=length (fst z)"
  by (induction xs arbitrary: z) simp_all

lemma relax_range_correct:
  fixes z :: level_state
  assumes R: "level_rep cap nb z s" and ix: "lo\<le>hi" "hi\<le>length links" "hi<max_snat 64"
    and vertices: "\<And>j. lo\<le>j \<Longrightarrow> j<hi \<Longrightarrow> fst (links!j)<length (fst z)"
    and space: "fst (snd s)+(hi-lo)\<le>cap" "cap<max_snat 64" "nb<max_snat 64"
  shows "for_loop lo hi (improve_entry links i) s \<le> SPECT (emb
    (\<lambda>r. level_rep cap nb (fold (improve_level i) (map ((!) links) [lo..<hi]) z) r \<and>
      fst (snd r)\<le>fst (snd s)+(hi-lo)) (lift_acost (row_loop_cost (hi-lo) improve_charge)))"
proof -
  let ?z = "\<lambda>j. fold (improve_level i) (map ((!) links) [lo..<j]) z"
  let ?I = "\<lambda>j r. level_rep cap nb (?z j) r \<and> fst (snd r)\<le>fst (snd s)+(j-lo)"
  have init: "?I lo s" using R by simp
  have wf: "wfR2 improve_charge" by (simp add: improve_charge_def)
  have step: "improve_entry links i j a \<le> SPECT (emb (?I (Suc j)) (lift_acost improve_charge))"
    if j: "lo\<le>j" "j<hi" and A: "?I j a" for j a
  proof -
    obtain v w where e: "links!j=(v,w)" by (cases "links!j")
    obtain lv bk where old: "?z j=(lv,bk)" by (cases "?z j")
    have V: "v<length lv" using vertices[OF j] arg_cong[OF old, of "\<lambda>z. length (fst z)"] by (simp add: e)
    have J: "j<length links" using ix j by simp
    have free: "fst (snd a)<cap" using j A space(1) by arith
    have oldrep: "level_rep cap nb (lv,bk) a" using A unfolding old by blast
    note enter = improve_entry_correct[OF oldrep J e V free space(2,3), of i]
    have eq: "?z (Suc j) = improve_level i (v,w) (lv,bk)" using j by (simp add: old e)
    show ?thesis apply (rule order.trans[OF enter SPECT_emb_mono])
      unfolding eq using A j by arith
  qed
  show ?thesis using for_loop_rule[where C="\<lambda>_. improve_charge", OF ix(1,3) init wf step]
    by (simp add: row_loop_cost_def sum_list_const_costmult)
qed

context dial
begin

abbreviation "abs_keys lv \<equiv> map (\<lambda>x. low+int x) lv"
abbreviation "abs_link \<equiv> (\<lambda>(v,w). (v,int w))"
abbreviation "absolute_levels \<equiv> (\<lambda>(lv,bk). (abs_keys lv,bk))"

lemma level_arc:
  assumes "fst e < length (fst z)"
  shows "absolute_levels (improve_level i e z) = relax_arc (low+int i) (abs_link e) (absolute_levels z)"
  using assms by (cases e; cases z) (simp add: improve_level_def relax_arc_def bucket_of_def map_update add.assoc nat_int_add)

lemma level_fold:
  assumes "\<And>e. e\<in>set xs \<Longrightarrow> fst e<length (fst z)"
  shows "absolute_levels (fold (improve_level i) xs z) =
    fold (relax_arc (low+int i)) (map abs_link xs) (absolute_levels z)"
  using assms by (induction xs arbitrary: z) (simp_all add: level_arc)

lemma encoded_initial: "abs_keys (map bucket_of key0)=key0"
  using key0_len key0_rng by (intro nth_equalityI) (simp_all add: bucket_of_eq)

end

lemma chain_unique:
  assumes "bucket_chain nodes used p xs" "bucket_chain nodes used p ys"
  shows "xs=ys"
  using assms by (induction xs arbitrary: p ys) (case_tac ys; auto)+

lemma arena_unique:
  assumes "arena_rep cap xs a" "arena_rep cap ys a"
  shows "xs=ys"
proof -
  obtain used heads nodes where a: "a=(used,heads,nodes)" by (cases a)
  have L: "length xs=length ys" using assms by (simp add: a arena_rep_def)
  show ?thesis
  proof (rule nth_equalityI[OF L])
    fix j assume j: "j<length xs"
    have "rev (xs!j)=rev (ys!j)" apply (rule chain_unique[where nodes=nodes and used=used and p="heads!j"])
      using assms j L by (auto simp: a arena_rep_def)
    thus "xs!j=ys!j" by simp
  qed
qed

definition bucket_contents where
  "bucket_contents cap a = (SOME xs. arena_rep cap xs a)"
lemma bucket_contents_rep: "arena_rep cap bk a \<Longrightarrow> bucket_contents cap a=bk"
  unfolding bucket_contents_def by (rule some_equality) (auto intro: arena_unique)

definition scan_buckets where
  "scan_buckets st links = (\<lambda>(i,lv,used,heads,nodes). doN {
    p \<leftarrow> mop_array_nth heads i;
    empty \<leftarrow> SPECc2 ''icmp_eq'' (=) p 0;
    MIf empty (doN {
      ASSERT (i+1 < max_snat 64);
      next \<leftarrow> SPECc2 ''add'' (+) i 1;
      RETURN (next,lv,used,heads,nodes)
    }) (doN {
      ASSERT (0 < p);
      idx \<leftarrow> SPECc2 ''sub'' (-) p 1;
      (v,link) \<leftarrow> mop_array_nth nodes idx;
      heads \<leftarrow> mop_array_upd heads i link;
      k \<leftarrow> mop_array_nth lv v;
      live \<leftarrow> SPECc2 ''icmp_eq'' (=) k i;
      MIf live (doN {
        lo \<leftarrow> mop_array_nth st v;
        ASSERT (v+1 < max_snat 64);
        v' \<leftarrow> SPECc2 ''add'' (+) v 1;
        hi \<leftarrow> mop_array_nth st v';
        r \<leftarrow> for_loop lo hi (improve_entry links i) (lv,used,heads,nodes);
        RETURN (i,r)
      }) (RETURN (i,lv,used,heads,nodes))
    })
  })"

abbreviation "bucket_state_assn \<equiv> vid_assn \<times>\<^sub>a level_assn"
sepref_register improve_entry
sepref_def scan_buckets_impl is "uncurry2 scan_buckets"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn (vid_assn \<times>\<^sub>a vid_assn))\<^sup>k *\<^sub>a bucket_state_assn\<^sup>d \<rightarrow>\<^sub>a bucket_state_assn"
  unfolding scan_buckets_def for_loop_def apply (annot_snat_const "TYPE(64)") by sepref

definition pop_charge where
  "pop_charge = mop_array_nth_cost + Abstract_Cost.cost ''icmp_eq'' (2::nat) +
     Abstract_Cost.cost ''if'' 2 + Abstract_Cost.cost ''sub'' 1 + mop_array_nth_cost +
     mop_array_upd_cost + mop_array_nth_cost + mop_array_nth_cost + Abstract_Cost.cost ''add'' 1 + mop_array_nth_cost"

definition bucket_fixed where
  "bucket_fixed = pop_charge + for_exit_cost + (improve_charge + for_it_cost)"
abbreviation "bucket_guard_charge \<equiv> Abstract_Cost.cost ''icmp_slt'' (1::nat)"
abbreviation "bucket_exit_charge \<equiv> bucket_guard_charge + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"
definition bucket_unit where
  "bucket_unit = bucket_guard_charge + bucket_fixed + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"

lemma bucket_cost_add:
  fixes a b c d :: "(string,nat) acost"
  shows "a\<le>b \<Longrightarrow> c\<le>d \<Longrightarrow> a+c\<le>b+d"
  by (cases a; cases b; cases c; cases d) (auto simp: less_eq_acost_def plus_acost_alt intro: add_mono)

lemma row_budget_le:
  "lift_acost (pop_charge + row_loop_cost l improve_charge) \<le> lift_acost (l *m bucket_unit + bucket_fixed)"
proof -
  have eq: "bucket_unit=(improve_charge+for_it_cost) + (pop_charge+for_exit_cost+bucket_exit_charge)"
    by (simp add: bucket_unit_def bucket_fixed_def add_ac)
  have mult: "l *m (improve_charge + for_it_cost) \<le> l *m bucket_unit"
    unfolding eq costmult_add_distrib by (rule acost_le_add_nat)
  have fixed: "pop_charge+for_exit_cost \<le> bucket_fixed" unfolding bucket_fixed_def by (rule acost_le_add_nat)
  show ?thesis unfolding row_loop_cost_def
    using bucket_cost_add[OF mult fixed] by (simp add: add_ac lift_acost_mono)
qed

locale dial_workspace = dial +
  fixes st :: "nat list" and links :: "(nat \<times> nat) list"
  assumes starts: "length st=Suc K"
    and row_bounds: "\<And>v. v<K \<Longrightarrow> st!v \<le> st!Suc v" "\<And>v. v<K \<Longrightarrow> st!Suc v\<le>length links"
    and rows: "\<And>v. v<K \<Longrightarrow> map abs_link (map ((!) links) [st!v..<st!Suc v]) = down!v"
    and edge_count: "sum_list (map length down)\<le>length links"
    and arena_size: "K + length links < max_snat 64" and bucket_size: "nb < max_snat 64"
begin

abbreviation "cap \<equiv> K+length links"
abbreviation "current_state \<equiv> (\<lambda>(i,lv,a). (abs_keys lv,bucket_contents cap a,i))"

definition scan_rep where
  "scan_rep = (\<lambda>(key,bk,i) (j,lv,a). j=i \<and> key=abs_keys lv \<and> level_rep cap nb (lv,bk) (lv,a))"

lemma scan_view: "scan_rep state s \<Longrightarrow> current_state s=state"
  by (cases state; cases s) (auto simp: scan_rep_def level_rep_def bucket_contents_rep split: prod.splits)

lemma row_degree:
  assumes v: "v<K"
  shows "st!Suc v-st!v=length (down!v)"
  using arg_cong[OF rows[OF v], of length] by simp

lemma edge_dest:
  assumes v: "v<K" and j: "st!v\<le>j" "j < st!Suc v"
  shows "fst (links!j)<K"
proof -
  have "abs_link (links!j)\<in>set (down!v)" unfolding rows[OF v,symmetric] using j by simp
  thus ?thesis using arcs_ok[OF v, of "fst (links!j)" "int (snd (links!j))"]
    by (simp add: split_def)
qed

lemma scan_step_correct:
  assumes R: "scan_rep (key,bk,i) s" and I: "dinv (key,bk,i)" and i: "i<nb"
    and room: "fst (snd (snd s))+unscanned (key,bk,i)\<le>cap"
  defines "l \<equiv> step_work (key,bk,i)-1"
  shows "scan_buckets st links s \<le> SPECT (emb (\<lambda>r. scan_rep (dstep (key,bk,i)) r \<and>
     fst (snd (snd r))\<le>fst (snd (snd s))+l) (lift_acost (l *m bucket_unit + bucket_fixed)))"
proof -
  obtain j lv used heads nodes where S: "s=(j,lv,used,heads,nodes)" by (cases s)
  let ?a = "(used,heads,nodes)"
  have J: "j=i" and K: "key=abs_keys lv" and A: "arena_rep cap bk ?a"
    and nb: "length bk=nb" and rng: "\<forall>v\<in>set lv. v<nb"
    using R by (simp_all add: S scan_rep_def level_rep_def)
  have H: "i<length heads" and B: "i<length bk" using i A nb by (auto simp: arena_rep_def)
  have lvlen: "length lv=K" using I K by (simp add: dinv_def)
  have space: "used+unscanned (key,bk,i)\<le>cap" using room by (simp add: S)
  have limit: "i+1<max_snat 64" using i bucket_size by simp
  have eq: "(heads!i=0)=(bk!i=[])" by (rule arena_is_empty[OF A B])
  show ?thesis
  proof (cases "bk!i=[]")
    case True
    have p: "heads!i=0" using eq True by simp
    have L: "l=0" unfolding l_def by (simp add: step_work_def True)
    have rep: "scan_rep (dstep (key,bk,i)) (Suc i,lv,used,heads,nodes)" using K A nb rng
      by (simp add: scan_rep_def dstep_def True level_rep_def)
    show ?thesis unfolding S J scan_buckets_def prod.case mop_array_nth_def mop_list_get_def SPECc2_def L
      apply (rule gwp_specifies_I)
      apply (refine_vcg \<open>-\<close>)
      using H p limit rep
      apply (simp_all add: emb'_def)
      unfolding bucket_fixed_def pop_charge_def
      apply (simp only: lift_acost_propagate lift_acost_cost)
      apply (rule acost_le_add_right, rule acost_le_add_right)
      by (sc_solve; simp add: sym_cost_simps)
  next
    case False
    obtain vs v where tail: "bk!i=vs@[v]" using False by (cases "bk!i" rule: rev_cases) auto
    let ?p = "heads!i-1"
    obtain x link where node: "nodes!?p=(x,link)" by (cases "nodes!?p")
    note pop = arena_pop_rep[OF A B tail]
    have x: "x=v" using pop(3) by (simp only: node fst_conv)
    have entry: "nodes!?p=(v,link)" using node x by simp
    let ?pop = "(used,heads[i:=link],nodes)"
    let ?bk = "bk[i:=vs]"
    have popped: "arena_rep cap ?bk ?pop" using pop(4) by (simp only: entry snd_conv)
    have v: "v<K" using I i tail nth_mem[OF B] unfolding dinv_def by fastforce
    have vlen: "v<length lv" "v<length st" "Suc v<length st" "v+1<max_snat 64"
      using v lvlen starts arena_size by simp_all
    have key: "key!v=low+int (lv!v)" using K vlen by simp
    show ?thesis
    proof (cases "lv!v=i")
      case stale: False
      have L: "l=0" by (simp add: l_def step_work_def tail key stale)
      have rep: "scan_rep (dstep (key,bk,i)) (i,lv,?pop)" using popped K nb rng
        by (simp add: scan_rep_def level_rep_def dstep_def Let_def tail stale key vlen)
      show ?thesis unfolding S J scan_buckets_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def
          mop_array_upd_def mop_list_set_def L
        apply (rule gwp_specifies_I)
        apply (refine_vcg \<open>-\<close>)
        using H pop(1,2) entry vlen stale rep
        apply (simp_all add: split_def emb'_def)
        unfolding bucket_fixed_def pop_charge_def
        apply (simp only: lift_acost_propagate lift_acost_cost)
        apply (rule acost_le_add_right, rule acost_le_add_right)
        by (sc_solve; simp add: sym_cost_simps)
    next
      case live: True
      let ?lo = "st!v" and ?hi = "st!Suc v"
      let ?bounds = "[?lo..<?hi]"
      let ?z = "fold (improve_level i) (map ((!) links) ?bounds) (lv,?bk)"
      note bounds = row_bounds[OF v]
      have L: "l=?hi-?lo" by (simp add: l_def step_work_def tail key live row_degree[OF v])
      have space': "used+(?hi-?lo)\<le>cap" using dstep_unscanned[OF I i] space L l_def by arith
      have post: "level_rep cap nb (lv,?bk) (lv,?pop)" using popped nb rng by (simp add: level_rep_def)
      have hi: "?hi<max_snat 64" using bounds arena_size by simp
      have dest: "fst (links!h)<length (fst (lv,?bk))" if "?lo\<le>h" "h<?hi" for h
        using edge_dest[OF v that] lvlen by simp
      have run: "for_loop ?lo ?hi (improve_entry links i) (lv,?pop) \<le> SPECT (emb
        (\<lambda>r. level_rep cap nb ?z r \<and> fst (snd r)\<le>used+(?hi-?lo))
        (lift_acost (row_loop_cost (?hi-?lo) improve_charge)))"
        apply (rule relax_range_correct[OF post bounds hi dest, simplified])
        using space' arena_size bucket_size by auto
      have valid: "fst e<length (fst (lv,?bk))" if "e\<in>set (map ((!) links) ?bounds)" for e
        using that dest by auto
      have fold: "absolute_levels ?z = fold (relax_arc (low+int i)) (down!v) (key,?bk)"
        using level_fold[where xs="map ((!) links) ?bounds" and z="(lv,?bk)" and i=i, OF valid] K
        by (simp only: rows[OF v] prod.case)
      have result: "scan_rep (dstep (key,bk,i)) (i,r)" if Z: "level_rep cap nb ?z r" for r
      proof -
        obtain levels bs where z: "?z=(levels,bs)" by (cases ?z)
        obtain lv' ar where r: "r=(lv',ar)" by (cases r)
        have ds: "dstep (key,bk,i)=(abs_keys levels,bs,i)" using fold[symmetric, unfolded z prod.case] live tail key
          by (simp add: dstep_def Let_def)
        show ?thesis using Z by (simp add: ds scan_rep_def level_rep_def z r)
      qed
      show ?thesis unfolding S J scan_buckets_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def
          mop_array_upd_def mop_list_set_def L
        apply (rule gwp_specifies_I)
        apply (refine_vcg \<open>-\<close>)
        apply (simp_all only: H entry prod.inject pop(1,2) vlen live add_0_right)
        apply (all \<open>(solves \<open>use H pop(1,2) vlen entry live in auto\<close>)?\<close>)
        apply clarify
        apply (simp only: Suc_eq_plus1[symmetric] live)
        apply (rule gwp_use_spec[OF run])
        apply (refine_vcg \<open>-\<close>)
        apply (rule emb_leI)
        subgoal using result by simp
        apply (rule order.trans[OF _ row_budget_le])
        by (simp add: pop_charge_def lift_acost_propagate lift_acost_cost sym_cost_simps)
    qed
  qed
qed

end

type_synonym bucket_state = "nat \<times> nat list \<times> bucket_arena"

definition bucket_guard where
  "bucket_guard nb = (\<lambda>(i,lv,used,heads,nodes). SPECc2 ''icmp_slt'' (<) i nb)"

definition dial_pass where
  "dial_pass st links k m nb lv = doN {
    ASSERT (k+m < max_snat 64);
    cap \<leftarrow> SPECc2 ''add'' (+) k m;
    a \<leftarrow> init_buckets lv k nb cap;
    (_,out,_) \<leftarrow> monadic_WHILEIT (\<lambda>_. True) (bucket_guard nb) (scan_buckets st links) (0,lv,a);
    RETURN out
  }"

sepref_register init_buckets scan_buckets
sepref_def dial_pass_impl is "uncurry5 dial_pass"
  :: "(array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn (vid_assn \<times>\<^sub>a vid_assn))\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k
      *\<^sub>a vid_assn\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>d \<rightarrow>\<^sub>a array_assn vid_assn"
  unfolding dial_pass_def bucket_guard_def apply (annot_snat_const "TYPE(64)") by sepref

definition dial_pass_budget where
  "dial_pass_budget k m nb = Abstract_Cost.cost ''add'' (1::nat) + seed_budget k nb (k+m) +
    ((nb + k + 2 * m) *m bucket_unit + bucket_exit_charge)"

context dial_workspace
begin

abbreviation "bucket_start \<equiv> (key0,buckets0,0::nat)"
abbreviation "pending s \<equiv> while_option (\<lambda>(key,bk,i). i<nb) dstep s"
definition pass_inv where
  "pass_inv s \<longleftrightarrow> (let t=current_state s in scan_rep t s \<and> dinv t \<and> pending t=drun \<and>
     fst (snd (snd s))+unscanned t \<le> cap)"

abbreviation "pass_result \<equiv> (\<lambda>lv. \<exists>bk j. drun=Some (abs_keys lv,bk,j))"

lemma seeded_inv:
  assumes L: "lv=map bucket_of key0" and R: "arena_rep cap buckets0 a" "fst a=K"
  shows "pass_inv (0,lv,a)" "current_state (0,lv,a)=bucket_start"
proof -
  have keys: "key0=abs_keys lv" using encoded_initial L by simp
  have b: "bucket_of (key0!v)<nb" if "v<K" for v
    using key0_rng[OF that] by (intro bucket_of_lt) auto
  have rng: "\<forall>x\<in>set lv. x<nb" using b key0_len
    by (auto simp: L in_set_conv_nth)
  have N: "length buckets0=nb" using dinit by (simp add: dinv_def)
  have r: "scan_rep bucket_start (0,lv,a)" using R N keys rng by (simp add: scan_rep_def level_rep_def)
  show view: "current_state (0,lv,a)=bucket_start" by (rule scan_view[OF r])
  have subset: "unscanned bucket_start \<le> (\<Sum>v<K. length (down!v))"
    unfolding unscanned_def prod.case by (rule sum_mono2) auto
  have all: "(\<Sum>v<K. length (down!v))=sum_list (map length down)"
    by (simp add: sum_list_sum_nth down_len atLeast0LessThan)
  have space: "K+unscanned bucket_start\<le>cap" using subset all edge_count by arith
  show "pass_inv (0,lv,a)" unfolding pass_inv_def Let_def view
    using r dinit R(2) space by (simp add: drun_def)
qed

lemma bucket_loop:
  assumes start: "pass_inv s0"
  shows "monadic_WHILEIT (\<lambda>_. True) (bucket_guard nb) (scan_buckets st links) s0
    \<le> SPECT (emb (\<lambda>s. pass_inv s \<and> \<not> fst s<nb)
      (lift_acost (dmeasure (current_state s0) *m bucket_unit + bucket_exit_charge)))"
proof -
  let ?g = "\<lambda>s::bucket_state. fst s<nb"
  let ?E = "\<lambda>s::bucket_state. dmeasure (current_state s) *m bucket_unit"
  let ?B = "\<lambda>s::bucket_state. (step_work (current_state s)-1) *m bucket_unit + bucket_fixed"
  show ?thesis
  proof (rule NREST_Loops.while_rule[where I=pass_inv and g="?g" and E="?E" and B="?B" and Cc=bucket_guard_charge, OF start])
    show "wfR2 (?E s)" for s by (simp add: wfR2_costmult bucket_unit_def bucket_fixed_def
        pop_charge_def improve_charge_def for_it_cost_def for_exit_cost_def)
    show "bucket_guard nb s \<le> SPECT [?g s \<mapsto> lift_acost bucket_guard_charge]" for s::bucket_state
      by (cases s) (simp add: bucket_guard_def SPECc2_def lift_acost_cost one_enat_def)
    fix s assume inv: "pass_inv s" and go: "?g s"
    obtain key bk i where S: "current_state s=(key,bk,i)" by (cases "current_state s")
    let ?t = "(key,bk,i)" and ?next = "dstep (key,bk,i)"
    let ?l = "step_work ?t-1"
    have R: "scan_rep ?t s" and I: "dinv ?t" and run: "pending ?t=drun"
      and space: "fst (snd (snd s))+unscanned ?t\<le>cap" using inv by (simp_all add: pass_inv_def Let_def S)
    have ix: "i<nb" using go R by (cases s) (simp add: scan_rep_def)
    note step = scan_step_correct[OF R I ix space]
    note work = dstep_work[OF I ix] and mem = dstep_unscanned[OF I ix]
    have run': "pending ?next=drun" using run by (subst (asm) while_option_unfold) (simp add: ix)
    have units: "Suc ?l=step_work ?t" by (simp add: step_work_def)
    have charge: "?E r + (bucket_guard_charge + ?B s + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1) \<le> ?E s"
      if view: "current_state r=?next" for r
    proof -
      have add: "(a+b) *m bucket_unit = a *m bucket_unit + b *m bucket_unit" for a b::nat
        by (cases bucket_unit) (simp add: costmult_def plus_acost_alt algebra_simps)
      have budget: "(dmeasure ?next+Suc ?l) *m bucket_unit \<le> dmeasure ?t *m bucket_unit"
        apply (rule costmult_mono_nat) using work units by arith
      show ?thesis using budget unfolding view S add costmult_Suc[symmetric]
        by (simp add: bucket_unit_def add_ac)
    qed
    have step': "scan_buckets st links s \<le> SPECT (emb (\<lambda>r. scan_rep ?next r \<and> fst (snd (snd r))\<le>fst (snd (snd s))+?l)
        (lift_acost (?B s)))" unfolding S by (rule step)
    show "scan_buckets st links s \<le> SPECT (emb (\<lambda>r. pass_inv r \<and>
      ?E r + (bucket_guard_charge + ?B s + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1) \<le> ?E s)
      (lift_acost (?B s)))"
    proof (rule order.trans[OF step' SPECT_emb_mono])
      fix r assume post: "scan_rep ?next r \<and> fst (snd (snd r))\<le>fst (snd (snd s))+?l"
      have view: "current_state r=?next" by (rule scan_view[OF conjunct1[OF post]])
      have room: "fst (snd (snd r))+unscanned ?next\<le>cap" using mem space post by arith
      have inv': "pass_inv r" unfolding pass_inv_def Let_def view using post room run' dstep_inv[OF I ix] by simp
      show "pass_inv r \<and> ?E r + (bucket_guard_charge + ?B s + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1) \<le> ?E s"
        using inv' charge[OF view] by blast
    qed
  qed
qed

theorem dial_pass_correct:
  assumes L: "lv=map bucket_of key0"
  shows "dial_pass st links K (length links) nb lv \<le> SPECT (emb pass_result (lift_acost (dial_pass_budget K (length links) nb)))"
proof -
  note seed = init_buckets_correct[OF L le_add1 arena_size]
  have run: "monadic_WHILEIT (\<lambda>_. True) (bucket_guard nb) (scan_buckets st links) (0,lv,a)
       \<le> SPECT (emb (\<lambda>s. pass_inv s \<and> \<not> fst s<nb)
         (lift_acost ((nb+K+2*length links) *m bucket_unit + bucket_exit_charge)))"
    if R: "arena_rep cap buckets0 a \<and> fst a=K" for a
  proof -
    note inv = seeded_inv[OF L conjunct1[OF R] conjunct2[OF R]]
    have bound: "dmeasure bucket_start\<le>nb+K+2*length links" using initial_work edge_count by arith
    have budget: "dmeasure bucket_start *m bucket_unit + bucket_exit_charge \<le>
        (nb+K+2*length links) *m bucket_unit + bucket_exit_charge"
      by (intro bucket_cost_add costmult_mono_nat bound acost_le_refl)
    show ?thesis apply (rule order.trans[OF bucket_loop[OF inv(1), unfolded inv(2)]])
      using lift_acost_mono[OF budget] by (auto simp: emb'_def le_fun_def)
  qed
  have answer: "pass_result levels" if inv: "pass_inv (i,levels,a)" and endi: "\<not>i<nb" for i levels a
  proof -
    let ?s = "(abs_keys levels,bucket_contents cap a,i)"
    have D: "pending ?s=drun" using inv by (simp add: pass_inv_def Let_def)
    have "Some ?s=drun" using D by (subst (asm) while_option_unfold) (simp add: endi)
    thus ?thesis by (intro exI[of _ "bucket_contents cap a"] exI[of _ i]) (rule sym)
  qed
  show ?thesis unfolding dial_pass_def SPECc2_def
    apply (rule gwp_specifies_I)
    apply (refine_vcg \<open>-\<close>)
    apply (rule gwp_use_spec[OF seed])
    subgoal premises a for a
      apply (rule gwp_bindT_I, rule gwp_use_spec[OF run[OF a(2)]])
      subgoal for s
        apply (cases s)
        apply (simp only: prod.case fst_conv snd_conv split_beta)
        apply (refine_vcg \<open>-\<close>)
        apply (rule emb_leI)
        subgoal using answer by auto
        by (simp only: dial_pass_budget_def lift_acost_propagate lift_acost_cost add_0_left add_0_right one_enat_def[symmetric] add_ac acost_le_refl)
      done
    using arena_size by simp_all
qed

lemmas dial_pass_llvm = llvm_costed_refinement[OF dial_pass_impl.refine[to_hnr, unfolded APP_def] dial_pass_correct]

end

theorem dial_pass_credits:
  "Sum_any (the_acost (dial_pass_budget k m nb)) = 48 * nb + 61 * k + 95 * m + 17"
  unfolding dial_pass_budget_def seed_budget_def bucket_unit_def bucket_fixed_def pop_charge_def improve_charge_def
    row_loop_cost_def for_it_cost_def for_exit_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost;
      simp add: algebra_simps)

declare bucket_push_impl_def[llvm_inline] init_buckets_impl_def[llvm_inline]
  improve_entry_impl_def[llvm_inline] scan_buckets_impl_def[llvm_inline]

end
