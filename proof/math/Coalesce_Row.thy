section \<open>Streaming minimum-weight parallel edges in first-occurrence order\<close>
theory Coalesce_Row
  imports Input_Graph
begin

type_synonym weighted_row = "(nat \<times> int) list"

definition row_targets :: "weighted_row \<Rightarrow> nat list" where
  "row_targets xs = rev (remdups (rev (map fst xs)))"

definition row_weights :: "weighted_row \<Rightarrow> nat \<Rightarrow> int set" where
  "row_weights xs v = snd ` {e\<in>set xs. fst e=v}"

definition coalesced :: "weighted_row \<Rightarrow> weighted_row" where
  "coalesced xs = map (\<lambda>v. (v,Min (row_weights xs v))) (row_targets xs)"

lemma row_target_set[simp]: "set (row_targets xs) = fst ` set xs" by (simp add: row_targets_def)
lemma row_target_distinct[simp]: "distinct (row_targets xs)" by (simp add: row_targets_def)
lemma coalesced_targets[simp]: "map fst (coalesced xs) = row_targets xs" by (simp add: coalesced_def comp_def)
lemma row_weights_iff[simp]: "w\<in>row_weights xs v \<longleftrightarrow> (v,w)\<in>set xs"
  by (auto simp: row_weights_def image_iff intro!: exI[of _ "(v,w)"])
lemma row_weights_finite[simp]: "finite (row_weights xs v)" by (simp add: row_weights_def)
lemma row_weights_nonempty: "v\<in>set (row_targets xs) \<Longrightarrow> row_weights xs v \<noteq> {}"
  by (auto simp: row_weights_def)

lemma row_targets_snoc:
  "row_targets (xs@[(v,w)]) = (if v\<in>set (row_targets xs) then row_targets xs else row_targets xs@[v])"
  by (simp add: row_targets_def)

lemma row_weights_snoc:
  "row_weights (xs@[(v,w)]) u = (if u=v then insert w (row_weights xs u) else row_weights xs u)"
  by auto

lemma coalesced_new:
  assumes fresh: "v\<notin>set (row_targets xs)"
  shows "coalesced (xs@[(v,w)]) = coalesced xs @ [(v,w)]"
proof -
  have empty: "row_weights xs v={}" using fresh by (auto simp: row_weights_def image_iff)
  show ?thesis unfolding coalesced_def row_targets_snoc using fresh empty
    by (auto simp: row_weights_snoc intro!: map_cong)
qed

lemma coalesced_existing:
  assumes j: "j<length (coalesced xs)" "fst (coalesced xs!j)=v"
  shows "coalesced (xs@[(v,w)]) = (coalesced xs)[j:=(v,min (snd (coalesced xs!j)) w)]"
proof -
  let ?vs = "row_targets xs"
  have in_j: "j<length ?vs" and at_j: "?vs!j=v" using j by (simp_all add: coalesced_def)
  have mem: "v\<in>set ?vs" using nth_mem[OF in_j] at_j by simp
  have vs: "row_targets (xs@[(v,w)])=?vs" using mem by (simp only: row_targets_snoc if_True)
  have same: "(?vs!i=v) = (i=j)" if "i<length ?vs" for i
    using nth_eq_iff_index_eq[OF row_target_distinct that in_j] at_j by simp
  show ?thesis unfolding coalesced_def vs
    apply (rule nth_equalityI)
    subgoal by simp
    subgoal for i using j in_j at_j mem row_weights_nonempty[OF mem] same[of i]
      by (cases "i=j") (simp_all add: row_weights_snoc min.commute nth_list_update)
    done
qed

text \<open>One array holds one-based output positions for the most recent
  occurrence of each compact head. The next row reuses it without clearing.\<close>
definition last_slots where
  "last_slots base xs slots \<longleftrightarrow>
    (\<forall>v\<in>set (row_targets xs). v<length slots) \<and>
    (\<forall>v<length slots. (base < slots!v) = (v\<in>set (row_targets xs))) \<and>
    (\<forall>j<length (row_targets xs). slots!(row_targets xs!j) = Suc (base+j))"

lemma last_slots_lookup:
  assumes tab: "last_slots base xs slots" and v: "v<length slots" "base < slots!v"
  defines "j \<equiv> slots!v - 1 - base"
  shows "j<length (coalesced xs)" "fst (coalesced xs!j)=v" "slots!v=Suc (base+j)"
proof -
  have mem: "v\<in>set (row_targets xs)" using tab v unfolding last_slots_def by blast
  obtain i where i: "i<length (row_targets xs)" "row_targets xs!i=v" using mem unfolding in_set_conv_nth by blast
  have pos: "slots!v=Suc (base+i)" using tab i unfolding last_slots_def by metis
  have "j=i" by (simp add: j_def pos)
  with i pos show "j<length (coalesced xs)" "fst (coalesced xs!j)=v" "slots!v=Suc (base+j)"
    by (simp_all add: coalesced_def)
qed

lemma last_slots_new:
  assumes tab: "last_slots base xs slots" and v: "v<length slots" "slots!v\<le>base"
  shows "last_slots base (xs@[(v,w)]) (slots[v:=Suc (base+length (coalesced xs))])"
proof -
  have fresh: "v\<notin>set (row_targets xs)" using tab v unfolding last_slots_def by auto
  have diff: "row_targets xs!j \<noteq> v" if "j<length (row_targets xs)" for j
    using fresh nth_mem[OF that] by auto
  show ?thesis using tab v by (auto simp: last_slots_def row_targets_snoc fresh
      coalesced_def nth_list_update nth_append less_Suc_eq diff)
qed

lemma last_slots_existing:
  assumes tab: "last_slots base xs slots" and v: "v<length slots" "base < slots!v"
  shows "last_slots base (xs@[(v,w)]) slots"
  using assms unfolding last_slots_def by (simp add: row_targets_snoc)

lemma last_slots_next_row:
  assumes tab: "last_slots base xs slots"
  shows "last_slots (base+length (coalesced xs)) [] slots"
proof -
  have upper: "slots!v \<le> base+length (coalesced xs)" if "v<length slots" for v
  proof (cases "base<slots!v")
    case True
    note pos = last_slots_lookup[OF tab that True]
    show ?thesis using pos(1,3) by arith
  next
    case False thus ?thesis by simp
  qed
  show ?thesis by (simp add: last_slots_def row_targets_def not_less upper)
qed

definition rename_row :: "(nat \<Rightarrow> nat) \<Rightarrow> weighted_row \<Rightarrow> weighted_row" where
  "rename_row f xs = map (\<lambda>(v,w). (f v,w)) xs"

lemma rename_row_mem: "(z,w)\<in>set (rename_row f xs) \<longleftrightarrow> (\<exists>v. (v,w)\<in>set xs \<and> f v=z)"
  by (induction xs) (auto simp: rename_row_def split: prod.splits)

lemma coalesced_rename:
  assumes inject: "inj_on f (set (row_targets xs))"
  shows "coalesced (rename_row f xs) = rename_row f (coalesced xs)"
proof -
  have rem: "remdups (map f ys) = map f (remdups ys)" if "inj_on f (set ys)" for ys
  proof -
    have D: "distinct (map f (remdups ys))" using that by (simp add: distinct_map)
    show ?thesis using remdups_map_remdups[of f ys] distinct_remdups_id[OF D] by simp
  qed
  have heads: "map fst (rename_row f xs)=map f (map fst xs)"
    by (simp add: rename_row_def comp_def split_def)
  have inj: "inj_on f (set (rev (map fst xs)))" using inject by simp
  have order: "row_targets (rename_row f xs) = map f (row_targets xs)"
    by (simp only: row_targets_def heads rev_map rem[OF inj, unfolded rev_map])
  have weights: "row_weights (rename_row f xs) (f v) = row_weights xs v" if v: "v\<in>set (row_targets xs)" for v
  proof (rule set_eqI)
    fix w
    have unique: "u=v" if eq: "f u=f v" and edge: "(u,y)\<in>set xs" for u y
    proof -
      have "u\<in>set (row_targets xs)" using imageI[OF edge, of fst] by simp
      thus ?thesis by (rule inj_onD[OF inject eq _ v])
    qed
    show "(w\<in>row_weights (rename_row f xs) (f v)) = (w\<in>row_weights xs v)"
      unfolding row_weights_iff rename_row_mem using unique by blast
  qed
  have rhs: "rename_row f (coalesced xs) = map (\<lambda>v. (f v, Min (row_weights xs v))) (row_targets xs)"
    by (simp add: rename_row_def coalesced_def comp_def)
  show ?thesis unfolding rhs unfolding coalesced_def order map_map
    by (rule map_cong[OF refl]) (simp add: comp_def weights)
qed

context input_graph
begin

definition input_row where "input_row u = map snd (filter (\<lambda>e. fst e=u) es)"

lemma input_row_targets: "map fst (input_row u) = heads u"
  by (simp add: input_row_def heads_def split_def comp_def)

lemma input_row_weights: "row_weights (input_row u) v = weights_between u v"
  by (auto simp: input_row_def row_weights_def weights_between_iff image_iff)

lemma coalesced_records:
  "records ns = concat (map (\<lambda>i. map (\<lambda>(v,w). (i,compact_id ns v,w))
       (coalesced (input_row (ns!i)))) [0..<length ns])"
  by (simp add: records_def coalesced_def row_targets_def input_row_targets input_row_weights comp_def)

theorem records_from_compact_rows:
  assumes ns: "distinct ns" "set ns={v. reachable es source v}"
  shows "records ns = concat (map (\<lambda>i. map (Pair i) (coalesced
      (rename_row (compact_id ns) (input_row (ns!i))))) [0..<length ns])"
proof -
  have row: "coalesced (rename_row (compact_id ns) (input_row (ns!i))) =
       rename_row (compact_id ns) (coalesced (input_row (ns!i)))" if i: "i<length ns" for i
  proof (rule coalesced_rename)
    have root: "reachable es source (ns!i)" using nth_mem[OF i] ns(2) by blast
    have heads: "set (row_targets (input_row (ns!i))) = set (heads (ns!i))"
      using arg_cong[OF input_row_targets[of "ns!i"], of set] by simp
    have sub: "set (row_targets (input_row (ns!i))) \<subseteq> set ns"
      using live_head[OF root] ns(2) unfolding heads by blast
    show "inj_on (compact_id ns) (set (row_targets (input_row (ns!i))))"
    proof (rule inj_onI)
      fix u v assume u: "u\<in>set (row_targets (input_row (ns!i)))" and v: "v\<in>set (row_targets (input_row (ns!i)))"
        and eq: "compact_id ns u=compact_id ns v"
      have in_ns: "u\<in>set ns" "v\<in>set ns" using sub u v by blast+
      show "u=v" using arg_cong[OF eq, of "(!) ns"]
        by (simp only: compact_id_member(2)[OF ns(1) in_ns(1)] compact_id_member(2)[OF ns(1) in_ns(2)])
    qed
  qed
  show ?thesis unfolding coalesced_records
    apply (intro arg_cong[where f=concat] map_cong[OF refl])
    subgoal for i
      apply (subst row)
      by (simp_all add: rename_row_def comp_def split_def)
    done
qed

end
end
