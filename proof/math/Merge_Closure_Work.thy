section \<open>Bucket closure work on the child copies\<close>
theory Merge_Closure_Work
  imports Merge_Model
begin

context merge_graph
begin

lemma copy_arc_count:
  "sum_list (map length down) \<le> (\<Sum>j\<leftarrow>[0..<m]. \<Sum>v\<leftarrow>cvs j. deg st v)"
proof -
  have bounded: "length (concat (map f es)) \<le> length es" if "\<forall>e\<in>set es. length (f e) \<le> 1"
    for f :: "nat \<Rightarrow> (nat \<times> int) list" and es using that by (induction es) auto
  have each: "length (arcs_of i) \<le> deg st (vs!(orig!i))" for i
    unfolding arcs_of_def deg_def
    apply (rule order.trans[OF bounded[where es="region_edges (orig!i)"]])
    by (auto simp: region_edges_def split: option.splits)
  let ?f = "\<lambda>u. deg st (vs!u)"
  have s: "sum_list (map length down) \<le> sum_list (map ?f orig)"
  proof -
    have "(\<Sum>i\<leftarrow>xs. length (arcs_of i)) \<le> (\<Sum>i\<leftarrow>xs. ?f (orig!i))" for xs
      by (induction xs) (auto intro: add_mono each)
    note rows = this[of "[0..<K]"]
    have group: "map (\<lambda>i. ?f (orig!i)) [0..<K] = map ?f orig"
      by (rule nth_equalityI) (simp_all add: K_def)
    show ?thesis using rows by (simp add: down_def comp_def group)
  qed
  have row: "(\<Sum>x\<leftarrow>cvs j. ?f (index!x)) = (\<Sum>x\<leftarrow>cvs j. deg st x)" if "j<m" for j
    using ch[OF that] vs_index by (intro arg_cong[of _ _ sum_list] map_cong) auto
  have flatten: "sum_list (map ?f (concat xs)) = (\<Sum>ys\<leftarrow>xs. sum_list (map ?f ys))" for xs
    by (induction xs) simp_all
  have "sum_list (map ?f orig) = (\<Sum>j\<leftarrow>[0..<m]. \<Sum>x\<leftarrow>cvs j. ?f (index!x))"
    by (simp add: orig_def flatten comp_def)
  also have "\<dots> = (\<Sum>j\<leftarrow>[0..<m]. \<Sum>v\<leftarrow>cvs j. deg st v)"
    by (rule arg_cong[of _ _ sum_list], rule map_cong) (auto intro: row)
  finally show ?thesis using s by simp
qed

lemma bucket_count: "nbk \<le> 1 + 2*n + 4*K"
proof -
  have mK: "j \<le> base j" if "j \<le> m" for j using that
  proof (induction j)
    case 0 then show ?case by simp
  next
    case (Suc j)
    have nonempty: "1 \<le> length (cvs j)" using ch[of j] Suc.prems by (cases "cvs j") auto
    have "j \<le> base j" using Suc by simp
    then show ?case using nonempty by (simp add: base_def; arith)
  qed
  have shift: "(\<Sum>i\<leftarrow>[0..<j]. 2*int (length (cvs i)) + 2) = 2*int (base j) + 2*int j" for j
    by (induction j) (simp_all add: base_def algebra_simps)
  show ?thesis using mK[of m] shift[of m]
    unfolding nbk_def low_def floor_def total_shift_def len_orig by linarith
qed

theorem closure_bucket_work:
  assumes ls: "length ls = n" "\<And>u. u<n \<Longrightarrow> floor \<le> ls!u \<and> ls!u \<le> 0"
  defines "keys \<equiv> key0_of ls" and "start \<equiv> (key0_of ls,dial.buckets0 K (key0_of ls) low nbk,0)"
  obtains k where "dial.drun K down keys low nbk = Some ((dial.dstep down low ^^ k) start)"
    "\<forall>j<k. snd (snd ((dial.dstep down low ^^ j) start)) < nbk"
    "nbk \<le> snd (snd ((dial.dstep down low ^^ k) start))"
    "dial.pass_work down low nbk k start \<le> 1 + 2*n + 5*K + 2*(\<Sum>j\<leftarrow>[0..<m]. \<Sum>v\<leftarrow>cvs j. deg st v)"
proof -
  interpret D: dial K down keys low nbk using dial_ok[OF ls] by (simp add: keys_def key0_of_def)
  obtain k where run: "D.drun = Some ((D.dstep ^^ k) start)"
    and before: "\<forall>j<k. snd (snd ((D.dstep ^^ j) start)) < nbk"
    and stop: "nbk \<le> snd (snd ((D.dstep ^^ k) start))"
    and cost: "D.pass_work k start \<le> nbk + K + 2*sum_list (map length down)"
    using D.drun_work unfolding start_def keys_def by blast
  show thesis by (rule that[OF run before stop]) (use cost bucket_count copy_arc_count in linarith)
qed

end
end
