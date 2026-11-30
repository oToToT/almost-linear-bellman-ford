section \<open>DFS with a stack of positions in outgoing rows\<close>
theory DFS_Frames
  imports DFS_Work
begin

type_synonym dfs_frame = "nat \<times> nat \<times> nat"
type_synonym frame_state = "dfs_frame list \<times> nat list \<times> nat list"

locale dfs_rows = input_graph n es source
  for n es source +
  fixes dest :: "nat \<Rightarrow> nat" and row_lo row_hi :: "nat \<Rightarrow> nat"
  assumes positions: "\<And>v. v<n \<Longrightarrow> row_lo v \<le> row_hi v" "\<And>v. v<n \<Longrightarrow> row_hi v \<le> length es"
    and neighbors: "\<And>v. v<n \<Longrightarrow> map dest [row_lo v..<row_hi v] = heads v"
begin

abbreviation "new_frame v \<equiv> (v,row_lo v,row_hi v)"
fun frame_events :: "dfs_frame \<Rightarrow> dfs_event list" where
  "frame_events (v,a,b) = map (\<lambda>j. Discover (dest j)) [a..<b] @ [Finish v]"

fun frame_decode :: "frame_state \<Rightarrow> dfs_state" where
  "frame_decode (stk,ns,fs) = (concat (map frame_events stk), rev ns, rev fs)"

definition frames_start where "frames_start = ([new_frame source],[source],[])"

fun frames_step :: "frame_state \<Rightarrow> frame_state" where
  "frames_step ([],ns,fs) = ([],ns,fs)"
| "frames_step ((v,a,b)#stk,ns,fs) =
    (if a<b then let w=dest a; rest=(v,Suc a,b)#stk
      in if w\<in>set ns then (rest,ns,fs) else (new_frame w # rest,ns@[w],fs)
     else (stk,ns,fs@[v]))"

definition well_stacked where
  "well_stacked s \<longleftrightarrow> dfs_inv (frame_decode s) \<and> (\<forall>(v,a,b)\<in>set (fst s). a\<le>b \<and> b\<le>length es)"

lemma new_events: "v<n \<Longrightarrow> frame_events (new_frame v) = map Discover (heads v) @ [Finish v]"
  using neighbors[of v] by (simp add: map_map comp_def flip: neighbors)

lemma decode_start: "frame_decode frames_start = dfs_start"
  using new_events[OF valid] by (simp add: frames_start_def dfs_start_def)
lemma stacked_start: "well_stacked frames_start"
  using dfs_initial positions[OF valid] by (simp add: well_stacked_def decode_start) (simp add: frames_start_def)

lemma event_advance:
  assumes "a<b"
  shows "frame_events (v,a,b) = Discover (dest a) # frame_events (v,Suc a,b)"
  using assms by (simp add: upt_rec)

lemma frame_empty: "(fst (frame_decode s) = []) = (fst s=[])"
  by (cases s; case_tac a; auto split: prod.splits)

lemma decoded_step:
  assumes I: "well_stacked s"
  shows "frame_decode (frames_step s) = dfs_step (frame_decode s)"
proof -
  obtain stk ns fs where s: "s=(stk,ns,fs)" by (cases s)
  show ?thesis
  proof (cases stk)
    case Nil then show ?thesis by (simp add: s)
  next
    case (Cons fr rest) obtain v a b where fr: "fr=(v,a,b)" by (cases fr)
    show ?thesis
    proof (cases "a<b")
      case False thus ?thesis by (simp add: s Cons fr)
    next
      case True
      have ev: "concat (map frame_events stk) = Discover (dest a) # frame_events (v,Suc a,b) @ concat (map frame_events rest)"
        unfolding Cons list.map concat.simps fr event_advance[OF True] by simp
      have w: "dest a<n" using I True by (auto simp: s well_stacked_def ev dfs_inv_def)
      have push: "map (\<lambda>j. Discover (dest j)) [row_lo (dest a)..<row_hi (dest a)] = map Discover (heads (dest a))"
        using arg_cong[OF neighbors[OF w], of "map Discover"] by (simp add: comp_def)
      show ?thesis unfolding s frame_decode.simps ev dfs_step.simps
        by (simp add: Cons fr True Let_def push split: if_splits)
    qed
  qed
qed

lemma pending_finishes: "finishes (concat (map frame_events stk)) = map fst stk"
proof (induction stk)
  case Nil then show ?case by simp
next
  case (Cons fr stk) obtain v a b where fr: "fr=(v,a,b)" by (cases fr)
  have scan: "map (\<lambda>j. Discover (dest j)) [a..<b] = map Discover (map dest [a..<b])"
    by (simp add: comp_def)
  show ?case using Cons.IH by (simp add: fr scan del: map_map)
qed

lemma stack_depth:
  assumes "well_stacked (stk,ns,fs)"
  shows "length fs + length stk = length ns"
proof -
  have "distinct (rev fs @ map fst stk)" "distinct ns" "set (rev fs @ map fst stk) = set ns"
    using assms by (simp_all add: well_stacked_def dfs_inv_def pending_finishes)
  then show ?thesis using distinct_card[of "rev fs @ map fst stk"] distinct_card[of ns] by simp
qed

lemma stacked_step:
  assumes I: "well_stacked s"
  shows "well_stacked (frames_step s)"
proof -
  have safe: "dfs_inv (frame_decode (frames_step s))" unfolding decoded_step[OF I]
    using dfs_step_inv I unfolding well_stacked_def by blast
  obtain stk ns fs where s: "s=(stk,ns,fs)" by (cases s)
  have ranges: "\<forall>(v,a,b)\<in>set (fst (frames_step s)). a\<le>b \<and> b\<le>length es"
  proof (cases stk)
    case Nil then show ?thesis by (simp add: s)
  next
    case (Cons fr rest) obtain v a b where fr: "fr=(v,a,b)" by (cases fr)
    have w: "dest a<n" if "a<b"
    proof -
      have ev: "concat (map frame_events stk) = Discover (dest a) # frame_events (v,Suc a,b) @ concat (map frame_events rest)"
        unfolding Cons list.map concat.simps fr event_advance[OF that] by simp
      show ?thesis using I by (auto simp: s well_stacked_def ev dfs_inv_def)
    qed
    show ?thesis using I by (auto simp: well_stacked_def s Cons fr Let_def split: if_splits intro: positions[OF w])
  qed
  show ?thesis using safe ranges by (simp add: well_stacked_def)
qed

abbreviation "frames_at i \<equiv> (frames_step ^^ i) frames_start"
lemma frames_simulation: "well_stacked (frames_at i) \<and> frame_decode (frames_at i) = dfs_at i"
  by (induction i) (simp_all add: stacked_start decode_start stacked_step decoded_step)

theorem frames_at_end:
  assumes run: "dfs = Some ([],seen,ord)"
  shows "frames_at dfs_iterations = ([],rev seen,rev ord)"
proof -
  obtain stk ns fs where s: "frames_at dfs_iterations = (stk,ns,fs)" by (cases "frames_at dfs_iterations")
  have final: "frame_decode (frames_at dfs_iterations) = ([],seen,ord)"
    using frames_simulation[of dfs_iterations] dfs_stops_at_count(1) run by simp
  have "stk=[]" using frame_empty[of "frames_at dfs_iterations"] final by (simp add: s)
  with final show ?thesis by (auto simp: s; metis rev_rev_ident)
qed

end
end
