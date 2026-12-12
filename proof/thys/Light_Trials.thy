section \<open>Number of radii tested by the light-shell search\<close>
theory Light_Trials imports "Mikan_Math.Shell_Model" begin

context shells
begin

function query_count :: "nat \<Rightarrow> nat" where
  "query_count j = (if S<j then 0 else if inc_le inc (rad j) \<or> light_at j \<or> (T+7) div 8 \<le> sz j
    then 1 else Suc (query_count (Suc j)))"
  by auto
termination by (relation "measure (\<lambda>j. Suc S - j)") auto

declare query_count.simps[simp del]

lemma next_point_if_continued:
  assumes "\<not> light_at (Suc j)"
  shows "cnt j < cnt (Suc j)"
proof -
  have r: "rad j \<le> rad (Suc j)" by (rule rad_mono) simp
  obtain more where m: "upto (rad (Suc j)) pts = upto (rad j) pts @ more"
    using upto_mono[OF r, of pts] by auto
  have "more \<noteq> []" using assms by (auto simp: light_at_def sz_def m vol_pts_def)
  then show ?thesis by (simp add: cnt_def m)
qed

lemma cnt_le_points: "cnt j \<le> length pts"
  unfolding cnt_def upto_def by (rule length_takeWhile_le)

lemma subsequent_query_count:
  "0<j \<Longrightarrow> query_count j \<le> Suc (length pts - cnt (j-1))"
proof (induction j rule: query_count.induct)
  case (1 j)
  show ?case
  proof (cases "S<j \<or> inc_le inc (rad j) \<or> light_at j \<or> (T+7) div 8 \<le> sz j")
    case True then show ?thesis by (subst query_count.simps) auto
  next
    case False
    have prev: "Suc (j-1)=j" using "1.prems" by simp
    have progress: "cnt (j-1)<cnt j" using next_point_if_continued[of "j-1", unfolded prev] False by blast
    have rec: "query_count (Suc j) \<le> Suc(length pts - cnt j)" using "1.IH" False by simp
    show ?thesis using progress cnt_le_points[of j] rec False by (subst query_count.simps) auto
  qed
qed

theorem light_queries_by_points: "query_count 0 \<le> length pts + 2"
  using subsequent_query_count[of 1] by (subst query_count.simps) (auto split: if_splits)

fun search_with_fuel :: "nat \<Rightarrow> nat \<Rightarrow> lresult" where
  "search_with_fuel 0 j = Fail"
| "search_with_fuel (Suc fuel) j = (if S<j then Fail else if inc_le inc (rad j) then Unfinished
    else if light_at j then Light (cnt (j-1)) (cnt j) else if (T+7) div 8 \<le> sz j then Heavy
    else search_with_fuel fuel (Suc j))"

lemma sufficient_fuel: "query_count j \<le> fuel \<Longrightarrow> search_with_fuel fuel j = lsearch j"
proof (induction fuel arbitrary: j)
  case 0 then have "S<j" by (subst (asm) query_count.simps) (auto split: if_splits)
  then show ?case by (subst lsearch.simps) simp
next
  case (Suc fuel)
  show ?case
    using Suc.prems[unfolded query_count.simps[of j]] Suc.IH[of "Suc j"]
    by (subst lsearch.simps) (auto split: if_splits)
qed

theorem bounded_light_search: "search_with_fuel (length pts+2) 0 = lsearch 0"
  by (rule sufficient_fuel[OF light_queries_by_points])

end
end
