section \<open>The front end on the RAM: adjacency, depth-first search, compaction, rows\<close>
theory Front_RAM
  imports Finish_RAM "Mikan_Adaptive.Staged_Public"
begin

instantiation dfs_event :: mag begin
fun mag_dfs_event :: "dfs_event \<Rightarrow> nat" where
  "mag_dfs_event (Discover v) = v"
| "mag_dfs_event (Finish v) = v"
instance ..
end

text \<open>
  The public solver first checks the input, finds the vertices reachable from the source by
  depth-first search, renames them, keeps the least weight of every pair, and lays the arcs
  out in rows. The HOL definitions of these steps filter the whole edge list once per vertex;
  here each is a pass over arrays, proved to compute the same value in \<open>O(n + m)\<close> steps.
\<close>

subsection \<open>Passes\<close>

lemma tfold_val: "(\<And>x s. tval (f x s) = g x s) \<Longrightarrow> tval (tfold f xs s) = fold g xs s"
  by (induction xs arbitrary: s) simp_all

lemma tfold_time: "(\<And>x s. x \<in> set xs \<Longrightarrow> ttime (f x s) \<le> c) \<Longrightarrow> ttime (tfold f xs s) \<le> c * length xs + 1"
proof (induction xs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have "ttime (f x s) \<le> c" using Cons.prems by simp
  moreover have "ttime (tfold f xs (tval (f x s))) \<le> c * length xs + 1" using Cons.prems by (intro Cons.IH) simp
  ultimately show ?case by simp
qed

text \<open>Passes that build a list one cell per step, each equal to the step that charged the pass.\<close>

lemma tfold_cons: "tfold (\<lambda>x a. step 1 (x # a)) xs acc = step (length xs + 1) (rev xs @ acc)"
  by (induction xs arbitrary: acc) (rule tick_eqI; simp add: max.left_commute max.commute)+

lemma tfold_snoc: "tfold (\<lambda>x a. step 2 (a @ [g x])) xs acc = step (2 * length xs + 1) (acc @ map g xs)"
  by (induction xs arbitrary: acc) (rule tick_eqI; simp add: max.left_commute max.commute)+

primrec tconcat :: "'a::mag list list \<Rightarrow> 'a list \<Rightarrow> 'a list tick" where
  "tconcat [] acc = step 1 acc"
| "tconcat (r # rs) acc = do { a \<leftarrow> tfold (\<lambda>x a. step 2 (a @ [x])) r acc; tconcat rs a }"

lemma tconcat_eq: "tconcat rows acc = step (length rows + 2 * length (concat rows) + 1) (acc @ concat rows)"
proof -
  have i: "\<And>r a. tfold (\<lambda>x a. step 2 (a @ [x])) r a = step (2 * length r + 1) (a @ r)"
    using tfold_snoc[of "\<lambda>x. x"] by simp
  show ?thesis
    by (induction rows arbitrary: acc) (rule tick_eqI; simp add: i max.left_commute max.commute)+
qed

definition bucket :: "('a \<Rightarrow> nat) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'b list list" where
  "bucket kf f N xs = foldr (\<lambda>x a. a[kf x := f x # a ! kf x]) xs (replicate N [])"

lemma bucket_length: "length (bucket kf f N xs) = N"
  unfolding bucket_def by (induction xs) simp_all

lemma bucket_nth:
  "(\<And>x. x \<in> set xs \<Longrightarrow> kf x < N) \<Longrightarrow> u < N \<Longrightarrow> bucket kf f N xs ! u = map f (filter (\<lambda>x. kf x = u) xs)"
proof (induction xs)
  case Nil then show ?case by (simp add: bucket_def)
next
  case (Cons x xs)
  have l: "length (bucket kf f N xs) = N" by (rule bucket_length)
  have k: "kf x < N" using Cons.prems by simp
  have IH: "bucket kf f N xs ! u = map f (filter (\<lambda>x. kf x = u) xs)" using Cons.prems by (intro Cons.IH) simp_all
  have "bucket kf f N (x # xs) = (bucket kf f N xs)[kf x := f x # bucket kf f N xs ! kf x]" by (simp add: bucket_def)
  then show ?case using IH l k Cons.prems(2) by (cases "kf x = u") (simp_all add: nth_list_update)
qed

definition tbucket :: "('a::mag \<Rightarrow> nat) \<Rightarrow> ('a \<Rightarrow> 'b::mag) \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'b list list tick" where tbucket_flat:
  "tbucket kf f N xs = do {
     a \<leftarrow> step (N + 1) (replicate N []);
     ys \<leftarrow> tfold (\<lambda>x a. step 1 (x # a)) xs [];
     tfold (\<lambda>x a. step 6 (a[kf x := f x # a ! kf x])) ys a }"

lemma tbucket_def: "tbucket kf f N xs = do {
     a \<leftarrow> step (N + 1) (replicate N []);
     ys \<leftarrow> step (length xs + 1) (rev xs);
     tfold (\<lambda>x a. step 6 (a[kf x := f x # a ! kf x])) ys a }"
  unfolding tbucket_flat tfold_cons by simp

lemma tbucket: "tval (tbucket kf f N xs) = bucket kf f N xs" "ttime (tbucket kf f N xs) \<le> N + 7 * length xs + 3"
proof -
  show "tval (tbucket kf f N xs) = bucket kf f N xs"
    unfolding tbucket_def bucket_def foldr_conv_fold by (simp add: tfold_val[of _ "\<lambda>x a. a[kf x := f x # a ! kf x]"])
  have "ttime (tfold (\<lambda>x a. step 6 (a[kf x := f x # a ! kf x])) (rev xs) (replicate N [])) \<le> 6 * length (rev xs) + 1"
    by (rule tfold_time) simp
  then show "ttime (tbucket kf f N xs) \<le> N + 7 * length xs + 3" by (simp add: tbucket_def)
qed

lemma ind_sum: "(a::nat) < N \<Longrightarrow> (\<Sum>u<N. if a = u then 1 else (0::nat)) = 1" by simp

lemma bucket_count: "(\<And>x. x \<in> set xs \<Longrightarrow> kf x < (N::nat)) \<Longrightarrow> (\<Sum>u<N. length (filter (\<lambda>x. kf x = u) xs)) = length xs"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have k: "kf x < N" using Cons.prems by simp
  have "(\<Sum>u<N. length (filter (\<lambda>y. kf y = u) (x # xs))) = (\<Sum>u<N. length (filter (\<lambda>y. kf y = u) xs) + (if kf x = u then 1 else 0))"
    by (intro sum.cong) simp_all
  also have "\<dots> = (\<Sum>u<N. length (filter (\<lambda>y. kf y = u) xs)) + (\<Sum>u<N. if kf x = u then 1 else 0)" by (rule sum.distrib)
  also have "(\<Sum>u<N. if kf x = u then 1 else (0::nat)) = 1" by (rule ind_sum[OF k])
  finally show ?case using Cons by simp
qed

lemma bucket_count_distinct:
  "distinct us \<Longrightarrow> sum_list (map (\<lambda>u. length (filter (\<lambda>x. kf x = u) xs)) us) \<le> length xs"
proof (induction xs)
  case Nil then show ?case by (induction us) simp_all
next
  case (Cons x xs)
  have "sum_list (map (\<lambda>u. length (filter (\<lambda>y. kf y = u) (x # xs))) us)
      = sum_list (map (\<lambda>u. length (filter (\<lambda>y. kf y = u) xs)) us) + sum_list (map (\<lambda>u. if kf x = u then 1 else 0) us)"
  proof -
    have "map (\<lambda>u. length (filter (\<lambda>y. kf y = u) (x # xs))) us
        = map (\<lambda>u. length (filter (\<lambda>y. kf y = u) xs) + (if kf x = u then 1 else 0)) us" by simp
    then show ?thesis by (simp only: sum_list_addf)
  qed
  moreover have "sum_list (map (\<lambda>u. if kf x = u then 1 else (0::nat)) us) \<le> 1"
    using Cons.prems by (simp add: sum_list_distinct_conv_sum_set sum.delta')
  ultimately show ?case using Cons by simp
qed

subsection \<open>Depth-first search with a mark array\<close>

fun ev_vertex :: "dfs_event \<Rightarrow> nat" where
  "ev_vertex (Discover v) = v" | "ev_vertex (Finish v) = v"

fun rdfs_step :: "nat list list \<Rightarrow> dfs_state \<times> bool list \<Rightarrow> dfs_state \<times> bool list" where
  "rdfs_step adj ((Discover v # xs, seen, ord), mk) =
     (if mk ! v then ((xs, seen, ord), mk) else ((map Discover (adj ! v) @ Finish v # xs, v # seen, ord), mk[v := True]))"
| "rdfs_step adj ((Finish v # xs, seen, ord), mk) = ((xs, seen, v # ord), mk)"
| "rdfs_step adj (([], seen, ord), mk) = (([], seen, ord), mk)"

fun rdfs_cost :: "nat list list \<Rightarrow> dfs_state \<times> bool list \<Rightarrow> nat" where
  "rdfs_cost adj ((Discover v # xs, seen, ord), mk) = (if mk ! v then 3 else 2 * length (adj ! v) + 6)"
| "rdfs_cost adj _ = 3"

text \<open>A round of the search pushes the successors of a new vertex one by one, last first.\<close>

function tdpush :: "nat list \<Rightarrow> nat \<Rightarrow> dfs_event list \<Rightarrow> dfs_event list tick" where
  "tdpush a i acc = (if i < length a then do {
       acc' \<leftarrow> step 2 (Discover (a ! (length a - Suc i)) # acc); tdpush a (Suc i) acc' }
     else step 2 acc)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(a, i, acc). length a - i)") auto

declare tdpush.simps [simp del]

lemma tdpush_run: "tdpush a i acc = step (2 * (length a - i) + 2) (map Discover (take (length a - i) a) @ acc)"
proof (induction "length a - i" arbitrary: i acc)
  case 0
  then have l: "length a \<le> i" by simp
  then show ?case by (subst tdpush.simps) (simp del: add_2_eq_Suc')
next
  case (Suc k)
  then have i: "i < length a" and k: "length a - Suc i = k" "length a - i = Suc k" by simp_all
  have IH: "\<And>acc. tdpush a (Suc i) acc = step (2 * k + 2) (map Discover (take k a) @ acc)"
    using Suc.hyps(1)[OF k(1)[symmetric]] unfolding k(1) .
  have t: "take (Suc k) a = take k a @ [a ! k]" using k i by (simp add: take_Suc_conv_app_nth)
  show ?case unfolding k(2) using i
    by (subst tdpush.simps) (rule tick_eqI; simp add: IH t k(1) max.left_commute max.commute)
qed

lemma tdpush: "tdpush a 0 acc = step (2 * length a + 2) (map Discover a @ acc)"
  using tdpush_run[of a 0 acc] by simp

definition tdfs_step :: "nat list list \<Rightarrow> dfs_state \<times> bool list \<Rightarrow> (dfs_state \<times> bool list) tick" where
  "tdfs_step adj s = (case s of ((evs, seen, ord), mk) \<Rightarrow> (case evs of
       [] \<Rightarrow> step 3 (([], seen, ord), mk)
     | e # xs \<Rightarrow> (case e of
         Discover v \<Rightarrow> if mk ! v then step 3 ((xs, seen, ord), mk)
           else do { ys \<leftarrow> tdpush (adj ! v) 0 (Finish v # xs); step 4 ((ys, v # seen, ord), mk[v := True]) }
       | Finish v \<Rightarrow> step 3 ((xs, seen, v # ord), mk))))"

lemma tdfs_step: "tdfs_step adj s = step (rdfs_cost adj s) (rdfs_step adj s)"
proof -
  obtain evs seen ord mk where s: "s = ((evs, seen, ord), mk)" by (metis prod.collapse)
  show ?thesis
  proof (cases evs)
    case Nil then show ?thesis by (simp add: tdfs_step_def s)
  next
    case (Cons e xs)
    show ?thesis
    proof (cases e)
      case (Discover v)
      show ?thesis
      proof (cases "mk ! v")
        case True then show ?thesis by (simp add: tdfs_step_def s Cons Discover)
      next
        case False show ?thesis
          by (rule tick_eqI) (simp_all add: tdfs_step_def s Cons Discover False tdpush max.left_commute max.commute)
      qed
    next
      case (Finish v) then show ?thesis by (simp add: tdfs_step_def s Cons)
    qed
  qed
qed

definition tdfs :: "nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (dfs_state \<times> bool list) tick" where tdfs_flat:
  "tdfs adj n src = do {
     mk \<leftarrow> step (n + 1) (replicate n False);
     evs \<leftarrow> tdpush (adj ! src) 0 [Finish src];
     s0 \<leftarrow> step 3 ((evs, [src], []), mk[src := True]);
     twhile 2 (\<lambda>s. fst (fst s) \<noteq> []) (tdfs_step adj) s0 }"

lemma tdfs_def: "tdfs adj n src = do {
     s0 \<leftarrow> step (2 * length (adj ! src) + n + 6) ((map Discover (adj ! src) @ [Finish src], [src], []), (replicate n False)[src := True]);
     twhile 2 (\<lambda>s. fst (fst s) \<noteq> []) (\<lambda>s. step (rdfs_cost adj s) (rdfs_step adj s)) s0 }"
proof -
  have f: "tdfs_step adj = (\<lambda>s. step (rdfs_cost adj s) (rdfs_step adj s))" by (rule ext) (rule tdfs_step)
  show ?thesis unfolding tdfs_flat f tdpush by (rule tick_eqI) (simp_all add: max.left_commute max.commute)
qed

context input_graph
begin

definition dfs_ok :: "dfs_state \<times> bool list \<Rightarrow> bool" where
  "dfs_ok s \<longleftrightarrow> length (snd s) = n \<and> (\<forall>v<n. snd s ! v \<longleftrightarrow> v \<in> set (fst (snd (fst s)))) \<and>
     (\<forall>e\<in>set (fst (fst s)). ev_vertex e < n)"

definition dfs_pot :: "nat list list \<Rightarrow> dfs_state \<times> bool list \<Rightarrow> nat" where
  "dfs_pot adj s = 5 * length (fst (fst s)) + 7 * sum (\<lambda>v. length (adj ! v) + 2) {v. v < n \<and> \<not> snd s ! v}"

lemma dfs_simulates:
  assumes adj: "\<And>u. u < n \<Longrightarrow> adj ! u = heads u" and ok: "dfs_ok s"
  shows "fst (rdfs_step adj s) = dfs_step (fst s)" "dfs_ok (rdfs_step adj s)"
proof -
  obtain xs seen ord mk where s: "s = ((xs, seen, ord), mk)" by (metis prod.collapse)
  have L: "length mk = n" and M: "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set seen" and E: "\<And>e. e \<in> set xs \<Longrightarrow> ev_vertex e < n"
    using ok by (simp_all add: dfs_ok_def s)
  have "fst (rdfs_step adj s) = dfs_step (fst s) \<and> dfs_ok (rdfs_step adj s)"
  proof (cases xs)
    case Nil then show ?thesis using ok by (simp add: s)
  next
    case (Cons e ys)
    show ?thesis
    proof (cases e)
      case (Discover v)
      have v: "v < n" using E Cons Discover by fastforce
      show ?thesis
      proof (cases "mk ! v")
        case True then show ?thesis using M[OF v] L M E by (auto simp: s Cons Discover dfs_ok_def)
      next
        case False
        have hv: "\<And>x. x \<in> set (heads v) \<Longrightarrow> x < n" by (rule head_valid)
        have "dfs_ok ((map Discover (heads v) @ Finish v # ys, v # seen, ord), mk[v := True])"
          unfolding dfs_ok_def using L M E v hv by (auto simp: Cons nth_list_update)
        then show ?thesis using False M[OF v] adj[OF v] by (simp add: s Cons Discover)
      qed
    next
      case (Finish v)
      then show ?thesis using ok by (auto simp: s Cons dfs_ok_def)
    qed
  qed
  then show "fst (rdfs_step adj s) = dfs_step (fst s)" "dfs_ok (rdfs_step adj s)" by simp_all
qed

definition dfs_meas :: "nat list list \<Rightarrow> dfs_state \<times> bool list \<Rightarrow> nat" where
  "dfs_meas adj s = length (fst (fst s)) + sum (\<lambda>v. length (adj ! v) + 2) {v. v < n \<and> \<not> snd s ! v}"

lemma dfs_pays:
  assumes ok: "dfs_ok s" and ne: "fst (fst s) \<noteq> []"
  shows "rdfs_cost adj s + 2 + dfs_pot adj (rdfs_step adj s) \<le> dfs_pot adj s"
    "dfs_meas adj (rdfs_step adj s) < dfs_meas adj s"
proof -
  obtain xs seen ord mk where s: "s = ((xs, seen, ord), mk)" by (metis prod.collapse)
  have L: "length mk = n" and E: "\<And>e. e \<in> set xs \<Longrightarrow> ev_vertex e < n" using ok by (simp_all add: dfs_ok_def s)
  obtain e ys where xs: "xs = e # ys" using ne by (cases xs) (simp_all add: s)
  let ?S = "\<lambda>mk. sum (\<lambda>v. length (adj ! v) + 2) {v. v < n \<and> \<not> mk ! v}"
  have "rdfs_cost adj s + 2 + dfs_pot adj (rdfs_step adj s) \<le> dfs_pot adj s \<and> dfs_meas adj (rdfs_step adj s) < dfs_meas adj s"
  proof (cases e)
    case (Discover v)
    have v: "v < n" using E xs Discover by fastforce
    show ?thesis
    proof (cases "mk ! v")
      case True then show ?thesis by (simp add: s xs Discover dfs_pot_def dfs_meas_def)
    next
      case False
      have set: "{x. x < n \<and> \<not> mk[v := True] ! x} = {x. x < n \<and> \<not> mk ! x} - {v}"
        using L v by (auto simp: nth_list_update)
      have mem: "v \<in> {x. x < n \<and> \<not> mk ! x}" using v False by simp
      have S: "?S mk = (length (adj ! v) + 2) + ?S (mk[v := True])"
        unfolding set by (rule sum.remove[OF _ mem]) simp
      show ?thesis using S False by (simp add: s xs Discover dfs_pot_def dfs_meas_def)
    qed
  next
    case (Finish v) then show ?thesis by (simp add: s xs dfs_pot_def dfs_meas_def)
  qed
  then show "rdfs_cost adj s + 2 + dfs_pot adj (rdfs_step adj s) \<le> dfs_pot adj s"
    "dfs_meas adj (rdfs_step adj s) < dfs_meas adj s" by simp_all
qed


lemma heads_count: "(\<Sum>v<n. length (heads v)) = length es"
proof -
  have "length (heads v) = length (filter (\<lambda>e. fst e = v) es)" for v
    by (simp add: heads_def case_prod_unfold)
  then have "(\<Sum>v<n. length (heads v)) = (\<Sum>v<n. length (filter (\<lambda>e. fst e = v) es))" by simp
  also have "\<dots> = length es" using wf by (intro bucket_count) (auto simp: valid_input_graph_def)
  finally show ?thesis .
qed

theorem tdfs_spec:
  assumes adj: "length adj = n" "\<And>u. u < n \<Longrightarrow> adj ! u = heads u"
  obtains seen ord mk where "dfs = Some ([], seen, ord)" "dfs_inv ([], seen, ord)"
    "tval (tdfs adj n source) = (([], seen, ord), mk)" "length mk = n" "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set seen"
    "ttime (tdfs adj n source) \<le> 15 * n + 14 * length es + 13"
proof -
  let ?b = "\<lambda>s::dfs_state \<times> bool list. fst (fst s) \<noteq> []"
  let ?f = "\<lambda>s. step (rdfs_cost adj s) (rdfs_step adj s)"
  let ?s0 = "((map Discover (adj ! source) @ [Finish source], [source], []), (replicate n False)[source := True])"
  have hs: "adj ! source = heads source" by (rule adj(2)[OF valid])
  have fs0: "fst ?s0 = dfs_start" by (simp add: dfs_start_def hs)
  have ok0: "dfs_ok ?s0" unfolding dfs_ok_def using valid head_valid by (auto simp: hs nth_list_update)
  have fv: "(\<lambda>s. tval (?f s)) = rdfs_step adj" by simp
  have cm: "map_option fst (while_option ?b (rdfs_step adj) ?s0) = while_option (\<lambda>s. fst s \<noteq> []) dfs_step (fst ?s0)"
    by (rule while_option_commute_invariant[where P = dfs_ok]) (use dfs_simulates[OF adj(2)] ok0 in auto)
  obtain seen ord where run: "dfs = Some ([], seen, ord)" and inv: "dfs_inv ([], seen, ord)" by (rule dfs_final)
  have "while_option (\<lambda>s. fst s \<noteq> []) dfs_step (fst ?s0) = Some ([], seen, ord)" using run unfolding fs0 dfs_def .
  then obtain s' where r: "while_option ?b (rdfs_step adj) ?s0 = Some s'" and fs: "fst s' = ([], seen, ord)" using cm by auto
  have oks: "dfs_ok s'" using while_option_rule[where P = dfs_ok, OF _ r] ok0 dfs_simulates(2)[OF adj(2)] by blast
  have tv: "tval (twhile 2 ?b ?f ?s0) = s'" by (rule twhile_value) (simp add: r)
  obtain mk where s': "s' = (([], seen, ord), mk)" using fs by (metis prod.collapse)
  have body: "dfs_ok (tval (?f s)) \<and> dfs_meas adj (tval (?f s)) < dfs_meas adj s \<and>
      int (ttime (?f s)) + int 2 + int (dfs_pot adj (tval (?f s))) \<le> int (dfs_pot adj s)" if "dfs_ok s" "?b s" for s
  proof -
    note P = dfs_pays[OF that, of adj]
    have "int (rdfs_cost adj s) + 2 + int (dfs_pot adj (rdfs_step adj s)) \<le> int (dfs_pot adj s)"
      using P(1) by linarith
    then show ?thesis using dfs_simulates(2)[OF adj(2) that(1)] P(2) by simp
  qed
  note W = twhile_rule[where P = dfs_ok and b = ?b and f = ?f and c = 2 and \<mu> = "dfs_meas adj" and \<Phi> = "\<lambda>s. int (dfs_pot adj s)", OF ok0 body]
  have "int (ttime (twhile 2 ?b ?f ?s0)) \<le> int (dfs_pot adj ?s0) + 2" using W(3) by linarith
  then have tw: "ttime (twhile 2 ?b ?f ?s0) \<le> dfs_pot adj ?s0 + 2" by linarith
  have sub: "sum (\<lambda>v. length (adj ! v) + 2) {v. v < n \<and> \<not> ((replicate n False)[source := True]) ! v} \<le> (\<Sum>v<n. length (adj ! v) + 2)"
    by (rule sum_mono2) auto
  have tot: "(\<Sum>v<n. length (adj ! v) + 2) = length es + 2 * n"
  proof -
    have "(\<Sum>v<n. length (adj ! v) + 2) = (\<Sum>v<n. length (heads v) + 2)" by (simp add: adj(2) del: add_2_eq_Suc')
    also have "\<dots> = (\<Sum>v<n. length (heads v)) + 2 * n" by (simp only: sum.distrib) simp
    finally have "(\<Sum>v<n. length (adj ! v) + 2) = (\<Sum>v<n. length (heads v)) + 2 * n" .
    then show ?thesis using heads_count by simp
  qed
  have ls: "length (adj ! source) \<le> length es"
  proof -
    have "length (adj ! source) \<le> (\<Sum>v<n. length (adj ! v))" using valid by (intro member_le_sum) simp_all
    also have "\<dots> = length es" using heads_count by (simp add: adj(2))
    finally show ?thesis .
  qed
  have p0: "dfs_pot adj ?s0 \<le> 5 * length (adj ! source) + 5 + 7 * length es + 14 * n"
    using sub tot by (simp add: dfs_pot_def)
  have "ttime (tdfs adj n source) = 2 * length (adj ! source) + n + 6 + ttime (twhile 2 ?b ?f ?s0)" by (simp add: tdfs_def)
  then have tt: "ttime (tdfs adj n source) \<le> 15 * n + 14 * length es + 13" using tw p0 ls by linarith
  show thesis
  proof (rule that[OF run inv])
    show "tval (tdfs adj n source) = (([], seen, ord), mk)" using tv s' by (simp add: tdfs_def)
    show "length mk = n" using oks s' by (simp add: dfs_ok_def)
    show "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set seen" using oks s' by (simp add: dfs_ok_def)
  qed (rule tt)
qed


end

subsection \<open>Compaction: one least-weight record per pair\<close>

definition dd :: "nat list \<Rightarrow> nat list" where "dd xs = rev (remdups (rev xs))"

lemma dd_snoc: "dd (xs @ [x]) = (if x \<in> set xs then dd xs else dd xs @ [x])"
  by (simp add: dd_def)

lemma dd_set [simp]: "set (dd xs) = set xs" and dd_distinct: "distinct (dd xs)"
  by (simp_all add: dd_def)

definition lw :: "(nat \<times> int) list \<Rightarrow> nat \<Rightarrow> int" where "lw ps v = Min (snd ` {p \<in> set ps. fst p = v})"

lemma lw_snoc: "lw (qs @ [(v, z)]) x = (if x = v then (if v \<in> fst ` set qs then min z (lw qs v) else z) else lw qs x)"
proof -
  have e: "{p \<in> set (qs @ [(v, z)]). fst p = x} = {p \<in> set qs. fst p = x} \<union> (if x = v then {(v, z)} else {})" by auto
  show ?thesis
  proof (cases "x = v")
    case True
    show ?thesis
    proof (cases "v \<in> fst ` set qs")
      case inq: True
      have ne: "snd ` {p \<in> set qs. fst p = v} \<noteq> {}" using inq by force
      have "snd ` {p \<in> set (qs @ [(v, z)]). fst p = x} = insert z (snd ` {p \<in> set qs. fst p = v})" using True e by auto
      then show ?thesis using True inq Min_insert[OF _ ne, of z] by (simp add: lw_def)
    next
      case False
      have emp: "{p \<in> set qs. fst p = v} = {}" using False by force
      have "{p \<in> set (qs @ [(v, z)]). fst p = x} = {(v, z)}" using True emp unfolding e by auto
      then show ?thesis using True False by (simp add: lw_def)
    qed
  next
    case False then show ?thesis using e by (simp add: lw_def)
  qed
qed

fun cstep :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<times> int \<Rightarrow> arc list \<times> nat list \<times> nat list \<Rightarrow> arc list \<times> nat list \<times> nat list" where
  "cstep i cid (v, z) (acc, sp, po) = (if sp ! v = Suc i
     then (acc[po ! v := (i, cid ! v, min z (snd (snd (acc ! (po ! v)))))], sp, po)
     else (acc @ [(i, cid ! v, z)], sp[v := Suc i], po[v := length acc]))"

definition crow_inv :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> arc list \<Rightarrow> (nat \<times> int) list \<Rightarrow> arc list \<times> nat list \<times> nat list \<Rightarrow> bool" where
  "crow_inv n i cid acc0 qs st \<longleftrightarrow> (case st of (acc, sp, po) \<Rightarrow>
     acc = acc0 @ map (\<lambda>v. (i, cid ! v, lw qs v)) (dd (map fst qs)) \<and> length sp = n \<and> length po = n \<and>
     (\<forall>v<n. (sp ! v = Suc i \<longleftrightarrow> v \<in> fst ` set qs) \<and> sp ! v \<le> Suc i) \<and>
     (\<forall>k < length (dd (map fst qs)). po ! (dd (map fst qs) ! k) = length acc0 + k))"

lemma map_update_distinct:
  assumes "distinct D" "k < length D" "D ! k = v"
  shows "map (\<lambda>x. if x = v then a else g x) D = (map g D)[k := a]"
  by (rule nth_equalityI) (use assms in \<open>auto simp: nth_list_update nth_eq_iff_index_eq\<close>)

lemma crow_step:
  assumes I: "crow_inv n i cid acc0 qs st" and v: "v < n"
  shows "crow_inv n i cid acc0 (qs @ [(v, z)]) (cstep i cid (v, z) st)"
proof -
  obtain acc sp po where st: "st = (acc, sp, po)" by (cases st)
  let ?D = "dd (map fst qs)"
  let ?g = "\<lambda>x. (i, cid ! x, lw qs x)"
  let ?g' = "\<lambda>x. (i, cid ! x, lw (qs @ [(v, z)]) x)"
  have acc: "acc = acc0 @ map ?g ?D" and lsp: "length sp = n" and lpo: "length po = n"
    and sp: "\<And>x. x < n \<Longrightarrow> (sp ! x = Suc i \<longleftrightarrow> x \<in> fst ` set qs) \<and> sp ! x \<le> Suc i"
    and po: "\<And>k. k < length ?D \<Longrightarrow> po ! (?D ! k) = length acc0 + k"
    using I by (simp_all add: crow_inv_def st)
  have dv: "distinct ?D" by (rule dd_distinct)
  show ?thesis
  proof (cases "v \<in> fst ` set qs")
    case True
    have svi: "sp ! v = Suc i" using sp[OF v] True by simp
    have vD: "v \<in> set ?D" using True by force
    obtain k where k: "k < length ?D" "?D ! k = v" using vD unfolding in_set_conv_nth by blast
    have pk: "po ! v = length acc0 + k" using po[OF k(1)] k(2) by simp
    have ak: "acc ! (po ! v) = ?g v" using acc pk k by (simp add: nth_append)
    have D': "dd (map fst (qs @ [(v, z)])) = ?D" using True by (simp add: dd_snoc image_iff)
    have g': "map ?g' ?D = map (\<lambda>x. if x = v then (i, cid ! v, min z (lw qs v)) else ?g x) ?D"
      using True by (intro map_cong refl) (simp add: lw_snoc)
    have upd: "acc[po ! v := (i, cid ! v, min z (lw qs v))] = acc0 @ map ?g' ?D"
      unfolding g' map_update_distinct[OF dv k] acc pk by (simp add: list_update_append)
    have st': "cstep i cid (v, z) st = (acc0 @ map ?g' ?D, sp, po)" using svi ak upd by (simp add: st)
    show ?thesis unfolding crow_inv_def st' D' using lsp lpo sp po True by auto
  next
    case False
    have svi: "sp ! v \<noteq> Suc i" using sp[OF v] False by simp
    have D': "dd (map fst (qs @ [(v, z)])) = ?D @ [v]" using False by (simp add: dd_snoc image_iff)
    have vD: "v \<notin> set ?D" using False by force
    have g': "map ?g' ?D = map ?g ?D" by (intro map_cong refl) (use vD in \<open>auto simp: lw_snoc\<close>)
    have gv: "lw (qs @ [(v, z)]) v = z" using False by (simp add: lw_snoc)
    have la: "length acc = length acc0 + length ?D" using acc by simp
    have st': "cstep i cid (v, z) st = (acc0 @ map ?g' (?D @ [v]), sp[v := Suc i], po[v := length acc])"
      using svi acc g' gv by (simp add: st)
    have po': "po[v := length acc] ! ((?D @ [v]) ! k) = length acc0 + k" if "k < length (?D @ [v])" for k
    proof (cases "k = length ?D")
      case True then show ?thesis using la lpo v by simp
    next
      case False
      then have kk: "k < length ?D" using that by simp
      have "?D ! k \<noteq> v" using vD kk nth_mem by metis
      then show ?thesis using po[OF kk] kk by (simp add: nth_append)
    qed
    have sp': "(sp[v := Suc i] ! x = Suc i \<longleftrightarrow> x \<in> fst ` set (qs @ [(v, z)])) \<and> sp[v := Suc i] ! x \<le> Suc i" if "x < n" for x
      using sp[OF that] lsp v that by (cases "x = v") (auto simp: nth_list_update)
    show ?thesis unfolding crow_inv_def st' D' using lsp lpo sp' po' by simp
  qed
qed

lemma crow_fold:
  assumes I: "crow_inv n i cid acc0 [] st" and qs: "\<And>p. p \<in> set qs \<Longrightarrow> fst p < n"
  shows "crow_inv n i cid acc0 qs (fold (cstep i cid) qs st)"
using qs proof (induction qs rule: rev_induct)
  case Nil then show ?case using I by simp
next
  case (snoc x qs)
  obtain v z where x: "x = (v, z)" by (cases x)
  have "crow_inv n i cid acc0 qs (fold (cstep i cid) qs st)" using snoc by simp
  moreover have "v < n" using snoc.prems[of "(v, z)"] x by simp
  ultimately show ?case using crow_step x by simp
qed

definition compact_fold :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> arc list \<times> nat list \<times> nat list" where
  "compact_fold n ns cid adjw = fold (\<lambda>i st. fold (cstep i cid) (adjw ! (ns ! i)) st) [0..<length ns] ([], replicate n 0, replicate n 0)"

lemma compact_fold:
  assumes heads: "\<And>i p. i < length ns \<Longrightarrow> p \<in> set (adjw ! (ns ! i)) \<Longrightarrow> fst p < n"
  shows "fst (compact_fold n ns cid adjw) =
    concat (map (\<lambda>i. map (\<lambda>v. (i, cid ! v, lw (adjw ! (ns ! i)) v)) (dd (map fst (adjw ! (ns ! i))))) [0..<length ns])"
proof -
  let ?row = "\<lambda>i. map (\<lambda>v. (i, cid ! v, lw (adjw ! (ns ! i)) v)) (dd (map fst (adjw ! (ns ! i))))"
  let ?F = "\<lambda>i st. fold (cstep i cid) (adjw ! (ns ! i)) st"
  have "j \<le> length ns \<Longrightarrow> (case fold ?F [0..<j] ([], replicate n 0, replicate n 0) of (acc, sp, po) \<Rightarrow>
      acc = concat (map ?row [0..<j]) \<and> length sp = n \<and> length po = n \<and> (\<forall>v<n. sp ! v \<le> j))" for j
  proof (induction j)
    case 0 then show ?case by simp
  next
    case (Suc j)
    obtain acc sp po where f: "fold ?F [0..<j] ([], replicate n 0, replicate n 0) = (acc, sp, po)" by (rule prod_cases3)
    have IH: "acc = concat (map ?row [0..<j])" "length sp = n" "length po = n" "\<forall>v<n. sp ! v \<le> j"
      using Suc f by simp_all
    have sj: "\<forall>v<n. sp ! v \<noteq> Suc j \<and> sp ! v \<le> Suc j" using IH(4) by (simp add: le_Suc_eq) (metis Suc_n_not_le_n le_SucI)
    have I0: "crow_inv n j cid acc [] (acc, sp, po)" using IH sj by (simp add: crow_inv_def dd_def)
    have C: "crow_inv n j cid acc (adjw ! (ns ! j)) (?F j (acc, sp, po))"
    proof (rule crow_fold[OF I0])
      have "j < length ns" using Suc.prems by simp
      then show "\<And>p. p \<in> set (adjw ! (ns ! j)) \<Longrightarrow> fst p < n" by (rule heads)
    qed
    obtain acc' sp' po' where f': "?F j (acc, sp, po) = (acc', sp', po')" by (rule prod_cases3)
    have "fold ?F [0..<Suc j] ([], replicate n 0, replicate n 0) = (acc', sp', po')" using f f' by simp
    moreover have "acc' = concat (map ?row [0..<Suc j])" "length sp' = n" "length po' = n" "\<forall>v<n. sp' ! v \<le> Suc j"
      using C f' IH(1) by (simp_all add: crow_inv_def)
    ultimately show ?case by simp
  qed
  from this[OF order_refl] show ?thesis unfolding compact_fold_def by (simp add: case_prod_unfold)
qed

definition tcompact :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat \<times> int) list list \<Rightarrow> (arc list \<times> nat list \<times> nat list) tick" where tcompact_flat:
  "tcompact n ns cid adjw = do {
     sp \<leftarrow> step (n + 1) (replicate n 0);
     po \<leftarrow> step (n + 1) (replicate n 0);
     tfor (\<lambda>i st. do { ps \<leftarrow> step 2 (adjw ! (ns ! i)); tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st }) 0 (length ns) ([], sp, po) }"

lemma tcompact_def: "tcompact n ns cid adjw = do {
     s0 \<leftarrow> step (2 * n + 2) ([], replicate n 0, replicate n 0);
     tfold (\<lambda>i st. do { ps \<leftarrow> step 2 (adjw ! (ns ! i)); tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st }) [0..<length ns] s0 }"
  unfolding tcompact_flat tfor_eq by (rule tick_eqI) simp_all

lemma tfold_time_sum: "(\<And>x s. x \<in> set xs \<Longrightarrow> ttime (f x s) \<le> g x) \<Longrightarrow> ttime (tfold f xs s) \<le> sum_list (map g xs) + 1"
proof (induction xs arbitrary: s)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  have "ttime (f x s) \<le> g x" using Cons.prems by simp
  moreover have "ttime (tfold f xs (tval (f x s))) \<le> sum_list (map g xs) + 1" using Cons.prems by (intro Cons.IH) simp
  ultimately show ?case by simp
qed

lemma tcompact:
  "tval (tcompact n ns cid adjw) = compact_fold n ns cid adjw"
  "ttime (tcompact n ns cid adjw) \<le> 2 * n + 4 * length ns + 9 * sum_list (map (\<lambda>i. length (adjw ! (ns ! i))) [0..<length ns]) + 3"
proof -
  have inner: "\<And>i st. tval (do { ps \<leftarrow> step 2 (adjw ! (ns ! i)); tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st })
      = fold (cstep i cid) (adjw ! (ns ! i)) st"
    by (simp add: tfold_val[of _ "cstep _ cid"])
  show "tval (tcompact n ns cid adjw) = compact_fold n ns cid adjw"
    unfolding tcompact_def compact_fold_def by (simp add: tfold_val[OF inner])
  have it: "ttime (do { ps \<leftarrow> step 2 (adjw ! (ns ! i)); tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st }) \<le> 9 * length (adjw ! (ns ! i)) + 3" for i st
    using tfold_time[of "adjw ! (ns ! i)" "\<lambda>p st. step 9 (cstep i cid p st)" 9 st] by simp
  have "ttime (tfold (\<lambda>i st. do { ps \<leftarrow> step 2 (adjw ! (ns ! i)); tfold (\<lambda>p st. step 9 (cstep i cid p st)) ps st }) [0..<length ns]
      ([], replicate n 0, replicate n 0)) \<le> sum_list (map (\<lambda>i. 9 * length (adjw ! (ns ! i)) + 3) [0..<length ns]) + 1"
    by (rule tfold_time_sum) (rule it)
  also have "sum_list (map (\<lambda>i. 9 * length (adjw ! (ns ! i)) + 3) [0..<length ns])
      = 9 * sum_list (map (\<lambda>i. length (adjw ! (ns ! i))) [0..<length ns]) + 3 * length ns"
    by (simp add: sum_list_addf sum_list_const_mult sum_list_triv)
  finally show "ttime (tcompact n ns cid adjw) \<le> 2 * n + 4 * length ns + 9 * sum_list (map (\<lambda>i. length (adjw ! (ns ! i))) [0..<length ns]) + 3"
    by (simp add: tcompact_def)
qed

subsection \<open>Compact ids, the records, the rows\<close>

definition tcid :: "nat \<Rightarrow> nat list \<Rightarrow> nat list tick" where tcid_flat:
  "tcid n ns = do { c \<leftarrow> step (n + 1) (replicate n 0); tfor (\<lambda>i c. step 3 (c[ns ! i := i])) 0 (length ns) c }"

lemma tcid_def: "tcid n ns = do { c \<leftarrow> step (n + 1) (replicate n 0); tfold (\<lambda>i c. step 3 (c[ns ! i := i])) [0..<length ns] c }"
  unfolding tcid_flat tfor_eq ..

lemma tcid: "tval (tcid n ns) = fold (\<lambda>i c. c[ns ! i := i]) [0..<length ns] (replicate n 0)" "ttime (tcid n ns) \<le> n + 3 * length ns + 2"
proof -
  show "tval (tcid n ns) = fold (\<lambda>i c. c[ns ! i := i]) [0..<length ns] (replicate n 0)"
    unfolding tcid_def by (simp add: tfold_val[of _ "\<lambda>i c. c[ns ! i := i]"])
  have "ttime (tfold (\<lambda>i c. step 3 (c[ns ! i := i])) [0..<length ns] (replicate n 0)) \<le> 3 * length [0..<length ns] + 1"
    by (rule tfold_time) simp
  then show "ttime (tcid n ns) \<le> n + 3 * length ns + 2" by (simp add: tcid_def)
qed

lemma cid_nth:
  assumes d: "distinct ns" and r: "\<And>v. v \<in> set ns \<Longrightarrow> v < n" and j: "j < length ns"
  shows "fold (\<lambda>i c. c[ns ! i := i]) [0..<length ns] (replicate n 0) ! (ns ! j) = j"
proof -
  have "k \<le> length ns \<Longrightarrow> length (fold (\<lambda>i c. c[ns ! i := i]) [0..<k] (replicate n 0)) = n \<and>
      (\<forall>j<k. fold (\<lambda>i c. c[ns ! i := i]) [0..<k] (replicate n 0) ! (ns ! j) = j)" for k
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    let ?c = "fold (\<lambda>i c. c[ns ! i := i]) [0..<k] (replicate n 0)"
    have IH: "length ?c = n" "\<forall>j<k. ?c ! (ns ! j) = j" using Suc by simp_all
    have kn: "ns ! k < n" using r Suc.prems by simp
    have "?c[ns ! k := k] ! (ns ! j) = j" if "j < Suc k" for j
    proof (cases "j = k")
      case True then show ?thesis using IH(1) kn by simp
    next
      case False
      have "ns ! j \<noteq> ns ! k" using False d that Suc.prems by (simp add: nth_eq_iff_index_eq)
      then show ?thesis using IH(2) False that by simp
    qed
    then show ?case using IH(1) by simp
  qed
  then show ?thesis using j by simp
qed

context unbounded_compaction
begin

lemma weighted_records_ram:
  assumes adjw: "\<And>u. u < n \<Longrightarrow> adjw ! u = map (\<lambda>(_, v, z). (v, z)) (filter (\<lambda>x. fst x = u) A)"
    and cid: "\<And>j. j < length ns \<Longrightarrow> cid ! (ns ! j) = j"
    and rng: "\<And>v. v \<in> set ns \<Longrightarrow> v < n"
  shows "fst (compact_fold n ns cid adjw) = weighted_records A ns"
proof -
  have ends: "u < n \<and> v < n" if "(u, v, z) \<in> set A" for u v z
    using wf that unfolding valid_input_graph_def by (force simp: erased_edge)
  have hd: "fst p < n" if i: "i < length ns" and p: "p \<in> set (adjw ! (ns ! i))" for i p
  proof -
    have u: "ns ! i < n" using rng i by simp
    obtain v z where "p = (v, z)" "(ns ! i, v, z) \<in> set A" using p unfolding adjw[OF u] by auto
    then show ?thesis using ends by simp
  qed
  have row: "map (\<lambda>v. (i, cid ! v, lw (adjw ! (ns ! i)) v)) (dd (map fst (adjw ! (ns ! i))))
      = map (\<lambda>v. (i, compact_id ns v, least_weight A (ns ! i) (ns ! compact_id ns v))) (dd (heads (ns ! i)))"
    if i: "i < length ns" for i
  proof -
    let ?u = "ns ! i"
    have u: "?u < n" using rng i by simp
    have hs: "map fst (adjw ! ?u) = heads ?u"
      unfolding adjw[OF u] by (simp add: dfs_data.heads_def erase_weights_def filter_map comp_def case_prod_unfold)
    have live: "reachable (erase_weights A) source ?u" using reached nth_mem[OF i] by blast
    show ?thesis unfolding hs
    proof (rule map_cong[OF refl])
      fix v assume "v \<in> set (dd (heads ?u))"
      then have vh: "v \<in> set (heads ?u)" by simp
      have vs: "v \<in> set ns" using reached live_head[OF live vh] by blast
      obtain j where j: "j < length ns" "ns ! j = v" using vs by (auto simp: in_set_conv_nth)
      have ci: "cid ! v = compact_id ns v" using cid[OF j(1)] compact_id_nth[OF ns(1) j(1)] j(2) by simp
      have bk: "ns ! compact_id ns v = v" using compact_id_member(2)[OF ns(1) vs] .
      have "snd ` {p \<in> set (adjw ! ?u). fst p = v} = {z. (?u, v, z) \<in> set A}"
        unfolding adjw[OF u] by (force simp: image_iff)
      moreover have "set (map (snd \<circ> snd) (filter (\<lambda>(x, y, z). x = ?u \<and> y = v) A)) = {z. (?u, v, z) \<in> set A}" by force
      ultimately have "lw (adjw ! ?u) v = least_weight A ?u v" by (simp add: lw_def least_weight_def)
      then show "(i, cid ! v, lw (adjw ! ?u) v) = (i, compact_id ns v, least_weight A ?u (ns ! compact_id ns v))"
        using ci bk by simp
    qed
  qed
  have "weighted_records A ns = concat (map (\<lambda>i. map (\<lambda>v. (i, compact_id ns v, least_weight A (ns ! i) (ns ! compact_id ns v)))
      (dd (heads (ns ! i)))) [0..<length ns])"
    by (simp add: weighted_records_def records_def map_concat dd_def comp_def)
  also have "\<dots> = concat (map (\<lambda>i. map (\<lambda>v. (i, cid ! v, lw (adjw ! (ns ! i)) v)) (dd (map fst (adjw ! (ns ! i))))) [0..<length ns])"
    by (rule arg_cong[where f = concat], rule map_cong[OF refl]) (simp add: row)
  finally show ?thesis using compact_fold[of ns adjw n cid] hd by simp
qed

end

lemma bucket_rows:
  assumes k: "\<And>i. i < length keys \<Longrightarrow> keys ! i < N"
  shows "bucket ((!) keys) id N [0..<length keys] = edge_rows N keys"
proof (rule nth_equalityI)
  show "length (bucket ((!) keys) id N [0..<length keys]) = length (edge_rows N keys)"
    by (simp add: bucket_length edge_rows_def)
  fix u assume "u < length (bucket ((!) keys) id N [0..<length keys])"
  then have u: "u < N" by (simp add: bucket_length)
  have "bucket ((!) keys) id N [0..<length keys] ! u = map id (filter (\<lambda>i. keys ! i = u) [0..<length keys])"
    by (rule bucket_nth) (use k u in simp_all)
  then show "bucket ((!) keys) id N [0..<length keys] ! u = edge_rows N keys ! u"
    using u by (simp add: edge_rows_def edge_row_def)
qed

fun pref :: "nat \<Rightarrow> 'a list list \<Rightarrow> nat list" where
  "pref a [] = [a]"
| "pref a (r # rs) = a # pref (a + length r) rs"

lemma pref_eq: "pref a rows = map (\<lambda>i. a + length (concat (take i rows))) [0..<Suc (length rows)]"
proof (induction rows arbitrary: a)
  case Nil then show ?case by simp
next
  case (Cons r rs)
  have "map (\<lambda>i. a + length (concat (take i (r # rs)))) [0..<Suc (length (r # rs))]
      = a # map (\<lambda>i. a + length (concat (take (Suc i) (r # rs)))) [0..<Suc (length rs)]"
    by (simp only: length_Cons map_upt_Suc) simp
  then show ?case using Cons by simp
qed

lemma pref_offsets: "pref 0 rows = offsets rows"
  by (simp add: pref_eq offsets_def del: upt_Suc)

lemma length_concat_rows: "length (concat (edge_rows N keys)) \<le> length keys"
proof -
  have "length (concat (edge_rows N keys)) = sum_list (map (\<lambda>u. length (filter (\<lambda>i. keys ! i = u) [0..<length keys])) [0..<N])"
    by (simp add: edge_rows_def edge_row_def length_concat comp_def)
  also have "\<dots> \<le> length [0..<length keys]" by (rule bucket_count_distinct) simp
  finally show ?thesis by simp
qed

text \<open>The offsets, one row at a time.\<close>

primrec tpref :: "'a list list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list tick" where
  "tpref [] a acc = step 2 (acc @ [a])"
| "tpref (r # rs) a acc = do { p \<leftarrow> step 3 (acc @ [a], a + length r); tpref rs (snd p) (fst p) }"

lemma pref_ge: "a \<le> mag (pref a rows)"
  by (cases rows) simp_all

lemma tpref: "tpref rows a acc = step (3 * length rows + 2) (acc @ pref a rows)"
proof (induction rows arbitrary: a acc)
  case Nil show ?case by (rule tick_eqI) simp_all
next
  case (Cons r rs)
  have m: "a + length r \<le> mag (pref (a + length r) rs)" by (rule pref_ge)
  show ?case by (rule tick_eqI) (use m in \<open>auto simp: Cons.IH max_def\<close>)
qed

definition trows :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat list \<times> nat list) tick" where trows_flat:
  "trows N keys other = do {
     xs \<leftarrow> step (length keys + 1) [0..<length keys];
     rows \<leftarrow> tbucket ((!) keys) id N xs;
     ids \<leftarrow> tconcat rows [];
     st \<leftarrow> tpref rows 0 [];
     dest \<leftarrow> tfold (\<lambda>i a. step 2 (a @ [other ! i])) ids [];
     tret (st, dest, ids) }"

lemma trows_def: "trows N keys other = do {
     xs \<leftarrow> step (length keys + 1) [0..<length keys];
     rows \<leftarrow> tbucket ((!) keys) id N xs;
     ids \<leftarrow> step (length rows + 2 * length (concat rows) + 1) (concat rows);
     st \<leftarrow> step (3 * length rows + 2) (pref 0 rows);
     dest \<leftarrow> step (2 * length ids + 1) (map ((!) other) ids);
     tret (st, dest, ids) }"
  unfolding trows_flat tconcat_eq tpref tfold_snoc by simp

lemma trows:
  assumes "\<And>i. i < length keys \<Longrightarrow> keys ! i < N"
  shows "tval (trows N keys other) = (offsets (edge_rows N keys), map ((!) other) (concat (edge_rows N keys)), concat (edge_rows N keys))"
    "ttime (trows N keys other) \<le> 5 * N + 13 * length keys + 8"
proof -
  have b: "bucket ((!) keys) id N [0..<length keys] = edge_rows N keys" by (rule bucket_rows[OF assms])
  show "tval (trows N keys other) = (offsets (edge_rows N keys), map ((!) other) (concat (edge_rows N keys)), concat (edge_rows N keys))"
    by (simp add: trows_def tbucket b pref_offsets)
  have lr: "length (edge_rows N keys) = N" by (simp add: edge_rows_def)
  have lc: "length (concat (edge_rows N keys)) \<le> length keys" by (rule length_concat_rows)
  show "ttime (trows N keys other) \<le> 5 * N + 13 * length keys + 8"
    using lc tbucket(2)[of "(!) keys" id N "[0..<length keys]"] by (simp add: trows_def tbucket(1) b lr)
qed

subsection \<open>The certificate scan with arrays\<close>

text \<open>Trimming tests the bit counts from \<open>h\<close> down, one per step, without storing the difference.\<close>

function ttrim :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat tick" where
  "ttrim h z a c i = (if h \<le> i \<or> take_bit (h - i) (z + a - c) = 0 then step 8 (h - i)
     else do { _ \<leftarrow> step 3 (); ttrim h z a c (Suc i) })"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(h, z, a, c, i). h - i)") auto

declare ttrim.simps [simp del]

lemma ttrim_run:
  assumes tb: "trim_bits h (z + a - c) = (b, d)"
  shows "i \<le> h - b \<Longrightarrow> ttrim h z a c i = step (3 * (h - b - i) + 8) b"
proof (induction "h - b - i" arbitrary: i)
  case 0
  note h0 = this
  have S: "b \<le> h" "\<forall>j. j \<le> b \<longleftrightarrow> j \<le> h \<and> (2::int) ^ j dvd (z + a - c)" using trim_bits_spec[OF tb] by simp_all
  have e: "h - i = b" using h0 S(1) by linarith
  have hz: "h - b - i = 0" using h0 by linarith
  have "(2::int) ^ b dvd (z + a - c)" using S by blast
  then have "take_bit b (z + a - c) = 0" by (simp add: take_bit_eq_0_iff)
  then show ?case unfolding hz using e by (subst ttrim.simps) simp
next
  case (Suc k)
  have S: "b \<le> h" "\<forall>j. j \<le> b \<longleftrightarrow> j \<le> h \<and> (2::int) ^ j dvd (z + a - c)" using trim_bits_spec[OF tb] by simp_all
  have k: "k = h - b - Suc i" using Suc.hyps(2) by linarith
  have lt: "i < h - b" using Suc.hyps(2) by linarith
  have nh: "\<not> h \<le> i" using lt by linarith
  have nd: "take_bit (h - i) (z + a - c) \<noteq> 0"
  proof
    assume "take_bit (h - i) (z + a - c) = 0"
    then have "(2::int) ^ (h - i) dvd (z + a - c)" by (simp add: take_bit_eq_0_iff)
    then have "h - i \<le> b" using S(2) by simp
    then show False using lt by linarith
  qed
  have IH: "ttrim h z a c (Suc i) = step (3 * k + 8) b" using Suc.hyps(1)[OF k] lt k by simp
  have e: "h - b - i = Suc k" using Suc.hyps(2) by linarith
  show ?case unfolding e using nh nd IH by (subst ttrim.simps) (rule tick_eqI; simp)
qed

lemma ttrim [simp]: "ttrim h z a c 0 = step (3 * (h - fst (trim_bits h (z + a - c))) + 8) (fst (trim_bits h (z + a - c)))"
proof -
  obtain b d where tb: "trim_bits h (z + a - c) = (b, d)" by (cases "trim_bits h (z + a - c)")
  show ?thesis using ttrim_run[OF tb, of 0] by (simp add: tb)
qed

fun tscan :: "nat \<Rightarrow> arc list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> int list \<Rightarrow> (nat \<times> bool list \<times> int list) tick" where
  "tscan b [] h sn ta = step 1 (h, sn, ta)"
| "tscan b ((u, v, z) # es) h sn ta = (if h = 0 then step 1 (0, sn, ta) else do {
     sn' \<leftarrow> step 3 (sn[u := True]);
     (if sn' ! v then do {
        h' \<leftarrow> ttrim h z (ta ! u) (ta ! v) 0;
        tscan b es h' sn' ta }
      else do {
        st \<leftarrow> step 8 (sn'[v := True], ta[v := take_bit b (z + ta ! u)]);
        tscan b es h (fst st) (snd st) }) })"

lemma tscan_spec:
  assumes "\<forall>(u, v, z)\<in>set es. u < N \<and> v < N" "length sn = N" "length ta = N"
    "\<forall>x<N. sn ! x = seen x" "\<forall>x<N. ta ! x = T x"
  shows "fst (tval (tscan b es h sn ta)) = fst (residue_scan b h es seen T) \<and> length (snd (snd (tval (tscan b es h sn ta)))) = N \<and>
    (\<forall>x<N. snd (snd (tval (tscan b es h sn ta))) ! x = snd (residue_scan b h es seen T) x) \<and>
    ttime (tscan b es h sn ta) \<le> 3 * h + 11 * length es + 1"
using assms proof (induction es arbitrary: h sn ta seen T)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain u v z where e: "e = (u, v, z)" by (cases e)
  have uv: "u < N" "v < N" using Cons.prems(1) e by auto
  have es: "\<forall>(u, v, z)\<in>set es. u < N \<and> v < N" using Cons.prems(1) by simp
  show ?case
  proof (cases "h = 0")
    case True then show ?thesis using Cons.prems by (simp add: e)
  next
    case h: False
    let ?sn = "sn[u := True]" and ?seen = "seen(u := True)"
    have s1: "\<forall>x<N. ?sn ! x = ?seen x" using Cons.prems(2,4) by (simp add: nth_list_update)
    have sv: "?sn ! v = ?seen v" using s1 uv(2) by blast
    have tu: "ta ! u = T u" "ta ! v = T v" using Cons.prems(5) uv by simp_all
    have l1: "length ?sn = N" using Cons.prems(2) by simp
    show ?thesis
    proof (cases "?seen v")
      case True
      let ?h = "fst (trim_bits h (z + T u - T v))"
      have hle: "?h \<le> h" using trim_bits_spec[OF prod.collapse[symmetric]] by blast
      have IH: "fst (tval (tscan b es ?h ?sn ta)) = fst (residue_scan b ?h es ?seen T) \<and> length (snd (snd (tval (tscan b es ?h ?sn ta)))) = N \<and>
          (\<forall>x<N. snd (snd (tval (tscan b es ?h ?sn ta))) ! x = snd (residue_scan b ?h es ?seen T) x) \<and>
          ttime (tscan b es ?h ?sn ta) \<le> 3 * ?h + 11 * length es + 1"
        by (rule Cons.IH[OF es l1 Cons.prems(3) s1 Cons.prems(5)])
      have r: "residue_scan b h ((u, v, z) # es) seen T = residue_scan b ?h es ?seen T" using h True by (simp add: Let_def)
      have sv': "?sn ! v" using sv True by simp
      have hh: "fst (trim_bits h (z + ta ! u - ta ! v)) = ?h" using tu by simp
      have tv: "tval (tscan b ((u, v, z) # es) h sn ta) = tval (tscan b es ?h ?sn ta)" using h sv' hh by simp
      have tt: "ttime (tscan b ((u, v, z) # es) h sn ta) = 3 + (3 * (h - ?h) + 8) + ttime (tscan b es ?h ?sn ta)"
        using h sv' hh by simp
      have i4: "ttime (tscan b es ?h ?sn ta) \<le> 3 * ?h + 11 * length es + 1" using IH by (elim conjE) assumption
      have c4: "ttime (tscan b ((u, v, z) # es) h sn ta) \<le> 3 * h + 11 * length ((u, v, z) # es) + 1"
        using tt i4 hle by simp
      show ?thesis unfolding e r tv using IH c4 by blast
    next
      case False
      let ?T = "T(v := take_bit b (z + T u))"
      let ?sn2 = "?sn[v := True]" and ?ta2 = "ta[v := take_bit b (z + ta ! u)]"
      have s2: "\<forall>x<N. ?sn2 ! x = (?seen(v := True)) x" using s1 l1 by (simp add: nth_list_update)
      have t2: "\<forall>x<N. ?ta2 ! x = ?T x" using Cons.prems(3,5) tu by (simp add: nth_list_update)
      have l2: "length ?sn2 = N" "length ?ta2 = N" using Cons.prems(2,3) by simp_all
      have IH: "fst (tval (tscan b es h ?sn2 ?ta2)) = fst (residue_scan b h es (?seen(v := True)) ?T) \<and> length (snd (snd (tval (tscan b es h ?sn2 ?ta2)))) = N \<and>
          (\<forall>x<N. snd (snd (tval (tscan b es h ?sn2 ?ta2))) ! x = snd (residue_scan b h es (?seen(v := True)) ?T) x) \<and>
          ttime (tscan b es h ?sn2 ?ta2) \<le> 3 * h + 11 * length es + 1"
        by (rule Cons.IH[OF es l2 s2 t2])
      have r: "residue_scan b h ((u, v, z) # es) seen T = residue_scan b h es (?seen(v := True)) ?T" using h False by (simp add: Let_def)
      have sv': "\<not> ?sn ! v" using sv False by simp
      have tv: "tval (tscan b ((u, v, z) # es) h sn ta) = tval (tscan b es h ?sn2 ?ta2)" using h sv' by simp
      have tt: "ttime (tscan b ((u, v, z) # es) h sn ta) = 3 + 8 + ttime (tscan b es h ?sn2 ?ta2)" using h sv' by simp
      have i4: "ttime (tscan b es h ?sn2 ?ta2) \<le> 3 * h + 11 * length es + 1" using IH by (elim conjE) assumption
      have c4: "ttime (tscan b ((u, v, z) # es) h sn ta) \<le> 3 * h + 11 * length ((u, v, z) # es) + 1" using tt i4 by simp
      show ?thesis unfolding e r tv using IH c4 by blast
    qed
  qed
qed

subsection \<open>Undoing the renaming, and the bit table\<close>

definition rrestore :: "nat \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> shortest_path_result \<Rightarrow> shortest_path_result" where
  "rrestore n mk cid r = (case r of Distances ds \<Rightarrow> Distances (map (\<lambda>v. if mk ! v then ds ! (cid ! v) else None) [0..<n]) | x \<Rightarrow> x)"

lemma rrestore:
  assumes cg: "compact_graph n A0 s0 ns C0" and d: "distinct ns" and mk: "\<And>v. v < n \<Longrightarrow> mk ! v \<longleftrightarrow> v \<in> set ns" and cid: "\<And>j. j < length ns \<Longrightarrow> cid ! (ns ! j) = j"
  shows "rrestore n mk cid r = compact_graph.restore n ns r"
proof (cases r)
  case (Distances ds)
  have "(if mk ! v then ds ! (cid ! v) else None) = Option.bind (map_of (zip ns [0..<length ns]) v) ((!) ds)" if v: "v < n" for v
  proof (cases "v \<in> set ns")
    case True
    obtain j where j: "j < length ns" "ns ! j = v" using True by (auto simp: in_set_conv_nth)
    have mo: "map_of (zip ns [0..<length ns]) v = Some j" using map_of_zip_nth[of ns "[0..<length ns]" j] d j by simp
    show ?thesis unfolding mo using mk[OF v] True cid[OF j(1)] j(2) by simp
  next
    case False
    have mo: "map_of (zip ns [0..<length ns]) v = None" using False by (simp add: map_of_zip_is_None)
    show ?thesis unfolding mo using mk[OF v] False by simp
  qed
  then show ?thesis using Distances by (simp add: rrestore_def compact_graph.restore_def[OF cg])
qed (simp_all add: rrestore_def compact_graph.restore_def[OF cg])

primrec btab_dp :: "nat \<Rightarrow> nat list" where
  "btab_dp 0 = []"
| "btab_dp (Suc y) = (let a = btab_dp y in a @ [if y = 0 then 0 else Suc (a ! (y div 2))])"

lemma btab_dp: "length (btab_dp y) = y \<and> (\<forall>x<y. btab_dp y ! x = bits x)"
proof (induction y)
  case 0 then show ?case by simp
next
  case (Suc y)
  have b: "bits y = (if y = 0 then 0 else Suc (bits (y div 2)))" by (rule bits.simps)
  have h: "y \<noteq> 0 \<Longrightarrow> btab_dp y ! (y div 2) = bits (y div 2)" using Suc by simp
  have l: "length (btab_dp (Suc y)) = Suc y" using Suc by (simp add: Let_def)
  have last: "btab_dp (Suc y) ! y = bits y" using Suc h b by (simp add: Let_def nth_append)
  have prev: "\<forall>x<y. btab_dp (Suc y) ! x = bits x" using Suc by (simp add: Let_def nth_append)
  have "\<forall>x<Suc y. btab_dp (Suc y) ! x = bits x" using last prev less_Suc_eq by auto
  then show ?case using l by simp
qed

end
