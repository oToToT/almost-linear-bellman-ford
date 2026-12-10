section \<open>Magnitudes: the trial and the label restrictions of a call\<close>
theory Exec_Mag
  imports Exec_RAM Merge_Mag Shape_Mag
begin

text \<open>Gauss--Seidel labels stay in \<open>[-2n, 0]\<close>: a label only drops, and never below the floor
  \<open>-2n\<close>. The index array holds positions in the region, the edge list positions and edge
  numbers.\<close>

lemma mag_gres_simps [simp]: "mag potential_ops.GMore = 0" "mag potential_ops.GNeg = 0"
  "mag (potential_ops.GDone ys) = mag ys"
  unfolding mag_gres_def potential_ops.gres.case by (rule refl)+

lemma gsm_range:
  "\<forall>x\<in>set lab. fl \<le> x \<and> x \<le> 0 \<Longrightarrow> gsm to eid cst mb ix fl ps (lab, ch) = Some (lab', ch') \<Longrightarrow>
    \<forall>x\<in>set lab'. fl \<le> x \<and> x \<le> 0"
proof (induction ps arbitrary: lab ch)
  case Nil then show ?case by simp
next
  case (Cons p ps)
  obtain i e where p: "p = (i, e)" by (cases p)
  let ?v = "to ! e" and ?nx = "lab ! i + cst ! (eid ! e)"
  let ?t = "ix ! ?v"
  show ?case
  proof (cases "mb ! ?v")
    case False
    then have "gsm to eid cst mb ix fl ps (lab, ch) = Some (lab', ch')" using Cons.prems(2) p by simp
    then show ?thesis by (rule Cons.IH[OF Cons.prems(1)])
  next
    case mb: True
    show ?thesis
    proof (cases "?nx < lab ! ?t")
      case lt: True
      have nf: "\<not> ?nx < fl" using Cons.prems(2) p mb lt by (auto simp: Let_def split: if_splits)
      have g: "gsm to eid cst mb ix fl ps (lab[?t := ?nx], True) = Some (lab', ch')"
        using Cons.prems(2) p mb lt nf by (simp add: Let_def)
      have r: "\<forall>x\<in>set (lab[?t := ?nx]). fl \<le> x \<and> x \<le> 0"
      proof (cases "?t < length lab")
        case True
        have "lab ! ?t \<le> 0" using Cons.prems(1) nth_mem[OF True] by blast
        then show ?thesis using Cons.prems(1) nf lt by (auto dest: set_update_subset_insert[THEN subsetD])
      qed (use Cons.prems(1) in simp)
      show ?thesis by (rule Cons.IH[OF r g])
    next
      case ge: False
      then have "gsm to eid cst mb ix fl ps (lab, ch) = Some (lab', ch')" using Cons.prems(2) p mb by (simp add: Let_def)
      then show ?thesis by (rule Cons.IH[OF Cons.prems(1)])
    qed
  qed
qed

lemma range_mag: "\<forall>x\<in>set lab. fl \<le> x \<and> x \<le> (0::int) \<Longrightarrow> mag lab \<le> nat \<bar>fl\<bar>"
  unfolding mag_list_le by (auto simp: abs_if)

lemma tgs_pass_mag:
  "\<forall>x\<in>set lab. fl \<le> x \<and> x \<le> 0 \<Longrightarrow> nat \<bar>fl\<bar> \<le> B \<Longrightarrow> tmag (tgs_pass to eid cst mb ix fl ps lab ch) \<le> B"
proof (induction ps arbitrary: lab ch)
  case Nil
  have "mag lab \<le> B" using range_mag[OF Nil.prems(1)] Nil.prems(2) by linarith
  then show ?case by simp
next
  case (Cons p ps)
  obtain i e where p: "p = (i, e)" by (cases p)
  let ?nx = "lab ! i + cst ! (eid ! e)" and ?t = "ix ! (to ! e)"
  show ?case
  proof (cases "mb ! (to ! e)")
    case False
    then show ?thesis using Cons.IH[OF Cons.prems, of ch] p by simp
  next
    case mb: True
    show ?thesis
    proof (cases "?nx < lab ! ?t")
      case lt: True
      show ?thesis
      proof (cases "?nx < fl")
        case True then show ?thesis using p mb lt by simp
      next
        case nf: False
        have R: "\<forall>x\<in>set (lab[?t := ?nx]). fl \<le> x \<and> x \<le> 0"
        proof (cases "?t < length lab")
          case True
          have "lab ! ?t \<le> 0" using Cons.prems(1) nth_mem[OF True] by blast
          then show ?thesis using Cons.prems(1) nf lt by (auto dest: set_update_subset_insert[THEN subsetD])
        qed (use Cons.prems(1) in simp)
        have m: "mag (lab[?t := ?nx]) \<le> B" using range_mag[OF R] Cons.prems(2) by linarith
        show ?thesis using p mb lt nf m Cons.IH[OF R Cons.prems(2), of True] by simp
      qed
    next
      case ge: False
      then show ?thesis using p mb Cons.IH[OF Cons.prems, of ch] by simp
    qed
  qed
qed

lemma rgs_mag:
  "\<forall>x\<in>set lab. fl \<le> x \<and> x \<le> 0 \<Longrightarrow> nat \<bar>fl\<bar> \<le> B \<Longrightarrow>
    tmag (rgs to eid cst mb ix fl es k lab) \<le> B \<and> mag (tval (rgs to eid cst mb ix fl es k lab)) \<le> B"
proof (induction k arbitrary: lab)
  case 0 then show ?case by simp
next
  case (Suc k)
  have P: "tmag (tgs_pass to eid cst mb ix fl es lab False) \<le> B" by (rule tgs_pass_mag[OF Suc.prems])
  show ?case
  proof (cases "gsm to eid cst mb ix fl es (lab, False)")
    case None then show ?thesis using P by simp
  next
    case (Some r)
    obtain lab' ch where r: "r = (lab', ch)" by (cases r)
    have R: "\<forall>x\<in>set lab'. fl \<le> x \<and> x \<le> 0" using gsm_range[OF Suc.prems(1)] Some r by blast
    have m: "mag lab' \<le> B" using range_mag[OF R] Suc.prems(2) by linarith
    show ?thesis
    proof (cases ch)
      case True
      then show ?thesis using Some r m P Suc.IH[OF R Suc.prems(2)] by simp
    next
      case False
      then show ?thesis using Some r m P by simp
    qed
  qed
qed

lemma fold_index_mag:
  "\<forall>i\<in>set xs. i \<le> M \<Longrightarrow> mag a \<le> M \<Longrightarrow> mag (fold (\<lambda>i a. a[f i := i]) xs (a :: nat list)) \<le> M"
  by (induction xs arbitrary: a) simp_all

lemma region_mag: "mag (potential_ops.region vs ix) \<le> max (mag ix) (length vs)"
  unfolding potential_ops.region_def by (rule fold_index_mag) auto

lemma fold_set_mag: "mag a \<le> B \<Longrightarrow> mag x \<le> B \<Longrightarrow> mag (fold (\<lambda>v a. a[v := x]) l a) \<le> B"
  by (induction l arbitrary: a) simp_all

lemma gs_edges_mag:
  assumes st: "length st = Suc N" "sorted st" "st ! N = length to" and vs: "set vs \<subseteq> {..<N}"
  shows "mag (potential_ops.gs_edges st vs) \<le> max (length vs) (length to)"
  unfolding mag_list_le
proof
  fix p assume m: "p \<in> set (potential_ops.gs_edges st vs)"
  obtain i e where p: "p = (i, e)" by (cases p)
  have i: "i < length vs" "e \<in> set (out_edges st (vs ! i))" using m p by (auto simp: potential_ops.gs_edges_def)
  have x: "vs ! i < N" using vs nth_mem[OF i(1)] by blast
  have "e < st ! Suc (vs ! i)" using i(2) by (simp add: out_edges_def)
  also have "st ! Suc (vs ! i) \<le> st ! N" using st(1,2) x by (intro sorted_nth_mono) simp_all
  finally have e: "e < length to" using st(3) by simp
  have a: "i \<le> max (length vs) (length to)" using i(1) max.cobounded1[of "length vs" "length to"] by linarith
  have b: "e \<le> max (length vs) (length to)" using e max.cobounded2[of "length to" "length vs"] by linarith
  have mp: "mag p = max i e" using p by simp
  show "mag p \<le> max (length vs) (length to)" unfolding mp using a b by (rule max.boundedI)
qed

lemma len_le_N: "distinct vs \<Longrightarrow> set vs \<subseteq> {..<N} \<Longrightarrow> length vs \<le> N"
  using distinct_card[of vs] card_mono[of "{..<N}" "set vs"] by simp

theorem rtrial_mag:
  fixes eid :: "nat list" and cst :: "int list"
  assumes st: "length st = Suc N" "sorted st" "st ! N = length to"
    and vs: "distinct vs" "set vs \<subseteq> {..<N}" and B: "2 * N \<le> B" "length to \<le> B"
  defines "x \<equiv> rtrial st to eid cst vs (replicate N False) (replicate N 0)"
  shows "tmag x \<le> B" "mag (tval x) \<le> B"
proof -
  let ?n = "length vs" and ?es = "potential_ops.gs_edges st vs"
  let ?mb1 = "fold (\<lambda>v a. a[v := True]) vs (replicate N False)"
  let ?ix1 = "potential_ops.region vs (replicate N (0::nat))"
  let ?k = "if ?n \<le> 16 then ?n else 2"
  have nN: "?n \<le> N" by (rule len_le_N[OF vs])
  have z: "mag (replicate N (0::nat)) \<le> B" by (rule mag_replicate_le) simp
  have ixm: "mag ?ix1 \<le> B" using region_mag[of vs "replicate N 0"] z nN B by simp
  have esm: "mag ?es \<le> B" using gs_edges_mag[OF st vs(2)] nN B by simp
  have l0: "\<forall>x\<in>set (replicate ?n (0::int)). - 2 * int ?n \<le> x \<and> x \<le> 0" by simp
  have fl: "nat \<bar>- 2 * int ?n\<bar> \<le> B" using nN B by simp
  note G = rgs_mag[OF l0 fl, of to eid cst ?mb1 ?ix1 ?es ?k]
  have ix2: "mag (fold (\<lambda>v a. a[v := 0]) vs ?ix1) \<le> B" by (rule fold_set_mag[OF ixm]) simp
  have nB: "?n \<le> B" using nN B by simp
  have km: "mag ?k \<le> B" by (cases "?n \<le> 16") (use nB in simp_all)
  have v: "tval x = (tval (rgs to eid cst ?mb1 ?ix1 (- 2 * int ?n) ?es ?k (replicate ?n 0)),
      fold (\<lambda>v a. a[v := False]) vs ?mb1, fold (\<lambda>v a. a[v := 0]) vs ?ix1)"
    unfolding x_def rtrial_def by (simp del: rgs.simps split del: if_split cong: if_cong)
  show xm: "mag (tval x) \<le> B" unfolding v using G ix2 by simp
  have vx: "mag (tval (rgs to eid cst ?mb1 ?ix1 (- 2 * int ?n) ?es ?k (replicate ?n 0)),
      fold (\<lambda>v a. a[v := False]) vs ?mb1, fold (\<lambda>v a. a[v := 0]) vs ?ix1) \<le> B" using xm unfolding v .
  have rg: "tmag (rgs to eid cst ?mb1 ?ix1 (- 2 * int ?n) ?es ?k (replicate ?n 0)) \<le> B" using G by blast
  have flm: "mag (- 2 * int ?n) \<le> B" using fl by simp
  have o: "mag () \<le> B" "mag ?n \<le> B" "mag ?mb1 \<le> B" "mag (fold (\<lambda>v a. a[v := False]) vs ?mb1) \<le> B"
    "mag (replicate ?n (0::int)) \<le> B" using nB by simp_all
  show "tmag x \<le> B" unfolding x_def rtrial_def
    apply (intro tbind_magI step_magI tret_magI)
    apply (unfold tick_simps)
    by (fact o z ixm esm flm km rg ix2 vx)+
qed

subsection \<open>Restrictions\<close>

text \<open>The squeeze array is never cleared, but it only receives squeezed labels of sorted
  label lists of at most \<open>N\<close> vertices, so its entries stay in \<open>[-2N, 0]\<close>.\<close>

lemma zip_fst_mem: "p \<in> set (zip xs ys) \<Longrightarrow> fst p \<in> set xs"
  by (cases p) (auto dest: set_zip_leftD)

lemma zip_snd_mem: "p \<in> set (zip xs ys) \<Longrightarrow> snd p \<in> set ys"
  by (cases p) (auto dest: set_zip_rightD)

lemma fold_pushf_mag:
  "mag a \<le> B \<Longrightarrow> \<forall>x\<in>set xs. mag x \<le> B \<Longrightarrow> mag (fold (\<lambda>x a. a[f x := x # a ! f x]) xs (a :: 'a::mag list list)) \<le> B"
proof (induction xs arbitrary: a)
  case (Cons x xs)
  have m: "mag (a[f x := x # a ! f x]) \<le> B" using le_trans[OF push_mag[of a "f x" x]] Cons.prems by simp
  show ?case using Cons.IH[OF m] Cons.prems(2) by simp
qed simp

lemma groups_mag: "length tg \<le> B \<Longrightarrow> mag (groups ns tg) \<le> B"
  unfolding groups_def by (rule fold_pushf_mag) auto

lemma squeeze_mag:
  assumes s: "sorted xs"
  shows "mag (squeeze xs) \<le> 2 * length xs"
  unfolding mag_list_le
proof
  fix y assume y: "y \<in> set (squeeze xs)"
  obtain i where i: "i < length xs" "y = squeeze xs ! i" using y by (auto simp: in_set_conv_nth)
  have r: "- 2 * int (length xs - 1 - i) \<le> y \<and> y \<le> 0" using squeeze_range[OF s i(1)] i(2) by simp
  have a: "int (length xs - 1 - i) \<le> int (length xs)" by simp
  have e: "int (2 * length xs) = 2 * int (length xs)" by simp
  show "mag y \<le> 2 * length xs" unfolding mag_int_le using r a e by linarith
qed

lemma fold_write_mag:
  "mag a \<le> B \<Longrightarrow> \<forall>z\<in>set zs. mag (snd z) \<le> B \<Longrightarrow> mag (fold (\<lambda>(p, q) a. a[fst p := q]) zs (a :: int list)) \<le> B"
proof (induction zs arbitrary: a)
  case (Cons z zs)
  obtain p q where z: "z = (p, q)" by (cases z)
  have m: "mag (a[fst p := q]) \<le> B" using Cons.prems z by simp
  show ?case using Cons.IH[OF m] Cons.prems(2) z by simp
qed simp

lemma sq_one_mag:
  assumes "sorted (map snd TW)" "2 * length TW \<le> B" "mag sq \<le> B"
  shows "mag (snd (sq_one sq TW W)) \<le> B"
proof -
  have q: "mag (squeeze (map snd TW)) \<le> B" using squeeze_mag[OF assms(1)] assms(2) by simp
  have h: "mag (snd z) \<le> B" if "z \<in> set (zip TW (squeeze (map snd TW)))" for z
    using le_trans[OF mag_list_elem[OF zip_snd_mem[OF that]] q] .
  have "\<forall>z\<in>set (zip TW (squeeze (map snd TW))). mag (snd z) \<le> B" using h by blast
  then show ?thesis unfolding sq_one_def Let_def snd_conv by (rule fold_write_mag[OF assms(3)])
qed

lemma sq_all_mag:
  "\<forall>x\<in>set xs. sorted (map snd (fst x)) \<and> 2 * length (fst x) \<le> B \<Longrightarrow> mag sq \<le> B \<Longrightarrow> mag (snd (sq_all sq xs)) \<le> B"
proof (induction xs arbitrary: sq)
  case (Cons x xs)
  have m: "mag (snd (sq_one sq (fst x) (snd x))) \<le> B" using Cons.prems by (intro sq_one_mag) simp_all
  have "mag (snd (sq_all (snd (sq_one sq (fst x) (snd x))) xs)) \<le> B" using Cons.IH[OF _ m] Cons.prems(1) by simp
  then show ?case by (simp add: Let_def)
qed simp

lemma srt_set:
  assumes "src_ok N z"
  shows "set (srt z) = set (zip (fst z) (snd z))" "length (srt z) = length (fst z)"
proof -
  have r': "\<forall>x\<in>set (zip (fst z) (snd z)). - int (2 * length (fst z)) \<le> snd x \<and> snd x \<le> 0"
    using assms by (auto simp: src_ok_def dest: set_zip_rightD)
  have m: "mset (srt z) = mset (zip (fst z) (snd z))" using bsort_spec(1)[OF r'] by (simp add: srt_def)
  show "set (srt z) = set (zip (fst z) (snd z))" using arg_cong[OF m, of set_mset] by simp
  have "length (srt z) = length (zip (fst z) (snd z))" using arg_cong[OF m, of size] by simp
  then show "length (srt z) = length (fst z)" using assms by (simp add: src_ok_def)
qed

lemma src_len: "src_ok N z \<Longrightarrow> length (fst z) \<le> N"
  unfolding src_ok_def by (intro len_le_N) simp_all

lemma srt_mag:
  assumes z: "src_ok N z"
  shows "mag (srt z) \<le> 2 * N"
  unfolding mag_list_le srt_set(1)[OF z]
proof
  fix p assume p: "p \<in> set (zip (fst z) (snd z))"
  have a: "fst p < N" using zip_fst_mem[OF p] z by (auto simp: src_ok_def)
  have b: "- 2 * int (length (fst z)) \<le> snd p \<and> snd p \<le> 0" using zip_snd_mem[OF p] z by (simp add: src_ok_def)
  have l: "length (fst z) \<le> N" by (rule src_len[OF z])
  have c: "mag (snd p) \<le> 2 * N" unfolding mag_int_le using b l by simp
  have mp: "mag p = max (mag (fst p)) (mag (snd p))" by (cases p) simp
  show "mag p \<le> 2 * N" unfolding mp using a c by simp
qed

lemma restrict_mag:
  assumes z: "src_ok N z" and W: "distinct W" "set W \<subseteq> set (fst z)"
  shows "mag (restrict_to z W) \<le> 2 * N"
proof -
  have WN: "set W \<subseteq> {..<N}" using W(2) z by (auto simp: src_ok_def)
  have l: "length W \<le> N" by (rule len_le_N[OF W(1) WN])
  have a: "mag W \<le> 2 * N" using WN unfolding mag_nat_list_le by auto
  let ?zs = "map (\<lambda>v. snd z ! index (fst z) v) W"
  have b: "mag (squeeze_labels ?zs) \<le> 2 * N" unfolding mag_list_le
  proof
    fix y assume "y \<in> set (squeeze_labels ?zs)"
    then obtain i where i: "i < length ?zs" "y = squeeze_labels ?zs ! i" by (auto simp: in_set_conv_nth)
    have "- 2 * int (length ?zs) \<le> y \<and> y \<le> 0" using squeeze_labels_range[OF i(1)] i(2) by simp
    then show "mag y \<le> 2 * N" unfolding mag_int_le using l by simp
  qed
  show ?thesis unfolding restrict_to_def using a b by simp
qed

text \<open>The loops of the restrictions keep every array they write within the bound of what they
  write into it.\<close>

lemma push_mag_le: "mag a \<le> B \<Longrightarrow> mag x \<le> B \<Longrightarrow> mag ((a :: 'a::mag list list)[v := x # a ! v]) \<le> B"
  by (rule order_trans[OF push_mag]) simp

lemma fold_inv_mag:
  "mag s \<le> B \<Longrightarrow> (\<And>x a. x \<in> set xs \<Longrightarrow> mag a \<le> B \<Longrightarrow> mag (f x a) \<le> B) \<Longrightarrow> mag (fold f xs s) \<le> B"
proof (induction xs arbitrary: s)
  case (Cons y ys)
  have m: "mag (f y s) \<le> B" using Cons.prems by simp
  have "mag (fold f ys (f y s)) \<le> B" by (rule Cons.IH[OF m]) (rule Cons.prems(2); simp)
  then show ?case by simp
qed simp

lemma tfoldl_mag:
  assumes "mag s \<le> B" "\<And>x a. x \<in> set xs \<Longrightarrow> mag a \<le> B \<Longrightarrow> mag (f x a) \<le> B"
  shows "tmag (tfoldl c f xs s) \<le> B \<and> mag (tval (tfoldl c f xs s)) \<le> B"
proof -
  have f: "mag (fold f xs s) \<le> B" by (rule fold_inv_mag[OF assms])
  have m: "fmid f xs s \<le> B"
  proof (rule fmid_inv[where P = "\<lambda>a. mag a \<le> B"])
    show "mag s \<le> B" by (rule assms(1))
    show "\<And>x a. x \<in> set xs \<Longrightarrow> mag a \<le> B \<Longrightarrow> mag (f x a) \<le> B" by (rule assms(2))
    show "\<And>a. mag a \<le> B \<Longrightarrow> mag a \<le> B" .
  qed
  show ?thesis using f m by (simp add: tfoldl_parts)
qed

lemma tdist_reg_mag:
  "mag js \<le> B \<Longrightarrow> mag mb \<le> B \<Longrightarrow> tmag (tdist_reg tg js mb) \<le> B \<and> mag (tval (tdist_reg tg js mb)) \<le> B"
proof (induction js arbitrary: mb)
  case (Cons j js)
  have j: "mag j \<le> B" "mag js \<le> B" using Cons.prems(1) by simp_all
  have F': "tmag (tfoldl 2 (\<lambda>v mb. mb[v := j # mb ! v]) (snd (tg ! j)) mb) \<le> B \<and>
      mag (tval (tfoldl 2 (\<lambda>v mb. mb[v := j # mb ! v]) (snd (tg ! j)) mb)) \<le> B"
    by (rule tfoldl_mag[OF Cons.prems(2)]) (rule push_mag_le[OF _ j(1)])
  have R: "tmag (tdist_reg tg js (tval (tfoldl 2 (\<lambda>v mb. mb[v := j # mb ! v]) (snd (tg ! j)) mb))) \<le> B \<and>
      mag (tval (tdist_reg tg js (tval (tfoldl 2 (\<lambda>v mb. mb[v := j # mb ! v]) (snd (tg ! j)) mb)))) \<le> B"
    using Cons.IH[OF j(2)] F' by blast
  show ?case using F' R by simp
qed simp

lemma tdist_unreg_mag:
  "mag mb \<le> B \<Longrightarrow> tmag (tdist_unreg tg js mb) \<le> B \<and> mag (tval (tdist_unreg tg js mb)) \<le> B"
proof (induction js arbitrary: mb)
  case (Cons j js)
  have F: "tmag (tfoldl 1 (\<lambda>v mb. mb[v := []]) (snd (tg ! j)) mb) \<le> B \<and>
      mag (tval (tfoldl 1 (\<lambda>v mb. mb[v := []]) (snd (tg ! j)) mb)) \<le> B"
    by (rule tfoldl_mag[OF Cons.prems]) simp
  have R: "tmag (tdist_unreg tg js (tval (tfoldl 1 (\<lambda>v mb. mb[v := []]) (snd (tg ! j)) mb))) \<le> B \<and>
      mag (tval (tdist_unreg tg js (tval (tfoldl 1 (\<lambda>v mb. mb[v := []]) (snd (tg ! j)) mb)))) \<le> B"
    using Cons.IH F by blast
  show ?case using F R by simp
qed simp

lemma tdist_push_mag:
  "mag ps \<le> B \<Longrightarrow> mag bk \<le> B \<Longrightarrow> tmag (tdist_push mb ps bk) \<le> B \<and> mag (tval (tdist_push mb ps bk)) \<le> B"
proof (induction ps arbitrary: bk)
  case (Cons p ps)
  have p: "mag p \<le> B" "mag ps \<le> B" using Cons.prems(1) by simp_all
  have F: "tmag (tfoldl 2 (\<lambda>j bk. bk[j := p # bk ! j]) (mb ! fst p) bk) \<le> B \<and>
      mag (tval (tfoldl 2 (\<lambda>j bk. bk[j := p # bk ! j]) (mb ! fst p) bk)) \<le> B"
    by (rule tfoldl_mag[OF Cons.prems(2)]) (rule push_mag_le[OF _ p(1)])
  have R: "tmag (tdist_push mb ps (tval (tfoldl 2 (\<lambda>j bk. bk[j := p # bk ! j]) (mb ! fst p) bk))) \<le> B \<and>
      mag (tval (tdist_push mb ps (tval (tfoldl 2 (\<lambda>j bk. bk[j := p # bk ! j]) (mb ! fst p) bk)))) \<le> B"
    using Cons.IH[OF p(2)] F by blast
  show ?case using F R by simp
qed simp

lemma tdist_mag:
  assumes G: "\<forall>s<n. mag (gr ! s) \<le> B \<and> mag (Ts ! s) \<le> B"
  shows "mag bk \<le> B \<Longrightarrow> mag mb \<le> B \<Longrightarrow>
    tmag (tdist Ts tg gr s n bk mb) \<le> B \<and> mag (tval (tdist Ts tg gr s n bk mb)) \<le> B"
proof (induction "n - s" arbitrary: s bk mb)
  case 0 then show ?case by (simp add: tdist.simps)
next
  case (Suc d)
  then have s: "s < n" and d: "n - Suc s = d" by simp_all
  have g: "mag (gr ! s) \<le> B" "mag (Ts ! s) \<le> B" using G s by simp_all
  note R1 = tdist_reg_mag[OF g(1) Suc.prems(2), of tg]
  let ?m1 = "tval (tdist_reg tg (gr ! s) mb)"
  have m1: "mag ?m1 \<le> B" using R1 by blast
  note R2 = tdist_push_mag[OF g(2) Suc.prems(1), of ?m1]
  note R3 = tdist_unreg_mag[OF m1, of tg "gr ! s"]
  let ?b1 = "tval (tdist_push ?m1 (Ts ! s) bk)" and ?m2 = "tval (tdist_unreg tg (gr ! s) ?m1)"
  have b1: "mag ?b1 \<le> B" and m2: "mag ?m2 \<le> B" using R2 R3 by blast+
  have IH: "tmag (tdist Ts tg gr (Suc s) n ?b1 ?m2) \<le> B \<and> mag (tval (tdist Ts tg gr (Suc s) n ?b1 ?m2)) \<le> B"
    by (rule Suc.hyps(1)[OF d[symmetric] b1 m2])
  show ?case unfolding tdist.simps[of Ts tg gr s n bk mb] using s R1 R2 R3 IH by simp
qed

lemma tsq_all_mag:
  "\<forall>b\<in>set bks. sorted (map snd (rev b)) \<and> 2 * length b \<le> B \<and> mag b \<le> B \<Longrightarrow> mag sq \<le> B \<Longrightarrow>
    mag (fst (tval (tsq_all sq bks tg))) \<le> B \<Longrightarrow>
    tmag (tsq_all sq bks tg) \<le> B \<and> mag (tval (tsq_all sq bks tg)) \<le> B"
proof (induction bks arbitrary: sq tg)
  case Nil then show ?case by simp
next
  case (Cons b bs)
  show ?case
  proof (cases tg)
    case Nil then show ?thesis using Cons.prems(2) by simp
  next
    case tg: (Cons t ts)
    have b: "sorted (map snd (rev b))" "2 * length b \<le> B" "mag b \<le> B" using Cons.prems(1) by simp_all
    let ?s = "squeeze (map snd (rev b))"
    let ?f = "\<lambda>(p, q) (a :: int list). a[fst (p :: nat \<times> int) := q]"
    have sm: "mag ?s \<le> B" using squeeze_mag[OF b(1)] b(2) by simp
    have rb: "mag (rev b) \<le> B" using b(3) by simp
    have W: "tmag (tfoldl 1 ?f (zip (rev b) ?s) sq) \<le> B \<and> mag (tval (tfoldl 1 ?f (zip (rev b) ?s) sq)) \<le> B"
    proof (rule tfoldl_mag[OF Cons.prems(2)])
      fix z and a :: "int list" assume z: "z \<in> set (zip (rev b) ?s)" and a: "mag a \<le> B"
      have "mag (snd z) \<le> B" using le_trans[OF mag_list_elem[OF zip_snd_mem[OF z]] sm] .
      then show "mag (?f z a) \<le> B" using a by (cases z) simp
    qed
    let ?sq1 = "tval (tfoldl 1 ?f (zip (rev b) ?s) sq)"
    let ?r = "tval (tsq_all ?sq1 bs ts)"
    let ?v = "((snd t, map ((!) ?sq1) (snd t)) # fst ?r, snd ?r)"
    have tv: "tval (tsq_all sq (b # bs) (t # ts)) = ?v"
      by (simp only: tsq_all.simps trev_eq tsq_squeeze_eq tsq_write_fold tlook_eq tick_simps append_Nil2)
    have tm: "tmag (tsq_all sq (b # bs) (t # ts)) = max (mag (rev b)) (max (mag ?s) (max (tmag (tfoldl 1 ?f (zip (rev b) ?s) sq))
        (max (mag (map ((!) ?sq1) (snd t))) (max (tmag (tsq_all ?sq1 bs ts)) (mag ?v)))))"
      by (simp only: tsq_all.simps trev_eq tsq_squeeze_eq tsq_write_fold tlook_eq tick_simps tmag_simps append_Nil2)
    have o: "mag (snd t) \<le> B" "mag (map ((!) ?sq1) (snd t)) \<le> B" "mag (fst ?r) \<le> B"
      using Cons.prems(3) unfolding tg tv by simp_all
    have IH: "tmag (tsq_all ?sq1 bs ts) \<le> B \<and> mag ?r \<le> B"
    proof (rule Cons.IH)
      show "\<forall>b\<in>set bs. sorted (map snd (rev b)) \<and> 2 * length b \<le> B \<and> mag b \<le> B" using Cons.prems(1) by simp
      show "mag ?sq1 \<le> B" using W by blast
      show "mag (fst ?r) \<le> B" by (rule o(3))
    qed
    have rs: "mag (snd ?r) \<le> B" using IH by (cases ?r) simp
    have fin: "mag ?v \<le> B" using o rs by simp
    show ?thesis unfolding tg tm tv max.bounded_iff using rb sm W o(2) IH fin by blast
  qed
qed

theorem rmany_mag:
  assumes srcs: "\<forall>z\<in>set srcs. src_ok N z"
    and tg: "\<forall>t\<in>set tg. fst t < length srcs \<and> distinct (snd t) \<and> set (snd t) \<subseteq> set (fst (srcs ! fst t))"
    and sq: "length sq = N" "mag sq \<le> 2 * N" and B: "2 * N \<le> B" "length tg \<le> B"
  defines "x \<equiv> rmany srcs tg (replicate N []) sq"
  shows "tmag x \<le> B" "mag (fst (tval x)) \<le> 2 * N" "mag (snd (snd (tval x))) \<le> 2 * N"
    "fst (snd (tval x)) = replicate N []"
proof -
  let ?Ts = "map srt srcs"
  have so: "src_ok N (srcs ! s)" if "s < length srcs" for s using srcs that by simp
  have tgj: "fst (tg ! j) < length srcs \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> set (fst (srcs ! fst (tg ! j)))"
    if "j < length tg" for j using tg that by simp
  have tN: "\<forall>j<length tg. fst (tg ! j) < length ?Ts \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}"
  proof (intro allI impI)
    fix j assume j: "j < length tg"
    have "set (fst (srcs ! fst (tg ! j))) \<subseteq> {..<N}" using so[of "fst (tg ! j)"] tgj[OF j] by (simp add: src_ok_def)
    then show "fst (tg ! j) < length ?Ts \<and> distinct (snd (tg ! j)) \<and> set (snd (tg ! j)) \<subseteq> {..<N}" using tgj[OF j] by auto
  qed
  have TN: "\<forall>s<length ?Ts. \<forall>p\<in>set (?Ts ! s). fst p < N"
  proof (intro allI impI ballI)
    fix s p assume s: "s < length ?Ts" and p: "p \<in> set (?Ts ! s)"
    have s': "s < length srcs" using s by simp
    have pz: "p \<in> set (zip (fst (srcs ! s)) (snd (srcs ! s)))" using p s' srt_set(1)[OF so[OF s']] by simp
    have "fst p \<in> set (fst (srcs ! s))" by (rule zip_fst_mem[OF pz])
    then show "fst p < N" using so[OF s'] by (auto simp: src_ok_def)
  qed
  let ?gr = "groups (length srcs) tg"
  note D = dist_all_spec[OF tN TN]
  let ?D = "dist_all ?Ts tg ?gr (replicate N [])"
  let ?xs = "zip (map rev (fst ?D)) (map snd tg)"
  have Tm: "mag ?Ts \<le> 2 * N" by (rule mag_map_le) (use srcs srt_mag in blast)
  have grm: "mag ?gr \<le> B" by (rule groups_mag[OF B(2)])
  have Dm1: "mag (fst ?D) \<le> 2 * N" unfolding mag_list_le[of "fst ?D"]
  proof
    fix l assume "l \<in> set (fst ?D)"
    then obtain j where j: "j < length tg" "l = fst ?D ! j" using D(2) by (auto simp: in_set_conv_nth)
    have "l = rev (filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (?Ts ! fst (tg ! j)))" using D(3)[OF j(1)] j(2) by simp
    moreover have "mag (?Ts ! fst (tg ! j)) \<le> 2 * N" using srt_mag[OF so] tgj[OF j(1)] by simp
    ultimately show "mag l \<le> 2 * N" by simp
  qed
  have xs_ok: "\<forall>x\<in>set ?xs. sorted (map snd (fst x)) \<and> 2 * length (fst x) \<le> 2 * N"
  proof
    fix y assume "y \<in> set ?xs"
    then obtain j where j: "j < length ?xs" "y = ?xs ! j" by (auto simp: in_set_conv_nth)
    have j': "j < length tg" using j(1) D(2) by simp
    let ?s = "fst (tg ! j)"
    have s: "?s < length srcs" using tgj[OF j'] by simp
    have f: "fst y = filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (srt (srcs ! ?s))"
      using j(2) D(2) D(3)[OF j'] j' s by simp
    have a: "distinct (fst (srcs ! ?s))" "length (snd (srcs ! ?s)) = length (fst (srcs ! ?s))"
      "\<forall>y\<in>set (snd (srcs ! ?s)). - 2 * int (length (fst (srcs ! ?s))) \<le> y \<and> y \<le> 0"
      using so[OF s] by (simp_all add: src_ok_def)
    have srt: "sorted (map snd (fst y))" unfolding f by (rule sorted_filter[OF srt_spec(3)[OF a]])
    have "length (fst y) \<le> length (srt (srcs ! ?s))" unfolding f by (rule length_filter_le)
    then have "length (fst y) \<le> N" using srt_set(2)[OF so[OF s]] src_len[OF so[OF s]] by linarith
    then show "sorted (map snd (fst y)) \<and> 2 * length (fst y) \<le> 2 * N" using srt by simp
  qed
  have sqm: "mag (snd (sq_all sq ?xs)) \<le> 2 * N" by (rule sq_all_mag[OF xs_ok sq(2)])
  have v: "tval x = (fst (sq_all sq ?xs), snd ?D, snd (sq_all sq ?xs))"
    by (simp add: x_def rmany_def tdist_all tsq_all_val)
  note SP = rmany_spec[OF srcs tg sq(1)]
  have om: "mag (fst (tval x)) \<le> 2 * N" unfolding SP(1)[folded x_def]
  proof (rule mag_map_le)
    fix t assume t: "t \<in> set tg"
    show "mag (restrict_to (srcs ! fst t) (snd t)) \<le> 2 * N" using tg t so by (intro restrict_mag) auto
  qed
  have fm: "mag (fst (sq_all sq ?xs)) \<le> 2 * N" using om unfolding v by simp
  have vm: "mag (fst (sq_all sq ?xs), snd ?D, snd (sq_all sq ?xs)) \<le> B" using fm sqm B(1) D(1) by simp
  show "mag (fst (tval x)) \<le> 2 * N" by (rule om)
  show "mag (snd (snd (tval x))) \<le> 2 * N" unfolding v using sqm by simp
  show "fst (snd (tval x)) = replicate N []" using SP(2) unfolding x_def .
  have lgr: "length ?gr = length srcs" by (rule groups_nth(1)) (use tgj in blast)
  have grs: "\<forall>s<length srcs. mag (?gr ! s) \<le> B \<and> mag (?Ts ! s) \<le> B"
  proof (intro allI impI conjI)
    fix s assume s: "s < length srcs"
    show "mag (?gr ! s) \<le> B" by (rule mag_nth_le[OF grm]) (simp add: lgr s)
    show "mag (?Ts ! s) \<le> B" using srt_mag[OF so[OF s]] B(1) s by simp
  qed
  let ?d = "tdist ?Ts tg ?gr 0 (length srcs) (replicate (length tg) []) (replicate N [])"
  have tD: "tmag ?d \<le> B \<and> mag (tval ?d) \<le> B" by (rule tdist_mag[OF grs]) simp_all
  have bk_ok: "\<forall>b\<in>set (fst ?D). sorted (map snd (rev b)) \<and> 2 * length b \<le> B \<and> mag b \<le> B"
  proof
    fix b assume bD: "b \<in> set (fst ?D)"
    then obtain j where j: "j < length tg" "b = fst ?D ! j" using D(2) by (auto simp: in_set_conv_nth)
    let ?s = "fst (tg ! j)"
    have s: "?s < length srcs" using tgj[OF j(1)] by simp
    have f: "rev b = filter (\<lambda>p. fst p \<in> set (snd (tg ! j))) (srt (srcs ! ?s))"
      using j(2) D(3)[OF j(1)] s by simp
    have a: "distinct (fst (srcs ! ?s))" "length (snd (srcs ! ?s)) = length (fst (srcs ! ?s))"
      "\<forall>y\<in>set (snd (srcs ! ?s)). - 2 * int (length (fst (srcs ! ?s))) \<le> y \<and> y \<le> 0"
      using so[OF s] by (simp_all add: src_ok_def)
    have srt: "sorted (map snd (rev b))" unfolding f by (rule sorted_filter[OF srt_spec(3)[OF a]])
    have "length (rev b) \<le> length (srt (srcs ! ?s))" unfolding f by (rule length_filter_le)
    then have l: "length b \<le> N" using srt_set(2)[OF so[OF s]] src_len[OF so[OF s]] by (simp only: length_rev)
    have m: "mag b \<le> 2 * N" by (rule le_trans[OF mag_list_elem[OF bD] Dm1])
    have "2 * length b \<le> B" "mag b \<le> B" using l m B(1) by linarith+
    then show "sorted (map snd (rev b)) \<and> 2 * length b \<le> B \<and> mag b \<le> B" using srt by blast
  qed
  have oq: "mag (fst (tval (tsq_all sq (fst ?D) tg))) \<le> B" unfolding tsq_all_val using fm B(1) by linarith
  have tQ: "tmag (tsq_all sq (fst ?D) tg) \<le> B \<and> mag (tval (tsq_all sq (fst ?D) tg)) \<le> B"
    by (rule tsq_all_mag[OF bk_ok _ oq]) (use sq(2) B(1) in linarith)
  have Tm': "mag ?Ts \<le> B" using Tm B(1) by linarith
  show "tmag x \<le> B" using Tm' grm tD tQ vm unfolding x_def rmany_def by (simp add: tdist_all tsq_all_val)
qed

context signed_rows
begin

lemma kid_mag:
  assumes "valid_region E c (set (fst z)) (fst z) (snd z)" "set (fst z) \<subseteq> {..<N}"
  shows "mag z \<le> 2 * N"
proof -
  have d: "distinct (fst z)" "length (snd z) = length (fst z)"
    "\<forall>i<length (fst z). - 2 * int (length (fst z)) \<le> snd z ! i \<and> snd z ! i \<le> 0"
    using assms(1) by (simp_all add: valid_region_def)
  have l: "length (fst z) \<le> N" by (rule len_le_N[OF d(1) assms(2)])
  have a: "mag (fst z) \<le> 2 * N" using assms(2) unfolding mag_nat_list_le by auto
  have "mag (snd z) \<le> 2 * N" unfolding mag_list_le
  proof
    fix y assume "y \<in> set (snd z)"
    then obtain i where "i < length (fst z)" "y = snd z ! i" using d(2) by (auto simp: in_set_conv_nth)
    then show "mag y \<le> 2 * N" using d(3) l by fastforce
  qed
  then show ?thesis using a by (cases z) simp
qed

theorem rcombine_mag:
  fixes b :: nat
  assumes vs: "distinct vs" "set vs \<subseteq> {..<N}"
    and ks: "\<forall>z\<in>set ks. valid_region E c (set (fst z)) (fst z) (snd z) \<and> set (fst z) \<subseteq> set vs"
  defines "x \<equiv> rcombine vs ks b (replicate N False) (replicate N 0)"
  assumes B: "mag cst + 5 * N + 16 * ttime x + 4 \<le> B" "2 * N \<le> B"
  shows "tmag x \<le> B" "mag (tval x) \<le> B"
proof -
  have all: "tmag x \<le> B \<and> mag (tval x) \<le> B"
  proof (cases "vs = []")
    case True
    then show ?thesis by (simp add: x_def rcombine_def)
  next
    case ne: False
    let ?ks = "filter (\<lambda>z. fst z \<noteq> []) ks"
    let ?ix = "potential_ops.region vs (replicate N 0)"
    have ix: "length ?ix = N" "\<And>i. i < length vs \<Longrightarrow> ?ix ! (vs ! i) = i"
      by (rule potential_ops.region_props[OF vs]; simp)+
    have inside: "fst (?ks ! j) \<noteq> [] \<and> set (fst (?ks ! j)) \<subseteq> set vs \<and>
        valid_region E c (set (fst (?ks ! j))) (fst (?ks ! j)) (snd (?ks ! j))" if j: "j < length ?ks" for j
    proof -
      have mem: "?ks ! j \<in> set ?ks" by (rule nth_mem[OF j])
      then show ?thesis using ks by auto
    qed
    interpret M: merge_graph N st to eid cst vs ?ix ?ks b E c
      apply unfold_locales
      apply (rule csr | rule heads | rule edge | rule incident | rule lower | rule vs | rule ix | assumption)+
      by (use inside in \<open>auto simp: merge_ctx.n_def merge_ctx.m_def merge_ctx.cvs_def merge_ctx.cys_def valid_region_def\<close>)
    have mb: "length (replicate N False) = N" "\<forall>w<N. \<not> replicate N False ! w" by simp_all
    have nN: "length vs \<le> N" by (rule len_le_N[OF vs])
    have tx: "ttime x = 1 + (2 * length vs + 1) + (length ks + 1) + ttime (M.rmerge (replicate N False)) + (2 * length vs + 1)"
      using ne by (simp add: x_def rcombine_def)
    have kt: "8 * M.K \<le> ttime (M.rmerge (replicate N False))"
      by (simp add: M.rmerge_def M.cpass_all M.K_def del: merge_graph.rrounds.simps)
    have mc: "M.mconst B" unfolding M.mconst_def using B(1) tx kt nN by (simp add: M.n_def)
    note R = M.rmerge_mag[OF mb mc]
    have km: "mag ?ks \<le> B"
    proof -
      have "mag z \<le> 2 * N" if "z \<in> set ?ks" for z using kid_mag[of z] ks that vs(2) by auto
      then show ?thesis unfolding mag_list_le using B(2) by (meson le_trans)
    qed
    have z: "mag (replicate N (0::nat)) \<le> B" by (rule mag_replicate_le) simp
    have ixm: "mag ?ix \<le> B" using region_mag[of vs "replicate N 0"] z nN B(2) by simp
    have ix2: "mag (fold (\<lambda>v a. a[v := 0]) vs ?ix) \<le> B" by (rule fold_set_mag[OF ixm]) simp
    have v: "tval x = (fst (tval (M.rmerge (replicate N False))), snd (tval (M.rmerge (replicate N False))),
        fold (\<lambda>v a. a[v := 0]) vs ?ix)" using ne by (simp add: x_def rcombine_def)
    have vm: "mag (tval x) \<le> B" unfolding v using R(2) ix2 by (cases "tval (M.rmerge (replicate N False))") simp
    have "tmag x \<le> B" using ne R(1) km ixm ix2 vm z unfolding v by (simp add: x_def rcombine_def)
    then show ?thesis using vm by simp
  qed
  then show "tmag x \<le> B" "mag (tval x) \<le> B" by blast+
qed

end

end
