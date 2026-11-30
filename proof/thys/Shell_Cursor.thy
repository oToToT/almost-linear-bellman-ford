section \<open>Moving a cursor over the settled points of a ball\<close>
theory Shell_Cursor
  imports Split_Ball
begin

text \<open>The shell rules inspect a nondecreasing sequence of integer radii.
  Compute each fractional radius without multiplying the full diameter by
  its numerator. Carry the previous prefix length and mass into the next
  search so that each settled point is consumed at most once.\<close>

definition shell_fraction where
  "shell_fraction v a b = doN {
    ASSERT (b\<noteq>0);
    q \<leftarrow> SPECc2 ''udiv'' (div) v b;
    r \<leftarrow> SPECc2 ''urem'' (mod) v b;
    ASSERT (q*a<max_snat 64);
    x \<leftarrow> SPECc2 ''mul'' (*) q a;
    ASSERT (r*a<max_snat 64);
    y \<leftarrow> SPECc2 ''mul'' (*) r a;
    z \<leftarrow> SPECc2 ''udiv'' (div) y b;
    ASSERT (x+z<max_snat 64);
    SPECc2 ''add'' (+) x z
  }"

sepref_def shell_fraction_impl is "uncurry2 shell_fraction"
  :: "vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k *\<^sub>a vid_assn\<^sup>k \<rightarrow>\<^sub>a vid_assn"
  unfolding shell_fraction_def by sepref

abbreviation "fraction_charge \<equiv> Abstract_Cost.cost ''udiv'' (2::nat) + Abstract_Cost.cost ''urem'' 1 +
    Abstract_Cost.cost ''mul'' 2 + Abstract_Cost.cost ''add'' 1"

lemma shell_fraction_correct:
  assumes "0<b" "a\<le>b" "v<max_snat 64" "b*b<max_snat 64"
  shows "shell_fraction v a b \<le> SPECT (emb (\<lambda>r. r=fraction v a b) (lift_acost fraction_charge))"
proof -
  have le: "fraction v a b\<le>v" unfolding fraction_eq using div_le_mono[OF mult_le_mono2[OF assms(2), of v], of b] assms(1) by simp
  have product: "v mod b * a < max_snat 64" by (rule le_less_trans[OF mult_mono assms(4)]) (use assms in auto)
  have whole: "v div b * a < max_snat 64" and sum: "v div b*a + v mod b*a div b < max_snat 64"
    using le assms(3) unfolding fraction_def by arith+
  show ?thesis unfolding shell_fraction_def SPECc2_def
    apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
    using assms whole product sum by (simp_all add: fraction_def emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
qed

definition shell_key :: "nat \<Rightarrow> (int,ecost) nrest" where "shell_key n = RETURN (int n)"
lemma shell_key_hnr[sepref_fr_rules]:
  "(\<lambda>x. return x, shell_key) \<in> vid_assn\<^sup>k \<rightarrow>\<^sub>a ball_key_assn"
  unfolding shell_key_def apply sepref_to_hoare
  supply [simp] = in_br_conv sint_rel_def sint.rel_def snat_rel_def snat.rel_def snat_def snat_invar_def
  apply vcg'
  by (simp add: snat.rel_def[unfolded snat_def] word_msb_sint sep_algebra_simps)


definition shell_cursor_guard where
  "shell_cursor_guard keys q r = (\<lambda>(i,s::nat). doN {
      in_range \<leftarrow> SPECc2 ''icmp_slt'' (<) i q;
      MIf in_range (doN { key \<leftarrow> mop_array_nth keys i; SPECc2 ''icmp_sle'' (\<le>) key r })
        (RETURN False)
   })"
definition shell_cursor_step where
  "shell_cursor_step mass verts = (\<lambda>(i,s). doN {
      v \<leftarrow> mop_array_nth verts i;
      m \<leftarrow> mop_array_nth mass v;
      ASSERT (s+m<max_snat 64);
      s \<leftarrow> SPECc2 ''add'' (+) s m;
      ASSERT (i+1<max_snat 64);
      i \<leftarrow> SPECc2 ''add'' (+) i 1;
      RETURN (i,s)
   })"
definition shell_cursor where
  "shell_cursor keys verts mass q r start0 = monadic_WHILEIT (\<lambda>_. True)
    (shell_cursor_guard keys q r) (shell_cursor_step mass verts) start0"

sepref_def shell_cursor_impl is "uncurry5 shell_cursor"
  :: "(array_assn ball_key_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a (array_assn vid_assn)\<^sup>k *\<^sub>a vid_assn\<^sup>k
      *\<^sub>a ball_key_assn\<^sup>k *\<^sub>a (vid_assn \<times>\<^sub>a vid_assn)\<^sup>k \<rightarrow>\<^sub>a vid_assn \<times>\<^sub>a vid_assn"
  unfolding shell_cursor_def shell_cursor_guard_def shell_cursor_step_def apply (annot_snat_const "TYPE(64)") by sepref

abbreviation "shell_guard_charge \<equiv> Abstract_Cost.cost ''icmp_slt'' (1::nat) + Abstract_Cost.cost ''if'' 1 + mop_array_nth_cost + Abstract_Cost.cost ''icmp_sle'' 1"
abbreviation "shell_step_charge \<equiv> mop_array_nth_cost + mop_array_nth_cost + Abstract_Cost.cost ''add'' (2::nat)"
abbreviation "shell_guard_exit \<equiv> shell_guard_charge + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"
abbreviation "shell_cursor_unit \<equiv> shell_guard_charge + shell_step_charge + Abstract_Cost.cost ''if'' 1 + Abstract_Cost.cost ''call'' 1"

definition shell_cursor_cost where
  "shell_cursor_cost delta = delta *m shell_cursor_unit + shell_guard_exit"
definition shell_mass where
  "shell_mass (mass::nat list) verts k = (\<Sum>i\<leftarrow>[0..<k]. mass!(verts!i))"
lemma shell_mass_mono: "i\<le>j \<Longrightarrow> shell_mass mass verts i \<le> shell_mass mass verts j"
  unfolding shell_mass_def by (induction j) (auto simp: le_Suc_eq)

theorem shell_cursor_correct:
  assumes sizes: "q\<le>length keys" "q\<le>length verts" "q<max_snat 64"
    "\<And>i. i<q \<Longrightarrow> verts!i<length mass" "shell_mass mass verts q<max_snat 64"
    and bounds: "a\<le>b" "b\<le>q"
    and cut: "\<And>i. a\<le>i \<Longrightarrow> i\<le>b \<Longrightarrow> i<q \<Longrightarrow> (keys!i\<le>r)=(i<b)"
  shows "shell_cursor keys verts mass q r (a,shell_mass mass verts a) \<le>
    SPECT (emb (\<lambda>s. s=(b,shell_mass mass verts b)) (lift_acost (shell_cursor_cost (b-a))))"
proof -
  let ?M="shell_mass mass verts"
  let ?I="\<lambda>s::nat\<times>nat. a\<le>fst s \<and> fst s\<le>b \<and> snd s=?M (fst s)"
  let ?g="\<lambda>s::nat\<times>nat. fst s<b"
  let ?E="\<lambda>s::nat\<times>nat. (b-fst s) *m shell_cursor_unit"
  let ?start="(a,?M a)"
  have W: "shell_cursor keys verts mass q r ?start \<le>
    SPECT (emb (\<lambda>s. ?I s \<and> \<not>?g s) (lift_acost (?E ?start + shell_guard_exit)))"
    unfolding shell_cursor_def
  proof (rule NREST_Loops.while_rule[where B="\<lambda>_. shell_step_charge"])
    show "?I ?start" using bounds by simp
    show "wfR2 (?E s)" for s by (simp add: wfR2_costmult)
    fix s assume I: "?I s"
    obtain i m where s: "s=(i,m)" by (cases s)
    have ix: "a\<le>i" "i\<le>b" "m=?M i" using I by (simp_all add: s)
    have tail: "i<q \<Longrightarrow> i<length keys" using sizes by arith
    show "shell_cursor_guard keys q r s \<le> SPECT [?g s \<mapsto> lift_acost shell_guard_charge]"
      unfolding s shell_cursor_guard_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def SPECT_single_emb'
      apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
      using cut[OF ix(1,2)] bounds ix tail
      apply (simp_all add: emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
      by (sc_solve; simp add: sym_cost_simps)+
    assume g: "?g s"
    have lt: "i<b" "i<q" "i<length verts" "Suc i<max_snat 64" using g s bounds sizes by auto
    have acc: "?M i + mass!(verts!i) = ?M (Suc i)" by (simp add: shell_mass_def)
    have fit: "?M (Suc i)<max_snat 64" using sizes(5) shell_mass_mono[where i="Suc i" and j=q and mass=mass and verts=verts] lt by simp
    have unit: "(b-Suc i) *m shell_cursor_unit + shell_cursor_unit \<le> (b-i) *m shell_cursor_unit"
    proof -
      have eq: "b-i=Suc (b-Suc i)" using lt by arith
      show ?thesis by (simp only: eq costmult_Suc add.commute[of shell_cursor_unit] acost_le_refl)
    qed
    show "shell_cursor_step mass verts s \<le> SPECT (emb (\<lambda>s'. ?I s' \<and> ?E s' + shell_cursor_unit \<le> ?E s)
       (lift_acost shell_step_charge))"
      unfolding s shell_cursor_step_def prod.case SPECc2_def mop_array_nth_def mop_list_get_def
      apply (rule gwp_specifies_I, refine_vcg \<open>-\<close>)
      using lt ix fit bounds unit sizes(4)[OF lt(2)]
      by (simp_all add: acc emb'_def lift_acost_propagate lift_acost_cost sym_cost_simps)
  qed
  show ?thesis unfolding shell_cursor_cost_def
    apply (rule order.trans[OF W[simplified fst_conv] SPECT_emb_mono])
    by (auto intro!: prod_eqI)
qed


lemma shell_hlist_mass: "q\<le>length keys \<Longrightarrow> q\<le>length verts \<Longrightarrow>
    vol_pts mass (hlist keys verts q)=shell_mass mass verts q"
  unfolding hlist_def by (induction q) (simp_all add: shell_mass_def vol_pts_def take_Suc_conv_app_nth)

locale shell_points =
  fixes keys :: "int list" and verts mass :: "nat list" and q :: nat
  assumes valid_points: "q\<le>length keys" "q\<le>length verts" "q<max_snat 64"
    "\<And>i. i<q \<Longrightarrow> verts!i<length mass" "shell_mass mass verts q<max_snat 64"
begin

abbreviation "points \<equiv> hlist keys verts q"
abbreviation "prefix_count r \<equiv> length (upto r points)"
abbreviation "prefix_volume r \<equiv> vol_pts mass (upto r points)"

lemma points_length: "length points=q" using valid_points by (simp add: hlist_def)
lemma point_at: "i<q \<Longrightarrow> points!i=(keys!i,verts!i)" using valid_points by (simp add: hlist_def)
lemma count_bound: "prefix_count r \<le> q" using length_takeWhile_le[of _ points] by (simp add: upto_def points_length)
lemma count_mono: "r \<le> r' \<Longrightarrow> prefix_count r \<le> prefix_count r'" using upto_mono[of r r' points] by auto

lemma cursor_vol: "a\<le>q \<Longrightarrow> vol_pts mass (take a points)=shell_mass mass verts a"
  by (induction a) (simp_all add: shell_mass_def vol_pts_def take_Suc_conv_app_nth points_length point_at)

lemma radius_vol: "prefix_volume r=shell_mass mass verts (prefix_count r)"
  using cursor_vol[OF count_bound[of r]] takeWhile_eq_take[of "\<lambda>(k,x). k\<le>r" points]
  unfolding upto_def by metis

lemma radius_cut: "(keys!i\<le>r)=(i<prefix_count r)" if "i\<le>prefix_count r" "i<q"
proof (cases "i<prefix_count r")
  case True then have "upto r points!i \<in> set(upto r points)" by simp
  then have "fst(upto r points!i)\<le>r" unfolding upto_def using set_takeWhileD by fastforce
  then show ?thesis using True takeWhile_nth[OF True[unfolded upto_def]] point_at[OF that(2)] by (simp add: upto_def)
next
  case False then have i: "i=prefix_count r" using that by simp
  have "\<not> (case points!i of (k,x) \<Rightarrow> k\<le>r)"
    using nth_length_takeWhile[of "\<lambda>(k,x). k\<le>r" points] that(2) by (simp add: i upto_def points_length)
  then show ?thesis using point_at[OF that(2)] False by simp
qed

theorem shell_cursor_upto:
  assumes start: "a\<le>prefix_count r"
  shows "shell_cursor keys verts mass q r (a,shell_mass mass verts a) \<le>
    SPECT (emb (\<lambda>s. s=(prefix_count r,prefix_volume r))
      (lift_acost (shell_cursor_cost (prefix_count r-a))))"
  unfolding radius_vol apply (rule shell_cursor_correct)
         apply (rule valid_points)+
       apply assumption
      apply (rule valid_points)
     apply (rule start)
    apply (rule count_bound)
   apply (rule radius_cut; assumption)
   done
end

lemma shell_cursor_credits: "Sum_any (the_acost (shell_cursor_cost k)) = 13*k+7"
  unfolding shell_cursor_cost_def
  by (simp only: sum_credits_add sum_credits_mult sum_credits_single wfR2_costmult wfR2_add wfR2_cost; simp add: algebra_simps)

context shell_points
begin

lemmas shell_cursor_upto_llvm = llvm_costed_refinement[OF shell_cursor_impl.refine[to_hnr, unfolded APP_def] shell_cursor_upto]

lemma radii_cursor_credits:
  assumes order: "mono radius"
  shows "(\<Sum>i\<leftarrow>[0..<k]. Sum_any (the_acost (shell_cursor_cost
    (prefix_count (radius i) - (if i=0 then 0 else prefix_count (radius (i-1)))))))
    = 13*(if k=0 then 0 else prefix_count (radius (k-1))) + 7*k"
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  let ?old = "if k=0 then 0 else prefix_count (radius (k-1))"
  have le: "?old \<le> prefix_count (radius k)"
    using count_mono[OF monoD[OF order, of "k-1" k]] by simp
  have step: "13*?old + 7*k + (13*(prefix_count (radius k)-?old)+7) =
    13*prefix_count (radius k)+7*Suc k" using le by arith
  show ?case by (simp only: upt_Suc_append[OF le0] map_append list.map sum_list_append sum_list.Cons sum_list.Nil add_0_right Suc.IH; simp add: shell_cursor_credits step)
qed

end

end
