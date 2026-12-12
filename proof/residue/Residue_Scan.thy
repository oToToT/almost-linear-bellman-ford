section \<open>Certificate from the native single pass over compact arcs\<close>
theory Residue_Scan imports Dyadic_Certificate "Mikan_Spec.SSSP_Spec" begin

text \<open>Fix a representative the first time its vertex occurs. A new head
  inherits the tail's walk sum. Both endpoints are fixed before the next
  edge. The width bounds only the residue held in one register.\<close>
fun residue_scan :: "nat \<Rightarrow> nat \<Rightarrow> arc list \<Rightarrow> (nat\<Rightarrow>bool) \<Rightarrow> (nat\<Rightarrow>int)
    \<Rightarrow> nat \<times> (nat\<Rightarrow>int)" where
  "residue_scan b h [] seen T=(h,T)"
| "residue_scan b h ((u,v,z)#es) seen T=
    (if h=0 then (0,T) else
     let seen'=seen(u:=True) in
     if seen' v then residue_scan b (fst(trim_bits h (z+T u-T v))) es seen' T
     else residue_scan b h es (seen'(v:=True)) (T(v:=take_bit b (z+T u))))"

lemma trim_iff:
  "j\<le>fst(trim_bits h z) \<longleftrightarrow> j\<le>h \<and> (2::int)^j dvd z"
  using trim_bits_spec[OF prod.collapse[symmetric, of "trim_bits h z"]] by blast

lemma residue_scan_spec:
  assumes room: "h\<le>b" and run: "residue_scan b h es seen T=(k,U)"
  shows "(\<forall>x. seen x \<longrightarrow> U x=T x) \<and>
   (\<forall>j. j\<le>k \<longleftrightarrow> j\<le>h \<and> (\<forall>(u,v,z)\<in>set es. (2::int)^j dvd (z+U u-U v)))"
using room run proof (induction es arbitrary: h k seen T U)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain u v z where e: "e=(u,v,z)" by (cases e)
  show ?case
  proof (cases "h=0")
    case True with Cons.prems show ?thesis by (auto simp: e split: prod.splits)
  next
    case more: False
    let ?seen="seen(u:=True)"
    show ?thesis
    proof (cases "?seen v")
      case True
      let ?k="fst(trim_bits h (z+T u-T v))"
      have step: "residue_scan b ?k es ?seen T=(k,U)" using Cons.prems(2) by (simp only: e residue_scan.simps Let_def if_not_P[OF more] if_P[OF True])
      have fit: "?k\<le>b" using trim_iff[of ?k h "z+T u-T v"] Cons.prems(1) by linarith
      note ih=Cons.IH[OF fit step]
      have eq: "U u=T u" "U v=T v" using ih True by auto
      show ?thesis using ih trim_iff[of _ h "z+T u-T v"] eq
        by (auto simp add: e)
    next
      case False
      let ?U="T(v:=take_bit b (z+T u))"
      have step: "residue_scan b h es (?seen(v:=True)) ?U=(k,U)" using Cons.prems(2) by (simp only: e residue_scan.simps Let_def if_not_P[OF more] if_not_P[OF False])
      note ih=Cons.IH[OF Cons.prems(1) step]
      have ne: "u\<noteq>v" and fresh: "\<not>seen v" using False by (auto split: if_splits)
      have eq: "U u=T u" "U v=take_bit b (z+T u)" using ih ne by auto
      have big: "(2::int)^b dvd (z+U u-U v)" by (simp add: eq take_bit_eq_mod minus_mod_eq_mult_div)
      have div: "(2::int)^j dvd (z+U u-U v)" if "j\<le>h" for j
        by (rule dvd_trans[OF le_imp_power_dvd[OF order_trans[OF that Cons.prems(1)]] big])
      show ?thesis using ih div fresh by (auto simp add: e)
    qed
  qed
qed

definition row_certificate where
  "row_certificate b h es = residue_scan b h es (\<lambda>v. v=0) (\<lambda>_.0)"

theorem row_certificate_exact:
  assumes h: "h\<le>b" and run: "row_certificate b h es=(k,T)"
  shows "T 0=0" "k=fst(scan_bits h (map (\<lambda>(u,v,z). z+T u-T v) es))"
proof -
  note got=residue_scan_spec[OF h run[unfolded row_certificate_def]]
  show "T 0=0" using got by simp
  let ?zs="map (\<lambda>(u,v,z). z+T u-T v) es"
  obtain q c where sc: "scan_bits h ?zs=(q,c)" by (cases "scan_bits h ?zs")
  have agree: "j\<le>k \<longleftrightarrow> j\<le>q" for j
    using got scan_bits_spec[OF sc] by (auto split: prod.splits)
  show "k=fst(scan_bits h ?zs)" using agree[of k] agree[of q] by (simp add: sc)
qed

fun rooted_order where
  "rooted_order seen [] = True"
| "rooted_order seen ((u,v,z)#es) = (seen u \<and> rooted_order (seen(v:=True)) es)"

text \<open>A compact discovery order supplies the representative of each tail
  before its row. Any admissible endpoint labelling then agrees on every new
  head, even if the stored sum wraps. This proves maximality for the fused
  scan, including a run that returns at the first odd discrepancy.\<close>
lemma compatible_survives:
  fixes P :: "nat\<Rightarrow>int"
  assumes rooted: "rooted_order seen es" and width: "j\<le>h" "h\<le>b"
    and old: "\<And>x. seen x \<Longrightarrow> (2::int)^j dvd (T x-P x)"
    and edges: "\<And>u v z. (u,v,z)\<in>set es \<Longrightarrow> (2::int)^j dvd (z+P u-P v)"
  shows "j\<le>fst(residue_scan b h es seen T)"
using assms proof (induction es arbitrary: seen T h)
  case Nil then show ?case by simp
next
  case (Cons e es)
  obtain u v z where e: "e=(u,v,z)" by (cases e)
  have u: "seen u" and rest: "rooted_order (seen(v:=True)) es" using Cons.prems(1) by (simp_all add: e)
  have su: "seen(u:=True)=seen" by (rule ext; simp add: u fun_upd_apply)
  have common: "(2::int)^j dvd (z+T u-P v)"
  proof -
    have a: "(2::int)^j dvd (z+P u-P v)" by (rule Cons.prems(5)) (simp add: e)
    show ?thesis using dvd_add[OF a Cons.prems(4)[OF u]] by (simp add: algebra_simps)
  qed
  have edge: "\<And>i k x. (i,k,x)\<in>set es \<Longrightarrow> (2::int)^j dvd (x+P i-P k)"
    by (rule Cons.prems(5); simp add: e)
  show ?case
  proof (cases "h=0")
    case True with Cons.prems(2) show ?thesis by simp
  next
    case more: False
    show ?thesis
    proof (cases "seen v")
      case True
      have sv: "seen(v:=True)=seen" by (rule ext; simp add: True fun_upd_apply)
      have dv: "(2::int)^j dvd (z+T u-T v)"
        using dvd_diff[OF common Cons.prems(4)[OF True]] by (simp add: algebra_simps)
      let ?k="fst(trim_bits h (z+T u-T v))"
      have jk: "j\<le>?k" using dv Cons.prems(2) by (simp only: trim_iff)
      have kh: "?k\<le>h" using trim_iff[of ?k h "z+T u-T v"] by simp
      note ih=Cons.IH[OF rest[unfolded sv] jk order_trans[OF kh Cons.prems(3)] Cons.prems(4) edge]
      show ?thesis using ih by (simp only: e residue_scan.simps Let_def su if_not_P[OF more] if_P[OF True])
    next
      case False
      let ?U="T(v:=take_bit b (z+T u))"
      have wrap: "(2::int)^b dvd ((z+T u)-take_bit b (z+T u))" by (simp add: take_bit_eq_mod minus_mod_eq_mult_div)
      have w: "(2::int)^j dvd ((z+T u)-take_bit b (z+T u))"
        by (rule dvd_trans[OF le_imp_power_dvd[OF order_trans[OF Cons.prems(2,3)]] wrap])
      have new: "(2::int)^j dvd (take_bit b (z+T u)-P v)" using dvd_diff[OF common w] by (simp add: algebra_simps)
      have ext: "(2::int)^j dvd (?U x-P x)" if "(seen(v:=True)) x" for x
        using that Cons.prems(4)[of x] new by (cases "x=v") auto
      note ih=Cons.IH[OF rest Cons.prems(2,3) ext edge]
      show ?thesis using ih by (simp only: e residue_scan.simps Let_def su if_not_P[OF more] if_not_P[OF False])
    qed
  qed
qed

theorem row_certificate_maximal:
  assumes r: "rooted_order (\<lambda>v. v=0) es" and width: "h\<le>b"
  shows "j\<le>fst(row_certificate b h es) \<longleftrightarrow> j\<le>h \<and>
      (\<exists>P::nat\<Rightarrow>int. P 0=0 \<and> (\<forall>(u,v,z)\<in>set es. (2::int)^j dvd (z+P u-P v)))"
proof -
  obtain k T where run: "row_certificate b h es=(k,T)" by (cases "row_certificate b h es")
  note res=residue_scan_spec[OF width run[unfolded row_certificate_def]]
  show ?thesis
  proof
    assume "j\<le>fst(row_certificate b h es)"
    then have "j\<le>h" and ok: "\<forall>(u,v,z)\<in>set es. (2::int)^j dvd (z+T u-T v)" using run res by auto
    then show "j\<le>h \<and> (\<exists>P::nat\<Rightarrow>int. P 0=0 \<and> (\<forall>(u,v,z)\<in>set es. (2::int)^j dvd (z+P u-P v)))"
      using row_certificate_exact(1)[OF width run] by blast
  next
    assume "j\<le>h \<and> (\<exists>P::nat\<Rightarrow>int. P 0=0 \<and> (\<forall>(u,v,z)\<in>set es. (2::int)^j dvd (z+P u-P v)))"
    then obtain P :: "nat\<Rightarrow>int" where j: "j\<le>h" and P: "P 0=0"
      and edge: "\<forall>(u,v,z)\<in>set es. (2::int)^j dvd (z+P u-P v)" by blast
    show "j\<le>fst(row_certificate b h es)" unfolding row_certificate_def
      by (rule compatible_survives[where P=P, OF r j width]) (use P edge in auto)
  qed
qed

end
