section \<open>Computing the largest usable dyadic modulus\<close>
theory Dyadic_Certificate imports "Mikan_Math.Recursion_Cost" begin

text \<open>One test compares the retained low bits of two path sums. Its
  arithmetic specification is divisibility of their difference. The second
  component counts those tests, including the last successful comparison.\<close>
fun trim_bits :: "nat \<Rightarrow> int \<Rightarrow> nat \<times> nat" where
  "trim_bits 0 z=(0,1)"
| "trim_bits (Suc h) z=(if 2^Suc h dvd z then (Suc h,1)
    else let (b,c)=trim_bits h z in (b,Suc c))"

lemma trim_bits_spec:
  assumes "trim_bits h z=(b,c)"
  shows "b\<le>h \<and> b+c=Suc h \<and> (\<forall>j. j\<le>b \<longleftrightarrow> j\<le>h \<and> (2::int)^j dvd z)"
using assms proof (induction h arbitrary: b c)
  case 0 then show ?case by auto
next
  case (Suc h)
  show ?case
  proof (cases "(2::int)^Suc h dvd z")
    case True
    have div: "(2::int)^j dvd z" if "j\<le>Suc h" for j
      by (rule dvd_trans[OF le_imp_power_dvd[OF that] True])
    have eq: "b=Suc h" "c=1" using Suc.prems True by (simp_all only: trim_bits.simps if_True prod.inject)
    show ?thesis using div by (simp only: eq; auto)
  next
    case False
    obtain x y where xy: "trim_bits h z=(x,y)" by (cases "trim_bits h z")
    have eq: "b=x" "c=Suc y" using Suc.prems xy False by simp_all
    have def: "\<And>j. j\<le>x \<longleftrightarrow> j\<le>h \<and> (2::int)^j dvd z" using Suc.IH[OF xy] by blast
    have valid: "j\<le>b \<longleftrightarrow> j\<le>Suc h \<and> (2::int)^j dvd z" for j
    proof (cases "j=Suc h")
      case True then show ?thesis using False Suc.IH[OF xy] eq by auto
    next
      case False then have "(j\<le>Suc h)=(j\<le>h)" by arith
      then show ?thesis using def[of j] eq by blast
    qed
    show ?thesis using Suc.IH[OF xy] eq valid by simp
  qed
qed

fun scan_bits :: "nat \<Rightarrow> int list \<Rightarrow> nat \<times> nat" where
  "scan_bits h []=(h,0)"
| "scan_bits h (z#zs)=(let (b,c)=trim_bits h z; (q,k)=scan_bits b zs in (q,c+k))"

theorem scan_bits_spec:
  assumes "scan_bits H zs=(h,c)"
  shows "h+c=H+length zs \<and> (\<forall>j. j\<le>h \<longleftrightarrow> j\<le>H \<and> (\<forall>z\<in>set zs. (2::int)^j dvd z))"
using assms proof (induction zs arbitrary: H h c)
  case Nil then show ?case by simp
next
  case (Cons z zs)
  obtain b n where tr: "trim_bits H z=(b,n)" by (cases "trim_bits H z")
  obtain q k where re: "scan_bits b zs=(q,k)" by (cases "scan_bits b zs")
  have e: "q=h" "c=n+k" using Cons.prems tr re by simp_all
  show ?case using trim_bits_spec[OF tr] Cons.IH[OF re] e by (auto; presburger)
qed

lemma retained_separation:
  assumes h: "h\<le>Suc(bits n)"
  shows "(2::int)*int n < 2^(Suc(bits n)-h) * 2^h"
proof -
  have pow: "(2::int)^(Suc(bits n)-h)*2^h=2^Suc(bits n)" using h by (simp only: power_add[symmetric]; simp)
  have "int n < int (2^bits n)" using less_two_power_bits[of n] by (simp only: of_nat_less_iff)
  then have "int n < (2::int)^bits n" by simp
  then show ?thesis by (simp add: pow)
qed
end
