section \<open>Charging two-sided geometric retries at the residual radius\<close>
theory Center_Doubling imports Budgeted_Trials begin

datatype 'v direction_result = More_Points | Large_Ball | Cut_Ball "'v set" "'v set"

fun early_cut where
  "early_cut (Cut_Ball A B) z = Some(Light_Direction True A B)"
| "early_cut Large_Ball Large_Ball = Some Heavy_Directions"
| "early_cut Large_Ball (Cut_Ball A B) = Some(Light_Direction False A B)"
| "early_cut More_Points (Cut_Ball A B) = Some(Light_Direction False A B)"
| "early_cut _ _ = None"

fun double_until where
  "double_until T attempt 0 b=(None,b,0)"
| "double_until T attempt (Suc k) b=(case attempt b of Some r \<Rightarrow> (Some r,b,2*b)
    | None \<Rightarrow> (case double_until T attempt k (min (2*b) T) of (a,last_budget,spent) \<Rightarrow> (a,last_budget,2*b+spent)))"

locale center_doubling =
  fixes T :: nat and g :: "bool\<Rightarrow>nat\<Rightarrow>'v direction_result" and vol :: "'v set\<Rightarrow>nat"
  assumes positive: "0<T" and at_cap: "\<And>out. g out T\<noteq>More_Points"
    and stable: "\<And>out b z. g out b=z \<Longrightarrow> z\<noteq>More_Points \<Longrightarrow> g out T=z"
    and insufficient: "\<And>out b A B. g out b=More_Points \<Longrightarrow> g out T=Cut_Ball A B \<Longrightarrow> b<vol B"
    and pad: "\<And>out A B. g out T=Cut_Ball A B \<Longrightarrow> 1\<le>vol B"
begin

abbreviation "result b \<equiv> early_cut (g True b) (g False b)"

definition run where "run = double_until T result"

lemma run_eqs[simp]:
  "run 0 b=(None,b,0)"
  "run (Suc k) b=(case result b of Some r \<Rightarrow> (Some r,b,2*b)
    | None \<Rightarrow> (case run k (min (2*b) T) of (a,last_budget,spent) \<Rightarrow> (a,last_budget,2*b+spent)))"
  by (simp_all only: run_def double_until.simps)

lemma capped: "result T\<noteq>None" using at_cap[of True] at_cap[of False] by (cases "g True T"; cases "g False T") auto

lemma valid_answer:
  "result b=Some(Heavy_Directions) \<Longrightarrow> g True T=Large_Ball \<and> g False T=Large_Ball"
  "result b=Some(Light_Direction out A B) \<Longrightarrow> g out T=Cut_Ball A B"
  using stable[where b=b] by (cases "g True b"; cases "g False b"; auto)+

lemma earlier_budget:
  assumes miss: "result b=None" and win: "g out T=Cut_Ball A B"
  shows "b<vol B"
proof -
  have "g out b=More_Points" using stable[where b=b] miss win by (cases out; cases "g True b"; cases "g False b"; auto)
  then show ?thesis by (rule insufficient[OF _ win])
qed

lemma run_post:
  assumes b: "1\<le>b" "b\<le>T" "T\<le>b*2^k"
  shows "\<exists>r last_budget spent. run (Suc k) b=(Some r,last_budget,spent) \<and> result last_budget=Some r \<and> last_budget\<le>T \<and>
    spent+2*b\<le>6*last_budget \<and> (\<forall>out A B. r=Light_Direction out A B \<longrightarrow> last_budget\<le>max b (2*vol B))"
  using b
proof (induction k arbitrary: b)
  case 0
  have eq: "b=T" using "0.prems" by simp
  obtain r where r: "result b=Some r" using capped eq by (cases "result b") auto
  show ?case by (intro exI[of _ r] exI[of _ b] exI[of _ "2*b"]) (use r eq in auto)
next
  case (Suc k)
  show ?case
  proof (cases "result b")
    case (Some r) then show ?thesis by (intro exI[of _ r] exI[of _ b] exI[of _ "2*b"]) (use Suc.prems in auto)
  next
    case None
    have lt: "b<T" using None capped Suc.prems(2) by (cases "b=T") auto
    let ?b="min (2*b) T"
    have budget: "T\<le>?b*2^k" using Suc.prems(3) by (cases "T\<le>2*b") (simp_all add: min_absorb1 min_absorb2 algebra_simps)
    obtain r last_budget spent where rec: "run (Suc k) ?b=(Some r,last_budget,spent)" and hit: "result last_budget=Some r" "last_budget\<le>T"
      and bound: "spent+2*?b\<le>6*last_budget"
      and max: "\<forall>out A B. r=Light_Direction out A B \<longrightarrow> last_budget\<le>max ?b (2*vol B)"
      using Suc.IH[OF _ _ budget] Suc.prems(1) positive by auto
    have shrink: "last_budget\<le>2*vol B" if r: "r=Light_Direction out A B" for out A B
    proof -
      have w: "g out T=Cut_Ball A B" using valid_answer(2)[of last_budget out A B] hit(1) r by simp
      have p: "b<vol B" by (rule earlier_budget[OF None w])
      show ?thesis using max[rule_format, OF r] p by simp
    qed
    have total: "(2*b+spent)+2*b\<le>6*last_budget"
    proof (cases "2*b\<le>T")
      case True then show ?thesis using bound by (simp add: min_absorb1 algebra_simps)
    next
      case False
      have at: "?b=T" using False by simp
      obtain u where rt: "result T=Some u" using capped by (cases "result T") auto
      have last_budget: "last_budget=T" "spent=2*T" using rec by (simp_all add: at rt)
      show ?thesis using lt last_budget by arith
    qed
    show ?thesis by (intro exI[of _ r] exI[of _ last_budget] exI[of _ "2*b+spent"])
      (use rec None hit total shrink in auto)
  qed
qed

theorem budgeted_center:
  "\<exists>r last_budget spent. run (Suc(bits T)) 1=(Some r,last_budget,spent) \<and> result last_budget=Some r \<and>
    spent\<le>6*T \<and> (\<forall>out A B. r=Light_Direction out A B \<longrightarrow> spent\<le>12*vol B)"
proof -
  obtain r last_budget spent where run: "run (Suc(bits T)) 1=(Some r,last_budget,spent)" and hit: "result last_budget=Some r" "last_budget\<le>T"
    and a: "spent+2*1\<le>6*last_budget" and m: "\<forall>out A B. r=Light_Direction out A B \<longrightarrow> last_budget\<le>max 1 (2*vol B)"
    using run_post[where b=1 and k="bits T"] positive less_two_power_bits[of T] by auto
  have light: "spent\<le>12*vol B" if r: "r=Light_Direction out A B" for out A B
  proof -
    have "1\<le>vol B" using pad[of out A B] valid_answer(2)[of last_budget out A B] hit(1) r by simp
    then show ?thesis using m[rule_format, OF r] a by arith
  qed
  show ?thesis using run hit a light by (intro exI[of _ r] exI[of _ last_budget] exI[of _ spent]) auto
qed

end

end
