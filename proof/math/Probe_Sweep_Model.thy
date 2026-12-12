section \<open>Alternating edge sweeps on signed labels\<close>
theory Probe_Sweep_Model
  imports Scan_Model
begin

type_synonym probe_labels = "int option list"

definition probe_relax :: "arc \<Rightarrow> probe_labels \<Rightarrow> (probe_labels \<times> bool) option" where
  "probe_relax e ds = (case e of (u,v,w) \<Rightarrow> (case ds ! u of None \<Rightarrow> Some (ds,False)
   | Some d \<Rightarrow> let z = d+w in if \<not> fits_signed_64_bits z then None
      else if (case ds ! v of None \<Rightarrow> True | Some old \<Rightarrow> z < old)
           then Some (ds[v := Some z],True) else Some (ds,False)))"

fun probe_sweep where
  "probe_sweep [] ds = Some (ds,False)"
| "probe_sweep (e#es) ds = (case probe_relax e ds of None \<Rightarrow> None | Some (ds',ch) \<Rightarrow>
       map_option (\<lambda>(out,ch'). (out,ch \<or> ch')) (probe_sweep es ds'))"

definition probe_feasible where
  "probe_feasible ds e \<longleftrightarrow> (case e of (u,v,w) \<Rightarrow> \<forall>d. ds ! u = Some d \<longrightarrow>
                          (\<exists>b. ds ! v = Some b \<and> b \<le> d+w))"

lemma probe_unchanged:
  "probe_sweep xs ds = Some (out,False) \<Longrightarrow> out = ds \<and> (\<forall>e\<in>set xs. probe_feasible ds e)"
proof (induction xs arbitrary: ds)
  case Nil then show ?case by simp
next
  case (Cons e xs)
  obtain u v w where e: "e = (u,v,w)" by (cases e)
  obtain ds' where a: "probe_relax e ds = Some (ds', False)" "probe_sweep xs ds' = Some (out,False)"
    using Cons.prems by (auto split: option.splits prod.splits)
  have "ds' = ds \<and> probe_feasible ds e" using a(1)
    by (auto simp: probe_relax_def probe_feasible_def e Let_def split: option.splits if_splits)
  then show ?case using Cons.IH[OF a(2)] by simp
qed

fun probe_passes where
  "probe_passes [] ds = None"
| "probe_passes (xs#xss) ds = (case probe_sweep xs ds of None \<Rightarrow> None
    | Some (out,ch) \<Rightarrow> if ch then probe_passes xss out else Some (Distances out))"

definition dense_attempt where
  "dense_attempt n es source = (if n-1 \<le> length es then
      probe_passes [es,rev es,es] ((replicate n None)[source := Some 0]) else None)"

end
