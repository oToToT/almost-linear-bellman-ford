section \<open>A common recursion interface for both computed staged outcomes\<close>
theory Computed_Plan imports Adaptive_Frontier begin

type_synonym priced_children = "(nat set \<times> nat) list \<times> nat"

definition plan_ok where
  "plan_ok L vol X d xs bill \<longleftrightarrow> (\<forall>(B,e)\<in>set xs. B\<subseteq>X \<and> 1\<le>e \<and> e\<le>d \<and>
        (8*vol B\<le>7*vol X \<or> 2*e\<le>d)) \<and>
     vol X\<le>(\<Sum>(B,e)\<leftarrow>xs. vol B) \<and>
     (\<Sum>(B,e)\<leftarrow>xs. Phi L (real(vol B)) (real e))\<le>Phi L (real(vol X)) (real d) \<and>
     real bill\<le>4*real L*real(vol X)+800000*real L*
        (\<Sum>(B,e)\<leftarrow>xs. size_diameter_credit (real(vol X)) (real d) (real(vol B)) (real e))"

context csr_regions
begin

definition stage_plan :: "nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> priced_children" where
  "stage_plan X j Q=(let a=(2::nat)^(2^Suc j); step=next_stage X j;
       search=restart_allowance (attempt_cost X j) a step []*Q + restart_allowance (visits X j) a step []
          + 2*a*G.vol X*Q
    in case run_stages a step [] of None \<Rightarrow> ([],0) | Some(cs,ans) \<Rightarrow>
      (case ans of Add_Center B u b \<Rightarrow> ([],0)
       | Ambient_Heavy u \<Rightarrow> (let bs=outer_pieces X u in
          (map (\<lambda>i. (bs!i,if i=1 then d div 2 else d)) [0..<3],
           search+24576*L*(G.vol X+sum_list(map G.vol bs))))
       | Small_Frontier R ls \<Rightarrow> (frontier_args X j cs ls, search+6400*L*stored_inputs X j cs
          +64 * max(384*L)(25*L*bits(L-1))*(G.vol R+sum_list(map G.vol (map fst ls))))))"

context fixes X :: "nat set" and j Q :: nat
  assumes X: "X\<subseteq>V" "X\<noteq>{}" and stages: "(2::nat)^Suc j\<le>L"
    and large: "16\<le>L" and cut: "(2::nat)^Suc j=stage_cutoff L" and q: "Q^2\<le>L" and scale: "D=d div 32"
begin

abbreviation "csum (xs::(nat set\<times>nat) list) \<equiv> (\<Sum>(B,e)\<leftarrow>xs. size_diameter_credit (G.vol X) d (G.vol B) (real e))"
theorem computed_plan_ok:
  "plan_ok L G.vol X d (fst(stage_plan X j Q)) (snd(stage_plan X j Q))"
proof -
  obtain cs ans where run: "run_stages ((2::nat)^(2^Suc j)) (next_stage X j) []=Some(cs,ans)"
    and valid: "history X j cs" and fin: "final_stage X j cs ans" and cost: "plan_priced X j Q cs ans"
    by (rule priced_driver[OF X stages large cut q scale])
  show ?thesis
  proof (cases ans)
    case (Add_Center B u out)
    have False using fin[unfolded Add_Center] by (simp only: final_stage_def[OF X stages] stage_answer.case)
    then show ?thesis by (rule FalseE)
  next
    case (Ambient_Heavy u)
    let ?bs="outer_pieces X u"
    let ?e="\<lambda>i::nat. if i=1 then d div 2 else d"
    let ?args="map (\<lambda>i. (?bs!i,?e i)) [0..<3]"
    have indices: "[0..<3]=[0,1,2::nat]" by (simp add: numeral_eq_Suc)
    have len: "length ?bs=3" by (simp add: outer_pieces_def Let_def split: prod.splits)
    have seq: "map ((!) ?bs) [0..<3]=?bs" using map_nth[of ?bs] by (simp only: len)
    have geo: "32*D\<le>d" by (simp add: scale)
    note f=completed_heavy[OF X stages geo fin[unfolded Ambient_Heavy]]
    have union: "\<Union>(set ?bs)=X" by (rule adaptive_padded_union[OF f(1)])
    have sub: "?bs!i\<subseteq>X" if "i<3" for i
    proof -
      have "?bs!i\<in>set ?bs" by (rule nth_mem) (simp only: len; fact that)
      then show ?thesis using union by blast
    qed
    have shape: "z\<subseteq>X \<and> 1\<le>e \<and> e\<le>d \<and> (8*G.vol z\<le>7*G.vol X \<or> 2*e\<le>d)"
      if "(z,e)\<in>set ?args" for z e
      using that sub[of 0] sub[of 1] sub[of 2] f(3,4) diam by (auto simp: indices; presburger)
    have vol: "sum ((!) mass)=G.vol" by (rule ext) (simp add: G.vol_def)
    have cover: "G.vol X\<le> sum_list(map G.vol ?bs)"
      using padded_covers_mass[OF f(1) G.finite_sub[OF X(1)], where mass="(!) mass"] by (simp only: vol)
    have sum: "(\<Sum>(B,e)\<leftarrow>?args. G.vol B)=sum_list(map G.vol ?bs)"
      using arg_cong[OF seq, where f="\<lambda>ys. sum_list(map G.vol ys)"] by (simp add: comp_def)
    have plan: "stage_plan X j Q = (?args,search_units X j Q +
      24576*L*(G.vol X+sum_list(map G.vol ?bs)))"
      by (simp only: stage_plan_def Let_def run option.case prod.case Ambient_Heavy stage_answer.case)
    have price: "csum ?args = (\<Sum>i\<leftarrow>[0..<3]. heavy_credit X u i)"
      by (simp add: indices)
    have bill: "real (search_units X j Q+24576*L*(G.vol X+sum_list(map G.vol ?bs)))
       \<le> real L * (800000 * csum ?args)"
      using cost[unfolded Ambient_Heavy] by (simp only: plan_priced_def[OF X stages large cut q scale]
        stage_answer.case price)
    show ?thesis unfolding plan plan_ok_def fst_conv snd_conv
    proof (intro conjI)
      show "\<forall>(B,e)\<in>set ?args. B\<subseteq>X \<and> 1\<le>e \<and> e\<le>d \<and> (8*G.vol B\<le>7*G.vol X \<or> 2*e\<le>d)"
        using shape by blast
      show "G.vol X\<le>(\<Sum>(B,e)\<leftarrow>?args. G.vol B)" by (simp only: sum cover)
      show "(\<Sum>(B,e)\<leftarrow>?args. Phi (real L) (real (G.vol B)) (real e)) \<le> Phi (real L) (real (G.vol X)) (real d)"
        using f(5) by (simp add: indices add.assoc)
      show "real(search_units X j Q+24576*L*(G.vol X+sum_list(map G.vol ?bs)))
            \<le>4*real L*real(G.vol X)+800000*real L*csum ?args"
        by (rule order_trans[OF bill]) (simp add: mult_ac)
    qed
  next
    case (Small_Frontier R ls)
    let ?args="frontier_args X j cs ls"
    note f=small_frontier_children[OF X stages valid fin[unfolded Small_Frontier]]
    have pc: "0\<le>peeled_credit X j cs" "0\<le>leaf_credit X ls"
    proof -
      interpret P: staged_peeling X "(!) mass" E c L D cs center_vertex direction_of by (rule history_peeling[OF X stages valid])
      have nc: "0\<le> size_diameter_credit (G.vol X) d (G.vol B) d" if sub: "B\<subseteq>X" for B
      proof (cases "G.vol B=0")
        case True then show ?thesis by (simp add: size_diameter_credit_def)
      next
        case False
        have le: "G.vol B\<le>G.vol X" by (rule G.vol_mono[OF sub X(1)])
        then have "log 2 (real(G.vol B))\<le>log 2 (real(G.vol X))" using False by simp
        then show ?thesis by (simp add: size_diameter_credit_def)
      qed
      have sub: "B\<subseteq>X" if "(B,e)\<in>set ?args" for B e using bspec[OF f(2) that] by simp
      have pp: "B\<subseteq>X" if "B\<in>set(pads X j cs)" for B
        by (rule sub[of B d]) (use that in \<open>auto simp: frontier_args_def[OF X stages]\<close>)
      have ls: "B\<subseteq>X" if "B\<in>set(map fst ls)" for B using sub that unfolding frontier_args_def[OF X stages] by force
      have eq: "sum ((!) mass)=G.vol" by (rule ext) (simp add: G.vol_def)
      show "0\<le>peeled_credit X j cs" unfolding P.flat_credit eq by (intro sum_list_nonneg; auto; rule nc[OF pp]; assumption)
      have cl: "0\<le> size_diameter_credit (G.vol X) d (G.vol B) d" if "B\<in>set(map fst ls)" for B
        by (rule nc[OF ls[OF that]])
      show "0\<le>leaf_credit X ls"
        by (rule sum_list_nonneg) (simp only: set_map[of _ "map fst ls"]; blast intro: cl)
    qed
    have prices: "26212*peeled_credit X j cs+62258*leaf_credit X ls\<le>800000*csum ?args" using f(4) pc by (simp add: comp_def case_prod_unfold; linarith)
    have p: "real L*(26212*peeled_credit X j cs+62258*leaf_credit X ls)\<le>real L*(800000*csum ?args)"
      by (rule mult_left_mono[OF prices]) simp
    have shape: "\<forall>(B,e)\<in>set ?args. B\<subseteq>X \<and> 1\<le>e \<and> e\<le>d \<and> (8*G.vol B\<le>7*G.vol X \<or> 2*e\<le>d)"
      using f(2) by (auto split: prod.splits; linarith)
    have plan: "stage_plan X j Q = (?args,search_units X j Q + 6400*L*stored_inputs X j cs +
      64 * max (384*L) (25*L*bits(L-1))*(G.vol R+sum_list(map G.vol(map fst ls))))"
      by (simp only: stage_plan_def Let_def run option.case prod.case Small_Frontier stage_answer.case)
    show ?thesis using shape f(1,3) add_right_mono[OF p, of "4*real L*real(G.vol X)"] cost[unfolded Small_Frontier]
      by (simp add: plan plan_ok_def
          plan_priced_def[OF X stages large cut q scale] comp_def case_prod_unfold algebra_simps; linarith)
  qed
qed
end
end
end
