theory P012_1139B_chocolates_proof_manual
  imports P012_1139B_chocolates_goal P012_1139B_chocolates_proof_auto

  P012_1139B_chocolates_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P012_1139B_chocolates_goal.P012_1139B_chocolates_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n
    using suffix_empty__chocolates[of xs0] h(4) by simp
  done

lemma legacy_solver_entail_wit_1_split_goal_2__retired:
  "(\<forall> (values::(int list)) (n_pre::int).
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((1 <= (Znth i values 0)) & ((Znth i values 0) <= 1000000000)))) \<longrightarrow>
      (n_pre = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n_pre)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000))))))"
  by simp

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n i sm pr
  proof -
    have factor: "n-i-1 = 0" using h(1) by linarith
    have upper: "sm \<le> 0" using h(10) factor by simp
    have z: "sm = 0" using h(9) upper by linarith
    have ri: "0 \<le> n-1 \<and> n-1 < n" using h(3) by linarith
    have b: "1 \<le> Znth (n-1) xs0 0 \<and> Znth (n-1) xs0 0 \<le> 1000000000"
      using h(6)[rule_format, OF ri] .
    have hc: "0 \<le> Znth (n-1) xs0 0" using b by linarith
    show ?thesis using suffix_last__chocolates[OF h(3) h(5) hc] z by simp
  qed
  done

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n i sm pr
  proof -
    have ri: "0 \<le> i \<and> i < n" using h(4,10) by simp
    have b: "1 \<le> Znth i xs0 0 \<and> Znth i xs0 0 \<le> 1000000000"
      using h(8)[rule_format, OF ri] .
    show ?thesis using b h(1) by linarith
  qed
  done

lemma proof_of_solver_entail_wit_2_3_split_goal_1: "vc.solver_entail_wit_2_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n i total prev
  proof -
    have ri: "0 \<le> i \<and> i < n" using h(4,10) by simp
    have cb: "1 \<le> Znth i xs0 0 \<and> Znth i xs0 0 \<le> 1000000000"
      using h(8)[rule_format (no_asm), OF ri] .
    have i0: "0 \<le> i" using h(4) .
    have il: "i+1 < Zlength xs0" using h(3,7,10) by linarith
    have pp: "0 \<le> (0::int)" by simp
    have pc: "(0) \<le> Znth i xs0 0" using h(2) cb by linarith
    have po: "(0::int) = 0 \<or> (0 < prev \<and> (0) < prev)" by simp
    have pm: "(0) = Znth i xs0 0 \<or> prev \<le> (0)+1" using h(1) by linarith
    show ?thesis using suffix_step__chocolates[OF i0 il h(15) pp pc po pm] by simp
  qed
  done

lemma proof_of_solver_entail_wit_2_4_split_goal_1: "vc.solver_entail_wit_2_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n i total prev
  proof -
    have ri: "0 \<le> i \<and> i < n" using h(4,10) by simp
    have cb: "1 \<le> Znth i xs0 0 \<and> Znth i xs0 0 \<le> 1000000000"
      using h(8)[rule_format (no_asm), OF ri] .
    have i0: "0 \<le> i" using h(4) .
    have il: "i+1 < Zlength xs0" using h(3,7,10) by linarith
    have pp: "0 \<le> (Znth i xs0 0)" using h(1,13) by linarith
    have pc: "(Znth i xs0 0) \<le> Znth i xs0 0" using h(2) cb by linarith
    have po: "(Znth i xs0 0) = 0 \<or> (0 < prev \<and> (Znth i xs0 0) < prev)" using h(1,2,13) cb by linarith
    have pm: "(Znth i xs0 0) = Znth i xs0 0 \<or> prev \<le> (Znth i xs0 0)+1" using h(1) by linarith
    show ?thesis using suffix_step__chocolates[OF i0 il h(15) pp pc po pm] by simp
  qed
  done

lemma proof_of_solver_entail_wit_2_5_split_goal_1: "vc.solver_entail_wit_2_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n i total prev
  proof -
    have ri: "0 \<le> i \<and> i < n" using h(4,10) by simp
    have cb: "1 \<le> Znth i xs0 0 \<and> Znth i xs0 0 \<le> 1000000000"
      using h(8)[rule_format (no_asm), OF ri] .
    have i0: "0 \<le> i" using h(4) .
    have il: "i+1 < Zlength xs0" using h(3,7,10) by linarith
    have pp: "0 \<le> (prev-1)" using h(1,13) by linarith
    have pc: "(prev-1) \<le> Znth i xs0 0" using h(2) cb by linarith
    have po: "(prev-1) = 0 \<or> (0 < prev \<and> (prev-1) < prev)" using h(1,2,13) cb by linarith
    have pm: "(prev-1) = Znth i xs0 0 \<or> prev \<le> (prev-1)+1" using h(1) by linarith
    show ?thesis using suffix_step__chocolates[OF i0 il h(15) pp pc po pm] by simp
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 n i sm pr
  proof -
    have ii: "i = -1" using h(1,6) by linarith
    have hs: "SuffixDominantState xs0 0 sm pr" using h(12) ii by simp
    show ?thesis using suffix_dominant_state_to_spec__final_result[rule_format (no_asm), OF hs] .
  qed
  done

lemma proof_of_solver_entail_wit_1 [P012_1139B_chocolates_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S1
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P012_1139B_chocolates_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs0 n i sm pr
  proof -
    have hs: "SuffixDominantState xs0 (((n-1)-1)+1) (sm+Znth (n-1) xs0 0) (Znth (n-1) xs0 0)"
      using proof_of_solver_entail_wit_2_1_split_goal_1[rule_format (no_asm), OF h] .
    show ?thesis using hs by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P012_1139B_chocolates_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs0 n i sm pr
  proof -
    have hs: "SuffixDominantState xs0 ((i-1)+1) (sm+0) 0"
      using proof_of_solver_entail_wit_2_2_split_goal_1[rule_format (no_asm), OF h] .
    show ?thesis using hs by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_3 [P012_1139B_chocolates_goal_vc_proofs]: "vc.solver_entail_wit_2_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note split = proof_of_solver_entail_wit_2_3_split_goal_1[rule_format (no_asm)]
    note pure = split[OF h(1) h(2) h(3) h(4) h(5) h(6) h(7) h(8) h(9) h(10) h(11) h(12) h(13) h(14) h(15)]
    show ?thesis using pure
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_entail_wit_2_4 [P012_1139B_chocolates_goal_vc_proofs]: "vc.solver_entail_wit_2_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note split = proof_of_solver_entail_wit_2_4_split_goal_1[rule_format (no_asm)]
    note pure = split[OF h(1) h(2) h(3) h(4) h(5) h(6) h(7) h(8) h(9) h(10) h(11) h(12) h(13) h(14) h(15)]
    show ?thesis using pure
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_entail_wit_2_5 [P012_1139B_chocolates_goal_vc_proofs]: "vc.solver_entail_wit_2_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note split = proof_of_solver_entail_wit_2_5_split_goal_1[rule_format (no_asm)]
    note pure = split[OF h(1) h(2) h(3) h(4) h(5) h(6) h(7) h(8) h(9) h(10) h(11) h(12) h(13) h(14) h(15)]
    show ?thesis using pure
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P012_1139B_chocolates_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs0 n i sm pr
  proof -
    have hs: "Spec xs0 sm"
      using proof_of_solver_return_wit_1_split_goal_1[rule_format (no_asm), OF h] .
    show ?thesis using hs by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
