theory P019_1807G2_subsequence_addition_hard_proof_manual
  imports P019_1807G2_subsequence_addition_hard_goal P019_1807G2_subsequence_addition_hard_proof_auto

  P019_1807G2_subsequence_addition_hard_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P019_1807G2_subsequence_addition_hard_goal.P019_1807G2_subsequence_addition_hard_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for input n xs
  proof -
    have L: "1 \<le> Zlength xs" using H(4,6,7) by linarith
    show ?thesis by (rule initial_prefix__prefix_state[OF L H(1)])
  qed
  done

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for input n xs k
  proof -
    have P: "mset input = mset xs" using H(2) by simp
    have B: "\<forall>i. 0 \<le> i \<and> i < Zlength xs \<longrightarrow> 1 \<le> Znth i xs 0 \<and> Znth i xs 0 \<le> 200000"
      by (rule sorted_index_bounds_from_permutation__prefix_state[OF H(9) P])
    have R: "0 \<le> k \<and> k < Zlength xs" using H(4,10) by simp
    show ?thesis by (rule mp[OF spec[OF B] R])
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for input n xs i total
  proof -
    have I: "i < Zlength xs" using H(2,6) by simp
    show ?thesis by (rule step_prefix__prefix_state[OF H(15) I H(1)])
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n ys i total
  proof -
    have E: "Zlength ys \<le> i" using H(1,5) by linarith
    have A: "SortedAcceptance ys"
      by (rule prefix_state_at_end_sorted_acceptance__decision_results[OF E H(14)])
    have B: "Spec xs 1 \<longleftrightarrow> SortedAcceptance ys"
      using H(8)[unfolded FullDecisionSpecBridge_def, THEN spec[where x=1]] by simp
    show ?thesis using B A by simp
  qed
  done

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n ys i total
  proof -
    have E: "i < Zlength ys" using H(2,6) by linarith
    have A: "\<not> SortedAcceptance ys"
      by (rule prefix_state_violation_not_sorted_acceptance__decision_results[OF E H(15) H(1)])
    have B: "Spec xs 0 \<longleftrightarrow> \<not> SortedAcceptance ys"
      using H(9)[unfolded FullDecisionSpecBridge_def, THEN spec[where x=0]] by simp
    show ?thesis using B A by simp
  qed
  done

lemma proof_of_solver_return_wit_3_split_goal_1: "vc.solver_return_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n ys
  proof -
    have A: "\<not> SortedAcceptance ys"
      using H(1) unfolding SortedAcceptance_def by simp
    have B: "Spec xs 0 \<longleftrightarrow> \<not> SortedAcceptance ys"
      using H(5)[unfolded FullDecisionSpecBridge_def, THEN spec[where x=0]] by simp
    show ?thesis using B A by simp
  qed
  done

lemma proof_of_solver_entail_wit_1 [P019_1807G2_subsequence_addition_hard_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for input n xs
  proof -
    have A: "PrefixAdditionState xs 1 1"
      by (rule proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), OF H])
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 1 \<le> Znth k xs 0 \<and> Znth k xs 0 \<le> 200000"
      apply (intro allI impI)
      apply (rule proof_of_solver_entail_wit_1_split_goal_2[rule_format (no_asm), OF H])
      by assumption
    show ?thesis using A B
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_solver_entail_wit_2 [P019_1807G2_subsequence_addition_hard_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for input n xs i total
  proof -
    have A: "PrefixAdditionState xs (i+1) (total + Znth i xs 0)"
      by (rule proof_of_solver_entail_wit_2_split_goal_1[rule_format (no_asm), OF H])
    show ?thesis using A
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq; simp)
  qed
  done

lemma proof_of_solver_return_wit_1 [P019_1807G2_subsequence_addition_hard_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n ys i total
  proof -
    have S: "Spec xs 1"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format (no_asm), OF H])
    show ?thesis using S
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_2 [P019_1807G2_subsequence_addition_hard_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n ys i total
  proof -
    have S: "Spec xs 0"
      by (rule proof_of_solver_return_wit_2_split_goal_1[rule_format (no_asm), OF H])
    show ?thesis using S
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_3 [P019_1807G2_subsequence_addition_hard_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n ys
  proof -
    have S: "Spec xs 0"
      by (rule proof_of_solver_return_wit_3_split_goal_1[rule_format (no_asm), OF H])
    show ?thesis using S
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end

