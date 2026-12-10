theory P006_867A_between_the_offices_proof_manual
  imports P006_867A_between_the_offices_goal P006_867A_between_the_offices_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P006_867A_between_the_offices_goal.P006_867A_between_the_offices_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (auto simp: Znth_def Zlength_def nth_append nat_less_iff)

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  by (auto simp: Znth_def Zlength_def nth_append nat_less_iff)

lemma proof_of_solver_entail_wit_1 [P006_867A_between_the_offices_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for days n
  proof -
    have last_eq: "Znth (n - 1) days 0 = Znth (n - 1) (days @ [0]) 0"
      using proof_of_solver_entail_wit_1_split_goal_1[THEN spec, of days, THEN spec, of n]
      H by blast
    have first_eq: "Znth 0 days 0 = Znth 0 (days @ [0]) 0"
      using proof_of_solver_entail_wit_1_split_goal_2[THEN spec, of days, THEN spec, of n]
      H by blast
    show ?thesis
      using last_eq first_eq
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P006_867A_between_the_offices_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for days s n
  proof -
    have L: "2 \<le> Zlength days" using H(4,5) by linarith
    have A: "\<forall>i. 0 \<le> i \<and> i < Zlength days \<longrightarrow> Znth i days 0 = 83 \<or> Znth i days 0 = 70"
      using H(4,7) by simp
    have F: "Znth 0 days 0 \<noteq> 83" using H(1,2) by simp
    note B = transition_count_balance_by_endpoints__endpoint_verdicts[OF L A]
    have C: "TransitionCount days 83 70 \<le> TransitionCount days 70 83"
      using B F by (cases "Znth (Zlength days - 1) days 0 = 83"; simp; linarith)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=False])
      using C by (simp only: Spec_def VerdictCode_def HOL.simp_thms)
  qed
  done

lemma proof_of_solver_return_wit_2 [P006_867A_between_the_offices_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for days s n
  proof -
    have L: "2 \<le> Zlength days" using H(5,6) by linarith
    have A: "\<forall>i. 0 \<le> i \<and> i < Zlength days \<longrightarrow> Znth i days 0 = 83 \<or> Znth i days 0 = 70"
      using H(5,8) by simp
    have F: "Znth 0 days 0 = 83" using H(2,3) by simp
    have T: "Znth (Zlength days - 1) days 0 = 70" using H(1,4,5) by simp
    note B = transition_count_balance_by_endpoints__endpoint_verdicts[OF L A]
    have C: "TransitionCount days 83 70 > TransitionCount days 70 83"
      using B F T by (simp; linarith)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=True])
      using C by (simp only: Spec_def VerdictCode_def HOL.simp_thms)
  qed
  done

lemma proof_of_solver_return_wit_3 [P006_867A_between_the_offices_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for days s n
  proof -
    have L: "2 \<le> Zlength days" using H(5,6) by linarith
    have A: "\<forall>i. 0 \<le> i \<and> i < Zlength days \<longrightarrow> Znth i days 0 = 83 \<or> Znth i days 0 = 70"
      using H(5,8) by simp
    have F: "Znth 0 days 0 = 83" using H(2,3) by simp
    have N: "Znth (Zlength days - 1) days 0 \<noteq> 70" using H(1,4,5) by simp
    have I: "0 \<le> Zlength days - 1 \<and> Zlength days - 1 < Zlength days" using L by linarith
    have T: "Znth (Zlength days - 1) days 0 = 83" using A[rule_format, OF I] N by simp
    note B = transition_count_balance_by_endpoints__endpoint_verdicts[OF L A]
    have C: "TransitionCount days 83 70 \<le> TransitionCount days 70 83"
      using B F T by (simp; linarith)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=False])
      using C by (simp only: Spec_def VerdictCode_def HOL.simp_thms)
  qed
  done

end

end
