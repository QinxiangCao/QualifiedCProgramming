theory P017_753A_santa_claus_and_candies_proof_manual
  imports P017_753A_santa_claus_and_candies_goal P017_753A_santa_claus_and_candies_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P017_753A_santa_claus_and_candies_goal.P017_753A_santa_claus_and_candies_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_16_split_goal_1: "vc.solver_safety_wit_16_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for n out xs k used i
  proof -
    have E: "i = k" using h(1,11) by linarith
    have P: "CandyPrefix k xs" using h(12) by (simp only: E)
    have R: "Znth (k-1) xs 0 = k"
      by (rule candy_prefix_last_value__arithmetic_and_prefix[OF P h(4)])
    have B: "Znth ((k-1)-0) xs 0 + (n-used) \<le> INT_MAX"
      using h(3,5,7) by (simp only: diff_zero R; linarith)
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_solver_safety_wit_16_split_goal_2: "vc.solver_safety_wit_16_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for n out xs k used i
  proof -
    have E: "i = k" using h(1,11) by linarith
    have P: "CandyPrefix k xs" using h(12) by (simp only: E)
    have R: "Znth (k-1) xs 0 = k"
      by (rule candy_prefix_last_value__arithmetic_and_prefix[OF P h(4)])
    have B: "INT_MIN \<le> Znth ((k-1)-0) xs 0 + (n-used)"
      using h(4,8) by (simp only: diff_zero R; linarith)
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (simp add: P017_753A_santa_claus_and_candies_lib.triangular_def)

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  by (simp add: P017_753A_santa_claus_and_candies_lib.triangular_succ__greedy_finalization)

lemma proof_of_solver_entail_wit_3_split_goal_1: "vc.solver_entail_wit_3_split_goal_1"
  by (simp add: P017_753A_santa_claus_and_candies_lib.CandyPrefix_def Zlength_def)

lemma proof_of_solver_entail_wit_3_split_goal_2: "vc.solver_entail_wit_3_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for n k used
  proof (cases "k = 0")
    case True
    have "used = 0" using h(6) True
      by (simp add: P017_753A_santa_claus_and_candies_lib.triangular_def)
    then show ?thesis using h(1,2) True by linarith
  next
    case False
    then show ?thesis using h(4) by linarith
  qed
  done

lemma proof_of_solver_entail_wit_4_split_goal_1: "vc.solver_entail_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises h
    by (rule candy_prefix_snoc__arithmetic_and_prefix[OF h(12) h(10)])
  done

lemma proof_of_solver_safety_wit_16 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_16"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n out xs k used i
  proof -
    note U = proof_of_solver_safety_wit_16_split_goal_1[rule_format, OF h]
    note L = proof_of_solver_safety_wit_16_split_goal_2[rule_format, OF h]
    show ?thesis using U[where out=out] L[where out=out]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by auto
  qed
  done

lemma proof_of_solver_entail_wit_1 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n
    using proof_of_solver_entail_wit_1_split_goal_1[rule_format, OF h]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def
    by blast
  done

lemma proof_of_solver_entail_wit_2 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n k used
    using proof_of_solver_entail_wit_2_split_goal_1[rule_format, OF h]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def
    by blast
  done

lemma proof_of_solver_entail_wit_3 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n k used
    using proof_of_solver_entail_wit_3_split_goal_1[rule_format, OF h]
      proof_of_solver_entail_wit_3_split_goal_2[rule_format, OF h]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def
    by blast
  done

lemma proof_of_solver_entail_wit_4 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note P = proof_of_solver_entail_wit_4_split_goal_1[rule_format, OF h]
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_entail_wit_5 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_entail_wit_5"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for n out written k used i
  proof -
    have IK: "i = k" using H by linarith
    have K: "1 \<le> k" by (fact H(4))
    have U: "used = P017_753A_santa_claus_and_candies_lib.triangular k" by (fact H(6))
    have N: "used \<le> n" by (fact H(8))
    have NEXT: "n < used + (k+1)" by (fact H(9))
    have P: "P017_753A_santa_claus_and_candies_lib.CandyPrefix k written" using H(12) IK by simp
    let ?out = "replace_Znth (k-1) (Znth (k-1) written 0 + (n-used)) written"
    have PLAN: "P017_753A_santa_claus_and_candies_lib.GreedyCandyPlan n k ?out \<and> P017_753A_santa_claus_and_candies_lib.Spec n ?out"
      using P017_753A_santa_claus_and_candies_lib.greedy_candy_plan_spec__greedy_finalization[OF K U N NEXT P]
      by (simp only: Let_def)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x="?out"])
      using H PLAN IK
      by (simp only: diff_zero IK; blast)
  qed
  done

lemma proof_of_solver_return_wit_1 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for n out xs k used
  proof -
    have L: "Zlength xs = k"
      using H(9) unfolding P017_753A_santa_claus_and_candies_lib.GreedyCandyPlan_def by blast
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x=xs])
      using H L by (simp only: L; blast)
  qed
  done

end

end

