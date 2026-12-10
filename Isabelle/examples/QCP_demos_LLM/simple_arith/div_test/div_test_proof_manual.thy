theory div_test_proof_manual
  imports div_test_goal div_test_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: div_test_goal.div_test_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_div_test_return_wit_1_split_goal_1: "vc.div_test_return_wit_1_split_goal_1"
  unfolding div_test_lib.Pos_Div_def
  by simp

lemma proof_of_div_test_return_wit_2_split_goal_1: "vc.div_test_return_wit_2_split_goal_1"
  unfolding div_test_lib.Pos_Div_def
  by simp

lemma proof_of_div_test_return_wit_3_split_goal_1: "vc.div_test_return_wit_3_split_goal_1"
  unfolding div_test_lib.Pos_Div_def
  by simp

lemma proof_of_div_test_return_wit_1 [div_test_goal_vc_proofs]: "vc.div_test_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c
  proof -
    have eq: "zquot (a * b) c = Pos_Div (a * b) c 0"
      using proof_of_div_test_return_wit_1_split_goal_1[rule_format, OF H]
      by assumption
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def
      using eq by blast
  qed
  done

lemma proof_of_div_test_return_wit_2 [div_test_goal_vc_proofs]: "vc.div_test_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c
  proof -
    have eq: "0 = Pos_Div (a * b) c 0"
      using proof_of_div_test_return_wit_2_split_goal_1[rule_format, OF H]
      by assumption
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def
      using eq by blast
  qed
  done

lemma proof_of_div_test_return_wit_3 [div_test_goal_vc_proofs]: "vc.div_test_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for a b c
  proof -
    have eq: "0 = Pos_Div (a * b) 0 0"
      using proof_of_div_test_return_wit_3_split_goal_1[rule_format, OF H]
      by assumption
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def
      using eq by blast
  qed
  done

end

end
