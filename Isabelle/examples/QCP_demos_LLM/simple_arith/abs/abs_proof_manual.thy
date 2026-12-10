theory abs_proof_manual
  imports abs_goal abs_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: abs_goal.abs_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_abs_return_wit_1_split_goal_1: "vc.abs_return_wit_1_split_goal_1"
  by (auto simp: abs_of_nonneg)

lemma proof_of_abs_return_wit_2_split_goal_1: "vc.abs_return_wit_2_split_goal_1"
  by (auto simp: abs_of_neg)

lemma proof_of_abs_return_wit_1 [abs_goal_vc_proofs]: "vc.abs_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x_pre
    using proof_of_abs_return_wit_1_split_goal_1[rule_format, OF h]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    by blast
  done

lemma proof_of_abs_return_wit_2 [abs_goal_vc_proofs]: "vc.abs_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for x_pre
    using proof_of_abs_return_wit_2_split_goal_1[rule_format, OF h]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    by blast
  done

end

end
