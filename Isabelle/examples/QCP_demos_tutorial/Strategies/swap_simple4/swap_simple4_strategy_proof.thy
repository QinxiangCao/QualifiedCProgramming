theory swap_simple4_strategy_proof
  imports swap_simple4_strategy_goal

  swap_simple4_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: swap_simple4_strategy_goal.swap_simple4_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_swap_simple4_strategy0 [swap_simple4_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple4_strategy0"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    apply (intro allI)
    unfolding true_and__pair_unfold_fold emp_left__pair_unfold_fold[OF PR]
    apply (rule append_identity_wand__pair_unfold_fold[OF PR])
    unfolding swap_simple4_lib.QCP32BE_Operations.store_int_pair_def
      CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
    by simp
qed

lemma proof_of_swap_simple4_strategy1 [swap_simple4_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple4_strategy1"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    apply (intro allI)
    unfolding true_and__pair_unfold_fold emp_left__pair_unfold_fold[OF PR]
    apply (rule append_identity_wand__pair_unfold_fold[OF PR])
    unfolding swap_simple4_lib.QCP32BE_Operations.store_int_pair_def
      CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
    by simp
qed

end

end
