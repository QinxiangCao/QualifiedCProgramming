theory swap_simple3_strategy_proof
  imports swap_simple3_strategy_goal

  swap_simple3_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: swap_simple3_strategy_goal.swap_simple3_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_swap_simple3_strategy0 [swap_simple3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple3_strategy0"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit" by unfold_locales
  show ?thesis
    unfolding swap_simple3_lib.QCP32BE_Operations.store_int_pair_def
      DerivedPred_Operations_Internal.poly_store_def
    by (simp add: true_left__pair_rules sep_unit__pair_rules[OF PR]
        DerivedNamesSig.derivable1_def;
        intro allI impI; erule subsetD[OF extract_value__pair_rules[OF PR]])
qed

lemma proof_of_swap_simple3_strategy1 [swap_simple3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple3_strategy1"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit" by unfold_locales
  show ?thesis
    unfolding swap_simple3_lib.QCP32BE_Operations.store_int_pair_def
      DerivedPred_Operations_Internal.poly_store_def
    apply (simp add: true_left__pair_rules sep_unit__pair_rules[OF PR]
        DerivedNamesSig.derivable1_def)
    apply (intro allI impI)
    apply (rule subsetD[OF extract_value__pair_rules[OF PR]])
    by (subst sep_swap__pair_rules[OF PR]; assumption)
qed

lemma proof_of_swap_simple3_strategy2 [swap_simple3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple3_strategy2"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit" by unfold_locales
  show ?thesis
    unfolding swap_simple3_lib.QCP32BE_Operations.store_int_pair_def
      DerivedPred_Operations_Internal.poly_store_def SimpleC_Arch_Operations.poly_undef_store_def
    apply (simp add: true_left__pair_rules sep_unit__pair_rules[OF PR]
        DerivedNamesSig.derivable1_def)
    apply (intro allI impI)
    apply (rule subsetD[OF extract_undef__pair_rules[OF PR]])
     apply (simp only: subset_iff; rule rules.store_int_undef_store_int[unfolded DerivedNamesSig.derivable1_def])
    by assumption
qed

lemma proof_of_swap_simple3_strategy3 [swap_simple3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple3_strategy3"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit" by unfold_locales
  show ?thesis
    unfolding swap_simple3_lib.QCP32BE_Operations.store_int_pair_def
      DerivedPred_Operations_Internal.poly_store_def SimpleC_Arch_Operations.poly_undef_store_def
    apply (simp add: true_left__pair_rules sep_unit__pair_rules[OF PR]
        DerivedNamesSig.derivable1_def)
    apply (intro allI impI)
    apply (rule subsetD[OF extract_undef__pair_rules[OF PR]])
     apply (simp only: subset_iff; rule rules.store_int_undef_store_int[unfolded DerivedNamesSig.derivable1_def])
    by (subst sep_swap__pair_rules[OF PR]; assumption)
qed

lemma proof_of_swap_simple3_strategy4 [swap_simple3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple3_strategy4"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit" by unfold_locales
  show ?thesis
    unfolding swap_simple3_lib.QCP32BE_Operations.store_int_pair_def
      DerivedPred_Operations_Internal.poly_store_def
    by (simp add: true_left__pair_rules sep_unit__pair_rules[OF PR];
        intro allI; rule append_identity_wand__pair_rules[OF PR])
qed

end

end
