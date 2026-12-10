theory swap_simple2_strategy_proof
  imports swap_simple2_strategy_goal

  swap_simple2_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: swap_simple2_strategy_goal.swap_simple2_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_swap_simple2_strategy0 [swap_simple2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple2_strategy0"
  unfolding swap_simple2_lib.QCP32BE_Operations.store_int_pair_def
  apply (simp add: CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
    DerivedNamesSig.andp_def DerivedNamesSig.truep_def emp_left__pair_projection[OF pair_rules__pair_projection])
  apply (intro allI)
  apply (rule frame_left__pair_projection[OF pair_rules__pair_projection])
  apply (rule value_wand__pair_projection[OF pair_rules__pair_projection, unfolded DerivedNamesSig.andp_def])
  done

lemma proof_of_swap_simple2_strategy1 [swap_simple2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple2_strategy1"
  unfolding swap_simple2_lib.QCP32BE_Operations.store_int_pair_def
  apply (simp add: CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
    DerivedNamesSig.andp_def DerivedNamesSig.truep_def emp_left__pair_projection[OF pair_rules__pair_projection])
  apply (intro allI)
  apply (rule frame_right__pair_projection)
  apply (rule value_wand__pair_projection[OF pair_rules__pair_projection, unfolded DerivedNamesSig.andp_def])
  done

lemma proof_of_swap_simple2_strategy2 [swap_simple2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple2_strategy2"
  unfolding swap_simple2_lib.QCP32BE_Operations.store_int_pair_def
  apply (simp add: CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
    CommonAssertion.SimpleC_Arch_Operations.poly_undef_store_def
    DerivedNamesSig.andp_def DerivedNamesSig.truep_def emp_left__pair_projection[OF pair_rules__pair_projection])
  apply (intro allI)
  apply (rule frame_left__pair_projection[OF pair_rules__pair_projection])
  apply (rule emp_wand__pair_projection[OF pair_rules__pair_projection])
  using rules.store_int_undef_store_int unfolding DerivedNamesSig.derivable1_def
  by blast

lemma proof_of_swap_simple2_strategy3 [swap_simple2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple2_strategy3"
  unfolding swap_simple2_lib.QCP32BE_Operations.store_int_pair_def
  apply (simp add: CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
    CommonAssertion.SimpleC_Arch_Operations.poly_undef_store_def
    DerivedNamesSig.andp_def DerivedNamesSig.truep_def emp_left__pair_projection[OF pair_rules__pair_projection])
  apply (intro allI)
  apply (rule frame_right__pair_projection)
  apply (rule emp_wand__pair_projection[OF pair_rules__pair_projection])
  using rules.store_int_undef_store_int unfolding DerivedNamesSig.derivable1_def
  by blast

end

end
