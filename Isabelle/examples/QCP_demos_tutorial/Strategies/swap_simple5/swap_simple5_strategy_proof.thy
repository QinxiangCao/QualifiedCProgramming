theory swap_simple5_strategy_proof
  imports swap_simple5_strategy_goal

  swap_simple5_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: swap_simple5_strategy_goal.swap_simple5_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_swap_simple5_strategy0 [swap_simple5_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple5_strategy0"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding swap_simple5_lib.QCP32BE_Operations.store_int_pair_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_y_only_def
    apply (simp add: DerivedNamesSig.truep_def DerivedNamesSig.andp_def
        DerivedPred_Operations_Internal.poly_store_def sep_emp_left__field_extraction[OF PR]
        DerivedNamesSig.derivable1_def)
    apply (intro allI impI)
    apply (rule subsetD[OF extract_value__field_extraction[OF PR, unfolded DerivedNamesSig.andp_def]])
    by assumption
qed

lemma proof_of_swap_simple5_strategy1 [swap_simple5_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple5_strategy1"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding swap_simple5_lib.QCP32BE_Operations.store_int_pair_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_x_only_def
    apply (simp add: DerivedNamesSig.truep_def DerivedNamesSig.andp_def
        DerivedPred_Operations_Internal.poly_store_def sep_emp_left__field_extraction[OF PR]
        DerivedNamesSig.derivable1_def)
    apply (intro allI impI)
    apply (rule subsetD[OF extract_value_rev__field_extraction[OF PR, unfolded DerivedNamesSig.andp_def]])
    by assumption
qed

lemma proof_of_swap_simple5_strategy2 [swap_simple5_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple5_strategy2"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding swap_simple5_lib.QCP32BE_Operations.store_int_pair_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_y_only_def
    apply (simp add: DerivedNamesSig.truep_def DerivedNamesSig.andp_def
        CommonAssertion.DerivedPred_Operations_Internal.poly_store_def CommonAssertion.SimpleC_Arch_Operations.poly_undef_store_def
        sep_emp_left__field_extraction[OF PR] DerivedNamesSig.derivable1_def)
    apply (intro allI impI)
    apply (erule rev_subsetD)
    apply (rule extract_undef__field_extraction[OF PR])
    by (simp add: subset_iff rules.store_int_undef_store_int[unfolded DerivedNamesSig.derivable1_def])
qed

lemma proof_of_swap_simple5_strategy3 [swap_simple5_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple5_strategy3"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding swap_simple5_lib.QCP32BE_Operations.store_int_pair_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_x_only_def
    apply (simp add: DerivedNamesSig.truep_def DerivedNamesSig.andp_def
        CommonAssertion.DerivedPred_Operations_Internal.poly_store_def CommonAssertion.SimpleC_Arch_Operations.poly_undef_store_def
        sep_emp_left__field_extraction[OF PR] DerivedNamesSig.derivable1_def)
    apply (intro allI impI)
    apply (erule rev_subsetD)
    apply (rule extract_undef_rev__field_extraction[OF PR])
    by (simp add: subset_iff rules.store_int_undef_store_int[unfolded DerivedNamesSig.derivable1_def])
qed

lemma proof_of_swap_simple5_strategy4 [swap_simple5_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple5_strategy4"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding swap_simple5_lib.QCP32BE_Operations.store_int_pair_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_x_only_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_y_only_def
    by (simp add: CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
        DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        wand_unit__pair_reassembly[OF PR]
        sep_unit_left__pair_reassembly[OF PR]
        sep_unit_right__pair_reassembly[OF PR]
        sep_comm__pair_reassembly[OF PR]
        DerivedNamesSig.derivable1_def)
qed

lemma proof_of_swap_simple5_strategy5 [swap_simple5_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple5_strategy5"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding swap_simple5_lib.QCP32BE_Operations.store_int_pair_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_x_only_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_y_only_def
    by (simp add: CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
        DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        wand_unit__pair_reassembly[OF PR]
        sep_unit_left__pair_reassembly[OF PR]
        sep_unit_right__pair_reassembly[OF PR]
        sep_comm__pair_reassembly[OF PR]
        DerivedNamesSig.derivable1_def)
qed

lemma proof_of_swap_simple5_strategy6 [swap_simple5_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple5_strategy6"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding swap_simple5_lib.QCP32BE_Operations.store_int_pair_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_x_only_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_y_only_def
    by (simp add: CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
        DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        wand_unit__pair_reassembly[OF PR]
        sep_unit_left__pair_reassembly[OF PR]
        sep_unit_right__pair_reassembly[OF PR]
        sep_comm__pair_reassembly[OF PR]
        DerivedNamesSig.derivable1_def)
qed

lemma proof_of_swap_simple5_strategy7 [swap_simple5_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.swap_simple5_strategy7"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding swap_simple5_lib.QCP32BE_Operations.store_int_pair_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_x_only_def
      swap_simple5_lib.QCP32BE_Operations.store_int_pair_y_only_def
    by (simp add: CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
        DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        wand_unit__pair_reassembly[OF PR]
        sep_unit_left__pair_reassembly[OF PR]
        sep_unit_right__pair_reassembly[OF PR]
        sep_comm__pair_reassembly[OF PR]
        DerivedNamesSig.derivable1_def)
qed

end

end
