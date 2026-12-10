theory pos_int_pair_strategy_proof
  imports pos_int_pair_strategy_goal

  pos_int_pair_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: pos_int_pair_strategy_goal.pos_int_pair_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_pos_int_pair_strategy0 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy0"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
      (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
        FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  show ?thesis
    unfolding
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_y_only_def
      DerivedPred_Operations_Internal.poly_store_def SimpleC_Arch_Operations.poly_undef_store_def
    apply (simp add: true_and__field_rules
        emp_left__field_rules[OF PR] pure_pair__field_rules
        Interface.DerivedNamesSig.derivable1_def)
    by (intro allI impI; erule subsetD[OF extract_value__field_rules[OF PR]])
qed

lemma proof_of_pos_int_pair_strategy1 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy1"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
      (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
        FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  show ?thesis
    unfolding
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_x_only_def
      DerivedPred_Operations_Internal.poly_store_def SimpleC_Arch_Operations.poly_undef_store_def
    by (simp add: true_and__field_rules
        emp_left__field_rules[OF PR] pure_pair__field_rules
        Interface.DerivedNamesSig.derivable1_def;
        intro allI impI; erule subsetD[OF extract_value_right__field_rules[OF PR]])
qed

lemma proof_of_pos_int_pair_strategy2 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy2"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
      (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
        FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  show ?thesis
    unfolding
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_y_only_def
      DerivedPred_Operations_Internal.poly_store_def SimpleC_Arch_Operations.poly_undef_store_def
    by (simp add: true_and__field_rules
        emp_left__field_rules[OF PR] pure_pair__field_rules
        Interface.DerivedNamesSig.derivable1_def;
        intro allI impI; rule subsetD[OF extract_undef__field_rules[OF PR]]; (assumption | simp only: subset_iff; rule rules.store_int_undef_store_int[unfolded Interface.DerivedNamesSig.derivable1_def]))
qed

lemma proof_of_pos_int_pair_strategy3 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy3"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
      (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
        FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  show ?thesis
    unfolding
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_x_only_def
      DerivedPred_Operations_Internal.poly_store_def SimpleC_Arch_Operations.poly_undef_store_def
    by (simp add: true_and__field_rules
        emp_left__field_rules[OF PR] pure_pair__field_rules
        Interface.DerivedNamesSig.derivable1_def;
        intro allI impI; rule subsetD[OF extract_undef_right__field_rules[OF PR]]; (assumption | simp only: subset_iff; rule rules.store_int_undef_store_int[unfolded Interface.DerivedNamesSig.derivable1_def]))
qed

lemma proof_of_pos_int_pair_strategy4 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy4"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    apply (intro allI)
    apply (simp only: true_and__field_rules)
    apply (rule append_identity_wand__field_rules[OF PR])
    unfolding pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_y_only_def
    apply (simp only: pure_and__field_rules emp_left__field_rules[OF PR]
      sep_guard_right__field_rules)
    unfolding DerivedPred_Operations_Internal.poly_store_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by auto
qed

lemma proof_of_pos_int_pair_strategy6 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy6"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    apply (intro allI)
    apply (simp only: true_and__field_rules)
    apply (rule append_identity_wand__field_rules[OF PR])
    unfolding pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_x_only_def
    apply (simp only: pure_and__field_rules emp_left__field_rules[OF PR]
      sep_guard_right__field_rules)
    apply (subst sep_swap__field_rules[OF PR])
    unfolding DerivedPred_Operations_Internal.poly_store_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by auto
qed

lemma proof_of_pos_int_pair_strategy8 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy8"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    apply (intro allI)
    apply (simp only: true_left__bounds)
    apply (rule append_identity_wand__bounds[OF PR])
    unfolding pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
    apply (simp only: sep_unit__bounds[OF PR])
    unfolding DerivedPred_Operations_Internal.poly_store_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    by auto
qed

lemma proof_of_pos_int_pair_strategy9 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy9"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    apply (intro allI)
    apply (simp only: true_left__bounds)
    apply (rule append_identity_wand__bounds[OF PR])
    unfolding pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
    apply (simp only: sep_unit__bounds[OF PR])
    unfolding DerivedPred_Operations_Internal.poly_store_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    by auto
qed

lemma proof_of_pos_int_pair_strategy10 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy10"
  apply (intro allI)
  apply (rule pure_frame__bounds)
   apply unfold_locales
  unfolding pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by (auto split: if_splits)

lemma proof_of_pos_int_pair_strategy11 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy11"
  apply (intro allI)
  apply (rule pure_frame__bounds)
   apply unfold_locales
  unfolding pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by (auto split: if_splits)

lemma proof_of_pos_int_pair_strategy12 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy12"
  apply (intro allI)
  apply (rule pure_frame__bounds)
   apply unfold_locales
  unfolding pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    DerivedNamesSig.sepcon_def DerivedPred_Operations_Internal.store_int_def
  by (auto simp: Int.max_signed_def Int.half_modulus_def Int.modulus_def split: if_splits)

lemma proof_of_pos_int_pair_strategy13 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy13"
  apply (intro allI)
  apply (rule pure_frame__bounds)
   apply unfold_locales
  unfolding pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    DerivedNamesSig.sepcon_def DerivedPred_Operations_Internal.store_int_def
  by (auto simp: Int.max_signed_def Int.half_modulus_def Int.modulus_def split: if_splits)

lemma proof_of_pos_int_pair_strategy5 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy5"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_y_only_def
      CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
    unfolding Interface.DerivedNamesSig.derivable1_def
      Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
      Interface.DerivedNamesSig.truep_def
    by (simp add: emp_left__field_rules[OF PR] emp_right__field_rules[OF PR]
      wand_emp__field_rules[OF PR] sep_guard_set__field_rules sep_empty__field_rules)
qed

lemma proof_of_pos_int_pair_strategy7 [pos_int_pair_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.pos_int_pair_strategy7"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_def
      pos_int_pair_lib.QCP32BE_Operations.store_pos_int_pair_x_only_def
      CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
    unfolding Interface.DerivedNamesSig.derivable1_def
      Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
      Interface.DerivedNamesSig.truep_def
    by (simp add: emp_left__field_rules[OF PR] emp_right__field_rules[OF PR]
      wand_emp__field_rules[OF PR] sep_guard_set__field_rules
      sep_swap__field_rules[OF PR] sep_empty__field_rules)
qed

end

end
