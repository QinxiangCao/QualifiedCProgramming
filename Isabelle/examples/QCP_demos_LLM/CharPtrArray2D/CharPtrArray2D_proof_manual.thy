theory CharPtrArray2D_proof_manual
  imports CharPtrArray2D_goal CharPtrArray2D_proof_auto "Strategy_ptr_array2.ptr_array2_strategy_proof"

  CharPtrArray2D_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: CharPtrArray2D_goal.CharPtrArray2D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma selected_size_ptr:
  "sizeof_for_arch CArch.Arch32.ptr_size SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance FET_ptr = 4"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_check_dict_case_safety_wit_39_split_goal_1: "vc.check_dict_case_safety_wit_39_split_goal_1"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(18) H(13) H(14)])
    have bound: "i + 1 \<le> INT_MAX" using row H(12) by linarith
    show ?thesis using bound
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_check_dict_case_safety_wit_39_split_goal_2: "vc.check_dict_case_safety_wit_39_split_goal_2"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    have bound: "INT_MIN \<le> i + 1" using H(11) by linarith
    show ?thesis using bound
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_check_dict_case_safety_wit_41_split_goal_1: "vc.check_dict_case_safety_wit_41_split_goal_1"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(16) H(11) H(12)])
    have bound: "i + 1 \<le> INT_MAX" using row H(10) by linarith
    show ?thesis using bound
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_check_dict_case_safety_wit_41_split_goal_2: "vc.check_dict_case_safety_wit_41_split_goal_2"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    have bound: "INT_MIN \<le> i + 1" using H(9) by linarith
    show ?thesis using bound
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

(* migrated from manual registration
lemma proof_of_check_dict_case_entail_wit_1_split_goal_1: "vc.check_dict_case_entail_wit_1_split_goal_1"
  by (intro allI; intro impI; assumption)
*)

(* migrated from manual registration
lemma proof_of_check_dict_case_entail_wit_1_split_goal_2: "vc.check_dict_case_entail_wit_1_split_goal_2"
  by (intro allI; intro impI; assumption)
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_check_dict_case_entail_wit_2_split_goal_1: "vc.check_dict_case_entail_wit_2_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_check_dict_case_entail_wit_2_split_goal_2: "vc.check_dict_case_entail_wit_2_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)
*)

lemma proof_of_check_dict_case_entail_wit_2_split_goal_spatial: "vc.check_dict_case_entail_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for rows n k lower upper row d
  proof -
    have E: "Znth k rows d = Znth k rows []"
      by (rule row_default_same__row_resources[OF H(6) H(2) H(1)])
    show ?thesis unfolding E DerivedNamesSig.derivable1_def by simp
  qed
  done

(* migrated from manual registration
lemma proof_of_check_dict_case_entail_wit_3_split_goal_1: "vc.check_dict_case_entail_wit_3_split_goal_1"
  by (intro allI; intro impI; assumption)
*)

(* migrated from manual registration
lemma proof_of_check_dict_case_entail_wit_3_split_goal_2: "vc.check_dict_case_entail_wit_3_split_goal_2"
  by (intro allI; intro impI; assumption)
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_check_dict_case_entail_wit_4_split_goal_1: "vc.check_dict_case_entail_wit_4_split_goal_1"
  by (intro allI; intro impI; assumption)
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_check_dict_case_entail_wit_4_split_goal_2: "vc.check_dict_case_entail_wit_4_split_goal_2"
  by (intro allI; intro impI; assumption)
*)

lemma proof_of_check_dict_case_entail_wit_4_split_goal_1: "vc.check_dict_case_entail_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(6) H(1) H(2)])
    show ?thesis using row by simp
  qed
  done

lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_1: "vc.check_dict_case_entail_wit_5_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre i k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(18) H(13) H(14)])
    have last: "Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      using row by simp
    show ?thesis by (rule nonzero_step__loop_bounds[OF H(11) H(12) last H(10)])
  qed
  done

lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_1: "vc.check_dict_case_entail_wit_5_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre i k islower isupper
  proof -
    have row: "(0 < Zlength (Znth k rows []) \<and> Zlength (Znth k rows []) \<le> 100) \<and>
      Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      by (rule row_bounds__loop_bounds[OF H(16) H(11) H(12)])
    have last: "Znth (Zlength (Znth k rows []) - 1) (Znth k rows []) 0 = 0"
      using row by simp
    show ?thesis by (rule nonzero_step__loop_bounds[OF H(9) H(10) last H(8)])
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_check_dict_case_entail_wit_6_split_goal_1: "vc.check_dict_case_entail_wit_6_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_check_dict_case_entail_wit_6_split_goal_2: "vc.check_dict_case_entail_wit_6_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)
*)

lemma proof_of_check_dict_case_entail_wit_6_split_goal_spatial: "vc.check_dict_case_entail_wit_6_split_goal_spatial"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(5,8) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(4,5)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.cell_def StorePtrAsElement_Internal.sizeA_def
        DerivedPred_Operations_Internal.poly_store_def
        CArch.Arch32.ptr_size_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

(* migrated from manual registration
lemma proof_of_check_dict_case_entail_wit_7_split_goal_1: "vc.check_dict_case_entail_wit_7_split_goal_1"
  by (intro allI; intro impI; assumption)
*)

(* migrated from manual registration
lemma proof_of_check_dict_case_entail_wit_7_split_goal_2: "vc.check_dict_case_entail_wit_7_split_goal_2"
  by (intro allI; intro impI; assumption)
*)

lemma proof_of_check_dict_case_return_wit_2_split_goal_spatial: "vc.check_dict_case_return_wit_2_split_goal_spatial"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(14,17) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(13,14)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.cell_def StorePtrAsElement_Internal.sizeA_def
        DerivedPred_Operations_Internal.poly_store_def
        CArch.Arch32.ptr_size_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_return_wit_3_split_goal_spatial: "vc.check_dict_case_return_wit_3_split_goal_spatial"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(12,15) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(11,12)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.cell_def StorePtrAsElement_Internal.sizeA_def
        DerivedPred_Operations_Internal.poly_store_def
        CArch.Arch32.ptr_size_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_return_wit_4_split_goal_spatial: "vc.check_dict_case_return_wit_4_split_goal_spatial"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(8,11) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(7,8)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.cell_def StorePtrAsElement_Internal.sizeA_def
        DerivedPred_Operations_Internal.poly_store_def
        CArch.Arch32.ptr_size_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_return_wit_5_split_goal_spatial: "vc.check_dict_case_return_wit_5_split_goal_spatial"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(6,9) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(5,6)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.cell_def StorePtrAsElement_Internal.sizeA_def
        DerivedPred_Operations_Internal.poly_store_def
        CArch.Arch32.ptr_size_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_return_wit_6_split_goal_spatial: "vc.check_dict_case_return_wit_6_split_goal_spatial"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows p n r i k lower upper
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have bound: "k < Zlength rows" using H(9,12) by simp
    have E: "replace_Znth k (Znth k rows []) rows = rows"
      by (rule replace_Znth_Znth)
    note M = rules.CharPtrArray2.missing_i_merge_to_full[of k n p r "Znth k rows []" rows, OF H(8,9)]
    note R = char_row_reassemble__row_resources[OF PR M]
    show ?thesis using R
      unfolding E
      by (simp add: StorePtrAsElement_Internal.cell_def StorePtrAsElement_Internal.sizeA_def
        DerivedPred_Operations_Internal.poly_store_def
        CArch.Arch32.ptr_size_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done

lemma proof_of_check_dict_case_safety_wit_39 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_39"
  unfolding selected_size_ptr
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_safety_wit_39_split_goal_1[unfolded selected_size_ptr, THEN spec[where x=rows], THEN spec[where x=keys_pre], THEN spec[where x=dict_size_pre], THEN spec[where x=row_ptr], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)]]
    note S2 = proof_of_check_dict_case_safety_wit_39_split_goal_2[unfolded selected_size_ptr, THEN spec[where x=rows], THEN spec[where x=keys_pre], THEN spec[where x=dict_size_pre], THEN spec[where x=row_ptr], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_check_dict_case_safety_wit_41 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_41"
  unfolding selected_size_ptr
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows keys_pre dict_size_pre row_ptr i k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_safety_wit_41_split_goal_1[unfolded selected_size_ptr, THEN spec[where x=rows], THEN spec[where x=keys_pre], THEN spec[where x=dict_size_pre], THEN spec[where x=row_ptr], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    note S2 = proof_of_check_dict_case_safety_wit_41_split_goal_2[unfolded selected_size_ptr, THEN spec[where x=rows], THEN spec[where x=keys_pre], THEN spec[where x=dict_size_pre], THEN spec[where x=row_ptr], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* migrated from manual registration
lemma proof_of_check_dict_case_entail_wit_1 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre
  proof -
    note S1 = proof_of_check_dict_case_entail_wit_1_split_goal_1[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)]]
    note S2 = proof_of_check_dict_case_entail_wit_1_split_goal_2[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done
*)

lemma proof_of_check_dict_case_entail_wit_2 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_2"
  unfolding selected_size_ptr
  by (rule disjI2, rule proof_of_check_dict_case_entail_wit_2_split_goal_spatial)

(* migrated from manual registration
lemma proof_of_check_dict_case_entail_wit_3 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_entail_wit_3_split_goal_1[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    note S2 = proof_of_check_dict_case_entail_wit_3_split_goal_2[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done
*)

lemma proof_of_check_dict_case_entail_wit_4 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_4"
  unfolding selected_size_ptr
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4
  proof -
    note S0 = proof_of_check_dict_case_entail_wit_4_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_check_dict_case_entail_wit_5_1 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_5_1"
  unfolding selected_size_ptr
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre i k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_entail_wit_5_1_split_goal_1[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)]]
    show ?thesis using S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_check_dict_case_entail_wit_5_2 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_5_2"
  unfolding selected_size_ptr
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre i k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_entail_wit_5_2_split_goal_1[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    show ?thesis using S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_check_dict_case_entail_wit_6 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_6"
  unfolding selected_size_ptr
  by (rule disjI2, rule proof_of_check_dict_case_entail_wit_6_split_goal_spatial[unfolded selected_size_ptr])

(* migrated from manual registration
lemma proof_of_check_dict_case_entail_wit_7 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_7"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows dict_size_pre k islower isupper
  proof -
    note S1 = proof_of_check_dict_case_entail_wit_7_split_goal_1[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    note S2 = proof_of_check_dict_case_entail_wit_7_split_goal_2[THEN spec[where x=rows], THEN spec[where x=dict_size_pre], THEN spec[where x=k], THEN spec[where x=islower], THEN spec[where x=isupper], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done
*)

lemma proof_of_check_dict_case_return_wit_2 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_2"
  unfolding selected_size_ptr
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_2_split_goal_spatial[unfolded selected_size_ptr])

lemma proof_of_check_dict_case_return_wit_3 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_3"
  unfolding selected_size_ptr
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_3_split_goal_spatial[unfolded selected_size_ptr])

lemma proof_of_check_dict_case_return_wit_4 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_4"
  unfolding selected_size_ptr
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_4_split_goal_spatial[unfolded selected_size_ptr])

lemma proof_of_check_dict_case_return_wit_5 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_5"
  unfolding selected_size_ptr
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_5_split_goal_spatial[unfolded selected_size_ptr])

lemma proof_of_check_dict_case_return_wit_6 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_6"
  unfolding selected_size_ptr
  by (rule disjI2, rule proof_of_check_dict_case_return_wit_6_split_goal_spatial[unfolded selected_size_ptr])

end

end
