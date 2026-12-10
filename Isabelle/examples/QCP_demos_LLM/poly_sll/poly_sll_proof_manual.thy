theory poly_sll_proof_manual
  imports poly_sll_goal poly_sll_proof_auto "Strategy_poly_sll.poly_sll_strategy_proof"
begin

context
  fixes sreverse_x5f_safety_x5f_wit_x5f_1_type_st422 :: "'sreverse_x5f_safety_x5f_wit_x5f_1_st422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_1_type_st422 :: "'sreverse_x5f_entail_x5f_wit_x5f_1_st422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_2_type_soriginal_x5f_t422 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_2_type_sprocessed_x5f_t422 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_type_st422 :: "'sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_3_type_st422 :: "'sreverse_x5f_entail_x5f_wit_x5f_3_st422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_4_type_soriginal_x5f_t422 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_4_type_sprocessed_x5f_t422 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422 itself"
    and sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_type_st422 :: "'sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_type_soriginal_x5f_t422 :: "'sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_type_sprocessed_x5f_t422 :: "'sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_type_st422 :: "'sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422 itself"
    and sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_type_st422 :: "'sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422 itself"
    and spoly_x5f_sll_x5f_strategy9_type_sA :: "'spoly_x5f_sll_x5f_strategy9_sA itself"
    and spoly_x5f_sll_x5f_strategy8_type_sA :: "'spoly_x5f_sll_x5f_strategy8_sA itself"
    and spoly_x5f_sll_x5f_strategy12_type_sA :: "'spoly_x5f_sll_x5f_strategy12_sA itself"
    and spoly_x5f_sll_x5f_strategy11_type_sA :: "'spoly_x5f_sll_x5f_strategy11_sA itself"
    and spoly_x5f_sll_x5f_strategy10_type_sA :: "'spoly_x5f_sll_x5f_strategy10_sA itself"
    and spoly_x5f_sll_x5f_strategy7_type_sA :: "'spoly_x5f_sll_x5f_strategy7_sA itself"
    and spoly_x5f_sll_x5f_strategy19_type_sA :: "'spoly_x5f_sll_x5f_strategy19_sA itself"
    and spoly_x5f_sll_x5f_strategy18_type_sA :: "'spoly_x5f_sll_x5f_strategy18_sA itself"
    and spoly_x5f_sll_x5f_strategy17_type_sA :: "'spoly_x5f_sll_x5f_strategy17_sA itself"
    and spoly_x5f_sll_x5f_strategy16_type_sA :: "'spoly_x5f_sll_x5f_strategy16_sA itself"
    and spoly_x5f_sll_x5f_strategy5_type_sA :: "'spoly_x5f_sll_x5f_strategy5_sA itself"
    and spoly_x5f_sll_x5f_strategy4_type_sA :: "'spoly_x5f_sll_x5f_strategy4_sA itself"
    and spoly_x5f_sll_x5f_strategy2_type_sA :: "'spoly_x5f_sll_x5f_strategy2_sA itself"
    and spoly_x5f_sll_x5f_strategy1_type_sA :: "'spoly_x5f_sll_x5f_strategy1_sA itself"
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: poly_sll_goal.poly_sll_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_reverse_entail_wit_2_split_goal_1: "vc.reverse_entail_wit_2_split_goal_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_x5f_split_x5f_goal_x5f_1_st422)"
  by simp

lemma proof_of_reverse_entail_wit_4_split_goal_1: "vc.reverse_entail_wit_4_split_goal_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_x5f_split_x5f_goal_x5f_1_st422)"
  by (simp add: append_assoc)

lemma proof_of_reverse_return_wit_1_split_goal_1: "vc.reverse_return_wit_1_split_goal_1 TYPE('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_1_st422)"
  apply (intro allI impI)
  subgoal for storeA l l1 l2 v
    by (cases l2; auto simp: poly_sll_lib.QCP32BE_Operations.sll.simps
        CNotation.NULL_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def)
  done

lemma proof_of_reverse_return_wit_1_split_goal_spatial: "vc.reverse_return_wit_1_split_goal_spatial TYPE('sreverse_x5f_return_x5f_wit_x5f_1_x5f_split_x5f_goal_x5f_spatial_st422)"
  apply (intro allI impI)
  subgoal for storeA l l1 l2 v
    by (cases l2; auto simp: poly_sll_lib.QCP32BE_Operations.sll.simps
        CNotation.NULL_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def)
  done

lemma proof_of_reverse_entail_wit_2 [poly_sll_goal_vc_proofs]: "vc.reverse_entail_wit_2 TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_soriginal_x5f_t422) TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422)"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l p_pre w v
  proof -
    have split: "vc.reverse_entail_wit_2_split_goal_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_2_sprocessed_x5f_t422)"
      by (rule poly_sll_proof_manual.proof_of_reverse_entail_wit_2_split_goal_1)
    have pure: "l = rev [] @ l"
      by (rule split[rule_format, OF H(1) H(2)])
    show ?thesis
      using pure
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_reverse_entail_wit_4 [poly_sll_goal_vc_proofs]: "vc.reverse_entail_wit_4 TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_soriginal_x5f_t422) TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422)"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l l1 l2 x xs v
  proof -
    have split: "vc.reverse_entail_wit_4_split_goal_1 TYPE('sreverse_x5f_entail_x5f_wit_x5f_4_sprocessed_x5f_t422)"
      by (rule poly_sll_proof_manual.proof_of_reverse_entail_wit_4_split_goal_1)
    have pure: "l = rev (x # l1) @ xs"
      by (rule split[rule_format, OF H(1) H(2) H(3)])
    show ?thesis
      using pure
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_reverse_return_wit_1 [poly_sll_goal_vc_proofs]: "vc.reverse_return_wit_1 TYPE('sreverse_x5f_return_x5f_wit_x5f_1_soriginal_x5f_t422) TYPE('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422)"
  proof -
  have P: "vc.reverse_return_wit_1_split_goal_1 TYPE('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422)"
    by (rule poly_sll_proof_manual.proof_of_reverse_return_wit_1_split_goal_1)
  have S: "vc.reverse_return_wit_1_split_goal_spatial TYPE('sreverse_x5f_return_x5f_wit_x5f_1_sprocessed_x5f_t422)"
    by (rule poly_sll_proof_manual.proof_of_reverse_return_wit_1_split_goal_spatial)
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for storeA l l1 l2 v
    proof -
      note p1 = P[THEN spec, of storeA, THEN spec, of l, THEN spec, of l1,
        THEN spec, of l2, THEN spec, of v, THEN mp, OF H(1), THEN mp, OF H(2)]
      note s1 = S[THEN spec, of storeA, THEN spec, of l, THEN spec, of l1,
        THEN spec, of l2, THEN spec, of v, THEN mp, OF H(1), THEN mp, OF H(2)]
      show ?thesis
        using p1 s1
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        by auto
    qed
    done
qed

end

end
