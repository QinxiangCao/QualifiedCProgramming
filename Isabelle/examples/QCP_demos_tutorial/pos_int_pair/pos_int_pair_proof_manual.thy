theory pos_int_pair_proof_manual
  imports pos_int_pair_goal pos_int_pair_proof_auto "Strategy_pos_int_pair.pos_int_pair_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: pos_int_pair_goal.pos_int_pair_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_slow_sub_safety_wit_2_split_goal_1: "vc.slow_sub_safety_wit_2_split_goal_1"
  unfolding QCP32BE_Operations.store_pos_int_pair_def
    CommonAssertion.DerivedPred_Operations_Internal.store_int_def
    Int.max_signed_def Int.half_modulus_def Int.modulus_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by (auto; linarith)

lemma proof_of_slow_sub_safety_wit_2_split_goal_2: "vc.slow_sub_safety_wit_2_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto; linarith)

lemma proof_of_slow_sub_safety_wit_4_split_goal_1: "vc.slow_sub_safety_wit_4_split_goal_1"
  unfolding QCP32BE_Operations.store_pos_int_pair_def
    CommonAssertion.DerivedPred_Operations_Internal.store_int_def
    Int.max_signed_def Int.half_modulus_def Int.modulus_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by (auto; linarith)

lemma proof_of_slow_sub_safety_wit_4_split_goal_2: "vc.slow_sub_safety_wit_4_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto; linarith)

lemma proof_of_slow_sub_return_wit_1_split_goal_spatial: "vc.slow_sub_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for x y p_pre x0 y0
  proof -
    have ex: "x0 = x - y" using h by linarith
    show ?thesis by (simp add: ex h(1) DerivedNamesSig.derivable1_def)
  qed
  done

lemma proof_of_slow_sub_safety_wit_2 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_safety_wit_2"
  proof -
  note upper = proof_of_slow_sub_safety_wit_2_split_goal_1
  note lower = proof_of_slow_sub_safety_wit_2_split_goal_2
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises h for x y p x0 y0
    proof -
      note u = upper[rule_format, OF h]
      note l = lower[rule_format, OF h]
      show ?thesis using u l
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast
    qed
    done
qed

lemma proof_of_slow_sub_safety_wit_4 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_safety_wit_4"
  proof -
  note upper = proof_of_slow_sub_safety_wit_4_split_goal_1
  note lower = proof_of_slow_sub_safety_wit_4_split_goal_2
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises h for x y p x0 y0
    proof -
      note u = upper[rule_format, OF h]
      note l = lower[rule_format, OF h]
      show ?thesis using u l
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast
    qed
    done
qed

lemma proof_of_slow_sub_return_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_return_wit_1"
  by (rule disjI2, rule proof_of_slow_sub_return_wit_1_split_goal_spatial)

end

end
