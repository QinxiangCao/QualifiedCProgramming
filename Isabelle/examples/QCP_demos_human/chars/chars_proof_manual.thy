theory chars_proof_manual
  imports chars_goal chars_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: chars_goal.chars_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_chars_initialize_entail_wit_1_split_goal_1: "vc.chars_initialize_entail_wit_1_split_goal_1"
  by (simp add: ArrayLibCore.repeat_Z_def)

lemma proof_of_chars_initialize_entail_wit_2_split_goal_1: "vc.chars_initialize_entail_wit_2_split_goal_1"
  by (intro allI impI) (simp add: ArrayLibCore.repeat_Z_tail)

lemma proof_of_chars_initialize_return_wit_1_split_goal_spatial: "vc.chars_initialize_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for a n m i
  proof -
    have eq: "i = n" using h(1) h(3) by linarith
    show ?thesis unfolding eq DerivedNamesSig.derivable1_def by blast
  qed
  done

lemma proof_of_chars_initialize_entail_wit_1 [chars_goal_vc_proofs]: "vc.chars_initialize_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n m
  proof -
    have eq: "ArrayLibCore.repeat_Z m 0 = []"
      using proof_of_chars_initialize_entail_wit_1_split_goal_1[rule_format, OF h(1) h(2)] .
    show ?thesis
      using eq unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_chars_initialize_entail_wit_2 [chars_goal_vc_proofs]: "vc.chars_initialize_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n m i
  proof -
    have eq: "ArrayLibCore.repeat_Z m i @ [m] = ArrayLibCore.repeat_Z m (i+1)"
      using proof_of_chars_initialize_entail_wit_2_split_goal_1[rule_format, OF h(1) h(2) h(3) h(4) h(5)] .
    show ?thesis
      using eq unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_chars_initialize_return_wit_1 [chars_goal_vc_proofs]: "vc.chars_initialize_return_wit_1"
  by (rule disjI2, rule proof_of_chars_initialize_return_wit_1_split_goal_spatial)

end

end
