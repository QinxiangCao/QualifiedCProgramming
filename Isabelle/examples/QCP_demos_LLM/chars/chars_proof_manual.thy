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
  apply (intro allI impI)
  subgoal premises h for n0 m0 i0
    using ArrayLibCore.repeat_Z_tail[OF h(2), of m0] by simp
  done

lemma proof_of_chars_initialize_return_wit_1_split_goal_spatial: "vc.chars_initialize_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for a_pre n_pre m_pre i
  proof -
    have h_eq: "i = n_pre" using h(1) h(3) by linarith
    show ?thesis unfolding h_eq DerivedNamesSig.derivable1_def by simp
  qed
  done

lemma proof_of_chars_initialize_entail_wit_1 [chars_goal_vc_proofs]: "vc.chars_initialize_entail_wit_1"
  proof -
  note split = proof_of_chars_initialize_entail_wit_1_split_goal_1[rule_format(no_asm)]
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises h for n0 m0
    proof -
      have eq: "repeat_Z m0 (0::int) = ([]::int list)"
        by (rule split[OF h(1) h(2)])
      show ?thesis
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def
        using eq by auto
    qed
    done
qed

lemma proof_of_chars_initialize_entail_wit_2 [chars_goal_vc_proofs]: "vc.chars_initialize_entail_wit_2"
  proof -
  note split = proof_of_chars_initialize_entail_wit_2_split_goal_1[rule_format(no_asm)]
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises h for n0 m0 i0
    proof -
      have eq: "repeat_Z m0 i0 @ [m0] = repeat_Z m0 (i0 + 1)"
        by (rule split[OF h(1) h(2) h(3) h(4) h(5)])
      show ?thesis
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def
        using eq by auto
    qed
    done
qed

lemma proof_of_chars_initialize_return_wit_1 [chars_goal_vc_proofs]: "vc.chars_initialize_return_wit_1"
  by (rule disjI2, rule proof_of_chars_initialize_return_wit_1_split_goal_spatial)

end

end
