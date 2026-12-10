theory delta_proof_manual
  imports delta_goal delta_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: delta_goal.delta_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_delta_return_wit_1_split_goal_1: "vc.delta_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for x y
  proof -
    have nonneg: "0 \<le> x - y" using H(1) by linarith
    show ?thesis by (simp only: abs_of_nonneg[OF nonneg])
  qed
  done

lemma proof_of_delta_return_wit_2_split_goal_1: "vc.delta_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for x y
  proof -
    have nonpos: "x - y \<le> 0" using H(1) by linarith
    show ?thesis
      by (simp only: abs_of_nonpos[OF nonpos]; linarith)
  qed
  done

lemma proof_of_delta_return_wit_1 [delta_goal_vc_proofs]: "vc.delta_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for x y
    using proof_of_delta_return_wit_1_split_goal_1[rule_format,
      OF H(1) H(2) H(3) H(4) H(5)]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    by blast
  done

lemma proof_of_delta_return_wit_2 [delta_goal_vc_proofs]: "vc.delta_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for x y
    using proof_of_delta_return_wit_2_split_goal_1[rule_format,
      OF H(1) H(2) H(3) H(4) H(5)]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    by blast
  done

end

end
