theory P014_1765E_exchange_proof_manual
  imports P014_1765E_exchange_goal P014_1765E_exchange_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P014_1765E_exchange_goal.P014_1765E_exchange_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for n a b
  proof -
    have numerator: "0 \<le> (n + a) - 1" using h(2,4) by linarith
    have denominator: "0 < a" using h(4) by linarith
    have quotient: "Coqlib.zquot ((n + a) - 1) a = ((n + a) - 1) div a"
      by (rule Coqlib.zquot_pos_pos[OF numerator denominator])
    have result: "Spec n a b (((n + a) - 1) div a)"
      by (rule exchange_nonprofitable_spec__exchange_minimum[OF h(2) h(4) h(1)])
    show ?thesis using result by (simp only: quotient)
  qed
  done

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for n a b
    by (rule exchange_profitable_spec__exchange_minimum[OF h(1) h(6) h(2)])
  done

lemma proof_of_solver_return_wit_1 [P014_1765E_exchange_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n a b
  proof -
    have result: "Spec n a b (Coqlib.zquot ((n + a) - 1) a)"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format, OF h])
    show ?thesis using result
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_solver_return_wit_2 [P014_1765E_exchange_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for n a b
  proof -
    have result: "Spec n a b 1"
      by (rule proof_of_solver_return_wit_2_split_goal_1[rule_format, OF h])
    show ?thesis using result
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

end

end
