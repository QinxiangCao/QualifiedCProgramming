theory P001_1102A_integer_sequence_dividing_proof_manual
  imports P001_1102A_integer_sequence_dividing_goal P001_1102A_integer_sequence_dividing_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P001_1102A_integer_sequence_dividing_goal.P001_1102A_integer_sequence_dividing_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  proof (intro allI impI)
  fix n :: int
  assume lower: "1 \<le> n" and upper: "n \<le> 2000000000"
  have nonneg: "0 \<le> n * (n + 1)"
    using lower by (intro mult_nonneg_nonneg; linarith)
  have quotient: "zquot (n * (n + 1)) 2 = n * (n + 1) div 2"
    by (rule Coqlib.zquot_pos_pos[OF nonneg]) simp
  show "P001_1102A_integer_sequence_dividing_lib.Spec n (qcp_land (zquot (n * (n + 1)) 2) 1)"
    unfolding quotient
    by (rule P001_1102A_integer_sequence_dividing_lib.spec_parity_optimal__partition_parity[OF lower])
qed

lemma proof_of_solver_return_wit_1 [P001_1102A_integer_sequence_dividing_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises bounds for n
  proof -
    have lower: "1 \<le> n" using bounds(1) .
    have upper: "n \<le> 2000000000" using bounds(2) .
    have result: "P001_1102A_integer_sequence_dividing_lib.Spec n (qcp_land (zquot (n * (n + 1)) 2) 1)"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format, OF lower upper])
    show ?thesis
      using result
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  qed
  done

end

end
