theory P055_276D_little_girl_and_maximum_xor_proof_manual
  imports P055_276D_little_girl_and_maximum_xor_goal P055_276D_little_girl_and_maximum_xor_proof_auto

  P055_276D_little_girl_and_maximum_xor_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P055_276D_little_girl_and_maximum_xor_goal.P055_276D_little_girl_and_maximum_xor_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  unfolding HighestBitScan_def
  by auto

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  proof (intro allI impI)
  fix l r :: int
  assume NZ: "qcp_lxor l r \<noteq> 0" and L: "1 \<le> l"
    and LR: "l \<le> r" and R: "r \<le> 1000000000000000000"
  have LB: "0 \<le> l \<and> l < 2 ^ 64" and RB: "0 \<le> r \<and> r < 2 ^ 64"
    using L LR R by (simp; linarith)+
  show "qcp_lxor l r \<le> 18446744073709551615"
    using lxor_u64_bound__bit_scan_transitions[OF LB RB] by simp
qed

lemma proof_of_solver_entail_wit_1_split_goal_3: "vc.solver_entail_wit_1_split_goal_3"
  proof (intro allI impI)
  fix l r :: int
  assume NZ: "qcp_lxor l r \<noteq> 0" and L: "1 \<le> l"
    and LR: "l \<le> r" and R: "r \<le> 1000000000000000000"
  have LB: "take_bit 64 l = l" and RB: "take_bit 64 r = r"
    using L LR R by (simp only: take_bit_int_eq_self_iff; simp; linarith)+
  have E: "take_bit 64 (qcp_lxor l r) = qcp_lxor l r"
    by (simp add: LB RB)
  have "0 \<le> qcp_lxor l r"
    using E by (simp only: take_bit_int_eq_self_iff; simp)
  then show "0 < qcp_lxor l r" using NZ by linarith
qed

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l r x b
  proof -
    have X: "0 < x \<and> x < 2 ^ 64" using H by (simp; linarith)
    have B: "0 \<le> b \<and> b \<le> 63" using H by simp
    show ?thesis
      using highest_bit_scan_zero_step__bit_scan_transitions[OF X B H(9) H(1)] by simp
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_2: "vc.solver_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l r x b
  proof -
    have X: "0 < x \<and> x < 2 ^ 64" using H by (simp; linarith)
    have B: "0 \<le> b \<and> b \<le> 63" using H by simp
    have "0 < b"
      using highest_bit_scan_zero_step__bit_scan_transitions[OF X B H(9) H(1)] by simp
    then show ?thesis by linarith
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l r x b
  proof -
    have LR: "0 \<le> l \<and> l \<le> r" using H by linarith
    have X: "0 \<le> x \<and> x \<le> 18446744073709551615" using H by linarith
    have B: "0 \<le> b \<and> b \<le> 63" using H by linarith
    have S: "Spec l r (2 ^ nat (b+1) - 1)"
      by (rule interval_max_xor_from_scan__interval_maximum[OF LR X B H(10) H(2)])
    show ?thesis using S H(1)
      by (simp add: IntLib.unsigned_last_nbits_def IntLib.pow2_def zpow_def)
  qed
  done

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l r x b
  proof -
    have LR: "0 \<le> l \<and> l \<le> r" using H by linarith
    have X: "0 \<le> x \<and> x \<le> 18446744073709551615" using H by linarith
    have B: "0 \<le> b \<and> b \<le> 63" using H by linarith
    have S: "Spec l r (2 ^ nat (b+1) - 1)"
      by (rule interval_max_xor_from_scan__interval_maximum[OF LR X B H(10) H(2)])
    have BB: "b < 63" using H by linarith
    show ?thesis using S shifted_mask__xor_scan[OF H(8) BB] by simp
  qed
  done

lemma proof_of_solver_return_wit_3_split_goal_1: "vc.solver_return_wit_3_split_goal_1"
  by (intro allI impI; rule singleton_maximum__xor_scan; assumption)

lemma proof_of_solver_entail_wit_1 [P055_276D_little_girl_and_maximum_xor_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l r
  proof -
    have A: "HighestBitScan l r (qcp_lxor l r) 63"
      using proof_of_solver_entail_wit_1_split_goal_1[rule_format, OF H] .
    have B: "qcp_lxor l r \<le> 18446744073709551615"
      using proof_of_solver_entail_wit_1_split_goal_2[rule_format, OF H] .
    have C: "0 < qcp_lxor l r"
      using proof_of_solver_entail_wit_1_split_goal_3[rule_format, OF H] .
    show ?thesis using A B C
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_2 [P055_276D_little_girl_and_maximum_xor_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l r x b
  proof -
    have A: "HighestBitScan l r x (b - 1)"
      using proof_of_solver_entail_wit_2_split_goal_1[rule_format, OF H] .
    have B: "0 \<le> b - 1"
      using proof_of_solver_entail_wit_2_split_goal_2[rule_format, OF H] .
    show ?thesis using A B
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P055_276D_little_girl_and_maximum_xor_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l r x b
    using proof_of_solver_return_wit_1_split_goal_1[rule_format, OF H]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_solver_return_wit_2 [P055_276D_little_girl_and_maximum_xor_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l r x b
    using proof_of_solver_return_wit_2_split_goal_1[rule_format, OF H]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_solver_return_wit_3 [P055_276D_little_girl_and_maximum_xor_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l r
    using proof_of_solver_return_wit_3_split_goal_1[rule_format, OF H]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

end

end
