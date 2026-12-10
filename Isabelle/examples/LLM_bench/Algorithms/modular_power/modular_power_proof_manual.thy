theory modular_power_proof_manual
  imports modular_power_goal modular_power_proof_auto

  modular_power_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: modular_power_goal.modular_power_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_modular_power_entail_wit_1_split_goal_1: "vc.modular_power_entail_wit_1_split_goal_1"
  by (simp add: ModularPowerProgress_def)

lemma proof_of_modular_power_entail_wit_2_1_split_goal_1: "vc.modular_power_entail_wit_2_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    have M: "0 < m" using H(3) by linarith
    have A: "0 \<le> a * a" using H(5) by simp
    have C: "signed_last_nbits (zrem (a * a) m) 32 = (a * a) mod m"
      by (rule residue_normalization__loop_transitions(2)[OF A H(3) H(4)])
    have Q: "zquot b 2 = b div 2"
      by (rule quotient_normalization__loop_transitions(1)[OF H(7)])
    have R: "zrem b 2 = b mod 2"
      by (rule quotient_normalization__loop_transitions(2)[OF H(7)])
    have B: "b mod 2 = 1" using H(1) R by simp
    have RA: "0 \<le> r * a" using H(8) H(5) by (rule mult_nonneg_nonneg)
    have D: "signed_last_nbits (zrem (r * a) m) 32 = (r * a) mod m"
      by (rule residue_normalization__loop_transitions(2)[OF RA H(3) H(4)])
    show ?thesis
      using modular_power_progress_odd_step__loop_transitions[OF M H(7) B H(10)]
      by (simp only: C Q D)
  qed
  done

lemma proof_of_modular_power_entail_wit_2_1_split_goal_2: "vc.modular_power_entail_wit_2_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    have P: "0 \<le> r * a" using H(5) H(8) by (simp add: mult_nonneg_nonneg)
    show ?thesis by (rule residue_normalization__loop_transitions(4)[OF P H(3) H(4)])
  qed
  done

lemma proof_of_modular_power_entail_wit_2_1_split_goal_3: "vc.modular_power_entail_wit_2_1_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    have P: "0 \<le> r * a" using H(5) H(8) by (simp add: mult_nonneg_nonneg)
    show ?thesis by (rule residue_normalization__loop_transitions(3)[OF P H(3) H(4)])
  qed
  done

lemma proof_of_modular_power_entail_wit_2_1_split_goal_4: "vc.modular_power_entail_wit_2_1_split_goal_4"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
    by (rule quotient_normalization__loop_transitions(3)[OF H(7)])
  done

lemma proof_of_modular_power_entail_wit_2_1_split_goal_5: "vc.modular_power_entail_wit_2_1_split_goal_5"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    have P: "0 \<le> a * a" using H(5) H(8) by (simp add: mult_nonneg_nonneg)
    show ?thesis by (rule residue_normalization__loop_transitions(4)[OF P H(3) H(4)])
  qed
  done

lemma proof_of_modular_power_entail_wit_2_1_split_goal_6: "vc.modular_power_entail_wit_2_1_split_goal_6"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    have P: "0 \<le> a * a" using H(5) H(8) by (simp add: mult_nonneg_nonneg)
    show ?thesis by (rule residue_normalization__loop_transitions(3)[OF P H(3) H(4)])
  qed
  done

lemma proof_of_modular_power_entail_wit_2_2_split_goal_1: "vc.modular_power_entail_wit_2_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    have M: "0 < m" using H(3) by linarith
    have A: "0 \<le> a * a" using H(5) by simp
    have C: "signed_last_nbits (zrem (a * a) m) 32 = (a * a) mod m"
      by (rule residue_normalization__loop_transitions(2)[OF A H(3) H(4)])
    have Q: "zquot b 2 = b div 2"
      by (rule quotient_normalization__loop_transitions(1)[OF H(7)])
    have R: "zrem b 2 = b mod 2"
      by (rule quotient_normalization__loop_transitions(2)[OF H(7)])
    have B: "b mod 2 = 0"
      using H(1) R pos_mod_sign[of "2::int" b] pos_mod_bound[of "2::int" b] by linarith
    show ?thesis
      using modular_power_progress_even_step__loop_transitions[OF M H(7) B H(10)]
      by (simp only: C Q)
  qed
  done

lemma proof_of_modular_power_entail_wit_2_2_split_goal_2: "vc.modular_power_entail_wit_2_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
    by (rule quotient_normalization__loop_transitions(3)[OF H(7)])
  done

lemma proof_of_modular_power_entail_wit_2_2_split_goal_3: "vc.modular_power_entail_wit_2_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    have P: "0 \<le> a * a" using H(5) H(8) by (simp add: mult_nonneg_nonneg)
    show ?thesis by (rule residue_normalization__loop_transitions(4)[OF P H(3) H(4)])
  qed
  done

lemma proof_of_modular_power_entail_wit_2_2_split_goal_4: "vc.modular_power_entail_wit_2_2_split_goal_4"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    have P: "0 \<le> a * a" using H(5) H(8) by (simp add: mult_nonneg_nonneg)
    show ?thesis by (rule residue_normalization__loop_transitions(3)[OF P H(3) H(4)])
  qed
  done

lemma proof_of_modular_power_return_wit_1_split_goal_1: "vc.modular_power_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    have B: "b = 0" using H(1) H(6) by linarith
    show ?thesis
      using H(7-9) unfolding ModularPower_def ModularPowerProgress_def
      by (simp add: B zpow_def)
  qed
  done

lemma proof_of_modular_power_entail_wit_1 [modular_power_goal_vc_proofs]: "vc.modular_power_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m
  proof -
    note F = proof_of_modular_power_entail_wit_1_split_goal_1
    note Fa = spec[OF F, where x=ap]
    note Fab = spec[OF Fa, where x=bp]
    note Fabm = spec[OF Fab, where x=m]
    have S: "ModularPowerProgress ap bp m ap bp 1"
      using Fabm H by simp
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_modular_power_entail_wit_2_1 [modular_power_goal_vc_proofs]: "vc.modular_power_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    note F1 = proof_of_modular_power_entail_wit_2_1_split_goal_1[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    note F2 = proof_of_modular_power_entail_wit_2_1_split_goal_2[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    note F3 = proof_of_modular_power_entail_wit_2_1_split_goal_3[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    note F4 = proof_of_modular_power_entail_wit_2_1_split_goal_4[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    note F5 = proof_of_modular_power_entail_wit_2_1_split_goal_5[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    note F6 = proof_of_modular_power_entail_wit_2_1_split_goal_6[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    show ?thesis using F1 F2 F3 F4 F5 F6
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_modular_power_entail_wit_2_2 [modular_power_goal_vc_proofs]: "vc.modular_power_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    note F1 = proof_of_modular_power_entail_wit_2_2_split_goal_1[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    note F2 = proof_of_modular_power_entail_wit_2_2_split_goal_2[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    note F3 = proof_of_modular_power_entail_wit_2_2_split_goal_3[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    note F4 = proof_of_modular_power_entail_wit_2_2_split_goal_4[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10)]
    show ?thesis using F1 F2 F3 F4
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_modular_power_return_wit_1 [modular_power_goal_vc_proofs]: "vc.modular_power_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m a b r
  proof -
    note F = proof_of_modular_power_return_wit_1_split_goal_1
    note Fa = spec[OF F, where x=ap]
    note Fab = spec[OF Fa, where x=bp]
    note Fabm = spec[OF Fab, where x=m]
    note Fabmr = spec[OF Fabm, where x=a]
    note Fabmrb = spec[OF Fabmr, where x=b]
    note Fabmrba = spec[OF Fabmrb, where x=r]
    have S: "ModularPower ap bp m r"
      using Fabmrba H by simp
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
