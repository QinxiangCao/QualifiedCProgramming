theory modular_mul_proof_manual
  imports modular_mul_goal modular_mul_proof_auto

  modular_mul_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: modular_mul_goal.modular_mul_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_modular_mul_entail_wit_1_1_split_goal_1: "vc.modular_mul_entail_wit_1_1_split_goal_1"
  unfolding ModularMulProgress_def
  by (auto intro!: exI[where x=0] simp: algebra_simps)

lemma proof_of_modular_mul_entail_wit_1_2_split_goal_1: "vc.modular_mul_entail_wit_1_2_split_goal_1"
  unfolding ModularMulProgress_def
  by (auto intro!: exI[where x=0] simp: algebra_simps)

lemma proof_of_modular_mul_entail_wit_2_1_split_goal_1: "vc.modular_mul_entail_wit_2_1_split_goal_1"
  by (intro allI impI; metis odd_progress__modular_all)

lemma proof_of_modular_mul_entail_wit_2_1_split_goal_2: "vc.modular_mul_entail_wit_2_1_split_goal_2"
  by (intro allI impI; use z_rem_strict_bounds__even_transition in fastforce)

lemma proof_of_modular_mul_entail_wit_2_1_split_goal_3: "vc.modular_mul_entail_wit_2_1_split_goal_3"
  by (intro allI impI; use z_rem_strict_bounds__even_transition in fastforce)

lemma proof_of_modular_mul_entail_wit_2_1_split_goal_4: "vc.modular_mul_entail_wit_2_1_split_goal_4"
  by (intro allI impI; use z_rem_strict_bounds__even_transition in fastforce)

lemma proof_of_modular_mul_entail_wit_2_1_split_goal_5: "vc.modular_mul_entail_wit_2_1_split_goal_5"
  by (intro allI impI; use z_rem_strict_bounds__even_transition in fastforce)

lemma proof_of_modular_mul_entail_wit_2_1_split_goal_6: "vc.modular_mul_entail_wit_2_1_split_goal_6"
  by (intro allI impI; use half_bounds__modular_all in fastforce)

lemma proof_of_modular_mul_entail_wit_2_1_split_goal_7: "vc.modular_mul_entail_wit_2_1_split_goal_7"
  by (intro allI impI; use half_bounds__modular_all in fastforce)

lemma proof_of_modular_mul_entail_wit_2_2_split_goal_1: "vc.modular_mul_entail_wit_2_2_split_goal_1"
  by (intro allI impI; metis odd_progress__modular_all)

lemma proof_of_modular_mul_entail_wit_2_2_split_goal_2: "vc.modular_mul_entail_wit_2_2_split_goal_2"
  by (intro allI impI; use z_rem_strict_bounds__even_transition in fastforce)

lemma proof_of_modular_mul_entail_wit_2_2_split_goal_3: "vc.modular_mul_entail_wit_2_2_split_goal_3"
  by (intro allI impI; use z_rem_strict_bounds__even_transition in fastforce)

lemma proof_of_modular_mul_entail_wit_2_2_split_goal_4: "vc.modular_mul_entail_wit_2_2_split_goal_4"
  by (intro allI impI; use z_rem_strict_bounds__even_transition in fastforce)

lemma proof_of_modular_mul_entail_wit_2_2_split_goal_5: "vc.modular_mul_entail_wit_2_2_split_goal_5"
  by (intro allI impI; use z_rem_strict_bounds__even_transition in fastforce)

lemma proof_of_modular_mul_entail_wit_2_2_split_goal_6: "vc.modular_mul_entail_wit_2_2_split_goal_6"
  by (intro allI impI; use half_bounds__modular_all in fastforce)

lemma proof_of_modular_mul_entail_wit_2_2_split_goal_7: "vc.modular_mul_entail_wit_2_2_split_goal_7"
  by (intro allI impI; use half_bounds__modular_all in fastforce)

lemma proof_of_modular_mul_entail_wit_2_3_split_goal_1: "vc.modular_mul_entail_wit_2_3_split_goal_1"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume N: "zrem b 2 \<noteq> 1" and B: "0 < b" and M: "0 < m"
    and MB: "m * 2 \<le> 2147483647" and BN: "0 \<le> b"
    and BU: "b \<le> 2147483647" and F: "flag = 0 - 1"
    and AL: "0 - m < a" and AU: "a < m"
    and RL: "0 - m < r" and RU: "r < m"
    and P: "ModularMulProgress ap bp m a b r flag"
  have E: "zrem b 2 = 0" by (rule even_remainder__modular_all[OF B N])
  have MP: "m \<noteq> 0" using M by linarith
  show "ModularMulProgress ap bp m (zrem (a+a) m) (zquot b 2) r (0 - 1)"
    using modular_mul_progress_even_step__even_transition[OF E MP P] F by simp
qed

lemma proof_of_modular_mul_entail_wit_2_3_split_goal_2: "vc.modular_mul_entail_wit_2_3_split_goal_2"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume H1: "zrem b 2 \<noteq> 1" and H2: "b > 0" and H3: "0 < m"
    and H4: "m * 2 \<le> 2147483647" and H5: "0 \<le> b"
    and H6: "b \<le> 2147483647" and H7: "flag = 0 - 1"
    and H8: "0 - m < a" and H9: "a < m"
    and H10: "0 - m < r" and H11: "r < m"
    and H12: "ModularMulProgress ap bp m a b r flag"
  show "zrem (a+a) m < m"
    using z_rem_strict_bounds__even_transition[OF H3, of "a+a"] by linarith
qed

lemma proof_of_modular_mul_entail_wit_2_3_split_goal_3: "vc.modular_mul_entail_wit_2_3_split_goal_3"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume H1: "zrem b 2 \<noteq> 1" and H2: "b > 0" and H3: "0 < m"
    and H4: "m * 2 \<le> 2147483647" and H5: "0 \<le> b"
    and H6: "b \<le> 2147483647" and H7: "flag = 0 - 1"
    and H8: "0 - m < a" and H9: "a < m"
    and H10: "0 - m < r" and H11: "r < m"
    and H12: "ModularMulProgress ap bp m a b r flag"
  show "0-m < zrem (a+a) m"
    using z_rem_strict_bounds__even_transition[OF H3, of "a+a"] by linarith
qed

lemma proof_of_modular_mul_entail_wit_2_3_split_goal_4: "vc.modular_mul_entail_wit_2_3_split_goal_4"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume H1: "zrem b 2 \<noteq> 1" and H2: "b > 0" and H3: "0 < m"
    and H4: "m * 2 \<le> 2147483647" and H5: "0 \<le> b"
    and H6: "b \<le> 2147483647" and H7: "flag = 0 - 1"
    and H8: "0 - m < a" and H9: "a < m"
    and H10: "0 - m < r" and H11: "r < m"
    and H12: "ModularMulProgress ap bp m a b r flag"
  show "zquot b 2 \<le> 2147483647"
    using half_bounds__modular_all[OF H5 H6] by simp
qed

lemma proof_of_modular_mul_entail_wit_2_3_split_goal_5: "vc.modular_mul_entail_wit_2_3_split_goal_5"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume H1: "zrem b 2 \<noteq> 1" and H2: "b > 0" and H3: "0 < m"
    and H4: "m * 2 \<le> 2147483647" and H5: "0 \<le> b"
    and H6: "b \<le> 2147483647" and H7: "flag = 0 - 1"
    and H8: "0 - m < a" and H9: "a < m"
    and H10: "0 - m < r" and H11: "r < m"
    and H12: "ModularMulProgress ap bp m a b r flag"
  show "0 \<le> zquot b 2"
    using half_bounds__modular_all[OF H5 H6] by simp
qed

lemma proof_of_modular_mul_entail_wit_2_4_split_goal_1: "vc.modular_mul_entail_wit_2_4_split_goal_1"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume N: "zrem b 2 \<noteq> 1" and B: "0 < b" and M: "0 < m"
    and MB: "m * 2 \<le> 2147483647" and BN: "0 \<le> b"
    and BU: "b \<le> 2147483647" and F: "flag = 1"
    and AL: "0 - m < a" and AU: "a < m"
    and RL: "0 - m < r" and RU: "r < m"
    and P: "ModularMulProgress ap bp m a b r flag"
  have E: "zrem b 2 = 0" by (rule even_remainder__modular_all[OF B N])
  have MP: "m \<noteq> 0" using M by linarith
  show "ModularMulProgress ap bp m (zrem (a+a) m) (zquot b 2) r 1"
    using modular_mul_progress_even_step__even_transition[OF E MP P] F by simp
qed

lemma proof_of_modular_mul_entail_wit_2_4_split_goal_2: "vc.modular_mul_entail_wit_2_4_split_goal_2"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume H1: "zrem b 2 \<noteq> 1" and H2: "b > 0" and H3: "0 < m"
    and H4: "m * 2 \<le> 2147483647" and H5: "0 \<le> b"
    and H6: "b \<le> 2147483647" and H7: "flag = 1"
    and H8: "0 - m < a" and H9: "a < m"
    and H10: "0 - m < r" and H11: "r < m"
    and H12: "ModularMulProgress ap bp m a b r flag"
  show "zrem (a+a) m < m"
    using z_rem_strict_bounds__even_transition[OF H3, of "a+a"] by linarith
qed

lemma proof_of_modular_mul_entail_wit_2_4_split_goal_3: "vc.modular_mul_entail_wit_2_4_split_goal_3"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume H1: "zrem b 2 \<noteq> 1" and H2: "b > 0" and H3: "0 < m"
    and H4: "m * 2 \<le> 2147483647" and H5: "0 \<le> b"
    and H6: "b \<le> 2147483647" and H7: "flag = 1"
    and H8: "0 - m < a" and H9: "a < m"
    and H10: "0 - m < r" and H11: "r < m"
    and H12: "ModularMulProgress ap bp m a b r flag"
  show "0-m < zrem (a+a) m"
    using z_rem_strict_bounds__even_transition[OF H3, of "a+a"] by linarith
qed

lemma proof_of_modular_mul_entail_wit_2_4_split_goal_4: "vc.modular_mul_entail_wit_2_4_split_goal_4"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume H1: "zrem b 2 \<noteq> 1" and H2: "b > 0" and H3: "0 < m"
    and H4: "m * 2 \<le> 2147483647" and H5: "0 \<le> b"
    and H6: "b \<le> 2147483647" and H7: "flag = 1"
    and H8: "0 - m < a" and H9: "a < m"
    and H10: "0 - m < r" and H11: "r < m"
    and H12: "ModularMulProgress ap bp m a b r flag"
  show "zquot b 2 \<le> 2147483647"
    using half_bounds__modular_all[OF H5 H6] by simp
qed

lemma proof_of_modular_mul_entail_wit_2_4_split_goal_5: "vc.modular_mul_entail_wit_2_4_split_goal_5"
  proof (intro allI impI)
  fix ap bp m r a flag b :: int
  assume H1: "zrem b 2 \<noteq> 1" and H2: "b > 0" and H3: "0 < m"
    and H4: "m * 2 \<le> 2147483647" and H5: "0 \<le> b"
    and H6: "b \<le> 2147483647" and H7: "flag = 1"
    and H8: "0 - m < a" and H9: "a < m"
    and H10: "0 - m < r" and H11: "r < m"
    and H12: "ModularMulProgress ap bp m a b r flag"
  show "0 \<le> zquot b 2"
    using half_bounds__modular_all[OF H5 H6] by simp
qed

lemma proof_of_modular_mul_return_wit_1_split_goal_1: "vc.modular_mul_return_wit_1_split_goal_1"
  proof (intro allI impI)
  fix a_pre b_pre modulus_pre res a flag b :: int
  assume H: "b \<le> 0" "0 < modulus_pre" "modulus_pre * 2 \<le> 2147483647"
    "0 \<le> b" "b \<le> 2147483647" "flag = 0 - 1"
    "0 - modulus_pre < a" "a < modulus_pre"
    "0 - modulus_pre < res" "res < modulus_pre"
    "modular_mul_lib.ModularMulProgress a_pre b_pre modulus_pre a b res flag"
  have zero: "b = 0" using H(1,4) by linarith
  have result: "modular_mul_lib.ModularMul a_pre b_pre modulus_pre (res * flag)"
    by (rule modular_mul_lib.modular_mul_progress_finish__final_result[OF zero])
      (use H in auto)
  show "modular_mul_lib.ModularMul a_pre b_pre modulus_pre (res * (0 - 1))"
    using result H(6) by simp
qed

lemma proof_of_modular_mul_return_wit_2_split_goal_1: "vc.modular_mul_return_wit_2_split_goal_1"
  proof (intro allI impI)
  fix a_pre b_pre modulus_pre res a flag b :: int
  assume H: "b \<le> 0" "0 < modulus_pre" "modulus_pre * 2 \<le> 2147483647"
    "0 \<le> b" "b \<le> 2147483647" "flag = 1"
    "0 - modulus_pre < a" "a < modulus_pre"
    "0 - modulus_pre < res" "res < modulus_pre"
    "modular_mul_lib.ModularMulProgress a_pre b_pre modulus_pre a b res flag"
  have zero: "b = 0" using H(1,4) by linarith
  have result: "modular_mul_lib.ModularMul a_pre b_pre modulus_pre (res * flag)"
    by (rule modular_mul_lib.modular_mul_progress_finish__final_result[OF zero])
      (use H in auto)
  show "modular_mul_lib.ModularMul a_pre b_pre modulus_pre (res * 1)"
    using result H(6) by simp
qed

lemma proof_of_modular_mul_entail_wit_1_1 [modular_mul_goal_vc_proofs]: "vc.modular_mul_entail_wit_1_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal for a_pre b_pre modulus_pre
    using proof_of_modular_mul_entail_wit_1_1_split_goal_1
      [THEN spec, of a_pre, THEN spec, of b_pre, THEN spec, of modulus_pre]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_modular_mul_entail_wit_1_2 [modular_mul_goal_vc_proofs]: "vc.modular_mul_entail_wit_1_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal for a_pre b_pre modulus_pre
    using proof_of_modular_mul_entail_wit_1_2_split_goal_1
      [THEN spec, of a_pre, THEN spec, of b_pre, THEN spec, of modulus_pre]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_modular_mul_entail_wit_2_1 [modular_mul_goal_vc_proofs]: "vc.modular_mul_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m b flag a r
  proof -
    note S1 = proof_of_modular_mul_entail_wit_2_1_split_goal_1[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S2 = proof_of_modular_mul_entail_wit_2_1_split_goal_2[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S3 = proof_of_modular_mul_entail_wit_2_1_split_goal_3[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S4 = proof_of_modular_mul_entail_wit_2_1_split_goal_4[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S5 = proof_of_modular_mul_entail_wit_2_1_split_goal_5[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S6 = proof_of_modular_mul_entail_wit_2_1_split_goal_6[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S7 = proof_of_modular_mul_entail_wit_2_1_split_goal_7[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    show ?thesis using S1 S2 S3 S4 S5 S6 S7
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_modular_mul_entail_wit_2_2 [modular_mul_goal_vc_proofs]: "vc.modular_mul_entail_wit_2_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m b flag a r
  proof -
    note S1 = proof_of_modular_mul_entail_wit_2_2_split_goal_1[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S2 = proof_of_modular_mul_entail_wit_2_2_split_goal_2[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S3 = proof_of_modular_mul_entail_wit_2_2_split_goal_3[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S4 = proof_of_modular_mul_entail_wit_2_2_split_goal_4[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S5 = proof_of_modular_mul_entail_wit_2_2_split_goal_5[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S6 = proof_of_modular_mul_entail_wit_2_2_split_goal_6[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S7 = proof_of_modular_mul_entail_wit_2_2_split_goal_7[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    show ?thesis using S1 S2 S3 S4 S5 S6 S7
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_modular_mul_entail_wit_2_3 [modular_mul_goal_vc_proofs]: "vc.modular_mul_entail_wit_2_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m b flag a r
  proof -
    note S1 = proof_of_modular_mul_entail_wit_2_3_split_goal_1[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S2 = proof_of_modular_mul_entail_wit_2_3_split_goal_2[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S3 = proof_of_modular_mul_entail_wit_2_3_split_goal_3[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S4 = proof_of_modular_mul_entail_wit_2_3_split_goal_4[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S5 = proof_of_modular_mul_entail_wit_2_3_split_goal_5[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    show ?thesis using S1 S2 S3 S4 S5
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_modular_mul_entail_wit_2_4 [modular_mul_goal_vc_proofs]: "vc.modular_mul_entail_wit_2_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m b flag a r
  proof -
    note S1 = proof_of_modular_mul_entail_wit_2_4_split_goal_1[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S2 = proof_of_modular_mul_entail_wit_2_4_split_goal_2[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S3 = proof_of_modular_mul_entail_wit_2_4_split_goal_3[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S4 = proof_of_modular_mul_entail_wit_2_4_split_goal_4[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note S5 = proof_of_modular_mul_entail_wit_2_4_split_goal_5[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    show ?thesis using S1 S2 S3 S4 S5
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_modular_mul_return_wit_1 [modular_mul_goal_vc_proofs]: "vc.modular_mul_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m b flag a r
  proof -
    note S = proof_of_modular_mul_return_wit_1_split_goal_1[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11)]
    show ?thesis using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_modular_mul_return_wit_2 [modular_mul_goal_vc_proofs]: "vc.modular_mul_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ap bp m b flag a r
  proof -
    note S = proof_of_modular_mul_return_wit_2_split_goal_1[rule_format,
      OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11)]
    show ?thesis using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

end

end
