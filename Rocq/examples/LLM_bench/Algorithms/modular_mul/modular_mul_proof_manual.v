From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.modular_mul Require Import modular_mul_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_lib.
Local Open Scope sac.

Lemma proof_of_modular_mul_entail_wit_1_1_split_goal_1 : modular_mul_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ModularMulProgress.
  exists 0.
  ring.
Qed.

Lemma proof_of_modular_mul_entail_wit_1_1 : modular_mul_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_mul_entail_wit_1_1_split_goal_1.
Qed.

Lemma proof_of_modular_mul_entail_wit_1_2_split_goal_1 : modular_mul_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ModularMulProgress.
  exists 0.
  ring.
Qed.

Lemma proof_of_modular_mul_entail_wit_1_2 : modular_mul_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_mul_entail_wit_1_2_split_goal_1.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_1_split_goal_1 : modular_mul_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  rewrite zdiv_equiv by lia.
  subst flag.
  eapply modular_mul_progress_odd_step__odd_transition; eauto; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_1_split_goal_2 : modular_mul_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (Z.rem_bound_abs (res + a_2) modulus ltac:(lia)) as Hres_rem.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_1_split_goal_3 : modular_mul_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (Z.rem_bound_abs (res + a_2) modulus ltac:(lia)) as Hres_rem.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_1_split_goal_4 : modular_mul_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (Z.rem_bound_abs (a_2 + a_2) modulus ltac:(lia)) as Ha_rem.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_1_split_goal_5 : modular_mul_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (Z.rem_bound_abs (a_2 + a_2) modulus ltac:(lia)) as Ha_rem.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_1_split_goal_6 : modular_mul_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  pose proof
    (Z.div_le_upper_bound b_2 2 b_2 ltac:(lia) ltac:(lia)) as Hhalf_le.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_1_split_goal_7 : modular_mul_entail_wit_2_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_1 : modular_mul_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_mul_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_modular_mul_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_modular_mul_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_modular_mul_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_modular_mul_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_modular_mul_entail_wit_2_1_split_goal_6.
  - Goal_apply proof_of_modular_mul_entail_wit_2_1_split_goal_7.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_2_split_goal_1 : modular_mul_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  rewrite zdiv_equiv by lia.
  subst flag.
  eapply modular_mul_progress_odd_step__odd_transition; eauto; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_2_split_goal_2 : modular_mul_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (Z.rem_bound_abs (res + a_2) modulus ltac:(lia)) as Hres_rem.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_2_split_goal_3 : modular_mul_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (Z.rem_bound_abs (res + a_2) modulus ltac:(lia)) as Hres_rem.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_2_split_goal_4 : modular_mul_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (Z.rem_bound_abs (a_2 + a_2) modulus ltac:(lia)) as Ha_rem.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_2_split_goal_5 : modular_mul_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (Z.rem_bound_abs (a_2 + a_2) modulus ltac:(lia)) as Ha_rem.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_2_split_goal_6 : modular_mul_entail_wit_2_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  pose proof
    (Z.div_le_upper_bound b_2 2 b_2 ltac:(lia) ltac:(lia)) as Hhalf_le.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_2_split_goal_7 : modular_mul_entail_wit_2_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_2 : modular_mul_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_mul_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_modular_mul_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_modular_mul_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_modular_mul_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_modular_mul_entail_wit_2_2_split_goal_5.
  - Goal_apply proof_of_modular_mul_entail_wit_2_2_split_goal_6.
  - Goal_apply proof_of_modular_mul_entail_wit_2_2_split_goal_7.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_3_split_goal_1 : modular_mul_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hbmod : Z.rem b_2 2 = 0).
  {
    pose proof
      (Z.rem_bound_pos b_2 2 ltac:(lia) ltac:(lia)) as Hbmod_bound.
    lia.
  }
  subst flag.
  eapply modular_mul_progress_even_step__even_transition; eauto; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_3_split_goal_2 : modular_mul_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (z_rem_strict_bounds__even_transition (a_2 + a_2) modulus ltac:(lia))
    as Hmod_bound.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_3_split_goal_3 : modular_mul_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (z_rem_strict_bounds__even_transition (a_2 + a_2) modulus ltac:(lia))
    as Hmod_bound.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_3_split_goal_4 : modular_mul_entail_wit_2_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.quot_le_upper_bound; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_3_split_goal_5 : modular_mul_entail_wit_2_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_3 : modular_mul_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_mul_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_modular_mul_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_modular_mul_entail_wit_2_3_split_goal_3.
  - Goal_apply proof_of_modular_mul_entail_wit_2_3_split_goal_4.
  - Goal_apply proof_of_modular_mul_entail_wit_2_3_split_goal_5.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_4_split_goal_1 : modular_mul_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hbmod : Z.rem b_2 2 = 0).
  {
    pose proof
      (Z.rem_bound_pos b_2 2 ltac:(lia) ltac:(lia)) as Hbmod_bound.
    lia.
  }
  subst flag.
  eapply modular_mul_progress_even_step__even_transition; eauto; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_4_split_goal_2 : modular_mul_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (z_rem_strict_bounds__even_transition (a_2 + a_2) modulus ltac:(lia))
    as Hmod_bound.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_4_split_goal_3 : modular_mul_entail_wit_2_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (z_rem_strict_bounds__even_transition (a_2 + a_2) modulus ltac:(lia))
    as Hmod_bound.
  lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_4_split_goal_4 : modular_mul_entail_wit_2_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.quot_le_upper_bound; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_4_split_goal_5 : modular_mul_entail_wit_2_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_modular_mul_entail_wit_2_4 : modular_mul_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_mul_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_modular_mul_entail_wit_2_4_split_goal_2.
  - Goal_apply proof_of_modular_mul_entail_wit_2_4_split_goal_3.
  - Goal_apply proof_of_modular_mul_entail_wit_2_4_split_goal_4.
  - Goal_apply proof_of_modular_mul_entail_wit_2_4_split_goal_5.
Qed.

Lemma proof_of_modular_mul_return_wit_1_split_goal_1 : modular_mul_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (b_2 = 0) by lia.
  subst b_2.
  subst flag.
  eapply modular_mul_progress_finish__final_result with
      (current_multiplicand := a_2) (remaining_multiplier := 0) (sign := -1).
  - reflexivity.
  - right. reflexivity.
  - lia.
  - assumption.
Qed.

Lemma proof_of_modular_mul_return_wit_1 : modular_mul_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_mul_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_modular_mul_return_wit_2_split_goal_1 : modular_mul_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (b_2 = 0) by lia.
  subst b_2.
  subst flag.
  eapply modular_mul_progress_finish__final_result with
      (current_multiplicand := a_2) (remaining_multiplier := 0) (sign := 1).
  - reflexivity.
  - left. reflexivity.
  - lia.
  - assumption.
Qed.

Lemma proof_of_modular_mul_return_wit_2 : modular_mul_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_mul_return_wit_2_split_goal_1.
Qed.
