From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_tutorial Require Import given_mark_strong_goal.
From SimpleC.EE.QCP_demos_tutorial Require Import given_mark_strong_proof_auto.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_bounded_power_of_two_return_wit_1 : bounded_power_of_two_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists 3.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; reflexivity || lia.
Qed.

Lemma proof_of_given_from_of_two_marked_calls_safety_wit_1_split_goal_1 : given_from_of_two_marked_calls_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hshift : forall t : Z, 0 < t -> t < 10 ->
      8 <= Z.shiftl 1 (t + 2) <= 2048).
  { intros t Hlo Hhi.
    assert (Ht : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/
                 t = 6 \/ t = 7 \/ t = 8 \/ t = 9) by lia.
    repeat destruct Ht as [Ht | Ht]; subst t; cbn; lia. }
  pose proof (Hshift first_t ltac:(lia) ltac:(lia)).
  pose proof (Hshift second_t ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_given_from_of_two_marked_calls_safety_wit_1_split_goal_2 : given_from_of_two_marked_calls_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hshift : forall t : Z, 0 < t -> t < 10 ->
      8 <= Z.shiftl 1 (t + 2) <= 2048).
  { intros t Hlo Hhi.
    assert (Ht : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/
                 t = 6 \/ t = 7 \/ t = 8 \/ t = 9) by lia.
    repeat destruct Ht as [Ht | Ht]; subst t; cbn; lia. }
  pose proof (Hshift first_t ltac:(lia) ltac:(lia)).
  pose proof (Hshift second_t ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_given_from_of_two_marked_calls_safety_wit_1 : given_from_of_two_marked_calls_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_given_from_of_two_marked_calls_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_given_from_of_two_marked_calls_safety_wit_1_split_goal_2.
Qed.
