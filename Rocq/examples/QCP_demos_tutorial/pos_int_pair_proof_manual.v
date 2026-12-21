From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_tutorial Require Import pos_int_pair_goal.
From SimpleC.EE.QCP_demos_tutorial Require Import pos_int_pair_proof_auto.
From SimpleC.EE.QCP_demos_tutorial Require Import pos_int_pair_c_program.
Import naive_C_Rules.
#[local] Existing Instance pos_int_pair_c_program.ProgramCEnv | 0.
Require Import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_lib.
Local Open Scope sac.

Lemma proof_of_slow_sub_safety_wit_2_split_goal_1 : slow_sub_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_pos_int_pair.
  Intros_p Ha.
  Intros_p Hb.
  prop_apply_p (store_int_range (&(p # struct "int_pair" ->ₛ "a")) x0).
  Intros_p Hrange.
  dump_pre_spatial.
  change (x0 - 1 <= 2147483647).
  change (-2147483648 <= x0 <= 2147483647) in Hrange.
  lia.
Qed.

Lemma proof_of_slow_sub_safety_wit_2_split_goal_2 : slow_sub_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_slow_sub_safety_wit_2 : slow_sub_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_slow_sub_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_slow_sub_safety_wit_2_split_goal_2.
Qed.

Lemma proof_of_slow_sub_safety_wit_4_split_goal_1 : slow_sub_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_pos_int_pair.
  Intros_p Ha.
  Intros_p Hb.
  prop_apply_p (store_int_range (&(p # struct "int_pair" ->ₛ "b")) y0).
  Intros_p Hrange.
  dump_pre_spatial.
  change (y0 - 1 <= 2147483647).
  change (-2147483648 <= y0 <= 2147483647) in Hrange.
  lia.
Qed.

Lemma proof_of_slow_sub_safety_wit_4_split_goal_2 : slow_sub_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_slow_sub_safety_wit_4 : slow_sub_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_slow_sub_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_slow_sub_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_slow_sub_return_wit_1_split_goal_spatial : slow_sub_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hx : x0 = x - y) by lia.
  rewrite Hx, PreH1.
  cancel (store_pos_int_pair p (x - y) 0).
Qed.

Lemma proof_of_slow_sub_return_wit_1 : slow_sub_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_slow_sub_return_wit_1_split_goal_spatial.
Qed.

