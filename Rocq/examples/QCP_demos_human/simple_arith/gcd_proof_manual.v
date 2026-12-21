From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import gcd_c_program.
#[local] Existing Instance gcd_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import gcd_goal.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import gcd_proof_auto.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_gcd_return_wit_1_split_goal_1 : gcd_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH1.
  rewrite (Z.gcd_comm y (Z.rem x y)).
  rewrite (Z.gcd_rem x y PreH2).
  apply Z.gcd_comm.
Qed.

Lemma proof_of_gcd_return_wit_1 : gcd_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_gcd_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_gcd_return_wit_2_split_goal_1 : gcd_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH1, Z.gcd_0_r.
  reflexivity.
Qed.

Lemma proof_of_gcd_return_wit_2 : gcd_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_gcd_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_gcd_partial_solve_wit_2_pure_split_goal_1 : gcd_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (Z.rem_bound_abs x y PreH2) as Hrem.
  destruct (Z_le_gt_dec 0 (Z.rem x y)) as [Hr | Hr].
  - lia.
  - rewrite Z.abs_neq in Hrem by lia.
    destruct (Z_le_gt_dec 0 y) as [Hy | Hy].
    + rewrite Z.abs_eq in Hrem by lia. lia.
    + rewrite Z.abs_neq in Hrem by lia. lia.
Qed.

Lemma proof_of_gcd_partial_solve_wit_2_pure : gcd_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_gcd_partial_solve_wit_2_pure_split_goal_1.
Qed.

