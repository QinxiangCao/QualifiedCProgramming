Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1082 Require Import congruence_equation_goal.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1082 Require Import congruence_equation_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1082.congruence_equation_lib.
Local Open Scope sac.

Lemma proof_of_modular_product_return_wit_1_split_goal_1 : modular_product_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hproduct : 0 <= value * multiplier) by nia.
  pose proof (Z.rem_bound_pos (value * multiplier) modulus
    Hproduct ltac:(lia)) as Hresidue.
  apply signed_last_nbits_eq.
  - lia.
  - change (-2147483648 <= Z.rem (value * multiplier) modulus < 2147483648).
    lia.
Qed.

Lemma proof_of_modular_product_return_wit_1_split_goal_2 : modular_product_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hproduct : 0 <= value * multiplier) by nia.
  pose proof (Z.rem_bound_pos (value * multiplier) modulus
    Hproduct ltac:(lia)) as Hresidue.
  rewrite signed_last_nbits_eq.
  - lia.
  - lia.
  - change (-2147483648 <= Z.rem (value * multiplier) modulus < 2147483648).
    lia.
Qed.

Lemma proof_of_modular_product_return_wit_1_split_goal_3 : modular_product_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hproduct : 0 <= value * multiplier) by nia.
  pose proof (Z.rem_bound_pos (value * multiplier) modulus
    Hproduct ltac:(lia)) as Hresidue.
  rewrite signed_last_nbits_eq.
  - lia.
  - lia.
  - change (-2147483648 <= Z.rem (value * multiplier) modulus < 2147483648).
    lia.
Qed.

Lemma proof_of_modular_product_return_wit_1 : modular_product_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_product_return_wit_1_split_goal_1.
  - Goal_apply proof_of_modular_product_return_wit_1_split_goal_2.
  - Goal_apply proof_of_modular_product_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_modular_inverse_entail_wit_1_split_goal_1 : modular_inverse_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.mul_0_r, Z.rem_0_l, Z.rem_same by lia.
  reflexivity.
Qed.

Lemma proof_of_modular_inverse_entail_wit_1_split_goal_2 : modular_inverse_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.mul_1_r.
  reflexivity.
Qed.

Lemma proof_of_modular_inverse_entail_wit_1 : modular_inverse_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_inverse_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_modular_inverse_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_modular_inverse_entail_wit_2_split_goal_1 : modular_inverse_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite <- PreH3.
  assert (Hnum : 0 <= x0 - retval + b) by lia.
  pose proof (Z.mod_pos_bound (x0 - retval + b) b ltac:(lia)) as Hrange.
  rewrite (Z.rem_mod_nonneg (x0 - retval + b) b) by lia.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  rewrite (Z.rem_mod_nonneg r0 r1) by lia.
  pose proof (Z.mod_pos_bound r0 r1 ltac:(lia)) as Hrmod.
  rewrite !Z.rem_mod_nonneg by nia.
  rewrite !Z.rem_mod_nonneg in PreH18, PreH19 by nia.
  rewrite Z.quot_div_nonneg in PreH3 by lia.
  rewrite Z.rem_mod_nonneg in PreH3 by
    (try lia; apply Z.mul_nonneg_nonneg; try lia; apply Z.div_pos; lia).
  rewrite Z.mul_mod_idemp_r by lia.
  replace (a * (x0 - retval + b))
    with (a * (x0 - retval) + a * b) by ring.
  rewrite Z.mod_add by lia.
  rewrite PreH3.
  apply inverse_remainder_congruence__inverse_transitions; lia.
Qed.

Lemma proof_of_modular_inverse_entail_wit_2_split_goal_2 : modular_inverse_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite <- PreH3.
  assert (Hnum : 0 <= x0 - retval + b) by lia.
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound (x0 - retval + b) b ltac:(lia)) as Hrange.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  lia.
Qed.

Lemma proof_of_modular_inverse_entail_wit_2_split_goal_3 : modular_inverse_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite <- PreH3.
  assert (Hnum : 0 <= x0 - retval + b) by lia.
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound (x0 - retval + b) b ltac:(lia)) as Hrange.
  rewrite signed_last_nbits_eq by (try lia; cbn; lia).
  lia.
Qed.

Lemma proof_of_modular_inverse_entail_wit_2_split_goal_4 : modular_inverse_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Z.gcd_comm, Z.gcd_mod, Z.gcd_comm by lia.
  exact PreH13.
Qed.

Lemma proof_of_modular_inverse_entail_wit_2_split_goal_5 : modular_inverse_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound r0 r1 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_modular_inverse_entail_wit_2_split_goal_6 : modular_inverse_entail_wit_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound r0 r1 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_modular_inverse_entail_wit_2 : modular_inverse_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_inverse_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_modular_inverse_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_modular_inverse_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_modular_inverse_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_modular_inverse_entail_wit_2_split_goal_5.
  - Goal_apply proof_of_modular_inverse_entail_wit_2_split_goal_6.
Qed.

Lemma proof_of_modular_inverse_return_wit_1_split_goal_1 : modular_inverse_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hr1 : r1 = 0) by lia.
  subst r1.
  rewrite Z.gcd_0_r, Z.abs_eq in PreH10 by lia.
  subst r0.
  apply least_positive_inverse_of_residue__inverse_final_result; try lia.
  rewrite Z.rem_mod_nonneg in PreH15 by nia.
  rewrite Z.rem_small in PreH15 by lia.
  exact PreH15.
Qed.

Lemma proof_of_modular_inverse_return_wit_1 : modular_inverse_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_modular_inverse_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_modular_inverse_partial_solve_wit_1_pure_split_goal_1 : modular_inverse_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_modular_inverse_partial_solve_wit_1_pure : modular_inverse_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_modular_inverse_partial_solve_wit_1_pure_split_goal_1.
Qed.
