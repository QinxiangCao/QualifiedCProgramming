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
From SimpleC.EE.LLM_bench.NOIP.y2012.P1075 Require Import prime_factorization_goal.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1075 Require Import prime_factorization_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1075.prime_factorization_lib.
Local Open Scope sac.

Lemma proof_of_largest_prime_factor_entail_wit_1_split_goal_1 : largest_prime_factor_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply no_factor_between_empty. lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_1_split_goal_2 : largest_prime_factor_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  exact (prime_ge_2 p PreH3).
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_1_split_goal_3 : largest_prime_factor_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (prime_ge_2 p PreH3) as Hp.
  pose proof (prime_ge_2 q PreH4) as Hq.
  nia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_largest_prime_factor_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_largest_prime_factor_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_largest_prime_factor_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2_split_goal_1 : largest_prime_factor_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite <- PreH9.
  exact (no_factor_between_snoc n 2 d PreH4 PreH4 PreH1 PreH11).
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2_split_goal_2 : largest_prime_factor_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hdneq : d <> p).
  {
    intro Heq. apply PreH1. rewrite PreH9, Heq.
    apply Z.rem_divide; [lia |].
    exists q. ring.
  }
  lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_largest_prime_factor_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_largest_prime_factor_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_largest_prime_factor_return_wit_1_split_goal_1 : largest_prime_factor_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hdiv : Z.divide d (p * q)).
  { apply Z.rem_divide; [lia |]. rewrite <- PreH9. exact PreH1. }
  assert (Hdprime : prime d).
  { eapply first_divisor_prime__final_result; [exact PreH4 | exact Hdiv |].
    rewrite <- PreH9. exact PreH11. }
  destruct (prime_mult d Hdprime p q Hdiv) as [Hdp | Hdq].
  - assert (Hdeq : d = p) by (eapply prime_div_prime; eauto).
    subst d.
    assert (Hquot : (p * q) ÷ p = q).
    { rewrite Z.mul_comm. apply Z.quot_mul. lia. }
    rewrite Hquot.
    unfold LargerPrimeFactor.
    exists p.
    split; [exact PreH6 |].
    split; [exact PreH7 |].
    split; [exact PreH8 | reflexivity].
  - assert (Hdeq : d = q) by (eapply prime_div_prime; eauto).
    lia.
Qed.

Lemma proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_largest_prime_factor_return_wit_1_split_goal_1.
Qed.
