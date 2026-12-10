From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_sub_ui_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_sub_ui_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpz_sub_ui_return_wit_1 : mpz_sub_ui_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  replace (-(b0 - za)) with
    (za - b0) by lia.
  rewrite PreH2.
  cancel.
Qed.
