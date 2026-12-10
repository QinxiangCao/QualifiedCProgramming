From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_ui_sub_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_ui_sub_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpz_ui_sub_return_wit_1 : mpz_ui_sub_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  replace ((- zb + a0))
    with (a0 - zb) by lia.
  rewrite PreH1.
  cancel.
Qed.
