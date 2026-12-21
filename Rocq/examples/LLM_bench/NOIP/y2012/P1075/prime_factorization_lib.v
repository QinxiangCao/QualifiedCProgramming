From Stdlib Require Import ZArith.
Require Export SimpleC.EE.QCP_demos_LLM.simple_arith.test_prime_lib.
Local Open Scope Z_scope.

(** The output is the larger member of the two distinct prime factors.
    This relation describes the problem independently of trial division. *)
Definition LargerPrimeFactor (n answer : Z) : Prop :=
  exists smaller : Z,
    prime smaller /\ prime answer /\ smaller < answer /\
    n = smaller * answer.

From Stdlib Require Import Lia.
Lemma first_divisor_prime__final_result : forall n d : Z,
  2 <= d -> Z.divide d n -> ~ HasFactorBetween n 2 d -> prime d.
Proof.
  intros n d Hd Hdiv Hnone.
  apply prime_alt.
  split; [lia |].
  intros k Hk Hkd.
  apply Hnone.
  exists k.
  split; [lia |].
  split; [lia |].
  eapply Z.divide_trans; eauto.
Qed.
