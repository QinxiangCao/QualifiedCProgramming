From Stdlib Require Import ZArith List.
Import ListNotations.
Local Open Scope Z_scope.


From Stdlib Require Import Lia Znumtheory.
From Stdlib Require Import Lia.
Lemma divisible_small_remainder__remainders : forall n d q r : Z,
  Z.divide d n -> n = q * d + r -> Z.abs r < Z.abs d -> r = 0.
Proof.
  intros n d q r [k Hk] Heq Hbound.
  assert (Hdiv : Z.divide d r).
  { exists (k - q). nia. }
  destruct (Z.eq_dec r 0) as [Hz | Hnz]; [exact Hz |].
  pose proof (Zdivide_bounds d r Hdiv Hnz). lia.
Qed.
Lemma gcd_zero_inputs__zero_and_guards : forall a b : Z,
  Z.gcd a b = 0 -> a = 0 /\ b = 0.
Proof.
  intros a b Hg.
  pose proof (Z.gcd_divide_l a b) as [ka Ha].
  pose proof (Z.gcd_divide_r a b) as [kb Hb].
  rewrite Hg in Ha, Hb.
  split; lia.
Qed.
