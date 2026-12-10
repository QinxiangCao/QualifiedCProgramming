From Stdlib Require Import ZArith List.
Import ListNotations.
Local Open Scope Z_scope.


From Stdlib Require Import Lia Znumtheory.
Lemma divisible_small_remainder__remainders : forall n d q r : Z,
  d <> 0 -> (d | n) -> n = q*d+r -> Z.abs r < Z.abs d -> r=0.
Proof.
  intros n d q r Hd [k Hk] He Hb.
  assert (Hr : r = (k-q)*d) by nia.
  rewrite Hr, Z.abs_mul in Hb.
  pose proof (Z.abs_nonneg (k-q)).
  pose proof (proj2 (Z.abs_pos d) Hd).
  destruct (Z.eq_dec (k-q) 0) as [Hz|Hz].
  - rewrite Hz in Hr. lia.
  - pose proof (proj2 (Z.abs_pos (k-q)) Hz). nia.
Qed.
