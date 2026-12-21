(* Public-API regression checks for the element-cell / indexed-array migration.
   These are library checks, independent of any generated C verification case. *)
From SimpleC.Verification Require Import StrategyPrelude.
Import naive_C_Rules.
Local Open Scope sac_scope.

Lemma uchar_zero4_to_int_singleton : forall p,
  aligned_4 p ->
  UCharArray.full p 4 (repeat 0 4%nat) |--
  IntArray.full p 1 (0 :: nil).
Proof.
  intros p Halign.
  sep_apply_l_atomic (uchar_full_to_store_integer 4 4 p
    (Vector.const 0 4) 0 ltac:(lia) Halign
    ltac:(reflexivity)
    ltac:(unfold valid_signed_value; vm_compute; split; congruence)).
  change ((p # Int |-> 0) |-- IntArray.full p 1 (0 :: nil)).
  rewrite (IntArray.full_unfold p 1 nil 0).
  rewrite (IntArray.seg_empty p 1 1).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma uchar_zero8_to_int64_singleton : forall p,
  aligned_4 p ->
  UCharArray.full p 8 (repeat 0 8%nat) |--
  Int64Array.full p 1 (0 :: nil).
Proof.
  intros p Halign.
  sep_apply_l_atomic (uchar_full_to_store_integer 8 4 p
    (Vector.const 0 8) 0 ltac:(lia) Halign
    ltac:(reflexivity)
    ltac:(unfold valid_signed_value; vm_compute; split; congruence)).
  change ((p # Int64 |-> 0) |-- Int64Array.full p 1 (0 :: nil)).
  rewrite (Int64Array.full_unfold p 1 nil 0).
  rewrite (Int64Array.seg_empty p 1 1).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; reflexivity.
Qed.

Lemma int_shape_exposes_values : forall p n,
  IntArray.full_shape p n |--
  EX values : list Z, “ Zlength values = n ” && IntArray.full p n values.
Proof.
  intros p n. apply IntArray.full_shape_to_full.
Qed.
