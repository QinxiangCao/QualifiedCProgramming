From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_lib.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

Definition qsort_byte_repr (bytes : list Z) (x : Z) : Assertion :=
  “ bytes = [x] /\ 0 <= x <= 255 ” && emp.

Lemma byte_element_at p a :
  qsort_element_at qsort_byte_repr p 1 a --||--
  “ 0 <= a <= 255 ” && (p # UChar |-> a).
Proof.
  unfold qsort_element_at, qsort_byte_repr.
  split.
  - Intros bytes.
    match goal with Hrepr : bytes = _ /\ _ |- _ =>
      destruct Hrepr as [-> Hrange]
    end.
    unfold UCharArray.full, store_array, StoreUCharAsElement.storeA.
    simpl. rewrite Z.add_0_r. entailer!.
  - Intros. Exists (a :: nil).
    unfold UCharArray.full, store_array, StoreUCharAsElement.storeA.
    simpl. rewrite Z.add_0_r. entailer!.
Qed.

Local Lemma uchar_array_cells p values :
  forall i,
  store_array_rec StoreUCharAsElement.storeA p (Z.of_nat i)
    (Z.of_nat i + Zlength values) values --||--
  store_array_rec (fun p k => qsort_element_at qsort_byte_repr (p + k * 1) 1)
    p (Z.of_nat i) (Z.of_nat i + Zlength values) values.
Proof.
  induction values as [|byte rest IH]; intro i.
  - reflexivity.
  - cbn [store_array_rec].
    replace (Z.of_nat i + Zlength (byte :: rest)) with
      (Z.of_nat (S i) + Zlength rest) by (rewrite Zlength_cons; lia).
    replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
    rewrite byte_element_at, <- IH.
    unfold StoreUCharAsElement.storeA at 1.
    change (sizeof(UCHAR)) with 1. rewrite Z.mul_1_r.
    split; apply derivable1_sepcon_mono; try reflexivity.
    + prop_apply (store_uchar_range (p + Z.of_nat i) byte).
      change Byte.max_unsigned with 255. entailer!.
    + entailer!.
Qed.

Lemma uchar_array_rows p values :
  UCharArray.full p (Zlength values) values --||--
  (EX rows : list (list Z),
    UCharArray2.full p (Zlength values) 1 rows **
    qsort_reprs qsort_byte_repr values rows).
Proof.
  rewrite qsort_reprs_array. apply (uchar_array_cells p values 0).
Qed.
