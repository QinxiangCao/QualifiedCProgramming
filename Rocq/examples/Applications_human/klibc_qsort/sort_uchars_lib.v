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
    rewrite UCharArray.full_unfold, UCharArray.seg_empty.
    Intros. split_pure_spatial; [cancel | dump_pre_spatial; assumption].
  - Intros. Exists (a :: nil).
    rewrite UCharArray.full_unfold, UCharArray.seg_empty.
    repeat (split_pure_spatial || split_pures); try cancel; dump_pre_spatial; auto.
Qed.

Local Lemma uchar_array_cells p values :
  forall i,
  UCharArray.seg p (Z.of_nat i)
    (Z.of_nat i + Zlength values) values --||--
  indexed_seg (fun k => qsort_element_at qsort_byte_repr (p + k * 1) 1)
    (Z.of_nat i) (Z.of_nat i + Zlength values) values.
Proof.
  induction values as [|byte rest IH]; intro i.
  - reflexivity.
  - rewrite UCharArray.seg_unfold, indexed_seg_unfold.
    replace (Z.of_nat i + Zlength (byte :: rest)) with
      (Z.of_nat (S i) + Zlength rest) by (rewrite Zlength_cons; lia).
    replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
    rewrite byte_element_at, <- IH.
    split.
    + prop_apply_p (store_uchar_range (p + Z.of_nat i * 1) byte). Intros.
      change Byte.max_unsigned with 255 in *.
      split_pure_spatial; [cancel | dump_pre_spatial; assumption].
    + Intros. cancel.
Qed.

Lemma uchar_array_rows p values :
  UCharArray.full p (Zlength values) values --||--
  (EX rows : list (list Z),
    UCharArray2.full p (Zlength values) 1 rows **
    qsort_reprs qsort_byte_repr values rows).
Proof.
  rewrite qsort_reprs_array. apply (uchar_array_cells p values 0).
Qed.
