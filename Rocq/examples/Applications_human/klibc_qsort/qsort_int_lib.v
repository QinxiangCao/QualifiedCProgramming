From Stdlib Require Import Vector.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_lib.
Import naive_C_Rules.
Import VectorNotations ListNotations.
Local Open Scope sac.
Local Open Scope Z_scope.

Definition int_repr (bytes : list Z) (v : Z) : Prop :=
  match bytes with
  | (b0 :: b1 :: b2 :: b3 :: nil)%list =>
      merge_n_bytes [b0; b1; b2; b3]%vector v /\ valid_signed_value 4 v
  | _ => False
  end.

Lemma int_element p v :
  p # Int |-> v --||--
  “ aligned_4 p ” && qsort_element_at (qsort_pure_repr int_repr) p 4 v.
Proof.
  change (store_integer 4 4 p v) with (p # Int |-> v).
  unfold store_integer.
  rewrite (store_number_as_uchar_bytes 4 4 (valid_signed_value 4) p v ltac:(lia)).
  rewrite byte_vector_ex_equiv. cbn [byte_vector_ex].
  unfold qsort_element_at, qsort_pure_repr.
  split.
  - Intros b0 b1 b2 b3.
    Exists ([b0; b1; b2; b3]%list).
    rewrite uchar_four. cbn [int_repr]. entailer!.
  - Intros bytes.
    destruct bytes as [|b0 [|b1 [|b2 [|b3 [|extra rest]]]]];
      cbn [int_repr] in *; try contradiction.
    Exists b0 b1 b2 b3. rewrite uchar_four. entailer!.
Qed.

Definition int_array_aligned (base count : Z) : Prop :=
  count <> 0 -> aligned_4 base.

Local Lemma int_aligned_offset base i :
  aligned_4 base -> aligned_4 (base + i * 4).
Proof.
  unfold aligned_4. intro H.
  rewrite Z.add_mod, H, Z.mul_mod by lia.
  change (4 mod 4) with 0. now rewrite Z.mul_0_r.
Qed.

Lemma int_slot_aligned base count p :
  int_array_aligned base count -> qsort_slot_address base count 4 p -> aligned_4 p.
Proof.
  intros Halign [i [Hi ->]]. apply int_aligned_offset, Halign. lia.
Qed.

Local Lemma int_array_cells base values :
  int_array_aligned base (Zlength values) ->
  forall i,
  store_array_rec StoreIntAsElement.storeA base (Z.of_nat i)
    (Z.of_nat i + Zlength values) values --||--
  store_array_rec
    (fun p k => qsort_element_at (qsort_pure_repr int_repr) (p + k * 4) 4)
    base (Z.of_nat i) (Z.of_nat i + Zlength values) values.
Proof.
  induction values as [|v rest IH]; intros Halign i.
  - reflexivity.
  - cbn [store_array_rec].
    replace (Z.of_nat i + Zlength (v :: rest)) with
      (Z.of_nat (S i) + Zlength rest) by (rewrite Zlength_cons; lia).
    replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
    assert (Hbase : aligned_4 base).
    { apply Halign. rewrite Zlength_cons. pose proof (Zlength_nonneg rest). lia. }
    pose proof (int_aligned_offset base (Z.of_nat i) Hbase) as Hslot.
    rewrite IH by (intro; exact Hbase).
    unfold StoreIntAsElement.storeA.
    change (sizeof(INT)) with 4.
    rewrite int_element.
    split; apply derivable1_sepcon_mono; try reflexivity; entailer!.
Qed.

Lemma int_array_base_aligned base count values :
  IntArray.full base count values |-- “ int_array_aligned base count ”.
Proof.
  prop_apply (IntArray.full_Zlength base count values). Intros. subst count.
  unfold IntArray.full, store_array, int_array_aligned.
  destruct values as [|v rest].
  - rewrite Zlength_nil. entailer!.
  - cbn [store_array_rec StoreIntAsElement.storeA].
    rewrite Z.mul_0_l, Z.add_0_r, int_element. entailer!.
Qed.

Lemma int_array_bytes base count values :
  count = Zlength values ->
  int_array_aligned base count ->
  IntArray.full base count values --||--
  EX rows : list (list Z),
    “ Forall2 int_repr rows values ” && UCharArray2.full base count 4 rows.
Proof.
  intros -> Halign.
  transitivity (EX rows : list (list Z),
    UCharArray2.full base (Zlength values) 4 rows **
    qsort_reprs (qsort_pure_repr int_repr) values rows).
  - rewrite qsort_reprs_array. unfold IntArray.full, store_array.
    exact (int_array_cells base values Halign 0).
  - split; Intros rows; Exists rows; rewrite qsort_reprs_pure; entailer!.
Qed.
