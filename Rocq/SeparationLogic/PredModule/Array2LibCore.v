(** Derived two-dimensional array predicates. *)
Require Import Stdlib.Strings.String.
Require Import Corelib.Init.Datatypes.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap ListLib.
From compcert.lib Require Import Integers.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem CommonAssertion StoreAux.
From SimpleC.SL.PredModule Require Import ArrayLib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Import ListNotations.
Local Open Scope list.

Module Type Array2LibCoreSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (CRules: SeparationLogicSig)
  (DePredSig : DerivedPredSig ArchImpl Endian CRules)
  (SLibSig : StoreLibSig ArchImpl Endian CRules DePredSig)
  (ALibSig : ArrayLibSig ArchImpl Endian CRules DePredSig SLibSig).

Import CRules.
Import DePredSig.
Import SLibSig.
Import ALibSig.
Local Open Scope sac_scope.

Section GeneralArray2Rows.
  Variable (B : Type).
  Variable (P : Z -> B -> Assertion).
  Variable (U : Z -> Assertion).
  Hypothesis P_to_U : forall i b, P i b |-- U i.

  Lemma store_array_rec_to_undef_array_rec : forall lo hi (l : list B),
    indexed_seg P lo hi l |--
    indexed_undef_seg U lo hi (Z.to_nat (hi - lo)).
  Proof.
    intros.
    prop_apply (store_array_rec_length B P lo hi l).
    Intros.
    match goal with
    | Hlen : Z.of_nat (length l) = hi - lo |- _ =>
        revert lo hi Hlen
    end.
    induction l; intros; simpl.
    - match goal with Hlen : _ |- _ => simpl in Hlen end.
      replace (Z.to_nat (hi - lo)) with 0%nat by lia.
      simpl.
      entailer!.
    - match goal with Hlen : _ |- _ => simpl in Hlen end.
      replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
      simpl.
      sep_apply P_to_U.
      sep_apply IHl; try lia.
      entailer!.
  Qed.

  Lemma store_array_to_undef_array : forall n (l : list B),
    indexed_full P n l |-- indexed_undef_full U n.
  Proof.
    intros.
    unfold indexed_full, indexed_undef_full.
    sep_apply store_array_rec_to_undef_array_rec.
    replace (n - 0) with n by lia.
    entailer!.
  Qed.

  Lemma store_undef_array_rec_split_to_missing_i : forall lo i hi,
    lo <= i < hi ->
    indexed_undef_seg U lo hi (Z.to_nat (hi - lo)) |--
      U i ** indexed_undef_missing_i U i lo hi (Z.to_nat (hi - lo)).
  Proof.
    intros.
    revert H.
    set (len := Z.to_nat (hi - lo)).
    assert (len = Z.to_nat (hi - lo)) by lia.
    clearbody len.
    revert H.
    revert lo i hi; induction len; intros; simpl.
    - entailer!.
    - pose proof Z_le_lt_eq_dec lo i ltac:(lia) as [? | ?].
      + Right.
        sep_apply (IHlen (lo + 1) i hi); try lia.
        entailer!.
      + Left.
        subst i.
        entailer!.
  Qed.

  Lemma store_undef_array_split_to_missing_i : forall i n,
    0 <= i < n ->
    indexed_undef_full U n |--
      U i ** indexed_undef_missing_i U i 0 n (Z.to_nat n).
  Proof.
    intros.
    unfold indexed_undef_full.
    replace (Z.to_nat n) with (Z.to_nat (n - 0)) by lia.
    sep_apply (store_undef_array_rec_split_to_missing_i 0 i n); try lia.
    entailer!.
  Qed.
End GeneralArray2Rows.

Module Array2Lib (EC: ELEMENT_CELL).

Import EC.
Module ElemArray := ArrayLib EC.

Definition row_addr (x : addr) (m i : Z) : addr :=
  x + i * m * sizeA.

Definition row_at (x : addr) (m i : Z) (row : list A) : Assertion :=
  ElemArray.full (row_addr x m i) m row.

Lemma row_at_shift x m shift i row :
  row_at (x + shift * (m * sizeA)) m (i - shift) row =
  row_at x m i row.
Proof.
  unfold row_at. f_equal. unfold row_addr.
  change (@eq Z (x + shift * (m * sizeA) + (i - shift) * m * sizeA)%Z
                (x + i * m * sizeA)%Z).
  ring.
Qed.

Definition mixed_row_at
  (x : addr) (m i : Z) (row : list (option A)) : Assertion :=
  ElemArray.mixed_full (row_addr x m i) m row.

Definition undef_row_at (x : addr) (m i : Z) : Assertion :=
  ElemArray.undef_full (row_addr x m i) m.

Lemma undef_row_at_shift x m shift i :
  undef_row_at (x + shift * (m * sizeA)) m (i - shift) =
  undef_row_at x m i.
Proof.
  unfold undef_row_at. f_equal. unfold row_addr.
  change (@eq Z (x + shift * (m * sizeA) + (i - shift) * m * sizeA)%Z
                (x + i * m * sizeA)%Z).
  ring.
Qed.

Definition full (x : addr) (n m : Z) (rows : list (list A)) : Assertion :=
  indexed_full (row_at x m) n rows.

Definition missing_i
  (x : addr) (i lo hi m : Z) (rows : list (list A)) : Assertion :=
  indexed_missing_i (row_at x m) i lo hi rows.

Definition missing (x : addr) (holes : list Z) (lo hi m : Z)
    (rows : list (list A)) : Assertion :=
  indexed_missing (list A) (row_at x m) holes lo hi rows.

Lemma missing_empty x n m rows :
  missing x [] 0 n m rows --||-- full x n m rows.
Proof. apply indexed_missing_empty. Qed.

Lemma missing_singleton x i lo hi m rows :
  lo <= i < hi -> missing x [i] lo hi m rows --||-- missing_i x i lo hi m rows.
Proof. apply indexed_missing_singleton. Qed.

Lemma missing_split x holes lo hi m i rows :
  lo <= i < hi -> ~ In i holes ->
  missing x holes lo hi m rows |--
  ElemArray.full (row_addr x m i) m (Znth (i - lo) rows []) **
  missing x (i :: holes) lo hi m rows.
Proof. apply (indexed_missing_split (list A) (row_at x m)). Qed.

Lemma missing_merge x holes lo hi m i row rows :
  lo <= i < hi -> ~ In i holes ->
  ElemArray.full (row_addr x m i) m row ** missing x (i :: holes) lo hi m rows |--
  missing x holes lo hi m (replace_Znth (i - lo) row rows).
Proof. apply (indexed_missing_merge (list A) (row_at x m)). Qed.

Definition mixed_full
  (x : addr) (n m : Z) (rows : list (list (option A))) : Assertion :=
  indexed_full (mixed_row_at x m) n rows.

Definition mixed_missing_i
  (x : addr) (i lo hi m : Z) (rows : list (list (option A))) : Assertion :=
  indexed_missing_i (mixed_row_at x m) i lo hi rows.

Definition undef_full (x : addr) (n m : Z) : Assertion :=
  indexed_undef_full (undef_row_at x m) n.

Definition undef_missing_i (x : addr) (i lo hi m : Z) : Assertion :=
  indexed_undef_missing_i (undef_row_at x m) i lo hi (Z.to_nat (hi - lo)).

Lemma full_Zlength : forall x n m rows,
  full x n m rows |-- “ Zlength rows = n ”.
Proof.
  intros.
  unfold full.
  apply store_array_Zlength.
Qed.

Lemma mixed_full_Zlength : forall x n m rows,
  mixed_full x n m rows |-- “ Zlength rows = n ”.
Proof.
  intros.
  unfold mixed_full.
  apply store_array_Zlength.
Qed.

Lemma missing_i_Zlength : forall x i lo hi m rows,
  missing_i x i lo hi m rows |-- “ Zlength rows = hi - lo ”.
Proof.
  intros.
  unfold missing_i.
  apply store_array_missing_i_rec_Zlength.
Qed.

Lemma mixed_missing_i_Zlength : forall x i lo hi m rows,
  mixed_missing_i x i lo hi m rows |-- “ Zlength rows = hi - lo ”.
Proof.
  intros.
  unfold mixed_missing_i.
  apply store_array_missing_i_rec_Zlength.
Qed.

Lemma full_valid : forall x n m rows,
  full x n m rows |-- “ 0 <= n ”.
Proof.
  intros.
  unfold full.
  apply store_array_valid.
Qed.

Lemma mixed_full_valid : forall x n m rows,
  mixed_full x n m rows |-- “ 0 <= n ”.
Proof.
  intros.
  unfold mixed_full.
  apply store_array_valid.
Qed.

Lemma row_at_to_undef_row_at : forall x m i row,
  row_at x m i row |-- undef_row_at x m i.
Proof.
  intros.
  unfold row_at, undef_row_at.
  apply ElemArray.full_to_undef_full.
Qed.

Lemma mixed_row_at_to_undef_row_at : forall x m i row,
  mixed_row_at x m i row |-- undef_row_at x m i.
Proof.
  intros.
  unfold mixed_row_at, undef_row_at.
  apply ElemArray.mixed_full_to_undef_full.
Qed.

Lemma full_split_to_missing_i : forall x i n m rows,
  0 <= i < n ->
  full x n m rows |--
    ElemArray.full (row_addr x m i) m (Znth i rows nil) **
    missing_i x i 0 n m rows.
Proof.
  intros.
  unfold full, missing_i, row_at.
  eapply (store_array_split_to_missing_i
    (list A) (row_at x m) i n rows nil); eauto.
Qed.

Lemma missing_i_merge_to_full : forall x i n m rows row,
  0 <= i < n ->
  ElemArray.full (row_addr x m i) m row **
  missing_i x i 0 n m rows |--
    full x n m (replace_Znth i row rows).
Proof.
  intros.
  unfold full, missing_i, row_at.
  eapply (store_array_missing_i_merge_to_array
    (list A) (row_at x m) i n row rows); eauto.
Qed.

Lemma mixed_full_split_to_mixed_missing_i : forall x i n m rows,
  0 <= i < n ->
  mixed_full x n m rows |--
    ElemArray.mixed_full (row_addr x m i) m (Znth i rows nil) **
    mixed_missing_i x i 0 n m rows.
Proof.
  intros.
  unfold mixed_full, mixed_missing_i, mixed_row_at.
  eapply (store_array_split_to_missing_i
    (list (option A)) (mixed_row_at x m) i n rows nil); eauto.
Qed.

Lemma mixed_missing_i_merge_to_mixed_full : forall x i n m rows row,
  0 <= i < n ->
  ElemArray.mixed_full (row_addr x m i) m row **
  mixed_missing_i x i 0 n m rows |--
    mixed_full x n m (replace_Znth i row rows).
Proof.
  intros.
  unfold mixed_full, mixed_missing_i, mixed_row_at.
  eapply (store_array_missing_i_merge_to_array
    (list (option A)) (mixed_row_at x m) i n row rows); eauto.
Qed.

Lemma undef_full_split_to_undef_missing_i : forall x i n m,
  0 <= i < n ->
  undef_full x n m |--
  ElemArray.undef_full (row_addr x m i) m **
    undef_missing_i x i 0 n m.
Proof.
  intros.
  unfold undef_full, undef_missing_i.
  sep_apply (store_undef_array_split_to_missing_i
    (undef_row_at x m) i n); try lia.
  replace (Z.to_nat n) with (Z.to_nat (n - 0)) by lia.
  unfold undef_row_at.
  entailer!.
Qed.

Lemma full_to_undef_full : forall x n m rows,
  full x n m rows |-- undef_full x n m.
Proof.
  intros.
  unfold full, undef_full.
  eapply (store_array_to_undef_array
    (list A) (row_at x m) (undef_row_at x m)).
  intros.
  apply row_at_to_undef_row_at.
Qed.

Lemma mixed_full_to_undef_full : forall x n m rows,
  mixed_full x n m rows |-- undef_full x n m.
Proof.
  intros.
  unfold mixed_full, undef_full.
  eapply (store_array_to_undef_array
    (list (option A)) (mixed_row_at x m) (undef_row_at x m)).
  intros.
  apply mixed_row_at_to_undef_row_at.
Qed.

Lemma undef_full_valid : forall x n m,
  undef_full x n m |-- “ 0 <= n ”.
Proof.
  intros.
  unfold undef_full, indexed_undef_full.
  destruct (Z_le_gt_dec 0 n) as [Hn | Hn].
  - entailer!.
  - replace (Z.to_nat n) with 0%nat by lia.
    simpl.
    entailer!.
Qed.

(** Row conversions and contiguous two-dimensional storage. *)
Local Lemma undef_rows_to_mixed k x lo hi m :
  indexed_undef_seg (undef_row_at x m) lo hi k |--
  indexed_seg (mixed_row_at x m) lo hi
    (repeat (repeat None (Z.to_nat m)) k).
Proof.
  revert x lo hi m. induction k; intros; cbn [repeat indexed_undef_seg indexed_seg].
  - Intros. split_pure_spatial; [cancel | dump_pre_spatial; assumption].
  - unfold undef_row_at at 1. unfold mixed_row_at at 1.
    sep_apply (ElemArray.undef_full_to_mixed_full (row_addr x m lo) m).
    sep_apply (IHk x (lo + 1) hi m).
    cancel.
Qed.

Lemma undef_full_to_mixed_full x n m :
  undef_full x n m |--
  mixed_full x n m (repeat (repeat None (Z.to_nat m)) (Z.to_nat n)).
Proof.
  unfold undef_full, mixed_full, indexed_undef_full, indexed_full.
  apply undef_rows_to_mixed.
Qed.

Local Lemma mixed_rows_to_rows rows x lo hi m :
  indexed_seg (mixed_row_at x m) lo hi (map (map (@Some A)) rows) |--
  indexed_seg (row_at x m) lo hi rows.
Proof.
  revert x lo hi m. induction rows; intros; cbn [map indexed_seg].
  - Intros. split_pure_spatial; [cancel | dump_pre_spatial; assumption].
  - unfold mixed_row_at at 1. unfold row_at at 1.
    sep_apply (ElemArray.mixed_full_to_full (row_addr x m lo) m a).
    sep_apply (IHrows x (lo + 1) hi m).
    cancel.
Qed.

Lemma mixed_full_to_full x n m rows :
  mixed_full x n m (map (map (@Some A)) rows) |-- full x n m rows.
Proof.
  unfold mixed_full, full, indexed_full. apply mixed_rows_to_rows.
Qed.

Local Lemma rows_flatten rows x lo hi m :
  Zlength rows = hi - lo -> 0 <= m ->
  indexed_seg (row_at x m) lo hi rows |--
  ElemArray.full (row_addr x m lo) ((hi - lo) * m) (concat rows).
Proof.
  revert x lo hi m. induction rows as [|row rows IH]; intros x lo hi m Hlen Hm.
  - cbn [indexed_seg concat]. rewrite ElemArray.full_empty.
    Intros. split_pure_spatial; [cancel | dump_pre_spatial; lia].
  - cbn [indexed_seg concat]. rewrite Zlength_cons in Hlen.
    sep_apply (IH x (lo + 1) hi m ltac:(lia) Hm).
    unfold row_at, row_addr.
    replace (x + (lo + 1) * m * sizeA) with
      (x + lo * m * sizeA + m * sizeA) by ring.
    replace ((hi - (lo + 1)) * m) with ((hi - lo) * m - m) by ring.
    sep_apply_r_atomic (ElemArray.full_merge_to_full
      (x + lo * m * sizeA) m ((hi - lo) * m) row (concat rows)
      ltac:(pose proof (Zlength_nonneg rows); nia)).
    cancel (ElemArray.full (x + lo * m * sizeA) m row).
    cancel.
Qed.

Lemma full_flatten x n m rows :
  0 <= m -> full x n m rows |-- ElemArray.full x (n * m) (concat rows).
Proof.
  intros Hm. prop_apply (full_Zlength x n m rows). Intros_p Hlen.
  unfold full, indexed_full.
  pose proof (rows_flatten rows x 0 n m ltac:(lia) Hm) as H.
  unfold row_addr in H.
  replace (x + 0 * m * sizeA) with x in H by lia.
  replace ((n - 0) * m) with (n * m) in H by ring. exact H.
Qed.

Local Lemma rows_concat_length rows m :
  Forall (fun row : list A => Zlength row = m) rows ->
  Zlength (concat rows) = Zlength rows * m.
Proof.
  intros Hrows. induction Hrows; cbn [concat].
  - rewrite !Zlength_nil. lia.
  - rewrite Zlength_app, Zlength_cons, H, IHHrows. ring.
Qed.

Local Lemma rows_unflatten rows x lo m :
  Forall (fun row : list A => Zlength row = m) rows -> 0 <= m ->
  ElemArray.full (row_addr x m lo) (Zlength rows * m) (concat rows) |--
  indexed_seg (row_at x m) lo (lo + Zlength rows) rows.
Proof.
  intros Hrows Hm. revert x lo.
  induction Hrows as [|row rows Hrow Hrows IH]; intros x lo.
  - cbn [concat indexed_seg]. rewrite Zlength_nil, ElemArray.full_empty.
    Intros. split_pure_spatial; [cancel | dump_pre_spatial; lia].
  - cbn [concat indexed_seg]. rewrite Zlength_cons.
    unfold row_addr at 1.
    sep_apply (ElemArray.full_split_to_full (x + lo * m * sizeA) m
      ((Zlength rows + 1) * m) (row ++ concat rows)
      ltac:(pose proof (Zlength_nonneg rows); nia)).
    assert (Htail : Zlength (concat rows) = Zlength rows * m)
      by (apply rows_concat_length; exact Hrows).
    replace (sublist 0 m (row ++ concat rows)) with row.
    2: { rewrite <- Hrow. symmetry. apply sublist_app_exact1. }
    replace (sublist m ((Zlength rows + 1) * m) (row ++ concat rows)) with (concat rows).
    2: {
      replace ((Zlength rows + 1) * m) with (Zlength (row ++ concat rows))
        by (rewrite Zlength_app; nia).
      rewrite <- Hrow. symmetry.
      rewrite sublist_split_app_r with (len := Zlength row)
        by (try reflexivity; rewrite Zlength_app;
            pose proof (Zlength_nonneg (concat rows)); lia).
      rewrite Zlength_app.
      replace (Zlength row - Zlength row) with 0 by lia.
      replace (Zlength row + Zlength (concat rows) - Zlength row)
        with (Zlength (concat rows)) by lia.
      apply sublist_self. reflexivity.
    }
    replace ((Zlength rows + 1) * m - m) with (Zlength rows * m) by ring.
    assert (Haddr : (row_addr x m (lo + 1) = x + lo * m * sizeA + m * sizeA)%Z)
      by (change (@eq Z (x + (lo + 1) * m * sizeA)%Z
                        (x + lo * m * sizeA + m * sizeA)%Z); ring).
    rewrite <- Haddr.
    sep_apply (IH x (lo + 1)).
    replace (lo + Z.succ (Zlength rows)) with (lo + 1 + Zlength rows) by lia.
    fold (row_addr x m lo).
    fold (row_at x m lo row).
    cancel (row_at x m lo row).
    cancel.
Qed.

Lemma full_unflatten x n m rows :
  Zlength rows = n ->
  Forall (fun row : list A => Zlength row = m) rows -> 0 <= m ->
  ElemArray.full x (n * m) (concat rows) |-- full x n m rows.
Proof.
  intros Hlen Hrows Hm.
  pose proof (rows_unflatten rows x 0 m Hrows Hm) as H.
  unfold row_addr in H.
  replace (x + 0 * m * sizeA) with x in H by lia.
  rewrite Hlen, Z.add_0_l in H. exact H.
Qed.

End Array2Lib.

End Array2LibCoreSig.
