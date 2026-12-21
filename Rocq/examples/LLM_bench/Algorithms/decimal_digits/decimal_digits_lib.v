From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(** Decode the significant numeric digits of each fixed-width input row. *)
Definition DecimalRowValues (rows : list (list Z)) (lengths : list Z) : list Z :=
  map (fun row_length =>
    fold_left (fun value digit => 10 * value + digit)
      (sublist 0 (snd row_length) (fst row_length)) 0)
    (combine rows lengths).

Example decimal_row_upper_boundary :
  DecimalRowValues [[1;0;0;0;0;0;0;0;0;0]; [9;9;9;9;9;9;9;9;9;9]] [10;10] =
  [1000000000; 9999999999].
Proof. reflexivity. Qed.

From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.SL.PredModule Require Import ArrayLib Array2Lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope sac.

Lemma decimal_rows_flat_length rows width :
  Forall (fun row : list Z => Zlength row = width) rows ->
  Zlength (concat rows) = Zlength rows * width.
Proof.
  intros Hrows. induction Hrows; cbn [concat].
  - rewrite !Zlength_nil. lia.
  - rewrite Zlength_app, Zlength_cons, H, IHHrows. ring.
Qed.


Lemma decimal_rows_flatten rows x count width :
  Zlength rows = count -> 0 <= width ->
  IntArray2.full x count width rows |-- IntArray.full x (count * width) (concat rows).
Proof.
  intros Hlen Hw. apply IntArray2.full_flatten. exact Hw.
Qed.


Lemma decimal_rows_unflatten rows x count width :
  Zlength rows = count ->
  Forall (fun row : list Z => Zlength row = width) rows -> 0 <= width ->
  IntArray.full x (count * width) (concat rows) |-- IntArray2.full x count width rows.
Proof.
  intros Hcount Hrows Hw. apply IntArray2.full_unflatten; assumption.
Qed.

Lemma decimal_rows_lengths_from_map rows width :
  Forall (eq width) (map (@Zlength Z) rows) ->
  Forall (fun row : list Z => Zlength row = width) rows.
Proof.
  induction rows; cbn; intros H.
  - constructor.
  - inversion H; subst. constructor; [congruence | apply IHrows; assumption].
Qed.

Lemma decimal_rows_flat_row rows width i :
  Forall (fun row : list Z => Zlength row = width) rows -> 0 <= width ->
  0 <= i < Zlength rows ->
  Znth i rows [] = sublist (i * width) ((i + 1) * width) (concat rows).
Proof.
  intros Hrows Hw. revert i. induction Hrows as [|row rows Hrow Hrows IH]; intros i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. cbn [concat].
    destruct (Z.eq_dec i 0) as [-> | Hpos].
    + rewrite Znth0_cons. replace (0 * width) with 0 by lia.
      replace ((0 + 1) * width) with width by lia.
      rewrite <- Hrow. symmetry. apply sublist_app_exact1.
    + rewrite Znth_cons by lia. rewrite IH by lia.
      rewrite sublist_split_app_r with (len := width) by (try assumption; nia).
      replace (i * width - width) with ((i - 1) * width) by ring.
      replace ((i + 1) * width - width) with ((i - 1 + 1) * width) by ring. reflexivity.
Qed.

Lemma decimal_rows_concat_unique rows flat count width :
  0 < width -> Zlength rows = count -> Zlength flat = count * width ->
  Forall (fun row : list Z => Zlength row = width) rows ->
  (forall i, 0 <= i < count ->
    Znth i rows [] = sublist (i * width) ((i + 1) * width) flat) ->
  flat = concat rows.
Proof.
  intros Hw Hrows Hflat Hwidth Hview.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite decimal_rows_flat_length with (width := width) by exact Hwidth. lia.
  - intros k Hk.
    assert (Hr : 0 <= k / width < count).
    { split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; nia. }
    pose proof (Z.div_mod k width ltac:(lia)) as Hdivide.
    pose proof (Z.mod_pos_bound k width ltac:(lia)) as Hmod.
    pose proof (Hview (k / width) Hr) as Hold.
    pose proof (decimal_rows_flat_row rows width (k / width) Hwidth ltac:(lia) ltac:(lia)) as Hnew.
    assert (Hlength : Zlength (concat rows) = count * width)
      by (rewrite decimal_rows_flat_length with (width := width) by exact Hwidth; lia).
    apply (f_equal (fun row => Znth (k mod width) row 0)) in Hold, Hnew.
    rewrite Znth_sublist in Hold by nia.
    rewrite Znth_sublist in Hnew by nia.
    replace (k mod width + k / width * width) with k in Hold, Hnew by nia.
    congruence.
Qed.
