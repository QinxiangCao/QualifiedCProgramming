From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(** Decode the existing C character rows; no answer computation occurs here. *)
Definition PlantGardenRows (bytes : list Z) (n m : Z) : list (list Z) :=
  map (fun row => sublist (row * (m + 1)) ((row + 1) * (m + 1)) bytes) (Zrange 0 n).

(** Exact decoding of the physical (m + 1)-byte row stride. The character-matrix
    predicate exists in Array2Lib but the selected C strategy set only supports
    integer matrices; this relation connects standard byte-array ownership to
    the nested mathematical garden without changing the C representation. *)
Definition PlantGardenLayout (bytes : list Z) (g : list (list Z)) (n m : Z) : Prop :=
  Zlength bytes = n * (m + 1) /\ Zlength g = n /\
  (forall x, 0 <= x < n -> Zlength (Znth x g []) = (m + 1)) /\
  (forall x y, 0 <= x < n -> 0 <= y < (m + 1) ->
    Znth y (Znth x g []) 0 = Znth ((m + 1) * x + y) bytes 0).

(** Plantable/blocked character codes on the active garden rectangle. *)
Definition PlantCells (g : list (list Z)) (n m : Z) : Prop :=
  forall x y, 0 <= x < n -> 0 <= y < m ->
    48 <= Znth y (Znth x g []) 0 <= 49.

(** A closed horizontal or vertical segment consists entirely of plantable cells. *)
Definition PlantHorizontal (g : list (list Z)) (x lo hi : Z) : Prop :=
  forall y, lo <= y <= hi -> Znth y (Znth x g []) 0 = 48.
Definition PlantVertical (g : list (list Z)) (y lo hi : Z) : Prop :=
  forall x, lo <= x <= hi -> Znth y (Znth x g []) 0 = 48.

(** The five/six endpoints in the problem statement, using zero-based coordinates. *)
Definition PlantLegalC (g : list (list Z)) (n m x1 x2 y y1 y2 : Z) : Prop :=
  0 <= x1 /\ x1 + 1 < x2 < n /\ 0 <= y /\ y < y1 < m /\ y < y2 < m /\
  PlantHorizontal g x1 y y1 /\ PlantHorizontal g x2 y y2 /\
  PlantVertical g y x1 x2.
Definition PlantLegalF (g : list (list Z)) (n m x1 x2 x3 y y1 y2 : Z) : Prop :=
  PlantLegalC g n m x1 x2 y y1 y2 /\ x2 < x3 < n /\ PlantVertical g y x1 x3.

(** Membership in the actual planted-cell sets. *)
Definition PlantCCell (x1 x2 y y1 y2 x z : Z) : Prop :=
  (x = x1 /\ y <= z <= y1) \/ (x = x2 /\ y <= z <= y2) \/
  (z = y /\ x1 <= x <= x2).
Definition PlantFCell (x1 x2 x3 y y1 y2 x z : Z) : Prop :=
  (x = x1 /\ y <= z <= y1) \/ (x = x2 /\ y <= z <= y2) \/
  (z = y /\ x1 <= x <= x3).

(** This injectivity condition is the counting connection between tuples and sets.
    Every legal shape is such a set by the problem definition; this condition
    excludes counting one planted-cell set under two endpoint descriptions. *)
Definition PlantShapeEncoding (g : list (list Z)) (n m : Z) : Prop :=
  (forall a b c d e a' b' c' d' e',
     PlantLegalC g n m a b c d e -> PlantLegalC g n m a' b' c' d' e' ->
     (forall x y, PlantCCell a b c d e x y <-> PlantCCell a' b' c' d' e' x y) ->
     a = a' /\ b = b' /\ c = c' /\ d = d' /\ e = e') /\
  (forall a b t c d e a' b' t' c' d' e',
     PlantLegalF g n m a b t c d e -> PlantLegalF g n m a' b' t' c' d' e' ->
     (forall x y, PlantFCell a b t c d e x y <-> PlantFCell a' b' t' c' d' e' x y) ->
     a = a' /\ b = b' /\ t = t' /\ c = c' /\ d = d' /\ e = e').

(** Counts of legal shapes with fixed lower arm row and spine column. These are
    finite sums of the original legal endpoint tuples, not run-length formulas. *)
Definition PlantCAt (g : list (list Z)) (n m x2 y : Z) : Z :=
  sum (fun x1 => 0 <= x1 < n) (fun x1 =>
  sum (fun y1 => 0 <= y1 < m) (fun y1 =>
  sum (fun y2 => 0 <= y2 < m /\ PlantLegalC g n m x1 x2 y y1 y2) (fun _ => 1))).
Definition PlantFAt (g : list (list Z)) (n m x2 y : Z) : Z :=
  sum (fun x1 => 0 <= x1 < n) (fun x1 =>
  sum (fun x3 => 0 <= x3 < n) (fun x3 =>
  sum (fun y1 => 0 <= y1 < m) (fun y1 =>
  sum (fun y2 => 0 <= y2 < m /\ PlantLegalF g n m x1 x2 x3 y y1 y2) (fun _ => 1)))).

Definition PlantSpec (g : list (list Z)) (n m cs fs outc outf : Z) : Prop :=
  PlantShapeEncoding g n m /\
  outc = cs * ((sum (fun y => 0 <= y < m)
    (fun y => sum (fun x => 0 <= x < n) (fun x => PlantCAt g n m x y))) mod 998244353) /\
  outf = fs * ((sum (fun y => 0 <= y < m)
    (fun y => sum (fun x => 0 <= x < n) (fun x => PlantFAt g n m x y))) mod 998244353).

(** Number of possible endpoints for an arm/spine starting at a cell. *)
Definition PlantRight (g : list (list Z)) (m x y : Z) : Z :=
  sum (fun z => y + 1 <= z < m /\ PlantHorizontal g x y z) (fun _ => 1).
Definition PlantDown (g : list (list Z)) (n x y : Z) : Z :=
  sum (fun z => x + 1 <= z < n /\ PlantVertical g y x z) (fun _ => 1).

(** The completed suffix of the run tables, including a partial current row. *)
Definition PlantRuns (g r d : list (list Z)) (n m row col : Z) : Prop :=
  Zlength r = n /\ Zlength d = n /\
  (forall x, 0 <= x < n ->
    Zlength (Znth x r []) = m /\ Zlength (Znth x d []) = m) /\
  (forall x y, 0 <= x < n -> 0 <= y < m ->
    (row < x \/ (row = x /\ col < y)) ->
    Znth y (Znth x r []) 0 = PlantRight g m x y /\
    Znth y (Znth x d []) 0 = PlantDown g n x y /\
    0 <= Znth y (Znth x r []) 0 <= m - 1 /\
    0 <= Znth y (Znth x d []) 0 <= n - 1).

(** Eligible upper arms whose spine reaches the given row. *)
Definition PlantUpper (g : list (list Z)) (m row col : Z) : Z :=
  sum (fun top => 0 <= top < row - 1) (fun top =>
  sum (fun z => col + 1 <= z < m /\ PlantHorizontal g top col z /\
       PlantVertical g col top row) (fun _ => 1)).

(** Counts on complete preceding columns and on the current column's row prefix. *)
Definition PlantPrefix (g : list (list Z)) (n m col row cc ff : Z) : Prop :=
  cc = ((sum (fun y => 0 <= y < col)
        (fun y => sum (fun x => 0 <= x < n) (fun x => PlantCAt g n m x y))) +
        sum (fun x => 0 <= x < row) (fun x => PlantCAt g n m x col)) mod 998244353 /\
  ff = ((sum (fun y => 0 <= y < col)
        (fun y => sum (fun x => 0 <= x < n) (fun x => PlantFAt g n m x y))) +
        sum (fun x => 0 <= x < row) (fun x => PlantFAt g n m x col)) mod 998244353.

From Stdlib Require Import Lia.
Lemma filtered_sum_if__geometry_counts : forall lo hi (P : Z -> Prop) f,
  sum (fun z => lo <= z < hi /\ P z) f =
  sum (fun z => lo <= z < hi) (fun z => if prop_dec (P z) then f z else 0).
Proof.
  intros lo hi P f. unfold sum. cbn [enum finite_Z_range' finite_Z_range].
  induction (Zrange lo hi) as [|a l IH]; simpl; auto.
  destruct (prop_dec (P a)); simpl; rewrite IH; lia.
Qed.
Lemma filtered_sum_narrow__geometry_counts : forall lo mid hi (P : Z -> Prop) f,
  lo <= mid <= hi -> (forall z, lo <= z < mid -> ~ P z) ->
  sum (fun z => lo <= z < hi /\ P z) f =
  sum (fun z => mid <= z < hi /\ P z) f.
Proof.
  intros lo mid hi P f Hmid Hzero.
  rewrite !filtered_sum_if__geometry_counts.
  rewrite (sum_Z_range_split lo mid hi) by exact Hmid.
  rewrite (sum_Z_range_eq_zero lo mid); [ring|].
  intros z Hz. destruct (prop_dec (P z)); [exfalso; eapply Hzero; eauto|reflexivity].
Qed.
Lemma filtered_sum_ext__geometry_counts : forall lo hi (P Q : Z -> Prop) f,
  (forall z, lo <= z < hi -> (P z <-> Q z)) ->
  sum (fun z => lo <= z < hi /\ P z) f =
  sum (fun z => lo <= z < hi /\ Q z) f.
Proof.
  intros lo hi P Q f H. rewrite !filtered_sum_if__geometry_counts.
  apply sum_ext. intros z Hz.
  specialize (H z Hz). destruct (prop_dec (P z)), (prop_dec (Q z)); tauto.
Qed.
Lemma filtered_sum_false__geometry_counts : forall lo hi (P : Z -> Prop) f,
  (forall z, lo <= z < hi -> ~ P z) ->
  sum (fun z => lo <= z < hi /\ P z) f = 0.
Proof.
  intros lo hi P f H. rewrite filtered_sum_if__geometry_counts.
  apply sum_Z_range_eq_zero. intros z Hz.
  destruct (prop_dec (P z)); [exfalso; exact (H z Hz p)|reflexivity].
Qed.
Lemma Plant_layout_default_read__geometry_counts : forall bytes g n m x y def,
  PlantGardenLayout bytes g n m -> 0 <= x < n -> 0 <= y < (m + 1) ->
  Znth y (Znth x g def) 0 = Znth ((m + 1)*x+y) bytes 0.
Proof.
  intros bytes g n m x y def [_ [Hlen [_ Hread]]] Hx Hy.
  rewrite (Znth_indep g x def []); [apply Hread; assumption|lia].
Qed.
Lemma PlantPrefix_row_step__geometry_counts : forall g n m j i cc ff,
  0 <= i -> PlantPrefix g n m j i cc ff ->
  PlantPrefix g n m j (i+1)
    ((cc + PlantCAt g n m i j) mod 998244353)
    ((ff + PlantFAt g n m i j) mod 998244353).
Proof.
  intros g n m j i cc ff Hi [HC HF]. unfold PlantPrefix.
  rewrite !sum_Z_range_extend_right by lia.
  subst cc ff. split; rewrite Z.add_mod_idemp_l by lia; f_equal; ring.
Qed.
Lemma PlantUpper_small__geometry_counts : forall g m i j,
  i < 2 -> PlantUpper g m i j = 0.
Proof.
  intros. unfold PlantUpper. apply sum_Z_range_empty. lia.
Qed.
Lemma PlantUpper_blocked__geometry_counts : forall g m i j k,
  k <= i -> (forall top, 0 <= top < i-1 -> top <= k) ->
  Znth j (Znth k g []) 0 <> 48 -> PlantUpper g m i j = 0.
Proof.
  intros g m i j k Hki Htop Hblock. unfold PlantUpper.
  apply sum_Z_range_eq_zero. intros top Ht.
  apply filtered_sum_false__geometry_counts. intros z Hz [Hhor Hvert].
  apply Hblock. apply Hvert. split; [apply Htop; exact Ht|exact Hki].
Qed.
Lemma PlantUpper_step__geometry_counts : forall g m i j,
  2 <= i -> Znth j (Znth i g []) 0 = 48 ->
  Znth j (Znth (i-1) g []) 0 = 48 ->
  PlantUpper g m i j = PlantUpper g m (i-1) j + PlantRight g m (i-2) j.
Proof.
  intros g m i j Hi Hcur Hprev. unfold PlantUpper, PlantRight.
  match goal with |- sum _ ?f = _ =>
    pose proof (sum_Z_range_extend_right 0 (i-2) f ltac:(lia)) as Hsum end.
  replace (i-2+1) with (i-1) in Hsum by lia. rewrite Hsum.
  f_equal.
  - replace (i-1-1) with (i-2) by lia.
    apply sum_ext. intros top Htop.
    apply filtered_sum_ext__geometry_counts. intros z Hz.
    unfold PlantVertical. split.
    + intros [HH HV]. split; [exact HH|]. intros x Hx. apply HV. lia.
    + intros [HH HV]. split; [exact HH|]. intros x Hx.
      destruct (Z.eq_dec x i); [subst; exact Hcur|apply HV; lia].
  - apply filtered_sum_ext__geometry_counts. intros z Hz. split.
    + tauto.
    + intros HH. split; [exact HH|]. intros x Hx.
      destruct (Z.eq_dec x i); [subst; exact Hcur|].
      destruct (Z.eq_dec x (i-1)); [subst; exact Hprev|].
      replace x with (i-2) by lia. apply HH. lia.
Qed.
Lemma PlantRight_range__geometry_counts : forall g m x j,
  0 <= j < m -> PlantRight g m x j =
  sum (fun z => 0 <= z < m /\ (j < z /\ PlantHorizontal g x j z)) (fun _ => 1).
Proof.
  intros. unfold PlantRight. symmetry.
  rewrite (filtered_sum_narrow__geometry_counts 0 (j+1) m) by (intros; lia).
  apply filtered_sum_ext__geometry_counts. intros; intuition lia.
Qed.
Lemma PlantC_top__geometry_counts : forall g n m i j top,
  0 <= i < n -> 0 <= j < m ->
  sum (fun y1 => 0 <= y1 < m) (fun y1 =>
    sum (fun y2 => 0 <= y2 < m /\ PlantLegalC g n m top i j y1 y2) (fun _ => 1)) =
  if prop_dec (0 <= top /\ top+1 < i /\ PlantVertical g j top i)
  then PlantRight g m top j * PlantRight g m i j else 0.
Proof.
  intros g n m i j top Hi Hj.
  transitivity (sum (fun y1 => 0 <= y1 < m) (fun y1 =>
    if prop_dec (0 <= top /\ top+1 < i /\ PlantVertical g j top i)
    then (if prop_dec (j < y1 /\ PlantHorizontal g top j y1)
      then PlantRight g m i j else 0) else 0)).
  - apply sum_ext. intros y1 Hy1.
    rewrite (PlantRight_range__geometry_counts g m i j Hj).
    destruct (prop_dec (0 <= top /\ top+1 < i /\ PlantVertical g j top i)) as [Ht|Ht].
    + destruct (prop_dec (j < y1 /\ PlantHorizontal g top j y1)) as [Hy|Hy].
      * apply filtered_sum_ext__geometry_counts. intros y2 Hy2.
        unfold PlantLegalC. intuition lia.
      * apply filtered_sum_false__geometry_counts. intros y2 Hy2 HL.
        unfold PlantLegalC in HL. apply Hy. tauto.
    + apply filtered_sum_false__geometry_counts. intros y2 Hy2 HL.
      unfold PlantLegalC in HL. apply Ht. intuition lia.
  - destruct (prop_dec (0 <= top /\ top+1 < i /\ PlantVertical g j top i)) as [Ht|Ht].
    + rewrite (PlantRight_range__geometry_counts g m top j Hj).
      rewrite filtered_sum_if__geometry_counts.
      rewrite <- sum_factor_r. apply sum_ext. intros y1 Hy1.
      destruct (prop_dec (j < y1 /\ PlantHorizontal g top j y1)); ring.
    + apply sum_zero.
Qed.
Lemma PlantCAt_product__geometry_counts : forall g n m i j,
  0 <= i < n -> 0 <= j < m ->
  PlantCAt g n m i j = PlantUpper g m i j * PlantRight g m i j.
Proof.
  intros g n m i j Hi Hj. unfold PlantCAt.
  transitivity (sum (fun top => 0 <= top < n) (fun top =>
    if prop_dec (0 <= top /\ top+1 < i /\ PlantVertical g j top i)
    then PlantRight g m top j * PlantRight g m i j else 0)).
  - apply sum_ext. intros top Htop. apply PlantC_top__geometry_counts; assumption.
  - destruct (Z_lt_dec i 2) as [Hsmall|Hlarge].
    + rewrite PlantUpper_small__geometry_counts by lia. rewrite Z.mul_0_l.
      apply sum_Z_range_eq_zero. intros top Htop.
      destruct (prop_dec (0 <= top /\ top+1 < i /\ PlantVertical g j top i)); [intuition lia|reflexivity].
    + rewrite (sum_Z_range_split 0 (i-1) n) by lia.
      rewrite (sum_Z_range_eq_zero (i-1) n).
      2: { intros top Htop.
           destruct (prop_dec (0 <= top /\ top+1 < i /\ PlantVertical g j top i)); [intuition lia|reflexivity]. }
      rewrite Z.add_0_r. unfold PlantUpper. rewrite <- sum_factor_r.
      apply sum_ext. intros top Htop.
      destruct (prop_dec (0 <= top /\ top+1 < i /\ PlantVertical g j top i)) as [Ht|Ht].
      * f_equal. unfold PlantRight.
        apply filtered_sum_ext__geometry_counts. intros z Hz. tauto.
      * assert (Hzero : sum (fun z => j+1 <= z < m /\
          PlantHorizontal g top j z /\ PlantVertical g j top i) (fun _ => 1) = 0).
        { apply filtered_sum_false__geometry_counts. intros z Hz Hlegal. apply Ht. intuition lia. }
        rewrite Hzero. ring.
Qed.
Lemma PlantF_vertical__geometry_counts : forall g n m top i bot j y1 y2,
  PlantLegalF g n m top i bot j y1 y2 <->
  PlantLegalC g n m top i j y1 y2 /\ i < bot < n /\ PlantVertical g j i bot.
Proof.
  intros. unfold PlantLegalF. split.
  - intros [HC [Hb HV]]. split; [exact HC|]. split; [exact Hb|].
    intros x Hx. apply HV. unfold PlantLegalC in HC. intuition lia.
  - intros [HC [Hb HV]]. split; [exact HC|]. split; [exact Hb|].
    intros x Hx. destruct (Z_le_dec x i).
    + destruct HC as [_ [_ [_ [_ [_ [_ [_ HC]]]]]]]. apply HC. lia.
    + apply HV. lia.
Qed.
Lemma PlantFAt_product__geometry_counts : forall g n m i j,
  0 <= i < n -> 0 <= j < m ->
  PlantFAt g n m i j = PlantCAt g n m i j * PlantDown g n i j.
Proof.
  intros g n m i j Hi Hj. unfold PlantFAt, PlantCAt.
  rewrite <- sum_factor_r. apply sum_ext. intros top Htop.
  transitivity (sum (fun bot => 0 <= bot < n) (fun bot =>
    if prop_dec (i < bot /\ PlantVertical g j i bot) then
    sum (fun y1 => 0 <= y1 < m) (fun y1 =>
      sum (fun y2 => 0 <= y2 < m /\ PlantLegalC g n m top i j y1 y2) (fun _ => 1)) else 0)).
  - apply sum_ext. intros bot Hbot.
    destruct (prop_dec (i < bot /\ PlantVertical g j i bot)) as [Hb|Hb].
    + apply sum_ext. intros y1 Hy1. apply filtered_sum_ext__geometry_counts.
      intros y2 Hy2. rewrite PlantF_vertical__geometry_counts. intuition lia.
    + apply sum_Z_range_eq_zero. intros y1 Hy1.
      apply filtered_sum_false__geometry_counts. intros y2 Hy2 HF.
      apply Hb. apply PlantF_vertical__geometry_counts in HF. tauto.
  - assert (Hdown : PlantDown g n i j =
      sum (fun bot => 0 <= bot < n /\ (i < bot /\ PlantVertical g j i bot)) (fun _ => 1)).
    { unfold PlantDown. symmetry.
      rewrite (filtered_sum_narrow__geometry_counts 0 (i+1) n) by (intros; lia).
      apply filtered_sum_ext__geometry_counts. intros; intuition lia. }
    rewrite Hdown.
    transitivity (sum (fun bot => 0 <= bot < n)
      (fun bot =>
      (sum (fun y1 => 0 <= y1 < m) (fun y1 =>
        sum (fun y2 => 0 <= y2 < m /\ PlantLegalC g n m top i j y1 y2) (fun _ => 1))) *
      (if prop_dec (i < bot /\ PlantVertical g j i bot) then 1 else 0))).
    + apply sum_ext. intros bot Hbot. destruct (prop_dec (i < bot /\ PlantVertical g j i bot)); ring.
    + rewrite sum_factor_l. f_equal.
      rewrite filtered_sum_if__geometry_counts. reflexivity.
Qed.
Lemma PlantRuns_read__geometry_counts : forall g r d n m x y def,
  PlantRuns g r d n m (-1) (m-1) -> 0 <= x < n -> 0 <= y < m ->
  Znth y (Znth x r def) 0 = PlantRight g m x y /\
  Znth y (Znth x d def) 0 = PlantDown g n x y.
Proof.
  intros g r d n m x y def [Hr [Hd [_ Hread]]] Hx Hy.
  rewrite (Znth_indep r x def []) by lia.
  rewrite (Znth_indep d x def []) by lia.
  specialize (Hread x y Hx Hy ltac:(left; lia)). tauto.
Qed.
Lemma Plant_prefix_mod_step__geometry_counts : forall g n m i j cc ff u rr dd,
  0 <= i < n -> 0 <= j < m -> PlantPrefix g n m j i cc ff ->
  u = PlantUpper g m i j mod 998244353 ->
  rr = PlantRight g m i j -> dd = PlantDown g n i j ->
  PlantPrefix g n m j (i+1)
    ((cc + ((u*rr) mod 998244353)) mod 998244353)
    ((ff + ((u*rr) mod 998244353)*dd) mod 998244353).
Proof.
  intros g n m i j cc ff u rr dd Hi Hj HP Hu Hr Hd.
  pose proof (PlantPrefix_row_step__geometry_counts g n m j i cc ff ltac:(lia) HP) as HS.
  rewrite PlantFAt_product__geometry_counts in HS by assumption.
  rewrite !PlantCAt_product__geometry_counts in HS by assumption.
  subst u rr dd.
  replace ((cc + ((PlantUpper g m i j mod 998244353 * PlantRight g m i j) mod 998244353)) mod 998244353)
    with ((cc + PlantUpper g m i j * PlantRight g m i j) mod 998244353).
  2: { rewrite Z.mul_mod_idemp_l by lia.
       rewrite Z.add_mod_idemp_r by lia. reflexivity. }
  replace ((ff + ((PlantUpper g m i j mod 998244353 * PlantRight g m i j) mod 998244353) * PlantDown g n i j) mod 998244353)
    with ((ff + (PlantUpper g m i j * PlantRight g m i j) * PlantDown g n i j) mod 998244353).
  2: { rewrite Z.mul_mod_idemp_l by lia.
       match goal with |- (?a + ?b) mod ?p = (?a + ?c) mod ?p =>
         rewrite (Z.add_mod a b p), (Z.add_mod a c p) by lia end.
       rewrite Z.mul_mod_idemp_l by lia. reflexivity. }
  exact HS.
Qed.
Lemma PlantCAt_blocked__geometry_counts : forall g n m i j,
  Znth j (Znth i g []) 0 <> 48 -> PlantCAt g n m i j = 0.
Proof.
  intros g n m i j Hb. unfold PlantCAt.
  apply sum_Z_range_eq_zero. intros top Htop.
  apply sum_Z_range_eq_zero. intros y1 Hy1.
  apply filtered_sum_false__geometry_counts. intros y2 Hy2 HC.
  unfold PlantLegalC in HC. destruct HC as [_ [_ [_ [Hy [Hy2' [_ [HH _]]]]]]].
  apply Hb. apply HH. lia.
Qed.
Lemma PlantFAt_blocked__geometry_counts : forall g n m i j,
  Znth j (Znth i g []) 0 <> 48 -> PlantFAt g n m i j = 0.
Proof.
  intros g n m i j Hb. unfold PlantFAt.
  apply sum_Z_range_eq_zero. intros top Htop.
  apply sum_Z_range_eq_zero. intros bot Hbot.
  apply sum_Z_range_eq_zero. intros y1 Hy1.
  apply filtered_sum_false__geometry_counts. intros y2 Hy2 HF.
  destruct HF as [HC _]. unfold PlantLegalC in HC.
  destruct HC as [_ [_ [_ [Hy [Hy2' [_ [HH _]]]]]]].
  apply Hb. apply HH. lia.
Qed.
Lemma Plant_cell_open__geometry_counts : forall bytes g n m x y def,
  PlantGardenLayout bytes g n m -> 0 <= x < n -> 0 <= y < (m + 1) ->
  48 <= Znth y (Znth x g def) 0 <= 49 ->
  Znth ((m + 1)*x+y) bytes 0 <> 49 -> Znth y (Znth x g []) 0 = 48.
Proof.
  intros bytes g n m x y def HL Hx Hy Hb Hnot.
  rewrite (Plant_layout_default_read__geometry_counts bytes g n m x y def HL Hx Hy) in Hb.
  rewrite (Plant_layout_default_read__geometry_counts bytes g n m x y [] HL Hx Hy). lia.
Qed.
Lemma Plant_counts_nonneg__geometry_counts : forall g n m i j,
  0 <= PlantRight g m i j /\ 0 <= PlantDown g n i j /\
  0 <= PlantUpper g m i j /\ 0 <= PlantCAt g n m i j /\ 0 <= PlantFAt g n m i j.
Proof.
  intros. repeat split.
  - unfold PlantRight. apply sum_nonneg. intros; lia.
  - unfold PlantDown. apply sum_nonneg. intros; lia.
  - unfold PlantUpper. repeat (apply sum_nonneg; intros); lia.
  - unfold PlantCAt. repeat (apply sum_nonneg; intros); lia.
  - unfold PlantFAt. repeat (apply sum_nonneg; intros); lia.
Qed.
Lemma PlantShapeEncoding_geometry__shape_encoding : forall g n m,
  PlantShapeEncoding g n m.
Proof.
  intros g n m. split.
  - intros a b c d e a' b' c' d' e' L L' E.
    unfold PlantLegalC in L, L'.
    destruct L as (Ha & Hab & Hc & Hd & He & _).
    destruct L' as (Ha' & Hab' & Hc' & Hd' & He' & _).
    assert (Hac : PlantCCell a' b' c' d' e' a c).
    { apply (proj1 (E a c)). unfold PlantCCell. left. split; lia. }
    assert (Hac' : PlantCCell a b c d e a' c').
    { apply (proj2 (E a' c')). unfold PlantCCell. left. split; lia. }
    assert (AA : a = a').
    { unfold PlantCCell in Hac, Hac'. intuition lia. }
    assert (CC : c = c').
    { unfold PlantCCell in Hac, Hac'. intuition lia. }
    subst a' c'.
    assert (Hbc : PlantCCell a b' c d' e' b c).
    { apply (proj1 (E b c)). unfold PlantCCell. right. left. split; lia. }
    assert (Hbc' : PlantCCell a b c d e b' c).
    { apply (proj2 (E b' c)). unfold PlantCCell. right. left. split; lia. }
    assert (BB : b = b').
    { unfold PlantCCell in Hbc, Hbc'. intuition lia. }
    subst b'.
    assert (Had : PlantCCell a b c d' e' a d).
    { apply (proj1 (E a d)). unfold PlantCCell. left. split; lia. }
    assert (Had' : PlantCCell a b c d e a d').
    { apply (proj2 (E a d')). unfold PlantCCell. left. split; lia. }
    assert (DD : d = d').
    { unfold PlantCCell in Had, Had'. intuition lia. }
    assert (Hbe : PlantCCell a b c d' e' b e).
    { apply (proj1 (E b e)). unfold PlantCCell. right. left. split; lia. }
    assert (Hbe' : PlantCCell a b c d e b e').
    { apply (proj2 (E b e')). unfold PlantCCell. right. left. split; lia. }
    assert (EE : e = e').
    { unfold PlantCCell in Hbe, Hbe'. intuition lia. }
    repeat split; assumption || reflexivity.
  - intros a b t c d e a' b' t' c' d' e' L L' E.
    unfold PlantLegalF, PlantLegalC in L, L'.
    destruct L as ((Ha & Hab & Hc & Hd & He & _) & Hbt & _).
    destruct L' as ((Ha' & Hab' & Hc' & Hd' & He' & _) & Hbt' & _).
    assert (Hac : PlantFCell a' b' t' c' d' e' a c).
    { apply (proj1 (E a c)). unfold PlantFCell. left. split; lia. }
    assert (Hac' : PlantFCell a b t c d e a' c').
    { apply (proj2 (E a' c')). unfold PlantFCell. left. split; lia. }
    assert (AA : a = a').
    { unfold PlantFCell in Hac, Hac'. intuition lia. }
    assert (CC : c = c').
    { unfold PlantFCell in Hac, Hac'. intuition lia. }
    subst a' c'.
    assert (Htc : PlantFCell a b' t' c d' e' t c).
    { apply (proj1 (E t c)). unfold PlantFCell. right. right. split; lia. }
    assert (Htc' : PlantFCell a b t c d e t' c).
    { apply (proj2 (E t' c)). unfold PlantFCell. right. right. split; lia. }
    assert (TT : t = t').
    { unfold PlantFCell in Htc, Htc'. intuition lia. }
    subst t'.
    assert (Hbc : PlantFCell a b' t c d' e' b (c+1)).
    { apply (proj1 (E b (c+1))). unfold PlantFCell. right. left. split; lia. }
    assert (BB : b = b').
    { unfold PlantFCell in Hbc. intuition lia. }
    subst b'.
    assert (Had : PlantFCell a b t c d' e' a d).
    { apply (proj1 (E a d)). unfold PlantFCell. left. split; lia. }
    assert (Had' : PlantFCell a b t c d e a d').
    { apply (proj2 (E a d')). unfold PlantFCell. left. split; lia. }
    assert (DD : d = d').
    { unfold PlantFCell in Had, Had'. intuition lia. }
    assert (Hbe : PlantFCell a b t c d' e' b e).
    { apply (proj1 (E b e)). unfold PlantFCell. right. left. split; lia. }
    assert (Hbe' : PlantFCell a b t c d e b e').
    { apply (proj2 (E b e')). unfold PlantFCell. right. left. split; lia. }
    assert (EE : e = e').
    { unfold PlantFCell in Hbe, Hbe'. intuition lia. }
    repeat split; assumption || reflexivity.
Qed.
Lemma PlantPrefix_complete__shape_encoding : forall g n m cc ff,
  0 <= m -> PlantPrefix g n m m 0 cc ff ->
  PlantSpec g n m 1 1 cc ff.
Proof.
  intros g n m cc ff Hm Hprefix.
  unfold PlantPrefix in Hprefix.
  destruct Hprefix as [HC HF].
  rewrite (sum_Z_range_empty 0 0) in HC, HF by lia.
  rewrite Z.add_0_r in HC, HF.
  unfold PlantSpec. split.
  - apply PlantShapeEncoding_geometry__shape_encoding.
  - split; rewrite Z.mul_1_l; assumption.
Qed.
Lemma Plant_filter_indicator__runs_extend : forall (l : list Z) (P : Z -> Prop),
  fold_right (fun _ a => 1 + a) 0
    (filter (fun x => if prop_dec (P x) then true else false) l) =
  fold_right (fun x a => (if prop_dec (P x) then 1 else 0) + a) 0 l.
Proof.
  induction l as [|x l IH]; intros P; simpl; [reflexivity|].
  destruct (prop_dec (P x)); simpl; rewrite IH; lia.
Qed.
Lemma Plant_endpoint_indicator__runs_extend : forall lo hi (P : Z -> Prop),
  sum (fun z => lo <= z < hi /\ P z) (fun _ => 1) =
  sum (fun z => lo <= z < hi) (fun z => if prop_dec (P z) then 1 else 0).
Proof.
  intros. unfold sum. cbn [finite_Z_range' finite_Z_range enum].
  apply Plant_filter_indicator__runs_extend.
Qed.
Lemma PlantRight_open_step__runs_extend : forall g m i j,
  j + 1 < m -> Znth j (Znth i g []) 0 = 48 ->
  Znth (j+1) (Znth i g []) 0 = 48 ->
  PlantRight g m i j = PlantRight g m i (j+1) + 1.
Proof.
  intros g m i j Hj Hcur Hnext. unfold PlantRight.
  rewrite (Plant_endpoint_indicator__runs_extend (j+1) m).
  rewrite (sum_Z_range_cons (j+1) m) by lia.
  rewrite (Plant_endpoint_indicator__runs_extend (j+1+1) m).
  assert (Hfirst : PlantHorizontal g i j (j+1)).
  { intros y Hy. destruct (Z.eq_dec y j); [subst; exact Hcur|].
    replace y with (j+1) by lia. exact Hnext. }
  destruct (prop_dec (PlantHorizontal g i j (j+1))) as [_|Hbad]; [|contradiction].
  assert (Heq : sum (fun z => j+1+1 <= z < m)
    (fun z => if prop_dec (PlantHorizontal g i j z) then 1 else 0) =
    sum (fun z => j+1+1 <= z < m)
    (fun z => if prop_dec (PlantHorizontal g i (j+1) z) then 1 else 0)).
  { apply sum_ext. intros z Hz.
    destruct (prop_dec (PlantHorizontal g i j z)) as [Hp|Hp];
    destruct (prop_dec (PlantHorizontal g i (j+1) z)) as [Hq|Hq]; try reflexivity.
    - exfalso. apply Hq. intros y Hy. apply Hp. lia.
    - exfalso. apply Hp. intros y Hy. destruct (Z.eq_dec y j).
      + subst. exact Hcur.
      + apply Hq. lia. }
  rewrite Heq. lia.
Qed.
Lemma PlantDown_open_step__runs_extend : forall g n i j,
  i + 1 < n -> Znth j (Znth i g []) 0 = 48 ->
  Znth j (Znth (i+1) g []) 0 = 48 ->
  PlantDown g n i j = PlantDown g n (i+1) j + 1.
Proof.
  intros g n i j Hi Hcur Hnext. unfold PlantDown.
  rewrite (Plant_endpoint_indicator__runs_extend (i+1) n).
  rewrite (sum_Z_range_cons (i+1) n) by lia.
  rewrite (Plant_endpoint_indicator__runs_extend (i+1+1) n).
  assert (Hfirst : PlantVertical g j i (i+1)).
  { intros x Hx. destruct (Z.eq_dec x i); [subst; exact Hcur|].
    replace x with (i+1) by lia. exact Hnext. }
  destruct (prop_dec (PlantVertical g j i (i+1))) as [_|Hbad]; [|contradiction].
  assert (Heq : sum (fun z => i+1+1 <= z < n)
    (fun z => if prop_dec (PlantVertical g j i z) then 1 else 0) =
    sum (fun z => i+1+1 <= z < n)
    (fun z => if prop_dec (PlantVertical g j (i+1) z) then 1 else 0)).
  { apply sum_ext. intros z Hz.
    destruct (prop_dec (PlantVertical g j i z)) as [Hp|Hp];
    destruct (prop_dec (PlantVertical g j (i+1) z)) as [Hq|Hq]; try reflexivity.
    - exfalso. apply Hq. intros x Hx. apply Hp. lia.
    - exfalso. apply Hp. intros x Hx. destruct (Z.eq_dec x i).
      + subst. exact Hcur.
      + apply Hq. lia. }
  rewrite Heq. lia.
Qed.
Lemma Plant_endpoint_bounds__runs_extend : forall lo hi (P : Z -> Prop),
  lo <= hi -> 0 <= sum (fun z => lo <= z < hi /\ P z) (fun _ => 1) <= hi-lo.
Proof.
  intros lo hi P Hle. rewrite Plant_endpoint_indicator__runs_extend. split.
  - apply sum_nonneg. intros x Hx. destruct (prop_dec (P x)); lia.
  - pose proof (sum_Z_range_const lo hi 1 Hle) as Hconst.
    assert (Hbound : sum (fun z => lo <= z < hi)
      (fun z => if prop_dec (P z) then 1 else 0) <=
      sum (fun z => lo <= z < hi) (fun _ => 1)).
    { apply sum_le. intros x Hx. destruct (prop_dec (P x)); lia. }
    lia.
Qed.
Lemma PlantRight_bounds__runs_extend : forall g m i j,
  0 <= j < m -> 0 <= PlantRight g m i j <= m-1.
Proof.
  intros. unfold PlantRight. pose proof (Plant_endpoint_bounds__runs_extend
    (j+1) m (PlantHorizontal g i j) ltac:(lia)). lia.
Qed.
Lemma PlantDown_bounds__runs_extend : forall g n i j,
  0 <= i < n -> 0 <= PlantDown g n i j <= n-1.
Proof.
  intros. unfold PlantDown. pose proof (Plant_endpoint_bounds__runs_extend
    (i+1) n (PlantVertical g j i) ltac:(lia)). lia.
Qed.
Lemma PlantRight_zero__runs_extend : forall g m i j,
  (m <= j+1 \/ Znth (j+1) (Znth i g []) 0 <> 48) -> PlantRight g m i j = 0.
Proof.
  intros g m i j Hz. unfold PlantRight. rewrite Plant_endpoint_indicator__runs_extend.
  destruct Hz as [Hedge|Hblock].
  - apply sum_Z_range_empty. lia.
  - apply sum_Z_range_eq_zero. intros z Hz.
    destruct (prop_dec (PlantHorizontal g i j z)) as [Hp|Hp]; [|reflexivity].
    exfalso. apply Hblock. apply Hp. lia.
Qed.
Lemma PlantDown_zero__runs_extend : forall g n i j,
  (n <= i+1 \/ Znth j (Znth (i+1) g []) 0 <> 48) -> PlantDown g n i j = 0.
Proof.
  intros g n i j Hz. unfold PlantDown. rewrite Plant_endpoint_indicator__runs_extend.
  destruct Hz as [Hedge|Hblock].
  - apply sum_Z_range_empty. lia.
  - apply sum_Z_range_eq_zero. intros z Hz.
    destruct (prop_dec (PlantVertical g j i z)) as [Hp|Hp]; [|reflexivity].
    exfalso. apply Hblock. apply Hp. lia.
Qed.
Lemma Plant_layout_read__runs_extend : forall bytes g n m x y default,
  PlantGardenLayout bytes g n m -> 0 <= x < n -> 0 <= y < (m + 1) ->
  Znth y (Znth x g default) 0 = Znth ((m + 1)*x+y) bytes 0.
Proof.
  intros bytes g n m x y default [_ [Hlen [_ Hread]]] Hx Hy.
  rewrite (Znth_indep g x default []) by lia. apply Hread; assumption.
Qed.
Lemma Plant_overwrite__runs_extend : forall (A : Type) (l : list A) i (v w : A),
  replace_Znth i v (replace_Znth i w l) = replace_Znth i v l.
Proof.
  intros A l i. unfold replace_Znth. generalize (Z.to_nat i).
  induction l as [|a l IH]; intros k v w; destruct k; simpl; auto.
  rewrite IH. reflexivity.
Qed.
Lemma PlantRuns_write_cell__runs_extend : forall g r d n m i j rv dv default,
  PlantRuns g r d n m i j -> 0 <= i < n -> 0 <= j < m -> m <= 1000 ->
  rv = PlantRight g m i j -> dv = PlantDown g n i j ->
  0 <= rv <= m-1 -> 0 <= dv <= n-1 ->
  PlantRuns g
    (replace_Znth i (replace_Znth j rv (Znth i r default)) r)
    (replace_Znth i (replace_Znth j dv (Znth i d default)) d)
    n m i (j-1).
Proof.
  intros g r d n m i j rv dv default [Hr [Hd [Hshape Hobs]]]
    Hi Hj Hm Hrv Hdv Br Bd.
  rewrite (Znth_indep r i default []) by lia.
  rewrite (Znth_indep d i default []) by lia.
  pose proof (Hshape i Hi) as [Hri Hdi].
  unfold PlantRuns. rewrite Zlength_replace_Znth, Zlength_replace_Znth. split; [exact Hr|].
  split; [exact Hd|]. split.
  - intros x Hx. destruct (Z.eq_dec i x) as [Heq|Hneq].
    + subst x. rewrite Znth_replace_Znth_Same by lia. rewrite Znth_replace_Znth_Same by lia.
      rewrite Zlength_replace_Znth, Zlength_replace_Znth. split; assumption.
    + rewrite Znth_replace_Znth_Diff by lia. rewrite Znth_replace_Znth_Diff by lia. apply Hshape. exact Hx.
  - intros x y Hx Hy Hfront. destruct (Z.eq_dec i x) as [Heq|Hneq].
    + subst x. rewrite Znth_replace_Znth_Same by lia. rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec j y) as [Heq|Hneq].
      * subst y. rewrite Znth_replace_Znth_Same by lia. rewrite Znth_replace_Znth_Same by lia.
        repeat split; try assumption; lia.
      * rewrite Znth_replace_Znth_Diff by lia. rewrite Znth_replace_Znth_Diff by lia.
        apply Hobs; try assumption. right. split; lia.
    + rewrite Znth_replace_Znth_Diff by lia. rewrite Znth_replace_Znth_Diff by lia.
      apply Hobs; try assumption. left. destruct Hfront as [Hfront|[Hfront _]]; lia.
Qed.
Lemma Plant_write_twice__runs_extend : forall (a : list (list Z)) n i j v default,
  Zlength a = n -> 0 <= i < n ->
  replace_Znth i (replace_Znth j v
    (Znth i (replace_Znth i (replace_Znth j 0 (Znth i a default)) a) default))
    (replace_Znth i (replace_Znth j 0 (Znth i a default)) a) =
  replace_Znth i (replace_Znth j v (Znth i a default)) a.
Proof.
  intros. rewrite Znth_replace_Znth_Same by lia.
  rewrite Plant_overwrite__runs_extend. rewrite Plant_overwrite__runs_extend. reflexivity.
Qed.
Lemma Plant_right_after_zero__runs_extend : forall (a : list (list Z)) n m i j default,
  Zlength a = n -> 0 <= i < n -> Zlength (Znth i a []) = m ->
  0 <= j -> j+1 < m ->
  Znth (j+1) (Znth i (replace_Znth i (replace_Znth j 0 (Znth i a default)) a) default) 0 =
  Znth (j+1) (Znth i a []) 0.
Proof.
  intros a n m i j default Hlen Hi Hrow Hj Hnext.
  rewrite Znth_replace_Znth_Same by lia.
  rewrite (Znth_indep a i default []) by lia.
  rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma Plant_down_after_zero__runs_extend : forall (a : list (list Z)) n i j default,
  Zlength a = n -> 0 <= i -> i+1 < n ->
  Znth j (Znth (i+1) (replace_Znth i (replace_Znth j 0 (Znth i a default)) a) default) 0 =
  Znth j (Znth (i+1) a []) 0.
Proof.
  intros a n i j default Hlen Hi Hnext.
  rewrite Znth_replace_Znth_Diff by lia.
  rewrite (Znth_indep a (i+1) default []) by lia. reflexivity.
Qed.
Lemma Plant_layout_read__runs_zero bytes g n m x y :
  PlantGardenLayout bytes g n m -> 0 <= x < n -> 0 <= y < (m + 1) ->
  Znth y (Znth x g []) 0 = Znth ((m + 1)*x+y) bytes 0.
Proof.
  intros [_ [_ [_ H]]] Hx Hy. apply H; assumption.
Qed.
Lemma PlantRight_zero__runs_zero g m x y :
  (Znth y (Znth x g []) 0 <> 48 \/ y+1 >= m \/
   Znth (y+1) (Znth x g []) 0 <> 48) -> PlantRight g m x y = 0.
Proof.
  intros H. unfold PlantRight.
  transitivity (sum (fun z => y+1 <= z < m /\ PlantHorizontal g x y z) (fun _ => 0)).
  - apply sum_ext. intros z [Hz Hp]. exfalso.
    destruct H as [H|[H|H]].
    + apply H. apply Hp. lia.
    + lia.
    + apply H. apply Hp. lia.
  - apply sum_zero.
Qed.
Lemma PlantDown_zero__runs_zero g n x y :
  (Znth y (Znth x g []) 0 <> 48 \/ x+1 >= n \/
   Znth y (Znth (x+1) g []) 0 <> 48) -> PlantDown g n x y = 0.
Proof.
  intros H. unfold PlantDown.
  transitivity (sum (fun z => x+1 <= z < n /\ PlantVertical g y x z) (fun _ => 0)).
  - apply sum_ext. intros z [Hz Hp]. exfalso.
    destruct H as [H|[H|H]].
    + apply H. apply Hp. lia.
    + lia.
    + apply H. apply Hp. lia.
  - apply sum_zero.
Qed.
Lemma Plant_matrix_shape__runs_zero (a : list (list Z)) n m i j def :
  Zlength a = n -> (forall x, 0 <= x < n -> Zlength (Znth x a []) = m) ->
  0 <= i < n ->
  forall x, 0 <= x < n ->
  Zlength (Znth x (replace_Znth i (replace_Znth j 0 (Znth i a def)) a) []) = m.
Proof.
  intros Ha Hrows Hi x Hx. destruct (Z.eq_dec i x) as [E|E].
  - subst x. rewrite Znth_replace_Znth_Same by lia.
    rewrite Zlength_replace_Znth.
    rewrite (Znth_indep a i def []) by lia. apply Hrows. exact Hi.
  - rewrite Znth_replace_Znth_Diff by lia. apply Hrows. exact Hx.
Qed.
Lemma Plant_matrix_read_same__runs_zero (a : list (list Z)) n m i j def :
  Zlength a = n -> (forall x, 0 <= x < n -> Zlength (Znth x a []) = m) ->
  0 <= i < n -> 0 <= j < m ->
  Znth j (Znth i (replace_Znth i (replace_Znth j 0 (Znth i a def)) a) []) 0 = 0.
Proof.
  intros Ha Hr Hi Hj. rewrite Znth_replace_Znth_Same by lia.
  rewrite Znth_replace_Znth_Same; [reflexivity|].
  rewrite (Znth_indep a i def []) by lia. rewrite Hr by exact Hi. exact Hj.
Qed.
Lemma Plant_matrix_read_other__runs_zero (a : list (list Z)) n m i j def x y :
  Zlength a = n -> (forall x, 0 <= x < n -> Zlength (Znth x a []) = m) ->
  0 <= i < n -> 0 <= j < m -> 0 <= x < n -> 0 <= y < m ->
  (i <> x \/ j <> y) ->
  Znth y (Znth x (replace_Znth i (replace_Znth j 0 (Znth i a def)) a) []) 0 =
  Znth y (Znth x a []) 0.
Proof.
  intros Ha Hr Hi Hj Hx Hy Hneq. destruct (Z.eq_dec i x) as [E|E].
  - subst x. rewrite Znth_replace_Znth_Same by lia.
    rewrite (Znth_indep a i def []) by lia.
    rewrite Znth_replace_Znth_Diff; try rewrite Hr by exact Hi; try lia.
  - rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma PlantRuns_write_zero_cell__runs_zero g r d n m i j def :
  PlantRuns g r d n m i j -> 0 <= i < n -> 0 <= j < m -> m <= 1000 ->
  PlantRight g m i j = 0 -> PlantDown g n i j = 0 ->
  PlantRuns g (replace_Znth i (replace_Znth j 0 (Znth i r def)) r)
    (replace_Znth i (replace_Znth j 0 (Znth i d def)) d) n m i (j-1).
Proof.
  intros [Hr [Hd [Hs Ho]]] Hi Hj Hm Hright Hdown.
  assert (Hrs : forall x, 0 <= x < n -> Zlength (Znth x r []) = m)
    by (intros; apply (proj1 (Hs x H))).
  assert (Hds : forall x, 0 <= x < n -> Zlength (Znth x d []) = m)
    by (intros; apply (proj2 (Hs x H))).
  unfold PlantRuns.
  split; [rewrite Zlength_replace_Znth; exact Hr|].
  split; [rewrite Zlength_replace_Znth; exact Hd|].
  split.
  - intros x Hx. split; eapply Plant_matrix_shape__runs_zero; eauto.
  - intros x y Hx Hy Hfront.
    destruct (Z.eq_dec i x) as [Ex|Ex]; destruct (Z.eq_dec j y) as [Ey|Ey].
    + subst x y. rewrite (Plant_matrix_read_same__runs_zero r n m i j def) by (auto; lia).
      rewrite (Plant_matrix_read_same__runs_zero d n m i j def) by (auto; lia).
      rewrite Hright, Hdown. repeat split; lia.
    + rewrite (Plant_matrix_read_other__runs_zero r n m i j def x y) by (auto; lia).
      rewrite (Plant_matrix_read_other__runs_zero d n m i j def x y) by (auto; lia).
      apply Ho; auto; lia.
    + rewrite (Plant_matrix_read_other__runs_zero r n m i j def x y) by (auto; lia).
      rewrite (Plant_matrix_read_other__runs_zero d n m i j def x y) by (auto; lia).
      apply Ho; auto; lia.
    + rewrite (Plant_matrix_read_other__runs_zero r n m i j def x y) by (auto; lia).
      rewrite (Plant_matrix_read_other__runs_zero d n m i j def x y) by (auto; lia).
      apply Ho; auto; lia.
Qed.
Lemma Plant_empty_sums__loop_handoffs : forall g n m j,
  PlantPrefix g n m 0 0 0 0 /\ PlantUpper g m (-1) j = 0.
Proof.
  intros g n m j. split.
  - unfold PlantPrefix. rewrite !sum_Z_range_empty by lia.
    split; reflexivity.
  - unfold PlantUpper. apply sum_Z_range_empty. lia.
Qed.
Lemma PlantPrefix_column_step__loop_handoffs : forall g n m j cc ff,
  0 <= j < m -> PlantPrefix g n m j n cc ff ->
  PlantPrefix g n m (j + 1) 0 cc ff.
Proof.
  intros g n m j cc ff Hj Hp.
  unfold PlantPrefix in *.
  rewrite !(sum_Z_range_empty 0 0) by lia.
  rewrite !sum_Z_range_extend_right by lia.
  rewrite !Z.add_0_r. exact Hp.
Qed.
Lemma PlantRuns_initial__loop_handoffs : forall g r d n m (default : list Z),
  Zlength r = n -> Zlength d = n ->
  (forall x, 0 <= x < n ->
    Zlength (Znth x r default) = m /\
    Zlength (Znth x d default) = m) ->
  PlantRuns g r d n m (n - 1) (m - 1).
Proof.
  intros g r d n m default Hr Hd Hrows.
  unfold PlantRuns. split; [exact Hr|]. split; [exact Hd|]. split.
  - intros x Hx. specialize (Hrows x Hx).
    rewrite (Znth_indep r x (@nil Z) default) by lia.
    rewrite (Znth_indep d x (@nil Z) default) by lia.
    exact Hrows.
  - intros x y Hx Hy Hfront. exfalso. lia.
Qed.
Lemma PlantRuns_row_exit__loop_handoffs : forall g r d n m i j,
  -1 <= j -> j < 0 ->
  PlantRuns g r d n m i j ->
  PlantRuns g r d n m (i - 1) (m - 1).
Proof.
  intros g r d n m i j Hj Hj0 [Hr [Hd [Hrows Hdone]]].
  unfold PlantRuns. split; [exact Hr|]. split; [exact Hd|].
  split; [exact Hrows|]. intros x y Hx Hy Hfront.
  apply Hdone; try assumption. lia.
Qed.
Lemma plant_right_neighbor_bound__run_integer_safety :
  forall (g r d : list (list Z)) n m i j (def : list Z),
  PlantRuns g r d n m i j ->
  0 <= i < n -> 0 <= j -> j + 1 < m -> m <= 1000 ->
  0 <= Znth (j + 1)
    (Znth i (replace_Znth i (replace_Znth j 0 (Znth i r def)) r) def) 0 <= 999.
Proof.
  intros g r d n m i j def [Hr [Hd [Hlen Hdone]]] Hi Hj Hnext Hm.
  pose proof (Hlen i Hi) as [Hri Hdi].
  assert (Hrow : Znth i r def = Znth i r (@nil Z)).
  { apply Znth_indep. lia. }
  rewrite Znth_replace_Znth_Same by lia.
  rewrite Hrow.
  rewrite Znth_replace_Znth_Diff by lia.
  pose proof (Hdone i (j + 1) Hi ltac:(lia) ltac:(right; split; lia)) as Hbound.
  destruct Hbound as [_ [_ [Hbound _]]]. lia.
Qed.
Lemma plant_down_neighbor_bound__run_integer_safety :
  forall (g r d : list (list Z)) n m i j (def : list Z),
  PlantRuns g r d n m i j ->
  0 <= i -> i + 1 < n -> n <= 1000 -> 0 <= j < m ->
  0 <= Znth j
    (Znth (i + 1) (replace_Znth i (replace_Znth j 0 (Znth i d def)) d) def) 0 <= 999.
Proof.
  intros g r d n m i j def [Hr [Hd [Hlen Hdone]]] Hi Hnext Hn Hj.
  rewrite Znth_replace_Znth_Diff by lia.
  rewrite (Znth_indep d (i + 1) def (@nil Z)) by lia.
  pose proof (Hdone (i + 1) j ltac:(lia) Hj ltac:(left; lia)) as Hbound.
  destruct Hbound as [_ [_ [_ Hbound]]]. lia.
Qed.
Lemma completed_right_bound__upper_c_integer_safety :
  forall g r d n m x y (default : list Z),
    PlantRuns g r d n m (-1) (m - 1) ->
    0 <= x < n -> 0 <= y < m ->
    0 <= Znth y (Znth x r default) 0 <= m - 1.
Proof.
  intros g r d n m x y default Hr Hx Hy.
  destruct Hr as [Hr [Hd [Hlen Hcells]]].
  rewrite (Znth_indep r x default (@nil Z)) by lia.
  specialize (Hcells x y Hx Hy ltac:(left; lia)).
  tauto.
Qed.
Lemma PlantRuns_read_bounds__f_integer_safety :
  forall g r d n m x y df,
    PlantRuns g r d n m (-1) (m - 1) ->
    0 <= x < n -> 0 <= y < m ->
    0 <= Znth y (Znth x r df) 0 <= m - 1 /\
    0 <= Znth y (Znth x d df) 0 <= n - 1.
Proof.
  intros g r d n m x y df Hrun Hx Hy.
  destruct Hrun as [Hr [Hd [Hlength Hvalues]]].
  rewrite (Znth_indep r x df (@nil Z)) by lia.
  rewrite (Znth_indep d x df (@nil Z)) by lia.
  specialize (Hvalues x y Hx Hy ltac:(left; lia)).
  tauto.
Qed.
