From Stdlib Require Import ZArith List.
From AUXLib Require Export ListLib.
From SumLib Require Import Sum ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(** The original four-value condition.  In particular, the final inequality
    is strict and is stated over mathematical integers without division. *)
Definition MagicQuad (a b c d : Z) : Prop :=
  a < b /\ b < c /\ c < d /\ b - a = 2 * (d - c) /\
  3 * (b - a) < c - b.

(** Count the actual item-index triples completing a fixed item value in
    the requested role.  Selection is a predicate on all four magic values,
    so the same counting interface describes both the original result and
    mathematically selected subfamilies of legal quadruples. *)
Definition MagicRoleCount (xs : list Z) (role fixed : Z)
    (selected : Z -> Z -> Z -> Z -> Prop) : Z :=
  Sum.sum (fun i => 0 <= i < Zlength xs) (fun i =>
  Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
  Sum.sum (fun k => 0 <= k < Zlength xs) (fun k =>
    let x := Znth i xs 0 in
    let y := Znth j xs 0 in
    let z := Znth k xs 0 in
    if Sum.prop_dec
      (if Z.eq_dec role 0 then selected fixed x y z
       else if Z.eq_dec role 1 then selected x fixed y z
       else if Z.eq_dec role 2 then selected x y fixed z
       else selected x y z fixed)
    then 1 else 0))).

(** Exact multiplicity, retaining repeated items rather than deduplicating
    equal magic values. *)
Definition ItemMultiplicity (xs : list Z) (value : Z) : Z :=
  Sum.sum (fun i => 0 <= i < Zlength xs)
    (fun i => if Z.eq_dec (Znth i xs 0) value then 1 else 0).

(** A subfamily of the original legal quadruples: smaller final-pair gaps,
    together with a selected part of the current gap.  A/B are selected by
    the B value; C/D by the C value.  This is a set selection, not a replay
    of any program transitions. *)
Definition MagicPrefixCount (xs : list Z)
    (role fixed gap bcut ccut : Z) : Z :=
  MagicRoleCount xs role fixed (fun a b c d =>
    MagicQuad a b c d /\
      (d - c < gap \/
       (d - c = gap /\
         (if Z.leb role 1 then bcut < b else c < ccut)))).

Definition MagicRoleTotals (n : Z) (xs aa bb cc dd : list Z)
    (gap bcut ccut : Z) : Prop :=
  forall value, 1 <= value <= n ->
    Znth value aa 0 = MagicPrefixCount xs 0 value gap bcut ccut /\
    Znth value bb 0 = MagicPrefixCount xs 1 value gap bcut ccut /\
    Znth value cc 0 = MagicPrefixCount xs 2 value gap bcut ccut /\
    Znth value dd 0 = MagicPrefixCount xs 3 value gap bcut ccut.

(** Weighted pair counts over ordinary integer intervals. *)
Definition MagicRightPairs (xs : list Z) (gap low high : Z) : Z :=
  Sum.sum (fun c => low <= c < high)
    (fun c => ItemMultiplicity xs c * ItemMultiplicity xs (c + gap)).

Definition MagicLeftPairs (xs : list Z) (gap low high : Z) : Z :=
  Sum.sum (fun b => low <= b < high)
    (fun b => ItemMultiplicity xs (b - 2 * gap) * ItemMultiplicity xs b).

Definition Pre (n m : Z) (xs : list Z) : Prop :=
  1 <= n <= 15000 /\ 1 <= m <= 40000 /\ Zlength xs = m /\
  Forall (fun x => 1 <= x <= n) xs /\
  (forall i, 0 <= i < m ->
    MagicRoleCount xs 0 (Znth i xs 0) MagicQuad <= 1000000000 /\
    MagicRoleCount xs 1 (Znth i xs 0) MagicQuad <= 1000000000 /\
    MagicRoleCount xs 2 (Znth i xs 0) MagicQuad <= 1000000000 /\
    MagicRoleCount xs 3 (Znth i xs 0) MagicQuad <= 1000000000).

(** Original output: each real item receives its four role counts.  Strict
    value inequalities already force the selected item indices to differ. *)
Definition Spec (xs aa bb cc dd : list Z) : Prop :=
  forall i, 0 <= i < Zlength xs ->
    Znth (Znth i xs 0) aa 0 = MagicRoleCount xs 0 (Znth i xs 0) MagicQuad /\
    Znth (Znth i xs 0) bb 0 = MagicRoleCount xs 1 (Znth i xs 0) MagicQuad /\
    Znth (Znth i xs 0) cc 0 = MagicRoleCount xs 2 (Znth i xs 0) MagicQuad /\
    Znth (Znth i xs 0) dd 0 = MagicRoleCount xs 3 (Znth i xs 0) MagicQuad.

From Stdlib Require Import Lia Psatz.
From Stdlib Require Import Lia.
Lemma magic_indicator_ext__ab_update (P Q : Prop) :
  (P <-> Q) ->
  (if Sum.prop_dec P then 1 else 0) =
  (if Sum.prop_dec Q then 1 else 0).
Proof.
  intros H; destruct (Sum.prop_dec P), (Sum.prop_dec Q); tauto.
Qed.
Lemma magic_sum_swap__ab_update l h p q (f : Z -> Z -> Z) :
  Sum.sum (fun x => l <= x < h)
    (fun x => Sum.sum (fun y => p <= y < q) (fun y => f x y)) =
  Sum.sum (fun y => p <= y < q)
    (fun y => Sum.sum (fun x => l <= x < h) (fun x => f x y)).
Proof.
  unfold Sum.sum; cbn [finite_Z_range Sum.enum].
  assert (Hz : forall ys : list Z,
    fold_right (fun _ acc => 0 + acc) 0 ys = 0).
  { induction ys; simpl; auto. }
  assert (Ha : forall (ys : list Z) (u v : Z -> Z),
    fold_right (fun y acc => u y + v y + acc) 0 ys =
    fold_right (fun y acc => u y + acc) 0 ys +
    fold_right (fun y acc => v y + acc) 0 ys).
  { induction ys; intros; simpl; [ring | rewrite IHys; ring]. }
  induction (Zrange l h) as [|x xs IH]; simpl.
  - symmetry; apply Hz.
  - rewrite IH, <- Ha; reflexivity.
Qed.
Lemma magic_delta_sum__ab_update low high v (f : Z -> Z) :
  Sum.sum (fun c => low <= c < high)
    (fun c => if Z.eq_dec v c then f c else 0) =
  if Sum.prop_dec (low <= v < high) then f v else 0.
Proof.
  destruct (Sum.prop_dec (low <= v < high)) as [Hv | Hv].
  - rewrite (sum_Z_range_split low v high) by lia.
    rewrite (sum_Z_range_cons v high) by lia.
    rewrite (sum_Z_range_eq_zero low v) by
      (intros c Hc; destruct (Z.eq_dec v c); [lia | reflexivity]).
    rewrite (sum_Z_range_eq_zero (v + 1) high) by
      (intros c Hc; destruct (Z.eq_dec v c); [lia | reflexivity]).
    destruct (Z.eq_dec v v); [ring | contradiction].
  - apply sum_Z_range_eq_zero.
    intros c Hc; destruct (Z.eq_dec v c); [subst; contradiction | reflexivity].
Qed.
Lemma magic_right_pairs_step__ab_update xs g low high :
  low < high ->
  MagicRightPairs xs g low high =
  ItemMultiplicity xs low * ItemMultiplicity xs (low + g) +
  MagicRightPairs xs g (low + 1) high.
Proof.
  intros H; unfold MagicRightPairs.
  exact (sum_Z_range_cons low high
    (fun c => ItemMultiplicity xs c * ItemMultiplicity xs (c + g)) H).
Qed.
Lemma magic_right_pair_repr__ab_update xs g low high :
  MagicRightPairs xs g low high =
  Sum.sum (fun i => 0 <= i < Zlength xs) (fun i =>
  Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
    if Sum.prop_dec
      (low <= Znth i xs 0 < high /\ Znth j xs 0 = Znth i xs 0 + g)
    then 1 else 0)).
Proof.
  unfold MagicRightPairs, ItemMultiplicity.
  transitivity
    (Sum.sum (fun c => low <= c < high) (fun c =>
     Sum.sum (fun i => 0 <= i < Zlength xs) (fun i =>
     Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
       (if Z.eq_dec (Znth i xs 0) c then 1 else 0) *
       (if Z.eq_dec (Znth j xs 0) (c+g) then 1 else 0))))).
  - apply sum_Z_range_ext; intros c Hc.
    rewrite <- sum_Z_range_factor_r.
    apply sum_Z_range_ext; intros i Hi.
    rewrite sum_Z_range_factor_l; reflexivity.
  - rewrite magic_sum_swap__ab_update.
    apply sum_Z_range_ext; intros i Hi.
    rewrite magic_sum_swap__ab_update.
    apply sum_Z_range_ext; intros j Hj.
    transitivity
      (Sum.sum (fun c => low <= c < high) (fun c =>
       if Z.eq_dec (Znth i xs 0) c then
         (if Z.eq_dec (Znth j xs 0) (c+g) then 1 else 0)
       else 0)).
    + apply sum_Z_range_ext; intros c Hc.
      destruct (Z.eq_dec (Znth i xs 0) c); ring.
    + rewrite magic_delta_sum__ab_update.
      destruct (Sum.prop_dec (low <= Znth i xs 0 < high)),
        (Z.eq_dec (Znth j xs 0) (Znth i xs 0 + g)),
        (Sum.prop_dec
          (low <= Znth i xs 0 < high /\ Znth j xs 0 = Znth i xs 0 + g));
        tauto.
Qed.
Lemma magic_right_pair_count__ab_update xs g low high :
  0 <= MagicRightPairs xs g low high <= Zlength xs * Zlength xs.
Proof.
  rewrite magic_right_pair_repr__ab_update.
  pose proof (Zlength_nonneg xs) as Hlen.
  split.
  - apply Sum.sum_nonneg; intros i Hi.
    apply Sum.sum_nonneg; intros j Hj.
    destruct (Sum.prop_dec
      (low <= Znth i xs 0 < high /\ Znth j xs 0 = Znth i xs 0 + g)); lia.
  - eapply Z.le_trans.
    + apply sum_Z_range_upper_bound with (b := Zlength xs); [lia |].
      intros i Hi; eapply Z.le_trans.
      * apply sum_Z_range_upper_bound with (b := 1); [lia |].
        intros j Hj; destruct (Sum.prop_dec
          (low <= Znth i xs 0 < high /\ Znth j xs 0 = Znth i xs 0 + g)); lia.
      * lia.
    + ring_simplify; lia.
Qed.
Lemma magic_role_selected_ext__ab_update xs role fixed P Q :
  (forall a b c d, P a b c d <-> Q a b c d) ->
  MagicRoleCount xs role fixed P = MagicRoleCount xs role fixed Q.
Proof.
  intros Heq; unfold MagicRoleCount.
  apply sum_Z_range_ext; intros i Hi.
  apply sum_Z_range_ext; intros j Hj.
  apply sum_Z_range_ext; intros k Hk.
  apply magic_indicator_ext__ab_update.
  destruct (Z.eq_dec role 0), (Z.eq_dec role 1), (Z.eq_dec role 2);
    apply Heq.
Qed.
Lemma magic_role_selected_add__ab_update xs role fixed P Q :
  (forall a b c d, ~ (P a b c d /\ Q a b c d)) ->
  MagicRoleCount xs role fixed (fun a b c d => P a b c d \/ Q a b c d) =
  MagicRoleCount xs role fixed P + MagicRoleCount xs role fixed Q.
Proof.
  intros Hdis.
  assert (Hind : forall a b c d,
    (if Sum.prop_dec (P a b c d \/ Q a b c d) then 1 else 0) =
    (if Sum.prop_dec (P a b c d) then 1 else 0) +
    (if Sum.prop_dec (Q a b c d) then 1 else 0)).
  { intros a b c d.
    pose proof (Hdis a b c d).
    destruct (Sum.prop_dec (P a b c d \/ Q a b c d)),
      (Sum.prop_dec (P a b c d)), (Sum.prop_dec (Q a b c d));
      cbn; try reflexivity; exfalso; tauto. }
  unfold MagicRoleCount.
  rewrite <- sum_Z_range_add.
  apply sum_Z_range_ext; intros i Hi.
  rewrite <- sum_Z_range_add.
  apply sum_Z_range_ext; intros j Hj.
  rewrite <- sum_Z_range_add.
  apply sum_Z_range_ext; intros k Hk.
  destruct (Z.eq_dec role 0), (Z.eq_dec role 1), (Z.eq_dec role 2);
    apply Hind.
Qed.
Lemma magic_triple_factor__ab_update (xs : list Z) (P : Z -> Z -> Z -> Prop)
    (a : Z -> Z) (b : Z -> Z -> Z) u :
  (forall i j k, 0 <= i < Zlength xs -> 0 <= j < Zlength xs ->
    0 <= k < Zlength xs ->
    (if Sum.prop_dec (P i j k) then 1 else 0) = u * a i * b j k) ->
  Sum.sum (fun i => 0 <= i < Zlength xs) (fun i =>
  Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
  Sum.sum (fun k => 0 <= k < Zlength xs) (fun k =>
    if Sum.prop_dec (P i j k) then 1 else 0))) =
  u * Sum.sum (fun i => 0 <= i < Zlength xs) a *
    Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
    Sum.sum (fun k => 0 <= k < Zlength xs) (fun k => b j k)).
Proof.
  intros Hpoint.
  transitivity
    (Sum.sum (fun i => 0 <= i < Zlength xs) (fun i =>
      u * a i *
      Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
      Sum.sum (fun k => 0 <= k < Zlength xs) (fun k => b j k)))).
  - apply sum_Z_range_ext; intros i Hi.
    rewrite <- sum_Z_range_factor_l.
    apply sum_Z_range_ext; intros j Hj.
    rewrite <- sum_Z_range_factor_l.
    apply sum_Z_range_ext; intros k Hk.
    apply Hpoint; assumption.
  - rewrite sum_Z_range_factor_r, sum_Z_range_factor_l; reflexivity.
Qed.
Lemma magic_slice_indicator_a__ab_update n g B v x y z :
  1 <= g -> 1 <= v <= n -> 1 <= x <= n ->
  1 <= y <= n -> 1 <= z <= n ->
  (if Sum.prop_dec (MagicQuad v x y z /\ z-y=g /\ x=B) then 1 else 0) =
  (if Z.eq_dec v (B-2*g) then 1 else 0) *
  (if Z.eq_dec x B then 1 else 0) *
  (if Sum.prop_dec (B+6*g+1 <= y < n-g+1 /\ z=y+g) then 1 else 0).
Proof.
  intros Hg Hv Hx Hy Hz.
  assert (Heq : (MagicQuad v x y z /\ z-y=g /\ x=B) <->
    (v=B-2*g /\ x=B /\ B+6*g+1 <= y < n-g+1 /\ z=y+g)).
  { unfold MagicQuad; lia. }
  destruct (Sum.prop_dec (MagicQuad v x y z /\ z-y=g /\ x=B)),
    (Z.eq_dec v (B-2*g)), (Z.eq_dec x B),
    (Sum.prop_dec (B+6*g+1 <= y < n-g+1 /\ z=y+g));
    cbn; try reflexivity; exfalso; tauto.
Qed.
Lemma magic_slice_indicator_b__ab_update n g B v x y z :
  1 <= g -> 1 <= v <= n -> 1 <= x <= n ->
  1 <= y <= n -> 1 <= z <= n ->
  (if Sum.prop_dec (MagicQuad x v y z /\ z-y=g /\ v=B) then 1 else 0) =
  (if Z.eq_dec v B then 1 else 0) *
  (if Z.eq_dec x (B-2*g) then 1 else 0) *
  (if Sum.prop_dec (B+6*g+1 <= y < n-g+1 /\ z=y+g) then 1 else 0).
Proof.
  intros Hg Hv Hx Hy Hz.
  assert (Heq : (MagicQuad x v y z /\ z-y=g /\ v=B) <->
    (v=B /\ x=B-2*g /\ B+6*g+1 <= y < n-g+1 /\ z=y+g)).
  { unfold MagicQuad; lia. }
  destruct (Sum.prop_dec (MagicQuad x v y z /\ z-y=g /\ v=B)),
    (Z.eq_dec v B), (Z.eq_dec x (B-2*g)),
    (Sum.prop_dec (B+6*g+1 <= y < n-g+1 /\ z=y+g));
    cbn; try reflexivity; exfalso; tauto.
Qed.
Lemma magic_role_ab_slice__ab_update n xs g B v :
  Forall (fun x => 1 <= x <= n) xs -> 1 <= g -> 1 <= v <= n ->
  MagicRoleCount xs 0 v (fun a b c d => MagicQuad a b c d /\ d-c=g /\ b=B) =
    (if Z.eq_dec v (B-2*g) then
      ItemMultiplicity xs B * MagicRightPairs xs g (B+6*g+1) (n-g+1)
     else 0) /\
  MagicRoleCount xs 1 v (fun a b c d => MagicQuad a b c d /\ d-c=g /\ b=B) =
    (if Z.eq_dec v B then
      ItemMultiplicity xs (B-2*g) * MagicRightPairs xs g (B+6*g+1) (n-g+1)
     else 0).
Proof.
  intros Hxs Hg Hv; split.
  - transitivity
      ((if Z.eq_dec v (B-2*g) then 1 else 0) * ItemMultiplicity xs B *
       MagicRightPairs xs g (B+6*g+1) (n-g+1)).
    + unfold MagicRoleCount.
      change
       (Sum.sum (fun i => 0 <= i < Zlength xs) (fun i =>
        Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
        Sum.sum (fun k => 0 <= k < Zlength xs) (fun k =>
         if Sum.prop_dec (MagicQuad v (Znth i xs 0) (Znth j xs 0) (Znth k xs 0) /\
           Znth k xs 0-Znth j xs 0=g /\ Znth i xs 0=B) then 1 else 0))) =
       (if Z.eq_dec v (B-2*g) then 1 else 0) * ItemMultiplicity xs B *
       MagicRightPairs xs g (B+6*g+1) (n-g+1)).
      unfold ItemMultiplicity; rewrite magic_right_pair_repr__ab_update.
      apply magic_triple_factor__ab_update.
      intros i j k Hi Hj Hk.
      apply magic_slice_indicator_a__ab_update with (n:=n); try assumption;
        eapply Forall_Znth_Zlength; eauto.
    + destruct (Z.eq_dec v (B-2*g)); ring.
  - transitivity
      ((if Z.eq_dec v B then 1 else 0) * ItemMultiplicity xs (B-2*g) *
       MagicRightPairs xs g (B+6*g+1) (n-g+1)).
    + unfold MagicRoleCount.
      change
       (Sum.sum (fun i => 0 <= i < Zlength xs) (fun i =>
        Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
        Sum.sum (fun k => 0 <= k < Zlength xs) (fun k =>
         if Sum.prop_dec (MagicQuad (Znth i xs 0) v (Znth j xs 0) (Znth k xs 0) /\
           Znth k xs 0-Znth j xs 0=g /\ v=B) then 1 else 0))) =
       (if Z.eq_dec v B then 1 else 0) * ItemMultiplicity xs (B-2*g) *
       MagicRightPairs xs g (B+6*g+1) (n-g+1)).
      unfold ItemMultiplicity; rewrite magic_right_pair_repr__ab_update.
      apply magic_triple_factor__ab_update.
      intros i j k Hi Hj Hk.
      apply magic_slice_indicator_b__ab_update with (n:=n); try assumption;
        eapply Forall_Znth_Zlength; eauto.
    + destruct (Z.eq_dec v B); ring.
Qed.
Lemma magic_prefix_ab_step__ab_update xs role fixed g B C :
  0 <= role <= 1 ->
  MagicPrefixCount xs role fixed g (B-1) C =
  MagicPrefixCount xs role fixed g B C +
  MagicRoleCount xs role fixed
    (fun a b c d => MagicQuad a b c d /\ d-c=g /\ b=B).
Proof.
  intros Hrole; unfold MagicPrefixCount.
  assert (Hleb : Z.leb role 1 = true) by (apply Z.leb_le; lia).
  rewrite Hleb.
  rewrite <- magic_role_selected_add__ab_update by
    (intros a b c d; lia).
  apply magic_role_selected_ext__ab_update.
  intros a b c d; unfold MagicQuad; lia.
Qed.
Lemma magic_replace_observe__ab_update n old i w z :
  Zlength (replace_Znth i w old) = n+1 ->
  0 <= i <= n -> 0 <= z <= n ->
  Znth z (replace_Znth i w old) 0 =
  if Z.eq_dec z i then w else Znth z old 0.
Proof.
  intros Hlen Hi Hz; rewrite Zlength_replace_Znth in Hlen.
  destruct (Z.eq_dec z i) as [He|He].
  - subst z; apply Znth_replace_Znth_Same; lia.
  - apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma magic_totals_ab_update__ab_update n xs aa bb cc dd g B :
  Forall (fun x => 1 <= x <= n) xs -> 1 <= g ->
  2*g+1 <= B <= n-7*g-1 ->
  Zlength (replace_Znth (B-2*g)
    (Znth (B-2*g) aa 0 + ItemMultiplicity xs B *
      MagicRightPairs xs g (B+6*g+1) (n-g+1)) aa) = n+1 ->
  Zlength (replace_Znth B
    (Znth B bb 0 + ItemMultiplicity xs (B-2*g) *
      MagicRightPairs xs g (B+6*g+1) (n-g+1)) bb) = n+1 ->
  MagicRoleTotals n xs aa bb cc dd g B 0 ->
  MagicRoleTotals n xs
    (replace_Znth (B-2*g)
      (Znth (B-2*g) aa 0 + ItemMultiplicity xs B *
        MagicRightPairs xs g (B+6*g+1) (n-g+1)) aa)
    (replace_Znth B
      (Znth B bb 0 + ItemMultiplicity xs (B-2*g) *
        MagicRightPairs xs g (B+6*g+1) (n-g+1)) bb)
    cc dd g (B-1) 0.
Proof.
  intros Hxs Hg HB Halen Hblen Htot v Hv.
  specialize (Htot v Hv) as (HA & HBv & HC & HD).
  pose proof (magic_role_ab_slice__ab_update n xs g B v Hxs Hg Hv)
    as [HsliceA HsliceB].
  pose proof (magic_prefix_ab_step__ab_update xs 0 v g B 0 ltac:(lia)) as HstepA.
  pose proof (magic_prefix_ab_step__ab_update xs 1 v g B 0 ltac:(lia)) as HstepB.
  rewrite HsliceA in HstepA; rewrite HsliceB in HstepB.
  split.
  - rewrite (magic_replace_observe__ab_update n aa (B-2*g) _ v Halen
      ltac:(lia) ltac:(lia)).
    rewrite HstepA, <- HA.
    destruct (Z.eq_dec v (B-2*g)); [subst; reflexivity | ring].
  - split.
    + rewrite (magic_replace_observe__ab_update n bb B _ v Hblen
        ltac:(lia) ltac:(lia)).
      rewrite HstepB, <- HBv.
      destruct (Z.eq_dec v B); [subst; reflexivity | ring].
    + split; [exact HC | exact HD].
Qed.
Lemma magic_right_iteration__ab_update xs f g B n r :
  1 <= g -> 2*g+1 <= B <= n-7*g-1 ->
  r = MagicRightPairs xs g (B+6*g+2) (n-g+1) ->
  (forall z, 0 <= z <= n -> Znth z f 0 = ItemMultiplicity xs z) ->
  r + Znth (B+6*g+1) f 0 * Znth (B+6*g+1+g) f 0 =
    MagicRightPairs xs g ((B-1)+6*g+2) (n-g+1).
Proof.
  intros Hg HB Hr Hf.
  rewrite (Hf (B+6*g+1) ltac:(lia)), (Hf (B+6*g+1+g) ltac:(lia)).
  replace ((B-1)+6*g+2) with (B+6*g+1) by lia.
  rewrite magic_right_pairs_step__ab_update by lia.
  replace (B+6*g+1+1) with (B+6*g+2) by lia.
  rewrite <- Hr; ring.
Qed.
Lemma magic_sum_swap__cd_update {A B : Type} (P : A -> Prop) (Q : B -> Prop)
    {FP : Sum.Finite P} {FQ : Sum.Finite Q} (f : A -> B -> Z) :
  Sum.sum P (fun a => Sum.sum Q (fun b => f a b)) =
  Sum.sum Q (fun b => Sum.sum P (fun a => f a b)).
Proof.
  unfold Sum.sum.
  remember (@Sum.enum A P FP) as la.
  remember (@Sum.enum B Q FQ) as lb.
  clear Heqla Heqlb. revert lb.
  induction la as [|a l IH]; intros lb.
  - induction lb; simpl in *; lia.
  - simpl. rewrite IH. clear IH.
    induction lb; simpl in *; lia.
Qed.
Lemma magic_delta_sum__cd_update (low high x : Z) (f : Z -> Z) :
  Sum.sum (fun v => low <= v < high)
    (fun v => if Sum.prop_dec (v = x) then f v else 0) =
  if Sum.prop_dec (low <= x < high) then f x else 0.
Proof.
  destruct (Sum.prop_dec (low <= x < high)) as [Hx|Hx].
  - rewrite (sum_Z_range_split low x high) by lia.
    rewrite (sum_Z_range_split x (x+1) high) by lia.
    rewrite sum_Z_range_single.
    assert (Hlo : Sum.sum (fun v => low <= v < x)
      (fun v => if Sum.prop_dec (v=x) then f v else 0) = 0).
    { apply sum_Z_range_eq_zero. intros v Hv.
      destruct (Sum.prop_dec (v=x)); [subst; lia|reflexivity]. }
    assert (Hhi : Sum.sum (fun v => x+1 <= v < high)
      (fun v => if Sum.prop_dec (v=x) then f v else 0) = 0).
    { apply sum_Z_range_eq_zero. intros v Hv.
      destruct (Sum.prop_dec (v=x)); [subst; lia|reflexivity]. }
    rewrite Hlo,Hhi. destruct (Sum.prop_dec (x=x)); [ring|contradiction].
  - apply sum_Z_range_eq_zero. intros v Hv.
    destruct (Sum.prop_dec (v=x)); [subst; contradiction|reflexivity].
Qed.
Lemma magic_weighted_sum__cd_update (xs : list Z) (low high : Z) (f : Z -> Z) :
  Sum.sum (fun v => low <= v < high)
    (fun v => ItemMultiplicity xs v * f v) =
  Sum.sum (fun i => 0 <= i < Zlength xs)
    (fun i => if Sum.prop_dec (low <= Znth i xs 0 < high)
              then f (Znth i xs 0) else 0).
Proof.
  unfold ItemMultiplicity.
  transitivity (Sum.sum (fun v => low <= v < high)
    (fun v => Sum.sum (fun i => 0 <= i < Zlength xs)
      (fun i => (if Z.eq_dec (Znth i xs 0) v then 1 else 0) * f v))).
  - apply Sum.sum_ext. intros v Hv. symmetry. apply Sum.sum_factor_r.
  - rewrite magic_sum_swap__cd_update. apply Sum.sum_ext. intros i Hi.
    transitivity (Sum.sum (fun v => low <= v < high)
      (fun v => if Sum.prop_dec (v=Znth i xs 0) then f v else 0)).
    + apply Sum.sum_ext. intros v Hv.
      destruct (Z.eq_dec (Znth i xs 0) v),
        (Sum.prop_dec (v=Znth i xs 0)); try lia; ring.
    + apply magic_delta_sum__cd_update.
Qed.
Lemma magic_left_pair_count__cd_update (xs : list Z) (gap low high : Z) :
  MagicLeftPairs xs gap low high =
  Sum.sum (fun i => 0 <= i < Zlength xs) (fun i =>
  Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
    if Sum.prop_dec (low <= Znth j xs 0 < high /\
                     Znth i xs 0 = Znth j xs 0 - 2*gap) then 1 else 0)).
Proof.
  unfold MagicLeftPairs.
  transitivity (Sum.sum (fun b => low <= b < high)
    (fun b => ItemMultiplicity xs b * ItemMultiplicity xs (b-2*gap))).
  - apply Sum.sum_ext. intros b Hb. ring.
  - rewrite magic_weighted_sum__cd_update.
    rewrite magic_sum_swap__cd_update. apply Sum.sum_ext. intros j Hj.
    destruct (Sum.prop_dec (low <= Znth j xs 0 < high)) as [Hrange|Hrange].
    + unfold ItemMultiplicity. apply Sum.sum_ext. intros i Hi.
      destruct (Z.eq_dec (Znth i xs 0) (Znth j xs 0 - 2*gap)),
        (Sum.prop_dec (low <= Znth j xs 0 < high /\
                      Znth i xs 0 = Znth j xs 0 - 2*gap)); tauto.
    + symmetry. apply sum_Z_range_eq_zero. intros i Hi.
      destruct (Sum.prop_dec (low <= Znth j xs 0 < high /\
                      Znth i xs 0 = Znth j xs 0 - 2*gap)); tauto.
Qed.
Lemma magic_left_pair_bounds__cd_update (xs : list Z) (gap low high m : Z) :
  Zlength xs = m -> 0 <= m ->
  0 <= MagicLeftPairs xs gap low high <= m*m.
Proof.
  intros Hlen Hm. rewrite magic_left_pair_count__cd_update, Hlen.
  split.
  - apply Sum.sum_nonneg. intros i Hi. apply Sum.sum_nonneg. intros j Hj.
    match goal with |- context [Sum.prop_dec ?P] => destruct (Sum.prop_dec P); lia end.
  - eapply Z.le_trans.
    + apply sum_Z_range_upper_bound; [lia|]. intros i Hi.
      apply sum_Z_range_upper_bound with (b:=1); [lia|]. intros j Hj.
      match goal with |- context [Sum.prop_dec ?P] => destruct (Sum.prop_dec P); lia end.
    + nia.
Qed.
Lemma magic_left_pairs_step__cd_update (xs : list Z) (gap low last : Z) :
  low <= last ->
  MagicLeftPairs xs gap low (last+1) = MagicLeftPairs xs gap low last +
    ItemMultiplicity xs (last-2*gap) * ItemMultiplicity xs last.
Proof.
  intros H. unfold MagicLeftPairs.
  exact (sum_Z_range_extend_right low last
    (fun b => ItemMultiplicity xs (b-2*gap)*ItemMultiplicity xs b) H).
Qed.
Lemma magic_indicator_ext__cd_update (P Q : Prop) :
  (P <-> Q) -> (if Sum.prop_dec P then 1 else 0) =
                (if Sum.prop_dec Q then 1 else 0).
Proof.
  intros H. destruct (Sum.prop_dec P),(Sum.prop_dec Q); tauto.
Qed.
Lemma magic_indicator_or__cd_update (P Q : Prop) :
  ~(P /\ Q) ->
  (if Sum.prop_dec (P \/ Q) then 1 else 0) =
  (if Sum.prop_dec P then 1 else 0) + (if Sum.prop_dec Q then 1 else 0).
Proof.
  intros H. destruct (Sum.prop_dec (P \/ Q)),
    (Sum.prop_dec P),(Sum.prop_dec Q); try tauto; lia.
Qed.
Lemma magic_role_selected_ext__cd_update xs role fixed P Q :
  (forall a b c d, P a b c d <-> Q a b c d) ->
  MagicRoleCount xs role fixed P = MagicRoleCount xs role fixed Q.
Proof.
  intros H. unfold MagicRoleCount.
  apply Sum.sum_ext. intros i Hi.
  apply Sum.sum_ext. intros j Hj.
  apply Sum.sum_ext. intros k Hk.
  destruct (Z.eq_dec role 0); [apply magic_indicator_ext__cd_update; apply H|].
  destruct (Z.eq_dec role 1); [apply magic_indicator_ext__cd_update; apply H|].
  destruct (Z.eq_dec role 2); apply magic_indicator_ext__cd_update; apply H.
Qed.
Lemma magic_role_selected_add__cd_update xs role fixed P Q :
  (forall a b c d, ~(P a b c d /\ Q a b c d)) ->
  MagicRoleCount xs role fixed (fun a b c d => P a b c d \/ Q a b c d) =
  MagicRoleCount xs role fixed P + MagicRoleCount xs role fixed Q.
Proof.
  intros H. unfold MagicRoleCount. rewrite <- Sum.sum_add.
  apply Sum.sum_ext. intros i Hi. rewrite <- Sum.sum_add.
  apply Sum.sum_ext. intros j Hj. rewrite <- Sum.sum_add.
  apply Sum.sum_ext. intros k Hk.
  destruct (Z.eq_dec role 0); [apply magic_indicator_or__cd_update; apply H|].
  destruct (Z.eq_dec role 1); [apply magic_indicator_or__cd_update; apply H|].
  destruct (Z.eq_dec role 2); apply magic_indicator_or__cd_update; apply H.
Qed.
Lemma magic_prefix_advance__cd_update xs role fixed gap bcut c :
  2 <= role ->
  MagicPrefixCount xs role fixed gap bcut (c+1) =
  MagicPrefixCount xs role fixed gap bcut c +
  MagicRoleCount xs role fixed
    (fun a b cv d => MagicQuad a b cv d /\ d-cv=gap /\ cv=c).
Proof.
  intros Hr. assert (Hleb : Z.leb role 1 = false) by (apply Z.leb_gt; lia).
  unfold MagicPrefixCount. rewrite !Hleb.
  transitivity (MagicRoleCount xs role fixed
    (fun a b cv d =>
      (MagicQuad a b cv d /\ (d-cv<gap \/ (d-cv=gap /\ cv<c))) \/
      (MagicQuad a b cv d /\ d-cv=gap /\ cv=c))).
  - apply magic_role_selected_ext__cd_update. intros a b cv d.
    split.
    + intros [HQ [Hlt|[Heq Hcut]]].
      * left. split; [exact HQ|left; exact Hlt].
      * destruct (Z_lt_ge_dec cv c) as [Hbefore|Hnow].
        -- left. split; [exact HQ|right; split; lia].
        -- right. split; [exact HQ|split; lia].
    + intros [[HQ [Hlt|[Heq Hcut]]]|[HQ [Heq Hnow]]].
      * split; [exact HQ|left; exact Hlt].
      * split; [exact HQ|right; split; lia].
      * split; [exact HQ|right; split; lia].
  - apply magic_role_selected_add__cd_update. intros a b cv d. intuition lia.
Qed.
Lemma magic_role_count_zero__cd_update xs role fixed P :
  (forall a b c d, ~P a b c d) -> MagicRoleCount xs role fixed P = 0.
Proof.
  intros H. unfold MagicRoleCount.
  apply sum_Z_range_eq_zero. intros i Hi.
  apply sum_Z_range_eq_zero. intros j Hj.
  apply sum_Z_range_eq_zero. intros k Hk.
  destruct (Z.eq_dec role 0); [destruct (Sum.prop_dec _); [exfalso; eapply H; eassumption|reflexivity]|].
  destruct (Z.eq_dec role 1); [destruct (Sum.prop_dec _); [exfalso; eapply H; eassumption|reflexivity]|].
  destruct (Z.eq_dec role 2); destruct (Sum.prop_dec _);
    try reflexivity; exfalso; eapply H; eassumption.
Qed.
Lemma magic_pair_triple_factor__cd_update (xs : list Z) low high gap target :
  Sum.sum (fun i => 0 <= i < Zlength xs) (fun i =>
  Sum.sum (fun j => 0 <= j < Zlength xs) (fun j =>
  Sum.sum (fun k => 0 <= k < Zlength xs) (fun k =>
    if Sum.prop_dec (low <= Znth j xs 0 < high /\
      Znth i xs 0 = Znth j xs 0-2*gap /\ Znth k xs 0=target)
    then 1 else 0))) =
  ItemMultiplicity xs target * MagicLeftPairs xs gap low high.
Proof.
  rewrite magic_left_pair_count__cd_update.
  rewrite <- Sum.sum_factor_l.
  apply Sum.sum_ext. intros i Hi. rewrite <- Sum.sum_factor_l.
  apply Sum.sum_ext. intros j Hj.
  destruct (Sum.prop_dec (low <= Znth j xs 0 < high /\
                          Znth i xs 0 = Znth j xs 0-2*gap)) as [Hp|Hp].
  - replace (ItemMultiplicity xs target * 1) with (ItemMultiplicity xs target) by ring.
    unfold ItemMultiplicity. apply Sum.sum_ext. intros k Hk.
    destruct (Sum.prop_dec (low <= Znth j xs 0 < high /\
      Znth i xs 0 = Znth j xs 0-2*gap /\ Znth k xs 0=target)),
      (Z.eq_dec (Znth k xs 0) target); tauto.
  - rewrite Z.mul_0_r. apply sum_Z_range_eq_zero. intros k Hk.
    destruct (Sum.prop_dec (low <= Znth j xs 0 < high /\
      Znth i xs 0 = Znth j xs 0-2*gap /\ Znth k xs 0=target)); tauto.
Qed.
Lemma magic_quad_c_slice__cd_update a b cv d gap c :
  1 <= a -> 1 <= gap ->
  (MagicQuad a b cv d /\ d-cv=gap /\ cv=c <->
    2*gap+1 <= b < c-6*gap /\ a=b-2*gap /\ d=c+gap /\ cv=c).
Proof.
  intros Ha Hg. unfold MagicQuad. intuition lia.
Qed.
Lemma magic_role_c_slice__cd_update xs n m fixed gap c :
  Pre n m xs -> 1 <= gap ->
  MagicRoleCount xs 2 fixed
    (fun a b cv d => MagicQuad a b cv d /\ d-cv=gap /\ cv=c) =
  if Z.eq_dec fixed c
  then ItemMultiplicity xs (c+gap) * MagicLeftPairs xs gap (2*gap+1) (c-6*gap)
  else 0.
Proof.
  intros HP Hg. destruct HP as [Hn [Hm [Hlen [Hxs Hout]]]].
  destruct (Z.eq_dec fixed c) as [Heq|Hneq].
  - subst fixed. unfold MagicRoleCount.
    destruct (Z.eq_dec 2 0); [lia|]. destruct (Z.eq_dec 2 1); [lia|].
    destruct (Z.eq_dec 2 2); [|contradiction].
    rewrite <- magic_pair_triple_factor__cd_update.
    apply Sum.sum_ext. intros i Hi. apply Sum.sum_ext. intros j Hj.
    apply Sum.sum_ext. intros k Hk. apply magic_indicator_ext__cd_update.
    pose proof (Forall_Znth_Zlength _ _ 0 i Hxs Hi) as Ha.
    pose proof (magic_quad_c_slice__cd_update (Znth i xs 0) (Znth j xs 0)
      c (Znth k xs 0) gap c (proj1 Ha) Hg) as He.
    intuition lia.
  - unfold MagicRoleCount.
    destruct (Z.eq_dec 2 0); [lia|]. destruct (Z.eq_dec 2 1); [lia|].
    destruct (Z.eq_dec 2 2); [|contradiction].
    apply sum_Z_range_eq_zero. intros i Hi.
    apply sum_Z_range_eq_zero. intros j Hj.
    apply sum_Z_range_eq_zero. intros k Hk.
    destruct (Sum.prop_dec _); [intuition congruence|reflexivity].
Qed.
Lemma magic_role_d_slice__cd_update xs n m fixed gap c :
  Pre n m xs -> 1 <= gap ->
  MagicRoleCount xs 3 fixed
    (fun a b cv d => MagicQuad a b cv d /\ d-cv=gap /\ cv=c) =
  if Z.eq_dec fixed (c+gap)
  then ItemMultiplicity xs c * MagicLeftPairs xs gap (2*gap+1) (c-6*gap)
  else 0.
Proof.
  intros HP Hg. destruct HP as [Hn [Hm [Hlen [Hxs Hout]]]].
  destruct (Z.eq_dec fixed (c+gap)) as [Heq|Hneq].
  - subst fixed. unfold MagicRoleCount.
    destruct (Z.eq_dec 3 0); [lia|]. destruct (Z.eq_dec 3 1); [lia|].
    destruct (Z.eq_dec 3 2); [lia|].
    rewrite <- magic_pair_triple_factor__cd_update.
    apply Sum.sum_ext. intros i Hi. apply Sum.sum_ext. intros j Hj.
    apply Sum.sum_ext. intros k Hk. apply magic_indicator_ext__cd_update.
    pose proof (Forall_Znth_Zlength _ _ 0 i Hxs Hi) as Ha.
    pose proof (magic_quad_c_slice__cd_update (Znth i xs 0) (Znth j xs 0)
      (Znth k xs 0) (c+gap) gap c (proj1 Ha) Hg) as He.
    intuition lia.
  - unfold MagicRoleCount.
    destruct (Z.eq_dec 3 0); [lia|]. destruct (Z.eq_dec 3 1); [lia|].
    destruct (Z.eq_dec 3 2); [lia|].
    apply sum_Z_range_eq_zero. intros i Hi.
    apply sum_Z_range_eq_zero. intros j Hj.
    apply sum_Z_range_eq_zero. intros k Hk.
    destruct (Sum.prop_dec _); [intuition lia|reflexivity].
Qed.
Lemma magic_role_cd_slice__cd_update xs n m fixed gap c :
  Pre n m xs -> 1 <= gap ->
  (MagicRoleCount xs 2 fixed
    (fun a b cv d => MagicQuad a b cv d /\ d-cv=gap /\ cv=c) =
   if Z.eq_dec fixed c
   then ItemMultiplicity xs (c+gap)*MagicLeftPairs xs gap (2*gap+1) (c-6*gap)
   else 0) /\
  (MagicRoleCount xs 3 fixed
    (fun a b cv d => MagicQuad a b cv d /\ d-cv=gap /\ cv=c) =
   if Z.eq_dec fixed (c+gap)
   then ItemMultiplicity xs c*MagicLeftPairs xs gap (2*gap+1) (c-6*gap)
   else 0).
Proof.
  intros HP Hg. split.
  - apply magic_role_c_slice__cd_update with (n:=n) (m:=m); assumption.
  - apply magic_role_d_slice__cd_update with (n:=n) (m:=m); assumption.
Qed.
Lemma magic_replace_observe__cd_update (n : Z) (l : list Z) i v x :
  Zlength (replace_Znth i v l) = n+1 ->
  0 <= i <= n -> 0 <= x <= n ->
  Znth x (replace_Znth i v l) 0 =
    if Z.eq_dec x i then v else Znth x l 0.
Proof.
  intros Hlen Hi Hx. rewrite Zlength_replace_Znth in Hlen.
  destruct (Z.eq_dec x i) as [Heq|Hneq].
  - subst x. apply Znth_replace_Znth_Same. lia.
  - apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma magic_totals_cd_update__cd_update n m xs aa bb cc dd gap c :
  Pre n m xs -> 1 <= gap -> 8*gap+2 <= c -> c+gap <= n ->
  MagicRoleTotals n xs aa bb cc dd gap (2*gap) c ->
  Zlength (replace_Znth c (Znth c cc 0 +
    ItemMultiplicity xs (c+gap)*MagicLeftPairs xs gap (2*gap+1) (c-6*gap)) cc) = n+1 ->
  Zlength (replace_Znth (c+gap) (Znth (c+gap) dd 0 +
    ItemMultiplicity xs c*MagicLeftPairs xs gap (2*gap+1) (c-6*gap)) dd) = n+1 ->
  MagicRoleTotals n xs aa bb
    (replace_Znth c (Znth c cc 0 +
      ItemMultiplicity xs (c+gap)*MagicLeftPairs xs gap (2*gap+1) (c-6*gap)) cc)
    (replace_Znth (c+gap) (Znth (c+gap) dd 0 +
      ItemMultiplicity xs c*MagicLeftPairs xs gap (2*gap+1) (c-6*gap)) dd)
    gap (2*gap) (c+1).
Proof.
  intros HP Hg Hc Hcn HT HC HD. intros v Hv.
  destruct (HT v Hv) as [HA [HB [HCV HDV]]].
  split; [exact HA|]. split; [exact HB|]. split.
  - rewrite (magic_replace_observe__cd_update n cc c _ v HC ltac:(lia) ltac:(lia)).
    rewrite (magic_prefix_advance__cd_update xs 2 v gap (2*gap) c ltac:(lia)).
    rewrite (magic_role_c_slice__cd_update xs n m v gap c HP Hg).
    destruct (Z.eq_dec v c) as [Heq|Hneq].
    + subst v. rewrite HCV. reflexivity.
    + rewrite HCV. ring.
  - rewrite (magic_replace_observe__cd_update n dd (c+gap) _ v HD ltac:(lia) ltac:(lia)).
    rewrite (magic_prefix_advance__cd_update xs 3 v gap (2*gap) c ltac:(lia)).
    rewrite (magic_role_d_slice__cd_update xs n m v gap c HP Hg).
    destruct (Z.eq_dec v (c+gap)) as [Heq|Hneq].
    + subst v. rewrite HDV. reflexivity.
    + rewrite HDV. ring.
Qed.
Lemma magic_left_observed_step__cd_update xs n f gap c lp :
  1 <= gap -> 8*gap+2 <= c -> c+gap <= n ->
  (forall z, 0 <= z <= n -> Znth z f 0 = ItemMultiplicity xs z) ->
  lp = MagicLeftPairs xs gap (2*gap+1) (c-6*gap-1) ->
  lp + Znth ((c-6*gap-1)-2*gap) f 0 * Znth (c-6*gap-1) f 0 =
    MagicLeftPairs xs gap (2*gap+1) ((c+1)-6*gap-1).
Proof.
  intros Hg Hc Hcn HF Hlp.
  rewrite (HF ((c-6*gap-1)-2*gap) ltac:(lia)).
  rewrite (HF (c-6*gap-1) ltac:(lia)), Hlp.
  replace ((c+1)-6*gap-1) with ((c-6*gap-1)+1) by lia.
  symmetry. apply magic_left_pairs_step__cd_update. lia.
Qed.
Lemma magic_role_selected_ext__phase_advance :
  forall n xs role fixed (P Q : Z -> Z -> Z -> Z -> Prop),
  Forall (fun x => 1 <= x <= n) xs ->
  1 <= fixed <= n ->
  (forall a b c d, 1 <= a <= n -> 1 <= b <= n ->
    1 <= c <= n -> 1 <= d <= n ->
    (P a b c d <-> Q a b c d)) ->
  MagicRoleCount xs role fixed P = MagicRoleCount xs role fixed Q.
Proof.
  intros n xs role fixed P Q Hxs Hfixed Heq.
  unfold MagicRoleCount.
  apply Sum.sum_ext. intros i Hi.
  apply Sum.sum_ext. intros j Hj.
  apply Sum.sum_ext. intros k Hk.
  pose proof (Forall_Znth_Zlength _ xs 0 i Hxs Hi) as Hx.
  pose proof (Forall_Znth_Zlength _ xs 0 j Hxs Hj) as Hy.
  pose proof (Forall_Znth_Zlength _ xs 0 k Hxs Hk) as Hz.
  cbn zeta.
  assert (Hiff :
    (if Z.eq_dec role 0 then P fixed (Znth i xs 0) (Znth j xs 0) (Znth k xs 0)
     else if Z.eq_dec role 1 then P (Znth i xs 0) fixed (Znth j xs 0) (Znth k xs 0)
     else if Z.eq_dec role 2 then P (Znth i xs 0) (Znth j xs 0) fixed (Znth k xs 0)
     else P (Znth i xs 0) (Znth j xs 0) (Znth k xs 0) fixed) <->
    (if Z.eq_dec role 0 then Q fixed (Znth i xs 0) (Znth j xs 0) (Znth k xs 0)
     else if Z.eq_dec role 1 then Q (Znth i xs 0) fixed (Znth j xs 0) (Znth k xs 0)
     else if Z.eq_dec role 2 then Q (Znth i xs 0) (Znth j xs 0) fixed (Znth k xs 0)
     else Q (Znth i xs 0) (Znth j xs 0) (Znth k xs 0) fixed)).
  {
    destruct (Z.eq_dec role 0); [apply Heq; assumption|].
    destruct (Z.eq_dec role 1); [apply Heq; assumption|].
    destruct (Z.eq_dec role 2); apply Heq; assumption.
  }
  destruct (Sum.prop_dec _) as [HP|HP];
    destruct (Sum.prop_dec _) as [HQ|HQ]; try reflexivity; tauto.
Qed.
Lemma magic_quad_stage_bounds__phase_advance :
  forall n a b c d g,
  1 <= a <= n -> 1 <= b <= n -> 1 <= c <= n -> 1 <= d <= n ->
  MagicQuad a b c d -> d - c = g ->
  1 <= g /\ 2*g+1 <= b /\ 8*g+2 <= c /\ c <= n-g.
Proof.
  unfold MagicQuad. intros. intuition lia.
Qed.
Lemma magic_prefix_c_start__phase_advance :
  forall n xs role fixed g,
  Forall (fun x => 1 <= x <= n) xs -> 1 <= fixed <= n ->
  MagicPrefixCount xs role fixed g (2*g) 0 =
  MagicPrefixCount xs role fixed g (2*g) (8*g+2).
Proof.
  intros n xs role fixed g Hxs Hv. unfold MagicPrefixCount.
  eapply magic_role_selected_ext__phase_advance with (n:=n);
    [exact Hxs|exact Hv|].
  intros a b c d Haa Hbb Hcc Hdd.
  destruct (Z.leb role 1); unfold MagicQuad; intuition lia.
Qed.
Lemma magic_prefix_gap_advance__phase_advance :
  forall n xs role fixed g,
  Forall (fun x => 1 <= x <= n) xs -> 1 <= fixed <= n ->
  MagicPrefixCount xs role fixed g (2*g) (n-g+1) =
  MagicPrefixCount xs role fixed (g+1) n 0.
Proof.
  intros n xs role fixed g Hxs Hv. unfold MagicPrefixCount.
  eapply magic_role_selected_ext__phase_advance with (n:=n);
    [exact Hxs|exact Hv|].
  intros a b c d Haa Hbb Hcc Hdd.
  destruct (Z.leb role 1); unfold MagicQuad; intuition lia.
Qed.
Lemma magic_totals_c_start__phase_advance :
  forall n xs aa bb cc dd g,
  Forall (fun x => 1 <= x <= n) xs ->
  MagicRoleTotals n xs aa bb cc dd g (2*g) 0 ->
  MagicRoleTotals n xs aa bb cc dd g (2*g) (8*g+2).
Proof.
  intros n xs aa bb cc dd g Hxs Htot value Hv.
  specialize (Htot value Hv).
  destruct Htot as (Ha & Hb & Hc & Hd).
  rewrite (magic_prefix_c_start__phase_advance n xs 0 value g Hxs Hv) in Ha.
  rewrite (magic_prefix_c_start__phase_advance n xs 1 value g Hxs Hv) in Hb.
  rewrite (magic_prefix_c_start__phase_advance n xs 2 value g Hxs Hv) in Hc.
  rewrite (magic_prefix_c_start__phase_advance n xs 3 value g Hxs Hv) in Hd.
  exact (conj Ha (conj Hb (conj Hc Hd))).
Qed.
Lemma magic_totals_gap_advance__phase_advance :
  forall n xs aa bb cc dd g,
  Forall (fun x => 1 <= x <= n) xs ->
  MagicRoleTotals n xs aa bb cc dd g (2*g) (n-g+1) ->
  MagicRoleTotals n xs aa bb cc dd (g+1) n 0.
Proof.
  intros n xs aa bb cc dd g Hxs Htot value Hv.
  specialize (Htot value Hv).
  destruct Htot as (Ha & Hb & Hc & Hd).
  rewrite (magic_prefix_gap_advance__phase_advance n xs 0 value g Hxs Hv) in Ha.
  rewrite (magic_prefix_gap_advance__phase_advance n xs 1 value g Hxs Hv) in Hb.
  rewrite (magic_prefix_gap_advance__phase_advance n xs 2 value g Hxs Hv) in Hc.
  rewrite (magic_prefix_gap_advance__phase_advance n xs 3 value g Hxs Hv) in Hd.
  exact (conj Ha (conj Hb (conj Hc Hd))).
Qed.
Lemma magic_left_pairs_empty__phase_advance :
  forall xs g,
  MagicLeftPairs xs g (2*g+1) (8*g+2-6*g-1) = 0.
Proof.
  intros. unfold MagicLeftPairs.
  apply sum_Z_range_empty. lia.
Qed.
Lemma magic_quad_gap_bound__final_result : forall n a b c d,
  1 <= a <= n -> 1 <= b <= n -> 1 <= c <= n -> 1 <= d <= n ->
  MagicQuad a b c d -> 9*(d-c)+2 <= n.
Proof. intros n a b c d Ha Hb Hc Hd Hq. unfold MagicQuad in Hq. lia. Qed.
Lemma magic_indicator_complete__final_result : forall n gap a b c d (Q : Prop),
  1 <= a <= n -> 1 <= b <= n -> 1 <= c <= n -> 1 <= d <= n ->
  9*gap+2 > n ->
  (if Sum.prop_dec (MagicQuad a b c d /\ (d-c<gap \/ (d-c=gap /\ Q))) then 1 else 0) =
  (if Sum.prop_dec (MagicQuad a b c d) then 1 else 0).
Proof.
  intros n gap a b c d Q Ha Hb Hc Hd He.
  destruct (Sum.prop_dec (MagicQuad a b c d /\ (d-c<gap \/ (d-c=gap /\ Q)))) as [Hp|Hp];
  destruct (Sum.prop_dec (MagicQuad a b c d)) as [Hq|Hq]; try reflexivity.
  - exfalso. apply Hq. exact (proj1 Hp).
  - exfalso. apply Hp. split; [exact Hq|]. left.
    pose proof (magic_quad_gap_bound__final_result n a b c d Ha Hb Hc Hd Hq). lia.
Qed.
Lemma magic_prefix_complete__final_result : forall n xs role fixed gap,
  Forall (fun x => 1 <= x <= n) xs -> 1 <= fixed <= n -> 9*gap+2 > n ->
  MagicPrefixCount xs role fixed gap n 0 = MagicRoleCount xs role fixed MagicQuad.
Proof.
  intros n xs role fixed gap HF HV HE.
  unfold MagicPrefixCount, MagicRoleCount.
  apply Sum.sum_ext. intros i Hi.
  apply Sum.sum_ext. intros j Hj.
  apply Sum.sum_ext. intros k Hk.
  pose proof (Forall_Znth_Zlength _ xs 0 i HF Hi) as HX.
  pose proof (Forall_Znth_Zlength _ xs 0 j HF Hj) as HY.
  pose proof (Forall_Znth_Zlength _ xs 0 k HF Hk) as HZ.
  destruct (Z.eq_dec role 0); [|destruct (Z.eq_dec role 1); [|destruct (Z.eq_dec role 2)]];
    apply magic_indicator_complete__final_result with (n:=n); assumption.
Qed.
Lemma magic_totals_imply_spec__final_result : forall n m xs aa bb cc dd gap,
  Pre n m xs -> 9*gap+2 > n -> MagicRoleTotals n xs aa bb cc dd gap n 0 ->
  Spec xs aa bb cc dd.
Proof.
  intros n m xs aa bb cc dd gap HP HE HT.
  destruct HP as [HN [HM [HL [HF Hout]]]].
  unfold Spec. intros i Hi.
  pose proof (Forall_Znth_Zlength _ xs 0 i HF Hi) as HV.
  specialize (HT (Znth i xs 0) HV).
  destruct HT as [HA [HB [HC HD]]].
  rewrite (magic_prefix_complete__final_result n xs 0 (Znth i xs 0) gap HF HV HE) in HA.
  rewrite (magic_prefix_complete__final_result n xs 1 (Znth i xs 0) gap HF HV HE) in HB.
  rewrite (magic_prefix_complete__final_result n xs 2 (Znth i xs 0) gap HF HV HE) in HC.
  rewrite (magic_prefix_complete__final_result n xs 3 (Znth i xs 0) gap HF HV HE) in HD.
  repeat split; assumption.
Qed.
Lemma magic_indicator_ext__gap_entry (P Q : Prop) :
  (P <-> Q) ->
  (if Sum.prop_dec P then 1 else 0) =
  (if Sum.prop_dec Q then 1 else 0).
Proof.
  intro Hiff.
  destruct (Sum.prop_dec P), (Sum.prop_dec Q); tauto.
Qed.
Lemma magic_role_ext__gap_entry : forall xs n role fixed P Q,
  Forall (fun x => 1 <= x <= n) xs ->
  1 <= fixed <= n ->
  (forall a b c d,
    1 <= a <= n -> 1 <= b <= n ->
    1 <= c <= n -> 1 <= d <= n ->
    P a b c d <-> Q a b c d) ->
  MagicRoleCount xs role fixed P = MagicRoleCount xs role fixed Q.
Proof.
  intros xs n role fixed P Q Hxs Hfixed Heq.
  unfold MagicRoleCount.
  apply Sum.sum_ext; intros i Hi.
  apply Sum.sum_ext; intros j Hj.
  apply Sum.sum_ext; intros k Hk.
  pose proof (Forall_Znth_Zlength _ xs 0 i Hxs Hi) as Hx.
  pose proof (Forall_Znth_Zlength _ xs 0 j Hxs Hj) as Hy.
  pose proof (Forall_Znth_Zlength _ xs 0 k Hxs Hk) as Hz.
  cbn zeta.
  destruct (Z.eq_dec role 0); [apply magic_indicator_ext__gap_entry; apply Heq; assumption|].
  destruct (Z.eq_dec role 1); [apply magic_indicator_ext__gap_entry; apply Heq; assumption|].
  destruct (Z.eq_dec role 2); apply magic_indicator_ext__gap_entry; apply Heq; assumption.
Qed.
Lemma magic_prefix_b_start__gap_entry : forall xs n gap role fixed,
  Forall (fun x => 1 <= x <= n) xs ->
  1 <= fixed <= n ->
  MagicPrefixCount xs role fixed gap n 0 =
  MagicPrefixCount xs role fixed gap (n - 7 * gap - 1) 0.
Proof.
  intros xs n gap role fixed Hxs Hfixed.
  unfold MagicPrefixCount.
  apply (magic_role_ext__gap_entry xs n role fixed); [exact Hxs|exact Hfixed|].
  intros a b c d Ha Hb Hc Hd.
  destruct (Z.leb role 1); [|tauto].
  split; intros [Hquad Hselected]; split; try exact Hquad;
    destruct Hselected as [Hlt|[Hgap Hcut]]; try (left; exact Hlt);
    exfalso; unfold MagicQuad in Hquad;
    destruct Hquad as [Hab [Hbc [Hcd [Heq Hstrict]]]]; lia.
Qed.
Lemma magic_totals_b_start__gap_entry : forall n xs aa bb cc dd gap,
  Forall (fun x => 1 <= x <= n) xs ->
  MagicRoleTotals n xs aa bb cc dd gap n 0 ->
  MagicRoleTotals n xs aa bb cc dd gap (n - 7 * gap - 1) 0.
Proof.
  intros n xs aa bb cc dd gap Hxs Htot value Hvalue.
  specialize (Htot value Hvalue).
  rewrite <- (magic_prefix_b_start__gap_entry xs n gap 0 value Hxs Hvalue).
  rewrite <- (magic_prefix_b_start__gap_entry xs n gap 1 value Hxs Hvalue).
  rewrite <- (magic_prefix_b_start__gap_entry xs n gap 2 value Hxs Hvalue).
  rewrite <- (magic_prefix_b_start__gap_entry xs n gap 3 value Hxs Hvalue).
  exact Htot.
Qed.
Lemma magic_right_pairs_empty__gap_entry : forall xs gap endpoint,
  MagicRightPairs xs gap endpoint endpoint = 0.
Proof.
  intros xs gap endpoint.
  unfold MagicRightPairs.
  apply sum_Z_range_empty. lia.
Qed.
Lemma magic_multiplicity_prefix_step__histogram : forall xs item z,
  0 <= item < Zlength xs ->
  ItemMultiplicity (sublist 0 (item + 1) xs) z =
  ItemMultiplicity (sublist 0 item xs) z +
    (if Z.eq_dec (Znth item xs 0) z then 1 else 0).
Proof.
  intros xs item z Hi.
  assert (Hold : ItemMultiplicity (sublist 0 item xs) z =
    Sum.sum (fun i => 0 <= i < item)
      (fun i => if Z.eq_dec (Znth i xs 0) z then 1 else 0)).
  { unfold ItemMultiplicity. rewrite Zlength_sublist0 by lia.
    apply sum_Z_range_ext. intros i Hii.
    rewrite Znth_sublist0 by lia. reflexivity. }
  assert (Hnew : ItemMultiplicity (sublist 0 (item + 1) xs) z =
    Sum.sum (fun i => 0 <= i < item + 1)
      (fun i => if Z.eq_dec (Znth i xs 0) z then 1 else 0)).
  { unfold ItemMultiplicity. rewrite Zlength_sublist0 by lia.
    apply sum_Z_range_ext. intros i Hii.
    rewrite Znth_sublist0 by lia. reflexivity. }
  rewrite Hold, Hnew. apply sum_Z_range_extend_right. lia.
Qed.
Lemma magic_histogram_replace_step__histogram :
  forall n item x xs f aa bb cc dd,
  0 <= item < Zlength xs -> 0 <= x <= n ->
  x = Znth item xs 0 ->
  Zlength (replace_Znth x (Znth x f 0 + 1) f) = n + 1 ->
  (forall z, 0 <= z <= n ->
    ((((((Znth z f 0 = ItemMultiplicity (sublist 0 item xs) z /\
      0 <= Znth z f 0) /\ Znth z f 0 <= item) /\
      Znth z aa 0 = 0) /\ Znth z bb 0 = 0) /\
      Znth z cc 0 = 0) /\ Znth z dd 0 = 0)) ->
  forall z, 0 <= z <= n ->
    ((((((Znth z (replace_Znth x (Znth x f 0 + 1) f) 0 =
      ItemMultiplicity (sublist 0 (item + 1) xs) z /\
      0 <= Znth z (replace_Znth x (Znth x f 0 + 1) f) 0) /\
      Znth z (replace_Znth x (Znth x f 0 + 1) f) 0 <= item + 1) /\
      Znth z aa 0 = 0) /\ Znth z bb 0 = 0) /\
      Znth z cc 0 = 0) /\ Znth z dd 0 = 0).
Proof.
  intros n item x xs f aa bb cc dd Hi Hx Hread Hlen Hfreq z Hz.
  rewrite Zlength_replace_Znth in Hlen.
  specialize (Hfreq z Hz).
  destruct Hfreq as [[[[[[Hmult Hlo] Hhi] Ha] Hb] Hc] Hd].
  rewrite (magic_multiplicity_prefix_step__histogram xs item z Hi).
  rewrite <- Hread.
  destruct (Z.eq_dec x z) as [Heq | Hneq].
  - subst z. rewrite Znth_replace_Znth_Same by lia.
    repeat split; try assumption; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    repeat split; try assumption; lia.
Qed.
Lemma magic_empty_multiplicity__initialization : forall z,
  ItemMultiplicity [] z = 0.
Proof.
  intro z. unfold ItemMultiplicity. rewrite Zlength_nil.
  apply sum_Z_range_empty. lia.
Qed.
Lemma magic_initial_prefix__initialization : forall n xs role value,
  (forall i, 0 <= i < Zlength xs -> 1 <= Znth i xs 0 <= n) ->
  1 <= value <= n -> 0 <= role <= 3 ->
  MagicPrefixCount xs role value 1 n 0 = 0.
Proof.
  intros n xs role value Hxs Hv Hr.
  unfold MagicPrefixCount, MagicRoleCount.
  transitivity (Sum.sum (fun i => 0 <= i < Zlength xs) (fun _ => 0)).
  2: apply Sum.sum_zero.
  apply Sum.sum_ext. intros i Hi.
  transitivity (Sum.sum (fun j => 0 <= j < Zlength xs) (fun _ => 0)).
  2: apply Sum.sum_zero.
  apply Sum.sum_ext. intros j Hj.
  transitivity (Sum.sum (fun k => 0 <= k < Zlength xs) (fun _ => 0)).
  2: apply Sum.sum_zero.
  apply Sum.sum_ext. intros k Hk.
  pose proof (Hxs i Hi) as Hxi.
  pose proof (Hxs j Hj) as Hxj.
  pose proof (Hxs k Hk) as Hxk.
  cbn zeta.
  destruct (Z.eq_dec role 0) as [E0|N0].
  - subst role. cbn [Z.leb]. destruct (Sum.prop_dec _) as [Hbad|Hgood].
    + unfold MagicQuad in Hbad. cbn in Hbad. lia.
    + reflexivity.
  - destruct (Z.eq_dec role 1) as [E1|N1].
    + subst role. cbn [Z.leb]. destruct (Sum.prop_dec _) as [Hbad|Hgood].
      * unfold MagicQuad in Hbad. cbn in Hbad. lia.
      * reflexivity.
    + destruct (Z.eq_dec role 2) as [E2|N2].
      * subst role. cbn [Z.leb]. destruct (Sum.prop_dec _) as [Hbad|Hgood].
        -- unfold MagicQuad in Hbad. cbn in Hbad. lia.
        -- reflexivity.
      * assert (role = 3) by lia. subst role. cbn [Z.leb].
        destruct (Sum.prop_dec _) as [Hbad|Hgood].
        -- unfold MagicQuad in Hbad. cbn in Hbad. lia.
        -- reflexivity.
Qed.
Lemma magic_initial_totals__initialization : forall n xs aa bb cc dd,
  (forall i, 0 <= i < Zlength xs -> 1 <= Znth i xs 0 <= n) ->
  (forall z, 1 <= z <= n ->
    Znth z aa 0 = 0 /\ Znth z bb 0 = 0 /\
    Znth z cc 0 = 0 /\ Znth z dd 0 = 0) ->
  MagicRoleTotals n xs aa bb cc dd 1 n 0.
Proof.
  intros n xs aa bb cc dd Hxs Hzero z Hz.
  destruct (Hzero z Hz) as [Ha [Hb [Hc Hd]]].
  rewrite Ha, Hb, Hc, Hd.
  repeat split; symmetry; apply magic_initial_prefix__initialization;
    try exact Hxs; lia.
Qed.
Lemma nonnegative_product_bounds__ab_safety
    (x y upper_x upper_y : Z)
    (Hx : 0 <= x <= upper_x) (Hy : 0 <= y <= upper_y) :
  0 <= x * y <= upper_x * upper_y.
Proof.
  destruct Hx as [Hx0 Hx1], Hy as [Hy0 Hy1].
  split.
  - apply Z.mul_nonneg_nonneg; lia.
  - apply Z.mul_le_mono_nonneg; lia.
Qed.
Lemma operations_bounds__ab_safety
    (m rp fa fb fc fd aa bb : Z)
    (Hm : 1 <= m <= 40000) (Hr : 0 <= rp <= m * m)
    (Ha : 0 <= fa <= m) (Hb : 0 <= fb <= m)
    (Hc : 0 <= fc <= m) (Hd : 0 <= fd <= m)
    (Haa : 0 <= aa <= m * m * m) (Hbb : 0 <= bb <= m * m * m) :
  0 <= rp + fc * fd <= 3200000000 /\
  0 <= fc * fd <= 1600000000 /\
  0 <= aa + fb * (rp + fc * fd) <= 192000000000000 /\
  0 <= fb * (rp + fc * fd) <= 128000000000000 /\
  0 <= bb + fa * (rp + fc * fd) <= 192000000000000 /\
  0 <= fa * (rp + fc * fd) <= 128000000000000.
Proof.
  pose proof (nonnegative_product_bounds__ab_safety m m 40000 40000
    ltac:(lia) ltac:(lia)) as Hm2.
  pose proof (nonnegative_product_bounds__ab_safety (m * m) m
    1600000000 40000 ltac:(lia) ltac:(lia)) as Hm3.
  pose proof (nonnegative_product_bounds__ab_safety fc fd
    40000 40000 ltac:(lia) ltac:(lia)) as Hpair.
  assert (Hsum : 0 <= rp + fc * fd <= 3200000000) by lia.
  pose proof (nonnegative_product_bounds__ab_safety fb (rp + fc * fd)
    40000 3200000000 ltac:(lia) ltac:(lia)) as Hterm_b.
  pose proof (nonnegative_product_bounds__ab_safety fa (rp + fc * fd)
    40000 3200000000 ltac:(lia) ltac:(lia)) as Hterm_a.
  repeat split; lia.
Qed.

Lemma magic_prefix_count_bounds__refreshed_invariants xs m role fixed gap bcut ccut :
  Zlength xs = m -> 0 <= m ->
  0 <= MagicPrefixCount xs role fixed gap bcut ccut <= m * m * m.
Proof.
  intros Hlen Hm. unfold MagicPrefixCount, MagicRoleCount.
  rewrite Hlen. split.
  - apply Sum.sum_nonneg; intros i Hi.
    apply Sum.sum_nonneg; intros j Hj.
    apply Sum.sum_nonneg; intros k Hk.
    match goal with |- context [Sum.prop_dec ?P] => destruct (Sum.prop_dec P); lia end.
  - eapply Z.le_trans.
    + apply sum_Z_range_upper_bound with (b := m * m); [lia |].
      intros i Hi. eapply Z.le_trans.
      * apply sum_Z_range_upper_bound with (b := m); [lia |].
        intros j Hj. eapply Z.le_trans.
        -- apply sum_Z_range_upper_bound with (b := 1); [lia |].
           intros k Hk. match goal with |- context [Sum.prop_dec ?P] => destruct (Sum.prop_dec P); lia end.
        -- lia.
      * ring_simplify; lia.
    + ring_simplify; lia.
Qed.
