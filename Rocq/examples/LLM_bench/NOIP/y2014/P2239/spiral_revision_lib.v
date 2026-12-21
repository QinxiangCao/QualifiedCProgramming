From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* Direct observation of the mathematical matrix, with one-based coordinates. *)
Definition SpiralValue (g : list (list Z)) (i j : Z) : Z :=
  Znth (j - 1) (Znth (i - 1) g []) 0.

(* Independent geometric specification: start at 1, advance by one along the
   clockwise directed boundary edges of every concentric square, then step
   right from its final cell into the next square. No rank formula occurs here.
   In a singleton square all edge clauses are empty; in a 2x2 square the left
   upward clause is empty. Thus corners are visited exactly once. *)
Definition SpiralMatrix (n : Z) (g : list (list Z)) : Prop :=
  1 <= n /\ Zlength g = n /\
  Forall (fun row => Zlength row = n) g /\
  SpiralValue g 1 1 = 1 /\
  (forall k, 0 <= k -> 2 * k < n ->
    (forall c, k + 1 <= c < n - k ->
      SpiralValue g (k + 1) (c + 1) =
        SpiralValue g (k + 1) c + 1) /\
    (forall r, k + 1 <= r < n - k ->
      SpiralValue g (r + 1) (n - k) =
        SpiralValue g r (n - k) + 1) /\
    (forall c, k + 1 < c <= n - k ->
      SpiralValue g (n - k) (c - 1) =
        SpiralValue g (n - k) c + 1) /\
    (forall r, k + 2 < r <= n - k ->
      SpiralValue g (r - 1) (k + 1) =
        SpiralValue g r (k + 1) + 1) /\
    (2 * k + 2 < n ->
      SpiralValue g (k + 2) (k + 2) =
        SpiralValue g (k + 2) (k + 1) + 1)).

(* Internal algorithmic formula, separate from the matrix specification.
   A cell lies on the concentric square at distance k from the outer boundary.
   Before this square, all n^2 - (n-2*k)^2 cells in the surrounding rings have
   been visited. Its boundary is read clockwise from the upper-left corner. *)
Definition SpiralRank (n i j : Z) : Z :=
  let k := Z.min (Z.min (i - 1) (j - 1)) (Z.min (n - i) (n - j)) in
  let s := n - 2 * k in
  let r := i - k in
  let c := j - k in
  n * n - s * s +
    if Z.eqb r 1 then c
    else if Z.eqb c s then s + r - 1
    else if Z.eqb r s then 3 * s - c - 1
    else 4 * s - r - 2.

From Stdlib Require Import Lia Psatz.
From Stdlib Require Import Lia.
Lemma spiral_rank_ring_coordinates__matrix_foundation : forall n k i j,
  1 <= n -> 0 <= k -> 2*k < n ->
  k+1 <= i <= n-k -> k+1 <= j <= n-k ->
  (i=k+1 \/ j=n-k \/ i=n-k \/ j=k+1) ->
  SpiralRank n i j = n*n-(n-2*k)*(n-2*k) +
    if Z.eqb (i-k) 1 then j-k
    else if Z.eqb (j-k) (n-2*k) then (n-2*k)+(i-k)-1
    else if Z.eqb (i-k) (n-2*k) then 3*(n-2*k)-(j-k)-1
    else 4*(n-2*k)-(i-k)-2.
Proof.
  intros n k i j Hn Hk Hs Hi Hj Hb.
  unfold SpiralRank.
  assert (Hmin : Z.min (Z.min (i-1) (j-1)) (Z.min (n-i) (n-j)) = k).
  { repeat match goal with |- context [Z.min ?a ?b] =>
      let E := fresh "E" in destruct (Z.min_spec a b) as [[? E]|[? E]]; rewrite E end;
      destruct Hb as [Hb|[Hb|[Hb|Hb]]]; lia. }
  rewrite Hmin. reflexivity.
Qed.
Lemma spiral_rank_geometry__matrix_foundation : forall n,
  1 <= n -> SpiralRank n 1 1 = 1 /\
  (forall k, 0 <= k -> 2*k < n ->
    (forall c, k+1 <= c < n-k ->
      SpiralRank n (k+1) (c+1) = SpiralRank n (k+1) c + 1) /\
    (forall r, k+1 <= r < n-k ->
      SpiralRank n (r+1) (n-k) = SpiralRank n r (n-k) + 1) /\
    (forall c, k+1 < c <= n-k ->
      SpiralRank n (n-k) (c-1) = SpiralRank n (n-k) c + 1) /\
    (forall r, k+2 < r <= n-k ->
      SpiralRank n (r-1) (k+1) = SpiralRank n r (k+1) + 1) /\
    (2*k+2 < n -> SpiralRank n (k+2) (k+2) =
      SpiralRank n (k+2) (k+1) + 1)).
Proof.
  intros n Hn. split.
  - rewrite (spiral_rank_ring_coordinates__matrix_foundation n 0 1 1) by lia.
    simpl. ring.
  - intros k Hk Hs. repeat split; try (intros x Hx).
    all: try (rewrite (spiral_rank_ring_coordinates__matrix_foundation n k) by (lia || tauto);
              rewrite (spiral_rank_ring_coordinates__matrix_foundation n k) by (lia || tauto)).
    all: try (repeat match goal with |- context [Z.eqb ?a ?b] =>
                destruct (Z.eqb a b) eqn:? end;
              repeat match goal with H : Z.eqb _ _ = _ |- _ =>
                apply Z.eqb_eq in H || apply Z.eqb_neq in H end; nia).
    intros Hinner.
    rewrite (spiral_rank_ring_coordinates__matrix_foundation n (k+1) (k+2) (k+2)) by lia.
    rewrite (spiral_rank_ring_coordinates__matrix_foundation n k (k+2) (k+1)) by lia.
    repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) eqn:? end;
      repeat match goal with H : Z.eqb _ _ = _ |- _ =>
        apply Z.eqb_eq in H || apply Z.eqb_neq in H end; nia.
Qed.
Lemma spiral_walk_up__matrix_foundation : forall (f:Z->Z) a b,
  a <= b -> (forall x, a <= x < b -> f (x+1) = f x + 1) ->
  forall x, a <= x <= b -> f x = f a + x-a.
Proof.
  intros f a b Hab Hedge x Hx.
  remember (Z.to_nat (x-a)) as m eqn:Em.
  assert (Hd: x = a + Z.of_nat m) by (subst m; rewrite Z2Nat.id by lia; lia).
  rewrite Hd. clear Em.
  assert (Hm: a + Z.of_nat m <= b) by lia.
  clear Hd Hx x. induction m as [|m IH].
  - simpl. replace (a+0) with a by lia. lia.
  - rewrite Nat2Z.inj_succ in *.
    assert (Hbound: a + Z.of_nat m <= b) by lia.
    specialize (IH Hbound).
    replace (a + Z.succ (Z.of_nat m)) with ((a+Z.of_nat m)+1) by lia.
    rewrite Hedge by (pose proof (Nat2Z.is_nonneg m); lia). lia.
Qed.
Lemma spiral_walk_down__matrix_foundation : forall (f:Z->Z) a b,
  a <= b -> (forall x, a < x <= b -> f (x-1) = f x + 1) ->
  forall x, a <= x <= b -> f x = f b + b-x.
Proof.
  intros f a b Hab Hedge x Hx.
  pose proof (spiral_walk_up__matrix_foundation (fun y => f (b-y)) 0 (b-a)) as H.
  specialize (H ltac:(lia)).
  assert (He: forall y, 0 <= y < b-a -> f (b-(y+1)) = f (b-y)+1).
  { intros y Hy. replace (b-(y+1)) with ((b-y)-1) by lia. apply Hedge. lia. }
  specialize (H He (b-x) ltac:(lia)).
  cbn beta in H.
  replace (b-(b-x)) with x in H by lia.
  replace (b-0) with b in H by lia. lia.
Qed.
Lemma spiral_matrix_sides__matrix_foundation : forall n g k A,
  SpiralMatrix n g -> 0 <= k -> 2*k < n ->
  SpiralValue g (k+1) (k+1) = A ->
  (forall c, k+1 <= c <= n-k ->
    SpiralValue g (k+1) c = A+c-k-1) /\
  (forall r, k+1 <= r <= n-k ->
    SpiralValue g r (n-k) = A+(n-2*k)+r-k-2) /\
  (forall c, k+1 <= c <= n-k ->
    SpiralValue g (n-k) c = A+3*(n-2*k)-c+k-2) /\
  (forall r, k+2 <= r <= n-k ->
    SpiralValue g r (k+1) = A+4*(n-2*k)-r+k-3).
Proof.
  intros n g k A HM Hk Hs HA.
  destruct HM as [Hn [Hl [Hr [Hstart Hedges]]]].
  destruct (Hedges k Hk Hs) as [Ht [Hright [Hb [Hleft Hinner]]]].
  assert (T: forall c, k+1 <= c <= n-k -> SpiralValue g (k+1) c = A+c-k-1).
  { intros c Hc. rewrite (spiral_walk_up__matrix_foundation (SpiralValue g (k+1))
      (k+1) (n-k) ltac:(lia) Ht c Hc), HA. lia. }
  assert (R: forall r, k+1 <= r <= n-k -> SpiralValue g r (n-k) = A+(n-2*k)+r-k-2).
  { intros r Hrr. rewrite (spiral_walk_up__matrix_foundation (fun x => SpiralValue g x (n-k))
      (k+1) (n-k) ltac:(lia) Hright r Hrr), T by lia. lia. }
  assert (B: forall c, k+1 <= c <= n-k -> SpiralValue g (n-k) c = A+3*(n-2*k)-c+k-2).
  { intros c Hc. rewrite (spiral_walk_down__matrix_foundation (SpiralValue g (n-k))
      (k+1) (n-k) ltac:(lia) Hb c Hc), R by lia. lia. }
  repeat split; auto.
  intros r Hrr.
  rewrite (spiral_walk_down__matrix_foundation (fun x => SpiralValue g x (k+1))
    (k+2) (n-k) ltac:(lia) Hleft r Hrr), B by lia. lia.
Qed.
Lemma spiral_matrix_start__matrix_foundation : forall n g k,
  SpiralMatrix n g -> 0 <= k -> 2*k < n ->
  SpiralValue g (k+1) (k+1) = n*n-(n-2*k)*(n-2*k)+1.
Proof.
  intros n g k HM Hk Hs.
  remember (Z.to_nat k) as m eqn:Heqm.
  assert (He: k = Z.of_nat m) by (subst m; rewrite Z2Nat.id by lia; reflexivity).
  subst k. clear Heqm Hk. revert Hs. induction m as [|m IH]; intros Hs.
  - simpl. destruct HM as [_ [_ [_ [Hstart _]]]]. simpl in Hstart. nia.
  - rewrite Nat2Z.inj_succ in *.
    specialize (IH ltac:(lia)).
    pose proof (spiral_matrix_sides__matrix_foundation n g (Z.of_nat m)
      (n*n-(n-2*Z.of_nat m)*(n-2*Z.of_nat m)+1) HM
      (Nat2Z.is_nonneg m) ltac:(lia) IH) as [_ [_ [_ HL]]].
    specialize (HL (Z.of_nat m+2) ltac:(lia)).
    destruct HM as [_ [_ [_ [_ HE]]]].
    destruct (HE (Z.of_nat m) (Nat2Z.is_nonneg m) ltac:(lia)) as [_ [_ [_ [_ HEinner]]]].
    specialize (HEinner ltac:(lia)).
    replace (Z.succ (Z.of_nat m)+1) with (Z.of_nat m+2) by lia.
    rewrite HEinner, HL. ring.
Qed.
Lemma spiral_matrix_value_rank__matrix_foundation : forall n g i j,
  SpiralMatrix n g -> 1<=i<=n -> 1<=j<=n ->
  SpiralValue g i j = SpiralRank n i j.
Proof.
  intros n g i j HM Hi Hj.
  pose proof HM as [Hn _].
  set (k := Z.min (Z.min (i-1) (j-1)) (Z.min (n-i) (n-j))).
  assert (HG: 0<=k /\ 2*k<n /\ k+1<=i<=n-k /\ k+1<=j<=n-k /\
    (i=k+1 \/ j=n-k \/ i=n-k \/ j=k+1)).
  { unfold k. repeat match goal with |- context [Z.min ?a ?b] =>
      let E := fresh "E" in destruct (Z.min_spec a b) as [[? E]|[? E]]; rewrite E end; lia. }
  clearbody k. destruct HG as [Hk [Hs [Hii [Hjj HB]]]].
  rewrite (spiral_rank_ring_coordinates__matrix_foundation n k i j Hn Hk Hs Hii Hjj HB).
  pose proof (spiral_matrix_start__matrix_foundation n g k HM Hk Hs) as HA.
  destruct (spiral_matrix_sides__matrix_foundation n g k _ HM Hk Hs HA) as [T [R [B L]]].
  destruct (Z.eqb (i-k) 1) eqn:Ei.
  - apply Z.eqb_eq in Ei. assert (i=k+1) by lia. subst i. rewrite T by lia. ring.
  - apply Z.eqb_neq in Ei. destruct (Z.eqb (j-k) (n-2*k)) eqn:Ej.
    + apply Z.eqb_eq in Ej. assert (j=n-k) by lia. subst j. rewrite R by lia. ring.
    + apply Z.eqb_neq in Ej. destruct (Z.eqb (i-k) (n-2*k)) eqn:Eii.
      * apply Z.eqb_eq in Eii. assert (i=n-k) by lia. subst i. rewrite B by lia. ring.
      * apply Z.eqb_neq in Eii. assert (j=k+1) by lia. subst j. rewrite L by lia. ring.
Qed.
Lemma spiral_nth_map_seq__matrix_foundation : forall (A:Type) (f:nat->A) a m t d,
  (t < m)%nat -> nth t (map f (seq a m)) d = f (a+t)%nat.
Proof.
  intros A f a m. revert a. induction m as [|m IH]; intros a t d Ht; [lia|].
  destruct t as [|t].
  - simpl. now rewrite Nat.add_0_r.
  - simpl. rewrite IH by lia. f_equal. lia.
Qed.
Lemma spiral_grid_lookup__matrix_foundation : forall n i j,
  1<=n -> 1<=i<=n -> 1<=j<=n ->
  SpiralValue
    (map (fun r => map (fun c => SpiralRank n (Z.of_nat r+1) (Z.of_nat c+1))
      (seq 0 (Z.to_nat n))) (seq 0 (Z.to_nat n))) i j = SpiralRank n i j.
Proof.
  intros n i j Hn Hi Hj. unfold SpiralValue, Znth.
  rewrite spiral_nth_map_seq__matrix_foundation by lia.
  rewrite spiral_nth_map_seq__matrix_foundation by lia.
  simpl Nat.add. rewrite !Z2Nat.id by lia.
  replace (i-1+1) with i by lia. replace (j-1+1) with j by lia. reflexivity.
Qed.
Lemma spiral_matrix_exists__matrix_foundation : forall n,
  1<=n -> exists g, SpiralMatrix n g.
Proof.
  intros n Hn.
  exists (map (fun r => map (fun c => SpiralRank n (Z.of_nat r+1) (Z.of_nat c+1))
      (seq 0 (Z.to_nat n))) (seq 0 (Z.to_nat n))).
  unfold SpiralMatrix.
  split; [exact Hn|]. split.
  - rewrite Zlength_correct, map_length, seq_length, Z2Nat.id by lia. reflexivity.
  - split.
    + apply Forall_forall. intros row Hr. apply in_map_iff in Hr.
      destruct Hr as [r [<- Hr]].
      rewrite Zlength_correct, map_length, seq_length, Z2Nat.id by lia. reflexivity.
    + pose proof (spiral_rank_geometry__matrix_foundation n Hn) as [Hstart Hedges].
      split.
      * rewrite spiral_grid_lookup__matrix_foundation by lia. exact Hstart.
      * intros k Hk Hs. destruct (Hedges k Hk Hs) as [T [R [B [L I]]]].
        repeat split; try (intros x Hx).
        all: try (rewrite !spiral_grid_lookup__matrix_foundation by lia; auto).
        intros Hinner. rewrite !spiral_grid_lookup__matrix_foundation by lia. auto.
Qed.
Lemma rank_right__top_right_returns : forall n i j,
  1 <= i <= n -> 1 <= j <= n -> j = n -> i <> 1 ->
  SpiralRank n i j = n + i - 1.
Proof.
  intros n i j Hi Hj HjN Hneq. subst j.
  unfold SpiralRank.
  assert (Z.min (n-i) (n-n) = 0) as Hright.
  { rewrite Z.sub_diag. apply Z.min_r. lia. }
  rewrite Hright.
  assert (Z.min (Z.min (i-1) (n-1)) 0 = 0) as Houter.
  { apply Z.min_r. apply Z.min_glb; lia. }
  rewrite Houter.
  replace (n-2*0) with n by ring.
  replace (i-0) with i by ring.
  replace (n-0) with n by ring.
  rewrite (proj2 (Z.eqb_neq i 1) Hneq), Z.eqb_refl. ring.
Qed.
Lemma rank_top__top_right_returns : forall n i j,
  1 <= i <= n -> 1 <= j <= n -> i = 1 ->
  SpiralRank n i j = j.
Proof.
  intros n i j Hi Hj Hi1. subst i.
  unfold SpiralRank.
  assert (Z.min (1-1) (j-1) = 0) as Hleft.
  { replace (1-1) with 0 by ring. apply Z.min_l. lia. }
  rewrite Hleft.
  assert (Z.min 0 (Z.min (n-1) (n-j)) = 0) as Houter.
  { apply Z.min_l. apply Z.min_glb; lia. }
  rewrite Houter.
  replace (n-2*0) with n by ring.
  replace (1-0) with 1 by ring.
  replace (j-0) with j by ring.
  rewrite Z.eqb_refl. ring.
Qed.

(* Removing the outer ring changes the rank by its 4 * (n - 1) cells. *)
Lemma spiral_rank_shrink__loop_preservation : forall n i j,
  SpiralRank n i j = 4 * (n - 1) + SpiralRank (n - 2) (i - 1) (j - 1).
Proof.
  intros n i j.
  assert (Hshift : forall a b : Z,
    Z.min (a - 1) (b - 1) = Z.min a b - 1).
  { intros a b. destruct (Z_le_dec a b).
    - rewrite !Z.min_l by lia. reflexivity.
    - rewrite !Z.min_r by lia. reflexivity. }
  assert (Hmin :
    Z.min (Z.min (i - 1 - 1) (j - 1 - 1))
      (Z.min (n - 2 - (i - 1)) (n - 2 - (j - 1))) =
    Z.min (Z.min (i - 1) (j - 1)) (Z.min (n - i) (n - j)) - 1).
  { replace (n - 2 - (i - 1)) with ((n - i) - 1) by ring.
    replace (n - 2 - (j - 1)) with ((n - j) - 1) by ring.
    rewrite (Hshift (i - 1) (j - 1)), (Hshift (n - i) (n - j)).
    apply Hshift. }
  unfold SpiralRank. rewrite Hmin. cbn zeta.
  set (k := Z.min (Z.min (i - 1) (j - 1)) (Z.min (n - i) (n - j))).
  replace (n - 2 - 2 * (k - 1)) with (n - 2 * k) by ring.
  replace (i - 1 - (k - 1)) with (i - k) by ring.
  replace (j - 1 - (k - 1)) with (j - k) by ring.
  destruct (Z.eqb (i - k) 1);
    destruct (Z.eqb (j - k) (n - 2 * k));
    destruct (Z.eqb (i - k) (n - 2 * k)); ring.
Qed.
