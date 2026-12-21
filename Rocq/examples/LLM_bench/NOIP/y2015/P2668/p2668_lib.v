From Stdlib Require Import ZArith List Bool.
Import ListNotations. Open Scope Z_scope.
Definition card (h:list Z) (i:Z) := nth (Z.to_nat i) h 0.
Definition prefix_count (h:list Z) (n:Z) : Z :=
 fold_right Z.add 0 (firstn (Z.to_nat n) h).
Definition hand (h:list Z) : Prop := length h=15%nat /\
 (forall i,0<=i<13 -> 0<=card h i<=4) /\
 (forall i,13<=i<15 -> 0<=card h i<=1) /\ fold_right Z.add 0 h<=23.
Definition shaped (m:list Z) (lo hi q a b w:Z) : Prop :=
 length m=15%nat /\ forall i,0<=i<15 -> card m i=
 (if (lo<=?i)&&(i<=?hi) then q else 0)+
 (if i=?a then w else 0)+(if i=?b then w else 0).
Definition legal (m:list Z) : Prop :=
 (exists i q,0<=i<15 /\ 1<=q<=4 /\ (13<=i -> q=1) /\ shaped m i i q (-1) (-1) 0) \/
 shaped m 13 14 1 (-1) (-1) 0 \/
 (exists lo hi q,0<=lo<=hi /\ hi<12 /\ 1<=q<=3 /\
 ((q=1 /\ 5<=hi-lo+1) \/ (q=2 /\ 3<=hi-lo+1) \/ (q=3 /\ 2<=hi-lo+1)) /\ shaped m lo hi q (-1) (-1) 0) \/
 (exists i a w,0<=i<13 /\ 0<=a<15 /\ a<>i /\ 1<=w<=2 /\ (w=2 -> a<13) /\ shaped m i i 3 a (-1) w) \/
 (exists i a b w,0<=i<13 /\ 0<=a<=b /\ b<15 /\ a<>i /\ b<>i /\ 1<=w<=2 /\ (w=2 -> b<13) /\ shaped m i i 4 a b w).
Definition removes (h m rest:list Z) : Prop := length rest=15%nat /\ length m=15%nat /\
 forall i,0<=i<15 -> 0<=card m i<=card h i /\ card rest i=card h i-card m i.
Inductive finishes : list Z -> nat -> Prop :=
 | finished : finishes (repeat 0 15) O
 | played : forall h m rest k, legal m -> removes h m rest -> finishes rest k -> finishes h (S k).
Definition minimum (h:list Z) (answer:Z) : Prop :=
 exists k,answer=Z.of_nat k /\ finishes h k /\ forall j,finishes h j -> (k<=j)%nat.
Definition need (i lo hi q a b w:Z) : Z :=
 (if (lo<=?i)&&(i<=?hi) then q else 0)+(if i=?a then w else 0)+(if i=?b then w else 0).
Definition candidate (h:list Z) (lo hi q a b w result:Z) : Prop :=
 (exists rest, length rest=15%nat /\
 (forall i,0<=i<15 -> 0<=need i lo hi q a b w<=card h i /\ card rest i=card h i-need i lo hi q a b w) /\
 (exists r,minimum rest r /\ result=1+r)) \/
 ((exists i,0<=i<15 /\ card h i<need i lo hi q a b w) /\ result=24).

Lemma hand_card_bound_low (h : list Z) (i : Z) (Hh : hand h) (Hi : 0 <= i < 13) :
  0 <= card h i /\ card h i <= 4.
Proof.
  destruct Hh as [Hlen [Hlow [Hhigh Hsum]]].
  apply Hlow; assumption.
Qed.

Lemma hand_card_bound_high (h : list Z) (i : Z) (Hh : hand h) (Hi : 13 <= i < 15) :
  0 <= card h i /\ card h i <= 1.
Proof.
  destruct Hh as [Hlen [Hlow [Hhigh Hsum]]].
  apply Hhigh; assumption.
Qed.
From Stdlib Require Import Lia.

Lemma fold_firstn_succ (cards : list Z) (position : nat) :
  fold_right Z.add 0 (firstn (S position) cards) =
  fold_right Z.add 0 (firstn position cards) + nth position cards 0.
Proof.
  revert cards.
  induction position as [|position IH].
  - intros cards. destruct cards as [|value rest]; simpl; lia.
  - intros cards. destruct cards as [|value rest].
    + simpl. lia.
    + change (value + fold_right Z.add 0 (firstn (S position) rest) =
              (value + fold_right Z.add 0 (firstn position rest)) + nth position rest 0).
      rewrite IH. lia.
Qed.

Lemma prefix_count_succ (cards : list Z) (position : Z) :
  0 <= position ->
  prefix_count cards (position + 1) = prefix_count cards position + card cards position.
Proof.
  intros Hposition. unfold prefix_count, card.
  rewrite Z2Nat.inj_add by lia.
  change (Z.to_nat 1) with 1%nat.
  rewrite Nat.add_1_r.
  apply fold_firstn_succ.
Qed.

Lemma prefix_count_zero (cards : list Z) : prefix_count cards 0 = 0.
Proof. reflexivity. Qed.

Lemma hand_card_nonneg (cards : list Z) (position : Z)
    (Hcards : hand cards) (Hposition : 0 <= position) :
  0 <= card cards position.
Proof.
  destruct Hcards as [Hlength [Hlow [Hhigh Hsum]]].
  destruct (Z_lt_ge_dec position 13) as [Hlt13 | Hge13].
  - apply Hlow. lia.
  - destruct (Z_lt_ge_dec position 15) as [Hlt15 | Hge15].
    + apply Hhigh. lia.
    + unfold card.
      rewrite nth_overflow by (rewrite Hlength; apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; lia).
      lia.
Qed.

Lemma hand_card_upper4 (cards : list Z) (position : Z)
    (Hcards : hand cards) (Hposition : 0 <= position) :
  card cards position <= 4.
Proof.
  destruct Hcards as [Hlength [Hlow [Hhigh Hsum]]].
  destruct (Z_lt_ge_dec position 13) as [Hlt13 | Hge13].
  - pose proof (Hlow position (conj Hposition Hlt13)). lia.
  - destruct (Z_lt_ge_dec position 15) as [Hlt15 | Hge15].
    + assert (Hrange : 13 <= position < 15) by lia.
      pose proof (Hhigh position Hrange). lia.
    + unfold card.
      rewrite nth_overflow by (rewrite Hlength; apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; lia).
      lia.
Qed.

Lemma prefix_count_nat_nonneg (cards : list Z) (bound : nat) (Hcards : hand cards) :
  0 <= prefix_count cards (Z.of_nat bound).
Proof.
  induction bound as [|bound IH].
  - change (0 <= prefix_count cards 0). rewrite prefix_count_zero. lia.
  - replace (Z.of_nat (S bound)) with (Z.of_nat bound + 1)
      by (rewrite Nat2Z.inj_succ; lia).
    rewrite prefix_count_succ by lia.
    pose proof (hand_card_nonneg cards (Z.of_nat bound) Hcards) as Hcard.
    lia.
Qed.

Lemma prefix_count_nonneg (cards : list Z) (bound : Z)
    (Hcards : hand cards) (Hbound : 0 <= bound) :
  0 <= prefix_count cards bound.
Proof.
  rewrite <- (Z2Nat.id bound) by lia.
  apply prefix_count_nat_nonneg. exact Hcards.
Qed.

Lemma prefix_count_nat_bound (cards : list Z) (bound : nat) (Hcards : hand cards) :
  prefix_count cards (Z.of_nat bound) <= 4 * Z.of_nat bound.
Proof.
  induction bound as [|bound IH].
  - change (prefix_count cards 0 <= 4 * 0). rewrite prefix_count_zero. lia.
  - replace (Z.of_nat (S bound)) with (Z.of_nat bound + 1)
      by (rewrite Nat2Z.inj_succ; lia).
    rewrite prefix_count_succ by lia.
    pose proof (hand_card_upper4 cards (Z.of_nat bound) Hcards) as Hcard.
    lia.
Qed.

Lemma prefix_count_bound (cards : list Z) (bound : Z)
    (Hcards : hand cards) (Hbound : 0 <= bound) :
  prefix_count cards bound <= 4 * bound.
Proof.
  rewrite <- (Z2Nat.id bound) by lia.
  apply prefix_count_nat_bound. exact Hcards.
Qed.

Lemma prefix_count_full (cards : list Z) (Hcards : hand cards) :
  prefix_count cards 15 = fold_right Z.add 0 cards.
Proof.
  destruct Hcards as [Hlength Hrest].
  unfold prefix_count.
  change (Z.to_nat 15) with 15%nat.
  rewrite <- Hlength.
  rewrite firstn_all.
  reflexivity.
Qed.

Lemma prefix_count_zero_cards_nat (cards : list Z) (Hcards : hand cards) (bound : nat) :
  prefix_count cards (Z.of_nat bound) = 0 ->
  forall position, 0 <= position -> position < Z.of_nat bound -> card cards position = 0.
Proof.
  induction bound as [|bound IH].
  - intros Hprefix position Hnonnegative Hlt. lia.
  - intros Hprefix position Hnonnegative Hlt.
    replace (Z.of_nat (S bound)) with (Z.of_nat bound + 1) in Hprefix, Hlt
      by (rewrite Nat2Z.inj_succ; lia).
    rewrite prefix_count_succ in Hprefix by lia.
    pose proof (prefix_count_nat_nonneg cards bound Hcards) as Hprior.
    pose proof (hand_card_nonneg cards (Z.of_nat bound) Hcards) as Hcurrent.
    assert (Hcurrent_zero : card cards (Z.of_nat bound) = 0) by lia.
    assert (Hprefix_zero : prefix_count cards (Z.of_nat bound) = 0) by lia.
    destruct (Z_lt_ge_dec position (Z.of_nat bound)) as [Hbefore | Hnow].
    + apply IH; assumption.
    + assert (position = Z.of_nat bound) by lia.
      subst position. exact Hcurrent_zero.
Qed.

Lemma hand_eq_repeat_zero (cards : list Z) (Hcards : hand cards)
    (Hzero : forall position, 0 <= position -> position < 15 -> card cards position = 0) :
  cards = repeat 0 15.
Proof.
  destruct Hcards as [Hlength Hrest].
  eapply nth_ext with (d := 0).
  - rewrite Hlength. rewrite repeat_length. reflexivity.
  - intros position Hposition.
    rewrite Hlength in Hposition.
    rewrite nth_repeat.
    assert (Hindex_nonnegative : 0 <= Z.of_nat position) by lia.
    assert (Hindex_lt : Z.of_nat position < 15).
    { assert (Hnat : (position < 15)%nat) by exact Hposition.
      apply Nat2Z.inj_lt in Hnat.
      cbn in Hnat.
      exact Hnat.
    }
    pose proof (Hzero (Z.of_nat position) Hindex_nonnegative Hindex_lt) as Hcard.
    unfold card in Hcard.
    rewrite Nat2Z.id in Hcard.
    exact Hcard.
Qed.

Lemma minimum_zero_hand (cards : list Z) (Hcards : hand cards) :
  prefix_count cards 15 = 0 -> minimum cards 0.
Proof.
  intros Hzero.
  pose proof (prefix_count_zero_cards_nat cards Hcards 15 Hzero) as HzeroCards.
  pose proof (hand_eq_repeat_zero cards Hcards HzeroCards) as Heq.
  unfold minimum.
  exists 0%nat.
  split.
  - reflexivity.
  - split.
    + rewrite Heq. constructor.
    + intros j Hj. apply Nat.le_0_l.
Qed.

Definition answer_reachable (h : list Z) (x : Z) : Prop :=
  exists k : nat, x = Z.of_nat k /\ finishes h k.

Definition mask_entry (position lo hi q a b w : Z) : Z :=
  need position lo hi q a b w.

Definition move_mask (lo hi q a b w : Z) : list Z :=
  [mask_entry 0 lo hi q a b w; mask_entry 1 lo hi q a b w;
   mask_entry 2 lo hi q a b w; mask_entry 3 lo hi q a b w;
   mask_entry 4 lo hi q a b w; mask_entry 5 lo hi q a b w;
   mask_entry 6 lo hi q a b w; mask_entry 7 lo hi q a b w;
   mask_entry 8 lo hi q a b w; mask_entry 9 lo hi q a b w;
   mask_entry 10 lo hi q a b w; mask_entry 11 lo hi q a b w;
   mask_entry 12 lo hi q a b w; mask_entry 13 lo hi q a b w;
   mask_entry 14 lo hi q a b w].

Lemma move_mask_length (lo hi q a b w : Z) :
  length (move_mask lo hi q a b w) = 15%nat.
Proof. reflexivity. Qed.

Lemma move_mask_card (lo hi q a b w position : Z) :
  0 <= position < 15 ->
  card (move_mask lo hi q a b w) position = need position lo hi q a b w.
Proof.
  intros Hposition.
  assert (Hcases : position = 0 \/ position = 1 \/ position = 2 \/
      position = 3 \/ position = 4 \/ position = 5 \/ position = 6 \/
      position = 7 \/ position = 8 \/ position = 9 \/ position = 10 \/
      position = 11 \/ position = 12 \/ position = 13 \/ position = 14) by lia.
  unfold card, move_mask, mask_entry.
  repeat destruct Hcases as [Hcases | Hcases]; subst position; reflexivity.
Qed.

Lemma move_mask_shaped (lo hi q a b w : Z) :
  shaped (move_mask lo hi q a b w) lo hi q a b w.
Proof.
  unfold shaped.
  split.
  - apply move_mask_length.
  - intros position Hposition.
    rewrite move_mask_card by assumption.
    unfold need. reflexivity.
Qed.

Lemma shape_unique (m m' : list Z) (lo hi q a b w : Z)
    (Hm : shaped m lo hi q a b w) (Hm' : shaped m' lo hi q a b w) :
  m = m'.
Proof.
  destruct Hm as [Hlen Hcard].
  destruct Hm' as [Hlen' Hcard'].
  eapply nth_ext with (d := 0) (d' := 0).
  - lia.
  - intros position Hposition.
    rewrite Hlen in Hposition.
    assert (Hzposition : 0 <= Z.of_nat position) by lia.
    assert (Hzbound : Z.of_nat position < 15).
    { apply Nat2Z.inj_lt in Hposition. cbn in Hposition. exact Hposition. }
    specialize (Hcard (Z.of_nat position) (conj Hzposition Hzbound)).
    specialize (Hcard' (Z.of_nat position) (conj Hzposition Hzbound)).
    unfold card in *.
    rewrite Nat2Z.id in *.
    lia.
Qed.

Lemma legal_move_mask_eq (m : list Z) (lo hi q a b w : Z)
    (Hlegal : legal m) (Hshape : shaped m lo hi q a b w) :
  m = move_mask lo hi q a b w.
Proof.
  exact (shape_unique m (move_mask lo hi q a b w) lo hi q a b w Hshape
    (move_mask_shaped lo hi q a b w)).
Qed.

Fixpoint update_card (cards : list Z) (position : nat) (value : Z) : list Z :=
  match cards with
  | [] => []
  | head :: tail =>
      match position with
      | O => value :: tail
      | S position' => head :: update_card tail position' value
      end
  end.

Definition decrement_card (cards : list Z) (position : Z) (amount : Z) : list Z :=
  update_card cards (Z.to_nat position) (card cards position - amount).

Lemma update_card_length (cards : list Z) (position : nat) (value : Z) :
  length (update_card cards position value) = length cards.
Proof.
  revert position value.
  induction cards as [|head tail IH]; intros position value.
  - destruct position; reflexivity.
  - destruct position as [|position]; simpl.
    + reflexivity.
    + simpl. rewrite IH. reflexivity.
Qed.

Lemma update_card_same (cards : list Z) (position : nat) (value : Z)
    (Hposition : (position < length cards)%nat) :
  nth position (update_card cards position value) 0 = value.
Proof.
  revert position value Hposition.
  induction cards as [|head tail IH]; intros position value Hposition.
  - simpl in Hposition. lia.
  - destruct position as [|position]; simpl in *.
    + reflexivity.
    + apply IH. lia.
Qed.

Lemma update_card_other (cards : list Z) (position other : nat) (value : Z)
    (Hneq : position <> other) :
  nth other (update_card cards position value) 0 = nth other cards 0.
Proof.
  revert position other value Hneq.
  induction cards as [|head tail IH]; intros position other value Hneq.
  - destruct position; destruct other; reflexivity.
  - destruct position as [|position]; destruct other as [|other].
    + contradiction.
    + reflexivity.
    + reflexivity.
    + simpl. apply IH. lia.
Qed.

Lemma update_card_sum (cards : list Z) (position : nat) (value : Z)
    (Hposition : (position < length cards)%nat) :
  fold_right Z.add 0 (update_card cards position value) =
  fold_right Z.add 0 cards - nth position cards 0 + value.
Proof.
  revert position value Hposition.
  induction cards as [|head tail IH]; intros position value Hposition.
  - simpl in Hposition. lia.
  - destruct position as [|position]; simpl in *.
    + lia.
    + rewrite IH by lia. lia.
Qed.

Lemma decrement_card_length (cards : list Z) (position amount : Z) :
  length (decrement_card cards position amount) = length cards.
Proof.
  unfold decrement_card. apply update_card_length.
Qed.

Lemma decrement_card_card (cards : list Z) (position index amount : Z)
    (Hcards : hand cards) (Hposition : 0 <= position < 15)
    (Hindex : 0 <= index < 15) :
  card (decrement_card cards position amount) index =
  card cards index - if position =? index then amount else 0.
Proof.
  destruct Hcards as [Hlength Hrest].
  unfold decrement_card.
  unfold card.
  destruct (Z.eq_dec position index) as [Heq | Hneq].
  - subst position.
    rewrite update_card_same
      by (rewrite Hlength; change (Z.to_nat index < Z.to_nat 15)%nat;
          apply Z2Nat.inj_lt; lia).
    rewrite Z.eqb_refl. lia.
  - rewrite update_card_other.
    + assert ((position =? index) = false) by (apply Z.eqb_neq; exact Hneq).
      rewrite H. lia.
    + intro Hnat. apply Hneq.
      rewrite <- (Z2Nat.id position) by lia.
      rewrite <- (Z2Nat.id index) by lia.
      rewrite Hnat. reflexivity.
Qed.

Lemma decrement_card_card_same (cards : list Z) (position amount : Z)
    (Hcards : hand cards) (Hposition : 0 <= position < 15) :
  card (decrement_card cards position amount) position =
  card cards position - amount.
Proof.
  rewrite decrement_card_card by assumption.
  rewrite Z.eqb_refl. lia.
Qed.

Lemma decrement_card_card_other (cards : list Z) (position index amount : Z)
    (Hcards : hand cards) (Hposition : 0 <= position < 15)
    (Hindex : 0 <= index < 15) (Hneq : position <> index) :
  card (decrement_card cards position amount) index = card cards index.
Proof.
  rewrite decrement_card_card by assumption.
  assert ((position =? index) = false) by (apply Z.eqb_neq; exact Hneq).
  rewrite H. lia.
Qed.

Lemma decrement_card_sum (cards : list Z) (position amount : Z)
    (Hcards : hand cards) (Hposition : 0 <= position < 15) :
  fold_right Z.add 0 (decrement_card cards position amount) =
  fold_right Z.add 0 cards - amount.
Proof.
  destruct Hcards as [Hlength Hrest].
  unfold decrement_card, card.
  rewrite update_card_sum
    by (rewrite Hlength; change (Z.to_nat position < Z.to_nat 15)%nat;
        apply Z2Nat.inj_lt; lia).
  lia.
Qed.

Lemma decrement_card_hand (cards : list Z) (position amount : Z)
    (Hcards : hand cards) (Hposition : 0 <= position < 15)
    (Hamount : 0 <= amount) (Hfit : amount <= card cards position) :
  hand (decrement_card cards position amount).
Proof.
  pose proof Hcards as Hcards0.
  destruct Hcards as [Hlength [Hlow [Hhigh Hsum]]].
  unfold hand.
  split.
  - rewrite decrement_card_length. exact Hlength.
  - split.
    + intros index Hindex.
      pose proof (Hlow index Hindex) as Hbound.
      destruct Hbound as [Hbound0 Hbound4].
      assert (Hindex15 : 0 <= index < 15) by lia.
      pose proof (decrement_card_card cards position index amount Hcards0 Hposition Hindex15)
        as Hupdate.
      split.
      * rewrite Hupdate.
        destruct (Z.eq_dec position index) as [Heq | Hneq].
        -- subst index. rewrite Z.eqb_refl. lia.
        -- assert ((position =? index) = false) by (apply Z.eqb_neq; exact Hneq).
           rewrite H. lia.
      * rewrite Hupdate.
        destruct (Z.eq_dec position index) as [Heq | Hneq].
        -- subst index. rewrite Z.eqb_refl. lia.
        -- assert ((position =? index) = false) by (apply Z.eqb_neq; exact Hneq).
           rewrite H. lia.
    + split.
      * intros index Hindex.
        pose proof (Hhigh index Hindex) as Hbound.
        destruct Hbound as [Hbound0 Hbound1].
        assert (Hindex15 : 0 <= index < 15) by lia.
        pose proof (decrement_card_card cards position index amount Hcards0 Hposition Hindex15)
          as Hupdate.
        split.
        -- rewrite Hupdate.
           destruct (Z.eq_dec position index) as [Heq | Hneq].
           ++ subst index. rewrite Z.eqb_refl. lia.
           ++ assert ((position =? index) = false) by (apply Z.eqb_neq; exact Hneq).
              rewrite H. lia.
        -- rewrite Hupdate.
           destruct (Z.eq_dec position index) as [Heq | Hneq].
           ++ subst index. rewrite Z.eqb_refl. lia.
           ++ assert ((position =? index) = false) by (apply Z.eqb_neq; exact Hneq).
              rewrite H. lia.
      * rewrite decrement_card_sum with (cards := cards) (position := position) (amount := amount)
          by (first [exact Hcards0 | exact Hposition]).
        lia.
Qed.

Lemma single_move_legal (cards : list Z) (position multiplicity : Z)
    (Hcards : hand cards) (Hposition : 0 <= position < 15)
    (Hmultiplicity : 0 < multiplicity) (Hfit : multiplicity <= card cards position)
    (Hjoker : 13 <= position -> multiplicity = 1) :
  legal (move_mask position position multiplicity (-1) (-1) 0).
Proof.
  destruct Hposition as [Hposition0 Hposition15].
  assert (Hupper : multiplicity <= 4).
  { destruct (Z_lt_ge_dec position 13) as [Hlow | Hhigh].
    - pose proof (hand_card_bound_low cards position Hcards (conj Hposition0 Hlow)) as Hbound.
      lia.
    - assert (HjokerValue : multiplicity = 1) by (apply Hjoker; lia).
      lia. }
  unfold legal.
  left.
  exists position, multiplicity.
  repeat split.
  - exact Hposition0.
  - exact Hposition15.
  - lia.
  - exact Hupper.
  - exact Hjoker.
  - apply move_mask_shaped.
Qed.

Lemma removes_single (cards : list Z) (position multiplicity : Z)
    (Hcards : hand cards) (Hposition : 0 <= position < 15)
    (Hmultiplicity : 0 < multiplicity) (Hfit : multiplicity <= card cards position) :
  removes cards (move_mask position position multiplicity (-1) (-1) 0)
    (decrement_card cards position multiplicity).
Proof.
  destruct Hposition as [Hposition0 Hposition15].
  unfold removes.
  split.
  - destruct Hcards as [Hlength Hrest].
    rewrite decrement_card_length. exact Hlength.
  - split.
    + apply move_mask_length.
    + intros index Hindex.
      rewrite move_mask_card by exact Hindex.
      assert (Hnonnegative : 0 <= card cards index)
        by (apply hand_card_nonneg with (cards := cards); [exact Hcards | exact (proj1 Hindex)]).
      pose proof (decrement_card_card cards position index multiplicity Hcards
        (conj Hposition0 Hposition15) Hindex) as Hupdate.
      rewrite Hupdate.
      unfold need.
      destruct (Z.eq_dec position index) as [Heq | Hneq].
      * subst index.
        rewrite Z.eqb_refl.
        rewrite Z.leb_refl.
        assert (HminusOne : (position =? -1) = false)
          by (apply Z.eqb_neq; lia).
        rewrite HminusOne.
        cbn.
        split; lia.
      * assert (HneqBool : (position =? index) = false)
          by (apply Z.eqb_neq; exact Hneq).
        assert (HminusOne : (index =? -1) = false)
          by (apply Z.eqb_neq; lia).
        destruct (Z_lt_ge_dec position index) as [Hlt | Hge].
        -- assert (HleBool : (position <=? index) = true)
             by (apply Z.leb_le; lia).
           assert (HgeBool : (index <=? position) = false)
             by (apply Z.leb_gt; lia).
           rewrite HneqBool, HminusOne, HleBool, HgeBool.
           cbn.
           split; lia.
        -- assert (HleBool : (position <=? index) = false)
             by (apply Z.leb_gt; lia).
           rewrite HneqBool, HminusOne, HleBool.
           cbn.
           split; lia.
Qed.

Lemma prefix_count_nonzero_witness (cards : list Z) (position : Z)
    (Hposition : 0 <= position) :
  prefix_count cards position <> 0 ->
  exists index, 0 <= index < position /\ card cards index <> 0.
Proof.
  rewrite <- (Z2Nat.id position) by lia.
  generalize (Z.to_nat position) as bound.
  clear position Hposition.
  induction bound as [|bound IH].
  - intros Hnonzero.
    exfalso. apply Hnonzero. apply prefix_count_zero.
  - intros Hnonzero.
    replace (Z.of_nat (S bound)) with (Z.of_nat bound + 1) in Hnonzero
      by (rewrite Nat2Z.inj_succ; lia).
    rewrite prefix_count_succ in Hnonzero by lia.
    destruct (Z.eq_dec (card cards (Z.of_nat bound)) 0) as [Hz | Hnz].
    + assert (HprefixNonzero : prefix_count cards (Z.of_nat bound) <> 0) by lia.
      destruct (IH HprefixNonzero) as [index [Hrange Hcard]].
      exists index. split; [lia | exact Hcard].
    + exists (Z.of_nat bound). split; [lia | exact Hnz].
Qed.

Lemma finishes_by_singles_nat (count : nat) :
  forall cards : list Z, hand cards ->
    Z.to_nat (prefix_count cards 15) = count -> finishes cards count.
Proof.
  induction count as [|count IH].
  - intros cards Hcards Hcount.
    assert (Hnonnegative : 0 <= prefix_count cards 15).
    { apply prefix_count_nonneg with (cards := cards); [exact Hcards | lia]. }
    assert (HsumZero : prefix_count cards 15 = 0).
    { assert (Hznat : Z.of_nat (Z.to_nat (prefix_count cards 15)) = 0)
        by (rewrite Hcount; reflexivity).
      rewrite Z2Nat.id in Hznat by exact Hnonnegative.
      exact Hznat. }
    destruct (minimum_zero_hand cards Hcards HsumZero) as [k [Hk [Hfin Hlower]]].
    assert (HkZero : k = 0%nat).
    { apply Nat2Z.inj. cbn. lia. }
    subst k. exact Hfin.
  - intros cards Hcards Hcount.
    assert (Hnonnegative : 0 <= prefix_count cards 15).
    { apply prefix_count_nonneg with (cards := cards); [exact Hcards | lia]. }
    assert (HtotalNonzero : prefix_count cards 15 <> 0).
    { intro Hzero. rewrite Hzero in Hcount. cbn in Hcount. lia. }
    assert (H15nonnegative : 0 <= 15) by lia.
    destruct (prefix_count_nonzero_witness cards 15 H15nonnegative HtotalNonzero)
      as [index [Hindex HcardNonzero]].
    assert (HcardNonnegative : 0 <= card cards index).
    { apply hand_card_nonneg with (cards := cards); [exact Hcards | exact (proj1 Hindex)]. }
    assert (HcardPositive : 0 < card cards index) by lia.
    assert (HrestHand : hand (decrement_card cards index 1)).
    { apply decrement_card_hand with (cards := cards) (position := index) (amount := 1);
        [exact Hcards | exact Hindex | lia | lia]. }
    assert (Hjoker : 13 <= index -> 1 = 1). { intro; reflexivity. }
    assert (HtotalEqNat : prefix_count cards 15 = Z.of_nat (S count)).
    { rewrite <- (Z2Nat.id (prefix_count cards 15) Hnonnegative).
      rewrite Hcount. reflexivity. }
    assert (HtotalMinus : prefix_count cards 15 - 1 = Z.of_nat count).
    { rewrite HtotalEqNat. rewrite Nat2Z.inj_succ. lia. }
    assert (HrestTotal : prefix_count (decrement_card cards index 1) 15 =
        prefix_count cards 15 - 1).
    { rewrite prefix_count_full by exact HrestHand.
      rewrite prefix_count_full by exact Hcards.
      rewrite decrement_card_sum with (cards := cards) (position := index) (amount := 1)
        by (first [exact Hcards | exact Hindex]).
      reflexivity. }
    assert (HrestCount : Z.to_nat (prefix_count (decrement_card cards index 1) 15) = count).
    { rewrite HrestTotal, HtotalMinus. apply Nat2Z.id. }
    assert (HfinRest : finishes (decrement_card cards index 1) count).
    { apply IH with (cards := decrement_card cards index 1);
        [exact HrestHand | exact HrestCount]. }
    assert (HonePositive : 0 < 1) by lia.
    assert (HoneFits : 1 <= card cards index) by lia.
    assert (Hlegal : legal (move_mask index index 1 (-1) (-1) 0)).
    { exact (single_move_legal cards index 1 Hcards Hindex HonePositive HoneFits Hjoker). }
    assert (Hremove : removes cards (move_mask index index 1 (-1) (-1) 0)
        (decrement_card cards index 1)).
    { exact (removes_single cards index 1 Hcards Hindex HonePositive HoneFits). }
    exact (played cards (move_mask index index 1 (-1) (-1) 0)
      (decrement_card cards index 1) count Hlegal Hremove HfinRest).
Qed.

Lemma finishes_by_singles (cards : list Z) (Hcards : hand cards) :
  finishes cards (Z.to_nat (prefix_count cards 15)).
Proof.
  exact (finishes_by_singles_nat (Z.to_nat (prefix_count cards 15)) cards Hcards eq_refl).
Qed.

Lemma answer_reachable_by_singles (cards : list Z) (Hcards : hand cards) :
  answer_reachable cards (prefix_count cards 15).
Proof.
  unfold answer_reachable.
  exists (Z.to_nat (prefix_count cards 15)).
  split.
  - rewrite Z2Nat.id by (apply prefix_count_nonneg with (cards := cards); [exact Hcards | lia]).
    reflexivity.
  - exact (finishes_by_singles cards Hcards).
Qed.

Lemma candidate_result_unique (h : list Z) (lo hi q a b w r1 r2 : Z) :
  candidate h lo hi q a b w r1 -> candidate h lo hi q a b w r2 -> r1 = r2.
Proof.
  intros Hc1 Hc2.
  unfold candidate in Hc1, Hc2.
  destruct Hc1 as [Hvalid1 | Hinvalid1];
  destruct Hc2 as [Hvalid2 | Hinvalid2].
  - destruct Hvalid1 as [rest1 [Hlen1 [Hremove1 [r1' [Hmin11 Hres1]]]]].
    destruct Hvalid2 as [rest2 [Hlen2 [Hremove2 [r2' [Hmin12 Hres2]]]]].
    assert (HrestEq : rest1 = rest2).
    { eapply nth_ext with (d := 0) (d' := 0).
      - lia.
      - intros position Hposition.
        rewrite Hlen1 in Hposition.
        assert (Hzposition : 0 <= Z.of_nat position) by lia.
        assert (Hzbound : Z.of_nat position < 15).
        { apply Nat2Z.inj_lt in Hposition. cbn in Hposition. exact Hposition. }
        specialize (Hremove1 (Z.of_nat position) (conj Hzposition Hzbound)).
        specialize (Hremove2 (Z.of_nat position) (conj Hzposition Hzbound)).
        destruct Hremove1 as [Hmask1 Hcard1].
        destruct Hremove2 as [Hmask2 Hcard2].
        unfold card in Hcard1, Hcard2.
        rewrite Nat2Z.id in Hcard1, Hcard2.
        lia. }
    subst rest2.
    destruct (Hmin11) as [k1 [Hk1 [Hfin1 Hlower1]]].
    destruct (Hmin12) as [k2 [Hk2 [Hfin2 Hlower2]]].
    assert (Hkle : (k1 <= k2)%nat). { apply Hlower1; exact Hfin2. }
    assert (Hkge : (k2 <= k1)%nat). { apply Hlower2; exact Hfin1. }
    assert (HkEq : k1 = k2) by lia.
    subst k2.
    lia.
  - destruct Hvalid1 as [rest1 [Hlen1 [Hremove1 [r1' [Hmin11 Hres1]]]]].
    destruct Hinvalid2 as [[i [Hi Hlt]] Hres2].
    specialize (Hremove1 i Hi) as Hremovei.
    destruct Hremovei as [Hmask HiRest].
    lia.
  - destruct Hinvalid1 as [[i [Hi Hlt]] Hres1].
    destruct Hvalid2 as [rest2 [Hlen2 [Hremove2 [r2' [Hmin12 Hres2]]]]].
    specialize (Hremove2 i Hi) as Hremovei.
    destruct Hremovei as [Hmask HiRest].
    lia.
  - lia.
Qed.

Definition try_params (lo hi q a b w : Z) : Prop :=
  0 <= lo /\ lo <= hi /\ hi < 15 /\ 1 <= q /\ q <= 4 /\
  -1 <= a /\ a < 15 /\ -1 <= b /\ b < 15 /\ 0 <= w /\ w <= 2.

Definition feasible_candidate (h : list Z) (lo hi q a b w : Z) : Prop :=
  forall i, 0 <= i < 15 -> 0 <= need i lo hi q a b w <= card h i.

Definition nonempty_candidate (lo hi q a b w : Z) : Prop :=
  exists i, 0 <= i < 15 /\ need i lo hi q a b w > 0.

Definition valid_candidate_result (h : list Z) (lo hi q a b w r : Z) : Prop :=
  candidate h lo hi q a b w r /\ r <> 24.

Definition pivot_touch (pivot lo hi q a b w : Z) : Prop :=
  (lo <= pivot /\ pivot <= hi) \/ pivot = a \/ pivot = b.

Definition singleton_group (pivot lo hi q a b w : Z) : Prop :=
  lo = pivot /\ hi = pivot /\ a = -1 /\ b = -1 /\ w = 0 /\
  1 <= q <= 4 /\ (13 <= pivot -> q = 1).

Definition rocket (pivot lo hi q a b w : Z) : Prop :=
  pivot = 13 /\ lo = 13 /\ hi = 14 /\ q = 1 /\ a = -1 /\ b = -1 /\ w = 0.

Definition straight (q lo hi : Z) : Prop :=
  1 <= q /\ q <= 3 /\ 0 <= lo /\ lo <= hi /\ hi < 12 /\
  ((q = 1 /\ 5 <= hi - lo + 1) \/
   (q = 2 /\ 3 <= hi - lo + 1) \/
   (q = 3 /\ 2 <= hi - lo + 1)).

Definition straight_candidate (lo hi q a b w : Z) : Prop :=
  a = -1 /\ b = -1 /\ w = 0 /\ straight q lo hi.

Definition triple_wing (lo hi q a b w : Z) : Prop :=
  hi = lo /\ q = 3 /\ b = -1 /\ 0 <= lo /\ lo < 13 /\
  0 <= a /\ a < 15 /\ a <> lo /\ 1 <= w /\ w <= 2 /\ (w = 2 -> a < 13).

Definition four_two_wings (lo hi q a b w : Z) : Prop :=
  hi = lo /\ q = 4 /\ 0 <= lo /\ lo < 13 /\
  0 <= a /\ a <= b /\ b < 15 /\ a <> lo /\ b <> lo /\
  1 <= w /\ w <= 2 /\ (w = 2 -> b < 13).

Inductive solve_phase : Type :=
| phase_singletons (pivot q : Z)
| phase_rocket (pivot : Z)
| phase_straights (pivot q lo hi : Z)
| phase_triples (pivot lo a w : Z)
| phase_fours (pivot lo a b w : Z)
| phase_done (pivot : Z).

Definition scanned_candidate (phase : solve_phase)
    (lo hi q a b w : Z) : Prop :=
  match phase with
  | phase_singletons pivot current =>
      singleton_group pivot lo hi q a b w /\ q < current
  | phase_rocket pivot =>
      singleton_group pivot lo hi q a b w \/ rocket pivot lo hi q a b w
  | phase_straights pivot current currentLo currentHi =>
      singleton_group pivot lo hi q a b w \/
      rocket pivot lo hi q a b w \/
      (straight_candidate lo hi q a b w /\
       (q < current \/ (q = current /\ (lo < currentLo \/ (lo = currentLo /\ hi < currentHi)))))
  | phase_triples pivot currentLo currentA currentW =>
      singleton_group pivot lo hi q a b w \/
      rocket pivot lo hi q a b w \/
      straight_candidate lo hi q a b w \/
      (triple_wing lo hi q a b w /\
       (lo < currentLo \/
        (lo = currentLo /\ (a < currentA \/ (a = currentA /\ w < currentW))))) \/
      (four_two_wings lo hi q a b w /\ lo < currentLo)
  | phase_fours pivot currentLo currentA currentB currentW =>
      singleton_group pivot lo hi q a b w \/
      rocket pivot lo hi q a b w \/
      straight_candidate lo hi q a b w \/
      (triple_wing lo hi q a b w /\ lo <= currentLo) \/
      (four_two_wings lo hi q a b w /\
       (lo < currentLo \/
        (lo = currentLo /\ (a < currentA \/
         (a = currentA /\ (b < currentB \/ (b = currentB /\ w < currentW)))))))
  | phase_done pivot =>
      singleton_group pivot lo hi q a b w \/
      rocket pivot lo hi q a b w \/
      straight_candidate lo hi q a b w \/
      triple_wing lo hi q a b w \/
      four_two_wings lo hi q a b w
  end.

Definition best_ok (h : list Z) (pivot best : Z) (phase : solve_phase) : Prop :=
  prefix_count h 15 <> 0 /\
  0 <= pivot /\ pivot <= 14 /\ prefix_count h pivot = 0 /\ 0 < card h pivot /\
  1 <= best /\ best <= 23 /\ best <= prefix_count h 15 /\
  (best < prefix_count h 15 ->
    exists lo hi q a b w,
      candidate h lo hi q a b w best /\
      pivot_touch pivot lo hi q a b w /\
      scanned_candidate phase lo hi q a b w) /\
  (forall lo hi q a b w r,
    candidate h lo hi q a b w r -> pivot_touch pivot lo hi q a b w ->
    scanned_candidate phase lo hi q a b w -> r <> 24 -> best <= r).

Definition all_candidates_scanned (phase : solve_phase) : Prop :=
  match phase with
  | phase_done _ => True
  | _ => False
  end.


Fixpoint apply_need_from (h : list Z) (pos : nat) (lo hi q a b w sign : Z) : list Z :=
  match h with
  | [] => []
  | x :: xs => (x + sign * need (Z.of_nat pos) lo hi q a b w) ::
      apply_need_from xs (S pos) lo hi q a b w sign
  end.

Definition apply_need (h : list Z) (lo hi q a b w sign : Z) : list Z :=
  apply_need_from h 0 lo hi q a b w sign.

Definition subtract_need (h : list Z) (lo hi q a b w : Z) : list Z :=
  apply_need h lo hi q a b w (-1).

Definition restore_need (h : list Z) (lo hi q a b w : Z) : list Z :=
  apply_need h lo hi q a b w 1.

Definition prefix_applied (old cur : list Z) (pos : Z) (lo hi q a b w sign : Z) : Prop :=
  length old = 15%nat /\ length cur = 15%nat /\
  (forall i, 0 <= i < pos -> card cur i = card old i + sign * need i lo hi q a b w) /\
  (forall i, pos <= i < 15 -> card cur i = card old i).

Definition try_check_state (old cur : list Z) (pos ok hit : Z)
    (lo hi q a b w : Z) : Prop :=
  old = cur /\ prefix_applied old cur pos lo hi q a b w 0 /\
  (ok = 0 -> exists i, 0 <= i < pos /\ card old i < need i lo hi q a b w) /\
  (ok <> 0 -> forall i, 0 <= i < pos -> need i lo hi q a b w <= card old i) /\
  (hit = 0 -> forall i, 0 <= i < pos -> need i lo hi q a b w = 0) /\
  (hit <> 0 -> exists i, 0 <= i < pos /\ need i lo hi q a b w > 0).

Definition try_subtract_state (old cur : list Z) (pos : Z)
    (lo hi q a b w : Z) : Prop :=
  prefix_applied old cur pos lo hi q a b w (-1).

Definition try_restore_state (old cur residual : list Z) (pos : Z)
    (lo hi q a b w : Z) : Prop :=
  residual = subtract_need old lo hi q a b w /\
  prefix_applied residual cur pos lo hi q a b w 1 /\
  (forall i, 0 <= i < 15 -> card cur i = if i <? pos then card old i else card residual i).

Lemma prefix_applied_zero (old : list Z) (lo hi q a b w sign : Z)
    (Hlen : length old = 15%nat) :
  prefix_applied old old 0 lo hi q a b w sign.
Proof.
  unfold prefix_applied.
  split.
  - exact Hlen.
  - split.
    + exact Hlen.
    + split.
      * intros; lia.
      * intros; reflexivity.
Qed.

Lemma apply_need_from_length (h : list Z) (pos : nat) (lo hi q a b w sign : Z) :
  length (apply_need_from h pos lo hi q a b w sign) = length h.
Proof.
  revert pos. induction h as [|x xs IH]; intros pos; simpl; auto.
Qed.

Lemma apply_need_length (h : list Z) (lo hi q a b w sign : Z) :
  length (apply_need h lo hi q a b w sign) = length h.
Proof.
  unfold apply_need. apply apply_need_from_length.
Qed.

Lemma subtract_need_length (h : list Z) (lo hi q a b w : Z) :
  length (subtract_need h lo hi q a b w) = length h.
Proof.
  unfold subtract_need. apply apply_need_length.
Qed.

Lemma restore_need_length (h : list Z) (lo hi q a b w : Z) :
  length (restore_need h lo hi q a b w) = length h.
Proof.
  unfold restore_need. apply apply_need_length.
Qed.

Lemma prefix_count_full_length (h : list Z) (Hlen : length h = 15%nat) :
  prefix_count h 15 = fold_right Z.add 0 h.
Proof.
  unfold prefix_count.
  replace (Z.to_nat 15) with 15%nat by reflexivity.
  rewrite <- Hlen.
  rewrite firstn_all.
  reflexivity.
Qed.

Fixpoint need_sum_from (bound pos : nat) (lo hi q a b w : Z) : Z :=
  match bound with
  | O => 0
  | S bound' => need (Z.of_nat pos) lo hi q a b w +
      need_sum_from bound' (S pos) lo hi q a b w
  end.

Lemma need_nonneg (i lo hi q a b w : Z)
    (Hrange : try_params lo hi q a b w) :
  0 <= need i lo hi q a b w.
Proof.
  unfold need, try_params in *.
  destruct ((lo <=? i) && (i <=? hi)); destruct (i =? a); destruct (i =? b); lia.
Qed.

Lemma need_sum_from_nonneg (bound pos : nat) (lo hi q a b w : Z)
    (Hrange : try_params lo hi q a b w) :
  0 <= need_sum_from bound pos lo hi q a b w.
Proof.
  revert pos. induction bound as [|bound IH]; intros pos; simpl.
  - lia.
  - assert (Hn : 0 <= need (Z.of_nat pos) lo hi q a b w) by
      (apply need_nonneg; exact Hrange).
    specialize (IH (S pos)). lia.
Qed.

Lemma need_sum_from_nonneg_at (bound pos : nat) (lo hi q a b w : Z)
    (Hnonneg : forall j, (j < bound)%nat -> 0 <= need (Z.of_nat (pos + j)) lo hi q a b w) :
  0 <= need_sum_from bound pos lo hi q a b w.
Proof.
  revert pos Hnonneg. induction bound as [|bound IH]; intros pos Hnonneg; simpl.
  - lia.
  - assert (Hhead : 0 <= need (Z.of_nat pos) lo hi q a b w).
    { assert (Hraw := Hnonneg O (ltac:(lia))).
      replace (pos + 0)%nat with pos in Hraw by lia. exact Hraw. }
    assert (Htail : 0 <= need_sum_from bound (S pos) lo hi q a b w).
    { apply IH. intros j Hj.
      assert (Hraw := Hnonneg (S j) (ltac:(lia))).
      replace (pos + S j)%nat with (S pos + j)%nat in Hraw by lia. exact Hraw. }
    simpl. lia.
Qed.

Lemma need_sum_from_positive_at (bound pos i : nat) (lo hi q a b w : Z)
    (Hi : (i < bound)%nat)
    (Hpos : 0 < need (Z.of_nat (pos + i)) lo hi q a b w)
    (Hnonneg : forall j, (j < bound)%nat -> 0 <= need (Z.of_nat (pos + j)) lo hi q a b w) :
  0 < need_sum_from bound pos lo hi q a b w.
Proof.
  revert pos i Hi Hpos Hnonneg. induction bound as [|bound IH]; intros pos i Hi Hpos Hnonneg.
  - lia.
  - simpl. destruct i as [|i].
    + replace (pos + 0)%nat with pos in Hpos by lia.
      assert (Hhead : 0 <= need (Z.of_nat pos) lo hi q a b w).
      { assert (Hraw := Hnonneg O (ltac:(lia))).
        replace (pos + 0)%nat with pos in Hraw by lia. exact Hraw. }
      assert (Htail : 0 <= need_sum_from bound (S pos) lo hi q a b w).
      { apply need_sum_from_nonneg_at. intros j Hj.
        replace (S pos + j)%nat with (pos + S j)%nat by lia.
        apply Hnonneg. lia. }
      lia.
    + assert (Hhead : 0 <= need (Z.of_nat pos) lo hi q a b w).
      { assert (Hraw := Hnonneg O (ltac:(lia))).
        replace (pos + 0)%nat with pos in Hraw by lia. exact Hraw. }
      assert (Htail : 0 < need_sum_from bound (S pos) lo hi q a b w).
      { apply IH with (pos := S pos) (i := i).
        - lia.
        - replace (S pos + i)%nat with (pos + S i)%nat by lia. exact Hpos.
        - intros j Hj. replace (S pos + j)%nat with (pos + S j)%nat by lia.
          apply Hnonneg. lia. }
      lia.
Qed.

Lemma apply_need_from_card (h : list Z) (pos : nat) (lo hi q a b w sign : Z) (i : nat)
    (Hi : (i < length h)%nat) :
  nth i (apply_need_from h pos lo hi q a b w sign) 0 =
  nth i h 0 + sign * need (Z.of_nat (pos + i)) lo hi q a b w.
Proof.
  revert pos i Hi. induction h as [|x xs IH]; intros pos i Hi.
  - destruct i; simpl in Hi; lia.
  - destruct i as [|i]; simpl.
    + rewrite Nat.add_0_r. reflexivity.
    + rewrite IH by (simpl in Hi; lia).
      rewrite !Nat.add_succ_r. reflexivity.
Qed.

Lemma apply_need_card (h : list Z) (lo hi q a b w sign : Z) (i : Z)
    (Hlen : length h = 15%nat) (Hi : 0 <= i < 15) :
  card (apply_need h lo hi q a b w sign) i =
  card h i + sign * need i lo hi q a b w.
Proof.
  unfold card, apply_need.
  assert (Hinat : (Z.to_nat i < 15)%nat) by lia.
  rewrite (apply_need_from_card h 0 lo hi q a b w sign (Z.to_nat i)) by (rewrite Hlen; exact Hinat).
  replace (0 + Z.to_nat i)%nat with (Z.to_nat i) by lia.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma apply_need_subtract_card (h : list Z) (lo hi q a b w i : Z)
    (Hlen : length h = 15%nat) (Hi : 0 <= i < 15) :
  card (subtract_need h lo hi q a b w) i = card h i - need i lo hi q a b w.
Proof.
  unfold subtract_need. rewrite (apply_need_card h lo hi q a b w (-1) i Hlen Hi). lia.
Qed.

Lemma apply_need_restore_card (h : list Z) (lo hi q a b w i : Z)
    (Hlen : length h = 15%nat) (Hi : 0 <= i < 15) :
  card (restore_need h lo hi q a b w) i = card h i + need i lo hi q a b w.
Proof.
  unfold restore_need. rewrite (apply_need_card h lo hi q a b w 1 i Hlen Hi). lia.
Qed.

Lemma fold_apply_need_from_all (h : list Z) (pos : nat) (lo hi q a b w sign : Z) :
  fold_right Z.add 0 (apply_need_from h pos lo hi q a b w sign) =
  fold_right Z.add 0 h + sign * need_sum_from (length h) pos lo hi q a b w.
Proof.
  revert pos. induction h as [|x xs IH]; intros pos; simpl.
  - ring.
  - rewrite IH. simpl. ring.
Qed.

Lemma prefix_count_apply_need (h : list Z) (lo hi q a b w sign : Z)
    (Hlen : length h = 15%nat) :
  prefix_count (apply_need h lo hi q a b w sign) 15 =
  prefix_count h 15 + sign * need_sum_from 15 0 lo hi q a b w.
Proof.
  unfold prefix_count, apply_need.
  replace (Z.to_nat 15) with 15%nat by reflexivity.
  assert (Hlenapp : length (apply_need_from h 0 lo hi q a b w sign) = 15%nat) by
    (rewrite apply_need_from_length; exact Hlen).
  assert (Hfirstapp : firstn 15 (apply_need_from h 0 lo hi q a b w sign) =
      apply_need_from h 0 lo hi q a b w sign).
  { rewrite <- Hlenapp. apply firstn_all. }
  assert (Hfirstold : firstn 15 h = h).
  { rewrite <- Hlen. apply firstn_all. }
  rewrite Hfirstapp, Hfirstold.
  rewrite fold_apply_need_from_all.
  rewrite Hlen. reflexivity.
Qed.

Lemma prefix_count_subtract_need (h : list Z) (lo hi q a b w : Z)
    (Hlen : length h = 15%nat) :
  prefix_count (subtract_need h lo hi q a b w) 15 =
  prefix_count h 15 - need_sum_from 15 0 lo hi q a b w.
Proof.
  unfold subtract_need. rewrite (prefix_count_apply_need h lo hi q a b w (-1) Hlen). lia.
Qed.

Lemma need_sum_positive (lo hi q a b w : Z)
    (Hnonempty : nonempty_candidate lo hi q a b w)
    (Hrange : try_params lo hi q a b w) :
  0 < need_sum_from 15 0 lo hi q a b w.
Proof.
  destruct Hnonempty as [i [Hi Hpos]].
  apply need_sum_from_positive_at with (i := Z.to_nat i).
  - lia.
  - replace (0 + Z.to_nat i)%nat with (Z.to_nat i) by lia. rewrite Z2Nat.id by lia. lia.
  - intros j Hj. apply need_nonneg; try lia; exact Hrange.
Qed.

Lemma restore_subtract_need_card (h : list Z) (lo hi q a b w i : Z)
    (Hlen : length h = 15%nat) (Hi : 0 <= i < 15) :
  card (restore_need (subtract_need h lo hi q a b w) lo hi q a b w) i = card h i.
Proof.
  assert (Hlensub : length (subtract_need h lo hi q a b w) = 15%nat) by
    (rewrite subtract_need_length; exact Hlen).
  rewrite (apply_need_restore_card (subtract_need h lo hi q a b w) lo hi q a b w i Hlensub Hi).
  rewrite (apply_need_subtract_card h lo hi q a b w i Hlen Hi). lia.
Qed.

Lemma restore_subtract_need (h : list Z) (lo hi q a b w : Z) (Hlen : length h = 15%nat) :
  restore_need (subtract_need h lo hi q a b w) lo hi q a b w = h.
Proof.
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite restore_need_length, subtract_need_length. lia.
  - intros n Hn. rewrite restore_need_length, subtract_need_length in Hn. rewrite Hlen in Hn.
    assert (Hz : 0 <= Z.of_nat n < 15) by (split; try lia; apply Nat2Z.inj_lt in Hn; exact Hn).
    specialize (restore_subtract_need_card h lo hi q a b w (Z.of_nat n) Hlen Hz).
    unfold card. simpl. rewrite Nat2Z.id. intro Hc; exact Hc.
Qed.

Lemma subtract_need_hand (h : list Z) (lo hi q a b w : Z)
    (Hh : hand h)
    (Hrange : try_params lo hi q a b w)
    (Hfeas : feasible_candidate h lo hi q a b w) :
  hand (subtract_need h lo hi q a b w).
Proof.
  destruct Hh as [Hlen [Hlow [Hhigh Hsum]]].
  unfold hand.
  split.
  - rewrite subtract_need_length. exact Hlen.
  - split.
    + intros posL Hi. assert (Hi15 : 0 <= posL < 15) by lia.
      specialize (Hfeas posL Hi15). specialize (Hlow posL Hi).
      rewrite (apply_need_subtract_card h lo hi q a b w posL Hlen Hi15). lia.
    + split.
      * intros posH Hi. assert (Hi15 : 0 <= posH < 15) by lia.
        specialize (Hfeas posH Hi15). specialize (Hhigh posH Hi).
        rewrite (apply_need_subtract_card h lo hi q a b w posH Hlen Hi15). lia.
      * assert (Hneed_nonneg : 0 <= need_sum_from 15 0 lo hi q a b w) by
          (apply need_sum_from_nonneg; exact Hrange).
        assert (Hlensub : length (subtract_need h lo hi q a b w) = 15%nat) by
          (rewrite subtract_need_length; exact Hlen).
        assert (Hpcsub : prefix_count (subtract_need h lo hi q a b w) 15 =
            prefix_count h 15 - need_sum_from 15 0 lo hi q a b w) by
          (apply prefix_count_subtract_need; exact Hlen).
        assert (Hpcsubfold : prefix_count (subtract_need h lo hi q a b w) 15 =
            fold_right Z.add 0 (subtract_need h lo hi q a b w)) by
          (apply prefix_count_full_length; exact Hlensub).
        assert (Hpcold : prefix_count h 15 = fold_right Z.add 0 h) by
          (apply prefix_count_full_length; exact Hlen).
        lia.
Qed.

(* Each phase covers a strict lexicographic prefix of the feasible move
   templates. For attachments, the C loop finishes both categories at one
   body rank before advancing to the next rank. *)
Definition best_after_rank_groups (cards : list Z)
    (pivot best next_count : Z) : Prop :=
  best_ok cards pivot best (phase_singletons pivot next_count).

Definition best_after_run_prefix (cards : list Z)
    (pivot best count first_rank next_last_rank : Z) : Prop :=
  best_ok cards pivot best
    (phase_straights pivot count first_rank next_last_rank).

Definition best_after_triple_prefix (cards : list Z)
    (pivot best body_rank attachment_rank next_width : Z) : Prop :=
  best_ok cards pivot best
    (phase_triples pivot body_rank attachment_rank next_width).

Definition best_after_quad_prefix (cards : list Z)
    (pivot best body_rank first_attachment second_attachment next_width : Z) : Prop :=
  best_ok cards pivot best
    (phase_fours pivot body_rank first_attachment second_attachment next_width).

Definition minimum_run_length (card_count : Z) : Z :=
  if card_count =? 1 then 5 else if card_count =? 2 then 3 else 2.

Definition checked_move_prefix (cards : list Z)
    (rank lo hi count first second width : Z) : Prop :=
  forall index, 0 <= index < rank ->
    need index lo hi count first second width <= card cards index.
