From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SetsClass Require Import SetsClass RelsDomain.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(** The two positions at each level denote equal-sized disks. The list
    proceeds from largest to smallest. Moving a largest disk requires every
    smaller disk to be on the third peg. Moving a smaller disk leaves the
    largest pair unchanged. *)
Inductive HanoiMove : list (Z * Z) -> list (Z * Z) -> Prop :=
| hanoi_move_smaller : forall pair before after,
    HanoiMove before after ->
    HanoiMove (pair :: before) (pair :: after)
| hanoi_move_first : forall smaller from to spare other,
    0 <= from <= 2 -> 0 <= to <= 2 -> 0 <= spare <= 2 ->
    from <> to -> from <> spare -> to <> spare ->
    Forall (eq (spare, spare)) smaller ->
    HanoiMove ((from, other) :: smaller) ((to, other) :: smaller)
| hanoi_move_second : forall smaller from to spare other,
    0 <= from <= 2 -> 0 <= to <= 2 -> 0 <= spare <= 2 ->
    from <> to -> from <> spare -> to <> spare ->
    Forall (eq (spare, spare)) smaller ->
    HanoiMove ((other, from) :: smaller) ((other, to) :: smaller).

(** Decode a little-endian sequence of decimal digits. *)
Definition HanoiDecimalValue (digits : list Z) : Z :=
  fold_right (fun digit higher => digit + 10 * higher) 0 digits.

(** The decoded result is the shortest legal whole-stack transfer in moves. *)
Definition MinimumDoubleHanoiMoves (n : Z) (digits : list Z) : Prop :=
  min_value_of_subset Z.le
    (fun steps : nat =>
      nsteps HanoiMove steps
        (repeat (0, 0) (Z.to_nat n)) (repeat (2, 2) (Z.to_nat n)))
    Z.of_nat (HanoiDecimalValue digits).


Lemma hanoi_move_length__hanoi_optimality : forall x y,
  HanoiMove x y -> length x = length y.
Proof.
  intros x y H. induction H; simpl; congruence.
Qed.
Lemma hanoi_path_length__hanoi_optimality : forall k x y,
  nsteps HanoiMove k x y -> length x = length y.
Proof.
  induction k as [|k IH]; intros x y H.
  - change (x = y) in H. congruence.
  - change (exists z, HanoiMove x z /\ nsteps HanoiMove k z y) in H.
    destruct H as [z [Hx Hz]].
    rewrite (hanoi_move_length__hanoi_optimality _ _ Hx).
    now apply IH.
Qed.
Lemma hanoi_path_append__hanoi_optimality : forall p q x y z,
  nsteps HanoiMove p x y -> nsteps HanoiMove q y z ->
  nsteps HanoiMove (p + q)%nat x z.
Proof.
  induction p as [|p IH]; intros q x y z Hxy Hyz.
  - change (x = y) in Hxy. now subst.
  - change (exists w, HanoiMove x w /\ nsteps HanoiMove p w y) in Hxy.
    change (exists w, HanoiMove x w /\ nsteps HanoiMove (p + q)%nat w z).
    destruct Hxy as [w [Hstep Hpath]].
    exists w. split; [exact Hstep | now apply IH with y].
Qed.
Lemma hanoi_move_reverse__hanoi_optimality : forall x y,
  HanoiMove x y -> HanoiMove y x.
Proof.
  intros x y H. induction H.
  - now apply hanoi_move_smaller.
  - eapply hanoi_move_first; eauto.
  - eapply hanoi_move_second; eauto.
Qed.
Lemma hanoi_path_reverse__hanoi_optimality : forall k x y,
  nsteps HanoiMove k x y -> nsteps HanoiMove k y x.
Proof.
  induction k as [|k IH]; intros x y H.
  - change (x = y) in H. subst. reflexivity.
  - change (exists z, HanoiMove x z /\ nsteps HanoiMove k z y) in H.
    destruct H as [z [Hx Hy]].
    replace (S k) with (k + 1)%nat by lia.
    apply hanoi_path_append__hanoi_optimality with z.
    + now apply IH.
    + change (exists w, HanoiMove z w /\ w = x).
      exists x. split; [now apply hanoi_move_reverse__hanoi_optimality | reflexivity].
Qed.
Lemma hanoi_path_lift__hanoi_optimality : forall k x y pair,
  nsteps HanoiMove k x y -> nsteps HanoiMove k (pair :: x) (pair :: y).
Proof.
  induction k as [|k IH]; intros x y pair H.
  - change (x = y) in H. subst. reflexivity.
  - change (exists z, HanoiMove x z /\ nsteps HanoiMove k z y) in H.
    change (exists z, HanoiMove (pair :: x) z /\ nsteps HanoiMove k z (pair :: y)).
    destruct H as [z [Hx Hy]].
    exists (pair :: z). split.
    + now apply hanoi_move_smaller.
    + now apply IH.
Qed.
Lemma hanoi_parked_stack__hanoi_optimality : forall (tail : list (Z * Z)) s,
  Forall (eq (s,s)) tail -> tail = repeat (s,s) (length tail).
Proof.
  intros tail s H. induction H; simpl; congruence.
Qed.
Lemma hanoi_first_departure__hanoi_optimality : forall cost a tail target rest,
  target <> (a,a) ->
  nsteps HanoiMove cost ((a,a) :: tail) (target :: rest) ->
  exists before after spare moved,
    cost = (before + S after)%nat /\
    0 <= spare <= 2 /\ a <> spare /\
    (forall b, b <> a -> moved <> (b,b)) /\
    nsteps HanoiMove before tail (repeat (spare,spare) (length tail)) /\
    nsteps HanoiMove after (moved :: repeat (spare,spare) (length tail)) (target :: rest).
Proof.
  induction cost as [|cost IH]; intros a tail target rest Hneq H.
  - change (((a,a) :: tail) = target :: rest) in H. congruence.
  - change (exists middle, HanoiMove ((a,a) :: tail) middle /\
                           nsteps HanoiMove cost middle (target :: rest)) in H.
    destruct H as [middle [Hmove Hrest]].
    inversion Hmove as [pair old new Hsmall |
      small src dst spare other Hsrc Hdst Hsp Hsd Hss Hds Hpark |
      small src dst spare other Hsrc Hdst Hsp Hsd Hss Hds Hpark]; subst.
    + destruct (IH a new target rest Hneq Hrest)
        as (before & after & spare & moved & Hcost & Hsp & Hneqsp & Hhead & Htail & Hafter).
      assert (Hlen := hanoi_move_length__hanoi_optimality _ _ Hsmall).
      rewrite <- Hlen in Htail, Hafter.
      exists (S before), after, spare, moved.
      split; [lia |]. split; [exact Hsp |].
      split; [exact Hneqsp |]. split; [exact Hhead |]. split; [|exact Hafter].
      change (exists middle, HanoiMove tail middle /\
                   nsteps HanoiMove before middle (repeat (spare,spare) (length tail))).
      exists new. now split.
    + exists O, cost, spare, (dst,a).
      assert (Hrep := hanoi_parked_stack__hanoi_optimality _ _ Hpark).
      split; [reflexivity |]. split; [assumption |]. split; [assumption |].
      split; [intros b Hb Heq; congruence |].
      split; [exact Hrep | now rewrite <- Hrep].
    + exists O, cost, spare, (a,dst).
      assert (Hrep := hanoi_parked_stack__hanoi_optimality _ _ Hpark).
      split; [reflexivity |]. split; [assumption |]. split; [assumption |].
      split; [intros b Hb Heq; congruence |].
      split; [exact Hrep | now rewrite <- Hrep].
Qed.
Lemma hanoi_repeat_parked__hanoi_optimality : forall n (s : Z),
  Forall (eq (s,s)) (repeat (s,s) n).
Proof.
  induction n as [|n IH]; intros s; simpl.
  - constructor.
  - constructor; [reflexivity | apply IH].
Qed.

(* Park all smaller disks before moving the larger pair. For the lower
   bound, the first and last largest-disk moves delimit disjoint smaller
   transfers from the source and to the destination. *)
Lemma hanoi_exact_minimum__hanoi_optimality : forall n a b,
  0 <= a <= 2 -> 0 <= b <= 2 -> a <> b ->
  (exists cost, Z.of_nat cost = 2 ^ (Z.of_nat n + 1) - 2 /\
    nsteps HanoiMove cost (repeat (a,a) n) (repeat (b,b) n)) /\
  (forall cost, nsteps HanoiMove cost (repeat (a,a) n) (repeat (b,b) n) ->
    2 ^ (Z.of_nat n + 1) - 2 <= Z.of_nat cost).
Proof.
  induction n as [|n IH]; intros a b Ha Hb Hab.
  - split.
    + exists O. split; reflexivity.
    + intros cost _. change (0 <= Z.of_nat cost). lia.
  - assert (Hpower : 2 ^ (Z.of_nat (S n) + 1) - 2 =
         2 * (2 ^ (Z.of_nat n + 1) - 2) + 2).
    { rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat n) + 1) with (Z.succ (Z.of_nat n + 1)) by lia.
      rewrite Z.pow_succ_r by lia. lia. }
    rewrite Hpower. split.
    + pose (s := 3-a-b).
      assert (Hs : 0 <= s <= 2) by (unfold s; lia).
      assert (Has : a <> s) by (unfold s; lia).
      assert (Hsb : s <> b) by (unfold s; lia).
      destruct (IH a s Ha Hs Has) as [[p [Hp Hpathp]] _].
      destruct (IH s b Hs Hb Hsb) as [[q [Hq Hpathq]] _].
      exists (p + S (S q))%nat. split.
      { rewrite Nat2Z.inj_add, !Nat2Z.inj_succ. lia. }
      simpl repeat.
      apply hanoi_path_append__hanoi_optimality with ((a,a) :: repeat (s,s) n).
      * now apply hanoi_path_lift__hanoi_optimality.
      * change (exists w, HanoiMove ((a,a) :: repeat (s,s) n) w /\
                    nsteps HanoiMove (S q) w ((b,b) :: repeat (b,b) n)).
        exists ((b,a) :: repeat (s,s) n). split.
        { eapply hanoi_move_first with (spare := s); try lia.
          apply hanoi_repeat_parked__hanoi_optimality. }
        change (exists w, HanoiMove ((b,a) :: repeat (s,s) n) w /\
                      nsteps HanoiMove q w ((b,b) :: repeat (b,b) n)).
        exists ((b,b) :: repeat (s,s) n). split.
        { eapply hanoi_move_second with (spare := s); try lia.
          apply hanoi_repeat_parked__hanoi_optimality. }
        now apply hanoi_path_lift__hanoi_optimality.
    + intros cost Hpath. simpl repeat in Hpath.
      assert (Hbhead : (b,b) <> (a,a)) by congruence.
      destruct (hanoi_first_departure__hanoi_optimality _ _ _ _ _ Hbhead Hpath)
        as (p & rem & s & moved & Hcost & Hs & Has & Hhead & Hfront & Hrem).
      rewrite repeat_length in Hfront, Hrem.
      apply hanoi_path_reverse__hanoi_optimality in Hrem.
      destruct (hanoi_first_departure__hanoi_optimality _ _ _ _ _
          (Hhead b ltac:(congruence)) Hrem)
        as (q & residual & t & moved' & Hremcost & Ht & Hbt & _ & Hback & _).
      rewrite repeat_length in Hback.
      pose proof (proj2 (IH a s Ha Hs Has) _ Hfront) as Hlowerp.
      pose proof (proj2 (IH b t Hb Ht Hbt) _ Hback) as Hlowerq.
      rewrite Hcost, Hremcost.
      repeat first [rewrite Nat2Z.inj_add | rewrite Nat2Z.inj_succ].
      lia.
Qed.
Lemma hanoi_minimum_decimal__hanoi_optimality : forall n digits,
  0 <= n -> HanoiDecimalValue digits = 2 ^ (n + 1) - 2 ->
  MinimumDoubleHanoiMoves n digits.
Proof.
  intros n digits Hn Hvalue.
  destruct (hanoi_exact_minimum__hanoi_optimality (Z.to_nat n) 0 2
    ltac:(lia) ltac:(lia) ltac:(lia)) as [[cost [Hcost Hpath]] Hlower].
  rewrite Z2Nat.id in Hcost, Hlower by lia.
  unfold MinimumDoubleHanoiMoves, min_value_of_subset, min_object_of_subset.
  exists cost. split.
  - split; [exact Hpath |].
    intros other Hother. specialize (Hlower other Hother). lia.
  - lia.
Qed.
Lemma decimal_append__decimal_carry : forall (prefix suffix : list Z),
  HanoiDecimalValue (prefix ++ suffix) =
    HanoiDecimalValue prefix + 10 ^ Zlength prefix * HanoiDecimalValue suffix.
Proof.
  induction prefix as [|digit prefix IH]; intros suffix.
  - change (HanoiDecimalValue suffix = 0 + 1 * HanoiDecimalValue suffix). ring.
  - change (digit + 10 * HanoiDecimalValue (prefix ++ suffix) =
      digit + 10 * HanoiDecimalValue prefix +
      10 ^ Zlength (digit :: prefix) * HanoiDecimalValue suffix).
    rewrite IH, Zlength_cons.
    replace (1 + Zlength prefix) with (Z.succ (Zlength prefix)) by lia.
    replace (Zlength prefix + 1) with (Z.succ (Zlength prefix)) by lia.
    rewrite Z.pow_succ_r by (rewrite Zlength_correct; lia).
    ring.
Qed.
Lemma decimal_nonnegative__decimal_carry : forall digits,
  Forall (Z.le 0) digits -> 0 <= HanoiDecimalValue digits.
Proof.
  intros digits Hd. induction Hd as [|x xs Hx Hxs IH].
  - change (0 <= 0). lia.
  - change (0 <= x + 10 * HanoiDecimalValue xs). lia.
Qed.
Lemma hanoi_capacity__decimal_carry : forall exponent,
  exponent <= 201 -> 2 ^ exponent < 10 ^ 61.
Proof.
  intros exponent He.
  assert (2 ^ exponent <= 2 ^ 201) by (apply Z.pow_le_mono_r; lia).
  assert (2 ^ 201 < 10 ^ 61) by (vm_compute; reflexivity).
  lia.
Qed.
Lemma decimal_prefix__decimal_carry : forall digits,
  Forall (Z.le 0) digits ->
  HanoiDecimalValue digits < 10 ^ 61 ->
  HanoiDecimalValue (sublist 0 61 digits) = HanoiDecimalValue digits.
Proof.
  intros digits Hd Hbound.
  change (HanoiDecimalValue (firstn 61 digits) = HanoiDecimalValue digits).
  destruct (le_lt_dec (length digits) 61)%nat as [Hshort|Hlong].
  - rewrite firstn_all2 by lia. reflexivity.
  - pose proof (firstn_skipn 61 digits) as Hparts.
    pose proof (decimal_append__decimal_carry (firstn 61 digits) (skipn 61 digits)) as Hvalue.
    rewrite Hparts in Hvalue.
    assert (Zlength (firstn 61 digits) = 61).
    { rewrite Zlength_correct, length_firstn. lia. }
    rewrite H in Hvalue.
    rewrite <- Hparts in Hd.
    apply Forall_app in Hd as [Hpre Htail].
    pose proof (decimal_nonnegative__decimal_carry _ Hpre).
    pose proof (decimal_nonnegative__decimal_carry _ Htail).
    assert (0 < 10 ^ 61) by (apply Z.pow_pos_nonneg; lia).
    assert (HanoiDecimalValue (skipn 61 digits) = 0) by nia.
    nia.
Qed.
Lemma decimal_sublist_tail__decimal_carry : forall (digits : list Z) i,
  Zlength digits = 61 ->
  sublist i 61 digits = skipn (Z.to_nat i) digits.
Proof.
  intros digits i Hlength. unfold sublist.
  rewrite firstn_all2; [reflexivity | rewrite Zlength_correct in Hlength; lia].
Qed.
Lemma decimal_update__decimal_carry : forall digits i carry,
  Zlength digits = 61 ->
  0 <= i < 61 ->
  0 <= carry <= 2 ->
  Forall (Z.le 0) digits ->
  Forall (Z.gt 10) digits ->
  let total := 2 * Znth i digits 0 + carry in
  let new := replace_Znth i (Z.rem total 10) digits in
  0 <= Z.quot total 10 <= 2 /\
  Forall (Z.le 0) new /\ Forall (Z.gt 10) new /\
  HanoiDecimalValue new +
      10 ^ (i + 1) * (Z.quot total 10 + HanoiDecimalValue (sublist (i + 1) 61 new)) =
  HanoiDecimalValue digits +
      10 ^ i * (carry + HanoiDecimalValue (sublist i 61 digits)).
Proof.
  intros digits i carry Hlen Hi Hcarry Hnonneg Hsmall total new.
  assert (Hindex : (Z.to_nat i < length digits)%nat)
    by (rewrite Zlength_correct in Hlen; lia).
  assert (Hin : In (Znth i digits 0) digits) by (unfold Znth; apply nth_In; exact Hindex).
  pose proof (proj1 (Forall_forall _ _) Hnonneg _ Hin) as Hdigitnonneg.
  pose proof (proj1 (Forall_forall _ _) Hsmall _ Hin) as Hdigitsmall.
  assert (0 <= total <= 20) by (unfold total; lia).
  pose proof (Z.rem_bound_pos total 10 ltac:(lia) ltac:(lia)) as Hrem.
  pose proof (Z.quot_rem total 10 ltac:(lia)) as Hdivision.
  set (prefix := firstn (Z.to_nat i) digits).
  set (suffix := skipn (S (Z.to_nat i)) digits).
  assert (Hold : digits = prefix ++ Znth i digits 0 :: suffix).
  { unfold prefix, suffix, Znth. apply firstn_skipSn. exact Hindex. }
  assert (Hnew : new = prefix ++ Z.rem total 10 :: suffix).
  { unfold new, prefix, suffix. apply replace_Znth_decomp. lia. }
  assert (Hprefix : Zlength prefix = i).
  { unfold prefix. rewrite Zlength_correct, length_firstn. lia. }
  assert (Hnewlen : Zlength new = 61).
  { unfold new. rewrite Zlength_replace_Znth. exact Hlen. }
  assert (Holdsuffix : sublist i 61 digits = Znth i digits 0 :: suffix).
  { rewrite decimal_sublist_tail__decimal_carry by exact Hlen.
    rewrite Hold at 1. rewrite skipn_app.
    assert (Hprefixlen : length prefix = Z.to_nat i) by (rewrite Zlength_correct in Hprefix; lia).
    rewrite <- Hprefixlen. rewrite skipn_all, Nat.sub_diag. reflexivity. }
  assert (Hnewsuffix : sublist (i+1) 61 new = suffix).
  { rewrite decimal_sublist_tail__decimal_carry by exact Hnewlen.
    rewrite Hnew, skipn_app.
    assert (Hprefixlen : length prefix = Z.to_nat i)
      by (rewrite Zlength_correct in Hprefix; lia).
    replace (Z.to_nat (i + 1)) with (S (length prefix)) by lia.
    rewrite skipn_all2 by lia.
    replace (S (length prefix) - length prefix)%nat with 1%nat by lia.
    reflexivity. }
  split; [lia |].
  split.
  - rewrite Hnew. rewrite Hold in Hnonneg. apply Forall_app in Hnonneg as [Hp Hs].
    inversion Hs. apply Forall_app. split; auto. constructor; auto; lia.
  - split.
    + rewrite Hnew. rewrite Hold in Hsmall. apply Forall_app in Hsmall as [Hp Hs].
      inversion Hs. apply Forall_app. split; auto. constructor; auto; lia.
    + assert (Hnewvalue : HanoiDecimalValue new =
          HanoiDecimalValue prefix + 10 ^ i *
            (Z.rem total 10 + 10 * HanoiDecimalValue suffix)).
      { rewrite Hnew, decimal_append__decimal_carry, Hprefix. reflexivity. }
      assert (Holdvalue : HanoiDecimalValue digits =
          HanoiDecimalValue prefix + 10 ^ i *
            (Znth i digits 0 + 10 * HanoiDecimalValue suffix)).
      { rewrite Hold at 1. rewrite decimal_append__decimal_carry, Hprefix. reflexivity. }
      change (HanoiDecimalValue new +
          10 ^ (i + 1) * (Z.quot total 10 + HanoiDecimalValue (sublist (i + 1) 61 new)) =
        HanoiDecimalValue digits + 10 ^ i * (carry + HanoiDecimalValue (sublist i 61 digits))).
      rewrite Holdsuffix, Hnewsuffix, Holdvalue, Hnewvalue.
      change (HanoiDecimalValue (Znth i digits 0 :: suffix))
        with (Znth i digits 0 + 10 * HanoiDecimalValue suffix).
      change (10 ^ (i+1)) with (10 ^ Z.succ i).
      rewrite Z.pow_succ_r by lia.
      replace (Z.rem total 10) with
        (2 * Znth i digits 0 + carry - 10 * Z.quot total 10)
        by (assert (Htotal : total = 2 * Znth i digits 0 + carry) by reflexivity; lia).
      ring.
Qed.
