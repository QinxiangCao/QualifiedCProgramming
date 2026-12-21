From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange FiniteExtra.
Import ListNotations.
Local Open Scope Z_scope.

Definition Zpow := Z.pow.

(** A pass joins neighboring positions, including the two wraparound edges. *)
Definition CirclePass (n u v : Z) : Prop :=
  v = u+1 \/ u = v+1 \/ (u = 0 /\ v = n-1) \/ (v = 0 /\ u = n-1).

(** The list records receivers in chronological order; position 0 precedes it. *)
Definition BallWalk (n t destination : Z) (receivers : list Z) : Prop :=
  (Zlength receivers = t /\ Forall (fun x => 0 <= x < n) receivers) /\
  (Znth t (0 :: receivers) 0 = destination /\
   forall k, 0 <= k < t ->
     CirclePass n (Znth k (0 :: receivers) 0)
                  (Znth (k+1) (0 :: receivers) 0)).

#[export] Instance finite_ball_walk n t destination :
  Finite (BallWalk n t destination).
Proof.
  unfold BallWalk.
  apply Finite_subset.
  apply Finite_bounded_lists.
  apply finite_Z_range.
Defined.

Definition BallCount (n t destination : Z) : Z :=
  Sum.sum (BallWalk n t destination) (fun _ => 1).

From Stdlib Require Import Sorting.Permutation.
Lemma count_enum__walk_recurrence {A} (P : A -> Prop) {F : Finite P} :
  Sum.sum P (fun _ => 1) = Z.of_nat (length (@enum A P F)).
Proof.
  unfold Sum.sum.
  assert (H : forall l : list A,
    fold_right (fun _ acc => 1 + acc) 0 l = Z.of_nat (length l)).
  { induction l as [|a l IH]; [reflexivity|].
    change (1 + fold_right (fun _ acc => 1 + acc) 0 l = Z.of_nat (S (length l))).
    rewrite Nat2Z.inj_succ, IH. lia. }
  apply H.
Qed.
Lemma nodup_join__walk_recurrence {A} (l r : list A) :
  NoDup l -> NoDup r -> (forall x, In x l -> ~ In x r) -> NoDup (l++r).
Proof.
  intros Hl Hr Hd. induction Hl; simpl; auto.
  constructor.
  - rewrite in_app_iff. intro Hx. destruct Hx; [contradiction|].
    apply (Hd x); [left; reflexivity|assumption].
  - apply IHHl. intros y Hy. apply Hd. right; assumption.
Qed.
Lemma circle_predecessors__walk_recurrence n k :
  3 <= n -> 0 <= k < n ->
  let p := if Z.eq_dec k 0 then n-1 else k-1 in
  let q := if Z.eq_dec k (n-1) then 0 else k+1 in
  0 <= p < n /\ 0 <= q < n /\ p<>q /\
  forall x, 0 <= x < n -> (CirclePass n x k <-> x=p \/ x=q).
Proof.
  intros Hn Hk. destruct (Z.eq_dec k 0), (Z.eq_dec k (n-1));
    unfold CirclePass; repeat split; try lia; intros; intuition lia.
Qed.
Lemma count_list__walk_recurrence {A} (P : A -> Prop) {F : Finite P} (l : list A) :
  NoDup l -> (forall x, P x <-> In x l) ->
  Sum.sum P (fun _ => 1) = Z.of_nat (length l).
Proof.
  intros Hnd Hmem. rewrite count_enum__walk_recurrence.
  f_equal. apply Permutation_length, NoDup_Permutation.
  - apply enum_nodup.
  - exact Hnd.
  - intro x. rewrite <- enum_ok. apply Hmem.
Qed.
Lemma ball_walk_zero__walk_recurrence n k w :
  BallWalk n 0 k w <-> w = [] /\ k = 0.
Proof.
  unfold BallWalk. split.
  - intros [[Hl Hf] [He Hs]].
    assert (w = []) by (apply length_zero_iff_nil; rewrite Zlength_correct in Hl; lia).
    subst w. simpl in He. auto.
  - intros [-> ->]. split; [split; [reflexivity|constructor]|].
    split; [reflexivity|intros; lia].
Qed.
Lemma ball_count_zero__walk_recurrence n k :
  BallCount n 0 k = if Z.eq_dec k 0 then 1 else 0.
Proof.
  unfold BallCount. destruct (Z.eq_dec k 0) as [->|Hk].
  - transitivity (Z.of_nat (length ([[]] : list (list Z)))); [|reflexivity].
    apply count_list__walk_recurrence.
    + repeat constructor. intro H; inversion H.
    + intro w. rewrite ball_walk_zero__walk_recurrence. simpl. intuition congruence.
  - transitivity (Z.of_nat (length ([] : list (list Z)))); [|reflexivity].
    apply count_list__walk_recurrence; [constructor|].
    intro w. rewrite ball_walk_zero__walk_recurrence. simpl. intuition congruence.
Qed.
Lemma ball_append_index__walk_recurrence u x j :
  0 <= j < Zlength u + 1 ->
  Znth j (0 :: u ++ [x]) 0 = Znth j (0 :: u) 0.
Proof.
  intros Hj. change (Znth j ((0 :: u) ++ [x]) 0 = Znth j (0::u) 0).
  apply app_Znth1. rewrite Zlength_cons. lia.
Qed.
Lemma ball_append_last__walk_recurrence u x :
  Znth (Zlength u + 1) (0 :: u ++ [x]) 0 = x.
Proof.
  change (Znth (Zlength u + 1) ((0 :: u) ++ [x]) 0 = x).
  rewrite app_Znth2 by (rewrite Zlength_cons; lia).
  rewrite Zlength_cons. replace (Zlength u + 1 - Z.succ (Zlength u)) with 0 by lia.
  reflexivity.
Qed.
Lemma ball_walk_endpoint__walk_recurrence n t p u :
  3 <= n -> 0 <= t -> BallWalk n t p u -> 0 <= p < n.
Proof.
  intros Hn Ht [[Hl Hf] [He Hs]]. rewrite <- He.
  eapply Forall_Znth_Zlength.
  - constructor; [lia|exact Hf].
  - rewrite Zlength_cons, Hl. lia.
Qed.
Lemma ball_walk_append__walk_recurrence n t k u :
  3 <= n -> 0 <= t -> 0 <= k < n ->
  (BallWalk n (t+1) k (u ++ [k]) <->
   BallWalk n t (Znth t (0 :: u) 0) u /\ CirclePass n (Znth t (0 :: u) 0) k).
Proof.
  intros Hn Ht Hk. unfold BallWalk. split.
  - intros [[Hl Hf] [He Hs]]. rewrite Zlength_app_cons in Hl.
    apply Forall_app in Hf as [Hu Hlast].
    split.
    + split; [split; [lia|exact Hu]|]. split; [reflexivity|].
      intros j Hj. specialize (Hs j ltac:(lia)).
      rewrite !ball_append_index__walk_recurrence in Hs by lia. exact Hs.
    + specialize (Hs t ltac:(lia)).
      rewrite ball_append_index__walk_recurrence in Hs by lia.
      replace (t+1) with (Zlength u+1) in Hs by lia.
      rewrite ball_append_last__walk_recurrence in Hs. exact Hs.
  - intros [[[Hl Hf] [He Hs]] Hpass].
    split.
    + split; [rewrite Zlength_app_cons; lia|].
      apply Forall_app. split; [exact Hf|constructor; [exact Hk|constructor]].
    + split.
      * rewrite <- Hl. apply ball_append_last__walk_recurrence.
      * intros j Hj. destruct (Z_lt_dec j t).
        -- rewrite !ball_append_index__walk_recurrence by lia. apply Hs; lia.
        -- assert (j=t) by lia. subst j.
           rewrite ball_append_index__walk_recurrence by lia.
           rewrite <- Hl. rewrite ball_append_last__walk_recurrence. rewrite Hl. exact Hpass.
Qed.
Lemma ball_walk_last_split__walk_recurrence n t k w :
  3 <= n -> 0 <= t -> 0 <= k < n ->
  (BallWalk n (t+1) k w <-> exists u p,
    w = u ++ [k] /\ BallWalk n t p u /\ CirclePass n p k).
Proof.
  intros Hn Ht Hk. split.
  - intro Hw. destruct w using rev_ind.
    + destruct Hw as [[Hl _] _]. rewrite Zlength_correct in Hl. simpl in Hl. lia.
    + assert (Hx : x=k).
      { destruct Hw as [[Hl _] [He _]]. rewrite Zlength_app_cons in Hl.
        replace (t+1) with (Zlength w+1) in He by lia.
        rewrite ball_append_last__walk_recurrence in He. exact He. }
      subst x. apply ball_walk_append__walk_recurrence in Hw; auto.
      exists w, (Znth t (0::w) 0). tauto.
  - intros [u [p [-> [Hu Hp]]]].
    apply ball_walk_append__walk_recurrence; auto.
    destruct Hu as [[Hl Hf] [He Hs]]. rewrite He.
    split; [split; [split; assumption|split; [exact He|assumption]]|assumption].
Qed.
Lemma ball_count_step__walk_recurrence n t k :
  3 <= n -> 0 <= t -> 0 <= k < n ->
  BallCount n (t+1) k =
  BallCount n t (if Z.eq_dec k 0 then n-1 else k-1) +
  BallCount n t (if Z.eq_dec k (n-1) then 0 else k+1).
Proof.
  intros Hn Ht Hk.
  pose proof (circle_predecessors__walk_recurrence n k Hn Hk) as Hpred.
  set (p := if Z.eq_dec k 0 then n-1 else k-1) in *.
  set (q := if Z.eq_dec k (n-1) then 0 else k+1) in *.
  destruct Hpred as [Hp [Hq [Hpq Hpass]]].
  set (lp := @enum (list Z) (BallWalk n t p) (finite_ball_walk n t p)).
  set (lq := @enum (list Z) (BallWalk n t q) (finite_ball_walk n t q)).
  assert (Hlp : forall u, In u lp <-> BallWalk n t p u).
  { intro u. unfold lp. symmetry. apply enum_ok. }
  assert (Hlq : forall u, In u lq <-> BallWalk n t q u).
  { intro u. unfold lq. symmetry. apply enum_ok. }
  assert (Hndp : NoDup lp) by (unfold lp; apply enum_nodup).
  assert (Hndq : NoDup lq) by (unfold lq; apply enum_nodup).
  assert (Hinj : forall u v : list Z, u++[k] = v++[k] -> u=v).
  { intros u v He. eapply app_inv_tail. exact He. }
  assert (Hdis : forall u, In u lp -> ~ In u lq).
  { intros u Hu Hv. apply Hlp in Hu. apply Hlq in Hv.
    destruct Hu as [_ [Eu _]], Hv as [_ [Ev _]]. apply Hpq. congruence. }
  assert (Hnd : NoDup (map (fun u => u++[k]) (lp++lq))).
  { apply Injective_map_NoDup_in.
    - intros. apply Hinj; assumption.
    - apply nodup_join__walk_recurrence; assumption. }
  assert (Hmem : forall w, BallWalk n (t+1) k w <->
    In w (map (fun u => u++[k]) (lp++lq))).
  { intro w. rewrite ball_walk_last_split__walk_recurrence by assumption.
    rewrite in_map_iff. split.
    - intros [u [x [E [Hu Hx]]]]. exists u. split; [symmetry; exact E|].
      rewrite in_app_iff. apply Hpass in Hx.
      + destruct Hx as [Epx | Eqx]; subst x;
          [left; apply Hlp|right; apply Hlq]; exact Hu.
      + eapply ball_walk_endpoint__walk_recurrence; eauto.
    - intros [u [E Hu]]. rewrite in_app_iff in Hu.
      destruct Hu as [Hu|Hu].
      + apply Hlp in Hu. exists u,p. split; [symmetry; exact E|].
        split; [exact Hu|apply Hpass; [exact Hp|left; reflexivity]].
      + apply Hlq in Hu. exists u,q. split; [symmetry; exact E|].
        split; [exact Hu|apply Hpass; [exact Hq|right; reflexivity]]. }
  unfold BallCount. rewrite (count_list__walk_recurrence _ _ Hnd Hmem).
  rewrite length_map, length_app, Nat2Z.inj_add.
  rewrite !count_enum__walk_recurrence. reflexivity.
Qed.
Lemma ball_count_bounds__walk_recurrence n t k :
  3 <= n -> 0 <= t -> 0 <= k < n -> 0 <= BallCount n t k <= 2^t.
Proof.
  intros Hn Ht Hk.
  assert (Hbound : forall s : nat, forall j,
    0 <= j < n -> 0 <= BallCount n (Z.of_nat s) j <= 2^(Z.of_nat s)).
  { induction s as [|s IH]; intros j Hj.
    - rewrite ball_count_zero__walk_recurrence.
      destruct (Z.eq_dec j 0); simpl; lia.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat s)) with (Z.of_nat s+1) by lia.
      rewrite ball_count_step__walk_recurrence by lia.
      pose proof (circle_predecessors__walk_recurrence n j Hn Hj) as [Hp [Hq _]].
      pose proof (IH _ Hp). pose proof (IH _ Hq).
      rewrite Z.pow_add_r by lia. simpl. nia. }
  rewrite <- (Z2Nat.id t Ht). apply Hbound. exact Hk.
Qed.
Lemma ball_row_extend__walk_recurrence n t i a b :
  3 <= n -> 0 <= t -> 0 <= i < n -> Zlength b = i ->
  (forall j, 0 <= j < n ->
    (Znth j a 0 = BallCount n t j /\ 0 <= Znth j a 0) /\ Znth j a 0 <= 2^t) ->
  (forall j, 0 <= j < i ->
    (Znth j b 0 = BallCount n (t+1) j /\ 0 <= Znth j b 0) /\ Znth j b 0 <= 2^(t+1)) ->
  forall j, 0 <= j < i+1 ->
    (Znth j (b ++ [Znth (if Z.eq_dec i 0 then n-1 else i-1) a 0 +
                       Znth (if Z.eq_dec i (n-1) then 0 else i+1) a 0]) 0 =
      BallCount n (t+1) j /\
     0 <= Znth j (b ++ [Znth (if Z.eq_dec i 0 then n-1 else i-1) a 0 +
                       Znth (if Z.eq_dec i (n-1) then 0 else i+1) a 0]) 0) /\
    Znth j (b ++ [Znth (if Z.eq_dec i 0 then n-1 else i-1) a 0 +
                       Znth (if Z.eq_dec i (n-1) then 0 else i+1) a 0]) 0 <= 2^(t+1).
Proof.
  intros Hn Ht Hi Hb Ha Hprefix j Hj.
  destruct (Z_lt_dec j i).
  - rewrite app_Znth1 by lia. apply Hprefix. lia.
  - assert (j=i) by lia. subst j.
    rewrite app_Znth2 by lia. rewrite Hb.
    replace (i-i) with 0 by lia. rewrite Znth0_cons.
    pose proof (circle_predecessors__walk_recurrence n i Hn Hi) as [Hp [Hq _]].
    destruct (Ha _ Hp) as [[Ep _] _], (Ha _ Hq) as [[Eq _] _].
    rewrite Ep, Eq, <- ball_count_step__walk_recurrence by assumption.
    pose proof (ball_count_bounds__walk_recurrence n (t+1) i Hn ltac:(lia) Hi).
    tauto.
Qed.
