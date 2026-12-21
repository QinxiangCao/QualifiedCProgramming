From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From Stdlib Require Import Sorting.Permutation.
From SumLib Require Import ZRange.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(** The two entries of pupil [u]'s row are [p] and [q], in either order. *)
Definition requests_neighbors (rows : list (list Z)) (u p q : Z) : Prop :=
  let row := Znth u rows [] in
  let x := Znth 0 row 0 in
  let y := Znth 1 row 0 in
  (x = p /\ y = q) \/ (x = q /\ y = p).

(** A seating lists the pupil occupying each numbered seat in physical order. *)
Definition valid_seating (rows : list (list Z)) (n : Z) (seating : list Z) : Prop :=
  Permutation seating (Zrange 0 n) /\
  forall j, 0 <= j < n ->
    requests_neighbors rows (Znth j seating 0)
      (Znth ((j - 1) mod n) seating 0)
      (Znth ((j + 1) mod n) seating 0).

(** Each misplaced pupil must take part in at least one command. Disjoint
    permutation cycles attain that lower bound by moving each such pupil once. *)
Definition reseating_cost (n : Z) (seating : list Z) : Z :=
  Zlength (filter (fun j => negb (Z.eqb j (Znth j seating 0))) (Zrange 0 n)).

Definition MinReseatingCost (rows : list (list Z)) (n answer : Z) : Prop :=
  (answer = -1 /\ ~ (exists seating, valid_seating rows n seating)) \/
  min_value_of_subset Z.le (valid_seating rows n) (reseating_cost n) answer.

(** [path] records complete vertices. [current] is the pending vertex
    and [previous] is the vertex just completed, with [anchor] used at
    the beginning. The pending vertex can close the cycle or expose failure. *)
Definition CyclePrefix (rows : list (list Z)) (n : Z)
    (path : list Z) (previous current : Z) : Prop :=
  let k := Zlength path in
  let anchor := Znth 1 (Znth 0 rows []) 0 in
  NoDup path /\
  Forall (fun u => 0 <= u < n) path /\
  Znth 0 (path ++ [current]) 0 = 0 /\
  previous = (if Z.eqb k 0 then anchor else Znth (k - 1) path 0) /\
  (forall i, 0 <= i < k ->
    requests_neighbors rows (Znth i path 0)
      (if Z.eqb i 0 then anchor else Znth (i - 1) path 0)
      (Znth (i + 1) (path ++ [current]) 0)).

(** The two shifts of a vertex at prefix position [i] are
    [vertex - i] for forward order and [vertex + i] for reverse order.
    The histogram counts how many prefix pupils stay in their original seats. *)
Definition shift_score (n : Z) (path : list Z) (direction shift : Z) : Z :=
  Zlength (filter
    (fun i => Z.eqb ((Znth i path 0 - direction * i) mod n) shift)
    (Zrange 0 (Zlength path))).

Definition ReseatingTallies (n : Z) (path seen forward backward : list Z)
    (best : Z) : Prop :=
  (forall j, 0 <= j < n ->
    (Znth j seen 0 = 1 <-> In j path) /\
    (Znth j seen 0 = 0 <-> ~ In j path) /\
    Znth j forward 0 = shift_score n path 1 j /\
    Znth j backward 0 = shift_score n path (-1) j) /\
  max_value_of_subset Z.le
    (fun ds : Z * Z =>
      (fst ds = 1 \/ fst ds = -1) /\ 0 <= snd ds < n)
    (fun ds => shift_score n path (fst ds) (snd ds)) best.


From Stdlib Require Import Lia Ring.
From Stdlib Require Import Lia.
Lemma zrange_nth_aux__closed_cycle_optimum :
  forall (k : nat) lo (i : nat), (i < k)%nat ->
    nth i (Zrange_aux lo k) 0 = lo + Z.of_nat i.
Proof.
  induction k as [|k IH]; intros lo [|i] Hi; simpl in *; try lia.
  rewrite IH by lia. lia.
Qed.
Lemma zrange_length_aux__closed_cycle_optimum :
  forall (k : nat) lo, length (Zrange_aux lo k) = k.
Proof. induction k; intros; simpl; auto. Qed.
Lemma zrange_length__closed_cycle_optimum :
  forall n, 0 <= n -> Zlength (Zrange 0 n) = n.
Proof.
  intros n Hn. unfold Zrange. rewrite Zlength_correct.
  rewrite zrange_length_aux__closed_cycle_optimum. lia.
Qed.
Lemma zrange_nth__closed_cycle_optimum :
  forall n i, 0 <= i < n -> Znth i (Zrange 0 n) 0 = i.
Proof.
  intros n i Hi. unfold Zrange, Znth.
  rewrite zrange_nth_aux__closed_cycle_optimum by lia. lia.
Qed.
Lemma zlist_nth_in__closed_cycle_optimum :
  forall (l : list Z) i, 0 <= i < Zlength l -> In (Znth i l 0) l.
Proof. intros l i Hi. unfold Znth. apply nth_In. rewrite Zlength_correct in Hi. lia. Qed.
Lemma zlist_nth_inv__closed_cycle_optimum :
  forall (l : list Z) v, In v l -> exists i, 0 <= i < Zlength l /\ Znth i l 0 = v.
Proof.
  intros l v Hv. apply (In_nth l v 0) in Hv.
  destruct Hv as [i [Hi Heq]]. exists (Z.of_nat i).
  unfold Znth. rewrite Zlength_correct. rewrite Nat2Z.id. auto with zarith.
Qed.
Lemma zlist_nth_inj_aux__closed_cycle_optimum :
  forall (l : list Z) (i j : nat),
    NoDup l -> (i < length l)%nat -> (j < length l)%nat ->
    nth i l 0 = nth j l 0 -> i = j.
Proof.
  induction l as [|a l IH]; intros [|i] [|j] Hdup Hi Hj Heq; simpl in *;
    try lia; inversion Hdup as [|? ? Hnot Hnodup].
  - exfalso. apply Hnot. rewrite Heq. apply nth_In. lia.
  - exfalso. apply Hnot. rewrite <- Heq. apply nth_In. lia.
  - f_equal. apply IH; auto; lia.
Qed.
Lemma zlist_nth_inj__closed_cycle_optimum :
  forall (l : list Z) i j,
  NoDup l -> 0 <= i < Zlength l -> 0 <= j < Zlength l ->
  Znth i l 0 = Znth j l 0 -> i = j.
Proof.
  intros l i j Hnd Hi Hj Heq. unfold Znth in Heq.
  pose proof (zlist_nth_inj_aux__closed_cycle_optimum l (Z.to_nat i) (Z.to_nat j)
    Hnd ltac:(rewrite Zlength_correct in Hi; lia) ltac:(rewrite Zlength_correct in Hj; lia) Heq). lia.
Qed.
Lemma znth_append_left__closed_cycle_optimum :
  forall (l : list Z) i x, 0 <= i < Zlength l ->
  Znth i (l ++ [x]) 0 = Znth i l 0.
Proof. intros. unfold Znth. apply app_nth1. rewrite Zlength_correct in H. lia. Qed.
Lemma znth_append_last__closed_cycle_optimum :
  forall (l : list Z) x, Znth (Zlength l) (l ++ [x]) 0 = x.
Proof.
  intros. unfold Znth. rewrite Zlength_correct. rewrite Nat2Z.id, app_nth2 by lia.
  replace (length l - length l)%nat with 0%nat by lia. reflexivity.
Qed.
Lemma full_prefix_is_valid__closed_cycle_optimum :
  forall rows n path previous, 3 <= n -> Zlength path = n ->
  CyclePrefix rows n path previous 0 ->
  previous = Znth 1 (Znth 0 rows []) 0 ->
  valid_seating rows n path.
Proof.
  intros rows n path previous Hn Hlen [Hnd [Hrange [Hstart [Hprevious Hnext]]]] Hanchor.
  assert (H0 : Znth 0 path 0 = 0).
  { rewrite <- znth_append_left__closed_cycle_optimum with (x:=0) by lia. exact Hstart. }
  assert (Hlast : Znth (n - 1) path 0 = Znth 1 (Znth 0 rows []) 0).
  { rewrite Hlen in Hprevious. assert (Htest : (n =? 0) = false) by (apply Z.eqb_neq; lia). rewrite Htest in Hprevious. congruence. }
  split.
  - apply NoDup_Permutation; auto using NoDup_Zrange.
    assert (Hincl : incl path (Zrange 0 n)).
    { intros u Hu. apply In_Zrange. rewrite Forall_forall in Hrange. auto. }
    assert (Hinc' : incl (Zrange 0 n) path).
    { apply NoDup_length_incl; [exact Hnd| |exact Hincl].
      pose proof (zrange_length__closed_cycle_optimum n ltac:(lia)).
      repeat rewrite Zlength_correct in *. lia. }
    intro u. split; auto.
  - intros j Hj. specialize (Hnext j ltac:(lia)).
    assert (Hp : (if j =? 0 then Znth 1 (Znth 0 rows []) 0 else Znth (j - 1) path 0)
      = Znth ((j - 1) mod n) path 0).
    { destruct (Z.eqb_spec j 0) as [Hj0|Hj0]; [subst j|].
      - replace ((0 - 1) mod n) with (n - 1).
        + symmetry. exact Hlast.
        + replace (0 - 1) with ((n-1) + (-1)*n) by ring.
          rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. lia.
      - rewrite Z.mod_small; lia || reflexivity. }
    assert (Hs : Znth (j+1) (path ++ [0]) 0 = Znth ((j+1) mod n) path 0).
    { destruct (Z.eq_dec (j+1) n) as [Heq|Hneq].
      - rewrite Heq, Z.mod_same by lia. rewrite <- Hlen at 1.
        rewrite znth_append_last__closed_cycle_optimum. symmetry. exact H0.
      - rewrite Z.mod_small by lia. apply znth_append_left__closed_cycle_optimum. lia. }
    rewrite <- Hp, <- Hs. exact Hnext.
Qed.
Lemma cycle_prefix_anchor_default__closed_cycle_optimum :
  forall rows n path previous d, 3 <= n -> Zlength path = n ->
  CyclePrefix rows n path previous 0 ->
  Znth 0 rows d = Znth 0 rows [].
Proof.
  intros [|row rows] n path previous d Hn Hlen Hprefix.
  - destruct Hprefix as [Hnd [_ [Hstart [_ Hnext]]]].
    assert (H0 : Znth 0 path 0 = 0).
    { rewrite <- znth_append_left__closed_cycle_optimum with (x:=0) by lia. exact Hstart. }
    specialize (Hnext 0 ltac:(lia)).
    unfold requests_neighbors in Hnext.
    assert (Hz : Znth (Znth 0 path 0) (@nil (list Z)) [] = []).
    { rewrite H0. reflexivity. }
    rewrite Hz in Hnext. change ((0 = 0 /\ 0 = Znth 1 (path ++ [0]) 0) \/
      (0 = Znth 1 (path ++ [0]) 0 /\ 0 = 0)) in Hnext.
    rewrite znth_append_left__closed_cycle_optimum in Hnext by lia.
    assert (H1 : Znth 1 path 0 = 0) by (intuition congruence).
    assert (Heq : 0 = 1).
    { eapply zlist_nth_inj__closed_cycle_optimum; eauto; lia || congruence. }
    lia.
  - reflexivity.
Qed.
Lemma mod_affine__closed_cycle_optimum :
  forall n s d x, 0 < n ->
    (s + d * (x mod n)) mod n = (s + d*x) mod n.
Proof.
  intros n s d x Hn.
  rewrite (Z.mod_eq x n) by lia.
  replace (s + d * (x - n * (x / n))) with ((s+d*x) + (-d*(x/n))*n) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma mod_same_residue__closed_cycle_optimum :
  forall n a b, 0 < n -> a mod n = b mod n ->
  exists q, a = b + q * n.
Proof.
  intros n a b Hn H. exists (a/n - b/n).
  rewrite !Z.mod_eq in H by lia. nia.
Qed.
Lemma mod_residue_from_multiple__closed_cycle_optimum :
  forall n a b, 0 < n -> (exists q, a = b + q*n) ->
  a mod n = b mod n.
Proof. intros n a b Hn [q Hq]. rewrite Hq, Z.mod_add by lia. reflexivity. Qed.
Lemma nodup_map_injective__closed_cycle_optimum :
  forall (f : Z -> Z) l, NoDup l ->
  (forall i j, In i l -> In j l -> f i = f j -> i = j) -> NoDup (map f l).
Proof.
  intros f l Hdup. induction Hdup as [|a l Hnot Hnd IH]; intros Hinj; simpl.
  - constructor.
  - constructor.
    + intro H. apply in_map_iff in H. destruct H as [j [Heq Hj]].
      assert (Hja : j = a) by (apply Hinj; simpl; tauto). subst j. contradiction.
    + apply IH. intros i j Hi Hj Hf. apply Hinj; simpl; tauto.
Qed.
Lemma modulo_map_permutation__closed_cycle_optimum :
  forall n s d, 0 < n -> (d = 1 \/ d = -1) ->
  Permutation (map (fun i => (s+d*i) mod n) (Zrange 0 n)) (Zrange 0 n).
Proof.
  intros n s d Hn Hd. apply NoDup_Permutation; auto using NoDup_Zrange.
  - apply nodup_map_injective__closed_cycle_optimum.
    + apply NoDup_Zrange.
    + intros i j Hi Hj Heq.
      apply <- In_Zrange in Hi. apply <- In_Zrange in Hj.
      apply mod_same_residue__closed_cycle_optimum in Heq; [|lia].
      destruct Heq as [q Hq].
      destruct Hd as [-> | ->].
      all: destruct (Z.lt_trichotomy q 0) as [Hlt | [-> | Hgt]]; nia.
  - intro j. rewrite in_map_iff, <- (In_Zrange 0 n j).
    split.
    + intros [i [<- _]]. apply Z.mod_pos_bound; lia.
    + intros Hj. exists ((d*(j-s)) mod n). split.
      * rewrite mod_affine__closed_cycle_optimum by lia.
        destruct Hd as [-> | ->]; replace (s + _ * (_ * (j - s))) with j by ring;
          apply Z.mod_small; lia.
      * apply In_Zrange. apply Z.mod_pos_bound; lia.
Qed.
Lemma permutation_indexed__closed_cycle_optimum :
  forall n (path : list Z), 0 <= n -> Zlength path = n ->
  map (fun i => Znth i path 0) (Zrange 0 n) = path.
Proof.
  intros n path Hn Hlen. apply nth_ext with (d:=0) (d':=0).
  - rewrite length_map. pose proof (zrange_length__closed_cycle_optimum n Hn).
    repeat rewrite Zlength_correct in *. lia.
  - intros i Hi.
    assert (Hi' : 0 <= Z.of_nat i < n).
    { rewrite length_map in Hi. pose proof (zrange_length__closed_cycle_optimum n Hn).
      repeat rewrite Zlength_correct in *. lia. }
    assert (Hread : Znth (Z.of_nat i) (map (fun j => Znth j path 0) (Zrange 0 n)) 0 =
            Znth (Z.of_nat i) path 0).
    { rewrite (Znth_map _ _ _ 0 0) by
        (rewrite zrange_length__closed_cycle_optimum by lia; lia).
      now rewrite zrange_nth__closed_cycle_optimum. }
    unfold Znth at 1 3 in Hread. rewrite Nat2Z.id in Hread. exact Hread.
Qed.
Lemma reseating_transform_valid__closed_cycle_optimum :
  forall rows n path s d, 3 <= n -> (d = 1 \/ d = -1) ->
    valid_seating rows n path ->
    valid_seating rows n
      (map (fun j => Znth ((d*(j-s)) mod n) path 0) (Zrange 0 n)).
Proof.
  intros rows n path s d Hn Hd [Hperm Hrequests].
  assert (Hlen : Zlength path = n).
  { pose proof (Permutation_length Hperm). pose proof (zrange_length__closed_cycle_optimum n ltac:(lia)).
    repeat rewrite Zlength_correct in *. lia. }
  assert (Hread : forall j, 0 <= j < n ->
    Znth j (map (fun j0 => Znth ((d*(j0-s)) mod n) path 0) (Zrange 0 n)) 0 =
    Znth ((d*(j-s)) mod n) path 0).
  { intros. rewrite (Znth_map _ _ _ 0 0) by (rewrite zrange_length__closed_cycle_optimum by lia; lia).
    now rewrite zrange_nth__closed_cycle_optimum. }
  split.
  - rewrite <- (@map_map Z Z Z (fun j => (d*(j-s)) mod n) (fun i => Znth i path 0) (Zrange 0 n)).
    eapply Permutation_trans with (l' := map (fun i => Znth i path 0) (Zrange 0 n)).
    + apply Permutation_map.
      replace (map (fun j => (d * (j-s)) mod n) (Zrange 0 n))
        with (map (fun j => ((-d*s)+d*j) mod n) (Zrange 0 n)).
      * apply modulo_map_permutation__closed_cycle_optimum; lia || assumption.
      * apply map_ext. intro x. f_equal. ring.
    + rewrite permutation_indexed__closed_cycle_optimum by lia. exact Hperm.
  - intros j Hj. rewrite !Hread by (try apply Z.mod_pos_bound; lia).
    specialize (Hrequests ((d*(j-s)) mod n) (Z.mod_pos_bound (d*(j-s)) n ltac:(lia))).
    assert (Hm : (d*((j-1) mod n - s)) mod n = (((d*(j-s)) mod n)-d) mod n).
    { replace (d*((j-1) mod n-s)) with (-d*s+d*((j-1) mod n)) by ring.
      replace ((d*(j-s)) mod n-d) with (-d+1*((d*(j-s)) mod n)) by ring.
      rewrite !mod_affine__closed_cycle_optimum by lia. f_equal. ring. }
    assert (Hp : (d*((j+1) mod n - s)) mod n = (((d*(j-s)) mod n)+d) mod n).
    { replace (d*((j+1) mod n-s)) with (-d*s+d*((j+1) mod n)) by ring.
      replace ((d*(j-s)) mod n+d) with (d+1*((d*(j-s)) mod n)) by ring.
      rewrite !mod_affine__closed_cycle_optimum by lia. f_equal. ring. }
    rewrite Hm, Hp.
    destruct Hd as [-> | ->].
    + exact Hrequests.
    + repeat rewrite Z.sub_opp_r. replace (((-1 * (j-s)) mod n) + -1) with
      (((-1 * (j-s)) mod n) - 1) by ring. unfold requests_neighbors in *. tauto.
Qed.
Lemma mod_inverse_left__closed_cycle_optimum :
  forall n s d i, 0 <= i < n -> (d = 1 \/ d = -1) ->
    (d * ((s+d*i) mod n - s)) mod n = i.
Proof.
  intros n s d i Hi Hd.
  replace (d*((s+d*i) mod n-s)) with (-d*s+d*((s+d*i) mod n)) by ring.
  rewrite mod_affine__closed_cycle_optimum by lia.
  destruct Hd as [-> | ->]; replace (- _ * s + _ * (s + _ * i)) with i by ring;
    apply Z.mod_small; lia.
Qed.
Lemma mod_inverse_right__closed_cycle_optimum :
  forall n s d j, 0 <= j < n -> (d = 1 \/ d = -1) ->
    (s+d*((d*(j-s)) mod n)) mod n = j.
Proof.
  intros. rewrite mod_affine__closed_cycle_optimum by lia.
  destruct H0 as [-> | ->]; replace (s + _ * (_ * (j - s))) with j by ring;
    apply Z.mod_small; lia.
Qed.
Lemma mod_step__closed_cycle_optimum :
  forall n s d i e, 0 < n ->
    ((s+d*i) mod n+d*e) mod n = (s+d*(i+e)) mod n.
Proof.
  intros n s d i e Hn.
  replace ((s+d*i) mod n + d*e) with (d*e + 1*((s+d*i) mod n)) by ring.
  rewrite mod_affine__closed_cycle_optimum by lia. f_equal. ring.
Qed.
Lemma only_two_directions__closed_cycle_optimum :
  forall rows n path seating, 3 <= n -> Znth 0 path 0 = 0 ->
    valid_seating rows n path -> valid_seating rows n seating ->
    exists s d, 0 <= s < n /\ (d = 1 \/ d = -1) /\
      forall i, 0 <= i < n ->
        Znth ((s+d*i) mod n) seating 0 = Znth i path 0.
Proof.
  intros rows n path seating Hn H0 [Hperm Hp] [Hperm' Hq].
  assert (Hlen : Zlength seating = n).
  { pose proof (Permutation_length Hperm').
    pose proof (zrange_length__closed_cycle_optimum n ltac:(lia)).
    repeat rewrite Zlength_correct in *. lia. }
  assert (Hin : In 0 seating).
  { eapply Permutation_in; [symmetry; exact Hperm'|]. apply In_Zrange. lia. }
  apply zlist_nth_inv__closed_cycle_optimum in Hin.
  destruct Hin as [s [Hs Hseat0]]. rewrite Hlen in Hs.
  assert (Hfirst : exists d, (d = 1 \/ d = -1) /\
      Znth ((s+d) mod n) seating 0 = Znth 1 path 0).
  { specialize (Hp 0 ltac:(lia)). specialize (Hq s Hs).
    rewrite H0 in Hp. rewrite Hseat0 in Hq.
    replace ((0+1) mod n) with 1 in Hp by (symmetry; apply Z.mod_small; lia).
    unfold requests_neighbors in *.
    destruct Hp as [[A B] | [A B]]; destruct Hq as [[C D] | [C D]].
    - exists 1. split; auto. congruence.
    - exists (-1). split; auto. replace (s + -1) with (s-1) by ring. congruence.
    - exists (-1). split; auto. replace (s + -1) with (s-1) by ring. congruence.
    - exists 1. split; auto. congruence. }
  destruct Hfirst as [d [Hd Hfirst]]. exists s, d. split; auto. split; auto.
  assert (Halign : forall k : nat, Z.of_nat k + 1 < n ->
    Znth ((s+d*Z.of_nat k) mod n) seating 0 = Znth (Z.of_nat k) path 0 /\
    Znth ((s+d*(Z.of_nat k+1)) mod n) seating 0 = Znth (Z.of_nat k+1) path 0).
  { induction k as [|k IH]; intro Hk.
    - change (Znth ((s+d*0) mod n) seating 0 = Znth 0 path 0 /\
              Znth ((s+d*1) mod n) seating 0 = Znth 1 path 0).
      rewrite Z.mul_0_r, Z.add_0_r, Z.mul_1_r, (Z.mod_small s n Hs).
      auto with zarith.
    - rewrite Nat2Z.inj_succ in *.
      assert (Hk' : Z.of_nat k + 1 < n) by lia.
      destruct (IH Hk') as [Hprev Hcur].
      split; [exact Hcur|].
      set (i := Z.of_nat k + 1) in *.
      assert (Hi : 1 <= i /\ i + 1 < n) by (unfold i; lia).
      assert (Hpre : Znth ((s+d*(i-1)) mod n) seating 0 = Znth (i-1) path 0).
      { replace (i-1) with (Z.of_nat k) by (unfold i; lia). exact Hprev. }
      set (j := (s+d*i) mod n) in *.
      pose proof (Z.mod_pos_bound (s+d*i) n ltac:(lia)) as Hj.
      change (0 <= j < n) in Hj.
      pose proof (Hp i ltac:(lia)) as Qp. pose proof (Hq j Hj) as Qq.
      rewrite Z.mod_small in Qp by lia. rewrite Z.mod_small in Qp by lia.
      rewrite Hcur in Qq.
      assert (Hm : ((j+d*(-1)) mod n) = ((s+d*(i-1)) mod n)).
      { unfold j. rewrite mod_step__closed_cycle_optimum by lia. f_equal; ring. }
      assert (Hplus : ((j+d*1) mod n) = ((s+d*(i+1)) mod n)).
      { unfold j. rewrite mod_step__closed_cycle_optimum by lia. reflexivity. }
      rewrite <- Hm in Hpre.
      change (Znth ((s+d*(i+1)) mod n) seating 0 = Znth (i+1) path 0).
      rewrite <- Hplus.
      destruct Hd as [-> | ->].
      + replace (j + 1 * -1) with (j-1) in Hpre by ring.
        replace (j + 1 * 1) with (j+1) by ring.
        unfold requests_neighbors in *. destruct Qp as [[? ?]|[? ?]];
          destruct Qq as [[? ?]|[? ?]]; congruence.
      + replace (j + -1 * -1) with (j+1) in Hpre by ring.
        replace (j + -1 * 1) with (j-1) by ring.
        unfold requests_neighbors in *. destruct Qp as [[? ?]|[? ?]];
          destruct Qq as [[? ?]|[? ?]]; congruence. }
  intros i Hi. destruct (Z.eq_dec i 0) as [->|Hnz].
  - specialize (Halign 0%nat ltac:(lia)). exact (proj1 Halign).
  - specialize (Halign (Z.to_nat (i-1)) ltac:(lia)).
    destruct Halign as [_ H]. replace (Z.of_nat (Z.to_nat (i-1))+1) with i in H by lia.
    exact H.
Qed.
Lemma filter_reindex__closed_cycle_optimum :
  forall (f : Z -> Z) (p : Z -> bool) l,
    filter p (map f l) = map f (filter (fun i => p (f i)) l).
Proof.
  intros f p l. induction l as [|a l IH]; simpl; [reflexivity|].
  destruct (p (f a)); simpl; rewrite IH; reflexivity.
Qed.
Lemma filter_perm__closed_cycle_optimum :
  forall (p : Z -> bool) l l',
    Permutation l l' -> Permutation (filter p l) (filter p l').
Proof.
  intros p l l' H. induction H; simpl.
  - constructor.
  - destruct (p x); auto using perm_skip.
  - destruct (p x), (p y); auto using perm_swap, Permutation_refl.
  - eauto using Permutation_trans.
Qed.
Lemma filter_complement__closed_cycle_optimum :
  forall (p : Z -> bool) l,
    Zlength (filter p l) + Zlength (filter (fun i => negb (p i)) l) = Zlength l.
Proof.
  intros p l. induction l as [|a l IH]; [reflexivity|].
  repeat rewrite Zlength_correct in *.
  cbn [filter]. destruct (p a); cbn [negb length];
    rewrite !Nat2Z.inj_succ; lia.
Qed.
Lemma fixed_residue__closed_cycle_optimum :
  forall n s d i x, 0 <= s < n -> 0 <= x < n ->
    ((s+d*i) mod n = x <-> (x-d*i) mod n = s).
Proof.
  intros n s d i x Hs Hx. split; intros H.
  - rewrite <- (Z.mod_small x n Hx) in H.
    apply mod_same_residue__closed_cycle_optimum in H; [|lia].
    destruct H as [q Hq]. rewrite <- (Z.mod_small s n Hs).
    apply mod_residue_from_multiple__closed_cycle_optimum; [lia|].
    exists (-q). nia.
  - rewrite <- (Z.mod_small s n Hs) in H.
    apply mod_same_residue__closed_cycle_optimum in H; [|lia].
    destruct H as [q Hq]. rewrite <- (Z.mod_small x n Hx).
    apply mod_residue_from_multiple__closed_cycle_optimum; [lia|].
    exists (-q). nia.
Qed.
Lemma cost_from_shift_score__closed_cycle_optimum :
  forall n path seating s d, 0 <= s < n -> (d = 1 \/ d = -1) ->
    Permutation path (Zrange 0 n) ->
    (forall i, 0 <= i < n ->
      Znth ((s+d*i) mod n) seating 0 = Znth i path 0) ->
    reseating_cost n seating = n - shift_score n path d s.
Proof.
  intros n path seating s d Hs Hd Hperm Halign.
  assert (Hlen : Zlength path = n).
  { pose proof (Permutation_length Hperm).
    pose proof (zrange_length__closed_cycle_optimum n ltac:(lia)).
    repeat rewrite Zlength_correct in *. lia. }
  set (p := fun j => negb (Z.eqb j (Znth j seating 0))).
  set (g := fun i => (s+d*i) mod n).
  unfold reseating_cost. fold p.
  pose proof (modulo_map_permutation__closed_cycle_optimum n s d ltac:(lia) Hd) as Hmap.
  change (Permutation (map g (Zrange 0 n)) (Zrange 0 n)) in Hmap.
  pose proof (Permutation_length (filter_perm__closed_cycle_optimum p _ _ Hmap)) as Hfl.
  assert (Heq : Zlength (filter p (Zrange 0 n)) =
      Zlength (filter (fun i => p (g i)) (Zrange 0 n))).
  { rewrite filter_reindex__closed_cycle_optimum, length_map in Hfl. rewrite !Zlength_correct. lia. }
  rewrite Heq. unfold shift_score. rewrite Hlen.
  set (q := fun i => (((Znth i path 0) - d*i) mod n) =? s).
  assert (Hfilter : filter (fun i => p (g i)) (Zrange 0 n) =
    filter (fun i => negb (q i)) (Zrange 0 n)).
  { apply filter_ext_in. intros i Hi. apply <- In_Zrange in Hi.
    unfold p, g, q. rewrite Halign by lia. f_equal.
    apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq.
    apply fixed_residue__closed_cycle_optimum; auto.
    apply <- In_Zrange. eapply Permutation_in; [exact Hperm|].
    apply zlist_nth_in__closed_cycle_optimum. lia. }
  rewrite Hfilter.
  pose proof (filter_complement__closed_cycle_optimum q (Zrange 0 n)).
  rewrite zrange_length__closed_cycle_optimum in H by lia. lia.
Qed.
Lemma full_prefix_optimum__closed_cycle_optimum :
  forall rows n path previous d visited forward backward best,
    3 <= n -> Zlength path = n -> CyclePrefix rows n path previous 0 ->
    previous = Znth 1 (Znth 0 rows d) 0 ->
    ReseatingTallies n path visited forward backward best ->
    MinReseatingCost rows n (n-best).
Proof.
  intros rows n path previous default visited forward backward best Hn Hlen
    Hprefix Hprevious [_ Hbest].
  rewrite (cycle_prefix_anchor_default__closed_cycle_optimum rows n path previous default)
    in Hprevious by auto.
  pose proof (full_prefix_is_valid__closed_cycle_optimum rows n path previous Hn Hlen
    Hprefix Hprevious) as Hvalid.
  destruct Hbest as [[d s] [[Hds Hmax] Hscore]].
  cbn in Hds, Hscore. destruct Hds as [Hd Hs].
  set (seat := map (fun j => Znth ((d*(j-s)) mod n) path 0) (Zrange 0 n)).
  pose proof (reseating_transform_valid__closed_cycle_optimum rows n path s d Hn Hd Hvalid)
    as Hseat.
  assert (Hseat_match : forall i, 0 <= i < n ->
    Znth ((s+d*i) mod n) seat 0 = Znth i path 0).
  { intros i Hi. unfold seat.
    pose proof (Z.mod_pos_bound (s+d*i) n ltac:(lia)) as Hj.
    rewrite (Znth_map _ _ _ 0 0) by (rewrite zrange_length__closed_cycle_optimum by lia; lia).
    rewrite zrange_nth__closed_cycle_optimum by lia.
    rewrite mod_inverse_left__closed_cycle_optimum by auto. reflexivity. }
  assert (Hzero : Znth 0 path 0 = 0).
  { destruct Hprefix as [_ [_ [Hstart _]]].
    rewrite <- znth_append_left__closed_cycle_optimum with (x:=0) by lia.
    exact Hstart. }
  right. exists seat. split.
  - split; [exact Hseat|].
    intros other Hother.
    destruct (only_two_directions__closed_cycle_optimum rows n path other Hn Hzero Hvalid Hother)
      as [s' [d' [Hs' [Hd' Hmatch]]]].
    rewrite (cost_from_shift_score__closed_cycle_optimum n path seat s d
      Hs Hd (proj1 Hvalid) Hseat_match).
    rewrite (cost_from_shift_score__closed_cycle_optimum n path other s' d'
      Hs' Hd' (proj1 Hvalid) Hmatch).
    specialize (Hmax (d',s') (conj Hd' Hs')).
    change (shift_score n path d' s' <= shift_score n path d s) in Hmax.
    lia.
  - rewrite (cost_from_shift_score__closed_cycle_optimum n path seat s d
      Hs Hd (proj1 Hvalid) Hseat_match).
    lia.
Qed.
Lemma range_len__infeasible_prefix : forall m p,
  length (Zrange_aux p m) = m.
Proof.
  induction m; intros; simpl; congruence.
Qed.
Lemma index_find__infeasible_prefix {A : Type} :
  forall (l : list A) (x d : A), In x l ->
  exists i, 0 <= i < Zlength l /\ Znth i l d = x.
Proof.
  intros l x d H.
  apply In_nth with (d := d) in H as [j [Hj Hv]].
  exists (Z.of_nat j). rewrite Zlength_correct.
  unfold Znth. rewrite Nat2Z.id. split; [split; [lia|now apply Nat2Z.inj_lt]|exact Hv].
Qed.
Lemma nth_append__infeasible_prefix {A : Type} :
  forall (l r : list A) (d : A) j,
  0 <= j < Zlength l -> Znth j (l ++ r) d = Znth j l d.
Proof.
  intros. unfold Znth. apply app_nth1. rewrite Zlength_correct in H. lia.
Qed.
Lemma nth_append_end__infeasible_prefix {A : Type} :
  forall (l : list A) x d, Znth (Zlength l) (l ++ [x]) d = x.
Proof.
  intros. unfold Znth. rewrite Zlength_correct, Nat2Z.id.
  rewrite app_nth2 by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.
Lemma mod_close__infeasible_prefix : forall x y n,
  0 < n -> -n < x-y < n -> x mod n = y mod n -> x = y.
Proof.
  intros x y n Hn Hdist Heq.
  pose proof (Z.div_mod x n ltac:(lia)) as Hx.
  pose proof (Z.div_mod y n ltac:(lia)) as Hy.
  rewrite Heq in Hx.
  assert (x - y = n * (x / n - y / n)) by nia.
  destruct (Z.lt_trichotomy (x / n - y / n) 0) as [Hq|[Hq|Hq]];
    first [solve [lia] | solve [assert (x / n - y / n <= -1) by lia; nia]
      | solve [assert (1 <= x / n - y / n) by lia; nia]].
Qed.
Lemma valid_seating_index__infeasible_prefix : forall rows n s,
  0 < n -> valid_seating rows n s ->
  Zlength s = n /\
  (forall j, 0 <= j < n -> 0 <= Znth j s 0 < n) /\
  (forall x y, 0 <= x < n -> 0 <= y < n ->
    Znth x s 0 = Znth y s 0 -> x = y) /\
  exists z, 0 <= z < n /\ Znth z s 0 = 0.
Proof.
  intros rows n s Hn [HP HR].
  assert (HL : Zlength s = n).
  { rewrite Zlength_correct, (Permutation_length HP).
    unfold Zrange. rewrite range_len__infeasible_prefix. lia. }
  assert (HN : NoDup s).
  { eapply Permutation_NoDup; [apply Permutation_sym; exact HP|apply NoDup_Zrange]. }
  split; [exact HL|]. split.
  - intros j Hj. apply In_Zrange.
    eapply Permutation_in; [exact HP|]. apply Znth_In_Zlength. lia.
  - split.
    + intros x y Hx Hy E.
      pose proof (proj1 (NoDup_nth s 0) HN) as Hindex.
      unfold Znth in E. rewrite Zlength_correct in HL.
      assert (Z.to_nat x = Z.to_nat y) by (apply Hindex; auto; lia).
      lia.
    + assert (H0 : In 0 s).
      { eapply Permutation_in; [apply Permutation_sym; exact HP|].
        apply In_Zrange. lia. }
      destruct (index_find__infeasible_prefix s 0 0 H0) as [z [Hz Hval]].
      exists z. split; [lia|exact Hval].
Qed.
Lemma shifted_requests__infeasible_prefix : forall rows n s z d,
  0 < n -> valid_seating rows n s -> (d = 1 \/ d = -1) ->
  forall i,
  requests_neighbors rows (Znth ((z+d*i) mod n) s 0)
    (Znth ((z+d*(i-1)) mod n) s 0)
    (Znth ((z+d*(i+1)) mod n) s 0).
Proof.
  intros rows n s z d Hn [_ HR] Hd i.
  specialize (HR ((z+d*i) mod n) (Z.mod_pos_bound _ _ Hn)).
  rewrite Zminus_mod_idemp_l, Zplus_mod_idemp_l in HR.
  destruct Hd as [-> | ->].
  - replace (z + 1 * (i-1)) with (z+1*i-1) by ring.
    replace (z + 1 * (i+1)) with (z+1*i+1) by ring.
    exact HR.
  - replace (z + -1 * (i-1)) with (z+ -1*i+1) by ring.
    replace (z + -1 * (i+1)) with (z+ -1*i-1) by ring.
    unfold requests_neighbors in *. tauto.
Qed.
Lemma requests_functional__infeasible_prefix : forall rows u p q q',
  requests_neighbors rows u p q ->
  requests_neighbors rows u p q' -> q = q'.
Proof.
  unfold requests_neighbors.
  intros. intuition congruence.
Qed.
Lemma valid_seating_prefix_alignment__infeasible_prefix : forall rows n path previous current s,
  3 <= n -> Zlength path <= n ->
  CyclePrefix rows n path previous current ->
  valid_seating rows n s ->
  exists f : Z -> Z,
    f 0 = 0 /\
    f n = 0 /\
    f (-1) = Znth 1 (Znth 0 rows []) 0 /\
    f (n-1) = f (-1) /\
    previous = f (Zlength path - 1) /\
    current = f (Zlength path) /\
    (forall j, 0 <= j < Zlength path -> Znth j path 0 = f j) /\
    (forall j, 0 <= f j < n) /\
    (forall x y, -n < x-y < n -> f x = f y -> x = y) /\
    (forall j, requests_neighbors rows (f j) (f (j-1)) (f (j+1))).
Proof.
  intros rows n path previous current s Hn Hk CP HS.
  destruct (valid_seating_index__infeasible_prefix rows n s ltac:(lia) HS)
    as [HL [HB [HI [z [Hz Hz0]]]]].
  set (a := Znth 1 (Znth 0 rows []) 0).
  destruct CP as [HN [HP [Hfirst [Hprevious Hrows]]]].
  fold a in Hprevious, Hrows.
  pose proof (proj2 HS z Hz) as Hstart.
  rewrite Hz0 in Hstart.
  unfold requests_neighbors in Hstart.
  assert (HD : exists d, (d = 1 \/ d = -1) /\ Znth ((z+d*(-1)) mod n) s 0 = a).
  { fold a in Hstart.
    destruct Hstart as [[_ Ha]|[_ Ha]].
    - exists (-1). split; [auto|]. replace (z + -1 * -1) with (z+1) by ring. congruence.
    - exists 1. split; [auto|]. replace (z + 1 * -1) with (z-1) by ring. congruence. }
  destruct HD as [d [Hd Ha]].
  set (f := fun j : Z => Znth ((z+d*j) mod n) s 0).
  change (f (-1) = a) in Ha.
  assert (H0 : f 0 = 0).
  { unfold f. replace (z+d*0) with z by ring. rewrite Z.mod_small by lia. exact Hz0. }
  assert (Hperiod : forall j, f (j+n) = f j).
  { intro j. unfold f. replace (z+d*(j+n)) with (z+d*j+d*n) by ring.
    rewrite Z.mod_add by lia. reflexivity. }
  assert (HR : forall j, requests_neighbors rows (f j) (f (j-1)) (f (j+1))).
  { unfold f. eapply shifted_requests__infeasible_prefix; eauto; lia. }
  assert (Halign_nat : forall i : nat,
    Z.of_nat i <= Zlength path ->
    Znth (Z.of_nat i) (path ++ [current]) 0 = f (Z.of_nat i)).
  { induction i using lt_wf_ind. intros Hbound.
    destruct i as [|i]; [change (Znth 0 (path ++ [current]) 0 = f 0); congruence|].
    rewrite Nat2Z.inj_succ in *.
    specialize (H i ltac:(lia) ltac:(lia)) as Hhere.
    assert (Hi : 0 <= Z.of_nat i < Zlength path) by lia.
    specialize (Hrows (Z.of_nat i) Hi).
    specialize (HR (Z.of_nat i)) as Hnext.
    rewrite <- nth_append__infeasible_prefix with (r := [current]) in Hrows at 1 by lia.
    rewrite Hhere in Hrows.
    assert (Hprev : (if Z.of_nat i =? 0 then a else Znth (Z.of_nat i - 1) path 0) =
      f (Z.of_nat i - 1)).
    { destruct i as [|j].
      - change (a = f (-1)). symmetry. exact Ha.
      - rewrite Nat2Z.inj_succ. destruct (Z.eqb_spec (Z.succ (Z.of_nat j)) 0); [lia|].
        replace (Z.succ (Z.of_nat j) - 1) with (Z.of_nat j) by lia.
        rewrite <- nth_append__infeasible_prefix with (r := [current]) by lia.
        apply H; lia. }
    rewrite Hprev in Hrows.
    replace (Z.succ (Z.of_nat i)) with (Z.of_nat i + 1) by lia.
    eapply requests_functional__infeasible_prefix; eassumption. }
  assert (Halign : forall j, 0 <= j <= Zlength path ->
    Znth j (path ++ [current]) 0 = f j).
  { intros j Hj. replace j with (Z.of_nat (Z.to_nat j)) at 1 2 by lia.
    apply Halign_nat. lia. }
  assert (Hpath : forall j, 0 <= j < Zlength path -> Znth j path 0 = f j).
  { intros j Hj. rewrite <- nth_append__infeasible_prefix with (r := [current]) by lia.
    apply Halign. lia. }
  exists f. split; [exact H0|].
  split; [specialize (Hperiod 0); replace (0+n) with n in Hperiod by lia; congruence|].
  split; [exact Ha|].
  split; [specialize (Hperiod (-1)); replace (-1+n) with (n-1) in Hperiod by lia; exact Hperiod|].
  split.
  - rewrite Hprevious.
    destruct (Z.eqb_spec (Zlength path) 0) as [->|Hne].
    + change (a = f (-1)). symmetry. exact Ha.
    + apply Hpath. pose proof (Zlength_nonneg path). lia.
  - split.
    + specialize (Halign (Zlength path) ltac:(pose proof (Zlength_nonneg path); lia)).
      now rewrite nth_append_end__infeasible_prefix in Halign.
    + split; [exact Hpath|].
      split; [intro j; unfold f; apply HB; apply Z.mod_pos_bound; lia|].
      split; [|exact HR].
      intros x y Hclose HE. unfold f in HE.
      apply HI in HE; [|apply Z.mod_pos_bound; lia|apply Z.mod_pos_bound; lia].
      apply mod_close__infeasible_prefix in HE; destruct Hd as [-> | ->]; nia.
Qed.
Lemma requests_actual_row__infeasible_prefix : forall rows u p q,
  0 <= u -> p <> q -> requests_neighbors rows u p q ->
  0 <= u < Zlength rows.
Proof.
  intros rows u p q Hu Hneq HR. split; [exact Hu|].
  destruct (Z_lt_ge_dec u (Zlength rows)); [assumption|].
  assert (Hmissing : Znth u rows [] = []).
  { unfold Znth. apply nth_overflow. rewrite Zlength_correct in *. lia. }
  unfold requests_neighbors in HR. rewrite Hmissing in HR.
  change ((0 = p /\ 0 = q) \/ (0 = q /\ 0 = p)) in HR.
  destruct HR as [[E1 E2]|[E1 E2]]; exfalso; apply Hneq; congruence.
Qed.
Lemma znth_snoc_old__step_add_sub : forall (path : list Z) u i,
  0 <= i < Zlength path -> Znth i (path ++ [u]) 0 = Znth i path 0.
Proof.
  intros path u i Hi.
  unfold Znth. apply app_nth1.
  rewrite Zlength_correct in Hi. lia.
Qed.
Lemma znth_snoc_new__step_add_sub : forall (path : list Z) u,
  Znth (Zlength path) (path ++ [u]) 0 = u.
Proof.
  intros path u. unfold Znth.
  rewrite Zlength_correct, Nat2Z.id, app_nth2 by lia.
  now replace (length path - length path)%nat with 0%nat by lia.
Qed.
Lemma zlength_snoc__step_add_sub : forall (path : list Z) u,
  Zlength (path ++ [u]) = Zlength path + 1.
Proof. intros. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. Qed.
Lemma cycle_prefix_snoc__step_add_sub : forall rows n path previous u next,
  CyclePrefix rows n path previous u ->
  0 <= u < n -> ~ In u path ->
  requests_neighbors rows u previous next ->
  CyclePrefix rows n (path ++ [u]) u next.
Proof.
  intros rows n path previous u next [Hnodup [Hrange [Hhead [Hprev Hedges]]]] Hu Habs Hnext.
  unfold CyclePrefix.
  rewrite zlength_snoc__step_add_sub.
  assert (Hlen : 0 <= Zlength path) by (rewrite Zlength_correct; lia).
  assert (Hprev' : (if Zlength path =? 0 then Znth 1 (Znth 0 rows []) 0
                    else Znth (Zlength path - 1) (path ++ [u]) 0) = previous).
  { destruct (Zlength path =? 0) eqn:E.
    - symmetry. exact Hprev.
    - apply Z.eqb_neq in E. rewrite znth_snoc_old__step_add_sub by lia. symmetry. exact Hprev. }
  split.
  { clear Hrange Hhead Hprev Hedges Hlen Hprev'. revert Habs. induction Hnodup as [|a p Hnot Hnd IH]; intro Habs.
    - simpl. constructor; [tauto | constructor].
    - simpl. constructor.
      + rewrite in_app_iff. simpl in *. intuition congruence.
      + apply IH. intro Hin. apply Habs. now right. }
  split.
  { apply Forall_app. split; [exact Hrange | constructor; [exact Hu | constructor]]. }
  split.
  { rewrite znth_snoc_old__step_add_sub by (rewrite zlength_snoc__step_add_sub; lia).
    exact Hhead. }
  split.
  {
    assert (E : (Zlength path + 1 =? 0) = false) by (apply Z.eqb_neq; lia).
    rewrite E.
    replace (Zlength path + 1 - 1) with (Zlength path) by lia.
    symmetry. apply znth_snoc_new__step_add_sub. }
  intros i Hi.
  destruct (Z.eq_dec i (Zlength path)) as [-> | Hne].
  - rewrite znth_snoc_new__step_add_sub, Hprev'.
    rewrite <- (zlength_snoc__step_add_sub path u).
    rewrite znth_snoc_new__step_add_sub. exact Hnext.
  - rewrite (znth_snoc_old__step_add_sub path u i) by lia.
    rewrite (znth_snoc_old__step_add_sub (path ++ [u]) next (i + 1))
      by (rewrite zlength_snoc__step_add_sub; lia).
    specialize (Hedges i ltac:(lia)).
    destruct (i =? 0) eqn:E.
    + exact Hedges.
    + apply Z.eqb_neq in E. rewrite znth_snoc_old__step_add_sub by lia. exact Hedges.
Qed.
Lemma shift_score_snoc__step_add_sub : forall n path u direction bin,
  shift_score n (path ++ [u]) direction bin =
  shift_score n path direction bin +
    (if ((u - direction * Zlength path) mod n =? bin) then 1 else 0).
Proof.
  intros n path u direction bin.
  assert (Hr : Zrange 0 (Zlength path + 1) = Zrange 0 (Zlength path) ++ [Zlength path]).
  { unfold Zrange. rewrite !Z.sub_0_r.
    rewrite Z2Nat.inj_add by (rewrite ?Zlength_correct; lia).
    rewrite Zrange_aux_app, Z2Nat.id by (rewrite Zlength_correct; lia).
    now rewrite Z.add_0_l. }
  unfold shift_score at 1. rewrite zlength_snoc__step_add_sub, Hr, filter_app, Zlength_app.
  f_equal.
  - unfold shift_score. f_equal. apply filter_ext_in.
    intros i Hi. apply In_Zrange in Hi.
    rewrite znth_snoc_old__step_add_sub by exact Hi. reflexivity.
  - cbn [filter]. rewrite znth_snoc_new__step_add_sub.
    destruct (_ =? bin); [rewrite Zlength_cons, Zlength_nil | rewrite Zlength_nil]; lia.
Qed.
Lemma increment_bin_snoc__step_add_sub : forall n path u d a values j,
  Zlength values = n ->
  0 <= a < n -> 0 <= j < n ->
  a = (u - d * Zlength path) mod n ->
  (forall k, 0 <= k < n -> Znth k values 0 = shift_score n path d k) ->
  Znth j (replace_Znth a (Znth a values 0 + 1) values) 0 =
    shift_score n (path ++ [u]) d j.
Proof.
  intros n path u d a values j Hlen Ha Hj Heq Hold.
  rewrite shift_score_snoc__step_add_sub, <- Heq.
  destruct (Z.eq_dec a j) as [-> | Hne].
  - rewrite Znth_replace_Znth_Same by lia.
    rewrite Z.eqb_refl, Hold by exact Hj. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    assert (E : (a =? j) = false) by (apply Z.eqb_neq; exact Hne).
    rewrite E, Hold by exact Hj. lia.
Qed.
Lemma updated_bound__step_add_sub : forall (l : list Z) n k a j,
  Zlength l = n -> 0 <= a < n -> 0 <= j < n ->
  (forall x, 0 <= x < n -> 0 <= Znth x l 0 <= k) ->
  0 <= Znth j (replace_Znth a (Znth a l 0 + 1) l) 0 <= k + 1.
Proof.
  intros l n k a j Hlen Ha Hj H.
  destruct (Z.eq_dec a j) as [-> | Hne].
  - rewrite Znth_replace_Znth_Same by lia. specialize (H j Hj). lia.
  - rewrite Znth_replace_Znth_Diff by lia. specialize (H j Hj). lia.
Qed.
Lemma tallies_snoc__step_add_sub : forall n path u seen forward backward best f b,
  Zlength seen = n -> Zlength forward = n -> Zlength backward = n ->
  0 <= u < n -> 0 <= f < n -> 0 <= b < n ->
  f = (u - 1 * Zlength path) mod n ->
  b = (u - (-1) * Zlength path) mod n ->
  ReseatingTallies n path seen forward backward best ->
  ReseatingTallies n (path ++ [u]) (replace_Znth u 1 seen)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward)
    (Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
Proof.
  intros n path u seen forward backward best f b Hs Hf Hb Hu Hfr Hbr Ef Eb [Hobs Hmax].
  assert (Hforward : forall j, 0 <= j < n -> Znth j forward 0 = shift_score n path 1 j).
  { intros j Hj. exact (proj1 (proj2 (proj2 (Hobs j Hj)))). }
  assert (Hbackward : forall j, 0 <= j < n -> Znth j backward 0 = shift_score n path (-1) j).
  { intros j Hj. exact (proj2 (proj2 (proj2 (Hobs j Hj)))). }
  split.
  - intros j Hj.
    split; [| split; [| split]].
    + rewrite in_app_iff. simpl. destruct (Z.eq_dec u j) as [->|Hne].
      * rewrite Znth_replace_Znth_Same by lia. tauto.
      * rewrite Znth_replace_Znth_Diff by lia. specialize (Hobs j Hj). intuition congruence.
    + rewrite in_app_iff. simpl. destruct (Z.eq_dec u j) as [->|Hne].
      * rewrite Znth_replace_Znth_Same by lia. split; [discriminate|tauto].
      * rewrite Znth_replace_Znth_Diff by lia. specialize (Hobs j Hj). intuition congruence.
    + eapply increment_bin_snoc__step_add_sub; eauto.
    + eapply increment_bin_snoc__step_add_sub; eauto.
  - unfold max_value_of_subset, max_object_of_subset in *.
    destruct Hmax as [[d a] [[Hda Hupper] Hold]].
    change ((d = 1 \/ d = -1) /\ 0 <= a < n) in Hda.
    cbn in Hold.
    assert (Hbound : forall dir j, (dir = 1 \/ dir = -1) -> 0 <= j < n ->
      shift_score n (path ++ [u]) dir j <=
        Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
    { intros dir j Hd Hj.
      pose proof (Hupper (dir,j) (conj Hd Hj)) as Hle. cbn in Hle.
      rewrite shift_score_snoc__step_add_sub.
      destruct Hd as [->| ->].
      - rewrite <- Ef.
        destruct (f =? j) eqn:E.
        + apply Z.eqb_eq in E. subst j. rewrite <- Hforward by exact Hfr. lia.
        + lia.
      - rewrite <- Eb.
        destruct (b =? j) eqn:E.
        + apply Z.eqb_eq in E. subst j. rewrite <- Hbackward by exact Hbr. lia.
        + lia. }
    assert (Hfval : shift_score n (path ++ [u]) 1 f = Znth f forward 0 + 1).
    { rewrite shift_score_snoc__step_add_sub, <- Ef, Z.eqb_refl, Hforward by exact Hfr. reflexivity. }
    assert (Hbval : shift_score n (path ++ [u]) (-1) b = Znth b backward 0 + 1).
    { rewrite shift_score_snoc__step_add_sub, <- Eb, Z.eqb_refl, Hbackward by exact Hbr. reflexivity. }
    assert (Hcandidate : forall dir j,
      (dir = 1 \/ dir = -1) -> 0 <= j < n ->
      shift_score n (path ++ [u]) dir j =
       Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1)) ->
      max_value_of_subset Z.le
        (fun ds : Z * Z =>
          (fst ds = 1 \/ fst ds = -1) /\ 0 <= snd ds < n)
        (fun ds => shift_score n (path ++ [u]) (fst ds) (snd ds))
        (Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1)))).
    { intros dir j Hd Hj Hvalue.
      unfold max_value_of_subset, max_object_of_subset.
      exists (dir,j). split.
      - split; [exact (conj Hd Hj) |].
        intros [dir' j'] H'.
        change ((dir' = 1 \/ dir' = -1) /\ 0 <= j' < n) in H'.
        change (shift_score n (path ++ [u]) dir' j' <= shift_score n (path ++ [u]) dir j).
        rewrite Hvalue. exact (Hbound dir' j' (proj1 H') (proj2 H')).
      - exact Hvalue. }
    destruct (Z_le_dec (Znth f forward 0 + 1) best) as [Hfl|Hfg];
    destruct (Z_le_dec (Znth b backward 0 + 1) best) as [Hbl|Hbg].
    + apply (Hcandidate d a (proj1 Hda) (proj2 Hda)).
      pose proof (Hbound d a (proj1 Hda) (proj2 Hda)) as Hnewle.
      rewrite shift_score_snoc__step_add_sub in Hnewle |- *.
      destruct (_ =? a); lia.
    + apply (Hcandidate (-1) b (or_intror eq_refl) Hbr). rewrite Hbval. lia.
    + apply (Hcandidate 1 f (or_introl eq_refl) Hfr). rewrite Hfval. lia.
    + destruct (Z_le_dec (Znth f forward 0 + 1) (Znth b backward 0 + 1)).
      * apply (Hcandidate (-1) b (or_intror eq_refl) Hbr). rewrite Hbval. lia.
      * apply (Hcandidate 1 f (or_introl eq_refl) Hfr). rewrite Hfval. lia.
Qed.
Lemma snoc_length__step_direct_sub : forall (l : list Z) x,
  Zlength (l ++ [x]) = Zlength l + 1.
Proof. intros; rewrite Zlength_app, Zlength_cons, Zlength_nil; lia. Qed.
Lemma snoc_last__step_direct_sub : forall (l : list Z) x,
  Znth (Zlength l) (l ++ [x]) 0 = x.
Proof.
  intros. rewrite app_Znth2 by (rewrite ?snoc_length__step_direct_sub, ?Zlength_cons, ?Zlength_nil; lia).
  replace (Zlength l - Zlength l) with 0 by lia. reflexivity.
Qed.
Lemma cycle_prefix_snoc__step_direct_sub : forall rows n path previous current next,
  CyclePrefix rows n path previous current -> 0 <= current < n ->
  ~ In current path -> requests_neighbors rows current previous next ->
  CyclePrefix rows n (path ++ [current]) current next.
Proof.
  intros rows n path previous current next (Hnd & Hr & Hz & Hp & He) Hc Ha Hreq.
  unfold CyclePrefix. rewrite snoc_length__step_direct_sub.
  split.
  - clear Hr Hz Hp He Hreq. induction Hnd as [|a l Hna Hnd IH]; simpl in *.
    + constructor; [tauto|constructor].
    + constructor.
      * rewrite in_app_iff. simpl. intuition congruence.
      * apply IH. tauto.
  - pose proof (Zlength_nonneg path).
    split.
    + apply Forall_app. split; [assumption|]. constructor; [exact Hc|constructor].
    + split.
      * rewrite app_Znth1 by (rewrite snoc_length__step_direct_sub; lia).
        destruct (Z.eq_dec (Zlength path) 0) as [Hnil|Hnon].
        -- rewrite Zlength_correct in Hnil. destruct path; [exact Hz|simpl in Hnil; lia].
        -- rewrite app_Znth1 in Hz by lia. rewrite app_Znth1 by lia. exact Hz.
      * split.
        -- replace (Z.eqb (Zlength path + 1) 0) with false by (symmetry; apply Z.eqb_neq; lia).
           replace (Zlength path + 1 - 1) with (Zlength path) by lia.
           symmetry; apply snoc_last__step_direct_sub.
        -- intros i Hi. destruct (Z.eq_dec i (Zlength path)) as [->|Hne].
           ++ rewrite snoc_last__step_direct_sub.
              rewrite (app_Znth2 0 (path ++ [current]) [next] (Zlength path + 1)) by (rewrite snoc_length__step_direct_sub; lia).
              replace (Zlength path + 1 - Zlength (path ++ [current])) with 0 by
                (rewrite snoc_length__step_direct_sub; lia).
              change (Znth 0 [next] 0) with next.
              destruct (Z.eqb (Zlength path) 0) eqn:E.
              ** now rewrite <- Hp.
              ** rewrite app_Znth1 by (apply Z.eqb_neq in E; lia).
                 now rewrite <- Hp.
           ++ rewrite (app_Znth1 0 path [current] i) by lia.
              rewrite (app_Znth1 0 (path ++ [current]) [next] (i+1)) by (rewrite snoc_length__step_direct_sub; lia).
              specialize (He i ltac:(lia)).
              destruct (Z.eqb i 0) eqn:E; [exact He|].
              rewrite app_Znth1 by (apply Z.eqb_neq in E; lia). exact He.
Qed.
Lemma shift_score_snoc__step_direct_sub : forall n path x d s,
  shift_score n (path ++ [x]) d s =
  shift_score n path d s + (if Z.eqb ((x - d * Zlength path) mod n) s then 1 else 0).
Proof.
  intros n path x d s. unfold shift_score. rewrite snoc_length__step_direct_sub.
  assert (Hr : Zrange 0 (Zlength path + 1) = Zrange 0 (Zlength path) ++ [Zlength path]).
  { unfold Zrange. rewrite !Z.sub_0_r, Z2Nat.inj_add by (try apply Zlength_nonneg; lia).
    rewrite Zrange_aux_app, Z.add_0_l, Z2Nat.id by apply Zlength_nonneg. reflexivity. }
  rewrite Hr, filter_app, Zlength_app.
  assert (Hf : filter (fun i => Z.eqb ((Znth i (path ++ [x]) 0 - d * i) mod n) s)
      (Zrange 0 (Zlength path)) =
      filter (fun i => Z.eqb ((Znth i path 0 - d * i) mod n) s) (Zrange 0 (Zlength path))).
  { apply filter_ext_in. intros i Hi. apply <- In_Zrange in Hi.
    now rewrite app_Znth1 by lia. }
  rewrite Hf. cbn [filter]. rewrite snoc_last__step_direct_sub.
  destruct (Z.eqb ((x - d * Zlength path) mod n) s); reflexivity.
Qed.
Lemma tally_update_read__step_direct_sub : forall (l : list Z) k j v,
  0 <= k < Zlength l -> 0 <= j < Zlength l ->
  Znth j (replace_Znth k v l) 0 = if Z.eq_dec k j then v else Znth j l 0.
Proof.
  intros; destruct (Z.eq_dec k j) as [->|?];
    [apply Znth_replace_Znth_Same|apply Znth_replace_Znth_Diff]; lia.
Qed.
Lemma score_cell_update__step_direct_sub : forall n path x d l j,
  0 < n -> Zlength l = n -> 0 <= j < n ->
  (forall i, 0 <= i < n -> Znth i l 0 = shift_score n path d i) ->
  let k := (x - d * Zlength path) mod n in
  Znth j (replace_Znth k (Znth k l 0 + 1) l) 0 = shift_score n (path ++ [x]) d j.
Proof.
  intros n path x d l j Hn Hl Hj Hread. cbn zeta.
  set (k := (x - d * Zlength path) mod n).
  assert (Hk : 0 <= k < n) by (unfold k; apply Z.mod_pos_bound; lia).
  rewrite tally_update_read__step_direct_sub by lia.
  rewrite shift_score_snoc__step_direct_sub. fold k. rewrite <- (Hread j Hj).
  destruct (Z.eq_dec k j) as [->|Hne].
  - now rewrite Z.eqb_refl.
  - replace (Z.eqb k j) with false by (symmetry; apply Z.eqb_neq; exact Hne). lia.
Qed.
Lemma tallies_snoc__step_direct_sub : forall n path seen f b old x kf kb result,
  ReseatingTallies n path seen f b old ->
  0 < n -> 0 <= x < n -> Znth x seen 0 = 0 ->
  Zlength seen = n -> Zlength f = n -> Zlength b = n ->
  kf = (x - 1 * Zlength path) mod n ->
  kb = (x - (-1) * Zlength path) mod n ->
  result = Z.max old (Z.max (Znth kf f 0 + 1) (Znth kb b 0 + 1)) ->
  ReseatingTallies n (path ++ [x]) (replace_Znth x 1 seen)
    (replace_Znth kf (Znth kf f 0 + 1) f) (replace_Znth kb (Znth kb b 0 + 1) b) result.
Proof.
  intros n path seen f b old x kf kb result (Hcell & Hmax) Hn Hx Hzero Hs Hlf Hlb Hkf Hkb ->.
  assert (Hrf : forall j, 0 <= j < n -> Znth j f 0 = shift_score n path 1 j)
    by (intros; specialize (Hcell j H); tauto).
  assert (Hrb : forall j, 0 <= j < n -> Znth j b 0 = shift_score n path (-1) j)
    by (intros; specialize (Hcell j H); tauto).
  assert (Hfk : 0 <= kf < n) by (rewrite Hkf; apply Z.mod_pos_bound; lia).
  assert (Hbk : 0 <= kb < n) by (rewrite Hkb; apply Z.mod_pos_bound; lia).
  assert (Hnf : forall j, 0 <= j < n -> Znth j
    (replace_Znth kf (Znth kf f 0 + 1) f) 0 = shift_score n (path ++ [x]) 1 j)
    by (intros; rewrite Hkf; apply score_cell_update__step_direct_sub; assumption).
  assert (Hnb : forall j, 0 <= j < n -> Znth j
    (replace_Znth kb (Znth kb b 0 + 1) b) 0 = shift_score n (path ++ [x]) (-1) j)
    by (intros; rewrite Hkb; apply score_cell_update__step_direct_sub; assumption).
  split.
  - intros j Hj. rewrite (Hnf j Hj), (Hnb j Hj).
    rewrite tally_update_read__step_direct_sub by lia.
    rewrite in_app_iff. simpl. destruct (Z.eq_dec x j) as [->|Hne].
    + intuition discriminate.
    + specialize (Hcell j Hj). intuition congruence.
  - unfold max_value_of_subset, max_object_of_subset in *.
    destruct Hmax as [[d0 j0] [[[Hd0 Hj0] Hub] Heq]]; simpl in *.
    assert (Hbound : forall d j, (d = 1 \/ d = -1) -> 0 <= j < n ->
                      shift_score n (path ++ [x]) d j <=
                      Z.max old (Z.max (Znth kf f 0 + 1) (Znth kb b 0 + 1))).
    { intros d j Hd Hj. destruct Hd as [-> | ->].
      - rewrite <- (Hnf j Hj), tally_update_read__step_direct_sub by lia.
        destruct (Z.eq_dec kf j); [lia|].
        specialize (Hub (1,j) ltac:(split; [left; reflexivity|exact Hj])). simpl in Hub.
        rewrite <- (Hrf j Hj) in Hub. lia.
      - rewrite <- (Hnb j Hj), tally_update_read__step_direct_sub by lia.
        destruct (Z.eq_dec kb j); [lia|].
        specialize (Hub (-1,j) ltac:(split; [right; reflexivity|exact Hj])). simpl in Hub.
        rewrite <- (Hrb j Hj) in Hub. lia. }
    assert (Hfnew : shift_score n (path ++ [x]) 1 kf = Znth kf f 0 + 1)
      by (rewrite <- (Hnf kf Hfk), Znth_replace_Znth_Same by lia; reflexivity).
    assert (Hbnew : shift_score n (path ++ [x]) (-1) kb = Znth kb b 0 + 1)
      by (rewrite <- (Hnb kb Hbk), Znth_replace_Znth_Same by lia; reflexivity).
    assert (Hatt : exists d j, (d = 1 \/ d = -1) /\ 0 <= j < n /\
         shift_score n (path ++ [x]) d j =
         Z.max old (Z.max (Znth kf f 0 + 1) (Znth kb b 0 + 1))).
    { destruct (Z_le_gt_dec old (Z.max (Znth kf f 0 + 1) (Znth kb b 0 + 1))) as [Ho|Ho].
      - destruct (Z_le_gt_dec (Znth kf f 0 + 1) (Znth kb b 0 + 1)).
        + exists (-1), kb. intuition lia.
        + exists 1, kf. intuition lia.
      - exists d0, j0. repeat split; try tauto; try lia.
        pose proof (Hbound d0 j0 Hd0 Hj0) as Hup.
        rewrite shift_score_snoc__step_direct_sub, Heq in Hup |- *.
        rewrite Z.max_l in Hup |- * by lia.
        destruct (Z.eqb ((x - d0 * Zlength path) mod n) j0); lia. }
    destruct Hatt as (d & j & Hd & Hj & Hscore).
    exists (d,j). simpl. split; [|exact Hscore].
    split; [split; [exact Hd|exact Hj]|].
    intros [d' j'] [Hd' Hj']; simpl in *.
    rewrite Hscore. apply Hbound; assumption.
Qed.
Lemma nth_snoc_old__step_add_direct : forall (l : list Z) x i,
  0 <= i < Zlength l -> Znth i (l ++ [x]) 0 = Znth i l 0.
Proof.
  intros. unfold Znth. rewrite app_nth1; [reflexivity|].
  apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. rewrite Zlength_correct in H. lia.
Qed.
Lemma nth_snoc_last__step_add_direct : forall (l : list Z) x,
  Znth (Zlength l) (l ++ [x]) 0 = x.
Proof.
  intros. unfold Znth. rewrite Zlength_correct, Nat2Z.id.
  rewrite app_nth2 by lia. now rewrite Nat.sub_diag.
Qed.
Lemma nodup_snoc__step_add_direct : forall (l : list Z) x,
  NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  induction l as [|a l IH]; intros x Hnd Hfresh; simpl.
  - constructor; [simpl; tauto|constructor].
  - inversion Hnd; subst. constructor.
    + rewrite in_app_iff; simpl in *; intuition congruence.
    + apply IH; [assumption|]. intro Hin. apply Hfresh. now right.
Qed.
Lemma cycle_prefix_snoc__step_add_direct : forall rows n path prev v next,
  CyclePrefix rows n path prev v ->
  0 <= v < n -> ~ In v path -> requests_neighbors rows v prev next ->
  CyclePrefix rows n (path ++ [v]) v next.
Proof.
  intros rows n path prev v next [Hnd [Hall [Hz [Hp Hstep]]]] Hv Hfresh Hreq.
  assert (Hlen : Zlength (path ++ [v]) = Zlength path + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. reflexivity. }
  assert (Hnon : 0 <= Zlength path) by apply Zlength_nonneg.
  unfold CyclePrefix. rewrite Hlen.
  split; [now apply nodup_snoc__step_add_direct|].
  split; [apply Forall_app; split; [assumption|constructor; auto; constructor]|].
  split.
  { rewrite nth_snoc_old__step_add_direct by lia. exact Hz. }
  split.
  { rewrite (proj2 (Z.eqb_neq (Zlength path + 1) 0) ltac:(lia)).
    replace (Zlength path + 1 - 1) with (Zlength path) by lia.
    symmetry. apply nth_snoc_last__step_add_direct. }
  intros i Hi.
  destruct (Z.eq_dec i (Zlength path)) as [->|Hneq].
  - rewrite nth_snoc_last__step_add_direct.
    replace (Zlength path + 1) with (Zlength (path ++ [v])) by lia.
    rewrite nth_snoc_last__step_add_direct.
    destruct (Z.eqb (Zlength path) 0) eqn:He; try rewrite He in Hp.
    + now subst prev.
    + rewrite nth_snoc_old__step_add_direct by (apply Z.eqb_neq in He; lia).
      now subst prev.
  - assert (Hiold : 0 <= i < Zlength path) by lia.
    specialize (Hstep i Hiold).
    rewrite (nth_snoc_old__step_add_direct path v i) by lia.
    rewrite (nth_snoc_old__step_add_direct (path ++ [v]) next (i+1)) by lia.
    destruct (Z.eqb i 0) eqn:He; try rewrite He in Hstep.
    + exact Hstep.
    + rewrite nth_snoc_old__step_add_direct by (apply Z.eqb_neq in He; lia).
      exact Hstep.
Qed.
Lemma shift_score_snoc__step_add_direct : forall n path v d j,
  shift_score n (path ++ [v]) d j =
  shift_score n path d j +
  (if Z.eqb ((v - d * Zlength path) mod n) j then 1 else 0).
Proof.
  intros. unfold shift_score.
  assert (Hlen : Zlength (path ++ [v]) = Zlength path + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. reflexivity. }
  assert (Hnon : 0 <= Zlength path) by apply Zlength_nonneg.
  assert (Hrange : Zrange 0 (Zlength path + 1) = Zrange 0 (Zlength path) ++ [Zlength path]).
  { unfold Zrange. rewrite !Z.sub_0_r.
    rewrite Z2Nat.inj_add by lia. rewrite Zrange_aux_app.
    rewrite Z2Nat.id by lia. now rewrite Z.add_0_l. }
  rewrite Hlen, Hrange, filter_app, Zlength_app.
  f_equal.
  - f_equal. apply filter_ext_in. intros i Hi.
    apply In_Zrange in Hi. now rewrite nth_snoc_old__step_add_direct by lia.
  - cbn [filter]. rewrite nth_snoc_last__step_add_direct.
    destruct Z.eqb; reflexivity.
Qed.
Lemma length_update__step_add_direct : forall (l : list Z) i x,
  Zlength (replace_Znth i x l) = Zlength l.
Proof.
  intros. rewrite !Zlength_correct. unfold replace_Znth. f_equal.
  generalize (Z.to_nat i). clear i. induction l as [|a l IH]; intros [|k]; simpl; auto.
Qed.
Lemma updated_bounds__step_add_direct : forall n k (xs : list Z) i j,
  Zlength xs = n -> 0 <= i < n -> 0 <= j < n ->
  (forall t, 0 <= t < n -> 0 <= Znth t xs 0 <= k) ->
  0 <= Znth j (replace_Znth i (Znth i xs 0 + 1) xs) 0 <= k + 1.
Proof.
  intros n k xs i j Hlen Hi Hj Hb. specialize (Hb j Hj).
  destruct (Z.eq_dec i j) as [->|Hneq].
  - rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. lia.
Qed.
Lemma tally_at_snoc__step_add_direct : forall n path v d bin (xs : list Z) j,
  Zlength xs = n -> 0 <= bin < n -> 0 <= j < n ->
  bin = ((v - d * Zlength path) mod n) ->
  Znth j xs 0 = shift_score n path d j ->
  Znth j (replace_Znth bin (Znth bin xs 0 + 1) xs) 0 =
  shift_score n (path ++ [v]) d j.
Proof.
  intros n path v d bin xs j Hlen Hbin Hj Hmod Hvalue.
  rewrite shift_score_snoc__step_add_direct, <- Hmod.
  destruct (Z.eq_dec bin j) as [->|Hneq].
  - rewrite Znth_replace_Znth_Same by lia. rewrite Hvalue, Z.eqb_refl. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    rewrite (proj2 (Z.eqb_neq _ _) Hneq), Z.add_0_r. exact Hvalue.
Qed.
Lemma tallies_snoc__step_add_direct :
  forall n path v seen forward backward best f b result,
  ReseatingTallies n path seen forward backward best ->
  ~ In v path ->
  Zlength seen = n -> Zlength forward = n -> Zlength backward = n ->
  0 <= v < n -> 0 <= f < n -> 0 <= b < n ->
  f = ((v - 1 * Zlength path) mod n) ->
  b = ((v - (-1) * Zlength path) mod n) ->
  result = Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1)) ->
  ReseatingTallies n (path ++ [v]) (replace_Znth v 1 seen)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward) result.
Proof.
  intros n path v seen forward backward best f b result [Hcells Hmax]
    Hfresh Hseen Hforward Hbackward Hv Hf Hb Hfm Hbm Hresult.
  destruct Hmax as [[d0 j0] [[Hdom Hmax] Hbest]].
  change ((d0 = 1 \/ d0 = -1) /\ 0 <= j0 < n) in Hdom.
  change (shift_score n path d0 j0 = best) in Hbest.
  assert (Hupper : forall d j, (d = 1 \/ d = -1) -> 0 <= j < n ->
    shift_score n path d j <= best).
  { intros d j Hd Hj. rewrite <- Hbest.
    exact (Hmax (d,j) (conj Hd Hj)). }
  set (sf := Znth f forward 0 + 1) in *.
  set (sb := Znth b backward 0 + 1) in *.
  assert (Hforwardbin : shift_score n (path ++ [v]) 1 f = sf).
  { rewrite shift_score_snoc__step_add_direct, <- Hfm, Z.eqb_refl.
    unfold sf. destruct (Hcells f Hf) as [_ [_ [H _]]]. now rewrite H. }
  assert (Hbackwardbin : shift_score n (path ++ [v]) (-1) b = sb).
  { rewrite shift_score_snoc__step_add_direct, <- Hbm, Z.eqb_refl.
    unfold sb. destruct (Hcells b Hb) as [_ [_ [_ H]]]. now rewrite H. }
  assert (Hnewupper : forall d j, (d = 1 \/ d = -1) -> 0 <= j < n ->
    shift_score n (path ++ [v]) d j <= result).
  { intros d j [Hd | Hd] Hj; subst d.
    - destruct (Z.eq_dec f j) as [<-|Hneq].
      + rewrite Hforwardbin. lia.
      + rewrite shift_score_snoc__step_add_direct, <- Hfm,
          (proj2 (Z.eqb_neq _ _) Hneq), Z.add_0_r.
        pose proof (Hupper 1 j (or_introl eq_refl) Hj). lia.
    - destruct (Z.eq_dec b j) as [<-|Hneq].
      + rewrite Hbackwardbin. lia.
      + rewrite shift_score_snoc__step_add_direct, <- Hbm,
          (proj2 (Z.eqb_neq _ _) Hneq), Z.add_0_r.
        pose proof (Hupper (-1) j (or_intror eq_refl) Hj). lia. }
  assert (Holdmono : best <= shift_score n (path ++ [v]) d0 j0).
  { rewrite shift_score_snoc__step_add_direct, Hbest.
    destruct (Z.eqb ((v - d0 * Zlength path) mod n) j0); lia. }
  split.
  - intros j Hj. destruct (Hcells j Hj) as [Hone [Hzero [Hfw Hbw]]].
    split; [|split; [|split]].
    + rewrite in_app_iff. simpl.
      destruct (Z.eq_dec v j) as [->|Hneq].
      * rewrite Znth_replace_Znth_Same by lia. tauto.
      * rewrite Znth_replace_Znth_Diff by lia. tauto.
    + rewrite in_app_iff. simpl.
      destruct (Z.eq_dec v j) as [->|Hneq].
      * rewrite Znth_replace_Znth_Same by lia. intuition congruence.
      * rewrite Znth_replace_Znth_Diff by lia. tauto.
    + unfold sf. eapply tally_at_snoc__step_add_direct; eassumption.
    + unfold sb. eapply tally_at_snoc__step_add_direct; eassumption.
  - assert (Hattain : exists d j, (d = 1 \/ d = -1) /\ 0 <= j < n /\
      shift_score n (path ++ [v]) d j = result).
    { destruct (Z_le_gt_dec sf sb) as [Hfs|Hfs];
        [destruct (Z_le_gt_dec best sb) as [Hwin|Hwin]
        |destruct (Z_le_gt_dec best sf) as [Hwin|Hwin]].
      - exists (-1), b. split; [now right|]. split; [exact Hb|].
        rewrite Hbackwardbin. lia.
      - exists d0, j0. split; [exact (proj1 Hdom)|]. split; [exact (proj2 Hdom)|].
        pose proof (Hnewupper d0 j0 (proj1 Hdom) (proj2 Hdom)) as Hup.
        lia.
      - exists 1, f. split; [now left|]. split; [exact Hf|].
        rewrite Hforwardbin. lia.
      - exists d0, j0. split; [exact (proj1 Hdom)|]. split; [exact (proj2 Hdom)|].
        pose proof (Hnewupper d0 j0 (proj1 Hdom) (proj2 Hdom)) as Hup.
        lia. }
    destruct Hattain as [d [j [Hd [Hj Heq]]]].
    exists (d,j). split; [split; [exact (conj Hd Hj)|]|exact Heq].
    intros [d' j'] [Hd' Hj']. cbn in *. rewrite Heq.
    apply Hnewupper; assumption.
Qed.
Lemma nth_snoc_old__step_direct_direct : forall (path : list Z) x i,
  0 <= i < Zlength path ->
  Znth i (path ++ [x]) 0 = Znth i path 0.
Proof.
  intros path x i Hi. now apply app_Znth1.
Qed.
Lemma nth_snoc_last__step_direct_direct : forall (path : list Z) x,
  Znth (Zlength path) (path ++ [x]) 0 = x.
Proof.
  intros path x. rewrite app_Znth2 by lia. replace (Zlength path - Zlength path) with 0 by lia. reflexivity.
Qed.
Lemma nodup_snoc__step_direct_direct : forall (path : list Z) x,
  NoDup path -> ~ In x path -> NoDup (path ++ [x]).
Proof.
  intros path x Hnd. induction Hnd as [|a path Hnot Hnd IH]; intros Hx; simpl.
  - constructor; [simpl; tauto | constructor].
  - constructor.
    + rewrite in_app_iff. simpl in *. intuition congruence.
    + apply IH. simpl in Hx. tauto.
Qed.
Lemma cycle_prefix_snoc__step_direct_direct : forall rows n path prev x next,
  CyclePrefix rows n path prev x -> 0 <= x < n -> ~ In x path ->
  requests_neighbors rows x prev next ->
  CyclePrefix rows n (path ++ [x]) x next.
Proof.
  intros rows n path prev x next [Hnd [Hrange [Hstart [Hprev Hedges]]]] Hx Hnew Hedge.
  pose proof (Zlength_nonneg path) as Hlen.
  assert (Hs : Zlength (path ++ [x]) = Zlength path + 1).
  { rewrite Zlength_app_cons. lia. }
  unfold CyclePrefix. fold (Zlength (path ++ [x])).
  split; [now apply nodup_snoc__step_direct_direct |].
  split; [apply Forall_app; split; [exact Hrange | constructor; [exact Hx | constructor]] |].
  split.
  - rewrite nth_snoc_old__step_direct_direct by lia. exact Hstart.
  - rewrite Hs. assert ((Zlength path + 1 =? 0) = false) as Hnonzero by (apply Z.eqb_neq; lia). rewrite Hnonzero.
    replace (Zlength path + 1 - 1) with (Zlength path) by lia.
    rewrite nth_snoc_last__step_direct_direct. split; [reflexivity |].
    intros i Hi. destruct (Z.eq_dec i (Zlength path)) as [-> | Hne].
    + rewrite nth_snoc_last__step_direct_direct.
      rewrite Hprev in Hedge.
      assert (He : Znth (Zlength path + 1) ((path ++ [x]) ++ [next]) 0 = next).
      { rewrite <- Hs. apply nth_snoc_last__step_direct_direct. }
      rewrite He.
      destruct (Z.eqb (Zlength path) 0) eqn:Hz; [exact Hedge |].
      rewrite nth_snoc_old__step_direct_direct by (apply Z.eqb_neq in Hz; lia).
      exact Hedge.
    + rewrite nth_snoc_old__step_direct_direct by lia.
      rewrite nth_snoc_old__step_direct_direct with (path := path ++ [x]) by lia.
      destruct (Z.eqb i 0) eqn:Hi0.
      * specialize (Hedges i ltac:(lia)). rewrite Hi0 in Hedges. exact Hedges.
      * rewrite nth_snoc_old__step_direct_direct by (apply Z.eqb_neq in Hi0; lia).
        specialize (Hedges i ltac:(lia)). rewrite Hi0 in Hedges. exact Hedges.
Qed.
Lemma range_snoc__step_direct_direct : forall k,
  0 <= k -> Zrange 0 (k + 1) = Zrange 0 k ++ [k].
Proof.
  intros k Hk. unfold Zrange. rewrite !Z.sub_0_r.
  replace (Z.to_nat (k + 1)) with (Z.to_nat k + 1)%nat by lia.
  rewrite Zrange_aux_app, Z2Nat.id by lia. reflexivity.
Qed.
Lemma shift_score_snoc__step_direct_direct : forall n path x d j,
  shift_score n (path ++ [x]) d j =
    shift_score n path d j + (if Z.eqb ((x - d * Zlength path) mod n) j then 1 else 0).
Proof.
  intros n path x d j. unfold shift_score.
  rewrite Zlength_app_cons.

  rewrite range_snoc__step_direct_direct by apply Zlength_nonneg.
  rewrite filter_app, Zlength_app.
  assert (Hfilter :
    filter (fun i => Z.eqb ((Znth i (path ++ [x]) 0 - d * i) mod n) j)
       (Zrange 0 (Zlength path)) =
    filter (fun i => Z.eqb ((Znth i path 0 - d * i) mod n) j)
       (Zrange 0 (Zlength path))).
  { apply filter_ext_in. intros i Hi. apply In_Zrange in Hi.
    rewrite nth_snoc_old__step_direct_direct by exact Hi. reflexivity. }
  rewrite Hfilter. simpl filter. rewrite nth_snoc_last__step_direct_direct.
  destruct (Z.eqb _ _); reflexivity.
Qed.
Lemma updated_tally__step_direct_direct : forall (table : list Z) i j,
  0 <= i < Zlength table -> 0 <= j < Zlength table ->
  Znth j (replace_Znth i (Znth i table 0 + 1) table) 0 =
  Znth j table 0 + (if Z.eqb i j then 1 else 0).
Proof.
  intros table i j Hi Hj. destruct (Z.eq_dec i j) as [-> | Hne].
  - rewrite Z.eqb_refl, Znth_replace_Znth_Same by lia. reflexivity.
  - assert (Z.eqb i j = false) as He by (apply Z.eqb_neq; exact Hne).
    rewrite He, Znth_replace_Znth_Diff by lia. lia.
Qed.
Lemma updated_bound__step_direct_direct : forall table n pos i,
  Zlength table = n -> 0 <= i < n ->
  (forall j, 0 <= j < n -> 0 <= Znth j table 0 <= pos) ->
  forall j, 0 <= j < n ->
  0 <= Znth j (replace_Znth i (Znth i table 0 + 1) table) 0 <= pos + 1.
Proof.
  intros table n pos i Hlength Hi Hbounds j Hj.
  rewrite updated_tally__step_direct_direct by lia.
  specialize (Hbounds j Hj). destruct (Z.eqb i j); lia.
Qed.
Lemma max_three_attained__step_direct_direct : forall n path x best a b result,
  0 <= a < n -> 0 <= b < n ->
  a = (x - 1 * Zlength path) mod n ->
  b = (x - (-1) * Zlength path) mod n ->
  max_value_of_subset Z.le
    (fun ds : Z * Z => (fst ds = 1 \/ fst ds = -1) /\ 0 <= snd ds < n)
    (fun ds => shift_score n path (fst ds) (snd ds)) best ->
  let f := shift_score n path 1 a + 1 in
  let g := shift_score n path (-1) b + 1 in
  best <= result -> f <= result -> g <= result ->
  (result = best \/ result = f \/ result = g) ->
  max_value_of_subset Z.le
    (fun ds : Z * Z => (fst ds = 1 \/ fst ds = -1) /\ 0 <= snd ds < n)
    (fun ds => shift_score n (path ++ [x]) (fst ds) (snd ds)) result.
Proof.
  intros n path x best a b result Ha Hb Hra Hrb [[d j] [[Hvalid Hupper] Heq]].
  cbn in Hvalid, Heq. intros f g Hbest Hf Hg Hchoice.
  assert (Hupper' : forall d' j',
    (d' = 1 \/ d' = -1) -> 0 <= j' < n -> shift_score n path d' j' <= best).
  { intros d' j' Hd Hj. rewrite <- Heq. exact (Hupper (d', j') (conj Hd Hj)). }
  assert (Hnew : forall d' j',
    (d' = 1 \/ d' = -1) -> 0 <= j' < n ->
    shift_score n (path ++ [x]) d' j' <= result).
  { intros d' j' [-> | ->] Hj;
      rewrite shift_score_snoc__step_direct_direct; [rewrite <- Hra | rewrite <- Hrb];
      destruct (Z.eqb _ j') eqn:Hhit.
    - apply Z.eqb_eq in Hhit. subst j'. exact Hf.
    - specialize (Hupper' 1 j' ltac:(auto) Hj). lia.
    - apply Z.eqb_eq in Hhit. subst j'. exact Hg.
    - specialize (Hupper' (-1) j' ltac:(auto) Hj). lia. }
  assert (Hfvalue : shift_score n (path ++ [x]) 1 a = f).
  { rewrite shift_score_snoc__step_direct_direct, <- Hra, Z.eqb_refl. reflexivity. }
  assert (Hgvalue : shift_score n (path ++ [x]) (-1) b = g).
  { rewrite shift_score_snoc__step_direct_direct, <- Hrb, Z.eqb_refl. reflexivity. }
  assert (Hwitness : exists d' j', ((d' = 1 \/ d' = -1) /\ 0 <= j' < n) /\
      shift_score n (path ++ [x]) d' j' = result).
  { destruct Hchoice as [Hsame | [Hsame | Hsame]].
    - exists d, j. split; [exact Hvalid |].
      rewrite shift_score_snoc__step_direct_direct, Heq.
      specialize (Hnew d j (proj1 Hvalid) (proj2 Hvalid)).
      rewrite shift_score_snoc__step_direct_direct, Heq in Hnew.
      destruct (Z.eqb _ _); lia.
    - exists 1, a. repeat split; try tauto. lia.
    - exists (-1), b. repeat split; try tauto. lia. }
  destruct Hwitness as [d' [j' [Hd' Hval]]].
  exists (d', j'). split; [split | exact Hval].
  - exact Hd'.
  - intros [k l] [Hk Hl]. cbn in *. rewrite Hval. now apply Hnew.
Qed.
Lemma tallies_snoc__step_direct_direct : forall n path seen forward backward best x a b result,
  ReseatingTallies n path seen forward backward best ->
  Zlength seen = n -> Zlength forward = n -> Zlength backward = n ->
  0 <= x < n -> ~ In x path ->
  0 <= a < n -> 0 <= b < n ->
  a = (x - 1 * Zlength path) mod n ->
  b = (x - (-1) * Zlength path) mod n ->
  let f := Znth a forward 0 + 1 in
  let g := Znth b backward 0 + 1 in
  best <= result -> f <= result -> g <= result ->
  (result = best \/ result = f \/ result = g) ->
  ReseatingTallies n (path ++ [x]) (replace_Znth x 1 seen)
    (replace_Znth a f forward) (replace_Znth b g backward) result.
Proof.
  intros n path seen forward backward best x a b result [Ht Hmax]
    HlenS HlenF HlenB Hx Habsent Ha Hb Hra Hrb f g Hbest Hf Hg Hchoice.
  split.
  - intros j Hj. destruct (Ht j Hj) as [Hone [Hzero [Hforw Hback]]].
    assert (HS : (Znth j (replace_Znth x 1 seen) 0 = 1 <-> In j (path ++ [x])) /\
                 (Znth j (replace_Znth x 1 seen) 0 = 0 <-> ~ In j (path ++ [x]))).
    { rewrite in_app_iff. simpl In.
      destruct (Z.eq_dec x j) as [-> | Hne].
      - rewrite Znth_replace_Znth_Same by lia. intuition discriminate.
      - rewrite Znth_replace_Znth_Diff by lia. tauto. }
    destruct HS as [HS1 HS0]. split; [exact HS1|]. split; [exact HS0|]. split;
      unfold f, g; rewrite updated_tally__step_direct_direct by lia;
      rewrite shift_score_snoc__step_direct_direct;
      [rewrite <- Hra, Hforw | rewrite <- Hrb, Hback]; reflexivity.
  - apply (max_three_attained__step_direct_direct n path x best a b result Ha Hb Hra Hrb Hmax Hbest).
    + intros. destruct (Ht a Ha) as [_ [_ [H _]]]. unfold f in Hf. lia.
    + intros. destruct (Ht b Hb) as [_ [_ [_ H]]]. unfold g in Hg. lia.
    + intros. destruct (Ht a Ha) as [_ [_ [HF _]]].
      destruct (Ht b Hb) as [_ [_ [_ HB]]]. unfold f, g in Hchoice.
      destruct Hchoice as [? | [? | ?]]; [left | right; left | right; right]; lia.
Qed.
