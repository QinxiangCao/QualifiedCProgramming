From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* Flattened x,y,p,q input; adjacency permits either endpoint order. *)
Definition SeatValidPairs (m n d : Z) (ps : list Z) : Prop :=
  Zlength ps = 4*d /\
  forall t, 0 <= t < d ->
    1 <= Znth (4*t) ps 0 <= m /\
    1 <= Znth (4*t+1) ps 0 <= n /\
    1 <= Znth (4*t+2) ps 0 <= m /\
    1 <= Znth (4*t+3) ps 0 <= n /\
    ((Znth (4*t) ps 0 = Znth (4*t+2) ps 0 /\
      (Znth (4*t+1) ps 0 + 1 = Znth (4*t+3) ps 0 \/
       Znth (4*t+3) ps 0 + 1 = Znth (4*t+1) ps 0)) \/
     (Znth (4*t+1) ps 0 = Znth (4*t+3) ps 0 /\
      (Znth (4*t) ps 0 + 1 = Znth (4*t+2) ps 0 \/
       Znth (4*t+2) ps 0 + 1 = Znth (4*t) ps 0))).

Definition SeatRowCount (pairs : list Z) (upto cut : Z) : Z :=
  Sum.sum (fun t => 0 <= t < upto)
    (fun t => if (negb (Z.eqb (Znth (4*t) pairs 0) (Znth (4*t+2) pairs 0)) &&
       Z.eqb (Z.min (Znth (4*t) pairs 0) (Znth (4*t+2) pairs 0) - 1) cut)%bool
       then 1 else 0).

Definition SeatColCount (pairs : list Z) (upto cut : Z) : Z :=
  Sum.sum (fun t => 0 <= t < upto)
    (fun t => if (Z.eqb (Znth (4*t) pairs 0) (Znth (4*t+2) pairs 0) &&
       Z.eqb (Z.min (Znth (4*t+1) pairs 0) (Znth (4*t+3) pairs 0) - 1) cut)%bool
       then 1 else 0).

Definition SeatRank (scores : list Z) (cut upto : Z) : Z :=
  Sum.sum (fun t => 0 <= t < upto)
    (fun t => if (Z.gtb (Znth t scores 0) (Znth cut scores 0) ||
       (Z.eqb (Znth t scores 0) (Znth cut scores 0) && Z.ltb t cut))%bool
       then 1 else 0).

Definition SeatCutCard (n : Z) (cuts : Z -> Prop) : Z :=
  Sum.sum (fun i => 0 <= i < n /\ cuts i) (fun _ => 1).

(* A candidate set selects exactly k of the n available cuts. *)
Definition SeatLegalCuts (n k : Z) (cuts : Z -> Prop) : Prop :=
  (forall i, cuts i -> 0 <= i < n) /\ SeatCutCard n cuts = k.

(* Integer flags encode the two output selection sets. *)
Definition SeatHorizontal (flags : list Z) (cut : Z) : Prop :=
  Znth cut flags 0 = 1.

Definition SeatVertical (flags : list Z) (cut : Z) : Prop :=
  Znth cut flags 0 = 1.

Definition SeatCutWeight (scores : list Z) (cuts : Z -> Prop) : Z :=
  Sum.sum (fun i => 0 <= i < Zlength scores /\ cuts i)
    (fun i => Znth i scores 0).

Definition SeatBestCuts (scores : list Z) (k : Z) (flags : list Z) : Prop :=
  Zlength flags = Zlength scores /\
  Forall (fun f => f = 0 \/ f = 1) flags /\ ListLib.sum flags = k /\
  max_value_of_subset Z.le
    (SeatLegalCuts (Zlength scores) k)
    (SeatCutWeight scores)
    (SeatCutWeight scores (fun i => Znth i flags 0 = 1)).

Definition SeatSeparated (pairs : list Z) (d : Z)
    (horizontal vertical : Z -> Prop) : Z :=
  Sum.sum (fun t => 0 <= t < d)
    (fun t =>
       if Z.eqb (Znth (4*t) pairs 0) (Znth (4*t+2) pairs 0)
       then if prop_dec (vertical
          (Z.min (Znth (4*t+1) pairs 0) (Znth (4*t+3) pairs 0) - 1)) then 1 else 0
       else if prop_dec (horizontal
          (Z.min (Znth (4*t) pairs 0) (Znth (4*t+2) pairs 0) - 1)) then 1 else 0).

Definition SeatSpec (m n k l d : Z) (pairs hs vs : list Z) : Prop :=
  Zlength hs = m-1 /\ Zlength vs = n-1 /\
  Forall (fun f => f = 0 \/ f = 1) hs /\
  Forall (fun f => f = 0 \/ f = 1) vs /\
  ListLib.sum hs = k /\ ListLib.sum vs = l /\
  max_value_of_subset Z.le
    (* Horizontal/vertical SeatLegalCuts, retaining the established conjunction order. *)
    (fun cuts : (Z -> Prop) * (Z -> Prop) =>
      (forall i, fst cuts i -> 0 <= i < m-1) /\
      (forall i, snd cuts i -> 0 <= i < n-1) /\
      SeatCutCard (m-1) (fst cuts) = k /\
      SeatCutCard (n-1) (snd cuts) = l)
    (fun cuts => SeatSeparated pairs d (fst cuts) (snd cuts))
    (SeatSeparated pairs d (SeatHorizontal hs) (SeatVertical vs)).

From Stdlib Require Import Lia.
From Stdlib Require Import Lia Bool.
From Stdlib Require Import Lia Bool Sorting.Permutation.
Lemma seat_count_succ__histogram_step : forall (f : Z -> Z) i,
  0 <= i ->
  Sum.sum (fun t => 0 <= t < i+1) f =
  Sum.sum (fun t => 0 <= t < i) f + f i.
Proof.
  intros. apply sum_Z_range_extend_right. assumption.
Qed.
Lemma seat_replace_histogram__histogram_step : forall (xs : list Z) N c i,
  Zlength xs = N -> 0 <= c < N ->
  (forall t, 0 <= t < N -> 0 <= Znth t xs 0 <= i) ->
  forall t, 0 <= t < N ->
  Znth t (replace_Znth c (Znth c xs 0+1) xs) 0 =
    Znth t xs 0 + (if Z.eqb c t then 1 else 0) /\
  0 <= Znth t (replace_Znth c (Znth c xs 0+1) xs) 0 <= i+1.
Proof.
  intros xs N c i Hlen Hc Hbounds t Ht.
  destruct (Z.eq_dec c t) as [Heq|Hneq].
  - subst t. rewrite Znth_replace_Znth_Same by lia.
    rewrite Z.eqb_refl. specialize (Hbounds c Hc). split; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    rewrite (proj2 (Z.eqb_neq c t) Hneq). specialize (Hbounds t Ht). split; lia.
Qed.
Lemma seat_fold_add__solve_result (xs : list Z) (f g : Z -> Z) :
 fold_right (fun i z => f i + g i + z) 0 xs =
 fold_right (fun i z => f i + z) 0 xs + fold_right (fun i z => g i + z) 0 xs.
Proof. induction xs; simpl; [lia|rewrite IHxs; lia]. Qed.
Lemma seat_sum_swap__solve_result (P Q : Z -> Prop) {FP : @Finite Z P} {FQ : @Finite Z Q} (f : Z -> Z -> Z) :
 Sum.sum P (fun i => Sum.sum Q (fun j => f i j)) =
 Sum.sum Q (fun j => Sum.sum P (fun i => f i j)).
Proof.
 unfold Sum.sum. induction (@enum Z P FP) as [|i xs IH].
 - simpl. induction (@enum Z Q FQ); simpl; lia.
 - simpl. rewrite IH. rewrite seat_fold_add__solve_result. reflexivity.
Qed.
Lemma seat_delta_absent__solve_result (xs : list Z) a :
 ~ In a xs -> fold_right (fun i z => (if Z.eqb a i then 1 else 0) + z) 0 xs = 0.
Proof.
 induction xs as [|x xs IH]; simpl; intros H; [reflexivity|].
 destruct (Z.eqb a x) eqn:E.
 - apply Z.eqb_eq in E. subst. exfalso. apply H. auto.
 - rewrite IH; [lia|tauto].
Qed.
Lemma seat_delta_present__solve_result (xs : list Z) a :
 NoDup xs -> In a xs -> fold_right (fun i z => (if Z.eqb a i then 1 else 0) + z) 0 xs = 1.
Proof.
 induction xs as [|x xs IH]; simpl; intros ND Hin; [contradiction|].
 inversion ND as [|? ? Hout Hnd]; subst.
 destruct (Z.eqb a x) eqn:E.
 - apply Z.eqb_eq in E. subst. rewrite seat_delta_absent__solve_result by exact Hout. lia.
 - rewrite IH; [lia|exact Hnd|]. destruct Hin; [subst; rewrite Z.eqb_refl in E; discriminate|assumption].
Qed.
Lemma seat_sum_delta__solve_result (P : Z -> Prop) {FP : @Finite Z P} a :
 Sum.sum P (fun i => if Z.eqb a i then 1 else 0) = if prop_dec (P a) then 1 else 0.
Proof.
 destruct (prop_dec (P a)) as [Ha|Ha]; unfold Sum.sum.
 - apply seat_delta_present__solve_result; [apply enum_nodup|apply enum_ok; exact Ha].
 - apply seat_delta_absent__solve_result. intro Hin. apply Ha. apply enum_ok. exact Hin.
Qed.
Lemma seat_hist_weight__solve_result N d (b : Z -> bool) (a : Z -> Z) (cuts : Z -> Prop) :
 (forall t, 0 <= t < d -> b t = true -> 0 <= a t < N) ->
 Sum.sum (fun i => 0 <= i < N /\ cuts i)
   (fun i => Sum.sum (fun t => 0 <= t < d) (fun t => if (b t && Z.eqb (a t) i)%bool then 1 else 0)) =
 Sum.sum (fun t => 0 <= t < d) (fun t => if b t then if prop_dec (cuts (a t)) then 1 else 0 else 0).
Proof.
 intro Hb. rewrite seat_sum_swap__solve_result. apply Sum.sum_ext. intros t Ht.
 destruct (b t) eqn:E; simpl.
 - rewrite seat_sum_delta__solve_result. specialize (Hb t Ht E).
   destruct (prop_dec (0 <= a t < N /\ cuts (a t))); destruct (prop_dec (cuts (a t))); tauto.
 - apply Sum.sum_zero.
Qed.
Lemma seat_separated_weights__solve_result ps d rs cs h v :
 (forall i, 0 <= i < Zlength rs -> Znth i rs 0 = SeatRowCount ps d i) ->
 (forall i, 0 <= i < Zlength cs -> Znth i cs 0 = SeatColCount ps d i) ->
 (forall t, 0 <= t < d ->
   (Znth (4*t) ps 0 = Znth (4*t+2) ps 0 ->
     0 <= Z.min (Znth (4*t+1) ps 0) (Znth (4*t+3) ps 0) - 1 < Zlength cs) /\
   (Znth (4*t) ps 0 <> Znth (4*t+2) ps 0 ->
     0 <= Z.min (Znth (4*t) ps 0) (Znth (4*t+2) ps 0) - 1 < Zlength rs)) ->
 SeatSeparated ps d h v = SeatCutWeight rs h + SeatCutWeight cs v.
Proof.
 intros Hr Hc Hgeo. unfold SeatCutWeight.
 rewrite (Sum.sum_ext (fun i => 0 <= i < Zlength rs /\ h i) (fun i => Znth i rs 0) (fun i => SeatRowCount ps d i)) by (intros i [Hi _]; apply Hr; exact Hi).
 rewrite (Sum.sum_ext (fun i => 0 <= i < Zlength cs /\ v i) (fun i => Znth i cs 0) (fun i => SeatColCount ps d i)) by (intros i [Hi _]; apply Hc; exact Hi).
 unfold SeatRowCount, SeatColCount.
 rewrite seat_hist_weight__solve_result.
 2: { intros t Ht E. apply Bool.negb_true_iff in E. apply Z.eqb_neq in E. apply (proj2 (Hgeo t Ht)); exact E. }
 rewrite seat_hist_weight__solve_result.
 2: { intros t Ht E. apply Z.eqb_eq in E. apply (proj1 (Hgeo t Ht)); exact E. }
 rewrite <- Sum.sum_add. unfold SeatSeparated. apply Sum.sum_ext. intros t Ht.
 destruct (Z.eqb (Znth (4*t) ps 0) (Znth (4*t+2) ps 0)); simpl;
 destruct (prop_dec (v (Z.min (Znth (4*t+1) ps 0) (Znth (4*t+3) ps 0) - 1)));
 destruct (prop_dec (h (Z.min (Znth (4*t) ps 0) (Znth (4*t+2) ps 0) - 1))); lia.
Qed.
Lemma seat_bestcuts_seatspec__solve_result m n k l d ps rs cs hs vs :
 Zlength rs = m-1 -> Zlength cs = n-1 ->
 (forall i, 0 <= i < Zlength rs -> Znth i rs 0 = SeatRowCount ps d i) ->
 (forall i, 0 <= i < Zlength cs -> Znth i cs 0 = SeatColCount ps d i) ->
 (forall t, 0 <= t < d ->
   (Znth (4*t) ps 0 = Znth (4*t+2) ps 0 ->
     0 <= Z.min (Znth (4*t+1) ps 0) (Znth (4*t+3) ps 0) - 1 < Zlength cs) /\
   (Znth (4*t) ps 0 <> Znth (4*t+2) ps 0 ->
     0 <= Z.min (Znth (4*t) ps 0) (Znth (4*t+2) ps 0) - 1 < Zlength rs)) ->
 SeatBestCuts rs k hs -> SeatBestCuts cs l vs -> SeatSpec m n k l d ps hs vs.
Proof.
 intros Lr Lc Hr Hc Hg [Lh [Bh [Sh Mh]]] [Lv [Bv [Sv Mv]]].
 unfold SeatSpec, SeatHorizontal, SeatVertical. repeat split; try congruence; try assumption.
 unfold max_value_of_subset, max_object_of_subset in *.
 destruct Mh as [a [[Ha Hma] Ea]]. destruct Mv as [b [[Hb Hmb] Eb]].
 exists (a,b). split.
 - split.
   + simpl. destruct Ha as [Ha Hca]. destruct Hb as [Hb Hcb].
     split; [rewrite <- Lr; exact Ha|]. split; [rewrite <- Lc; exact Hb|]. split; [rewrite <- Lr; exact Hca|rewrite <- Lc; exact Hcb].
   + intros [h v] Hhv. simpl in *. destruct Hhv as [Hh [Hv [Hch Hcv]]].
     rewrite (seat_separated_weights__solve_result ps d rs cs h v Hr Hc Hg).
     rewrite (seat_separated_weights__solve_result ps d rs cs a b Hr Hc Hg).
     assert (Ar : (forall i, h i -> 0 <= i < Zlength rs) /\ SeatCutCard (Zlength rs) h = k).
     { rewrite Lr. auto. }
     assert (Ac : (forall i, v i -> 0 <= i < Zlength cs) /\ SeatCutCard (Zlength cs) v = l).
     { rewrite Lc. auto. }
     specialize (Hma h Ar). specialize (Hmb v Ac). lia.
 - simpl. rewrite (seat_separated_weights__solve_result ps d rs cs a b Hr Hc Hg).
   rewrite (seat_separated_weights__solve_result ps d rs cs (fun i => Znth i hs 0 = 1) (fun i => Znth i vs 0 = 1) Hr Hc Hg).
   lia.
Qed.
Lemma SeatRowCount_zero__counting_initialization : forall ps cut,
  SeatRowCount ps 0 cut = 0.
Proof.
  intros. unfold SeatRowCount.
  apply sum_Z_range_empty. apply Z.le_refl.
Qed.
Lemma SeatColCount_zero__counting_initialization : forall ps cut,
  SeatColCount ps 0 cut = 0.
Proof.
  intros. unfold SeatColCount.
  apply sum_Z_range_empty. apply Z.le_refl.
Qed.
Lemma seat_rank_succ__rank_step : forall scores cut j,
  0 <= j ->
  SeatRank scores cut (j + 1) = SeatRank scores cut j +
    (if (Z.gtb (Znth j scores 0) (Znth cut scores 0) ||
       (Z.eqb (Znth j scores 0) (Znth cut scores 0) && Z.ltb j cut))%bool
     then 1 else 0).
Proof.
  intros scores cut j Hj.
  unfold SeatRank.
  apply sum_Z_range_extend_right.
  exact Hj.
Qed.
Lemma seat_indicator__select_result : forall a b x y,
 (if (Z.gtb a b || (Z.eqb a b && Z.ltb x y))%bool then 1 else 0) =
 (if prop_dec (a > b \/ a = b /\ x < y) then 1 else 0).
Proof.
 intros. destruct (Z.gtb a b) eqn:A; destruct (Z.eqb a b) eqn:B;
 destruct (Z.ltb x y) eqn:C; simpl;
 destruct (prop_dec (a > b \/ a = b /\ x < y)); auto;
 rewrite Z.gtb_ltb in A; apply Z.ltb_lt in A || apply Z.ltb_ge in A;
 apply Z.eqb_eq in B || apply Z.eqb_neq in B;
 apply Z.ltb_lt in C || apply Z.ltb_ge in C; exfalso; tauto || lia.
Qed.
Lemma seat_sum_strict__select_result : forall n f g a,
 0 <= a < n -> (forall t, 0 <= t < n -> f t <= g t) -> f a < g a ->
 Sum.sum (fun t => 0 <= t < n) f < Sum.sum (fun t => 0 <= t < n) g.
Proof.
 intros n f g a Ha Hle Hlt.
 pose proof (sum_le (fun t => 0 <= t < n) f g Hle).
 destruct (Z.eq_dec (Sum.sum (fun t => 0 <= t < n) f)
 (Sum.sum (fun t => 0 <= t < n) g)); [|lia].
 assert (E : Sum.sum (fun t => 0 <= t < n) (fun t => g t - f t) = 0).
 { rewrite sum_sub. lia. }
 pose proof (sum_nonneg_eq_zero_elim (fun t => 0 <= t < n)
 (fun t => g t - f t) ltac:(intros; specialize (Hle _ H0); lia) E a Ha). lia.
Qed.
Lemma seat_rank_order__select_result : forall s n a b,
 0 <= a < n -> 0 <= b < n ->
 (Znth a s 0 > Znth b s 0 \/ Znth a s 0 = Znth b s 0 /\ a < b) ->
 SeatRank s a n < SeatRank s b n.
Proof.
 intros s n a b Ha Hb Hab. unfold SeatRank.
 eapply seat_sum_strict__select_result with (a := a); [exact Ha| |].
 - intros t Ht. rewrite !seat_indicator__select_result.
   destruct (prop_dec (Znth t s 0 > Znth a s 0 \/ Znth t s 0 = Znth a s 0 /\ t < a));
   destruct (prop_dec (Znth t s 0 > Znth b s 0 \/ Znth t s 0 = Znth b s 0 /\ t < b));
   lia.
 - rewrite !seat_indicator__select_result.
   destruct (prop_dec (Znth a s 0 > Znth a s 0 \/ Znth a s 0 = Znth a s 0 /\ a < a)); [exfalso; lia|].
   destruct (prop_dec (Znth a s 0 > Znth b s 0 \/ Znth a s 0 = Znth b s 0 /\ a < b)); lia || contradiction.
Qed.
Lemma seat_rank_bounds__select_result : forall s n a,
 0 <= a < n -> 0 <= SeatRank s a n < n.
Proof.
 intros s n a Ha. split.
 - unfold SeatRank. apply sum_nonneg. intros t Ht. destruct (Z.gtb (Znth t s 0) (Znth a s 0) || (Z.eqb (Znth t s 0) (Znth a s 0) && Z.ltb t a))%bool; lia.
 - pose proof (seat_sum_strict__select_result n
   (fun t => if (Z.gtb (Znth t s 0) (Znth a s 0) ||
   (Z.eqb (Znth t s 0) (Znth a s 0) && Z.ltb t a))%bool then 1 else 0)
   (fun _ => 1) a Ha) as H.
   rewrite sum_Z_range_const in H by lia.
   replace ((n - 0) * 1) with n in H by ring.
   apply H; [intros t Ht; destruct (Z.gtb (Znth t s 0) (Znth a s 0) || (Z.eqb (Znth t s 0) (Znth a s 0) && Z.ltb t a))%bool; lia|].
   rewrite seat_indicator__select_result.
   destruct (prop_dec (Znth a s 0 > Znth a s 0 \/ Znth a s 0 = Znth a s 0 /\ a < a)); lia.
Qed.
Lemma seat_rank_inj__select_result : forall s n a b,
 0 <= a < n -> 0 <= b < n -> SeatRank s a n = SeatRank s b n -> a = b.
Proof.
 intros s n a b Ha Hb E.
 destruct (Z.eq_dec a b); auto. exfalso.
 assert ((Znth a s 0 > Znth b s 0 \/ Znth a s 0 = Znth b s 0 /\ a < b) \/
 (Znth b s 0 > Znth a s 0 \/ Znth b s 0 = Znth a s 0 /\ b < a)) by lia.
 destruct H; [pose proof (seat_rank_order__select_result s n a b Ha Hb H)|
 pose proof (seat_rank_order__select_result s n b a Hb Ha H)]; lia.
Qed.
Lemma seat_rank_permutation__select_result : forall s n,
 0 <= n -> Permutation (map (fun a => SeatRank s a n) (Zrange 0 n)) (Zrange 0 n).
Proof.
 intros s n Hn. apply NoDup_Permutation_bis.
 - assert (H : forall l, NoDup l -> (forall a, In a l -> 0 <= a < n) ->
     NoDup (map (fun a => SeatRank s a n) l)).
   { intros l N. induction N; intros B; simpl; constructor.
     - intro E. apply in_map_iff in E. destruct E as [b [E Hb]].
       apply H. assert (x = b) by (eapply seat_rank_inj__select_result; eauto; apply B; simpl; auto).
       subst; auto.
     - apply IHN. intros. apply B. simpl; auto. }
   apply H; [apply NoDup_Zrange|]. intros. apply In_Zrange; auto.
 - rewrite length_map. lia.
 - intros a A. apply in_map_iff in A. destruct A as [b [<- Hb]].
   apply In_Zrange. apply seat_rank_bounds__select_result. apply In_Zrange; auto.
Qed.
Lemma seat_fold_perm__select_result : forall (l r : list Z) (f : Z -> Z),
 Permutation l r -> fold_right (fun x acc => f x + acc) 0 l =
 fold_right (fun x acc => f x + acc) 0 r.
Proof.
 intros l r f P. induction P; simpl; lia.
Qed.
Lemma seat_fold_map__select_result : forall (l : list Z) (f g : Z -> Z),
 fold_right (fun x acc => f (g x) + acc) 0 l =
 fold_right (fun x acc => f x + acc) 0 (map g l).
Proof. induction l; intros; simpl; auto. rewrite IHl. reflexivity. Qed.
Lemma seat_restrict__select_result : forall n P f,
 Sum.sum (fun i => 0 <= i < n /\ P i) f =
 Sum.sum (fun i => 0 <= i < n) (fun i => if prop_dec (P i) then f i else 0).
Proof.
 intros. unfold Sum.sum. simpl.
 induction (Zrange 0 n); simpl; auto.
 destruct (prop_dec (P a)); simpl; rewrite IHl; lia.
Qed.
Lemma seat_rank_count__select_result : forall s n k,
 0 <= k <= n ->
 Sum.sum (fun i => 0 <= i < n) (fun i => if prop_dec (SeatRank s i n < k) then 1 else 0) = k.
Proof.
 intros s n k Hk.
 rewrite sum_range_unfold.
 rewrite (seat_fold_map__select_result (Zrange 0 n)
   (fun r => if prop_dec (r < k) then 1 else 0) (fun i => SeatRank s i n)).
 rewrite (seat_fold_perm__select_result _ _ _ (seat_rank_permutation__select_result s n ltac:(lia))).
 change (Sum.sum (fun i => 0 <= i < n) (fun i => if prop_dec (i < k) then 1 else 0) = k).
 rewrite (sum_Z_range_split 0 k n) by lia.
 assert (A: Sum.sum (fun i => 0 <= i < k) (fun i => if prop_dec (i < k) then 1 else 0) = k).
 { transitivity (Sum.sum (fun i => 0 <= i < k) (fun _ => 1)).
   - apply sum_ext. intros. destruct (prop_dec (x < k)); lia.
   - rewrite sum_Z_range_const by lia. ring. }
 assert (B: Sum.sum (fun i => k <= i < n) (fun i => if prop_dec (i < k) then 1 else 0) = 0).
 { apply sum_Z_range_eq_zero. intros i Hi. destruct (prop_dec (i < k)); lia. }
 lia.
Qed.
Lemma seat_rank_score__select_result : forall s n a b,
 0 <= a < n -> 0 <= b < n -> SeatRank s a n <= SeatRank s b n ->
 Znth b s 0 <= Znth a s 0.
Proof.
 intros s n a b Ha Hb Hr. destruct (Z_le_dec (Znth b s 0) (Znth a s 0)); auto.
 pose proof (seat_rank_order__select_result s n b a Hb Ha ltac:(left; lia)). lia.
Qed.
Lemma seat_flags_sum__select_result : forall s n k fs,
 Zlength fs = n -> 0 <= k <= n ->
 (forall i, 0 <= i < n -> (SeatRank s i n < k /\ Znth i fs 0 = 1) \/
   (k <= SeatRank s i n /\ Znth i fs 0 = 0)) ->
 ListLib.sum fs = k.
Proof.
 intros s n k fs Hl Hk Hp.
 rewrite list_sum_as_Z_range_sum. rewrite Hl.
 rewrite <- (seat_rank_count__select_result s n k Hk).
 apply sum_ext. intros i Hi. specialize (Hp i Hi).
 destruct (prop_dec (SeatRank s i n < k)); lia.
Qed.
Lemma seat_flags_binary__select_result : forall s n k fs,
 Zlength fs = n ->
 (forall i, 0 <= i < n -> (SeatRank s i n < k /\ Znth i fs 0 = 1) \/
   (k <= SeatRank s i n /\ Znth i fs 0 = 0)) ->
 Forall (fun f => f = 0 \/ f = 1) fs.
Proof.
 intros s n k fs Hl Hp. apply Forall_forall. intros x Hx.
 apply In_nth with (d := 0) in Hx. destruct Hx as [i [Hi Hx]].
 specialize (Hp (Z.of_nat i) ltac:(rewrite <- Hl, Zlength_correct; lia)).
 unfold Znth in Hp. rewrite Nat2Z.id in Hp. rewrite Hx in Hp. lia.
Qed.
Lemma seat_cutcard_flags__select_result : forall s n k fs,
 Zlength fs = n -> 0 <= k <= n ->
 (forall i, 0 <= i < n -> (SeatRank s i n < k /\ Znth i fs 0 = 1) \/
   (k <= SeatRank s i n /\ Znth i fs 0 = 0)) ->
 SeatCutCard n (fun i => 0 <= i < n /\ Znth i fs 0 = 1) = k.
Proof.
 intros s n k fs Hl Hk Hp. unfold SeatCutCard.
 rewrite seat_restrict__select_result.
 rewrite <- (seat_rank_count__select_result s n k Hk).
 apply sum_ext. intros i Hi. specialize (Hp i Hi).
 destruct (prop_dec (0 <= i < n /\ Znth i fs 0 = 1));
 destruct (prop_dec (SeatRank s i n < k)); lia.
Qed.
Lemma seat_threshold_compare__select_result : forall s n k fs P,
 Zlength s = n -> 0 <= k <= n ->
 (forall i, 0 <= i < n -> (SeatRank s i n < k /\ Znth i fs 0 = 1) \/
   (k <= SeatRank s i n /\ Znth i fs 0 = 0)) ->
 SeatCutCard n P = k ->
 SeatCutWeight s P <= SeatCutWeight s (fun i => Znth i fs 0 = 1).
Proof.
 intros s n k fs P Hl Hk Hp Hcard.
 unfold SeatCutWeight. rewrite Hl. rewrite !seat_restrict__select_result.
 unfold SeatCutCard in Hcard. rewrite seat_restrict__select_result in Hcard.
 assert (Hchosen: Sum.sum (fun i => 0 <= i < n)
   (fun i => if prop_dec (Znth i fs 0 = 1) then 1 else 0) = k).
 { rewrite <- (seat_rank_count__select_result s n k Hk).
   apply sum_ext. intros i Hi. specialize (Hp i Hi).
   destruct (prop_dec (Znth i fs 0 = 1));
   destruct (prop_dec (SeatRank s i n < k)); lia. }
 destruct (Z.eq_dec k 0) as [->|Hpos].
 - assert (Hnone: forall i, 0 <= i < n -> ~ P i).
   { intros i Hi Hpi.
     pose proof (sum_nonneg_eq_zero_elim (fun i => 0 <= i < n)
       (fun i => if prop_dec (P i) then 1 else 0)
       ltac:(intros t Ht; cbn; destruct (prop_dec (P t)); lia) Hcard i Hi) as E.
     cbn in E. destruct (prop_dec (P i)); lia || contradiction. }
   assert (E1: Sum.sum (fun i => 0 <= i < n)
      (fun i => if prop_dec (P i) then Znth i s 0 else 0) = 0).
   { apply sum_Z_range_eq_zero. intros i Hi.
     destruct (prop_dec (P i)); [exfalso; eapply Hnone; eauto|reflexivity]. }
   assert (E2: Sum.sum (fun i => 0 <= i < n)
      (fun i => if prop_dec (Znth i fs 0 = 1) then Znth i s 0 else 0) = 0).
   { apply sum_Z_range_eq_zero. intros i Hi. specialize (Hp i Hi).
     pose proof (seat_rank_bounds__select_result s n i Hi).
     destruct (prop_dec (Znth i fs 0 = 1)); lia. }
   lia.
 - assert (Hin : In (k-1) (map (fun i => SeatRank s i n) (Zrange 0 n))).
   { eapply Permutation_in.
     - apply Permutation_sym. apply seat_rank_permutation__select_result. lia.
     - apply In_Zrange. lia. }
   apply in_map_iff in Hin. destruct Hin as [a [Ha Hain]].
   apply In_Zrange in Hain.
   set (pivot := Znth a s 0).
   assert (Hpoint: forall i, 0 <= i < n ->
     ((if prop_dec (P i) then Znth i s 0 else 0) -
       pivot * (if prop_dec (P i) then 1 else 0)) <=
     ((if prop_dec (Znth i fs 0 = 1) then Znth i s 0 else 0) -
       pivot * (if prop_dec (Znth i fs 0 = 1) then 1 else 0))).
   { intros i Hi. specialize (Hp i Hi).
     destruct (prop_dec (P i)); destruct (prop_dec (Znth i fs 0 = 1)); try lia.
     - assert (Znth i s 0 <= pivot).
       { unfold pivot. apply seat_rank_score__select_result with (n:=n); auto. lia. }
       lia.
     - assert (pivot <= Znth i s 0).
       { unfold pivot. apply seat_rank_score__select_result with (n:=n); auto. lia. }
       lia. }
   pose proof (sum_le (fun i => 0 <= i < n) _ _ Hpoint) as Hsum.
   rewrite !sum_sub, !sum_factor_l, Hcard, Hchosen in Hsum. lia.
Qed.
Lemma seat_rank_threshold_best__select_result : forall s n k fs,
 Zlength s = n -> Zlength fs = n -> 0 <= k <= n ->
 (forall i, 0 <= i < n -> (SeatRank s i n < k /\ Znth i fs 0 = 1) \/
   (k <= SeatRank s i n /\ Znth i fs 0 = 0)) -> SeatBestCuts s k fs.
Proof.
 intros s n k fs Hs Hf Hk Hp. unfold SeatBestCuts.
 split; [lia|]. split.
 - eapply seat_flags_binary__select_result; eauto.
 - split; [eapply seat_flags_sum__select_result; eauto|].
   unfold max_value_of_subset, max_object_of_subset.
   exists (fun i => 0 <= i < n /\ Znth i fs 0 = 1).
   split.
   + split.
     * split; [intros i Hi; rewrite Hs; tauto|].
       rewrite Hs. eapply seat_cutcard_flags__select_result; eauto.
     * intros P [Hbound Hcard].
       assert (E: SeatCutWeight s (fun i => 0 <= i < n /\ Znth i fs 0 = 1) =
         SeatCutWeight s (fun i => Znth i fs 0 = 1)).
       { unfold SeatCutWeight. rewrite Hs, !seat_restrict__select_result.
         apply sum_ext. intros i Hi.
         destruct (prop_dec (0 <= i < n /\ Znth i fs 0 = 1));
         destruct (prop_dec (Znth i fs 0 = 1)); tauto || reflexivity. }
       rewrite E. eapply seat_threshold_compare__select_result; eauto. rewrite <- Hs; auto.
   + unfold SeatCutWeight. rewrite Hs, !seat_restrict__select_result.
     apply sum_ext. intros i Hi.
     destruct (prop_dec (0 <= i < n /\ Znth i fs 0 = 1));
     destruct (prop_dec (Znth i fs 0 = 1)); tauto || reflexivity.
Qed.
