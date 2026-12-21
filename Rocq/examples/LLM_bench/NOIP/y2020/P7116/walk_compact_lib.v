From Stdlib Require Import ZArith List Lia Psatz Bool Sorting.Permutation.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
Require Export SimpleC.EE.LLM_bench.NOIP.y2020.P7116.walk_lib.
Import ListNotations.
Local Open Scope Z_scope.

(** Canonical mathematical residue, independent of C signed remainder notation. *)
Definition mod_normalize (value : Z) : Z :=
  Z.modulo value 1000000007.

(* Controller-owned append-only catalogue of proved helper candidates. *)
(* It is never imported directly; copy candidates into a group_worker_lib and rerun group-check. *)

From Stdlib Require Import Lia Sorting.Permutation.

Lemma fold_map_add__factor_transition_05_08 : forall (f : Z -> Z) l,
  fold_right Z.add 0 (map f l) = fold_right (fun x acc => f x+acc) 0 l.
Proof. intros f l. induction l; simpl; congruence. Qed.

Lemma displacement_shift__factor_transition_05_08 : forall ds ms n u a,
  0 < n -> 0 <= u ->
  walk_displacement ds ms n (n+u) a =
  walk_displacement ds ms n n a + walk_displacement ds ms n u a.
Proof.
  intros ds ms n u a Hn Hu. unfold walk_displacement.
  rewrite !fold_map_add__factor_transition_05_08.
  rewrite <- !sum_range_unfold.
  rewrite (sum_Z_range_split 0 n (n+u)) by lia.
  f_equal.
  pose proof (sum_Z_range_shift 0 u n
    (fun s => if Z.eqb (Znth (s mod n) ds 0) (a+1)
     then Znth (s mod n) ms 0 else 0)) as E.
  replace (0+n) with n in E by lia.
  replace (u+n) with (n+u) in E by lia.
  rewrite E. apply sum_Z_range_ext. intros x Hx.
  replace (x+n) with (x+1*n) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma displacement_lipschitz__factor_transition_05_08 : forall ds ms n u v a,
  0 < n -> 0 <= u <= v ->
  (forall s, 0 <= s < n -> Znth s ms 0 = -1 \/ Znth s ms 0 = 1) ->
  -(v-u) <= walk_displacement ds ms n v a - walk_displacement ds ms n u a <= v-u.
Proof.
  intros ds ms n u v a Hn Huv HM.
  unfold walk_displacement. rewrite !fold_map_add__factor_transition_05_08.
  rewrite <- !sum_range_unfold.
  rewrite (sum_Z_range_split 0 u v) by lia.
  pose proof (sum_Z_range_bounds u v
    (fun s => if Z.eqb (Znth (s mod n) ds 0) (a+1)
     then Znth (s mod n) ms 0 else 0) (-1) 1) as B.
  assert (HB : forall s, u <= s < v ->
    -1 <= (if Z.eqb (Znth (s mod n) ds 0) (a+1)
      then Znth (s mod n) ms 0 else 0) <= 1).
  { intros s Hs. pose proof (Z.mod_pos_bound s n Hn) as Hr.
    specialize (HM (s mod n) Hr).
    destruct (Z.eqb (Znth (s mod n) ds 0) (a+1)); lia. }
  specialize (B ltac:(lia) HB). lia.
Qed.

Lemma filter_impossible__factor_transition_05_08 : forall (l : list Z) (P : Z -> Prop),
  (forall a, ~ P a) ->
  filter (fun a => if Sum.prop_dec (P a) then true else false) l = nil.
Proof.
  intros l P H. induction l as [|x xs IH]; simpl; auto.
  destruct (Sum.prop_dec (P x)) as [HP|HP].
  - exfalso. exact (H x HP).
  - exact IH.
Qed.

Lemma axis_count_zero__factor_transition_05_08 : forall ws ds ms n r a dd ll hh pp pl ph T,
  0 < n -> 0 <= r -> n+r <= T -> 0 <= a < 10 ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkExtrema ds ms n r 10 pp pl ph ->
  Znth a ws 0-Znth a hh 0+Znth a pl 0+Znth a dd 0 <= 0 ->
  walk_axis_count ws ds ms n T a = 0.
Proof.
  intros ws ds ms n r a dd ll hh pp pl ph T Hn Hr HT Ha HC HP Hzero.
  specialize (HC a Ha). specialize (HP a Ha).
  destruct HC as [ED [EL [EH [EB [EU [uh [Huh Euh]]]]]]].
  destruct HP as [EP [PL [PH [PB [[ul [Hul Eul]] PU]]]]].
  unfold walk_axis_count.
  rewrite filter_impossible__factor_transition_05_08.
  - apply Zlength_nil.
  - intros x H.
    pose proof (H uh ltac:(lia)) as Bh.
    pose proof (H (n+ul) ltac:(lia)) as Bl.
    rewrite displacement_shift__factor_transition_05_08 in Bl by lia.
    rewrite <- ED, Eul in Bl. rewrite Euh in Bh. lia.
Qed.

Lemma walk_factor_prefix_extend__factor_transition_05_08 :
  forall ws ds ms n r j dd ll hh pp pl ph cs bs,
  1 <= n <= 500000 -> 0 <= r < n -> 0 <= j < 10 ->
  1 <= Znth j ws 0 <= 1000000000 ->
  Zlength cs = 10 -> Zlength bs = 10 ->
  (forall s, 0 <= s < n -> Znth s ms 0 = -1 \/ Znth s ms 0 = 1) ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkExtrema ds ms n r 10 pp pl ph ->
  WalkFactors ws ds ms n r j cs bs ->
  Znth j dd 0 < 0 ->
  Znth j ws 0-(Znth j hh 0-Znth j ll 0)-
    (Znth j ll 0-Znth j pl 0-Znth j dd 0) <= 0 ->
  WalkFactors ws ds ms n r (j+1)
    (replace_Znth j (Znth j ws 0-(Znth j hh 0-Znth j ll 0)-
      (Znth j ll 0-Znth j pl 0-Znth j dd 0)) cs)
    (replace_Znth j (-Znth j dd 0) bs).
Proof.
  intros ws ds ms n r j dd ll hh pp pl ph cs bs Hn Hr Hj Hw Lc Lb HM HC HP HF HD HZ.
  pose proof (HC j Hj) as EC. pose proof (HP j Hj) as EP.
  destruct EC as [ED [EL [EH [EB [EU [uh [Huh Euh]]]]]]].
  destruct EP as [PD [PL [PH [PB PU]]]].
  pose proof (displacement_lipschitz__factor_transition_05_08 ds ms n uh n j
    ltac:(lia) ltac:(lia) HM) as Lip.
  rewrite <- ED, Euh in Lip.
  pose proof (EB n ltac:(lia)) as Bn. rewrite <- ED in Bn.
  unfold WalkFactors. intros a Ha.
  destruct (Z.eq_dec a j) as [E|E].
  - subst a. rewrite !Znth_replace_Znth_Same by lia.
    split; [lia|]. split; [lia|]. intros t Ht.
    rewrite (axis_count_zero__factor_transition_05_08 ws ds ms n r j dd ll hh pp pl ph
      ((t+1)*n+r)) by (try assumption; nia).
    rewrite Z.max_l; nia.
  - rewrite !Znth_replace_Znth_Diff by lia. apply HF. lia.
Qed.

Lemma walk_horizon_prefix_extend__factor_transition_05_08 : forall cs bs j initial valid last C B,
  Zlength cs = 10 -> Zlength bs = 10 -> 0 <= j < 10 -> C <= 0 ->
  WalkHorizon cs bs j initial valid last ->
  WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs) (j+1) initial 0 last.
Proof.
  intros cs bs j initial valid last C B Lc Lb Hj HC HH.
  unfold WalkHorizon in *. destruct HH as [HL HH].
  split; [exact HL|]. split; [left; reflexivity|]. split.
  - split.
    + discriminate.
    + intros [_ H]. specialize (H j ltac:(lia)).
      rewrite Znth_replace_Znth_Same in H by lia. lia.
  - intros E. discriminate.
Qed.

Lemma walk_axis_interval__factor_transition_09_12 : forall ds ms n r axes pp pl ph a w axis,
  WalkExtrema ds ms n r axes pp pl ph -> 0 <= axis < axes ->
  ((forall u, 0 <= u <= r -> 1 <= a + walk_displacement ds ms n u axis <= w)
    <-> 1 - Znth axis pl 0 <= a <= w - Znth axis ph 0).
Proof.
  intros ds ms n r axes pp pl ph a w axis He Ha.
  destruct (He axis Ha) as [_ [_ [_ [Hb [[u [Hu Eu]] [v [Hv Ev]]]]]]].
  split.
  - intro H. pose proof (H u Hu). pose proof (H v Hv). lia.
  - intros H s Hs. pose proof (Hb s Hs). lia.
Qed.

Lemma walk_axis_count_dead__factor_transition_09_12 : forall ws ds ms n r axes pp pl ph axis t,
  WalkExtrema ds ms n r axes pp pl ph -> 0 <= axis < axes -> r <= t ->
  Znth axis ws 0 <= Znth axis ph 0-Znth axis pl 0 ->
  walk_axis_count ws ds ms n t axis = 0.
Proof.
  intros ws ds ms n r axes pp pl ph axis t He Ha Hrt Hw.
  unfold walk_axis_count.
  assert (Hfalse : forall a, (if Sum.prop_dec (forall u, 0 <= u <= t ->
    1 <= a+walk_displacement ds ms n u axis <= Znth axis ws 0)
    then true else false) = false).
  { intro a.
    destruct (Sum.prop_dec (forall u, 0 <= u <= t ->
      1 <= a+walk_displacement ds ms n u axis <= Znth axis ws 0)) as [H|H]; auto.
    exfalso.
    assert (Hsmall : forall u, 0 <= u <= r ->
      1 <= a+walk_displacement ds ms n u axis <= Znth axis ws 0).
    { intros u Hu. apply H. lia. }
    apply (walk_axis_interval__factor_transition_09_12 ds ms n r axes pp pl ph
      a (Znth axis ws 0) axis He Ha) in Hsmall. lia. }
  assert (E : filter (fun a => if Sum.prop_dec (forall u, 0 <= u <= t ->
    1 <= a+walk_displacement ds ms n u axis <= Znth axis ws 0)
    then true else false) (Zrange 1 (Znth axis ws 0+1)) = nil).
  { induction (Zrange 1 (Znth axis ws 0+1)) as [|a xs IH]; simpl; auto.
    rewrite Hfalse. exact IH. }
  rewrite E. reflexivity.
Qed.

Lemma walk_factor_prefix_extend__factor_transition_09_12 : forall ws ds ms n r j cs bs dd ll hh,
  1 <= n <= 500000 -> 0 <= r -> 0 <= j < 10 -> Zlength cs=10 -> Zlength bs=10 ->
  1 <= Znth j ws 0 <= 1000000000 ->
  WalkExtrema ds ms n n 10 dd ll hh -> WalkFactors ws ds ms n r j cs bs ->
  Znth j ws 0-(Znth j hh 0-Znth j ll 0) <= 0 -> 0 <= Znth j dd 0 ->
  WalkFactors ws ds ms n r (j+1)
    (replace_Znth j (Znth j ws 0-(Znth j hh 0-Znth j ll 0)-0) cs)
    (replace_Znth j (Znth j dd 0) bs).
Proof.
  intros ws ds ms n r j cs bs dd ll hh Hn Hr Hj Hcs Hbs Hw He Hf HC HB.
  intros a Ha. destruct (Z.eq_dec a j) as [->|Haj].
  - rewrite !Znth_replace_Znth_Same by lia.
    destruct (He j Hj) as [Hd [Hl [Hh [Hall _]]]].
    pose proof (Hall n ltac:(lia)) as Hend. rewrite <- Hd in Hend.
    repeat split; try lia.
    intros t Ht.
    rewrite (walk_axis_count_dead__factor_transition_09_12 ws ds ms n n 10 dd ll hh j ((t+1)*n+r)) by (auto; nia).
    rewrite Z.max_l by nia. reflexivity.
  - rewrite !Znth_replace_Znth_Diff by lia. apply Hf. lia.
Qed.

Lemma walk_horizon_prefix_extend__factor_transition_09_12 : forall cs bs j initial valid last C B,
  0 <= j < 10 -> Zlength cs=10 -> Zlength bs=10 -> C<=0 ->
  WalkHorizon cs bs j initial valid last ->
  WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs) (j+1) initial 0 last.
Proof.
  intros cs bs j initial valid last C B Hj Hcs Hbs HC [Hlast _].
  unfold WalkHorizon. split; [exact Hlast|]. split; [left;reflexivity|].
  split.
  - split; [discriminate|]. intros [_ H].
    specialize (H j ltac:(lia)). rewrite Znth_replace_Znth_Same in H by lia. lia.
  - discriminate.
Qed.

Lemma walk_factor_prefix_extend__factor_transition_17_20 :
  forall ws ds ms n r j cs bs C B,
  0 <= j < 10 -> Zlength cs = 10 -> Zlength bs = 10 ->
  WalkFactors ws ds ms n r j cs bs ->
  -1000000 <= C <= 1000000000 -> B = 0 -> C <= 0 ->
  (forall t, 0 <= t -> walk_axis_count ws ds ms n ((t+1)*n+r) j = 0) ->
  WalkFactors ws ds ms n r (j+1)
    (replace_Znth j C cs) (replace_Znth j B bs).
Proof.
  intros ws ds ms n r j cs bs C B Hj Hcs Hbs HF HC HB HC0 Hz.
  intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
  - rewrite !Znth_replace_Znth_Same by lia.
    subst B. split; [exact HC|]. split; [lia|]. intros t Ht.
    rewrite (Hz t Ht). rewrite Z.mul_0_l, Z.sub_0_r, Z.max_l by lia. reflexivity.
  - rewrite !Znth_replace_Znth_Diff by lia. apply HF. lia.
Qed.

Lemma walk_horizon_prefix_extend__factor_transition_17_20 :
  forall cs bs j initial valid last C B,
  0 <= j < Zlength cs ->
  WalkHorizon cs bs j initial valid last -> C <= 0 ->
  WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs)
    (j+1) initial 0 last.
Proof.
  intros cs bs j initial valid last C B Hj HH HC.
  destruct HH as [Hl [Hv [Hi Hlast]]].
  split; [exact Hl|]. split; [left; reflexivity|]. split.
  - split; [lia|]. intros [_ HA].
    specialize (HA j ltac:(lia)). rewrite Znth_replace_Znth_Same in HA by lia. lia.
  - intros HE. lia.
Qed.

From Stdlib Require Import Lia.

Lemma walk_fold_map__periodic_finite_result {A : Type} :
  forall (xs : list A) (f : A -> Z),
  fold_right Z.add 0 (map f xs) = fold_right (fun x s => f x + s) 0 xs.
Proof. induction xs; intros; simpl; [reflexivity|rewrite IHxs; reflexivity]. Qed.

Lemma walk_displacement_sum__periodic_finite_result : forall ds ms n t a,
  walk_displacement ds ms n t a =
  Sum.sum (fun s => 0 <= s < t)
    (fun s => if Z.eqb (Znth (s mod n) ds 0) (a+1)
              then Znth (s mod n) ms 0 else 0).
Proof. intros; unfold walk_displacement; rewrite walk_fold_map__periodic_finite_result; reflexivity. Qed.

Lemma walk_displacement_zero__periodic_finite_result : forall ds ms n a,
  walk_displacement ds ms n 0 a = 0.
Proof. reflexivity. Qed.

Lemma walk_displacement_add_cycle__periodic_finite_result : forall ds ms n t a,
  0 < n -> 0 <= t ->
  walk_displacement ds ms n (n+t) a =
  walk_displacement ds ms n n a + walk_displacement ds ms n t a.
Proof.
  intros ds ms n t a Hn Ht.
  rewrite !walk_displacement_sum__periodic_finite_result.
  rewrite (sum_Z_range_split 0 n (n+t)) by lia.
  f_equal.
  pose proof (sum_Z_range_shift 0 t n
    (fun s => if Z.eqb (Znth (s mod n) ds 0) (a+1)
              then Znth (s mod n) ms 0 else 0)) as Hshift.
  change (0+n) with n in Hshift.
  replace (t+n) with (n+t) in Hshift by lia.
  rewrite Hshift.
  apply sum_Z_range_ext; intros s Hs.
  rewrite Z.add_mod by lia.
  rewrite Z.mod_same by lia.
  rewrite Z.add_0_r, Z.mod_mod by lia.
  reflexivity.
Qed.

Lemma walk_displacement_periodic__periodic_finite_result : forall ds ms n q r a,
  0 < n -> 0 <= q -> 0 <= r ->
  walk_displacement ds ms n (q*n+r) a =
  q * walk_displacement ds ms n n a + walk_displacement ds ms n r a.
Proof.
  intros ds ms n q r a Hn Hq Hr.
  replace q with (Z.of_nat (Z.to_nat q)) by lia.
  generalize (Z.to_nat q); intros m; induction m as [|m IH].
  - change (walk_displacement ds ms n (0*n+r) a =
      0 * walk_displacement ds ms n n a + walk_displacement ds ms n r a).
    rewrite Z.mul_0_l, !Z.add_0_l; reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat m)*n+r) with (n+(Z.of_nat m*n+r)) by ring.
    rewrite walk_displacement_add_cycle__periodic_finite_result by (try lia; pose proof (Nat2Z.is_nonneg m); nia).
    rewrite IH; ring.
Qed.

Lemma walk_survives_mono__periodic_finite_result : forall ws ds ms p n s t,
  s <= t -> walk_survives ws ds ms p n t -> walk_survives ws ds ms p n s.
Proof. unfold walk_survives; intros ws ds ms p n s t Hst H a u Ha Hu; apply H; lia. Qed.

Lemma walk_range_cons__periodic_finite_result : forall lo hi,
  lo < hi -> Zrange lo hi = lo :: Zrange (lo+1) hi.
Proof.
  intros; unfold Zrange.
  replace (Z.to_nat (hi-lo)) with (S (Z.to_nat (hi-(lo+1)))) by lia.
  reflexivity.
Qed.

Lemma walk_range_shift__periodic_finite_result : forall lo hi c,
  Zrange (lo+c) (hi+c) = map (fun x => x+c) (Zrange lo hi).
Proof.
  intros; unfold Zrange.
  replace (hi+c-(lo+c)) with (hi-lo) by lia.
  generalize (Z.to_nat (hi-lo)); clear hi; intros m; revert lo; induction m; intros; simpl; auto.
  replace (lo+c+1) with ((lo+1)+c) by lia.
  rewrite IHm; reflexivity.
Qed.

Lemma walk_filter_equiv__periodic_finite_result {A : Type} :
  forall (xs : list A) (P Q : A -> Prop),
  (forall x, In x xs -> (P x <-> Q x)) ->
  filter (fun x => if Sum.prop_dec (P x) then true else false) xs =
  filter (fun x => if Sum.prop_dec (Q x) then true else false) xs.
Proof.
  induction xs as [|x xs IH]; intros P Q H; simpl; auto.
  rewrite (IH P Q) by (intros; apply H; right; auto).
  specialize (H x (or_introl eq_refl)).
  destruct (Sum.prop_dec (P x)), (Sum.prop_dec (Q x)); try tauto; reflexivity.
Qed.

Lemma walk_filter_count_map__periodic_finite_result {A B : Type} :
  forall (xs : list A) (f : A -> B) (P : B -> Prop),
  Zlength (filter (fun x => if Sum.prop_dec (P x) then true else false) (map f xs)) =
  Zlength (filter (fun x => if Sum.prop_dec (P (f x)) then true else false) xs).
Proof.
  induction xs; intros; simpl; auto.
  destruct (Sum.prop_dec (P (f a))); simpl; rewrite ?Zlength_cons, IHxs; reflexivity.
Qed.

Lemma walk_filter_count_flat__periodic_finite_result {A B : Type} :
  forall (xs : list A) (f : A -> list B) (P : B -> Prop),
  Zlength (filter (fun x => if Sum.prop_dec (P x) then true else false) (flat_map f xs)) =
  fold_right Z.add 0 (map (fun x => Zlength
    (filter (fun y => if Sum.prop_dec (P y) then true else false) (f x))) xs).
Proof.
  induction xs; intros; simpl; [apply Zlength_nil|].
  rewrite filter_app, Zlength_app, IHxs; reflexivity.
Qed.

Lemma walk_filter_count_conj__periodic_finite_result {A : Type} :
  forall (xs : list A) (P : A -> Prop) (Q : Prop),
  Zlength (filter (fun x => if Sum.prop_dec (Q /\ P x) then true else false) xs) =
  (if Sum.prop_dec Q then Zlength (filter (fun x => if Sum.prop_dec (P x) then true else false) xs) else 0).
Proof.
  induction xs; intros; simpl.
  - destruct (Sum.prop_dec Q); apply Zlength_nil.
  - destruct (Sum.prop_dec Q), (Sum.prop_dec (P a)), (Sum.prop_dec (Q /\ P a)); try tauto;
      rewrite ?Zlength_cons, IHxs; destruct (Sum.prop_dec Q); try tauto; reflexivity.
Qed.

Lemma walk_indicator_count__periodic_finite_result {A : Type} :
  forall (xs : list A) (P : A -> Prop),
  fold_right Z.add 0 (map (fun x => if Sum.prop_dec (P x) then 1 else 0) xs) =
  Zlength (filter (fun x => if Sum.prop_dec (P x) then true else false) xs).
Proof.
  induction xs; intros; simpl; [rewrite Zlength_nil; reflexivity|].
  destruct (Sum.prop_dec (P a)); rewrite ?Zlength_cons, <-IHxs; lia.
Qed.

Lemma walk_cartesian_count__periodic_finite_result : forall ws (P : Z -> Z -> Prop) i,
  Zlength (filter (fun p => if Sum.prop_dec
    (forall a, 0 <= a < Zlength ws -> P (i+a) (Znth a p 0))
    then true else false) (walk_starts ws)) =
  fold_right Z.mul 1 (map (fun a =>
    Zlength (filter (fun x => if Sum.prop_dec (P (i+a) x) then true else false)
      (Zrange 1 (Znth a ws 0+1)))) (Zrange 0 (Zlength ws))).
Proof.
  induction ws as [|w ws IH]; intros P i.
  - rewrite Zlength_nil.
    cbn [walk_starts fold_right map Zrange Zrange_aux filter].
    destruct (Sum.prop_dec (forall a, 0 <= a < 0 -> P (i+a) (Znth a [] 0))) as [Hempty|Hempty].
    + rewrite Zlength_cons, Zlength_nil; reflexivity.
    +
    exfalso; apply Hempty; intros; lia.
  - change (Zlength (filter (fun p => if Sum.prop_dec
      (forall a, 0 <= a < Zlength (w::ws) -> P (i+a) (Znth a p 0))
      then true else false)
      (flat_map (fun x => map (cons x) (walk_starts ws)) (Zrange 1 (w+1)))) =
      fold_right Z.mul 1 (map (fun a =>
        Zlength (filter (fun x => if Sum.prop_dec (P (i+a) x) then true else false)
          (Zrange 1 (Znth a (w::ws) 0+1)))) (Zrange 0 (Zlength (w::ws))))).
    rewrite walk_filter_count_flat__periodic_finite_result.
    assert (Hcons : forall x,
      Zlength (filter (fun p => if Sum.prop_dec
        (forall a, 0 <= a < Zlength (w::ws) -> P (i+a) (Znth a p 0))
        then true else false) (map (cons x) (walk_starts ws))) =
      (if Sum.prop_dec (P i x) then
        Zlength (filter (fun p => if Sum.prop_dec
          (forall a, 0 <= a < Zlength ws -> P ((i+1)+a) (Znth a p 0))
          then true else false) (walk_starts ws)) else 0)).
    {
      intros x; rewrite walk_filter_count_map__periodic_finite_result.
      rewrite (walk_filter_equiv__periodic_finite_result _ _
        (fun p => P i x /\ forall a, 0 <= a < Zlength ws -> P ((i+1)+a) (Znth a p 0))).
      - apply walk_filter_count_conj__periodic_finite_result.
      - intros p Hp; split.
        + intros H; split.
          * specialize (H 0); rewrite Zlength_cons in H; rewrite Znth0_cons, Z.add_0_r in H.
            apply H; pose proof (Zlength_nonneg ws); lia.
          * intros a Ha; specialize (H (a+1)); rewrite Zlength_cons in H.
            rewrite Znth_cons in H by lia.
            replace (a+1-1) with a in H by lia.
            replace (i+(a+1)) with ((i+1)+a) in H by lia.
            apply H; lia.
        + intros [Hx H] a Ha; rewrite Zlength_cons in Ha.
          destruct (Z.eq_dec a 0) as [->|Hnz].
          * rewrite Znth0_cons, Z.add_0_r; exact Hx.
          * rewrite Znth_cons by lia.
            replace (i+a) with ((i+1)+(a-1)) by lia.
            apply H; lia.
    }
    rewrite (map_ext _ _ Hcons).
    rewrite IH.
    rewrite Zlength_cons.
    rewrite (walk_range_cons__periodic_finite_result 0 (Z.succ (Zlength ws)))
      by (pose proof (Zlength_nonneg ws); lia).
    simpl map; rewrite Znth0_cons, Z.add_0_r.
    change (Z.succ (Zlength ws)) with (Zlength ws+1).
    assert (Hr : Zrange 1 (Zlength ws+1) = map (fun x => x+1) (Zrange 0 (Zlength ws))).
    { exact (walk_range_shift__periodic_finite_result 0 (Zlength ws) 1). }
    rewrite Hr, map_map.
    assert (Htail : map (fun x => Zlength (filter (fun a => if Sum.prop_dec (P (i+(x+1)) a)
          then true else false) (Zrange 1 (Znth (x+1) (w::ws) 0+1))))
          (Zrange 0 (Zlength ws)) =
        map (fun x => Zlength (filter (fun a => if Sum.prop_dec (P ((i+1)+x) a)
          then true else false) (Zrange 1 (Znth x ws 0+1)))) (Zrange 0 (Zlength ws))).
    { apply map_ext_in; intros a Ha; apply (proj2 (In_Zrange _ _ _)) in Ha.
      rewrite Znth_cons by lia; replace (a+1-1) with a by lia.
      replace (i+(a+1)) with ((i+1)+a) by lia; reflexivity. }
    rewrite Htail.
    cbn [fold_right].
    generalize (fold_right Z.mul 1
      (map (fun a => Zlength (filter (fun x => if Sum.prop_dec (P (i+1+a) x)
        then true else false) (Zrange 1 (Znth a ws 0+1)))) (Zrange 0 (Zlength ws)))).
    intros C.
    induction (Zrange 1 (w+1)) as [|x xs IHxs]; simpl.
    + ring.
    + destruct (Sum.prop_dec (P i x)); rewrite ?Zlength_cons, IHxs; nia.
Qed.

Lemma walk_survival_product__periodic_finite_result : forall ws ds ms n t,
  Zlength (filter (fun p => if Sum.prop_dec (walk_survives ws ds ms p n t)
    then true else false) (walk_starts ws)) =
  walk_survival_count ws ds ms n t (Zlength ws).
Proof.
  intros; unfold walk_survives, walk_survival_count, walk_axis_count.
  rewrite (walk_filter_equiv__periodic_finite_result _ _
    (fun p => forall a, 0 <= a < Zlength ws -> forall u, 0 <= u <= t ->
      1 <= Znth a p 0 + walk_displacement ds ms n u a <= Znth a ws 0)).
  2: { intros p Hp; split; intros H a; intros; apply H; assumption. }
  pose proof (walk_cartesian_count__periodic_finite_result ws
    (fun a x => forall u, 0 <= u <= t ->
      1 <= x + walk_displacement ds ms n u a <= Znth a ws 0) 0) as H.
  exact H.
Qed.

Lemma walk_starts_bounds__periodic_finite_result : forall ws p,
  In p (walk_starts ws) -> Zlength p = Zlength ws /\
  forall a, 0 <= a < Zlength ws -> 1 <= Znth a p 0 <= Znth a ws 0.
Proof.
  induction ws as [|w ws IH]; intros p Hp.
  - change (In p [[]]) in Hp; destruct Hp as [<-|[]].
    split; [reflexivity|intros; rewrite Zlength_nil in *; lia].
  - change (In p (flat_map (fun x => map (cons x) (walk_starts ws)) (Zrange 1 (w+1)))) in Hp.
    apply in_flat_map in Hp as [x [Hx Hp]].
    apply in_map_iff in Hp as [p' [<- Hp']].
    apply (proj2 (In_Zrange _ _ _)) in Hx.
    destruct (IH p' Hp') as [Hlen Hbound].
    split; [rewrite !Zlength_cons, Hlen; reflexivity|].
    intros a Ha; rewrite Zlength_cons in Ha.
    destruct (Z.eq_dec a 0) as [->|Hnz].
    + rewrite !Znth0_cons; lia.
    + rewrite !Znth_cons by lia; apply Hbound; lia.
Qed.

Lemma walk_survives_initial__periodic_finite_result : forall ws ds ms n p,
  In p (walk_starts ws) -> walk_survives ws ds ms p n 0.
Proof.
  intros ws ds ms n p Hp a u Ha Hu.
  assert (u=0) by lia; subst u.
  rewrite walk_displacement_zero__periodic_finite_result, Z.add_0_r.
  apply (proj2 (walk_starts_bounds__periodic_finite_result ws p Hp)); exact Ha.
Qed.

Lemma walk_no_survivor_bound__periodic_finite_result :
  forall ws ds ms n k dd ll hh stationary survivors,
  0 < n -> Zlength ws = k -> 1 <= k <= 10 ->
  (forall a, 0 <= a < k -> 1 <= Znth a ws 0 <= 1000000000) ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkFlags ws dd ll hh k stationary survivors ->
  (stationary = 0 \/ survivors = 0) ->
  forall p, In p (walk_starts ws) ->
  ~walk_survives ws ds ms p n (1000000002*n).
Proof.
  intros ws ds ms n k dd ll hh stationary survivors Hn Hlen Hk Hwidth Hext Hflags Hbranch p Hp Hsurv.
  destruct Hflags as [Hstat Hremain].
  destruct (walk_starts_bounds__periodic_finite_result ws p Hp) as [_ Hpoint].
  destruct Hbranch as [Hz|Hz].
  - assert (Hex : exists a, 0 <= a < k /\ Znth a dd 0 <> 0).
    { destruct (Sum.prop_dec (exists a, 0 <= a < k /\ Znth a dd 0 <> 0)) as [H|H]; [exact H|].
      assert (stationary=1).
      { apply Hstat; intros a Ha; destruct (Z.eq_dec (Znth a dd 0) 0); auto.
        exfalso; apply H; exists a; auto. }
      lia. }
    destruct Hex as [a [Ha Hd]].
    specialize (Hpoint a ltac:(lia)); specialize (Hwidth a Ha).
    destruct (Hext a ltac:(lia)) as [HD _].
    specialize (Hsurv a (1000000002*n) ltac:(lia) ltac:(nia)).
    replace (1000000002*n) with (1000000002*n+0) in Hsurv by lia.
    rewrite walk_displacement_periodic__periodic_finite_result in Hsurv by lia.
    rewrite walk_displacement_zero__periodic_finite_result, <-HD in Hsurv.
    destruct (Z_lt_ge_dec (Znth a dd 0) 0); nia.
  - assert (Hex : exists a, 0 <= a < k /\ Znth a ws 0 <= Znth a hh 0-Znth a ll 0).
    { destruct (Sum.prop_dec (exists a, 0 <= a < k /\ Znth a ws 0 <= Znth a hh 0-Znth a ll 0)) as [H|H]; [exact H|].
      assert (survivors=1).
      { apply Hremain; intros a Ha; destruct (Z_lt_ge_dec (Znth a hh 0-Znth a ll 0) (Znth a ws 0)); auto.
        exfalso; apply H; exists a; split; [exact Ha|lia]. }
      lia. }
    destruct Hex as [a [Ha Hwide]].
    destruct (Hext a ltac:(lia)) as [_ [_ [_ [_ [Hl Hh]]]]].
    destruct Hl as [u [Hu Hlow]], Hh as [v [Hv Hhigh]].
    pose proof (Hsurv a u ltac:(lia) ltac:(nia)) as Hsu.
    pose proof (Hsurv a v ltac:(lia) ltac:(nia)) as Hsv.
    rewrite Hlow in Hsu; rewrite Hhigh in Hsv; lia.
Qed.

Lemma walk_first_exit_exists__periodic_finite_result : forall ws ds ms p n T,
  0 <= T -> walk_survives ws ds ms p n 0 ->
  ~walk_survives ws ds ms p n T ->
  exists tau, walk_first_exit ws ds ms n p tau /\ tau <= T.
Proof.
  intros ws ds ms p n T HT Hzero Hfail.
  assert (H : forall m, ~walk_survives ws ds ms p n (Z.of_nat m) ->
    exists tau, walk_first_exit ws ds ms n p tau /\ tau <= Z.of_nat m).
  { induction m as [|m IH]; intros Hf.
    - exfalso; apply Hf; exact Hzero.
    - destruct (Sum.prop_dec (walk_survives ws ds ms p n (Z.of_nat m))) as [Hs|Hprev].
      + exists (Z.of_nat (S m)); split; [|lia].
        unfold walk_first_exit; split; [lia|split; [|exact Hf]].
        replace (Z.of_nat (S m)-1) with (Z.of_nat m) by lia; exact Hs.
      + destruct (IH Hprev) as [tau [Htau Hbound]].
        exists tau; split; [exact Htau|lia]. }
  replace T with (Z.of_nat (Z.to_nat T)) in * by lia.
  apply H; exact Hfail.
Qed.

Lemma walk_omitted_cycles_zero__periodic_finite_result :
  forall ws ds ms n k dd ll hh stationary survivors,
  0 < n -> Zlength ws = k -> 1 <= k <= 10 ->
  (forall a, 0 <= a < k -> 1 <= Znth a ws 0 <= 1000000000) ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkFlags ws dd ll hh k stationary survivors ->
  (stationary = 0 \/ survivors = 0) ->
  forall q r, 1000000002 <= q -> 0 <= r ->
  walk_survival_count ws ds ms n (q*n+r) (Zlength ws) = 0.
Proof.
  intros ws ds ms n k dd ll hh stationary survivors Hn Hlen Hk Hwidth Hext Hflags Hbranch q r Hq Hr.
  rewrite <-walk_survival_product__periodic_finite_result.
  assert (Hfalse : forall p, In p (walk_starts ws) -> ~walk_survives ws ds ms p n (q*n+r)).
  { intros p Hp Hsurv.
    apply (walk_no_survivor_bound__periodic_finite_result ws ds ms n k dd ll hh stationary survivors
      Hn Hlen Hk Hwidth Hext Hflags Hbranch p Hp).
    apply (walk_survives_mono__periodic_finite_result ws ds ms p n (1000000002*n) (q*n+r)); [nia|exact Hsurv]. }
  assert (Hfilter : forall points,
    (forall p, In p points -> ~walk_survives ws ds ms p n (q*n+r)) ->
    filter (fun p => if Sum.prop_dec (walk_survives ws ds ms p n (q*n+r))
      then true else false) points = []).
  { induction points as [|p ps IH]; intros Hall; simpl; auto.
    destruct (Sum.prop_dec (walk_survives ws ds ms p n (q*n+r))) as [Hs|Hf].
    - exfalso; exact (Hall p (or_introl eq_refl) Hs).
    - apply IH; intros p' Hp'; apply Hall; right; exact Hp'. }
  rewrite (Hfilter _ Hfalse), Zlength_nil; reflexivity.
Qed.

Lemma walk_first_exit_characterize__periodic_finite_result : forall ws ds ms p n tau t,
  walk_first_exit ws ds ms n p tau -> 0 <= t ->
  (walk_survives ws ds ms p n t <-> t < tau).
Proof.
  intros ws ds ms p n tau t [Htau [Hbefore Hexit]] Ht; split.
  - intros Hs; destruct (Z_lt_ge_dec t tau); auto.
    exfalso; apply Hexit; apply (walk_survives_mono__periodic_finite_result ws ds ms p n tau t); [lia|exact Hs].
  - intros Hlt; apply (walk_survives_mono__periodic_finite_result ws ds ms p n t (tau-1)); [lia|exact Hbefore].
Qed.

Lemma walk_range_map_sum__periodic_finite_result : forall lo hi f,
  fold_right Z.add 0 (map f (Zrange lo hi)) = Sum.sum (fun x => lo <= x < hi) f.
Proof. intros; apply walk_fold_map__periodic_finite_result. Qed.

Lemma walk_sum_list_swap__periodic_finite_result {A : Type} :
  forall (xs : list A) lo hi (f : Z -> A -> Z),
  Sum.sum (fun t => lo <= t < hi) (fun t => fold_right Z.add 0 (map (f t) xs)) =
  fold_right Z.add 0 (map (fun x => Sum.sum (fun t => lo <= t < hi) (fun t => f t x)) xs).
Proof.
  induction xs as [|x xs IH]; intros; simpl.
  - apply Sum.sum_zero.
  - rewrite Sum.sum_add, IH; reflexivity.
Qed.

Lemma walk_sum_range_swap__periodic_finite_result : forall a b c d f,
  Sum.sum (fun x => a <= x < b) (fun x => Sum.sum (fun y => c <= y < d) (f x)) =
  Sum.sum (fun y => c <= y < d) (fun y => Sum.sum (fun x => a <= x < b) (fun x => f x y)).
Proof.
  intros; rewrite <-walk_range_map_sum__periodic_finite_result.
  rewrite <-walk_sum_list_swap__periodic_finite_result.
  apply Sum.sum_ext; intros; apply walk_range_map_sum__periodic_finite_result.
Qed.

Lemma walk_exit_indicator_sum__periodic_finite_result : forall tau T,
  0 <= tau <= T ->
  Sum.sum (fun t => 0 <= t < T) (fun t => if Sum.prop_dec (t<tau) then 1 else 0) = tau.
Proof.
  intros tau T Htau; rewrite (sum_Z_range_split 0 tau T) by lia.
  assert (Hl : Sum.sum (fun t => 0 <= t < tau) (fun t => if Sum.prop_dec (t<tau) then 1 else 0) = tau).
  { transitivity (Sum.sum (fun t => 0 <= t < tau) (fun _ => 1)).
    - apply Sum.sum_ext; intros t Ht; destruct (Sum.prop_dec (t<tau)); [reflexivity|lia].
    - rewrite sum_Z_range_const by lia; ring. }
  assert (Hr : Sum.sum (fun t => tau <= t < T) (fun t => if Sum.prop_dec (t<tau) then 1 else 0) = 0).
  { apply sum_Z_range_eq_zero; intros t Ht; destruct (Sum.prop_dec (t<tau)); [lia|reflexivity]. }
  rewrite Hl, Hr; ring.
Qed.

Lemma walk_exit_list_sum__periodic_finite_result : forall ws ds ms n T points exits,
  Forall2 (fun p tau => walk_first_exit ws ds ms n p tau /\ tau <= T) points exits ->
  ListLib.sum exits =
  Sum.sum (fun t => 0 <= t < T) (fun t => Zlength
    (filter (fun p => if Sum.prop_dec (walk_survives ws ds ms p n t)
      then true else false) points)).
Proof.
  intros ws ds ms n T points exits H.
  transitivity (fold_right Z.add 0 (map (fun p => Sum.sum (fun t => 0 <= t < T)
    (fun t => if Sum.prop_dec (walk_survives ws ds ms p n t) then 1 else 0)) points)).
  - induction H as [|p tau ps ts [Hfirst Hbound] Hrel IH]; simpl; auto.
    rewrite <-IH; f_equal.
    symmetry; transitivity (Sum.sum (fun t => 0 <= t < T) (fun t => if Sum.prop_dec (t<tau) then 1 else 0)).
    + apply Sum.sum_ext; intros t Ht.
      pose proof (walk_first_exit_characterize__periodic_finite_result ws ds ms p n tau t Hfirst ltac:(lia)) as Heq.
      destruct (Sum.prop_dec (walk_survives ws ds ms p n t)), (Sum.prop_dec (t<tau)); tauto.
    + apply walk_exit_indicator_sum__periodic_finite_result; unfold walk_first_exit in Hfirst; lia.
  - rewrite <-walk_sum_list_swap__periodic_finite_result.
    apply Sum.sum_ext; intros; apply walk_indicator_count__periodic_finite_result.
Qed.

Lemma walk_sum_blocks__periodic_finite_result : forall n Q f,
  0 < n -> 0 <= Q ->
  Sum.sum (fun t => 0 <= t < Q*n) f =
  Sum.sum (fun q => 0 <= q < Q) (fun q => Sum.sum (fun r => 0 <= r < n) (fun r => f (q*n+r))).
Proof.
  intros n Q f Hn HQ; replace Q with (Z.of_nat (Z.to_nat Q)) by lia.
  generalize (Z.to_nat Q); intros m; induction m as [|m IH].
  - rewrite Z.mul_0_l; rewrite !sum_Z_range_empty by lia; reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat m)) with (Z.of_nat m+1) by lia.
    rewrite sum_Z_range_extend_right by lia.
    replace ((Z.of_nat m+1)*n) with (Z.of_nat m*n+n) by ring.
    rewrite (sum_Z_range_split 0 (Z.of_nat m*n) (Z.of_nat m*n+n)) by (pose proof (Nat2Z.is_nonneg m); nia).
    rewrite IH; f_equal.
    pose proof (sum_Z_range_shift 0 n (Z.of_nat m*n) f) as Hshift.
    change (0+Z.of_nat m*n) with (Z.of_nat m*n) in Hshift.
    replace (n+Z.of_nat m*n) with (Z.of_nat m*n+n) in Hshift by ring.
    rewrite Hshift; apply Sum.sum_ext; intros; f_equal; ring.
Qed.

Lemma walk_finite_exit_sum__periodic_finite_result :
  forall ws ds ms n k dd ll hh stationary survivors,
  0 < n -> Zlength ws = k -> 1 <= k <= 10 ->
  (forall a, 0 <= a < k -> 1 <= Znth a ws 0 <= 1000000000) ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkFlags ws dd ll hh k stationary survivors ->
  (stationary = 0 \/ survivors = 0) ->
  exists exits, Forall2 (walk_first_exit ws ds ms n) (walk_starts ws) exits /\
    ListLib.sum exits = walk_residue_sum ws ds ms n n.
Proof.
  intros ws ds ms n k dd ll hh stationary survivors Hn Hlen Hk Hwidth Hext Hflags Hbranch.
  pose proof (walk_omitted_cycles_zero__periodic_finite_result ws ds ms n k dd ll hh stationary survivors
    Hn Hlen Hk Hwidth Hext Hflags Hbranch) as Htail_zero.
  assert (Hall : forall p, In p (walk_starts ws) ->
    exists tau, walk_first_exit ws ds ms n p tau /\ tau <= 1000000002*n).
  { intros p Hp; apply walk_first_exit_exists__periodic_finite_result.
    - nia.
    - apply walk_survives_initial__periodic_finite_result; exact Hp.
    - exact (walk_no_survivor_bound__periodic_finite_result ws ds ms n k dd ll hh stationary survivors
        Hn Hlen Hk Hwidth Hext Hflags Hbranch p Hp). }
  assert (Hlist : exists exits, Forall2 (fun p tau =>
    walk_first_exit ws ds ms n p tau /\ tau <= 1000000002*n) (walk_starts ws) exits).
  { generalize dependent (walk_starts ws); intros ps; induction ps as [|p ps IH]; intros Hall.
    - exists []; constructor.
    - destruct (Hall p (or_introl eq_refl)) as [tau Htau].
      destruct (IH ltac:(intros; apply Hall; right; auto)) as [ts Hts].
      exists (tau::ts); constructor; assumption. }
  destruct Hlist as [exits Hlist]; exists exits; split.
  - clear Hall.
    induction Hlist as [|p tau ps ts Hpair Hrest IH].
    + apply Forall2_nil.
    + apply Forall2_cons.
      * exact (proj1 Hpair).
      * exact IH.
  - rewrite (walk_exit_list_sum__periodic_finite_result ws ds ms n _ _ _ Hlist).
    transitivity (Sum.sum (fun t => 0 <= t < 1000000002*n)
      (fun t => walk_survival_count ws ds ms n t (Zlength ws))).
    + apply Sum.sum_ext; intros; apply walk_survival_product__periodic_finite_result.
    + rewrite walk_sum_blocks__periodic_finite_result by lia.
      rewrite walk_sum_range_swap__periodic_finite_result.
      unfold walk_residue_sum.
      rewrite walk_range_map_sum__periodic_finite_result.
      apply Sum.sum_ext; intros; rewrite walk_range_map_sum__periodic_finite_result; reflexivity.
Qed.

From Stdlib Require Import Lia Permutation.

Lemma walk_prefix_high_le__factor_transition_25_28 :
  forall ds ms n r dd ll hh pp pl ph axis,
  0 <= r <= n -> 0 <= axis < 10 ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkExtrema ds ms n r 10 pp pl ph ->
  Znth axis ph 0 <= Znth axis hh 0.
Proof.
  intros ds ms n r dd ll hh pp pl ph axis Hr Ha Hn Hp.
  specialize (Hn axis Ha). specialize (Hp axis Ha).
  destruct Hn as [_ [_ [_ [Hbound _]]]].
  destruct Hp as [_ [_ [_ [_ [_ [u [Hu Heq]]]]]]].
  specialize (Hbound u ltac:(lia)). lia.
Qed.

Lemma walk_sum_map__factor_transition_25_28 : forall (l : list Z) (f : Z -> Z),
  fold_right Z.add 0 (map f l) = fold_right (fun x acc => f x + acc) 0 l.
Proof. induction l; intros; simpl; rewrite ?IHl; reflexivity. Qed.

Lemma walk_displacement_add_period__factor_transition_25_28 :
  forall ds ms n a b axis,
  0 < n -> 0 <= a -> 0 <= b -> a mod n = 0 ->
  walk_displacement ds ms n (a+b) axis =
  walk_displacement ds ms n a axis + walk_displacement ds ms n b axis.
Proof.
  intros ds ms n a b axis Hn Ha Hb Ham.
  unfold walk_displacement. rewrite !walk_sum_map__factor_transition_25_28.
  change (Sum.sum (fun s => 0 <= s < a+b)
    (fun s => if Z.eqb (Znth (s mod n) ds 0) (axis+1) then Znth (s mod n) ms 0 else 0) =
    Sum.sum (fun s => 0 <= s < a)
    (fun s => if Z.eqb (Znth (s mod n) ds 0) (axis+1) then Znth (s mod n) ms 0 else 0) +
    Sum.sum (fun s => 0 <= s < b)
    (fun s => if Z.eqb (Znth (s mod n) ds 0) (axis+1) then Znth (s mod n) ms 0 else 0)).
  rewrite (sum_Z_range_split 0 a (a+b)) by lia. f_equal.
  pose proof (sum_Z_range_shift 0 b a
    (fun s => if Z.eqb (Znth (s mod n) ds 0) (axis+1) then Znth (s mod n) ms 0 else 0)) as Hshift.
  replace (0+a) with a in Hshift by lia.
  replace (b+a) with (a+b) in Hshift by lia. rewrite Hshift.
  apply sum_Z_range_ext. intros x Hx.
  rewrite Z.add_mod by lia. rewrite Ham, Z.add_0_r, Z.mod_mod by lia.
  reflexivity.
Qed.

Lemma walk_displacement_periodic__factor_transition_25_28 :
  forall ds ms n q r axis,
  0 < n -> 0 <= q -> 0 <= r ->
  walk_displacement ds ms n (q*n+r) axis =
  q * walk_displacement ds ms n n axis + walk_displacement ds ms n r axis.
Proof.
  intros ds ms n q r axis Hn Hq Hr.
  assert (Hnat : forall p : nat,
    walk_displacement ds ms n (Z.of_nat p*n+r) axis =
    Z.of_nat p * walk_displacement ds ms n n axis + walk_displacement ds ms n r axis).
  { induction p as [|p IH].
    - change (walk_displacement ds ms n r axis = 0 + walk_displacement ds ms n r axis). ring.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat p)*n+r) with (n+(Z.of_nat p*n+r)) by ring.
      rewrite walk_displacement_add_period__factor_transition_25_28 by (try lia; apply Z.mod_same; lia).
      rewrite IH. ring. }
  replace q with (Z.of_nat (Z.to_nat q)) by lia. apply Hnat.
Qed.

Lemma walk_range_length__factor_transition_25_28 : forall lo hi,
  Zlength (Zrange lo hi) = Z.max 0 (hi-lo).
Proof.
  intros lo hi. unfold Zrange.
  assert (Hlen : forall p start, Zlength (Zrange_aux start p) = Z.of_nat p).
  { induction p; intros; simpl; rewrite ?Zlength_nil, ?Zlength_cons, ?IHp; lia. }
  rewrite Hlen. lia.
Qed.

Lemma walk_axis_interval_count__factor_transition_25_28 :
  forall ws ds ms n t axis lo hi,
  0 <= t -> lo <= 0 -> 0 <= hi ->
  (forall u, 0 <= u <= t -> lo <= walk_displacement ds ms n u axis <= hi) ->
  (exists u, 0 <= u <= t /\ walk_displacement ds ms n u axis = lo) ->
  (exists u, 0 <= u <= t /\ walk_displacement ds ms n u axis = hi) ->
  walk_axis_count ws ds ms n t axis = Z.max 0 (Znth axis ws 0 - (hi-lo)).
Proof.
  intros ws ds ms n t axis lo hi Ht Hl Hh Hb [ul [Hul Eul]] [uh [Huh Euh]].
  unfold walk_axis_count.
  assert (Hperm : Permutation
    (filter (fun a => if Sum.prop_dec (forall u, 0 <= u <= t ->
       1 <= a + walk_displacement ds ms n u axis <= Znth axis ws 0)
       then true else false) (Zrange 1 (Znth axis ws 0+1)))
    (Zrange (1-lo) (Znth axis ws 0-hi+1))).
  { apply NoDup_Permutation.
    - apply NoDup_filter. apply NoDup_Zrange.
    - apply NoDup_Zrange.
    - intro a. rewrite filter_In, <- !In_Zrange.
      destruct (Sum.prop_dec (forall u, 0 <= u <= t ->
        1 <= a + walk_displacement ds ms n u axis <= Znth axis ws 0)) as [Hs|Hs].
      + split.
        * intros _. specialize (Hs ul Hul) as H1. specialize (Hs uh Huh) as H2.
          rewrite Eul in H1. rewrite Euh in H2. lia.
        * intro Ha. split; [lia|reflexivity].
      + split; [intros [_ Hfalse]; discriminate|].
        intro Ha. exfalso. apply Hs. intros u Hu. specialize (Hb u Hu). lia. }
  rewrite Zlength_correct, (Permutation_length Hperm), <- Zlength_correct.
  rewrite walk_range_length__factor_transition_25_28.
  f_equal. ring.
Qed.

Lemma walk_factor_prefix_extend__factor_transition_25_28 :
  forall ws ds ms n r j cs bs C B,
  Zlength cs = 10 -> Zlength bs = 10 -> 0 <= j < 10 ->
  WalkFactors ws ds ms n r j cs bs ->
  -1000000 <= C <= 1000000000 -> 0 <= B <= 500000 ->
  (forall t, 0 <= t -> walk_axis_count ws ds ms n ((t+1)*n+r) j = Z.max 0 (C-B*t)) ->
  WalkFactors ws ds ms n r (j+1) (replace_Znth j C cs) (replace_Znth j B bs).
Proof.
  intros ws ds ms n r j cs bs C B Hcs Hbs Hj Hfac HC HB Hcount axis Ha.
  destruct (Z.eq_dec axis j) as [->|Hne].
  - rewrite !Znth_replace_Znth_Same by lia. repeat split; try lia. exact Hcount.
  - rewrite !Znth_replace_Znth_Diff by lia. apply Hfac. lia.
Qed.

Lemma walk_horizon_prefix_extend__factor_transition_25_28 :
  forall cs bs j initial valid last C B,
  Zlength cs = 10 -> Zlength bs = 10 -> 0 <= j < 10 ->
  0 < C <= 1000000000 -> 0 < B -> (C-1)/B < last ->
  WalkHorizon cs bs j initial valid last ->
  WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs) (j+1)
    initial valid ((C-1)/B).
Proof.
  intros cs bs j initial valid last C B Hcs Hbs Hj HC HB HDold Hhor.
  destruct Hhor as [Hlast [Hvalid [Hiff Htimes]]].
  pose proof (Z.mod_pos_bound (C-1) B HB) as Hrem.
  pose proof (Z.div_mod (C-1) B ltac:(lia)) as Hdiv.
  assert (HDnonneg : 0 <= (C-1)/B) by (apply Z.div_pos; lia).
  assert (Hcur : forall t, 0 <= t -> (0 < C-B*t <-> t <= (C-1)/B)).
  { intros t Ht. split; intro HH; nia. }
  unfold WalkHorizon. split; [nia|]. split; [exact Hvalid|]. split.
  - split.
    + intro Hv. apply Hiff in Hv. destruct Hv as [Hi Haxes]. split; [exact Hi|].
      intros axis Ha. destruct (Z.eq_dec axis j) as [->|Hne].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Haxes. lia.
    + intros [Hi Haxes]. apply Hiff. split; [exact Hi|].
      intros axis Ha. specialize (Haxes axis ltac:(lia)).
      rewrite Znth_replace_Znth_Diff in Haxes by lia. exact Haxes.
  - intros Hv t Ht. specialize (Htimes Hv t Ht).
    split.
    + intro Hnew. specialize (Hnew j ltac:(lia)).
      rewrite !Znth_replace_Znth_Same in Hnew by lia.
      left. apply Hcur; assumption.
    + intros [Htd|[_ Hz]].
      * assert (Hold : forall axis, 0 <= axis < j -> 0 < Znth axis cs 0-Znth axis bs 0*t).
        { apply Htimes. left. lia. }
        intros axis Ha. destruct (Z.eq_dec axis j) as [->|Hne].
        -- rewrite !Znth_replace_Znth_Same by lia. apply Hcur; assumption.
        -- rewrite !Znth_replace_Znth_Diff by lia. apply Hold. lia.
      * specialize (Hz j ltac:(lia)). rewrite Znth_replace_Znth_Same in Hz by lia. lia.
Qed.

Lemma walk_periodic_axis_count__factor_transition_25_28 :
  forall ws ds ms n r dd ll hh pp pl ph axis t,
  0 < n -> 0 <= r < n -> 0 <= axis < 10 -> 0 <= t ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkExtrema ds ms n r 10 pp pl ph ->
  Znth axis dd 0 < 0 ->
  0 <= Znth axis ll 0 - Znth axis pl 0 - Znth axis dd 0 ->
  walk_axis_count ws ds ms n ((t+1)*n+r) axis =
    Z.max 0 (Znth axis ws 0 - (Znth axis hh 0 - Znth axis ll 0) -
       (Znth axis ll 0 - Znth axis pl 0 - Znth axis dd 0) - (- Znth axis dd 0)*t).
Proof.
  intros ws ds ms n r dd ll hh pp pl ph axis t Hn Hr Ha Ht Hcy Hpr Hd He.
  pose proof (walk_prefix_high_le__factor_transition_25_28 ds ms n r dd ll hh pp pl ph axis ltac:(lia) Ha Hcy Hpr) as Hph.
  specialize (Hcy axis Ha). specialize (Hpr axis Ha).
  destruct Hcy as [Ed [Hl [Hh [Bcy [Lcy Hcy]]]]].
  destruct Hpr as [Ep [Hpl [Hphb [Bpr [Lpr Hpr]]]]].
  assert (Hb : forall u, 0 <= u <= (t+1)*n+r ->
    (t+1)*Znth axis dd 0 + Znth axis pl 0 <= walk_displacement ds ms n u axis <= Znth axis hh 0).
  { intros u Hu.
    pose proof (Z.mod_pos_bound u n Hn) as Hs.
    pose proof (Z.div_mod u n ltac:(lia)) as Eu.
    assert (Hq : 0 <= u/n) by (apply Z.div_pos; lia).
    assert (Hqtop : u/n <= t+1) by nia.
    assert (Euform : u = (u/n)*n+(u mod n)) by nia.
    rewrite Euform.
    rewrite walk_displacement_periodic__factor_transition_25_28 by lia.
    rewrite <- Ed.
    destruct (Z_le_dec (u/n) t) as [Hqt|Hqt].
    - specialize (Bcy (u mod n) ltac:(lia)). nia.
    - assert (Eq : u/n=t+1) by lia.
      assert (Hsr : u mod n <= r) by nia.
      specialize (Bpr (u mod n) ltac:(lia)). rewrite Eq. nia. }
  destruct Lpr as [ul [Hul Eul]].
  assert (Hel : exists u, 0 <= u <= (t+1)*n+r /\
    walk_displacement ds ms n u axis = (t+1)*Znth axis dd 0 + Znth axis pl 0).
  { exists ((t+1)*n+ul). split; [nia|].
    rewrite walk_displacement_periodic__factor_transition_25_28 by lia.
    rewrite <- Ed, Eul. reflexivity. }
  destruct Hcy as [uh [Huh Euh]].
  assert (Heh : exists u, 0 <= u <= (t+1)*n+r /\ walk_displacement ds ms n u axis = Znth axis hh 0).
  { exists uh. split; [nia|exact Euh]. }
  rewrite (walk_axis_interval_count__factor_transition_25_28 ws ds ms n ((t+1)*n+r) axis
    ((t+1)*Znth axis dd 0+Znth axis pl 0) (Znth axis hh 0)) by (try nia; assumption).
  f_equal. ring.
Qed.

From Stdlib Require Import Lia Psatz Sorting.Permutation.

Lemma walk_range_shift__factor_transition_21_24 : forall m l d,
  Zrange_aux (l+d) m = map (fun x => x+d) (Zrange_aux l m).
Proof.
  induction m; intros; simpl; [reflexivity|].
  f_equal. replace (l+d+1) with (l+1+d) by ring. apply IHm.
Qed.

Lemma walk_range_app__factor_transition_21_24 : forall a b,
  0 <= a -> 0 <= b ->
  Zrange 0 (a+b) = Zrange 0 a ++ map (fun x => x+a) (Zrange 0 b).
Proof.
  intros a b Ha Hb. unfold Zrange.
  replace (Z.to_nat (a+b-0)) with (Z.to_nat (a-0)+Z.to_nat (b-0))%nat by lia.
  rewrite Zrange_aux_app.
  replace (0+Z.of_nat (Z.to_nat (a-0))) with (0+a) by lia.
  rewrite walk_range_shift__factor_transition_21_24. reflexivity.
Qed.

Lemma walk_displacement_period_step__factor_transition_21_24 : forall ds ms n s a,
  0<n -> 0<=s ->
  walk_displacement ds ms n (n+s) a =
  walk_displacement ds ms n n a + walk_displacement ds ms n s a.
Proof.
  intros ds ms n s a Hn Hs. unfold walk_displacement.
  rewrite walk_range_app__factor_transition_21_24 by lia.
  rewrite map_app, fold_right_app, map_map.
  assert (Heq : map (fun x : Z =>
    if Z.eqb (Znth ((x+n) mod n) ds 0) (a+1)
    then Znth ((x+n) mod n) ms 0 else 0) (Zrange 0 s) =
    map (fun x : Z => if Z.eqb (Znth (x mod n) ds 0) (a+1)
    then Znth (x mod n) ms 0 else 0) (Zrange 0 s)).
  { apply map_ext. intro x. replace (x+n) with (x+1*n) by ring.
    rewrite Z.mod_add by lia. reflexivity. }
  rewrite Heq. generalize (map (fun s0 : Z =>
    if Z.eqb (Znth (s0 mod n) ds 0) (a+1)
    then Znth (s0 mod n) ms 0 else 0) (Zrange 0 n)).
  intro l. induction l; simpl; [ring|rewrite IHl; ring].
Qed.

Lemma walk_displacement_period__factor_transition_21_24 : forall ds ms n q r a,
  0<n -> 0<=q -> 0<=r ->
  walk_displacement ds ms n (q*n+r) a =
  q*walk_displacement ds ms n n a + walk_displacement ds ms n r a.
Proof.
  intros ds ms n q r a Hn Hq Hr.
  assert (H : forall m:nat,
    walk_displacement ds ms n (Z.of_nat m*n+r) a =
    Z.of_nat m*walk_displacement ds ms n n a + walk_displacement ds ms n r a).
  { induction m; [simpl; reflexivity|].
    rewrite Nat2Z.inj_succ, !Z.mul_succ_l.
    replace (Z.of_nat m*n+n+r) with (n+(Z.of_nat m*n+r)) by ring.
    rewrite walk_displacement_period_step__factor_transition_21_24 by nia.
    rewrite IHm. ring. }
  specialize (H (Z.to_nat q)). rewrite Z2Nat.id in H by lia. exact H.
Qed.

Lemma walk_range_length__factor_transition_21_24 : forall lo hi,
  Zlength (Zrange lo hi) = Z.max 0 (hi-lo).
Proof.
  intros lo hi. unfold Zrange.
  assert (H: forall m lo, Zlength (Zrange_aux lo m) = Z.of_nat m).
  { induction m; intros lo0; [reflexivity|].
    cbn [Zrange_aux]. rewrite Zlength_cons, IHm. lia. }
  rewrite H. lia.
Qed.

Lemma walk_axis_interval__factor_transition_21_24 : forall ws ds ms n t a low high,
  low<=0 -> 0<=high ->
  (forall u, 0<=u<=t -> low<=walk_displacement ds ms n u a<=high) ->
  (exists u, 0<=u<=t /\ walk_displacement ds ms n u a=low) ->
  (exists u, 0<=u<=t /\ walk_displacement ds ms n u a=high) ->
  walk_axis_count ws ds ms n t a=Z.max 0 (Znth a ws 0-(high-low)).
Proof.
  intros ws ds ms n t a low high Hl Hh Hb [ul [Hul Eul]] [uh [Huh Euh]].
  assert (Hiff: forall x, (forall u, 0<=u<=t ->
    1<=x+walk_displacement ds ms n u a<=Znth a ws 0) <->
    1-low<=x /\ x<=Znth a ws 0-high).
  { intro x. split.
    - intro H. pose proof (H ul Hul). pose proof (H uh Huh). lia.
    - intros H u Hu. specialize (Hb u Hu). lia. }
  unfold walk_axis_count.
  assert (Hp: Permutation
    (filter (fun x => if Sum.prop_dec (forall u, 0<=u<=t ->
      1<=x+walk_displacement ds ms n u a<=Znth a ws 0) then true else false)
      (Zrange 1 (Znth a ws 0+1)))
    (Zrange (1-low) (Znth a ws 0-high+1))).
  { apply NoDup_Permutation.
    - apply NoDup_filter. apply NoDup_Zrange.
    - apply NoDup_Zrange.
    - intro x. rewrite filter_In, <- !In_Zrange.
      destruct (Sum.prop_dec (forall u, 0<=u<=t ->
        1<=x+walk_displacement ds ms n u a<=Znth a ws 0)) as [Hy|Hny].
      + apply Hiff in Hy. split; intros Hx; repeat split; try reflexivity; lia.
      + split; [intros [_ Hfalse]; discriminate|].
        intro Hrange. exfalso. apply Hny. apply Hiff. lia. }
  apply Permutation_length in Hp.
  assert (Hz: Zlength (filter (fun x => if Sum.prop_dec (forall u, 0<=u<=t ->
    1<=x+walk_displacement ds ms n u a<=Znth a ws 0) then true else false)
    (Zrange 1 (Znth a ws 0+1))) = Zlength (Zrange (1-low) (Znth a ws 0-high+1))).
  { rewrite !Zlength_correct, Hp. reflexivity. }
  rewrite Hz, walk_range_length__factor_transition_21_24.
  f_equal. ring.
Qed.

Lemma walk_periodic_axis_count__factor_transition_21_24 : forall ws ds ms n r j dd ll hh pp pl ph t,
  0<n -> 0<=r<n -> 0<=j<10 -> 0<=t ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkExtrema ds ms n r 10 pp pl ph ->
  Znth j dd 0<0 -> Znth j ll 0-Znth j pl 0-Znth j dd 0<=0 ->
  walk_axis_count ws ds ms n ((t+1)*n+r) j =
  Z.max 0 (Znth j ws 0-(Znth j hh 0-Znth j ll 0)-(-Znth j dd 0)*t).
Proof.
  intros ws ds ms n r j dd ll hh pp pl ph t Hn Hr Hj Ht He Hp Hd Hex.
  specialize (He j Hj). specialize (Hp j Hj).
  destruct He as [Ed [Hlow [Hhigh [Hb [Hlo Hhi]]]]].
  destruct Hp as [Ep [Hpl [Hph [Hpb [Hplo Hphi]]]]].
  assert (Hbnew: forall u, 0<=u<=(t+1)*n+r ->
    t*Znth j dd 0+Znth j ll 0 <= walk_displacement ds ms n u j <= Znth j hh 0).
  { intros u Hu.
    pose proof (Z.mod_pos_bound u n Hn) as Hmod.
    pose proof (Z.div_mod u n ltac:(lia)) as Hdiv.
    assert (Huq: 0<=u/n) by (apply Z.div_pos; lia).
    assert (Huqhi: u/n<=t+1) by nia.
    assert (Eu: u=(u/n)*n+u mod n) by nia.
    rewrite Eu, walk_displacement_period__factor_transition_21_24 by lia.
    rewrite <- Ed.
    pose proof (Hb (u mod n) ltac:(lia)) as Hbmod.
    destruct (Z.eq_dec (u/n) (t+1)) as [Eq|Neq].
    - assert (Hrem: u mod n<=r) by nia.
      pose proof (Hpb (u mod n) ltac:(lia)) as Hprefix. rewrite Eq. nia.
    - assert (Hqt: u/n<=t) by lia. nia. }
  destruct Hlo as [ul [Hul Eul]]. destruct Hhi as [uh [Huh Euh]].
  assert (Hattlo: exists u, 0<=u<=(t+1)*n+r /\
    walk_displacement ds ms n u j=t*Znth j dd 0+Znth j ll 0).
  { exists (t*n+ul). split; [nia|].
    rewrite walk_displacement_period__factor_transition_21_24 by lia.
    rewrite <- Ed, Eul. reflexivity. }
  assert (Hatthi: exists u, 0<=u<=(t+1)*n+r /\
    walk_displacement ds ms n u j=Znth j hh 0).
  { exists uh. split; [nia|exact Euh]. }
  rewrite (walk_axis_interval__factor_transition_21_24 ws ds ms n ((t+1)*n+r) j
    (t*Znth j dd 0+Znth j ll 0) (Znth j hh 0)) by (try nia; assumption).
  f_equal. ring.
Qed.

Lemma walk_factor_prefix_extend__factor_transition_21_24 : forall ws ds ms n r j dd ll hh pp pl ph cs bs,
  0<n<=500000 -> 0<=r<n -> 0<=j<10 ->
  Zlength cs=10 -> Zlength bs=10 ->
  1<=Znth j ws 0<=1000000000 ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkExtrema ds ms n r 10 pp pl ph ->
  Znth j dd 0<0 -> Znth j ll 0-Znth j pl 0-Znth j dd 0<=0 ->
  WalkFactors ws ds ms n r j cs bs ->
  WalkFactors ws ds ms n r (j+1)
    (replace_Znth j (Znth j ws 0-(Znth j hh 0-Znth j ll 0)-0) cs)
    (replace_Znth j (-Znth j dd 0) bs).
Proof.
  intros ws ds ms n r j dd ll hh pp pl ph cs bs Hn Hr Hj Hcs Hbs Hw He Hp Hd Hex Hf.
  intros a Ha. destruct (Z.eq_dec a j) as [Eq|Ne].
  - subst a. rewrite !Znth_replace_Znth_Same by lia.
    pose proof (He j Hj) as [Ed [Hl [Hh [Hb _]]]].
    pose proof (Hb n ltac:(lia)) as Hdn. rewrite <- Ed in Hdn.
    split; [lia|]. split; [lia|]. intros t Ht.
    replace (Znth j ws 0-(Znth j hh 0-Znth j ll 0)-0-(-Znth j dd 0)*t)
      with (Znth j ws 0-(Znth j hh 0-Znth j ll 0)-(-Znth j dd 0)*t) by ring.
    eapply walk_periodic_axis_count__factor_transition_21_24; eassumption || lia.
  - rewrite !Znth_replace_Znth_Diff by lia. apply Hf. lia.
Qed.

Lemma walk_quot_bound__factor_transition_21_24 : forall c b t,
  0<c -> 0<b -> 0<=t ->
  (0<c-b*t <-> t<=(c-1)/b).
Proof.
  intros c b t Hc Hb Ht.
  pose proof (Z.div_mod (c-1) b ltac:(lia)) as Hd.
  pose proof (Z.mod_pos_bound (c-1) b Hb) as Hm.
  split; intro H; nia.
Qed.

Lemma walk_horizon_prefix_extend__factor_transition_21_24 : forall cs bs j initial valid last c b,
  0<=j<10 -> Zlength cs=10 -> Zlength bs=10 ->
  0<c -> 0<b -> (c-1)/b<last ->
  WalkHorizon cs bs j initial valid last ->
  WalkHorizon (replace_Znth j c cs) (replace_Znth j b bs)
    (j+1) initial valid ((c-1)/b).
Proof.
  intros cs bs j initial valid last c b Hj Hcs Hbs Hc Hb Hql
    [Hl [Hv [Hvalid Htime]]].
  assert (Hq: 0<=(c-1)/b) by (apply Z.div_pos; lia).
  assert (Hnthc: Znth j (replace_Znth j c cs) 0=c)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Hnthb: Znth j (replace_Znth j b bs) 0=b)
    by (apply Znth_replace_Znth_Same; lia).
  assert (Holds: forall t,
    (forall a, 0<=a<j+1 -> 0<Znth a (replace_Znth j c cs) 0-
      Znth a (replace_Znth j b bs) 0*t) <->
    ((forall a, 0<=a<j -> 0<Znth a cs 0-Znth a bs 0*t) /\ 0<c-b*t)).
  { intro t. split.
    - intro H. split.
      + intros a Ha. specialize (H a ltac:(lia)).
        rewrite !Znth_replace_Znth_Diff in H by lia. exact H.
      + specialize (H j ltac:(lia)). rewrite Hnthc, Hnthb in H. exact H.
    - intros [H Hcur] a Ha. destruct (Z.eq_dec a j) as [Eq|Ne].
      + subst a. rewrite Hnthc, Hnthb. exact Hcur.
      + rewrite !Znth_replace_Znth_Diff by lia. apply H. lia. }
  split; [lia|]. split; [exact Hv|]. split.
  - split.
    + intro H. apply Hvalid in H. destruct H as [Hi H]. split; [exact Hi|].
      intros a Ha. destruct (Z.eq_dec a j) as [Eq|Ne].
      * subst a. rewrite Hnthc. exact Hc.
      * rewrite Znth_replace_Znth_Diff by lia. apply H. lia.
    + intros [Hi H]. apply Hvalid. split; [exact Hi|].
      intros a Ha. specialize (H a ltac:(lia)).
      rewrite Znth_replace_Znth_Diff in H by lia. exact H.
  - intros Hval t Ht. rewrite Holds. split.
    + intros [Hold Hcur]. left. apply (proj1 (walk_quot_bound__factor_transition_21_24 c b t Hc Hb Ht)). exact Hcur.
    + intros [Hle|[Hbig Hzero]].
      * split.
        -- apply (proj2 (Htime Hval t Ht)). left. lia.
        -- apply (proj2 (walk_quot_bound__factor_transition_21_24 c b t Hc Hb Ht)). exact Hle.
      * specialize (Hzero j ltac:(lia)). rewrite Hnthb in Hzero. lia.
Qed.

Lemma walk_fold_map__factor_transition_29_32 : forall (f : Z -> Z) l,
  fold_right Z.add 0 (map f l) =
  fold_right (fun x acc => f x + acc) 0 l.
Proof. intros f l; induction l; simpl; congruence. Qed.

Lemma walk_displacement_periodic__factor_transition_29_32 :
  forall ds ms n q u a, 0 < n -> 0 <= q -> 0 <= u ->
  walk_displacement ds ms n (q*n+u) a =
  q * walk_displacement ds ms n n a + walk_displacement ds ms n u a.
Proof.
  intros ds ms n q u a Hn Hq Hu.
  assert (Hstep : forall x, 0 <= x ->
    walk_displacement ds ms n (n+x) a =
    walk_displacement ds ms n n a + walk_displacement ds ms n x a).
  { intros x Hx. unfold walk_displacement.
    rewrite !walk_fold_map__factor_transition_29_32.
    change (Sum.sum (fun s => 0 <= s < n+x)
      (fun s => if Z.eqb (Znth (s mod n) ds 0) (a+1)
                then Znth (s mod n) ms 0 else 0) =
      Sum.sum (fun s => 0 <= s < n)
      (fun s => if Z.eqb (Znth (s mod n) ds 0) (a+1)
                then Znth (s mod n) ms 0 else 0) +
      Sum.sum (fun s => 0 <= s < x)
      (fun s => if Z.eqb (Znth (s mod n) ds 0) (a+1)
                then Znth (s mod n) ms 0 else 0)).
    rewrite (sum_Z_range_split 0 n (n+x)) by lia.
    f_equal.
    replace (n+x) with (x+n) by lia.
    rewrite (sum_Z_range_shift 0 x n).
    apply sum_Z_range_ext. intros s Hs.
    rewrite Z.add_mod by lia. rewrite Z.mod_same by lia.
    rewrite Z.add_0_r, Z.mod_mod by lia. reflexivity. }
  assert (Eq : q = Z.of_nat (Z.to_nat q)) by lia.
  rewrite Eq. generalize (Z.to_nat q) as m. intros m.
  induction m as [|m IH].
  - simpl; ring.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat m)*n+u) with (n+(Z.of_nat m*n+u)) by ring.
    rewrite Hstep by nia. rewrite IH. ring.
Qed.

Lemma walk_factor_prefix_extend__factor_transition_29_32 :
  forall ws ds ms n r j cs bs C B,
  0 <= j < 10 -> Zlength cs = 10 -> Zlength bs = 10 ->
  WalkFactors ws ds ms n r j cs bs ->
  -1000000 <= C <= 1000000000 -> 0 <= B <= 500000 ->
  (forall t, 0 <= t -> walk_axis_count ws ds ms n ((t+1)*n+r) j = Z.max 0 (C-B*t)) ->
  WalkFactors ws ds ms n r (j+1) (replace_Znth j C cs) (replace_Znth j B bs).
Proof.
  intros ws ds ms n r j cs bs C B Hj Hcs Hbs Hf HC HB Hcount a Ha.
  destruct (Z.eq_dec a j) as [->|Hne].
  - rewrite !Znth_replace_Znth_Same by lia. repeat split; try lia. exact Hcount.
  - rewrite !Znth_replace_Znth_Diff by lia. apply Hf. lia.
Qed.

Lemma walk_horizon_prefix_extend__factor_transition_29_32 :
  forall cs bs j initial valid last C B,
  0 <= j < 10 -> Zlength cs = 10 -> Zlength bs = 10 ->
  WalkHorizon cs bs j initial valid last ->
  0 < C <= 1000000000 -> 0 < B -> (C-1)/B < last ->
  WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs)
    (j+1) initial valid ((C-1)/B).
Proof.
  intros cs bs j initial valid last C B Hj Hcs Hbs Hh HC HB Hlt.
  destruct Hh as [Hlast [Hvalid [Hiff Htime]]].
  pose proof (Z.div_mod (C-1) B ltac:(lia)) as Hdivmod.
  pose proof (Z.mod_pos_bound (C-1) B HB) as Hmod.
  assert (Hquot : 0 <= (C-1)/B) by (apply Z.div_pos; lia).
  assert (Hqbound : (C-1)/B <= 1000000000) by nia.
  assert (Hdiv : forall t, 0 <= t -> (0 < C-B*t <-> t <= (C-1)/B)).
  { intros t Ht. nia. }
  assert (Hp : forall t,
    (forall a, 0 <= a < j+1 ->
      0 < Znth a (replace_Znth j C cs) 0-Znth a (replace_Znth j B bs) 0*t) <->
    (forall a, 0 <= a < j -> 0 < Znth a cs 0-Znth a bs 0*t) /\ 0 < C-B*t).
  { intros t. split.
    - intros H. split.
      + intros a Ha. specialize (H a ltac:(lia)).
        rewrite !Znth_replace_Znth_Diff in H by lia. exact H.
      + specialize (H j ltac:(lia)). rewrite !Znth_replace_Znth_Same in H by lia. exact H.
    - intros [H Hnew] a Ha. destruct (Z.eq_dec a j) as [->|Hne].
      + rewrite !Znth_replace_Znth_Same by lia. exact Hnew.
      + rewrite !Znth_replace_Znth_Diff by lia. apply H. lia. }
  assert (Hp0 : (forall a, 0 <= a < j+1 -> 0 < Znth a (replace_Znth j C cs) 0) <->
    (forall a, 0 <= a < j -> 0 < Znth a cs 0)).
  { split; intros H a Ha.
    - specialize (H a ltac:(lia)).
      rewrite Znth_replace_Znth_Diff in H by lia. exact H.
    - destruct (Z.eq_dec a j) as [->|Hne].
      + rewrite Znth_replace_Znth_Same by lia. lia.
      + rewrite Znth_replace_Znth_Diff by lia. apply H. lia. }
  unfold WalkHorizon. split; [lia|]. split; [exact Hvalid|]. split.
  - rewrite Hp0. exact Hiff.
  - intros Hv t Ht. rewrite Hp. split.
    + intros [Hold Hnew]. left. apply Hdiv; assumption.
    + intros [Htq|[Hhuge Hz]].
      * split.
        -- apply (proj2 (Htime Hv t Ht)). left. lia.
        -- apply Hdiv; assumption.
      * specialize (Hz j ltac:(lia)). rewrite Znth_replace_Znth_Same in Hz by lia. lia.
Qed.

Lemma walk_Zrange_length__factor_transition_29_32 : forall lo hi,
  Zlength (Zrange lo hi) = Z.max 0 (hi-lo).
Proof.
  assert (H : forall m lo, length (Zrange_aux lo m) = m).
  { induction m; intros; simpl; [reflexivity|rewrite IHm; reflexivity]. }
  intros. unfold Zrange. rewrite Zlength_correct, H. lia.
Qed.

Lemma walk_count_extrema__factor_transition_29_32 :
  forall ws ds ms n t a lo hi,
  lo <= 0 -> 0 <= hi ->
  (forall u, 0 <= u <= t -> lo <= walk_displacement ds ms n u a <= hi) ->
  (exists u, 0 <= u <= t /\ walk_displacement ds ms n u a = lo) ->
  (exists u, 0 <= u <= t /\ walk_displacement ds ms n u a = hi) ->
  walk_axis_count ws ds ms n t a = Z.max 0 (Znth a ws 0-(hi-lo)).
Proof.
  intros ws ds ms n t a lo hi Hlo Hhi Hb [u [Hu Eu]] [v [Hv Ev]].
  assert (He : forall x, (forall s, 0 <= s <= t ->
    1 <= x + walk_displacement ds ms n s a <= Znth a ws 0) <->
    1-lo <= x <= Znth a ws 0-hi).
  { intros x; split.
    - intros Hx. pose proof (Hx u Hu). pose proof (Hx v Hv). lia.
    - intros Hx s Hs. pose proof (Hb s Hs). lia. }
  unfold walk_axis_count.
  assert (Hp : Permutation
    (filter (fun x => if Sum.prop_dec
      (forall s, 0 <= s <= t -> 1 <= x+walk_displacement ds ms n s a <= Znth a ws 0)
      then true else false) (Zrange 1 (Znth a ws 0+1)))
    (Zrange (1-lo) (Znth a ws 0-hi+1))).
  { apply NoDup_Permutation.
    - apply NoDup_filter. apply NoDup_Zrange.
    - apply NoDup_Zrange.
    - intros x. rewrite filter_In, <- !In_Zrange.
      destruct (Sum.prop_dec (forall s, 0 <= s <= t ->
        1 <= x+walk_displacement ds ms n s a <= Znth a ws 0)) as [Hx|Hx].
      + change ((1 <= x < Znth a ws 0+1 /\ true=true) <->
          1-lo <= x < Znth a ws 0-hi+1).
        apply He in Hx. split; intros Hrange; repeat split; try reflexivity; lia.
      + change ((1 <= x < Znth a ws 0+1 /\ false=true) <->
          1-lo <= x < Znth a ws 0-hi+1).
        split; intros Hbad; [destruct Hbad; discriminate|].
        exfalso. apply Hx. apply He. lia. }
  apply Permutation_length in Hp.
  rewrite !Zlength_correct.
  rewrite Hp. rewrite <- Zlength_correct.
  rewrite walk_Zrange_length__factor_transition_29_32. f_equal. ring.
Qed.

Lemma walk_periodic_axis_count__factor_transition_29_32 :
  forall ws ds ms n r axes p l h p' l' h' a,
  0 < n -> 0 <= r < n -> 0 <= a < axes ->
  WalkExtrema ds ms n n axes p l h ->
  WalkExtrema ds ms n r axes p' l' h' ->
  0 <= Znth a p 0 -> Znth a h' 0 + Znth a p 0 <= Znth a h 0 ->
  forall q, 0 <= q ->
  walk_axis_count ws ds ms n ((q+1)*n+r) a =
  Z.max 0 (Znth a ws 0-(Znth a h 0-Znth a l 0)-Znth a p 0*q).
Proof.
  intros ws ds ms n r axes p l h p' l' h' a Hn Hr Ha Hcycle Hprefix Hd Hextra q Hq.
  destruct (Hcycle a Ha) as [Ep [Hl [Hh [Hb [[ul [Hul Eul]] [uh [Huh Euh]]]]]]].
  destruct (Hprefix a Ha) as [Ep' [Hl' [Hh' [Hb' [El' Eh']]]]].
  assert (Hbound : forall u, 0 <= u <= (q+1)*n+r ->
    Znth a l 0 <= walk_displacement ds ms n u a <= q*Znth a p 0+Znth a h 0).
  { intros u Hu.
    pose proof (Z.mod_pos_bound u n Hn) as Hmod.
    pose proof (Z.div_mod u n ltac:(lia)) as Heq.
    assert (Hdiv : 0 <= u/n) by (apply Z.div_pos; lia).
    assert (Hdivub : u/n <= q+1) by nia.
    replace u with ((u/n)*n+(u mod n)) by nia.
    rewrite walk_displacement_periodic__factor_transition_29_32 by lia.
    rewrite <- Ep.
    destruct (Z.eq_dec (u/n) (q+1)) as [He|He].
    - assert (Hmr : 0 <= u mod n <= r) by nia.
      pose proof (Hb' (u mod n) Hmr) as Hbpre.
      pose proof (Hb (u mod n) ltac:(lia)) as Hbcyc.
      rewrite He. nia.
    - pose proof (Hb (u mod n) ltac:(lia)) as Hbc. nia. }
  assert (Ehigh : walk_displacement ds ms n (q*n+uh) a = q*Znth a p 0+Znth a h 0).
  { rewrite walk_displacement_periodic__factor_transition_29_32 by lia.
    rewrite <- Ep, Euh. reflexivity. }
  replace (Znth a ws 0-(Znth a h 0-Znth a l 0)-Znth a p 0*q)
    with (Znth a ws 0-((q*Znth a p 0+Znth a h 0)-Znth a l 0)) by ring.
  eapply walk_count_extrema__factor_transition_29_32.
  - lia.
  - nia.
  - exact Hbound.
  - exists ul. split; [nia|exact Eul].
  - exists (q*n+uh). split; [nia|exact Ehigh].
Qed.

Lemma polynomial_add_constant_eval__affine_interpolation : forall a p x,
  (fun (p : list Z) (x : Z) => fold_right (fun a r => a+x*r) 0 p)
    ((fun (a : Z) (p : list Z) => match p with [] => [a] | b :: r => (a+b) :: r end) a p) x =
  a + (fun (p : list Z) (x : Z) => fold_right (fun a r => a+x*r) 0 p) p x.
Proof. intros a [|b r] x; cbn [fold_right]; ring. Qed.
Lemma polynomial_linear_eval__affine_interpolation : forall p c b x,
  (fun (p : list Z) (x : Z) => fold_right (fun a r => a+x*r) 0 p)
    ((fun (c b : Z) (p : list Z) => fold_right (fun a r => c*a :: match r with [] => [-b*a] | v :: s => (-b*a+v) :: s end) [0] p) c b p) x =
  (c-b*x) * (fun (p : list Z) (x : Z) => fold_right (fun a r => a+x*r) 0 p) p x.
Proof.
  induction p as [|a r IH]; intros c b x;
    cbn [fold_right].
  - ring.
  - rewrite polynomial_add_constant_eval__affine_interpolation, IH. ring.
Qed.
Lemma polynomial_linear_length__affine_interpolation : forall p c b,
  length ((fun (c b : Z) (p : list Z) => fold_right (fun a r => c*a :: match r with [] => [-b*a] | v :: s => (-b*a+v) :: s end) [0] p) c b p) = S (length p).
Proof.
  induction p as [|a r IH]; intros c b.
  - reflexivity.
  - cbn [fold_right].
    pose proof (IH c b) as H.
    destruct ((fun (c b : Z) (p : list Z) => fold_right (fun a r => c*a :: match r with [] => [-b*a] | v :: s => (-b*a+v) :: s end) [0] p) c b r) as [|z q];
      cbn in *; lia.
Qed.
Lemma product_polynomial__affine_interpolation : forall (l : list Z) (c b : Z -> Z),
  exists p, length p = S (length l) /\ forall x,
    (fun (p : list Z) (x : Z) => fold_right (fun a r => a+x*r) 0 p) p x =
    fold_right Z.mul 1 (map (fun i => c i-b i*x) l).
Proof.
  induction l as [|i r IH]; intros c b.
  - exists [1]. split; [reflexivity|]. intros x.
    cbn [map fold_right]. ring.
  - destruct (IH c b) as [p [Hp He]].
    exists ((fun (c b : Z) (p : list Z) => fold_right (fun a r => c*a :: match r with [] => [-b*a] | v :: s => (-b*a+v) :: s end) [0] p) (c i) (b i) p).
    split.
    + rewrite polynomial_linear_length__affine_interpolation, Hp. reflexivity.
    + intros x. rewrite polynomial_linear_eval__affine_interpolation, He.
      reflexivity.
Qed.
Lemma range_aux_length__affine_interpolation : forall n lo,
  length (Zrange_aux lo n) = n.
Proof. induction n; intros; cbn [Zrange_aux length]; [reflexivity|rewrite IHn; reflexivity]. Qed.
Lemma affine_product_polynomial__affine_interpolation : forall cs bs k,
  0 <= k -> exists p,
  length p = S (Z.to_nat k) /\ forall x,
    (fun (p : list Z) (x : Z) => fold_right (fun a r => a+x*r) 0 p) p x = affine_product cs bs x k.
Proof.
  intros cs bs k Hk.
  destruct (product_polynomial__affine_interpolation (Zrange 0 k)
    (fun i => Znth i cs 0) (fun i => Znth i bs 0)) as [p [Hp He]].
  exists p. split; [|exact He].
  unfold Zrange in Hp. rewrite range_aux_length__affine_interpolation in Hp.
  replace (k-0) with k in Hp by lia. exact Hp.
Qed.
Lemma fold_sum_linear__affine_interpolation : forall (l : list Z) f g a b,
  fold_right Z.add 0 (map (fun t => a*f t+b*g t) l) =
  a*fold_right Z.add 0 (map f l)+b*fold_right Z.add 0 (map g l).
Proof. induction l; intros; cbn [map fold_right]; [ring|rewrite IHl; ring]. Qed.
Lemma fold_sum_ext__affine_interpolation : forall (l : list Z) f g,
  (forall t, In t l -> f t=g t) ->
  fold_right Z.add 0 (map f l)=fold_right Z.add 0 (map g l).
Proof.
  induction l as [|a r IH]; intros f g H; [reflexivity|].
  cbn [map fold_right]. rewrite (H a (or_introl eq_refl)).
  rewrite (IH f g); [reflexivity|]. intros t Ht. apply H. right. exact Ht.
Qed.
Lemma sum_function_step__affine_interpolation : forall f x,
  0 <= x -> (fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) f (x+1) =
    (fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) f x+f (x+1).
Proof.
  intros f x Hx. cbn beta.
  replace (x+1+1) with ((x+1)+1) by ring.
  rewrite walk_range_app__factor_transition_21_24 by lia.
  rewrite map_app, fold_right_app.
  change (fold_right Z.add (f (x+1)+0) (map f (Zrange 0 (x+1))) =
    fold_right Z.add 0 (map f (Zrange 0 (x+1)))+f (x+1)).
  generalize (map f (Zrange 0 (x+1))). intros l.
  induction l; cbn [fold_right]; [ring|rewrite IHl; ring].
Qed.
Lemma scaled_lagrange_ext__affine_interpolation : forall f g d x,
  (forall i, 0<=i<=d -> f i=g i) ->
  (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) f d x =
  (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) g d x.
Proof.
  intros f g d x H. cbn beta.
  apply fold_sum_ext__affine_interpolation. intros i Hi.
  apply In_Zrange in Hi. rewrite H by lia. reflexivity.
Qed.
Lemma scaled_lagrange_linear__affine_interpolation : forall f g d x a b,
  (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) (fun t => a*f t+b*g t) d x =
    a*(fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) f d x +
    b*(fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) g d x.
Proof.
  intros f g d x a b. cbn beta.
  transitivity (fold_right Z.add 0
    (map (fun i => a*((small_factorial d /
      (small_factorial i*small_factorial(d-i))*(if Z.even(d-i) then 1 else -1))*
      interpolation_product x 0 i*interpolation_product x (i+1) (d+1)*f i)+
      b*((small_factorial d /
      (small_factorial i*small_factorial(d-i))*(if Z.even(d-i) then 1 else -1))*
      interpolation_product x 0 i*interpolation_product x (i+1) (d+1)*g i))
      (Zrange 0 (d+1)))).
  - apply fold_sum_ext__affine_interpolation. intros. ring.
  - apply fold_sum_linear__affine_interpolation.
Qed.

(** Finite algebra certificates: the degree never exceeds eleven. *)
Lemma power_lagrange_step__affine_interpolation :
  let S := (fun (q : nat) (x : Z) => (fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) (fun t => t^(Z.of_nat q)) x) in
  let L := (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) in
  forall (q d : nat) x, (q<d)%nat -> (d<=11)%nat ->
  L (S q) (Z.of_nat d) (x+1)-L (S q) (Z.of_nat d) x =
  small_factorial (Z.of_nat d)*(x+1)^(Z.of_nat q).
Proof.
  cbn zeta beta. intros q d x Hq Hd.
  assert (Hd0 : d=1%nat \/ d=2%nat \/ d=3%nat \/ d=4%nat \/ d=5%nat \/ d=6%nat \/ d=7%nat \/ d=8%nat \/ d=9%nat \/ d=10%nat \/ d=11%nat) by lia.
  destruct Hd0 as [Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|Hd0]]]]]]]]]]; subst d.
  - assert (Hq0 : q=0%nat) by lia. subst q.
    change (((-1)*1*(((x+1)-1)*1)*1+(1*(((x+1)-0)*1)*1*2+0))-((-1)*1*((x-1)*1)*1+(1*((x-0)*1)*1*2+0))=1*(x+1)^0). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat) by lia. destruct Hq0 as [Hq0|Hq0]; subst q.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*1))*1+((-2)*(((x+1)-0)*1)*(((x+1)-2)*1)*2+(1*(((x+1)-0)*(((x+1)-1)*1))*1*3+0)))-(1*1*((x-1)*((x-2)*1))*1+((-2)*((x-0)*1)*((x-2)*1)*2+(1*((x-0)*((x-1)*1))*1*3+0)))=2*(x+1)^0). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*1))*0+((-2)*(((x+1)-0)*1)*(((x+1)-2)*1)*1+(1*(((x+1)-0)*(((x+1)-1)*1))*1*3+0)))-(1*1*((x-1)*((x-2)*1))*0+((-2)*((x-0)*1)*((x-2)*1)*1+(1*((x-0)*((x-1)*1))*1*3+0)))=2*(x+1)^1). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat) by lia. destruct Hq0 as [Hq0|[Hq0|Hq0]]; subst q.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1)))*1+(3*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*1))*2+((-3)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*1)*3+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*1*4+0))))-((-1)*1*((x-1)*((x-2)*((x-3)*1)))*1+(3*((x-0)*1)*((x-2)*((x-3)*1))*2+((-3)*((x-0)*((x-1)*1))*((x-3)*1)*3+(1*((x-0)*((x-1)*((x-2)*1)))*1*4+0))))=6*(x+1)^0). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1)))*0+(3*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*1))*1+((-3)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*1)*3+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*1*6+0))))-((-1)*1*((x-1)*((x-2)*((x-3)*1)))*0+(3*((x-0)*1)*((x-2)*((x-3)*1))*1+((-3)*((x-0)*((x-1)*1))*((x-3)*1)*3+(1*((x-0)*((x-1)*((x-2)*1)))*1*6+0))))=6*(x+1)^1). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1)))*0+(3*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*1))*1+((-3)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*1)*5+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*1*14+0))))-((-1)*1*((x-1)*((x-2)*((x-3)*1)))*0+(3*((x-0)*1)*((x-2)*((x-3)*1))*1+((-3)*((x-0)*((x-1)*1))*((x-3)*1)*5+(1*((x-0)*((x-1)*((x-2)*1)))*1*14+0))))=6*(x+1)^2). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|Hq0]]]; subst q.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1))))*1+((-4)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))*2+(6*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*1))*3+((-4)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*1)*4+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*1*5+0)))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*1))))*1+((-4)*((x-0)*1)*((x-2)*((x-3)*((x-4)*1)))*2+(6*((x-0)*((x-1)*1))*((x-3)*((x-4)*1))*3+((-4)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*1)*4+(1*((x-0)*((x-1)*((x-2)*((x-3)*1))))*1*5+0)))))=24*(x+1)^0). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1))))*0+((-4)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))*1+(6*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*1))*3+((-4)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*1)*6+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*1*10+0)))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*1))))*0+((-4)*((x-0)*1)*((x-2)*((x-3)*((x-4)*1)))*1+(6*((x-0)*((x-1)*1))*((x-3)*((x-4)*1))*3+((-4)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*1)*6+(1*((x-0)*((x-1)*((x-2)*((x-3)*1))))*1*10+0)))))=24*(x+1)^1). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1))))*0+((-4)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))*1+(6*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*1))*5+((-4)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*1)*14+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*1*30+0)))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*1))))*0+((-4)*((x-0)*1)*((x-2)*((x-3)*((x-4)*1)))*1+(6*((x-0)*((x-1)*1))*((x-3)*((x-4)*1))*5+((-4)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*1)*14+(1*((x-0)*((x-1)*((x-2)*((x-3)*1))))*1*30+0)))))=24*(x+1)^2). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1))))*0+((-4)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))*1+(6*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*1))*9+((-4)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*1)*36+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*1*100+0)))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*1))))*0+((-4)*((x-0)*1)*((x-2)*((x-3)*((x-4)*1)))*1+(6*((x-0)*((x-1)*1))*((x-3)*((x-4)*1))*9+((-4)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*1)*36+(1*((x-0)*((x-1)*((x-2)*((x-3)*1))))*1*100+0)))))=24*(x+1)^3). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]; subst q.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))))*1+(5*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))*2+((-10)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))*3+(10*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*1))*4+((-5)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*1)*5+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*1*6+0))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1)))))*1+(5*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))*2+((-10)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*1)))*3+(10*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*1))*4+((-5)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*1)*5+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*1*6+0))))))=120*(x+1)^0). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))))*0+(5*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))*1+((-10)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))*3+(10*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*1))*6+((-5)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*1)*10+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*1*15+0))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1)))))*0+(5*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))*1+((-10)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*1)))*3+(10*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*1))*6+((-5)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*1)*10+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*1*15+0))))))=120*(x+1)^1). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))))*0+(5*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))*1+((-10)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))*5+(10*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*1))*14+((-5)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*1)*30+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*1*55+0))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1)))))*0+(5*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))*1+((-10)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*1)))*5+(10*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*1))*14+((-5)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*1)*30+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*1*55+0))))))=120*(x+1)^2). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))))*0+(5*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))*1+((-10)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))*9+(10*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*1))*36+((-5)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*1)*100+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*1*225+0))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1)))))*0+(5*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))*1+((-10)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*1)))*9+(10*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*1))*36+((-5)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*1)*100+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*1*225+0))))))=120*(x+1)^3). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))))*0+(5*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))*1+((-10)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1)))*17+(10*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*1))*98+((-5)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*1)*354+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*1*979+0))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1)))))*0+(5*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))*1+((-10)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*1)))*17+(10*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*1))*98+((-5)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*1)*354+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*1*979+0))))))=120*(x+1)^4). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]; subst q.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))))*1+((-6)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))*2+(15*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))*3+((-20)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))*4+(15*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*1))*5+((-6)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*1)*6+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*1*7+0)))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1))))))*1+((-6)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))*2+(15*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*1))))*3+((-20)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*1)))*4+(15*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*1))*5+((-6)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*1)*6+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*1*7+0)))))))=720*(x+1)^0). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))))*0+((-6)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))*1+(15*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))*3+((-20)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))*6+(15*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*1))*10+((-6)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*1)*15+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*1*21+0)))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1))))))*0+((-6)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))*1+(15*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*1))))*3+((-20)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*1)))*6+(15*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*1))*10+((-6)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*1)*15+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*1*21+0)))))))=720*(x+1)^1). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))))*0+((-6)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))*1+(15*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))*5+((-20)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))*14+(15*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*1))*30+((-6)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*1)*55+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*1*91+0)))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1))))))*0+((-6)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))*1+(15*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*1))))*5+((-20)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*1)))*14+(15*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*1))*30+((-6)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*1)*55+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*1*91+0)))))))=720*(x+1)^2). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))))*0+((-6)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))*1+(15*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))*9+((-20)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))*36+(15*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*1))*100+((-6)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*1)*225+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*1*441+0)))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1))))))*0+((-6)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))*1+(15*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*1))))*9+((-20)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*1)))*36+(15*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*1))*100+((-6)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*1)*225+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*1*441+0)))))))=720*(x+1)^3). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))))*0+((-6)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))*1+(15*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))*17+((-20)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))*98+(15*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*1))*354+((-6)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*1)*979+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*1*2275+0)))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1))))))*0+((-6)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))*1+(15*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*1))))*17+((-20)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*1)))*98+(15*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*1))*354+((-6)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*1)*979+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*1*2275+0)))))))=720*(x+1)^4). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))))*0+((-6)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))*1+(15*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1))))*33+((-20)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))*276+(15*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*1))*1300+((-6)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*1)*4425+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*1*12201+0)))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1))))))*0+((-6)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))*1+(15*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*1))))*33+((-20)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*1)))*276+(15*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*1))*1300+((-6)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*1)*4425+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*1*12201+0)))))))=720*(x+1)^5). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]; subst q.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))))*1+(7*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))*2+((-21)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))*3+(35*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))*4+((-35)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))*5+(21*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*1))*6+((-7)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*1)*7+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*1*8+0))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))))*1+(7*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))*2+((-21)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))*3+(35*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*1))))*4+((-35)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*1)))*5+(21*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*1))*6+((-7)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*1)*7+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*1*8+0))))))))=5040*(x+1)^0). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))))*0+(7*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))*1+((-21)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))*3+(35*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))*6+((-35)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))*10+(21*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*1))*15+((-7)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*1)*21+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*1*28+0))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))))*0+(7*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))*1+((-21)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))*3+(35*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*1))))*6+((-35)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*1)))*10+(21*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*1))*15+((-7)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*1)*21+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*1*28+0))))))))=5040*(x+1)^1). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))))*0+(7*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))*1+((-21)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))*5+(35*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))*14+((-35)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))*30+(21*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*1))*55+((-7)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*1)*91+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*1*140+0))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))))*0+(7*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))*1+((-21)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))*5+(35*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*1))))*14+((-35)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*1)))*30+(21*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*1))*55+((-7)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*1)*91+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*1*140+0))))))))=5040*(x+1)^2). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))))*0+(7*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))*1+((-21)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))*9+(35*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))*36+((-35)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))*100+(21*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*1))*225+((-7)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*1)*441+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*1*784+0))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))))*0+(7*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))*1+((-21)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))*9+(35*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*1))))*36+((-35)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*1)))*100+(21*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*1))*225+((-7)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*1)*441+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*1*784+0))))))))=5040*(x+1)^3). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))))*0+(7*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))*1+((-21)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))*17+(35*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))*98+((-35)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))*354+(21*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*1))*979+((-7)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*1)*2275+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*1*4676+0))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))))*0+(7*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))*1+((-21)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))*17+(35*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*1))))*98+((-35)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*1)))*354+(21*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*1))*979+((-7)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*1)*2275+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*1*4676+0))))))))=5040*(x+1)^4). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))))*0+(7*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))*1+((-21)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))*33+(35*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))*276+((-35)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))*1300+(21*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*1))*4425+((-7)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*1)*12201+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*1*29008+0))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))))*0+(7*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))*1+((-21)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))*33+(35*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*1))))*276+((-35)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*1)))*1300+(21*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*1))*4425+((-7)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*1)*12201+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*1*29008+0))))))))=5040*(x+1)^5). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))))*0+(7*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))*1+((-21)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))))*65+(35*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))*794+((-35)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1)))*4890+(21*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*1))*20515+((-7)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*1)*67171+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*1*184820+0))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))))*0+(7*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))*1+((-21)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1)))))*65+(35*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*1))))*794+((-35)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*1)))*4890+(21*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*1))*20515+((-7)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*1)*67171+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*1*184820+0))))))))=5040*(x+1)^6). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat \/ q=7%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]]; subst q.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))))*1+((-8)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))*2+(28*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))*3+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))*4+(70*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))*5+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))*6+(28*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*1))*7+((-8)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*1)*8+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*1*9+0)))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))))*1+((-8)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))*2+(28*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))*3+((-56)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))*4+(70*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*1))))*5+((-56)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*1)))*6+(28*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*1))*7+((-8)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*1)*8+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*1*9+0)))))))))=40320*(x+1)^0). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))))*0+((-8)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))*1+(28*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))*3+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))*6+(70*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))*10+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))*15+(28*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*1))*21+((-8)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*1)*28+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*1*36+0)))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))))*0+((-8)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))*1+(28*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))*3+((-56)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))*6+(70*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*1))))*10+((-56)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*1)))*15+(28*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*1))*21+((-8)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*1)*28+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*1*36+0)))))))))=40320*(x+1)^1). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))))*0+((-8)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))*1+(28*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))*5+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))*14+(70*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))*30+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))*55+(28*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*1))*91+((-8)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*1)*140+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*1*204+0)))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))))*0+((-8)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))*1+(28*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))*5+((-56)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))*14+(70*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*1))))*30+((-56)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*1)))*55+(28*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*1))*91+((-8)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*1)*140+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*1*204+0)))))))))=40320*(x+1)^2). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))))*0+((-8)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))*1+(28*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))*9+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))*36+(70*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))*100+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))*225+(28*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*1))*441+((-8)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*1)*784+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*1*1296+0)))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))))*0+((-8)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))*1+(28*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))*9+((-56)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))*36+(70*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*1))))*100+((-56)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*1)))*225+(28*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*1))*441+((-8)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*1)*784+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*1*1296+0)))))))))=40320*(x+1)^3). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))))*0+((-8)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))*1+(28*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))*17+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))*98+(70*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))*354+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))*979+(28*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*1))*2275+((-8)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*1)*4676+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*1*8772+0)))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))))*0+((-8)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))*1+(28*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))*17+((-56)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))*98+(70*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*1))))*354+((-56)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*1)))*979+(28*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*1))*2275+((-8)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*1)*4676+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*1*8772+0)))))))))=40320*(x+1)^4). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))))*0+((-8)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))*1+(28*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))*33+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))*276+(70*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))*1300+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))*4425+(28*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*1))*12201+((-8)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*1)*29008+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*1*61776+0)))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))))*0+((-8)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))*1+(28*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))*33+((-56)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))*276+(70*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*1))))*1300+((-56)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*1)))*4425+(28*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*1))*12201+((-8)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*1)*29008+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*1*61776+0)))))))))=40320*(x+1)^5). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))))*0+((-8)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))*1+(28*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))*65+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))*794+(70*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))*4890+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))*20515+(28*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*1))*67171+((-8)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*1)*184820+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*1*446964+0)))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))))*0+((-8)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))*1+(28*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))*65+((-56)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))*794+(70*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*1))))*4890+((-56)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*1)))*20515+(28*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*1))*67171+((-8)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*1)*184820+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*1*446964+0)))))))))=40320*(x+1)^6). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))))*0+((-8)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))*1+(28*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))))*129+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))*2316+(70*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1))))*18700+((-56)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))*96825+(28*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*1))*376761+((-8)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*1)*1200304+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*1*3297456+0)))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))))*0+((-8)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))*1+(28*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1))))))*129+((-56)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))*2316+(70*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*1))))*18700+((-56)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*1)))*96825+(28*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*1))*376761+((-8)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*1)*1200304+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*1*3297456+0)))))))))=40320*(x+1)^7). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat \/ q=7%nat \/ q=8%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]]]; subst q.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))))*1+(9*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))*2+((-36)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))*3+(84*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))*4+((-126)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))*5+(126*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))*6+((-84)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))*7+(36*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*1))*8+((-9)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*1)*9+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*1*10+0))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))))*1+(9*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))*2+((-36)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))*3+(84*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))*4+((-126)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))*5+(126*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*1))))*6+((-84)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*1)))*7+(36*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*1))*8+((-9)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*1)*9+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*1*10+0))))))))))=362880*(x+1)^0). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))))*0+(9*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))*1+((-36)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))*3+(84*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))*6+((-126)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))*10+(126*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))*15+((-84)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))*21+(36*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*1))*28+((-9)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*1)*36+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*1*45+0))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))))*0+(9*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))*1+((-36)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))*3+(84*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))*6+((-126)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))*10+(126*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*1))))*15+((-84)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*1)))*21+(36*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*1))*28+((-9)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*1)*36+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*1*45+0))))))))))=362880*(x+1)^1). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))))*0+(9*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))*1+((-36)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))*5+(84*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))*14+((-126)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))*30+(126*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))*55+((-84)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))*91+(36*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*1))*140+((-9)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*1)*204+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*1*285+0))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))))*0+(9*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))*1+((-36)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))*5+(84*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))*14+((-126)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))*30+(126*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*1))))*55+((-84)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*1)))*91+(36*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*1))*140+((-9)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*1)*204+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*1*285+0))))))))))=362880*(x+1)^2). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))))*0+(9*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))*1+((-36)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))*9+(84*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))*36+((-126)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))*100+(126*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))*225+((-84)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))*441+(36*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*1))*784+((-9)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*1)*1296+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*1*2025+0))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))))*0+(9*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))*1+((-36)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))*9+(84*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))*36+((-126)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))*100+(126*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*1))))*225+((-84)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*1)))*441+(36*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*1))*784+((-9)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*1)*1296+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*1*2025+0))))))))))=362880*(x+1)^3). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))))*0+(9*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))*1+((-36)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))*17+(84*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))*98+((-126)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))*354+(126*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))*979+((-84)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))*2275+(36*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*1))*4676+((-9)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*1)*8772+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*1*15333+0))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))))*0+(9*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))*1+((-36)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))*17+(84*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))*98+((-126)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))*354+(126*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*1))))*979+((-84)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*1)))*2275+(36*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*1))*4676+((-9)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*1)*8772+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*1*15333+0))))))))))=362880*(x+1)^4). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))))*0+(9*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))*1+((-36)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))*33+(84*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))*276+((-126)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))*1300+(126*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))*4425+((-84)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))*12201+(36*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*1))*29008+((-9)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*1)*61776+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*1*120825+0))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))))*0+(9*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))*1+((-36)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))*33+(84*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))*276+((-126)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))*1300+(126*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*1))))*4425+((-84)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*1)))*12201+(36*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*1))*29008+((-9)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*1)*61776+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*1*120825+0))))))))))=362880*(x+1)^5). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))))*0+(9*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))*1+((-36)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))*65+(84*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))*794+((-126)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))*4890+(126*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))*20515+((-84)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))*67171+(36*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*1))*184820+((-9)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*1)*446964+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*1*978405+0))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))))*0+(9*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))*1+((-36)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))*65+(84*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))*794+((-126)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))*4890+(126*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*1))))*20515+((-84)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*1)))*67171+(36*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*1))*184820+((-9)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*1)*446964+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*1*978405+0))))))))))=362880*(x+1)^6). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))))*0+(9*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))*1+((-36)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))*129+(84*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))*2316+((-126)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))*18700+(126*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))*96825+((-84)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))*376761+(36*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*1))*1200304+((-9)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*1)*3297456+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*1*8080425+0))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))))*0+(9*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))*1+((-36)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))*129+(84*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))*2316+((-126)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))*18700+(126*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*1))))*96825+((-84)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*1)))*376761+(36*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*1))*1200304+((-9)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*1)*3297456+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*1*8080425+0))))))))))=362880*(x+1)^7). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))))*0+(9*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))*1+((-36)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))))*257+(84*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))*6818+((-126)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))))*72354+(126*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))*462979+((-84)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1)))*2142595+(36*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*1))*7907396+((-9)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*1)*24684612+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*1*67731333+0))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))))*0+(9*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))*1+((-36)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))))*257+(84*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))*6818+((-126)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1)))))*72354+(126*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*1))))*462979+((-84)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*1)))*2142595+(36*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*1))*7907396+((-9)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*1)*24684612+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*1*67731333+0))))))))))=362880*(x+1)^8). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat \/ q=7%nat \/ q=8%nat \/ q=9%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]]]]; subst q.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*1+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*2+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*3+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*4+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*5+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*6+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*7+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*8+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*9+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*10+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*11+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*1+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*2+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*3+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*4+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*5+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*6+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*7+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*8+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*9+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*10+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*11+0)))))))))))=3628800*(x+1)^0). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*0+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*1+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*3+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*6+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*10+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*15+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*21+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*28+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*36+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*45+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*55+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*0+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*1+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*3+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*6+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*10+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*15+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*21+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*28+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*36+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*45+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*55+0)))))))))))=3628800*(x+1)^1). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*0+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*1+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*5+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*14+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*30+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*55+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*91+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*140+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*204+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*285+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*385+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*0+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*1+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*5+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*14+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*30+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*55+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*91+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*140+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*204+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*285+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*385+0)))))))))))=3628800*(x+1)^2). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*0+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*1+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*9+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*36+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*100+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*225+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*441+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*784+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*1296+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*2025+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*3025+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*0+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*1+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*9+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*36+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*100+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*225+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*441+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*784+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*1296+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*2025+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*3025+0)))))))))))=3628800*(x+1)^3). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*0+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*1+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*17+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*98+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*354+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*979+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*2275+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*4676+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*8772+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*15333+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*25333+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*0+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*1+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*17+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*98+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*354+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*979+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*2275+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*4676+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*8772+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*15333+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*25333+0)))))))))))=3628800*(x+1)^4). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*0+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*1+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*33+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*276+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*1300+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*4425+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*12201+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*29008+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*61776+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*120825+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*220825+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*0+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*1+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*33+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*276+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*1300+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*4425+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*12201+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*29008+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*61776+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*120825+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*220825+0)))))))))))=3628800*(x+1)^5). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*0+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*1+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*65+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*794+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*4890+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*20515+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*67171+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*184820+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*446964+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*978405+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*1978405+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*0+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*1+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*65+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*794+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*4890+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*20515+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*67171+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*184820+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*446964+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*978405+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*1978405+0)))))))))))=3628800*(x+1)^6). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*0+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*1+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*129+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*2316+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*18700+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*96825+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*376761+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*1200304+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*3297456+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*8080425+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*18080425+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*0+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*1+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*129+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*2316+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*18700+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*96825+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*376761+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*1200304+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*3297456+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*8080425+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*18080425+0)))))))))))=3628800*(x+1)^7). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*0+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*1+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*257+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*6818+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*72354+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*462979+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*2142595+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*7907396+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*24684612+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*67731333+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*167731333+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*0+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*1+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*257+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*6818+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*72354+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*462979+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*2142595+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*7907396+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*24684612+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*67731333+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*167731333+0)))))))))))=3628800*(x+1)^8). ring.
    + change ((1*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))))*0+((-10)*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))*1+(45*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))))*513+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))*20196+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))))*282340+((-252)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))*2235465+(210*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1))))*12313161+((-120)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))*52666768+(45*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*1))*186884496+((-10)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*1)*574304985+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*1*1574304985+0)))))))))))-(1*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))))*0+((-10)*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))*1+(45*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))))*513+((-120)*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))*20196+(210*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1))))))*282340+((-252)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))*2235465+(210*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*1))))*12313161+((-120)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*1)))*52666768+(45*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*1))*186884496+((-10)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*1)*574304985+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*1*1574304985+0)))))))))))=3628800*(x+1)^9). ring.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat \/ q=7%nat \/ q=8%nat \/ q=9%nat \/ q=10%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]]]]]; subst q.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*1+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*2+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*3+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*4+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*5+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*6+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*7+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*8+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*9+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*10+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*11+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*12+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*1+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*2+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*3+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*4+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*5+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*6+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*7+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*8+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*9+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*10+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*11+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*12+0))))))))))))=39916800*(x+1)^0). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*3+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*6+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*10+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*15+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*21+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*28+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*36+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*45+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*55+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*66+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*3+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*6+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*10+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*15+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*21+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*28+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*36+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*45+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*55+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*66+0))))))))))))=39916800*(x+1)^1). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*5+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*14+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*30+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*55+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*91+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*140+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*204+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*285+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*385+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*506+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*5+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*14+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*30+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*55+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*91+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*140+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*204+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*285+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*385+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*506+0))))))))))))=39916800*(x+1)^2). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*9+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*36+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*100+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*225+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*441+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*784+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*1296+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*2025+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*3025+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*4356+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*9+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*36+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*100+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*225+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*441+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*784+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*1296+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*2025+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*3025+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*4356+0))))))))))))=39916800*(x+1)^3). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*17+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*98+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*354+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*979+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*2275+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*4676+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*8772+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*15333+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*25333+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*39974+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*17+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*98+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*354+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*979+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*2275+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*4676+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*8772+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*15333+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*25333+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*39974+0))))))))))))=39916800*(x+1)^4). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*33+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*276+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*1300+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*4425+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*12201+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*29008+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*61776+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*120825+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*220825+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*381876+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*33+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*276+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*1300+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*4425+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*12201+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*29008+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*61776+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*120825+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*220825+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*381876+0))))))))))))=39916800*(x+1)^5). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*65+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*794+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*4890+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*20515+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*67171+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*184820+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*446964+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*978405+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*1978405+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*3749966+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*65+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*794+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*4890+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*20515+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*67171+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*184820+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*446964+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*978405+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*1978405+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*3749966+0))))))))))))=39916800*(x+1)^6). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*129+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*2316+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*18700+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*96825+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*376761+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*1200304+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*3297456+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*8080425+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*18080425+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*37567596+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*129+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*2316+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*18700+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*96825+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*376761+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*1200304+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*3297456+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*8080425+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*18080425+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*37567596+0))))))))))))=39916800*(x+1)^7). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*257+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*6818+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*72354+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*462979+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*2142595+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*7907396+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*24684612+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*67731333+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*167731333+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*382090214+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*257+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*6818+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*72354+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*462979+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*2142595+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*7907396+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*24684612+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*67731333+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*167731333+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*382090214+0))))))))))))=39916800*(x+1)^8). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*513+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*20196+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*282340+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*2235465+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*12313161+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*52666768+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*186884496+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*574304985+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*1574304985+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*3932252676+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*513+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*20196+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*282340+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*2235465+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*12313161+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*52666768+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*186884496+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*574304985+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*1574304985+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*3932252676+0))))))))))))=39916800*(x+1)^9). ring.
    + change (((-1)*1*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))))*0+(11*(((x+1)-0)*1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))))*1+((-55)*(((x+1)-0)*(((x+1)-1)*1))*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))))*1025+(165*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*1)))*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))))*60074+((-330)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*1))))*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))))*1108650+(462*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*1)))))*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))))*10874275+((-462)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*1))))))*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))))*71340451+(330*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*1)))))))*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1))))*353815700+((-165)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*1))))))))*(((x+1)-9)*(((x+1)-10)*(((x+1)-11)*1)))*1427557524+(55*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*1)))))))))*(((x+1)-10)*(((x+1)-11)*1))*4914341925+((-11)*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*1))))))))))*(((x+1)-11)*1)*14914341925+(1*(((x+1)-0)*(((x+1)-1)*(((x+1)-2)*(((x+1)-3)*(((x+1)-4)*(((x+1)-5)*(((x+1)-6)*(((x+1)-7)*(((x+1)-8)*(((x+1)-9)*(((x+1)-10)*1)))))))))))*1*40851766526+0))))))))))))-((-1)*1*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))))*0+(11*((x-0)*1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))))*1+((-55)*((x-0)*((x-1)*1))*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))))*1025+(165*((x-0)*((x-1)*((x-2)*1)))*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))))*60074+((-330)*((x-0)*((x-1)*((x-2)*((x-3)*1))))*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))))*1108650+(462*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*1)))))*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1))))))*10874275+((-462)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*1))))))*((x-7)*((x-8)*((x-9)*((x-10)*((x-11)*1)))))*71340451+(330*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*1)))))))*((x-8)*((x-9)*((x-10)*((x-11)*1))))*353815700+((-165)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*1))))))))*((x-9)*((x-10)*((x-11)*1)))*1427557524+(55*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*1)))))))))*((x-10)*((x-11)*1))*4914341925+((-11)*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*1))))))))))*((x-11)*1)*14914341925+(1*((x-0)*((x-1)*((x-2)*((x-3)*((x-4)*((x-5)*((x-6)*((x-7)*((x-8)*((x-9)*((x-10)*1)))))))))))*1*40851766526+0))))))))))))=39916800*(x+1)^10). ring.
Qed.
Lemma power_lagrange_zero__affine_interpolation :
  let S := (fun (q : nat) (x : Z) => (fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) (fun t => t^(Z.of_nat q)) x) in
  let L := (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) in
  forall (q d : nat), (q<d)%nat -> (d<=11)%nat ->
  L (S q) (Z.of_nat d) 0 = small_factorial (Z.of_nat d)*S q 0.
Proof.
  cbn zeta beta. intros q d Hq Hd.
  assert (Hd0 : d=1%nat \/ d=2%nat \/ d=3%nat \/ d=4%nat \/ d=5%nat \/ d=6%nat \/ d=7%nat \/ d=8%nat \/ d=9%nat \/ d=10%nat \/ d=11%nat) by lia.
  destruct Hd0 as [Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|Hd0]]]]]]]]]]; subst d.
  - assert (Hq0 : q=0%nat) by lia. subst q. vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat) by lia. destruct Hq0 as [Hq0|Hq0]; subst q; vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat) by lia. destruct Hq0 as [Hq0|[Hq0|Hq0]]; subst q; vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|Hq0]]]; subst q; vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]; subst q; vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]; subst q; vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]; subst q; vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat \/ q=7%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]]; subst q; vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat \/ q=7%nat \/ q=8%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]]]; subst q; vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat \/ q=7%nat \/ q=8%nat \/ q=9%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]]]]; subst q; vm_compute; reflexivity.
  - assert (Hq0 : q=0%nat \/ q=1%nat \/ q=2%nat \/ q=3%nat \/ q=4%nat \/ q=5%nat \/ q=6%nat \/ q=7%nat \/ q=8%nat \/ q=9%nat \/ q=10%nat) by lia. destruct Hq0 as [Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|[Hq0|Hq0]]]]]]]]]]; subst q; vm_compute; reflexivity.
Qed.
Lemma consecutive_lagrange__affine_interpolation :
  let S := (fun (q : nat) (x : Z) => (fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) (fun t => t^(Z.of_nat q)) x) in
  let L := (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) in
  forall (q d : nat) x, (q<d)%nat -> (d<=11)%nat -> 0<=x ->
  small_factorial (Z.of_nat d)*S q x = L (S q) (Z.of_nat d) x.
Proof.
  cbn zeta beta. intros q d x Hq Hd Hx.
  assert (E : forall n : nat,
    small_factorial (Z.of_nat d)*(fun (q : nat) (x : Z) => (fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) (fun t => t^(Z.of_nat q)) x) q (Z.of_nat n) =
    (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) ((fun (q : nat) (x : Z) => (fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) (fun t => t^(Z.of_nat q)) x) q) (Z.of_nat d) (Z.of_nat n)).
  { induction n as [|n IH].
    - symmetry. apply power_lagrange_zero__affine_interpolation; assumption.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat n)) with (Z.of_nat n+1) by lia. cbn beta.
      rewrite sum_function_step__affine_interpolation by lia.
      rewrite Z.mul_add_distr_l, IH.
      pose proof (power_lagrange_step__affine_interpolation q d (Z.of_nat n) Hq Hd) as Hstep.
      cbn zeta beta in Hstep. lia. }
  replace x with (Z.of_nat (Z.to_nat x)) by lia. apply E.
Qed.
Lemma fold_sum_zero__affine_interpolation : forall (l : list Z),
  fold_right Z.add 0 (map (fun _ => 0) l)=0.
Proof. induction l; cbn [map fold_right]; [reflexivity|rewrite IHl; ring]. Qed.
Lemma scaled_lagrange_zero__affine_interpolation :
  let L := (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) in forall d x, L (fun _ => 0) d x=0.
Proof.
  cbn zeta beta. intros d x. generalize (Zrange 0 (d+1)). intros l.
  induction l; cbn [map fold_right]; [reflexivity|].
  rewrite Z.mul_0_r, IHl. ring.
Qed.
Lemma polynomial_sum_interpolation__affine_interpolation :
  let H := (fun (p : list Z) (x : Z) => fold_right (fun a r => a+x*r) 0 p) in
  let F := (fun (p : list Z) (n : nat) (x : Z) =>
    (fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) (fun t => t^(Z.of_nat n)*H p t) x) in
  let L := (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) in
  forall p (n d : nat) x, (n+length p<=d)%nat -> (d<=11)%nat -> 0<=x ->
  small_factorial (Z.of_nat d)*F p n x = L (F p n) (Z.of_nat d) x.
Proof.
  intros H F L p. unfold L. induction p as [|a r IH]; intros n d x Hb Hd Hx.
  - assert (E : forall y, F [] n y=0).
    { intros y. unfold F, H. cbn beta. cbn [fold_right].
      transitivity (fold_right Z.add 0 (map (fun _ => 0) (Zrange 0 (y+1)))).
      - apply fold_sum_ext__affine_interpolation. intros. ring.
      - apply fold_sum_zero__affine_interpolation. }
    rewrite E.
    transitivity (L (fun _ => 0) (Z.of_nat d) x).
    + unfold L. rewrite scaled_lagrange_zero__affine_interpolation. ring.
    + symmetry. apply scaled_lagrange_ext__affine_interpolation.
      intros i Hi. apply E.
  - assert (E : forall y, F (a::r) n y =
      a*((fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) (fun t => t^(Z.of_nat n)) y)+1*F r (S n) y).
    { intros y. unfold F, H. cbn beta. cbn [fold_right].
      transitivity (fold_right Z.add 0 (map (fun t =>
        a*t^(Z.of_nat n)+1*(t^(Z.of_nat (S n))*
          fold_right (fun a r => a+t*r) 0 r)) (Zrange 0 (y+1)))).
      - apply fold_sum_ext__affine_interpolation. intros t Ht.
        rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
      - rewrite fold_sum_linear__affine_interpolation. ring. }
    rewrite E.
    transitivity (L (fun y => a*((fun (f : Z -> Z) (x : Z) => fold_right Z.add 0 (map f (Zrange 0 (x+1)))) (fun t => t^(Z.of_nat n)) y)+1*F r (S n) y)
      (Z.of_nat d) x).
    + unfold L. rewrite scaled_lagrange_linear__affine_interpolation.
      rewrite <- (IH (S n) d x ltac:(cbn [length] in Hb; lia) Hd Hx).
      rewrite <- (consecutive_lagrange__affine_interpolation n d x
        ltac:(cbn [length] in Hb; lia) Hd Hx). ring.
    + symmetry. apply scaled_lagrange_ext__affine_interpolation.
      intros i Hi. apply E.
Qed.
Lemma affine_sum_polynomial__affine_interpolation :
  let L := (fun (f : Z -> Z) (d x : Z) => fold_right Z.add 0 (map (fun i => (small_factorial d / (small_factorial i * small_factorial (d-i)) * (if Z.even (d-i) then 1 else -1)) * interpolation_product x 0 i * interpolation_product x (i+1) (d+1) * f i) (Zrange 0 (d+1)))) in
  forall cs bs k x, 1<=k<=10 -> 0<=x ->
  small_factorial (k+1)*affine_sum cs bs k x =
    L (fun y => affine_sum cs bs k y) (k+1) x.
Proof.
  intros L cs bs k x Hk Hx.
  destruct (affine_product_polynomial__affine_interpolation cs bs k ltac:(lia))
    as [p [Hp He]].
  set (F := fun y => fold_right Z.add 0
    (map (fun t => t^0 * fold_right (fun a r => a+t*r) 0 p) (Zrange 0 (y+1)))).
  assert (E : forall y, F y=affine_sum cs bs k y).
  { intros y. unfold F, affine_sum. apply fold_sum_ext__affine_interpolation.
    intros t Ht. rewrite Z.pow_0_r, Z.mul_1_l. apply He. }
  pose proof (polynomial_sum_interpolation__affine_interpolation p O
    (Z.to_nat (k+1)) x ltac:(rewrite Hp; lia) ltac:(lia) Hx) as H.
  replace (Z.of_nat (Z.to_nat (k+1))) with (k+1) in H by lia.
  change (small_factorial (k+1)*F x=L F (k+1) x) in H.
  rewrite E in H. rewrite H.
  apply scaled_lagrange_ext__affine_interpolation. intros i Hi. apply E.
Qed.
Lemma factorial_binomial__affine_interpolation : forall d i,
  1<=d<=11 -> 0<=i<=d ->
  small_factorial d =
    (small_factorial d / (small_factorial i * small_factorial (d-i)))*
    small_factorial i*small_factorial (d-i).
Proof.
  intros d i Hd Hi.
  assert (Hd0 : d=1 \/ d=2 \/ d=3 \/ d=4 \/ d=5 \/ d=6 \/ d=7 \/ d=8 \/ d=9 \/ d=10 \/ d=11) by lia.
  destruct Hd0 as [Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|[Hd0|Hd0]]]]]]]]]]; subst d.
  - assert (Hi0 : i=0 \/ i=1) by lia. destruct Hi0 as [Hi0|Hi0]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2) by lia. destruct Hi0 as [Hi0|[Hi0|Hi0]]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2 \/ i=3) by lia. destruct Hi0 as [Hi0|[Hi0|[Hi0|Hi0]]]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4) by lia. destruct Hi0 as [Hi0|[Hi0|[Hi0|[Hi0|Hi0]]]]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5) by lia. destruct Hi0 as [Hi0|[Hi0|[Hi0|[Hi0|[Hi0|Hi0]]]]]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6) by lia. destruct Hi0 as [Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|Hi0]]]]]]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7) by lia. destruct Hi0 as [Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|Hi0]]]]]]]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8) by lia. destruct Hi0 as [Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|Hi0]]]]]]]]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8 \/ i=9) by lia. destruct Hi0 as [Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|Hi0]]]]]]]]]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8 \/ i=9 \/ i=10) by lia. destruct Hi0 as [Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|Hi0]]]]]]]]]]; subst i; vm_compute; reflexivity.
  - assert (Hi0 : i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8 \/ i=9 \/ i=10 \/ i=11) by lia. destruct Hi0 as [Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|[Hi0|Hi0]]]]]]]]]]]; subst i; vm_compute; reflexivity.
Qed.
Lemma scaled_term_mod__affine_interpolation : forall a b u v c w s p q sign,
  (a*u) mod 1000000007=1 -> (b*v) mod 1000000007=1 ->
  w mod 1000000007=s mod 1000000007 ->
  ((c*a*b)*(w*p*q*u*v*sign mod 1000000007)) mod 1000000007 =
    (c*sign*p*q*s) mod 1000000007.
Proof.
  intros a b u v c w s p q sign Ha Hb Hw.
  rewrite Z.mul_mod_idemp_r by lia.
  replace ((c*a*b)*(w*p*q*u*v*sign)) with
    ((c*sign*p*q*w*(a*u))*(b*v)) by ring.
  rewrite <- (Z.mul_mod_idemp_r (c*sign*p*q*w*(a*u)) (b*v) 1000000007) by lia.
  rewrite Hb, Z.mul_1_r.
  rewrite <- (Z.mul_mod_idemp_r (c*sign*p*q*w) (a*u) 1000000007) by lia.
  rewrite Ha, Z.mul_1_r.
  rewrite (Z.mul_mod (c*sign*p*q) w 1000000007),
    (Z.mul_mod (c*sign*p*q) s 1000000007), Hw by lia. reflexivity.
Qed.
Lemma sum_scaled_mod__affine_interpolation : forall (l : list Z) (f g : Z -> Z) a,
  (forall i, In i l -> (a*f i) mod 1000000007=(g i) mod 1000000007) ->
  (a*fold_right Z.add 0 (map f l)) mod 1000000007 =
    (fold_right Z.add 0 (map g l)) mod 1000000007.
Proof.
  induction l as [|i r IH]; intros f g a H.
  - cbn [map fold_right]. rewrite Z.mul_0_r. reflexivity.
  - cbn [map fold_right]. rewrite Z.mul_add_distr_l.
    rewrite (Z.add_mod (a*f i) (a*fold_right Z.add 0 (map f r)) 1000000007),
      (Z.add_mod (g i) (fold_right Z.add 0 (map g r)) 1000000007) by lia.
    rewrite (H i (or_introl eq_refl)).
    rewrite (IH f g a ltac:(intros j Hj; apply H; right; exact Hj)). reflexivity.
Qed.
Lemma mod_unit_cancel__affine_interpolation : forall a u v w,
  (a*u) mod 1000000007=1 ->
  (a*v) mod 1000000007=(a*w) mod 1000000007 ->
  v mod 1000000007=w mod 1000000007.
Proof.
  intros a u v w Hu H.
  assert (E : (u*(a*v)) mod 1000000007=(u*(a*w)) mod 1000000007).
  { rewrite (Z.mul_mod u (a*v) 1000000007),
      (Z.mul_mod u (a*w) 1000000007), H by lia. reflexivity. }
  replace (u*(a*v)) with ((a*u)*v) in E by ring.
  replace (u*(a*w)) with ((a*u)*w) in E by ring.
  rewrite <- (Z.mul_mod_idemp_l (a*u) v 1000000007),
    <- (Z.mul_mod_idemp_l (a*u) w 1000000007) in E by lia.
  rewrite Hu, !Z.mul_1_l in E. exact E.
Qed.
Lemma interpolation_term_scaled_mod__affine_interpolation :
  forall vs fi (f : Z -> Z) d x i,
  1<=d<=11 -> 0<=i<=d -> FactorialInverses fi (d+1) ->
  (Znth i vs 0) mod 1000000007=(f i) mod 1000000007 ->
  (small_factorial d*interpolation_term vs fi d x i) mod 1000000007 =
    ((small_factorial d/(small_factorial i*small_factorial(d-i))*
      (if Z.even(d-i) then 1 else -1))*
      interpolation_product x 0 i*interpolation_product x (i+1) (d+1)*f i)
      mod 1000000007.
Proof.
  intros vs fi f d x i Hd Hi Hfi Hs.
  destruct (Hfi i ltac:(lia)) as [_ [_ HiInv]].
  destruct (Hfi (d-i) ltac:(lia)) as [_ [_ HjInv]].
  unfold interpolation_term.
  rewrite (factorial_binomial__affine_interpolation d i Hd Hi) at 1.
  apply scaled_term_mod__affine_interpolation; assumption.
Qed.
Lemma affine_sum_interpolation__affine_interpolation :
  forall cs bs vs fi k d x,
  1<=k<=10 -> d=k+1 -> d<x<=1000000000 ->
  FactorialInverses fi (k+2) ->
  (forall i, 0<=i<=d -> Znth i vs 0=mod_normalize (affine_sum cs bs k i)) ->
  mod_normalize (interpolation_sum vs fi d x (d+1)) =
    mod_normalize (affine_sum cs bs k x).
Proof.
  intros cs bs vs fi k d x Hk Hd Hx Hfi Hsamples. subst d.
  pose proof (affine_sum_polynomial__affine_interpolation cs bs k x Hk ltac:(lia)) as Hpoly.
  cbn zeta beta in Hpoly.
  assert (E : (small_factorial (k+1)*interpolation_sum vs fi (k+1) x (k+1+1))
    mod 1000000007 =
    (small_factorial (k+1)*affine_sum cs bs k x) mod 1000000007).
  { unfold interpolation_sum. rewrite Hpoly.
    apply sum_scaled_mod__affine_interpolation. intros i Hi.
    apply In_Zrange in Hi.
    apply interpolation_term_scaled_mod__affine_interpolation.
    - lia.
    - lia.
    - replace (k+1+1) with (k+2) by lia. exact Hfi.
    - rewrite (Hsamples i ltac:(lia)). unfold mod_normalize.
      rewrite Z.mod_mod by lia. reflexivity. }
  destruct (Hfi (k+1) ltac:(lia)) as [_ [_ Hinv]].
  unfold mod_normalize. eapply mod_unit_cancel__affine_interpolation.
  - exact Hinv.
  - exact E.
Qed.
Lemma signed_residue_normalize__affine_products : forall z,
  (Z.rem z 1000000007 < 0 ->
    Z.rem z 1000000007 + 1000000007 = mod_normalize z) /\
  (0 <= Z.rem z 1000000007 ->
    Z.rem z 1000000007 = mod_normalize z).
Proof.
  intros z.
  pose proof (Z.rem_bound_abs z 1000000007 ltac:(lia)) as B.
  change (Z.abs (Z.rem z 1000000007) < 1000000007) in B.
  apply Z.abs_lt in B.
  pose proof (Z.quot_rem z 1000000007 ltac:(lia)) as E.
  unfold mod_normalize. split; intro H.
  - apply Z.mod_unique with (q := Z.quot z 1000000007 - 1).
    + left; lia.
    + nia.
  - apply Z.mod_unique with (q := Z.quot z 1000000007).
    + left; lia.
    + exact E.
Qed.
Lemma normalize_bounds__affine_products : forall z,
  0 <= mod_normalize z < 1000000007.
Proof. intro z. unfold mod_normalize. apply Z.mod_pos_bound. lia. Qed.
Lemma range_snoc__affine_products : forall j, 0 <= j ->
  Zrange 0 (j+1) = Zrange 0 j ++ [j].
Proof.
  intros j Hj. rewrite walk_range_app__factor_transition_21_24 by lia.
  change (Zrange 0 j ++ [0+j] = Zrange 0 j ++ [j]).
  replace (0+j) with j by lia. reflexivity.
Qed.
Lemma fold_mul_snoc__affine_products : forall l x,
  fold_right Z.mul 1 (l ++ [x]) = fold_right Z.mul 1 l * x.
Proof.
  intros l x. induction l as [|a l IH]; cbn [app fold_right].
  - ring.
  - rewrite IH. ring.
Qed.
Lemma fold_add_snoc__affine_products : forall l x,
  fold_right Z.add 0 (l ++ [x]) = fold_right Z.add 0 l + x.
Proof.
  intros l x. induction l as [|a l IH]; cbn [app fold_right].
  - ring.
  - rewrite IH. ring.
Qed.
Lemma affine_product_step__affine_products : forall cs bs t j, 0 <= j ->
  affine_product cs bs t (j+1) =
  affine_product cs bs t j * (Znth j cs 0-Znth j bs 0*t).
Proof.
  intros cs bs t j Hj. unfold affine_product.
  rewrite range_snoc__affine_products by lia.
  rewrite map_app. cbn [map]. apply fold_mul_snoc__affine_products.
Qed.
Lemma affine_sum_step__affine_products : forall cs bs k t, 0 <= t ->
  affine_sum cs bs k t = affine_sum cs bs k (t-1) + affine_product cs bs t k.
Proof.
  intros cs bs k t Ht. unfold affine_sum.
  replace (t-1+1) with t by lia.
  rewrite range_snoc__affine_products by lia.
  rewrite map_app. cbn [map]. apply fold_add_snoc__affine_products.
Qed.
Lemma normalize_mul__affine_products : forall x y,
  mod_normalize (mod_normalize x * mod_normalize y) = mod_normalize (x*y).
Proof. intros. unfold mod_normalize. symmetry. apply Z.mul_mod. lia. Qed.
Lemma normalize_add__affine_products : forall x y,
  mod_normalize (mod_normalize x + mod_normalize y) = mod_normalize (x+y).
Proof. intros. unfold mod_normalize. symmetry. apply Z.add_mod. lia. Qed.
Lemma product_update__affine_products : forall cs bs t j p f,
  0 <= j -> p = mod_normalize (affine_product cs bs t j) ->
  f = mod_normalize (Znth j cs 0-Znth j bs 0*t) ->
  Z.rem (p*f) 1000000007 = mod_normalize (affine_product cs bs t (j+1)).
Proof.
  intros cs bs t j p f Hj Hp Hf.
  pose proof (normalize_bounds__affine_products (affine_product cs bs t j)) as Bp.
  pose proof (normalize_bounds__affine_products (Znth j cs 0-Znth j bs 0*t)) as Bf.
  rewrite Z.rem_mod_nonneg by (try nia; lia).
  change (mod_normalize (p*f) = mod_normalize (affine_product cs bs t (j+1))).
  rewrite Hp, Hf, normalize_mul__affine_products.
  rewrite affine_product_step__affine_products by lia. reflexivity.
Qed.
Lemma sum_update__affine_products : forall cs bs k t total product,
  0 <= t -> total = mod_normalize (affine_sum cs bs k (t-1)) ->
  product = mod_normalize (affine_product cs bs t k) ->
  Z.rem (total+product) 1000000007 = mod_normalize (affine_sum cs bs k t).
Proof.
  intros cs bs k t total product Ht HT HP.
  pose proof (normalize_bounds__affine_products (affine_sum cs bs k (t-1))) as Bt.
  pose proof (normalize_bounds__affine_products (affine_product cs bs t k)) as Bp.
  rewrite Z.rem_mod_nonneg by (try lia).
  change (mod_normalize (total+product) = mod_normalize (affine_sum cs bs k t)).
  rewrite HT, HP, normalize_add__affine_products.
  rewrite (affine_sum_step__affine_products cs bs k t Ht). reflexivity.
Qed.
Lemma small_factorial_step__factorial_inverses : forall i,
 1 <= i <= 11 -> small_factorial i = small_factorial (i-1)*i /\
 0 < small_factorial i < 1000000007 /\
 0 < small_factorial (i-1) < 1000000007.
Proof.
 intros i Hi.
 assert (i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8 \/ i=9 \/ i=10 \/ i=11) as H by lia.
 repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst i;
 vm_compute; repeat split; reflexivity.
Qed.
Lemma binary_square_step__factorial_inverses : forall a e r,
 0 <= e -> Z.pow a e mod 1000000007 = r ->
 Z.pow a (e+e) mod 1000000007 = (r*r) mod 1000000007.
Proof.
 intros a e r He Hr. rewrite Z.pow_add_r by lia.
 rewrite Z.mul_mod by lia. rewrite Hr. reflexivity.
Qed.
Lemma binary_odd_step__factorial_inverses : forall a e r,
 0 <= e -> Z.pow a e mod 1000000007 = r ->
 Z.pow a (e+e+1) mod 1000000007 = (((r*r) mod 1000000007)*a) mod 1000000007.
Proof.
 intros a e r He Hr. rewrite !Z.pow_add_r by lia.
 rewrite Z.pow_1_r.
 rewrite (Z.mul_mod (Z.pow a e*Z.pow a e) a) by lia.
 rewrite (Z.mul_mod (Z.pow a e) (Z.pow a e)) by lia.
 rewrite Hr. rewrite Z.mul_mod_idemp_r by lia. reflexivity.
Qed.
Lemma inverse_1__factorial_inverses :
 (1 * (Z.pow 1 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 1 1 mod 1000000007 = 1) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 1 1 1 ltac:(discriminate) H0) as H1.
 change (Z.pow 1 3 mod 1000000007 = 1) in H1.
 pose proof (binary_odd_step__factorial_inverses 1 3 1 ltac:(discriminate) H1) as H2.
 change (Z.pow 1 7 mod 1000000007 = 1) in H2.
 pose proof (binary_square_step__factorial_inverses 1 7 1 ltac:(discriminate) H2) as H3.
 change (Z.pow 1 14 mod 1000000007 = 1) in H3.
 pose proof (binary_odd_step__factorial_inverses 1 14 1 ltac:(discriminate) H3) as H4.
 change (Z.pow 1 29 mod 1000000007 = 1) in H4.
 pose proof (binary_odd_step__factorial_inverses 1 29 1 ltac:(discriminate) H4) as H5.
 change (Z.pow 1 59 mod 1000000007 = 1) in H5.
 pose proof (binary_odd_step__factorial_inverses 1 59 1 ltac:(discriminate) H5) as H6.
 change (Z.pow 1 119 mod 1000000007 = 1) in H6.
 pose proof (binary_square_step__factorial_inverses 1 119 1 ltac:(discriminate) H6) as H7.
 change (Z.pow 1 238 mod 1000000007 = 1) in H7.
 pose proof (binary_square_step__factorial_inverses 1 238 1 ltac:(discriminate) H7) as H8.
 change (Z.pow 1 476 mod 1000000007 = 1) in H8.
 pose proof (binary_odd_step__factorial_inverses 1 476 1 ltac:(discriminate) H8) as H9.
 change (Z.pow 1 953 mod 1000000007 = 1) in H9.
 pose proof (binary_odd_step__factorial_inverses 1 953 1 ltac:(discriminate) H9) as H10.
 change (Z.pow 1 1907 mod 1000000007 = 1) in H10.
 pose proof (binary_square_step__factorial_inverses 1 1907 1 ltac:(discriminate) H10) as H11.
 change (Z.pow 1 3814 mod 1000000007 = 1) in H11.
 pose proof (binary_odd_step__factorial_inverses 1 3814 1 ltac:(discriminate) H11) as H12.
 change (Z.pow 1 7629 mod 1000000007 = 1) in H12.
 pose proof (binary_square_step__factorial_inverses 1 7629 1 ltac:(discriminate) H12) as H13.
 change (Z.pow 1 15258 mod 1000000007 = 1) in H13.
 pose proof (binary_odd_step__factorial_inverses 1 15258 1 ltac:(discriminate) H13) as H14.
 change (Z.pow 1 30517 mod 1000000007 = 1) in H14.
 pose proof (binary_odd_step__factorial_inverses 1 30517 1 ltac:(discriminate) H14) as H15.
 change (Z.pow 1 61035 mod 1000000007 = 1) in H15.
 pose proof (binary_square_step__factorial_inverses 1 61035 1 ltac:(discriminate) H15) as H16.
 change (Z.pow 1 122070 mod 1000000007 = 1) in H16.
 pose proof (binary_square_step__factorial_inverses 1 122070 1 ltac:(discriminate) H16) as H17.
 change (Z.pow 1 244140 mod 1000000007 = 1) in H17.
 pose proof (binary_odd_step__factorial_inverses 1 244140 1 ltac:(discriminate) H17) as H18.
 change (Z.pow 1 488281 mod 1000000007 = 1) in H18.
 pose proof (binary_square_step__factorial_inverses 1 488281 1 ltac:(discriminate) H18) as H19.
 change (Z.pow 1 976562 mod 1000000007 = 1) in H19.
 pose proof (binary_odd_step__factorial_inverses 1 976562 1 ltac:(discriminate) H19) as H20.
 change (Z.pow 1 1953125 mod 1000000007 = 1) in H20.
 pose proof (binary_square_step__factorial_inverses 1 1953125 1 ltac:(discriminate) H20) as H21.
 change (Z.pow 1 3906250 mod 1000000007 = 1) in H21.
 pose proof (binary_square_step__factorial_inverses 1 3906250 1 ltac:(discriminate) H21) as H22.
 change (Z.pow 1 7812500 mod 1000000007 = 1) in H22.
 pose proof (binary_square_step__factorial_inverses 1 7812500 1 ltac:(discriminate) H22) as H23.
 change (Z.pow 1 15625000 mod 1000000007 = 1) in H23.
 pose proof (binary_square_step__factorial_inverses 1 15625000 1 ltac:(discriminate) H23) as H24.
 change (Z.pow 1 31250000 mod 1000000007 = 1) in H24.
 pose proof (binary_square_step__factorial_inverses 1 31250000 1 ltac:(discriminate) H24) as H25.
 change (Z.pow 1 62500000 mod 1000000007 = 1) in H25.
 pose proof (binary_square_step__factorial_inverses 1 62500000 1 ltac:(discriminate) H25) as H26.
 change (Z.pow 1 125000000 mod 1000000007 = 1) in H26.
 pose proof (binary_odd_step__factorial_inverses 1 125000000 1 ltac:(discriminate) H26) as H27.
 change (Z.pow 1 250000001 mod 1000000007 = 1) in H27.
 pose proof (binary_square_step__factorial_inverses 1 250000001 1 ltac:(discriminate) H27) as H28.
 change (Z.pow 1 500000002 mod 1000000007 = 1) in H28.
 pose proof (binary_odd_step__factorial_inverses 1 500000002 1 ltac:(discriminate) H28) as H29.
 change (Z.pow 1 1000000005 mod 1000000007 = 1) in H29.
 exact (eq_trans (f_equal (fun r : Z => (1*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_2__factorial_inverses :
 (2 * (Z.pow 2 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 2 1 mod 1000000007 = 2) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 2 1 2 ltac:(discriminate) H0) as H1.
 change (Z.pow 2 3 mod 1000000007 = 8) in H1.
 pose proof (binary_odd_step__factorial_inverses 2 3 8 ltac:(discriminate) H1) as H2.
 change (Z.pow 2 7 mod 1000000007 = 128) in H2.
 pose proof (binary_square_step__factorial_inverses 2 7 128 ltac:(discriminate) H2) as H3.
 change (Z.pow 2 14 mod 1000000007 = 16384) in H3.
 pose proof (binary_odd_step__factorial_inverses 2 14 16384 ltac:(discriminate) H3) as H4.
 change (Z.pow 2 29 mod 1000000007 = 536870912) in H4.
 pose proof (binary_odd_step__factorial_inverses 2 29 536870912 ltac:(discriminate) H4) as H5.
 change (Z.pow 2 59 mod 1000000007 = 268198252) in H5.
 pose proof (binary_odd_step__factorial_inverses 2 59 268198252 ltac:(discriminate) H5) as H6.
 change (Z.pow 2 119 mod 1000000007 = 744686787) in H6.
 pose proof (binary_square_step__factorial_inverses 2 119 744686787 ltac:(discriminate) H6) as H7.
 change (Z.pow 2 238 mod 1000000007 = 850474527) in H7.
 pose proof (binary_square_step__factorial_inverses 2 238 850474527 ltac:(discriminate) H7) as H8.
 change (Z.pow 2 476 mod 1000000007 = 12725317) in H8.
 pose proof (binary_odd_step__factorial_inverses 2 476 12725317 ltac:(discriminate) H8) as H9.
 change (Z.pow 2 953 mod 1000000007 = 383233909) in H9.
 pose proof (binary_odd_step__factorial_inverses 2 953 383233909 ltac:(discriminate) H9) as H10.
 change (Z.pow 2 1907 mod 1000000007 = 958685377) in H10.
 pose proof (binary_square_step__factorial_inverses 2 1907 958685377 ltac:(discriminate) H10) as H11.
 change (Z.pow 2 3814 mod 1000000007 = 640088614) in H11.
 pose proof (binary_odd_step__factorial_inverses 2 3814 640088614 ltac:(discriminate) H11) as H12.
 change (Z.pow 2 7629 mod 1000000007 = 808893965) in H12.
 pose proof (binary_square_step__factorial_inverses 2 7629 808893965 ltac:(discriminate) H12) as H13.
 change (Z.pow 2 15258 mod 1000000007 = 33255131) in H13.
 pose proof (binary_odd_step__factorial_inverses 2 15258 33255131 ltac:(discriminate) H13) as H14.
 change (Z.pow 2 30517 mod 1000000007 = 460171673) in H14.
 pose proof (binary_odd_step__factorial_inverses 2 30517 460171673 ltac:(discriminate) H14) as H15.
 change (Z.pow 2 61035 mod 1000000007 = 298626320) in H15.
 pose proof (binary_square_step__factorial_inverses 2 61035 298626320 ltac:(discriminate) H15) as H16.
 change (Z.pow 2 122070 mod 1000000007 = 372498654) in H16.
 pose proof (binary_square_step__factorial_inverses 2 122070 372498654 ltac:(discriminate) H16) as H17.
 change (Z.pow 2 244140 mod 1000000007 = 260524994) in H17.
 pose proof (binary_odd_step__factorial_inverses 2 244140 260524994 ltac:(discriminate) H17) as H18.
 change (Z.pow 2 488281 mod 1000000007 = 47174264) in H18.
 pose proof (binary_square_step__factorial_inverses 2 488281 47174264 ltac:(discriminate) H18) as H19.
 change (Z.pow 2 976562 mod 1000000007 = 168363819) in H19.
 pose proof (binary_odd_step__factorial_inverses 2 976562 168363819 ltac:(discriminate) H19) as H20.
 change (Z.pow 2 1953125 mod 1000000007 = 699680272) in H20.
 pose proof (binary_square_step__factorial_inverses 2 1953125 699680272 ltac:(discriminate) H20) as H21.
 change (Z.pow 2 3906250 mod 1000000007 = 599126631) in H21.
 pose proof (binary_square_step__factorial_inverses 2 3906250 599126631 ltac:(discriminate) H21) as H22.
 change (Z.pow 2 7812500 mod 1000000007 = 460741142) in H22.
 pose proof (binary_square_step__factorial_inverses 2 7812500 460741142 ltac:(discriminate) H22) as H23.
 change (Z.pow 2 15625000 mod 1000000007 = 445487378) in H23.
 pose proof (binary_square_step__factorial_inverses 2 15625000 445487378 ltac:(discriminate) H23) as H24.
 change (Z.pow 2 31250000 mod 1000000007 = 568101870) in H24.
 pose proof (binary_square_step__factorial_inverses 2 31250000 568101870 ltac:(discriminate) H24) as H25.
 change (Z.pow 2 62500000 mod 1000000007 = 438318776) in H25.
 pose proof (binary_square_step__factorial_inverses 2 62500000 438318776 ltac:(discriminate) H25) as H26.
 change (Z.pow 2 125000000 mod 1000000007 = 49274740) in H26.
 pose proof (binary_odd_step__factorial_inverses 2 125000000 49274740 ltac:(discriminate) H26) as H27.
 change (Z.pow 2 250000001 mod 1000000007 = 970143207) in H27.
 pose proof (binary_square_step__factorial_inverses 2 250000001 970143207 ltac:(discriminate) H27) as H28.
 change (Z.pow 2 500000002 mod 1000000007 = 500000004) in H28.
 pose proof (binary_odd_step__factorial_inverses 2 500000002 500000004 ltac:(discriminate) H28) as H29.
 change (Z.pow 2 1000000005 mod 1000000007 = 500000004) in H29.
 exact (eq_trans (f_equal (fun r : Z => (2*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_6__factorial_inverses :
 (6 * (Z.pow 6 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 6 1 mod 1000000007 = 6) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 6 1 6 ltac:(discriminate) H0) as H1.
 change (Z.pow 6 3 mod 1000000007 = 216) in H1.
 pose proof (binary_odd_step__factorial_inverses 6 3 216 ltac:(discriminate) H1) as H2.
 change (Z.pow 6 7 mod 1000000007 = 279936) in H2.
 pose proof (binary_square_step__factorial_inverses 6 7 279936 ltac:(discriminate) H2) as H3.
 change (Z.pow 6 14 mod 1000000007 = 364163550) in H3.
 pose proof (binary_odd_step__factorial_inverses 6 14 364163550 ltac:(discriminate) H3) as H4.
 change (Z.pow 6 29 mod 1000000007 = 321781213) in H4.
 pose proof (binary_odd_step__factorial_inverses 6 29 321781213 ltac:(discriminate) H4) as H5.
 change (Z.pow 6 59 mod 1000000007 = 889695991) in H5.
 pose proof (binary_odd_step__factorial_inverses 6 59 889695991 ltac:(discriminate) H5) as H6.
 change (Z.pow 6 119 mod 1000000007 = 163356551) in H6.
 pose proof (binary_square_step__factorial_inverses 6 119 163356551 ltac:(discriminate) H6) as H7.
 change (Z.pow 6 238 mod 1000000007 = 567818067) in H7.
 pose proof (binary_square_step__factorial_inverses 6 238 567818067 ltac:(discriminate) H7) as H8.
 change (Z.pow 6 476 mod 1000000007 = 954695011) in H8.
 pose proof (binary_odd_step__factorial_inverses 6 476 954695011 ltac:(discriminate) H8) as H9.
 change (Z.pow 6 953 mod 1000000007 = 889153311) in H9.
 pose proof (binary_odd_step__factorial_inverses 6 953 889153311 ltac:(discriminate) H9) as H10.
 change (Z.pow 6 1907 mod 1000000007 = 568644923) in H10.
 pose proof (binary_square_step__factorial_inverses 6 1907 568644923 ltac:(discriminate) H10) as H11.
 change (Z.pow 6 3814 mod 1000000007 = 190176607) in H11.
 pose proof (binary_odd_step__factorial_inverses 6 3814 190176607 ltac:(discriminate) H11) as H12.
 change (Z.pow 6 7629 mod 1000000007 = 581174751) in H12.
 pose proof (binary_square_step__factorial_inverses 6 7629 581174751 ltac:(discriminate) H12) as H13.
 change (Z.pow 6 15258 mod 1000000007 = 835563385) in H13.
 pose proof (binary_odd_step__factorial_inverses 6 15258 835563385 ltac:(discriminate) H13) as H14.
 change (Z.pow 6 30517 mod 1000000007 = 792970406) in H14.
 pose proof (binary_odd_step__factorial_inverses 6 30517 792970406 ltac:(discriminate) H14) as H15.
 change (Z.pow 6 61035 mod 1000000007 = 341142482) in H15.
 pose proof (binary_square_step__factorial_inverses 6 61035 341142482 ltac:(discriminate) H15) as H16.
 change (Z.pow 6 122070 mod 1000000007 = 210472980) in H16.
 pose proof (binary_square_step__factorial_inverses 6 122070 210472980 ltac:(discriminate) H16) as H17.
 change (Z.pow 6 244140 mod 1000000007 = 999988282) in H17.
 pose proof (binary_odd_step__factorial_inverses 6 244140 999988282 ltac:(discriminate) H17) as H18.
 change (Z.pow 6 488281 mod 1000000007 = 824853750) in H18.
 pose proof (binary_square_step__factorial_inverses 6 488281 824853750 ltac:(discriminate) H18) as H19.
 change (Z.pow 6 976562 mod 1000000007 = 126376572) in H19.
 pose proof (binary_odd_step__factorial_inverses 6 976562 126376572 ltac:(discriminate) H19) as H20.
 change (Z.pow 6 1953125 mod 1000000007 = 32043515) in H20.
 pose proof (binary_square_step__factorial_inverses 6 1953125 32043515 ltac:(discriminate) H20) as H21.
 change (Z.pow 6 3906250 mod 1000000007 = 846367723) in H21.
 pose proof (binary_square_step__factorial_inverses 6 3906250 846367723 ltac:(discriminate) H21) as H22.
 change (Z.pow 6 7812500 mod 1000000007 = 521836510) in H22.
 pose proof (binary_square_step__factorial_inverses 6 7812500 521836510 ltac:(discriminate) H22) as H23.
 change (Z.pow 6 15625000 mod 1000000007 = 262786713) in H23.
 pose proof (binary_square_step__factorial_inverses 6 15625000 262786713 ltac:(discriminate) H23) as H24.
 change (Z.pow 6 31250000 mod 1000000007 = 45946377) in H24.
 pose proof (binary_square_step__factorial_inverses 6 31250000 45946377 ltac:(discriminate) H24) as H25.
 change (Z.pow 6 62500000 mod 1000000007 = 544648646) in H25.
 pose proof (binary_square_step__factorial_inverses 6 62500000 544648646 ltac:(discriminate) H25) as H26.
 change (Z.pow 6 125000000 mod 1000000007 = 513138301) in H26.
 pose proof (binary_odd_step__factorial_inverses 6 125000000 513138301 ltac:(discriminate) H26) as H27.
 change (Z.pow 6 250000001 mod 1000000007 = 659941218) in H27.
 pose proof (binary_square_step__factorial_inverses 6 250000001 659941218 ltac:(discriminate) H27) as H28.
 change (Z.pow 6 500000002 mod 1000000007 = 166666668) in H28.
 pose proof (binary_odd_step__factorial_inverses 6 500000002 166666668 ltac:(discriminate) H28) as H29.
 change (Z.pow 6 1000000005 mod 1000000007 = 166666668) in H29.
 exact (eq_trans (f_equal (fun r : Z => (6*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_24__factorial_inverses :
 (24 * (Z.pow 24 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 24 1 mod 1000000007 = 24) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 24 1 24 ltac:(discriminate) H0) as H1.
 change (Z.pow 24 3 mod 1000000007 = 13824) in H1.
 pose proof (binary_odd_step__factorial_inverses 24 3 13824 ltac:(discriminate) H1) as H2.
 change (Z.pow 24 7 mod 1000000007 = 586471396) in H2.
 pose proof (binary_square_step__factorial_inverses 24 7 586471396 ltac:(discriminate) H2) as H3.
 change (Z.pow 24 14 mod 1000000007 = 918547951) in H3.
 pose proof (binary_odd_step__factorial_inverses 24 14 918547951 ltac:(discriminate) H3) as H4.
 change (Z.pow 24 29 mod 1000000007 = 124465785) in H4.
 pose proof (binary_odd_step__factorial_inverses 24 29 124465785 ltac:(discriminate) H4) as H5.
 change (Z.pow 24 59 mod 1000000007 = 653378508) in H5.
 pose proof (binary_odd_step__factorial_inverses 24 59 653378508 ltac:(discriminate) H5) as H6.
 change (Z.pow 24 119 mod 1000000007 = 471562289) in H6.
 pose proof (binary_square_step__factorial_inverses 24 119 471562289 ltac:(discriminate) H6) as H7.
 change (Z.pow 24 238 mod 1000000007 = 850322591) in H7.
 pose proof (binary_square_step__factorial_inverses 24 238 850322591 ltac:(discriminate) H7) as H8.
 change (Z.pow 24 476 mod 1000000007 = 703613760) in H8.
 pose proof (binary_odd_step__factorial_inverses 24 476 703613760 ltac:(discriminate) H8) as H9.
 change (Z.pow 24 953 mod 1000000007 = 99952675) in H9.
 pose proof (binary_odd_step__factorial_inverses 24 953 99952675 ltac:(discriminate) H9) as H10.
 change (Z.pow 24 1907 mod 1000000007 = 73324756) in H10.
 pose proof (binary_square_step__factorial_inverses 24 1907 73324756 ltac:(discriminate) H10) as H11.
 change (Z.pow 24 3814 mod 1000000007 = 804823903) in H11.
 pose proof (binary_odd_step__factorial_inverses 24 3814 804823903 ltac:(discriminate) H11) as H12.
 change (Z.pow 24 7629 mod 1000000007 = 343108087) in H12.
 pose proof (binary_square_step__factorial_inverses 24 7629 343108087 ltac:(discriminate) H12) as H13.
 change (Z.pow 24 15258 mod 1000000007 = 540737463) in H13.
 pose proof (binary_odd_step__factorial_inverses 24 15258 540737463 ltac:(discriminate) H13) as H14.
 change (Z.pow 24 30517 mod 1000000007 = 277536548) in H14.
 pose proof (binary_odd_step__factorial_inverses 24 30517 277536548 ltac:(discriminate) H14) as H15.
 change (Z.pow 24 61035 mod 1000000007 = 477693430) in H15.
 pose proof (binary_square_step__factorial_inverses 24 61035 477693430 ltac:(discriminate) H15) as H16.
 change (Z.pow 24 122070 mod 1000000007 = 467827823) in H16.
 pose proof (binary_square_step__factorial_inverses 24 122070 467827823 ltac:(discriminate) H16) as H17.
 change (Z.pow 24 244140 mod 1000000007 = 440879239) in H17.
 pose proof (binary_odd_step__factorial_inverses 24 244140 440879239 ltac:(discriminate) H17) as H18.
 change (Z.pow 24 488281 mod 1000000007 = 494342568) in H18.
 pose proof (binary_square_step__factorial_inverses 24 488281 494342568 ltac:(discriminate) H18) as H19.
 change (Z.pow 24 976562 mod 1000000007 = 826212620) in H19.
 pose proof (binary_odd_step__factorial_inverses 24 976562 826212620 ltac:(discriminate) H19) as H20.
 change (Z.pow 24 1953125 mod 1000000007 = 52961104) in H20.
 pose proof (binary_square_step__factorial_inverses 24 1953125 52961104 ltac:(discriminate) H20) as H21.
 change (Z.pow 24 3906250 mod 1000000007 = 517264670) in H21.
 pose proof (binary_square_step__factorial_inverses 24 3906250 517264670 ltac:(discriminate) H21) as H22.
 change (Z.pow 24 7812500 mod 1000000007 = 957269748) in H22.
 pose proof (binary_square_step__factorial_inverses 24 7812500 957269748 ltac:(discriminate) H22) as H23.
 change (Z.pow 24 15625000 mod 1000000007 = 21425956) in H23.
 pose proof (binary_square_step__factorial_inverses 24 15625000 21425956 ltac:(discriminate) H23) as H24.
 change (Z.pow 24 31250000 mod 1000000007 = 587300439) in H24.
 pose proof (binary_square_step__factorial_inverses 24 31250000 587300439 ltac:(discriminate) H24) as H25.
 change (Z.pow 24 62500000 mod 1000000007 = 235140100) in H25.
 pose proof (binary_square_step__factorial_inverses 24 62500000 235140100 ltac:(discriminate) H25) as H26.
 change (Z.pow 24 125000000 mod 1000000007 = 240973938) in H26.
 pose proof (binary_odd_step__factorial_inverses 24 125000000 240973938 ltac:(discriminate) H26) as H27.
 change (Z.pow 24 250000001 mod 1000000007 = 329970609) in H27.
 pose proof (binary_square_step__factorial_inverses 24 250000001 329970609 ltac:(discriminate) H27) as H28.
 change (Z.pow 24 500000002 mod 1000000007 = 41666667) in H28.
 pose proof (binary_odd_step__factorial_inverses 24 500000002 41666667 ltac:(discriminate) H28) as H29.
 change (Z.pow 24 1000000005 mod 1000000007 = 41666667) in H29.
 exact (eq_trans (f_equal (fun r : Z => (24*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_120__factorial_inverses :
 (120 * (Z.pow 120 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 120 1 mod 1000000007 = 120) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 120 1 120 ltac:(discriminate) H0) as H1.
 change (Z.pow 120 3 mod 1000000007 = 1728000) in H1.
 pose proof (binary_odd_step__factorial_inverses 120 3 1728000 ltac:(discriminate) H1) as H2.
 change (Z.pow 120 7 mod 1000000007 = 77491774) in H2.
 pose proof (binary_square_step__factorial_inverses 120 7 77491774 ltac:(discriminate) H2) as H3.
 change (Z.pow 120 14 mod 1000000007 = 995632258) in H3.
 pose proof (binary_odd_step__factorial_inverses 120 14 995632258 ltac:(discriminate) H3) as H4.
 change (Z.pow 120 29 mod 1000000007 = 743215251) in H4.
 pose proof (binary_odd_step__factorial_inverses 120 29 743215251 ltac:(discriminate) H4) as H5.
 change (Z.pow 120 59 mod 1000000007 = 289279542) in H5.
 pose proof (binary_odd_step__factorial_inverses 120 59 289279542 ltac:(discriminate) H5) as H6.
 change (Z.pow 120 119 mod 1000000007 = 74143300) in H6.
 pose proof (binary_square_step__factorial_inverses 120 119 74143300 ltac:(discriminate) H6) as H7.
 change (Z.pow 120 238 mod 1000000007 = 896409404) in H7.
 pose proof (binary_square_step__factorial_inverses 120 238 896409404 ltac:(discriminate) H7) as H8.
 change (Z.pow 120 476 mod 1000000007 = 954786525) in H8.
 pose proof (binary_odd_step__factorial_inverses 120 476 954786525 ltac:(discriminate) H8) as H9.
 change (Z.pow 120 953 mod 1000000007 = 830541376) in H9.
 pose proof (binary_odd_step__factorial_inverses 120 953 830541376 ltac:(discriminate) H9) as H10.
 change (Z.pow 120 1907 mod 1000000007 = 325668290) in H10.
 pose proof (binary_square_step__factorial_inverses 120 1907 325668290 ltac:(discriminate) H10) as H11.
 change (Z.pow 120 3814 mod 1000000007 = 369105262) in H11.
 pose proof (binary_odd_step__factorial_inverses 120 3814 369105262 ltac:(discriminate) H11) as H12.
 change (Z.pow 120 7629 mod 1000000007 = 890134761) in H12.
 pose proof (binary_square_step__factorial_inverses 120 7629 890134761 ltac:(discriminate) H12) as H13.
 change (Z.pow 120 15258 mod 1000000007 = 194147912) in H13.
 pose proof (binary_odd_step__factorial_inverses 120 15258 194147912 ltac:(discriminate) H13) as H14.
 change (Z.pow 120 30517 mod 1000000007 = 412703648) in H14.
 pose proof (binary_odd_step__factorial_inverses 120 30517 412703648 ltac:(discriminate) H14) as H15.
 change (Z.pow 120 61035 mod 1000000007 = 628536585) in H15.
 pose proof (binary_square_step__factorial_inverses 120 61035 628536585 ltac:(discriminate) H15) as H16.
 change (Z.pow 120 122070 mod 1000000007 = 918054580) in H16.
 pose proof (binary_square_step__factorial_inverses 120 122070 918054580 ltac:(discriminate) H16) as H17.
 change (Z.pow 120 244140 mod 1000000007 = 959206965) in H17.
 pose proof (binary_odd_step__factorial_inverses 120 244140 959206965 ltac:(discriminate) H17) as H18.
 change (Z.pow 120 488281 mod 1000000007 = 675830983) in H18.
 pose proof (binary_square_step__factorial_inverses 120 488281 675830983 ltac:(discriminate) H18) as H19.
 change (Z.pow 120 976562 mod 1000000007 = 385513691) in H19.
 pose proof (binary_odd_step__factorial_inverses 120 976562 385513691 ltac:(discriminate) H19) as H20.
 change (Z.pow 120 1953125 mod 1000000007 = 971741604) in H20.
 pose proof (binary_square_step__factorial_inverses 120 1953125 971741604 ltac:(discriminate) H20) as H21.
 change (Z.pow 120 3906250 mod 1000000007 = 334520650) in H21.
 pose proof (binary_square_step__factorial_inverses 120 3906250 334520650 ltac:(discriminate) H21) as H22.
 change (Z.pow 120 7812500 mod 1000000007 = 493094052) in H22.
 pose proof (binary_square_step__factorial_inverses 120 7812500 493094052 ltac:(discriminate) H22) as H23.
 change (Z.pow 120 15625000 mod 1000000007 = 415786510) in H23.
 pose proof (binary_square_step__factorial_inverses 120 15625000 415786510 ltac:(discriminate) H23) as H24.
 change (Z.pow 120 31250000 mod 1000000007 = 687831160) in H24.
 pose proof (binary_square_step__factorial_inverses 120 31250000 687831160 ltac:(discriminate) H24) as H25.
 change (Z.pow 120 62500000 mod 1000000007 = 355163693) in H25.
 pose proof (binary_square_step__factorial_inverses 120 62500000 355163693 ltac:(discriminate) H25) as H26.
 change (Z.pow 120 125000000 mod 1000000007 = 942409520) in H26.
 pose proof (binary_odd_step__factorial_inverses 120 125000000 942409520 ltac:(discriminate) H26) as H27.
 change (Z.pow 120 250000001 mod 1000000007 = 361662380) in H27.
 pose proof (binary_square_step__factorial_inverses 120 250000001 361662380 ltac:(discriminate) H27) as H28.
 change (Z.pow 120 500000002 mod 1000000007 = 191666668) in H28.
 pose proof (binary_odd_step__factorial_inverses 120 500000002 191666668 ltac:(discriminate) H28) as H29.
 change (Z.pow 120 1000000005 mod 1000000007 = 808333339) in H29.
 exact (eq_trans (f_equal (fun r : Z => (120*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_720__factorial_inverses :
 (720 * (Z.pow 720 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 720 1 mod 1000000007 = 720) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 720 1 720 ltac:(discriminate) H0) as H1.
 change (Z.pow 720 3 mod 1000000007 = 373248000) in H1.
 pose proof (binary_odd_step__factorial_inverses 720 3 373248000 ltac:(discriminate) H1) as H2.
 change (Z.pow 720 7 mod 1000000007 = 737094620) in H2.
 pose proof (binary_square_step__factorial_inverses 720 7 737094620 ltac:(discriminate) H2) as H3.
 change (Z.pow 720 14 mod 1000000007 = 29785075) in H3.
 pose proof (binary_odd_step__factorial_inverses 720 14 29785075 ltac:(discriminate) H3) as H4.
 change (Z.pow 720 29 mod 1000000007 = 312810542) in H4.
 pose proof (binary_odd_step__factorial_inverses 720 29 312810542 ltac:(discriminate) H4) as H5.
 change (Z.pow 720 59 mod 1000000007 = 994120200) in H5.
 pose proof (binary_odd_step__factorial_inverses 720 59 994120200 ltac:(discriminate) H5) as H6.
 change (Z.pow 720 119 mod 1000000007 = 682975749) in H6.
 pose proof (binary_square_step__factorial_inverses 720 119 682975749 ltac:(discriminate) H6) as H7.
 change (Z.pow 720 238 mod 1000000007 = 456919911) in H7.
 pose proof (binary_square_step__factorial_inverses 720 238 456919911 ltac:(discriminate) H7) as H8.
 change (Z.pow 720 476 mod 1000000007 = 606817300) in H8.
 pose proof (binary_odd_step__factorial_inverses 720 476 606817300 ltac:(discriminate) H8) as H9.
 change (Z.pow 720 953 mod 1000000007 = 223545673) in H9.
 pose proof (binary_odd_step__factorial_inverses 720 953 223545673 ltac:(discriminate) H9) as H10.
 change (Z.pow 720 1907 mod 1000000007 = 394264344) in H10.
 pose proof (binary_square_step__factorial_inverses 720 1907 394264344 ltac:(discriminate) H10) as H11.
 change (Z.pow 720 3814 mod 1000000007 = 861639739) in H11.
 pose proof (binary_odd_step__factorial_inverses 720 3814 861639739 ltac:(discriminate) H11) as H12.
 change (Z.pow 720 7629 mod 1000000007 = 459352603) in H12.
 pose proof (binary_square_step__factorial_inverses 720 7629 459352603 ltac:(discriminate) H12) as H13.
 change (Z.pow 720 15258 mod 1000000007 = 405841925) in H13.
 pose proof (binary_odd_step__factorial_inverses 720 15258 405841925 ltac:(discriminate) H13) as H14.
 change (Z.pow 720 30517 mod 1000000007 = 21408649) in H14.
 pose proof (binary_odd_step__factorial_inverses 720 30517 21408649 ltac:(discriminate) H14) as H15.
 change (Z.pow 720 61035 mod 1000000007 = 133760267) in H15.
 pose proof (binary_square_step__factorial_inverses 720 61035 133760267 ltac:(discriminate) H15) as H16.
 change (Z.pow 720 122070 mod 1000000007 = 902668633) in H16.
 pose proof (binary_square_step__factorial_inverses 720 122070 902668633 ltac:(discriminate) H16) as H17.
 change (Z.pow 720 244140 mod 1000000007 = 298414104) in H17.
 pose proof (binary_odd_step__factorial_inverses 720 244140 298414104 ltac:(discriminate) H17) as H18.
 change (Z.pow 720 488281 mod 1000000007 = 791504238) in H18.
 pose proof (binary_square_step__factorial_inverses 720 488281 791504238 ltac:(discriminate) H18) as H19.
 change (Z.pow 720 976562 mod 1000000007 = 386607966) in H19.
 pose proof (binary_odd_step__factorial_inverses 720 976562 386607966 ltac:(discriminate) H19) as H20.
 change (Z.pow 720 1953125 mod 1000000007 = 445931948) in H20.
 pose proof (binary_square_step__factorial_inverses 720 1953125 445931948 ltac:(discriminate) H20) as H21.
 change (Z.pow 720 3906250 mod 1000000007 = 855087604) in H21.
 pose proof (binary_square_step__factorial_inverses 720 3906250 855087604 ltac:(discriminate) H21) as H22.
 change (Z.pow 720 7812500 mod 1000000007 = 396237181) in H22.
 pose proof (binary_square_step__factorial_inverses 720 7812500 396237181 ltac:(discriminate) H22) as H23.
 change (Z.pow 720 15625000 mod 1000000007 = 507799447) in H23.
 pose proof (binary_square_step__factorial_inverses 720 15625000 507799447 ltac:(discriminate) H23) as H24.
 change (Z.pow 720 31250000 mod 1000000007 = 568483877) in H24.
 pose proof (binary_square_step__factorial_inverses 720 31250000 568483877 ltac:(discriminate) H24) as H25.
 change (Z.pow 720 62500000 mod 1000000007 = 146733717) in H25.
 pose proof (binary_square_step__factorial_inverses 720 62500000 146733717 ltac:(discriminate) H25) as H26.
 change (Z.pow 720 125000000 mod 1000000007 = 553920608) in H26.
 pose proof (binary_odd_step__factorial_inverses 720 125000000 553920608 ltac:(discriminate) H26) as H27.
 change (Z.pow 720 250000001 mod 1000000007 = 891247477) in H27.
 pose proof (binary_square_step__factorial_inverses 720 250000001 891247477 ltac:(discriminate) H27) as H28.
 change (Z.pow 720 500000002 mod 1000000007 = 698611116) in H28.
 pose proof (binary_odd_step__factorial_inverses 720 500000002 698611116 ltac:(discriminate) H28) as H29.
 change (Z.pow 720 1000000005 mod 1000000007 = 301388891) in H29.
 exact (eq_trans (f_equal (fun r : Z => (720*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_5040__factorial_inverses :
 (5040 * (Z.pow 5040 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 5040 1 mod 1000000007 = 5040) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 5040 1 5040 ltac:(discriminate) H0) as H1.
 change (Z.pow 5040 3 mod 1000000007 = 24063104) in H1.
 pose proof (binary_odd_step__factorial_inverses 5040 3 24063104 ltac:(discriminate) H1) as H2.
 change (Z.pow 5040 7 mod 1000000007 = 110389457) in H2.
 pose proof (binary_square_step__factorial_inverses 5040 7 110389457 ltac:(discriminate) H2) as H3.
 change (Z.pow 5040 14 mod 1000000007 = 131454025) in H3.
 pose proof (binary_odd_step__factorial_inverses 5040 14 131454025 ltac:(discriminate) H3) as H4.
 change (Z.pow 5040 29 mod 1000000007 = 407085173) in H4.
 pose proof (binary_odd_step__factorial_inverses 5040 29 407085173 ltac:(discriminate) H4) as H5.
 change (Z.pow 5040 59 mod 1000000007 = 714315754) in H5.
 pose proof (binary_odd_step__factorial_inverses 5040 59 714315754 ltac:(discriminate) H5) as H6.
 change (Z.pow 5040 119 mod 1000000007 = 932213221) in H6.
 pose proof (binary_square_step__factorial_inverses 5040 119 932213221 ltac:(discriminate) H6) as H7.
 change (Z.pow 5040 238 mod 1000000007 = 324044460) in H7.
 pose proof (binary_square_step__factorial_inverses 5040 238 324044460 ltac:(discriminate) H7) as H8.
 change (Z.pow 5040 476 mod 1000000007 = 321657923) in H8.
 pose proof (binary_odd_step__factorial_inverses 5040 476 321657923 ltac:(discriminate) H8) as H9.
 change (Z.pow 5040 953 mod 1000000007 = 313078270) in H9.
 pose proof (binary_odd_step__factorial_inverses 5040 953 313078270 ltac:(discriminate) H9) as H10.
 change (Z.pow 5040 1907 mod 1000000007 = 737089214) in H10.
 pose proof (binary_square_step__factorial_inverses 5040 1907 737089214 ltac:(discriminate) H10) as H11.
 change (Z.pow 5040 3814 mod 1000000007 = 592034261) in H11.
 pose proof (binary_odd_step__factorial_inverses 5040 3814 592034261 ltac:(discriminate) H11) as H12.
 change (Z.pow 5040 7629 mod 1000000007 = 192240943) in H12.
 pose proof (binary_square_step__factorial_inverses 5040 7629 192240943 ltac:(discriminate) H12) as H13.
 change (Z.pow 5040 15258 mod 1000000007 = 906833196) in H13.
 pose proof (binary_odd_step__factorial_inverses 5040 15258 906833196 ltac:(discriminate) H13) as H14.
 change (Z.pow 5040 30517 mod 1000000007 = 192667160) in H14.
 pose proof (binary_odd_step__factorial_inverses 5040 30517 192667160 ltac:(discriminate) H14) as H15.
 change (Z.pow 5040 61035 mod 1000000007 = 410646512) in H15.
 pose proof (binary_square_step__factorial_inverses 5040 61035 410646512 ltac:(discriminate) H15) as H16.
 change (Z.pow 5040 122070 mod 1000000007 = 637352252) in H16.
 pose proof (binary_square_step__factorial_inverses 5040 122070 637352252 ltac:(discriminate) H16) as H17.
 change (Z.pow 5040 244140 mod 1000000007 = 285946274) in H17.
 pose proof (binary_odd_step__factorial_inverses 5040 244140 285946274 ltac:(discriminate) H17) as H18.
 change (Z.pow 5040 488281 mod 1000000007 = 315940676) in H18.
 pose proof (binary_square_step__factorial_inverses 5040 488281 315940676 ltac:(discriminate) H18) as H19.
 change (Z.pow 5040 976562 mod 1000000007 = 52607406) in H19.
 pose proof (binary_odd_step__factorial_inverses 5040 976562 52607406 ltac:(discriminate) H19) as H20.
 change (Z.pow 5040 1953125 mod 1000000007 = 247352347) in H20.
 pose proof (binary_square_step__factorial_inverses 5040 1953125 247352347 ltac:(discriminate) H20) as H21.
 change (Z.pow 5040 3906250 mod 1000000007 = 138126128) in H21.
 pose proof (binary_square_step__factorial_inverses 5040 3906250 138126128 ltac:(discriminate) H21) as H22.
 change (Z.pow 5040 7812500 mod 1000000007 = 102720595) in H22.
 pose proof (binary_square_step__factorial_inverses 5040 7812500 102720595 ltac:(discriminate) H22) as H23.
 change (Z.pow 5040 15625000 mod 1000000007 = 563293385) in H23.
 pose proof (binary_square_step__factorial_inverses 5040 15625000 563293385 ltac:(discriminate) H23) as H24.
 change (Z.pow 5040 31250000 mod 1000000007 = 363662180) in H24.
 pose proof (binary_square_step__factorial_inverses 5040 31250000 363662180 ltac:(discriminate) H24) as H25.
 change (Z.pow 5040 62500000 mod 1000000007 = 236601140) in H25.
 pose proof (binary_square_step__factorial_inverses 5040 62500000 236601140 ltac:(discriminate) H25) as H26.
 change (Z.pow 5040 125000000 mod 1000000007 = 57438907) in H26.
 pose proof (binary_odd_step__factorial_inverses 5040 125000000 57438907 ltac:(discriminate) H26) as H27.
 change (Z.pow 5040 250000001 mod 1000000007 = 870666623) in H27.
 pose proof (binary_square_step__factorial_inverses 5040 250000001 870666623 ltac:(discriminate) H27) as H28.
 change (Z.pow 5040 500000002 mod 1000000007 = 99801588) in H28.
 pose proof (binary_odd_step__factorial_inverses 5040 500000002 99801588 ltac:(discriminate) H28) as H29.
 change (Z.pow 5040 1000000005 mod 1000000007 = 900198419) in H29.
 exact (eq_trans (f_equal (fun r : Z => (5040*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_40320__factorial_inverses :
 (40320 * (Z.pow 40320 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 40320 1 mod 1000000007 = 40320) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 40320 1 40320 ltac:(discriminate) H0) as H1.
 change (Z.pow 40320 3 mod 1000000007 = 320309164) in H1.
 pose proof (binary_odd_step__factorial_inverses 40320 3 320309164 ltac:(discriminate) H1) as H2.
 change (Z.pow 40320 7 mod 1000000007 = 468905943) in H2.
 pose proof (binary_square_step__factorial_inverses 40320 7 468905943 ltac:(discriminate) H2) as H3.
 change (Z.pow 40320 14 mod 1000000007 = 841609782) in H3.
 pose proof (binary_odd_step__factorial_inverses 40320 14 841609782 ltac:(discriminate) H3) as H4.
 change (Z.pow 40320 29 mod 1000000007 = 515586453) in H4.
 pose proof (binary_odd_step__factorial_inverses 40320 29 515586453 ltac:(discriminate) H4) as H5.
 change (Z.pow 40320 59 mod 1000000007 = 640492526) in H5.
 pose proof (binary_odd_step__factorial_inverses 40320 59 640492526 ltac:(discriminate) H5) as H6.
 change (Z.pow 40320 119 mod 1000000007 = 717311558) in H6.
 pose proof (binary_square_step__factorial_inverses 40320 119 717311558 ltac:(discriminate) H6) as H7.
 change (Z.pow 40320 238 mod 1000000007 = 638636295) in H7.
 pose proof (binary_square_step__factorial_inverses 40320 238 638636295 ltac:(discriminate) H7) as H8.
 change (Z.pow 40320 476 mod 1000000007 = 436332827) in H8.
 pose proof (binary_odd_step__factorial_inverses 40320 476 436332827 ltac:(discriminate) H8) as H9.
 change (Z.pow 40320 953 mod 1000000007 = 537903983) in H9.
 pose proof (binary_odd_step__factorial_inverses 40320 953 537903983 ltac:(discriminate) H9) as H10.
 change (Z.pow 40320 1907 mod 1000000007 = 778967859) in H10.
 pose proof (binary_square_step__factorial_inverses 40320 1907 778967859 ltac:(discriminate) H10) as H11.
 change (Z.pow 40320 3814 mod 1000000007 = 107507434) in H11.
 pose proof (binary_odd_step__factorial_inverses 40320 3814 107507434 ltac:(discriminate) H11) as H12.
 change (Z.pow 40320 7629 mod 1000000007 = 371734145) in H12.
 pose proof (binary_square_step__factorial_inverses 40320 7629 371734145 ltac:(discriminate) H12) as H13.
 change (Z.pow 40320 15258 mod 1000000007 = 591577114) in H13.
 pose proof (binary_odd_step__factorial_inverses 40320 15258 591577114 ltac:(discriminate) H13) as H14.
 change (Z.pow 40320 30517 mod 1000000007 = 809504491) in H14.
 pose proof (binary_odd_step__factorial_inverses 40320 30517 809504491 ltac:(discriminate) H14) as H15.
 change (Z.pow 40320 61035 mod 1000000007 = 326327887) in H15.
 pose proof (binary_square_step__factorial_inverses 40320 61035 326327887 ltac:(discriminate) H15) as H16.
 change (Z.pow 40320 122070 mod 1000000007 = 88455546) in H16.
 pose proof (binary_square_step__factorial_inverses 40320 122070 88455546 ltac:(discriminate) H16) as H17.
 change (Z.pow 40320 244140 mod 1000000007 = 563387435) in H17.
 pose proof (binary_odd_step__factorial_inverses 40320 244140 563387435 ltac:(discriminate) H17) as H18.
 change (Z.pow 40320 488281 mod 1000000007 = 750342359) in H18.
 pose proof (binary_square_step__factorial_inverses 40320 488281 750342359 ltac:(discriminate) H18) as H19.
 change (Z.pow 40320 976562 mod 1000000007 = 768589324) in H19.
 pose proof (binary_odd_step__factorial_inverses 40320 976562 768589324 ltac:(discriminate) H19) as H20.
 change (Z.pow 40320 1953125 mod 1000000007 = 940939036) in H20.
 pose proof (binary_square_step__factorial_inverses 40320 1953125 940939036 ltac:(discriminate) H20) as H21.
 change (Z.pow 40320 3906250 mod 1000000007 = 271045455) in H21.
 pose proof (binary_square_step__factorial_inverses 40320 3906250 271045455 ltac:(discriminate) H21) as H22.
 change (Z.pow 40320 7812500 mod 1000000007 = 161897559) in H22.
 pose proof (binary_square_step__factorial_inverses 40320 7812500 161897559 ltac:(discriminate) H22) as H23.
 change (Z.pow 40320 15625000 mod 1000000007 = 426682748) in H23.
 pose proof (binary_square_step__factorial_inverses 40320 15625000 426682748 ltac:(discriminate) H23) as H24.
 change (Z.pow 40320 31250000 mod 1000000007 = 166424342) in H24.
 pose proof (binary_square_step__factorial_inverses 40320 31250000 166424342 ltac:(discriminate) H24) as H25.
 change (Z.pow 40320 62500000 mod 1000000007 = 416253537) in H25.
 pose proof (binary_square_step__factorial_inverses 40320 62500000 416253537 ltac:(discriminate) H25) as H26.
 change (Z.pow 40320 125000000 mod 1000000007 = 852141334) in H26.
 pose proof (binary_odd_step__factorial_inverses 40320 125000000 852141334 ltac:(discriminate) H26) as H27.
 change (Z.pow 40320 250000001 mod 1000000007 = 476190420) in H27.
 pose proof (binary_square_step__factorial_inverses 40320 250000001 476190420 ltac:(discriminate) H27) as H28.
 change (Z.pow 40320 500000002 mod 1000000007 = 512475202) in H28.
 pose proof (binary_odd_step__factorial_inverses 40320 500000002 512475202 ltac:(discriminate) H28) as H29.
 change (Z.pow 40320 1000000005 mod 1000000007 = 487524805) in H29.
 exact (eq_trans (f_equal (fun r : Z => (40320*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_362880__factorial_inverses :
 (362880 * (Z.pow 362880 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 362880 1 mod 1000000007 = 362880) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 362880 1 362880 ltac:(discriminate) H0) as H1.
 change (Z.pow 362880 3 mod 1000000007 = 505378925) in H1.
 pose proof (binary_odd_step__factorial_inverses 362880 3 505378925 ltac:(discriminate) H1) as H2.
 change (Z.pow 362880 7 mod 1000000007 = 573585433) in H2.
 pose proof (binary_square_step__factorial_inverses 362880 7 573585433 ltac:(discriminate) H2) as H3.
 change (Z.pow 362880 14 mod 1000000007 = 646795767) in H3.
 pose proof (binary_odd_step__factorial_inverses 362880 14 646795767 ltac:(discriminate) H3) as H4.
 change (Z.pow 362880 29 mod 1000000007 = 215897526) in H4.
 pose proof (binary_odd_step__factorial_inverses 362880 29 215897526 ltac:(discriminate) H4) as H5.
 change (Z.pow 362880 59 mod 1000000007 = 973855400) in H5.
 pose proof (binary_odd_step__factorial_inverses 362880 59 973855400 ltac:(discriminate) H5) as H6.
 change (Z.pow 362880 119 mod 1000000007 = 630691834) in H6.
 pose proof (binary_square_step__factorial_inverses 362880 119 630691834 ltac:(discriminate) H6) as H7.
 change (Z.pow 362880 238 mod 1000000007 = 689878254) in H7.
 pose proof (binary_square_step__factorial_inverses 362880 238 689878254 ltac:(discriminate) H7) as H8.
 change (Z.pow 362880 476 mod 1000000007 = 10564502) in H8.
 pose proof (binary_odd_step__factorial_inverses 362880 476 10564502 ltac:(discriminate) H8) as H9.
 change (Z.pow 362880 953 mod 1000000007 = 600531746) in H9.
 pose proof (binary_odd_step__factorial_inverses 362880 953 600531746 ltac:(discriminate) H9) as H10.
 change (Z.pow 362880 1907 mod 1000000007 = 858555494) in H10.
 pose proof (binary_square_step__factorial_inverses 362880 1907 858555494 ltac:(discriminate) H10) as H11.
 change (Z.pow 362880 3814 mod 1000000007 = 117761319) in H11.
 pose proof (binary_odd_step__factorial_inverses 362880 3814 117761319 ltac:(discriminate) H11) as H12.
 change (Z.pow 362880 7629 mod 1000000007 = 410520092) in H12.
 pose proof (binary_square_step__factorial_inverses 362880 7629 410520092 ltac:(discriminate) H12) as H13.
 change (Z.pow 362880 15258 mod 1000000007 = 756001256) in H13.
 pose proof (binary_odd_step__factorial_inverses 362880 15258 756001256 ltac:(discriminate) H13) as H14.
 change (Z.pow 362880 30517 mod 1000000007 = 116715526) in H14.
 pose proof (binary_odd_step__factorial_inverses 362880 30517 116715526 ltac:(discriminate) H14) as H15.
 change (Z.pow 362880 61035 mod 1000000007 = 273642844) in H15.
 pose proof (binary_square_step__factorial_inverses 362880 61035 273642844 ltac:(discriminate) H15) as H16.
 change (Z.pow 362880 122070 mod 1000000007 = 548245501) in H16.
 pose proof (binary_square_step__factorial_inverses 362880 122070 548245501 ltac:(discriminate) H16) as H17.
 change (Z.pow 362880 244140 mod 1000000007 = 262729112) in H17.
 pose proof (binary_odd_step__factorial_inverses 362880 244140 262729112 ltac:(discriminate) H17) as H18.
 change (Z.pow 362880 488281 mod 1000000007 = 352237822) in H18.
 pose proof (binary_square_step__factorial_inverses 362880 488281 352237822 ltac:(discriminate) H18) as H19.
 change (Z.pow 362880 976562 mod 1000000007 = 378803310) in H19.
 pose proof (binary_odd_step__factorial_inverses 362880 976562 378803310 ltac:(discriminate) H19) as H20.
 change (Z.pow 362880 1953125 mod 1000000007 = 526333756) in H20.
 pose proof (binary_square_step__factorial_inverses 362880 1953125 526333756 ltac:(discriminate) H20) as H21.
 change (Z.pow 362880 3906250 mod 1000000007 = 765876996) in H21.
 pose proof (binary_square_step__factorial_inverses 362880 3906250 765876996 ltac:(discriminate) H21) as H22.
 change (Z.pow 362880 7812500 mod 1000000007 = 896011040) in H22.
 pose proof (binary_square_step__factorial_inverses 362880 7812500 896011040 ltac:(discriminate) H22) as H23.
 change (Z.pow 362880 15625000 mod 1000000007 = 182031154) in H23.
 pose proof (binary_square_step__factorial_inverses 362880 15625000 182031154 ltac:(discriminate) H23) as H24.
 change (Z.pow 362880 31250000 mod 1000000007 = 794624336) in H24.
 pose proof (binary_square_step__factorial_inverses 362880 31250000 794624336 ltac:(discriminate) H24) as H25.
 change (Z.pow 362880 62500000 mod 1000000007 = 943446086) in H25.
 pose proof (binary_square_step__factorial_inverses 362880 62500000 943446086 ltac:(discriminate) H25) as H26.
 change (Z.pow 362880 125000000 mod 1000000007 = 958085826) in H26.
 pose proof (binary_odd_step__factorial_inverses 362880 125000000 958085826 ltac:(discriminate) H26) as H27.
 change (Z.pow 362880 250000001 mod 1000000007 = 158730140) in H27.
 pose proof (binary_square_step__factorial_inverses 362880 250000001 158730140 ltac:(discriminate) H27) as H28.
 change (Z.pow 362880 500000002 mod 1000000007 = 168052801) in H28.
 pose proof (binary_odd_step__factorial_inverses 362880 500000002 168052801 ltac:(discriminate) H28) as H29.
 change (Z.pow 362880 1000000005 mod 1000000007 = 831947206) in H29.
 exact (eq_trans (f_equal (fun r : Z => (362880*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_3628800__factorial_inverses :
 (3628800 * (Z.pow 3628800 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 3628800 1 mod 1000000007 = 3628800) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 3628800 1 3628800 ltac:(discriminate) H0) as H1.
 change (Z.pow 3628800 3 mod 1000000007 = 378921465) in H1.
 pose proof (binary_odd_step__factorial_inverses 3628800 3 378921465 ltac:(discriminate) H1) as H2.
 change (Z.pow 3628800 7 mod 1000000007 = 289849022) in H2.
 pose proof (binary_square_step__factorial_inverses 3628800 7 289849022 ltac:(discriminate) H2) as H3.
 change (Z.pow 3628800 14 mod 1000000007 = 966269306) in H3.
 pose proof (binary_odd_step__factorial_inverses 3628800 14 966269306 ltac:(discriminate) H3) as H4.
 change (Z.pow 3628800 29 mod 1000000007 = 714910042) in H4.
 pose proof (binary_odd_step__factorial_inverses 3628800 29 714910042 ltac:(discriminate) H4) as H5.
 change (Z.pow 3628800 59 mod 1000000007 = 258820795) in H5.
 pose proof (binary_odd_step__factorial_inverses 3628800 59 258820795 ltac:(discriminate) H5) as H6.
 change (Z.pow 3628800 119 mod 1000000007 = 383424403) in H6.
 pose proof (binary_square_step__factorial_inverses 3628800 119 383424403 ltac:(discriminate) H6) as H7.
 change (Z.pow 3628800 238 mod 1000000007 = 786806512) in H7.
 pose proof (binary_square_step__factorial_inverses 3628800 238 786806512 ltac:(discriminate) H7) as H8.
 change (Z.pow 3628800 476 mod 1000000007 = 992154770) in H8.
 pose proof (binary_odd_step__factorial_inverses 3628800 476 992154770 ltac:(discriminate) H8) as H9.
 change (Z.pow 3628800 953 mod 1000000007 = 78914666) in H9.
 pose proof (binary_odd_step__factorial_inverses 3628800 953 78914666 ltac:(discriminate) H9) as H10.
 change (Z.pow 3628800 1907 mod 1000000007 = 392929665) in H10.
 pose proof (binary_square_step__factorial_inverses 3628800 1907 392929665 ltac:(discriminate) H10) as H11.
 change (Z.pow 3628800 3814 mod 1000000007 = 556256185) in H11.
 pose proof (binary_odd_step__factorial_inverses 3628800 3814 556256185 ltac:(discriminate) H11) as H12.
 change (Z.pow 3628800 7629 mod 1000000007 = 952079997) in H12.
 pose proof (binary_square_step__factorial_inverses 3628800 7629 952079997 ltac:(discriminate) H12) as H13.
 change (Z.pow 3628800 15258 mod 1000000007 = 342325811) in H13.
 pose proof (binary_odd_step__factorial_inverses 3628800 15258 342325811 ltac:(discriminate) H13) as H14.
 change (Z.pow 3628800 30517 mod 1000000007 = 573393639) in H14.
 pose proof (binary_odd_step__factorial_inverses 3628800 30517 573393639 ltac:(discriminate) H14) as H15.
 change (Z.pow 3628800 61035 mod 1000000007 = 703241402) in H15.
 pose proof (binary_square_step__factorial_inverses 3628800 61035 703241402 ltac:(discriminate) H15) as H16.
 change (Z.pow 3628800 122070 mod 1000000007 = 25086342) in H16.
 pose proof (binary_square_step__factorial_inverses 3628800 122070 25086342 ltac:(discriminate) H16) as H17.
 change (Z.pow 3628800 244140 mod 1000000007 = 550535696) in H17.
 pose proof (binary_odd_step__factorial_inverses 3628800 244140 550535696 ltac:(discriminate) H17) as H18.
 change (Z.pow 3628800 488281 mod 1000000007 = 260106214) in H18.
 pose proof (binary_square_step__factorial_inverses 3628800 488281 260106214 ltac:(discriminate) H18) as H19.
 change (Z.pow 3628800 976562 mod 1000000007 = 87827102) in H19.
 pose proof (binary_odd_step__factorial_inverses 3628800 976562 87827102 ltac:(discriminate) H19) as H20.
 change (Z.pow 3628800 1953125 mod 1000000007 = 167965765) in H20.
 pose proof (binary_square_step__factorial_inverses 3628800 1953125 167965765 ltac:(discriminate) H20) as H21.
 change (Z.pow 3628800 3906250 mod 1000000007 = 14547739) in H21.
 pose proof (binary_square_step__factorial_inverses 3628800 3906250 14547739 ltac:(discriminate) H21) as H22.
 change (Z.pow 3628800 7812500 mod 1000000007 = 708530669) in H22.
 pose proof (binary_square_step__factorial_inverses 3628800 7812500 708530669 ltac:(discriminate) H22) as H23.
 change (Z.pow 3628800 15625000 mod 1000000007 = 399477626) in H23.
 pose proof (binary_square_step__factorial_inverses 3628800 15625000 399477626 ltac:(discriminate) H23) as H24.
 change (Z.pow 3628800 31250000 mod 1000000007 = 557519272) in H24.
 pose proof (binary_square_step__factorial_inverses 3628800 31250000 557519272 ltac:(discriminate) H24) as H25.
 change (Z.pow 3628800 62500000 mod 1000000007 = 475615832) in H25.
 pose proof (binary_square_step__factorial_inverses 3628800 62500000 475615832 ltac:(discriminate) H25) as H26.
 change (Z.pow 3628800 125000000 mod 1000000007 = 65579298) in H26.
 pose proof (binary_odd_step__factorial_inverses 3628800 125000000 65579298 ltac:(discriminate) H26) as H27.
 change (Z.pow 3628800 250000001 mod 1000000007 = 625004196) in H27.
 pose proof (binary_square_step__factorial_inverses 3628800 250000001 625004196 ltac:(discriminate) H27) as H28.
 change (Z.pow 3628800 500000002 mod 1000000007 = 283194722) in H28.
 pose proof (binary_odd_step__factorial_inverses 3628800 500000002 283194722 ltac:(discriminate) H28) as H29.
 change (Z.pow 3628800 1000000005 mod 1000000007 = 283194722) in H29.
 exact (eq_trans (f_equal (fun r : Z => (3628800*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma inverse_39916800__factorial_inverses :
 (39916800 * (Z.pow 39916800 1000000005 mod 1000000007)) mod 1000000007 = 1.
Proof.
 assert (H0 : Z.pow 39916800 1 mod 1000000007 = 39916800) by reflexivity.
 pose proof (binary_odd_step__factorial_inverses 39916800 1 39916800 ltac:(discriminate) H0) as H1.
 change (Z.pow 39916800 3 mod 1000000007 = 344466387) in H1.
 pose proof (binary_odd_step__factorial_inverses 39916800 3 344466387 ltac:(discriminate) H1) as H2.
 change (Z.pow 39916800 7 mod 1000000007 = 416358403) in H2.
 pose proof (binary_square_step__factorial_inverses 39916800 7 416358403 ltac:(discriminate) H2) as H3.
 change (Z.pow 39916800 14 mod 1000000007 = 535230183) in H3.
 pose proof (binary_odd_step__factorial_inverses 39916800 14 535230183 ltac:(discriminate) H3) as H4.
 change (Z.pow 39916800 29 mod 1000000007 = 809189132) in H4.
 pose proof (binary_odd_step__factorial_inverses 39916800 29 809189132 ltac:(discriminate) H4) as H5.
 change (Z.pow 39916800 59 mod 1000000007 = 645405064) in H5.
 pose proof (binary_odd_step__factorial_inverses 39916800 59 645405064 ltac:(discriminate) H5) as H6.
 change (Z.pow 39916800 119 mod 1000000007 = 546153053) in H6.
 pose proof (binary_square_step__factorial_inverses 39916800 119 546153053 ltac:(discriminate) H6) as H7.
 change (Z.pow 39916800 238 mod 1000000007 = 213238724) in H7.
 pose proof (binary_square_step__factorial_inverses 39916800 238 213238724 ltac:(discriminate) H7) as H8.
 change (Z.pow 39916800 476 mod 1000000007 = 94852905) in H8.
 pose proof (binary_odd_step__factorial_inverses 39916800 476 94852905 ltac:(discriminate) H8) as H9.
 change (Z.pow 39916800 953 mod 1000000007 = 982031698) in H9.
 pose proof (binary_odd_step__factorial_inverses 39916800 953 982031698 ltac:(discriminate) H9) as H10.
 change (Z.pow 39916800 1907 mod 1000000007 = 257621570) in H10.
 pose proof (binary_square_step__factorial_inverses 39916800 1907 257621570 ltac:(discriminate) H10) as H11.
 change (Z.pow 39916800 3814 mod 1000000007 = 864682796) in H11.
 pose proof (binary_odd_step__factorial_inverses 39916800 3814 864682796 ltac:(discriminate) H11) as H12.
 change (Z.pow 39916800 7629 mod 1000000007 = 228276089) in H12.
 pose proof (binary_square_step__factorial_inverses 39916800 7629 228276089 ltac:(discriminate) H12) as H13.
 change (Z.pow 39916800 15258 mod 1000000007 = 444366117) in H13.
 pose proof (binary_odd_step__factorial_inverses 39916800 15258 444366117 ltac:(discriminate) H13) as H14.
 change (Z.pow 39916800 30517 mod 1000000007 = 393584171) in H14.
 pose proof (binary_odd_step__factorial_inverses 39916800 30517 393584171 ltac:(discriminate) H14) as H15.
 change (Z.pow 39916800 61035 mod 1000000007 = 545448910) in H15.
 pose proof (binary_square_step__factorial_inverses 39916800 61035 545448910 ltac:(discriminate) H15) as H16.
 change (Z.pow 39916800 122070 mod 1000000007 = 337586523) in H16.
 pose proof (binary_square_step__factorial_inverses 39916800 122070 337586523 ltac:(discriminate) H16) as H17.
 change (Z.pow 39916800 244140 mod 1000000007 = 713476916) in H17.
 pose proof (binary_odd_step__factorial_inverses 39916800 244140 713476916 ltac:(discriminate) H17) as H18.
 change (Z.pow 39916800 488281 mod 1000000007 = 575587077) in H18.
 pose proof (binary_square_step__factorial_inverses 39916800 488281 575587077 ltac:(discriminate) H18) as H19.
 change (Z.pow 39916800 976562 mod 1000000007 = 890300569) in H19.
 pose proof (binary_odd_step__factorial_inverses 39916800 976562 890300569 ltac:(discriminate) H19) as H20.
 change (Z.pow 39916800 1953125 mod 1000000007 = 372216914) in H20.
 pose proof (binary_square_step__factorial_inverses 39916800 1953125 372216914 ltac:(discriminate) H20) as H21.
 change (Z.pow 39916800 3906250 mod 1000000007 = 97865386) in H21.
 pose proof (binary_square_step__factorial_inverses 39916800 3906250 97865386 ltac:(discriminate) H21) as H22.
 change (Z.pow 39916800 7812500 mod 1000000007 = 709885565) in H22.
 pose proof (binary_square_step__factorial_inverses 39916800 7812500 709885565 ltac:(discriminate) H22) as H23.
 change (Z.pow 39916800 15625000 mod 1000000007 = 867806648) in H23.
 pose proof (binary_square_step__factorial_inverses 39916800 15625000 867806648 ltac:(discriminate) H23) as H24.
 change (Z.pow 39916800 31250000 mod 1000000007 = 41377293) in H24.
 pose proof (binary_square_step__factorial_inverses 39916800 31250000 41377293 ltac:(discriminate) H24) as H25.
 change (Z.pow 39916800 62500000 mod 1000000007 = 364023289) in H25.
 pose proof (binary_square_step__factorial_inverses 39916800 62500000 364023289 ltac:(discriminate) H25) as H26.
 change (Z.pow 39916800 125000000 mod 1000000007 = 6786843) in H26.
 pose proof (binary_odd_step__factorial_inverses 39916800 125000000 6786843 ltac:(discriminate) H26) as H27.
 change (Z.pow 39916800 250000001 mod 1000000007 = 806344393) in H27.
 pose proof (binary_square_step__factorial_inverses 39916800 250000001 806344393 ltac:(discriminate) H27) as H28.
 change (Z.pow 39916800 500000002 mod 1000000007 = 571199524) in H28.
 pose proof (binary_odd_step__factorial_inverses 39916800 500000002 571199524 ltac:(discriminate) H28) as H29.
 change (Z.pow 39916800 1000000005 mod 1000000007 = 571199524) in H29.
 exact (eq_trans (f_equal (fun r : Z => (39916800*r) mod 1000000007) H29) (eq_refl 1)).
Qed.
Lemma small_factorial_inverse__factorial_inverses : forall i,
 0 <= i <= 11 ->
 (small_factorial i * power_mod (small_factorial i) 1000000005) mod 1000000007 = 1.
Proof.
 intros i Hi. unfold power_mod.
 assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7 \/ i=8 \/ i=9 \/ i=10 \/ i=11) as H by lia.
 repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst i.
 - change ((1 * (Z.pow 1 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_1__factorial_inverses.
 - change ((1 * (Z.pow 1 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_1__factorial_inverses.
 - change ((2 * (Z.pow 2 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_2__factorial_inverses.
 - change ((6 * (Z.pow 6 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_6__factorial_inverses.
 - change ((24 * (Z.pow 24 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_24__factorial_inverses.
 - change ((120 * (Z.pow 120 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_120__factorial_inverses.
 - change ((720 * (Z.pow 720 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_720__factorial_inverses.
 - change ((5040 * (Z.pow 5040 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_5040__factorial_inverses.
 - change ((40320 * (Z.pow 40320 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_40320__factorial_inverses.
 - change ((362880 * (Z.pow 362880 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_362880__factorial_inverses.
 - change ((3628800 * (Z.pow 3628800 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_3628800__factorial_inverses.
 - change ((39916800 * (Z.pow 39916800 1000000005 mod 1000000007)) mod 1000000007 = 1).
   exact inverse_39916800__factorial_inverses.
Qed.
Lemma factorial_current_step__factorial_inverses : forall i f,
 1 <= i <= 11 -> f = Z.rem (small_factorial (i-1)) 1000000007 ->
 Z.rem (f*i) 1000000007 = small_factorial i.
Proof.
 intros i f Hi Hf.
 destruct (small_factorial_step__factorial_inverses i Hi) as [E [Bi Bprev]].
 rewrite Z.rem_small in Hf by lia. subst f.
 rewrite <- E. apply Z.rem_small. lia.
Qed.
Lemma factorial_inverse_append__factorial_inverses : forall fi i f r,
 1 <= i <= 11 -> Zlength fi = i -> FactorialInverses fi i ->
 f = Z.rem (small_factorial (i-1)) 1000000007 ->
 r = power_mod (Z.rem (f*i) 1000000007) 1000000005 ->
 0 <= r < 1000000007 -> FactorialInverses (fi ++ [r]) (i+1).
Proof.
 intros fi i f r Hi Hlen Hfi Hf Hr Hrange.
 rewrite (factorial_current_step__factorial_inverses i f Hi Hf) in Hr.
 unfold FactorialInverses in *. intros a Ha.
 destruct (Z_lt_ge_dec a i) as [Hai|Hai].
 - rewrite app_Znth1 by lia. apply Hfi. lia.
 - assert (a=i) by lia. subst a.
   rewrite app_Znth2 by lia. rewrite Hlen, Z.sub_diag, Znth0_cons.
   split; [exact Hrange|]. split.
   + rewrite Hr. reflexivity.
   + rewrite Hr. apply small_factorial_inverse__factorial_inverses. lia.
Qed.
Lemma factorial_inverse_singleton__factorial_inverses : FactorialInverses (1 :: nil) 1.
Proof.
  unfold FactorialInverses.
  intros i Hi.
  assert (Ei : i = 0) by lia.
  subst i.
  assert (Ef : small_factorial 0 = 1) by reflexivity.
  change (0 <= 1 < 1000000007 /\
    1 = Z.pow (small_factorial 0) 1000000005 mod 1000000007 /\
    (small_factorial 0 * 1) mod 1000000007 = 1).
  rewrite Ef, Z.pow_1_l by lia.
  repeat split; reflexivity || lia.
Qed.
Lemma walk_product_sign__residue_accumulation : forall (l : list Z) (f : Z -> Z),
 (forall a, In a l -> 0 <= f a) ->
 0 <= fold_right Z.mul 1 (map f l) /\
 (0 < fold_right Z.mul 1 (map f l) <-> forall a, In a l -> 0 < f a).
Proof.
 induction l as [|a l IH]; intros f H; cbn [map fold_right].
 - split; [lia|]. split; [intros; contradiction|lia].
 - pose proof (H a (or_introl eq_refl)) as Ha.
   destruct (IH f ltac:(intros; apply H; right; assumption)) as [Hl Hp].
   split; [nia|]. split.
   + intros Hpos x [<-|Hx]; [nia|]. exact (proj1 Hp ltac:(nia) x Hx).
   + intros Hall. pose proof (Hall a (or_introl eq_refl)).
     assert (0 < fold_right Z.mul 1 (map f l)).
     { apply Hp. intros x Hx; apply Hall; right; assumption. } nia.
Qed.
Lemma walk_sum_nonnegative__residue_accumulation : forall (l : list Z) (f : Z -> Z),
 (forall a, In a l -> 0 <= f a) -> 0 <= fold_right Z.add 0 (map f l).
Proof.
 induction l as [|a l IH]; intros f H; cbn [map fold_right]; [lia|].
 pose proof (H a (or_introl eq_refl)).
 pose proof (IH f ltac:(intros; apply H; right; assumption)). lia.
Qed.
Lemma walk_count_nonnegative__residue_accumulation : forall ws ds ms n t k,
 0 <= walk_survival_count ws ds ms n t k.
Proof.
 intros; unfold walk_survival_count.
 exact (proj1 (walk_product_sign__residue_accumulation (Zrange 0 k) (walk_axis_count ws ds ms n t) ltac:(intros; unfold walk_axis_count; apply Zlength_nonneg))).
Qed.
Lemma walk_residue_nonnegative__residue_accumulation : forall ws ds ms n r,
 0 <= walk_residue_sum ws ds ms n r.
Proof.
 intros; unfold walk_residue_sum. apply walk_sum_nonnegative__residue_accumulation.
 intros; apply walk_sum_nonnegative__residue_accumulation.
 intros; apply walk_count_nonnegative__residue_accumulation.
Qed.
Lemma walk_residue_step__residue_accumulation : forall ws ds ms n r,
 0 <= r -> walk_residue_sum ws ds ms n (r+1) =
 walk_residue_sum ws ds ms n r +
 fold_right Z.add 0 (map (fun q => walk_survival_count ws ds ms n (q*n+r) (Zlength ws))
 (Zrange 0 1000000002)).
Proof.
 intros ws ds ms n r Hr; unfold walk_residue_sum.
 generalize (1000000002); intros Q.
 set (F := fun s => fold_right Z.add 0 (map
   (fun q => walk_survival_count ws ds ms n (q*n+s) (Zlength ws)) (Zrange 0 Q))).
 change (fold_right Z.add 0 (map F (Zrange 0 (r+1))) =
   fold_right Z.add 0 (map F (Zrange 0 r)) + F r).
 rewrite (walk_range_map_sum__periodic_finite_result 0 (r+1) F).
 rewrite (walk_range_map_sum__periodic_finite_result 0 r F).
 apply sum_Z_range_extend_right; assumption.
Qed.
Lemma walk_factors_product__residue_accumulation : forall ws ds ms n r k cs bs t,
 WalkFactors ws ds ms n r k cs bs -> 0 <= t ->
 walk_survival_count ws ds ms n ((t+1)*n+r) k =
 fold_right Z.mul 1 (map (fun a => Z.max 0 (Znth a cs 0-Znth a bs 0*t)) (Zrange 0 k)).
Proof.
 intros ws ds ms n r k cs bs t HF Ht. unfold walk_survival_count.
 f_equal. apply map_ext_in. intros a Ha. apply In_Zrange in Ha.
 exact (proj2 (proj2 (HF a Ha)) t Ht).
Qed.
Lemma walk_initial_dead__residue_accumulation : forall ws ds ms n k dd ll hh stationary survivors T,
 Zlength ws = k -> 1 <= k <= 10 -> n <= T ->
 WalkExtrema ds ms n n 10 dd ll hh ->
 WalkFlags ws dd ll hh k stationary survivors -> survivors <> 1 ->
 walk_survival_count ws ds ms n T k = 0.
Proof.
 intros ws ds ms n k dd ll hh stationary survivors T Hlen Hk HT HE HF Hdead.
 assert (Hex : exists a, 0 <= a < k /\ Znth a ws 0 <= Znth a hh 0-Znth a ll 0).
 { destruct (Sum.prop_dec (exists a, 0 <= a < k /\ Znth a ws 0 <= Znth a hh 0-Znth a ll 0)) as [H|H]; [exact H|].
   exfalso; apply Hdead; apply (proj2 HF). intros a Ha.
   destruct (Z_lt_ge_dec (Znth a hh 0-Znth a ll 0) (Znth a ws 0)); [assumption|].
   exfalso; apply H; exists a; split; [exact Ha|lia]. }
 destruct Hex as [a [Ha Hwide]].
 destruct (HE a ltac:(lia)) as [_ [_ [_ [_ [[u [Hu Eu]] [v [Hv Ev]]]]]]].
 assert (Eaxis : walk_axis_count ws ds ms n T a = 0).
 { unfold walk_axis_count. rewrite filter_impossible__factor_transition_05_08; [apply Zlength_nil|].
   intros x Hs. pose proof (Hs u ltac:(lia)); pose proof (Hs v ltac:(lia)).
   rewrite Eu in H; rewrite Ev in H0; lia. }
 unfold walk_survival_count.
 assert (Hin : In a (Zrange 0 k)) by (apply In_Zrange; exact Ha).
 clear -Eaxis Hin. revert Hin. induction (Zrange 0 k) as [|x xs IH]; intros Hin; [contradiction|].
 cbn [map fold_right]. destruct Hin as [<-|Hin]; [rewrite Eaxis; ring|].
 rewrite (IH Hin); ring.
Qed.
Lemma walk_residue_affine__residue_accumulation :
 forall ws ds ms n r k dd ll hh cs bs stationary survivors valid last,
 0 < n -> 0 <= r -> Zlength ws = k -> 1 <= k <= 10 ->
 (forall a, 0 <= a < k -> 1 <= Znth a ws 0 <= 1000000000) ->
 WalkExtrema ds ms n n 10 dd ll hh ->
 WalkFlags ws dd ll hh k stationary survivors ->
 (stationary = 0 \/ survivors = 0) ->
 WalkFactors ws ds ms n r k cs bs ->
 WalkHorizon cs bs k survivors valid last ->
 fold_right Z.add 0 (map (fun q => walk_survival_count ws ds ms n (q*n+r) k)
   (Zrange 0 1000000002)) =
 walk_survival_count ws ds ms n r k +
 (if Z.eq_dec valid 1 then affine_sum cs bs k last else 0).
Proof.
 intros ws ds ms n r k dd ll hh cs bs stationary survivors valid last Hn Hr Hlen Hk HW HE HFlags Hbranch HF HH.
 remember 1000000002 as Q eqn:EQ.
 destruct HH as [HL [HV [HI HT]]].
 assert (Psign : forall t, 0 <= t ->
  0 <= walk_survival_count ws ds ms n ((t+1)*n+r) k /\
  (0 < walk_survival_count ws ds ms n ((t+1)*n+r) k <->
   forall a, 0 <= a < k -> 0 < Znth a cs 0-Znth a bs 0*t)).
 { intros t Ht. rewrite (walk_factors_product__residue_accumulation ws ds ms n r k cs bs t HF Ht).
   destruct (walk_product_sign__residue_accumulation (Zrange 0 k)
    (fun a => Z.max 0 (Znth a cs 0-Znth a bs 0*t)) ltac:(intros; apply Z.le_max_l)) as [H0 H1].
   split; [exact H0|]. rewrite H1. split.
   - intros H a Ha. specialize (H a (proj1 (In_Zrange 0 k a) Ha)). lia.
   - intros H a Ha. apply In_Zrange in Ha. specialize (H a Ha). lia. }
 rewrite walk_range_map_sum__periodic_finite_result.
 rewrite sum_Z_range_cons by lia.

 replace (0*n+r) with r by ring. f_equal.
 destruct (Z.eq_dec valid 1) as [EV|EV].
 - assert (HC : survivors=1 /\ forall a, 0 <= a < k -> 0 < Znth a cs 0) by (exact (proj1 HI EV)).
   assert (Hnotzero : ~ (forall a, 0 <= a < k -> Znth a bs 0 = 0)).
   { intros HB.
     pose proof (walk_omitted_cycles_zero__periodic_finite_result ws ds ms n k dd ll hh stationary survivors
      Hn Hlen Hk HW HE HFlags Hbranch 1000000002 r ltac:(lia) Hr) as EZ.
     rewrite Hlen in EZ.
     pose proof (proj2 (proj2 (Psign 1000000001 ltac:(lia))) ltac:(intros a Ha; rewrite HB by exact Ha; pose proof (proj2 HC a Ha); nia)) as HP.
     replace ((1000000001+1)*n+r) with (1000000002*n+r) in HP by ring. lia. }
   assert (EL : forall t, 0 <= t <= last ->
    walk_survival_count ws ds ms n ((t+1)*n+r) k = affine_product cs bs t k).
   { intros t Ht. rewrite (walk_factors_product__residue_accumulation ws ds ms n r k cs bs t HF ltac:(lia)).
     unfold affine_product. f_equal. apply map_ext_in. intros a Ha. apply In_Zrange in Ha.
     pose proof (proj2 (HT EV t ltac:(lia)) (or_introl (proj2 Ht)) a Ha). lia. }
   assert (EZ : forall t, last < t -> 0 <= t ->
    walk_survival_count ws ds ms n ((t+1)*n+r) k = 0).
   { intros t Hlarge Ht. destruct (Psign t Ht) as [H0 H1].
     assert (~ (0 < walk_survival_count ws ds ms n ((t+1)*n+r) k)).
     { intros HP. pose proof (proj1 H1 HP) as Hpos.
       pose proof (proj1 (HT EV t Ht) Hpos) as Hcases.
       destruct Hcases as [HP0|[_ HP0]]; [lia|contradiction]. } lia. }
   unfold affine_sum. rewrite walk_range_map_sum__periodic_finite_result.
   rewrite (sum_Z_range_split 1 (last+2) Q) by lia.
   rewrite (sum_Z_range_eq_zero (last+2) Q).
   2: { intros q Hq. replace (q*n+r) with (((q-1)+1)*n+r) by ring. apply EZ; lia. }
   rewrite Z.add_0_r.
   replace (last+2) with ((last+1)+1) by ring.
   change (Sum.sum (fun q => 0+1 <= q < (last+1)+1)
     (fun q => walk_survival_count ws ds ms n (q*n+r) k) =
     Sum.sum (fun t => 0 <= t < last+1) (fun t => affine_product cs bs t k)).
   rewrite sum_Z_range_shift.
   apply sum_Z_range_ext. intros t Ht.
   replace (t+1) with (t+1) by reflexivity. apply EL; lia.
 - apply sum_Z_range_eq_zero. intros q Hq.
   replace (q*n+r) with (((q-1)+1)*n+r) by ring.
   destruct (Z.eq_dec survivors 1) as [HS|HS].
   + destruct (Psign (q-1) ltac:(lia)) as [H0 H1].
     assert (~ (0 < walk_survival_count ws ds ms n (((q-1)+1)*n+r) k)).
     { intros HP. pose proof (proj1 H1 HP) as Hpos. apply EV. apply (proj2 HI). split; [exact HS|].
       intros a Ha. specialize (Hpos a Ha). destruct (HF a Ha) as [_ [HB _]]. nia. } lia.
   + apply (walk_initial_dead__residue_accumulation ws ds ms n k dd ll hh stationary survivors);
      try assumption; nia.
Qed.
Lemma walk_mod_add__residue_accumulation : forall x y,
 0 <= x -> 0 <= y ->
 Z.rem (Z.rem x 1000000007 + Z.rem y 1000000007) 1000000007 =
 Z.rem (x+y) 1000000007.
Proof.
 intros x y Hx Hy.
 pose proof (Z.rem_nonneg x 1000000007 ltac:(lia) Hx) as Hrx.
 pose proof (Z.rem_nonneg y 1000000007 ltac:(lia) Hy) as Hry.
 rewrite !Z.rem_mod_nonneg by lia.
 rewrite <- Z.add_mod by lia. reflexivity.
Qed.
Lemma walk_affine_nonnegative__residue_accumulation : forall ws ds ms n r k cs bs initial valid last,
 WalkFactors ws ds ms n r k cs bs -> WalkHorizon cs bs k initial valid last -> valid=1 ->
 0 <= affine_sum cs bs k last.
Proof.
 intros ws ds ms n r k cs bs initial valid last HF [HL [HV [HI HT]]] EV.
 unfold affine_sum. apply walk_sum_nonnegative__residue_accumulation.
 intros t Ht. apply In_Zrange in Ht. unfold affine_product.
 assert (Ht0 : 0<=t) by lia. assert (Htl : t<=last) by lia.
 exact (proj1 (walk_product_sign__residue_accumulation (Zrange 0 k) (fun a => Znth a cs 0-Znth a bs 0*t) ltac:(
  intros a Ha; apply In_Zrange in Ha;
  pose proof (proj2 (HT EV t Ht0) (or_introl Htl) a Ha); lia))).
Qed.
Lemma walk_mod_add_three__residue_accumulation : forall x y z,
 0 <= x -> 0 <= y -> 0 <= z ->
 Z.rem (Z.rem (Z.rem x 1000000007 + Z.rem y 1000000007) 1000000007 +
 Z.modulo z 1000000007) 1000000007 = Z.rem (x+y+z) 1000000007.
Proof.
 intros x y z Hx Hy Hz.
 rewrite <- (Z.rem_mod_nonneg z 1000000007) by lia.
 rewrite (walk_mod_add__residue_accumulation x y Hx Hy).
 apply walk_mod_add__residue_accumulation; lia.
Qed.
Lemma walk_positive_extra_count__factor_positive_extra :
  forall ws ds ms n r dd ll hh pp pl ph a t,
  0<n -> 0<=r<n -> 0<=a<10 -> 0<=t ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkExtrema ds ms n r 10 pp pl ph ->
  0<Znth a dd 0 -> 0<=Znth a ph 0+Znth a dd 0-Znth a hh 0 ->
  walk_axis_count ws ds ms n ((t+1)*n+r) a =
  Z.max 0 (Znth a ws 0-(Znth a hh 0-Znth a ll 0)-
    (Znth a ph 0+Znth a dd 0-Znth a hh 0)-Znth a dd 0*t).
Proof.
  intros ws ds ms n r dd ll hh pp pl ph a t Hn Hr Ha Ht He Hp Hd Hex.
  destruct (He a Ha) as [Ed [Hl [Hh [Hb [Hlo Hhi]]]]].
  destruct (Hp a Ha) as [Ep [Hpl [Hph [Hpb [Hplo Hphi]]]]].
  assert (Hbnew: forall u, 0<=u<=(t+1)*n+r ->
    Znth a ll 0<=walk_displacement ds ms n u a<=(t+1)*Znth a dd 0+Znth a ph 0).
  { intros u Hu.
    pose proof (Z.mod_pos_bound u n Hn) as Hmod.
    pose proof (Z.div_mod u n ltac:(lia)) as Hdiv.
    assert (Hq: 0<=u/n) by (apply Z.div_pos; lia).
    assert (Hqt: u/n<=t+1) by nia.
    replace u with ((u/n)*n+u mod n) by nia.
    rewrite walk_displacement_periodic__factor_transition_25_28 by lia.
    rewrite <-Ed.
    pose proof (Hb (u mod n) ltac:(lia)) as Hcy.
    destruct (Z.eq_dec (u/n) (t+1)) as [Eq|Eq].
    - assert (Hsr: u mod n<=r) by nia.
      pose proof (Hpb (u mod n) ltac:(lia)) as Hpr. rewrite Eq. nia.
    - assert (Hqq: u/n<=t) by lia. nia. }
  destruct Hlo as [ul [Hul Eul]]. destruct Hphi as [uh [Huh Euh]].
  assert (Hattlo: exists u, 0<=u<=(t+1)*n+r /\ walk_displacement ds ms n u a=Znth a ll 0).
  { exists ul. split; [nia|exact Eul]. }
  assert (Hatthi: exists u, 0<=u<=(t+1)*n+r /\
    walk_displacement ds ms n u a=(t+1)*Znth a dd 0+Znth a ph 0).
  { exists ((t+1)*n+uh). split; [nia|].
    rewrite walk_displacement_periodic__factor_transition_25_28 by lia.
    rewrite <-Ed,Euh. reflexivity. }
  rewrite (walk_axis_interval_count__factor_transition_25_28 ws ds ms n ((t+1)*n+r) a
    (Znth a ll 0) ((t+1)*Znth a dd 0+Znth a ph 0)) by (try nia; assumption).
  f_equal. ring.
Qed.
Lemma walk_positive_extra_horizon_keep__factor_positive_extra :
  forall cs bs j initial valid last C B,
  Zlength cs=10 -> Zlength bs=10 -> 0<=j<10 ->
  0<C<=1000000000 -> 0<B -> last<=(C-1)/B ->
  WalkHorizon cs bs j initial valid last ->
  WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs) (j+1) initial valid last.
Proof.
  intros cs bs j initial valid last C B Hcs Hbs Hj HC HB Hql
    [Hl [Hv [Hvalid Htime]]].
  pose proof (Z.mod_pos_bound (C-1) B HB) as Hm.
  pose proof (Z.div_mod (C-1) B ltac:(lia)) as Hd.
  unfold WalkHorizon. split; [exact Hl|]. split; [exact Hv|]. split.
  - split.
    + intro H. apply Hvalid in H. destruct H as [Hi H]. split; [exact Hi|].
      intros a Ha. destruct (Z.eq_dec a j) as [->|Ne].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply H. lia.
    + intros [Hi H]. apply Hvalid. split; [exact Hi|].
      intros a Ha. specialize (H a ltac:(lia)). rewrite Znth_replace_Znth_Diff in H by lia. exact H.
  - intros Hval t Ht. split.
    + intro H. pose proof (H j ltac:(lia)) as Hcur.
      rewrite !Znth_replace_Znth_Same in Hcur by lia.
      assert (Hold: forall a, 0<=a<j -> 0<Znth a cs 0-Znth a bs 0*t).
      { intros a Ha. specialize (H a ltac:(lia)). rewrite !Znth_replace_Znth_Diff in H by lia. exact H. }
      apply (proj1 (Htime Hval t Ht)) in Hold.
      destruct Hold as [Hle|[Hbig Hz]]; [left;exact Hle|exfalso;nia].
    + intros [Hle|[Hbig Hz]].
      * assert (Hold: forall a, 0<=a<j -> 0<Znth a cs 0-Znth a bs 0*t).
        { apply (proj2 (Htime Hval t Ht)). left;exact Hle. }
        intros a Ha. destruct (Z.eq_dec a j) as [->|Ne].
        -- rewrite !Znth_replace_Znth_Same by lia. nia.
        -- rewrite !Znth_replace_Znth_Diff by lia. apply Hold;lia.
      * specialize (Hz j ltac:(lia)). rewrite Znth_replace_Znth_Same in Hz by lia. lia.
Qed.
Lemma walk_positive_extra_factors__factor_positive_extra :
 forall ws ds ms n r j dd ll hh pp pl ph cs bs,
 1<=n<=500000 -> 0<=r<n -> 0<=j<10 ->
 Zlength cs=10 -> Zlength bs=10 -> 1<=Znth j ws 0<=1000000000 ->
 (forall s, 0<=s<n -> Znth s ms 0 = -1 \/ Znth s ms 0 = 1) ->
 WalkExtrema ds ms n n 10 dd ll hh -> WalkExtrema ds ms n r 10 pp pl ph ->
 0<Znth j dd 0 -> 0<=Znth j ph 0+Znth j dd 0-Znth j hh 0 ->
 WalkFactors ws ds ms n r j cs bs ->
 WalkFactors ws ds ms n r (j+1)
 (replace_Znth j (Znth j ws 0-(Znth j hh 0-Znth j ll 0)-
  (Znth j ph 0+Znth j dd 0-Znth j hh 0)) cs) (replace_Znth j (Znth j dd 0) bs).
Proof.
 intros ws ds ms n r j dd ll hh pp pl ph cs bs Hn Hr Hj Hcs Hbs Hw HM He Hp Hd Hex Hf.
 pose proof (He j Hj) as [Ed [Hl [Hh [Hb [[ul [Hul Eul]] Hhi]]]]].
 pose proof (Hp j Hj) as [Ep [Hpl [Hph Hpb]]].
 pose proof (Hb n ltac:(lia)) as Hdn. rewrite <-Ed in Hdn.
 pose proof (displacement_lipschitz__factor_transition_05_08 ds ms n ul n j
  ltac:(lia) ltac:(lia) HM) as Hlip. rewrite <-Ed,Eul in Hlip.
 eapply walk_factor_prefix_extend__factor_transition_25_28; try eassumption; try lia.
 intros t Ht. eapply walk_positive_extra_count__factor_positive_extra; eassumption || lia.
Qed.
Lemma walk_survival_next__factor_positive_extra : forall ws ds ms n r j,
 0<=j -> walk_survival_count ws ds ms n r (j+1) =
 walk_survival_count ws ds ms n r j * walk_axis_count ws ds ms n r j.
Proof.
 intros ws ds ms n r j Hj. unfold walk_survival_count.
 rewrite walk_range_app__factor_transition_21_24 by lia.
 change (fold_right Z.mul 1 (map (walk_axis_count ws ds ms n r)
  (Zrange 0 j ++ [j])) = fold_right Z.mul 1 (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) * walk_axis_count ws ds ms n r j).
 rewrite map_app, fold_right_app.
 assert (Hfold: forall (l:list Z) b, fold_right Z.mul b l = fold_right Z.mul 1 l*b).
 { induction l as [|x xs IH]; intro b; cbn [fold_right]; [ring|rewrite IH;ring]. }
 cbn [map fold_right]. rewrite Z.mul_1_r. apply Hfold.
Qed.
Lemma walk_survival_nonneg__factor_positive_extra : forall ws ds ms n r j,
 0<=walk_survival_count ws ds ms n r j.
Proof.
 intros. unfold walk_survival_count.
 induction (Zrange 0 j) as [|a xs IH]; cbn [map fold_right]; [lia|].
 assert (0<=walk_axis_count ws ds ms n r a) by (unfold walk_axis_count; apply Zlength_nonneg).
 nia.
Qed.
Lemma walk_prefix_axis__factor_positive_extra : forall ws ds ms n r pp pl ph j,
 0<=j<10 -> WalkExtrema ds ms n r 10 pp pl ph ->
 walk_axis_count ws ds ms n r j=Z.max 0 (Znth j ws 0-(Znth j ph 0-Znth j pl 0)).
Proof.
 intros ws ds ms n r pp pl ph j Hj He.
 destruct (He j Hj) as [Ep [Hl [Hh [Hb [El Eh]]]]].
 eapply walk_axis_interval__factor_transition_21_24; eassumption || lia.
Qed.
Lemma walk_first_cycle_zero__factor_positive_extra : forall ws ds ms n r pp pl ph j,
 0<=j<10 -> WalkExtrema ds ms n r 10 pp pl ph ->
 Znth j ws 0-(Znth j ph 0-Znth j pl 0)<=0 ->
 0=Z.rem (walk_survival_count ws ds ms n r (j+1)) 1000000007.
Proof.
 intros ws ds ms n r pp pl ph j Hj He Hdead.
 rewrite walk_survival_next__factor_positive_extra by lia.
 rewrite (walk_prefix_axis__factor_positive_extra ws ds ms n r pp pl ph j Hj He).
 rewrite Z.max_l by lia. rewrite Z.mul_0_r. reflexivity.
Qed.
Lemma walk_first_cycle_mul__factor_positive_extra : forall ws ds ms n r pp pl ph j first,
 0<=j<10 -> WalkExtrema ds ms n r 10 pp pl ph ->
 0<Znth j ws 0-(Znth j ph 0-Znth j pl 0) ->
 0<=first -> first=Z.rem (walk_survival_count ws ds ms n r j) 1000000007 ->
 Z.rem (first*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 =
 Z.rem (walk_survival_count ws ds ms n r (j+1)) 1000000007.
Proof.
 intros ws ds ms n r pp pl ph j first Hj He Hpos Hfirst Efirst.
 pose proof (walk_survival_nonneg__factor_positive_extra ws ds ms n r j) as Hcount.
 rewrite walk_survival_next__factor_positive_extra by lia.
 rewrite (walk_prefix_axis__factor_positive_extra ws ds ms n r pp pl ph j Hj He).
 rewrite Z.max_r by lia.
 rewrite !Z.rem_mod_nonneg by nia.
 rewrite Efirst, Z.rem_mod_nonneg by lia.
 rewrite Z.mul_mod, Z.mod_mod by lia.
 rewrite (Z.mul_mod (walk_survival_count ws ds ms n r j)) by lia. reflexivity.
Qed.
Lemma walk_negative_zero_horizon_keep__factor_negative_zero_extra :
  forall cs bs j initial valid last C B,
  Zlength cs = 10 -> Zlength bs = 10 -> 0 <= j < 10 ->
  WalkHorizon cs bs j initial valid last ->
  0 < C <= 1000000000 -> 0 < B -> last <= (C-1)/B ->
  WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs) (j+1)
    initial valid last.
Proof.
  intros cs bs j initial valid last C B Hcs Hbs Hj
    [Hlast [Hvalid [Hiff Htime]]] HC HB Hbound.
  assert (Hp : forall t,
    (forall a, 0 <= a < j+1 ->
      0 < Znth a (replace_Znth j C cs) 0 - Znth a (replace_Znth j B bs) 0*t) <->
    ((forall a, 0 <= a < j -> 0 < Znth a cs 0-Znth a bs 0*t) /\ 0 < C-B*t)).
  { intro t. split.
    - intro H. split.
      + intros a Ha. specialize (H a ltac:(lia)).
        rewrite !Znth_replace_Znth_Diff in H by lia. exact H.
      + specialize (H j ltac:(lia)).
        rewrite !Znth_replace_Znth_Same in H by lia. exact H.
    - intros [H Hnew] a Ha. destruct (Z.eq_dec a j) as [->|Hne].
      + rewrite !Znth_replace_Znth_Same by lia. exact Hnew.
      + rewrite !Znth_replace_Znth_Diff by lia. apply H. lia. }
  unfold WalkHorizon. split; [exact Hlast|]. split; [exact Hvalid|]. split.
  - split.
    + intro Hv. apply Hiff in Hv. destruct Hv as [Hi Haxes]. split; [exact Hi|].
      intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Haxes. lia.
    + intros [Hi Haxes]. apply Hiff. split; [exact Hi|].
      intros a Ha. specialize (Haxes a ltac:(lia)).
      rewrite Znth_replace_Znth_Diff in Haxes by lia. exact Haxes.
  - intros Hv t Ht. rewrite Hp. split.
    + intros [Hold Hcur]. apply (proj1 (Htime Hv t Ht)) in Hold.
      destruct Hold as [Hle|[Hbig Hz]]; [left; exact Hle|]. nia.
    + intros [Hle|[Hbig Hz]].
      * split.
        -- apply (proj2 (Htime Hv t Ht)). left. exact Hle.
        -- apply (proj2 (walk_quot_bound__factor_transition_21_24 C B t ltac:(lia) HB Ht)). lia.
      * specialize (Hz j ltac:(lia)). rewrite Znth_replace_Znth_Same in Hz by lia. lia.
Qed.
Lemma walk_survival_extend__factor_negative_zero_extra : forall ws ds ms n r j,
  0 <= j ->
  walk_survival_count ws ds ms n r (j+1) =
  walk_survival_count ws ds ms n r j * walk_axis_count ws ds ms n r j.
Proof.
  intros ws ds ms n r j Hj. unfold walk_survival_count.
  rewrite (walk_range_app__factor_transition_21_24 j 1 Hj ltac:(lia)), map_app, fold_right_app.
  change (fold_right Z.mul (walk_axis_count ws ds ms n r j*1)
    (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) =
    fold_right Z.mul 1 (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) *
    walk_axis_count ws ds ms n r j).
  rewrite Z.mul_1_r.
  generalize (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) as l.
  intro l. induction l as [|x xs IH]; cbn [fold_right]; [ring|rewrite IH; ring].
Qed.
Lemma walk_survival_extrema_extend__factor_negative_zero_extra :
  forall ws ds ms n r j pp pl ph,
  0 <= j < 10 -> WalkExtrema ds ms n r 10 pp pl ph ->
  walk_survival_count ws ds ms n r (j+1) =
  walk_survival_count ws ds ms n r j * Z.max 0 (Znth j ws 0-(Znth j ph 0-Znth j pl 0)).
Proof.
  intros ws ds ms n r j pp pl ph Hj He.
  rewrite walk_survival_extend__factor_negative_zero_extra by lia.
  f_equal. destruct (He j Hj) as [Ep [Hl [Hh [Hb [Hlo Hhi]]]]].
  eapply walk_axis_interval__factor_transition_21_24; eassumption || lia.
Qed.
Lemma walk_negative_factors__factor_negative_extra : forall ws ds ms n r j cs bs dd ll hh pp pl ph,
 Zlength cs=10 -> Zlength bs=10 -> 0<=j<10 -> 1<=n<=500000 -> 0<=r<n ->
 1<=Znth j ws 0<=1000000000 ->
 (forall s, 0<=s<n -> Znth s ms 0=-1 \/ Znth s ms 0=1) ->
 WalkExtrema ds ms n n 10 dd ll hh -> WalkExtrema ds ms n r 10 pp pl ph ->
 Znth j dd 0<0 -> 0<=Znth j ll 0-Znth j pl 0-Znth j dd 0 ->
 WalkFactors ws ds ms n r j cs bs ->
 WalkFactors ws ds ms n r (j+1)
 (replace_Znth j (Znth j ws 0-(Znth j hh 0-Znth j ll 0)-(Znth j ll 0-Znth j pl 0-Znth j dd 0)) cs)
 (replace_Znth j (-Znth j dd 0) bs).
Proof.
 intros ws ds ms n r j cs bs dd ll hh pp pl ph Hcs Hbs Hj Hn Hr Hw HM Hcy Hpr Hd He Hfac.
 pose proof (Hcy j Hj) as [Ed [Hl [Hh [Bcy Rest]]]].
 pose proof (Hpr j Hj) as [Ep [Hpl [Hph Restp]]].
 pose proof (Bcy n ltac:(lia)) as Bn. rewrite <- Ed in Bn.
 destruct Rest as [El [uh [Huh Euh]]].
 pose proof (displacement_lipschitz__factor_transition_05_08 ds ms n uh n j ltac:(lia) ltac:(lia) HM) as Hlip.
 rewrite <- Ed, Euh in Hlip.
 eapply walk_factor_prefix_extend__factor_transition_25_28; try eassumption; try lia.
 intros t Ht.
 apply (walk_periodic_axis_count__factor_transition_25_28 ws ds ms n r dd ll hh pp pl ph j t);
 assumption || lia.
Qed.
Lemma walk_negative_extra_horizon_keep__factor_negative_extra : forall cs bs j initial valid last C B,
 Zlength cs=10 -> Zlength bs=10 -> 0<=j<10 ->
 0<C<=1000000000 -> 0<B -> last<=(C-1)/B ->
 WalkHorizon cs bs j initial valid last ->
 WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs) (j+1) initial valid last.
Proof.
 intros cs bs j initial valid last C B Hcs Hbs Hj HC HB Hq [Hl [Hv [Hiff Htime]]].
 pose proof (Z.div_mod (C-1) B ltac:(lia)) as HD.
 pose proof (Z.mod_pos_bound (C-1) B HB) as HM.
 assert (Hqb : (C-1)/B<1000000000) by nia.
 split; [exact Hl|]. split; [exact Hv|]. split.
 - split.
   + intro H. apply Hiff in H. destruct H as [Hi Ha]. split; [exact Hi|].
     intros a Hra. destruct (Z.eq_dec a j) as [->|Hne].
     * rewrite Znth_replace_Znth_Same by lia. lia.
     * rewrite Znth_replace_Znth_Diff by lia. apply Ha. lia.
   + intros [Hi Ha]. apply Hiff. split; [exact Hi|]. intros a Hra.
     specialize (Ha a ltac:(lia)). rewrite Znth_replace_Znth_Diff in Ha by lia. exact Ha.
 - intros Hvalid t Ht. split.
   + intro Ha. assert (Hold : forall a, 0<=a<j -> 0<Znth a cs 0-Znth a bs 0*t).
     { intros a Hra. specialize (Ha a ltac:(lia)). rewrite !Znth_replace_Znth_Diff in Ha by lia. exact Ha. }
     apply (proj1 (Htime Hvalid t Ht)) in Hold.
     destruct Hold as [Hle|[Hbig Hz]]; [left;exact Hle|].
     specialize (Ha j ltac:(lia)). rewrite !Znth_replace_Znth_Same in Ha by lia.
     pose proof (proj1 (walk_quot_bound__factor_transition_21_24 C B t ltac:(lia) HB Ht) Ha). lia.
   + intros [Hle|[Hbig Hz]].
     * assert (Hold : forall a, 0<=a<j -> 0<Znth a cs 0-Znth a bs 0*t).
       { apply (proj2 (Htime Hvalid t Ht)). left. exact Hle. }
       intros a Hra. destruct (Z.eq_dec a j) as [->|Hne].
       -- rewrite !Znth_replace_Znth_Same by lia.
          apply (proj2 (walk_quot_bound__factor_transition_21_24 C B t ltac:(lia) HB Ht)). lia.
       -- rewrite !Znth_replace_Znth_Diff by lia. apply Hold. lia.
     * specialize (Hz j ltac:(lia)). rewrite Znth_replace_Znth_Same in Hz by lia. lia.
Qed.
Lemma walk_survival_step__factor_negative_extra : forall ws ds ms n r j,
 0<=j -> walk_survival_count ws ds ms n r (j+1)=
 walk_survival_count ws ds ms n r j*walk_axis_count ws ds ms n r j.
Proof.
 intros ws ds ms n r j Hj. unfold walk_survival_count.
 rewrite (walk_range_app__factor_transition_21_24 j 1 Hj ltac:(lia)).
 change (fold_right Z.mul 1 (map (walk_axis_count ws ds ms n r) (Zrange 0 j ++ [j])) =
 fold_right Z.mul 1 (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) *
 walk_axis_count ws ds ms n r j).
 rewrite map_app, fold_right_app. cbn [map fold_right].
 induction (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) as [|a l IH]; cbn [fold_right] in *; nia.
Qed.
Lemma walk_survival_nonneg__factor_negative_extra : forall ws ds ms n r j,
 0<=walk_survival_count ws ds ms n r j.
Proof.
 intros. unfold walk_survival_count.
 induction (Zrange 0 j) as [|a l IH]; cbn [map fold_right]; [lia|].
 assert (0<=walk_axis_count ws ds ms n r a) by (unfold walk_axis_count; apply Zlength_nonneg). nia.
Qed.
Lemma walk_prefix_axis_count__factor_negative_extra : forall ws ds ms n r pp pl ph j,
 0<=j<10 -> WalkExtrema ds ms n r 10 pp pl ph ->
 walk_axis_count ws ds ms n r j=Z.max 0 (Znth j ws 0-(Znth j ph 0-Znth j pl 0)).
Proof.
 intros ws ds ms n r pp pl ph j Hj HE.
 specialize (HE j Hj). destruct HE as [Ep [Hl [Hh [Hb [El Eh]]]]].
 apply walk_count_extrema__factor_transition_29_32; assumption || lia.
Qed.
Lemma walk_first_cycle_update__factor_negative_extra : forall ws ds ms n r pp pl ph j fc,
 0<=j<10 -> WalkExtrema ds ms n r 10 pp pl ph ->
 0<Znth j ws 0-(Znth j ph 0-Znth j pl 0) ->
 fc=Z.rem (walk_survival_count ws ds ms n r j) 1000000007 ->
 Z.rem (fc*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007=
 Z.rem (walk_survival_count ws ds ms n r (j+1)) 1000000007.
Proof.
 intros ws ds ms n r pp pl ph j fc Hj HE HL Hfc.
 pose proof (walk_survival_nonneg__factor_negative_extra ws ds ms n r j) as HS.
 rewrite (walk_survival_step__factor_negative_extra ws ds ms n r j ltac:(lia)).
 rewrite (walk_prefix_axis_count__factor_negative_extra ws ds ms n r pp pl ph j Hj HE).
 rewrite Z.max_r by lia. rewrite Hfc.
 rewrite (Z.rem_mod_nonneg (walk_survival_count ws ds ms n r j) 1000000007 HS ltac:(lia)).
 pose proof (Z.mod_pos_bound (walk_survival_count ws ds ms n r j) 1000000007 ltac:(lia)) as HR.
 rewrite !Z.rem_mod_nonneg by nia.
 apply Z.mul_mod_idemp_l. lia.
Qed.
Lemma walk_first_cycle_zero__factor_negative_extra : forall ws ds ms n r pp pl ph j,
 0<=j<10 -> WalkExtrema ds ms n r 10 pp pl ph ->
 Znth j ws 0-(Znth j ph 0-Znth j pl 0)<=0 ->
 0=Z.rem (walk_survival_count ws ds ms n r (j+1)) 1000000007.
Proof.
 intros ws ds ms n r pp pl ph j Hj HE HL.
 rewrite (walk_survival_step__factor_negative_extra ws ds ms n r j ltac:(lia)).
 rewrite (walk_prefix_axis_count__factor_negative_extra ws ds ms n r pp pl ph j Hj HE).
 rewrite Z.max_l by lia. rewrite Z.mul_0_r. reflexivity.
Qed.
Lemma walk_positive_zero_horizon_keep__factor_positive_zero_extra :
  forall cs bs j initial valid last C B,
  Zlength cs = 10 -> Zlength bs = 10 -> 0 <= j < 10 ->
  0 < C <= 1000000000 -> 0 < B -> last <= (C-1)/B ->
  WalkHorizon cs bs j initial valid last ->
  WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs)
    (j+1) initial valid last.
Proof.
  intros cs bs j initial valid last C B Hcs Hbs Hj HC HB Hle
    [Hl [Hv [Hi Ht]]].
  assert (Hq : (C-1)/B < 1000000000).
  { pose proof (Z.div_mod (C-1) B ltac:(lia)).
    pose proof (Z.mod_pos_bound (C-1) B HB). nia. }
  assert (Hp : forall t,
    (forall a, 0 <= a < j+1 ->
      0 < Znth a (replace_Znth j C cs) 0-Znth a (replace_Znth j B bs) 0*t) <->
    (forall a, 0 <= a < j -> 0 < Znth a cs 0-Znth a bs 0*t) /\ 0 < C-B*t).
  { intro t; split.
    - intro H; split.
      + intros a Ha. specialize (H a ltac:(lia)).
        rewrite !Znth_replace_Znth_Diff in H by lia. exact H.
      + specialize (H j ltac:(lia)). rewrite !Znth_replace_Znth_Same in H by lia. exact H.
    - intros [H Hnew] a Ha. destruct (Z.eq_dec a j) as [->|Hne].
      + rewrite !Znth_replace_Znth_Same by lia. exact Hnew.
      + rewrite !Znth_replace_Znth_Diff by lia. apply H; lia. }
  split; [exact Hl|]. split; [exact Hv|]. split.
  - split.
    + intro Hval. apply Hi in Hval. destruct Hval as [Hin Haxes]. split; [exact Hin|].
      intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Haxes; lia.
    + intros [Hin Haxes]. apply Hi. split; [exact Hin|].
      intros a Ha. specialize (Haxes a ltac:(lia)).
      rewrite Znth_replace_Znth_Diff in Haxes by lia. exact Haxes.
  - intros Hval t Hnonneg. rewrite Hp. split.
    + intros [Hold Hcur]. apply (proj1 (Ht Hval t Hnonneg)) in Hold.
      destruct Hold as [Hsmall|[Hhuge Hzero]]; [left; exact Hsmall|].
      apply (proj1 (walk_quot_bound__factor_transition_21_24 C B t ltac:(lia) HB Hnonneg)) in Hcur. lia.
    + intros [Hsmall|[Hhuge Hzero]].
      * split.
        -- apply (proj2 (Ht Hval t Hnonneg)). left; exact Hsmall.
        -- apply (proj2 (walk_quot_bound__factor_transition_21_24 C B t ltac:(lia) HB Hnonneg)). lia.
      * specialize (Hzero j ltac:(lia)). rewrite Znth_replace_Znth_Same in Hzero by lia. lia.
Qed.
Lemma walk_survival_step__factor_positive_zero_extra : forall ws ds ms n r j,
  0 <= j ->
  walk_survival_count ws ds ms n r (j+1) =
  walk_survival_count ws ds ms n r j * walk_axis_count ws ds ms n r j.
Proof.
  intros ws ds ms n r j Hj. unfold walk_survival_count.
  rewrite (walk_range_app__factor_transition_21_24 j 1 Hj ltac:(lia)).
  rewrite map_app, fold_right_app.
  change (fold_right Z.mul (walk_axis_count ws ds ms n r j * 1)
    (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) =
    fold_right Z.mul 1 (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) *
    walk_axis_count ws ds ms n r j).
  induction (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) as [|a l IH]; cbn [fold_right]; [ring|].
  rewrite IH; ring.
Qed.
Lemma walk_survival_nonnegative__factor_positive_zero_extra : forall ws ds ms n r j,
  0 <= walk_survival_count ws ds ms n r j.
Proof.
  intros. unfold walk_survival_count.
  induction (Zrange 0 j) as [|a l IH]; cbn [map fold_right]; [lia|].
  unfold walk_axis_count at 1. pose proof (Zlength_nonneg
    (filter (fun x => if Sum.prop_dec (forall u, 0 <= u <= r ->
      1 <= x + walk_displacement ds ms n u a <= Znth a ws 0)
      then true else false) (Zrange 1 (Znth a ws 0+1)))). nia.
Qed.
Lemma walk_axis_bounds__factor_positive_zero_extra : forall ws ds ms n k dd ll hh j,
  0 <= n <= 500000 -> 0 <= j < k -> k <= 10 ->
  (forall a, 0 <= a < k -> 1 <= Znth a ws 0 <= 1000000000) ->
  WalkExtrema ds ms n n 10 dd ll hh -> 0 <= Znth j dd 0 ->
  -1000000 <= Znth j ws 0-(Znth j hh 0-Znth j ll 0)-0 <= 1000000000 /\
  0 <= Znth j dd 0 <= 500000.
Proof.
  intros ws ds ms n k dd ll hh j Hn Hj Hk Hw He Hd.
  specialize (Hw j Hj). specialize (He j ltac:(lia)).
  destruct He as [Ep [Hl [Hh [Hb Hrest]]]].
  specialize (Hb n ltac:(lia)). rewrite <- Ep in Hb. lia.
Qed.
Lemma walk_prefix_axis_count__factor_positive_zero_extra : forall ws ds ms n r pp pl ph j,
  0 <= j < 10 -> WalkExtrema ds ms n r 10 pp pl ph ->
  walk_axis_count ws ds ms n r j = Z.max 0 (Znth j ws 0-(Znth j ph 0-Znth j pl 0)).
Proof.
  intros ws ds ms n r pp pl ph j Hj He.
  destruct (He j Hj) as [Ep [Hl [Hh [Hb [El Eh]]]]].
  eapply walk_count_extrema__factor_transition_29_32; eassumption || lia.
Qed.
Lemma walk_first_cycle_zero__factor_positive_zero_extra : forall ws ds ms n r pp pl ph j,
  0 <= j < 10 -> WalkExtrema ds ms n r 10 pp pl ph ->
  Znth j ws 0-(Znth j ph 0-Znth j pl 0) <= 0 ->
  0 = Z.rem (walk_survival_count ws ds ms n r (j+1)) 1000000007.
Proof.
  intros ws ds ms n r pp pl ph j Hj He Hlen.
  rewrite (walk_survival_step__factor_positive_zero_extra ws ds ms n r j ltac:(lia)).
  rewrite (walk_prefix_axis_count__factor_positive_zero_extra ws ds ms n r pp pl ph j Hj He).
  rewrite Z.max_l by lia. rewrite Z.mul_0_r. reflexivity.
Qed.
Lemma walk_first_cycle_mul__factor_positive_zero_extra : forall ws ds ms n r pp pl ph j f,
  0 <= j < 10 -> WalkExtrema ds ms n r 10 pp pl ph ->
  0 <= f -> f = Z.rem (walk_survival_count ws ds ms n r j) 1000000007 ->
  0 < Znth j ws 0-(Znth j ph 0-Znth j pl 0) ->
  Z.rem (f*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 =
  Z.rem (walk_survival_count ws ds ms n r (j+1)) 1000000007.
Proof.
  intros ws ds ms n r pp pl ph j f Hj He Hf Ef Hlen.
  pose proof (walk_survival_nonnegative__factor_positive_zero_extra ws ds ms n r j) as Hcount.
  pose proof (walk_survival_nonnegative__factor_positive_zero_extra ws ds ms n r (j+1)) as Hnext.
  rewrite Z.rem_mod_nonneg in Ef by lia.
  rewrite (Z.rem_mod_nonneg (f*(Znth j ws 0-(Znth j ph 0-Znth j pl 0)))) by nia.
  rewrite (Z.rem_mod_nonneg (walk_survival_count ws ds ms n r (j+1))) by lia.
  rewrite (walk_survival_step__factor_positive_zero_extra ws ds ms n r j ltac:(lia)).
  rewrite (walk_prefix_axis_count__factor_positive_zero_extra ws ds ms n r pp pl ph j Hj He).
  rewrite Z.max_r by lia. rewrite Ef. apply Z.mul_mod_idemp_l. lia.
Qed.
Lemma walk_zero_horizon_extend__factor_zero_drift : forall cs bs j initial valid last C B,
  Zlength cs=10 -> Zlength bs=10 -> 0<=j<10 -> 0<C -> B=0 ->
  WalkHorizon cs bs j initial valid last ->
  WalkHorizon (replace_Znth j C cs) (replace_Znth j B bs) (j+1) initial valid last.
Proof.
  intros cs bs j initial valid last C B Hcs Hbs Hj HC HB Hh.
  subst B. destruct Hh as [Hl [Hv [Hi Ht]]].
  unfold WalkHorizon. split; [exact Hl|]. split; [exact Hv|]. split.
  - split.
    + intros E. destruct (proj1 Hi E) as [EI HA]. split; [exact EI|].
      intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
      * rewrite Znth_replace_Znth_Same by lia. exact HC.
      * rewrite Znth_replace_Znth_Diff by lia. apply HA. lia.
    + intros [EI HA]. apply Hi. split; [exact EI|].
      intros a Ha. specialize (HA a ltac:(lia)).
      rewrite Znth_replace_Znth_Diff in HA by lia. exact HA.
  - intros E t Hnonneg. specialize (Ht E t Hnonneg). split.
    + intros HA. assert (HO : forall a, 0<=a<j -> 0<Znth a cs 0-Znth a bs 0*t).
      { intros a Ha. specialize (HA a ltac:(lia)). rewrite !Znth_replace_Znth_Diff in HA by lia. exact HA. }
      destruct (proj1 Ht HO) as [Hsmall|[Hlarge Hz]].
      * left. exact Hsmall.
      * right. split; [exact Hlarge|]. intros a Ha.
        destruct (Z.eq_dec a j) as [->|Hne].
        -- rewrite Znth_replace_Znth_Same by lia. reflexivity.
        -- rewrite Znth_replace_Znth_Diff by lia. apply Hz. lia.
    + intros Hnew. assert (HO : forall a, 0<=a<j -> 0<Znth a cs 0-Znth a bs 0*t).
      { apply Ht. destruct Hnew as [Hsmall|[Hlarge Hz]].
        - left. exact Hsmall.
        - right. split; [exact Hlarge|]. intros a Ha.
          specialize (Hz a ltac:(lia)). rewrite Znth_replace_Znth_Diff in Hz by lia. exact Hz. }
      intros a Ha. destruct (Z.eq_dec a j) as [->|Hne].
      * rewrite !Znth_replace_Znth_Same by lia. lia.
      * rewrite !Znth_replace_Znth_Diff by lia. apply HO. lia.
Qed.
Lemma walk_zero_factor_extend__factor_zero_drift : forall ws ds ms n r j cs bs dd ll hh pp pl ph,
  1<=n<=500000 -> 0<=r<n -> 0<=j<10 ->
  Zlength cs=10 -> Zlength bs=10 -> 1<=Znth j ws 0<=1000000000 ->
  WalkExtrema ds ms n n 10 dd ll hh -> WalkExtrema ds ms n r 10 pp pl ph ->
  WalkFactors ws ds ms n r j cs bs -> Znth j dd 0=0 ->
  WalkFactors ws ds ms n r (j+1)
    (replace_Znth j (Znth j ws 0-(Znth j hh 0-Znth j ll 0)-0) cs)
    (replace_Znth j (Znth j dd 0) bs).
Proof.
  intros ws ds ms n r j cs bs dd ll hh pp pl ph Hn Hr Hj Hcs Hbs Hw HC HP HF HD.
  pose proof (HC j Hj) as [ED [HL [HH [HB _]]]].
  pose proof (HP j Hj) as [_ [_ [_ [_ [_ [u [Hu Eu]]]]]]].
  pose proof (HB u ltac:(lia)) as HBu. rewrite Eu in HBu.
  eapply walk_factor_prefix_extend__factor_transition_25_28.
  - exact Hcs.
  - exact Hbs.
  - exact Hj.
  - exact HF.
  - lia.
  - lia.
  - intros t Ht.
    rewrite (walk_periodic_axis_count__factor_transition_29_32 ws ds ms n r 10 dd ll hh pp pl ph j)
      by (assumption || lia).
    f_equal. ring.
Qed.
Lemma walk_survival_step__factor_zero_drift : forall ws ds ms n r j,
  0<=j -> walk_survival_count ws ds ms n r (j+1) =
  walk_survival_count ws ds ms n r j * walk_axis_count ws ds ms n r j.
Proof.
  intros ws ds ms n r j Hj. unfold walk_survival_count.
  rewrite walk_range_app__factor_transition_21_24 by lia.
  change (fold_right Z.mul 1
    (map (walk_axis_count ws ds ms n r) (Zrange 0 j ++ [j])) =
    fold_right Z.mul 1 (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) *
    walk_axis_count ws ds ms n r j).
  rewrite map_app, fold_right_app. cbn [map fold_right].
  generalize (map (walk_axis_count ws ds ms n r) (Zrange 0 j)) as xs.
  intros xs. induction xs; cbn [fold_right]; [ring|rewrite IHxs; ring].
Qed.
Lemma walk_survival_nonneg__factor_zero_drift : forall ws ds ms n t j,
  0<=walk_survival_count ws ds ms n t j.
Proof.
  intros. unfold walk_survival_count.
  induction (Zrange 0 j) as [|a xs IH]; cbn [map fold_right]; [lia|].
  assert (0<=walk_axis_count ws ds ms n t a) by (unfold walk_axis_count; apply Zlength_nonneg).
  nia.
Qed.
Lemma walk_prefix_axis_count__factor_zero_drift : forall ws ds ms n r pp pl ph j,
  WalkExtrema ds ms n r 10 pp pl ph -> 0<=j<10 ->
  walk_axis_count ws ds ms n r j=Z.max 0 (Znth j ws 0-(Znth j ph 0-Znth j pl 0)).
Proof.
  intros ws ds ms n r pp pl ph j HE Hj.
  destruct (HE j Hj) as [_ [HL [HH [HB [EL EH]]]]].
  eapply walk_count_extrema__factor_transition_29_32; try eassumption; lia.
Qed.
Lemma walk_prefix_dead_residue__factor_zero_drift : forall ws ds ms n r pp pl ph j,
  WalkExtrema ds ms n r 10 pp pl ph -> 0<=j<10 ->
  Znth j ws 0-(Znth j ph 0-Znth j pl 0)<=0 ->
  0=Z.rem (walk_survival_count ws ds ms n r (j+1)) 1000000007.
Proof.
  intros ws ds ms n r pp pl ph j HE Hj Hlen.
  rewrite walk_survival_step__factor_zero_drift by lia.
  rewrite (walk_prefix_axis_count__factor_zero_drift ws ds ms n r pp pl ph j HE Hj).
  rewrite Z.max_l by lia. rewrite Z.mul_0_r. reflexivity.
Qed.
Lemma walk_prefix_live_residue__factor_zero_drift : forall ws ds ms n r pp pl ph j first,
  WalkExtrema ds ms n r 10 pp pl ph -> 0<=j<10 ->
  0<=first -> first=Z.rem (walk_survival_count ws ds ms n r j) 1000000007 ->
  0<Znth j ws 0-(Znth j ph 0-Znth j pl 0) ->
  Z.rem (first*(Znth j ws 0-(Znth j ph 0-Znth j pl 0))) 1000000007 =
  Z.rem (walk_survival_count ws ds ms n r (j+1)) 1000000007.
Proof.
  intros ws ds ms n r pp pl ph j first HE Hj Hfirst EF Hlen.
  pose proof (walk_survival_nonneg__factor_zero_drift ws ds ms n r j) as Hcount.
  rewrite walk_survival_step__factor_zero_drift by lia.
  rewrite (walk_prefix_axis_count__factor_zero_drift ws ds ms n r pp pl ph j HE Hj).
  rewrite Z.max_r by lia.
  rewrite Z.rem_mod_nonneg in EF by lia.
  rewrite !Z.rem_mod_nonneg by nia.
  rewrite EF. apply Z.mul_mod_idemp_l. lia.
Qed.
Lemma pow_residue__modular_power : forall b e m,
  0 <= e -> m <> 0 ->
  Z.modulo ((Z.modulo b m)^e) m = Z.modulo (b^e) m.
Proof.
  intros b e m He Hm.
  rewrite <- (Z2Nat.id e He).
  generalize (Z.to_nat e). intros n. induction n as [|n IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ.
    rewrite (Z.pow_succ_r (Z.modulo b m) (Z.of_nat n)) by lia.
    rewrite (Z.pow_succ_r b (Z.of_nat n)) by lia.
    rewrite (Z.mul_mod (Z.modulo b m) ((Z.modulo b m)^Z.of_nat n) m) by exact Hm.
    rewrite (Z.mod_mod b m Hm), IH.
    symmetry. apply Z.mul_mod. exact Hm.
Qed.
Lemma power_mod_halving__modular_power : forall b e,
  0 <= b -> 0 <= e ->
  power_mod b e = Z.modulo
    (b^(Z.modulo e 2) * power_mod (Z.modulo (b*b) 1000000007) (Z.div e 2))
    1000000007.
Proof.
  intros b e Hb He.
  pose proof (Z.div_pos e 2 He ltac:(lia)) as Hq.
  pose proof (Z.mod_pos_bound e 2 ltac:(lia)) as Hr.
  pose proof (Z.div_mod e 2 ltac:(lia)) as E.
  unfold power_mod.
  rewrite (pow_residue__modular_power (b*b) (Z.div e 2) 1000000007 Hq ltac:(lia)).
  rewrite (Z.mul_mod_idemp_r (b^Z.modulo e 2)
    ((b*b)^Z.div e 2) 1000000007) by lia.
  replace e with (Z.modulo e 2 + 2 * Z.div e 2) at 1 by lia.
  rewrite (Z.pow_add_r b (Z.modulo e 2) (2*Z.div e 2)) by lia.
  rewrite (Z.pow_mul_r b 2 (Z.div e 2)) by lia.
  rewrite Z.pow_2_r. reflexivity.
Qed.
Lemma power_mod_bounds__modular_power : forall b e,
  0 <= power_mod b e < 1000000007.
Proof. intros b e. unfold power_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma power_step_odd__modular_power : forall a b e,
  0 <= a -> 0 <= b -> 0 <= e -> Z.rem e 2 <> 0 ->
  Z.rem (Z.rem (a*b) 1000000007 *
    power_mod (Z.rem (b*b) 1000000007) (Z.quot e 2)) 1000000007 =
  Z.rem (a * power_mod b e) 1000000007.
Proof.
  intros a b e Ha Hb He Hodd.
  rewrite (Z.rem_mod_nonneg e 2 He ltac:(lia)) in Hodd.
  pose proof (Z.mod_pos_bound e 2 ltac:(lia)) as Hr.
  assert (Er : Z.modulo e 2 = 1) by lia.
  rewrite (Z.rem_mod_nonneg (b*b) 1000000007) by nia.
  rewrite (Z.rem_mod_nonneg (a*b) 1000000007) by nia.
  rewrite (Z.quot_div_nonneg e 2 He ltac:(lia)).
  pose proof (Z.mod_pos_bound (a*b) 1000000007 ltac:(lia)) as Hab.
  pose proof (power_mod_bounds__modular_power
    (Z.modulo (b*b) 1000000007) (Z.div e 2)) as Hnew.
  pose proof (power_mod_bounds__modular_power b e) as Hold.
  rewrite (Z.rem_mod_nonneg
    (Z.modulo (a*b) 1000000007 * power_mod (Z.modulo (b*b) 1000000007) (Z.div e 2))
    1000000007) by nia.
  rewrite (Z.rem_mod_nonneg (a*power_mod b e) 1000000007) by nia.
  rewrite (power_mod_halving__modular_power b e Hb He), Er, Z.pow_1_r.
  rewrite (Z.mul_mod_idemp_l (a*b)
    (power_mod (Z.modulo (b*b) 1000000007) (Z.div e 2)) 1000000007) by lia.
  rewrite (Z.mul_mod_idemp_r a
    (b * power_mod (Z.modulo (b*b) 1000000007) (Z.div e 2)) 1000000007) by lia.
  f_equal. ring.
Qed.
Lemma power_step_even__modular_power : forall a b e,
  0 <= a -> 0 <= b -> 0 <= e -> Z.rem e 2 = 0 ->
  Z.rem (a * power_mod (Z.rem (b*b) 1000000007) (Z.quot e 2)) 1000000007 =
  Z.rem (a * power_mod b e) 1000000007.
Proof.
  intros a b e Ha Hb He Heven.
  rewrite (Z.rem_mod_nonneg e 2 He ltac:(lia)) in Heven.
  rewrite (Z.rem_mod_nonneg (b*b) 1000000007) by nia.
  rewrite (Z.quot_div_nonneg e 2 He ltac:(lia)).
  pose proof (power_mod_bounds__modular_power
    (Z.modulo (b*b) 1000000007) (Z.div e 2)) as Hnew.
  pose proof (power_mod_bounds__modular_power b e) as Hold.
  rewrite (Z.rem_mod_nonneg
    (a * power_mod (Z.modulo (b*b) 1000000007) (Z.div e 2)) 1000000007) by nia.
  rewrite (Z.rem_mod_nonneg (a*power_mod b e) 1000000007) by nia.
  rewrite (power_mod_halving__modular_power b e Hb He), Heven, Z.pow_0_r, Z.mul_1_l.
  rewrite (Z.mul_mod_idemp_r a
    (power_mod (Z.modulo (b*b) 1000000007) (Z.div e 2)) 1000000007) by lia.
  reflexivity.
Qed.
Lemma rem_range__modular_product_safety : forall a,
  -1000000007 < Z.rem a 1000000007 < 1000000007.
Proof.
  intros a.
  pose proof (Z.rem_bound_abs a 1000000007 ltac:(lia)) as H.
  change (Z.abs (Z.rem a 1000000007) < 1000000007) in H.
  apply Z.abs_lt in H. exact H.
Qed.
Lemma interpolation_sum_step__interpolation_signed_steps : forall vs fi d x i,
  0 <= i ->
  interpolation_sum vs fi d x (i+1) =
  interpolation_sum vs fi d x i + interpolation_term vs fi d x i.
Proof.
  intros vs fi d x i Hi. unfold interpolation_sum.
  rewrite (walk_range_app__factor_transition_21_24 i 1 Hi ltac:(lia)).
  change (fold_right Z.add 0
    (map (interpolation_term vs fi d x) (Zrange 0 i ++ [i])) = fold_right Z.add 0 (map (interpolation_term vs fi d x) (Zrange 0 i)) + interpolation_term vs fi d x i).
  rewrite map_app, fold_right_app. cbn [map fold_right].
  generalize (map (interpolation_term vs fi d x) (Zrange 0 i)).
  intros l. induction l; cbn [fold_right]; [ring|rewrite IHl; ring].
Qed.
Lemma interpolation_product_nonneg__interpolation_signed_steps : forall x lo hi,
  hi <= x+1 -> 0 <= interpolation_product x lo hi.
Proof.
  intros x lo hi Hhi. unfold interpolation_product.
  assert (H : forall l : list Z,
    (forall j, In j l -> j <= x) ->
    0 <= fold_right Z.mul 1 (map (fun j => x-j) l)).
  { intros l. induction l as [|j l IH]; intro Hall; cbn [map fold_right].
    - lia.
    - assert (Hj : j <= x) by (apply Hall; left; reflexivity).
      assert (Hl : 0 <= fold_right Z.mul 1 (map (fun j => x-j) l)).
      { apply IH. intros a Ha. apply Hall. right. exact Ha. }
      nia. }
  apply H. intros j Hj. apply In_Zrange in Hj. lia.
Qed.
Lemma rem_mul_bounds__interpolation_signed_steps : forall a b,
  0 <= a < 1000000007 -> 0 <= b < 1000000007 ->
  0 <= a*b <= 9223372036854775807 /\
  0 <= Z.rem (a*b) 1000000007 < 1000000007.
Proof.
  intros a b Ha Hb. split; [nia|]. apply Z.rem_bound_pos; nia.
Qed.
Lemma rem_chain__interpolation_signed_steps : forall a b c f g,
  0<=a<1000000007 -> 0<=b<1000000007 -> 0<=c<1000000007 ->
  0<=f<1000000007 -> 0<=g<1000000007 ->
  0 <= Z.rem (Z.rem (Z.rem (Z.rem (a*b) 1000000007*c)
     1000000007*f) 1000000007*g) 1000000007 < 1000000007 /\
  Z.rem (Z.rem (Z.rem (Z.rem (a*b) 1000000007*c)
     1000000007*f) 1000000007*g) 1000000007 =
  Z.modulo (a*b*c*f*g) 1000000007.
Proof.
  intros a b c f g Ha Hb Hc Hf Hg.
  pose proof (rem_mul_bounds__interpolation_signed_steps a b Ha Hb) as [B1 R1].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ c R1 Hc) as [B2 R2].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ f R2 Hf) as [B3 R3].
  pose proof (rem_mul_bounds__interpolation_signed_steps _ g R3 Hg) as [B4 R4].
  split; [exact R4|].
  assert (E1 : Z.rem (a*b) 1000000007 = Z.modulo (a*b) 1000000007).
  { apply Z.rem_mod_nonneg; nia. }
  assert (E2 : Z.rem (Z.rem (a*b) 1000000007*c) 1000000007 =
    Z.modulo (a*b*c) 1000000007).
  { rewrite (Z.rem_mod_nonneg (Z.rem (a*b) 1000000007*c) 1000000007 ltac:(lia) ltac:(lia)).
    rewrite E1. apply Z.mul_mod_idemp_l. lia. }
  assert (E3 : Z.rem (Z.rem (Z.rem (a*b) 1000000007*c) 1000000007*f) 1000000007 =
    Z.modulo (a*b*c*f) 1000000007).
  { rewrite (Z.rem_mod_nonneg (Z.rem (Z.rem (a*b) 1000000007*c) 1000000007*f)
      1000000007 ltac:(lia) ltac:(lia)).
    rewrite E2. apply Z.mul_mod_idemp_l. lia. }
  rewrite (Z.rem_mod_nonneg
    (Z.rem (Z.rem (Z.rem (a*b) 1000000007*c) 1000000007*f) 1000000007*g)
    1000000007 ltac:(lia) ltac:(lia)).
  rewrite E3. apply Z.mul_mod_idemp_l. lia.
Qed.
Lemma modulo_mul_congr__interpolation_signed_steps : forall a b c d,
  Z.modulo a 1000000007 = Z.modulo b 1000000007 ->
  Z.modulo c 1000000007 = Z.modulo d 1000000007 ->
  Z.modulo (a*c) 1000000007 = Z.modulo (b*d) 1000000007.
Proof.
  intros a b c d E1 E2.
  rewrite (Z.mul_mod a c 1000000007), (Z.mul_mod b d 1000000007) by lia.
  rewrite E1, E2. reflexivity.
Qed.

(* signed term 的符号保持数学定义；C 的乘积仅表示无符号幅值。 *)
Lemma interpolation_term_residue__interpolation_signed_steps : forall vs fi d x i p q,
  0<=i<=d -> d<x ->
  0<=Znth i vs 0<1000000007 ->
  0<=p<1000000007 -> 0<=q<1000000007 ->
  0<=Znth i fi 0<1000000007 -> 0<=Znth (d-i) fi 0<1000000007 ->
  p=Z.rem (interpolation_product x 0 i) 1000000007 ->
  q=Z.rem (interpolation_product x (i+1) (d+1)) 1000000007 ->
  let t := Z.rem (Z.rem (Z.rem (Z.rem (Znth i vs 0*p) 1000000007*q)
     1000000007*Znth i fi 0) 1000000007*Znth (d-i) fi 0) 1000000007 in
  0<=t<1000000007 /\
  interpolation_term vs fi d x i =
  Z.modulo (t*(if Z.even (d-i) then 1 else -1)) 1000000007.
Proof.
  intros vs fi d x i p q Hi Hx Hv Hp Hq Hf Hg Ep Eq t.
  pose proof (rem_chain__interpolation_signed_steps _ _ _ _ _ Hv Hp Hq Hf Hg) as [Bt Et].
  split; [exact Bt|]. unfold interpolation_term.
  unfold t. rewrite Et.
  rewrite Z.mul_mod_idemp_l by lia.
  pose proof (interpolation_product_nonneg__interpolation_signed_steps x 0 i ltac:(lia)) as BP.
  pose proof (interpolation_product_nonneg__interpolation_signed_steps x (i+1) (d+1) ltac:(lia)) as BQ.
  rewrite (Z.rem_mod_nonneg _ 1000000007 BP ltac:(lia)) in Ep.
  rewrite (Z.rem_mod_nonneg _ 1000000007 BQ ltac:(lia)) in Eq.
  rewrite Ep, Eq.
  apply modulo_mul_congr__interpolation_signed_steps; [|reflexivity].
  apply modulo_mul_congr__interpolation_signed_steps; [|reflexivity].
  apply modulo_mul_congr__interpolation_signed_steps; [|reflexivity].
  apply modulo_mul_congr__interpolation_signed_steps.
  - apply modulo_mul_congr__interpolation_signed_steps; [reflexivity|].
    symmetry. apply Z.mod_mod. lia.
  - symmetry. apply Z.mod_mod. lia.
Qed.
Lemma interpolation_even_add__interpolation_signed_steps : forall s a t,
  0<=a<1000000007 -> 0<=t<1000000007 -> a=Z.modulo s 1000000007 ->
  Z.rem (a+t) 1000000007 =
    Z.modulo (s+Z.modulo (t*1) 1000000007) 1000000007 /\
  0<=Z.rem (a+t) 1000000007<1000000007.
Proof.
  intros s a t Ha Ht Ea. split.
  - rewrite (Z.rem_mod_nonneg (a+t) 1000000007 ltac:(lia) ltac:(lia)).
    rewrite Z.mul_1_r, Z.add_mod_idemp_r by lia.
    rewrite <- (Z.add_mod_idemp_l s t 1000000007) by lia.
    rewrite <- Ea. reflexivity.
  - apply Z.rem_bound_pos; lia.
Qed.
Lemma interpolation_odd_sub__interpolation_signed_steps : forall s a t,
  0<=a<1000000007 -> 0<=t<1000000007 -> a=Z.modulo s 1000000007 ->
  Z.rem (a-t+1000000007) 1000000007 =
    Z.modulo (s+Z.modulo (t*(-1)) 1000000007) 1000000007 /\
  0<=Z.rem (a-t+1000000007) 1000000007<1000000007.
Proof.
  intros s a t Ha Ht Ea. split.
  - rewrite (Z.rem_mod_nonneg (a-t+1000000007) 1000000007 ltac:(lia) ltac:(lia)).
    replace (a-t+1000000007) with ((a+(-t))+1*1000000007) by ring.
    rewrite Z.mod_add by lia.
    replace (t*(-1)) with (-t) by ring.
    rewrite Z.add_mod_idemp_r by lia.
    rewrite <- (Z.add_mod_idemp_l s (-t) 1000000007) by lia.
    rewrite <- Ea. reflexivity.
  - apply Z.rem_bound_pos; lia.
Qed.
Lemma walk_zero_extrema__total_array_initialization : forall ds ms n axes pp pl ph,
  (forall a, 0 <= a < axes ->
    (Znth a pp 0 = 0 /\ Znth a pl 0 = 0) /\ Znth a ph 0 = 0) ->
  WalkExtrema ds ms n 0 axes pp pl ph.
Proof.
  intros ds ms n axes pp pl ph Hzero.
  unfold WalkExtrema. intros a Ha.
  destruct (Hzero a Ha) as [[Hp Hl] Hh].
  rewrite Hp, Hl, Hh, walk_displacement_zero__periodic_finite_result.
  split; [reflexivity |].
  split; [lia |].
  split; [lia |].
  split.
  - intros u Hu. assert (Hu0 : u = 0) by lia.
    rewrite Hu0, walk_displacement_zero__periodic_finite_result. lia.
  - split.
    + exists 0. split; [lia | apply walk_displacement_zero__periodic_finite_result].
    + exists 0. split; [lia | apply walk_displacement_zero__periodic_finite_result].
Qed.
Lemma horizon_zero__total_array_initialization : forall (cs bs : list Z) initial,
  0 <= initial <= 1 ->
  WalkHorizon cs bs 0 initial initial 1000000000.
Proof.
  intros cs bs initial Hi. unfold WalkHorizon.
  split; [lia|]. split; [lia|]. split.
  - split.
    + intro H. split; [exact H|]. intros axis Ha. lia.
    + intros [H _]. exact H.
  - intros H t Ht. split.
    + intros _. destruct (Z_le_gt_dec t 1000000000) as [Hle|Hgt].
      * left. exact Hle.
      * right. split; [lia|]. intros axis Ha. lia.
    + intros _. intros axis Ha. lia.
Qed.
Lemma walk_displacement_snoc__extrema_updates : forall ds ms n u a,
  0 <= u < n ->
  walk_displacement ds ms n (u+1) a = walk_displacement ds ms n u a +
    (if Z.eqb (Znth u ds 0) (a+1) then Znth u ms 0 else 0).
Proof.
  intros ds ms n u a Hu. unfold walk_displacement.
  rewrite !fold_map_add__factor_transition_05_08.
  rewrite <- !sum_range_unfold.
  rewrite sum_Z_range_extend_right by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma walk_extrema_update__extrema_updates :
  forall ds ms n u axes p l h j l' h',
  0 <= u < n -> 0 <= j < axes -> j = Znth u ds 0-1 ->
  (Znth u ms 0 = -1 \/ Znth u ms 0 = 1) -> Zlength p = axes ->
  WalkExtrema ds ms n u axes p l h ->
  (forall a, 0 <= a < axes -> Znth a l' 0 =
    Z.min (Znth a l 0) (Znth a (replace_Znth j (Znth j p 0+Znth u ms 0) p) 0)) ->
  (forall a, 0 <= a < axes -> Znth a h' 0 =
    Z.max (Znth a h 0) (Znth a (replace_Znth j (Znth j p 0+Znth u ms 0) p) 0)) ->
  WalkExtrema ds ms n (u+1) axes
    (replace_Znth j (Znth j p 0+Znth u ms 0) p) l' h'.
Proof.
  intros ds ms n u axes p l h j l' h' Hu Hj Ej HM Lp HE HL HH a Ha.
  destruct (HE a Ha) as [Ep [Hlo [Hhi [Hb [El Eh]]]]].
  rewrite (HL a Ha), (HH a Ha).
  set (v := Znth a (replace_Znth j (Znth j p 0+Znth u ms 0) p) 0).
  assert (Ev : v = walk_displacement ds ms n (u+1) a).
  { unfold v. rewrite walk_displacement_snoc__extrema_updates by exact Hu.
    rewrite <- Ep. destruct (Z.eq_dec a j) as [->|Hne].
    - rewrite Znth_replace_Znth_Same by lia.
      assert (E : Z.eqb (Znth u ds 0) (j+1) = true) by (apply Z.eqb_eq; lia).
      rewrite E. reflexivity.
    - rewrite Znth_replace_Znth_Diff by lia.
      assert (E : Z.eqb (Znth u ds 0) (a+1) = false) by (apply Z.eqb_neq; lia).
      rewrite E. lia. }
  assert (Hv : -(u+1) <= v <= u+1).
  { pose proof (Hb u ltac:(lia)) as Hend. rewrite <- Ep in Hend.
    unfold v. destruct (Z.eq_dec a j) as [->|Hne].
    - rewrite Znth_replace_Znth_Same by lia. destruct HM; lia.
    - rewrite Znth_replace_Znth_Diff by lia. lia. }
  split; [exact Ev|].
  split.
  - destruct (Z_le_dec (Znth a l 0) v).
    + rewrite Z.min_l by lia. lia.
    + rewrite Z.min_r by lia. lia.
  - split.
    + destruct (Z_le_dec (Znth a h 0) v).
      * rewrite Z.max_r by lia. lia.
      * rewrite Z.max_l by lia. lia.
    + split.
      * intros s Hs. destruct (Z.eq_dec s (u+1)) as [->|Hne].
        -- rewrite <- Ev. split; [apply Z.le_min_r|apply Z.le_max_r].
        -- pose proof (Hb s ltac:(lia)) as Bs.
           pose proof (Z.le_min_l (Znth a l 0) v).
           pose proof (Z.le_max_l (Znth a h 0) v). lia.
      * split.
        -- destruct (Z_le_dec (Znth a l 0) v).
           ++ rewrite Z.min_l by lia. destruct El as [s [Hs Es]].
              exists s. split; [lia|exact Es].
           ++ rewrite Z.min_r by lia. exists (u+1). split; [lia|symmetry; exact Ev].
        -- destruct (Z_le_dec (Znth a h 0) v).
           ++ rewrite Z.max_r by lia. exists (u+1). split; [lia|symmetry; exact Ev].
           ++ rewrite Z.max_l by lia. destruct Eh as [s [Hs Es]].
              exists s. split; [lia|exact Es].
Qed.
Lemma walk_prefix_next__flag_prefix_progress : forall (P : Z -> Prop) j,
  0 <= j ->
  ((forall a, 0 <= a < j+1 -> P a) <->
   ((forall a, 0 <= a < j -> P a) /\ P j)).
Proof.
  intros P j Hj. split.
  - intros H. split.
    + intros a Ha. apply H. lia.
    + apply H. lia.
  - intros [H Hlast] a Ha. destruct (Z_lt_ge_dec a j) as [Hlt|Hge].
    + apply H. lia.
    + assert (a=j) by lia. subst a. exact Hlast.
Qed.
Lemma walk_flags_next__flag_prefix_progress : forall ws dd ll hh j s v snew vnew,
  0 <= j -> WalkFlags ws dd ll hh j s v ->
  (snew = 1 <-> s = 1 /\ Znth j dd 0 = 0) ->
  (vnew = 1 <-> v = 1 /\ Znth j hh 0 - Znth j ll 0 < Znth j ws 0) ->
  WalkFlags ws dd ll hh (j+1) snew vnew.
Proof.
  intros ws dd ll hh j s v snew vnew Hj Hflags HS HV.
  unfold WalkFlags in *. destruct Hflags as [HSold HVold].
  rewrite (walk_prefix_next__flag_prefix_progress (fun a => Znth a dd 0 = 0) j Hj).
  rewrite (walk_prefix_next__flag_prefix_progress
    (fun a => Znth a hh 0 - Znth a ll 0 < Znth a ws 0) j Hj).
  tauto.
Qed.
Lemma walk_first_exit_sum_nonnegative__final_results :
  forall ws ds ms n starts exits,
  Forall2 (walk_first_exit ws ds ms n) starts exits ->
  0 <= ListLib.sum exits.
Proof.
  intros ws ds ms n starts exits Hexit.
  induction Hexit as [|p t ps ts Hfirst Htail IH].
  - change (0 <= 0). lia.
  - unfold walk_first_exit in Hfirst.
    change (0 <= t + ListLib.sum ts).
    lia.
Qed.
Lemma walk_starts_complete__final_results : forall ws p,
  Zlength p = Zlength ws ->
  (forall a, 0 <= a < Zlength ws ->
    1 <= Znth a p 0 <= Znth a ws 0) ->
  In p (walk_starts ws).
Proof.
  induction ws as [|w ws IH]; intros p Hlen Hbounds;
    destruct p as [|x p].
  - change (In (@nil Z) [[]]); left; reflexivity.
  - rewrite Zlength_nil, Zlength_cons in Hlen.
    pose proof (Zlength_nonneg p); lia.
  - rewrite Zlength_nil, Zlength_cons in Hlen.
    pose proof (Zlength_nonneg ws); lia.
  - change (In (x::p) (flat_map (fun y => map (cons y) (walk_starts ws))
      (Zrange 1 (w+1)))).
    apply in_flat_map; exists x; split.
    + apply (proj1 (In_Zrange 1 (w+1) x)).
      pose proof (Hbounds 0 ltac:(rewrite Zlength_cons;
        pose proof (Zlength_nonneg ws); lia)) as Hx.
      rewrite !Znth0_cons in Hx; lia.
    + apply in_map; apply IH.
      * rewrite !Zlength_cons in Hlen; lia.
      * intros a Ha.
        pose proof (Hbounds (a+1) ltac:(rewrite Zlength_cons; lia)) as H.
        rewrite !Znth_cons in H by lia.
        replace (a+1-1) with a in H by lia; exact H.
Qed.
Lemma walk_range_map_nth__final_results : forall (f : Z -> Z) k a,
  0 <= a < k -> Znth a (map f (Zrange 0 k)) 0 = f a.
Proof.
  assert (Hnth : forall m lo (f : Z -> Z) i,
    (i < m)%nat ->
    nth i (map f (Zrange_aux lo m)) 0 = f (lo + Z.of_nat i)).
  { induction m as [|m IH]; intros lo f i Hi; [lia|].
    destruct i as [|i].
    - cbn [Zrange_aux map nth]; f_equal; lia.
    - cbn [Zrange_aux map nth]; rewrite IH by lia; f_equal; lia. }
  intros f k a Ha; unfold Znth, Zrange.
  rewrite Hnth by lia; rewrite Z2Nat.id by lia; f_equal; lia.
Qed.
Lemma walk_stationary_survivor__final_results :
  forall ws ds ms n k dd ll hh,
  0 < n -> Zlength ws = k -> 1 <= k <= 10 ->
  (forall a, 0 <= a < k -> 1 <= Znth a ws 0 <= 1000000000) ->
  WalkExtrema ds ms n n 10 dd ll hh ->
  WalkFlags ws dd ll hh k 1 1 ->
  exists p, In p (walk_starts ws) /\
    forall t, 0 <= t -> walk_survives ws ds ms p n t.
Proof.
  intros ws ds ms n k dd ll hh Hn Hlen Hk Hwidth Hext Hflags.
  destruct Hflags as [Hstationary Hsurvivors].
  pose proof (proj1 Hstationary eq_refl) as Hzero.
  pose proof (proj1 Hsurvivors eq_refl) as Hgap.
  exists (map (fun a => 1-Znth a ll 0) (Zrange 0 k)); split.
  - apply walk_starts_complete__final_results.
    + rewrite Zlength_correct, map_length, <-Zlength_correct.
      rewrite walk_range_length__factor_transition_25_28, Z.max_r by lia; lia.
    + intros a Ha; rewrite Hlen in Ha.
      rewrite walk_range_map_nth__final_results by lia.
      destruct (Hext a ltac:(lia)) as [HD [Hl [Hh [Hb [Hlow Hhigh]]]]].
      specialize (Hgap a Ha); lia.
  - intros t Ht a u Ha Hu; rewrite Hlen in Ha.
    rewrite walk_range_map_nth__final_results by lia.
    pose proof (Z.mod_pos_bound u n Hn) as Hr.
    assert (Hq : 0 <= u / n) by (apply Z.div_pos; lia).
    assert (Eu : u = (u/n)*n + u mod n).
    { pose proof (Z.div_mod u n ltac:(lia)); nia. }
    rewrite Eu, walk_displacement_periodic__periodic_finite_result by lia.
    destruct (Hext a ltac:(lia)) as [HD [Hl [Hh [Hb [Hlow Hhigh]]]]].
    rewrite <- HD, (Hzero a Ha), Z.mul_0_r, Z.add_0_l.
    specialize (Hb (u mod n) ltac:(lia)); specialize (Hgap a Ha); lia.
Qed.
