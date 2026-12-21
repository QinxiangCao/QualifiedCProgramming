From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange ZRect.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

Definition WirelessCoverage (px py weight : list Z) (d x y upto : Z) : Z :=
  Sum.sum (fun i : Z => 0 <= i < upto)
    (fun i => if ((x-d <=? Znth i px 0) && (Znth i px 0 <=? x+d) &&
                  (y-d <=? Znth i py 0) && (Znth i py 0 <=? y+d))%bool
              then Znth i weight 0 else 0).

Definition WirelessPre (px py weight : list Z) (n d : Z) : Prop :=
  1 <= n <= 20 /\ 1 <= d <= 20 /\
  Zlength px = n /\ Zlength py = n /\ Zlength weight = n /\
  Forall (fun z => 0 <= z <= 128) px /\
  Forall (fun z => 0 <= z <= 128) py /\
  Forall (fun z => 1 <= z <= 1000000) weight /\
  NoDup (combine px py).

Definition WirelessSpec (px py weight : list Z) (d count best : Z) : Prop :=
  max_value_of_subset Z.le
    (fun p : Z*Z => 0 <= fst p < 129 /\ 0 <= snd p < 129)
    (fun p => WirelessCoverage px py weight d (fst p) (snd p) (Zlength px)) best /\
  count = Sum.sum
    (fun p : Z*Z => 0 <= fst p < 129 /\ 0 <= snd p < 129)
    (fun p => if WirelessCoverage px py weight d (fst p) (snd p) (Zlength px) =? best
              then 1 else 0).

Definition WirelessPrefix (px py weight : list Z) (d row col best count : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (fun p : Z*Z => 0 <= fst p < 129 /\ 0 <= snd p < 129 /\
                    (fst p < row \/ (fst p = row /\ snd p < col)))
    (fun p => WirelessCoverage px py weight d (fst p) (snd p) (Zlength px)) 0 best /\
  count = Sum.sum
    (fun p : Z*Z => 0 <= fst p < 129 /\ 0 <= snd p < 129)
    (fun p => if (((fst p <? row) || ((fst p =? row) && (snd p <? col))) &&
                 (WirelessCoverage px py weight d (fst p) (snd p) (Zlength px) =? best))%bool
              then 1 else 0).

Require Import Stdlib.micromega.Lia.
Lemma wireless_max_char__prefix_step {A : Type} (P : A -> Prop) (f : A -> Z) b :
  max_value_of_subset_with_default Z.le P f 0 b <->
  0 <= b /\ (forall p, P p -> f p <= b) /\
  (b = 0 \/ exists p, P p /\ f p = b).
Proof.
  unfold max_value_of_subset_with_default, max_value_of_subset, max_object_of_subset.
  split.
  - intros [[[p [[HP HU] HE]] HB]|[HU HB]].
    + split; [exact HB|]. split.
      * intros q HQ. specialize (HU q HQ). lia.
      * right. exists p. auto.
    + subst b. split; [lia|]. auto.
  - intros [HB [HU [HZ|[p [HP HE]]]]].
    + right. subst b. auto.
    + left. split; [|exact HB]. exists p. split; [|exact HE].
      split; [exact HP|]. intros q HQ. specialize (HU q HQ). lia.
Qed.
Lemma wireless_prefix_insert__prefix_step x y (p : Z*Z) :
  0 <= x < 129 -> 0 <= y < 129 ->
  (0 <= fst p < 129 /\ 0 <= snd p < 129 /\
    (fst p < x \/ (fst p = x /\ snd p < y+1))) <->
  (0 <= fst p < 129 /\ 0 <= snd p < 129 /\
    (fst p < x \/ (fst p = x /\ snd p < y))) \/ p = (x,y).
Proof.
  destruct p as [a b]; cbn. intros Hx Hy. split.
  - intros [Ha [Hb H]]. destruct (Z.eq_dec a x), (Z.eq_dec b y); subst;
      try (right; reflexivity); left; repeat split; tauto || lia.
  - intros [[Ha [Hb H]]|H]; [repeat split; tauto || lia|].
    inversion H; subst. repeat split; tauto || lia.
Qed.
Lemma wireless_bool_insert__prefix_step a b x y :
  ((a <? x) || ((a =? x) && (b <? y+1)))%bool =
  (((a <? x) || ((a =? x) && (b <? y))) || ((a =? x) && (b =? y)))%bool.
Proof.
  destruct (Z.ltb_spec a x), (Z.eqb_spec a x),
    (Z.ltb_spec b (y+1)), (Z.ltb_spec b y), (Z.eqb_spec b y);
    cbn; try reflexivity; lia.
Qed.
Lemma wireless_fold_delta__prefix_step {A : Type} (xs : list A) (a : A) (f : A -> Z) :
  NoDup xs -> In a xs -> (forall b, In b xs -> b <> a -> f b = 0) ->
  fold_right (fun b s => f b + s) 0 xs = f a.
Proof.
  assert (Hfoldzero : forall ls : list A, (forall b, In b ls -> f b = 0) ->
    fold_right (fun b s => f b+s) 0 ls = 0).
  { intros ls. induction ls as [|q ls IHls]; intros Hz; simpl; [reflexivity|].
    rewrite (Hz q (or_introl eq_refl)), IHls; [lia|].
    intros b Hb. apply Hz. right. exact Hb. }
  induction xs as [|b xs IH]; intros Hnd Hin Hz; [contradiction|].
  inversion Hnd as [|? ? Hnot Hnd']; subst. simpl.
  destruct Hin as [E|Hin].
  - subst b. assert (Htail : fold_right (fun b s => f b+s) 0 xs = 0).
    { apply Hfoldzero. intros q Hq. apply Hz; [right; exact Hq|].
      intro E. subst q. contradiction. }
    rewrite Htail. lia.
  - assert (Hba : b <> a) by (intro; subst; contradiction).
    rewrite (Hz b) by (simpl; auto).
    rewrite IH; auto. intros c Hc Hca. apply Hz; simpl; auto.
Qed.
Lemma wireless_grid_delta__prefix_step x y c :
  0 <= x < 129 -> 0 <= y < 129 ->
  Sum.sum (fun p : Z*Z => 0 <= fst p < 129 /\ 0 <= snd p < 129)
    (fun p => if ((fst p =? x) && (snd p =? y))%bool then c else 0) = c.
Proof.
  intros Hx Hy. unfold Sum.sum.
  transitivity ((fun p : Z*Z => if ((fst p =? x) && (snd p =? y))%bool then c else 0) (x,y)).
  - apply (wireless_fold_delta__prefix_step _ (x,y)
      (fun p : Z*Z => if ((fst p =? x) && (snd p =? y))%bool then c else 0)).
    + apply enum_nodup.
    + apply (proj1 (enum_ok (x,y))). cbn. auto.
    + intros [a b] Hin Hneq. cbn.
      destruct (Z.eqb_spec a x), (Z.eqb_spec b y); cbn; auto.
      subst. exfalso. apply Hneq. reflexivity.
  - cbn. rewrite !Z.eqb_refl. reflexivity.
Qed.
Lemma wireless_prefix_count_extend__prefix_step (f : Z*Z -> Z) x y k :
  0 <= x < 129 -> 0 <= y < 129 ->
  Sum.sum (fun p : Z*Z => 0 <= fst p < 129 /\ 0 <= snd p < 129)
    (fun p => if (((fst p <? x) || ((fst p =? x) && (snd p <? y+1))) && (f p =? k))%bool then 1 else 0) =
  Sum.sum (fun p : Z*Z => 0 <= fst p < 129 /\ 0 <= snd p < 129)
    (fun p => if (((fst p <? x) || ((fst p =? x) && (snd p <? y))) && (f p =? k))%bool then 1 else 0) +
  (if f (x,y) =? k then 1 else 0).
Proof.
  intros Hx Hy.
  rewrite <- (wireless_grid_delta__prefix_step x y (if f (x,y) =? k then 1 else 0) Hx Hy).
  rewrite <- Sum.sum_add. apply Sum.sum_ext.
  intros [a b] Hp. cbn. rewrite wireless_bool_insert__prefix_step.
  destruct (Z.eqb_spec a x), (Z.eqb_spec b y); subst; cbn.
  - rewrite ?Z.ltb_irrefl, ?Z.eqb_refl. cbn. destruct (f (x,y) =? k); reflexivity.
  - rewrite ?Z.eqb_refl. cbn. destruct (x <? x); destruct (b <? y);
      destruct (f (x,b) =? k); cbn; lia.
  - destruct (a <? x), (a =? x), (y <? y), (f (a,y) =? k); cbn; lia.
  - destruct (a <? x), (a =? x), (b <? y), (f (a,b) =? k); cbn; lia.
Qed.
Lemma wireless_prefix_greater__prefix_step px py w d x y b c :
  0 <= x < 129 -> 0 <= y < 129 -> WirelessPrefix px py w d x y b c ->
  b < WirelessCoverage px py w d x y (Zlength px) ->
  WirelessPrefix px py w d x (y+1) (WirelessCoverage px py w d x y (Zlength px)) 1.
Proof.
  intros Hx Hy [HM HC] Hgt. apply wireless_max_char__prefix_step in HM.
  destruct HM as [HB [HU HE]]. split.
  - apply wireless_max_char__prefix_step. split; [lia|]. split.
    + intros p HP. apply (wireless_prefix_insert__prefix_step x y p Hx Hy) in HP.
      destruct HP as [HP | E]; [specialize (HU p HP); lia|subst p; cbn; lia].
    + right. exists (x,y). cbn. split; [repeat split; tauto || lia|reflexivity].
  - rewrite wireless_prefix_count_extend__prefix_step by assumption.
    rewrite Z.eqb_refl.
    assert (HZ : Sum.sum (fun p : Z*Z => 0 <= fst p <129 /\ 0<=snd p<129)
      (fun p => if (((fst p <? x)||((fst p =? x)&&(snd p <? y))) &&
       (WirelessCoverage px py w d (fst p) (snd p) (Zlength px) =?
        WirelessCoverage px py w d x y (Zlength px)))%bool then 1 else 0) = 0).
    { transitivity (Sum.sum (fun p : Z*Z => 0<=fst p<129 /\ 0<=snd p<129) (fun _ => 0)).
      - apply Sum.sum_ext. intros [a z] [Ha Hz].
        change ((if (((a <? x)||((a =? x)&&(z <? y))) &&
          (WirelessCoverage px py w d a z (Zlength px) =? WirelessCoverage px py w d x y (Zlength px)))%bool
          then 1 else 0) = 0).
        destruct (((a <? x)||((a =? x)&&(z <? y))) &&
          (WirelessCoverage px py w d a z (Zlength px) =? WirelessCoverage px py w d x y (Zlength px)))%bool eqn:E; [|reflexivity].
        apply Bool.andb_true_iff in E as [EP EV]. apply Z.eqb_eq in EV.
        apply Bool.orb_true_iff in EP. assert (HP : a<x \/ (a=x /\ z<y)).
        { destruct EP as [EP|EP]; [left; apply Z.ltb_lt; exact EP|].
          apply Bool.andb_true_iff in EP as [EA EZ]. right. split; [apply Z.eqb_eq|apply Z.ltb_lt]; assumption. }
        specialize (HU (a,z) (conj Ha (conj Hz HP))).
        change (WirelessCoverage px py w d a z (Zlength px) <= b) in HU. lia.
      - apply Sum.sum_zero. }
    rewrite HZ. reflexivity.
Qed.
Lemma wireless_prefix_equal__prefix_step px py w d x y b c :
  0<=x<129 -> 0<=y<129 -> WirelessPrefix px py w d x y b c ->
  WirelessCoverage px py w d x y (Zlength px) = b ->
  WirelessPrefix px py w d x (y+1) b (c+1).
Proof.
  intros Hx Hy [HM HC] HV. split.
  - apply wireless_max_char__prefix_step in HM. destruct HM as [HB [HU HE]].
    apply wireless_max_char__prefix_step. split; [exact HB|]. split.
    + intros p HP. apply (wireless_prefix_insert__prefix_step x y p Hx Hy) in HP.
      destruct HP as [HP | E]; [apply HU; exact HP|subst p].
      change (WirelessCoverage px py w d x y (Zlength px) <= b). lia.
    + right. exists (x,y). cbn. split; [repeat split; tauto || lia|exact HV].
  - rewrite wireless_prefix_count_extend__prefix_step by assumption.
    cbn [fst snd].
    rewrite HV, Z.eqb_refl. rewrite HC. reflexivity.
Qed.
Lemma wireless_prefix_less__prefix_step px py w d x y b c :
  0<=x<129 -> 0<=y<129 -> WirelessPrefix px py w d x y b c ->
  WirelessCoverage px py w d x y (Zlength px) < b ->
  WirelessPrefix px py w d x (y+1) b c.
Proof.
  intros Hx Hy [HM HC] HV. split.
  - apply wireless_max_char__prefix_step in HM. destruct HM as [HB [HU HE]].
    apply wireless_max_char__prefix_step. split; [exact HB|]. split.
    + intros p HP. apply (wireless_prefix_insert__prefix_step x y p Hx Hy) in HP.
      destruct HP as [HP | E]; [apply HU; exact HP|subst p].
      change (WirelessCoverage px py w d x y (Zlength px) <= b). lia.
    + destruct HE as [HE|[p [HP HE]]]; [left; exact HE|right].
      exists p. split; [apply (wireless_prefix_insert__prefix_step x y p Hx Hy); left; exact HP|exact HE].
  - rewrite wireless_prefix_count_extend__prefix_step by assumption.
    cbn [fst snd].
    assert (E : (WirelessCoverage px py w d x y (Zlength px) =? b) = false)
      by (apply Z.eqb_neq; lia).
    rewrite E. rewrite HC. lia.
Qed.
Lemma wireless_coverage_succ__coverage_step :
  forall px py weight d x y i, 0 <= i ->
  WirelessCoverage px py weight d x y (i+1) =
  WirelessCoverage px py weight d x y i +
    (if ((x-d <=? Znth i px 0) && (Znth i px 0 <=? x+d) &&
         (y-d <=? Znth i py 0) && (Znth i py 0 <=? y+d))%bool
     then Znth i weight 0 else 0).
Proof.
  intros px py weight d x y i Hi.
  unfold WirelessCoverage.
  rewrite sum_Z_range_extend_right by exact Hi.
  reflexivity.
Qed.
Lemma wireless_coverage_zero__score_setup : forall px py weight d x y,
  WirelessCoverage px py weight d x y 0 = 0.
Proof.
  intros. unfold WirelessCoverage. apply sum_Z_range_empty. lia.
Qed.
Lemma wireless_max_ext__scan_control : forall (A : Type) (P Q : A -> Prop)
  (f : A -> Z) d b,
  (forall a, P a <-> Q a) ->
  max_value_of_subset_with_default Z.le P f d b ->
  max_value_of_subset_with_default Z.le Q f d b.
Proof.
  intros A P Q f d b Heq H.
  unfold max_value_of_subset_with_default, max_value_of_subset,
    max_object_of_subset in *.
  firstorder.
Qed.
Lemma wireless_prefix_empty__scan_control : forall px py w d,
  WirelessPrefix px py w d 0 0 0 0.
Proof.
  intros. unfold WirelessPrefix. split.
  - unfold max_value_of_subset_with_default. right. split.
    + intros [a b] H. cbn in H. destruct H as [Ha [Hb Hpre]]. lia.
    + reflexivity.
  - symmetry. transitivity (Sum.sum
      (fun p : Z*Z => 0 <= fst p < 129 /\ 0 <= snd p < 129)
      (fun _ => 0)).
    + apply Sum.sum_ext. intros [a b] [Ha Hb]. cbn [fst snd] in *.
      rewrite (proj2 (Z.ltb_ge a 0) (proj1 Ha)).
      rewrite (proj2 (Z.ltb_ge b 0) (proj1 Hb)).
      rewrite Bool.andb_false_r. reflexivity.
    + apply Sum.sum_zero.
Qed.
Lemma wireless_row_mask__scan_control : forall x a b,
  0 <= b < 129 ->
  ((a <? x) || ((a =? x) && (b <? 129)))%bool =
  ((a <? x+1) || ((a =? x+1) && (b <? 0)))%bool.
Proof.
  intros x a b Hb.
  rewrite (proj2 (Z.ltb_lt b 129) (proj2 Hb)).
  rewrite (proj2 (Z.ltb_ge b 0) (proj1 Hb)).
  rewrite Bool.andb_true_r, Bool.andb_false_r, Bool.orb_false_r.
  destruct (a <? x) eqn:E1; destruct (a =? x) eqn:E2;
    destruct (a <? x+1) eqn:E3; try reflexivity;
    repeat match goal with
    | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
    | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
    | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
    | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
    end; lia.
Qed.
Lemma wireless_prefix_row__scan_control : forall px py w d x best count,
  0 <= x < 129 -> WirelessPrefix px py w d x 129 best count ->
  WirelessPrefix px py w d (x+1) 0 best count.
Proof.
  intros px py w d x best count Hx [Hmax Hcount].
  unfold WirelessPrefix. split.
  - eapply wireless_max_ext__scan_control; [|exact Hmax].
    intros [a b]. cbn [fst snd]. lia.
  - rewrite Hcount. apply Sum.sum_ext.
    intros [a b] [Ha Hb]. cbn [fst snd] in *.
    rewrite (wireless_row_mask__scan_control x a b Hb). reflexivity.
Qed.
Lemma wireless_coverage_nonnegative__final_result :
  forall px py weight n d x y,
    WirelessPre px py weight n d ->
    0 <= WirelessCoverage px py weight d x y n.
Proof.
  intros px py weight n d x y HP.
  destruct HP as [Hn [Hd [Hpx [Hpy [Hw [Hxp [Hyp [Hwp Hdup]]]]]]]].
  unfold WirelessCoverage.
  pose proof (sum_Z_range_le 0 n (fun _ => 0)
    (fun i => if ((x-d <=? Znth i px 0) && (Znth i px 0 <=? x+d) &&
                  (y-d <=? Znth i py 0) && (Znth i py 0 <=? y+d))%bool
              then Znth i weight 0 else 0)) as Hsum.
  rewrite sum_Z_range_zero in Hsum.
  apply Hsum. intros i Hi. change (0 <= i < n) in Hi. cbn beta.
  destruct ((x-d <=? Znth i px 0) && (Znth i px 0 <=? x+d) &&
            (y-d <=? Znth i py 0) && (Znth i py 0 <=? y+d))%bool.
  - pose proof (Forall_Znth_Zlength (fun z => 1 <= z <= 1000000)
      weight 0 i Hwp ltac:(rewrite Hw; lia)) as Hweight.
    cbn beta in Hweight. lia.
  - lia.
Qed.
Lemma wireless_prefix_complete__final_result :
  forall px py weight n d best count,
    WirelessPre px py weight n d ->
    WirelessPrefix px py weight d 129 0 best count ->
    WirelessSpec px py weight d count best.
Proof.
  intros px py weight n d best count HP [HM HC].
  unfold WirelessSpec. split.
  - unfold max_value_of_subset_with_default in HM.
    unfold max_value_of_subset, max_object_of_subset in *.
    destruct HM as [[[p [[Hp HU] HE]] Hnonneg] | [HU HE]].
    + exists p. split.
      * split.
        -- destruct Hp as [Hx [Hy Hprefix]]. split; assumption.
        -- intros q [Hx Hy]. apply HU. split; [exact Hx|].
           split; [exact Hy|]. left. lia.
      * exact HE.
    + subst best.
      exists (0,0). split.
      * split.
        -- change (0 <= 0 < 129 /\ 0 <= 0 < 129). lia.
        -- intros q [Hx Hy].
           assert (HQ : 0 <= fst q < 129 /\ 0 <= snd q < 129 /\
             (fst q < 129 \/ (fst q = 129 /\ snd q < 0))) by (repeat split; try lia; left; lia).
           specialize (HU q HQ).
           pose proof (wireless_coverage_nonnegative__final_result px py weight n d 0 0 HP) as H0.
           destruct HP as [_ [_ [Hlen _]]]. rewrite <- Hlen in H0.
           cbn [fst snd]. lia.
      * pose proof (HU (0,0) ltac:(change
          (0 <= 0 < 129 /\ 0 <= 0 < 129 /\ (0 < 129 \/ (0 = 129 /\ 0 < 0))); lia)) as H0.
        pose proof (wireless_coverage_nonnegative__final_result px py weight n d 0 0 HP) as Hpos.
        destruct HP as [_ [_ [Hlen _]]]. rewrite <- Hlen in Hpos.
        cbn [fst snd] in H0 |- *. lia.
  - rewrite HC. apply Sum.sum_ext.
    intros [x y] [Hx Hy]. cbn [fst snd] in *.
    assert (Hxbool : (x <? 129) = true) by (apply Z.ltb_lt; lia).
    rewrite Hxbool. reflexivity.
Qed.
