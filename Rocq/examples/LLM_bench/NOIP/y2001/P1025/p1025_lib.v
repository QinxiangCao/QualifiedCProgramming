From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange FiniteExtra.
Import ListNotations.
Local Open Scope Z_scope.

#[export] Instance finite_partition_candidates (n k : Z) :
  Finite (fun parts : list Z =>
       (Zlength parts = k /\
         Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n).
Proof.
  apply @Finite_subset with
    (P := fun parts : list Z =>
            Zlength parts = k /\
            Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts)
    (Q := fun parts : list Z =>
            increasing parts /\ ListLib.sum parts = n).
  apply Finite_bounded_lists.
  apply finite_Z_range' with (P := fun x : Z => 1 <= x).
Defined.

(* Pre records the public problem input domain.  The C contract below uses the
   expanded recursion-closed superset, since this same C function calls itself
   on subproblems outside the public domain. *)
Definition Pre (n k : Z) : Prop :=
  6 < n /\ n <= 200 /\ 2 <= k /\ k <= 6.

(* PartitionCount n k out counts nondecreasing length-k lists drawn from the valid part
   domain [1,n] whose sum is n.  Each such list is the unique sorted
   representative of one unordered partition. *)
Definition PartitionCount (n k out : Z) : Prop :=
  out = @SumLib.Sum.sum (list Z)
    (fun parts : list Z =>
       (Zlength parts = k /\
         Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n)
    _ (fun _ : list Z => 1).


From Stdlib Require Import Psatz.
Lemma finite_sum_empty__recurrence_bound {A : Type} (P : A -> Prop) `{Finite A P} :
  (forall x, ~ P x) -> @SumLib.Sum.sum A P _ (fun _ => 1) = 0.
Proof.
  intros Hempty. unfold SumLib.Sum.sum.
  remember (@enum A P _) as xs eqn:Hxs.
  assert (Hall : forall x, In x xs -> False).
  { intro x. intro Hx. apply (Hempty x). apply (proj2 (@enum_ok A P _ x)). rewrite <- Hxs. exact Hx. }
  induction xs as [|x xs IH]; simpl.
  - reflexivity.
  - exfalso. apply Hall with x. left. reflexivity.
Qed.
Lemma finite_sum_singleton__recurrence_bound {A : Type} (P : A -> Prop) `{Finite A P} (x : A) :
  P x -> (forall y, P y <-> y = x) -> @SumLib.Sum.sum A P _ (fun _ => 1) = 1.
Proof.
  intros Hx Huniq. unfold SumLib.Sum.sum.
  remember (@enum A P _) as xs eqn:Hxs.
  assert (Hall : forall y, In y xs -> y = x).
  { intro y. intro Hy. apply (proj1 (Huniq y)). apply (proj2 (@enum_ok A P _ y)). rewrite <- Hxs. exact Hy. }
  assert (Hin : In x xs).
  { pose proof ((proj1 (@enum_ok A P _ x)) Hx) as Hin0. rewrite <- Hxs in Hin0. exact Hin0. }
  assert (Hnd : NoDup xs).
  { pose proof (@enum_nodup A P _) as Hnd0. rewrite <- Hxs in Hnd0. exact Hnd0. }
  induction xs as [|y ys IH]; simpl in *.
  - contradiction.
  - destruct Hin as [Hyx | Hinys].
    + subst y. inversion Hnd as [|? ? Hnot Hndys]; subst.
      assert (Hnil : ys = []).
      { destruct ys as [|z zs]; [reflexivity |].
        assert (Hz : z = x) by (apply Hall; right; left; reflexivity). subst z.
        exfalso. apply Hnot. left. reflexivity. }
      subst ys. reflexivity.
    + inversion Hnd as [|? ? Hnot Hndys]; subst.
      assert (Hy : y = x) by (apply Hall; left; reflexivity). subst y.
      exfalso. apply Hnot. exact Hinys.
Qed.
Lemma positive_length_le_sum__recurrence_bound :
  forall l : list Z, Forall (fun x => 1 <= x) l -> Zlength l <= ListLib.sum l.
Proof.
  induction l as [|x l IH]; intro HF.
  - rewrite Zlength_nil. unfold ListLib.sum. reflexivity.
  - inversion HF as [|? ? Hx HFtail]; subst.
    specialize (IH HFtail). rewrite Zlength_cons. unfold ListLib.sum in *. simpl. lia.
Qed.
Lemma NoDup_remove_middle__recurrence_bound {A : Type} :
  forall (l1 l2 : list A) x, NoDup (l1 ++ x :: l2) -> NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 x Hnd; simpl in *.
  - inversion Hnd as [|? ? Hnot Htail]; subst. exact Htail.
  - inversion Hnd as [|? ? Hnot Htail]; subst.
    specialize (IH l2 x Htail). constructor.
    + intro Hin. apply Hnot. apply in_app_or in Hin as [Hin | Hin].
      * apply in_or_app. left. exact Hin.
      * apply in_or_app. right. right. exact Hin.
    + exact IH.
Qed.
Lemma fold_right_add_remove__recurrence_bound {A : Type} (f : A -> Z) :
  forall (l : list A) x l1 l2, l = l1 ++ x :: l2 -> NoDup l ->
    fold_right (fun y acc => f y + acc) 0 l =
    f x + fold_right (fun y acc => f y + acc) 0 (l1 ++ l2).
Proof.
  intros l x l1 l2 Heq Hnd. subst l.
  induction l1 as [|a l1 IH]; simpl in *.
  - reflexivity.
  - inversion Hnd as [|? ? Hnot Htail]; subst. specialize (IH Htail). rewrite IH. lia.
Qed.
Lemma fold_right_same_members__recurrence_bound {A : Type} (f : A -> Z) :
  forall l1 l2, NoDup l1 -> NoDup l2 -> (forall x, In x l1 <-> In x l2) ->
    fold_right (fun y acc => f y + acc) 0 l1 = fold_right (fun y acc => f y + acc) 0 l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2 Hnd1 Hnd2 Hmem; simpl.
  - destruct l2 as [|b l2]; [reflexivity |]. exfalso. apply (proj2 (Hmem b)). left. reflexivity.
  - inversion Hnd1 as [|? ? Hnot Hnd1tail]; subst.
    assert (Hbin : In a l2) by (apply (proj1 (Hmem a)); left; reflexivity).
    destruct (in_split a l2 Hbin) as [l2l [l2r Heq]]; subst l2.
    assert (Hndrem : NoDup (l2l ++ l2r)).
    { apply NoDup_remove_middle__recurrence_bound with (x := a). exact Hnd2. }
    assert (Hnot2 : ~ In a (l2l ++ l2r)).
    { apply NoDup_remove_2 in Hnd2. exact Hnd2. }
    assert (Hmem' : forall x, In x l1 <-> In x (l2l ++ l2r)).
    { intro x. split.
      - intro Hx. assert (Hx2 : In x (l2l ++ a :: l2r)) by (apply (proj1 (Hmem x)); right; exact Hx).
        apply in_app_or in Hx2 as [Hxl | Hxr].
        + apply in_or_app. left. exact Hxl.
        + destruct Hxr as [Heqx | Hxr]; [subst x; exfalso; exact (Hnot Hx) | apply in_or_app; right; exact Hxr].
      - intro Hx. assert (Hx2 : In x (l2l ++ a :: l2r)).
        { apply in_app_or in Hx as [Hxl | Hxr].
          - apply in_or_app. left. exact Hxl.
          - apply in_or_app. right. right. exact Hxr. }
        assert (Hx1 : In x (a :: l1)) by (apply (proj2 (Hmem x)); exact Hx2).
        destruct Hx1 as [Heqx | Hxtail]; [subst x; exfalso; exact (Hnot2 Hx) | exact Hxtail]. }
    specialize (IH (l2l ++ l2r) Hnd1tail Hndrem Hmem').
    rewrite (fold_right_add_remove__recurrence_bound f (l2l ++ a :: l2r) a l2l l2r eq_refl Hnd2).
    simpl. rewrite IH. lia.
Qed.
Lemma Sum_enum_ext__recurrence_bound {A : Type} (P : A -> Prop) {F1 : Finite P} {F2 : Finite P} (f : A -> Z) :
  @SumLib.Sum.sum A P F1 f = @SumLib.Sum.sum A P F2 f.
Proof.
  unfold SumLib.Sum.sum. apply fold_right_same_members__recurrence_bound.
  - exact (@enum_nodup A P F1).
  - exact (@enum_nodup A P F2).
  - intro x. split.
    + intro Hx. apply (proj1 (@enum_ok A P F2 x)). apply (proj2 (@enum_ok A P F1 x)); exact Hx.
    + intro Hx. apply (proj1 (@enum_ok A P F1 x)). apply (proj2 (@enum_ok A P F2 x)); exact Hx.
Qed.
Lemma finite_sum_pred_ext__recurrence_bound {A : Type} (P Q : A -> Prop) `{Finite A P} `{Finite A Q} (f : A -> Z) :
  (forall x, P x <-> Q x) -> @SumLib.Sum.sum A P _ f = @SumLib.Sum.sum A Q _ f.
Proof.
  intro Heq. unfold SumLib.Sum.sum. apply fold_right_same_members__recurrence_bound.
  - exact (@enum_nodup A P _).
  - exact (@enum_nodup A Q _).
  - intro x. split.
    + intro Hx. apply (proj1 (@enum_ok A Q _ x)). apply (proj1 (Heq x)). apply (proj2 (@enum_ok A P _ x)); exact Hx.
    + intro Hx. apply (proj1 (@enum_ok A P _ x)). apply (proj2 (Heq x)). apply (proj2 (@enum_ok A Q _ x)); exact Hx.
Qed.
Lemma finite_sum_subset_indicator__recurrence_bound {A : Type} (P : A -> Prop) `{Finite A P} (Q : A -> Prop) :
  @SumLib.Sum.sum A P _ (fun x => if prop_dec (Q x) then 1 else 0) =
  @SumLib.Sum.sum A (fun x => P x /\ Q x) (Finite_subset P Q) (fun _ => 1).
Proof.
  set (Fsub := (Finite_subset P Q : Finite (fun x => P x /\ Q x))).
  change (@SumLib.Sum.sum A P _ (fun x => if prop_dec (Q x) then 1 else 0) =
          @SumLib.Sum.sum A (fun x => P x /\ Q x) Fsub (fun _ => 1)).
  unfold SumLib.Sum.sum. unfold Fsub. cbn.
  remember (@enum A P _) as xs eqn:Hxs. clear Hxs.
  induction xs as [|x xs IH]; simpl.
  - reflexivity.
  - destruct (prop_dec (Q x)) as [HQ | HQ]; simpl.
    + rewrite IH. lia.
    + exact IH.
Qed.
Lemma finite_sum_bijection__recurrence_bound {A B : Type} (P : A -> Prop) `{Finite A P} (Q : B -> Prop) `{Finite B Q}
    (to_fun : A -> B) (inv_fun : B -> A) :
  (forall x, P x -> Q (to_fun x)) -> (forall y, Q y -> P (inv_fun y)) ->
  (forall x, P x -> inv_fun (to_fun x) = x) -> (forall y, Q y -> to_fun (inv_fun y) = y) ->
  @SumLib.Sum.sum A P _ (fun _ => 1) = @SumLib.Sum.sum B Q _ (fun _ => 1).
Proof.
  intros HtoPS HinvPS Hleft Hright.
  assert (Hok : forall y, Q y <-> In y (map to_fun (@enum A P _))).
  { intro y. split.
    - intro Hy. apply in_map_iff. exists (inv_fun y). split.
      + apply Hright. exact Hy.
      + apply (proj1 (@enum_ok A P _ (inv_fun y))). apply HinvPS. exact Hy.
    - intro Hy. apply in_map_iff in Hy as [x [Hxy Hx]]. rewrite <- Hxy.
      apply HtoPS. apply (proj2 (@enum_ok A P _ x)). exact Hx. }
  assert (Hnd : NoDup (map to_fun (@enum A P _))).
  { apply Injective_map_NoDup_in.
    - intros x y Hx Hy Hxy.
      pose proof ((proj2 (@enum_ok A P _ x)) Hx) as HPx.
      pose proof ((proj2 (@enum_ok A P _ y)) Hy) as HPy.
      pose proof (Hleft x HPx) as Hix. pose proof (Hleft y HPy) as Hiy.
      rewrite <- Hix. rewrite <- Hiy. rewrite Hxy. reflexivity.
    - exact (@enum_nodup A P _). }
  assert (Hfold : forall xs : list A,
      fold_right (fun _ acc => 1 + acc) 0 xs = fold_right (fun _ acc => 1 + acc) 0 (map to_fun xs)).
  { intro xs. induction xs as [|x xs IH].
    - reflexivity.
    - change (1 + fold_right (fun (_ : A) (acc : Z) => 1 + acc) 0 xs =
              1 + fold_right (fun (_ : B) (acc : Z) => 1 + acc) 0 (map to_fun xs)).
      rewrite IH. reflexivity. }
  set (Fimg := ({| enum := map to_fun (@enum A P _); enum_ok := Hok; enum_nodup := Hnd |} : Finite Q)).
  transitivity (@SumLib.Sum.sum B Q Fimg (fun _ => 1)).
  - unfold SumLib.Sum.sum. unfold Fimg. cbn. apply Hfold.
  - symmetry. apply Sum_enum_ext__recurrence_bound.
Qed.
Lemma member_le_sum_rest__recurrence_bound :
  forall (l : list Z) (x : Z), Forall (fun y => 1 <= y) l -> In x l ->
    x + (Zlength l - 1) <= ListLib.sum l.
Proof.
  induction l as [|a l IH]; intros x HF Hin.
  - contradiction.
  - inversion HF as [|? ? Ha HFtail]; subst.
    pose proof (positive_length_le_sum__recurrence_bound l HFtail) as Hlen.
    unfold ListLib.sum in *. rewrite Zlength_cons. destruct Hin as [Hxa | Hin].
    + subst x. simpl. lia.
    + specialize (IH x HFtail Hin). simpl. lia.
Qed.
Lemma sum_map_add_one__recurrence_bound :
  forall l : list Z, ListLib.sum (map (fun x => x + 1) l) = ListLib.sum l + Zlength l.
Proof.
  induction l as [|a l IH].
  - rewrite Zlength_nil. unfold ListLib.sum. cbn [fold_right map]. lia.
  - rewrite Zlength_cons. unfold ListLib.sum in *. cbn [fold_right map]. rewrite IH. lia.
Qed.
Lemma sum_map_sub_one__recurrence_bound :
  forall l : list Z, ListLib.sum (map (fun x => x - 1) l) = ListLib.sum l - Zlength l.
Proof.
  induction l as [|a l IH].
  - rewrite Zlength_nil. unfold ListLib.sum. cbn [fold_right map]. lia.
  - rewrite Zlength_cons. unfold ListLib.sum in *. cbn [fold_right map]. rewrite IH. lia.
Qed.
Lemma map_add_sub_one_id__recurrence_bound :
  forall l : list Z, map (fun x => x - 1) (map (fun x => x + 1) l) = l.
Proof.
  induction l as [|x l IH]; simpl.
  - reflexivity.
  - rewrite IH. f_equal. lia.
Qed.
Lemma map_sub_add_one_id__recurrence_bound :
  forall l : list Z, map (fun x => x + 1) (map (fun x => x - 1) l) = l.
Proof.
  induction l as [|x l IH]; simpl.
  - reflexivity.
  - rewrite IH. f_equal. lia.
Qed.
Lemma increasing_aux_map__recurrence_bound (f : Z -> Z) :
  (forall x y, x <= y -> f x <= f y) -> forall l x, increasing_aux l x -> increasing_aux (map f l) (f x).
Proof.
  intros Hmono l. induction l as [|a l IH]; intros x Hinc; simpl.
  - exact I.
  - simpl in Hinc. destruct Hinc as [Hxa Htail]. simpl. split.
    + apply Hmono. exact Hxa.
    + apply IH. exact Htail.
Qed.
Lemma increasing_map__recurrence_bound (f : Z -> Z) :
  (forall x y, x <= y -> f x <= f y) -> forall l, increasing l -> increasing (map f l).
Proof.
  intros Hmono l Hinc. destruct l as [|a l]; simpl; auto.
  simpl in Hinc. apply increasing_aux_map__recurrence_bound with (x := a); auto.
Qed.
Lemma increasing_cons_intro__recurrence_bound :
  forall x l, lowerbound x l -> increasing l -> increasing (x :: l).
Proof.
  intros x l Hlower Hinc. destruct l as [|a l]; simpl; auto.
  simpl in Hlower. destruct Hlower as [Hxa Htail]. simpl in Hinc. simpl. split; assumption.
Qed.
Lemma lowerbound_from_Forall__recurrence_bound :
  forall (x : Z) (l : list Z), Forall (fun y => x <= y) l -> lowerbound x l.
Proof.
  induction l as [|a l IH]; intro HF.
  - simpl. exact I.
  - pose proof (Forall_inv HF) as Ha. pose proof (Forall_inv_tail HF) as HFtail.
    simpl. split; [exact Ha | apply IH; exact HFtail].
Qed.
Lemma increasing_head_all__recurrence_bound :
  forall x y l, increasing (x :: l) -> In y l -> x <= y.
Proof.
  intros x y l Hinc Hin. simpl in Hinc. eapply increasing_aux_head_le_all_In; eauto.
Qed.
Lemma increasing_tail__recurrence_bound :
  forall x l, increasing (x :: l) -> increasing l.
Proof.
  intros x l Hinc. simpl in Hinc. apply increasing_aux_tail_increasing in Hinc. exact Hinc.
Qed.
Lemma Spec_functional__recurrence_bound :
  forall n k x y, PartitionCount n k x -> PartitionCount n k y -> x = y.
Proof.
  intros n k x y Hx Hy. unfold PartitionCount in Hx, Hy. rewrite Hx, Hy. reflexivity.
Qed.
Lemma Spec_nonneg__recurrence_bound :
  forall n k out, PartitionCount n k out -> 0 <= out.
Proof.
  intros n k out Hout. unfold PartitionCount in Hout. rewrite Hout. apply SumLib.Sum.sum_nonneg. intro x. intro Hx. lia.
Qed.
Lemma Spec_zero_zero__recurrence_bound : PartitionCount 0 0 1.
Proof.
  unfold PartitionCount. pose proof (finite_sum_singleton__recurrence_bound
    (fun parts : list Z =>
       (Zlength parts = 0 /\ Forall (fun x : Z => 0 <= x < 0 + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = 0) (@nil Z)) as Hs.
  assert (HP : (Zlength ([] : list Z) = 0 /\ Forall (fun x : Z => 0 <= x < 0 + 1 /\ 1 <= x) []) /\
      increasing [] /\ ListLib.sum [] = 0).
  { rewrite Zlength_nil. unfold ListLib.sum. cbn. split; [split; [reflexivity | constructor] | split; [exact I | lia]]. }
  assert (Hu : forall parts : list Z,
      (Zlength parts = 0 /\ Forall (fun x : Z => 0 <= x < 0 + 1 /\ 1 <= x) parts) /\
      increasing parts /\ ListLib.sum parts = 0 -> parts = []).
  { intro parts. intros [[Hlen HF] [Hinc Hsum]]. destruct parts as [|a t]; [reflexivity |].
    rewrite Zlength_cons in Hlen. pose proof (Zlength_nonneg t). lia. }
  assert (Huiff : forall parts : list Z,
      ((Zlength parts = 0 /\ Forall (fun x : Z => 0 <= x < 0 + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = 0) <-> parts = []).
  { intro parts. split; [apply Hu | intro Heq; subst parts; exact HP]. }
  specialize (Hs HP Huiff). rewrite Hs. reflexivity.
Qed.
Lemma Spec_n_zero__recurrence_bound : forall n, n <> 0 -> PartitionCount n 0 0.
Proof.
  intro n. intro Hn. unfold PartitionCount. pose proof (finite_sum_empty__recurrence_bound
    (fun parts : list Z =>
       (Zlength parts = 0 /\ Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n)) as Hs.
  assert (He : forall parts : list Z, ~
      ((Zlength parts = 0 /\ Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n)).
  { intro parts. intros [[Hlen HF] [Hinc Hsum]]. destruct parts as [|a t].
    - unfold ListLib.sum in Hsum. cbn in Hsum. apply Hn. lia.
    - rewrite Zlength_cons in Hlen. pose proof (Zlength_nonneg t). lia. }
  specialize (Hs He). rewrite Hs. reflexivity.
Qed.
Lemma Spec_empty_lt__recurrence_bound :
  forall n k, 0 <= n -> 0 <= k -> n < k -> PartitionCount n k 0.
Proof.
  intros n k Hn Hk Hlt. unfold PartitionCount. pose proof (finite_sum_empty__recurrence_bound
    (fun parts : list Z =>
       (Zlength parts = k /\ Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n)) as Hs.
  assert (He : forall parts : list Z, ~
      ((Zlength parts = k /\ Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n)).
  { intro parts. intros [[Hlen HF] [Hinc Hsum]].
    assert (HFpos : Forall (fun x : Z => 1 <= x) parts).
    { rewrite Forall_forall in HF |- *. intro x. intro Hx. specialize (HF x Hx). lia. }
    pose proof (positive_length_le_sum__recurrence_bound parts HFpos) as Hb. lia. }
  specialize (Hs He). rewrite Hs. reflexivity.
Qed.
Lemma Spec_one_positive__recurrence_bound : forall n, 0 < n -> PartitionCount n 1 1.
Proof.
  intro n. intro Hn. unfold PartitionCount. pose proof (finite_sum_singleton__recurrence_bound
    (fun parts : list Z =>
       (Zlength parts = 1 /\ Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n) [n]) as Hs.
  assert (HP : (Zlength [n] = 1 /\ Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) [n]) /\
      increasing [n] /\ ListLib.sum [n] = n).
  { rewrite Zlength_cons, Zlength_nil. unfold ListLib.sum. cbn.
    split; [split; [lia | constructor; [lia | constructor]] | split; [exact I | lia]]. }
  assert (Hu1 : forall parts : list Z,
      (Zlength parts = 1 /\ Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts) /\
      increasing parts /\ ListLib.sum parts = n -> parts = [n]).
  { intro parts. intros [[Hlen HF] [Hinc Hsum]]. destruct parts as [|a t].
    - rewrite Zlength_nil in Hlen. lia.
    - destruct t as [|b t].
      + unfold ListLib.sum in Hsum. cbn in Hsum. assert (Ha : a = n) by lia. subst a. reflexivity.
      + rewrite Zlength_cons in Hlen. rewrite Zlength_cons in Hlen. pose proof (Zlength_nonneg t). lia. }
  assert (Huiff : forall parts : list Z,
      ((Zlength parts = 1 /\ Forall (fun x : Z => 0 <= x < n + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n) <-> parts = [n]).
  { intro parts. split; [apply Hu1 | intro Heq; subst parts; exact HP]. }
  specialize (Hs HP Huiff). rewrite Hs. reflexivity.
Qed.
Lemma Spec_recurrence__recurrence_bound :
  forall n k a b, 0 <= n -> 2 <= k -> k <= n ->
    PartitionCount (n - k) k a -> PartitionCount (n - 1) (k - 1) b -> PartitionCount n k (b + a).
Proof.
  intros n k a b Hn Hk2 Hkn Ha Hb. unfold PartitionCount in Ha, Hb |- *.
  pose (Cand := fun (nn kk : Z) (parts : list Z) =>
       (Zlength parts = kk /\ Forall (fun x : Z => 0 <= x < nn + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = nn).
  pose (Head1 := fun parts : list Z => Cand n k parts /\ match parts with [] => False | x :: _ => x = 1 end).
  pose (Head2 := fun parts : list Z => Cand n k parts /\ match parts with [] => False | x :: _ => 2 <= x end).
  change (a = @SumLib.Sum.sum (list Z) (Cand (n - k) k) _ (fun _ => 1)) in Ha.
  change (b = @SumLib.Sum.sum (list Z) (Cand (n - 1) (k - 1)) _ (fun _ => 1)) in Hb.
  change (b + a = @SumLib.Sum.sum (list Z) (Cand n k) _ (fun _ => 1)).
  assert (Hsplit :
      @SumLib.Sum.sum (list Z) (Cand n k) _ (fun _ => 1) =
      @SumLib.Sum.sum (list Z) (Cand n k) _ (fun parts =>
        (if prop_dec (Head1 parts) then 1 else 0) + (if prop_dec (Head2 parts) then 1 else 0))).
  { apply SumLib.Sum.sum_ext. intros parts Hparts. unfold Head1, Head2.
    destruct parts as [|x t].
    - exfalso. unfold Cand in Hparts. destruct Hparts as [[Hlen HF] [Hinc Hsum]]. rewrite Zlength_nil in Hlen. lia.
    - unfold Cand in Hparts. destruct Hparts as [[Hlen HF] [Hinc Hsum]].
      pose proof (Forall_inv HF) as Hx. pose proof (Forall_inv_tail HF) as HFtail.
      destruct Hx as [Hx0 Hx1].
      destruct (prop_dec (Cand n k (x :: t) /\ x = 1)) as [H1 | H1].
      + destruct (prop_dec (Cand n k (x :: t) /\ 2 <= x)) as [H2 | H2]; lia.
      + assert (Hxne : x <> 1).
        { intro Heq. apply H1. split.
          - unfold Cand. split; [split; [exact Hlen | exact HF] | split; [exact Hinc | exact Hsum]].
          - exact Heq. }
        assert (H2 : Cand n k (x :: t) /\ 2 <= x).
        { split.
          - unfold Cand. split; [split; [exact Hlen | exact HF] | split; [exact Hinc | exact Hsum]].
          - lia. }
        destruct (prop_dec (Cand n k (x :: t) /\ 2 <= x)) as [H2' | H2']; [lia | contradiction]. }
  rewrite Hsplit. rewrite SumLib.Sum.sum_add.
  pose proof (finite_sum_subset_indicator__recurrence_bound (Cand n k) Head1) as Hsub1.
  pose proof (finite_sum_subset_indicator__recurrence_bound (Cand n k) Head2) as Hsub2.
  assert (Hhead1 :
      @SumLib.Sum.sum (list Z) Head1 _ (fun _ => 1) =
      @SumLib.Sum.sum (list Z) (Cand (n - 1) (k - 1)) _ (fun _ => 1)).
  { apply finite_sum_bijection__recurrence_bound with
      (to_fun := fun parts => match parts with [] => [] | _ :: t => t end)
      (inv_fun := fun parts => 1 :: parts).
    - intros parts Hp. unfold Head1, Cand in Hp |- *.
      destruct Hp as [[[Hlen HF] [Hinc Hsum]] Hhead]. destruct parts as [|x t]; [contradiction |]. subst x.
      pose proof (Forall_inv HF) as Hx. pose proof (Forall_inv_tail HF) as HFtail.
      assert (HFpos : Forall (fun y : Z => 1 <= y) t).
      { rewrite Forall_forall in HFtail |- *. intro y. intro Hy. specialize (HFtail y Hy). lia. }
      assert (Htailbound := positive_length_le_sum__recurrence_bound t HFpos).
      assert (Hsum_tail : ListLib.sum t = n - 1). { change (1 + ListLib.sum t = n) in Hsum. lia. }
      assert (Hlen_tail : Zlength t = k - 1). { rewrite Zlength_cons in Hlen. lia. }
      split.
      + split.
        * exact Hlen_tail.
        * rewrite Forall_forall in HFtail |- *. intro y. intro Hy. specialize (HFtail y Hy) as [Hy0 Hy1].
          destruct Hy0 as [Hy0 HyUpperN].
          split.
          -- split.
             ++ exact Hy0.
             ++ pose proof (member_le_sum_rest__recurrence_bound t y HFpos Hy) as HyUpper.
                assert (HyUpper' : y + ((k - 1) - 1) <= n - 1) by lia.
                lia.
          -- exact Hy1.
      + split.
        * simpl in Hinc. apply increasing_aux_tail_increasing in Hinc. exact Hinc.
        * exact Hsum_tail.
    - intros parts Hp. unfold Head1, Cand in Hp |- *. destruct Hp as [[Hlen HF] [Hinc Hsum]].
      destruct parts as [|x t].
      + exfalso. rewrite Zlength_nil in Hlen. lia.
      + rewrite Zlength_cons in Hlen. pose proof (Forall_inv HF) as Hx. pose proof (Forall_inv_tail HF) as HFtail.
        split.
        * split.
          -- split.
             ++ rewrite Zlength_cons, Zlength_cons. lia.
             ++ constructor; [split; lia |]. constructor; [destruct Hx as [Hx0 Hx1]; split; lia |].
                rewrite Forall_forall in HFtail |- *. intro y. intro Hy. specialize (HFtail y Hy) as [Hy0 Hy1]. split; lia.
          -- split.
             ++ apply increasing_cons_intro__recurrence_bound.
                ** apply lowerbound_from_Forall__recurrence_bound. constructor; [destruct Hx as [Hx0 Hx1]; lia |].
                   rewrite Forall_forall in HFtail |- *. intro y. intro Hy. specialize (HFtail y Hy) as [Hy0 Hy1]. lia.
                ** exact Hinc.
             ++ change (1 + ListLib.sum (x :: t) = n). lia.
        * reflexivity.
    - intros parts Hp. unfold Head1 in Hp. destruct Hp as [HP Hh]. destruct parts as [|x t]; [contradiction |]. subst x. reflexivity.
    - intros parts Hp. reflexivity. }
  assert (Hhead2 :
      @SumLib.Sum.sum (list Z) Head2 _ (fun _ => 1) =
      @SumLib.Sum.sum (list Z) (Cand (n - k) k) _ (fun _ => 1)).
  { apply finite_sum_bijection__recurrence_bound with
      (to_fun := fun parts => map (fun x => x - 1) parts)
      (inv_fun := fun parts => map (fun x => x + 1) parts).
    - intros parts Hp. unfold Head2, Cand in Hp |- *. destruct Hp as [[[Hlen HF] [Hinc Hsum]] Hhead].
      destruct parts as [|x t]; [contradiction |].
      pose proof (Forall_inv HF) as Hx. pose proof (Forall_inv_tail HF) as HFtail.
      assert (HFpos : Forall (fun y : Z => 1 <= y) (x :: t)).
      { rewrite Forall_forall in HF |- *. intro y. intro Hy. specialize (HF y Hy). lia. }
      assert (HFge2 : Forall (fun y : Z => 2 <= y) (x :: t)).
      { rewrite Forall_forall in *. intro y. intro Hy. destruct Hy as [Hy | Hy].
        - subst. simpl in Hhead. exact Hhead.
        - assert (Hxy : x <= y) by (apply increasing_head_all__recurrence_bound with (l := t); [simpl; exact Hinc | exact Hy]).
          simpl in Hhead. lia. }
      rewrite Zlength_map. split.
      + split.
        * exact Hlen.
        * rewrite Forall_forall in HFge2 |- *. intro y. intro Hy. apply in_map_iff in Hy as [z [Hz Hin]]. subst y.
          specialize (HFge2 z Hin) as Hz2.
          split.
          -- split.
             ++ lia.
             ++ pose proof (member_le_sum_rest__recurrence_bound (x :: t) z HFpos Hin) as HzUp.
                assert (HzUp' : z + (k - 1) <= n) by lia.
                lia.
          -- lia.
      + split.
        * apply increasing_map__recurrence_bound; [intro u; intro v; intro Huv; lia | exact Hinc].
        * rewrite sum_map_sub_one__recurrence_bound. lia.
    - intros parts Hp. unfold Head2, Cand in Hp |- *. destruct Hp as [[Hlen HF] [Hinc Hsum]].
      rewrite Zlength_map. split.
      + split.
        * split.
          -- exact Hlen.
          -- rewrite Forall_forall in HF |- *. intro y. intro Hy. apply in_map_iff in Hy as [z [Hz Hin]]. subst y.
             specialize (HF z Hin) as [Hz0 Hz1]. split; lia.
        * split.
          -- apply increasing_map__recurrence_bound; [intro u; intro v; intro Huv; lia | exact Hinc].
          -- rewrite sum_map_add_one__recurrence_bound. lia.
      + destruct parts as [|x t].
        * rewrite Zlength_nil in Hlen. lia.
        * pose proof (Forall_inv HF) as Hx. destruct Hx as [Hx0 Hx1]. simpl. lia.
    - intros parts Hp. apply map_sub_add_one_id__recurrence_bound.
    - intros parts Hp. apply map_add_sub_one_id__recurrence_bound. }
  assert (Hsum1 : @SumLib.Sum.sum (list Z) (Cand (n - 1) (k - 1)) _ (fun _ => 1) = b). { symmetry. exact Hb. }
  assert (Hsum2 : @SumLib.Sum.sum (list Z) (Cand (n - k) k) _ (fun _ => 1) = a). { symmetry. exact Ha. }
  assert (Hdup1 :
      @SumLib.Sum.sum (list Z) (fun parts => Cand n k parts /\ Head1 parts)
        (Finite_subset (Cand n k) Head1) (fun _ => 1) =
      @SumLib.Sum.sum (list Z) Head1 _ (fun _ => 1)).
  { apply finite_sum_pred_ext__recurrence_bound. intro parts. unfold Head1. tauto. }
  assert (Hdup2 :
      @SumLib.Sum.sum (list Z) (fun parts => Cand n k parts /\ Head2 parts)
        (Finite_subset (Cand n k) Head2) (fun _ => 1) =
      @SumLib.Sum.sum (list Z) Head2 _ (fun _ => 1)).
  { apply finite_sum_pred_ext__recurrence_bound. intro parts. unfold Head2. tauto. }
  rewrite Hsub1, Hsub2. rewrite Hdup1, Hdup2, Hhead1, Hhead2, Hsum1, Hsum2. reflexivity.
Qed.
Lemma Spec_recurrence_backward__recurrence_bound :
  forall n k out, 0 <= n -> 2 <= k -> k <= n -> PartitionCount n k out ->
    exists a b, PartitionCount (n - k) k a /\ PartitionCount (n - 1) (k - 1) b /\ out = b + a.
Proof.
  intros n k out Hn Hk2 Hkn Hout.
  pose (A := @SumLib.Sum.sum (list Z)
    (fun parts : list Z =>
       (Zlength parts = k /\ Forall (fun x : Z => 0 <= x < (n - k) + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n - k) _ (fun _ => 1)).
  pose (B := @SumLib.Sum.sum (list Z)
    (fun parts : list Z =>
       (Zlength parts = k - 1 /\ Forall (fun x : Z => 0 <= x < (n - 1) + 1 /\ 1 <= x) parts) /\
       increasing parts /\ ListLib.sum parts = n - 1) _ (fun _ => 1)).
  exists A, B.
  assert (HA : PartitionCount (n - k) k A). { unfold PartitionCount, A. reflexivity. }
  assert (HB : PartitionCount (n - 1) (k - 1) B). { unfold PartitionCount, B. reflexivity. }
  split; [exact HA |]. split; [exact HB |].
  assert (Hrec := Spec_recurrence__recurrence_bound n k A B Hn Hk2 Hkn HA HB).
  assert (Heq := Spec_functional__recurrence_bound n k out (B + A) Hout Hrec). exact Heq.
Qed.
Lemma Spec_scaled_bound__recurrence_bound :
  forall n k out, 0 <= n -> 0 <= k -> k <= 6 -> PartitionCount n k out ->
    (k = 0 -> out <= 1) /\
    (k = 1 -> out <= 1) /\
    (k = 2 -> 2 * out <= n) /\
    (k = 3 -> 6 * out <= n ^ 2) /\
    (k = 4 -> 24 * out <= n ^ 3) /\
    (k = 5 -> 120 * out <= n ^ 4) /\
    (k = 6 -> 720 * out <= n ^ 5).
Proof.
  intros n.
  induction n as [n IH] using (well_founded_induction_type (Z.lt_wf 0)).
  intros k out Hn Hk0 Hk6 Hout.
  destruct (Z.eq_dec k 0) as [Hkz | Hkz].
  - subst k.
    destruct (Z.eq_dec n 0) as [Hnz | Hnz].
    + subst n.
      assert (Hfun := Spec_functional__recurrence_bound 0 0 out 1 Hout Spec_zero_zero__recurrence_bound).
      subst out. repeat split; intro; lia.
    + assert (Hspec0 := Spec_n_zero__recurrence_bound n Hnz).
      assert (Hfun := Spec_functional__recurrence_bound n 0 out 0 Hout Hspec0).
      subst out. repeat split; intro; lia.
  - destruct (Z.eq_dec k 1) as [Hk1 | Hk1].
    + subst k.
      destruct (Z.eq_dec n 0) as [Hnz | Hnz].
      * subst n.
        assert (Hspec0 := Spec_empty_lt__recurrence_bound 0 1 ltac:(lia) ltac:(lia) ltac:(lia)).
        assert (Hfun := Spec_functional__recurrence_bound 0 1 out 0 Hout Hspec0).
        subst out. repeat split; intro; lia.
      * assert (Hnpos : 0 < n) by lia.
        assert (Hspec1 := Spec_one_positive__recurrence_bound n Hnpos).
        assert (Hfun := Spec_functional__recurrence_bound n 1 out 1 Hout Hspec1).
        subst out. repeat split; intro; lia.
    + destruct (Z.lt_ge_cases n k) as [Hnk | Hkn].
      * assert (Hspec0 := Spec_empty_lt__recurrence_bound n k Hn Hk0 Hnk).
        assert (Hfun := Spec_functional__recurrence_bound n k out 0 Hout Hspec0).
        subst out. repeat split; intro; lia.
      * assert (Hk2 : 2 <= k) by lia.
        pose (A := @SumLib.Sum.sum (list Z)
          (fun parts : list Z =>
             (Zlength parts = k /\ Forall (fun x : Z => 0 <= x < (n - k) + 1 /\ 1 <= x) parts) /\
             increasing parts /\ ListLib.sum parts = n - k) _ (fun _ => 1)).
        pose (B := @SumLib.Sum.sum (list Z)
          (fun parts : list Z =>
             (Zlength parts = k - 1 /\ Forall (fun x : Z => 0 <= x < (n - 1) + 1 /\ 1 <= x) parts) /\
             increasing parts /\ ListLib.sum parts = n - 1) _ (fun _ => 1)).
        assert (HA : PartitionCount (n - k) k A). { unfold PartitionCount, A. reflexivity. }
        assert (HB : PartitionCount (n - 1) (k - 1) B). { unfold PartitionCount, B. reflexivity. }
        assert (Hrec := Spec_recurrence__recurrence_bound n k A B Hn Hk2 Hkn HA HB).
        assert (HoutEq := Spec_functional__recurrence_bound n k out (B + A) Hout Hrec).
        subst out.
        assert (Hnks : 0 <= n - k) by lia.
        assert (Hnms : 0 <= n - 1) by lia.
        assert (Hkms0 : 0 <= k - 1) by lia.
        assert (Hlt1 : n - k < n) by lia.
        assert (Hlt2 : n - 1 < n) by lia.
        assert (IH1 := IH (n - k) (conj Hnks Hlt1) k A Hnks Hk0 Hk6 HA).
        assert (IH2 := IH (n - 1) (conj Hnms Hlt2) (k - 1) B Hnms Hkms0 ltac:(lia) HB).
        destruct IH1 as [IA0 [IA1 [IA2 [IA3 [IA4 [IA5 IA6]]]]]].
        destruct IH2 as [IB0 [IB1 [IB2 [IB3 [IB4 [IB5 IB6]]]]]].
        split.
        { intro Hkeq; lia. }
        split.
        { intro Hkeq; lia. }
        split.
        { intro Hkeq; subst k.
          specialize (IA2 ltac:(lia)). specialize (IB1 ltac:(lia)). lia. }
        split.
        { intro Hkeq; subst k.
          specialize (IA3 ltac:(lia)). specialize (IB2 ltac:(lia)). nia. }
        split.
        { intro Hkeq; subst k.
          specialize (IA4 ltac:(lia)). specialize (IB3 ltac:(lia)). nia. }
        split.
        { intro Hkeq; subst k.
          specialize (IA5 ltac:(lia)). specialize (IB4 ltac:(lia)). nia. }
        { intro Hkeq; subst k.
          specialize (IA6 ltac:(lia)). specialize (IB5 ltac:(lia)). nia. }
Qed.
Lemma Spec_upper_200__recurrence_bound :
  forall n k out, 0 <= n -> n <= 200 -> 0 <= k -> k <= 6 -> PartitionCount n k out -> out <= 1000000000.
Proof.
  intros n k out Hn Hn200 Hk0 Hk6 Hout.
  assert (Hscaled := Spec_scaled_bound__recurrence_bound n k out Hn Hk0 Hk6 Hout).
  assert (Hcases : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6) by lia.
  destruct Hscaled as [B0 [B1 [B2 [B3 [B4 [B5 B6]]]]]].
  destruct Hcases as [Hk | [Hk | [Hk | [Hk | [Hk | [Hk | Hk]]]]]]; subst k.
  - specialize (B0 ltac:(lia)). lia.
  - specialize (B1 ltac:(lia)). lia.
  - specialize (B2 ltac:(lia)). nia.
  - specialize (B3 ltac:(lia)). nia.
  - specialize (B4 ltac:(lia)). nia.
  - specialize (B5 ltac:(lia)). nia.
  - specialize (B6 ltac:(lia)). nia.
Qed.
Lemma finite_sum_empty__base_cases {A : Type} (P : A -> Prop) {F : Finite P} :
  (forall x, ~ P x) ->
  @SumLib.Sum.sum A P F (fun _ : A => 1) = 0.
Proof.
  intros Hempty.
  unfold SumLib.Sum.sum.
  case_eq (@enum A P F); [intros Heq | intros head rest Heq].
  - reflexivity.
  - exfalso.
    apply (Hempty head).
    apply (proj2 (@enum_ok A P F head)).
    rewrite Heq. left; reflexivity.
Qed.
Lemma finite_sum_singleton__base_cases {A : Type} (P : A -> Prop) {F : Finite P}
    (w : A) :
  P w ->
  (forall x, P x -> x = w) ->
  @SumLib.Sum.sum A P F (fun _ : A => 1) = 1.
Proof.
  intros Hw Hunique.
  unfold SumLib.Sum.sum.
  assert (Hinw : In w (@enum A P F)).
  { apply (proj1 (@enum_ok A P F w)). exact Hw. }
  assert (Hall : forall x, In x (@enum A P F) -> x = w).
  { intros x Hx. apply Hunique. apply (proj2 (@enum_ok A P F x)). exact Hx. }
  case_eq (@enum A P F); [intros Heq | intros head rest Heq].
  - rewrite Heq in Hinw. contradiction.
  - destruct rest as [| y ys].
    + assert (Hxw : head = w) by (apply Hall; rewrite Heq; left; reflexivity).
      subst head. reflexivity.
    + pose proof (@enum_nodup A P F) as Hnodup.
      rewrite Heq in Hnodup.
      inversion Hnodup as [| ? ? Hnotin Hnodup']; subst.
      exfalso.
      apply Hnotin.
      assert (Hyw : y = w) by (apply Hall; rewrite Heq; right; left; reflexivity).
      assert (Hxw : head = w) by (apply Hall; rewrite Heq; left; reflexivity).
      subst y; subst head. left; reflexivity.
Qed.
Lemma positive_length_le_sum__base_cases : forall l : list Z,
  Forall (fun x : Z => 1 <= x) l ->
  Zlength l <= ListLib.sum l.
Proof.
  induction l as [| x xs IH]; intros Hpos.
  - rewrite Zlength_nil. simpl. lia.
  - inversion Hpos as [| ? ? Hx Hxs]; subst.
    specialize (IH Hxs).
    rewrite Zlength_cons.
    simpl.
    lia.
Qed.
