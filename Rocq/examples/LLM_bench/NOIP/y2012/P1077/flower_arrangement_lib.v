From Stdlib Require Import ZArith List.
Require Import AUXLib.ListLib.
Require Import SumLib.SumLib.
Import ListNotations.
Local Open Scope Z_scope.

(* The cardinality of the bounded integer vectors whose entries add to total.
   The finite ambient alphabet [0,101) contains every legal flower count.
   Positions are flower species, so a vector determines exactly one legal
   arrangement in the order required by the problem. *)
Definition FlowerCount (caps : list Z) (total : Z) : Z :=
  SumLib.Sum.sum
    (fun choices : list Z =>
      (Zlength choices = Zlength caps /\
       Forall (fun x : Z => 0 <= x < 101) choices) /\
      Forall2 (fun b a : Z => 0 <= b <= a) choices caps /\
      ListLib.sum choices = total)
    (fun _ => 1).

(* Count choices grouped by the number of pots of the last species, limited
   to amounts below terms. This is a finite mathematical sum of cardinalities,
   rather than a definition of a dynamic-programming execution. *)
Definition FlowerContribution (caps : list Z) (total terms : Z) : Z :=
  SumLib.Sum.sum (fun amount : Z => 0 <= amount < terms)
    (fun amount => FlowerCount caps (total - amount)).

(* Static capacities of the input species; no program state or ownership. *)
Definition FlowerCapsBounded (caps : list Z) : Prop :=
  forall t, 0 <= t < Zlength caps -> 0 <= Znth t caps 0 <= 100.

(* Only the initialized prefix is constrained; the remaining cells may still
   be uninitialized and are described separately by the C array resources. *)
Definition FlowerZeroPrefix (values : list Z) (upto : Z) : Prop :=
  forall t, 0 <= t < upto -> Znth t values 0 = 0.

(* Each cell in [lo,hi) counts choices from precisely the supplied species.
   Both the old and new species prefixes use this same interval interface. *)
Definition FlowerDPRange (caps values : list Z) (lo hi : Z) : Prop :=
  forall t, lo <= t < hi ->
    0 <= Znth t values 0 < 1000007 /\
    Znth t values 0 = Z.rem (FlowerCount caps t) 1000007.

From Stdlib Require Import Lia Sorting.Permutation.
Lemma flower_prefix_snoc__bounded_count_updates : forall a i,
  0 <= i < Zlength a ->
  sublist 0 (i+1) a = sublist 0 i a ++ [Znth i a 0].
Proof.
  intros a i Hi. rewrite (sublist_split 0 (i+1) i a) by lia.
  rewrite (sublist_single 0 i a) by lia. reflexivity.
Qed.
Lemma fold_add__bounded_count_updates {A : Type} (h : A -> Z) :
  forall l z, fold_right (fun x acc => h x + acc) z l =
    fold_right (fun x acc => h x + acc) 0 l + z.
Proof. induction l; intros; simpl; [lia|rewrite IHl; lia]. Qed.
Lemma fold_perm__bounded_count_updates {A : Type} (h : A -> Z) :
  forall l r, Permutation l r ->
    fold_right (fun x acc => h x + acc) 0 l =
    fold_right (fun x acc => h x + acc) 0 r.
Proof.
  intros l r H. induction H; simpl; try congruence; lia.
Qed.
Lemma nodup_map_on__bounded_count_updates {A B : Type} (f : A -> B) :
  forall l, NoDup l ->
    (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
    NoDup (map f l).
Proof.
  intros l H. induction H; intros Hi; simpl; constructor.
  - intro Hm. apply in_map_iff in Hm as [y [He Hy]].
    assert (x = y) by (apply Hi; simpl; auto). subst. contradiction.
  - apply IHNoDup. intros. apply Hi; simpl; auto.
Qed.
Lemma nested_sum_bijection__bounded_count_updates
  {A B C : Type} (P : C -> Prop) (Q : A -> Prop) (R : A -> B -> Prop)
  (FP : Finite P) (FQ : Finite Q) (FR : forall a, Finite (R a))
  (f : A -> B -> C) (h : C -> Z) :
  (forall a b, Q a -> R a b -> P (f a b)) ->
  (forall a b a' b', Q a -> R a b -> Q a' -> R a' b' ->
     f a b = f a' b' -> a = a' /\ b = b') ->
  (forall c, P c -> exists a b, Q a /\ R a b /\ c = f a b) ->
  @SumLib.Sum.sum C P FP h =
  @SumLib.Sum.sum A Q FQ
    (fun a => @SumLib.Sum.sum B (R a) (FR a) (fun b => h (f a b))).
Proof.
  intros Hforward Hinj Hsurj.
  set (L := flat_map (fun a => map (f a) (@enum B (R a) (FR a)))
                     (@enum A Q FQ)).
  assert (Hmem : forall c, P c <-> In c L).
  { intro c. unfold L. rewrite in_flat_map. split.
    - intro Hp. destruct (Hsurj c Hp) as [a [b [Ha [Hb He]]]].
      exists a. split; [apply (proj1 (@enum_ok A Q FQ a)); exact Ha|].
      apply in_map_iff. exists b. split; [symmetry; exact He|].
      apply (proj1 (@enum_ok B (R a) (FR a) b)); exact Hb.
    - intros [a [Ha Hb]]. apply in_map_iff in Hb as [b [He Hb]].
      subst c. apply Hforward.
      + apply (proj2 (@enum_ok A Q FQ a)); exact Ha.
      + apply (proj2 (@enum_ok B (R a) (FR a) b)); exact Hb. }
  assert (Hnd : NoDup L).
  { unfold L. clear Hmem L. pose proof (@enum_nodup A Q FQ) as Houter.
    assert (Hgood : forall a, In a (@enum A Q FQ) -> Q a).
    { intros a Ha. apply (proj2 (@enum_ok A Q FQ a)); exact Ha. }
    generalize dependent Hgood.
    induction Houter as [|a tail Hnot Htail IH]; intros Hgood; simpl.
    - constructor.
    - apply NoDup_app.
      + apply nodup_map_on__bounded_count_updates; [apply enum_nodup|].
        intros b b' Hb Hb' He.
        apply (proj2 (Hinj a b a b' (Hgood a (or_introl eq_refl))
          (proj2 (@enum_ok B (R a) (FR a) b) Hb)
          (Hgood a (or_introl eq_refl))
          (proj2 (@enum_ok B (R a) (FR a) b') Hb') He)).
      + apply IH. intros a' Ha'. apply Hgood; right; exact Ha'.
      + intros c Hleft Hright.
        apply in_map_iff in Hleft as [b [He Hb]].
        apply in_flat_map in Hright as [a' [Ha' Hright]].
        apply in_map_iff in Hright as [b' [He' Hb']].
        assert (a = a').
        { apply (proj1 (Hinj a b a' b' (Hgood a (or_introl eq_refl))
            (proj2 (@enum_ok B (R a) (FR a) b) Hb)
            (Hgood a' (or_intror Ha'))
            (proj2 (@enum_ok B (R a') (FR a') b') Hb') ltac:(congruence))). }
        subst a'. contradiction. }
  unfold SumLib.Sum.sum.
  transitivity (fold_right (fun c acc => h c + acc) 0 L).
  - apply fold_perm__bounded_count_updates. apply NoDup_Permutation.
    + apply enum_nodup.
    + exact Hnd.
    + intro c. rewrite <- (@enum_ok C P FP c), <- Hmem. reflexivity.
  - unfold L. generalize (@enum A Q FQ) as outer.
    intro outer. induction outer as [|a tail IH]; simpl; [reflexivity|].
    rewrite fold_right_app, fold_add__bounded_count_updates, IH.
    f_equal. generalize (@enum B (R a) (FR a)) as inner.
    intro inner. induction inner; simpl; congruence.
Qed.
Lemma flower_count_snoc__bounded_count_updates :
  forall caps cap total, 0 <= cap <= 100 -> 0 <= total ->
  FlowerCount (caps ++ [cap]) total =
    FlowerContribution caps total (Z.min cap total + 1).
Proof.
  intros caps cap total Hcap Htotal.
  unfold FlowerContribution, FlowerCount.
  eapply nested_sum_bijection__bounded_count_updates
    with (f := fun amount prefix => prefix ++ [amount]).
  - intros amount prefix Hamount [[Hlen Hfa] [Hrel Hsum]].
    assert (Ha : 0 <= amount <= cap /\ amount <= total).
    { pose proof (Z.le_min_l cap total). pose proof (Z.le_min_r cap total). lia. }
    split.
    + split.
      * rewrite !Zlength_app, !Zlength_cons, !Zlength_nil. lia.
      * apply Forall_app. split; [exact Hfa|].
        constructor; [lia|constructor].
    + split.
      * apply Forall2_app; [exact Hrel|]. constructor; [lia|constructor].
      * rewrite ListLib.sum_app, Hsum. simpl. lia.
  - intros amount prefix amount' prefix' Ha Hp Ha' Hp' He.
    apply app_inj_tail in He. tauto.
  - intros choices [[Hlen Hfa] [Hrel Hsum]].
    apply Forall2_app_inv_r in Hrel as [prefix [last [Hp [Hl He]]]].
    destruct last as [|amount tail]; [inversion Hl|].
    inversion Hl as [|? ? ? ? Ha Htail].
    assert (Etail : tail = []) by (inversion Htail; reflexivity).
    subst tail. subst choices. rewrite Etail in *.
    exists amount, prefix. rewrite Forall_app in Hfa.
    destruct Hfa as [Hprefix Hlast].
    assert (Hnonneg : 0 <= ListLib.sum prefix).
    { clear -Hprefix. induction Hprefix; simpl; [lia|lia]. }
    assert (Hs : ListLib.sum prefix = total - amount).
    { rewrite ListLib.sum_app in Hsum.
      change (ListLib.sum prefix + (amount+0) = total) in Hsum.
      rewrite Z.add_0_r in Hsum. lia. }
    split.
    + split; [lia|]. assert (amount <= Z.min cap total) by (apply Z.min_glb; lia). lia.
    + split.
      * split.
        -- split.
           ++ rewrite !Zlength_app, !Zlength_cons, !Zlength_nil in Hlen. lia.
           ++ exact Hprefix.
        -- split; assumption.
      * reflexivity.
Qed.
Lemma flower_count_nonnegative__partial_convolution : forall caps total,
  0 <= FlowerCount caps total.
Proof.
  intros caps total. unfold FlowerCount.
  apply SumLib.Sum.sum_nonneg. intros choices Hchoices. lia.
Qed.
Lemma flower_contribution_zero__partial_convolution : forall caps total,
  FlowerContribution caps total 0 = 0.
Proof.
  intros caps total. unfold FlowerContribution.
  apply sum_Z_range_empty. lia.
Qed.
Lemma flower_contribution_step__partial_convolution : forall caps total k,
  0 <= k ->
  FlowerContribution caps total (k + 1) =
    FlowerContribution caps total k + FlowerCount caps (total-k).
Proof.
  intros caps total k Hk. unfold FlowerContribution.
  exact (sum_Z_range_extend_right 0 k
    (fun amount => FlowerCount caps (total-amount)) Hk).
Qed.
Lemma flower_contribution_nonnegative__partial_convolution : forall caps total k,
  0 <= k -> 0 <= FlowerContribution caps total k.
Proof.
  intros caps total k Hk. unfold FlowerContribution.
  apply SumLib.Sum.sum_nonneg. intros amount Hamount.
  apply flower_count_nonnegative__partial_convolution.
Qed.
Lemma flower_contribution_update__partial_convolution : forall caps total k,
  0 <= k ->
  Z.rem (Z.rem (FlowerContribution caps total k) 1000007 +
    Z.rem (FlowerCount caps (total-k)) 1000007) 1000007 =
  Z.rem (FlowerContribution caps total (k+1)) 1000007.
Proof.
  intros caps total k Hk.
  rewrite flower_contribution_step__partial_convolution by exact Hk.
  symmetry. apply Z.add_rem.
  - lia.
  - apply Z.mul_nonneg_nonneg.
    + apply flower_contribution_nonnegative__partial_convolution. exact Hk.
    + apply flower_count_nonnegative__partial_convolution.
Qed.
Lemma singleton_count__initialization :
  forall (A : Type) (P : A -> Prop) (fin : SumLib.Sum.Finite P) (x : A),
    (forall y, P y <-> y = x) ->
    @SumLib.Sum.sum A P fin (fun _ => 1) = 1.
Proof.
  intros A P fin x Hsingle.
  assert (Hp : Permutation (@SumLib.Sum.enum A P fin) [x]).
  { apply NoDup_Permutation.
    - apply SumLib.Sum.enum_nodup.
    - constructor; [simpl; tauto | constructor].
    - intros y. rewrite <- SumLib.Sum.enum_ok, Hsingle. simpl. intuition congruence. }
  assert (Hfold : forall l : list A,
    fold_right (fun _ acc => 1 + acc) 0 l = Z.of_nat (length l)).
  { induction l as [|a l IH].
    - reflexivity.
    - change (1 + fold_right (fun _ acc => 1 + acc) 0 l =
              Z.of_nat (S (length l))). rewrite IH. lia. }
  unfold SumLib.Sum.sum. rewrite Hfold, (Permutation_length Hp). reflexivity.
Qed.
Lemma empty_count__initialization :
  forall (A : Type) (P : A -> Prop) (fin : SumLib.Sum.Finite P),
    (forall y, ~ P y) ->
    @SumLib.Sum.sum A P fin (fun _ => 1) = 0.
Proof.
  intros A P fin Hnone.
  assert (He : @SumLib.Sum.enum A P fin = []).
  { destruct (@SumLib.Sum.enum A P fin) as [|x xs] eqn:He; [reflexivity |].
    exfalso. apply (Hnone x), (proj2 (SumLib.Sum.enum_ok x)).
    rewrite He. left. reflexivity. }
  unfold SumLib.Sum.sum. rewrite He. reflexivity.
Qed.
Lemma flower_count_empty__initialization :
  forall total, FlowerCount [] total = if Z.eq_dec total 0 then 1 else 0.
Proof.
  intros total. unfold FlowerCount.
  destruct (Z.eq_dec total 0) as [E | E].
  - subst total. apply (singleton_count__initialization _ _ _ []).
    intros choices. split.
    + intros [[_ _] [Hrel _]]. inversion Hrel. reflexivity.
    + intros ->. simpl. repeat split; constructor.
  - apply empty_count__initialization.
    intros choices [[_ _] [Hrel Hsum]].
    inversion Hrel; subst. contradiction.
Qed.
Lemma sum_nonnegative__control_and_return : forall xs cs,
  Forall2 (fun b a : Z => 0 <= b <= a) xs cs -> 0 <= ListLib.sum xs.
Proof. intros xs cs H; induction H; simpl; lia. Qed.
Lemma zero_vector__control_and_return : forall xs cs,
  Forall2 (fun b a : Z => 0 <= b <= a) xs cs ->
  ListLib.sum xs = 0 -> xs = map (fun _ : Z => 0) cs.
Proof.
  intros xs cs H; induction H; simpl; intros Hsum; auto.
  pose proof (sum_nonnegative__control_and_return _ _ H0).
  assert (x = 0) by lia. subst x.
  f_equal. apply IHForall2. lia.
Qed.
Lemma bounded_Forall__control_and_return : forall a,
  (forall t, 0 <= t < Zlength a -> 0 <= Znth t a 0) ->
  Forall (fun x : Z => 0 <= x) a.
Proof.
  induction a as [|x xs IH]; intros H; constructor.
  - specialize (H 0). rewrite Zlength_cons in H.
    rewrite Znth0_cons in H. apply H. pose proof (Zlength_nonneg xs); lia.
  - apply IH. intros t Ht. specialize (H (t+1)).
    rewrite Zlength_cons in H. rewrite Znth_cons in H by lia.
    replace (t+1-1) with t in H by lia. apply H; lia.
Qed.
Lemma prefix_nonnegative__control_and_return : forall a k,
  0 <= k <= Zlength a ->
  (forall t, 0 <= t < Zlength a -> 0 <= Znth t a 0) ->
  Forall (fun x : Z => 0 <= x) (sublist 0 k a).
Proof.
  intros a k Hk H. apply bounded_Forall__control_and_return.
  intros t Ht. rewrite Zlength_sublist in Ht by lia.
  rewrite Znth_sublist0 by lia. apply H; lia.
Qed.
Lemma zero_valid__control_and_return : forall cs,
  Forall (fun a : Z => 0 <= a) cs ->
  Forall2 (fun b a : Z => 0 <= b <= a) (map (fun _ : Z => 0) cs) cs.
Proof. intros cs H; induction H; simpl; constructor; auto; lia. Qed.
Lemma zero_sum__control_and_return : forall cs,
  ListLib.sum (map (fun _ : Z => 0) cs) = 0.
Proof. induction cs; simpl; auto. Qed.
Lemma singleton_sum__control_and_return : forall (A : Type) (P : A -> Prop)
  (F : SumLib.Sum.Finite P) (w : A),
  P w -> (forall x, P x -> x = w) -> @SumLib.Sum.sum A P F (fun _ => 1) = 1.
Proof.
  intros A P F w Hw Hu.
  pose proof (@SumLib.Sum.enum_ok A P F) as HE.
  pose proof (@SumLib.Sum.enum_nodup A P F) as HN.
  unfold SumLib.Sum.sum.
  destruct (@SumLib.Sum.enum A P F) as [|x xs] eqn:E.
  - specialize (HE w). simpl in HE. tauto.
  - assert (x = w) by (apply Hu; apply HE; simpl; auto). subst x.
    assert (xs = nil).
    { destruct xs as [|y ys]; auto. exfalso.
      inversion HN; subst. apply H1.
      assert (y = w) by (apply Hu; apply HE; simpl; auto).
      subst y. simpl; auto. }
    subst xs. reflexivity.
Qed.
Lemma flower_count_zero__control_and_return : forall cs,
  Forall (fun a : Z => 0 <= a) cs -> FlowerCount cs 0 = 1.
Proof.
  intros cs Hcs. unfold FlowerCount.
  eapply singleton_sum__control_and_return with (w := map (fun _ : Z => 0) cs).
  - repeat split.
    + rewrite !Zlength_correct, length_map. reflexivity.
    + apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
      destruct Hx as [y [<- Hy]]. lia.
    + apply zero_valid__control_and_return; auto.
    + apply zero_sum__control_and_return.
  - intros xs [_ [Hrel Hsum]]. eapply zero_vector__control_and_return; eauto.
Qed.

Lemma flower_dp_write_new__range_update : forall caps d value j hi,
  0 <= j < Zlength d -> j < hi <= Zlength d ->
  0 <= value < 1000007 ->
  value = Z.rem (FlowerCount caps j) 1000007 ->
  FlowerDPRange caps d (j+1) hi ->
  FlowerDPRange caps (replace_Znth j value d) j hi.
Proof.
  intros caps d value j hi Hj Hhi Hv He Hold t Ht.
  destruct (Z.eq_dec t j) as [Et | Et].
  - subst t. rewrite Znth_replace_Znth_Same by lia. split; assumption.
  - rewrite Znth_replace_Znth_Diff by lia. apply Hold. lia.
Qed.
