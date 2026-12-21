From Stdlib Require Import ZArith List Bool Relations Relation_Operators.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(** Signature: prison_conflicts(left,right,weight,n,m,parent,size) returns int.
    Preconditions: 1<=n<=20000, 0<=m<=100000; the three input lists have
    length m, endpoints satisfy 0<=left[i]<right[i]<n, weights are in
    [1,1000000000], and endpoint pairs are distinct. Disjoint initialized
    parent and size workspaces contain 2*n arbitrary integers.
    Output: the minimum, over every Boolean assignment of n prisoners,
    of the maximum weight of an actual same-prison conflict, defaulting
    to zero when that assignment has no conflict. Inputs are preserved. *)

Definition PrisonImpact (left right weight : list Z) (color : list bool)
    (value : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (fun i => 0 <= i < Zlength weight /\
      Znth (Znth i left 0) color false = Znth (Znth i right 0) color false)
    (fun i => Znth i weight 0) 0 value.

Definition PrisonOptimum (left right weight : list Z) (n value : Z) : Prop :=
  min_value_of_subset Z.le
    (fun v => exists color : list bool, Zlength color = n /\
      PrisonImpact left right weight color v)
    (fun v => v) value.

Definition PrisonFeasible (left right weight : list Z) (n threshold : Z) : Prop :=
  exists color : list bool, Zlength color = n /\
    forall i, 0 <= i < Zlength weight -> threshold < Znth i weight 0 ->
      Znth (Znth i left 0) color false <> Znth (Znth i right 0) color false.

(** A finite parent forest represented by its root map.  Reachability uses
    the standard closure; the root map is stable along every parent arc. *)
Definition PrisonForest (parent roots : list Z) : Prop :=
  Zlength roots = Zlength parent /\
  forall x, 0 <= x < Zlength parent ->
    0 <= Znth x parent 0 < Zlength parent /\
    0 <= Znth x roots 0 < Zlength parent /\
    Znth (Znth x roots 0) parent 0 = Znth x roots 0 /\
    Znth (Znth x parent 0) roots 0 = Znth x roots 0 /\
    (Znth x parent 0 = x -> Znth x roots 0 = x) /\
    clos_refl_trans Z (fun u v => 0 <= u < Zlength parent /\
      v = Znth u parent 0) x (Znth x roots 0).

(** Root sizes count their entire component.  Stale nonroot sizes remain
    positive and at most half their parent's size, certifying shallow trees. *)
Definition PrisonSized (parent size roots : list Z) : Prop :=
  PrisonForest parent roots /\ Zlength size = Zlength parent /\
  (forall x, 0 <= x < Zlength parent ->
    1 <= Znth x size 0 <= Zlength parent /\
    (Znth x parent 0 <> x ->
      2 * Znth x size 0 <= Znth (Znth x parent 0) size 0) /\
    (Znth x parent 0 = x ->
      Znth x size 0 = Zlength (filter (Z.eqb x) roots))).

(** Exact union of two equivalence classes, independent of root choice. *)
Definition PrisonMerge (before after : list Z) (length u v : Z) : Prop :=
  Zlength before = length /\ Zlength after = length /\
  forall x y, 0 <= x < length -> 0 <= y < length ->
    (Znth x after 0 = Znth y after 0 <->
      Znth x before 0 = Znth y before 0 \/
      (Znth x before 0 = Znth u before 0 /\
       Znth y before 0 = Znth v before 0) \/
      (Znth x before 0 = Znth v before 0 /\
       Znth y before 0 = Znth u before 0)).

(** The two undirected literal identifications induced by a heavy edge. *)
Definition PrisonLiteralEdge (left right weight : list Z)
    (n prefix threshold x y : Z) : Prop :=
  exists i, 0 <= i < prefix /\ threshold < Znth i weight 0 /\
    ((x = Znth i left 0 /\ y = Znth i right 0 + n) \/
     (y = Znth i left 0 /\ x = Znth i right 0 + n) \/
     (x = Znth i left 0 + n /\ y = Znth i right 0) \/
     (y = Znth i left 0 + n /\ x = Znth i right 0)).

Definition PrisonClasses (left right weight roots : list Z)
    (n prefix threshold : Z) : Prop :=
  (forall x y, 0 <= x < 2*n -> 0 <= y < 2*n ->
    (Znth x roots 0 = Znth y roots 0 <->
      clos_refl_trans Z (PrisonLiteralEdge left right weight n prefix threshold) x y)) /\
  (forall x, 0 <= x < n -> Znth x roots 0 <> Znth (x+n) roots 0).

From Stdlib Require Import Lia.
Lemma forest_path__dsu_merge : forall p r,
  PrisonForest p r -> forall x y,
  clos_refl_trans Z (fun u v => 0 <= u < Zlength p /\ v = Znth u p 0) x y ->
  0 <= x < Zlength p ->
  0 <= y < Zlength p /\ Znth y r 0 = Znth x r 0.
Proof.
  intros p r [_ F] x y H; induction H; intros B.
  - destruct H as [B' ->]. destruct (F x B) as [P [_ [_ [R _]]]]. auto.
  - auto.
  - destruct (IHclos_refl_trans1 B) as [By Ry].
    destruct (IHclos_refl_trans2 By) as [Bz Rz]. split; auto. congruence.
Qed.
Lemma forest_root_unique__dsu_merge : forall p r s,
  PrisonForest p r -> PrisonForest p s -> r = s.
Proof.
  intros p r s Fr Fs. destruct Fr as [Lr F]. destruct Fs as [Ls G].
  apply (list_eq_ext r s 0). split; [lia|]. intros i Bi.
  assert (B : 0 <= i < Zlength p) by lia.
  destruct (F i B) as [_ [Br [Fix [_ [_ Path]]]]].
  pose proof (forest_path__dsu_merge p s (conj Ls G) i (Znth i r 0) Path B) as [_ E].
  destruct (G (Znth i r 0) Br) as [_ [_ [_ [_ [S _]]]]].
  specialize (S Fix). congruence.
Qed.
Lemma map_nth__dsu_merge : forall (f : Z -> Z) r i,
  0 <= i < Zlength r -> Znth i (map f r) 0 = f (Znth i r 0).
Proof.
  intros f r i B. unfold Znth. rewrite (map_nth_len Z Z f r (Z.to_nat i) 0 0); auto.
  rewrite Zlength_correct in B. lia.
Qed.
Lemma map_len__dsu_merge : forall (f : Z -> Z) r,
  Zlength (map f r) = Zlength r.
Proof. intros; rewrite !Zlength_correct, length_map; reflexivity. Qed.
Lemma count_bound__dsu_merge : forall r a b, a <> b ->
  Zlength (filter (Z.eqb a) r) + Zlength (filter (Z.eqb b) r) <= Zlength r.
Proof.
  intros r a b Ne. induction r as [|t r IH]; simpl; [lia|].
  destruct (Z.eqb_spec a t); destruct (Z.eqb_spec b t); subst;
    try contradiction; simpl in *; rewrite ?Zlength_cons in *; lia.
Qed.
Lemma count_relabel__dsu_merge : forall r a b c, a <> b ->
  Zlength (filter (Z.eqb c) (map (fun t => if Z.eq_dec t a then b else t) r)) =
  (if Z.eq_dec c b then Zlength (filter (Z.eqb a) r) + Zlength (filter (Z.eqb b) r)
   else if Z.eq_dec c a then 0 else Zlength (filter (Z.eqb c) r)).
Proof.
  intros r a b c Ne. induction r as [|t r IH].
  - simpl. repeat destruct Z.eq_dec; reflexivity.
  - simpl. destruct (Z.eq_dec t a); subst;
      repeat match goal with |- context [Z.eqb ?x ?y] => destruct (Z.eqb_spec x y) end;
      repeat destruct Z.eq_dec; subst; simpl in *; try congruence;
      rewrite ?Zlength_cons in *; lia.
Qed.
Lemma forest_union__dsu_merge : forall p r a b,
  PrisonForest p r -> 0 <= a < Zlength p -> 0 <= b < Zlength p ->
  a <> b -> Znth a p 0 = a -> Znth b p 0 = b ->
  PrisonForest (replace_Znth a b p)
    (map (fun t => if Z.eq_dec t a then b else t) r).
Proof.
  intros p r a b F Ba Bb Ne Pa Pb.
  destruct F as [L F].
  set (f := fun t => if Z.eq_dec t a then b else t).
  set (q := replace_Znth a b p).
  assert (Lq : Zlength q = Zlength p) by (unfold q; apply Zlength_replace_Znth).
  assert (Q : forall x, 0 <= x < Zlength p ->
    Znth x q 0 = if Z.eq_dec x a then b else Znth x p 0).
  { intros x B. unfold q. destruct (Z.eq_dec x a); subst.
    - apply Znth_replace_Znth_Same; auto.
    - apply Znth_replace_Znth_Diff; auto. }
  assert (R : forall x, 0 <= x < Zlength p -> Znth x (map f r) 0 = f (Znth x r 0)).
  { intros; apply map_nth__dsu_merge; lia. }
  assert (Ra : Znth a r 0 = a).
  { destruct (F a Ba) as [_ [_ [_ [_ [H _]]]]]. auto. }
  assert (Rb : Znth b r 0 = b).
  { destruct (F b Bb) as [_ [_ [_ [_ [H _]]]]]. auto. }
  assert (OldPath : forall x y,
    clos_refl_trans Z (fun u v => 0 <= u < Zlength p /\ v = Znth u p 0) x y ->
    clos_refl_trans Z (fun u v => 0 <= u < Zlength q /\ v = Znth u q 0) x y).
  { intros x y Path; induction Path.
    - destruct H as [B ->]. destruct (Z.eq_dec x a) as [E|E].
      + subst x. rewrite Pa. apply rt_refl.
      + apply rt_step. split; [lia|]. rewrite Q by auto.
        destruct (Z.eq_dec x a); congruence.
    - apply rt_refl.
    - eapply rt_trans; eauto. }
  split; [rewrite map_len__dsu_merge; lia|]. intros x Bx.
  assert (Bx' : 0 <= x < Zlength p) by lia.
  destruct (F x Bx') as [Px [Rx [Fix [Stable [Root Path]]]]].
  assert (Fx : 0 <= f (Znth x r 0) < Zlength p).
  { unfold f. destruct (Z.eq_dec (Znth x r 0) a); auto. }
  split.
  { rewrite Q by auto. destruct (Z.eq_dec x a); lia. }
  rewrite R by auto. split; [lia|]. split.
  { rewrite Q by auto. unfold f. destruct (Z.eq_dec (Znth x r 0) a) as [E|E].
    - destruct (Z.eq_dec b a); congruence.
    - destruct (Z.eq_dec (Znth x r 0) a); congruence. }
  split.
  { rewrite Q by auto. destruct (Z.eq_dec x a) as [E|E].
    - subst x. rewrite R by auto. rewrite Rb, Ra.
      unfold f. destruct (Z.eq_dec b a); destruct (Z.eq_dec a a); congruence.
    - rewrite R by auto. rewrite Stable. reflexivity. }
  split.
  { rewrite Q by auto. destruct (Z.eq_dec x a) as [E|E].
    - subst x. congruence.
    - intros H. rewrite (Root H). unfold f. destruct (Z.eq_dec x a); congruence. }
  unfold f. destruct (Z.eq_dec (Znth x r 0) a) as [E|E].
  - eapply rt_trans with a.
    + rewrite <- E. apply OldPath; exact Path.
    + apply rt_step. split; [lia|]. rewrite Q by auto.
      destruct (Z.eq_dec a a); congruence.
  - apply OldPath; exact Path.
Qed.
Lemma merge_relabel__dsu_merge : forall r a b u v,
  0 <= a < Zlength r -> 0 <= b < Zlength r ->
  Znth a r 0 = a -> Znth b r 0 = b ->
  Znth u r 0 = a -> Znth v r 0 = b ->
  PrisonMerge r (map (fun t => if Z.eq_dec t a then b else t) r) (Zlength r) u v.
Proof.
  intros r a b u v Ba Bb Ra Rb Ru Rv.
  unfold PrisonMerge. split; [reflexivity|]. split; [apply map_len__dsu_merge|].
  intros x y Bx By. rewrite !map_nth__dsu_merge by auto. rewrite Ru, Rv.
  destruct (Z.eq_dec (Znth x r 0) a); destruct (Z.eq_dec (Znth y r 0) a); split; intuition congruence.
Qed.
Lemma sized_union__dsu_merge : forall p sz r a b,
  PrisonSized p sz r -> 0 <= a < Zlength p -> 0 <= b < Zlength p ->
  a <> b -> Znth a p 0 = a -> Znth b p 0 = b ->
  Znth a sz 0 <= Znth b sz 0 ->
  PrisonSized (replace_Znth a b p)
    (replace_Znth b (Znth a sz 0 + Znth b sz 0) sz)
    (map (fun t => if Z.eq_dec t a then b else t) r).
Proof.
  intros p sz r a b S Ba Bb Ne Pa Pb Order.
  destruct S as [F [Ls S]]. destruct F as [Lr F].
  assert (Fr : PrisonForest p r) by (split; auto).
  pose proof (forest_union__dsu_merge p r a b Fr Ba Bb Ne Pa Pb) as NewF.
  destruct (S a Ba) as [Sa [Da Ca]]. destruct (S b Bb) as [Sb [Db Cb]].
  specialize (Ca Pa). specialize (Cb Pb).
  pose proof (count_bound__dsu_merge r a b Ne) as Bound.
  assert (SumBound : Znth a sz 0 + Znth b sz 0 <= Zlength p) by lia.
  set (q := replace_Znth a b p).
  set (s := replace_Znth b (Znth a sz 0 + Znth b sz 0) sz).
  assert (Lq : Zlength q = Zlength p) by (unfold q; apply Zlength_replace_Znth).
  assert (Q : forall x, 0 <= x < Zlength p ->
    Znth x q 0 = if Z.eq_dec x a then b else Znth x p 0).
  { intros x B. unfold q. destruct (Z.eq_dec x a); subst.
    - apply Znth_replace_Znth_Same; auto.
    - apply Znth_replace_Znth_Diff; auto. }
  assert (Sz : forall x, 0 <= x < Zlength p ->
    Znth x s 0 = if Z.eq_dec x b then Znth a sz 0 + Znth b sz 0 else Znth x sz 0).
  { intros x B. unfold s. destruct (Z.eq_dec x b); subst.
    - apply Znth_replace_Znth_Same; lia.
    - apply Znth_replace_Znth_Diff; lia. }
  split; [exact NewF|]. split.
  { unfold s. rewrite Zlength_replace_Znth. lia. }
  intros x Bx. assert (B : 0 <= x < Zlength p) by lia.
  destruct (S x B) as [Sx [Dx Cx]].
  destruct (F x B) as [Px [Rx [Fix [Stable [Root Path]]]]].
  split.
  { rewrite Sz by auto. destruct (Z.eq_dec x b); lia. }
  split.
  { rewrite Q by auto. destruct (Z.eq_dec x a) as [E|E].
    - subst x. intros _. rewrite !Sz by auto.
      destruct (Z.eq_dec a b); destruct (Z.eq_dec b b); try congruence; lia.
    - intros Nx. rewrite !Sz by auto.
      destruct (Z.eq_dec x b) as [Xb|Xb]; [subst x; congruence|].
      destruct (Z.eq_dec (Znth x p 0) b) as [Pxb|Pxb]; specialize (Dx Nx).
      + rewrite Pxb in Dx. lia.
      + exact Dx. }
  rewrite Q by auto. destruct (Z.eq_dec x a) as [E|E].
  - subst x. congruence.
  - intros Hx. rewrite Sz by auto.
    rewrite count_relabel__dsu_merge by auto.
    destruct (Z.eq_dec x b) as [Xb|Xb].
    + subst x. lia.
    + destruct (Z.eq_dec x a); [contradiction|]. apply Cx; exact Hx.
Qed.
Lemma merge_sym__dsu_merge : forall r s L u v,
  PrisonMerge r s L u v -> PrisonMerge r s L v u.
Proof.
  intros r s L u v [A [B M]]. split; [exact A|]. split; [exact B|].
  intros x y Bx By. specialize (M x y Bx By). tauto.
Qed.
Lemma classes_initial__class_transition : forall l r w roots n t,
  0 < n -> (forall x, 0 <= x < 2*n -> Znth x roots 0 = x) ->
  PrisonClasses l r w roots n 0 t.
Proof.
  intros l r w roots n t Hn Hid. split.
  - intros x y Hx Hy. rewrite (Hid x Hx), (Hid y Hy). split.
    + intros ->. apply rt_refl.
    + intro H. clear Hx Hy. induction H.
      * destruct H as [i [Hi _]]. lia.
      * reflexivity.
      * congruence.
  - intros x Hx. rewrite Hid, Hid; lia.
Qed.
Lemma literal_bounds__class_transition : forall l r w n k t m,
  0 <= k <= m ->
  (forall i, 0 <= i < m -> (0 <= Znth i l 0 < Znth i r 0) /\ Znth i r 0 < n) ->
  forall x y, PrisonLiteralEdge l r w n k t x y ->
    0 <= x < 2*n /\ 0 <= y < 2*n.
Proof.
  intros l r w n k t m Hk Hend x y [i [Hi [Hw He]]].
  specialize (Hend i ltac:(lia)). destruct Hend as [[Ha Hb] Hc].
  destruct He as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]; lia.
Qed.
Lemma complement_bounds__class_transition : forall n x,
  0 < n -> 0 <= x < 2*n ->
  0 <= (if x <? n then x+n else x-n) < 2*n /\
  (if (if x <? n then x+n else x-n) <? n
   then (if x <? n then x+n else x-n)+n
   else (if x <? n then x+n else x-n)-n) = x.
Proof.
  intros n x Hn Hx.
  repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; lia.
Qed.
Lemma literal_complement__class_transition : forall l r w n k t m,
  0 < n -> 0 <= k <= m ->
  (forall i, 0 <= i < m -> (0 <= Znth i l 0 < Znth i r 0) /\ Znth i r 0 < n) ->
  forall x y, PrisonLiteralEdge l r w n k t x y ->
    PrisonLiteralEdge l r w n k t
      (if x <? n then x+n else x-n) (if y <? n then y+n else y-n).
Proof.
  intros l r w n k t m Hn Hk Hend x y [i [Hi [Hw He]]].
  specialize (Hend i ltac:(lia)). destruct Hend as [[Ha Hb] Hc].
  exists i. split; [exact Hi|]. split; [exact Hw|].
  destruct He as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
    repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
    try lia; intuition lia.
Qed.
Lemma closure_complement__class_transition : forall l r w n k t m,
  0 < n -> 0 <= k <= m ->
  (forall i, 0 <= i < m -> (0 <= Znth i l 0 < Znth i r 0) /\ Znth i r 0 < n) ->
  forall x y, clos_refl_trans Z (PrisonLiteralEdge l r w n k t) x y ->
    0 <= x < 2*n -> 0 <= y < 2*n /\
    clos_refl_trans Z (PrisonLiteralEdge l r w n k t)
      (if x <? n then x+n else x-n) (if y <? n then y+n else y-n).
Proof.
  intros l r w n k t m Hn Hk Hend x y Hxy. induction Hxy; intro Hx.
  - split.
    + eapply literal_bounds__class_transition in H; eauto; tauto.
    + apply rt_step. eapply literal_complement__class_transition; eauto.
  - split; [assumption|apply rt_refl].
  - destruct (IHHxy1 Hx) as [Hy HC1]. destruct (IHHxy2 Hy) as [Hz HC2].
    split; [exact Hz|]. eapply rt_trans; eauto.
Qed.
Lemma closure_map__class_transition : forall (A : Type) (R S : A -> A -> Prop),
  (forall x y, R x y -> S x y) -> forall x y,
  clos_refl_trans A R x y -> clos_refl_trans A S x y.
Proof.
  intros A R S H x y Hxy. induction Hxy.
  - apply rt_step. auto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.
Lemma classes_append_light__class_transition : forall l r w roots n k t,
  Znth k w 0 <= t -> PrisonClasses l r w roots n k t ->
  PrisonClasses l r w roots n (k+1) t.
Proof.
  intros l r w roots n k t Hlight [Hclass Hsafe]. split; [|exact Hsafe].
  intros x y Hx Hy. rewrite (Hclass x y Hx Hy). split;
    apply closure_map__class_transition; intros a b [i [Hi [Hw He]]];
    exists i; repeat split; try assumption; try lia.
  destruct (Z.eq_dec i k); subst; lia.
Qed.
Lemma closure_symmetric__class_transition : forall l r w n k t x y,
  clos_refl_trans Z (PrisonLiteralEdge l r w n k t) x y ->
  clos_refl_trans Z (PrisonLiteralEdge l r w n k t) y x.
Proof.
  intros l r w n k t x y H. induction H.
  - apply rt_step. destruct H as [i [Hi [Hw He]]].
    exists i. split; [exact Hi|]. split; [exact Hw|]. tauto.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.
Lemma merge_preserves__class_transition : forall old new len u v,
  PrisonMerge old new len u v -> forall x y,
  0 <= x < len -> 0 <= y < len ->
  Znth x old 0 = Znth y old 0 -> Znth x new 0 = Znth y new 0.
Proof. intros old new len u v [_ [_ H]] x y Hx Hy He. apply (H x y Hx Hy). auto. Qed.
Lemma merge_link__class_transition : forall old new len u v,
  PrisonMerge old new len u v ->
  0 <= u < len -> 0 <= v < len -> Znth u new 0 = Znth v new 0.
Proof. intros old new len u v [_ [_ H]] Hu Hv. apply (H u v Hu Hv). tauto. Qed.
Lemma merge_closure__class_transition : forall l r w n k t old new u v,
  PrisonMerge old new (2*n) u v ->
  0 <= u < 2*n -> 0 <= v < 2*n ->
  (forall x y, 0 <= x < 2*n -> 0 <= y < 2*n ->
    Znth x old 0 = Znth y old 0 ->
    clos_refl_trans Z (PrisonLiteralEdge l r w n k t) x y) ->
  clos_refl_trans Z (PrisonLiteralEdge l r w n k t) u v ->
  forall x y, 0 <= x < 2*n -> 0 <= y < 2*n ->
    Znth x new 0 = Znth y new 0 ->
    clos_refl_trans Z (PrisonLiteralEdge l r w n k t) x y.
Proof.
  intros l r w n k t old new u v [_ [_ Hmerge]] Hu Hv Hold Hlink x y Hx Hy He.
  apply Hmerge in He; [|exact Hx|exact Hy].
  destruct He as [He|[[Hxu Hyv]|[Hxv Hyu]]].
  - auto.
  - eapply rt_trans with (y:=u); [apply Hold; assumption|].
    eapply rt_trans with (y:=v); [exact Hlink|].
    apply closure_symmetric__class_transition. apply Hold; assumption.
  - eapply rt_trans with (y:=v); [apply Hold; assumption|].
    eapply rt_trans with (y:=u); [apply closure_symmetric__class_transition; exact Hlink|].
    apply closure_symmetric__class_transition. apply Hold; assumption.
Qed.
Lemma classes_complement__class_transition : forall l r w roots n k t m,
  0 < n -> 0 <= k <= m ->
  (forall i, 0 <= i < m -> (0 <= Znth i l 0 < Znth i r 0) /\ Znth i r 0 < n) ->
  PrisonClasses l r w roots n k t ->
  forall x y, 0 <= x < 2*n -> 0 <= y < 2*n ->
    Znth x roots 0 = Znth y roots 0 ->
    Znth (if x <? n then x+n else x-n) roots 0 =
    Znth (if y <? n then y+n else y-n) roots 0.
Proof.
  intros l r w roots n k t m Hn Hk Hend [HC HS] x y Hx Hy He.
  apply (HC x y Hx Hy) in He.
  pose proof (closure_complement__class_transition l r w n k t m Hn Hk Hend x y He Hx) as [_ Hcomp].
  apply HC; try apply complement_bounds__class_transition; auto.
Qed.
Lemma paired_merge_safe__class_transition : forall (f g h c : Z -> Z) (D : Z -> Prop) u v,
  D u -> D v -> (forall x, D x -> D (c x)) ->
  (forall x, D x -> c (c x) = x) ->
  (forall x, D x -> f x <> f (c x)) ->
  (forall x y, D x -> D y -> f x = f y -> f (c x) = f (c y)) ->
  f u <> f v ->
  (forall x y, D x -> D y -> g x = g y <-> f x = f y \/
    (f x = f u /\ f y = f (c v)) \/ (f x = f (c v) /\ f y = f u)) ->
  (forall x y, D x -> D y -> h x = h y <-> g x = g y \/
    (g x = g (c u) /\ g y = g v) \/ (g x = g v /\ g y = g (c u))) ->
  forall x, D x -> h x <> h (c x).
Proof.
  intros f g h c D u v Hdu Hdv Hdc Hinv Hsafe Hcomp Huv Hg Hh x Hdx He.
  pose proof (Hsafe x Hdx) as Hx. pose proof (Hsafe u Hdu) as Hu. pose proof (Hsafe v Hdv) as Hv.
  pose proof (Hcomp x u Hdx Hdu) as Hxu. pose proof (Hcomp x v Hdx Hdv) as Hxv.
  pose proof (Hcomp x (c u) Hdx (Hdc u Hdu)) as Hxcu. pose proof (Hcomp x (c v) Hdx (Hdc v Hdv)) as Hxcv.
  pose proof (Hcomp (c x) u (Hdc x Hdx) Hdu) as Hcxu. pose proof (Hcomp (c x) v (Hdc x Hdx) Hdv) as Hcxv.
  pose proof (Hcomp (c x) (c u) (Hdc x Hdx) (Hdc u Hdu)) as Hcxcu. pose proof (Hcomp (c x) (c v) (Hdc x Hdx) (Hdc v Hdv)) as Hcxcv.
  pose proof (Hcomp u v Hdu Hdv) as Huvc. pose proof (Hcomp u (c v) Hdu (Hdc v Hdv)) as Hucv.
  pose proof (Hcomp (c u) v (Hdc u Hdu) Hdv) as Hcuv. pose proof (Hcomp (c u) (c v) (Hdc u Hdu) (Hdc v Hdv)) as Hcucv.
  repeat rewrite Hinv in * by auto.
  apply (Hh x (c x) Hdx (Hdc x Hdx)) in He.
  repeat match goal with
  | H : _ \/ _ |- _ => destruct H as [H|H]
  | H : _ /\ _ |- _ => destruct H
  | H : g ?a = g ?b |- _ => apply (Hg a b ltac:(auto) ltac:(auto)) in H
  end; intuition congruence.
Qed.
Lemma closure_roots__class_transition : forall (R : Z -> Z -> Prop) roots len,
  (forall x y, R x y -> 0 <= x < len /\ 0 <= y < len) ->
  (forall x y, R x y -> Znth x roots 0 = Znth y roots 0) ->
  forall x y, clos_refl_trans Z R x y ->
    0 <= x < len -> 0 <= y < len /\ Znth x roots 0 = Znth y roots 0.
Proof.
  intros R roots len Hb He x y H. induction H; intro Hx.
  - split; [apply (Hb x y H)|apply He; exact H].
  - split; auto.
  - destruct (IHclos_refl_trans1 Hx) as [Hy Hxy].
    destruct (IHclos_refl_trans2 Hy) as [Hz Hyz]. split; [exact Hz|congruence].
Qed.
Lemma classes_append_heavy__class_transition : forall l r w old mid new n k t m,
  0 < n -> 0 <= k < m ->
  (forall i, 0 <= i < m -> (0 <= Znth i l 0 < Znth i r 0) /\ Znth i r 0 < n) ->
  t < Znth k w 0 ->
  PrisonClasses l r w old n k t ->
  Znth (Znth k l 0) old 0 <> Znth (Znth k r 0) old 0 ->
  PrisonMerge old mid (2*n) (Znth k l 0) (Znth k r 0+n) ->
  PrisonMerge mid new (2*n) (Znth k l 0+n) (Znth k r 0) ->
  PrisonClasses l r w new n (k+1) t.
Proof.
  intros l r w old mid new n k t m Hn Hk Hend Hw HC Hneq HM1 HM2.
  pose proof (Hend k Hk) as [[Hu Huv] Hv].
  set (u := Znth k l 0) in *. set (v := Znth k r 0) in *.
  assert (Bu : 0 <= u < 2*n) by lia.
  assert (Bv : 0 <= v < 2*n) by lia.
  assert (Bun : 0 <= u+n < 2*n) by lia.
  assert (Bvn : 0 <= v+n < 2*n) by lia.
  assert (Hold : forall x y, 0 <= x < 2*n -> 0 <= y < 2*n ->
    Znth x old 0 = Znth y old 0 ->
    clos_refl_trans Z (PrisonLiteralEdge l r w n (k+1) t) x y).
  { intros x y Hx Hy He. apply (proj1 HC x y Hx Hy) in He.
    eapply closure_map__class_transition; [|exact He].
    intros a b [i [Hi [Hwi Hei]]]. exists i. split; [lia|auto]. }
  assert (EL1 : clos_refl_trans Z (PrisonLiteralEdge l r w n (k+1) t) u (v+n)).
  { apply rt_step. exists k. split; [lia|]. split; [exact Hw|]. left. auto. }
  assert (EL2 : clos_refl_trans Z (PrisonLiteralEdge l r w n (k+1) t) (u+n) v).
  { apply rt_step. exists k. split; [lia|]. split; [exact Hw|]. right. right. left. auto. }
  pose proof (merge_closure__class_transition l r w n (k+1) t old mid u (v+n) HM1 Bu Bvn Hold EL1) as Hmid.
  pose proof (merge_closure__class_transition l r w n (k+1) t mid new (u+n) v HM2 Bun Bv Hmid EL2) as Hnew.
  assert (HE1 : Znth u new 0 = Znth (v+n) new 0).
  { eapply merge_preserves__class_transition; [exact HM2|exact Bu|exact Bvn|].
    eapply merge_link__class_transition; eauto. }
  assert (HE2 : Znth (u+n) new 0 = Znth v new 0).
  { eapply merge_link__class_transition; eauto. }
  split.
  - intros x y Hx Hy. split; [apply Hnew; assumption|]. intro Hxy.
    assert (HB : forall a b, PrisonLiteralEdge l r w n (k+1) t a b ->
      0 <= a < 2*n /\ 0 <= b < 2*n).
    { intros a b He. eapply literal_bounds__class_transition; eauto; lia. }
    assert (HE : forall a b, PrisonLiteralEdge l r w n (k+1) t a b ->
      Znth a new 0 = Znth b new 0).
    { intros a b [i [Hi [Hwi Hei]]].
      destruct (Z.eq_dec i k) as [->|Hik].
      * fold u v in Hei. destruct Hei as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]; congruence.
      * assert (Hiold : 0 <= i < k) by lia.
        assert (Eold : PrisonLiteralEdge l r w n k t a b) by (exists i; auto).
        pose proof (literal_bounds__class_transition l r w n k t m ltac:(lia) Hend a b Eold) as [Ba Bb].
        eapply merge_preserves__class_transition; [exact HM2|exact Ba|exact Bb|].
        eapply merge_preserves__class_transition; [exact HM1|exact Ba|exact Bb|].
        apply (proj1 HC a b Ba Bb). apply rt_step. exact Eold. }
    exact (proj2 (closure_roots__class_transition (PrisonLiteralEdge l r w n (k+1) t) new (2*n) HB HE x y Hxy Hx)).
  - intros x Hx.
    set (c := fun z : Z => if z <? n then z+n else z-n).
    assert (Cbound : forall z, 0 <= z < 2*n -> 0 <= c z < 2*n).
    { intros z Hz. unfold c. apply complement_bounds__class_transition; assumption. }
    assert (Cinv : forall z, 0 <= z < 2*n -> c (c z) = z).
    { intros z Hz. unfold c. apply complement_bounds__class_transition; assumption. }
    assert (Cu : c u = u+n) by (unfold c; destruct (Z.ltb_spec u n); lia).
    assert (Cv : c v = v+n) by (unfold c; destruct (Z.ltb_spec v n); lia).
    assert (Csafe : forall z, 0 <= z < 2*n -> Znth z old 0 <> Znth (c z) old 0).
    { intros z Hz. unfold c. destruct (Z.ltb_spec z n).
      - apply (proj2 HC). lia.
      - replace z with ((z-n)+n) at 1 by lia.
        pose proof (proj2 HC (z-n) ltac:(lia)). congruence. }
    assert (Ccomp : forall a b, 0 <= a < 2*n -> 0 <= b < 2*n ->
      Znth a old 0 = Znth b old 0 -> Znth (c a) old 0 = Znth (c b) old 0).
    { intros a b Ba Bb He. unfold c. eapply classes_complement__class_transition; eauto; lia. }
    assert (Hsafe : Znth x new 0 <> Znth (c x) new 0).
    { eapply (paired_merge_safe__class_transition
        (fun z => Znth z old 0) (fun z => Znth z mid 0) (fun z => Znth z new 0)
        c (fun z => 0 <= z < 2*n) u v); eauto.
      - intros a b Ba Bb. rewrite Cv. exact (proj2 (proj2 HM1) a b Ba Bb).
      - intros a b Ba Bb. rewrite Cu. exact (proj2 (proj2 HM2) a b Ba Bb).
      - lia. }
    assert (Cx : c x = x+n) by (unfold c; destruct (Z.ltb_spec x n); lia).
    rewrite Cx in Hsafe. exact Hsafe.
Qed.
Lemma boolean_list__feasibility_result (n : Z) (f : Z -> bool) :
  0 <= n -> exists color : list bool, Zlength color = n /\
    forall x, 0 <= x < n -> Znth x color false = f x.
Proof.
  intro Hn. exists (map f (Zseq 0 (Z.to_nat n))). split.
  - rewrite Zlength_correct, length_map, Zseq_length, Z2Nat.id; lia.
  - intros x Hx. unfold Znth.
    rewrite (map_nth_len Z bool f _ _ false 0).
    + rewrite Zseq_nth; [rewrite Z2Nat.id by lia; reflexivity | lia].
    + rewrite Zseq_length. lia.
Qed.
Lemma classes_feasible__feasibility_result (l r w roots : list Z) n m t :
  0 < n -> Zlength w = m ->
  (forall i, 0 <= i < m -> (0 <= Znth i l 0 < Znth i r 0) /\ Znth i r 0 < n) ->
  PrisonClasses l r w roots n m t -> PrisonFeasible l r w n t.
Proof.
  intros Hn Hw Hb [Hclasses Hconsistent].
  destruct (boolean_list__feasibility_result n
    (fun x => Z.ltb (Znth x roots 0) (Znth (x+n) roots 0)))
    as [color [Hlen Hcolor]]; [lia|].
  exists color. split; [exact Hlen|]. intros i Hi Hheavy.
  assert (Him : 0 <= i < m) by lia.
  specialize (Hb i Him).
  destruct Hb as [[Hleft Hlr] Hright].
  rewrite !Hcolor by lia.
  assert (Hcross1 : Znth (Znth i l 0) roots 0 = Znth (Znth i r 0+n) roots 0).
  { apply (proj2 (Hclasses (Znth i l 0) (Znth i r 0+n) ltac:(lia) ltac:(lia))).
    apply rt_step. exists i. split; [exact Him|]. split; [exact Hheavy|]. left. auto. }
  assert (Hcross2 : Znth (Znth i l 0+n) roots 0 = Znth (Znth i r 0) roots 0).
  { apply (proj2 (Hclasses (Znth i l 0+n) (Znth i r 0) ltac:(lia) ltac:(lia))).
    apply rt_step. exists i. split; [exact Him|]. split; [exact Hheavy|]. right. right. left. auto. }
  specialize (Hconsistent (Znth i l 0) ltac:(lia)).
  rewrite <- Hcross1, <- Hcross2.
  destruct (Z.ltb_spec (Znth (Znth i l 0) roots 0)
    (Znth (Znth i l 0+n) roots 0));
  destruct (Z.ltb_spec (Znth (Znth i l 0+n) roots 0)
    (Znth (Znth i l 0) roots 0)); congruence || lia.
Qed.
Lemma literal_closure_color__feasibility_result (l r w : list Z) n prefix t
    (color : list bool) :
  0 < n -> 0 <= prefix <= Zlength w ->
  (forall i, 0 <= i < Zlength w -> (0 <= Znth i l 0 < Znth i r 0) /\ Znth i r 0 < n) ->
  (forall i, 0 <= i < Zlength w -> t < Znth i w 0 ->
    Znth (Znth i l 0) color false <> Znth (Znth i r 0) color false) ->
  forall x y, clos_refl_trans Z (PrisonLiteralEdge l r w n prefix t) x y ->
    (if Z.ltb x n then Znth x color false else negb (Znth (x-n) color false)) =
    (if Z.ltb y n then Znth y color false else negb (Znth (y-n) color false)).
Proof.
  intros Hn Hp Hb Hcolor x y Hpath. induction Hpath.
  - destruct H as [i [Hi [Hheavy Hcases]]].
    assert (Hiw : 0 <= i < Zlength w) by lia.
    pose proof (Hb i Hiw) as [[Hl Hlr] Hr].
    pose proof (Hcolor i Hiw Hheavy) as Hdiff.
    assert (Hltl : Z.ltb (Znth i l 0) n = true) by (apply Z.ltb_lt; lia).
    assert (Hltr : Z.ltb (Znth i r 0) n = true) by (apply Z.ltb_lt; lia).
    assert (Hltln : Z.ltb (Znth i l 0+n) n = false) by (apply Z.ltb_ge; lia).
    assert (Hltrn : Z.ltb (Znth i r 0+n) n = false) by (apply Z.ltb_ge; lia).
    destruct Hcases as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
    rewrite ?Hltl, ?Hltr, ?Hltln, ?Hltrn;
    replace (Znth i l 0+n-n) with (Znth i l 0) by lia;
    replace (Znth i r 0+n-n) with (Znth i r 0) by lia;
    destruct (Znth (Znth i l 0) color false), (Znth (Znth i r 0) color false); simpl in *; congruence.
  - reflexivity.
  - congruence.
Qed.
Lemma equal_roots_infeasible__feasibility_result (l r w roots : list Z) n m t edge :
  0 < n -> Zlength w = m -> 0 <= edge < m ->
  (forall i, 0 <= i < m -> (0 <= Znth i l 0 < Znth i r 0) /\ Znth i r 0 < n) ->
  PrisonClasses l r w roots n edge t ->
  Znth (Znth edge l 0) roots 0 = Znth (Znth edge r 0) roots 0 ->
  t < Znth edge w 0 -> ~ PrisonFeasible l r w n t.
Proof.
  intros Hn Hw Hedge Hb [Hclasses Hconsistent] Hequal Hheavy [color [Hlen Hcolor]].
  pose proof (Hb edge Hedge) as [[Hl Hlr] Hr].
  assert (Hpath : clos_refl_trans Z (PrisonLiteralEdge l r w n edge t)
    (Znth edge l 0) (Znth edge r 0)).
  { apply (proj1 (Hclasses (Znth edge l 0) (Znth edge r 0) ltac:(lia) ltac:(lia))).
    exact Hequal. }
  pose proof (literal_closure_color__feasibility_result l r w n edge t color
    Hn ltac:(lia) ltac:(intros i Hi; apply Hb; lia) Hcolor _ _ Hpath) as Heq.
  assert (Hll : Z.ltb (Znth edge l 0) n = true) by (apply Z.ltb_lt; lia).
  assert (Hrr : Z.ltb (Znth edge r 0) n = true) by (apply Z.ltb_lt; lia).
  rewrite Hll, Hrr in Heq.
  apply (Hcolor edge ltac:(lia) Hheavy). exact Heq.
Qed.
Lemma finite_max_bound__minimax_result : forall (k : nat)
    (P : Z -> Prop) (f : Z -> Z),
  (forall i, {P i} + {~ P i}) ->
  exists a, 0 <= a /\
    (forall i, 0 <= i < Z.of_nat k -> P i -> f i <= a) /\
    (a = 0 \/ exists i, 0 <= i < Z.of_nat k /\ P i /\ f i = a).
Proof.
  induction k as [|k IH]; intros P f Hdec.
  - exists 0. simpl. split; [lia|]. split.
    + intros; lia.
    + left; reflexivity.
  - destruct (IH P f Hdec) as [a [Ha [Hall Hatt]]].
    destruct (Hdec (Z.of_nat k)) as [HP|HNP].
    + destruct (Z_lt_ge_dec a (f (Z.of_nat k))) as [Hlt|Hge].
      * exists (f (Z.of_nat k)). split; [lia|]. split.
        -- intros i Hi HiP. rewrite Nat2Z.inj_succ in Hi.
           destruct (Z.eq_dec i (Z.of_nat k)); subst; [lia|].
           specialize (Hall i ltac:(lia) HiP). lia.
        -- right. exists (Z.of_nat k). rewrite Nat2Z.inj_succ.
           repeat split; auto; lia.
      * exists a. split; [exact Ha|]. split.
        -- intros i Hi HiP. rewrite Nat2Z.inj_succ in Hi.
           destruct (Z.eq_dec i (Z.of_nat k)); subst; [lia|].
           apply Hall; auto; lia.
        -- destruct Hatt as [Hz|[i [Hi [HiP Heq]]]]; [left; exact Hz|].
           right. exists i. rewrite Nat2Z.inj_succ. repeat split; auto; lia.
    + exists a. split; [exact Ha|]. split.
      * intros i Hi HiP. rewrite Nat2Z.inj_succ in Hi.
        destruct (Z.eq_dec i (Z.of_nat k)); subst; [contradiction|].
        apply Hall; auto; lia.
      * destruct Hatt as [Hz|[i [Hi [HiP Heq]]]]; [left; exact Hz|].
        right. exists i. rewrite Nat2Z.inj_succ. repeat split; auto; lia.
Qed.
Lemma impact_exists_threshold__minimax_result : forall left right weight color,
  exists a, PrisonImpact left right weight color a /\ 0 <= a /\
    forall t, 0 <= t ->
      ((forall i, 0 <= i < Zlength weight -> t < Znth i weight 0 ->
        Znth (Znth i left 0) color false <>
        Znth (Znth i right 0) color false) <-> a <= t).
Proof.
  intros left right weight color.
  destruct (finite_max_bound__minimax_result (Z.to_nat (Zlength weight))
    (fun i => Znth (Znth i left 0) color false =
              Znth (Znth i right 0) color false)
    (fun i => Znth i weight 0)
    (fun i => Bool.bool_dec _ _)) as [a [Ha [Hall Hatt]]].
  rewrite Z2Nat.id in Hall, Hatt by apply Zlength_nonneg.
  exists a. split.
  - unfold PrisonImpact, max_value_of_subset_with_default.
    destruct Hatt as [Hz|[i [Hi [HP Heq]]]].
    + right. subst a. split; [|reflexivity]. intros j [Hj HjP].
      apply Hall; assumption.
    + left. split; [|exact Ha]. exists i. split; [|exact Heq].
      split; [split; assumption|]. intros j [Hj HjP].
      rewrite Heq. apply Hall; assumption.
  - split; [exact Ha|]. intros t Ht. split.
    + intros Hfeas. destruct Hatt as [Hz|[i [Hi [HP Heq]]]]; [lia|].
      destruct (Z_le_gt_dec a t); [assumption|].
      exfalso. apply (Hfeas i Hi); [lia|exact HP].
    + intros Hat i Hi Hheavy HP.
      specialize (Hall i Hi HP). lia.
Qed.
Lemma impact_nonneg_feasible__minimax_result : forall left right weight color a,
  PrisonImpact left right weight color a ->
  0 <= a /\ forall i, 0 <= i < Zlength weight -> a < Znth i weight 0 ->
    Znth (Znth i left 0) color false <> Znth (Znth i right 0) color false.
Proof.
  intros left right weight color a H.
  unfold PrisonImpact, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset in H.
  destruct H as [[[i [[Hi Hall] Heq]] Ha]|[Hall Heq]].
  - split; [exact Ha|]. intros j Hj Hheavy HP.
    specialize (Hall j (conj Hj HP)). cbn in Hall. lia.
  - split; [lia|]. intros j Hj Hheavy HP.
    specialize (Hall j (conj Hj HP)). cbn in Hall. lia.
Qed.
Lemma least_feasible_optimum__minimax_result : forall left right weight n q,
  0 <= n -> 0 <= q -> PrisonFeasible left right weight n q ->
  (forall t, 0 <= t < q -> ~ PrisonFeasible left right weight n t) ->
  PrisonOptimum left right weight n q.
Proof.
  intros left right weight n q Hn Hq [color [Hlen Hfeas]] Hmin.
  destruct (impact_exists_threshold__minimax_result left right weight color)
    as [a [Himpact [Ha Hequiv]]].
  assert (Haq : a <= q) by (apply (proj1 (Hequiv q Hq)); exact Hfeas).
  assert (Heq : a = q).
  { destruct (Z.eq_dec a q); [assumption|]. exfalso.
    apply (Hmin a ltac:(lia)). exists color. split; [exact Hlen|].
    apply (proj2 (Hequiv a Ha)). lia. }
  subst a. unfold PrisonOptimum, min_value_of_subset.
  exists q. split; [|reflexivity]. split.
  - exists color. auto.
  - intros b [other [Hotherlen Hother]]. cbn.
    destruct (impact_nonneg_feasible__minimax_result left right weight other b Hother)
      as [Hb Hbf].
    destruct (Z_le_gt_dec q b); [assumption|]. exfalso.
    apply (Hmin b ltac:(lia)). exists other. auto.
Qed.
Lemma initialized_sized__dsu_initialize : forall p s L,
  1 <= L -> Zlength p = L -> Zlength s = L ->
  (forall x, 0 <= x < L -> Znth x p 0 = x /\ Znth x s 0 = 1) ->
  PrisonSized p s p.
Proof.
  intros p s L HL Hp Hs Hid.
  assert (Hnth : forall i, (i < length p)%nat -> nth i p 0 = Z.of_nat i).
  { intros i Hi. specialize (Hid (Z.of_nat i)).
    assert (Hb : 0 <= Z.of_nat i < L) by (rewrite Zlength_correct in Hp; lia).
    destruct (Hid Hb) as [H _].
    unfold Znth in H. rewrite Nat2Z.id in H.
    exact H. }
  assert (Hnd : NoDup p).
  { apply (proj2 (@NoDup_nth Z p 0)). intros i j Hi Hj E.
    rewrite (Hnth i Hi), (Hnth j Hj) in E. lia. }
  assert (Hfilter : forall x, 0 <= x < L -> Zlength (filter (Z.eqb x) p) = 1).
  { intros x Hx.
    assert (Hin : In x p).
    { replace x with (nth (Z.to_nat x) p 0).
      - apply nth_In. rewrite Zlength_correct in Hp. lia.
      - rewrite Hnth; [lia|rewrite Zlength_correct in Hp; lia]. }
    assert (Hfi : In x (filter (Z.eqb x) p)).
    { apply filter_In. split; [exact Hin|apply Z.eqb_refl]. }
    assert (Hall : forall y, In y (filter (Z.eqb x) p) -> y = x).
    { intros y Hy. apply filter_In in Hy. destruct Hy as [_ Hy].
      apply Z.eqb_eq in Hy. lia. }
    pose proof (@NoDup_filter Z (Z.eqb x) p Hnd) as Hnf.
    destruct (filter (Z.eqb x) p) as [|a t] eqn:E; [contradiction|].
    assert (a=x) by (apply Hall; left; reflexivity). subst a.
    destruct t as [|b t].
    - reflexivity.
    - assert (b=x) by (apply Hall; right; left; reflexivity). subst b.
      inversion Hnf. exfalso. apply H1. left. reflexivity. }
  unfold PrisonSized, PrisonForest.
  split.
  - split; [reflexivity|]. intros x Hx.
    assert (Hb : 0 <= x < L) by lia.
    destruct (Hid x Hb) as [Hpx Hsx]. rewrite Hpx.
    repeat split; try lia; try reflexivity. apply rt_refl.
  - split; [lia|]. intros x Hx.
    assert (Hb : 0 <= x < L) by lia.
    destruct (Hid x Hb) as [Hpx Hsx].
    rewrite Hpx, Hsx. split; [lia|]. split; [tauto|].
    intros _. symmetry. apply Hfilter. exact Hb.
Qed.
Lemma forest_reach_stable__dsu_find : forall p r x y,
  PrisonForest p r ->
  clos_refl_trans Z (fun u v => 0 <= u < Zlength p /\ v = Znth u p 0) x y ->
  Znth x r 0 = Znth y r 0.
Proof.
  intros p r x y [_ HF] HR. induction HR.
  - destruct H as [HB ->]. specialize (HF x HB). intuition congruence.
  - reflexivity.
  - congruence.
Qed.
Lemma forest_unique__dsu_find : forall p r s,
  PrisonForest p r -> PrisonForest p s -> r = s.
Proof.
  intros p r s Hr Hs.
  destruct Hr as [Lr Fr]. destruct Hs as [Ls Fs].
  apply (proj2 (list_eq_ext r s 0)). split; [lia|].
  intros x Hx.
  specialize (Fr x ltac:(lia)).
  destruct Fr as [Hp [Hrb [Hfix [Harc [Hid Hreach]]]]].
  pose proof (forest_reach_stable__dsu_find p s x (Znth x r 0)
    (conj Ls Fs) Hreach) as Heq.
  specialize (Fs (Znth x r 0) Hrb).
  destruct Fs as [_ [_ [_ [_ [Hend _]]]]].
  specialize (Hend Hfix). congruence.
Qed.
