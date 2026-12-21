From Stdlib Require Export ZArith List Lia.
From AUXLib Require Export ListLib.
From MaxMinLib Require Export MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(* A mathematical closed axis-aligned rectangle is ((left,right),(bottom,top)). *)
Definition RectangleArea (r : (Z*Z)*(Z*Z)) : Z :=
  (snd (fst r)-fst (fst r)) * (snd (snd r)-fst (snd r)).
Definition ClosedSeparated (r s : (Z*Z)*(Z*Z)) : Prop :=
  snd (fst r) < fst (fst s) \/ snd (fst s) < fst (fst r) \/
  snd (snd r) < fst (snd s) \/ snd (snd s) < fst (snd r).
(* Covers use at most k nonempty slots. Extra zero-area rectangles can be
   placed outside all these rectangles if exactly k geometric objects are requested. *)
Definition RectangleCover (xs ys : list Z) (k : Z)
    (rects : list ((Z*Z)*(Z*Z))) : Prop :=
  Zlength rects <= k /\
  Forall (fun r => fst (fst r) <= snd (fst r) /\
                   fst (snd r) <= snd (snd r)) rects /\
  (forall i j, 0 <= i < j -> j < Zlength rects ->
    ClosedSeparated (Znth i rects ((0,0),(0,0)))
                    (Znth j rects ((0,0),(0,0)))) /\
  (forall i, 0 <= i < Zlength xs -> exists r,
    In r rects /\ fst (fst r) <= Znth i xs 0 <= snd (fst r) /\
    fst (snd r) <= Znth i ys 0 <= snd (snd r)).
Definition MinimumRectangleCoverArea (xs ys : list Z) (k out : Z) : Prop :=
  min_value_of_subset Z.le (RectangleCover xs ys k)
    (fun rects => AUXLib.ListLib.sum (map RectangleArea rects)) out.

(* Extrema of the selected coordinate values in a labelled point prefix.
   The external 501/-1 sentinel gives a total interface also for an empty group. *)
Definition GroupBound (coords labels : list Z) (len group lower out : Z) : Prop :=
  if Z.eq_dec lower 0 then
    max_value_of_subset Z.le
      (fun v => v = -1 \/ exists i, 0 <= i < len /\
        Znth i labels 0 = group /\ v = Znth i coords 0) (fun v => v) out
  else
    min_value_of_subset Z.le
      (fun v => v = 501 \/ exists i, 0 <= i < len /\
        Znth i labels 0 = group /\ v = Znth i coords 0) (fun v => v) out.
(* A group contributes its bounding-box area, with zero for an empty group. *)
Definition GroupArea (xs ys labels : list Z) (len group area : Z) : Prop :=
  exists lx rx ly ty,
    GroupBound xs labels len group 1 lx /\
    GroupBound xs labels len group 0 rx /\
    GroupBound ys labels len group 1 ly /\
    GroupBound ys labels len group 0 ty /\
    ((lx > rx /\ area = 0) \/ (lx <= rx /\ area = (rx-lx)*(ty-ly))).
(* Pairwise separation of two possibly empty point groups. *)
Definition GroupSeparated (xs ys labels : list Z) (len g h : Z) : Prop :=
  exists lx rx ly ty hlx hrx hby hty,
    GroupBound xs labels len g 1 lx /\ GroupBound xs labels len g 0 rx /\
    GroupBound ys labels len g 1 ly /\ GroupBound ys labels len g 0 ty /\
    GroupBound xs labels len h 1 hlx /\ GroupBound xs labels len h 0 hrx /\
    GroupBound ys labels len h 1 hby /\ GroupBound ys labels len h 0 hty /\
    (lx > rx \/ hlx > hrx \/ ClosedSeparated ((lx,rx),(ly,ty)) ((hlx,hrx),(hby,hty))).
(* Sum of bounding-box areas of the first groups slots, independent of the
   remaining labels or of how the group extrema were obtained. *)
Definition GroupsArea (xs ys labels : list Z) (len groups area : Z) : Prop :=
  exists areas : list Z, Zlength areas = groups /\
    (forall g, 0 <= g < groups -> GroupArea xs ys labels len g (Znth g areas 0)) /\
    area = AUXLib.ListLib.sum areas.
(* The scalar evaluation of a complete or partial assignment. Intersecting
   closed boxes are represented ly 250001; otherwise the true area is returned. *)
Definition AssignmentEvaluation (xs ys labels : list Z) (len k out : Z) : Prop :=
  (out = 250001 /\ exists g h, 0 <= h < g /\ g < k /\
    ~GroupSeparated xs ys labels len g h) \/
  (GroupsArea xs ys labels len k out /\
    forall g h, 0 <= h < g -> g < k -> GroupSeparated xs ys labels len g h).
(* A capped minimum over all full point labellings extending the fixed prefix.
   limit restricts the next point to already-considered group numbers; for a
   full prefix there is no next point. No recursive evaluator occurs here. *)
Definition AssignmentMinimum (xs ys labels : list Z)
    (pos k limit cap out : Z) : Prop :=
  min_value_of_subset Z.le
    (fun cost => cost = cap \/ exists complete : list Z,
      Zlength complete = Zlength xs /\
      Forall (fun g => 0 <= g < k) complete /\
      sublist 0 pos complete = sublist 0 pos labels /\
      (pos = Zlength xs \/ Znth pos complete 0 < limit) /\
      AssignmentEvaluation xs ys complete (Zlength xs) k cost /\ cost < cap)
    (fun cost => cost) out.


Lemma minimum_identity__geometry : forall (P:Z->Prop) out,
  min_value_of_subset Z.le P (fun v=>v) out <->
  P out /\ forall v, P v -> out <= v.
Proof.
  intros P out. unfold min_value_of_subset, min_object_of_subset.
  split.
  - intros (v&[HP Hle]&Heq). subst; auto.
  - intros [HP Hle]. exists out; auto.
Qed.
Lemma maximum_identity__geometry : forall (P:Z->Prop) out,
  max_value_of_subset Z.le P (fun v=>v) out <->
  P out /\ forall v, P v -> v <= out.
Proof.
  intros P out. unfold max_value_of_subset, max_object_of_subset.
  split.
  - intros (v&[HP Hle]&Heq). subst; auto.
  - intros [HP Hle]. exists out; auto.
Qed.
Lemma finite_extrema__geometry : forall vals d,
  (exists lo, min_value_of_subset Z.le (fun v=>v=d \/ In v vals) (fun v=>v) lo) /\
  (exists hi, max_value_of_subset Z.le (fun v=>v=d \/ In v vals) (fun v=>v) hi).
Proof.
  induction vals as [|x xs IH]; intros d; simpl.
  - split; exists d; [apply minimum_identity__geometry | apply maximum_identity__geometry];
      split; [auto|intros; intuition lia|auto|intros; intuition lia].
  - destruct (IH d) as [[lo Hlo] [hi Hhi]].
    apply minimum_identity__geometry in Hlo. apply maximum_identity__geometry in Hhi.
    destruct Hlo as [Hlo Hlol]; destruct Hhi as [Hhi Hhil]. split.
    + destruct (Z_le_dec x lo).
      * exists x. apply minimum_identity__geometry. split; [auto|].
        intros v Hv. assert (lo<=v \/ v=x) by (destruct Hv as [Hv|[Hv|Hv]]; [left; apply Hlol; auto|right; lia|left; apply Hlol; auto]); lia.
      * exists lo. apply minimum_identity__geometry. split; [intuition|].
        intros v Hv. assert (lo<=v \/ v=x) by (destruct Hv as [Hv|[Hv|Hv]]; [left; apply Hlol; auto|right; lia|left; apply Hlol; auto]); lia.
    + destruct (Z_le_dec hi x).
      * exists x. apply maximum_identity__geometry. split; [auto|].
        intros v Hv. assert (v<=hi \/ v=x) by (destruct Hv as [Hv|[Hv|Hv]]; [left; apply Hhil; auto|right; lia|left; apply Hhil; auto]); lia.
      * exists hi. apply maximum_identity__geometry. split; [intuition|].
        intros v Hv. assert (v<=hi \/ v=x) by (destruct Hv as [Hv|[Hv|Hv]]; [left; apply Hhil; auto|right; lia|left; apply Hhil; auto]); lia.
Qed.
Lemma selected_values__geometry : forall coords labels len group,
  0<=len -> exists vals:list Z, forall v,
  In v vals <-> exists i, 0<=i<len /\ Znth i labels 0=group /\ v=Znth i coords 0.
Proof.
  intros coords labels len group Hlen.
  exists (map (fun j=>Znth (Z.of_nat j) coords 0)
    (filter (fun j=>Z.eqb (Znth (Z.of_nat j) labels 0) group)
      (seq 0 (Z.to_nat len)))).
  intros v. rewrite in_map_iff. split.
  - intros (j&<-&Hj). apply filter_In in Hj. destruct Hj as [Hj Heq].
    apply in_seq in Hj. apply Z.eqb_eq in Heq.
    exists (Z.of_nat j). repeat split; try lia; assumption.
  - intros (i&Hi&Htag&->). exists (Z.to_nat i).
    rewrite Z2Nat.id by lia. split; [reflexivity|].
    apply filter_In. split.
    + apply in_seq. lia.
    + rewrite Z2Nat.id by lia. apply Z.eqb_eq. exact Htag.
Qed.
Lemma group_extrema__geometry : forall coords labels len group,
  0<=len -> exists lo hi,
  GroupBound coords labels len group 1 lo /\ GroupBound coords labels len group 0 hi.
Proof.
  intros coords labels len group Hlen.
  destruct (selected_values__geometry coords labels len group Hlen) as [vals Hvals].
  destruct (finite_extrema__geometry vals 501) as [[lo Hlo] _].
  destruct (finite_extrema__geometry vals (-1)) as [_ [hi Hhi]].
  exists lo,hi. unfold GroupBound. destruct (Z.eq_dec 1 0); [lia|].
  destruct (Z.eq_dec 0 0); [|lia].
  apply minimum_identity__geometry in Hlo. apply maximum_identity__geometry in Hhi.
  split.
  - apply minimum_identity__geometry. destruct Hlo as [Ha Hb]. split.
    + destruct Ha as [Ha|Ha]; [auto|right; apply Hvals; exact Ha].
    + intros v [Hv|Hv]; apply Hb; [auto|right; apply Hvals; exact Hv].
  - apply maximum_identity__geometry. destruct Hhi as [Ha Hb]. split.
    + destruct Ha as [Ha|Ha]; [auto|right; apply Hvals; exact Ha].
    + intros v [Hv|Hv]; apply Hb; [auto|right; apply Hvals; exact Hv].
Qed.
Lemma group_bound_unique__geometry : forall c labels len g lower u v,
  GroupBound c labels len g lower u -> GroupBound c labels len g lower v -> u=v.
Proof.
  intros c labels len g lower u v Hu Hv. unfold GroupBound in *.
  destruct (Z.eq_dec lower 0).
  - apply maximum_identity__geometry in Hu. apply maximum_identity__geometry in Hv.
    destruct Hu as [Hu Hul]; destruct Hv as [Hv Hvl]. specialize (Hul v Hv); specialize (Hvl u Hu); lia.
  - apply minimum_identity__geometry in Hu. apply minimum_identity__geometry in Hv.
    destruct Hu as [Hu Hul]; destruct Hv as [Hv Hvl]. specialize (Hul v Hv); specialize (Hvl u Hu); lia.
Qed.
Lemma observation_bounds__geometry : forall c i,
  Forall (Z.le 0) c -> Forall (Z.ge 500) c -> 0<=Znth i c 0<=500.
Proof.
  intros c i Hl Hu. unfold Znth.
  destruct (lt_dec (Z.to_nat i) (length c)).
  - pose proof (nth_In c 0 l) as Hin.
    apply Forall_forall with (x:=nth (Z.to_nat i) c 0) in Hl; auto.
    apply Forall_forall with (x:=nth (Z.to_nat i) c 0) in Hu; auto. lia.
  - rewrite nth_overflow by lia. lia.
Qed.
Lemma group_bounds__geometry : forall c labels len g lo hi,
  Forall (Z.le 0) c -> Forall (Z.ge 500) c ->
  GroupBound c labels len g 1 lo -> GroupBound c labels len g 0 hi ->
  0<=lo<=501 /\ -1<=hi<=500 /\
  (forall i, 0<=i<len -> Znth i labels 0=g -> lo<=Znth i c 0<=hi) /\
  (lo<=hi <-> exists i, 0<=i<len /\ Znth i labels 0=g).
Proof.
  intros c labels len g lo hi Hl Hu Hlo Hhi.
  unfold GroupBound in Hlo,Hhi.
  destruct (Z.eq_dec 1 0); [lia|]. destruct (Z.eq_dec 0 0); [|lia].
  apply minimum_identity__geometry in Hlo. apply maximum_identity__geometry in Hhi.
  destruct Hlo as [Hlo Hlol]; destruct Hhi as [Hhi Hhil].
  assert (Hlr:0<=lo<=501).
  { split.
    - destruct Hlo as [->|(i&Hi&Htag&->)]; [lia|]. eapply observation_bounds__geometry; eauto.
    - apply Hlol. auto. }
  assert (Hhr:-1<=hi<=500).
  { split.
    - apply Hhil. auto.
    - destruct Hhi as [->|(i&Hi&Htag&->)]; [lia|]. eapply observation_bounds__geometry; eauto. }
  assert (Hselected:forall i, 0<=i<len -> Znth i labels 0=g -> lo<=Znth i c 0<=hi).
  { intros i Hi Htag. split; [apply Hlol|apply Hhil]; right; exists i; auto. }
  split; [exact Hlr|]. split; [exact Hhr|]. split; [exact Hselected|]. split.
  - intros Hle. destruct Hlo as [Heq|(i&Hi&Htag&Heq)]; [lia|]. exists i; auto.
  - intros (i&Hi&Htag). specialize (Hselected i Hi Htag); lia.
Qed.
Lemma finite_choice__geometry : forall (A:Type) (d:A) (n:nat) (P:nat->A->Prop),
  (forall i, (i<n)%nat -> exists a, P i a) ->
  exists l:list A, length l=n /\ forall i, (i<n)%nat -> P i (nth i l d).
Proof.
  intros A d n. induction n as [|n IH]; intros P HP.
  - exists []; split; [reflexivity|intros; lia].
  - destruct (HP O ltac:(lia)) as [a Ha].
    destruct (IH (fun i a=>P (S i) a)) as [l [Hl HH]].
    { intros i Hi. apply HP. lia. }
    exists (a::l). split; [simpl; lia|]. intros [|i] Hi; simpl; auto.
    apply HH. lia.
Qed.
Lemma boxes_exist__geometry : forall xs ys labels len k,
  0<=len -> 0<=k -> exists boxes:list ((Z*Z)*(Z*Z)),
  Zlength boxes=k /\ forall g, 0<=g<k ->
    GroupBound xs labels len g 1 (fst (fst (Znth g boxes ((0,0),(0,0))))) /\
    GroupBound xs labels len g 0 (snd (fst (Znth g boxes ((0,0),(0,0))))) /\
    GroupBound ys labels len g 1 (fst (snd (Znth g boxes ((0,0),(0,0))))) /\
    GroupBound ys labels len g 0 (snd (snd (Znth g boxes ((0,0),(0,0))))).
Proof.
  intros xs ys labels len k Hlen Hk.
  destruct (finite_choice__geometry ((Z*Z)*(Z*Z)) ((0,0),(0,0)) (Z.to_nat k)
    (fun j r=>GroupBound xs labels len (Z.of_nat j) 1 (fst (fst r)) /\
      GroupBound xs labels len (Z.of_nat j) 0 (snd (fst r)) /\
      GroupBound ys labels len (Z.of_nat j) 1 (fst (snd r)) /\
      GroupBound ys labels len (Z.of_nat j) 0 (snd (snd r)))) as [boxes [Hlength HB]].
  { intros j Hj. destruct (group_extrema__geometry xs labels len (Z.of_nat j) Hlen) as [lx [rx [Hlx Hrx]]].
    destruct (group_extrema__geometry ys labels len (Z.of_nat j) Hlen) as [ly [ty [Hly Hty]]].
    exists ((lx,rx),(ly,ty)); auto. }
  exists boxes. split.
  - rewrite Zlength_correct, Hlength, Z2Nat.id by lia. reflexivity.
  - intros g Hg. unfold Znth. specialize (HB (Z.to_nat g) ltac:(lia)).
    rewrite Z2Nat.id in HB by lia. exact HB.
Qed.
Lemma group_area_box_value__geometry : forall xs ys labels len g r area,
  GroupBound xs labels len g 1 (fst (fst r)) ->
  GroupBound xs labels len g 0 (snd (fst r)) ->
  GroupBound ys labels len g 1 (fst (snd r)) ->
  GroupBound ys labels len g 0 (snd (snd r)) ->
  (GroupArea xs ys labels len g area <->
    area=if (fst (fst r) <=? snd (fst r)) then RectangleArea r else 0).
Proof.
  intros xs ys labels len g [[lx rx] [ly ty]] area Hlx Hrx Hly Hty. simpl in *.
  unfold GroupArea, RectangleArea. simpl. split.
  - intros (lx'&rx'&ly'&ty'&Hlx'&Hrx'&Hly'&Hty'&Ha).
    assert (lx'=lx) by (eapply group_bound_unique__geometry; eauto).
    assert (rx'=rx) by (eapply group_bound_unique__geometry; eauto).
    assert (ly'=ly) by (eapply group_bound_unique__geometry; eauto).
    assert (ty'=ty) by (eapply group_bound_unique__geometry; eauto).
    subst. destruct (lx<=?rx) eqn:Htest; [apply Z.leb_le in Htest|apply Z.leb_gt in Htest]; intuition lia.
  - intros Ha. exists lx,rx,ly,ty. repeat split; try assumption.
    destruct (lx<=?rx) eqn:Htest; [apply Z.leb_le in Htest|apply Z.leb_gt in Htest]; intuition lia.
Qed.
Lemma groups_area_boxes__geometry : forall xs ys labels len k boxes area,
  Zlength boxes=k ->
  (forall g, 0<=g<k ->
    GroupBound xs labels len g 1 (fst (fst (Znth g boxes ((0,0),(0,0))))) /\
    GroupBound xs labels len g 0 (snd (fst (Znth g boxes ((0,0),(0,0))))) /\
    GroupBound ys labels len g 1 (fst (snd (Znth g boxes ((0,0),(0,0))))) /\
    GroupBound ys labels len g 0 (snd (snd (Znth g boxes ((0,0),(0,0)))))) ->
  (GroupsArea xs ys labels len k area <->
    area=sum (map (fun r=>if (fst (fst r)<=?snd (fst r)) then RectangleArea r else 0) boxes)).
Proof.
  intros xs ys labels len k boxes area Hlen HB.
  set (f:=fun r:(Z*Z)*(Z*Z)=>if (fst (fst r)<=?snd (fst r)) then RectangleArea r else 0).
  assert (Hpoint:forall g a, 0<=g<k -> GroupArea xs ys labels len g a <-> a=f (Znth g boxes ((0,0),(0,0)))).
  { intros g a Hg. destruct (HB g Hg) as [Ha [Hb [Hc Hd]]].
    apply (group_area_box_value__geometry xs ys labels len g _ a); assumption. }
  unfold GroupsArea. split.
  - intros (areas&Hareas&Harea&->).
    assert (areas=map f boxes).
    { apply (proj2 (list_eq_ext _ _ 0)). split.
      - rewrite Zlength_map; lia.
      - intros g Hg. rewrite (Znth_map f boxes g ((0,0),(0,0)) 0) by lia.
        apply (proj1 (Hpoint g (Znth g areas 0) ltac:(lia))). apply Harea. lia. }
    now rewrite H.
  - intros ->. exists (map f boxes). split; [rewrite Zlength_map; assumption|]. split; [|reflexivity].
    intros g Hg. apply (proj2 (Hpoint g _ Hg)).
    rewrite (Znth_map f boxes g ((0,0),(0,0)) 0) by lia. reflexivity.
Qed.
Lemma filter_area__geometry : forall boxes:list ((Z*Z)*(Z*Z)),
  sum (map RectangleArea (filter (fun r=>fst (fst r)<=?snd (fst r)) boxes)) =
  sum (map (fun r=>if (fst (fst r)<=?snd (fst r)) then RectangleArea r else 0) boxes).
Proof.
  induction boxes as [|[[lx rx] [ly ty]] boxes IH]; simpl; [reflexivity|].
  destruct (lx<=?rx); simpl; rewrite IH; lia.
Qed.
Lemma filter_length__geometry : forall (A:Type) (p:A->bool) l,
  (length (filter p l)<=length l)%nat.
Proof. intros A p l; induction l; simpl; [lia|]; destruct (p a); simpl; lia. Qed.
Lemma pairwise_filter__geometry : forall (A:Type) (d:A) (R:A->A->Prop) (p:A->bool) l,
  (forall i j, (i<j)%nat -> (j<length l)%nat ->
    p (nth i l d)=true -> p (nth j l d)=true -> R (nth i l d) (nth j l d)) ->
  forall i j, (i<j)%nat -> (j<length (filter p l))%nat ->
    R (nth i (filter p l) d) (nth j (filter p l) d).
Proof.
  intros A d R p l. induction l as [|a l IH]; intros HP i j Hij Hj; simpl in *; [lia|].
  destruct (p a) eqn:Ha; simpl in *.
  - destruct i as [|i]; destruct j as [|j]; simpl in *; try lia.
    + assert (Hin:In (nth j (filter p l) d) (filter p l)) by (apply nth_In; lia).
      apply filter_In in Hin. destruct Hin as [Hin Htrue].
      apply In_nth with (d:=d) in Hin. destruct Hin as [q [Hq Heq]].
      rewrite <- Heq. apply (HP O (S q)); simpl; try lia; try exact Ha.
      rewrite Heq. exact Htrue.
    + apply IH; try lia. intros u v Huv Hv Hu' Hv'. apply (HP (S u) (S v)); simpl; auto; lia.
  - apply IH; try lia. intros u v Huv Hv Hu' Hv'. apply (HP (S u) (S v)); simpl; auto; lia.
Qed.
Lemma separated_boxes__geometry : forall xs ys labels len g h r s,
  GroupBound xs labels len g 1 (fst (fst r)) ->
  GroupBound xs labels len g 0 (snd (fst r)) ->
  GroupBound ys labels len g 1 (fst (snd r)) ->
  GroupBound ys labels len g 0 (snd (snd r)) ->
  GroupBound xs labels len h 1 (fst (fst s)) ->
  GroupBound xs labels len h 0 (snd (fst s)) ->
  GroupBound ys labels len h 1 (fst (snd s)) ->
  GroupBound ys labels len h 0 (snd (snd s)) ->
  fst (fst r)<=snd (fst r) -> fst (fst s)<=snd (fst s) ->
  GroupSeparated xs ys labels len g h -> ClosedSeparated r s.
Proof.
  intros xs ys labels len g h [[lx rx] [ly ty]] [[sx tx] [sy uy]]
    A B C D E F G H Hr Hs HS. simpl in *.
  destruct HS as (a&b&c&d&e&f&u&v&A'&B'&C'&D'&E'&F'&G'&H'&HS).
  assert (a=lx) by (eapply group_bound_unique__geometry; eauto).
  assert (b=rx) by (eapply group_bound_unique__geometry; eauto).
  assert (c=ly) by (eapply group_bound_unique__geometry; eauto).
  assert (d=ty) by (eapply group_bound_unique__geometry; eauto).
  assert (e=sx) by (eapply group_bound_unique__geometry; eauto).
  assert (f=tx) by (eapply group_bound_unique__geometry; eauto).
  assert (u=sy) by (eapply group_bound_unique__geometry; eauto).
  assert (v=uy) by (eapply group_bound_unique__geometry; eauto).
  subst. destruct HS as [HS|[HS|HS]]; try lia. exact HS.
Qed.
Lemma assignment_to_cover__geometry : forall xs ys labels k cost,
  0<=k -> Zlength labels=Zlength xs ->
  Forall (fun g=>0<=g<k) labels ->
  Forall (Z.le 0) xs -> Forall (Z.ge 500) xs ->
  Forall (Z.le 0) ys -> Forall (Z.ge 500) ys ->
  AssignmentEvaluation xs ys labels (Zlength xs) k cost -> cost<250001 ->
  exists rects, RectangleCover xs ys k rects /\ sum (map RectangleArea rects)=cost.
Proof.
  intros xs ys labels k cost Hk Hlabels Htags Hxl Hxu Hyl Hyu HE Hcost.
  destruct HE as [[Heq _]|[HA HS]]; [lia|].
  destruct (boxes_exist__geometry xs ys labels (Zlength xs) k (Zlength_nonneg xs) Hk)
    as [boxes [Hlen HB]].
  apply (proj1 (groups_area_boxes__geometry xs ys labels (Zlength xs) k boxes cost Hlen HB)) in HA.
  set (p:=fun r:(Z*Z)*(Z*Z)=>fst (fst r)<=?snd (fst r)).
  assert (Hvalid:forall g, 0<=g<k -> p (Znth g boxes ((0,0),(0,0)))=true ->
    fst (fst (Znth g boxes ((0,0),(0,0))))<=snd (fst (Znth g boxes ((0,0),(0,0)))) /\
    fst (snd (Znth g boxes ((0,0),(0,0))))<=snd (snd (Znth g boxes ((0,0),(0,0))))).
  { intros g Hg Hp. unfold p in Hp. apply Z.leb_le in Hp.
    destruct (HB g Hg) as [A [B [C D]]].
    destruct (group_bounds__geometry xs labels (Zlength xs) g _ _ Hxl Hxu A B) as [_ [_ [_ HX]]].
    destruct (group_bounds__geometry ys labels (Zlength xs) g _ _ Hyl Hyu C D) as [_ [_ [_ HY]]].
    split; [exact Hp|]. apply HY. apply HX; exact Hp. }
  exists (filter p boxes). split; [|rewrite filter_area__geometry; symmetry; exact HA].
  unfold RectangleCover. split.
  - pose proof (filter_length__geometry _ p boxes). rewrite !Zlength_correct in *. lia.
  - split.
    + apply Forall_forall. intros r Hr. apply filter_In in Hr. destruct Hr as [Hr Hp].
      apply In_nth with (d:=((0,0),(0,0))) in Hr. destruct Hr as [j [Hj <-]].
      assert (Hj':0<=Z.of_nat j<k) by (rewrite Zlength_correct in Hlen; lia).
      specialize (Hvalid (Z.of_nat j) Hj'). unfold Znth in Hvalid.
      rewrite Nat2Z.id in Hvalid. apply Hvalid; exact Hp.
    + split.
      * intros i j Hij Hj. unfold Znth.
        apply (pairwise_filter__geometry _ ((0,0),(0,0)) ClosedSeparated p boxes).
        -- intros u v Huv Hv Hu Hv'.
           assert (Hu':0<=Z.of_nat u<k) by (rewrite Zlength_correct in Hlen; lia).
           assert (Hv'':0<=Z.of_nat v<k) by (rewrite Zlength_correct in Hlen; lia).
           pose proof (HB (Z.of_nat u) Hu') as [A [B [C D]]].
           pose proof (HB (Z.of_nat v) Hv'') as [E [F [G H]]].
           unfold Znth in A,B,C,D,E,F,G,H. rewrite Nat2Z.id in A,B,C,D,E,F,G,H.
           unfold p in Hu,Hv'. apply Z.leb_le in Hu. apply Z.leb_le in Hv'.
           specialize (HS (Z.of_nat v) (Z.of_nat u) ltac:(lia) ltac:(lia)).
           pose proof (separated_boxes__geometry xs ys labels (Zlength xs) (Z.of_nat v) (Z.of_nat u)
              _ _ E F G H A B C D Hv' Hu HS) as HT.
           unfold ClosedSeparated in *; tauto.
        -- lia.
        -- rewrite Zlength_correct in Hj. lia.
      * intros i Hi. assert (Htag:0<=Znth i labels 0<k).
        { apply Forall_forall with (x:=Znth i labels 0) in Htags; [exact Htags|].
          unfold Znth. apply nth_In. rewrite <- Hlabels in Hi. rewrite Zlength_correct in Hi. lia. }
        set (g:=Znth i labels 0) in *.
        destruct (HB g Htag) as [A [B [C D]]].
        destruct (group_bounds__geometry xs labels (Zlength xs) g _ _ Hxl Hxu A B)
          as [_ [_ [HX _]]].
        destruct (group_bounds__geometry ys labels (Zlength xs) g _ _ Hyl Hyu C D)
          as [_ [_ [HY _]]].
        specialize (HX i Hi eq_refl). specialize (HY i Hi eq_refl).
        exists (Znth g boxes ((0,0),(0,0))). split; [|auto].
        apply filter_In. split.
        -- unfold Znth. apply nth_In. rewrite Zlength_correct in Hlen. lia.
        -- unfold p. apply Z.leb_le. lia.
Qed.
Lemma group_contained__geometry : forall coords labels len g lo hi a b,
  Forall (Z.le 0) coords -> Forall (Z.ge 500) coords ->
  GroupBound coords labels len g 1 lo -> GroupBound coords labels len g 0 hi ->
  lo<=hi -> (forall i,0<=i<len -> Znth i labels 0=g -> a<=Znth i coords 0<=b) ->
  a<=lo /\ hi<=b.
Proof.
  intros coords labels len g lo hi a b Hl Hu Hlo Hhi Hle HP.
  pose proof (group_bounds__geometry coords labels len g lo hi Hl Hu Hlo Hhi)
    as [_ [_ [Hsel Hexists]]].
  destruct (proj1 Hexists Hle) as [i [Hi Htag]].
  specialize (Hsel i Hi Htag).
  pose proof (observation_bounds__geometry coords i Hl Hu) as HiB.
  unfold GroupBound in Hlo,Hhi. destruct (Z.eq_dec 1 0); [lia|].
  destruct (Z.eq_dec 0 0); [|lia].
  apply minimum_identity__geometry in Hlo. apply maximum_identity__geometry in Hhi.
  destruct Hlo as [[Heq|(j&Hj&Hjg&Hjv)] _]; [lia|].
  destruct Hhi as [[Heq|(q&Hq&Hqg&Hqv)] _]; [lia|].
  specialize (HP j Hj Hjg) as HJ. specialize (HP q Hq Hqg) as HQ. lia.
Qed.
Lemma sum_padded_le__geometry : forall (A B:Type) (da:A) (db:B)
  (f:A->Z) (g:B->Z) la lb,
  (length lb<=length la)%nat ->
  (forall i, (i<length la)%nat ->
    f (nth i la da) <= if Nat.ltb i (length lb) then g (nth i lb db) else 0) ->
  sum (map f la)<=sum (map g lb).
Proof.
  intros A B da db f g la. induction la as [|a la IH]; intros [|b lb] HL HP; simpl in *; try lia.
  - pose proof (HP O ltac:(lia)) as H0. simpl in H0.
    assert (HT:sum (map f la)<=0).
    { apply (IH []); simpl; [lia|]. intros i Hi. specialize (HP (S i) ltac:(lia)). simpl in HP; exact HP. }
    lia.
  - pose proof (HP O ltac:(lia)) as H0. simpl in H0.
    assert (HT:sum (map f la)<=sum (map g lb)).
    { apply IH; [lia|]. intros i Hi. specialize (HP (S i) ltac:(lia)). simpl in HP; exact HP. }
    lia.
Qed.
Lemma cover_labels__geometry : forall xs ys k rects,
  RectangleCover xs ys k rects -> exists labels,
  Zlength labels=Zlength xs /\ Forall (fun g=>0<=g<k) labels /\
  (forall i, 0<=i<Zlength xs ->
    0<=Znth i labels 0<Zlength rects /\
    fst (fst (Znth (Znth i labels 0) rects ((0,0),(0,0))))<=Znth i xs 0<=
      snd (fst (Znth (Znth i labels 0) rects ((0,0),(0,0)))) /\
    fst (snd (Znth (Znth i labels 0) rects ((0,0),(0,0))))<=Znth i ys 0<=
      snd (snd (Znth (Znth i labels 0) rects ((0,0),(0,0))))).
Proof.
  intros xs ys k rects [HL [_ [_ HC]]].
  destruct (finite_choice__geometry Z 0 (length xs)
    (fun i g=>0<=g<Zlength rects /\
      fst (fst (Znth g rects ((0,0),(0,0))))<=Znth (Z.of_nat i) xs 0<=snd (fst (Znth g rects ((0,0),(0,0)))) /\
      fst (snd (Znth g rects ((0,0),(0,0))))<=Znth (Z.of_nat i) ys 0<=snd (snd (Znth g rects ((0,0),(0,0))))))
    as [labels [Hlen HP]].
  { intros i Hi. destruct (HC (Z.of_nat i) ltac:(rewrite Zlength_correct; lia)) as [r [Hr HX]].
    apply In_nth with (d:=((0,0),(0,0))) in Hr. destruct Hr as [j [Hj Heq]].
    exists (Z.of_nat j). unfold Znth. rewrite Nat2Z.id,Heq.
    split; [rewrite Zlength_correct; lia|exact HX]. }
  exists labels. split; [rewrite !Zlength_correct,Hlen; reflexivity|].
  assert (HQ:forall i,0<=i<Zlength xs ->
    0<=Znth i labels 0<Zlength rects /\
    fst (fst (Znth (Znth i labels 0) rects ((0,0),(0,0))))<=Znth i xs 0<=snd (fst (Znth (Znth i labels 0) rects ((0,0),(0,0)))) /\
    fst (snd (Znth (Znth i labels 0) rects ((0,0),(0,0))))<=Znth i ys 0<=snd (snd (Znth (Znth i labels 0) rects ((0,0),(0,0))))).
  { intros i Hi. specialize (HP (Z.to_nat i) ltac:(rewrite Zlength_correct in Hi; lia)).
    rewrite Z2Nat.id in HP by lia. exact HP. }
  split; [|exact HQ]. apply Forall_forall. intros g Hg.
  apply In_nth with (d:=0) in Hg. destruct Hg as [j [Hj <-]].
  pose proof (HQ (Z.of_nat j) ltac:(rewrite Zlength_correct; lia)) as [HB _].
  unfold Znth in HB. rewrite Nat2Z.id in HB. lia.
Qed.
Lemma cover_to_assignment__geometry : forall xs ys k rects,
  0<=k -> Forall (Z.le 0) xs -> Forall (Z.ge 500) xs ->
  Forall (Z.le 0) ys -> Forall (Z.ge 500) ys ->
  RectangleCover xs ys k rects -> exists labels cost,
  Zlength labels=Zlength xs /\ Forall (fun g=>0<=g<k) labels /\
  AssignmentEvaluation xs ys labels (Zlength xs) k cost /\
  cost<=sum (map RectangleArea rects).
Proof.
  intros xs ys k rects Hk Hxl Hxu Hyl Hyu HC.
  destruct (cover_labels__geometry xs ys k rects HC) as [labels [HL [HT HP]]].
  destruct HC as [HRlen [HRvalid [HRsep HRcover]]].
  destruct (boxes_exist__geometry xs ys labels (Zlength xs) k (Zlength_nonneg xs) Hk)
    as [boxes [HBlen HB]].
  set (f:=fun r:(Z*Z)*(Z*Z)=>if fst (fst r)<=?snd (fst r) then RectangleArea r else 0).
  assert (Hbox:forall g,0<=g<k ->
    fst (fst (Znth g boxes ((0,0),(0,0))))<=snd (fst (Znth g boxes ((0,0),(0,0)))) ->
    0<=g<Zlength rects /\
    fst (fst (Znth g rects ((0,0),(0,0))))<=fst (fst (Znth g boxes ((0,0),(0,0)))) /\
    snd (fst (Znth g boxes ((0,0),(0,0))))<=snd (fst (Znth g rects ((0,0),(0,0)))) /\
    fst (snd (Znth g rects ((0,0),(0,0))))<=fst (snd (Znth g boxes ((0,0),(0,0)))) /\
    snd (snd (Znth g boxes ((0,0),(0,0))))<=snd (snd (Znth g rects ((0,0),(0,0)))) /\
    fst (snd (Znth g boxes ((0,0),(0,0))))<=snd (snd (Znth g boxes ((0,0),(0,0))))).
  { intros g Hg Hnon. destruct (HB g Hg) as [A [B [C D]]].
    pose proof (group_bounds__geometry xs labels (Zlength xs) g _ _ Hxl Hxu A B)
      as [_ [_ [_ HX]]].
    pose proof (group_bounds__geometry ys labels (Zlength xs) g _ _ Hyl Hyu C D)
      as [_ [_ [_ HY]]].
    destruct (proj1 HX Hnon) as [i [Hi Htag]].
    pose proof (HP i Hi) as [HiG _]. rewrite Htag in HiG.
    assert (Hynon:fst (snd (Znth g boxes ((0,0),(0,0))))<=snd (snd (Znth g boxes ((0,0),(0,0))))).
    { apply HY. exists i; auto. }
    pose proof (group_contained__geometry xs labels (Zlength xs) g _ _
      (fst (fst (Znth g rects ((0,0),(0,0))))) (snd (fst (Znth g rects ((0,0),(0,0)))))
      Hxl Hxu A B Hnon) as HCX.
    pose proof (group_contained__geometry ys labels (Zlength xs) g _ _
      (fst (snd (Znth g rects ((0,0),(0,0))))) (snd (snd (Znth g rects ((0,0),(0,0)))))
      Hyl Hyu C D Hynon) as HCY.
    assert (HCX':fst (fst (Znth g rects ((0,0),(0,0))))<=fst (fst (Znth g boxes ((0,0),(0,0)))) /\
      snd (fst (Znth g boxes ((0,0),(0,0))))<=snd (fst (Znth g rects ((0,0),(0,0))))).
    { apply HCX. intros j Hj Hjg. pose proof (HP j Hj) as [_ [HH _]]. rewrite Hjg in HH; exact HH. }
    assert (HCY':fst (snd (Znth g rects ((0,0),(0,0))))<=fst (snd (Znth g boxes ((0,0),(0,0)))) /\
      snd (snd (Znth g boxes ((0,0),(0,0))))<=snd (snd (Znth g rects ((0,0),(0,0))))).
    { apply HCY. intros j Hj Hjg. pose proof (HP j Hj) as [_ [_ HH]]. rewrite Hjg in HH; exact HH. }
    tauto. }
  exists labels, (sum (map f boxes)). split; [exact HL|]. split; [exact HT|]. split.
  - right. split.
    + apply (proj2 (groups_area_boxes__geometry xs ys labels (Zlength xs) k boxes _ HBlen HB)). reflexivity.
    + intros g h Hhg Hg. assert (HG:0<=g<k) by lia. assert (HH:0<=h<k) by lia.
      pose proof (HB g HG) as [A [B [C D]]]. pose proof (HB h HH) as [E [F [G H]]].
      unfold GroupSeparated.
      exists (fst (fst (Znth g boxes ((0,0),(0,0))))), (snd (fst (Znth g boxes ((0,0),(0,0))))),
        (fst (snd (Znth g boxes ((0,0),(0,0))))), (snd (snd (Znth g boxes ((0,0),(0,0))))),
        (fst (fst (Znth h boxes ((0,0),(0,0))))), (snd (fst (Znth h boxes ((0,0),(0,0))))),
        (fst (snd (Znth h boxes ((0,0),(0,0))))), (snd (snd (Znth h boxes ((0,0),(0,0))))).
      do 8 (split; [assumption|]).
      destruct (Z_le_dec (fst (fst (Znth g boxes ((0,0),(0,0))))) (snd (fst (Znth g boxes ((0,0),(0,0)))))) as [Hng|Hng]; [|left; lia].
      destruct (Z_le_dec (fst (fst (Znth h boxes ((0,0),(0,0))))) (snd (fst (Znth h boxes ((0,0),(0,0)))))) as [Hnh|Hnh]; [|right; left; lia].
      pose proof (Hbox g HG Hng) as [Hgr Hgc]. pose proof (Hbox h HH Hnh) as [Hhr Hhc].
      pose proof (HRsep h g Hhg ltac:(lia)) as HS.
      right; right. unfold ClosedSeparated in *; simpl in *. intuition lia.
  - apply (sum_padded_le__geometry _ _ ((0,0),(0,0)) ((0,0),(0,0)) f RectangleArea boxes rects).
    + rewrite !Zlength_correct in HBlen,HRlen. lia.
    + intros i Hi. assert (Hig:0<=Z.of_nat i<k) by (rewrite Zlength_correct in HBlen; lia).
      pose proof (Hbox (Z.of_nat i) Hig) as HC.
      unfold Znth in HC. rewrite Nat2Z.id in HC.
      unfold f. destruct (fst (fst (nth i boxes ((0,0),(0,0))))<=?snd (fst (nth i boxes ((0,0),(0,0))))) eqn:Heq.
      * apply Z.leb_le in Heq. specialize (HC Heq). destruct HC as [Hir [H1 [H2 [H3 [H4 H5]]]]].
        assert (Hilt:(i<length rects)%nat) by (rewrite Zlength_correct in Hir; lia).
        rewrite (proj2 (Nat.ltb_lt _ _) Hilt). unfold RectangleArea. nia.
      * destruct (Nat.ltb i (length rects)) eqn:Hilt; [|lia]. apply Nat.ltb_lt in Hilt.
        pose proof (nth_In rects ((0,0),(0,0)) Hilt) as Hin.
        apply Forall_forall with (x:=nth i rects ((0,0),(0,0))) in HRvalid; [|exact Hin].
        unfold RectangleArea. nia.
Qed.
Lemma root_candidate__geometry : forall xs ys tags labels k cost,
  Zlength labels=Zlength xs -> Forall (fun g=>0<=g<k) labels ->
  AssignmentEvaluation xs ys labels (Zlength xs) k cost -> cost<250001 ->
  exists complete:list Z,
    Zlength complete=Zlength xs /\ Forall (fun g=>0<=g<k) complete /\
    sublist 0 0 complete=sublist 0 0 tags /\
    (0=Zlength xs \/ Znth 0 complete 0<k) /\
    AssignmentEvaluation xs ys complete (Zlength xs) k cost /\ cost<250001.
Proof.
  intros xs ys tags labels k cost HL HT HE HC. exists labels.
  split; [exact HL|]. split; [exact HT|]. split.
  - reflexivity.
  - split; [|auto]. destruct (Z.eq_dec 0 (Zlength xs)); [auto|right].
    assert (Hi:0<=0<Zlength labels) by (pose proof (Zlength_nonneg xs); lia).
    apply Forall_forall with (x:=Znth 0 labels 0) in HT; [lia|].
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hi. lia.
Qed.
Lemma root_capped_minimum__geometry : forall xs ys tags k out,
  1<=k<=4 -> Forall (Z.le 0) xs -> Forall (Z.ge 500) xs ->
  Forall (Z.le 0) ys -> Forall (Z.ge 500) ys ->
  AssignmentMinimum xs ys tags 0 k k 250001 out -> MinimumRectangleCoverArea xs ys k out.
Proof.
  intros xs ys tags k out Hk Hxl Hxu Hyl Hyu HM.
  assert (HC:RectangleCover xs ys k [((0,500),(0,500))]).
  { unfold RectangleCover. rewrite Zlength_cons,Zlength_nil. simpl. split; [lia|]. split.
    - constructor; [simpl; lia|constructor].
    - split.
      + intros i j Hij Hj. lia.
      + intros i Hi. exists ((0,500),(0,500)). simpl. split; [auto|].
        split; eapply observation_bounds__geometry; eauto. }
  destruct (cover_to_assignment__geometry xs ys k [((0,500),(0,500))] ltac:(lia)
    Hxl Hxu Hyl Hyu HC) as [feasible [cost [HL [HT [HE HB]]]]].
  change (cost<=250000) in HB.
  unfold AssignmentMinimum in HM. apply minimum_identity__geometry in HM.
  destruct HM as [Hatt Hmin].
  assert (Hout:out<250001).
  { pose proof (Hmin cost (or_intror (root_candidate__geometry xs ys tags feasible k cost HL HT HE ltac:(lia)))). lia. }
  destruct Hatt as [Hcap|(labels&HL'&HT'&HP'&HN'&HE'&HB')]; [lia|].
  destruct (assignment_to_cover__geometry xs ys labels k out ltac:(lia) HL' HT'
    Hxl Hxu Hyl Hyu HE' Hout) as [rects [HR HA]].
  unfold MinimumRectangleCoverArea,min_value_of_subset,min_object_of_subset.
  exists rects. split; [split; [exact HR|]|exact HA].
  intros other Hother. destruct (Z_le_dec out (sum (map RectangleArea other))); [rewrite HA; assumption|].
  destruct (cover_to_assignment__geometry xs ys k other ltac:(lia) Hxl Hxu Hyl Hyu Hother)
    as [labels2 [cost2 [HL2 [HT2 [HE2 HB2]]]]].
  pose proof (Hmin cost2 (or_intror (root_candidate__geometry xs ys tags labels2 k cost2 HL2 HT2 HE2 ltac:(lia)))). lia.
Qed.
Lemma min_character__search_steps : forall (S:Z->Prop) z,
 min_value_of_subset Z.le S (fun v=>v) z <-> S z /\ forall v,S v->z<=v.
Proof.
 intros S z. unfold min_value_of_subset, min_object_of_subset. simpl.
 split; [intros [a [[Ha Hle] Heq]]; subst; auto|].
 intros [H Hle]; exists z; auto.
Qed.
Lemma max_character__search_steps : forall (S:Z->Prop) z,
 max_value_of_subset Z.le S (fun v=>v) z <-> S z /\ forall v,S v->v<=z.
Proof.
 intros S z. unfold max_value_of_subset, max_object_of_subset. simpl.
 split; [intros [a [[Ha Hle] Heq]]; subst; auto|].
 intros [H Hle]; exists z; auto.
Qed.
Lemma min_finite__search_steps : forall (vs:list Z) d,
 exists z, min_value_of_subset Z.le (fun v=>v=d \/ In v vs) (fun v=>v) z.
Proof.
 induction vs as [|a vs IH]; intros d.
 - exists d. apply min_character__search_steps; simpl; split; auto.
   intros v [->|[]]; lia.
 - destruct (IH d) as [z Hz]. apply min_character__search_steps in Hz.
   destruct Hz as [Hz Hle]. exists (Z.min a z).
   apply min_character__search_steps; simpl. split.
   + destruct (Z.min_dec a z) as [Heq | Heq]; rewrite Heq; tauto.
   + intros v [->|[<-|Hv]].
     * eapply Z.le_trans; [apply Z.le_min_r|apply Hle; auto].
     * apply Z.le_min_l.
     * eapply Z.le_trans; [apply Z.le_min_r|apply Hle; auto].
Qed.
Lemma max_finite__search_steps : forall (vs:list Z) d,
 exists z, max_value_of_subset Z.le (fun v=>v=d \/ In v vs) (fun v=>v) z.
Proof.
 induction vs as [|a vs IH]; intros d.
 - exists d. apply max_character__search_steps; simpl; split; auto.
   intros v [->|[]]; lia.
 - destruct (IH d) as [z Hz]. apply max_character__search_steps in Hz.
   destruct Hz as [Hz Hle]. exists (Z.max a z).
   apply max_character__search_steps; simpl. split.
   + destruct (Z.max_dec a z) as [Heq | Heq]; rewrite Heq; tauto.
   + intros v [->|[<-|Hv]].
     * eapply Z.le_trans; [apply Hle; auto|apply Z.le_max_r].
     * apply Z.le_max_l.
     * eapply Z.le_trans; [apply Hle; auto|apply Z.le_max_r].
Qed.
Lemma bound_min__search_steps : forall a t len g z,
 GroupBound a t len g 1 z <->
 (z=501 \/ exists i,0<=i<len /\ Znth i t 0=g /\ z=Znth i a 0) /\
 z<=501 /\ forall i,0<=i<len->Znth i t 0=g->z<=Znth i a 0.
Proof.
 intros. unfold GroupBound. destruct (Z.eq_dec 1 0); [lia|].
 rewrite min_character__search_steps. split.
 - intros [H Hle]. split; auto. split; [apply Hle; auto|].
   intros; apply Hle; right; eauto.
 - intros [H [Hsent Hle]]. split; auto. intros v [->|(i&Hi&Hg&->)]; eauto.
Qed.
Lemma bound_max__search_steps : forall a t len g z,
 GroupBound a t len g 0 z <->
 (z= -1 \/ exists i,0<=i<len /\ Znth i t 0=g /\ z=Znth i a 0) /\
 -1<=z /\ forall i,0<=i<len->Znth i t 0=g->Znth i a 0<=z.
Proof.
 intros. unfold GroupBound. destruct (Z.eq_dec 0 0); [|lia].
 rewrite max_character__search_steps. split.
 - intros [H Hle]. split; auto. split; [apply Hle; auto|].
   intros; apply Hle; right; eauto.
 - intros [H [Hsent Hle]]. split; auto. intros v [->|(i&Hi&Hg&->)]; eauto.
Qed.
Lemma bound_exists__search_steps : forall a t len g lower,
 0<=len -> exists z,GroupBound a t len g lower z.
Proof.
 intros a t len g lower Hlen.
 set (vs:=map (fun j=>Znth (Z.of_nat j) a 0)
    (filter (fun j=>Z.eqb (Znth (Z.of_nat j) t 0) g) (seq 0 (Z.to_nat len)))).
 assert (Hin: forall v,In v vs <-> exists i,0<=i<len /\ Znth i t 0=g /\ v=Znth i a 0).
 { intros v; unfold vs. rewrite in_map_iff. split.
   - intros (j&<-&Hj). apply filter_In in Hj. destruct Hj as [Hj Heq].
     apply in_seq in Hj. apply Z.eqb_eq in Heq.
     exists (Z.of_nat j); repeat split; auto; lia.
   - intros (i&Hi&Hg&->). exists (Z.to_nat i).
     rewrite Z2Nat.id by lia. split; auto. apply filter_In. split.
     + apply in_seq; lia.
     + rewrite Z2Nat.id by lia. apply Z.eqb_eq; auto. }
 unfold GroupBound. destruct (Z.eq_dec lower 0).
 - destruct (max_finite__search_steps vs (-1)) as [z Hz]. exists z.
   rewrite max_character__search_steps in Hz |- *. setoid_rewrite <- Hin. exact Hz.
 - destruct (min_finite__search_steps vs 501) as [z Hz]. exists z.
   rewrite min_character__search_steps in Hz |- *. setoid_rewrite <- Hin. exact Hz.
Qed.
Lemma coords_bounds__search_steps : forall a i,
 Forall (Z.le 0) a -> Forall (Z.ge 500) a -> 0<=Znth i a 0<=500.
Proof.
 intros a i Hlo Hhi. unfold Znth.
 destruct (lt_dec (Z.to_nat i) (length a)).
 - rewrite Forall_forall in Hlo,Hhi.
   specialize (Hlo _ (nth_In a 0 l)); specialize (Hhi _ (nth_In a 0 l)); lia.
 - rewrite nth_overflow by lia; lia.
Qed.
Lemma bounds_nonempty__search_steps : forall a t len g lo hi,
 GroupBound a t len g 1 lo -> GroupBound a t len g 0 hi ->
 (lo<=hi <-> exists i,0<=i<len /\ Znth i t 0=g).
Proof.
 intros a t len g lo hi Hlo Hhi.
 apply bound_min__search_steps in Hlo. apply bound_max__search_steps in Hhi.
 destruct Hlo as [Hm [Hsent Hmin]], Hhi as [HM [Hsent' Hmax]].
 split.
 - intros Hle. destruct Hm as [->|(i&Hi&Hg&Heq)]; [|eauto].
   destruct HM as [->|(i&Hi&Hg&Heq)]; [lia|eauto].
 - intros (i&Hi&Hg); specialize (Hmin i Hi Hg); specialize (Hmax i Hi Hg); lia.
Qed.
Lemma bounds_unique__search_steps : forall a t len g lower x y,
 GroupBound a t len g lower x -> GroupBound a t len g lower y -> x=y.
Proof.
 intros a t len g lower x y. unfold GroupBound. destruct (Z.eq_dec lower 0).
 - rewrite !max_character__search_steps. intros [Hx Hxle] [Hy Hyle].
   specialize (Hxle _ Hy); specialize (Hyle _ Hx); lia.
 - rewrite !min_character__search_steps. intros [Hx Hxle] [Hy Hyle].
   specialize (Hxle _ Hy); specialize (Hyle _ Hx); lia.
Qed.
Lemma bound_containment__search_steps : forall a t u p n g lx rx LX RX,
 0<=p<=n -> (forall i,0<=i<p->Znth i t 0=Znth i u 0) ->
 GroupBound a t p g 1 lx -> GroupBound a t p g 0 rx ->
 GroupBound a u n g 1 LX -> GroupBound a u n g 0 RX -> LX<=lx /\ rx<=RX.
Proof.
 intros a t u p n g lx rx LX RX Hp Hag Hlx Hrx HLX HRX.
 apply bound_min__search_steps in Hlx,HLX; apply bound_max__search_steps in Hrx,HRX.
 destruct Hlx as [Hx [Hs Hle]], Hrx as [Hy [Hs' Hle']],
 HLX as [HX [HS HLE]], HRX as [HY [HS' HLE']]. split.
 - destruct Hx as [->|(i&Hi&Hg&->)]; [lia|].
   apply HLE; [lia|rewrite <- Hag; auto].
 - destruct Hy as [->|(i&Hi&Hg&->)]; [lia|].
   apply HLE'; [lia|rewrite <- Hag; auto].
Qed.
Lemma prefix_agreement__search_steps : forall (a b:list Z) p,
 0<=p<=Zlength a -> p<=Zlength b ->
 (sublist 0 p a=sublist 0 p b <-> forall i,0<=i<p->Znth i a 0=Znth i b 0).
Proof.
 intros a b p Ha Hb; split.
 - intros H i Hi. pose proof (f_equal (fun l=>Znth i l 0) H) as Heq.
   cbn beta in Heq. rewrite !Znth_sublist0 in Heq by lia; exact Heq.
 - intros H. apply (proj2 (list_eq_ext _ _ 0)). split.
   + rewrite !Zlength_sublist by lia; lia.
   + intros i Hi. rewrite Zlength_sublist in Hi by lia.
     rewrite !Znth_sublist0 by lia. apply H; lia.
Qed.
Lemma prefix_update__search_steps : forall t u pos g,
 0<=pos<Zlength t -> Zlength u=Zlength t ->
 (sublist 0 (pos+1) u=sublist 0 (pos+1) (replace_Znth pos g t) <->
 sublist 0 pos u=sublist 0 pos t /\ Znth pos u 0=g).
Proof.
 intros t u pos g Hp Hlen. rewrite prefix_agreement__search_steps by
   (rewrite ?Zlength_replace_Znth; lia).
 rewrite prefix_agreement__search_steps by lia. split.
 - intros H. split.
   + intros i Hi. specialize (H i ltac:(lia)).
     rewrite Znth_replace_Znth_Diff in H by lia; exact H.
   + specialize (H pos ltac:(lia)). rewrite Znth_replace_Znth_Same in H by lia; exact H.
 - intros [H Hpos] i Hi. destruct (Z.eq_dec i pos) as [->|Hneq].
   + rewrite Znth_replace_Znth_Same by lia; exact Hpos.
   + rewrite Znth_replace_Znth_Diff by lia; apply H; lia.
Qed.
Lemma scratch_restore__search_steps : forall t pos g,
 0<=pos<Zlength t -> replace_Znth pos (Znth pos t 0) (replace_Znth pos g t)=t.
Proof.
 intros t pos g Hp. apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite !Zlength_replace_Znth; reflexivity.
 - intros i Hi. rewrite !Zlength_replace_Znth in Hi.
   destruct (Z.eq_dec i pos) as [->|Hneq].
   + rewrite Znth_replace_Znth_Same; [reflexivity|rewrite Zlength_replace_Znth; lia].
   + rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
     reflexivity.
Qed.
Lemma area_nonnegative__search_steps : forall xs ys t len g area,
 GroupArea xs ys t len g area -> 0<=area.
Proof.
 intros xs ys t len g area (lx&rx&ly&ty&Hlx&Hrx&Hly&Hty&Harea).
 destruct Harea as [[Hempty ->]|[Hnon ->]]; [lia|].
 destruct (proj1 (bounds_nonempty__search_steps _ _ _ _ _ _ Hlx Hrx) Hnon)
   as (i&Hi&Hg).
 apply bound_min__search_steps in Hly; apply bound_max__search_steps in Hty.
 destruct Hly as [_ [_ Hly]], Hty as [_ [_ Hty]].
 specialize (Hly i Hi Hg); specialize (Hty i Hi Hg); nia.
Qed.
Lemma sum_nonnegative__search_steps : forall (a:list Z),
 (forall i,0<=i<Zlength a->0<=Znth i a 0)->0<=sum a.
Proof.
 induction a as [|x xs IH]; intros H; simpl; [lia|].
 assert (Hx:0<=x) by (specialize (H 0); rewrite Zlength_cons in H;
   pose proof (Zlength_nonneg xs); apply H; try lia).
 assert (Hs:0<=sum xs).
 { apply IH; intros i Hi. specialize (H (i+1)).
   rewrite Zlength_cons in H. specialize (H ltac:(lia)).
   rewrite Znth_cons in H by lia. replace (i+1-1) with i in H by lia; exact H. }
 lia.
Qed.
Lemma sum_comparison__search_steps : forall (a b:list Z),
 Zlength a=Zlength b -> (forall i,0<=i<Zlength a->Znth i a 0<=Znth i b 0) -> sum a<=sum b.
Proof.
 induction a as [|x xs IH]; intros [|y ys] Hlen Hle;
   rewrite ?Zlength_nil,?Zlength_cons in Hlen; try (pose proof (Zlength_nonneg xs); lia);
   try (pose proof (Zlength_nonneg ys); lia); simpl; [lia|].
 assert (Hxy:x<=y).
 { specialize (Hle 0). rewrite Zlength_cons in Hle.
   pose proof (Zlength_nonneg xs); apply Hle; try lia. }
 assert (Hs:sum xs<=sum ys).
 { apply IH; [lia|]. intros i Hi. specialize (Hle (i+1)).
   rewrite Zlength_cons in Hle; specialize (Hle ltac:(lia)).
   rewrite !Znth_cons in Hle by lia. replace (i+1-1) with i in Hle by lia; exact Hle. }
 lia.
Qed.
Lemma evaluation_nonnegative__search_steps : forall xs ys t len k out,
 AssignmentEvaluation xs ys t len k out -> 0<=out.
Proof.
 intros xs ys t len k out [[-> Hbad]|[(areas&Hlen&Hareas&->) Hsep]]; [lia|].
 apply sum_nonnegative__search_steps. intros i Hi.
 apply (area_nonnegative__search_steps xs ys t len i). apply Hareas; lia.
Qed.
Lemma capped_minimum_bounds__search_steps : forall xs ys t pos k lim cap out,
 0<=cap -> AssignmentMinimum xs ys t pos k lim cap out -> 0<=out<=cap.
Proof.
 intros xs ys t pos k lim cap out Hcap H.
 unfold AssignmentMinimum in H. apply min_character__search_steps in H.
 destruct H as [Hmem Hle]. split.
 - destruct Hmem as [->|(u&Hlen&Hv&Hpre&Hlim&Heval&Hlt)]; [lia|].
   eapply evaluation_nonnegative__search_steps; eauto.
 - apply Hle; auto.
Qed.
Lemma area_monotone__search_steps : forall xs ys t u p n g a b,
 0<=p<=n -> (forall i,0<=i<p->Znth i t 0=Znth i u 0) ->
 GroupArea xs ys t p g a -> GroupArea xs ys u n g b -> a<=b.
Proof.
 intros xs ys t u p n g a b Hp Hag Ha Hb.
 pose proof (area_nonnegative__search_steps _ _ _ _ _ _ Hb) as Hb0.
 destruct Ha as (lx&rx&ly&ty&Hlx&Hrx&Hly&Hty&Ha).
 destruct Ha as [[Hempty ->]|[Hnon ->]]; [lia|].
 destruct Hb as (LX&RX&LY&TY&HLX&HRX&HLY&HTY&Hb).
 pose proof (bound_containment__search_steps _ _ _ _ _ _ _ _ _ _ Hp Hag Hlx Hrx HLX HRX) as Hx.
 pose proof (bound_containment__search_steps _ _ _ _ _ _ _ _ _ _ Hp Hag Hly Hty HLY HTY) as Hy.
 destruct Hb as [[Hempty Hb]|[Hnon' ->]]; [lia|].
 destruct (proj1 (bounds_nonempty__search_steps _ _ _ _ _ _ Hlx Hrx) Hnon) as (i&Hi&Hg).
 apply bound_min__search_steps in Hly; apply bound_max__search_steps in Hty.
 destruct Hly as [_ [_ Hly]], Hty as [_ [_ Hty]].
 specialize (Hly i Hi Hg); specialize (Hty i Hi Hg); nia.
Qed.
Lemma separated_prefix__search_steps : forall xs ys t u p n g h,
 0<=p<=n -> (forall i,0<=i<p->Znth i t 0=Znth i u 0) ->
 GroupSeparated xs ys u n g h -> GroupSeparated xs ys t p g h.
Proof.
 intros xs ys t u p n g h Hp Hag
  (LX&RX&LY&TY&HLX&HRX&HLY&HTY&HX0&HX1&HY0&HY1&HHX0&HHX1&HHY0&HHY1&Hsep).
 destruct (bound_exists__search_steps xs t p g 1 ltac:(lia)) as [lx Hlx].
 destruct (bound_exists__search_steps xs t p g 0 ltac:(lia)) as [rx Hrx].
 destruct (bound_exists__search_steps ys t p g 1 ltac:(lia)) as [ly Hly].
 destruct (bound_exists__search_steps ys t p g 0 ltac:(lia)) as [ty Hty].
 destruct (bound_exists__search_steps xs t p h 1 ltac:(lia)) as [hlx Hhlx].
 destruct (bound_exists__search_steps xs t p h 0 ltac:(lia)) as [hrx Hhrx].
 destruct (bound_exists__search_steps ys t p h 1 ltac:(lia)) as [hly Hhly].
 destruct (bound_exists__search_steps ys t p h 0 ltac:(lia)) as [hty Hhty].
 exists lx,rx,ly,ty,hlx,hrx,hly,hty. repeat split; try assumption.
 pose proof (bound_containment__search_steps _ _ _ _ _ _ _ _ _ _ Hp Hag Hlx Hrx HX0 HX1) as Hx.
 pose proof (bound_containment__search_steps _ _ _ _ _ _ _ _ _ _ Hp Hag Hly Hty HY0 HY1) as Hy.
 pose proof (bound_containment__search_steps _ _ _ _ _ _ _ _ _ _ Hp Hag Hhlx Hhrx HHX0 HHX1) as Hhx.
 pose proof (bound_containment__search_steps _ _ _ _ _ _ _ _ _ _ Hp Hag Hhly Hhty HHY0 HHY1) as Hhy.
 unfold ClosedSeparated in *; simpl in *; lia.
Qed.
Lemma prefix_pruning__search_steps : forall xs ys t u p n k low high,
 0<=p<=n -> (forall i,0<=i<p->Znth i t 0=Znth i u 0) ->
 AssignmentEvaluation xs ys t p k low -> AssignmentEvaluation xs ys u n k high ->
 high<250001 -> low<=high.
Proof.
 intros xs ys t u p n k low high Hp Hag Hlow Hhigh Hcap.
 destruct Hhigh as [[-> Hbad]|[(bs&Hbs&Hbareas&->) Hsep]]; [lia|].
 destruct Hlow as [[Hlow (g&h&Hhg&Hkg&Hbad)]|[(as'&Has&Hareas&->) Hseplow]].
 - exfalso; apply Hbad. eapply separated_prefix__search_steps; eauto.
 - apply sum_comparison__search_steps; [lia|]. intros g Hg.
   eapply area_monotone__search_steps; eauto; [apply Hareas|apply Hbareas]; lia.
Qed.
Lemma valid_label_at__search_steps : forall (t:list Z) k i,
 Forall (fun g=>0<=g<k) t -> 0<=i<Zlength t -> 0<=Znth i t 0<k.
Proof.
 intros t k i H Hi. rewrite Forall_forall in H. apply H.
 unfold Znth. destruct (Z_lt_dec i 0); [lia|]. apply nth_In.
 rewrite Zlength_correct in Hi. apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia; lia.
Qed.
Lemma minimum_extend__search_steps : forall xs ys t pos k g cap best out,
 Zlength t=Zlength xs -> 0<=pos<Zlength xs -> 0<=g<k ->
 0<=cap -> AssignmentMinimum xs ys t pos k g cap best ->
 AssignmentMinimum xs ys (replace_Znth pos g t) (pos+1) k k best out ->
 AssignmentMinimum xs ys t pos k (g+1) cap out /\ 0<=out<=cap.
Proof.
 intros xs ys t pos k g cap best out Hlen Hp Hg Hcap Hold Hnew.
 pose proof (capped_minimum_bounds__search_steps _ _ _ _ _ _ _ _ Hcap Hold) as Hb.
 pose proof (capped_minimum_bounds__search_steps xs ys (replace_Znth pos g t) (pos+1) k k best out ltac:(lia) Hnew) as Ho.
 unfold AssignmentMinimum in *. apply min_character__search_steps in Hold,Hnew.
 destruct Hold as [Hom Hol], Hnew as [Hnm Hnl]. split; [|lia].
 apply min_character__search_steps; split.
 - destruct Hnm as [Heq|(u&Hu&Hv&Hpre&Hlim&Heval&Hlt)].
   + subst out. destruct Hom as [Heq|(u&Hu&Hv&Hpre&Hlim&Heval&Hlt)]; [left; auto|].
     right; exists u; repeat split; try assumption.
     destruct Hlim; [lia|right; lia].
   + right; exists u. apply prefix_update__search_steps in Hpre; try lia.
     destruct Hpre as [Hpre Hpos]. repeat split; try assumption; try lia.
 - intros cost [Heq|(u&Hu&Hv&Hpre&Hlim&Heval&Hlt)]; [lia|].
   destruct Hlim as [Hend|Hlim]; [lia|].
   destruct (Z_lt_dec (Znth pos u 0) g) as [Hsmall|Hbig].
   + assert (best<=cost) by (apply Hol; right; exists u; repeat split; auto).
     lia.
   + assert (Hpos:Znth pos u 0=g) by lia.
     destruct (Z_lt_dec cost best) as [Hcb|Hcb]; [|lia].
     apply Hnl; right; exists u. repeat split; try assumption.
     * apply prefix_update__search_steps; try lia; auto.
     * destruct (Z.eq_dec (pos+1) (Zlength xs)) as [Heq|Hneq]; [auto|].
       right. pose proof (valid_label_at__search_steps u k (pos+1) Hv ltac:(lia)); lia.
Qed.
Lemma minimum_prune__search_steps : forall xs ys t pos k g cap best low,
 Zlength t=Zlength xs -> 0<=pos<Zlength xs -> 0<=g<k ->
 0<=cap<=250001 -> AssignmentMinimum xs ys t pos k g cap best ->
 AssignmentEvaluation xs ys (replace_Znth pos g t) (pos+1) k low -> best<=low ->
 AssignmentMinimum xs ys t pos k (g+1) cap best.
Proof.
 intros xs ys t pos k g cap best low Hlen Hp Hg Hcap Hold Heval Hlow.
 pose proof (capped_minimum_bounds__search_steps xs ys t pos k g cap best ltac:(lia) Hold) as Hb.
 unfold AssignmentMinimum in *. apply min_character__search_steps in Hold.
 destruct Hold as [Hom Hol]. apply min_character__search_steps; split.
 - destruct Hom as [Heq|(u&Hu&Hv&Hpre&Hlim&He&Hlt)]; [left; auto|].
   right; exists u; repeat split; try assumption. destruct Hlim; [lia|right; lia].
 - intros cost [Heq|(u&Hu&Hv&Hpre&Hlim&He&Hlt)]; [lia|].
   destruct Hlim as [Hend|Hlim]; [lia|].
   destruct (Z_lt_dec (Znth pos u 0) g) as [Hsmall|Hbig].
   + apply Hol; right; exists u; repeat split; auto.
   + assert (Hpos:Znth pos u 0=g) by lia.
     assert (Hpre':sublist 0 (pos+1) u=sublist 0 (pos+1) (replace_Znth pos g t)).
     { apply prefix_update__search_steps; try lia; auto. }
     pose proof (proj1 (prefix_agreement__search_steps u (replace_Znth pos g t) (pos+1) ltac:(lia) ltac:(rewrite Zlength_replace_Znth; lia)) Hpre') as Hag.
     assert (low<=cost).
     { eapply (prefix_pruning__search_steps xs ys (replace_Znth pos g t) u (pos+1) (Zlength xs) k low cost); try eassumption; try lia.
       intros i Hi; symmetry; apply Hag; auto. }
     lia.
Qed.
Lemma nth_range__eval_area : forall l i,
  Forall (Z.le 0) l -> Forall (Z.ge 500) l ->
  0 <= nth i l 0 <= 500.
Proof.
  induction l as [|x xs IH]; intros [|i] Hl Hu; simpl; try lia.
  - inversion Hl; inversion Hu; lia.
  - apply IH; inversion Hl; inversion Hu; assumption.
Qed.
Lemma coord_range__eval_area : forall l i,
  Forall (Z.le 0) l -> Forall (Z.ge 500) l ->
  0 <= Znth i l 0 <= 500.
Proof. intros; unfold Znth; apply nth_range__eval_area; assumption. Qed.
Lemma min_info__eval_area : forall c t len g out,
  GroupBound c t len g 1 out ->
  (out=501 \/ exists i, 0<=i<len /\ Znth i t 0=g /\ out=Znth i c 0) /\
  (forall v, (v=501 \/ exists i, 0<=i<len /\ Znth i t 0=g /\ v=Znth i c 0) -> out<=v).
Proof.
  intros c t len g out H. unfold GroupBound in H.
  destruct (Z.eq_dec 1 0); [lia|].
  unfold min_value_of_subset, min_object_of_subset in H.
  destruct H as [a [[Ha Hb] E]]. simpl in *. subst a. auto.
Qed.
Lemma max_info__eval_area : forall c t len g out,
  GroupBound c t len g 0 out ->
  (out= -1 \/ exists i, 0<=i<len /\ Znth i t 0=g /\ out=Znth i c 0) /\
  (forall v, (v= -1 \/ exists i, 0<=i<len /\ Znth i t 0=g /\ v=Znth i c 0) -> v<=out).
Proof.
  intros c t len g out H. unfold GroupBound in H.
  destruct (Z.eq_dec 0 0); [|lia].
  unfold max_value_of_subset, max_object_of_subset in H.
  destruct H as [a [[Ha Hb] E]]. simpl in *. subst a. auto.
Qed.
Lemma extrema_unique__eval_area : forall c t len g lower a b,
  GroupBound c t len g lower a -> GroupBound c t len g lower b -> a=b.
Proof.
  intros c t len g lower a b Ha Hb. unfold GroupBound in Ha,Hb.
  destruct (Z.eq_dec lower 0).
  - unfold max_value_of_subset, max_object_of_subset in Ha,Hb.
    destruct Ha as [x [[Hx Hmx] Ex]], Hb as [y [[Hy Hmy] Ey]].
    simpl in *. subst x; subst y.
    specialize (Hmx b Hy). specialize (Hmy a Hx). lia.
  - unfold min_value_of_subset, min_object_of_subset in Ha,Hb.
    destruct Ha as [x [[Hx Hmx] Ex]], Hb as [y [[Hy Hmy] Ey]].
    simpl in *. subst x; subst y.
    specialize (Hmx b Hy). specialize (Hmy a Hx). lia.
Qed.
Lemma min_range__eval_area : forall c t len g out,
  Forall (Z.le 0) c -> Forall (Z.ge 500) c ->
  GroupBound c t len g 1 out -> 0<=out<=501.
Proof.
  intros c t len g out Hl Hu Hb.
  destruct (min_info__eval_area _ _ _ _ _ Hb) as [[E|(i&Hi&Htag&E)] Hmin];
    subst out; try lia.
  pose proof (coord_range__eval_area c i Hl Hu); lia.
Qed.
Lemma max_range__eval_area : forall c t len g out,
  Forall (Z.le 0) c -> Forall (Z.ge 500) c ->
  GroupBound c t len g 0 out -> -1<=out<=500.
Proof.
  intros c t len g out Hl Hu Hb.
  destruct (max_info__eval_area _ _ _ _ _ Hb) as [[E|(i&Hi&Htag&E)] Hmax];
    subst out; try lia.
  pose proof (coord_range__eval_area c i Hl Hu); lia.
Qed.
Lemma bbox_product_bounds__eval_area : forall xs ys t len g lx rx ly ty,
  Forall (Z.le 0) xs -> Forall (Z.ge 500) xs ->
  Forall (Z.le 0) ys -> Forall (Z.ge 500) ys ->
  GroupBound xs t len g 1 lx -> GroupBound xs t len g 0 rx ->
  GroupBound ys t len g 1 ly -> GroupBound ys t len g 0 ty ->
  lx<=rx -> 0<=(rx-lx)*(ty-ly)<=250000.
Proof.
  intros xs ys t len g lx rx ly ty Hxl Hxu Hyl Hyu Hlx Hrx Hly Hty Hnon.
  pose proof (min_range__eval_area _ _ _ _ _ Hxl Hxu Hlx) as Rlx.
  pose proof (max_range__eval_area _ _ _ _ _ Hxl Hxu Hrx) as Rrx.
  pose proof (min_range__eval_area _ _ _ _ _ Hyl Hyu Hly) as Rly.
  pose proof (max_range__eval_area _ _ _ _ _ Hyl Hyu Hty) as Rty.
  destruct (min_info__eval_area _ _ _ _ _ Hlx) as [[E|(i&Hi&Htag&E)] Hminx]; [lia|].
  destruct (min_info__eval_area _ _ _ _ _ Hly) as [Hmember Hminy].
  destruct (max_info__eval_area _ _ _ _ _ Hty) as [Hmember2 Hmaxy].
  assert (Hyi : ly<=Znth i ys 0).
  { apply Hminy. right. exists i; split; [exact Hi|]. split; [exact Htag|reflexivity]. }
  assert (Hyi2 : Znth i ys 0<=ty).
  { apply Hmaxy. right. exists i; split; [exact Hi|]. split; [exact Htag|reflexivity]. }
  assert (Hwx : 0<=rx-lx<=500) by lia.
  assert (Hwy : 0<=ty-ly<=500) by lia.
  nia.
Qed.
Lemma groups_area_append__eval_area : forall xs ys t len groups total next,
  GroupsArea xs ys t len groups total ->
  GroupArea xs ys t len groups next ->
  GroupsArea xs ys t len (groups+1) (total+next).
Proof.
  intros xs ys t len groups total next (areas&Hlen&Hareas&Htotal) Hnext.
  exists (areas++[next]). split.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - split.
    + intros g Hg. destruct (Z_lt_dec g groups).
      * rewrite app_Znth1 by lia. apply Hareas; lia.
      * assert (Eg:g=groups) by lia. subst g.
        rewrite app_Znth2 by lia. rewrite Hlen.
        replace (groups-groups) with 0 by lia.
        change (GroupArea xs ys t len groups next). exact Hnext.
    + rewrite sum_app. simpl. lia.
Qed.
Lemma overlap_not_separated__eval_area : forall xs ys t len g h lx rx ly ty hlx hrx hby hty,
  GroupBound xs t len g 1 lx -> GroupBound xs t len g 0 rx ->
  GroupBound ys t len g 1 ly -> GroupBound ys t len g 0 ty ->
  GroupBound xs t len h 1 hlx -> GroupBound xs t len h 0 hrx ->
  GroupBound ys t len h 1 hby -> GroupBound ys t len h 0 hty ->
  lx<=rx -> hlx<=hrx -> lx<=hrx -> hlx<=rx -> ly<=hty -> hby<=ty ->
  ~GroupSeparated xs ys t len g h.
Proof.
  intros xs ys t len g h lx rx ly ty hlx hrx hby hty
    B1 B2 B3 B4 B5 B6 B7 B8 C1 C2 C3 C4 C5 C6.
  intros (lx'&rx'&ly'&ty'&hlx'&hrx'&hby'&hty'&
    D1&D2&D3&D4&D5&D6&D7&D8&Hsep).
  assert (E1:lx'=lx) by (eapply extrema_unique__eval_area; eauto). subst lx'.
  assert (E2:rx'=rx) by (eapply extrema_unique__eval_area; eauto). subst rx'.
  assert (E3:ly'=ly) by (eapply extrema_unique__eval_area; eauto). subst ly'.
  assert (E4:ty'=ty) by (eapply extrema_unique__eval_area; eauto). subst ty'.
  assert (E5:hlx'=hlx) by (eapply extrema_unique__eval_area; eauto). subst hlx'.
  assert (E6:hrx'=hrx) by (eapply extrema_unique__eval_area; eauto). subst hrx'.
  assert (E7:hby'=hby) by (eapply extrema_unique__eval_area; eauto). subst hby'.
  assert (E8:hty'=hty) by (eapply extrema_unique__eval_area; eauto). subst hty'.
  unfold ClosedSeparated in Hsep. simpl in Hsep. lia.
Qed.
Lemma nth_default_property__bound_updates {A : Type} (P : A -> Prop)
    (d : A) (l : list A) :
  P d -> Forall P l -> forall n, P (nth n l d).
Proof.
  intros Hd Hl. induction Hl; intros [|n]; simpl; auto.
Qed.
Lemma bounded_observation__bound_updates (coords : list Z) (i : Z) :
  Forall (Z.le 0) coords -> Forall (Z.ge 500) coords ->
  0 <= Znth i coords 0 <= 500.
Proof.
  intros Hl Hu. unfold Znth. split.
  - apply nth_default_property__bound_updates; auto; lia.
  - pose proof (nth_default_property__bound_updates (Z.ge 500) 0 coords
      ltac:(lia) Hu (Z.to_nat i)). lia.
Qed.
Lemma prefix_selected__bound_updates coords tags i group sentinel v :
  0 <= i ->
  (v = sentinel \/ exists j, 0 <= j < i+1 /\
    Znth j tags 0 = group /\ v = Znth j coords 0) <->
  (v = sentinel \/ exists j, 0 <= j < i /\
    Znth j tags 0 = group /\ v = Znth j coords 0) \/
  (Znth i tags 0 = group /\ v = Znth i coords 0).
Proof.
  intros Hi. split.
  - intros [Hs|[j [Hj [Ht Hv]]]].
    + left; left; exact Hs.
    + destruct (Z.eq_dec j i) as [->|Hne].
      * right; auto.
      * left; right; exists j; repeat split; auto; lia.
  - intros [[Hs|[j [Hj [Ht Hv]]]]|[Ht Hv]].
    + left; exact Hs.
    + right; exists j; repeat split; auto; lia.
    + right; exists i; repeat split; auto; lia.
Qed.
Lemma min_step__bound_updates coords tags i group lower result out :
  0 <= i -> lower <> 0 -> Znth i tags 0 = group ->
  GroupBound coords tags i group lower result ->
  ((out = Znth i coords 0 /\ out <= result) \/
   (out = result /\ out <= Znth i coords 0)) ->
  GroupBound coords tags (i+1) group lower out.
Proof.
  intros Hi Hl Htag Hb Hout.
  unfold GroupBound in *; destruct (Z.eq_dec lower 0); [contradiction|].
  unfold min_value_of_subset, min_object_of_subset in *.
  destruct Hb as [a [[Ha Hmin] Heq]]. simpl in Heq; subst a.
  exists out. split; [split|reflexivity].
  - apply (proj2 (prefix_selected__bound_updates coords tags i group 501 out Hi)).
    destruct Hout as [[-> Hle]|[-> Hle]]; auto.
  - intros v Hv. simpl.
    apply (proj1 (prefix_selected__bound_updates coords tags i group 501 v Hi)) in Hv.
    destruct Hv as [Hv|[Ht ->]].
    + specialize (Hmin v Hv). simpl in Hmin.
      destruct Hout as [[He Hle]|[He Hle]]; lia.
    + destruct Hout as [[He Hle]|[He Hle]]; lia.
Qed.
Lemma max_step__bound_updates coords tags i group result out :
  0 <= i -> Znth i tags 0 = group ->
  GroupBound coords tags i group 0 result ->
  ((out = Znth i coords 0 /\ result <= out) \/
   (out = result /\ Znth i coords 0 <= out)) ->
  GroupBound coords tags (i+1) group 0 out.
Proof.
  intros Hi Htag Hb Hout. unfold GroupBound in *.
  destruct (Z.eq_dec 0 0); [|contradiction].
  unfold max_value_of_subset, max_object_of_subset in *.
  destruct Hb as [a [[Ha Hmax] Heq]]. simpl in Heq; subst a.
  exists out. split; [split|reflexivity].
  - apply (proj2 (prefix_selected__bound_updates coords tags i group (-1) out Hi)).
    destruct Hout as [[-> Hle]|[-> Hle]]; auto.
  - intros v Hv. simpl.
    apply (proj1 (prefix_selected__bound_updates coords tags i group (-1) v Hi)) in Hv.
    destruct Hv as [Hv|[Ht ->]].
    + specialize (Hmax v Hv). simpl in Hmax.
      destruct Hout as [[He Hle]|[He Hle]]; lia.
    + destruct Hout as [[He Hle]|[He Hle]]; lia.
Qed.
Lemma unselected_step__bound_updates coords tags i group lower result :
  0 <= i -> Znth i tags 0 <> group ->
  GroupBound coords tags i group lower result ->
  GroupBound coords tags (i+1) group lower result.
Proof.
  intros Hi Htag Hb. unfold GroupBound in *.
  destruct (Z.eq_dec lower 0).
  - unfold max_value_of_subset, max_object_of_subset in *.
    destruct Hb as [a [[Ha Hext] Heq]]. exists a.
    split; [split|exact Heq].
    + apply (proj2 (prefix_selected__bound_updates coords tags i group (-1) a Hi)); auto.
    + intros v Hv.
      apply (proj1 (prefix_selected__bound_updates coords tags i group (-1) v Hi)) in Hv.
      destruct Hv as [Hv|[Ht Hv]]; [apply Hext; exact Hv|contradiction].
  - unfold min_value_of_subset, min_object_of_subset in *.
    destruct Hb as [a [[Ha Hext] Heq]]. exists a.
    split; [split|exact Heq].
    + apply (proj2 (prefix_selected__bound_updates coords tags i group 501 a Hi)); auto.
    + intros v Hv.
      apply (proj1 (prefix_selected__bound_updates coords tags i group 501 v Hi)) in Hv.
      destruct Hv as [Hv|[Ht Hv]]; [apply Hext; exact Hv|contradiction].
Qed.
Lemma coordinate_range__eval_bounds : forall (coords : list Z) i,
  Forall (Z.le 0) coords -> Forall (Z.ge 500) coords ->
  0 <= Znth i coords 0 <= 500.
Proof.
  intros coords i Hlo Hhi. unfold Znth.
  generalize (Z.to_nat i) as j. clear i.
  induction Hlo as [|x xs Hx Hxs IH]; intros j.
  - destruct j; simpl; lia.
  - inversion Hhi as [|a l Ha Hl]; subst.
    destruct j as [|j]; simpl.
    + lia.
    + apply IH; exact Hl.
Qed.
Lemma bound_max_range__eval_bounds : forall coords labels len group out,
  Forall (Z.le 0) coords -> Forall (Z.ge 500) coords ->
  GroupBound coords labels len group 0 out -> -1 <= out <= 500.
Proof.
  intros coords labels len group out Hlo Hhi Hbound.
  unfold GroupBound in Hbound. destruct (Z.eq_dec 0 0); [|contradiction].
  destruct Hbound as [a [[Ha Hmax] Heq]]. cbn in Heq. subst out.
  split.
  - apply (Hmax (-1)). left; reflexivity.
  - destruct Ha as [Ha | [i [Hi [Htag Ha]]]].
    + subst a; lia.
    + subst a. pose proof (coordinate_range__eval_bounds coords i Hlo Hhi). lia.
Qed.
Lemma bound_min_range__eval_bounds : forall coords labels len group out,
  Forall (Z.le 0) coords -> Forall (Z.ge 500) coords ->
  GroupBound coords labels len group 1 out -> 0 <= out <= 501.
Proof.
  intros coords labels len group out Hlo Hhi Hbound.
  unfold GroupBound in Hbound. destruct (Z.eq_dec 1 0); [lia|].
  destruct Hbound as [a [[Ha Hmin] Heq]]. cbn in Heq. subst out.
  split.
  - destruct Ha as [Ha | [i [Hi [Htag Ha]]]].
    + subst a; lia.
    + subst a. pose proof (coordinate_range__eval_bounds coords i Hlo Hhi). lia.
  - apply (Hmin 501). left; reflexivity.
Qed.
Lemma groups_area_zero__eval_bounds : forall xs ys labels len,
  GroupsArea xs ys labels len 0 0.
Proof.
  intros. unfold GroupsArea. exists (@nil Z).
  split; [reflexivity|]. split.
  - intros g Hg. lia.
  - reflexivity.
Qed.
Lemma forall_nth__search_control (P:Z->Prop) l i :
 Forall P l -> 0<=i<Zlength l -> P (Znth i l 0).
Proof.
 intros H Hi. apply Forall_forall with (x:=Znth i l 0) in H; auto.
 unfold Znth. apply nth_In. rewrite Zlength_correct in Hi. lia.
Qed.
Lemma minimum_empty_limit__search_control xs ys tags pos k cap :
 0<=pos<Zlength xs -> AssignmentMinimum xs ys tags pos k 0 cap cap.
Proof.
 intros Hp. unfold AssignmentMinimum, min_value_of_subset, min_object_of_subset.
 exists cap. split; [split; [left; reflexivity|]|reflexivity].
 intros cost HC. cbn in HC |- *. destruct HC as [->|[c [Hlen [HF [Heq [[Hend|Hnext] [HE Hcost]]]]]]]; try lia.
 assert (Hpc:0<=pos<Zlength c) by lia. pose proof (forall_nth__search_control (fun g=>0<=g<k) c pos HF Hpc) as HH. destruct HH. lia.
Qed.
Lemma bound_unique__search_control c t n g lower a b :
 GroupBound c t n g lower a -> GroupBound c t n g lower b -> a=b.
Proof.
 unfold GroupBound. destruct (Z.eq_dec lower 0); intros H1 H2.
 - destruct H1 as [a0 [[Ha0 Ha] Ea]], H2 as [b0 [[Hb0 Hb] Eb]].
   specialize (Ha b0 Hb0). specialize (Hb a0 Ha0). simpl in *. lia.
 - destruct H1 as [a0 [[Ha0 Ha] Ea]], H2 as [b0 [[Hb0 Hb] Eb]].
   specialize (Ha b0 Hb0). specialize (Hb a0 Ha0). simpl in *. lia.
Qed.
Lemma area_unique__search_control xs ys tags n g a b :
 GroupArea xs ys tags n g a -> GroupArea xs ys tags n g b -> a=b.
Proof.
 intros [lx [rx [ly [ty [Hlx [Hrx [Hly [Hty Ha]]]]]]]]
        [lx' [rx' [ly' [ty' [Hlx' [Hrx' [Hly' [Hty' Hb]]]]]]]].
 assert (lx=lx') by (eapply bound_unique__search_control; eauto).
 assert (rx=rx') by (eapply bound_unique__search_control; eauto).
 assert (ly=ly') by (eapply bound_unique__search_control; eauto).
 assert (ty=ty') by (eapply bound_unique__search_control; eauto).
 subst. destruct Ha as [[? ?]|[? ?]], Hb as [[? ?]|[? ?]]; lia.
Qed.
Lemma groups_area_unique__search_control xs ys tags n k a b :
 GroupsArea xs ys tags n k a -> GroupsArea xs ys tags n k b -> a=b.
Proof.
 intros [la [Hla [Ha ->]]] [lb [Hlb [Hb ->]]].
 assert (la=lb).
 { apply (proj2 (list_eq_ext la lb 0)). split; [lia|].
   intros i Hi. eapply area_unique__search_control; [apply Ha|apply Hb]; lia. }
 subst. reflexivity.
Qed.
Lemma evaluation_unique__search_control xs ys tags n k a b :
 AssignmentEvaluation xs ys tags n k a -> AssignmentEvaluation xs ys tags n k b -> a=b.
Proof.
 intros [[-> [g [h [Hhg [Hg Hbad]]]]]|[Ha Hsep]]
        [[-> [g' [h' [Hhg' [Hg' Hbad']]]]]|[Hb Hsep']]; auto.
 - exfalso. apply Hbad. apply Hsep'; auto.
 - exfalso. apply Hbad'. apply Hsep; auto.
 - eapply groups_area_unique__search_control; eauto.
Qed.
Lemma complete_leaf__search_control (xs tags c:list Z) pos :
 Zlength tags=Zlength xs -> Zlength c=Zlength xs -> pos=Zlength xs ->
 sublist 0 pos c=sublist 0 pos tags -> c=tags.
Proof.
 intros Ht Hc Hp He. rewrite (sublist_self c pos), (sublist_self tags pos) in He by lia. exact He.
Qed.
Lemma leaf_cap__search_control xs ys tags pos k cap value :
 Zlength tags=Zlength xs -> pos=Zlength xs ->
 AssignmentEvaluation xs ys tags (Zlength xs) k value -> cap<=value ->
 AssignmentMinimum xs ys tags pos k k cap cap.
Proof.
 intros Ht Hp HE Hcap. unfold AssignmentMinimum, min_value_of_subset, min_object_of_subset.
 exists cap. split; [split; [left; reflexivity|]|reflexivity].
 intros cost [->|[c [Hc [HF [Heq [Hnext [HEc Hcost]]]]]]]; try lia.
 assert (c=tags) by (exact (complete_leaf__search_control xs tags c pos Ht Hc Hp Heq)). subst c.
 pose proof (evaluation_unique__search_control _ _ _ _ _ _ _ HE HEc). lia.
Qed.
Lemma leaf_value__search_control xs ys tags pos k cap value :
 Zlength tags=Zlength xs -> pos=Zlength xs -> Forall (fun g=>0<=g<k) tags ->
 AssignmentEvaluation xs ys tags (Zlength xs) k value -> value<cap ->
 AssignmentMinimum xs ys tags pos k k cap value.
Proof.
 intros Ht Hp HF HE Hcap. unfold AssignmentMinimum, min_value_of_subset, min_object_of_subset.
 exists value. split; [split|reflexivity].
 - right. exists tags. repeat split; auto.
 - intros cost [->|[c [Hc [HFc [Heq [Hnext [HEc Hcost]]]]]]]; try lia.
   assert (c=tags) by (exact (complete_leaf__search_control xs tags c pos Ht Hc Hp Heq)). subst c.
   pose proof (evaluation_unique__search_control _ _ _ _ _ _ _ HE HEc). lia.
Qed.
Lemma prefix_append__search_control (tags:list Z) pos g :
 0<=pos<Zlength tags ->
 sublist 0 (pos+1) (replace_Znth pos g tags)=sublist 0 pos tags++[g].
Proof.
 intros Hp. apply (proj2 (list_eq_ext _ _ 0)).
 split.
 - rewrite Zlength_sublist, Zlength_app, Zlength_sublist, Zlength_correct; simpl; try rewrite Zlength_replace_Znth; lia.
 - intros i Hi. rewrite Zlength_sublist in Hi by (rewrite Zlength_replace_Znth; lia).
   rewrite Znth_sublist by (rewrite ?Zlength_replace_Znth; lia).
   replace (i+0) with i by lia.
   destruct (Z_lt_dec i pos).
   + rewrite app_Znth1 by (rewrite Zlength_sublist; lia).
     rewrite Znth_sublist by lia. replace (i+0) with i by lia.
     apply Znth_replace_Znth_Diff; lia.
   + assert (i=pos) by lia. subst i.
     rewrite app_Znth2 by (rewrite Zlength_sublist; lia).
     rewrite Zlength_sublist by lia. replace (pos-(pos-0)) with 0 by lia.
     rewrite Znth0_cons. apply Znth_replace_Znth_Same; lia.
Qed.
Lemma prefix_forall__search_control (P:Z->Prop) tags pos g :
 0<=pos<Zlength tags -> Forall P (sublist 0 pos tags) -> P g ->
 Forall P (sublist 0 (pos+1) (replace_Znth pos g tags)).
Proof.
 intros Hp HF Hg. rewrite prefix_append__search_control by exact Hp.
 apply Forall_app. split; auto.
Qed.
Lemma group_bound_zero_max__bound_base : forall coords labels group,
  GroupBound coords labels 0 group 0 (-1).
Proof.
  intros coords labels group.
  unfold GroupBound.
  destruct (Z.eq_dec 0 0); [|contradiction].
  unfold max_value_of_subset, max_object_of_subset.
  exists (-1). split; [split|reflexivity].
  - left. reflexivity.
  - intros b [Hb|[i [Hi _]]]; subst; lia.
Qed.
Lemma group_bound_zero_min__bound_base : forall coords labels group lower,
  lower <> 0 -> GroupBound coords labels 0 group lower 501.
Proof.
  intros coords labels group lower Hlower.
  unfold GroupBound.
  destruct (Z.eq_dec lower 0); [contradiction|].
  unfold min_value_of_subset, min_object_of_subset.
  exists 501. split; [split|reflexivity].
  - left. reflexivity.
  - intros b [Hb|[i [Hi _]]]; subst; lia.
Qed.
