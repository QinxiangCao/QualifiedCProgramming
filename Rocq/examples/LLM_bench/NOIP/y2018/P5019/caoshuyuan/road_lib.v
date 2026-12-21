From Stdlib Require Export ZArith List.
Require Export AUXLib.ListLib.
From MaxMinLib Require Export MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* One day fills a nonempty consecutive block whose depths were all positive. *)
Definition RoadStep (before after : list Z) : Prop :=
  exists left block right,
    before = left ++ block ++ right /\
    block <> [] /\
    Forall (fun depth => 0 < depth) block /\
    after = left ++ map (fun depth => depth - 1) block ++ right.

(* The states include both the initial state and the final state. *)
Definition RoadSchedule (depths : list Z) (states : list (list Z)) : Prop :=
  states <> [] /\ hd [] states = depths /\
  Forall (fun pair => RoadStep (fst pair) (snd pair))
    (combine states (tl states)) /\
  Forall (fun depth => depth = 0) (last states []).

Definition MinimumRoadDays (depths : list Z) (days : Z) : Prop :=
  min_value_of_subset Z.le (RoadSchedule depths)
    (fun states => Zlength states - 1) days.

(* Positive variation with a zero left boundary; an auxiliary mathematical
   quantity, not the specification of minimum legal filling days. *)
Definition RoadPotential (depths : list Z) : Z :=
  sum (map (fun pair => Z.max 0 (fst pair - snd pair))
    (combine depths (0 :: depths))).

From Stdlib Require Import Lia Arith.Wf_nat.
From Stdlib Require Import Lia.
Lemma road_rises_nonnegative__minimum_schedule : forall l p,
  0 <= sum (map (fun pair => Z.max 0 (fst pair - snd pair)) (combine l (p :: l))).
Proof.
  induction l as [|x xs IH]; intros p; cbn [combine map fst snd sum fold_right].
  - lia.
  - change (0 <= Z.max 0 (x-p) +
      sum (map (fun pair => Z.max 0 (fst pair - snd pair)) (combine xs (x::xs)))).
    specialize (IH x). pose proof (Z.le_max_l 0 (x-p)). lia.
Qed.
Lemma road_rises_boundary__minimum_schedule : forall l p q,
  q <= p ->
  sum (map (fun pair => Z.max 0 (fst pair - snd pair)) (combine l (p::l))) <=
  sum (map (fun pair => Z.max 0 (fst pair - snd pair)) (combine l (q::l))).
Proof.
  intros [|x xs] p q H; cbn [combine map fst snd sum fold_right]; try lia.

Qed.
Lemma road_rises_decrement_bound__minimum_schedule : forall block right p,
  sum (map (fun pair => Z.max 0 (fst pair - snd pair))
    (combine (block++right) (p::(block++right)))) <=
  sum (map (fun pair => Z.max 0 (fst pair - snd pair))
    (combine (map (fun x => x-1) block++right)
      ((p-1)::(map (fun x => x-1) block++right)))).
Proof.
  induction block as [|x xs IH]; intros right p.
  - cbn [app map]. apply road_rises_boundary__minimum_schedule. lia.
  - cbn [app map combine fst snd sum fold_right]. unfold sum in *.
    replace (x-1-(p-1)) with (x-p) by lia.
    specialize (IH right x). lia.
Qed.
Lemma road_rises_block_bound__minimum_schedule : forall block right p,
  block <> [] ->
  sum (map (fun pair => Z.max 0 (fst pair - snd pair))
    (combine (block++right) (p::(block++right)))) <=
  sum (map (fun pair => Z.max 0 (fst pair - snd pair))
    (combine (map (fun x => x-1) block++right)
      (p::(map (fun x => x-1) block++right)))) + 1.
Proof.
  intros [|x xs] right p H; [contradiction|].
  cbn [app map combine fst snd sum fold_right]. unfold sum in *.
  pose proof (road_rises_decrement_bound__minimum_schedule xs right x) as Htail.
  unfold sum in Htail. lia.
Qed.
Lemma road_rises_prefix_bound__minimum_schedule : forall left block right p,
  block <> [] ->
  sum (map (fun pair => Z.max 0 (fst pair - snd pair))
    (combine (left++block++right) (p::(left++block++right)))) <=
  sum (map (fun pair => Z.max 0 (fst pair - snd pair))
    (combine (left++map (fun x => x-1) block++right)
      (p::(left++map (fun x => x-1) block++right)))) + 1.
Proof.
  induction left as [|x xs IH]; intros block right p H.
  - cbn [app]. apply road_rises_block_bound__minimum_schedule. exact H.
  - cbn [app combine map fst snd sum fold_right]. unfold sum in *.
    specialize (IH block right x H). lia.
Qed.
Lemma road_potential_step_bound__minimum_schedule : forall before after,
  RoadStep before after -> RoadPotential before <= RoadPotential after+1.
Proof.
  intros before after [left [block [right [Hb [Hne [Hp Ha]]]]]].
  subst before after. unfold RoadPotential.
  apply road_rises_prefix_bound__minimum_schedule. exact Hne.
Qed.
Lemma road_potential_zero__minimum_schedule : forall l,
  Forall (fun x => 0<=x) l ->
  (RoadPotential l=0 <-> Forall (fun x => x=0) l).
Proof.
  intros l H; induction H as [|x xs Hx Hxs IH].
  - cbn [RoadPotential combine map sum fold_right]. split; auto.
  - split.
    + intros Hzero. unfold RoadPotential in Hzero.
      cbn [combine map fst snd sum fold_right] in Hzero. unfold sum in Hzero.
      rewrite Z.sub_0_r, Z.max_r in Hzero by lia.
      pose proof (road_rises_nonnegative__minimum_schedule xs x) as Htailzero.
      unfold sum in Htailzero.
      assert (x=0) by lia. subst x. constructor; [reflexivity|].
      apply IH. unfold RoadPotential, sum. lia.
    + intros Hz. inversion Hz; subst x.
      unfold RoadPotential. cbn [combine map fst snd sum fold_right].
      change (0 + RoadPotential xs = 0).
      rewrite (proj2 IH) by assumption. lia.
Qed.
Lemma road_positive_prefix__minimum_schedule : forall l,
  Forall (fun x => 0<=x) l ->
  exists block right, l=block++right /\
    Forall (fun x => 0<x) block /\ (right=[] \/ hd 0 right=0).
Proof.
  intros l H; induction H as [|x xs Hx Hxs [block [right [Heq [Hp Hr]]]]].
  - exists [], []. split; [reflexivity|]. split; [constructor|]. left. reflexivity.
  - destruct (Z.eq_dec x 0) as [->|Hne].
    + exists [], (0::xs). split; [reflexivity|]. split; [constructor|]. right. reflexivity.
    + exists (x::block), right. split; [cbn; congruence|].
      split; [constructor; auto; lia|exact Hr].
Qed.
Lemma road_rises_decrement_exact__minimum_schedule : forall block right p,
  Forall (fun x => 0<x) block -> 0<p ->
  (right=[] \/ hd 0 right=0) ->
  sum (map (fun pair => Z.max 0 (fst pair - snd pair))
    (combine (block++right) (p::(block++right)))) =
  sum (map (fun pair => Z.max 0 (fst pair - snd pair))
    (combine (map (fun x => x-1) block++right)
      ((p-1)::(map (fun x => x-1) block++right)))).
Proof.
  intros block right p Hp. revert p.
  induction Hp as [|x xs Hx Hxs IH]; intros p Hpos Hr.
  - cbn [app map]. destruct right as [|r rs].
    + reflexivity.
    + assert (r=0) by (destruct Hr; [discriminate|exact H]). subst r.
      cbn [combine map fst snd sum fold_right].
      rewrite !Z.max_l by lia. reflexivity.
  - cbn [app map combine fst snd sum fold_right]. unfold sum in *.
    replace (x-1-(p-1)) with (x-p) by lia.
    rewrite IH by assumption. reflexivity.
Qed.
Lemma road_potential_block_exact__minimum_schedule : forall x block right,
  0<x -> Forall (fun y => 0<y) block ->
  (right=[] \/ hd 0 right=0) ->
  RoadPotential ((x::block)++right) =
    RoadPotential (map (fun y => y-1) (x::block)++right)+1.
Proof.
  intros x block right Hx Hp Hr. unfold RoadPotential.
  cbn [app map combine fst snd sum fold_right]. unfold sum in *.
  pose proof (road_rises_decrement_exact__minimum_schedule block right x Hp Hx Hr) as Htail.
  unfold sum in Htail. rewrite Htail.
  rewrite !Z.sub_0_r, !Z.max_r by lia. lia.
Qed.
Lemma road_positive_component_step__minimum_schedule : forall l,
  Forall (fun x => 0<=x) l -> 0<RoadPotential l ->
  exists next, RoadStep l next /\ Forall (fun x => 0<=x) next /\
    RoadPotential next=RoadPotential l-1.
Proof.
  intros l H; induction H as [|x xs Hx Hxs IH]; intros Hpot.
  - cbn [RoadPotential combine map sum fold_right] in Hpot. lia.
  - destruct (Z.eq_dec x 0) as [->|Hne].
    + assert (Heq: RoadPotential (0::xs)=RoadPotential xs).
      { unfold RoadPotential. cbn [combine map fst snd sum fold_right]. unfold sum. lia. }
      rewrite Heq in Hpot.
      destruct (IH Hpot) as [next [Hs [Hnn Hcost]]].
      exists (0::next). split.
      * destruct Hs as [left [block [right [Hb [Hne [Hp Ha]]]]]].
        exists (0::left), block, right. cbn [app].
        split; [congruence|]. split; [exact Hne|]. split; [exact Hp|congruence].
      * split; [constructor; auto; lia|].
        unfold RoadPotential in *. cbn [combine map fst snd sum fold_right]. unfold sum in *. lia.
    + assert (Hpos: 0<x) by lia.
      destruct (road_positive_prefix__minimum_schedule xs Hxs)
        as [block [right [Heq [Hp Hr]]]]. subst xs.
      exists (map (fun y => y-1) (x::block)++right). split.
      * exists [], (x::block), right. cbn [app].
        split; [reflexivity|]. split; [discriminate|].
        split; [constructor; assumption|reflexivity].
      * split.
        -- apply Forall_app. split.
           ++ apply Forall_map. apply Forall_impl with (P:=fun y => 0<y).
              ** intros y Hy. lia.
              ** constructor; assumption.
           ++ apply Forall_app in Hxs. tauto.
        -- change (RoadPotential (map (fun y => y-1) (x::block)++right) =
             RoadPotential ((x::block)++right)-1).
           pose proof (road_potential_block_exact__minimum_schedule x block right Hpos Hp Hr). lia.
Qed.
Lemma road_schedule_lower_bound__minimum_schedule : forall states l,
  RoadSchedule l states -> RoadPotential l <= Zlength states-1.
Proof.
  induction states as [|s states IH]; intros l [Hne [Hhd [Hsteps Hz]]]; [contradiction|].
  cbn [hd] in Hhd. subst l.
  destruct states as [|t rest].
  - cbn [last] in Hz.
    assert (Hnn: Forall (fun x : Z => 0<=x) s).
    { apply Forall_forall. intros x Hin.
      rewrite Forall_forall in Hz. specialize (Hz x Hin). lia. }
    apply (proj2 (road_potential_zero__minimum_schedule s Hnn)) in Hz.
    rewrite Zlength_cons, Zlength_nil. lia.
  - cbn [tl combine fst snd] in Hsteps.
    inversion Hsteps as [|pair pairs Hstep Htail]; subst.
    cbn [fst snd] in Hstep.
    assert (Hsch: RoadSchedule t (t::rest)).
    { unfold RoadSchedule. repeat split; auto; discriminate. }
    specialize (IH t Hsch).
    pose proof (road_potential_step_bound__minimum_schedule s t Hstep).
    rewrite Zlength_cons. lia.
Qed.
Lemma road_schedule_attains_potential__minimum_schedule : forall l,
  Forall (fun x => 0<=x) l -> exists states,
    RoadSchedule l states /\ Zlength states-1=RoadPotential l.
Proof.
  assert (Hmain: forall n l, Z.to_nat (RoadPotential l)=n ->
    Forall (fun x => 0<=x) l -> exists states,
    RoadSchedule l states /\ Zlength states-1=RoadPotential l).
  { intros n. induction n using lt_wf_ind. intros l Hmeasure Hnn.
    pose proof (road_rises_nonnegative__minimum_schedule l 0) as Hnonneg.
    change (0<=RoadPotential l) in Hnonneg.
    destruct (Z.eq_dec (RoadPotential l) 0) as [Hzero|Hnz].
    - exists [l]. split.
      + unfold RoadSchedule. cbn [hd tl combine last].
        split; [discriminate|]. split; [reflexivity|]. split; [constructor|].
        apply (proj1 (road_potential_zero__minimum_schedule l Hnn)). exact Hzero.
      + rewrite Zlength_cons, Zlength_nil, Hzero. lia.
    - destruct (road_positive_component_step__minimum_schedule l Hnn ltac:(lia))
        as [next [Hstep [Hnext Hdrop]]].
      assert (Hlt: (Z.to_nat (RoadPotential next)<n)%nat).
      { rewrite <-Hmeasure. apply Z2Nat.inj_lt; [|lia|lia].
        pose proof (road_rises_nonnegative__minimum_schedule next 0) as Hnextnonnegative.
        change (0<=RoadPotential next) in Hnextnonnegative. exact Hnextnonnegative. }
      destruct (H _ Hlt next eq_refl Hnext) as [states [Hschedule Hcost]].
      destruct Hschedule as [Hne [Hhd [Hsteps Hend]]].
      exists (l::states). split.
      + unfold RoadSchedule. split; [discriminate|]. split; [reflexivity|].
        destruct states as [|s rest]; [contradiction|]. cbn [hd] in Hhd. subst s.
        split.
        * cbn [tl combine fst snd]. constructor; assumption.
        * cbn [last]. exact Hend.
      + rewrite Zlength_cons. lia. }
  intros l Hnn. eapply Hmain; [reflexivity|exact Hnn].
Qed.
Lemma road_minimum_potential__minimum_schedule : forall l,
  Forall (fun x => 0<=x) l -> MinimumRoadDays l (RoadPotential l).
Proof.
  intros l Hnn.
  destruct (road_schedule_attains_potential__minimum_schedule l Hnn) as [states [Hs Hcost]].
  unfold MinimumRoadDays, min_value_of_subset, min_object_of_subset.
  exists states. split; [split|]; auto.
  intros other Hother. rewrite Hcost.
  apply road_schedule_lower_bound__minimum_schedule. exact Hother.
Qed.
Lemma road_potential_snoc__prefix_potential : forall (xs : list Z) x,
  RoadPotential (xs ++ [x]) =
  RoadPotential xs + Z.max 0 (x - last xs 0).
Proof.
  assert (H : forall (xs : list Z) p x,
    sum (map (fun pair => Z.max 0 (fst pair - snd pair))
      (combine (xs ++ [x]) (p :: (xs ++ [x])))) =
    sum (map (fun pair => Z.max 0 (fst pair - snd pair))
      (combine xs (p :: xs))) + Z.max 0 (x - last (p :: xs) 0)).
  {
    induction xs as [|a xs IH]; intros p x.
    - cbn [app combine map fst snd sum fold_right last]. lia.
    - change (Z.max 0 (a - p) +
        sum (map (fun pair => Z.max 0 (fst pair - snd pair))
          (combine (xs ++ [x]) (a :: (xs ++ [x])))) =
        (Z.max 0 (a - p) +
          sum (map (fun pair => Z.max 0 (fst pair - snd pair))
            (combine xs (a :: xs)))) +
        Z.max 0 (x - last (a :: xs) 0)).
      rewrite (IH a x). lia.
  }
  intros xs x. unfold RoadPotential.
  specialize (H xs 0 x).
  replace (last (0 :: xs) 0) with (last xs 0) in H
    by (destruct xs; reflexivity).
  exact H.
Qed.
Lemma road_potential_prefix_step__prefix_potential : forall (l : list Z) i,
  1 <= i < Zlength l ->
  RoadPotential (sublist 0 (i + 1) l) =
  RoadPotential (sublist 0 i l) +
    Z.max 0 (Znth i l 0 - Znth (i - 1) l 0).
Proof.
  intros l i Hi.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite road_potential_snoc__prefix_potential.
  assert (Hlast : last (sublist 0 i l) 0 = Znth (i - 1) l 0).
  {
    rewrite (sublist_split 0 i (i - 1) l) by lia.
    pose proof (sublist_single 0 (i - 1) l ltac:(lia)) as Hsingle.
    replace (i - 1 + 1) with i in Hsingle by lia.
    rewrite Hsingle.
    apply last_last.
  }
  rewrite Hlast. reflexivity.
Qed.
