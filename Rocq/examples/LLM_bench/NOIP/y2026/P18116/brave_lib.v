From Stdlib Require Import ZArith List Relations Relation_Operators Lia Psatz.
From AUXLib Require Import ListLib.
From AUXLib Require Export MonotonicList.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* Physical game state: elapsed time, position, power, direction, surviving monsters. *)
Record HeroState := {
  hero_time : Z; hero_position : Z; hero_power : Z;
  hero_direction : Z; hero_alive : Z -> Prop
}.

Definition NextEncounter (n : Z) (x : list Z) (s : HeroState) (j : Z) : Prop :=
  1 <= j <= n /\ hero_alive s j /\
  0 < hero_direction s * (Znth j x 0 - hero_position s) /\
  (forall k, 1 <= k <= n -> hero_alive s k ->
    0 < hero_direction s * (Znth k x 0 - hero_position s) ->
    hero_direction s * (Znth j x 0 - hero_position s) <=
    hero_direction s * (Znth k x 0 - hero_position s)).

Definition BattleEncounter (n : Z) (a x : list Z) (s t : HeroState) : Prop :=
  exists j, NextEncounter n x s j /\
    hero_time t = hero_time s + hero_direction s * (Znth j x 0 - hero_position s) /\
    hero_position t = Znth j x 0 /\
    ((Znth j a 0 <= hero_power s /\
      hero_power t = hero_power s + Znth j a 0 /\
      hero_direction t = hero_direction s /\
      (forall k, hero_alive t k <-> hero_alive s k /\ k <> j)) \/
     (hero_power s < Znth j a 0 /\ hero_power t = hero_power s /\
      hero_direction t = - hero_direction s /\
      (forall k, hero_alive t k <-> hero_alive s k))).

Definition BraveResult (n : Z) (a x : list Z) (b y duration answer : Z) : Prop :=
  exists s, clos_refl_trans HeroState (BattleEncounter n a x)
    {| hero_time := 0; hero_position := y; hero_power := b;
       hero_direction := 1; hero_alive := fun k => 1 <= k <= n |} s /\
    hero_time s <= duration /\ hero_power s = answer /\
    (forall j, NextEncounter n x s j ->
      duration - hero_time s < hero_direction s * (Znth j x 0 - hero_position s)).

(* Prefix sums and both encounter thresholds, with their numeric consequences. *)
Definition DungeonSums (a p rq lq : list Z) (n upto : Z) : Prop :=
  Zlength a = n+2 /\ Zlength p = n+2 /\
  Zlength rq = n+2 /\ Zlength lq = n+2 /\
  (forall k, 1 <= k <= n -> 1 <= Znth k a 0 <= 1000000000) /\
  Znth 0 p 0 = 0 /\
  (forall k, 0 <= k < upto ->
    Znth k p 0 = sum (sublist 1 (k+1) a) /\
    0 <= Znth k p 0 <= k*1000000000) /\
  (forall k, 1 <= k < upto ->
    Znth k rq 0 = Znth k a 0 - Znth (k-1) p 0 /\
    Znth k lq 0 = Znth k a 0 + Znth k p 0 /\
    -500000000000000 <= Znth k rq 0 <= 1000000000 /\
    1 <= Znth k lq 0 <= 500001000000000).

Definition RightGreater (v links : list Z) (n lo hi : Z) : Prop :=
  Zlength v = n+2 /\ Zlength links = n+2 /\
  forall i, lo <= i <= hi ->
    i < Znth i links 0 <= n+1 /\
    (Znth i links 0 <= n -> Znth i v 0 < Znth (Znth i links 0) v 0) /\
    (forall j, i < j < Znth i links 0 -> Znth j v 0 <= Znth i v 0).
Definition LeftGreater (v links : list Z) (n lo hi : Z) : Prop :=
  Zlength v = n+2 /\ Zlength links = n+2 /\
  forall i, lo <= i <= hi ->
    0 <= Znth i links 0 < i /\
    (0 < Znth i links 0 -> Znth i v 0 < Znth (Znth i links 0) v 0) /\
    (forall j, Znth i links 0 < j < i -> Znth j v 0 <= Znth i v 0).

(* Stack entries form a skyline; cap bounds points already discarded. *)
Definition RightSkyline (v st : list Z) (n i top cap : Z) : Prop :=
  (forall k, 0 <= k < top -> i < Znth k st 0 <= n) /\
  (forall k h, 0 <= k < h -> h < top ->
    Znth h st 0 < Znth k st 0 /\ Znth (Znth h st 0) v 0 < Znth (Znth k st 0) v 0) /\
  (forall j, i < j <= n -> Znth j v 0 <= cap \/
    exists k, 0 <= k < top /\ Znth k st 0 <= j /\ Znth j v 0 <= Znth (Znth k st 0) v 0).
Definition LeftSkyline (v st : list Z) (n i top cap : Z) : Prop :=
  (forall k, 0 <= k < top -> 1 <= Znth k st 0 < i) /\
  (forall k h, 0 <= k < h -> h < top ->
    Znth k st 0 < Znth h st 0 /\ Znth (Znth h st 0) v 0 < Znth (Znth k st 0) v 0) /\
  (forall j, 1 <= j < i -> Znth j v 0 <= cap \/
    exists k, 0 <= k < top /\ j <= Znth k st 0 /\ Znth j v 0 <= Znth (Znth k st 0) v 0).

Definition AttackMaximum (a : list Z) (upto maximum : Z) : Prop :=
  max_value_of_subset Z.le (fun k => 0 <= k < upto)
    (fun k => if Z.eq_dec k 0 then 0 else Znth k a 0) maximum.

Definition DungeonTables (a p rq lq nr nl : list Z) (n maximum : Z) : Prop :=
  DungeonSums a p rq lq n (n+1) /\
  RightGreater rq nr n 1 n /\ LeftGreater lq nl n 1 n /\
  AttackMaximum a (n+1) maximum.

(* A reached physical state whose removed monsters are exactly one interval. *)
Definition ClearedInterval (n : Z) (a x : list Z)
    (b y duration left right position power direction remaining : Z) : Prop :=
  exists s, clos_refl_trans HeroState (BattleEncounter n a x)
    {| hero_time := 0; hero_position := y; hero_power := b;
       hero_direction := 1; hero_alive := fun k => 1 <= k <= n |} s /\
    hero_time s = duration-remaining /\ hero_position s = position /\
    hero_power s = power /\ hero_direction s = direction /\
    (forall k, hero_alive s k <-> 1 <= k <= n /\ (k < left \/ right < k)).

Lemma coord_strict__physical_transitions : forall n x i j,
  Zlength x = n+2 -> mono_inc (sublist 1 (n+1) x) ->
  1 <= i < j -> j <= n -> Znth i x 0 < Znth j x 0.
Proof.
  intros n x i j Hlen Hmono Hij Hjn.
  unfold mono_inc in Hmono.
  assert (Hsl : Zlength (sublist 1 (n+1) x) = n) by
    (rewrite Zlength_sublist; lia).
  specialize (Hmono (i-1) (j-1) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite Znth_sublist in Hmono by lia. rewrite Znth_sublist in Hmono by lia.
  replace (i-1+1) with i in Hmono by lia.
  replace (j-1+1) with j in Hmono by lia. exact Hmono.
Qed.
Lemma sum_split__physical_transitions : forall a lo mid hi,
  0 <= lo <= mid -> mid <= hi <= Zlength a ->
  sum (sublist lo hi a) = sum (sublist lo mid a) + sum (sublist mid hi a).
Proof. intros. rewrite (sublist_split lo hi mid a) by lia. apply sum_app. Qed.
Lemma sum_one__physical_transitions : forall a i,
  0 <= i < Zlength a -> sum (sublist i (i+1) a) = Znth i a 0.
Proof. intros. rewrite (sublist_single 0) by lia. simpl. lia. Qed.
Lemma sum_empty__physical_transitions : forall a i,
  sum (sublist i i a) = 0.
Proof. intros. rewrite Zsublist_nil by lia. reflexivity. Qed.
Lemma next_right__physical_transitions : forall n x s l r,
  Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
  1<=l<=r+1 -> 0<=r<n -> hero_direction s=1 ->
  (forall k, hero_alive s k <-> 1<=k<=n /\ (k<l \/ r<k)) ->
  (forall k, 1<=k<l -> Znth k x 0<=hero_position s) ->
  hero_position s<Znth (r+1) x 0 -> NextEncounter n x s (r+1).
Proof.
  intros n x s l r Hlen Hmono Hl Hr Hd Halive Hbefore Hpos.
  unfold NextEncounter. rewrite Hd. split; [lia|]. split.
  - apply Halive. split; [lia|]. right. lia.
  - split; [nia|]. intros k Hkn Hlive Hforward.
    apply Halive in Hlive. destruct Hlive as [_ [Hkl|Hrk]].
    + specialize (Hbefore k ltac:(lia)). nia.
    + destruct (Z.eq_dec k (r+1)) as [->|Hneq]; [lia|].
      pose proof (coord_strict__physical_transitions n x (r+1) k Hlen Hmono ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma next_left__physical_transitions : forall n x s l r,
  Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
  1<l<=r+1 -> 0<=r<=n -> hero_direction s= -1 ->
  (forall k, hero_alive s k <-> 1<=k<=n /\ (k<l \/ r<k)) ->
  (forall k, r<k<=n -> hero_position s<=Znth k x 0) ->
  Znth (l-1) x 0<hero_position s -> NextEncounter n x s (l-1).
Proof.
  intros n x s l r Hlen Hmono Hl Hr Hd Halive Hafter Hpos.
  unfold NextEncounter. rewrite Hd. split; [lia|]. split.
  - apply Halive. split; [lia|]. left. lia.
  - split; [nia|]. intros k Hkn Hlive Hforward.
    apply Halive in Hlive. destruct Hlive as [_ [Hkl|Hrk]].
    + destruct (Z.eq_dec k (l-1)) as [->|Hneq]; [lia|].
      pose proof (coord_strict__physical_transitions n x k (l-1) Hlen Hmono ltac:(lia) ltac:(lia)). nia.
    + specialize (Hafter k ltac:(lia)). nia.
Qed.
Lemma battle_batch_right__physical_transitions : forall (n : Z) (a x : list Z) (s : HeroState) (l r w : Z),
  Zlength a=n+2 -> Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
  1<=l<=r+1 -> 0<=r<w -> w<=n -> hero_direction s=1 ->
  (forall k, hero_alive s k <-> 1<=k<=n /\ (k<l \/ r<k)) ->
  (forall k, 1<=k<l -> Znth k x 0<=hero_position s) ->
  hero_position s<Znth (r+1) x 0 ->
  (forall k, r<k<w -> Znth k a 0<=hero_power s+sum (sublist (r+1) k a)) ->
  hero_power s+sum (sublist (r+1) w a)<Znth w a 0 ->
  exists t, clos_refl_trans HeroState (BattleEncounter n a x) s t /\
  hero_time t=hero_time s+Znth w x 0-hero_position s /\
  hero_position t=Znth w x 0 /\
  hero_power t=hero_power s+sum (sublist (r+1) w a) /\
  hero_direction t= -1 /\
  (forall k, hero_alive t k <-> 1<=k<=n /\ (k<l \/ w<=k)).
Proof.
  intros n a x s l r w Ha Hx Hmono Hl Hr Hw Hd Halive Hbefore Hpos Hwin Hloss.
  remember (Z.to_nat (w-r-1)) as fuel eqn:Hfuel.
  assert (Hgap : w-r-1 = Z.of_nat fuel) by (subst fuel; rewrite Z2Nat.id; lia).
  clear Hfuel. revert s r Hl Hr Hd Halive Hbefore Hpos Hwin Hloss Hgap.
  induction fuel as [|fuel IH]; intros s r Hl Hr Hd Halive Hbefore Hpos Hwin Hloss Hgap.
  - assert (Heq : w=r+1) by (simpl in Hgap; lia). subst w.
    rewrite sum_empty__physical_transitions in Hloss.
    pose (t := {| hero_time:=hero_time s+Znth (r+1) x 0-hero_position s;
      hero_position:=Znth (r+1) x 0; hero_power:=hero_power s;
      hero_direction:= -1; hero_alive:=hero_alive s |}).
    exists t. split.
    + apply rt_step. exists (r+1). split.
      * eapply next_right__physical_transitions; eauto; lia.
      * unfold t; simpl. split; [rewrite Hd; ring|]. split; [reflexivity|].
        right. repeat apply conj; try lia. intros k; tauto.
    + unfold t; simpl. rewrite sum_empty__physical_transitions.
      repeat apply conj; try lia. intros k. rewrite Halive. lia.
  - assert (Hrw : r+1<w) by (rewrite Nat2Z.inj_succ in Hgap; lia).
    assert (Hsum : forall k, r+1<k<=w ->
      sum (sublist (r+1) k a) = Znth (r+1) a 0 + sum (sublist (r+2) k a)).
    { intros k Hk.
      rewrite (sum_split__physical_transitions a (r+1) (r+2) k) by lia.
      replace (r+2) with ((r+1)+1) at 1 by lia.
      rewrite sum_one__physical_transitions by lia. reflexivity. }
    assert (Hattack : Znth (r+1) a 0<=hero_power s).
    { specialize (Hwin (r+1) ltac:(lia)). rewrite sum_empty__physical_transitions in Hwin. lia. }
    pose (u := {| hero_time:=hero_time s+Znth (r+1) x 0-hero_position s;
      hero_position:=Znth (r+1) x 0; hero_power:=hero_power s+Znth (r+1) a 0;
      hero_direction:=1; hero_alive:=fun k => hero_alive s k /\ k<>r+1 |}).
    assert (Hstep : BattleEncounter n a x s u).
    { exists (r+1). split.
      - eapply next_right__physical_transitions; eauto; lia.
      - unfold u; simpl. split; [rewrite Hd; ring|]. split; [reflexivity|].
        left. repeat apply conj; try lia. intros k; tauto. }
    assert (Hu : forall k, hero_alive u k <-> 1<=k<=n /\ (k<l \/ r+1<k)).
    { intros k. unfold u; simpl. rewrite Halive. lia. }
    destruct (IH u (r+1) ltac:(lia) ltac:(lia) eq_refl Hu) as [t [Hrt Hprops]].
    + intros k Hk. unfold u; simpl.
      assert (Hcoord : Znth k x 0 < Znth (r+1) x 0) by
        (eapply coord_strict__physical_transitions; eauto; lia). lia.
    + unfold u; simpl. replace (r+1+1) with (r+2) by lia.
      eapply coord_strict__physical_transitions; eauto; lia.
    + intros k Hk. unfold u; simpl. specialize (Hwin k ltac:(lia)).
      rewrite Hsum in Hwin by lia. replace (r+1+1) with (r+2) by lia. lia.
    + unfold u; simpl. rewrite Hsum in Hloss by lia.
      replace (r+1+1) with (r+2) by lia. lia.
    + rewrite Nat2Z.inj_succ in Hgap. lia.
    + exists t. split; [eapply rt_trans; [apply rt_step; exact Hstep|exact Hrt]|].
      destruct Hprops as [Ht [Hp [Hb [Hd' Hal]]]].
      unfold u in *; simpl in *. try (replace (r+1+1) with (r+2) in Hb by lia). rewrite Hsum by lia.
      repeat apply conj; try lia. exact Hal.
Qed.
Lemma battle_batch_left__physical_transitions : forall (n : Z) (a x : list Z) (s : HeroState) (l r w : Z),
  Zlength a=n+2 -> Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
  1<=w<l -> l<=r+1 -> 0<=r<=n -> hero_direction s= -1 ->
  (forall k, hero_alive s k <-> 1<=k<=n /\ (k<l \/ r<k)) ->
  (forall k, r<k<=n -> hero_position s<=Znth k x 0) ->
  Znth (l-1) x 0<hero_position s ->
  (forall k, w<k<l -> Znth k a 0<=hero_power s+sum (sublist (k+1) l a)) ->
  hero_power s+sum (sublist (w+1) l a)<Znth w a 0 ->
  exists t, clos_refl_trans HeroState (BattleEncounter n a x) s t /\
  hero_time t=hero_time s+hero_position s-Znth w x 0 /\
  hero_position t=Znth w x 0 /\
  hero_power t=hero_power s+sum (sublist (w+1) l a) /\
  hero_direction t=1 /\
  (forall k, hero_alive t k <-> 1<=k<=n /\ (k<=w \/ r<k)).
Proof.
  intros n a x s l r w Ha Hx Hmono Hl Hlr Hr Hd Halive Hafter Hpos Hwin Hloss.
  remember (Z.to_nat (l-w-1)) as fuel eqn:Hfuel.
  assert (Hgap : l-w-1 = Z.of_nat fuel) by (subst fuel; rewrite Z2Nat.id; lia).
  clear Hfuel. revert s l Hl Hlr Hd Halive Hafter Hpos Hwin Hloss Hgap.
  induction fuel as [|fuel IH]; intros s l Hl Hlr Hd Halive Hafter Hpos Hwin Hloss Hgap.
  - assert (Heq : l=w+1) by (simpl in Hgap; lia). subst l.
    rewrite sum_empty__physical_transitions in Hloss.
    pose (t := {| hero_time:=hero_time s+hero_position s-Znth w x 0;
      hero_position:=Znth w x 0; hero_power:=hero_power s;
      hero_direction:=1; hero_alive:=hero_alive s |}).
    exists t. split.
    + apply rt_step. exists w. split.
      * replace w with ((w+1)-1) by lia.
        eapply next_left__physical_transitions; eauto; lia.
      * unfold t; simpl. split; [rewrite Hd; ring|]. split; [reflexivity|].
        right. repeat apply conj; try lia. intros k; tauto.
    + unfold t; simpl. rewrite sum_empty__physical_transitions.
      repeat apply conj; try lia. intros k. rewrite Halive. lia.
  - assert (Hwl : w<l-1) by (rewrite Nat2Z.inj_succ in Hgap; lia).
    assert (Hsum : forall k, w<=k<l-1 ->
      sum (sublist (k+1) l a) = sum (sublist (k+1) (l-1) a)+Znth (l-1) a 0).
    { intros k Hk. rewrite (sum_split__physical_transitions a (k+1) (l-1) l) by lia.
      pose proof (sum_one__physical_transitions a (l-1) ltac:(lia)) as Hone.
      replace (l-1+1) with l in Hone by lia. rewrite Hone. reflexivity. }
    assert (Hattack : Znth (l-1) a 0<=hero_power s).
    { specialize (Hwin (l-1) ltac:(lia)).
      replace (l-1+1) with l in Hwin by lia.
      rewrite sum_empty__physical_transitions in Hwin. lia. }
    pose (u := {| hero_time:=hero_time s+hero_position s-Znth (l-1) x 0;
      hero_position:=Znth (l-1) x 0; hero_power:=hero_power s+Znth (l-1) a 0;
      hero_direction:= -1; hero_alive:=fun k => hero_alive s k /\ k<>l-1 |}).
    assert (Hstep : BattleEncounter n a x s u).
    { exists (l-1). split.
      - eapply next_left__physical_transitions; eauto; lia.
      - unfold u; simpl. split; [rewrite Hd; ring|]. split; [reflexivity|].
        left. repeat apply conj; try lia. intros k; tauto. }
    assert (Hu : forall k, hero_alive u k <-> 1<=k<=n /\ (k<l-1 \/ r<k)).
    { intros k. unfold u; simpl. rewrite Halive. lia. }
    destruct (IH u (l-1) ltac:(lia) ltac:(lia) eq_refl Hu) as [t [Hrt Hprops]].
    + intros k Hk. unfold u; simpl.
      assert (Hcoord : Znth (l-1) x 0 < Znth k x 0) by
        (eapply coord_strict__physical_transitions; eauto; lia). lia.
    + unfold u; simpl. eapply coord_strict__physical_transitions; eauto; lia.
    + intros k Hk. unfold u; simpl. specialize (Hwin k ltac:(lia)).
      rewrite Hsum in Hwin by lia. lia.
    + unfold u; simpl. rewrite Hsum in Hloss by lia. lia.
    + rewrite Nat2Z.inj_succ in Hgap. lia.
    + exists t. split; [eapply rt_trans; [apply rt_step; exact Hstep|exact Hrt]|].
      destruct Hprops as [Ht [Hp [Hb [Hd' Hal]]]].
      unfold u in *; simpl in *. try (replace (r+1+1) with (r+2) in Hb by lia). rewrite Hsum by lia.
      repeat apply conj; try lia. exact Hal.
Qed.
Lemma prefix_difference__physical_transitions : forall n a p rq lq lo hi,
  DungeonSums a p rq lq n (n+1) -> 0<=lo<=hi -> hi<=n ->
  Znth hi p 0-Znth lo p 0 = sum (sublist (lo+1) (hi+1) a).
Proof.
  intros n a p rq lq lo hi Hs Hrange Hhi.
  destruct Hs as [Ha [Hp [Hr [Hl [Hat [H0 [Hprefix Hreq]]]]]]].
  destruct (Hprefix lo ltac:(lia)) as [Hlo _].
  destruct (Hprefix hi ltac:(lia)) as [Hhigh _].
  pose proof (sum_split__physical_transitions a 1 (lo+1) (hi+1) ltac:(lia) ltac:(lia)).
  lia.
Qed.
Lemma sum_bounds__physical_transitions : forall n a lo hi,
  Zlength a=n+2 ->
  (forall k, 1<=k<=n -> 1<=Znth k a 0<=1000000000) ->
  1<=lo<=hi -> hi<=n+1 ->
  0<=sum (sublist lo hi a)<=(hi-lo)*1000000000.
Proof.
  intros n a lo hi Ha Hat Hlo Hhi.
  pose proof (sum_bound 1000000000 (sublist lo hi a)) as Hbound.
  assert (Hpoint : forall i, 0<=i -> 0<=Znth i (sublist lo hi a) 0<=1000000000).
  { intros i Hi. destruct (Z_lt_dec i (hi-lo)) as [Hlt|Hge].
    - rewrite Znth_sublist by lia. specialize (Hat (i+lo) ltac:(lia)). lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  specialize (Hbound Hpoint). rewrite <- Zlength_correct in Hbound.
  rewrite Zlength_sublist in Hbound by lia. exact Hbound.
Qed.
Lemma power_bounds__physical_transitions : forall n a p rq lq b lo hi,
  DungeonSums a p rq lq n (n+1) -> n<=500000 ->
  1<=b<=1000000000 -> 1<=lo<=hi -> hi<=n+1 ->
  1<=b+sum (sublist lo hi a)<=500001000000000.
Proof.
  intros n a p rq lq b lo hi Hs Hn Hb Hlo Hhi.
  destruct Hs as [Ha [_ [_ [_ [Hat _]]]]].
  pose proof (sum_bounds__physical_transitions n a lo hi Ha Hat Hlo Hhi). lia.
Qed.
Lemma power_right__physical_transitions : forall n a p rq lq b power l r w,
  DungeonSums a p rq lq n (n+1) ->
  1<=l<=r+1 -> r<w<=n ->
  power=b+sum (sublist l (r+1) a) ->
  power+Znth (w-1) p 0-Znth r p 0=b+sum (sublist l w a).
Proof.
  intros n a p rq lq b power l r w Hs Hl Hw Hpow.
  pose proof (prefix_difference__physical_transitions n a p rq lq r (w-1) Hs ltac:(lia) ltac:(lia)) as Hdiff.
  replace (w-1+1) with w in Hdiff by lia.
  pose proof Hs as Hs'. destruct Hs' as [Ha _].
  pose proof (sum_split__physical_transitions a l (r+1) w ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma power_left__physical_transitions : forall n a p rq lq b power l r w,
  DungeonSums a p rq lq n (n+1) ->
  1<=w<l -> l<=r+1 -> r<=n ->
  power=b+sum (sublist l (r+1) a) ->
  power+Znth (l-1) p 0-Znth w p 0=b+sum (sublist (w+1) (r+1) a).
Proof.
  intros n a p rq lq b power l r w Hs Hw Hlr Hr Hpow.
  pose proof (prefix_difference__physical_transitions n a p rq lq w (l-1) Hs ltac:(lia) ltac:(lia)) as Hdiff.
  replace (l-1+1) with l in Hdiff by lia.
  pose proof Hs as Hs'. destruct Hs' as [Ha _].
  pose proof (sum_split__physical_transitions a (w+1) l (r+1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma cleared_right__physical_transitions : forall n a x p rq lq b y duration l r position power direction remaining w,
  DungeonSums a p rq lq n (n+1) -> Zlength x=n+2 ->
  mono_inc (sublist 1 (n+1) x) -> 1<=l<=r+1 -> 0<=r<w -> w<=n ->
  direction=1 -> (1<l -> Znth (l-1) x 0<=position) ->
  position<Znth (r+1) x 0 ->
  (forall k, r+1<=k<w -> Znth k rq 0<=power-Znth r p 0) ->
  power-Znth r p 0<Znth w rq 0 ->
  ClearedInterval n a x b y duration l r position power direction remaining ->
  ClearedInterval n a x b y duration l (w-1) (Znth w x 0)
    (power+Znth (w-1) p 0-Znth r p 0) (-1)
    (remaining-(Znth w x 0-position)).
Proof.
  intros n a x p rq lq b y duration l r position power direction remaining w Hs Hx Hmono Hl Hr Hw Hd Hbefore Hpos Hwin Hloss Hclear.
  pose proof Hs as Hs'. destruct Hs' as [Ha [_ [_ [_ [_ [_ [_ Hreq]]]]]]].
  destruct Hclear as [s [Hreach [Ht [Hp [Hb [Hdir Halive]]]]]].
  assert (Hbefore' : forall k, 1<=k<l -> Znth k x 0<=hero_position s).
  { intros k Hk. specialize (Hbefore ltac:(lia)).
    destruct (Z.eq_dec k (l-1)) as [Heq|Hneq]; [subst k; lia|].
    pose proof (coord_strict__physical_transitions n x k (l-1) Hx Hmono ltac:(lia) ltac:(lia)). lia. }
  assert (Hwin' : forall k, r<k<w -> Znth k a 0<=hero_power s+sum (sublist (r+1) k a)).
  { intros k Hk. destruct (Hreq k ltac:(lia)) as [Hq _].
    pose proof (prefix_difference__physical_transitions n a p rq lq r (k-1) Hs ltac:(lia) ltac:(lia)) as Hdiff.
    replace (k-1+1) with k in Hdiff by lia.
    specialize (Hwin k ltac:(lia)). lia. }
  assert (Hloss' : hero_power s+sum (sublist (r+1) w a)<Znth w a 0).
  { destruct (Hreq w ltac:(lia)) as [Hq _].
    pose proof (prefix_difference__physical_transitions n a p rq lq r (w-1) Hs ltac:(lia) ltac:(lia)) as Hdiff.
    replace (w-1+1) with w in Hdiff by lia. lia. }
  destruct (battle_batch_right__physical_transitions n a x s l r w Ha Hx Hmono Hl Hr Hw ltac:(lia) Halive Hbefore' ltac:(lia) Hwin' Hloss') as [t [Hsteps [Htt [Htp [Htb [Htd Hta]]]]]].
  pose proof (prefix_difference__physical_transitions n a p rq lq r (w-1) Hs ltac:(lia) ltac:(lia)) as Hdiff.
  replace (w-1+1) with w in Hdiff by lia.
  exists t. split; [eapply rt_trans; eauto|].
  repeat apply conj; try lia. intros k. rewrite Hta. lia.
Qed.
Lemma cleared_left__physical_transitions : forall n a x p rq lq b y duration l r position power direction remaining w,
  DungeonSums a p rq lq n (n+1) -> Zlength x=n+2 ->
  mono_inc (sublist 1 (n+1) x) -> 1<=w<l -> l<=r+1 -> 0<=r<=n ->
  direction= -1 -> (r<n -> position<=Znth (r+1) x 0) ->
  Znth (l-1) x 0<position ->
  (forall k, w<k<=l-1 -> Znth k lq 0<=power+Znth (l-1) p 0) ->
  power+Znth (l-1) p 0<Znth w lq 0 ->
  ClearedInterval n a x b y duration l r position power direction remaining ->
  ClearedInterval n a x b y duration (w+1) r (Znth w x 0)
    (power+Znth (l-1) p 0-Znth w p 0) 1
    (remaining-(position-Znth w x 0)).
Proof.
  intros n a x p rq lq b y duration l r position power direction remaining w Hs Hx Hmono Hw Hlr Hr Hd Hafter Hpos Hwin Hloss Hclear.
  pose proof Hs as Hs'. destruct Hs' as [Ha [_ [_ [_ [_ [_ [_ Hreq]]]]]]].
  destruct Hclear as [s [Hreach [Ht [Hp [Hb [Hdir Halive]]]]]].
  assert (Hafter' : forall k, r<k<=n -> hero_position s<=Znth k x 0).
  { intros k Hk. specialize (Hafter ltac:(lia)).
    destruct (Z.eq_dec k (r+1)) as [Heq|Hneq]; [subst k; lia|].
    pose proof (coord_strict__physical_transitions n x (r+1) k Hx Hmono ltac:(lia) ltac:(lia)). lia. }
  assert (Hwin' : forall k, w<k<l -> Znth k a 0<=hero_power s+sum (sublist (k+1) l a)).
  { intros k Hk. destruct (Hreq k ltac:(lia)) as [_ [Hq _]].
    pose proof (prefix_difference__physical_transitions n a p rq lq k (l-1) Hs ltac:(lia) ltac:(lia)) as Hdiff.
    replace (l-1+1) with l in Hdiff by lia.
    specialize (Hwin k ltac:(lia)). lia. }
  assert (Hloss' : hero_power s+sum (sublist (w+1) l a)<Znth w a 0).
  { destruct (Hreq w ltac:(lia)) as [_ [Hq _]].
    pose proof (prefix_difference__physical_transitions n a p rq lq w (l-1) Hs ltac:(lia) ltac:(lia)) as Hdiff.
    replace (l-1+1) with l in Hdiff by lia. lia. }
  destruct (battle_batch_left__physical_transitions n a x s l r w Ha Hx Hmono Hw Hlr Hr ltac:(lia) Halive Hafter' ltac:(lia) Hwin' Hloss') as [t [Hsteps [Htt [Htp [Htb [Htd Hta]]]]]].
  pose proof (prefix_difference__physical_transitions n a p rq lq w (l-1) Hs ltac:(lia) ltac:(lia)) as Hdiff.
  replace (l-1+1) with l in Hdiff by lia.
  exists t. split; [eapply rt_trans; eauto|].
  repeat apply conj; try lia. intros k. rewrite Hta. lia.
Qed.
Lemma coordinate_le__right_final : forall n x i j,
 Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
 1<=i<=j -> j<=n -> Znth i x 0 <= Znth j x 0.
Proof.
 intros. destruct (Z.eq_dec i j); subst; try lia.
 pose proof (coord_strict__physical_transitions n x i j H H0 ltac:(lia) H2). lia.
Qed.
Lemma interval_sum_first__right_final : forall a lo hi,
 0<=lo<hi -> hi<=Zlength a ->
 sum(sublist lo hi a)=Znth lo a 0+sum(sublist (lo+1) hi a).
Proof.
 intros. rewrite (sum_split__physical_transitions a lo (lo+1) hi) by lia.
 rewrite (sublist_single 0 lo a) by lia. cbn [ListLib.sum fold_right]. lia.
Qed.
Lemma right_win_step__right_final : forall n a x b y d l r pos pow rem,
 Zlength x=n+2 -> mono_inc(sublist 1 (n+1) x) ->
 0<=r<n -> 1<=l<=r+1 ->
 ClearedInterval n a x b y d l r pos pow 1 rem ->
 (forall k, 1<=k<l -> Znth k x 0<=pos) ->
 (forall k, r<k<=n -> pos<Znth k x 0) ->
 Znth (r+1) a 0<=pow ->
 ClearedInterval n a x b y d l (r+1) (Znth (r+1) x 0)
 (pow+Znth (r+1) a 0) 1 (rem-(Znth (r+1) x 0-pos)).
Proof.
 intros n a x b y d l r pos pow rem HX HM Hr Hl HC HL HR HW.
 destruct HC as (s&HT&Htime&Hpos&Hpow&Hdir&Halive).
 exists {|hero_time:=hero_time s+(Znth (r+1) x 0-pos);
 hero_position:=Znth (r+1) x 0; hero_power:=pow+Znth (r+1) a 0;
 hero_direction:=1; hero_alive:=fun k=>1<=k<=n /\ (k<l \/ r+1<k)|}.
 split.
 - eapply rt_trans; [exact HT|]. apply rt_step.
   exists (r+1). split.
   + unfold NextEncounter. rewrite Hpos,Hdir. cbn -[Z.mul Z.sub Z.add].
     split; [lia|]. split.
     * apply Halive. split; [lia|]. right. lia.
     * split; [specialize(HR (r+1) ltac:(lia)); lia|].
       intros k Hk Hlive Hdist. apply Halive in Hlive.
       destruct Hlive as [_ [Hleft|Hright]].
       -- specialize(HL k ltac:(lia)). lia.
       -- pose proof(coordinate_le__right_final n x (r+1) k HX HM ltac:(lia) ltac:(lia)). lia.
   + cbn -[Z.mul Z.sub Z.add]. rewrite Hpos,Hpow,Hdir. split; [lia|]. split; [reflexivity|].
     left. split; [exact HW|]. split; [reflexivity|]. split; [reflexivity|].
     intros k. rewrite Halive. intuition lia.
 - cbn -[Z.mul Z.sub Z.add]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
   split; [reflexivity|]. intros; tauto.
Qed.
Lemma right_terminal_run__right_final : forall (n : Z) (a x : list Z) (b y d l r pos pow rem e : Z),
 Zlength a=n+2 -> Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
 0<=r<=e -> e<=n -> 1<=l<=r+1 -> 0<=rem ->
 ClearedInterval n a x b y d l r pos pow 1 rem ->
 (forall k, 1<=k<l -> Znth k x 0<=pos) ->
 (forall k, r<k<=n -> pos<Znth k x 0) ->
 (forall k, r<k<=e -> Znth k a 0<=pow+sum(sublist (r+1) k a)) ->
 (r<e -> Znth e x 0-pos<=rem) ->
 (e<n -> rem<Znth (e+1) x 0-pos) ->
 BraveResult n a x b y d (pow+sum(sublist (r+1) (e+1) a)).
Proof.
 intros n a x b y d l r pos pow rem e HA HX HM Hr He Hl Hrem HC HL HR HW HE Hcut.
 remember (Z.to_nat(e-r)) as count eqn:Hcount.
 revert r pos pow rem Hcount Hr Hl Hrem HC HL HR HW HE Hcut.
 induction count as [|count IH]; intros r pos pow rem Hcount Hr Hl Hrem HC HL HR HW HE Hcut.
 - assert(r=e) by (apply (f_equal Z.of_nat) in Hcount; rewrite Z2Nat.id in Hcount by lia; cbn in Hcount; lia).
   subst r. rewrite Zsublist_nil by lia. cbn [ListLib.sum fold_right]. rewrite Z.add_0_r.
   destruct HC as (s&HT&Htime&Hpos&Hpow&Hdir&Halive).
   exists s. split; [exact HT|]. split; [lia|]. split; [exact Hpow|].
   intros j Hnext. unfold NextEncounter in Hnext.
   destruct Hnext as (Hj&Hlive&Hdist&Hnear).
   rewrite Hpos,Hdir in *. cbn -[Z.mul Z.sub Z.add] in *.
   apply Halive in Hlive. destruct Hlive as [_ [Hleft|Hright]].
   + specialize(HL j ltac:(lia)). lia.
   + pose proof(Hcut ltac:(lia)).
     pose proof(coordinate_le__right_final n x (e+1) j HX HM ltac:(lia) ltac:(lia)). lia.
 - assert(Hre:r<e).
   { apply (f_equal Z.of_nat) in Hcount. rewrite Z2Nat.id in Hcount by lia. rewrite Nat2Z.inj_succ in Hcount. lia. }
   assert(Hfirst:Znth (r+1) a 0<=pow).
   { specialize(HW (r+1) ltac:(lia)). rewrite Zsublist_nil in HW by lia. cbn [ListLib.sum fold_right] in HW. lia. }
   assert(Hnew:=right_win_step__right_final n a x b y d l r pos pow rem HX HM ltac:(lia) Hl HC HL HR Hfirst).
   assert(Hmove:Znth (r+1) x 0-pos<=rem).
   { specialize(HE Hre). pose proof(coordinate_le__right_final n x (r+1) e HX HM ltac:(lia) ltac:(lia)). lia. }
   pose proof (IH (r+1) (Znth (r+1) x 0) (pow+Znth (r+1) a 0)
    (rem-(Znth (r+1) x 0-pos))) as HT.
   rewrite (interval_sum_first__right_final a (r+1) (e+1)) by lia.
   replace (pow+(Znth (r+1) a 0+sum(sublist (r+1+1) (e+1) a))) with
    (pow+Znth (r+1) a 0+sum(sublist (r+1+1) (e+1) a)) by lia.
   apply HT.
   + apply Nat2Z.inj. rewrite Z2Nat.id by lia.
     apply (f_equal Z.of_nat) in Hcount. rewrite Z2Nat.id in Hcount by lia.
     rewrite Nat2Z.inj_succ in Hcount. lia.
   + lia.
   + lia.
   + lia.
   + exact Hnew.
   + intros k Hk. specialize(HL k Hk). specialize(HR (r+1) ltac:(lia)). lia.
   + intros k Hk. apply coord_strict__physical_transitions with n; auto; lia.
   + intros k Hk. specialize(HW k ltac:(lia)).
     rewrite interval_sum_first__right_final in HW by lia. lia.
   + intros _. specialize(HE Hre). lia.
   + intros Hn. specialize(Hcut Hn). lia.
Qed.
Lemma right_return__right_final : forall n a x p rq lq b y d l r pos pow rem e,
 DungeonSums a p rq lq n (n+1) -> Zlength x=n+2 ->
 mono_inc(sublist 1 (n+1) x) -> 0<=r<=e -> e<=n -> 1<=l<=r+1 -> 0<=rem ->
 ClearedInterval n a x b y d l r pos pow 1 rem ->
 (1<l -> Znth (l-1) x 0<=pos) ->
 (r<n -> pos<Znth (r+1) x 0) ->
 (forall k, r<k<=e -> Znth k a 0<=pow+sum(sublist (r+1) k a)) ->
 (forall k, 1<=k<=e -> Znth k x 0<=pos+rem) ->
 (forall k, e<k<=n -> pos+rem<Znth k x 0) ->
 BraveResult n a x b y d (pow+Znth e p 0-Znth r p 0).
Proof.
 intros n a x p rq lq b y d l r pos pow rem e HS HX HM Hr He Hl Hrem HC HL HR HW Hlo Hhi.
 replace (pow+Znth e p 0-Znth r p 0) with (pow+(Znth e p 0-Znth r p 0)) by lia.
 rewrite (prefix_difference__physical_transitions n a p rq lq r e HS Hr He).
 eapply right_terminal_run__right_final; try eassumption.
 - exact (proj1 HS).
 - intros k Hk. pose proof(HL ltac:(lia)).
   pose proof(coordinate_le__right_final n x k (l-1) HX HM ltac:(lia) ltac:(lia)). lia.
 - intros k Hk. pose proof(HR ltac:(lia)).
   pose proof(coordinate_le__right_final n x (r+1) k HX HM ltac:(lia) ltac:(lia)). lia.
 - intros Hre. specialize(Hlo e ltac:(lia)). lia.
 - intros Hen. specialize(Hhi (e+1) ltac:(lia)). lia.
Qed.
Lemma threshold_wins__right_final : forall n a p rq lq r e pow wall,
 DungeonSums a p rq lq n (n+1) -> 0<=r<=e -> e<=n -> e<wall ->
 (forall k, r+1<=k<wall -> Znth k rq 0<=pow-Znth r p 0) ->
 forall k, r<k<=e -> Znth k a 0<=pow+sum(sublist (r+1) k a).
Proof.
 intros n a p rq lq r e pow wall HS Hr He Hew HW k Hk.
 pose proof(HS) as HS0.
 destruct HS as (HA&HP&HR&HL&Hatt&H0&Hpref&Hreq).
 specialize(HW k ltac:(lia)). destruct(Hreq k ltac:(lia)) as (Hq&_).
 pose proof(prefix_difference__physical_transitions n a p rq lq r (k-1) HS0 ltac:(lia) ltac:(lia)) as Hsum.
 replace (k-1+1) with k in Hsum by lia. lia.
Qed.
Lemma maximum_wins__right_final : forall n a p rq lq r e pow maximum,
 DungeonSums a p rq lq n (n+1) -> AttackMaximum a (n+1) maximum ->
 0<=r<=e -> e<=n -> maximum<=pow ->
 forall k, r<k<=e -> Znth k a 0<=pow+sum(sublist (r+1) k a).
Proof.
 intros n a p rq lq r e pow maximum HS HM Hr He Hpow k Hk.
 destruct HS as (HA&HP&HR&HL&Hatt&H0&Hpref&Hreq).
 unfold AttackMaximum, max_value_of_subset in HM.
 destruct HM as (j&[Hj Hmax]&Hvalue).
 assert (Hkin : 0<=k<n+1) by lia.
 specialize(Hmax k Hkin). rewrite Hvalue in Hmax.
 destruct(Z.eq_dec k 0); [lia|].
 pose proof(sum_bounds__physical_transitions n a (r+1) k HA Hatt ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma right_power_bounds__right_final : forall n a p rq lq b l r e pow,
 DungeonSums a p rq lq n (n+1) -> 1<=b<=1000000000 -> n<=500000 ->
 1<=l<=r+1 -> 0<=r<=e -> e<=n ->
 pow=b+sum(sublist l (r+1) a) ->
 1<=pow+Znth e p 0-Znth r p 0<=500001000000000.
Proof.
 intros n a p rq lq b l r e pow HS Hb Hn Hl Hr He Hpow.
 pose proof(proj1 HS) as HA.
 pose proof HS as HS0. destruct HS0 as (_&_&_&_&Hatt&_).
 pose proof(prefix_difference__physical_transitions n a p rq lq r e HS Hr He) as HP.
 pose proof(sum_split__physical_transitions a l (r+1) (e+1) ltac:(lia) ltac:(lia)) as Hsum.
 pose proof(sum_bounds__physical_transitions n a l (e+1) HA Hatt ltac:(lia) ltac:(lia)) as HB. lia.
Qed.
Lemma sum_last__left_final : forall a lo hi,
  0 <= lo < hi -> hi <= Zlength a ->
  sum (sublist lo hi a) = sum (sublist lo (hi-1) a)+Znth (hi-1) a 0.
Proof.
  intros. rewrite (sum_split__physical_transitions a lo (hi-1) hi) by lia.
  assert (Hsingle : sublist (hi-1) hi a = [Znth (hi-1) a 0]).
  { replace hi with ((hi-1)+1) at 2 by lia. apply sublist_single. lia. }
  rewrite Hsingle. change (sum (sublist lo (hi-1) a) + (Znth (hi-1) a 0 + 0) = sum (sublist lo (hi-1) a) + Znth (hi-1) a 0). lia.
Qed.
Lemma prefix_difference__left_final : forall a p rq lq n lo hi,
  DungeonSums a p rq lq n (n+1) -> 1 <= lo <= hi -> hi <= n+1 ->
  Znth (hi-1) p 0 - Znth (lo-1) p 0 = sum (sublist lo hi a).
Proof.
  intros a p rq lq n lo hi Hs Hlo Hhi.
  destruct Hs as (Ha & Hp & Hr & Hl & Hb & Hz & Hsum & Hreq).
  destruct (Hsum (hi-1) ltac:(lia)) as [H1 _].
  destruct (Hsum (lo-1) ltac:(lia)) as [H2 _].
  replace (hi-1+1) with hi in H1 by lia.
  replace (lo-1+1) with lo in H2 by lia.
  pose proof (sum_split__physical_transitions a 1 lo hi ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma final_power_bounds__left_final : forall n a p rq lq b pow l r e,
  DungeonSums a p rq lq n (n+1) -> 1<=b<=1000000000 -> n<=500000 ->
  1<=e<=l -> l<=r+1 -> r<=n ->
  pow=b+sum (sublist l (r+1) a) ->
  1<=pow+Znth (l-1) p 0-Znth (e-1) p 0<=500001000000000.
Proof.
  intros n a p rq lq b pow l r e Hs Hb Hn He Hlr Hr Hp.
  pose proof (prefix_difference__left_final a p rq lq n e l Hs He ltac:(lia)) as Hd.
  destruct Hs as (Ha & Hpl & Hrq & Hlq & Hab & Hzero & Hsum & Hreq).
  pose proof (sum_bounds__physical_transitions n a e (r+1) Ha Hab ltac:(lia) ltac:(lia)) as Hbounds.
  pose proof (sum_split__physical_transitions a e l (r+1) ltac:(lia) ltac:(lia)) as Hsplit.
  lia.
Qed.
Lemma left_terminal_run__left_final : forall (n : Z) (a x : list Z) (b y d l r pos pow rem e : Z),
  Zlength a=n+2 -> Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
  1<=e<=l -> l<=r+1 -> 0<=r<=n -> 0<=rem ->
  ClearedInterval n a x b y d l r pos pow (-1) rem ->
  (forall k, r<k<=n -> pos<=Znth k x 0) ->
  (forall k, 1<=k<l -> Znth k x 0<pos) ->
  (forall k, e<=k<l -> Znth k a 0<=pow+sum (sublist (k+1) l a)) ->
  (e<l -> pos-Znth e x 0<=rem) ->
  (1<e -> rem<pos-Znth (e-1) x 0) ->
  BraveResult n a x b y d (pow+sum (sublist e l a)).
Proof.
  intros n a x b y d l r pos pow rem e Ha Hx Hinc.
  remember (Z.to_nat (l-e)) as m eqn:Hm.
  revert l r pos pow rem e Hm.
  induction m as [|m IH]; intros l r pos pow rem e Hm He Hlr Hr Hrem Hclear Hright Hleft Hwin Hreach Hcut.
  - assert (l=e) by lia. subst l.
    rewrite Zsublist_nil by lia. change (BraveResult n a x b y d (pow+0)).
    destruct Hclear as (s & Hpath & Htime & Hpos & Hpow & Hdir & Halive).
    exists s. split; [exact Hpath|]. split; [lia|]. split; [lia|].
    intros j (Hj & Hlive & Hforward & Hnearest).
    apply Halive in Hlive. rewrite Hdir, Hpos in *.
    destruct Hlive as [_ [Hjleft|Hjright]].
    + assert (1<e) by lia. specialize (Hcut H).
      destruct (Z.eq_dec j (e-1)).
      * subst j. lia.
      * pose proof (coord_strict__physical_transitions n x j (e-1) Hx Hinc ltac:(lia) ltac:(lia)). lia.
    + specialize (Hright j ltac:(lia)). lia.
  - assert (Hel : e<l) by lia.
    assert (Hj : 1<=l-1<=n) by lia.
    assert (Hnear : Znth (l-1) x 0<pos) by (apply Hleft; lia).
    assert (Hfit : pos-Znth (l-1) x 0<=rem).
    { specialize (Hreach Hel). destruct (Z.eq_dec e (l-1)).
      - subst e. exact Hreach.
      - pose proof (coord_strict__physical_transitions n x e (l-1) Hx Hinc ltac:(lia) ltac:(lia)). lia. }
    assert (Hattack : Znth (l-1) a 0<=pow).
    { specialize (Hwin (l-1) ltac:(lia)). replace (l-1+1) with l in Hwin by lia.
      rewrite Zsublist_nil in Hwin by lia. change (Znth (l-1) a 0<=pow+0) in Hwin. lia. }
    assert (Hnextclear : ClearedInterval n a x b y d (l-1) r (Znth (l-1) x 0)
      (pow+Znth (l-1) a 0) (-1) (rem-pos+Znth (l-1) x 0)).
    { destruct Hclear as (s & Hpath & Htime & Hpos & Hpow & Hdir & Halive).
      exists {| hero_time:=d-rem+pos-Znth (l-1) x 0;
                hero_position:=Znth (l-1) x 0; hero_power:=pow+Znth (l-1) a 0;
                hero_direction:= -1;
                hero_alive:=fun k => 1<=k<=n /\ (k<l-1 \/ r<k) |}.
      split.
      - eapply rt_trans; [exact Hpath|]. apply rt_step.
        exists (l-1). split.
        + unfold NextEncounter. repeat split.
          * lia.
          * lia.
          * apply Halive. split; [exact Hj|]. left. lia.
          * rewrite Hdir,Hpos. nia.
          * intros k Hk Hlive Hforward. apply Halive in Hlive.
            rewrite Hdir,Hpos in *. destruct Hlive as [_ [Hkl|Hkr]].
            -- destruct (Z.eq_dec k (l-1)); [subst; lia|].
               pose proof (coord_strict__physical_transitions n x k (l-1) Hx Hinc ltac:(lia) ltac:(lia)). nia.
            -- specialize (Hright k ltac:(lia)). nia.
        + split.
          * change (d-rem+pos-Znth (l-1) x 0 = hero_time s + hero_direction s * (Znth (l-1) x 0 - hero_position s)).
            rewrite Htime,Hdir,Hpos. lia.
          * split; [reflexivity|]. left. split.
            -- rewrite Hpow. exact Hattack.
            -- split.
               ++ change (pow+Znth (l-1) a 0 = hero_power s+Znth (l-1) a 0). rewrite Hpow. reflexivity.
               ++ split.
                  ** change (-1 = hero_direction s). lia.
                  ** intros k. change ((1<=k<=n /\ (k<l-1 \/ r<k)) <-> hero_alive s k /\ k<>l-1).
                     rewrite Halive. lia.
      - cbv beta iota zeta delta [hero_time hero_position hero_power hero_direction hero_alive]. repeat split; try lia. }
    assert (Hsum : sum (sublist e l a)=sum (sublist e (l-1) a)+Znth (l-1) a 0).
    { apply sum_last__left_final; lia. }
    replace (pow+sum (sublist e l a)) with
      ((pow+Znth (l-1) a 0)+sum (sublist e (l-1) a)) by lia.
    eapply IH with (r:=r) (pos:=Znth (l-1) x 0) (rem:=rem-pos+Znth (l-1) x 0).
    + lia.
    + lia.
    + lia.
    + exact Hr.
    + lia.
    + exact Hnextclear.
    + intros k Hk. specialize (Hright k Hk). lia.
    + intros k Hk. apply coord_strict__physical_transitions with (n:=n); try assumption; lia.
    + intros k Hk. specialize (Hwin k ltac:(lia)).
      pose proof (sum_last__left_final a (k+1) l ltac:(lia) ltac:(lia)). lia.
    + intros Helt. specialize (Hreach Hel). lia.
    + intros He1. specialize (Hcut He1). lia.
Qed.
Lemma left_rank_finish__left_final : forall n a x p rq lq nr nl maximum b y d l r pos pow rem q,
  DungeonTables a p rq lq nr nl n maximum ->
  Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
  0<=q<=n -> q+1<=l -> l<=r+1 -> 0<=r<=n -> 0<=rem ->
  (forall k, 1<=k<=q -> Znth k x 0<=pos-rem-1) ->
  (forall k, q<k<=n -> pos-rem-1<Znth k x 0) ->
  (1<l -> Znth (l-1) x 0<pos) ->
  (r<n -> pos<=Znth (r+1) x 0) ->
  (maximum<=pow \/ forall k, q<k<l -> Znth k lq 0<=pow+Znth (l-1) p 0) ->
  ClearedInterval n a x b y d l r pos pow (-1) rem ->
  BraveResult n a x b y d (pow+Znth (l-1) p 0-Znth ((q+1)-1) p 0).
Proof.
  intros n a x p rq lq nr nl maximum b y d l r pos pow rem q Htables Hx Hinc Hq Hql Hlr Hr Hrem Hlow Hhigh Hleft Hright Hstrength Hclear.
  destruct Htables as [Hs [Hrg [Hlg Hmaximum]]].
  pose proof Hs as Hs_copy.
  destruct Hs_copy as (Ha & Hp & Hrq & Hlq & Hab & Hz & Hsums & Hreq).
  pose proof (prefix_difference__left_final a p rq lq n (q+1) l Hs ltac:(lia) ltac:(lia)) as Hdiff.
  replace (pow+Znth (l-1) p 0-Znth (q+1-1) p 0) with (pow+sum (sublist (q+1) l a)) by lia.
  eapply left_terminal_run__left_final with (r:=r) (pos:=pos) (rem:=rem); try eassumption; try lia.
  - intros k Hk. destruct (Z.eq_dec k (r+1)).
    + subst k. apply Hright. lia.
    + pose proof (coord_strict__physical_transitions n x (r+1) k Hx Hinc ltac:(lia) ltac:(lia)).
      specialize (Hright ltac:(lia)). lia.
  - intros k Hk. destruct (Z.eq_dec k (l-1)).
    + subst k. apply Hleft. lia.
    + pose proof (coord_strict__physical_transitions n x k (l-1) Hx Hinc ltac:(lia) ltac:(lia)).
      specialize (Hleft ltac:(lia)). lia.
  - intros k Hk. destruct Hstrength as [Hstrong|Hthreshold].
    + unfold AttackMaximum, max_value_of_subset, max_object_of_subset in Hmaximum.
      destruct Hmaximum as (z & [Hzmax Hmax] & Heq).
      assert (Hkd : 0<=k<n+1) by lia. specialize (Hmax k Hkd). rewrite Heq in Hmax.
      destruct (Z.eq_dec k 0); [lia|].
      pose proof (sum_bounds__physical_transitions n a (k+1) l Ha Hab ltac:(lia) ltac:(lia)). lia.
    + specialize (Hthreshold k ltac:(lia)).
      destruct (Hreq k ltac:(lia)) as (Hrqk & Hlqk & Hrest).
      pose proof (prefix_difference__left_final a p rq lq n (k+1) l Hs ltac:(lia) ltac:(lia)) as Hsum.
      replace (k+1-1) with k in Hsum by lia. lia.
  - intros Hnonempty. specialize (Hhigh (q+1) ltac:(lia)). lia.
  - intros Hqpos. replace (q+1-1) with q by lia. specialize (Hlow q ltac:(lia)). lia.
Qed.
Lemma trap_next__permanent_traps : forall n a x l r s,
 Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
 1<l<=r+1 -> 0<=r<n ->
 hero_power s < Znth (l-1) a 0 -> hero_power s < Znth (r+1) a 0 ->
 (forall k, hero_alive s k <-> 1<=k<=n /\ (k<l \/ r<k)) ->
 ((hero_direction s=1 /\ hero_position s=Znth (l-1) x 0) \/
 (hero_direction s= -1 /\ hero_position s=Znth (r+1) x 0)) ->
 exists j, NextEncounter n x s j /\
 hero_direction s*(Znth j x 0-hero_position s)=Znth (r+1) x 0-Znth (l-1) x 0 /\
 hero_power s < Znth j a 0 /\
 ((-hero_direction s=1 /\ Znth j x 0=Znth (l-1) x 0) \/
 (-hero_direction s= -1 /\ Znth j x 0=Znth (r+1) x 0)).
Proof.
 intros n a x l r s Hlen Hmono Hl Hr Hpl Hpr Ha Hside.
 pose proof (coord_strict__physical_transitions n x (l-1) (r+1) Hlen Hmono ltac:(lia) ltac:(lia)) as Hgap.
 destruct Hside as [[Hd Hp]|[Hd Hp]].
 - exists (r+1). split.
   + eapply next_right__physical_transitions; try eassumption; try lia.
     * intros k Hk. rewrite Hp. destruct (Z.eq_dec k (l-1)) as [->|Hne]; [lia|].
       pose proof (coord_strict__physical_transitions n x k (l-1) Hlen Hmono ltac:(lia) ltac:(lia)). lia.
   + rewrite Hd, Hp. split; [lia|]. split; [exact Hpr|]. right. split; reflexivity.
 - exists (l-1). split.
   + eapply next_left__physical_transitions; try eassumption; try lia.
     * intros k Hk. rewrite Hp. destruct (Z.eq_dec k (r+1)) as [->|Hne]; [lia|].
       pose proof (coord_strict__physical_transitions n x (r+1) k Hlen Hmono ltac:(lia) ltac:(lia)). lia.
   + rewrite Hd, Hp. split; [lia|]. split; [exact Hpl|]. left. split; reflexivity.
Qed.
Lemma trap_trace__permanent_traps : forall fuel n a x l r s rem,
 Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
 1<l<=r+1 -> 0<=r<n -> 0<=rem -> rem<=Z.of_nat fuel ->
 hero_power s < Znth (l-1) a 0 -> hero_power s < Znth (r+1) a 0 ->
 (forall k, hero_alive s k <-> 1<=k<=n /\ (k<l \/ r<k)) ->
 ((hero_direction s=1 /\ hero_position s=Znth (l-1) x 0) \/
 (hero_direction s= -1 /\ hero_position s=Znth (r+1) x 0)) ->
 exists t, clos_refl_trans HeroState (BattleEncounter n a x) s t /\
 hero_time t<=hero_time s+rem /\ hero_power t=hero_power s /\
 (forall j, NextEncounter n x t j -> hero_time s+rem-hero_time t <
 hero_direction t*(Znth j x 0-hero_position t)).
Proof.
 induction fuel as [|fuel IH]; intros n a x l r s rem Hlen Hmono Hl Hr Hrem Hfuel Hpl Hpr Ha Hside;
 pose proof (coord_strict__physical_transitions n x (l-1) (r+1) Hlen Hmono ltac:(lia) ltac:(lia)) as Hgap;
 destruct (trap_next__permanent_traps n a x l r s Hlen Hmono Hl Hr Hpl Hpr Ha Hside) as [j [Hnext [Hdist [Hloss Hsideu]]]].
 - exists s. split; [apply rt_refl|]. split; [lia|]. split; [reflexivity|].
   intros k Hk. destruct Hnext as [Hj [Haj [Hpos Hmin]]].
   destruct Hk as [Hk [Hak [Hpk Hmink]]].
   specialize (Hmin k Hk Hak Hpk). simpl in Hfuel. lia.
 - destruct (Z_lt_dec rem (Znth (r+1) x 0-Znth (l-1) x 0)) as [Hstop|Hgo].
   + exists s. split; [apply rt_refl|]. split; [lia|]. split; [reflexivity|].
     intros k Hk. destruct Hnext as [Hj [Haj [Hpos Hmin]]].
     destruct Hk as [Hk [Hak [Hpk Hmink]]]. specialize (Hmin k Hk Hak Hpk). lia.
   + set (u := {|hero_time:=hero_time s+(Znth (r+1) x 0-Znth (l-1) x 0);
       hero_position:=Znth j x 0; hero_power:=hero_power s;
       hero_direction:= -hero_direction s; hero_alive:=hero_alive s|}).
     assert (Hstep : BattleEncounter n a x s u).
     { exists j. split; [exact Hnext|]. unfold u; simpl.
       split; [lia|]. split; [reflexivity|]. right.
       split; [exact Hloss|]. split; [reflexivity|]. split; [reflexivity|]. intros k. reflexivity. }
     destruct (IH n a x l r u (rem-(Znth (r+1) x 0-Znth (l-1) x 0)) Hlen Hmono Hl Hr
       ltac:(lia) ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia) Hpl Hpr Ha Hsideu)
       as [t [Htrace [Htime [Hpow Hlast]]]].
     exists t. split.
     * eapply rt_trans; [apply rt_step; exact Hstep|exact Htrace].
     * unfold u in Htime, Hpow, Hlast; simpl in Htime, Hpow, Hlast.
       split; [lia|]. split; [exact Hpow|]. intros k Hk. specialize (Hlast k Hk). lia.
Qed.
Lemma trapped_interval_result__permanent_traps : forall (n : Z) (a x : list Z) (b y d l r pos pow dir rem : Z),
 Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) -> 1<l<=r+1 -> 0<=r<n ->
 0<=rem -> pow<Znth (l-1) a 0 -> pow<Znth (r+1) a 0 ->
 ((dir=1 /\ pos=Znth (l-1) x 0) \/ (dir= -1 /\ pos=Znth (r+1) x 0)) ->
 ClearedInterval n a x b y d l r pos pow dir rem -> BraveResult n a x b y d pow.
Proof.
 intros n a x b y d l r pos pow dir rem Hlen Hmono Hl Hr Hrem Hpl Hpr Hside Hclear.
 destruct Hclear as [s [Hreach [Ht [Hp [Hpow [Hd Ha]]]]]].
 assert (Hs : (hero_direction s=1 /\ hero_position s=Znth (l-1) x 0) \/
  (hero_direction s= -1 /\ hero_position s=Znth (r+1) x 0)).
 { rewrite Hd, Hp. exact Hside. }
 destruct (trap_trace__permanent_traps (Z.to_nat rem) n a x l r s rem Hlen Hmono Hl Hr Hrem
  ltac:(rewrite Z2Nat.id by lia; lia) ltac:(rewrite Hpow; exact Hpl)
  ltac:(rewrite Hpow; exact Hpr) Ha Hs) as [t [Htrace [Htime [Hpower Hlast]]]].
 exists t. split; [eapply rt_trans; eassumption|].
 split; [lia|]. split; [congruence|]. intros j Hj. specialize (Hlast j Hj). lia.
Qed.
Lemma interval_terminal__terminal_guards : forall n a x b y d l r pos pow dir rem,
 ClearedInterval n a x b y d l r pos pow dir rem ->
 Zlength x=n+2 -> mono_inc (sublist 1 (n+1) x) ->
 1<=l<=n+1 -> 0<=r<=n -> 0<=rem ->
 (1<l -> Znth (l-1) x 0<=pos) ->
 (r<n -> pos<=Znth (r+1) x 0) ->
 (rem<=0 \/
   (dir=1 /\ (r=n \/ rem<Znth (r+1) x 0-pos)) \/
   (dir= -1 /\ (l=1 \/ rem<pos-Znth (l-1) x 0))) ->
 BraveResult n a x b y d pow.
Proof.
 intros n a x b y d l r pos pow dir rem HC HX HM Hl Hr Hrem HL HR Hguard.
 destruct HC as (s&HT&Htime&Hpos&Hpow&Hdir&Halive).
 exists s. split; [exact HT|]. split; [lia|]. split; [exact Hpow|].
 intros j (Hj&Hlive&Hdist&Hnear).
 rewrite Hpos,Hdir in Hdist |- *.
 apply Halive in Hlive. destruct Hlive as [_ Hlive].
 destruct Hguard as [Hzero|[(HD&Hcut)|(HD&Hcut)]].
 - lia.
 - subst dir.
   destruct Hlive as [Hleft|Hright].
   + assert (Hb:1<l) by lia. specialize (HL Hb).
     pose proof (coordinate_le__right_final n x j (l-1) HX HM ltac:(lia) ltac:(lia)). lia.
   + destruct Hcut as [Hend|Hcut]; [lia|].
     pose proof (coordinate_le__right_final n x (r+1) j HX HM ltac:(lia) ltac:(lia)). lia.
 - subst dir.
   destruct Hlive as [Hleft|Hright].
   + destruct Hcut as [Hend|Hcut]; [lia|].
     pose proof (coordinate_le__right_final n x j (l-1) HX HM ltac:(lia) ltac:(lia)). nia.
   + assert (Hb:r<n) by lia. specialize (HR Hb).
     pose proof (coordinate_le__right_final n x (r+1) j HX HM ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma dungeon_sums_step__prefix_tables : forall (a p rq lq : list Z) n i,
  1<=n<=500000 -> 1<=i<=n -> DungeonSums a p rq lq n i ->
  DungeonSums a (replace_Znth i (Znth (i-1) p 0+Znth i a 0) p)
    (replace_Znth i (Znth i a 0-Znth (i-1) p 0) rq)
    (replace_Znth i (Znth (i-1) p 0+2*Znth i a 0) lq) n (i+1).
Proof.
  intros a p rq lq n i Hn Hi H.
  destruct H as (Ha & Hp & Hr & Hl & Hattack & Hzero & Hprefix & Hreq).
  pose proof (Hattack i ltac:(lia)) as Hai.
  pose proof (Hprefix (i-1) ltac:(lia)) as Hprev.
  unfold DungeonSums.
  repeat rewrite Zlength_replace_Znth.
  split; [exact Ha|]. split; [exact Hp|].
  split; [exact Hr|]. split; [exact Hl|].
  split; [exact Hattack|]. split.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hzero.
  - split.
    + intros k Hk. destruct (Z.eq_dec k i) as [Heq|Hneq].
      * subst k. rewrite Znth_replace_Znth_Same by lia.
      destruct Hprev as [Hsum Hbound].
      rewrite (sublist_split 1 (i+1) i a) by lia.
      rewrite sum_app, (sublist_single 0 i a) by lia.
      change (Znth (i-1) p 0 + Znth i a 0 = sum (sublist 1 i a) + (Znth i a 0+0) /\ 0 <= Znth (i-1) p 0 + Znth i a 0 <= i*1000000000).
      replace (i-1+1) with i in Hsum by lia.
      split; lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hprefix; lia.
    + intros k Hk. destruct (Z.eq_dec k i) as [Heq|Hneq].
      * subst k.
      rewrite !Znth_replace_Znth_Same by lia.
      rewrite Znth_replace_Znth_Diff by lia.
      destruct Hprev as [_ Hbound]. repeat split; lia.
      * rewrite !Znth_replace_Znth_Diff by lia. apply Hreq; lia.
Qed.
Lemma attack_max_init__prefix_tables : forall a, AttackMaximum a 1 0.
Proof.
  intros a. unfold AttackMaximum, max_value_of_subset, max_object_of_subset.
  exists 0. split.
  - split; [change (0<=0<1); lia|]. intros k Hk.
    change (0<=k<1) in Hk. assert (k=0) by lia. subst k.
    change (0<=0). lia.
  - reflexivity.
Qed.
Lemma attack_max_new__prefix_tables : forall a i m,
  1<=i -> AttackMaximum a i m -> m < Znth i a 0 ->
  AttackMaximum a (i+1) (Znth i a 0).
Proof.
  intros a i m Hi H Hnew.
  unfold AttackMaximum, max_value_of_subset, max_object_of_subset in *.
  destruct H as (j & [Hj Hmax] & Hvalue).
  change (0<=j<i) in Hj.
  exists i. destruct (Z.eq_dec i 0); [lia|]. split; [split; [change (0<=i<i+1); lia|]|reflexivity].
  intros k Hk. change (0<=k<i+1) in Hk.
  change ((if Z.eq_dec k 0 then 0 else Znth k a 0) <= Znth i a 0).
  destruct (Z.eq_dec k i) as [->|Hneq].
  - destruct (Z.eq_dec i 0); lia.
  - specialize (Hmax k ltac:(change (0<=k<i); lia)).
    change ((if Z.eq_dec k 0 then 0 else Znth k a 0) <= (if Z.eq_dec j 0 then 0 else Znth j a 0)) in Hmax.
    lia.
Qed.
Lemma attack_max_old__prefix_tables : forall a i m,
  1<=i -> AttackMaximum a i m -> Znth i a 0 <= m ->
  AttackMaximum a (i+1) m.
Proof.
  intros a i m Hi H Hnew.
  unfold AttackMaximum, max_value_of_subset, max_object_of_subset in *.
  destruct H as (j & [Hj Hmax] & Hvalue).
  change (0<=j<i) in Hj.
  exists j. split; [split; [change (0<=j<i+1); lia|]|assumption].
  intros k Hk. change (0<=k<i+1) in Hk.
  change ((if Z.eq_dec k 0 then 0 else Znth k a 0) <= (if Z.eq_dec j 0 then 0 else Znth j a 0)).
  destruct (Z.eq_dec k i) as [->|Hneq].
  - destruct (Z.eq_dec i 0); lia.
  - apply Hmax. change (0<=k<i). lia.
Qed.
Lemma cap_weaken__right_skyline v st n i top c d :
  RightSkyline v st n i top c -> c <= d -> RightSkyline v st n i top d.
Proof.
  intros [Hb [Ho Hc]] Hle. split; [exact Hb|]. split; [exact Ho|].
  intros j Hj. destruct (Hc j Hj) as [H|H]; [left; lia|right; exact H].
Qed.
Lemma pop__right_skyline v st n i top c :
  RightSkyline v st n i top c -> 0 < top ->
  Znth (Znth (top-1) st 0) v 0 <= c ->
  RightSkyline v st n i (top-1) c.
Proof.
  intros [Hb [Ho Hc]] Ht Hv. split.
  - intros k Hk. apply Hb. lia.
  - split.
    + intros k h Hkh Hh. apply Ho; lia.
    + intros j Hj. destruct (Hc j Hj) as [H|[k [Hk [Hkj Hval]]]].
      * left; exact H.
      * destruct (Z.eq_dec k (top-1)) as [->|Hne].
        -- left; lia.
        -- right; exists k; split; [lia|]. split; assumption.
Qed.
Lemma push__right_skyline v st n i top :
  RightSkyline v st n i top (Znth i v 0) ->
  0 <= top < Zlength st -> i <= n ->
  (top = 0 \/ Znth i v 0 < Znth (Znth (top-1) st 0) v 0) ->
  RightSkyline v (replace_Znth top i st) n (i-1) (top+1) (-1000000000000000).
Proof.
  intros [Hb [Ho Hc]] Ht Hi Hguard.
  assert (Hnew : Znth top (replace_Znth top i st) 0 = i).
  { apply Znth_replace_Znth_Same; lia. }
  assert (Hold : forall k, 0 <= k < top ->
    Znth k (replace_Znth top i st) 0 = Znth k st 0).
  { intros k Hk. apply Znth_replace_Znth_Diff; lia. }
  split.
  - intros k Hk. destruct (Z.eq_dec k top) as [->|Hne].
    + rewrite Hnew. lia.
    + rewrite (Hold k ltac:(lia)). specialize (Hb k ltac:(lia)). lia.
  - split.
    + intros k h Hkh Hh. rewrite (Hold k ltac:(lia)).
      destruct (Z.eq_dec h top) as [->|Hne].
      * rewrite Hnew. pose proof (Hb k ltac:(lia)) as Hbk.
        split; [lia|]. destruct Hguard as [Hz|Hg]; [lia|].
        destruct (Z.eq_dec k (top-1)) as [->|Hne].
        -- exact Hg.
        -- pose proof (Ho k (top-1) ltac:(lia) ltac:(lia)) as Hord. lia.
      * rewrite (Hold h ltac:(lia)). apply Ho; lia.
    + intros j Hj. right.
      destruct (Z.eq_dec j i) as [->|Hne].
      * exists top. rewrite Hnew. split; [lia|]. split; lia.
      * destruct (Hc j ltac:(lia)) as [Hcap|[k [Hk [Hkj Hv]]]].
        -- exists top. rewrite Hnew. split; [lia|]. split; lia.
        -- exists k. rewrite (Hold k ltac:(lia)). split; [lia|]. split; assumption.
Qed.
Lemma nearest__right_skyline v st n i top :
  RightSkyline v st n i top (Znth i v 0) -> 0 < top ->
  forall j, i < j < Znth (top-1) st 0 -> Znth j v 0 <= Znth i v 0.
Proof.
  intros [Hb [Ho Hc]] Ht j Hj.
  pose proof (Hb (top-1) ltac:(lia)) as Hlast.
  destruct (Hc j ltac:(lia)) as [H|[k [Hk [Hkj Hv]]]]; [exact H|].
  destruct (Z.eq_dec k (top-1)) as [->|Hne]; [lia|].
  pose proof (Ho k (top-1) ltac:(lia) ltac:(lia)) as Hord. lia.
Qed.
Lemma greater_update__right_skyline v links n i t :
  RightGreater v links n (i+1) n -> 1 <= i <= n ->
  i < t <= n+1 -> (t <= n -> Znth i v 0 < Znth t v 0) ->
  (forall j, i < j < t -> Znth j v 0 <= Znth i v 0) ->
  RightGreater v (replace_Znth i t links) n ((i-1)+1) n.
Proof.
  intros [Hv [Hl Hprior]] Hi Ht Hgt Hnear.
  split; [exact Hv|]. split; [rewrite Zlength_replace_Znth; exact Hl|].
  intros j Hj. destruct (Z.eq_dec j i) as [->|Hne].
  - rewrite Znth_replace_Znth_Same by lia.
    split; [exact Ht|]. split; assumption.
  - rewrite Znth_replace_Znth_Diff by lia. apply Hprior. lia.
Qed.
Lemma skyline_cap__left_skyline : forall v st n i t c d,
  LeftSkyline v st n i t c -> c <= d -> LeftSkyline v st n i t d.
Proof.
  intros v st n i t c d [A [B C]] H. split; [exact A|]. split; [exact B|].
  intros j Hj. destruct (C j Hj) as [L|R]; [left; lia|right; exact R].
Qed.
Lemma skyline_pop__left_skyline : forall v st n i t,
  0 < t -> LeftSkyline v st n i t (Znth i v 0) ->
  Znth (Znth (t-1) st 0) v 0 <= Znth i v 0 ->
  LeftSkyline v st n i (t-1) (Znth i v 0).
Proof.
  intros v st n i t Ht [A [B C]] Hpop. split.
  - intros k Hk. apply A; lia.
  - split.
    + intros k h Hkh Hh. apply B; lia.
    + intros j Hj. destruct (C j Hj) as [H|[k [Hk [Hjk Hval]]]].
      * left; exact H.
      * destruct (Z.eq_dec k (t-1)) as [E|E].
        -- subst k. left; lia.
        -- right. exists k. repeat split; auto; lia.
Qed.
Lemma skyline_push__left_skyline : forall v st n i t,
  1 <= i -> 0 <= t < Zlength st -> LeftSkyline v st n i t (Znth i v 0) ->
  (0 < t -> Znth i v 0 < Znth (Znth (t-1) st 0) v 0) ->
  LeftSkyline v (replace_Znth t i st) n (i+1) (t+1) (-1000000000000000).
Proof.
  intros v st n i t Hi Ht [A [B C]] Hcmp. split.
  - intros k Hk. destruct (Z.eq_dec k t) as [E|E].
    + subst k. rewrite Znth_replace_Znth_Same by lia.
      lia.
    + rewrite Znth_replace_Znth_Diff by lia. specialize (A k ltac:(lia)). lia.
  - split.
    + intros k h Hkh Hh. destruct (Z.eq_dec h t) as [E|E].
      * subst h. rewrite Znth_replace_Znth_Same by lia.
        rewrite Znth_replace_Znth_Diff by lia.
        specialize (A k ltac:(lia)). split; [lia|].
        pose proof (Hcmp ltac:(lia)) as HC.
        destruct (Z.eq_dec k (t-1)) as [K|K].
        -- subst k; exact HC.
        -- pose proof (B k (t-1) ltac:(lia) ltac:(lia)) as HB. lia.
      * rewrite !Znth_replace_Znth_Diff by lia. apply B; lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [E|E].
      * subst j. right. exists t. rewrite Znth_replace_Znth_Same by lia. repeat split; lia.
      * destruct (C j ltac:(lia)) as [H|[k [Hk [Hjk Hv]]]].
        -- right. exists t. rewrite Znth_replace_Znth_Same by lia. repeat split; lia.
        -- right. exists k. rewrite Znth_replace_Znth_Diff by lia. repeat split; auto; lia.
Qed.
Lemma left_link_extend__left_skyline : forall v links st n i t q,
  1 <= i <= n -> 0 <= t -> Zlength links = n+2 ->
  LeftGreater v links n 1 (i-1) -> LeftSkyline v st n i t (Znth i v 0) ->
  ((t=0 /\ q=0) \/ (0<t /\ q=Znth (t-1) st 0 /\ Znth i v 0 < Znth q v 0)) ->
  LeftGreater v (replace_Znth i q links) n 1 ((i+1)-1).
Proof.
  intros v links st n i t q Hi Ht Hl [Lv [Ll LG]] [A [B C]] Hq.
  unfold LeftGreater. split; [exact Lv|]. split.
  - rewrite Zlength_replace_Znth. exact Ll.
  - intros x Hx. destruct (Z.eq_dec x i) as [E|E].
    + subst x. rewrite Znth_replace_Znth_Same by lia.
      destruct Hq as [[T Q]|[T [Q V]]].
      * subst t q. split; [lia|]. split; [lia|].
        intros j Hj. destruct (C j ltac:(lia)) as [H|[k [Hk Hrest]]]; [exact H|lia].
      * subst q. pose proof (A (t-1) ltac:(lia)) as HA.
        split; [lia|]. split; [auto|].
        intros j Hj. destruct (C j ltac:(lia)) as [H|[k [Hk [Hjk Hv]]]]; [exact H|].
        destruct (Z.eq_dec k (t-1)) as [K|K].
        -- subst k. lia.
        -- pose proof (B k (t-1) ltac:(lia) ltac:(lia)) as HB. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply LG; lia.
Qed.
Lemma coordinate_strict_order__coordinate_rank :
  forall (x : list Z) n i j,
    Zlength x = n + 2 -> 1 <= i -> i < j -> j <= n ->
    mono_inc (sublist 1 (n+1) x) -> Znth i x 0 < Znth j x 0.
Proof.
  intros x n i j Hlen Hi Hij Hj Hmono.
  unfold mono_inc in Hmono.
  assert (Hsub : Zlength (sublist 1 (n+1) x) = n).
  { rewrite Zlength_sublist by lia. lia. }
  specialize (Hmono (i-1) (j-1) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite !Znth_sublist in Hmono by lia.
  replace (i-1+1) with i in Hmono by lia.
  replace (j-1+1) with j in Hmono by lia.
  exact Hmono.
Qed.
Lemma prefix_bound__safety_right_early : forall a p rq lq nr nl n maximum k,
  DungeonTables a p rq lq nr nl n maximum -> n <= 500000 ->
  0 <= k <= n -> 0 <= Znth k p 0 <= 500000000000000.
Proof.
  intros a p rq lq nr nl n maximum k HT Hn Hk.
  destruct HT as [HS _].
  unfold DungeonSums in HS.
  destruct HS as [Ha [Hp [Hr [Hl [Hat [H0 [Hprefix Hreq]]]]]]].
  destruct (Hprefix k ltac:(lia)) as [Heq Hbound].
  lia.
Qed.
Lemma dungeon_prefix_bound__safety_right_late :
  forall (a p rq lq nr nl : list Z) (n maximum k : Z),
    DungeonTables a p rq lq nr nl n maximum ->
    0 <= k <= n ->
    0 <= Znth k p 0 <= k * 1000000000.
Proof.
  intros a p rq lq nr nl n maximum k [HS HT] Hk.
  unfold DungeonSums in HS.
  destruct HS as [_ [_ [_ [_ [_ [_ [HP HQ]]]]]]].
  specialize (HP k ltac:(lia)).
  exact (proj2 HP).
Qed.
