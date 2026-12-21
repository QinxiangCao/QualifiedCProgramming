From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From AUXLib Require Export MonotonicList.
From MaxMinLib Require Import MaxMin.
From SumLib Require Import ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(* A route lists its landing points, including the starting point 0.
   Its last point is the specified endpoint, and each jump is in [s,t]. *)
Definition FrogRoute (s t endpoint : Z) (path : list Z) : Prop :=
  0 < Zlength path /\
  Znth 0 path 0 = 0 /\
  Znth (Zlength path - 1) path 0 = endpoint /\
  (forall i, 0 <= i < Zlength path - 1 ->
    s <= Znth (i + 1) path 0 - Znth i path 0 <= t).

Definition StoneHits (stones path : list Z) : Z :=
  Zlength (filter (fun x => existsb (Z.eqb x) stones) path).

(* Take the minimum over routes whose last jump first leaves the bridge. *)
Definition MinimumStoneLandings (stones : list Z) (bridge s t result : Z) : Prop :=
  min_value_of_subset Z.le
    (fun path : list Z =>
      exists endpoint, bridge <= endpoint < bridge + t /\
        FrogRoute s t endpoint path /\
        forall i, 0 <= i < Zlength path - 1 -> Znth i path 0 < bridge)
    (StoneHits stones) result.

Definition FixedJumpHits (stones : list Z) (s : Z) : Z :=
  Zlength (filter (fun x => x mod s =? 0) stones).

(* The input event list is [0] ++ stones ++ [bridge]. Distances are
   nonnegative; each long gap contributes only [limit] to the image. *)
Definition RiverEvents (stones : list Z) (bridge : Z) : list Z :=
  0 :: stones ++ [bridge].

Definition CompactCoordinate (events : list Z) (limit count : Z) : Z :=
  sum (map (fun i => Z.min limit (Znth (i + 1) events 0 - Znth i events 0))
    (Zrange 0 count)).

Definition CompactStones (stones : list Z) (bridge limit : Z) : list Z :=
  map (fun i => CompactCoordinate (RiverEvents stones bridge) limit i)
    (Zrange 1 (Zlength stones + 1)).

(* Each written cell is the exact minimum among routes reaching that cell,
   or 101 if no finite candidate improves the sentinel. *)
Definition LandingTable (stones table : list Z) (s t : Z) : Prop :=
  forall x, 0 <= x < Zlength table ->
    min_value_of_subset_with_default Z.le (FrogRoute s t x) (StoneHits stones)
      101 (Znth x table 101).

Definition JumpMinimum (table : list Z) (x s j best : Z) : Prop :=
  min_value_of_subset_with_default Z.le
    (fun d : Z => s <= d < j /\ d <= x)
    (fun d => Znth (x - d) table 101) 101 best.

Definition WindowMinimum (table : list Z) (lo hi best : Z) : Prop :=
  min_value_of_subset_with_default Z.le
    (fun x : Z => lo <= x < hi)
    (fun x => Znth x table 101) 101 best.


From Stdlib Require Import Lia Sorting.Sorted.
From Stdlib Require Import Lia Sorting.Permutation.
From Stdlib Require Import Lia.
Lemma visit_order_mono__variable_crossing :
  forall s t x path, 1 <= s -> FrogRoute s t x path -> mono_inc path.
Proof.
  intros s t x path Hs [_ [_ [_ Hj]]].
  apply (proj2 (mono_inc_iff_adjacent path)).
  intros i Hi Hlim. specialize (Hj i ltac:(lia)). lia.
Qed.
Lemma mono_nodup__variable_crossing :
  forall xs, mono_inc xs -> NoDup xs.
Proof.
  intros xs H.
  apply mono_inc_iff_ind, mono_inc_ind_iff_chain in H.
  induction H as [|a tail Hchain IH Hsmall].
  - constructor.
  - constructor; [|exact IH].
    intros Hin. rewrite Forall_forall in Hsmall.
    exact (Z.lt_irrefl _ (Hsmall _ Hin)).
Qed.
Lemma hits_le_stones__variable_crossing :
  forall s t x stones path,
    1 <= s -> FrogRoute s t x path -> StoneHits stones path <= Zlength stones.
Proof.
  intros s t x stones path Hs Hr. unfold StoneHits.
  repeat rewrite Zlength_correct. apply Nat2Z.inj_le.
  apply NoDup_incl_length.
  - apply NoDup_filter. apply mono_nodup__variable_crossing.
    eapply visit_order_mono__variable_crossing; eauto.
  - intros pt Hpt. apply filter_In in Hpt as [_ Hpt].
    apply existsb_exists in Hpt as [stone [Hin Heq]].
    apply Z.eqb_eq in Heq. now subst.
Qed.
Lemma select_default_minimum__variable_crossing :
  forall (A : Type) (valid : A -> Prop) (f : A -> Z) ans,
    min_value_of_subset_with_default Z.le valid f 101 ans ->
    (forall x, valid x -> ans <= f x) /\
    (ans < 101 -> exists x, valid x /\ f x = ans).
Proof.
  intros A valid f ans [[(x & [Hv Hmin] & Heq) Hbound]|[Hbound Heq]].
  - split.
    + intros y Hy. rewrite <- Heq. apply Hmin; exact Hy.
    + intros _. exists x. split; [exact Hv|exact Heq].
  - subst ans. split; [exact Hbound|lia].
Qed.
Lemma table_window_result__variable_crossing :
  forall stones table s t bridge ans,
    1 <= s -> 0 <= bridge -> bridge + t <= Zlength table ->
    Zlength stones <= 100 ->
    LandingTable stones table s t -> WindowMinimum table bridge (bridge+t) ans ->
    (exists x path, bridge <= x < bridge + t /\ FrogRoute s t x path) ->
    min_value_of_subset Z.le
      (fun path => exists x, bridge <= x < bridge+t /\ FrogRoute s t x path)
      (StoneHits stones) ans.
Proof.
  intros stones table s t bridge ans Hs Hb Hlen Hstones Htable Hw
    (x & path & Hx & Hr).
  destruct (select_default_minimum__variable_crossing _ _ _ _ Hw) as [Hwmin Hwatt].
  assert (Hatt : ans < 101).
  { specialize (Hwmin x Hx).
    specialize (Htable x ltac:(lia)).
    destruct (select_default_minimum__variable_crossing _ _ _ _ Htable) as [Htmin _].
    specialize (Htmin path Hr).
    pose proof (hits_le_stones__variable_crossing s t x stones path Hs Hr). lia. }
  destruct (Hwatt Hatt) as (bestx & Hbest & Hvalue).
  specialize (Htable bestx ltac:(lia)) as Hbestentry.
  destruct (select_default_minimum__variable_crossing _ _ _ _ Hbestentry) as [_ Hwitness].
  destruct (Hwitness ltac:(lia)) as (bestpath & Hbestpath & Hhit).
  exists bestpath. split; [split|lia].
  - exists bestx; auto.
  - intros candidate [y [Hy Hcandidate]].
    specialize (Htable y ltac:(lia)).
    destruct (select_default_minimum__variable_crossing _ _ _ _ Htable) as [Hcost _].
    specialize (Hcost candidate Hcandidate).
    specialize (Hwmin y Hy). lia.
Qed.
Lemma long_gap_decomposition__variable_crossing :
  forall s d, 1 <= s -> s * (s - 1) <= d ->
  exists a b, 0 <= a /\ 0 <= b /\ d = a*s + b*(s+1).
Proof.
  intros s d Hs Hd.
  pose proof (Z.div_mod d s ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound d s ltac:(lia)) as Hmod.
  assert (Hq : s - 1 <= d / s).
  { apply Z.div_le_lower_bound; nia. }
  exists (d / s - d mod s), (d mod s).
  repeat split; try lia; nia.
Qed.
Lemma jump_chain_index__variable_crossing :
  forall (J : Z -> Z -> Prop) xs,
    LocallySorted J xs <->
    forall i, 0 <= i < Zlength xs-1 -> J (Znth i xs 0) (Znth (i+1) xs 0).
Proof.
  intros J xs. induction xs as [| x xs IH].
  - split; [intros _ i Hi; rewrite Zlength_nil in Hi; lia|constructor].
  - destruct xs as [|y ys].
    + split; [intros _ i Hi; rewrite Zlength_cons, Zlength_nil in Hi; lia|constructor].
    + split.
      * intros H i Hi. inversion H as [| | ? ? ? Htail Hedge]; subst.
        rewrite Zlength_cons in Hi.
        destruct (Z.eq_dec i 0) as [-> | Hnz].
        -- rewrite Znth0_cons. change (J x (Znth 1 (x::y::ys) 0)).
           rewrite Znth_cons by lia. now rewrite Znth0_cons.
        -- rewrite (Znth_cons 0 i x (y::ys)), (Znth_cons 0 (i+1) x (y::ys)) by lia.
           replace (i+1-1) with ((i-1)+1) by lia.
           apply (proj1 IH Htail); lia.
      * intros H. constructor.
        -- apply (proj2 IH). intros i Hi.
           specialize (H (i+1) ltac:(rewrite Zlength_cons; lia)).
           rewrite (Znth_cons 0 (i+1) x (y::ys)), (Znth_cons 0 (i+1+1) x (y::ys)) in H by lia.
           replace (i+1-1) with i in H by lia.
           replace (i+1+1-1) with (i+1) in H by lia. exact H.
        -- specialize (H 0 ltac:(rewrite !Zlength_cons; pose proof (Zlength_nonneg ys); lia)).
           rewrite Znth0_cons in H.
           change (J x (Znth 1 (x::y::ys) 0)) in H.
           rewrite Znth_cons, Znth0_cons in H by lia. exact H.
Qed.
Lemma jump_chain_append__variable_crossing :
  forall (J : Z -> Z -> Prop) pre x y tail,
    LocallySorted J (pre ++ [x]) ->
    LocallySorted J (y :: tail) ->
    J x y ->
    LocallySorted J (pre ++ x :: y :: tail).
Proof.
  intros J pre. induction pre as [| a pre IH]; intros x y tail H1 H2 Hj.
  - simpl. constructor; assumption.
  - destruct pre as [| b pre].
    + simpl in *. inversion H1; subst. constructor; [constructor; assumption|assumption].
    + simpl in *. inversion H1; subst. constructor; [|assumption].
      apply IH; assumption.
Qed.
Lemma jump_chain_repeat__variable_crossing :
  forall s t (count : nat) step,
    0 <= step -> s <= step <= t ->
    forall x, exists xs,
      LocallySorted (fun a b => s <= b-a <= t) (x :: xs) /\
      last (x :: xs) 0 = x + Z.of_nat count * step /\
      Forall (fun a => x <= a <= x + Z.of_nat count * step) (x :: xs).
Proof.
  intros s t count step Hnonneg Hstep.
  induction count as [|n IH]; intros x.
  - exists []; split; [constructor|]. split; [simpl; lia|].
    constructor; [simpl; lia|constructor].
  - destruct (IH (x+step)) as (ys & Hchain & Hlast & Hbounds).
    exists ((x+step) :: ys). split.
    * constructor; [exact Hchain|replace (x+step-x) with step by lia; exact Hstep].
    * split.
      -- change (last ((x+step)::ys) 0 = x + Z.of_nat (S n) * step).
         rewrite Hlast, Nat2Z.inj_succ. ring.
      -- rewrite Nat2Z.inj_succ.
         constructor; [pose proof (Nat2Z.is_nonneg n); nia|].
         rewrite Forall_forall in *. intros a Ha. specialize (Hbounds a Ha). lia.
Qed.
Lemma gap_chain_invert__variable_crossing :
  forall (J : Z -> Z -> Prop) pre x y tail,
    LocallySorted J (pre ++ x :: y :: tail) ->
    LocallySorted J (pre ++ [x]) /\ LocallySorted J (y :: tail) /\ J x y.
Proof.
  intros J pre. induction pre as [| a pre IH]; intros x y tail H.
  - simpl in H. inversion H; subst. repeat split; try constructor; assumption.
  - destruct pre as [| b pre].
    + simpl in H. inversion H as [| | ? ? ? Hxy Hax]; subst.
      simpl. inversion Hxy; subst. repeat split; try assumption.
      constructor; [constructor|assumption].
    + simpl in H. inversion H as [| | ? ? ? Htail Hab]; subst.
      destruct (IH _ _ _ Htail) as [Hpre [Hsuf Hxy]].
      split; [|auto]. constructor; assumption.
Qed.
Lemma gap_chain_above__variable_crossing :
  forall s t x xs, 1 <= s ->
    LocallySorted (fun a b => s <= b-a <= t) (x :: xs) ->
    Forall (fun a => x <= a) (x :: xs).
Proof.
  intros s t x xs Hs H.
  assert (G : forall ys, LocallySorted (fun a b => s <= b-a <= t) ys ->
    Forall (fun a => hd 0 ys <= a) ys).
  { intros ys Hy. induction Hy as [|a|a b r Hbr IH Hab]; simpl hd.
    - constructor.
    - constructor; [lia|constructor].
    - constructor; [lia|]. simpl hd in IH. rewrite Forall_forall in *.
      intros z Hz. specialize (IH z Hz). lia. }
  exact (G (x::xs) H).
Qed.
Lemma gap_chain_threshold__variable_crossing :
  forall s t bound x xs, 1 <= s ->
    LocallySorted (fun a b => s <= b-a <= t) (x :: xs) ->
    x <= bound < last (x :: xs) 0 ->
    exists pre a b suf,
      x :: xs = pre ++ a :: b :: suf /\
      Forall (fun z => z <= bound) (pre ++ [a]) /\
      Forall (fun z => bound < z) (b :: suf) /\
      s <= b-a <= t.
Proof.
  intros s t bound x xs Hs H Hbound.
  assert (G : forall ys, LocallySorted (fun a b => s <= b-a <= t) ys ->
    ys <> [] -> hd 0 ys <= bound < last ys 0 ->
    exists pre a b suf,
      ys = pre ++ a :: b :: suf /\
      Forall (fun z => z <= bound) (pre ++ [a]) /\
      Forall (fun z => bound < z) (b :: suf) /\ s <= b-a <= t).
  {
    intros ys Hys. induction Hys as [|a|a b tail Hchain IH Hab]; intros Hne Hlim.
    - contradiction.
    - simpl in Hlim. lia.
    - simpl hd in Hlim.
      destruct (Z_le_gt_dec b bound) as [Hb|Hb].
      + assert (Hnext : hd 0 (b::tail) <= bound < last (b::tail) 0) by
          (change (b <= bound < last (b::tail) 0); destruct tail; simpl in *; lia).
        destruct (IH ltac:(discriminate) Hnext)
          as (pre & p & q & suf & Hdecomp & Hpre & Hsuf & Hpq).
        exists (a::pre), p, q, suf. simpl.
        split; [now rewrite Hdecomp|].
        split; [constructor; [lia|exact Hpre]|auto].
      + exists [], a, b, tail. simpl.
        split; [reflexivity|].
        split; [constructor; [lia|constructor]|].
        split; [|exact Hab].
        pose proof (gap_chain_above__variable_crossing _ _ _ _ Hs Hchain) as Hpoints.
        rewrite Forall_forall in *. intros z Hz. specialize (Hpoints z Hz). lia.
  }
  apply (G (x::xs) H); [discriminate|exact Hbound].
Qed.
Lemma last_nonempty_app__variable_crossing :
  forall (xs ys : list Z), ys <> [] -> last (xs ++ ys) 0 = last ys 0.
Proof.
  intros xs ys H. induction xs as [|a xs IH]; [reflexivity|].
  simpl. destruct (xs ++ ys) eqn:E.
  - apply app_eq_nil in E as [_ F]. contradiction.
  - exact IH.
Qed.
Lemma compact_coordinate_succ__variable_crossing :
  forall events limit i, 0 <= i ->
    CompactCoordinate events limit (i+1) =
    CompactCoordinate events limit i +
    Z.min limit (Znth (i+1) events 0 - Znth i events 0).
Proof.
  intros events limit i Hi. unfold CompactCoordinate, Zrange.
  replace (i+1-0) with (i+1) by lia.
  replace (i-0) with i by lia.
  rewrite Z2Nat.inj_add by lia.
  rewrite Zrange_aux_app.
  replace (0 + Z.of_nat (Z.to_nat i)) with i by lia.
  rewrite map_app, ListLib.sum_app.
  change (ListLib.sum
    (map (fun k => Z.min limit (Znth (k + 1) events 0 - Znth k events 0))
      (Zrange_aux 0 (Z.to_nat i))) +
    (Z.min limit (Znth (i+1) events 0 - Znth i events 0) + 0) =
    ListLib.sum
      (map (fun k => Z.min limit (Znth (k+1) events 0-Znth k events 0))
        (Zrange_aux 0 (Z.to_nat i))) +
    Z.min limit (Znth (i+1) events 0 - Znth i events 0)).
  lia.
Qed.
Lemma route_last_index__variable_crossing :
  forall (xs : list Z), xs <> [] -> Znth (Zlength xs-1) xs 0 = last xs 0.
Proof.
  apply (rev_ind (fun xs => xs <> [] -> Znth (Zlength xs-1) xs 0 = last xs 0)).
  - contradiction.
  - intros a xs IH _. rewrite Zlength_app_cons, last_nonempty_app__variable_crossing by discriminate.
    replace (Zlength xs + 1 - 1) with (Zlength xs) by lia.
    rewrite app_Znth2 by (rewrite ?Zlength_app_cons; lia).
    replace (Zlength xs-Zlength xs) with 0 by lia. reflexivity.
Qed.
Lemma route_from_chain__variable_crossing :
  forall s t path, path <> [] -> hd 0 path = 0 ->
  LocallySorted (fun a b => s <= b-a <= t) path ->
  FrogRoute s t (last path 0) path.
Proof.
  intros s t path Hnil Hstart Hchain. unfold FrogRoute.
  split.
  - destruct path; [contradiction|].
    rewrite Zlength_cons. pose proof (Zlength_nonneg path). lia.
  - split.
    + destruct path; [contradiction|]. now rewrite Znth0_cons.
    + split.
      * now apply route_last_index__variable_crossing.
      * exact ((proj1 (jump_chain_index__variable_crossing _ _) Hchain)).
Qed.
Lemma route_window_nonempty__variable_crossing :
  forall s t b, 1 <= s <= t -> 0 <= b ->
  exists x path, b <= x < b+t /\ FrogRoute s t x path.
Proof.
  intros s t b Hst Hb.
  pose proof (Z.div_mod (b+s-1) s ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound (b+s-1) s ltac:(lia)) as Hremainder.
  set (n := Z.to_nat ((b+s-1)/s)).
  assert (Hn : Z.of_nat n = (b+s-1)/s).
  { unfold n. rewrite Z2Nat.id by (apply Z.div_pos; lia). reflexivity. }
  destruct (jump_chain_repeat__variable_crossing s t n s ltac:(lia) ltac:(lia) 0)
    as (xs & Hj & Hlast & _).
  exists (last (0::xs) 0), (0::xs). split.
  - rewrite Hlast, Hn. lia.
  - apply route_from_chain__variable_crossing; auto; discriminate.
Qed.
Lemma split_last__variable_crossing :
  forall (xs : list Z), xs <> [] -> exists pre, xs = pre ++ [last xs 0].
Proof.
  apply (rev_ind (fun xs => xs <> [] -> exists pre, xs = pre ++ [last xs 0])).
  - contradiction.
  - intros a xs _ _. exists xs.
    rewrite last_nonempty_app__variable_crossing by discriminate. reflexivity.
Qed.
Lemma chain_join_tail__variable_crossing :
  forall (J : Z -> Z -> Prop) xs tail,
    xs <> [] ->
    LocallySorted J xs -> LocallySorted J (last xs 0 :: tail) ->
    LocallySorted J (xs ++ tail).
Proof.
  intros J xs tail Hne Hxs Htail. destruct tail as [|y tail].
  - now rewrite app_nil_r.
  - destruct (split_last__variable_crossing xs Hne) as [pre Heq].
    rewrite Heq at 1. rewrite <- app_assoc. simpl.
    inversion Htail; subst. apply jump_chain_append__variable_crossing;
    [rewrite <- Heq| |]; assumption.
Qed.
Lemma chain_translate__variable_crossing :
  forall s t d xs,
    LocallySorted (fun a b => s <= b-a <= t) xs ->
    LocallySorted (fun a b => s <= b-a <= t) (map (fun a => a+d) xs).
Proof.
  intros s t d xs H. induction H; simpl.
  - constructor.
  - constructor.
  - constructor; [exact IHLocallySorted|lia].
Qed.
Lemma chain_interval_reach__variable_crossing :
  forall s t a b, 1 <= s < t -> s*(s-1) <= b-a ->
  exists tail,
    LocallySorted (fun x y => s <= y-x <= t) (a :: tail) /\
    last (a :: tail) 0 = b /\
    Forall (fun x => a <= x <= b) (a :: tail).
Proof.
  intros s t a b Hst Hgap.
  destruct (long_gap_decomposition__variable_crossing s (b-a) ltac:(lia) Hgap)
    as (p & q & Hp & Hq & Hpq).
  destruct (jump_chain_repeat__variable_crossing s t (Z.to_nat p) s
    ltac:(lia) ltac:(lia) a) as (one & Hone & Hmid & Hbr1).
  destruct (jump_chain_repeat__variable_crossing s t (Z.to_nat q) (s+1)
    ltac:(lia) ltac:(lia) (last (a::one) 0)) as (two & Htwo & Hend & Hbr2).
  rewrite Z2Nat.id in Hmid, Hbr1, Hend, Hbr2 by assumption.
  assert (Hb : last (last (a::one) 0 :: two) 0 = b) by lia.
  exists (one ++ two). change
    (LocallySorted (fun x y => s <= y-x <= t) ((a::one)++two) /\
     last ((a::one)++two) 0 = b /\
     Forall (fun x => a <= x <= b) ((a::one)++two)).
  split.
  - apply chain_join_tail__variable_crossing; [discriminate|exact Hone|exact Htwo].
  - split.
    + destruct two as [|x two].
      * rewrite app_nil_r. exact Hb.
      * rewrite last_nonempty_app__variable_crossing by discriminate.
        exact Hb.
    + rewrite Forall_app, !Forall_forall in *. split.
      * intros x Hx. specialize (Hbr1 x Hx). nia.
      * intros x Hx. specialize (Hbr2 x (or_intror Hx)). nia.
Qed.
Lemma existsb_eqb_in__variable_crossing :
  forall x xs, existsb (Z.eqb x) xs = true <-> In x xs.
Proof.
  intros x xs. rewrite existsb_exists. split.
  - intros (y & H & Heq). apply Z.eqb_eq in Heq; now subst.
  - intro H. exists x. split; [assumption|apply Z.eqb_refl].
Qed.
Lemma stone_hits_app__variable_crossing :
  forall stones prefix suffix,
    StoneHits stones (prefix ++ suffix) =
    StoneHits stones prefix + StoneHits stones suffix.
Proof.
  intros. unfold StoneHits. rewrite filter_app, Zlength_app. reflexivity.
Qed.
Lemma hits_disjoint__variable_crossing :
  forall stones path, (forall x, In x path -> ~ In x stones) -> StoneHits stones path = 0.
Proof.
  intros stones path Hnone.
  unfold StoneHits. replace (filter (fun x => existsb (Z.eqb x) stones) path)
    with (@nil Z).
  - apply Zlength_nil.
  - symmetry. destruct (filter (fun x => existsb (Z.eqb x) stones) path) as [|x xs] eqn:Hf;
      [reflexivity|exfalso].
    assert (Hx : In x (filter (fun x => existsb (Z.eqb x) stones) path)) by (rewrite Hf; now left).
    apply filter_In in Hx as [Hin Htest].
    apply existsb_eqb_in__variable_crossing in Htest. exact (Hnone x Hin Htest).
Qed.
Lemma hits_stones_restrict__variable_crossing :
  forall stones1 stones2 path,
    (forall x, In x path -> (In x stones1 <-> In x stones2)) ->
    StoneHits stones1 path = StoneHits stones2 path.
Proof.
  intros stones1 stones2 path Hagree.
  unfold StoneHits. f_equal. revert Hagree.
  induction path as [|x xs IH]; intros Hagree; [reflexivity|].
  simpl. rewrite IH by (intros y Hy; apply Hagree; right; exact Hy).
  assert (Heq : existsb (Z.eqb x) stones1 = existsb (Z.eqb x) stones2).
  {
    specialize (Hagree x ltac:(left; reflexivity)).
    repeat rewrite <- existsb_eqb_in__variable_crossing in Hagree.
    destruct (existsb (Z.eqb x) stones1), (existsb (Z.eqb x) stones2); intuition discriminate.
  }
  now rewrite Heq.
Qed.
Lemma hits_translate__variable_crossing :
  forall stones path d,
    StoneHits (map (fun z => z+d) stones) (map (fun z => z+d) path) =
    StoneHits stones path.
Proof.
  intros stones path d. unfold StoneHits.
  assert (Hfilter : forall x,
      existsb (Z.eqb (x+d)) (map (fun z => z+d) stones) = existsb (Z.eqb x) stones).
  {
    intro x. induction stones as [|y ys IH]; [reflexivity|].
    cbn [map existsb]. rewrite IH.
    destruct (Z.eqb_spec (x+d) (y+d)), (Z.eqb_spec x y); try reflexivity; lia.
  }
  induction path as [|x xs IH]; [reflexivity|].
  simpl. rewrite Hfilter.
  destruct (existsb (Z.eqb x) stones); [rewrite !Zlength_cons, IH|exact IH]; reflexivity.
Qed.
Lemma route_chain__variable_crossing :
  forall s t x path,
    FrogRoute s t x path ->
    path <> [] /\ hd 0 path = 0 /\ last path 0 = x /\
    LocallySorted (fun a b => s <= b-a <= t) path.
Proof.
  intros s t x path [Hlen [Hstart [Hlast Hjump]]].
  assert (Hne : path <> []) by (intro E; subst; rewrite Zlength_nil in Hlen; lia).
  split; [exact Hne|]. split.
  - destruct path; [contradiction|]. simpl. now rewrite Znth0_cons in Hstart.
  - split.
    + rewrite <- route_last_index__variable_crossing by assumption. exact Hlast.
    + now apply (proj2 (jump_chain_index__variable_crossing _ _)).
Qed.
Lemma shift_gap_hits__variable_crossing :
  forall left right delta before after p old_mid new_mid tail,
    Forall (fun z => z <= left) before ->
    Forall (fun z => right <= z) after ->
    Forall (fun z => z <= left) p ->
    Forall (fun z => left < z < right) old_mid ->
    Forall (fun z => left < z < right+delta) new_mid ->
    Forall (fun z => right <= z) tail ->
    left < right -> left < right+delta ->
    StoneHits (before ++ map (fun z => z+delta) after)
      (p ++ new_mid ++ map (fun z => z+delta) tail) =
    StoneHits (before ++ after) (p ++ old_mid ++ tail).
Proof.
  intros left right d before after p old new tail Hb Ha Hp Ho Hn Ht Hgap Hgap'.
  rewrite !Forall_forall in *.
  assert (Hp' : forall x, In x p ->
    (In x (before ++ map (fun z => z+d) after) <-> In x before)).
  { intros x Hx; specialize (Hp x Hx). rewrite in_app_iff; split; [|tauto].
    intros [H|H]; [exact H|].
    apply in_map_iff in H as (y & <- & Hy). specialize (Ha y Hy). lia. }
  assert (Hp0 : forall x, In x p -> (In x (before ++ after) <-> In x before)).
  { intros x Hx; specialize (Hp x Hx). rewrite in_app_iff; split; [|tauto].
    intros [H|H]; [exact H|]. specialize (Ha x H). lia. }
  assert (Hno : StoneHits (before ++ after) old = 0).
  { apply hits_disjoint__variable_crossing; intros x Hx H.
    specialize (Ho x Hx). apply in_app_iff in H as [H|H].
    - specialize (Hb x H). lia.
    - specialize (Ha x H). lia. }
  assert (Hnn : StoneHits (before ++ map (fun z => z+d) after) new = 0).
  { apply hits_disjoint__variable_crossing; intros x Hx H.
    specialize (Hn x Hx). apply in_app_iff in H as [H|H].
    - specialize (Hb x H). lia.
    - apply in_map_iff in H as (y & <- & Hy). specialize (Ha y Hy). lia. }
  assert (Ht0 : forall x, In x tail -> (In x (before ++ after) <-> In x after)).
  { intros x Hx. specialize (Ht x Hx). rewrite in_app_iff. split; [|tauto].
    intros [H|H]; [specialize (Hb x H); lia|exact H]. }
  assert (Ht' : forall x, In x (map (fun z => z+d) tail) ->
    (In x (before ++ map (fun z => z+d) after) <->
     In x (map (fun z => z+d) after))).
  { intros x Hx. apply in_map_iff in Hx as (y & <- & Hy).
    specialize (Ht y Hy). rewrite in_app_iff; split; [|tauto].
    intros [H|H]; [specialize (Hb _ H); lia|exact H]. }
  repeat rewrite stone_hits_app__variable_crossing.
  rewrite Hno, Hnn.
  rewrite (hits_stones_restrict__variable_crossing _ _ p Hp0).
  rewrite (hits_stones_restrict__variable_crossing _ _ p Hp').
  rewrite (hits_stones_restrict__variable_crossing _ _ tail Ht0).
  rewrite (hits_stones_restrict__variable_crossing _ _ _ Ht').
  now rewrite hits_translate__variable_crossing.
Qed.
Lemma replace_long_gap__variable_crossing :
  forall s t left right right' before after path,
    1 <= s < t ->
    s*(s-1)+2*t <= right-left ->
    s*(s-1)+2*t <= right'-left ->
    Forall (fun z => z <= left) before ->
    Forall (fun z => right <= z) after ->
    path <> [] ->
    hd 0 path <= left ->
    right <= last path 0 ->
    LocallySorted (fun a b => s <= b-a <= t) path ->
    exists path',
      path' <> [] /\ hd 0 path' = hd 0 path /\
      last path' 0 = last path 0 + (right'-right) /\
      LocallySorted (fun a b => s <= b-a <= t) path' /\
      StoneHits (before ++ map (fun z => z+(right'-right)) after) path' =
      StoneHits (before ++ after) path.
Proof.
  intros s t l r r' before after path Hst Hr Hr' Hbefore Hafter Hne Hstart Hfinish Hchain.
  assert (Hg : 0 <= s*(s-1)) by nia.
  destruct path as [|x xs]; [contradiction|].
  change (x <= l) in Hstart.
  set (J := fun a b => s <= b-a <= t).
  change (LocallySorted J (x::xs)) in Hchain.
  destruct (gap_chain_threshold__variable_crossing s t l x xs ltac:(lia) Hchain ltac:(lia))
    as (pre & a & b & tail & Hpath & Hp & Hbs & Hab).
  pose proof Hchain as Hchain'.
  rewrite Hpath in Hchain'.
  destruct (gap_chain_invert__variable_crossing J pre a b tail Hchain') as (Hpre & Htail & _).
  assert (Hal : a <= l) by (rewrite Forall_forall in Hp; apply Hp; apply in_or_app; right; now left).
  assert (Hbl : l < b) by (inversion Hbs; assumption).
  assert (Hb : b <= r-1) by lia.
  assert (Hlast : last (b::tail) 0 = last (x::xs) 0).
  { rewrite Hpath.
    replace (pre ++ a :: b :: tail) with ((pre ++ [a]) ++ (b::tail))
      by (rewrite <- app_assoc; reflexivity).
    now rewrite last_nonempty_app__variable_crossing by discriminate. }
  destruct (gap_chain_threshold__variable_crossing s t (r-1) b tail ltac:(lia) Htail ltac:(lia))
    as (middle & u & v & suf & Hmid & Hlow & Hhigh & Huv).
  pose proof Htail as Htail'.
  rewrite Hmid in Htail'.
  destruct (gap_chain_invert__variable_crossing J middle u v suf Htail') as (_ & Hsuffix & _).
  assert (Hv : r <= v) by (inversion Hhigh; lia).
  assert (Hu : u <= r-1).
  { rewrite Forall_forall in Hlow. apply Hlow. apply in_or_app. right. now left. }
  set (d := r'-r).
  destruct (chain_interval_reach__variable_crossing s t b (u+d) Hst ltac:(unfold d; lia))
    as (new_mid & Hnew & Hnewlast & Hnewbounds).
  assert (Htranslated : LocallySorted J ((u+d) :: map (fun z => z+d) (v::suf))).
  { constructor; [exact (chain_translate__variable_crossing s t d (v::suf) Hsuffix)|unfold J; lia]. }
  assert (Hjoint : LocallySorted J ((b::new_mid) ++ map (fun z => z+d) (v::suf))).
  { apply chain_join_tail__variable_crossing; try discriminate; [exact Hnew|].
    now rewrite Hnewlast. }
  exists ((pre ++ [a]) ++ (b::new_mid) ++ map (fun z => z+d) (v::suf)).
  split.
  - intro E. repeat apply app_eq_nil in E as [_ E]. discriminate E.
  - split.
    + rewrite Hpath. destruct pre; reflexivity.
    + split.
      * repeat rewrite last_nonempty_app__variable_crossing
          by (simpl; congruence).
        rewrite <- Hlast, Hmid.
        replace (middle ++ u :: v :: suf) with ((middle ++ [u]) ++ v :: suf)
          by (rewrite <- app_assoc; reflexivity).
        rewrite last_nonempty_app__variable_crossing by discriminate.
        clear Hsuffix. induction suf as [|w ws IH] in v |- *; [reflexivity|].
        change (last (map (fun z => z+d) (w::ws)) 0 = last (w::ws) 0 + d).
        apply IH.
      * split.
        -- rewrite <- app_assoc. simpl.
           change (LocallySorted J (pre ++ a :: b :: (new_mid ++ map (fun z => z+d) (v::suf)))).
           apply jump_chain_append__variable_crossing; assumption.
        -- rewrite Hpath, Hmid.
           replace (pre ++ a :: middle ++ u :: v :: suf) with
             ((pre ++ [a]) ++ (middle ++ [u]) ++ v :: suf).
           2:{ repeat rewrite <- app_assoc; reflexivity. }
           eapply shift_gap_hits__variable_crossing; try eassumption; try (unfold d; lia).
           ++ apply Forall_forall. intros z Hz.
              rewrite Hmid in Hbs. rewrite Forall_forall in Hlow,Hbs.
              specialize (Hlow z Hz). assert (Hz' : In z (middle ++ u :: v :: suf)).
              { apply in_or_app. apply in_app_iff in Hz as [H|H]; [auto|].
                right. simpl in H. destruct H as [<-|[]]. now left. }
              specialize (Hbs z Hz'). lia.
           ++ rewrite Forall_forall in *. intros z Hz.
              specialize (Hnewbounds z Hz). unfold d in *. lia.
           ++ rewrite Forall_forall in *. intros z Hz. specialize (Hhigh z Hz). lia.
Qed.
Lemma first_exit__variable_crossing :
  forall s t bridge stones endpt path,
    1 <= s <= t -> 1 <= bridge -> bridge <= endpt ->
    Forall (fun x => x < bridge) stones ->
    FrogRoute s t endpt path ->
    exists y cut, bridge <= y < bridge+t /\ FrogRoute s t y cut /\
      (forall i, 0 <= i < Zlength cut-1 -> Znth i cut 0 < bridge) /\
      StoneHits stones cut = StoneHits stones path.
Proof.
  intros s t bridge stones endpt path Hst Hb He Hstones Hroute.
  destruct (route_chain__variable_crossing _ _ _ _ Hroute) as (Hne & H0 & Hlast & Hchain).
  destruct path as [|x xs]; [contradiction|].
  assert (Hx0 : x = 0) by exact H0.
  destruct (gap_chain_threshold__variable_crossing s t (bridge-1) x xs
      ltac:(lia) Hchain ltac:(lia))
    as (prefix & a & b & tail & Hpath & Hpre & Hpost & Hab).
  exists b, ((prefix++[a])++[b]).
  assert (Ha : a <= bridge-1).
  { rewrite Forall_forall in Hpre. apply Hpre. apply in_or_app. right. now left. }
  assert (Hlb : bridge <= b) by (inversion Hpost; lia).
  split; [lia|].
  assert (Hcp : LocallySorted (fun u v => s <= v-u <= t)
      ((prefix++[a])++[b])).
  { rewrite Hpath in Hchain.
    destruct (gap_chain_invert__variable_crossing _ _ _ _ _ Hchain) as (Hcp & _ & Hjump).
    rewrite <- app_assoc. simpl.
    exact (jump_chain_append__variable_crossing (fun u v => s <= v-u <= t) prefix a b [] Hcp ltac:(constructor) Hjump). }
  split.
  - assert (Hend : last ((prefix++[a])++[b]) 0 = b)
      by (rewrite last_nonempty_app__variable_crossing by discriminate; reflexivity).
    rewrite <- Hend at 1. apply route_from_chain__variable_crossing; [| |exact Hcp].
    + intro E; apply app_eq_nil in E as [_ E]; discriminate.
    + rewrite Hpath in H0. destruct prefix; exact H0.
  - split.
    + intros i Hi. rewrite Zlength_app_cons in Hi.
      rewrite app_Znth1 by lia.
      rewrite (Forall_Znth _ 0 _) in Hpre. specialize (Hpre i ltac:(lia)). lia.
    + rewrite Hpath.
      replace (prefix ++ a :: b :: tail) with (((prefix++[a])++[b])++tail)
        by (repeat rewrite <- app_assoc; reflexivity).
      rewrite (stone_hits_app__variable_crossing stones ((prefix++[a])++[b]) tail).
      assert (Hz : StoneHits stones tail = 0).
      { apply hits_disjoint__variable_crossing.
        rewrite Forall_forall in *. intros z Hz F.
        specialize (Hpost z (or_intror Hz)); specialize (Hstones z F); lia. }
      lia.
Qed.
Lemma zrange_cut__variable_crossing :
  forall l i r, l <= i <= r ->
    Zrange l r = Zrange l i ++ Zrange i r.
Proof.
  intros l i r H. unfold Zrange.
  replace (r-l) with ((i-l)+(r-i)) by lia.
  rewrite Z2Nat.inj_add by lia.
  rewrite Zrange_aux_app. f_equal.
  rewrite Z2Nat.id by lia. f_equal. lia.
Qed.
Lemma compact_coord_order__variable_crossing :
  forall events cap i j,
    mono_inc events -> 0 <= cap -> 0 <= i <= j ->
    j < Zlength events ->
    0 <= CompactCoordinate events cap i <= CompactCoordinate events cap j.
Proof.
  intros events cap i j Hmono Hcap Hij Hj.
  assert (Hcc : forall k, 0 <= k < Zlength events-1 ->
        0 <= Z.min cap (Znth (k+1) events 0 - Znth k events 0)).
  { intros k Hk. apply Z.min_glb; [lia|].
    specialize (Hmono k (k+1) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  assert (Hsum : forall l r, 0 <= l <= r -> r < Zlength events ->
    0 <= sum (map (fun k => Z.min cap (Znth (k+1) events 0 - Znth k events 0)) (Zrange l r))).
  { intros l r Hlr Hrl.
    assert (Hfor : Forall (fun x => 0 <= x)
      (map (fun k => Z.min cap (Znth (k+1) events 0 - Znth k events 0)) (Zrange l r))).
    { apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (k & <- & Hk).
      apply In_Zrange in Hk. apply Hcc. lia. }
    induction Hfor; simpl; lia. }
  unfold CompactCoordinate. rewrite (zrange_cut__variable_crossing 0 i j) by lia.
  rewrite map_app, sum_app.
  specialize (Hsum 0 i ltac:(lia) ltac:(lia)) as Hlo.
  specialize (Hsum i j ltac:(lia) ltac:(lia)) as Hhi. lia.
Qed.
Lemma replace_gap_costs__variable_crossing :
  forall s t l r r' bridge before after cost,
    1 <= s < t -> 0 <= l -> r <= bridge ->
    Forall (fun z => z <= l) before ->
    Forall (fun z => r <= z) after ->
    (r=r' \/ (s*(s-1)+2*t <= r-l /\ s*(s-1)+2*t <= r'-l)) ->
    ((exists x path, bridge <= x < bridge+t /\ FrogRoute s t x path /\
       StoneHits (before++after) path = cost) <->
     (exists x path, bridge+(r'-r) <= x < bridge+(r'-r)+t /\ FrogRoute s t x path /\
       StoneHits (before++map (fun z => z+(r'-r)) after) path = cost)).
Proof.
  intros s t l r r' bridge before after cost Hst Hl Hb Hbef Haft [->|[Hr Hr']].
  - replace (r'-r') with 0 by lia. rewrite Z.add_0_r.
    replace (map (fun z => z+0) after) with after.
    + tauto.
    + rewrite <- (map_id after) at 1. apply map_ext. intro z. lia.
  - assert (Hforward : forall lr rr br bef aft ncost,
       lr <= br ->
       s*(s-1)+2*t <= lr-l ->
       s*(s-1)+2*t <= rr-l ->
       Forall (fun z => z <= l) bef ->
       Forall (fun z => lr <= z) aft ->
       (exists x path, br <= x < br+t /\ FrogRoute s t x path /\
         StoneHits (bef++aft) path = ncost) ->
       exists x path, br+(rr-lr) <= x < br+(rr-lr)+t /\ FrogRoute s t x path /\
         StoneHits (bef++map (fun z => z+(rr-lr)) aft) path = ncost).
    {
      intros lr rr br bef aft ncost Hbr Hlr Hrr Hbe Haf
        (x & path & Hx & Hroute & Hcost).
      destruct (route_chain__variable_crossing _ _ _ _ Hroute)
        as (Hne & Hstart & Hend & Hchain).
      destruct (replace_long_gap__variable_crossing _ _ _ _ _ _ _ _
        Hst Hlr Hrr Hbe Haf Hne ltac:(lia) ltac:(lia) Hchain)
        as (new & Hnew & Hnewstart & Hnewend & Hnewchain & Hnewcost).
      exists (x+(rr-lr)), new. split; [lia|].
      split; [|lia]. rewrite <- Hend, <- Hnewend.
      apply route_from_chain__variable_crossing; auto. congruence.
    }
    split.
    + apply Hforward; assumption.
    + intro H. assert (Hinv : map (fun z => z+(r-r'))
          (map (fun z => z+(r'-r)) after) = after).
      { rewrite map_map. rewrite <- (map_id after) at 2. apply map_ext. intro z. lia. }
      assert (Hnewafter : Forall (fun z => r' <= z) (map (fun z => z+(r'-r)) after)).
      { rewrite Forall_forall in *. intros z Hz. apply in_map_iff in Hz as (v & <- & Hv).
        specialize (Haft v Hv); lia. }
      specialize (Hforward r' r (bridge+(r'-r)) before _ cost
           ltac:(lia) Hr' Hr Hbef Hnewafter H).
      rewrite Hinv in Hforward.
      destruct Hforward as (x & p & Hx & Hrt & Hcost).
      exists x,p. split; [lia|auto].
Qed.
Lemma compact_cost_sets__variable_crossing :
  forall s t events n count cost,
    1 <= s < t -> 0 <= n -> Zlength events = n+1 ->
    Znth 0 events 0 = 0 -> mono_inc events -> 0 <= count <= n ->
    let cap := s*(s-1)+2*t in
    let coords := fun k j =>
      if j <=? k then CompactCoordinate events cap j
      else CompactCoordinate events cap k + Znth j events 0 - Znth k events 0 in
    let has_cost := fun k => exists x path,
      coords k n <= x < coords k n+t /\ FrogRoute s t x path /\
      StoneHits (map (coords k) (Zrange 1 n)) path = cost in
    has_cost 0 <-> has_cost count.
Proof.
  intros s t events n count cost Hst Hn Hlen Hzero Hmono Hcnt cap coords has_cost.
  assert (Hcap : 0 < cap) by (unfold cap; nia).
  assert (Hstep : forall k, 0 <= k < n -> (has_cost k <-> has_cost (k+1))).
  {
    intros k Hk.
    set (l := CompactCoordinate events cap k).
    set (gap := Znth (k+1) events 0-Znth k events 0).
    set (r := l+gap).
    set (r' := l+Z.min cap gap).
    assert (Hl : 0 <= l).
    { unfold l. pose proof (compact_coord_order__variable_crossing events cap k k
         Hmono ltac:(lia) ltac:(lia) ltac:(lia)); lia. }
    assert (Hdiff : forall j, k+1 <= j ->
        coords (k+1) j = coords k j + (r'-r)).
    {
      intros j Hj. unfold coords. destruct (Z.eq_dec j (k+1)) as [->|Hneq].
      - rewrite Z.leb_refl, (proj2 (Z.leb_gt (k+1) k) ltac:(lia)).
        rewrite compact_coordinate_succ__variable_crossing by lia.
        unfold r,r',gap,l. lia.
      - rewrite (proj2 (Z.leb_gt j (k+1)) ltac:(lia)), (proj2 (Z.leb_gt j k) ltac:(lia)).
        rewrite compact_coordinate_succ__variable_crossing by lia.
        unfold r,r',gap,l. lia.
    }
    assert (Hsame : forall j, j <= k -> coords (k+1) j = coords k j).
    { intros j Hj. unfold coords.
      rewrite (proj2 (Z.leb_le j (k+1)) ltac:(lia)), (proj2 (Z.leb_le j k) Hj).
      reflexivity. }
    set (bef := map (coords k) (Zrange 1 (k+1))).
    set (aft := map (coords k) (Zrange (k+1) n)).
    assert (Hbef : Forall (fun z => z <= l) bef).
    {
      unfold bef. rewrite Forall_forall.
      intros z Hz. apply in_map_iff in Hz as (i & <- & Hi). apply In_Zrange in Hi.
      unfold coords. rewrite (proj2 (Z.leb_le i k) ltac:(lia)).
      unfold l. pose proof (compact_coord_order__variable_crossing events cap i k
           Hmono ltac:(lia) ltac:(lia) ltac:(lia)); lia.
    }
    assert (Hcoord_bound : forall j, k+1 <= j <= n -> r <= coords k j).
    {
      intros j Hj. unfold coords. rewrite (proj2 (Z.leb_gt j k) ltac:(lia)).
      unfold r, gap, l. destruct (Z.eq_dec j (k+1)) as [->|Hneq]; [lia|].
      specialize (Hmono (k+1) j ltac:(lia) ltac:(lia) ltac:(lia)). lia.
    }
    assert (Haft : Forall (fun z => r <= z) aft).
    { unfold aft. rewrite Forall_forall. intros z Hz.
      apply in_map_iff in Hz as (i & <- & Hi). apply In_Zrange in Hi. apply Hcoord_bound; lia. }
    assert (Hcase : r=r' \/ (s*(s-1)+2*t <= r-l /\ s*(s-1)+2*t <= r'-l)).
    { unfold r,r'. destruct (Z_le_gt_dec gap cap) as [H|H].
      - left; rewrite Z.min_r by lia; reflexivity.
      - right; rewrite Z.min_l by lia; unfold cap in *; lia. }
    pose proof (replace_gap_costs__variable_crossing s t l r r' (coords k n) bef aft cost
       Hst Hl (Hcoord_bound n ltac:(lia)) Hbef Haft Hcase) as Hcost.
    unfold has_cost. rewrite (Hdiff n ltac:(lia)).
    rewrite (zrange_cut__variable_crossing 1 (k+1) n) by lia.
    rewrite !map_app. unfold bef,aft in Hcost. rewrite map_map in Hcost.
    replace (map (coords (k+1)) (Zrange 1 (k+1))) with (map (coords k) (Zrange 1 (k+1))).
    2:{ apply map_ext_in. intros i Hi. apply In_Zrange in Hi. symmetry. apply Hsame; lia. }
    replace (map (coords (k+1)) (Zrange (k+1) n)) with
      (map (fun x => coords k x+(r'-r)) (Zrange (k+1) n)).
    2:{ apply map_ext_in. intros i Hi. apply In_Zrange in Hi. symmetry. apply Hdiff; lia. }
    exact Hcost.
  }
  assert (Hind : forall k : nat, Z.of_nat k <= n -> (has_cost 0 <-> has_cost (Z.of_nat k))).
  { induction k as [|k IH]; intros Hk; [tauto|].
    rewrite Nat2Z.inj_succ in *.
    replace (Z.succ (Z.of_nat k)) with (Z.of_nat k+1) in * by lia.
    transitivity (has_cost (Z.of_nat k)); [apply IH; lia|apply Hstep; lia]. }
  specialize (Hind (Z.to_nat count) ltac:(rewrite Z2Nat.id; lia)).
  now rewrite Z2Nat.id in Hind by lia.
Qed.
Lemma zrange_aux_length__variable_crossing :
  forall k low, length (Zrange_aux low k) = k.
Proof. induction k; intros low; simpl; auto. Qed.
Lemma map_events_stones__variable_crossing :
  forall stones bridge,
    map (fun j => Znth j (RiverEvents stones bridge) 0)
      (Zrange 1 (Zlength stones+1)) = stones.
Proof.
  intros stones bridge.
  assert (Hnth : forall low xs,
    map (fun j => Znth (j-low) xs 0) (Zrange_aux low (length xs)) = xs).
  {
    intros low xs. induction xs as [|x xs IH] in low |- *; [reflexivity|].
    cbn [length Zrange_aux map].
    replace (low-low) with 0 by lia.
    rewrite Znth0_cons. f_equal.
    rewrite <- (IH (low+1)) at 2.
    apply map_ext_in. intros j Hj. apply In_Zrange_aux in Hj.
    rewrite Znth_cons by lia. f_equal. lia.
  }
  unfold Zrange, RiverEvents.
  rewrite Zlength_correct. replace (Z.of_nat (length stones)+1-1)
    with (Z.of_nat (length stones)) by lia.
  rewrite Nat2Z.id. rewrite <- (Hnth 1 stones) at 2.
  apply map_ext_in. intros j Hj. apply In_Zrange_aux in Hj.
  rewrite Znth_cons by lia. apply app_Znth1.
  rewrite Zlength_correct. lia.
Qed.
Lemma compressed_result__variable_crossing :
  forall stones table bridge s t ans,
    1 <= s < t -> 1 <= bridge -> 0 <= Zlength stones <= 100 ->
    mono_inc stones -> Forall (Z.le 1) stones ->
    Forall (Z.ge (bridge-1)) stones ->
    let cap := s*(s-1)+2*t in
    let c := CompactCoordinate (RiverEvents stones bridge) cap (Zlength stones+1) in
    let stones' := CompactStones stones bridge cap in
    c+t <= Zlength table ->
    LandingTable stones' table s t ->
    WindowMinimum table c (c+t) ans ->
    MinimumStoneLandings stones bridge s t ans.
Proof.
  intros stones table bridge s t ans Hst Hb Hstones Hmono Hlo Hhi cap c stones' Htablelen Htable Hwin.
  set (events := RiverEvents stones bridge).
  assert (He0 : Znth 0 events 0 = 0) by (unfold events,RiverEvents; now rewrite Znth0_cons).
  assert (Helen : Zlength events = (Zlength stones+1)+1).
  { unfold events,RiverEvents. rewrite Zlength_cons, Zlength_app_cons; lia. }
  assert (Hen : Znth (Zlength stones+1) events 0 = bridge).
  { unfold events,RiverEvents. rewrite Znth_cons by lia.
    replace (Zlength stones+1-1) with (Zlength stones) by lia.
    rewrite app_Znth2 by lia. replace (Zlength stones-Zlength stones) with 0 by lia.
    now rewrite Znth0_cons. }
  assert (Heinc : mono_inc events).
  { unfold events,RiverEvents. apply mono_inc_cons. split.
    - apply Forall_app. split.
      + rewrite Forall_forall in *. intros z Hz. specialize (Hlo z Hz). lia.
      + constructor; [lia|constructor].
    - apply mono_inc_iff_ind, mono_inc_ind_app. repeat split.
      + now apply mono_inc_iff_ind.
      + apply mono_inc_iff_ind, mono_inc_single.
      + intros x y Hx [<-|[]]. rewrite Forall_forall in Hhi.
        specialize (Hhi x Hx). lia. }
  assert (Hcompressed_bridge : 0 <= c).
  { exact (proj1 (compact_coord_order__variable_crossing events cap
      (Zlength stones+1) (Zlength stones+1) Heinc ltac:(unfold cap; nia)
      ltac:(lia) ltac:(lia))). }
  assert (Hcompressed_len : Zlength stones' <= 100).
  { unfold stones',CompactStones,Zrange. rewrite Zlength_map, Zlength_correct.
    rewrite zrange_aux_length__variable_crossing.
    replace (Zlength stones+1-1) with (Zlength stones) by lia.
    rewrite Z2Nat.id by lia. lia. }
  assert (Htransfer : forall h,
     (exists x path, bridge <= x < bridge+t /\ FrogRoute s t x path /\ StoneHits stones path = h) <->
     (exists x path, c <= x < c+t /\ FrogRoute s t x path /\ StoneHits stones' path = h)).
  {
    intro h.
    pose proof (compact_cost_sets__variable_crossing s t events (Zlength stones+1)
        (Zlength stones+1) h Hst ltac:(lia) Helen He0 Heinc ltac:(lia)) as Hc.
    cbv beta zeta in Hc.
    rewrite (proj2 (Z.leb_gt (Zlength stones+1) 0) ltac:(lia)), Z.leb_refl in Hc.
    assert (Hcc0 : CompactCoordinate events cap 0 = 0) by reflexivity.
    change (CompactCoordinate events cap 0 = 0) in Hcc0.
    fold cap in Hc.
    replace (map (fun j : Z =>
      if j <=? 0 then CompactCoordinate events cap j
      else CompactCoordinate events cap 0 + Znth j events 0 - Znth 0 events 0)
      (Zrange 1 (Zlength stones+1))) with stones in Hc.
    2:{ rewrite <- (map_events_stones__variable_crossing stones bridge) at 1.
        apply map_ext_in. intros i Hi. apply In_Zrange in Hi.
        fold events.
        rewrite (proj2 (Z.leb_gt i 0) ltac:(lia)), Hcc0, He0.
        lia. }
    replace (map (fun j : Z =>
      if j <=? Zlength stones+1 then CompactCoordinate events cap j
      else CompactCoordinate events cap (Zlength stones+1) + Znth j events 0 -
         Znth (Zlength stones+1) events 0)
      (Zrange 1 (Zlength stones+1))) with stones' in Hc.
    2:{ unfold stones',CompactStones. apply map_ext_in. intros i Hi.
        apply In_Zrange in Hi. now rewrite (proj2 (Z.leb_le i (Zlength stones+1)) ltac:(lia)). }
    rewrite Hcc0, He0, Hen, Z.add_0_l, Z.sub_0_r in Hc.
    exact Hc.
  }
  destruct (table_window_result__variable_crossing stones' table s t c ans
      ltac:(lia) Hcompressed_bridge Htablelen Hcompressed_len Htable Hwin
      (route_window_nonempty__variable_crossing s t c ltac:(lia) Hcompressed_bridge))
    as (p & [Hp Hv] & Hcost).
  destruct Hp as [x [Hx Hpath]].
  destruct ((proj2 (Htransfer ans)) (ex_intro _ x (ex_intro _ p (conj Hx (conj Hpath Hcost)))))
    as (y & q & Hy & Hq & Hqc).
  assert (Hbelow : Forall (fun x => x < bridge) stones).
  { rewrite Forall_forall in *. intros z Hz. specialize (Hhi z Hz); lia. }
  destruct (first_exit__variable_crossing s t bridge stones y q ltac:(lia) Hb ltac:(lia) Hbelow Hq)
    as (lastx & cut & Hlastx & Hcut & Hfirst & Hcutcost).
  unfold MinimumStoneLandings. exists cut. split; [split|lia].
  - exists lastx. auto.
  - intros other (z & Hz & Hr & Hbefore).
    destruct ((proj1 (Htransfer (StoneHits stones other)))
       (ex_intro _ z (ex_intro _ other (conj Hz (conj Hr eq_refl)))))
      as (cend & cpath & Hend & Hcpath & Hhits).
    specialize (Hv cpath ltac:(exists cend; auto)). lia.
Qed.
Lemma fixed_route_index__fixed_crossing :
  forall s endpoint path,
    FrogRoute s s endpoint path ->
    forall i, 0 <= i < Zlength path -> Znth i path 0 = i * s.
Proof.
  intros s endpoint path (Hlen & Hzero & Hend & Hsteps).
  assert (Hnat : forall n : nat, Z.of_nat n < Zlength path ->
      Znth (Z.of_nat n) path 0 = Z.of_nat n * s).
  {
    induction n as [|n IH]; intros Hn.
    - simpl. exact Hzero.
    - rewrite Nat2Z.inj_succ in Hn |- *.
      specialize (IH ltac:(lia)).
      specialize (Hsteps (Z.of_nat n) ltac:(lia)).
      replace (Z.succ (Z.of_nat n)) with (Z.of_nat n + 1) by lia.
      rewrite Z.mul_add_distr_r.
      lia.
  }
  intros i Hi.
  rewrite <- (Z2Nat.id i) by lia.
  apply Hnat.
  rewrite Z2Nat.id by lia.
  lia.
Qed.
Lemma fixed_member_index__fixed_crossing :
  forall (l : list Z) x,
    In x l <-> exists i, 0 <= i < Zlength l /\ Znth i l 0 = x.
Proof.
  intros l x; split.
  - intros Hin.
    apply In_nth with (d := 0) in Hin.
    destruct Hin as [n [Hn Hnth]].
    exists (Z.of_nat n).
    unfold Znth.
    rewrite Nat2Z.id, Zlength_correct.
    split; [lia | exact Hnth].
  - intros [i [Hi <-]].
    apply Znth_In_Zlength; exact Hi.
Qed.
Lemma mono_inc_nodup__fixed_crossing :
  forall l, mono_inc l -> NoDup l.
Proof.
  induction l as [|x l IH]; intros H.
  - constructor.
  - apply mono_inc_cons in H as [Hhead Htail].
    constructor.
    + intros Hin. rewrite Forall_forall in Hhead.
      specialize (Hhead x Hin). lia.
    + apply IH. exact Htail.
Qed.
Lemma fixed_route_hits__fixed_crossing :
  forall stones bridge s endpoint path,
    1 <= s -> bridge <= endpoint -> mono_inc stones ->
    Forall (Z.le 1) stones -> Forall (Z.ge (bridge - 1)) stones ->
    FrogRoute s s endpoint path ->
    StoneHits stones path = FixedJumpHits stones s.
Proof.
  intros stones bridge s endpoint path Hs Hbridge Hmono Hlo Hhi Hroute.
  pose proof (fixed_route_index__fixed_crossing s endpoint path Hroute) as Hindex.
  destruct Hroute as (Hlen & Hzero & Hend & Hsteps).
  rewrite Hindex in Hend by lia.
  assert (Hdup : NoDup path).
  {
    apply mono_inc_nodup__fixed_crossing.
    unfold mono_inc. intros i j Hi Hij Hj.
    rewrite !Hindex by lia. nia.
  }
  assert (Hmod : forall x, In x stones -> (In x path <-> x mod s = 0)).
  {
    intros x Hx; split.
    - intros Hin. apply fixed_member_index__fixed_crossing in Hin.
      destruct Hin as [i [Hi <-]]. rewrite Hindex by exact Hi.
      apply Z.mod_mul; lia.
    - intros Hm.
      rewrite Forall_forall in Hlo, Hhi.
      specialize (Hlo x Hx). specialize (Hhi x Hx).
      pose proof (Z.div_mod x s ltac:(lia)) as Hdiv.
      apply fixed_member_index__fixed_crossing.
      exists (x / s).
      assert (Hrange : 0 <= x / s < Zlength path) by nia.
      split; [exact Hrange|]. rewrite Hindex by exact Hrange. nia.
  }
  unfold StoneHits, FixedJumpHits; rewrite !Zlength_correct.
  f_equal. apply Permutation_length. apply NoDup_Permutation.
  - apply NoDup_filter. exact Hdup.
  - apply NoDup_filter. apply mono_inc_nodup__fixed_crossing. exact Hmono.
  - intros x; rewrite !filter_In, existsb_exists, Z.eqb_eq.
    split.
    + intros [Hp [y [Hy Heq]]]. apply Z.eqb_eq in Heq. subst y.
      split; [exact Hy | exact (proj1 (Hmod x Hy) Hp)].
    + intros [Hx Hm]. split.
      * exact (proj2 (Hmod x Hx) Hm).
      * exists x. split; [exact Hx | apply Z.eqb_refl].
Qed.
Lemma fixed_exit_exists__fixed_crossing :
  forall bridge s, 1 <= bridge -> 1 <= s ->
  exists path endpoint, bridge <= endpoint < bridge + s /\
    FrogRoute s s endpoint path /\
    forall i, 0 <= i < Zlength path - 1 -> Znth i path 0 < bridge.
Proof.
  intros bridge s Hbridge Hs.
  set (q := (bridge + s - 1) / s).
  assert (Hq : 0 <= q) by (unfold q; apply Z.div_pos; lia).
  pose proof (Z.div_mod (bridge + s - 1) s ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound (bridge + s - 1) s ltac:(lia)) as Hmod.
  fold q in Hdiv.
  assert (Hend : bridge <= q * s < bridge + s) by nia.
  set (path := map (fun n => Z.of_nat n * s) (seq 0 (S (Z.to_nat q)))).
  assert (Hlen : Zlength path = q + 1).
  {
    unfold path. rewrite Zlength_map, Zlength_correct, length_seq,
      Nat2Z.inj_succ, Z2Nat.id by lia. lia.
  }
  assert (Hindex : forall i, 0 <= i < Zlength path -> Znth i path 0 = i * s).
  {
    intros i Hi. unfold path, Znth.
    change (nth (Z.to_nat i)
      (map (fun n => Z.of_nat n * s) (seq O (S (Z.to_nat q))))
      (Z.of_nat O * s) = i * s).
    rewrite (@map_nth nat Z (fun n => Z.of_nat n * s) (seq O (S (Z.to_nat q))) O (Z.to_nat i)).
    rewrite seq_nth by lia.
    simpl. rewrite Z2Nat.id by lia. reflexivity.
  }
  exists path, (q*s). split; [exact Hend|].
  split.
  - unfold FrogRoute.
    split; [lia|].
    split.
    + rewrite Hindex by lia. lia.
    + split.
      * replace (Zlength path - 1) with q by lia.
        rewrite Hindex by lia. reflexivity.
      * intros i Hi. rewrite !Hindex by lia.
        replace ((i + 1) * s - i * s) with s by ring.
        lia.
  - intros i Hi. rewrite Hindex by lia.
    assert (Hle : i * s <= (q - 1) * s).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    nia.
Qed.
Lemma fixed_crossing_minimum__fixed_crossing :
  forall stones bridge s,
    1 <= bridge -> 1 <= s ->
    mono_inc stones -> Forall (Z.le 1) stones ->
    Forall (Z.ge (bridge - 1)) stones ->
    MinimumStoneLandings stones bridge s s (FixedJumpHits stones s).
Proof.
  intros stones bridge s Hbridge Hs Hmono Hlo Hhi.
  destruct (fixed_exit_exists__fixed_crossing bridge s Hbridge Hs)
    as [path [ep [Hep [Hroute Hexit]]]].
  assert (Hhits : StoneHits stones path = FixedJumpHits stones s).
  { exact (fixed_route_hits__fixed_crossing stones bridge s ep path
      Hs (proj1 Hep) Hmono Hlo Hhi Hroute). }
  unfold MinimumStoneLandings, min_value_of_subset, min_object_of_subset.
  exists path. split; [split | exact Hhits].
  - exists ep. auto.
  - intros other [ep' [Hep' [Hroute' Hexit']]].
    rewrite Hhits.
    rewrite (fixed_route_hits__fixed_crossing stones bridge s ep' other)
      by (assumption || lia).
    lia.
Qed.
Lemma route_snoc__landing_extension :
  forall s t x prefix,
    0 < Zlength prefix ->
    FrogRoute s t x (prefix ++ [x]) <->
    FrogRoute s t (Znth (Zlength prefix - 1) prefix 0) prefix /\
    s <= x - Znth (Zlength prefix - 1) prefix 0 <= t.
Proof.
  intros s t x p Hp.
  assert (Hlen : Zlength (p ++ [x]) = Zlength p + 1).
  { rewrite Zlength_app. change (Zlength [x]) with 1. reflexivity. }
  assert (Hlast : Znth (Zlength p) (p ++ [x]) 0 = x).
  { rewrite app_Znth2 by lia.
    replace (Zlength p - Zlength p) with 0 by lia.
    apply Znth0_cons. }
  unfold FrogRoute.
  rewrite Hlen.
  replace (Zlength p + 1 - 1) with (Zlength p) by lia.
  rewrite Hlast, (app_Znth1 0 p [x] 0) by lia.
  split.
  - intros [_ [Hz [_ Hstep]]].
    split.
    + split; [exact Hp|]. split; [exact Hz|]. split; [reflexivity|].
      intros i Hi. specialize (Hstep i ltac:(lia)).
      rewrite !app_Znth1 in Hstep by lia. exact Hstep.
    + specialize (Hstep (Zlength p - 1) ltac:(lia)).
      replace (Zlength p - 1 + 1) with (Zlength p) in Hstep by lia.
      rewrite Hlast, app_Znth1 in Hstep by lia. exact Hstep.
  - intros [[_ [Hz [_ Hstep]]] Hjump].
    split; [lia|]. split; [exact Hz|]. split; [reflexivity|].
    intros i Hi; destruct (Z.eq_dec (i+1) (Zlength p)) as [He|He].
    + rewrite He, Hlast, app_Znth1 by lia.
      replace i with (Zlength p - 1) by lia; exact Hjump.
    + rewrite !app_Znth1 by lia. apply Hstep. lia.
Qed.
Lemma hits_snoc__landing_extension :
  forall stones p x,
    StoneHits stones (p ++ [x]) =
    StoneHits stones p + if existsb (Z.eqb x) stones then 1 else 0.
Proof.
  intros. unfold StoneHits.
  rewrite filter_app, Zlength_app. simpl.
  destruct (existsb (Z.eqb x) stones); reflexivity.
Qed.
Lemma decode_ending__landing_extension :
  forall s t x route,
    1 <= s -> 0 < x -> FrogRoute s t x route ->
    exists p d, route = p ++ [x] /\ s <= d <= t /\ d <= x /\
      FrogRoute s t (x - d) p.
Proof.
  intros s t x route Hs Hx Hr.
  assert (Hne : route <> []).
  { intros ->. destruct Hr as [H _]. change (0 < 0) in H. lia. }
  destruct (@exists_last Z route Hne) as [p [last Hroute]]. subst route.
  assert (Hlen : Zlength (p ++ [last]) = Zlength p + 1).
  { rewrite Zlength_app. change (Zlength [last]) with 1. reflexivity. }
  assert (Hp : 0 < Zlength p).
  { destruct p as [|a p].
    - destruct Hr as [_ [Hstart [Hend _]]].
      change (last = 0) in Hstart. change (last = x) in Hend. lia.
    - rewrite Zlength_cons. pose proof (Zlength_nonneg p). lia. }
  assert (Hlast : last = x).
  { destruct Hr as [_ [_ [Hend _]]].
    rewrite Hlen in Hend.
    replace (Zlength p + 1 - 1) with (Zlength p) in Hend by lia.
    rewrite app_Znth2 in Hend by lia.
    replace (Zlength p - Zlength p) with 0 in Hend by lia.
    rewrite Znth0_cons in Hend. exact Hend. }
  subst last.
  apply (proj1 (route_snoc__landing_extension s t x p Hp)) in Hr.
  destruct Hr as [HpRoute Hd].
  assert (Hnonnegative : forall i, 0 <= i < Zlength p -> 0 <= Znth i p 0).
  { destruct HpRoute as [_ [Hz [_ Hstep]]].
    assert (Hnat : forall k : nat, Z.of_nat k < Zlength p -> 0 <= Znth (Z.of_nat k) p 0).
    { induction k as [|k IH]; intros Hk.
      - change (0 <= Znth 0 p 0). rewrite Hz. lia.
      - rewrite Nat2Z.inj_succ in *.
        specialize (IH ltac:(lia)).
        specialize (Hstep (Z.of_nat k) ltac:(lia)).
        replace (Z.succ (Z.of_nat k)) with (Z.of_nat k + 1) by lia. lia. }
    intros i Hi. rewrite <- (Z2Nat.id i) by lia. apply Hnat. lia. }
  specialize (Hnonnegative (Zlength p - 1) ltac:(lia)).
  exists p, (x - Znth (Zlength p - 1) p 0). split; [reflexivity|]. split; [lia|]. split; [lia|].
  all: try (replace (x - (x - Znth (Zlength p - 1) p 0)) with
     (Znth (Zlength p - 1) p 0) by lia; exact HpRoute).
Qed.
Lemma bounded_min__landing_extension :
  forall A (P : A -> Prop) (f : A -> Z) n,
  min_value_of_subset_with_default Z.le P f 101 n <->
    (n <= 101 /\ (forall a, P a -> n <= f a) /\
     (n < 101 -> exists a, P a /\ f a = n)).
Proof.
  intros A P f n. unfold min_value_of_subset_with_default, min_value_of_subset,
    min_object_of_subset.
  split.
  - intros [[[a [[Hpa Hlower] Hval]] Hmax]|[Hlower ->]].
    + split; [exact Hmax|]. split.
      * intros b Hb. rewrite <- Hval. apply Hlower. exact Hb.
      * intros _. exists a. auto.
    + split; [lia|]. split; [exact Hlower|]. intros Hfalse. lia.
  - intros [Hmax [Hlower Hwit]]. destruct (Z.eq_dec n 101) as [->|Hneq].
    + right. auto.
    + left. split; [|exact Hmax].
      destruct (Hwit ltac:(lia)) as [a [Ha Hval]].
      exists a. split; [split|].
      * exact Ha.
      * intros b Hb. rewrite Hval. apply Hlower. exact Hb.
      * exact Hval.
Qed.
Lemma extend_landing_table__landing_extension :
  forall stones table s t j x best,
    1 <= s -> 0 < x -> Zlength table = x ->
    j <= t + 1 -> (t < j \/ x < j) ->
    LandingTable stones table s t -> JumpMinimum table x s j best ->
    LandingTable stones
       (table ++ [if Z.eq_dec best 101 then best else
        best + (if existsb (Z.eqb x) stones then 1 else 0)]) s t.
Proof.
  intros stones table s t j x best Hs Hx Hlen Hj Hstop HT HM.
  set (charge := if existsb (Z.eqb x) stones then 1 else 0).
  assert (Hcharge : 0 <= charge <= 1).
  { unfold charge. destruct (existsb (Z.eqb x) stones); lia. }
  set (value := if Z.eq_dec best 101 then best else best + charge).
  unfold LandingTable in *. intros pos Hpos.
  rewrite Zlength_app in Hpos. change (Zlength [value]) with 1 in Hpos.
  destruct (Z.eq_dec pos x) as [->|Hneq].
  2:{ rewrite app_Znth1 by lia. apply HT. lia. }
  rewrite app_Znth2 by lia.
  replace (x - Zlength table) with 0 by lia. rewrite Znth0_cons.
  apply bounded_min__landing_extension.
  unfold JumpMinimum in HM.
  apply bounded_min__landing_extension in HM.
  destruct HM as [Hmax [Hlower Hwit]].
  assert (HlowerRoute : forall p, FrogRoute s t x p -> best + charge <= StoneHits stones p).
  { intros p Hp.
    destruct (decode_ending__landing_extension s t x p Hs Hx Hp)
      as [pre [d [-> [Hd [Hdx Hpre]]]]].
    assert (Hpred : s <= d < j /\ d <= x) by lia.
    specialize (Hlower d Hpred).
    specialize (HT (x-d) ltac:(lia)).
    apply bounded_min__landing_extension in HT.
    destruct HT as [_ [HP _]]. specialize (HP pre Hpre).
    rewrite hits_snoc__landing_extension. change (best + charge <= StoneHits stones pre + charge). lia. }
  assert (Hvalue : value <= 101 /\ value <= best + charge).
  { unfold value. destruct (Z.eq_dec best 101); lia. }
  destruct Hvalue as [Hv Hv'].
  repeat split; try assumption.
  - intros p Hp. specialize (HlowerRoute p Hp). lia.
  - intros Hbelow.
    assert (Hbest : best < 101).
    { unfold value in Hbelow. destruct (Z.eq_dec best 101); lia. }
    destruct (Hwit Hbest) as [d [[Hd Hdx] Hde]].
    specialize (HT (x-d) ltac:(lia)).
    apply bounded_min__landing_extension in HT.
    destruct HT as [_ [_ HP]].
    destruct (HP ltac:(change (Znth (x-d) table 101 = best) in Hde; lia))
      as [pre [Hroute Hhits]].
    exists (pre ++ [x]).
    split.
    + assert (Hpre : 0 < Zlength pre) by (destruct Hroute; assumption).
      apply (proj2 (route_snoc__landing_extension s t x pre Hpre)).
      pose proof Hroute as [_ [_ [Hend _]]].
      rewrite Hend. split; [exact Hroute|lia].
    + rewrite hits_snoc__landing_extension, Hhits, Hde.
      unfold value. destruct (Z.eq_dec best 101); [lia|reflexivity].
Qed.
Lemma compact_stone_increasing__landing_extension :
  forall locations bridge limit a b,
    1 <= limit -> mono_inc locations -> Forall (Z.le 1) locations ->
    0 <= a < b -> b <= Zlength locations ->
    CompactCoordinate (RiverEvents locations bridge) limit a <
    CompactCoordinate (RiverEvents locations bridge) limit b.
Proof.
  intros locations bridge limit a b Hl Hmono Hpos Hab Hb.
  unfold CompactCoordinate.
  set (delta := fun k =>
    Z.min limit (Znth (k + 1) (RiverEvents locations bridge) 0 -
                 Znth k (RiverEvents locations bridge) 0)).
  assert (Hs : forall lo hi, ListLib.sum (map delta (Zrange lo hi)) =
    Sum.sum (fun k => lo <= k < hi) delta).
  { intros lo hi. rewrite sum_range_unfold.
    unfold ListLib.sum. induction (Zrange lo hi); simpl; lia. }
  rewrite !Hs, (sum_Z_range_split 0 a b delta) by lia.
  assert (Hd : forall k, a <= k < b -> 1 <= delta k).
  { intros k Hk. unfold delta. apply Z.min_glb; [lia|].
    unfold RiverEvents.
    rewrite Znth_cons by lia.
    replace (k+1-1) with k by lia.
    rewrite app_Znth1 by lia.
    destruct (Z.eq_dec k 0) as [->| Hnz].
    - rewrite Znth0_cons.
      pose proof (proj1 (Forall_Znth (Z.le 1) 0 locations) Hpos 0 ltac:(lia)); lia.
    - rewrite Znth_cons by lia.
      rewrite app_Znth1 by lia.
      specialize (Hmono (k-1) k ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  pose proof (sum_Z_range_lower_bound a b delta 1 ltac:(lia) Hd). lia.
Qed.
Lemma compact_hits_here__landing_extension :
  forall locations bridge limit i x,
    1 <= limit -> mono_inc locations -> Forall (Z.le 1) locations ->
    0 <= i < Zlength locations ->
    CompactCoordinate (RiverEvents locations bridge) limit i < x <=
      CompactCoordinate (RiverEvents locations bridge) limit (i+1) ->
    (existsb (Z.eqb x) (CompactStones locations bridge limit) = true <->
     x = CompactCoordinate (RiverEvents locations bridge) limit (i+1)).
Proof.
  intros locations bridge limit i x Hl Hm Hp Hi Hx.
  unfold CompactStones. rewrite existsb_exists.
  split.
  - intros [y [Hmem Heq]]. apply Z.eqb_eq in Heq. subst y.
    apply in_map_iff in Hmem. destruct Hmem as [k [He Hmem]].
    apply <- In_Zrange in Hmem.
    destruct (Z_le_gt_dec k i) as [Hki|Hki].
    + destruct (Z.eq_dec k i) as [->|Hne]; [lia|].
      pose proof (compact_stone_increasing__landing_extension locations bridge limit
        k i Hl Hm Hp ltac:(lia) ltac:(lia)). lia.
    + destruct (Z.eq_dec k (i+1)) as [->|Hne]; [lia|].
      pose proof (compact_stone_increasing__landing_extension locations bridge limit
        (i+1) k Hl Hm Hp ltac:(lia) ltac:(lia)). lia.
  - intros ->.
    exists (CompactCoordinate (RiverEvents locations bridge) limit (i+1)). split; [apply in_map; apply In_Zrange; lia|apply Z.eqb_refl].
Qed.
Lemma compact_hits_past__landing_extension :
  forall locations bridge limit x,
    1 <= limit -> mono_inc locations -> Forall (Z.le 1) locations ->
    CompactCoordinate (RiverEvents locations bridge) limit (Zlength locations) < x ->
    existsb (Z.eqb x) (CompactStones locations bridge limit) = false.
Proof.
  intros locations bridge limit x Hl Hm Hp Hx.
  destruct (existsb (Z.eqb x) (CompactStones locations bridge limit)) eqn:He; [|reflexivity].
  unfold CompactStones in He. apply existsb_exists in He.
  destruct He as [y [Hmem Heq]]. apply Z.eqb_eq in Heq. subst y.
  apply in_map_iff in Hmem. destruct Hmem as [k [He Hmem]].
  apply <- In_Zrange in Hmem.
  destruct (Z.eq_dec k (Zlength locations)) as [->|Hne]; [lia|].
  pose proof (compact_stone_increasing__landing_extension locations bridge limit
    k (Zlength locations) Hl Hm Hp ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma event_stone__event_entries : forall stones bridge i,
  0 <= i < Zlength stones ->
  Znth (i + 1) (RiverEvents stones bridge) 0 = Znth i stones 0.
Proof.
  intros stones bridge i Hi.
  unfold RiverEvents.
  rewrite Znth_cons by lia.
  replace (i + 1 - 1) with i by lia.
  apply app_Znth1. exact Hi.
Qed.
Lemma event_bridge__event_entries : forall stones bridge,
  Znth (Zlength stones + 1) (RiverEvents stones bridge) 0 = bridge.
Proof.
  intros stones bridge. unfold RiverEvents.
  pose proof (Zlength_nonneg stones).
  rewrite Znth_cons by lia.
  replace (Zlength stones + 1 - 1) with (Zlength stones) by lia.
  rewrite app_Znth2 by lia.
  replace (Zlength stones - Zlength stones) with 0 by lia.
  reflexivity.
Qed.
Lemma event_stone_bounds__event_entries : forall stones bridge i,
  0 <= i < Zlength stones ->
  Forall (Z.le 1) stones -> Forall (Z.ge (bridge - 1)) stones ->
  1 <= Znth i stones 0 < bridge.
Proof.
  intros stones bridge i Hi Hlo Hhi.
  pose proof (proj1 (Forall_Znth (Z.le 1) 0 stones) Hlo i Hi).
  pose proof (proj1 (Forall_Znth (Z.ge (bridge - 1)) 0 stones) Hhi i Hi).
  lia.
Qed.
Lemma previous_lt_stone__event_entries : forall stones bridge i,
  0 <= i < Zlength stones -> mono_inc stones ->
  Forall (Z.le 1) stones ->
  Znth i (RiverEvents stones bridge) 0 < Znth i stones 0.
Proof.
  intros stones bridge i Hi Hmono Hlo.
  destruct (Z.eq_dec i 0) as [-> | Hpositive].
  - change (0 < Znth 0 stones 0).
    pose proof (proj1 (Forall_Znth (Z.le 1) 0 stones) Hlo 0 Hi).
    lia.
  - replace i with ((i - 1) + 1) at 1 by lia.
    rewrite event_stone__event_entries by lia.
    apply Hmono; lia.
Qed.
Lemma nondefault_stone_index__event_entries : forall stones i,
  0 <= i -> Znth i stones 0 <> 0 -> i < Zlength stones.
Proof.
  intros stones i Hi Hvalue.
  destruct (Z_lt_ge_dec i (Zlength stones)) as [Hlt | Hge]; auto.
  exfalso. apply Hvalue. unfold Znth.
  apply nth_overflow. rewrite Zlength_correct in Hge. lia.
Qed.
Lemma compact_coordinate_step__event_entries : forall events limit i,
  0 <= i ->
  CompactCoordinate events limit (i + 1) =
  CompactCoordinate events limit i +
  Z.min limit (Znth (i + 1) events 0 - Znth i events 0).
Proof.
  intros events limit i Hi.
  unfold CompactCoordinate, Zrange.
  replace (Z.to_nat (i + 1 - 0)) with (Z.to_nat (i - 0) + 1)%nat by lia.
  rewrite Zrange_aux_app, map_app, sum_app.
  replace (0 + Z.of_nat (Z.to_nat (i - 0))) with i by lia.
  cbn. lia.
Qed.
Lemma extend_jump_minimum__predecessor_scan :
  forall table x s j best,
    s <= j <= x ->
    JumpMinimum table x s j best ->
    JumpMinimum table x s (j + 1) (Z.min best (Znth (x - j) table 101)).
Proof.
  intros table x s j best Hrange Hmin.
  unfold JumpMinimum, min_value_of_subset_with_default,
    min_value_of_subset, min_object_of_subset in *.
  cbn in *.
  set (v := Znth (x - j) table 101).
  assert (Hlower : forall d, s <= d < j /\ d <= x ->
      best <= Znth (x - d) table 101).
  { intros d Hd; destruct Hmin as [[(w & [_ Hw] & Heq) _] | [Hw Heq]].
    - rewrite <- Heq. now apply Hw.
    - rewrite Heq. now apply Hw. }
  destruct (Z_le_gt_dec best v) as [Hkeep | Hreplace].
  - rewrite Z.min_l by lia.
    assert (Hlower' : forall d, s <= d < j + 1 /\ d <= x ->
        best <= Znth (x - d) table 101).
    { intros d Hd. destruct (Z.eq_dec d j) as [-> | Hdifferent].
      - exact Hkeep.
      - apply Hlower; lia. }
    destruct Hmin as [[(w & [Hw _] & Heq) Hcap] | [_ Heq]].
    + left. split; [|exact Hcap].
      exists w. split; [|exact Heq].
      split.
      * change (s <= w < j /\ w <= x) in Hw.
        change (s <= w < j + 1 /\ w <= x). lia.
      * intros d Hd. rewrite Heq. now apply Hlower'.
    + right. split; [|exact Heq]. intros d Hd.
      specialize (Hlower' d Hd). lia.
  - rewrite Z.min_r by lia. left.
    assert (Hcap : best <= 101).
    { destruct Hmin as [[_ Hcap] | [_ ->]]; lia. }
    split; [|lia]. exists j. split; [|reflexivity].
    split.
    + change (s <= j < j + 1 /\ j <= x). lia.
    + intros d Hd. change (s <= d < j + 1 /\ d <= x) in Hd.
    destruct (Z.eq_dec d j) as [-> | Hdifferent]; [lia|].
    specialize (Hlower d ltac:(lia)). lia.
Qed.
Lemma landing_table_nonnegative__predecessor_scan :
  forall stones table s t x,
    0 <= x < Zlength table ->
    LandingTable stones table s t ->
    0 <= Znth x table 101.
Proof.
  intros stones table s t x Hx Htable.
  specialize (Htable x Hx).
  unfold min_value_of_subset_with_default in Htable.
  destruct Htable as [[(path & _ & Hhits) _] | [_ ->]].
  - rewrite <- Hhits. unfold StoneHits. apply Zlength_nonneg.
  - lia.
Qed.
Lemma keep_jump_minimum__predecessor_scan :
  forall table x s j best,
    s <= j <= x ->
    best <= 101 ->
    best <= Znth (x - j) table 0 ->
    JumpMinimum table x s j best ->
    JumpMinimum table x s (j + 1) best.
Proof.
  intros table x s j best Hrange Hsent Hkeep Hmin.
  pose proof (extend_jump_minimum__predecessor_scan table x s j best Hrange Hmin) as Hnew.
  rewrite Z.min_l in Hnew; [exact Hnew |].
  destruct (Z_lt_ge_dec (x - j) (Zlength table)).
  - rewrite (Znth_indep table (x - j) 101 0) by lia. exact Hkeep.
  - unfold Znth. rewrite nth_overflow; [exact Hsent |].
    rewrite Zlength_correct in *. lia.
Qed.
Lemma extend_window_minimum__window_scan :
  forall table lo hi m,
    lo <= hi ->
    WindowMinimum table lo hi m ->
    WindowMinimum table lo (hi + 1) (Z.min m (Znth hi table 101)).
Proof.
  intros table lo hi m Hlo Hmin.
  unfold WindowMinimum, min_value_of_subset_with_default,
    min_value_of_subset, min_object_of_subset in *.
  assert (Hbounds : forall x, lo <= x < hi -> m <= Znth x table 101).
  { intros x Hx. destruct Hmin as [((y & (Hy & Hle) & Heq) & _) | (Hle & ->)].
    - rewrite <- Heq. apply Hle. exact Hx.
    - apply Hle. exact Hx. }
  destruct (Z_le_gt_dec (Znth hi table 101) m) as [Hnew | Hold].
  - rewrite Z.min_r by lia.
    left. split.
    + exists hi. split; [split|reflexivity].
      * change (lo <= hi < hi + 1). lia.
      * intros x Hx. change (lo <= x < hi + 1) in Hx.
        destruct (Z.eq_dec x hi) as [->|Hneq]; [lia|].
        specialize (Hbounds x ltac:(lia)). lia.
    + assert (m <= 101) by (destruct Hmin as [(_ & Hcap)|(_ & ->)]; lia).
      lia.
  - rewrite Z.min_l by lia.
    destruct Hmin as [((y & (Hy & Hle) & Heq) & Hcap)|(Hle & Heq)].
    + left. split; [|exact Hcap].
      exists y. split; [split|exact Heq].
      * change (lo <= y < hi + 1). change (lo <= y < hi) in Hy. lia.
      * intros x Hx. change (lo <= x < hi + 1) in Hx.
        destruct (Z.eq_dec x hi) as [->|Hneq]; [lia|].
        apply Hle. change (lo <= x < hi). lia.
    + right. split; [|exact Heq].
      intros x Hx. change (lo <= x < hi + 1) in Hx.
      destruct (Z.eq_dec x hi) as [->|Hneq]; [lia|].
      apply Hle. change (lo <= x < hi). lia.
Qed.
Lemma window_zero_default_le__window_scan :
  forall (table : list Z) index,
    0 <= index ->
    Znth index table 0 <= Znth index table 101.
Proof.
  intros table index Hindex.
  destruct (Z_lt_ge_dec index (Zlength table)).
  - rewrite (Znth_indep table index 0 101) by lia. lia.
  - assert (Hbound : (List.length table <= Z.to_nat index)%nat).
    { rewrite Zlength_correct in *. lia. }
    unfold Znth. rewrite !nth_overflow by exact Hbound. lia.
Qed.
Lemma last_event__window_scan :
  forall (locations : list Z) length,
    Znth (Zlength locations + 1) (RiverEvents locations length) 0 = length.
Proof.
  intros locations bridge.
  unfold Znth, RiverEvents.
  rewrite Zlength_correct.
  replace (Z.to_nat (Z.of_nat (List.length locations) + 1))
    with (S (List.length locations)) by lia.
  simpl. rewrite app_nth2 by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.
Lemma empty_window__window_scan :
  forall table lo, WindowMinimum table lo lo 101.
Proof.
  intros. unfold WindowMinimum, min_value_of_subset_with_default.
  right. split; [|reflexivity].
  intros x Hx. change (lo <= x < lo) in Hx. lia.
Qed.
Lemma fixed_prefix_step__fixed_scan :
  forall locations i s,
    0 <= i < Zlength locations -> 0 < s ->
    Forall (Z.le 1) locations ->
    FixedJumpHits (sublist 0 (i + 1) locations) s =
      FixedJumpHits (sublist 0 i locations) s +
        (if Z.eqb (Z.rem (Znth i locations 0) s) 0 then 1 else 0).
Proof.
  intros locations i s Hi Hs Hall.
  assert (Hvalue : 0 <= Znth i locations 0).
  { pose proof ((proj1 (Forall_Znth (Z.le 1) 0 locations)) Hall i Hi).
    lia. }
  rewrite (sublist_split 0 (i + 1) i locations) by lia.
  rewrite (sublist_single 0 i locations) by lia.
  unfold FixedJumpHits. rewrite filter_app, Zlength_app.
  rewrite Z.rem_mod_nonneg by lia.
  cbn [filter]. destruct ((Znth i locations 0 mod s) =? 0);
    rewrite ?Zlength_cons, ?Zlength_nil; lia.
Qed.
Lemma events_increasing__initial_table : forall stones bridge,
  1 <= bridge ->
  mono_inc stones ->
  Forall (Z.le 1) stones ->
  Forall (Z.ge (bridge - 1)) stones ->
  mono_inc (RiverEvents stones bridge).
Proof.
  intros stones bridge Hbridge Hinc Hlo Hhi.
  unfold RiverEvents.
  apply mono_inc_iff_ind.
  apply (proj2 (mono_inc_ind_app (0 :: stones) [bridge])).
  split.
  - constructor.
    + now apply mono_inc_iff_ind.
    + rewrite Forall_forall in *. intros x Hx. specialize (Hlo x Hx). lia.
  - split.
    + apply mono_inc_iff_ind, mono_inc_single.
    + intros a b Ha Hb. cbn in Hb. destruct Hb as [<- | []].
      cbn in Ha. destruct Ha as [<- | Ha]; [lia |].
      rewrite Forall_forall in Hhi. specialize (Hhi a Ha).
      apply Z.ge_le in Hhi. lia.
Qed.
Lemma list_sum_positive__initial_table : forall (xs : list Z),
  Forall (fun x => 0 < x) xs ->
  xs <> [] ->
  0 < sum xs.
Proof.
  intros xs H. induction H; [contradiction |].
  intros _. destruct l as [|y ys].
  - cbn. lia.
  - specialize (IHForall ltac:(discriminate)).
    change (0 < x + sum (y :: ys)). lia.
Qed.
Lemma compact_stone_positive__initial_table : forall stones bridge limit x,
  1 <= bridge ->
  1 <= limit ->
  mono_inc stones ->
  Forall (Z.le 1) stones ->
  Forall (Z.ge (bridge - 1)) stones ->
  In x (CompactStones stones bridge limit) ->
  0 < x.
Proof.
  intros stones bridge limit x Hb Hlimit Hinc Hlo Hhi Hx.
  unfold CompactStones in Hx.
  apply in_map_iff in Hx as [i [<- Hi]].
  apply In_Zrange in Hi.
  pose proof (events_increasing__initial_table stones bridge Hb Hinc Hlo Hhi) as Hmono.
  unfold CompactCoordinate.
  apply list_sum_positive__initial_table.
  - apply Forall_forall. intros y Hy.
    apply in_map_iff in Hy as [j [<- Hj]].
    apply In_Zrange in Hj.
    assert (Hlen : Zlength (RiverEvents stones bridge) = Zlength stones + 2).
    { unfold RiverEvents. rewrite Zlength_cons, Zlength_app, Zlength_cons,
        Zlength_nil. lia. }
    specialize (Hmono j (j + 1) ltac:(lia) ltac:(lia) ltac:(lia)).
    destruct (Z.min_spec limit (Znth (j + 1) (RiverEvents stones bridge) 0 - Znth j (RiverEvents stones bridge) 0)) as [[_ ->] | [_ ->]]; lia.
  - intro Hempty.
    assert (Hz : In 0 (Zrange 0 i)) by (apply In_Zrange; lia).
    pose proof (in_map
      (fun j => Z.min limit (Znth (j + 1) (RiverEvents stones bridge) 0 -
        Znth j (RiverEvents stones bridge) 0)) _ _ Hz) as Himage.
    rewrite Hempty in Himage. contradiction.
Qed.
Lemma landing_origin__initial_table : forall stones bridge limit s t,
  1 <= bridge ->
  1 <= limit ->
  mono_inc stones ->
  Forall (Z.le 1) stones ->
  Forall (Z.ge (bridge - 1)) stones ->
  LandingTable (CompactStones stones bridge limit) [0] s t.
Proof.
  intros stones bridge limit s t Hb Hlimit Hinc Hlo Hhi x Hx.
  rewrite Zlength_cons, Zlength_nil in Hx.
  assert (x = 0) by lia. subst x.
  change (min_value_of_subset_with_default Z.le (FrogRoute s t 0)
    (StoneHits (CompactStones stones bridge limit)) 101 0).
  assert (Hmiss : existsb (Z.eqb 0) (CompactStones stones bridge limit) = false).
  { destruct (existsb (Z.eqb 0) (CompactStones stones bridge limit)) eqn:Heqb;
      [|reflexivity].
    apply existsb_exists in Heqb as [c [Hc Heq]].
    apply Z.eqb_eq in Heq. subst c.
    pose proof (compact_stone_positive__initial_table stones bridge limit 0
      Hb Hlimit Hinc Hlo Hhi Hc).
    lia. }
  assert (Hhits : StoneHits (CompactStones stones bridge limit) [0] = 0).
  { unfold StoneHits. cbn [filter]. rewrite Hmiss. reflexivity. }
  left. split; [|lia].
  exists [0]. split; [|exact Hhits].
  split.
  - change (FrogRoute s t 0 [0]).
    unfold FrogRoute. rewrite Zlength_cons, Zlength_nil.
    repeat split; try reflexivity; lia.
  - intros path _. rewrite Hhits. unfold StoneHits.
    apply Zlength_nonneg.
Qed.
