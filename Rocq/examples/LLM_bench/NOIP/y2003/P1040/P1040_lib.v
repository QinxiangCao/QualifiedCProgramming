From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin.
From SumLib Require Import ZRange.
Import ListNotations.
Local Open Scope Z_scope.

Inductive ScoreTree :=
| EmptyTree
| NodeTree (left : ScoreTree) (label : Z) (right : ScoreTree).

Fixpoint Inorder (t : ScoreTree) : list Z :=
  match t with
  | EmptyTree => []
  | NodeTree l k r => Inorder l ++ k :: Inorder r
  end.

Fixpoint Preorder (t : ScoreTree) : list Z :=
  match t with
  | EmptyTree => []
  | NodeTree l k r => k :: (Preorder l ++ Preorder r)
  end.

Fixpoint TreeScore (weights : list Z) (t : ScoreTree) : Z :=
  match t with
  | EmptyTree => 1
  | NodeTree EmptyTree k EmptyTree => Znth k weights 0
  | NodeTree l k r => TreeScore weights l * TreeScore weights r + Znth k weights 0
  end.

(* The inorder labels are exactly [lo, hi]: the root separates two
   contiguous inorder intervals and an empty interval contains no node. *)
Fixpoint IntervalTree (lo hi : Z) (t : ScoreTree) : Prop :=
  match t with
  | EmptyTree => lo > hi
  | NodeTree l k r =>
      lo <= k <= hi /\ IntervalTree lo (k - 1) l /\ IntervalTree (k + 1) hi r
  end.

Lemma IntervalTree_inorder : forall t lo hi,
  IntervalTree lo hi t -> Inorder t = Zrange lo (hi + 1).
Proof.
  induction t as [|l IHl k r IHr]; intros lo hi H; simpl in *.
  - unfold Zrange. replace (Z.to_nat (hi + 1 - lo)) with 0%nat by lia.
    reflexivity.
  - destruct H as [[Hlo Hhi] [Hl Hr]].
    rewrite (IHl _ _ Hl), (IHr _ _ Hr).
    unfold Zrange.
    replace (Z.to_nat (hi + 1 - lo)) with
      (Z.to_nat (k - 1 + 1 - lo) + S (Z.to_nat (hi + 1 - (k + 1))))%nat by lia.
    rewrite Zrange_aux_app.
    replace (lo + Z.of_nat (Z.to_nat (k - 1 + 1 - lo))) with k by lia.
    reflexivity.
Qed.

Lemma IntervalTree_score_positive : forall t ws n lo hi,
  (forall k, 1 <= k <= n -> 1 <= Znth k ws 0) ->
  1 <= lo -> hi <= n -> IntervalTree lo hi t -> 1 <= TreeScore ws t.
Proof.
  induction t as [|l IHl k r IHr]; intros ws n lo hi Hweights Hlo Hhi Hrange.
  - cbn; lia.
  - change (lo <= k <= hi /\ IntervalTree lo (k - 1) l /\
      IntervalTree (k + 1) hi r) in Hrange.
    destruct Hrange as [Hk [Hl Hr]].
    pose proof (Hweights k ltac:(lia)).
    pose proof (IHl ws n lo (k - 1) Hweights Hlo ltac:(lia) Hl).
    pose proof (IHr ws n (k + 1) hi Hweights ltac:(lia) Hhi Hr).
    destruct l, r; cbn [TreeScore] in *; nia.
Qed.

(* Extending an interval by a positive-weight endpoint gives a tree
   whose score does not decrease. Thus a full-tree bound also bounds
   all legal trees on nonempty subintervals. *)
Lemma IntervalTree_score_bound : forall t ws n lo hi bound,
  (forall k, 1 <= k <= n -> 1 <= Znth k ws 0) ->
  (forall full, IntervalTree 1 n full -> TreeScore ws full <= bound) ->
  1 <= lo <= hi -> hi <= n -> IntervalTree lo hi t ->
  TreeScore ws t <= bound.
Proof.
  intros t ws n lo hi bound Hweights Hbound Hlo Hhi Htree.
  assert (Hextend : forall fuel a b s,
    (Z.to_nat (a - 1 + n - b) <= fuel)%nat ->
    1 <= a <= b -> b <= n -> IntervalTree a b s ->
    TreeScore ws s <= bound).
  {
    induction fuel as [|fuel IH]; intros a b s Hfuel Ha Hb Hs.
    - assert (a = 1 /\ b = n) by lia.
      destruct H as [-> ->]. now apply Hbound.
    - destruct (Z.eq_dec a 1) as [-> | Hneq].
      + destruct (Z.eq_dec b n) as [-> | Hneq].
        * now apply Hbound.
        * set (u := NodeTree s (b + 1) EmptyTree).
          assert (IntervalTree 1 (b + 1) u).
          { unfold u; simpl. replace (b + 1 - 1) with b by lia; auto with zarith. }
          specialize (IH 1 (b + 1) u ltac:(lia) ltac:(lia) ltac:(lia) H).
          pose proof (Hweights (b + 1) ltac:(lia)).
          destruct s as [|sl sk sr]; [simpl in Hs; lia |].
          change (TreeScore ws (NodeTree sl sk sr) * 1 + Znth (b + 1) ws 0 <= bound) in IH.
          lia.
      + set (u := NodeTree EmptyTree (a - 1) s).
        assert (IntervalTree (a - 1) b u).
        { unfold u; simpl. replace (a - 1 + 1) with a by lia; auto with zarith. }
        specialize (IH (a - 1) b u ltac:(lia) ltac:(lia) Hb H).
        pose proof (Hweights (a - 1) ltac:(lia)).
        destruct s as [|sl sk sr]; [simpl in Hs; lia |].
        change (1 * TreeScore ws (NodeTree sl sk sr) + Znth (a - 1) ws 0 <= bound) in IH.
        lia.
  }
  now apply (Hextend (Z.to_nat (lo - 1 + n - hi)) lo hi t).
Qed.

(* The maximum score and one maximizing tree's preorder, independent of DP. *)
Definition MaximumBinaryTreeScore (weights : list Z) (n ans : Z) (order : list Z) : Prop :=
  max_value_of_subset Z.le (IntervalTree 1 n) (TreeScore weights) ans /\
  exists t, IntervalTree 1 n t /\ TreeScore weights t = ans /\ Preorder t = order.

Definition MatrixGet (matrix : list (list Z)) (i j : Z) : Z :=
  Znth j (Znth i matrix []) 0.

Definition MatrixSet (matrix : list (list Z)) (i j v : Z) : list (list Z) :=
  replace_Znth i (replace_Znth j v (Znth i matrix [])) matrix.

(* Empty child intervals have an implicit score of one and no table entry. *)
Definition ChildScore (scores : list (list Z)) (lo hi : Z) : Z :=
  if lo <=? hi then MatrixGet scores lo hi else 1.

(* A built cell stores the maximum and a root obtaining that maximum.
   Its immediate children independently use the maxima in their cells. *)
Definition BuiltIntervals (weights : list Z) (scores roots : list (list Z))
  (n width next_lo : Z) : Prop :=
  forall lo hi, 1 <= lo <= hi -> hi <= n ->
    (hi - lo + 1 < width \/ hi - lo + 1 = width /\ lo < next_lo) ->
    let best := MatrixGet scores lo hi in
    let k := MatrixGet roots lo hi in
    max_value_of_subset Z.le (IntervalTree lo hi) (TreeScore weights) best /\
    lo <= k <= hi /\
    best = (if lo =? hi then Znth k weights 0 else
      ChildScore scores lo (k - 1) * ChildScore scores (k + 1) hi + Znth k weights 0).

(* The best root among the roots already considered. An empty prefix
   has score zero, below all legal tree scores on the interval. *)
Definition RootPrefix (weights : list Z) (scores : list (list Z))
  (lo hi next best root : Z) : Prop :=
  let candidate := fun k =>
    ChildScore scores lo (k - 1) * ChildScore scores (k + 1) hi + Znth k weights 0 in
  (next = lo /\ best = 0 /\ root = lo) \/
  (lo <= root < next /\ candidate root = best /\
   max_value_of_subset Z.le (fun k => lo <= k < next) candidate best).

(* The chosen root of each nonempty contained interval lies in that interval. *)
Definition RootsInRange (roots : list (list Z)) (lo hi : Z) : Prop :=
  forall a b, lo <= a <= b -> b <= hi -> a <= MatrixGet roots a b <= b.

(* Every nonempty subtree uses the root recorded for its inorder interval. *)
Fixpoint TreeUsesRoots (roots : list (list Z)) (lo hi : Z) (t : ScoreTree) : Prop :=
  match t with
  | EmptyTree => lo = hi + 1
  | NodeTree l k r =>
      lo <= k <= hi /\ k = MatrixGet roots lo hi /\
      TreeUsesRoots roots lo (k - 1) l /\ TreeUsesRoots roots (k + 1) hi r
  end.

(* Replace the designated output range by the preorder implied by the
   root selections. The output outside the range is preserved. *)
Definition WrittenPreorder (roots : list (list Z))
  (old new : list Z) (lo hi pos : Z) : Prop :=
  exists t, IntervalTree lo hi t /\ TreeUsesRoots roots lo hi t /\
    new = sublist 0 pos old ++ Preorder t ++ sublist (pos + hi - lo + 1) (Zlength old) old.


Lemma diagonal_replace_shadow__diagonal : forall {A : Type} i a b (xs : list A),
  replace_Znth i b (replace_Znth i a xs) = replace_Znth i b xs.
Proof.
  intros A i a b xs. unfold replace_Znth.
  generalize (Z.to_nat i) as k. clear i.
  induction xs as [|x xs IH]; intros [|k]; simpl; f_equal; auto.
Qed.
Lemma diagonal_singleton__diagonal : forall i t,
  IntervalTree i i t -> t = NodeTree EmptyTree i EmptyTree.
Proof.
  intros i [|l k r] H.
  - cbn in H; lia.
  - cbn in H. destruct H as [[H1 H2] [Hl Hr]].
    assert (k = i) by lia. subst k.
    destruct l as [|ll lk lr]; [|cbn in Hl; lia].
    destruct r as [|rl rk rr]; [reflexivity|cbn in Hr; lia].
Qed.
Lemma matrix_diagonal_update__diagonal : forall ws ss rs n i,
  1 <= i <= n ->
  0 <= i < Zlength ss -> 0 <= i < Zlength rs ->
  0 <= i < Zlength (Znth i ss []) -> 0 <= i < Zlength (Znth i rs []) ->
  BuiltIntervals ws ss rs n 1 i ->
  BuiltIntervals ws (MatrixSet ss i i (Znth i ws 0)) (MatrixSet rs i i i) n 1 (i+1).
Proof.
  intros ws ss rs n i Hi Hs Hr Hsr Hrr Hbuilt.
  intros lo hi Hrange Hhi Hwidth.
  assert (hi = lo) by lia. subst hi.
  assert (lo <= i) by lia.
  destruct (Z.eq_dec lo i) as [->|Hne].
  - unfold MatrixGet, MatrixSet.
    rewrite (Znth_replace_Znth_Same [] ss), (Znth_replace_Znth_Same [] rs) by lia.
    rewrite !Znth_replace_Znth_Same by lia.
    rewrite Z.eqb_refl.
    split.
    + exists (NodeTree EmptyTree i EmptyTree).
      split; [|reflexivity].
      split; [change (i <= i <= i /\ i > i - 1 /\ i+1 > i); lia|].
      intros t Ht.
      rewrite (diagonal_singleton__diagonal i t Ht).
      apply Z.le_refl.
    + split; lia.
  - unfold MatrixGet, MatrixSet.
    rewrite (Znth_replace_Znth_Diff [] ss), (Znth_replace_Znth_Diff [] rs) by lia.
    rewrite Z.eqb_refl.
    specialize (Hbuilt lo lo Hrange Hhi ltac:(lia)).
    unfold MatrixGet in Hbuilt.
    rewrite Z.eqb_refl in Hbuilt. exact Hbuilt.
Qed.
Lemma matrix_update_lookup__interval_update : forall m i j v a b,
  0 <= i < Zlength m -> 0 <= a < Zlength m ->
  0 <= j < Zlength (Znth i m []) ->
  (a = i -> 0 <= b < Zlength (Znth i m [])) ->
  MatrixGet (MatrixSet m i j v) a b =
  if Z.eq_dec a i then if Z.eq_dec b j then v else MatrixGet m a b
  else MatrixGet m a b.
Proof.
  intros m i j v a b Hi Ha Hj Hb.
  unfold MatrixGet, MatrixSet.
  destruct (Z.eq_dec a i) as [-> | Hai].
  - rewrite Znth_replace_Znth_Same by lia.
    specialize (Hb eq_refl).
    destruct (Z.eq_dec b j) as [-> | Hbj].
    + apply Znth_replace_Znth_Same; lia.
    + apply Znth_replace_Znth_Diff; lia.
  - rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma candidate_optimal_at_root__interval_update : forall ws ss rs n width lo hi k,
  BuiltIntervals ws ss rs n width lo ->
  (forall i, 1 <= i <= n -> 1 <= Znth i ws 0) ->
  1 <= lo -> lo < hi -> hi <= n -> hi - lo + 1 = width -> lo <= k <= hi ->
  let score := ChildScore ss lo (k - 1) * ChildScore ss (k + 1) hi + Znth k ws 0 in
  (exists t, IntervalTree lo hi t /\ TreeScore ws t = score) /\
  (forall l r, IntervalTree lo (k - 1) l -> IntervalTree (k + 1) hi r ->
    TreeScore ws (NodeTree l k r) <= score).
Proof.
  intros ws ss rs n width lo hi k Hbuilt Hw Hlo Hlt Hhi Hwidth Hk.
  assert (Hchild : forall a b, 1 <= a -> b <= n -> b - a + 1 < width ->
    max_value_of_subset Z.le (IntervalTree a b) (TreeScore ws) (ChildScore ss a b)).
  {
    intros a b Ha Hb Hshort. unfold ChildScore.
    destruct (Z.leb_spec a b).
    - exact (proj1 (Hbuilt a b ltac:(lia) Hb (or_introl Hshort))).
    - exists EmptyTree. split; [split; [change (a > b); lia |]| reflexivity].
      intros t Ht. change (IntervalTree a b t) in Ht.
      change (TreeScore ws t <= 1).
      destruct t; simpl in *; lia.
  }
  assert (Hscore : forall l r, IntervalTree lo (k - 1) l -> IntervalTree (k + 1) hi r ->
    TreeScore ws (NodeTree l k r) = TreeScore ws l * TreeScore ws r + Znth k ws 0).
  { intros l r Hl Hr. destruct l, r; try reflexivity; simpl in Hl,Hr; lia. }
  destruct (Hchild lo (k - 1) Hlo ltac:(lia) ltac:(lia)) as (l & [Hl Hmaxl] & El).
  destruct (Hchild (k + 1) hi ltac:(lia) Hhi ltac:(lia)) as (r & [Hr Hmaxr] & Er).
  split.
  - exists (NodeTree l k r). split; [simpl; auto | now rewrite Hscore, El, Er].
  - intros l' r' Hl' Hr'.
    pose proof (IntervalTree_score_positive l' ws n lo (k - 1) Hw Hlo ltac:(lia) Hl').
    pose proof (IntervalTree_score_positive r' ws n (k + 1) hi Hw ltac:(lia) Hhi Hr').
    specialize (Hmaxl l' Hl'). specialize (Hmaxr r' Hr').
    rewrite Hscore by assumption. nia.
Qed.
Lemma built_interval_step__interval_update : forall ws ss rs n width lo hi best root,
  BuiltIntervals ws ss rs n width lo ->
  RootPrefix ws ss lo hi (hi + 1) best root ->
  (forall i, 1 <= i <= n -> 1 <= Znth i ws 0) ->
  1 <= lo -> lo < hi -> hi <= n -> hi - lo + 1 = width ->
  Zlength ss = 30 -> Zlength rs = 30 -> n < 30 ->
  Zlength (Znth lo ss []) = 30 -> Zlength (Znth lo rs []) = 30 ->
  BuiltIntervals ws (MatrixSet ss lo hi best) (MatrixSet rs lo hi root) n width (lo + 1).
Proof.
  intros ws ss rs n width lo hi best root Hbuilt Hprefix Hw Hlo Hlt Hhi Hwidth Hss Hrs Hn HrowS HrowR.
  assert (HkeepS : forall a b, 1 <= a <= b -> b <= n -> (a <> lo \/ b <> hi) ->
    MatrixGet (MatrixSet ss lo hi best) a b = MatrixGet ss a b).
  { intros a b Hab Hbn Hne. rewrite matrix_update_lookup__interval_update by lia.
    destruct (Z.eq_dec a lo), (Z.eq_dec b hi); intuition congruence. }
  assert (HkeepR : forall a b, 1 <= a <= b -> b <= n -> (a <> lo \/ b <> hi) ->
    MatrixGet (MatrixSet rs lo hi root) a b = MatrixGet rs a b).
  { intros a b Hab Hbn Hne. rewrite matrix_update_lookup__interval_update by lia.
    destruct (Z.eq_dec a lo), (Z.eq_dec b hi); intuition congruence. }
  assert (Hshort : forall a b, 1 <= a -> b <= n -> b - a + 1 < width ->
    ChildScore (MatrixSet ss lo hi best) a b = ChildScore ss a b).
  { intros a b Ha Hb Hlen. unfold ChildScore.
    destruct (Z.leb_spec a b); [apply HkeepS; lia | reflexivity]. }
  intros a b Hab Hbn Hnew. cbv zeta.
  destruct (Z.eq_dec a lo) as [-> | Hane]; [destruct (Z.eq_dec b hi) as [-> | Hbne] |].
  - rewrite !matrix_update_lookup__interval_update by lia.
    destruct (Z.eq_dec lo lo), (Z.eq_dec hi hi); try congruence.
    simpl in Hprefix. destruct Hprefix as [[Hbad _] | (Hroot & Ebest & Hmax)]; [lia|].
    assert (Hopt : forall k, lo <= k <= hi ->
      (exists t, IntervalTree lo hi t /\
        TreeScore ws t = ChildScore ss lo (k - 1) * ChildScore ss (k + 1) hi + Znth k ws 0) /\
      (forall l r, IntervalTree lo (k - 1) l -> IntervalTree (k + 1) hi r ->
        TreeScore ws (NodeTree l k r) <=
          ChildScore ss lo (k - 1) * ChildScore ss (k + 1) hi + Znth k ws 0)).
    { intros k Hk. exact (candidate_optimal_at_root__interval_update ws ss rs n width lo hi k
      Hbuilt Hw Hlo Hlt Hhi Hwidth Hk). }
    destruct (Hopt root ltac:(lia)) as [(t & Ht & Et) _].
    split.
    + exists t. split; [split; [exact Ht |] | lia].
      intros other Htree. change (IntervalTree lo hi other) in Htree.
      change (TreeScore ws other <= TreeScore ws t).
      destruct other as [|l k r]; cbn [IntervalTree] in Htree; [lia|].
      destruct Htree as (Hk & Hl & Hr).
      destruct (Hopt k Hk) as [_ Hbound].
      destruct Hmax as [q [[Hq Hmax] Eq]].
      specialize (Hmax k ltac:(change (lo <= k < hi + 1); lia)).
      specialize (Hbound l r Hl Hr).
      lia.
    + split; [lia |].
      destruct (Z.eqb_spec lo hi); [lia|].
      rewrite !Hshort by lia. symmetry; exact Ebest.
  - assert (Hold : b - lo + 1 < width \/ b - lo + 1 = width /\ lo < lo) by lia.
    rewrite HkeepS, HkeepR by lia.
    destruct (Hbuilt lo b Hab Hbn Hold) as (Hm & Hk & He).
    split; [exact Hm | split; [exact Hk|]].
    destruct (Z.eqb lo b); [exact He|].
    rewrite !Hshort by lia. exact He.
  - assert (Hold : b - a + 1 < width \/ b - a + 1 = width /\ a < lo) by lia.
    rewrite HkeepS, HkeepR by lia.
    destruct (Hbuilt a b Hab Hbn Hold) as (Hm & Hk & He).
    split; [exact Hm | split; [exact Hk|]].
    destruct (Z.eqb a b); [exact He|].
    rewrite !Hshort by lia. exact He.
Qed.
Lemma score_follows_roots__best_result :
  forall ws ss rs n t lo hi,
    BuiltIntervals ws ss rs n (n + 1) 1 ->
    1 <= lo -> hi <= n ->
    TreeUsesRoots rs lo hi t ->
    TreeScore ws t = ChildScore ss lo hi.
Proof.
  intros ws ss rs n t.
  induction t as [|l IHl k r IHr]; intros lo hi Hbuilt Hlo Hhi Huses.
  - cbn [TreeUsesRoots] in Huses.
    unfold ChildScore.
    rewrite (proj2 (Z.leb_gt lo hi)) by lia.
    reflexivity.
  - cbn [TreeUsesRoots] in Huses.
    destruct Huses as [Hk [Hroot [Hl Hr]]].
    pose proof (IHl lo (k - 1) Hbuilt Hlo ltac:(lia) Hl) as Hsl.
    pose proof (IHr (k + 1) hi Hbuilt ltac:(lia) Hhi Hr) as Hsr.
    destruct (Hbuilt lo hi ltac:(lia) Hhi ltac:(left; lia))
      as [_ [_ Hcell]].
    rewrite <- Hroot in Hcell.
    unfold ChildScore at 1.
    rewrite (proj2 (Z.leb_le lo hi)) by lia.
    rewrite Hcell.
    destruct l as [|ll lk lr], r as [|rl rk rr]; cbn [TreeUsesRoots] in Hl, Hr.
    + rewrite (proj2 (Z.eqb_eq lo hi)) by lia. reflexivity.
    + rewrite (proj2 (Z.eqb_neq lo hi)) by lia.
      change (TreeScore ws EmptyTree * TreeScore ws (NodeTree rl rk rr) + Znth k ws 0 =
        ChildScore ss lo (k - 1) * ChildScore ss (k + 1) hi + Znth k ws 0).
      now rewrite Hsl, Hsr.
    + rewrite (proj2 (Z.eqb_neq lo hi)) by lia.
      change (TreeScore ws (NodeTree ll lk lr) * TreeScore ws EmptyTree + Znth k ws 0 =
        ChildScore ss lo (k - 1) * ChildScore ss (k + 1) hi + Znth k ws 0).
      now rewrite Hsl, Hsr.
    + rewrite (proj2 (Z.eqb_neq lo hi)) by lia.
      change (TreeScore ws (NodeTree ll lk lr) * TreeScore ws (NodeTree rl rk rr) + Znth k ws 0 =
        ChildScore ss lo (k - 1) * ChildScore ss (k + 1) hi + Znth k ws 0).
      now rewrite Hsl, Hsr.
Qed.
Lemma preorder_length__best_result :
  forall rs t lo hi, TreeUsesRoots rs lo hi t ->
    Zlength (Preorder t) = hi - lo + 1.
Proof.
  intros rs t.
  induction t as [|l IHl k r IHr]; intros lo hi Huses.
  - cbn [TreeUsesRoots Preorder] in *. rewrite Zlength_nil. lia.
  - cbn [TreeUsesRoots] in Huses.
    destruct Huses as [_ [_ [Hl Hr]]].
    cbn [Preorder].
    rewrite Zlength_cons, Zlength_app, (IHl _ _ Hl), (IHr _ _ Hr).
    lia.
Qed.
Lemma written_output_slice__best_result :
  forall rs t old out n,
    1 <= n < 30 ->
    Zlength out = 30 ->
    TreeUsesRoots rs 1 n t ->
    out = sublist 0 1 old ++ Preorder t ++ sublist (1 + n - 1 + 1) (Zlength old) old ->
    sublist 1 (n + 1) out = Preorder t.
Proof.
  intros rs t old out n Hn Hlen Huses ->.
  pose proof (preorder_length__best_result rs t 1 n Huses) as Hpre.
  replace (n - 1 + 1) with n in Hpre by lia.
  assert (Hprefix : Zlength (sublist 0 1 old) = 1).
  { destruct old as [|h old].
    - assert (Hnil : forall a b, sublist a b (@nil Z) = []).
      { intros a b. unfold sublist. rewrite firstn_nil, skipn_nil. reflexivity. }
      rewrite !Hnil in Hlen. cbn [app] in Hlen.
      rewrite app_nil_r in Hlen. lia.
    - apply Zlength_sublist0; rewrite Zlength_cons; pose proof (Zlength_nonneg old); lia. }
  rewrite (sublist_split_app_r 1 (n + 1) 1) by lia.
  replace (1 - 1) with 0 by lia.
  replace (n + 1 - 1) with n by lia.
  rewrite <- Hpre at 1.
  apply sublist_app_exact1.
Qed.
Lemma child_score_attained__root_prefix : forall ws ss rs n width next a b,
  BuiltIntervals ws ss rs n width next ->
  1 <= a -> b <= n -> b-a+1 < width ->
  exists t, IntervalTree a b t /\ TreeScore ws t = ChildScore ss a b.
Proof.
  intros ws ss rs n width next a b Hbuilt Ha Hb Hshort.
  unfold ChildScore.
  destruct (a <=? b) eqn:E.
  - apply Z.leb_le in E.
    destruct (Hbuilt a b ltac:(lia) Hb (or_introl Hshort)) as [Hmax _].
    destruct Hmax as [t [[Ht _] Heq]].
    now exists t.
  - apply Z.leb_gt in E.
    exists EmptyTree. simpl. split; [lia|reflexivity].
Qed.
Lemma candidate_bounds__root_prefix : forall ws ss rs n width lo hi k,
  BuiltIntervals ws ss rs n width lo ->
  1 <= lo -> lo < hi -> hi <= n -> hi-lo+1 = width ->
  lo <= k <= hi ->
  (forall i, 1 <= i <= n -> 1 <= Znth i ws 0 <= 99) ->
  (forall t, IntervalTree 1 n t -> TreeScore ws t <= 4000000000) ->
  1 <= ChildScore ss lo (k-1) /\ 1 <= ChildScore ss (k+1) hi /\
  1 <= ChildScore ss lo (k-1) * ChildScore ss (k+1) hi + Znth k ws 0 <= 4000000000.
Proof.
  intros ws ss rs n width lo hi k Hbuilt Hlo Hlt Hhi Hw Hk Hweights Hbound.
  assert (Hpositive : forall i, 1 <= i <= n -> 1 <= Znth i ws 0)
    by (intros i Hi; specialize (Hweights i Hi); lia).
  destruct (child_score_attained__root_prefix ws ss rs n width lo lo (k-1)
    Hbuilt Hlo ltac:(lia) ltac:(lia)) as (l & Hl & El).
  destruct (child_score_attained__root_prefix ws ss rs n width lo (k+1) hi
    Hbuilt ltac:(lia) Hhi ltac:(lia)) as (r & Hr & Er).
  pose proof (IntervalTree_score_positive l ws n lo (k-1) Hpositive Hlo ltac:(lia) Hl).
  pose proof (IntervalTree_score_positive r ws n (k+1) hi Hpositive ltac:(lia) Hhi Hr).
  assert (Ht : IntervalTree lo hi (NodeTree l k r)) by (simpl; auto).
  pose proof (IntervalTree_score_bound (NodeTree l k r) ws n lo hi 4000000000
    Hpositive Hbound ltac:(lia) Hhi Ht) as Hupper.
  assert (Esc : TreeScore ws (NodeTree l k r) = TreeScore ws l * TreeScore ws r + Znth k ws 0).
  { destruct l, r; try reflexivity. simpl in Hl, Hr. lia. }
  rewrite Esc, El, Er in Hupper.
  pose proof (Hpositive k ltac:(lia)).
  rewrite El in H. rewrite Er in H0.
  repeat split; nia.
Qed.
Lemma root_prefix_improve__root_prefix : forall ws ss lo hi k best root,
  let f := fun p => ChildScore ss lo (p-1) * ChildScore ss (p+1) hi + Znth p ws 0 in
  lo <= k ->
  RootPrefix ws ss lo hi k best root ->
  best < f k ->
  RootPrefix ws ss lo hi (k+1) (f k) k.
Proof.
  intros ws ss lo hi k best root f Hlo Hprefix Hlt.
  change ((k = lo /\ best = 0 /\ root = lo) \/
    (lo <= root < k /\ f root = best /\
      max_value_of_subset Z.le (fun p => lo <= p < k) f best)) in Hprefix.
  change ((k+1 = lo /\ f k = 0 /\ k = lo) \/
    (lo <= k < k+1 /\ f k = f k /\
      max_value_of_subset Z.le (fun p => lo <= p < k+1) f (f k))).
  right. split; [lia|]. split; [reflexivity|].
  exists k. split; [|reflexivity].
  split; [change (lo <= k < k+1); lia|].
  intros p Hp. change (lo <= p < k+1) in Hp.
  change (f p <= f k).
  destruct (Z.eq_dec p k) as [->|Hneq]; [lia|].
  destruct Hprefix as [(Heq & _)|(_ & _ & m & [_ Hmax] & Em)].
  - lia.
  - assert (Hpm : f p <= f m) by (apply Hmax; change (lo <= p < k); lia). lia.
Qed.
Lemma root_prefix_keep__root_prefix : forall ws ss lo hi k best root,
  let f := fun p => ChildScore ss lo (p-1) * ChildScore ss (p+1) hi + Znth p ws 0 in
  RootPrefix ws ss lo hi k best root ->
  1 <= f k <= best ->
  RootPrefix ws ss lo hi (k+1) best root.
Proof.
  intros ws ss lo hi k best root f Hprefix Hkeep.
  change ((k = lo /\ best = 0 /\ root = lo) \/
    (lo <= root < k /\ f root = best /\
      max_value_of_subset Z.le (fun p => lo <= p < k) f best)) in Hprefix.
  change ((k+1 = lo /\ best = 0 /\ root = lo) \/
    (lo <= root < k+1 /\ f root = best /\
      max_value_of_subset Z.le (fun p => lo <= p < k+1) f best)).
  destruct Hprefix as [(_ & Hzero & _)|(Hr & Er & m & [Hm Hmax] & Em)]; [lia|].
  right. split; [lia|]. split; [exact Er|].
  exists m. split; [|exact Em].
  change (lo <= m < k) in Hm.
  split; [change (lo <= m < k+1); lia|].
  intros p Hp. change (lo <= p < k+1) in Hp.
  change (f p <= f m).
  destruct (Z.eq_dec p k) as [->|Hneq]; [lia|].
  apply Hmax; change (lo <= p < k); lia.
Qed.
Lemma preorder_width__preorder_compose : forall t lo hi,
  IntervalTree lo hi t -> lo <= hi + 1 ->
  Z.of_nat (length (Preorder t)) = hi - lo + 1.
Proof.
  induction t as [| l IHl k r IHr]; intros lo hi Ht Hwidth.
  - cbn in *. lia.
  - cbn in Ht. destruct Ht as [[Hlo Hhi] [Hl Hr]].
    pose proof (IHl lo (k - 1) Hl ltac:(lia)).
    pose proof (IHr (k + 1) hi Hr ltac:(lia)).
    cbn [Preorder length]. rewrite length_app, Nat2Z.inj_succ, Nat2Z.inj_add.
    lia.
Qed.
Lemma replace_past_end__preorder_compose : forall (l : list Z) n v,
  (length l <= n)%nat -> replace_nth n l v = l.
Proof.
  induction l as [|a l IH]; intros [|n] v H; simpl in *; try lia; auto.
  f_equal. apply IH. lia.
Qed.
Lemma prefix_at_boundary__preorder_compose : forall (l r : list Z) n,
  length l = n -> firstn n (l ++ r) = l.
Proof.
  intros l r n <-. rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r.
  reflexivity.
Qed.
Lemma preorder_list_splice__preorder_compose :
  forall (old l r : list Z) (p : nat) v,
  let m := (S p + length l)%nat in
  let e := (m + length r)%nat in
  let mid := replace_nth p old v in
  let after_left := firstn (S p) mid ++ l ++ skipn m mid in
  let final := firstn m after_left ++ r ++ skipn e after_left in
  (e <= length final)%nat ->
  final = firstn p old ++ v :: (l ++ r) ++ skipn e old.
Proof.
  intros old l r p v. cbn zeta. intro Hlength.
  destruct (Nat.lt_ge_cases p (length old)) as [Hin | Hshort].
  2: {
    exfalso. rewrite replace_past_end__preorder_compose in Hlength by lia.
    rewrite (@firstn_all2 Z (S p) old) in Hlength by lia.
    rewrite (@skipn_all2 Z (S p + length l) old) in Hlength by lia.
    rewrite app_nil_r in Hlength.
    rewrite (@firstn_all2 Z (S p + length l) (old ++ l)) in Hlength by (rewrite length_app; lia).
    rewrite (@skipn_all2 Z (S p + length l + length r) (old ++ l)) in Hlength by (rewrite length_app; lia).
    rewrite !length_app in Hlength. simpl in Hlength. lia.
  }
  rewrite replace_nth_decomp by lia.
  set (prefix := firstn p old ++ [v]).
  assert (Hprefix : length prefix = S p).
  { unfold prefix. rewrite length_app, length_firstn. simpl. lia. }
  replace (firstn p old ++ v :: skipn (S p) old)
    with (prefix ++ skipn (S p) old) by (unfold prefix; rewrite <- app_assoc; reflexivity).
  rewrite (@prefix_at_boundary__preorder_compose prefix (skipn (S p) old) (S p) Hprefix).
  rewrite (skipn_app (S p + length l) prefix).
  rewrite (@skipn_all2 Z (S p + length l) prefix) by lia.
  replace (S p + length l - length prefix)%nat with (length l) by lia.
  cbn [app].
  rewrite skipn_skipn.
  rewrite (app_assoc prefix l (skipn (length l + S p) old)).
  assert (Hleft : length (prefix ++ l) = (S p + length l)%nat).
  { rewrite length_app. lia. }
  rewrite (@prefix_at_boundary__preorder_compose (prefix ++ l) _ (S p + length l) Hleft).
  rewrite (skipn_app (S p + length l + length r) (prefix ++ l)).
  rewrite (@skipn_all2 Z (S p + length l + length r) (prefix ++ l)) by lia.
  replace (S p + length l + length r - length (prefix ++ l))%nat with (length r) by lia.
  cbn [app].
  rewrite skipn_skipn.
  replace (length r + (length l + S p))%nat
    with (S p + length l + length r)%nat by lia.
  unfold prefix. repeat rewrite <- app_assoc. reflexivity.
Qed.
Lemma preorder_splice__preorder_compose : forall rs old after_root after_left final lo hi pos pivot next,
  lo <= pivot <= hi -> 0 <= pos -> pivot = MatrixGet rs lo hi ->
  next = pos + 1 + (pivot - 1) - lo + 1 ->
  pos + hi - lo + 1 <= Zlength final ->
  after_root = replace_Znth pos pivot old ->
  WrittenPreorder rs after_root after_left lo (pivot - 1) (pos + 1) ->
  WrittenPreorder rs after_left final (pivot + 1) hi next ->
  WrittenPreorder rs old final lo hi pos.
Proof.
  intros rs old after_root after_left final lo hi pos pivot next
     Hpivot Hpos Hvalue Hnext Hlength Hroot
    [l [Hl [Hlr Hleft]]] [r [Hr [Hrr Hright]]].
  exists (NodeTree l pivot r). cbn [IntervalTree TreeUsesRoots Preorder].
  repeat split; try lia; try assumption.
  pose proof (preorder_width__preorder_compose l lo (pivot - 1) Hl ltac:(lia)) as Hlw.
  pose proof (preorder_width__preorder_compose r (pivot + 1) hi Hr ltac:(lia)) as Hrw.
  subst after_root after_left.
  unfold sublist, replace_Znth in *.
  cbn [Z.to_nat skipn] in *.
  repeat rewrite Zlength_correct, Nat2Z.id in *.
  repeat rewrite firstn_all in *.
  replace (Z.to_nat (pos + 1)) with (S (Z.to_nat pos)) in Hright by lia.
  replace (Z.to_nat (pos + 1 + (pivot - 1) - lo + 1))
    with (S (Z.to_nat pos) + length (Preorder l))%nat in Hright by lia.
  replace (Z.to_nat next) with (S (Z.to_nat pos) + length (Preorder l))%nat in Hright by lia.
  replace (Z.to_nat (next + hi - (pivot + 1) + 1))
    with (S (Z.to_nat pos) + length (Preorder l) + length (Preorder r))%nat in Hright by lia.
  replace (Z.to_nat (pos + hi - lo + 1))
    with (S (Z.to_nat pos) + length (Preorder l) + length (Preorder r))%nat by lia.
  rewrite Hright at 1.
  apply preorder_list_splice__preorder_compose.
  rewrite <- Hright. lia.
Qed.
