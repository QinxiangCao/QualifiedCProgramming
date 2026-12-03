Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Relations.Relation_Operators.
Require Import SimpleC.EE.LLM_bench.Codeforces.SpecHelpers.
Local Open Scope Z_scope.

Notation ztriple_1 := (fun p : Z * Z * Z => fst (fst p)).
Notation ztriple_2 := (fun p : Z * Z * Z => snd (fst p)).
Notation ztriple_3 := (fun p : Z * Z * Z => snd p).

Definition SelectedRoadStep (roads : list (Z * Z * Z)) (chosen : Z -> Prop)
    (x y : Z) : Prop :=
  exists i, chosen i /\ 0 <= i < Zlength roads /\
    let '(u,v,_) := Znth i roads (0,0,0) in
    (u = x /\ v = y) \/ (u = y /\ v = x).

Definition RoadTree (n : Z) (roads : list (Z * Z * Z))
    (chosen : Z -> Prop) : Prop :=
  (forall i, chosen i -> 0 <= i < Zlength roads) /\
  #(fun i : Z => 0 <= i < Zlength roads /\ chosen i) = n - 1 /\
  forall v, 1 <= v <= n ->
    clos_refl_trans (SelectedRoadStep roads chosen) 1 v.

Definition ReformCost (k : Z) (roads : list (Z * Z * Z))
    (chosen : Z -> Prop) (new_weight : Z -> Z) (cost : Z) : Prop :=
  (exists i, chosen i /\ new_weight i = k) /\
  (forall i, chosen i -> new_weight i <= k) /\
  cost = sum (fun i : Z => 0 <= i < Zlength roads /\ chosen i)
    (fun i => Z.abs (new_weight i -
      let '(_,_,weight) := Znth i roads (0,0,0) in weight)).

Definition Pre (n k : Z) (roads : list (Z * Z * Z)) : Prop :=
  2 <= n <= 200000 /\ 1 <= k <= 1000000000 /\ n - 1 <= Zlength roads /\
  Forall (fun e => let '(u,v,w) := e in
    1 <= u <= n /\ 1 <= v <= n /\ u <> v /\ 1 <= w <= 1000000000) roads /\
  exists chosen, RoadTree n roads chosen.

Definition Spec (n k : Z) (roads : list (Z * Z * Z)) (out : Z) : Prop :=
  min_value_of_subset Z.le
    (fun candidate : ((Z -> Prop) * (Z -> Z)) * Z =>
      RoadTree n roads (fst (fst candidate)) /\
      ReformCost k roads (fst (fst candidate))
        (snd (fst candidate)) (snd candidate))
    snd out.

Require Import Coq.Sorting.Permutation.
Require AUXLib.ListLib.
Import ListNotations.

(** The declarations below expose the mathematical behavior of the local C
    helpers.  They deliberately describe an encoded edge sequence, a sorted
    permutation, and a disjoint-set partition rather than replaying either
    helper's control flow. *)

Definition RoadU (e : Z * Z * Z) : Z :=
  let '(u, _, _) := e in u.

Definition RoadV (e : Z * Z * Z) : Z :=
  let '(_, v, _) := e in v.

Definition RoadW (e : Z * Z * Z) : Z :=
  let '(_, _, w) := e in w.

Definition RoadEncoding (roads : list (Z * Z * Z)) (raw : list Z) : Prop :=
  Zlength raw = 4 * Zlength roads /\
  forall i, 0 <= i < Zlength roads ->
    Znth (4 * i) raw 0 = RoadU (Znth i roads (0, 0, 0)) - 1 /\
    Znth (4 * i + 1) raw 0 = RoadV (Znth i roads (0, 0, 0)) - 1.

Definition EdgeBlock (road : Z * Z * Z) (raw : list Z) : Prop :=
  RoadEncoding [road] raw.

Definition RoadWeightSorted (roads : list (Z * Z * Z)) : Prop :=
  ListLib.increasing (map RoadW roads).

Definition RoadSortResult
    (original sorted : list (Z * Z * Z))
    (raw order : list Z) : Prop :=
  Zlength sorted = Zlength original /\
  Zlength order = Zlength original /\
  Permutation order (map Z.of_nat (seq 0 (Z.to_nat (Zlength original)))) /\
  (forall i, 0 <= i < Zlength sorted ->
    Znth i sorted (0, 0, 0) =
      Znth (Znth i order 0) original (0, 0, 0)) /\
  RoadWeightSorted sorted /\
  RoadEncoding sorted raw.

Definition RoadCompareResult
    (left right : Z * Z * Z) (out : Z) : Prop :=
  (RoadW left < RoadW right /\ out = -1) \/
  (RoadW left = RoadW right /\ out = 0) \/
  (RoadW right < RoadW left /\ out = 1).

Definition ChosenRoad (chosen : list Z) (i : Z) : Prop := In i chosen.

Definition RoadConnected
    (roads : list (Z * Z * Z)) (chosen : list Z) (x y : Z) : Prop :=
  clos_refl_trans (SelectedRoadStep roads (ChosenRoad chosen)) x y.

Definition ParentStep (parents : list Z) (x y : Z) : Prop :=
  0 <= x < Zlength parents /\ x <> y /\ y = Znth x parents 0.

Definition ParentRoot (parents : list Z) (x root : Z) : Prop :=
  0 <= x < Zlength parents /\
  0 <= root < Zlength parents /\
  clos_refl_trans (ParentStep parents) x root /\
  Znth root parents 0 = root.

Definition DSUState
    (n : Z) (roads : list (Z * Z * Z))
    (chosen parents : list Z) : Prop :=
  Zlength parents = n /\
  NoDup chosen /\
  (forall i, In i chosen -> 0 <= i < Zlength roads) /\
  (forall x, 0 <= x < n -> exists root, ParentRoot parents x root) /\
  forall x y, 0 <= x < n -> 0 <= y < n ->
    (RoadConnected roads chosen (x + 1) (y + 1) <->
      exists root, ParentRoot parents x root /\ ParentRoot parents y root).

Definition DSUFindResult
    (n : Z) (roads : list (Z * Z * Z)) (chosen : list Z)
    (before after : list Z) (x root : Z) : Prop :=
  DSUState n roads chosen before /\
  DSUState n roads chosen after /\
  ParentRoot after x root /\
  Znth root after 0 = root.

(** Body-only semantic states, designed from the static annotation points. *)

Definition FindProgress
    (n : Z) (roads : list (Z * Z * Z)) (chosen : list Z)
    (query current : Z) (parents : list Z) : Prop :=
  DSUState n roads chosen parents /\
  RoadConnected roads chosen (query + 1) (current + 1).

Definition ClosestRoadPrefix
    (k : Z) (roads : list (Z * Z * Z))
    (processed closest : Z) : Prop :=
  (processed = 0 /\ closest = 4611686018427387904) \/
  (0 < processed /\
   min_value_of_subset Z.le
     (fun i : Z => 0 <= i < processed)
     (fun i => Z.abs (RoadW (Znth i roads (0, 0, 0)) - k))
     closest).

Definition ExtendableRoadForest
    (n : Z) (roads : list (Z * Z * Z)) (selected : list Z) : Prop :=
  NoDup selected /\
  (forall i, In i selected -> 0 <= i < Zlength roads) /\
  exists tree,
    RoadTree n roads tree /\
    forall i, In i selected -> tree i.

Definition SelectedExcess
    (k : Z) (roads : list (Z * Z * Z))
    (selected : list Z) (excess : Z) : Prop :=
  excess = sum
    (fun i : Z => 0 <= i < Zlength roads /\ In i selected)
    (fun i => Z.max 0 (RoadW (Znth i roads (0, 0, 0)) - k)).

Definition MinimumExcessForest
    (n k : Z) (roads : list (Z * Z * Z))
    (selected : list Z) (used excess : Z) : Prop :=
  ExtendableRoadForest n roads selected /\
  Zlength selected = used /\
  SelectedExcess k roads selected excess /\
  forall other other_excess,
    ExtendableRoadForest n roads other ->
    Zlength other = used ->
    SelectedExcess k roads other other_excess ->
    excess <= other_excess.

Definition EdgeEndpointsConnected
    (roads : list (Z * Z * Z)) (selected : list Z) (edge_index : Z) : Prop :=
  let edge := Znth edge_index roads (0, 0, 0) in
  RoadConnected roads selected (RoadU edge) (RoadV edge).

Definition KruskalPrefixState
    (n k : Z) (roads sorted : list (Z * Z * Z)) (order : list Z)
    (processed : Z) (selected : list Z) (used excess : Z) : Prop :=
  (exists raw, RoadSortResult roads sorted raw order) /\
  (forall edge_index, In edge_index selected ->
    exists j, 0 <= j < processed /\ Znth j order 0 = edge_index) /\
  (forall j, 0 <= j < processed ->
    In (Znth j order 0) selected \/
    EdgeEndpointsConnected roads selected (Znth j order 0)) /\
  MinimumExcessForest n k roads selected used excess.

(** Transparent projections give proving workers the exact mathematical bridge
    facts without changing the frozen predicate meanings. *)
Lemma kruskal_prefix_extendable :
  forall n k roads sorted order processed selected used excess,
    KruskalPrefixState n k roads sorted order processed selected used excess ->
    ExtendableRoadForest n roads selected.
Proof.
  intros n k roads sorted order processed selected used excess H.
  unfold KruskalPrefixState, MinimumExcessForest in H.
  tauto.
Qed.

Lemma kruskal_prefix_cardinality :
  forall n k roads sorted order processed selected used excess,
    KruskalPrefixState n k roads sorted order processed selected used excess ->
    Zlength selected = used.
Proof.
  intros n k roads sorted order processed selected used excess H.
  unfold KruskalPrefixState, MinimumExcessForest in H.
  tauto.
Qed.

Lemma kruskal_prefix_accumulator :
  forall n k roads sorted order processed selected used excess,
    KruskalPrefixState n k roads sorted order processed selected used excess ->
    SelectedExcess k roads selected excess.
Proof.
  intros n k roads sorted order processed selected used excess H.
  unfold KruskalPrefixState, MinimumExcessForest in H.
  tauto.
Qed.

(** A native representation for arrays of the anonymous C [Edge] structure.
    It deliberately uses the same opaque structure-size and field-address
    operations as symbolic execution.  Consequently no numeric layout axiom
    (such as [sizeof Edge = 16]) is needed. *)
Require Import Coq.Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic ArrayLib.

Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope string_scope.

Definition store_road_edge
    (base : addr) (i : Z) (road : Z * Z * Z) : Assertion :=
  let p := base + i * sizeof_front_end_type (FET_alias "anonymous struct 1") in
  (&((p) # "anonymous struct 1" ->ₛ "u") # Int |-> (RoadU road - 1)) **
  (&((p) # "anonymous struct 1" ->ₛ "v") # Int |-> (RoadV road - 1)) **
  (&((p) # "anonymous struct 1" ->ₛ "w") # Int64 |-> RoadW road).

Definition undef_road_edge (base : addr) (i : Z) : Assertion :=
  let p := base + i * sizeof_front_end_type (FET_alias "anonymous struct 1") in
  (&((p) # "anonymous struct 1" ->ₛ "u") # Int |->_) **
  (&((p) # "anonymous struct 1" ->ₛ "v") # Int |->_) **
  (&((p) # "anonymous struct 1" ->ₛ "w") # Int64 |->_).

Module EdgeArray.

Definition full
    (base : addr) (n : Z) (roads : list (Z * Z * Z)) : Assertion :=
  store_array store_road_edge base n roads.

Definition missing_i
    (base : addr) (i lo hi : Z) (roads : list (Z * Z * Z)) : Assertion :=
  store_array_missing_i_rec store_road_edge base i lo hi roads.

Definition undef_full (base : addr) (n : Z) : Assertion :=
  store_undef_array undef_road_edge base n.

Definition undef_missing_i
    (base : addr) (i lo hi : Z) : Assertion :=
  store_undef_array_missing_i_rec undef_road_edge base i lo hi
    (Z.to_nat (hi - lo)).

End EdgeArray.

(** The allocation/sort boundary uses the same opaque front-end size that
    indexes [store_road_edge].  This avoids both an unsupported C typedef in
    annotation syntax and any numeric record-layout assumption. *)
Definition EdgeAllocationSize (size cap : Z) : Prop :=
  size = cap * sizeof_front_end_type (FET_alias "anonymous struct 1").

(** Exact no-wrap condition for the 32-bit [size_t] model used by the
    generated allocation call.  The record size remains QCP's opaque
    front-end size; no concrete ABI layout is assumed. *)
Definition EdgeAllocationFits (cap : Z) : Prop :=
  0 <= cap * sizeof_front_end_type (FET_alias "anonymous struct 1") < 2 ^ 32.

(** The C expression casts [cap] to the 32-bit unsigned [size_t] model and
    then performs unsigned multiplication.  Under the frozen no-wrap
    premise, both truncations are identities. *)
Lemma edge_allocation_fits_size :
  forall cap,
    0 <= cap < 2 ^ 32 ->
    EdgeAllocationFits cap ->
    EdgeAllocationSize
      (unsigned_last_nbits
        (unsigned_last_nbits cap 32 *
          sizeof_front_end_type (FET_alias "anonymous struct 1")) 32)
      cap.
Proof.
  intros cap Hcap Hfits.
  unfold EdgeAllocationFits in Hfits.
  unfold EdgeAllocationSize.
  rewrite (unsigned_last_nbits_eq cap 32 Hcap).
  rewrite (unsigned_last_nbits_eq
    (cap * sizeof_front_end_type (FET_alias "anonymous struct 1"))
    32 Hfits).
  reflexivity.
Qed.

(** Path halving only rewrites non-root parent cells.  This transition is
    deliberately stronger than abstract partition preservation: every
    concrete root of the input representation remains the same concrete
    root afterward. *)
Definition DSURootsPreserved (before after : list Z) : Prop :=
  forall root,
    0 <= root < Zlength before ->
    Znth root before 0 = root ->
    Znth root after 0 = root.


Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz Coq.Logic.PropExtensionality.
Lemma root_self__kruskal_transition : forall p x r,
  ParentRoot p x r -> ParentRoot p r r.
Proof.
  intros p x r [_ [Hr [_ Hfixed]]].
  unfold ParentRoot. split; [exact Hr|]. split; [exact Hr|]. split; [reflexivity|exact Hfixed].
Qed.
Lemma connected_sym__kruskal_transition : forall roads selected x y,
  RoadConnected roads selected x y -> RoadConnected roads selected y x.
Proof.
  intros roads selected x y [n H]. unfold RoadConnected.
  revert x y H. induction n; intros x y H.
  - change (x=y) in H. subst. reflexivity.
  - destruct H as [z [Hx Hz]].
    transitivity_n1 z.
    + apply IHn. exact Hz.
    + destruct Hx as [i [Hi [Hb He]]].
      exists i. split; [exact Hi|]. split; [exact Hb|].
      destruct (Znth i roads (0,0,0)) as [[u v] w]. tauto.
Qed.
Lemma find_connected__kruskal_transition : forall n roads selected before after x r,
  DSUFindResult n roads selected before after x r ->
  RoadConnected roads selected (x+1) (r+1).
Proof.
  intros n roads selected before after x r [_ [Hs [Hr Hfixed]]].
  pose proof (root_self__kruskal_transition after x r Hr) as Hrr.
  destruct Hs as [Hlen [_ [_ [_ Hpart]]]].
  destruct Hr as [Hx [Hrb [Hpath Hfix]]].
  apply (proj2 (Hpart x r ltac:(lia) ltac:(lia))).
  exists r. split; auto. unfold ParentRoot. tauto.
Qed.
Lemma kruskal_skip__kruskal_transition : forall n k roads sorted order i selected used excess,
  KruskalPrefixState n k roads sorted order i selected used excess ->
  EdgeEndpointsConnected roads selected (Znth i order 0) ->
  KruskalPrefixState n k roads sorted order (i+1) selected used excess.
Proof.
  intros n k roads sorted order i selected used excess [Hsort [Hmem [Hcov Hmin]]] Hconn.
  split; [exact Hsort|]. split.
  - intros edge He. destruct (Hmem edge He) as [j [Hj Hidx]].
    exists j. split; [lia|assumption].
  - split; [|exact Hmin]. intros j Hj.
    destruct (Z.eq_dec j i); [subst; right; exact Hconn|].
    apply Hcov. lia.
Qed.
Lemma edge_close__kruskal_transition : forall base i m roads (d : Z*Z*Z),
  0 <= i < m ->
  store_road_edge base i (Znth i roads d) ** EdgeArray.missing_i base i 0 m roads
  |-- EdgeArray.full base m roads.
Proof.
  intros base i m roads d Hi.
  unfold EdgeArray.missing_i, EdgeArray.full.
  sep_apply (store_array_missing_i_merge_to_array _ store_road_edge base i m (Znth i roads d) roads Hi).
  rewrite replace_Znth_Znth. cancel.
Qed.
Lemma fixed_reach__kruskal_transition : forall parents x y,
  Znth x parents 0 = x -> clos_refl_trans (ParentStep parents) x y -> y=x.
Proof.
  intros parents x y Hfix [n Hpath]. revert x y Hfix Hpath.
  induction n; intros x y Hfix Hpath.
  - change (x=y) in Hpath. symmetry; assumption.
  - destruct Hpath as [z [[Hx [Hneq Hz]] Htail]]. congruence.
Qed.
Lemma root_unique__kruskal_transition : forall parents x a b,
  ParentRoot parents x a -> ParentRoot parents x b -> a=b.
Proof.
  intros parents x a b [Hx [Ha [[n Hpath] Hfa]]] [Hx' [Hb [Hpathb Hfb]]].
  clear Hx Hx' Ha Hb. revert x Hpath Hpathb.
  induction n; intros x Hpath Hpathb.
  - change (x=a) in Hpath. subst x.
    symmetry. eapply fixed_reach__kruskal_transition; eauto.
  - destruct Hpath as [z [[Hxr [Hxz Hz]] Htail]].
    destruct Hpathb as [m Hpathb]. destruct m.
    + change (x=b) in Hpathb. subst x. congruence.
    + destruct Hpathb as [z' [[Hxr' [Hxz' Hz']] Htail']].
      assert (Heq : z'=z) by congruence. rewrite Heq in Htail'.
      apply (IHn z); [exact Htail|]. exists m. exact Htail'.
Qed.
Lemma root_transport__kruskal_transition : forall n roads selected before after x r,
  DSUState n roads selected before -> DSUState n roads selected after ->
  DSURootsPreserved before after -> ParentRoot before x r -> ParentRoot after x r.
Proof.
  intros n roads selected before after x r Hb Ha Hkeep Hr.
  pose proof (root_self__kruskal_transition _ _ _ Hr) as Hrr.
  destruct Hb as [Hblen [_ [_ [_ Hbpart]]]].
  destruct Ha as [Halen [_ [_ [_ Hapart]]]].
  destruct Hr as [Hx [Hrb [Hpath Hfixed]]].
  assert (Hconn : RoadConnected roads selected (x+1) (r+1)).
  { apply (proj2 (Hbpart x r ltac:(lia) ltac:(lia))).
    exists r. split; [unfold ParentRoot; tauto|exact Hrr]. }
  destruct (proj1 (Hapart x r ltac:(lia) ltac:(lia)) Hconn) as [t [Hxt Hrt]].
  assert (Hself : ParentRoot after r r).
  { unfold ParentRoot. split; [lia|]. split; [lia|]. split; [reflexivity|].
    apply Hkeep; assumption. }
  pose proof (root_unique__kruskal_transition after r t r Hrt Hself) as Heq.
  subst t. exact Hxt.
Qed.
Lemma roots_disconnected__kruskal_transition : forall n roads selected parents x y a b,
  DSUState n roads selected parents ->
  ParentRoot parents x a -> ParentRoot parents y b -> a<>b ->
  ~RoadConnected roads selected (x+1) (y+1).
Proof.
  intros n roads selected parents x y a b Hdsu Hxa Hyb Hneq Hconn.
  destruct Hdsu as [Hlen [_ [_ [_ Hpart]]]].
  pose proof (proj1 Hxa) as Hx. pose proof (proj1 Hyb) as Hy.
  destruct (proj1 (Hpart x y ltac:(lia) ltac:(lia)) Hconn) as [t [Hxt Hyt]].
  pose proof (root_unique__kruskal_transition parents x a t Hxa Hxt).
  pose proof (root_unique__kruskal_transition parents y b t Hyb Hyt).
  congruence.
Qed.
Lemma connected_mono__kruskal_transition : forall roads old new x y,
  (forall q, In q old -> In q new) ->
  RoadConnected roads old x y -> RoadConnected roads new x y.
Proof.
  intros roads old new x y Hsub [n Hpath]. exists n.
  revert x y Hpath. induction n; intros x y Hpath.
  - exact Hpath.
  - destruct Hpath as [z [[q [Hq [Hqb Hstep]]] Htail]].
    exists z. split.
    + exists q. split; [apply Hsub; exact Hq|]. split; assumption.
    + apply IHn. exact Htail.
Qed.
Lemma selected_connected__kruskal_transition : forall roads selected q,
  In q selected -> 0<=q<Zlength roads -> EdgeEndpointsConnected roads selected q.
Proof.
  intros roads selected q Hq Hb. unfold EdgeEndpointsConnected, RoadConnected.
  exists 1%nat. cbn [nsteps].
  exists (RoadV (Znth q roads (0,0,0))). split; [|reflexivity].
  exists q. split; [exact Hq|]. split; [exact Hb|].
  destruct (Znth q roads (0,0,0)) as [[u v] w].
  unfold RoadU,RoadV. auto.
Qed.
Lemma disconnected_fresh__kruskal_transition : forall roads selected q,
  0<=q<Zlength roads -> ~EdgeEndpointsConnected roads selected q -> ~In q selected.
Proof.
  intros roads selected q Hb Hdis Hin.
  apply Hdis. apply selected_connected__kruskal_transition; assumption.
Qed.
Lemma path_link__kruskal_transition : forall parents a b x r,
  0<=a<Zlength parents -> Znth a parents 0=a ->
  clos_refl_trans (ParentStep parents) x r ->
  clos_refl_trans (ParentStep (replace_Znth a b parents)) x r.
Proof.
  intros parents a b x r Ha Hfixed [n Hpath]. exists n.
  revert x Hpath. induction n; intros x Hpath.
  - exact Hpath.
  - destruct Hpath as [z [Hstep Htail]].
    destruct Hstep as [Hx [Hxz Hz]].
    assert (Hxa : x<>a).
    { intro Heq. subst x. congruence. }
    exists z. split; [|apply IHn; exact Htail].
    unfold ParentStep. rewrite ListLib.Zlength_replace_Znth.
    split; [exact Hx|]. split; [exact Hxz|].
    rewrite Znth_replace_Znth_Diff by lia. exact Hz.
Qed.
Lemma root_link__kruskal_transition : forall parents a b x r,
  0<=a<Zlength parents -> 0<=b<Zlength parents ->
  Znth a parents 0=a -> Znth b parents 0=b -> a<>b ->
  ParentRoot parents x r ->
  ParentRoot (replace_Znth a b parents) x (if Z.eq_dec r a then b else r).
Proof.
  intros parents a b x r Ha Hb Hfa Hfb Hab [Hx [Hr [Hpath Hfr]]].
  pose proof (path_link__kruskal_transition parents a b x r Ha Hfa Hpath) as Hlift.
  unfold ParentRoot. rewrite ListLib.Zlength_replace_Znth.
  split; [exact Hx|]. destruct (Z.eq_dec r a) as [Heq|Hneq].
  - subst r. split; [exact Hb|]. split.
    + transitivity_n1 a; [exact Hlift|]. unfold ParentStep.
      rewrite ListLib.Zlength_replace_Znth.
      split; [exact Ha|]. split; [exact Hab|].
      rewrite Znth_replace_Znth_Same by exact Ha. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia. exact Hfb.
  - split; [exact Hr|]. split; [exact Hlift|].
    rewrite Znth_replace_Znth_Diff by lia. exact Hfr.
Qed.
Lemma connected_refl__kruskal_transition : forall roads selected x,
  RoadConnected roads selected x x.
Proof. intros. unfold RoadConnected. reflexivity. Qed.
Lemma connected_trans__kruskal_transition : forall roads selected x y z,
  RoadConnected roads selected x y -> RoadConnected roads selected y z ->
  RoadConnected roads selected x z.
Proof. intros. unfold RoadConnected in *. transitivity_nn y; assumption. Qed.
Lemma connected_cons_cases__kruskal_transition : forall roads selected q x y,
  RoadConnected roads (q::selected) x y ->
  RoadConnected roads selected x y \/
  (RoadConnected roads selected x (RoadU (Znth q roads (0,0,0))) /\
   RoadConnected roads selected (RoadV (Znth q roads (0,0,0))) y) \/
  (RoadConnected roads selected x (RoadV (Znth q roads (0,0,0))) /\
   RoadConnected roads selected (RoadU (Znth q roads (0,0,0))) y).
Proof.
  intros roads selected q x y [n Hpath]. revert x y Hpath.
  induction n; intros x y Hpath.
  - change (x=y) in Hpath. subst. left. apply connected_refl__kruskal_transition.
  - destruct Hpath as [z [[j [Hj [Hjb Hstep]]] Htail]].
    specialize (IHn z y Htail).
    destruct Hj as [Heq|Hj].
    + subst j. destruct (Znth q roads (0,0,0)) as [[u v] w].
      cbn [RoadU RoadV] in *. destruct Hstep as [[? ?]|[? ?]]; subst;
      intuition eauto using connected_refl__kruskal_transition.
    + assert (Hedge : RoadConnected roads selected x z).
      { exists 1%nat. exists z. split; [|reflexivity].
        exists j. split; [exact Hj|]. split; assumption. }
      intuition eauto using connected_trans__kruskal_transition.
Qed.
Lemma roots_connected_iff__kruskal_transition : forall n roads selected parents x y r s,
  DSUState n roads selected parents -> ParentRoot parents x r -> ParentRoot parents y s ->
  (RoadConnected roads selected (x+1) (y+1) <-> r=s).
Proof.
  intros n roads selected parents x y r s Hdsu Hxr Hys.
  destruct Hdsu as [Hlen [_ [_ [_ Hpart]]]].
  pose proof (proj1 Hxr) as Hx. pose proof (proj1 Hys) as Hy.
  split.
  - intro Hconn. destruct (proj1 (Hpart x y ltac:(lia) ltac:(lia)) Hconn) as [t [Hxt Hyt]].
    pose proof (root_unique__kruskal_transition parents x r t Hxr Hxt).
    pose proof (root_unique__kruskal_transition parents y s t Hys Hyt). congruence.
  - intro Heq. subst s. apply (proj2 (Hpart x y ltac:(lia) ltac:(lia))).
    exists r. auto.
Qed.
Lemma dsu_union__kruskal_transition : forall n roads selected parents q a b,
  DSUState n roads selected parents -> 0<=q<Zlength roads ->
  ParentRoot parents (RoadU (Znth q roads (0,0,0))-1) a ->
  ParentRoot parents (RoadV (Znth q roads (0,0,0))-1) b -> a<>b ->
  DSUState n roads (q::selected) (replace_Znth a b parents).
Proof.
  intros n roads selected parents q a b Hstate Hq Hua Hvb Hab.
  pose proof Hstate as [Hlen [Hnodup [Hvalid [Htotal Hpart]]]].
  pose proof Hua as [Hu [Ha [_ Hfa]]]. pose proof Hvb as [Hv [Hb [_ Hfb]]].
  set (u := RoadU (Znth q roads (0,0,0))-1) in *.
  set (v := RoadV (Znth q roads (0,0,0))-1) in *.
  assert (Hue : RoadU (Znth q roads (0,0,0))=u+1) by (unfold u; lia).
  assert (Hve : RoadV (Znth q roads (0,0,0))=v+1) by (unfold v; lia).
  assert (Hfresh : ~In q selected).
  { apply (disconnected_fresh__kruskal_transition roads selected q Hq).
    unfold EdgeEndpointsConnected. rewrite Hue,Hve.
    eapply roots_disconnected__kruskal_transition; eauto. }
  assert (Hlift : forall x r, ParentRoot parents x r ->
    ParentRoot (replace_Znth a b parents) x (if Z.eq_dec r a then b else r)).
  { intros. eapply root_link__kruskal_transition; eauto. }
  assert (Hmono : forall x y, RoadConnected roads selected x y ->
    RoadConnected roads (q::selected) x y).
  { intros. eapply connected_mono__kruskal_transition; [|eassumption]. cbn. auto. }
  assert (Hedge : RoadConnected roads (q::selected) (u+1) (v+1)).
  { rewrite <- Hue, <- Hve. apply selected_connected__kruskal_transition; [left; reflexivity|exact Hq]. }
  unfold DSUState. rewrite ListLib.Zlength_replace_Znth.
  split; [exact Hlen|]. split; [constructor; assumption|]. split.
  - intros j [Heq|Hin]; [subst; exact Hq|apply Hvalid; exact Hin].
  - split.
    + intros x Hx. destruct (Htotal x Hx) as [r Hr]. eexists. apply Hlift. exact Hr.
    + intros x y Hx Hy.
      destruct (Htotal x Hx) as [r Hr]. destruct (Htotal y Hy) as [s Hs].
      pose proof (Hlift x r Hr) as Hlr. pose proof (Hlift y s Hs) as Hls.
      pose proof (roots_connected_iff__kruskal_transition _ _ _ _ _ _ _ _ Hstate Hr Hs) as Hrs.
      pose proof (roots_connected_iff__kruskal_transition _ _ _ _ _ _ _ _ Hstate Hr Hua) as Hra.
      pose proof (roots_connected_iff__kruskal_transition _ _ _ _ _ _ _ _ Hstate Hr Hvb) as Hrb.
      pose proof (roots_connected_iff__kruskal_transition _ _ _ _ _ _ _ _ Hstate Hvb Hs) as Hbs.
      pose proof (roots_connected_iff__kruskal_transition _ _ _ _ _ _ _ _ Hstate Hua Hs) as Has.
      split.
      * intro Hconn. apply connected_cons_cases__kruskal_transition in Hconn.
        rewrite Hue,Hve in Hconn.
        assert (Heq : (if Z.eq_dec r a then b else r) = (if Z.eq_dec s a then b else s)).
        { destruct Hconn as [Hconn|[[Hru Hvs]|[Hrv Hus]]].
          - apply Hrs in Hconn. subst s. reflexivity.
          - apply Hra in Hru. apply Hbs in Hvs. subst r s.
            destruct (Z.eq_dec a a), (Z.eq_dec b a); congruence.
          - apply Hrb in Hrv. apply Has in Hus. subst r s.
            destruct (Z.eq_dec b a), (Z.eq_dec a a); congruence. }
        exists (if Z.eq_dec r a then b else r). split; [exact Hlr|]. rewrite Heq. exact Hls.
      * intros [t [Hxt Hyt]].
        pose proof (root_unique__kruskal_transition _ _ _ _ Hlr Hxt) as Hert.
        pose proof (root_unique__kruskal_transition _ _ _ _ Hls Hyt) as Hest.
        assert (Heq : (if Z.eq_dec r a then b else r) = (if Z.eq_dec s a then b else s)) by congruence.
        destruct (Z.eq_dec r a) as [Hra'|Hra']; destruct (Z.eq_dec s a) as [Hsa'|Hsa'].
        -- apply Hmono. apply Hrs. congruence.
        -- assert (Hru : RoadConnected roads selected (x+1) (u+1)) by (apply Hra; exact Hra').
           assert (Hvs : RoadConnected roads selected (v+1) (y+1)) by (apply Hbs; exact Heq).
           eapply connected_trans__kruskal_transition; [apply Hmono; exact Hru|].
           eapply connected_trans__kruskal_transition; [exact Hedge|apply Hmono; exact Hvs].
        -- assert (Hrv : RoadConnected roads selected (x+1) (v+1)) by (apply Hrb; exact Heq).
           assert (Hus : RoadConnected roads selected (u+1) (y+1)) by (apply Has; symmetry; exact Hsa').
           eapply connected_trans__kruskal_transition; [apply Hmono; exact Hrv|].
           eapply connected_trans__kruskal_transition; [apply connected_sym__kruskal_transition; exact Hedge|apply Hmono; exact Hus].
        -- apply Hmono. apply Hrs. exact Heq.
Qed.
Lemma fold_perm__kruskal_transition : forall (xs ys : list Z) (f:Z->Z),
  Permutation xs ys ->
  fold_right (fun x acc => f x+acc) 0 xs = fold_right (fun x acc => f x+acc) 0 ys.
Proof.
  intros xs ys f H. induction H; cbn; lia.
Qed.
Lemma selected_sum_list__kruskal_transition : forall (roads:list (Z*Z*Z)) selected (f:Z->Z),
  NoDup selected -> (forall q, In q selected -> 0<=q<Zlength roads) ->
  Sum.sum (fun q => 0<=q<Zlength roads /\ In q selected) f =
  fold_right (fun q acc => f q+acc) 0 selected.
Proof.
  intros roads selected f Hnd Hb. unfold Sum.sum.
  apply fold_perm__kruskal_transition. apply NoDup_Permutation.
  - apply enum_nodup.
  - exact Hnd.
  - intro q. rewrite <- enum_ok. split; [tauto|]. intro Hq. split; [apply Hb|]; assumption.
Qed.
Lemma selected_excess_cons__kruskal_transition : forall k roads selected q excess,
  NoDup selected -> (forall j, In j selected -> 0<=j<Zlength roads) ->
  0<=q<Zlength roads -> ~In q selected -> SelectedExcess k roads selected excess ->
  SelectedExcess k roads (q::selected) (excess+Z.max 0 (RoadW (Znth q roads (0,0,0))-k)).
Proof.
  intros k roads selected q excess Hnd Hb Hq Hfresh Hsum.
  unfold SelectedExcess in *. rewrite selected_sum_list__kruskal_transition in Hsum by assumption.
  rewrite selected_sum_list__kruskal_transition.
  - cbn. lia.
  - constructor; assumption.
  - intros j [Heq|Hj]; [subst; exact Hq|apply Hb; exact Hj].
Qed.
Lemma excess_bound__kruskal_transition : forall n k roads selected excess,
  Pre n k roads -> NoDup selected ->
  (forall q, In q selected -> 0<=q<Zlength roads) ->
  SelectedExcess k roads selected excess ->
  0<=excess<=Zlength selected * 1000000000.
Proof.
  intros n k roads selected excess [_ [Hk [_ [Hedges _]]]] Hnd Hb Hsum.
  unfold SelectedExcess in Hsum.
  rewrite selected_sum_list__kruskal_transition in Hsum by assumption.
  assert (Hweight : forall q, In q selected -> 0<=Z.max 0 (RoadW (Znth q roads (0,0,0))-k)<=1000000000).
  { intros q Hq. pose proof (Forall_Znth_Zlength _ _ (0,0,0) _ Hedges (Hb q Hq)) as Hw.
    destruct (Znth q roads (0,0,0)) as [[u v] w]. cbn [RoadW] in *.
    split; [apply Z.le_max_l|]. apply Z.max_lub; lia. }
  rewrite Hsum. clear Hsum Hnd Hb.
  induction selected as [|q selected IH].
  - cbn. lia.
  - cbn [fold_right]. rewrite Zlength_cons.
    assert (Hq : 0<=Z.max 0 (RoadW (Znth q roads (0,0,0))-k)<=1000000000) by (apply Hweight; left; reflexivity).
    assert (Ht : forall j, In j selected -> 0<=Z.max 0 (RoadW (Znth j roads (0,0,0))-k)<=1000000000) by (intros; apply Hweight; right; assumption).
    specialize (IH Ht). lia.
Qed.
Lemma remove_nodup_length__kruskal_transition : forall xs a,
  NoDup xs -> NoDup (remove Z.eq_dec a xs) /\
  (In a xs -> Zlength (remove Z.eq_dec a xs)=Zlength xs-1).
Proof.
  induction xs as [|x xs IH]; intros a Hnd.
  - cbn. split; [constructor|tauto].
  - inversion Hnd as [|? ? Hnot Htail]; subst.
    specialize (IH a Htail). cbn [remove]. destruct (Z.eq_dec a x) as [Heq|Hneq].
    + subst x. rewrite notin_remove by exact Hnot. split; [exact Htail|].
      intro. rewrite Zlength_cons. lia.
    + destruct IH as [Hnd' Hlen]. split.
      * constructor; [|exact Hnd']. intro Hx. apply in_remove in Hx. tauto.
      * intros [Heq|Hin]; [congruence|]. rewrite !Zlength_cons. specialize (Hlen Hin). lia.
Qed.
Lemma components_merge__kruskal_transition : forall n roads selected q reps,
  0<=q<Zlength roads ->
  1<=RoadU (Znth q roads (0,0,0))<=n ->
  1<=RoadV (Znth q roads (0,0,0))<=n ->
  NoDup reps ->
  (forall r, In r reps -> 1<=r<=n) ->
  (forall x, 1<=x<=n -> exists r, In r reps /\ RoadConnected roads selected x r) ->
  (forall r s, In r reps -> In s reps -> RoadConnected roads selected r s -> r=s) ->
  exists reps',
    NoDup reps' /\
    (forall r, In r reps' -> 1<=r<=n) /\
    (forall x, 1<=x<=n -> exists r, In r reps' /\ RoadConnected roads (q::selected) x r) /\
    (forall r s, In r reps' -> In s reps' -> RoadConnected roads (q::selected) r s -> r=s) /\
    Zlength reps-1<=Zlength reps'<=Zlength reps /\
    (~EdgeEndpointsConnected roads selected q -> Zlength reps'=Zlength reps-1).
Proof.
  intros n roads selected q reps Hq Hu Hv Hnd Hbounds Hcover Huniq.
  set (u := RoadU (Znth q roads (0,0,0))) in *.
  set (v := RoadV (Znth q roads (0,0,0))) in *.
  assert (Hmono : forall x y, RoadConnected roads selected x y -> RoadConnected roads (q::selected) x y).
  { intros. eapply connected_mono__kruskal_transition; [|eassumption]. cbn. auto. }
  assert (Hedge : RoadConnected roads (q::selected) u v).
  { apply selected_connected__kruskal_transition; [left; reflexivity|exact Hq]. }
  destruct (classic (RoadConnected roads selected u v)) as [Huv|Huv].
  - exists reps. repeat apply conj; try assumption; try lia.
    + intros x Hx. destruct (Hcover x Hx) as [r [Hr Hxr]]. exists r. auto.
    + intros r s Hr Hs Hconn. apply connected_cons_cases__kruskal_transition in Hconn.
      change (RoadConnected roads selected r s \/
       (RoadConnected roads selected r u /\ RoadConnected roads selected v s) \/
       (RoadConnected roads selected r v /\ RoadConnected roads selected u s)) in Hconn.
      apply Huniq; try assumption.
      destruct Hconn as [Hconn|[[Hru Hvs]|[Hrv Hus]]]; [exact Hconn| |].
      * eapply connected_trans__kruskal_transition; [exact Hru|].
        eapply connected_trans__kruskal_transition; eauto.
      * eapply connected_trans__kruskal_transition; [exact Hrv|].
        eapply connected_trans__kruskal_transition; [apply connected_sym__kruskal_transition; exact Huv|exact Hus].
    + intro Hnot. contradiction.
  - destruct (Hcover u Hu) as [a [Ha Hua]]. destruct (Hcover v Hv) as [b [Hb Hvb]].
    assert (Hab : a<>b).
    { intro Heq. subst b. apply Huv. eapply connected_trans__kruskal_transition; [exact Hua|].
      apply connected_sym__kruskal_transition. exact Hvb. }
    exists (remove Z.eq_dec a reps).
    pose proof (remove_nodup_length__kruskal_transition reps a Hnd) as [Hnd' Hlen].
    specialize (Hlen Ha). split; [exact Hnd'|]. split.
    + intros r Hr. apply in_remove in Hr. apply Hbounds. tauto.
    + split.
      * intros x Hx. destruct (Hcover x Hx) as [r [Hr Hxr]].
        destruct (Z.eq_dec r a) as [Heq|Hneq].
        -- subst r. exists b. split; [apply in_in_remove; congruence|].
           eapply connected_trans__kruskal_transition; [apply Hmono; exact Hxr|].
           eapply connected_trans__kruskal_transition; [apply Hmono; apply connected_sym__kruskal_transition; exact Hua|].
           eapply connected_trans__kruskal_transition; [exact Hedge|apply Hmono; exact Hvb].
        -- exists r. split; [apply in_in_remove; assumption|apply Hmono; exact Hxr].
      * split.
        -- intros r s Hr Hs Hconn. apply in_remove in Hr as [Hr Hra]. apply in_remove in Hs as [Hs Hsa].
           apply connected_cons_cases__kruskal_transition in Hconn.
           change (RoadConnected roads selected r s \/
            (RoadConnected roads selected r u /\ RoadConnected roads selected v s) \/
            (RoadConnected roads selected r v /\ RoadConnected roads selected u s)) in Hconn.
           destruct Hconn as [Hrs|[[Hru Hvs]|[Hrv Hus]]].
           ++ apply Huniq; assumption.
           ++ exfalso. apply Hra. apply Huniq; try assumption.
              eapply connected_trans__kruskal_transition; eauto.
           ++ exfalso. apply Hsa. apply Huniq; try assumption.
              eapply connected_trans__kruskal_transition; [apply connected_sym__kruskal_transition; exact Hus|exact Hua].
        -- split; [lia|intros; exact Hlen].
Qed.
Lemma components_le__kruskal_transition : forall n roads s1 s2 r1 r2,
  NoDup r1 -> (forall r, In r r1 -> 1<=r<=n) ->
  (forall x, 1<=x<=n -> exists r, In r r2 /\ RoadConnected roads s2 x r) ->
  (forall r s, In r r1 -> In s r1 -> RoadConnected roads s1 r s -> r=s) ->
  (forall x y, RoadConnected roads s2 x y -> RoadConnected roads s1 x y) ->
  Zlength r1<=Zlength r2.
Proof.
  intros n roads s1 s2 r1 r2 Hnd Hb Hcov Huniq Hsub.
  set (f := fun x => epsilon (inhabits 0) (fun r => In r r2 /\ RoadConnected roads s2 x r)).
  assert (Hf : forall x, In x r1 -> In (f x) r2 /\ RoadConnected roads s2 x (f x)).
  { intros x Hx. unfold f. apply epsilon_spec. apply Hcov. apply Hb. exact Hx. }
  assert (Hmap : NoDup (map f r1)).
  { apply Injective_map_NoDup_in; [|exact Hnd].
    intros x y Hx Hy Heq. apply Huniq; try assumption.
    destruct (Hf x Hx) as [_ Hxf]. destruct (Hf y Hy) as [_ Hyf].
    apply Hsub. eapply connected_trans__kruskal_transition; [exact Hxf|].
    rewrite Heq. apply connected_sym__kruskal_transition. exact Hyf. }
  assert (Hin : incl (map f r1) r2).
  { intros y Hy. apply in_map_iff in Hy as [x [Heq Hx]]. subst y. apply (proj1 (Hf x Hx)). }
  pose proof (NoDup_incl_length Hmap Hin) as Hlen.
  rewrite length_map in Hlen. rewrite !Zlength_correct. lia.
Qed.
Lemma components_extend__kruskal_transition : forall n k roads more selected reps,
  Pre n k roads -> (forall q, In q more -> 0<=q<Zlength roads) ->
  NoDup reps -> (forall r, In r reps -> 1<=r<=n) ->
  (forall x, 1<=x<=n -> exists r, In r reps /\ RoadConnected roads selected x r) ->
  (forall r s, In r reps -> In s reps -> RoadConnected roads selected r s -> r=s) ->
  exists reps', NoDup reps' /\ (forall r, In r reps' -> 1<=r<=n) /\
  (forall x, 1<=x<=n -> exists r, In r reps' /\ RoadConnected roads (List.app more selected) x r) /\
  (forall r s, In r reps' -> In s reps' -> RoadConnected roads (List.app more selected) r s -> r=s) /\
  Zlength reps-Zlength more<=Zlength reps'<=Zlength reps.
Proof.
  intros n k roads more. induction more as [|q more IH]; intros selected reps Hpre Hvalid Hnd Hb Hcov Huniq.
  - exists reps. cbn [app]. repeat apply conj; try assumption; try rewrite Zlength_nil; lia.
  - destruct (IH selected reps Hpre ltac:(intros; apply Hvalid; right; assumption) Hnd Hb Hcov Huniq)
      as [rs [Hrsnd [Hrsb [Hrsc [Hrsu Hrsl]]]]].
    assert (Hq : 0<=q<Zlength roads) by (apply Hvalid; left; reflexivity).
    destruct Hpre as [_ [_ [_ [Hedges _]]]].
    pose proof (Forall_Znth_Zlength _ _ (0,0,0) _ Hedges Hq) as Hqfields.
    destruct (Znth q roads (0,0,0)) as [[u v] w] eqn:Hqe.
    cbn in Hqfields.
    assert (Hu : 1<=RoadU (Znth q roads (0,0,0))<=n) by (rewrite Hqe; cbn [RoadU]; tauto).
    assert (Hv : 1<=RoadV (Znth q roads (0,0,0))<=n) by (rewrite Hqe; cbn [RoadV]; tauto).
    destruct (components_merge__kruskal_transition n roads (List.app more selected) q rs Hq Hu Hv Hrsnd Hrsb Hrsc Hrsu)
      as [rt [Htnd [Htb [Htc [Htu [Htl Hdrop]]]]]].
    exists rt. cbn [app]. repeat apply conj; try assumption; try rewrite Zlength_cons; lia.
Qed.
Lemma range_length__kruskal_transition : forall lo hi,
  lo<=hi -> Zlength (Zrange lo hi)=hi-lo.
Proof.
  intros lo hi Hle. unfold Zrange.
  assert (Haux : forall count start, List.length (Zrange_aux start count)=count).
  { induction count; intros; cbn; auto. }
  rewrite Zlength_correct,Haux. lia.
Qed.
Lemma empty_connected__kruskal_transition : forall roads x y,
  RoadConnected roads nil x y -> x=y.
Proof.
  intros roads x y [count Hpath]. destruct count; [exact Hpath|].
  destruct Hpath as [z [[q [Hq _]] _]]. contradiction.
Qed.
Lemma components_exist__kruskal_transition : forall n k roads selected,
  Pre n k roads -> (forall q, In q selected -> 0<=q<Zlength roads) ->
  exists reps, NoDup reps /\ (forall r, In r reps -> 1<=r<=n) /\
  (forall x, 1<=x<=n -> exists r, In r reps /\ RoadConnected roads selected x r) /\
  (forall r s, In r reps -> In s reps -> RoadConnected roads selected r s -> r=s) /\
  n-Zlength selected<=Zlength reps<=n.
Proof.
  intros n k roads selected Hpre Hv.
  assert (Hn : 2<=n) by (destruct Hpre as [[? ?] _]; assumption).
  assert (Hb : forall r, In r (Zrange 1 (n+1)) -> 1<=r<=n).
  { intros r Hr. apply In_Zrange in Hr. lia. }
  assert (Hc : forall x, 1<=x<=n -> exists r, In r (Zrange 1 (n+1)) /\ RoadConnected roads nil x r).
  { intros x Hx. exists x. split; [apply In_Zrange; lia|apply connected_refl__kruskal_transition]. }
  assert (Hu : forall r s, In r (Zrange 1 (n+1)) -> In s (Zrange 1 (n+1)) -> RoadConnected roads nil r s -> r=s).
  { intros. eapply empty_connected__kruskal_transition; eauto. }
  destruct (components_extend__kruskal_transition n k roads selected nil (Zrange 1 (n+1))
    Hpre Hv (NoDup_Zrange 1 (n+1)) Hb Hc Hu) as [reps Hreps].
  rewrite app_nil_r in Hreps.
  rewrite range_length__kruskal_transition in Hreps by lia.
  exists reps. destruct Hreps as [Hnd [Hrb [Hrc [Hru Hlen]]]].
  repeat apply conj; try assumption; lia.
Qed.
Lemma incl_completion__kruskal_transition : forall (selected tree:list Z),
  NoDup selected -> NoDup tree -> incl selected tree ->
  exists rest, Permutation tree (rest++selected).
Proof.
  intros selected. induction selected as [|q selected IH]; intros tree Hs Ht Hin.
  - exists tree. rewrite app_nil_r. reflexivity.
  - inversion Hs as [|? ? Hfresh Hs']; subst.
    assert (Hq : In q tree) by (apply Hin; left; reflexivity).
    apply in_split in Hq as [l [r Heq]]. subst tree.
    assert (Hincl : incl selected (l++r)).
    { intros x Hx. specialize (Hin x (or_intror Hx)).
      rewrite in_app_iff in Hin. cbn in Hin. rewrite in_app_iff.
      destruct Hin as [Hin|[Heq|Hin]]; auto. subst x. contradiction. }
    destruct (IH (List.app l r) Hs' (NoDup_remove_1 _ _ _ Ht) Hincl) as [rest Hperm].
    exists rest. eapply Permutation_trans; [apply Permutation_sym; apply Permutation_middle|].
    eapply Permutation_trans; [apply perm_skip; exact Hperm|apply Permutation_middle].
Qed.
Lemma fold_ones__kruskal_transition : forall xs:list Z,
  fold_right (fun (_:Z) acc => 1+acc) 0 xs=Zlength xs.
Proof. induction xs; cbn [fold_right]; [reflexivity|rewrite Zlength_cons; lia]. Qed.
Lemma tree_enumeration__kruskal_transition : forall n roads tree,
  RoadTree n roads tree -> exists edges,
  NoDup edges /\ (forall q, In q edges <-> tree q) /\ Zlength edges=n-1 /\
  (forall v, 1<=v<=n -> RoadConnected roads edges 1 v).
Proof.
  intros n roads tree [Hb [Hcard Hconn]].
  exists (@enum Z (fun q => 0<=q<Zlength roads /\ tree q) _).
  split; [apply enum_nodup|]. split.
  - intro q. rewrite <- enum_ok. split; [tauto|]. intro Hq. split; [apply Hb|]; assumption.
  - split.
    + unfold set_card, Sum.sum in Hcard. rewrite fold_ones__kruskal_transition in Hcard. exact Hcard.
    + intros v Hv. destruct (Hconn v Hv) as [count Hpath]. exists count.
      revert Hpath. generalize 1 as x. induction count; intros x Hpath; [exact Hpath|].
      destruct Hpath as [z [[q [Hq [Hqb Hstep]]] Htail]].
      exists z. split; [|apply IHcount; exact Htail].
      exists q. split; [apply enum_ok; tauto|]. split; assumption.
Qed.
Lemma components_connected_length__kruskal_transition : forall n roads selected reps,
  1<=n -> NoDup reps -> (forall r, In r reps -> 1<=r<=n) ->
  (forall x, 1<=x<=n -> exists r, In r reps /\ RoadConnected roads selected x r) ->
  (forall r s, In r reps -> In s reps -> RoadConnected roads selected r s -> r=s) ->
  (forall x, 1<=x<=n -> RoadConnected roads selected 1 x) -> Zlength reps=1.
Proof.
  intros n roads selected reps Hn Hnd Hb Hcov Huniq Hconn.
  destruct (Hcov 1 ltac:(lia)) as [r [Hr H1r]].
  assert (Hin : incl reps (r::nil)).
  { intros s Hs. left. symmetry. apply Huniq; try assumption.
    eapply connected_trans__kruskal_transition; [apply connected_sym__kruskal_transition; apply Hconn; apply Hb; exact Hs|exact H1r]. }
  pose proof (NoDup_incl_length Hnd Hin) as Hupper.
  destruct reps; [contradiction|]. rewrite Zlength_correct. cbn in Hupper. cbn. lia.
Qed.
Lemma connected_edges_sim__kruskal_transition : forall roads from into,
  (forall q, In q from -> EdgeEndpointsConnected roads into q) ->
  forall x y, RoadConnected roads from x y -> RoadConnected roads into x y.
Proof.
  intros roads from into Hsim x y [count Hpath]. revert x y Hpath.
  induction count; intros x y Hpath.
  - change (x=y) in Hpath. subst. apply connected_refl__kruskal_transition.
  - destruct Hpath as [z [[q [Hq [Hqb Hstep]]] Htail]].
    specialize (Hsim q Hq) as Hconn. unfold EdgeEndpointsConnected in Hconn.
    destruct (Znth q roads (0,0,0)) as [[u v] w]. cbn [RoadU RoadV] in Hconn.
    eapply connected_trans__kruskal_transition; [|apply IHcount; exact Htail].
    destruct Hstep as [[? ?]|[? ?]]; subst; [exact Hconn|apply connected_sym__kruskal_transition; exact Hconn].
Qed.
Lemma forest_components_length__kruskal_transition : forall n k roads selected reps,
  Pre n k roads -> ExtendableRoadForest n roads selected ->
  NoDup reps -> (forall r, In r reps -> 1<=r<=n) ->
  (forall x, 1<=x<=n -> exists r, In r reps /\ RoadConnected roads selected x r) ->
  (forall r s, In r reps -> In s reps -> RoadConnected roads selected r s -> r=s) ->
  Zlength reps=n-Zlength selected.
Proof.
  intros n k roads selected reps Hpre [Hnd [Hvalid [tree [Htree Hsub]]]] Hrnd Hrb Hrc Hru.
  destruct (components_exist__kruskal_transition n k roads selected Hpre Hvalid)
    as [r0 [H0nd [H0b [H0c [H0u H0len]]]]].
  pose proof (components_le__kruskal_transition n roads selected selected r0 reps
    H0nd H0b Hrc H0u ltac:(auto)) as Hlower.
  destruct (tree_enumeration__kruskal_transition n roads tree Htree)
    as [edges [Hend [Hem [Helen Hec]]]].
  assert (Hincl : incl selected edges) by (intros q Hq; apply Hem; apply Hsub; exact Hq).
  destruct (incl_completion__kruskal_transition selected edges Hnd Hend Hincl) as [rest Hperm].
  assert (Hrest : forall q, In q rest -> 0<=q<Zlength roads).
  { intros q Hq. apply (proj1 Htree). apply Hem.
    eapply Permutation_in; [apply Permutation_sym; exact Hperm|]. apply in_app_iff. auto. }
  destruct (components_extend__kruskal_transition n k roads rest selected reps Hpre Hrest Hrnd Hrb Hrc Hru)
    as [rt [Htnd [Htb [Htc [Htu Htlen]]]]].
  assert (Hconn : forall v, 1<=v<=n -> RoadConnected roads (List.app rest selected) 1 v).
  { intros v Hv. eapply connected_mono__kruskal_transition; [|apply Hec; exact Hv].
    intros q Hq. eapply Permutation_in; eauto. }
  assert (Hn : 1<=n) by (destruct Hpre as [[? ?] _]; lia).
  pose proof (components_connected_length__kruskal_transition n roads (List.app rest selected) rt Hn Htnd Htb Htc Htu Hconn) as Htone.
  pose proof (Permutation_length Hperm) as Hlength.
  rewrite length_app in Hlength.
  rewrite !Zlength_correct in *. lia.
Qed.
Lemma forest_rank__kruskal_transition : forall n k roads selected other,
  Pre n k roads -> ExtendableRoadForest n roads selected -> ExtendableRoadForest n roads other ->
  (forall q, In q other -> EdgeEndpointsConnected roads selected q) ->
  Zlength other<=Zlength selected.
Proof.
  intros n k roads selected other Hpre Hs Ho Hinternal.
  pose proof Hs as [_ [Hsv _]]. pose proof Ho as [_ [Hov _]].
  destruct (components_exist__kruskal_transition n k roads selected Hpre Hsv)
    as [rs [Hsnd [Hsb [Hsc [Hsu Hsl]]]]].
  destruct (components_exist__kruskal_transition n k roads other Hpre Hov)
    as [ro [Hond [Hob [Hoc [Hou Hol]]]]].
  pose proof (forest_components_length__kruskal_transition n k roads selected rs Hpre Hs Hsnd Hsb Hsc Hsu) as Hseq.
  pose proof (forest_components_length__kruskal_transition n k roads other ro Hpre Ho Hond Hob Hoc Hou) as Hoeq.
  pose proof (components_le__kruskal_transition n roads selected other rs ro Hsnd Hsb Hoc Hsu
    (connected_edges_sim__kruskal_transition roads other selected Hinternal)) as Hle.
  lia.
Qed.
Lemma components_complete__kruskal_transition : forall n k roads todo selected reps,
  Pre n k roads -> (forall q, In q todo -> 0<=q<Zlength roads) ->
  NoDup selected -> (forall q, In q selected -> 0<=q<Zlength roads) ->
  NoDup reps -> (forall r, In r reps -> 1<=r<=n) ->
  (forall x, 1<=x<=n -> exists r, In r reps /\ RoadConnected roads selected x r) ->
  (forall r s, In r reps -> In s reps -> RoadConnected roads selected r s -> r=s) ->
  Zlength selected+Zlength reps=n ->
  exists final final_reps,
  NoDup final /\ (forall q, In q final -> 0<=q<Zlength roads) /\ incl selected final /\
  NoDup final_reps /\ (forall r, In r final_reps -> 1<=r<=n) /\
  (forall x, 1<=x<=n -> exists r, In r final_reps /\ RoadConnected roads final x r) /\
  (forall r s, In r final_reps -> In s final_reps -> RoadConnected roads final r s -> r=s) /\
  Zlength final+Zlength final_reps=n /\
  (forall q, In q todo -> EdgeEndpointsConnected roads final q).
Proof.
  intros n k roads todo. induction todo as [|q todo IH]; intros selected reps Hpre Htodo Hnd Hvalid Hrnd Hrb Hrc Hru Hcount.
  - exists selected,reps. repeat apply conj; try assumption; [apply incl_refl|intros q Hq; contradiction].
  - destruct (IH selected reps Hpre ltac:(intros; apply Htodo; right; assumption) Hnd Hvalid Hrnd Hrb Hrc Hru Hcount)
      as [current [rc [Hcnd [Hcv [Hci [Hrcnd [Hrcb [Hrcc [Hrcu [Hclen Hcovered]]]]]]]]]].
    destruct (classic (EdgeEndpointsConnected roads current q)) as [Hconn|Hdis].
    + exists current,rc. repeat apply conj; try assumption.
      intros j [Heq|Hj]; [subst; exact Hconn|apply Hcovered; exact Hj].
    + assert (Hq : 0<=q<Zlength roads) by (apply Htodo; left; reflexivity).
      assert (Hfresh : ~In q current) by (eapply disconnected_fresh__kruskal_transition; eauto).
      pose proof Hpre as [_ [_ [_ [Hedges _]]]].
      pose proof (Forall_Znth_Zlength _ _ (0,0,0) _ Hedges Hq) as Hfields.
      assert (Hu : 1<=RoadU (Znth q roads (0,0,0))<=n).
      { destruct (Znth q roads (0,0,0)) as [[u v] w]. cbn [RoadU] in *. tauto. }
      assert (Hv : 1<=RoadV (Znth q roads (0,0,0))<=n).
      { destruct (Znth q roads (0,0,0)) as [[u v] w]. cbn [RoadV] in *. tauto. }
      destruct (components_merge__kruskal_transition n roads current q rc Hq Hu Hv Hrcnd Hrcb Hrcc Hrcu)
        as [rn [Hrnnd [Hrnb [Hrnc [Hrnu [Hrnlen Hrndrop]]]]]].
      specialize (Hrndrop Hdis).
      exists (q::current),rn. split; [constructor; assumption|]. split.
      * intros j [Heq|Hj]; [subst; exact Hq|apply Hcv; exact Hj].
      * split; [intros j Hj; right; apply Hci; exact Hj|].
        split; [exact Hrnnd|]. split; [exact Hrnb|]. split; [exact Hrnc|]. split; [exact Hrnu|]. split.
        -- rewrite Zlength_cons. lia.
        -- intros j [Heq|Hj].
           ++ subst j. apply selected_connected__kruskal_transition; [left; reflexivity|exact Hq].
           ++ unfold EdgeEndpointsConnected. eapply connected_mono__kruskal_transition; [|apply Hcovered; exact Hj].
              cbn. auto.
Qed.
Lemma counted_forest_extendable__kruskal_transition : forall n k roads selected reps,
  Pre n k roads -> NoDup selected -> (forall q, In q selected -> 0<=q<Zlength roads) ->
  NoDup reps -> (forall r, In r reps -> 1<=r<=n) ->
  (forall x, 1<=x<=n -> exists r, In r reps /\ RoadConnected roads selected x r) ->
  (forall r s, In r reps -> In s reps -> RoadConnected roads selected r s -> r=s) ->
  Zlength selected+Zlength reps=n -> ExtendableRoadForest n roads selected.
Proof.
  intros n k roads selected reps Hpre Hnd Hv Hrnd Hrb Hrc Hru Hcount.
  pose proof Hpre as [[Hn _] [_ [_ [_ [tree Htree]]]]].
  destruct (tree_enumeration__kruskal_transition n roads tree Htree) as [edges [Hend [Hem [Helen Hec]]]].
  assert (Hev : forall q, In q edges -> 0<=q<Zlength roads).
  { intros q Hq. apply (proj1 Htree). apply Hem. exact Hq. }
  destruct (components_complete__kruskal_transition n k roads edges selected reps Hpre Hev Hnd Hv Hrnd Hrb Hrc Hru Hcount)
    as [final [rf [Hfnd [Hfv [Hfi [Hrnd' [Hrb' [Hrc' [Hru' [Hcount' Hcover]]]]]]]]]].
  assert (Hconn : forall v, 1<=v<=n -> RoadConnected roads final 1 v).
  { intros v Hvb. eapply connected_edges_sim__kruskal_transition; [exact Hcover|apply Hec; exact Hvb]. }
  pose proof (components_connected_length__kruskal_transition n roads final rf ltac:(lia) Hrnd' Hrb' Hrc' Hru' Hconn) as Hrlen.
  unfold ExtendableRoadForest. split; [exact Hnd|]. split; [exact Hv|].
  exists (ChosenRoad final). split; [|exact Hfi].
  unfold RoadTree,ChosenRoad. split; [exact Hfv|]. split; [|exact Hconn].
  unfold set_card. rewrite selected_sum_list__kruskal_transition by assumption.
  rewrite fold_ones__kruskal_transition. lia.
Qed.
Lemma forest_add__kruskal_transition : forall n k roads selected q,
  Pre n k roads -> ExtendableRoadForest n roads selected ->
  0<=q<Zlength roads -> ~EdgeEndpointsConnected roads selected q ->
  ExtendableRoadForest n roads (q::selected).
Proof.
  intros n k roads selected q Hpre Hforest Hq Hdis.
  pose proof Hforest as [Hnd [Hv _]].
  destruct (components_exist__kruskal_transition n k roads selected Hpre Hv)
    as [reps [Hrnd [Hrb [Hrc [Hru Hlen]]]]].
  pose proof (forest_components_length__kruskal_transition n k roads selected reps Hpre Hforest Hrnd Hrb Hrc Hru) as Hcount.
  pose proof Hpre as [_ [_ [_ [Hedges _]]]].
  pose proof (Forall_Znth_Zlength _ _ (0,0,0) _ Hedges Hq) as Hfields.
  assert (Hu : 1<=RoadU (Znth q roads (0,0,0))<=n).
  { destruct (Znth q roads (0,0,0)) as [[u v] w]. cbn [RoadU] in *. tauto. }
  assert (Hvv : 1<=RoadV (Znth q roads (0,0,0))<=n).
  { destruct (Znth q roads (0,0,0)) as [[u v] w]. cbn [RoadV] in *. tauto. }
  destruct (components_merge__kruskal_transition n roads selected q reps Hq Hu Hvv Hrnd Hrb Hrc Hru)
    as [rn [Hrnnd [Hrnb [Hrnc [Hrnu [Hrnlen Hrndrop]]]]]].
  specialize (Hrndrop Hdis).
  eapply counted_forest_extendable__kruskal_transition with (k:=k) (reps:=rn); eauto.
  - constructor; [eapply disconnected_fresh__kruskal_transition; eauto|exact Hnd].
  - intros j [Heq|Hj]; [subst; exact Hq|apply Hv; exact Hj].
  - rewrite Zlength_cons. lia.
Qed.
Lemma member_index__kruskal_transition : forall (xs:list Z) q,
  In q xs -> exists j, 0<=j<Zlength xs /\ Znth j xs 0=q.
Proof.
  intros xs q Hin. destruct (In_nth xs q 0 Hin) as [j [Hj Heq]].
  exists (Z.of_nat j). split; [rewrite Zlength_correct; lia|].
  unfold Znth. rewrite Nat2Z.id. exact Heq.
Qed.
Lemma order_index__kruskal_transition : forall roads sorted raw order q,
  RoadSortResult roads sorted raw order -> 0<=q<Zlength roads ->
  exists j, 0<=j<Zlength sorted /\ Znth j order 0=q.
Proof.
  intros roads sorted raw order q [Hsl [Hol [Hperm _]]] Hq.
  assert (Hin : In q order).
  { eapply Permutation_in; [apply Permutation_sym; exact Hperm|].
    apply in_map_iff. exists (Z.to_nat q). split; [lia|]. apply in_seq. lia. }
  destruct (member_index__kruskal_transition order q Hin) as [j [Hj Heq]].
  exists j. split; [lia|exact Heq].
Qed.
Lemma next_edge_cheapest__kruskal_transition : forall n k roads sorted order i selected used excess t,
  KruskalPrefixState n k roads sorted order i selected used excess ->
  0<=i<Zlength sorted -> 0<=t<Zlength roads -> ~EdgeEndpointsConnected roads selected t ->
  RoadW (Znth i sorted (0,0,0))<=RoadW (Znth t roads (0,0,0)).
Proof.
  intros n k roads sorted order i selected used excess t [Hsort [Hmem [Hcover Hmin]]] Hi Ht Hdis.
  destruct Hsort as [raw Hsort].
  destruct (order_index__kruskal_transition roads sorted raw order t Hsort Ht) as [j [Hj Hidx]].
  assert (Hij : i<=j).
  { destruct (Z_le_gt_dec i j); [assumption|].
    destruct (Hcover j ltac:(lia)) as [Hin|Hconn]; rewrite Hidx in *.
    - exfalso. apply Hdis. apply selected_connected__kruskal_transition; assumption.
    - contradiction. }
  destruct Hsort as [_ [_ [_ [Hnth [Hsorted _]]]]].
  unfold RoadWeightSorted in Hsorted.
  apply (proj2 (mono_nondec_iff_increasing _)) in Hsorted.
  specialize (Hsorted i j ltac:(lia) Hij ltac:(rewrite Zlength_map; lia)).
  rewrite (Znth_map RoadW sorted i (0,0,0) 0 Hi) in Hsorted.
  rewrite (Znth_map RoadW sorted j (0,0,0) 0 Hj) in Hsorted.
  rewrite (Hnth j Hj) in Hsorted. rewrite Hidx in Hsorted. exact Hsorted.
Qed.
Lemma remove_permutation__kruskal_transition : forall (xs:list Z) q,
  NoDup xs -> In q xs -> Permutation xs (q::remove Z.eq_dec q xs).
Proof.
  intros xs q Hnd Hq. apply NoDup_Permutation; [exact Hnd| |].
  - constructor.
    + intro Hbad. apply in_remove in Hbad. tauto.
    + apply (proj1 (remove_nodup_length__kruskal_transition xs q Hnd)).
  - intro x. split.
    + intro Hx. destruct (Z.eq_dec x q) as [Heq|Hneq]; [left; symmetry; exact Heq|].
      right. apply in_in_remove; assumption.
    + intros [Heq|Hx]; [subst; exact Hq|]. apply in_remove in Hx. tauto.
Qed.
Lemma forest_remove__kruskal_transition : forall n roads xs q,
  ExtendableRoadForest n roads xs -> ExtendableRoadForest n roads (remove Z.eq_dec q xs).
Proof.
  intros n roads xs q [Hnd [Hb [tree [Ht Hsub]]]].
  split; [apply (proj1 (remove_nodup_length__kruskal_transition xs q Hnd))|]. split.
  - intros j Hj. apply in_remove in Hj. apply Hb. tauto.
  - exists tree. split; [exact Ht|]. intros j Hj. apply in_remove in Hj. apply Hsub. tauto.
Qed.
Lemma sorted_index_valid__kruskal_transition : forall roads sorted raw order i,
  RoadSortResult roads sorted raw order -> 0<=i<Zlength sorted ->
  0<=Znth i order 0<Zlength roads.
Proof.
  intros roads sorted raw order i [Hsl [Hol [Hperm _]]] Hi.
  assert (Hin : In (Znth i order 0) order) by (apply Znth_In_Zlength; lia).
  apply (Permutation_in _ Hperm) in Hin.
  apply in_map_iff in Hin as [j [Heq Hj]]. apply in_seq in Hj. lia.
Qed.
Lemma kruskal_add__kruskal_transition : forall n k roads sorted order i selected used excess,
  Pre n k roads ->
  KruskalPrefixState n k roads sorted order i selected used excess ->
  0<=i<Zlength sorted ->
  ~EdgeEndpointsConnected roads selected (Znth i order 0) ->
  KruskalPrefixState n k roads sorted order (i+1) ((Znth i order 0)::selected) (used+1)
    (excess+Z.max 0 (RoadW (Znth i sorted (0,0,0))-k)).
Proof.
  intros n k roads sorted order i selected used excess Hpre Hstate Hi Hdis.
  pose proof Hstate as [[raw Hsort] [Hmem [Hcover [Hforest [Hlen [Hsum Hopt]]]]]].
  pose proof Hforest as [Hnd [Hv _]].
  pose proof (sorted_index_valid__kruskal_transition roads sorted raw order i Hsort Hi) as Hq.
  assert (Hfresh : ~In (Znth i order 0) selected) by (eapply disconnected_fresh__kruskal_transition; eauto).
  pose proof (forest_add__kruskal_transition n k roads selected (Znth i order 0) Hpre Hforest Hq Hdis) as Hnewforest.
  pose proof Hsort as [_ [_ [_ [Hnth _]]]].
  assert (Hweight : RoadW (Znth (Znth i order 0) roads (0,0,0))=RoadW (Znth i sorted (0,0,0))) by (rewrite Hnth by exact Hi; reflexivity).
  assert (Hnewsum : SelectedExcess k roads ((Znth i order 0)::selected)
    (excess+Z.max 0 (RoadW (Znth i sorted (0,0,0))-k))).
  { rewrite <- Hweight. apply selected_excess_cons__kruskal_transition; assumption. }
  unfold KruskalPrefixState. split; [exists raw; exact Hsort|]. split.
  - intros q [Heq|Hq'].
    + exists i. split; [lia|exact Heq].
    + destruct (Hmem q Hq') as [j [Hj Heq]]. exists j. split; [lia|exact Heq].
  - split.
    + intros j Hj. destruct (Z.eq_dec j i) as [Heq|Hneq].
      * subst j. left. left. reflexivity.
      * destruct (Hcover j ltac:(lia)) as [Hin|Hconn].
        -- left. right. exact Hin.
        -- right. unfold EdgeEndpointsConnected in *. eapply connected_mono__kruskal_transition; [|exact Hconn]. cbn. auto.
    + unfold MinimumExcessForest. split; [exact Hnewforest|]. split; [rewrite Zlength_cons; lia|]. split; [exact Hnewsum|].
      intros other other_excess Hof Hotherlen Hothersum.
      assert (Hex : exists t, In t other /\ ~EdgeEndpointsConnected roads selected t).
      { apply NNPP. intro Hnot.
        assert (Hall : forall t, In t other -> EdgeEndpointsConnected roads selected t).
        { intros t Ht. apply NNPP. intro Hbad. apply Hnot. exists t. auto. }
        pose proof (forest_rank__kruskal_transition n k roads selected other Hpre Hforest Hof Hall). lia. }
      destruct Hex as [t [Ht Htbad]].
      pose proof Hof as [Hond [Hov _]].
      pose proof (forest_remove__kruskal_transition n roads other t Hof) as Hrestforest.
      pose proof (remove_nodup_length__kruskal_transition other t Hond) as [Hrnd Hrlen]. specialize (Hrlen Ht).
      set (cost_t := Z.max 0 (RoadW (Znth t roads (0,0,0))-k)).
      assert (Hrestsum : SelectedExcess k roads (remove Z.eq_dec t other) (other_excess-cost_t)).
      { unfold SelectedExcess in *.
        rewrite selected_sum_list__kruskal_transition in Hothersum by assumption.
        rewrite selected_sum_list__kruskal_transition; [|exact Hrnd|intros j Hj; apply in_remove in Hj; apply Hov; tauto].
        pose proof (fold_perm__kruskal_transition other (t::remove Z.eq_dec t other)
          (fun q => Z.max 0 (RoadW (Znth q roads (0,0,0))-k))
          (remove_permutation__kruskal_transition other t Hond Ht)) as Hfold.
        cbn [fold_right] in Hfold. unfold cost_t. lia. }
      pose proof (Hopt (remove Z.eq_dec t other) (other_excess-cost_t) Hrestforest ltac:(lia) Hrestsum) as Hbound.
      pose proof (next_edge_cheapest__kruskal_transition n k roads sorted order i selected used excess t Hstate Hi (Hov t Ht) Htbad) as Hcheap.
      assert (Hcost : Z.max 0 (RoadW (Znth i sorted (0,0,0))-k)<=cost_t).
      { unfold cost_t. apply Z.max_le_compat_l. lia. }
      lia.
Qed.
Lemma card_enum__final_result {A} (P : A -> Prop) {fin : Finite P} :
  set_card P = Z.of_nat (List.length (@enum A P fin)).
Proof.
  unfold set_card, Sum.sum. induction (@enum A P fin) as [|a l IH].
  - reflexivity.
  - change (1 + fold_right (fun _ acc => 1 + acc) 0 l = Z.of_nat (S (List.length l))). rewrite Nat2Z.inj_succ. lia.
Qed.
Lemma nsteps_mono__final_result {A} (R S : A -> A -> Prop) n :
  (forall x y, R x y -> S x y) ->
  forall x y, nsteps R n x y -> nsteps S n x y.
Proof.
  intro Hsub. induction n as [|n IH]; intros x y Hp.
  - exact Hp.
  - destruct Hp as [z [Hz Hp]]. exists z. split; [apply Hsub, Hz|apply IH, Hp].
Qed.
Lemma selected_full_tree__final_result n roads selected :
  ExtendableRoadForest n roads selected ->
  Zlength selected = n - 1 -> RoadTree n roads (ChosenRoad selected).
Proof.
  intros [Hnd [Hb [tree [Ht Hi]]]] Hlen.
  destruct Ht as [Htb [Htc Hconn]].
  set (E := @enum Z (fun i => 0 <= i < Zlength roads /\ tree i) _).
  assert (HE : forall i, In i E <-> tree i).
  { intros i. unfold E. rewrite <- enum_ok. split; [tauto|].
    intro H; split; auto. }
  assert (Hincl : incl selected E).
  { intros i H. apply HE, Hi, H. }
  assert (Hrev : incl E selected).
  { apply NoDup_length_incl; auto.
    rewrite card_enum__final_result in Htc.
    rewrite Zlength_correct in Hlen. unfold E. lia. }
  assert (Hsame : forall i, tree i <-> ChosenRoad selected i).
  { intros i. unfold ChosenRoad. split; [intro H; apply Hrev, HE, H|apply Hi]. }
  unfold RoadTree. split; [exact Hb|]. split.
  - rewrite card_enum__final_result.
    rewrite Zlength_correct in Hlen. rewrite <- Hlen. f_equal.
    symmetry. apply Permutation_length. apply NoDup_Permutation; [exact Hnd| |].
    + apply enum_nodup.
    + intro x. rewrite <- enum_ok. unfold ChosenRoad. split; [intro H; split; auto|tauto].
  - intros v Hv. destruct (Hconn v Hv) as [steps Hp]. exists steps.
    eapply nsteps_mono__final_result; [|exact Hp].
    intros x y [j [Hj Hrest]]. exists j. split; [apply Hsame, Hj|exact Hrest].
Qed.
Lemma excess_cost_pointwise__final_result w k new :
  new <= k -> Z.max 0 (w - k) <= Z.abs (new - w).
Proof.
  intro H. apply Z.max_lub; [apply Z.abs_nonneg|].
  destruct (Z_le_gt_dec 0 (new-w)); [rewrite Z.abs_eq by lia|rewrite Z.abs_neq by lia]; lia.
Qed.
Lemma reform_cost_lower_excess__final_result k roads chosen weights cost :
  ReformCost k roads chosen weights cost ->
  Sum.sum (fun i => 0 <= i < Zlength roads /\ chosen i)
    (fun i => Z.max 0 (RoadW (Znth i roads (0,0,0)) - k)) <= cost.
Proof.
  intros [_ [Hw ->]]. apply sum_le. intros i [_ Hi].
  specialize (Hw i Hi). unfold RoadW.
  destruct (Znth i roads (0,0,0)) as [[u v] w].
  apply excess_cost_pointwise__final_result, Hw.
Qed.
Lemma step_symmetric__final_result roads chosen x y :
  SelectedRoadStep roads chosen x y -> SelectedRoadStep roads chosen y x.
Proof.
  intros [i [Hi [Hb He]]]. exists i. split; [exact Hi|]. split; [exact Hb|].
  destruct (Znth i roads (0,0,0)) as [[u v] w]. tauto.
Qed.
Lemma nsteps_append__final_result {A} (R : A -> A -> Prop) n m x y z :
  nsteps R n x y -> nsteps R m y z -> nsteps R (n+m)%nat x z.
Proof.
  revert x. induction n as [|n IH]; intros x Hxy Hyz.
  - change (x = y) in Hxy. subst; exact Hyz.
  - destruct Hxy as [w [Hxw Hwy]]. exists w. split; [exact Hxw|].
    eapply IH; eauto.
Qed.
Lemma closure_equiv__final_result {A} (R : A -> A -> Prop) x y :
  clos_refl_trans R x y <-> Relation_Operators.clos_refl_trans A R x y.
Proof.
  split.
  - intros [n Hp]. revert x Hp. induction n as [|n IH]; intros x Hp.
    + change (x = y) in Hp. subst; apply rt_refl.
    + destruct Hp as [z [Hxz Hzy]]. eapply Relation_Operators.rt_trans; [apply rt_step; exact Hxz|].
      apply IH, Hzy.
  - intro Hp. induction Hp.
    + exists 1%nat, y. split; [exact H|reflexivity].
    + exists 0%nat. reflexivity.
    + destruct IHHp1 as [n Hn], IHHp2 as [m Hm].
      exists (n+m)%nat. eapply nsteps_append__final_result; eauto.
Qed.
Lemma path_symmetric__final_result roads chosen x y :
  clos_refl_trans (SelectedRoadStep roads chosen) x y ->
  clos_refl_trans (SelectedRoadStep roads chosen) y x.
Proof.
  rewrite !closure_equiv__final_result.
  intro Hp. induction Hp.
  - apply rt_step, step_symmetric__final_result; auto.
  - apply rt_refl.
  - eapply Relation_Operators.rt_trans; eauto.
Qed.
Lemma path_mono__final_result roads (P Q : Z -> Prop) x y :
  (forall i, P i -> Q i) ->
  clos_refl_trans (SelectedRoadStep roads P) x y ->
  clos_refl_trans (SelectedRoadStep roads Q) x y.
Proof.
  intros Hsub [n Hp]. exists n. eapply nsteps_mono__final_result; [|exact Hp].
  intros u v [i [Hi Hrest]]. exists i; auto.
Qed.
Lemma path_boundary__final_result {A} (R : A -> A -> Prop)
    (inside : A -> Prop) x y :
  clos_refl_trans R x y -> inside x -> ~ inside y ->
  exists u v, inside u /\ ~ inside v /\ R u v.
Proof.
  rewrite closure_equiv__final_result.
  intro Hp. induction Hp; intros Hx Hy.
  - exists x, y; auto.
  - contradiction.
  - destruct (prop_dec (inside y)) as [Hin|Hout]; eauto.
Qed.
Lemma selected_card__final_result (roads : list (Z*Z*Z)) (selected : list Z) :
  NoDup selected ->
  (forall i, In i selected -> 0 <= i < Zlength roads) ->
  set_card (fun i => 0 <= i < Zlength roads /\ In i selected) = Zlength selected.
Proof.
  intros Hnd Hb. rewrite card_enum__final_result, (Zlength_correct selected). f_equal.
  symmetry. apply Permutation_length, NoDup_Permutation; [exact Hnd|apply enum_nodup|].
  intro i. rewrite <- enum_ok. split; [intro Hi; split; auto|tauto].
Qed.
Lemma road_step_endpoints__final_result n k roads chosen x y :
  Pre n k roads -> SelectedRoadStep roads chosen x y ->
  1 <= x <= n /\ 1 <= y <= n.
Proof.
  intros [_ [_ [_ [Hroads _]]]] [i [Hi [Hb He]]].
  rewrite Forall_forall in Hroads.
  specialize (Hroads (Znth i roads (0,0,0))).
  assert (Hin : In (Znth i roads (0,0,0)) roads).
  { apply Znth_In_Zlength; lia. }
  specialize (Hroads Hin).
  destruct (Znth i roads (0,0,0)) as [[u v] w].
  destruct He as [[-> ->]|[-> ->]]; tauto.
Qed.
Lemma range_length__final_result low high :
  Zlength (Zrange low high) = Z.max 0 (high-low).
Proof.
  unfold Zrange. assert (Hlen : forall m lo, List.length (Zrange_aux lo m) = m).
  { induction m; intros lo; simpl; auto. }
  rewrite Zlength_correct, Hlen. destruct (Z_le_gt_dec 0 (high-low)).
  - rewrite Z2Nat.id by lia. rewrite Z.max_r by lia. reflexivity.
  - replace (Z.to_nat (high-low)) with 0%nat by lia. simpl. rewrite Z.max_l by lia. reflexivity.
Qed.
Lemma visited_bound__final_result n visited :
  NoDup visited -> (forall v, In v visited -> 1 <= v <= n) ->
  Zlength visited <= Z.max 0 n.
Proof.
  intros Hnd Hb.
  assert (Hincl : incl visited (Zrange 1 (n+1))).
  { intros v Hv. apply In_Zrange. specialize (Hb v Hv). lia. }
  pose proof (NoDup_incl_length Hnd Hincl).
  apply Nat2Z.inj_le in H. rewrite <- !Zlength_correct in H.
  pose proof (range_length__final_result 1 (n+1)). lia.
Qed.
Lemma spanning_grow__final_result n k roads allowed root :
  Pre n k roads ->
  (forall v, 1 <= v <= n -> clos_refl_trans (SelectedRoadStep roads allowed) root v) ->
  forall fuel visited selected,
  NoDup visited -> (forall v, In v visited -> 1 <= v <= n) -> In root visited ->
  Zlength visited + Z.of_nat fuel = n ->
  NoDup selected -> (forall i, In i selected -> 0 <= i < Zlength roads /\ allowed i) ->
  Zlength selected = Zlength visited - 1 ->
  (forall i, In i selected ->
    In (RoadU (Znth i roads (0,0,0))) visited /\ In (RoadV (Znth i roads (0,0,0))) visited) ->
  (forall v, In v visited -> RoadConnected roads selected root v) ->
  exists result, NoDup result /\ incl selected result /\
    (forall i, In i result -> 0 <= i < Zlength roads /\ allowed i) /\
    Zlength result = n-1 /\
    forall v, 1 <= v <= n -> RoadConnected roads result root v.
Proof.
  intros Hpre Hconnected fuel. induction fuel as [|fuel IH];
  intros visited selected Hndv Hvb Hr Hfuel Hnds Hsb Hlen Hep Hpaths.
  - exists selected. split; [exact Hnds|]. split; [unfold incl; auto|].
    split; [exact Hsb|]. split; [simpl in Hfuel; lia|].
    intros v Hv. apply Hpaths.
      assert (Hincl : incl visited (Zrange 1 (n+1))).
      { intros x Hx. apply In_Zrange. specialize (Hvb x Hx); lia. }
      assert (Hrev : incl (Zrange 1 (n+1)) visited).
      { apply NoDup_length_incl; auto.
        pose proof (range_length__final_result 1 (n+1)).
        rewrite Zlength_correct in Hfuel, H. simpl in Hfuel.
        destruct Hpre as [[Hn _] _]. lia. }
      apply Hrev, In_Zrange. lia.
  - assert (Hmissing : exists v, 1 <= v <= n /\ ~ In v visited).
    { destruct (prop_dec (exists v, 1 <= v <= n /\ ~ In v visited)); auto.
      exfalso.
      assert (Hincl : incl (Zrange 1 (n+1)) visited).
      { intros x Hx. apply In_Zrange in Hx.
        destruct (prop_dec (In x visited)); auto.
        exfalso; apply n0; exists x; split; [lia|auto]. }
      pose proof (NoDup_incl_length (NoDup_Zrange 1 (n+1)) Hincl).
      pose proof (range_length__final_result 1 (n+1)).
      rewrite !Zlength_correct in *. rewrite Nat2Z.inj_succ in Hfuel.
      destruct Hpre as [[Hn _] _]. lia. }
    destruct Hmissing as [v [Hv Hnot]].
    destruct (path_boundary__final_result (SelectedRoadStep roads allowed) (fun z => In z visited) root v (Hconnected v Hv) Hr Hnot)
      as [x [y [Hx [Hy Hstep]]]].
    pose proof (road_step_endpoints__final_result n k roads allowed x y Hpre Hstep) as [_ Hyb].
    destruct Hstep as [edge [Ha [Heb Hend]]].
    assert (Hnew : ~ In edge selected).
    { intro Hin. destruct (Hep edge Hin) as [Hu Hw].
      destruct (Znth edge roads (0,0,0)) as [[u w] weight].
      unfold RoadU, RoadV in Hu, Hw.
      destruct Hend as [[-> ->]|[-> ->]]; contradiction. }
    assert (Hstep' : SelectedRoadStep roads (ChosenRoad (edge::selected)) x y).
    { exists edge. split; [left; reflexivity|]. auto. }
    assert (Hpaths' : forall v, In v (y::visited) -> RoadConnected roads (edge::selected) root v).
    { intros z [->|Hz].
      - unfold RoadConnected. apply closure_equiv__final_result.
        eapply Relation_Operators.rt_trans.
        + apply closure_equiv__final_result.
          eapply path_mono__final_result; [|apply Hpaths, Hx].
          intros j Hj. right; exact Hj.
        + apply rt_step, Hstep'.
      - eapply path_mono__final_result; [|apply Hpaths, Hz].
        intros j Hj. right; exact Hj. }
    destruct (IH (y::visited) (edge::selected)) as [result [Hndr [Hinc [Hbr [Hlr Hcr]]]]].
    + constructor; assumption.
    + intros z [->|Hz]; auto.
    + right; exact Hr.
    + rewrite Zlength_cons, Nat2Z.inj_succ in *; lia.
    + constructor; assumption.
    + intros j [<-|Hj]; auto.
    + rewrite !Zlength_cons; lia.
    + intros j [<-|Hj].
      * destruct (Znth edge roads (0,0,0)) as [[u w] weight].
        unfold RoadU, RoadV. destruct Hend as [[-> ->]|[-> ->]]; simpl; tauto.
      * destruct (Hep j Hj); split; right; auto.
    + exact Hpaths'.
    + exists result. split; [exact Hndr|]. split.
      * intros j Hj. apply Hinc. right; exact Hj.
      * split; [exact Hbr|]. auto.
Qed.
Lemma connected_spanning__final_result n k roads allowed :
  Pre n k roads ->
  (forall v, 1 <= v <= n -> clos_refl_trans (SelectedRoadStep roads allowed) 1 v) ->
  exists result, NoDup result /\
    (forall i, In i result -> 0 <= i < Zlength roads /\ allowed i) /\
    Zlength result = n-1 /\ RoadTree n roads (ChosenRoad result).
Proof.
  intros Hpre Hconn. pose proof Hpre as [[Hn Hn'] _].
  destruct (spanning_grow__final_result n k roads allowed 1 Hpre Hconn
    (Z.to_nat (n-1)) [1] []) as [result [Hnd [_ [Hb [Hl Hc]]]]].
  - constructor; [simpl; intuition congruence|constructor].
  - intros v [<-|[]]; lia.
  - left; reflexivity.
  - rewrite Zlength_cons, Zlength_nil, Z2Nat.id by lia. lia.
  - constructor.
  - intros i [].
  - rewrite Zlength_cons, Zlength_nil. lia.
  - intros i [].
  - intros v [<-|[]]. unfold RoadConnected. exists 0%nat. reflexivity.
  - exists result. split; [exact Hnd|]. split; [exact Hb|]. split; [exact Hl|].
    unfold RoadTree. split; [intros i Hi; apply Hb, Hi|]. split.
    + unfold ChosenRoad. rewrite selected_card__final_result; auto.
      intros i Hi. apply Hb, Hi.
    + exact Hc.
Qed.
Lemma sum_same__final_result {A} (P Q : A -> Prop) {FP : Finite P} {FQ : Finite Q} f :
  (forall x, P x <-> Q x) -> @Sum.sum A P FP f = @Sum.sum A Q FQ f.
Proof.
  intro Heq. unfold Sum.sum.
  assert (Hp : Permutation (@enum A P FP) (@enum A Q FQ)).
  { apply NoDup_Permutation; [apply enum_nodup|apply enum_nodup|].
    intro x. rewrite <- !enum_ok. apply Heq. }
  induction Hp; simpl; lia.
Qed.
Lemma tree_as_list__final_result n roads chosen :
  RoadTree n roads chosen ->
  exists selected, ExtendableRoadForest n roads selected /\
    Zlength selected = n-1 /\ (forall i, In i selected <-> chosen i).
Proof.
  intros Htree. destruct Htree as [Hb [Hcard Hconn]].
  exists (@enum Z (fun i => 0 <= i < Zlength roads /\ chosen i) _).
  assert (Hmem : forall i,
    In i (@enum Z (fun i => 0 <= i < Zlength roads /\ chosen i) _) <-> chosen i).
  { intros i. rewrite <- enum_ok. split; [tauto|intro Hi; split; auto]. }
  split.
  - split; [apply enum_nodup|]. split.
    + intros i Hi. apply Hb, Hmem, Hi.
    + exists chosen. split; [unfold RoadTree; auto|]. intros i Hi. apply Hmem, Hi.
  - split; [|exact Hmem]. rewrite Zlength_correct.
    rewrite card_enum__final_result in Hcard. exact Hcard.
Qed.
Lemma minimum_tree_excess__final_result n k roads selected excess chosen :
  MinimumExcessForest n k roads selected (n-1) excess ->
  RoadTree n roads chosen ->
  excess <= Sum.sum (fun i => 0 <= i < Zlength roads /\ chosen i)
    (fun i => Z.max 0 (RoadW (Znth i roads (0,0,0)) - k)).
Proof.
  intros [_ [_ [_ Hmin]]] Htree.
  destruct (tree_as_list__final_result n roads chosen Htree) as [other [Hother [Hlen Hmem]]].
  eapply Hmin; [exact Hother|exact Hlen|].
  unfold SelectedExcess. apply sum_same__final_result. intro i. rewrite Hmem. tauto.
Qed.
Lemma order_coverage__final_result roads sorted raw order edge :
  RoadSortResult roads sorted raw order -> 0 <= edge < Zlength roads ->
  exists j, 0 <= j < Zlength roads /\ Znth j order 0 = edge.
Proof.
  intros [_ [Hlen [Hperm _]]] Hb.
  assert (Hin : In edge order).
  { eapply Permutation_in; [apply Permutation_sym; exact Hperm|]. apply in_map_iff.
    exists (Z.to_nat edge). split; [rewrite Z2Nat.id; lia|].
    apply in_seq. split; [lia|]. simpl. apply Z2Nat.inj_lt; lia. }
  destruct (In_nth order edge 0 Hin) as [j [Hj Heq]].
  exists (Z.of_nat j). split.
  - rewrite Zlength_correct in Hlen. lia.
  - unfold Znth. rewrite Nat2Z.id. exact Heq.
Qed.
Lemma prefix_complete__final_result n k roads sorted order selected used excess :
  Pre n k roads ->
  KruskalPrefixState n k roads sorted order (Zlength roads) selected used excess ->
  used <= n-1 -> used = n-1.
Proof.
  intros Hpre [[raw Hsort] [_ [Hprefix Hmin]]] Hbound.
  pose proof Hmin as [[Hnd [Hrange _]] [Hlen _]].
  assert (Hedges : forall i, 0 <= i < Zlength roads ->
    EdgeEndpointsConnected roads selected i).
  { intros i Hi.
    destruct (order_coverage__final_result roads sorted raw order i Hsort Hi) as [j [Hj Heq]].
    specialize (Hprefix j Hj). rewrite Heq in Hprefix.
    destruct Hprefix as [Hin|Hconn]; [|exact Hconn].
    unfold EdgeEndpointsConnected, RoadConnected. apply closure_equiv__final_result, rt_step.
    exists i. split; [exact Hin|]. split; [exact Hi|].
    destruct (Znth i roads (0,0,0)) as [[u v] w]; simpl; auto. }
  assert (Hconn : forall v, 1 <= v <= n -> RoadConnected roads selected 1 v).
  { intros v Hv. destruct Hpre as [_ [_ [_ [_ [tree [_ [_ Htree]]]]]]].
    specialize (Htree v Hv). clear Hv. apply closure_equiv__final_result in Htree.
    clear Hsort Hprefix Hmin Hnd Hrange Hlen Hbound. induction Htree.
    - destruct H as [i [_ [Hi He]]]. specialize (Hedges i Hi).
      unfold EdgeEndpointsConnected in Hedges.
      destruct (Znth i roads (0,0,0)) as [[u v] w]. simpl in Hedges.
      destruct He as [[-> ->]|[-> ->]]; [exact Hedges|].
      apply path_symmetric__final_result, Hedges.
    - unfold RoadConnected. exists 0%nat. reflexivity.
    - apply closure_equiv__final_result. eapply Relation_Operators.rt_trans;
        apply closure_equiv__final_result; eauto. }
  destruct (connected_spanning__final_result n k roads (ChosenRoad selected) Hpre Hconn)
    as [result [Hndr [Hb [Hl _]]]].
  assert (Hincl : incl result selected).
  { intros i Hi. apply Hb, Hi. }
  pose proof (NoDup_incl_length Hndr Hincl).
  rewrite Zlength_correct in Hlen, Hl. lia.
Qed.
Lemma spanning_with_edge__final_result n k roads allowed edge :
  Pre n k roads ->
  (forall v, 1 <= v <= n -> clos_refl_trans (SelectedRoadStep roads allowed) 1 v) ->
  0 <= edge < Zlength roads -> allowed edge ->
  exists result, NoDup result /\ In edge result /\
    (forall i, In i result -> 0 <= i < Zlength roads /\ allowed i) /\
    Zlength result = n-1 /\ RoadTree n roads (ChosenRoad result).
Proof.
  intros Hpre Hconn Heb Ha.
  destruct (Znth edge roads (0,0,0)) as [[u v] w] eqn:He.
  assert (Huv : 1 <= u <= n /\ 1 <= v <= n /\ u <> v).
  { destruct Hpre as [_ [_ [_ [Hroads _]]]]. rewrite Forall_forall in Hroads.
    pose proof (Znth_In_Zlength roads (0,0,0) edge Heb) as Hin.
    rewrite He in Hin. specialize (Hroads (u,v,w) Hin). simpl in Hroads. tauto. }
  destruct Huv as [Hu [Hv Hneq]].
  assert (Hconn_u : forall z, 1 <= z <= n -> clos_refl_trans (SelectedRoadStep roads allowed) u z).
  { intros z Hz. apply closure_equiv__final_result.
    eapply Relation_Operators.rt_trans.
    - apply closure_equiv__final_result, path_symmetric__final_result, Hconn, Hu.
    - apply closure_equiv__final_result, Hconn, Hz. }
  destruct (spanning_grow__final_result n k roads allowed u Hpre Hconn_u
    (Z.to_nat (n-2)) [u;v] [edge]) as [result [Hnd [Hi [Hb [Hl Hc]]]]].
  - constructor; [simpl; intuition congruence|]. constructor; [simpl; intuition congruence|constructor].
  - intros z [<-|[<-|[]]]; auto.
  - left; reflexivity.
  - rewrite !Zlength_cons, Zlength_nil, Z2Nat.id; lia.
  - constructor; [simpl; intuition congruence|constructor].
  - intros j [<-|[]]; auto.
  - rewrite !Zlength_cons, Zlength_nil. lia.
  - intros j [<-|[]]. rewrite He. simpl. auto.
  - intros z [<-|[<-|[]]].
    + unfold RoadConnected. exists 0%nat; reflexivity.
    + unfold RoadConnected. apply closure_equiv__final_result, rt_step.
      exists edge. split; [left; reflexivity|]. split; [exact Heb|]. rewrite He. auto.
  - exists result. split; [exact Hnd|]. split; [apply Hi; left; reflexivity|].
    split; [exact Hb|]. split; [exact Hl|]. unfold RoadTree.
    split; [intros i Hi'; apply Hb, Hi'|]. split.
    + unfold ChosenRoad. rewrite selected_card__final_result; auto. intros i Hi'; apply Hb, Hi'.
    + intros z Hz. apply closure_equiv__final_result.
      eapply Relation_Operators.rt_trans.
      * apply closure_equiv__final_result, path_symmetric__final_result, Hc. lia.
      * apply closure_equiv__final_result, Hc, Hz.
Qed.
Lemma sum_member_bound__final_result {A} (P : A -> Prop) {FP : Finite P} f x :
  (forall y, P y -> 0 <= f y) -> P x -> f x <= @Sum.sum A P FP f.
Proof.
  intros Hnonneg Hx. apply (proj1 (enum_ok x)) in Hx.
  assert (Hnn : Forall (fun y => 0 <= f y) (@enum A P FP)).
  { apply Forall_forall. intros y Hy. apply Hnonneg, enum_ok, Hy. }
  unfold Sum.sum. revert Hx Hnn.
  induction (@enum A P FP) as [|a l IH]; intros Hx Hnn; [contradiction|].
  inversion Hnn; subst. simpl. destruct Hx as [<-|Hx].
  - assert (Hsum : 0 <= fold_right (fun x acc => f x + acc) 0 l).
    { clear IH Hnn. induction H2; simpl; lia. } lia.
  - specialize (IH Hx H2). lia.
Qed.
Lemma abs_sub__final_result a b : Z.abs (a-b) = Z.abs (b-a).
Proof. replace (a-b) with (-(b-a)) by lia. apply Z.abs_opp. Qed.
Lemma closest_lower_cost__final_result n k roads closest chosen weights cost :
  Pre n k roads -> ClosestRoadPrefix k roads (Zlength roads) closest ->
  RoadTree n roads chosen -> ReformCost k roads chosen weights cost -> closest <= cost.
Proof.
  intros [[Hn _] [_ [Hm _]]] Hclose [Hb _] [Hex [Hw Hcost]].
  destruct Hclose as [[Hz _]|[_ [i [[Hi Hmin] Hvalue]]]]; [lia|].
  destruct Hex as [edge [Hedge Heq]].
  specialize (Hmin edge (Hb edge Hedge)). simpl in Hmin.
  rewrite Hvalue in Hmin.
  assert (Hterm : Z.abs (RoadW (Znth edge roads (0,0,0))-k) <= cost).
  { rewrite Hcost. unfold RoadW.
    pose proof (sum_member_bound__final_result
      (fun j => 0 <= j < Zlength roads /\ chosen j)
      (fun j => Z.abs (weights j - let '(_,_,w) := Znth j roads (0,0,0) in w)) edge
      ltac:(intros; apply Z.abs_nonneg) ltac:(split; auto)) as Hsum.
    cbn beta in Hsum. rewrite Heq in Hsum. rewrite abs_sub__final_result. exact Hsum. }
  lia.
Qed.
Lemma cap_cost__final_result w k :
  Z.abs (Z.min w k - w) = Z.max 0 (w-k).
Proof.
  destruct (Z_le_gt_dec w k).
  - rewrite Z.min_l by lia. rewrite Z.max_l by lia. replace (w-w) with 0 by lia. reflexivity.
  - rewrite Z.min_r by lia. rewrite Z.max_r by lia. rewrite Z.abs_neq by lia. lia.
Qed.
Lemma optimum_positive__final_result n k roads selected excess :
  MinimumExcessForest n k roads selected (n-1) excess ->
  0 < excess -> P059_1468J_road_reform_lib.Spec n k roads excess.
Proof.
  intros Hmin Hpos. pose proof Hmin as [Hforest [Hlen [Hsum _]]].
  pose proof (selected_full_tree__final_result n roads selected Hforest Hlen) as Htree.
  assert (Hlarge : exists i, In i selected /\ k < RoadW (Znth i roads (0,0,0))).
  { destruct (prop_dec (exists i, In i selected /\ k < RoadW (Znth i roads (0,0,0)))) as [Hyes|Hno]; auto.
    exfalso. assert (Hzero : excess = 0).
    { rewrite Hsum. transitivity (Sum.sum (fun i => 0 <= i < Zlength roads /\ In i selected) (fun _ => 0)).
      - apply Sum.sum_ext. intros i [_ Hi]. rewrite Z.max_l; [reflexivity|].
        destruct (Z_le_gt_dec (RoadW (Znth i roads (0,0,0))) k); [lia|].
        exfalso; apply Hno; exists i; split; [exact Hi|lia].
      - apply Sum.sum_zero. } lia. }
  unfold P059_1468J_road_reform_lib.Spec, min_value_of_subset, min_object_of_subset.
  exists ((ChosenRoad selected, fun i => Z.min (RoadW (Znth i roads (0,0,0))) k), excess).
  split; [split|reflexivity].
  - split; [exact Htree|]. unfold ReformCost; simpl. split.
    + destruct Hlarge as [i [Hi Hw]]. exists i. split; [exact Hi|]. apply Z.min_r; lia.
    + split; [intros; apply Z.le_min_r|]. rewrite Hsum.
      apply Sum.sum_ext. intros i Hi. unfold RoadW.
      destruct (Znth i roads (0,0,0)) as [[u v] w]. symmetry; apply cap_cost__final_result.
  - intros [[other weights] cost] [Ht Hcost]. simpl in *.
    eapply Z.le_trans; [eapply minimum_tree_excess__final_result; eauto|].
    eapply reform_cost_lower_excess__final_result; eauto.
Qed.
Lemma sum_single__final_result (P : Z -> Prop) {FP : Finite P} edge value :
  P edge -> @Sum.sum Z P FP (fun i => if Z.eq_dec i edge then value else 0) = value.
Proof.
  intro He. pose proof (enum_nodup (P:=P)) as Hnd.
  apply (proj1 (enum_ok edge)) in He. unfold Sum.sum.
  revert He Hnd. induction (@enum Z P FP) as [|a l IH]; intros He Hnd; [contradiction|].
  inversion Hnd as [|? ? Hnot Htail]; subst. simpl.
  destruct (Z.eq_dec a edge) as [->|Hne].
  - assert (Hz : fold_right (fun i acc => (if Z.eq_dec i edge then value else 0) + acc) 0 l = 0).
    { clear IH Hnd Htail He. induction l as [|b l IH]; simpl; auto.
      destruct (Z.eq_dec b edge) as [->|Hne]; [exfalso; apply Hnot; left; auto|].
      rewrite IH; [lia|]. intro H; apply Hnot; right; exact H. }
    lia.
  - rewrite IH; auto. destruct He; [congruence|auto].
Qed.
Lemma optimum_zero__final_result n k roads selected closest :
  Pre n k roads -> ClosestRoadPrefix k roads (Zlength roads) closest ->
  MinimumExcessForest n k roads selected (n-1) 0 -> P059_1468J_road_reform_lib.Spec n k roads closest.
Proof.
  intros Hpre Hclose Hmin.
  pose proof Hmin as [Hforest [Hlen [Hsum _]]].
  pose proof (selected_full_tree__final_result n roads selected Hforest Hlen) as Htree.
  assert (Hcheap : forall i, In i selected -> RoadW (Znth i roads (0,0,0)) <= k).
  { intros i Hi. destruct Hforest as [_ [Hb _]].
    pose proof (Sum.sum_nonneg_eq_zero_elim
      (fun j => 0 <= j < Zlength roads /\ In j selected)
      (fun j => Z.max 0 (RoadW (Znth j roads (0,0,0))-k))
      ltac:(intros; apply Z.le_max_l) (eq_sym Hsum) i ltac:(split; auto)) as Hz.
    pose proof (Z.le_max_r 0 (RoadW (Znth i roads (0,0,0))-k)). lia. }
  destruct Hclose as [[Hz _]|[_ [edge [[Heb Hbest] Hcost]]]].
  { destruct Hpre as [[Hn _] [_ [Hm _]]]. lia. }
  assert (Hconn : forall v, 1 <= v <= n ->
    clos_refl_trans (SelectedRoadStep roads (fun i => In i selected \/ i=edge)) 1 v).
  { intros v Hv. eapply path_mono__final_result; [|apply (proj2 (proj2 Htree)), Hv].
    intros i Hi. left; exact Hi. }
  destruct (spanning_with_edge__final_result n k roads (fun i => In i selected \/ i=edge)
    edge Hpre Hconn Heb (or_intror eq_refl)) as [result [Hnd [He [Hb [Hl Ht]]]]].
  set (weights := fun i => if Z.eq_dec i edge then k else RoadW (Znth i roads (0,0,0))).
  assert (Hreform : ReformCost k roads (ChosenRoad result) weights closest).
  { unfold ReformCost. split.
    - exists edge. split; [exact He|]. unfold weights. destruct (Z.eq_dec edge edge); congruence.
    - split.
      + intros i Hi. unfold weights. destruct (Z.eq_dec i edge); [lia|].
        destruct (Hb i Hi) as [_ [Hs|Heq]]; [apply Hcheap, Hs|contradiction].
      + transitivity (Sum.sum (fun i => 0 <= i < Zlength roads /\ In i result)
          (fun i => if Z.eq_dec i edge then closest else 0)).
        * symmetry. apply sum_single__final_result. split; auto.
        * apply Sum.sum_ext. intros i Hi. unfold weights, RoadW in *.
          destruct (Z.eq_dec i edge) as [->|Hne].
          -- rewrite <- Hcost, abs_sub__final_result. reflexivity.
          -- destruct (Znth i roads (0,0,0)) as [[u v] w]. replace (w-w) with 0 by lia. reflexivity. }
  unfold P059_1468J_road_reform_lib.Spec, min_value_of_subset, min_object_of_subset.
  exists ((ChosenRoad result, weights),closest). split; [split|reflexivity].
  - split; assumption.
  - intros [[other ws] cost] [Hot Hrc]. simpl in *.
    eapply closest_lower_cost__final_result; eauto.
    right. split; [destruct Hpre as [[Hn _] [_ [Hm _]]]; lia|].
    exists edge. split; [split; eauto|exact Hcost].
Qed.
Lemma reform_optimum__final_result n k roads selected excess closest :
  Pre n k roads -> ClosestRoadPrefix k roads (Zlength roads) closest ->
  MinimumExcessForest n k roads selected (n-1) excess ->
  0 <= excess ->
  (excess <> 0 -> P059_1468J_road_reform_lib.Spec n k roads excess) /\
  (excess = 0 -> P059_1468J_road_reform_lib.Spec n k roads closest).
Proof.
  intros Hp Hc Hm Hnonneg. split.
  - intro Hne. eapply optimum_positive__final_result; eauto; lia.
  - intro Hz. subst excess. eapply optimum_zero__final_result; eauto.
Qed.
Lemma length_update__find_paths : forall (p:list Z) x v,
 Zlength (replace_Znth x v p) = Zlength p.
Proof.
 intros. unfold replace_Znth. rewrite !Zlength_correct.
 f_equal. generalize (Z.to_nat x). induction p; intros [|i]; simpl; auto.
Qed.
Lemma reach_refl__find_paths : forall (R:Z->Z->Prop) x,
 clos_refl_trans R x x.
Proof. intros. exists O. reflexivity. Qed.
Lemma reach_step__find_paths : forall (R:Z->Z->Prop) x y,
 R x y -> clos_refl_trans R x y.
Proof. intros. exists (S O). exists y. split; auto. reflexivity. Qed.
Lemma reach_trans__find_paths : forall (R:Z->Z->Prop) x y z,
 clos_refl_trans R x y -> clos_refl_trans R y z -> clos_refl_trans R x z.
Proof. intros. eapply rt2_trans_ins; eauto. Qed.
Lemma parent_next__find_paths : forall p x r,
 ParentRoot p x r -> x <> r -> ParentRoot p (Znth x p 0) r.
Proof.
 intros p x r (Hx & Hr & [k Hk] & Hfix) Hne.
 destruct k; simpl in Hk.
 - change (x=r) in Hk. contradiction.
 - destruct Hk as [y [[Hy [Hxy Ey]] Htail]]. subst y.
   assert (Hb: 0 <= Znth x p 0 < Zlength p).
   { destruct k; simpl in Htail.
     - change (Znth x p 0 = r) in Htail. rewrite Htail; exact Hr.
     - destruct Htail as [z [[Hb _] _]]. exact Hb. }
   unfold ParentRoot. split; [exact Hb|]. split; [exact Hr|]. split; [exists k; exact Htail|exact Hfix].
Qed.
Lemma fixed_reach__find_paths : forall p x r,
 Znth x p 0 = x -> clos_refl_trans (ParentStep p) x r -> x=r.
Proof.
 intros p x r E [k H]. destruct k; simpl in H.
 - exact H.
 - destruct H as [y [[_ [Hne Ey]] _]]. congruence.
Qed.
Lemma roots_unique__find_paths : forall p x r s,
 ParentRoot p x r -> ParentRoot p x s -> r=s.
Proof.
 intros p x r s (Hx & Hr & [k Hk] & Er).
 revert x Hx Hk. induction k; intros x Hx Hk Hs; simpl in Hk.
 - change (x=r) in Hk. subst x.
   destruct Hs as [_ [_ [Hs _]]]. eapply fixed_reach__find_paths; eauto.
 - destruct Hk as [y [[Hb [Hne Ey]] Htail]]. subst y.
   assert (Hxs:x<>s).
   { intro E; subst s. destruct Hs as [_ [_ [_ E]]]. congruence. }
   pose proof (parent_next__find_paths p x s Hs Hxs) as Hnext.
   apply IHk with (x:=Znth x p 0); auto. exact (proj1 Hnext).
Qed.
Lemma halving_forward__find_paths : forall p x a r,
 0 <= x < Zlength p -> Znth x p 0 <> x ->
 ParentRoot p a r ->
 ParentRoot (replace_Znth x (Znth (Znth x p 0) p 0) p) a r.
Proof.
 intros p x a r Hx Hnon (Ha & Hr & [k Hk] & Er).
 set (q:=replace_Znth x (Znth (Znth x p 0) p 0) p).
 assert (El: Zlength q=Zlength p) by (unfold q; apply length_update__find_paths).
 assert (Efix: Znth r q 0=r).
 { unfold q. rewrite Znth_replace_Znth_Diff; auto; congruence. }
 unfold ParentRoot. split; [lia|]. split; [lia|]. split; [|exact Efix].
 revert a Ha Hk. induction k using lt_wf_ind; intros a Ha Hk.
 destruct k as [|k]; simpl in Hk.
 - change (a=r) in Hk. subst. apply reach_refl__find_paths.
 - destruct Hk as [b [[Hb [Hne Eb]] Htail]]. subst b.
   destruct (Z.eq_dec a x) as [Eax|Eax].
   + subst a. destruct k as [|k].
     * change (Znth x p 0=r) in Htail.
       rewrite Htail in *. eapply reach_step__find_paths.
       unfold ParentStep. repeat split; try lia.
       unfold q. rewrite Znth_replace_Znth_Same by exact Hx. now rewrite Htail, Er.
     * simpl in Htail. destruct Htail as [c [[Hc [Hnc Ec]] Hrest]]. subst c.
       assert (Hgc:0 <= Znth (Znth x p 0) p 0 < Zlength p).
       { destruct k; simpl in Hrest.
         - change (Znth (Znth x p 0) p 0=r) in Hrest. rewrite Hrest; exact Hr.
         - destruct Hrest as [d [[Hd _] _]]. exact Hd. }
       pose proof (H k ltac:(lia) _ Hgc Hrest) as Hreach.
       destruct (Z.eq_dec x (Znth (Znth x p 0) p 0)) as [E|E].
       -- rewrite E. exact Hreach.
       -- eapply reach_trans__find_paths; [|exact Hreach].
          apply reach_step__find_paths. unfold ParentStep.
          repeat split; try lia. unfold q.
          rewrite Znth_replace_Znth_Same by exact Hx. reflexivity.
   + assert (Hbc:0 <= Znth a p 0 < Zlength p).
     { destruct k; simpl in Htail.
       - change (Znth a p 0=r) in Htail. rewrite Htail; exact Hr.
       - destruct Htail as [d [[Hd _] _]]. exact Hd. }
     eapply reach_trans__find_paths with (y:=Znth a p 0).
     * apply reach_step__find_paths. unfold ParentStep. repeat split; try lia.
       unfold q. rewrite Znth_replace_Znth_Diff by lia. reflexivity.
     * apply (H k ltac:(lia) _ Hbc Htail).
Qed.
Lemma halving_preserves_roots__find_paths : forall n roads chosen p x,
 DSUState n roads chosen p -> 0 <= x < n -> Znth x p 0<>x ->
 DSUState n roads chosen (replace_Znth x (Znth (Znth x p 0) p 0) p).
Proof.
 intros n roads chosen p x (El & Hnd & Hi & Hex & Hconn) Hx Hnon.
 set (q:=replace_Znth x (Znth (Znth x p 0) p 0) p).
 assert (F:forall a r, ParentRoot p a r -> ParentRoot q a r).
 { intros. unfold q. eapply halving_forward__find_paths; eauto; lia. }
 assert (B:forall a r, 0<=a<n -> ParentRoot q a r -> ParentRoot p a r).
 { intros a r Ha Har. destruct (Hex a Ha) as [s Hs].
   assert (s=r) by (eapply roots_unique__find_paths; [apply F; exact Hs|exact Har]).
   subst; exact Hs. }
 split; [unfold q; rewrite length_update__find_paths; auto|].
 split; auto. split; auto. split.
 - intros a Ha. destruct (Hex a Ha) as [r Hr]. exists r. auto.
 - intros a b Ha Hb. rewrite Hconn by auto. split.
   + intros [r [Hr Hs]]. exists r. auto.
   + intros [r [Hr Hs]]. exists r. split; eapply B; eauto.
Qed.
Lemma parent_edge_root__find_paths : forall p a r,
 ParentRoot p a r -> 0 <= Znth a p 0 < Zlength p ->
 ParentRoot p (Znth a p 0) r.
Proof.
 intros p a r H Hb. destruct (Z.eq_dec a r).
 - subst a. destruct H as [_ [_ [_ E]]]. rewrite E.
   rewrite E in Hb. unfold ParentRoot. split; [exact Hb|].
   split; [exact Hb|]. split; [apply reach_refl__find_paths|exact E].
 - eapply parent_next__find_paths; eauto.
Qed.
Lemma progress_halve__find_paths : forall n roads chosen p query x,
 FindProgress n roads chosen query x p -> 0<=x<n ->
 (forall i,0<=i<n -> 0<=Znth i p 0<n) -> Znth x p 0<>x ->
 FindProgress n roads chosen query
 (Znth x (replace_Znth x (Znth (Znth x p 0) p 0) p) 0)
 (replace_Znth x (Znth (Znth x p 0) p 0) p).
Proof.
 intros n roads chosen p query x [Hs Hq] Hx Hrange Hne.
 pose proof Hs as (El & Hnd & Hi & Hex & Hconn).
 pose proof (Hrange x Hx) as Hp. pose proof (Hrange _ Hp) as Hg.
 rewrite Znth_replace_Znth_Same by lia. unfold FindProgress. split.
 - eapply halving_preserves_roots__find_paths; eauto.
 - eapply reach_trans__find_paths; [exact Hq|].
   apply (proj2 (Hconn x (Znth (Znth x p 0) p 0) Hx Hg)).
   destruct (Hex x Hx) as [r Hr]. exists r. split; auto.
   apply parent_edge_root__find_paths; [|lia].
   apply parent_edge_root__find_paths; auto; lia.
Qed.
Lemma preserved_halve__find_paths : forall before p x,
 Zlength before=Zlength p ->
 DSURootsPreserved before p -> 0<=x<Zlength p -> Znth x p 0<>x ->
 DSURootsPreserved before (replace_Znth x (Znth (Znth x p 0) p 0) p).
Proof.
 intros before p x El Hpres Hx Hne r Hr Er.
 pose proof (Hpres r Hr Er) as E.
 rewrite Znth_replace_Znth_Diff; auto; try lia. congruence.
Qed.
Lemma closest_step__copy_minimum : forall k roads i c d,
  0 <= i -> ClosestRoadPrefix k roads i c ->
  d = Z.abs (RoadW (Znth i roads (0,0,0)) - k) ->
  d < 4611686018427387904 ->
  ClosestRoadPrefix k roads (i+1) (Z.min c d).
Proof.
 intros k roads i c d Hi Hc Hd Hb.
 unfold ClosestRoadPrefix in *.
 unfold min_value_of_subset, min_object_of_subset in *; unfold SetsEle.In in *; cbn in *.
 destruct Hc as [[-> ->]|[Hip [a [[Ha Hmin] Heq]]]].
 - right. split; [lia|]. exists 0. split; [split; [lia|intros b H; assert (b=0) by lia; subst; lia]|]. rewrite Z.min_r by lia. lia.
 - right. split; [lia|]. destruct (Z_le_dec c d).
   + rewrite Z.min_l by lia. exists a. split; [split; [lia|]|assumption].
     intros b H. destruct (Z_lt_dec b i); [specialize (Hmin b ltac:(lia)); lia|]. assert (b=i) by lia. subst. lia.
   + rewrite Z.min_r by lia. exists i. split; [split; [lia|]|lia].
     intros b H. destruct (Z_lt_dec b i); [specialize (Hmin b ltac:(lia)); lia|]. assert (b=i) by lia. subst. lia.
Qed.
Lemma road_bound__copy_minimum : forall n k roads i d,
 Pre n k roads -> 0 <= i < Zlength roads ->
 1 <= snd (Znth i roads d) <= 1000000000.
Proof.
 intros n k roads i d [_ [_ [_ [H _]]]] Hi.
 apply Forall_forall with (x:=Znth i roads d) in H.
 - destruct (Znth i roads d) as [[u v] w]. simpl in *. tauto.
 - unfold Znth. apply nth_In. rewrite Zlength_correct in Hi. lia.
Qed.
Lemma append_rec__copy_minimum : forall l base lo hi a,
 store_array_rec store_road_edge base lo hi l ** store_road_edge base hi a
 |-- store_array_rec store_road_edge base lo (hi+1) (l ++ [a]).
Proof.
 induction l; intros; simpl.
 - Intros. subst. simpl. split_pure_spatial; [cancel|split_pures; dump_pre_spatial; auto].
 - sep_apply (IHl base (lo+1) hi a0). cancel.
Qed.
Lemma edge_fold__copy_minimum : forall (base : addr) (i : Z) (road : Z*Z*Z),
let p := base+i*sizeof_front_end_type (FET_alias "anonymous struct 1") in
 (&((p) # "anonymous struct 1" ->ₛ "u") # Int |-> (fst (fst road)-1)) **
 (&((p) # "anonymous struct 1" ->ₛ "v") # Int |-> (snd (fst road)-1)) **
 (&((p) # "anonymous struct 1" ->ₛ "w") # Int64 |-> snd road)
 |-- store_road_edge base i road.
Proof. intros base i [[u v] w]. unfold store_road_edge, RoadU, RoadV, RoadW. simpl. cancel. Qed.
Lemma closest_nonnegative__copy_minimum : forall k roads i c,
 ClosestRoadPrefix k roads i c -> 0 <= c.
Proof.
 intros k roads i c H.
 unfold ClosestRoadPrefix, min_value_of_subset, min_object_of_subset in H.
 destruct H as [[? ->]|[? [a [[? ?] <-]]]]; [lia|apply Z.abs_nonneg].
Qed.
Lemma empty_path__initial_states : forall (R : Z -> Z -> Prop),
  (forall x y, ~ R x y) -> forall x y, clos_refl_trans R x y -> x = y.
Proof.
  intros R H x y [steps Hp]. revert x y Hp.
  induction steps; intros x y Hp; simpl in Hp.
  - exact Hp.
  - destruct Hp as [z [Hx Hz]]. exfalso. exact (H x z Hx).
Qed.
Lemma identity_dsu__initial_states : forall n roads parents,
  Zlength parents = n ->
  (forall x, 0 <= x < n -> Znth x parents 0 = x) ->
  DSUState n roads [] parents.
Proof.
  intros n roads parents Hlen Hid.
  assert (Hroot : forall x, 0 <= x < n -> ParentRoot parents x x).
  { intros x Hx. unfold ParentRoot. repeat split; try lia; auto.
    exists O. simpl. reflexivity. }
  assert (Hno : forall x y, ~ ParentStep parents x y).
  { intros x y [Hx [Hne He]]. rewrite Hid in He by lia. congruence. }
  assert (Hroad : forall x y, ~ SelectedRoadStep roads (ChosenRoad []) x y).
  { intros x y [j [Hj _]]. exact Hj. }
  unfold DSUState. split; [exact Hlen|]. split; [constructor|].
  split; [intros i Hi; contradiction|]. split.
  - intros x Hx. exists x. apply Hroot; auto.
  - intros x y Hx Hy. split.
    + intro Hxy. apply (empty_path__initial_states _ Hroad) in Hxy.
      assert (x=y) by lia. subst y. exists x. split; apply Hroot; auto.
    + intros [r [Hr Hs]].
      destruct Hr as [_ [_ [Hp _]]]. destruct Hs as [_ [_ [Hq _]]].
      apply (empty_path__initial_states _ Hno) in Hp.
      apply (empty_path__initial_states _ Hno) in Hq. subst.
      exists O. simpl. reflexivity.
Qed.
Lemma empty_excess__initial_states : forall k roads,
  SelectedExcess k roads [] 0.
Proof.
  intros. unfold SelectedExcess. symmetry.
  transitivity (Sum.sum (fun i : Z => 0 <= i < Zlength roads /\ In i []) (fun _ => 0)).
  - apply Sum.sum_ext. intros i [_ Hi]. contradiction.
  - apply Sum.sum_zero.
Qed.
Lemma empty_kruskal__initial_states : forall n k roads sorted raw order,
  Pre n k roads -> RoadSortResult roads sorted raw order ->
  KruskalPrefixState n k roads sorted order 0 [] 0 0.
Proof.
  intros n k roads sorted raw order Hp Hsort.
  unfold KruskalPrefixState. split; [exists raw; exact Hsort|].
  split; [intros i Hi; contradiction|].
  split; [intros j Hj; lia|].
  unfold MinimumExcessForest. split.
  - unfold ExtendableRoadForest. split; [constructor|].
    split; [intros i Hi; contradiction|].
    destruct Hp as [_ [_ [_ [_ [tree Htree]]]]].
    exists tree. split; auto. intros i Hi. contradiction.
  - split; [reflexivity|]. split; [apply empty_excess__initial_states|].
    intros other excess Hforest Hlen Hex.
    assert (other = []) as ->.
    { destruct other; auto. rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg other). lia. }
    pose proof (empty_excess__initial_states k roads) as Hzero.
    unfold SelectedExcess in *. lia.
Qed.
Lemma nth_member__safety_allocation {A : Type} (l : list A) d i :
  0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros Hi. unfold Znth. apply nth_In.
  rewrite Zlength_correct in Hi. lia.
Qed.
Lemma road_weight__safety_allocation n k roads i d :
  Pre n k roads -> 0 <= i < Zlength roads ->
  1 <= snd (Znth i roads d) <= 1000000000.
Proof.
  intros (_ & _ & _ & Hall & _) Hi.
  apply Forall_forall with (x := Znth i roads d) in Hall.
  - destruct (Znth i roads d) as [[u v] w]. simpl in *. tauto.
  - apply nth_member__safety_allocation. exact Hi.
Qed.
Lemma sorted_weight__safety_allocation n k roads sorted raw order i d :
  Pre n k roads -> RoadSortResult roads sorted raw order ->
  0 <= i < Zlength roads ->
  1 <= snd (Znth i sorted d) <= 1000000000.
Proof.
  intros HP (Hl & Ho & Hperm & Heq & _) Hi.
  assert (Hsi : 0 <= i < Zlength sorted) by lia.
  rewrite (Znth_indep sorted i d (0,0,0) Hsi), (Heq i Hsi).
  apply (road_weight__safety_allocation n k); [exact HP |].
  pose proof (nth_member__safety_allocation order 0 i ltac:(lia)) as Hin.
  apply (Permutation_in _ Hperm) in Hin.
  apply in_map_iff in Hin. destruct Hin as (j & Hj & Hseq).
  apply in_seq in Hseq. rewrite <- Hj.
  rewrite Zlength_correct in *.
  rewrite Nat2Z.id in Hseq. lia.
Qed.
Lemma edge_bounds__edge_access_exit : forall n k roads i d,
 Pre n k roads -> 0 <= i < Zlength roads ->
 1 <= fst (fst (Znth i roads d)) <= n /\
 1 <= snd (fst (Znth i roads d)) <= n /\
 1 <= snd (Znth i roads d) <= 1000000000.
Proof.
 intros n k roads i d [_ [_ [_ [HF _]]]] Hi.
 rewrite Forall_forall in HF.
 assert (Hin : In (Znth i roads d) roads).
 { unfold Znth. apply nth_In. rewrite Zlength_correct in Hi. lia. }
 specialize (HF _ Hin). destruct (Znth i roads d) as [[u v] w]. simpl in *. tauto.
Qed.
Lemma sorted_bounds__edge_access_exit : forall n k roads sorted raw order i d,
 Pre n k roads -> RoadSortResult roads sorted raw order ->
 0 <= i < Zlength roads ->
 1 <= fst (fst (Znth i sorted d)) <= n /\
 1 <= snd (fst (Znth i sorted d)) <= n.
Proof.
 intros n k roads sorted raw order i d HP [HL [HO [Hperm [HE _]]]] Hi.
 rewrite (Znth_indep sorted i d (0,0,0)) by lia.
 rewrite HE by lia.
 assert (Hin : In (Znth i order 0) order).
 { unfold Znth. apply nth_In. repeat rewrite Zlength_correct in *. lia. }
 apply (Permutation_in _ Hperm) in Hin.
 apply in_map_iff in Hin. destruct Hin as [j [Hj Hseq]].
 apply in_seq in Hseq.
 pose proof (edge_bounds__edge_access_exit n k roads (Znth i order 0) (0,0,0) HP ltac:(rewrite <- Hj; lia)).
 tauto.
Qed.
Lemma edge_array_access__edge_access_exit : forall base m roads i d,
 0 <= i < m -> EdgeArray.full base m roads |--
 EdgeArray.missing_i base i 0 m roads ** store_road_edge base i (Znth i roads d).
Proof.
 intros. unfold EdgeArray.full, EdgeArray.missing_i.
 sep_apply (store_array_split_to_missing_i _ store_road_edge base i m roads d H).
 cancel.
Qed.
Lemma edge_undef_shift__edge_access_exit : forall count base lo hi off,
 store_undef_array_rec undef_road_edge base lo hi count =
 store_undef_array_rec undef_road_edge
 (base + off * sizeof_front_end_type (FET_alias "anonymous struct 1"))
 (lo-off) (hi-off) count.
Proof.
 induction count; intros; simpl.
 - replace (lo = hi) with (lo-off = hi-off) by (apply propositional_extensionality; lia). reflexivity.
 - rewrite (IHcount base (lo+1) hi off).
   replace (lo + 1 - off) with (lo - off + 1) by lia.
   unfold undef_road_edge.
   replace (base + off * sizeof_front_end_type (FET_alias "anonymous struct 1") + (lo-off) * sizeof_front_end_type (FET_alias "anonymous struct 1")) with
     (base + lo * sizeof_front_end_type (FET_alias "anonymous struct 1")) by ring.
   reflexivity.
Qed.
Lemma edge_undef_head__edge_access_exit : forall base len,
 0 < len -> EdgeArray.undef_full base len |--
 undef_road_edge base 0 ** EdgeArray.undef_full
 (base + sizeof_front_end_type (FET_alias "anonymous struct 1")) (len-1).
Proof.
 intros base len Hlen. unfold EdgeArray.undef_full, store_undef_array.
 replace (Z.to_nat len) with (S (Z.to_nat (len-1))) by lia.
 cbn [store_undef_array_rec].
 rewrite (edge_undef_shift__edge_access_exit (Z.to_nat (len-1)) base (0+1) len 1).
 replace (0+1-1) with 0 by lia.
 replace (base + 1 * sizeof_front_end_type (FET_alias "anonymous struct 1")) with (base + sizeof_front_end_type (FET_alias "anonymous struct 1")) by ring.
 cancel.
Qed.
