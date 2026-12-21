From Stdlib Require Import ZArith List Sorting.Permutation micromega.Lia.
Require Import AUXLib.ListLib.
From MaxMinLib Require Import MaxMin Interface.
Require Export SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_lib.

Import ListNotations.
Local Open Scope Z_scope.

(** The logical list starts at physical slot 1. The parent edge of a
    non-root slot [j] connects it to [j / 2]. *)
Definition FruitHeap (values : list Z) : Prop :=
  forall j, 2 <= j <= Zlength values ->
    Znth (j / 2 - 1) values 0 <= Znth (j - 1) values 0.

(** Heap order while sifting up with the inserted weight placed at [hole].
    Only the incoming edge can be out of order. Its parent is no larger
    than each child, allowing the parent to move into the hole. *)
Definition FruitHeapUp (values : list Z) (hole : Z) : Prop :=
  (forall j, 2 <= j <= Zlength values -> j <> hole ->
    Znth (j / 2 - 1) values 0 <= Znth (j - 1) values 0) /\
  (forall j, 2 <= j <= Zlength values -> 2 <= hole -> j / 2 = hole ->
    Znth (hole / 2 - 1) values 0 <= Znth (j - 1) values 0).

(** Heap order while sifting down with the old last weight placed at [hole].
    Only outgoing edges can be out of order. The parent-to-grandchild
    property allows the smaller child to move into the hole. *)
Definition FruitHeapDown (values : list Z) (hole : Z) : Prop :=
  (forall j, 2 <= j <= Zlength values -> j / 2 <> hole ->
    Znth (j / 2 - 1) values 0 <= Znth (j - 1) values 0) /\
  (forall j, 2 <= j <= Zlength values -> 2 <= hole -> j / 2 = hole ->
    Znth (hole / 2 - 1) values 0 <= Znth (j - 1) values 0).

(** Removing [minimum] leaves precisely the other occurrences, including
    duplicates. The weight extremum is the standard library minimum. *)
Definition FruitHeapRemove (before after : list Z) (minimum : Z) : Prop :=
  Permutation before (minimum :: after) /\
  min_value_of_subset Z.le (fun w => In w before) (fun w : Z => w) minimum.

(** The sum conserved by the residual optimum bounds the weight of the
    two removed piles, since each remaining pile is positive. *)
Lemma fruit_two_removals_bound input live remaining rest cost first second n :
  Zlength input = n ->
  n <= 10000 ->
  Forall (Z.ge 20000) input ->
  Forall (Z.le 1) live ->
  HuffmanResidualOptimum input live cost ->
  FruitHeapRemove live remaining first ->
  FruitHeapRemove remaining rest second ->
  1 <= first /\ 1 <= second /\ first + second <= 200000000.
Proof.
  intros Hlength Hn Hinput Hlive [Hconserved _] [Hfirst_perm _] [Hsecond_perm _].
  assert (Hpair : Permutation live (first :: second :: rest)).
  { eapply Permutation_trans; [exact Hfirst_perm | now apply perm_skip]. }
  assert (Hpositive : Forall (Z.le 1) (first :: second :: rest)).
  { eapply Permutation_Forall; eauto. }
  apply Forall_inv in Hpositive as Hfirst.
  apply Forall_inv_tail in Hpositive.
  apply Forall_inv in Hpositive as Hsecond.
  apply Forall_inv_tail in Hpositive.
  assert (Hrest_sum : 0 <= sum rest).
  {
    apply sum_nonnegative_forall__removals_bounds.
    eapply Forall_impl; [|exact Hpositive].
    intros value Hvalue. change (1 <= value) in Hvalue. lia.
  }
  pose proof (sum_permutation__removals_bounds _ _ Hpair) as Hlive_sum.
  simpl in Hlive_sum.
  assert (Hinput_sum : sum input <= 20000 * Zlength input).
  {
    clear - Hinput.
    induction Hinput as [| value tail Hvalue Htail IH].
    - reflexivity.
    - change (value + sum tail <= 20000 * Zlength (value :: tail)).
      rewrite Zlength_cons. apply Z.ge_le in Hvalue. lia.
  }
  change (1 <= first) in Hfirst.
  change (1 <= second) in Hsecond.
  lia.
Qed.

Lemma fruit_residual_after_pair__merge_contraction
    input live remaining rest after cost first second :
  Forall (Z.le 1) live ->
  HuffmanResidualOptimum input live cost ->
  FruitHeapRemove live remaining first ->
  FruitHeapRemove remaining rest second ->
  Permutation ((first + second) :: rest) after ->
  1 <= first -> 1 <= second ->
  Forall (Z.le 1) after /\
  HuffmanResidualOptimum input after (cost + (first + second)).
Proof.
  intros Hpositive [Hsum [optimum [Hlive Hinput]]]
    [Hfirst Hmin1] [Hsecond Hmin2] Hafter Hfirst_pos Hsecond_pos.
  assert (Hpair : Permutation live (first :: second :: rest)).
  { eapply Permutation_trans; [exact Hfirst | now apply perm_skip]. }
  destruct Hmin1 as [x [[Hx Hxmin] Hx_eq]].
  destruct Hmin2 as [y [[Hy Hymin] Hy_eq]].
  cbn in Hx_eq, Hy_eq.
  subst x y.
  assert (Hsecond_min : forall weight, In weight (second :: rest) -> second <= weight).
  { intros weight Hweight.
    apply Hymin.
    eapply Permutation_in; [apply Permutation_sym; exact Hsecond | exact Hweight]. }
  destruct (huffman_greedy_contraction__merge_transition
    live first second rest optimum Hpair Hxmin Hsecond_min Hlive)
    as [contracted [Hcontracted Hoptimum]].
  assert (Hrest_positive : Forall (Z.le 1) rest).
  { eapply Permutation_Forall in Hpositive; [|exact Hpair].
    apply Forall_inv_tail in Hpositive.
    now apply Forall_inv_tail in Hpositive. }
  split.
  - eapply Permutation_Forall; [exact Hafter |].
    constructor; [lia | exact Hrest_positive].
  - split.
    + pose proof (sum_permutation__merge_transition _ _ Hpair) as Hpair_sum.
      pose proof (sum_permutation__merge_transition _ _ Hafter) as Hafter_sum.
      simpl in Hpair_sum, Hafter_sum. lia.
    + exists contracted. split.
      * eapply huffman_optimal_cost_permutation__merge_transition; [|exact Hcontracted].
        eapply Permutation_trans; [|exact Hafter].
        apply Permutation_sym. change (Permutation ((first + second) :: rest) (rest ++ [first + second])).
        exact (Permutation_app_comm [first + second] rest).
      * replace (cost + (first + second) + contracted) with (cost + optimum) by lia.
        exact Hinput.
Qed.
Lemma fruit_optimal_unique__merge_contraction input x y :
  HuffmanOptimalCost input x -> HuffmanOptimalCost input y -> x = y.
Proof.
  intros [a [[Ha Hamin] Ha_eq]] [b [[Hb Hbmin] Hb_eq]].
  specialize (Hamin b Hb).
  specialize (Hbmin a Ha).
  lia.
Qed.
Lemma fruit_singleton_finish__merge_contraction input after cost best :
  Zlength after = 1 ->
  HuffmanResidualOptimum input after cost ->
  HuffmanOptimalCost input best ->
  HuffmanOptimalCost input cost /\ cost = best.
Proof.
  intros Hlength [_ [remaining [Hrest Hoptimum]]] Hbest.
  destruct after as [|weight tail]; [rewrite Zlength_nil in Hlength; lia |].
  rewrite Zlength_cons in Hlength.
  assert (Htail : tail = []).
  { destruct tail; [reflexivity | rewrite Zlength_cons in Hlength;
      pose proof (Zlength_nonneg tail); lia]. }
  subst tail.
  pose proof (huffman_singleton_optimal_zero__final_result _ _ Hrest) as ->.
  rewrite Z.add_0_r in Hoptimum.
  split; [exact Hoptimum | now apply (fruit_optimal_unique__merge_contraction input)].
Qed.
Lemma fruit_pop_sublist_clip__heap_down_swap hi (l : list Z) :
  0 <= hi -> sublist 0 hi l = sublist 0 (Z.min hi (Zlength l)) l.
Proof.
  intros Hhi. destruct (Z_le_gt_dec hi (Zlength l)).
  - now rewrite Z.min_l by lia.
  - rewrite Z.min_r by lia.
    unfold sublist. rewrite !skipn_O.
    rewrite !firstn_all2; [reflexivity | rewrite Zlength_correct in *; lia ..].
Qed.
Lemma fruit_pop_default__heap_down_swap (l : list Z) i :
  0 <= i -> Zlength l <= i -> Znth i l 0 = 0.
Proof.
  intros. unfold Znth. apply nth_overflow. rewrite Zlength_correct in *. lia.
Qed.
Lemma fruit_pop_child_index__heap_down_swap before old stored n i c weight minimum :
  1 <= i -> 2 * i <= c < n ->
  weight = Znth (n - 1) before 0 ->
  old = sublist 0 (n - 1) (replace_Znth (i - 1) weight stored) ->
  FruitHeapRemove before old minimum ->
  Znth (c - 1) stored 0 < weight ->
  c <= Zlength stored.
Proof.
  intros Hi Hc Hw Ho [Hperm _] Hless.
  destruct (Z_le_gt_dec c (Zlength stored)); [assumption|exfalso].
  assert (HoLen : Zlength old <= Zlength stored).
  { rewrite Ho, fruit_pop_sublist_clip__heap_down_swap by lia.
    rewrite Zlength_sublist0 by
      (rewrite ?Zlength_replace_Znth; pose proof (Zlength_nonneg stored); lia).
    rewrite Zlength_replace_Znth. lia. }
  pose proof (Permutation_length Hperm) as Hlen.
  assert (HbLen : Zlength before = 1 + Zlength old).
  { rewrite !Zlength_correct. simpl in Hlen. lia. }
  rewrite fruit_pop_default__heap_down_swap in Hless by lia.
  rewrite Hw, fruit_pop_default__heap_down_swap in Hless by lia.
  lia.
Qed.
Lemma fruit_pop_replace_permutation__heap_down_swap (l : list Z) i v :
  0 <= i < Zlength l ->
  Permutation (Znth i l 0 :: replace_Znth i v l) (v :: l).
Proof.
  intros Hi. set (a := Znth i l 0).
  pose proof (replace_Znth_Znth i l 0) as Horig.
  change (replace_Znth i a l = l) in Horig.
  rewrite <- Horig at 2.
  rewrite !(replace_Znth_decomp i l) by lia.
  eapply Permutation_trans; [apply Permutation_middle|].
  eapply Permutation_trans.
  - apply Permutation_app_head, perm_swap.
  - apply Permutation_sym, Permutation_middle.
Qed.
Lemma fruit_pop_swap_permutation__heap_down_swap (l : list Z) i c :
  0 <= i < c -> c < Zlength l ->
  Permutation l
    (replace_Znth c (Znth i l 0) (replace_Znth i (Znth c l 0) l)).
Proof.
  intros Hi Hc.
  set (a := Znth i l 0). set (b := Znth c l 0).
  set (m := replace_Znth i b l).
  assert (Hb : Znth c m 0 = b).
  { subst m b. apply Znth_replace_Znth_Diff; lia. }
  pose proof (fruit_pop_replace_permutation__heap_down_swap l i b ltac:(lia)) as H1.
  change (Permutation (a :: m) (b :: l)) in H1.
  pose proof (fruit_pop_replace_permutation__heap_down_swap m c a
    ltac:(subst m; rewrite Zlength_replace_Znth; lia)) as H2.
  rewrite Hb in H2.
  change (Permutation l (replace_Znth c a m)).
  apply (Permutation_cons_inv (a := b)).
  exact (Permutation_trans (Permutation_sym H1) (Permutation_sym H2)).
Qed.
Lemma fruit_pop_swap_view__heap_down_swap stored n i c weight :
  1 <= i -> 2 * i <= c < n -> c <= Zlength stored ->
  let old := sublist 0 (n - 1) (replace_Znth (i - 1) weight stored) in
  let new := sublist 0 (n - 1)
    (replace_Znth (c - 1) weight
      (replace_Znth (i - 1) (Znth (c - 1) stored 0) stored)) in
  c <= Zlength old /\
  Zlength old <= n - 1 /\
  Znth (i - 1) old 0 = weight /\
  (forall j, 1 <= j <= Zlength old -> j <> i ->
    Znth (j - 1) old 0 = Znth (j - 1) stored 0) /\
  new = replace_Znth (c - 1) (Znth (i - 1) old 0)
    (replace_Znth (i - 1) (Znth (c - 1) old 0) old).
Proof.
  intros Hi Hc Hstored old new.
  assert (HoldLen : Zlength old = Z.min (n - 1) (Zlength stored)).
  { unfold old. rewrite fruit_pop_sublist_clip__heap_down_swap by lia.
    rewrite Zlength_sublist0 by (rewrite ?Zlength_replace_Znth; lia).
    now rewrite Zlength_replace_Znth. }
  assert (HnewLen : Zlength new = Zlength old).
  { unfold new. rewrite fruit_pop_sublist_clip__heap_down_swap by lia.
    rewrite Zlength_sublist0 by (rewrite ?Zlength_replace_Znth; lia).
    now rewrite !Zlength_replace_Znth, HoldLen. }
  assert (Hweight : Znth (i - 1) old 0 = weight).
  { unfold old. rewrite Znth_sublist0 by lia.
    apply Znth_replace_Znth_Same; lia. }
  assert (Hother : forall j, 1 <= j <= Zlength old -> j <> i ->
    Znth (j - 1) old 0 = Znth (j - 1) stored 0).
  { intros j Hj Hne. unfold old. rewrite Znth_sublist0 by lia.
    apply Znth_replace_Znth_Diff; lia. }
  split; [lia|]. split; [lia|]. split; [assumption|]. split; [assumption|].
  apply (proj2 (list_eq_ext _ _ 0)).
  split; [rewrite !Zlength_replace_Znth; assumption|].
  intros j Hj. unfold new. rewrite Znth_sublist0 by lia.
  rewrite Hweight, (Hother c) by lia.
  destruct (Z.eq_dec j (c - 1)) as [->|Hjc].
  - rewrite !Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity.
  - rewrite (Znth_replace_Znth_Diff 0
      (replace_Znth (i - 1) (Znth (c - 1) stored 0) stored) (c - 1) j)
      by (rewrite ?Zlength_replace_Znth; lia).
    rewrite (Znth_replace_Znth_Diff 0
      (replace_Znth (i - 1) (Znth (c - 1) stored 0) old) (c - 1) j)
      by (rewrite ?Zlength_replace_Znth; lia).
    destruct (Z.eq_dec j (i - 1)) as [->|Hji].
    + rewrite !Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite (Znth_replace_Znth_Diff 0 stored), (Znth_replace_Znth_Diff 0 old) by lia.
      replace j with ((j + 1) - 1) by lia.
      symmetry. apply Hother; lia.
Qed.
Lemma fruit_pop_swap_heap__heap_down_swap (l : list Z) i c :
  1 <= i -> 2 * i <= c <= Zlength l -> c / 2 = i ->
  Znth (c - 1) l 0 <= Znth (i - 1) l 0 ->
  (forall j, 2 <= j <= Zlength l -> j / 2 = i -> j <> c ->
    Znth (c - 1) l 0 <= Znth (j - 1) l 0) ->
  FruitHeapDown l i ->
  FruitHeapDown
    (replace_Znth (c - 1) (Znth (i - 1) l 0)
       (replace_Znth (i - 1) (Znth (c - 1) l 0) l)) c.
Proof.
  intros Hi Hc Hpar Hord Hsib [Hedges Hgrand].
  set (new := replace_Znth (c - 1) (Znth (i - 1) l 0)
       (replace_Znth (i - 1) (Znth (c - 1) l 0) l)).
  assert (Hlen : Zlength new = Zlength l) by (unfold new; now rewrite !Zlength_replace_Znth).
  assert (Hnewi : Znth (i - 1) new 0 = Znth (c - 1) l 0).
  { unfold new.
    rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    apply Znth_replace_Znth_Same; lia. }
  assert (Hnewc : Znth (c - 1) new 0 = Znth (i - 1) l 0).
  { unfold new. apply Znth_replace_Znth_Same; rewrite Zlength_replace_Znth; lia. }
  assert (Hother : forall j, 1 <= j <= Zlength l -> j <> i -> j <> c ->
      Znth (j - 1) new 0 = Znth (j - 1) l 0).
  { intros j Hj Hji Hjc. unfold new.
    rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity. }
  change (FruitHeapDown new c).
  unfold FruitHeapDown. rewrite Hlen. split.
  - intros j Hj Hnot.
    assert (Hjparent : 1 <= j / 2 < j).
    { pose proof (Z.div_mod j 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound j 2 ltac:(lia)). lia. }
    destruct (Z.eq_dec j i) as [->|Hji].
    + rewrite Hnewi, (Hother (i / 2)) by lia. apply Hgrand; lia.
    + destruct (Z.eq_dec j c) as [->|Hjc].
      * now rewrite Hpar, Hnewi, Hnewc.
      * rewrite (Hother j) by lia.
        destruct (Z.eq_dec (j / 2) i) as [Hp|Hp].
        -- rewrite Hp, Hnewi. apply Hsib; lia.
        -- rewrite (Hother (j / 2)) by lia. apply Hedges; lia.
  - intros j Hj Hc2 Hp.
    rewrite Hpar, Hnewi, (Hother j) by
      (pose proof (Z.div_mod j 2 ltac:(lia)); pose proof (Z.mod_pos_bound j 2 ltac:(lia)); lia).
    rewrite <- Hp. apply Hedges; lia.
Qed.
Lemma fruit_pop_down_transition__heap_down_swap before stored old n i c weight minimum :
  1 <= i -> 2 * i <= c < n -> c / 2 = i ->
  weight = Znth (n - 1) before 0 ->
  old = sublist 0 (n - 1) (replace_Znth (i - 1) weight stored) ->
  FruitHeapRemove before old minimum ->
  FruitHeapDown old i ->
  Znth (c - 1) stored 0 < weight ->
  (forall j, 2 <= j < n -> j / 2 = i -> j <> c ->
     Znth (c - 1) stored 0 <= Znth (j - 1) stored 0) ->
  let new := sublist 0 (n - 1)
    (replace_Znth (c - 1) weight
      (replace_Znth (i - 1) (Znth (c - 1) stored 0) stored)) in
  FruitHeapRemove before new minimum /\ FruitHeapDown new c.
Proof.
  intros Hi Hc Hpar Hw Ho Hrem Hheap Hless Hsib new.
  pose proof (fruit_pop_child_index__heap_down_swap before old stored n i c weight minimum
    Hi Hc Hw Ho Hrem Hless) as Hindex.
  pose proof (fruit_pop_swap_view__heap_down_swap stored n i c weight Hi Hc Hindex)
    as Hview.
  cbv zeta in Hview. rewrite <- Ho in Hview.
  destruct Hview as (Hrange & Hlen & Hweight & Hother & Hnew).
  fold new in Hnew. rewrite Hnew.
  split.
  - destruct Hrem as [Hperm Hmin]. split; [|exact Hmin].
    eapply Permutation_trans; [exact Hperm|].
    apply perm_skip, fruit_pop_swap_permutation__heap_down_swap; lia.
  - apply fruit_pop_swap_heap__heap_down_swap; try assumption; try lia.
    + rewrite Hweight, Hother by lia. lia.
    + intros j Hj Hjp Hjc. rewrite (Hother c), (Hother j) by
        (pose proof (Z.div_mod j 2 ltac:(lia)); pose proof (Z.mod_pos_bound j 2 ltac:(lia)); lia).
      apply Hsib; lia.
Qed.
Lemma fruit_pop_child_sibling__heap_down_swap stored n i c :
  (c = 2 * i + 1 /\ Znth (c - 1) stored 0 < Znth (2 * i - 1) stored 0) \/
  (c = 2 * i /\ (2 * i + 1 >= n \/
    Znth (c - 1) stored 0 <= Znth (2 * i + 1 - 1) stored 0)) ->
  forall j, 2 <= j < n -> j / 2 = i -> j <> c ->
  Znth (c - 1) stored 0 <= Znth (j - 1) stored 0.
Proof.
  intros [(Hc & Horder) | (Hc & [Hout | Horder])] j Hj Hp Hne;
    pose proof (Z.div_mod j 2 ltac:(lia));
    pose proof (Z.mod_pos_bound j 2 ltac:(lia)).
  - replace j with (2 * i) by lia. lia.
  - lia.
  - replace j with (2 * i + 1) by lia. exact Horder.
Qed.
Lemma fruit_swap_nat__heap_up_swap : forall (xs : list Z) a b w,
  (a < b < length xs)%nat ->
  Permutation (replace_nth b xs w)
    (replace_nth a (replace_nth b xs (nth a xs 0)) w).
Proof.
  induction xs as [|x xs IH]; intros a b w Hbounds; [simpl in Hbounds; lia|].
  destruct b as [|b]; [lia|].
  destruct a as [|a].
  - simpl. rewrite !replace_nth_decomp by (simpl in Hbounds; lia).
    eapply Permutation_trans.
    + apply Permutation_middle.
    + eapply Permutation_trans.
      * apply Permutation_app_head, perm_swap.
      * apply Permutation_sym, Permutation_middle.
  - simpl. apply perm_skip, IH. simpl in Hbounds. lia.
Qed.
Lemma fruit_parent_bounds__heap_up_swap j :
  2 <= j -> 1 <= j / 2 < j.
Proof.
  intros Hj. pose proof (Z.div_mod j 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound j 2 ltac:(lia)). lia.
Qed.
Lemma fruit_up_swap__heap_up_swap l i w :
  2 <= i <= Zlength l ->
  let p := i / 2 in
  let v := Znth (p - 1) l 0 in
  let old := replace_Znth (i - 1) w l in
  let new := replace_Znth (p - 1) w (replace_Znth (i - 1) v l) in
  w < v -> FruitHeapUp old i ->
  FruitHeapUp new p /\ Permutation old new.
Proof.
  intros Hi p v old new Horder Hheap.
  assert (Hp : 1 <= p < i) by (unfold p; apply fruit_parent_bounds__heap_up_swap; lia).
  assert (Holdlen : Zlength old = Zlength l) by (unfold old; apply Zlength_replace_Znth).
  assert (Hnewlen : Zlength new = Zlength l) by (unfold new; now rewrite !Zlength_replace_Znth).
  assert (Holdp : Znth (p - 1) old 0 = v).
  { unfold old, v. rewrite Znth_replace_Znth_Diff by lia. reflexivity. }
  assert (Hnewp : Znth (p - 1) new 0 = w).
  { unfold new. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia); reflexivity. }
  assert (Hnewi : Znth (i - 1) new 0 = v).
  { unfold new. rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia. reflexivity. }
  assert (Hother : forall k, 1 <= k <= Zlength l -> k <> p -> k <> i ->
      Znth (k - 1) new 0 = Znth (k - 1) old 0).
  { intros k Hk Hkp Hki. unfold new, old.
    rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia). reflexivity. }
  destruct Hheap as [Hedge Hskip].
  split.
  - split.
    + intros j Hj Hjp.
      assert (Hpar : 1 <= j / 2 < j) by (apply fruit_parent_bounds__heap_up_swap; lia).
      destruct (Z.eq_dec j i) as [-> | Hji].
      * change (Znth (p - 1) new 0 <= Znth (i - 1) new 0).
        rewrite Hnewp, Hnewi. lia.
      * rewrite (Hother j) by lia.
        destruct (Z.eq_dec (j / 2) i) as [Hpar_i | Hpar_i].
        -- rewrite Hpar_i, Hnewi, <- Holdp.
           apply Hskip; lia.
        -- destruct (Z.eq_dec (j / 2) p) as [Hpar_p | Hpar_p].
           ++ specialize (Hedge j ltac:(lia) Hji). rewrite Hpar_p, Holdp in Hedge.
              rewrite Hpar_p, Hnewp. lia.
           ++ rewrite (Hother (j / 2)) by lia. apply Hedge; lia.
    + intros j Hj Hp2 Hpar_p.
      assert (Hpar : 1 <= j / 2 < j) by (apply fruit_parent_bounds__heap_up_swap; lia).
      assert (Hgp : 1 <= p / 2 < p) by (apply fruit_parent_bounds__heap_up_swap; lia).
      rewrite (Hother (p / 2)) by lia.
      specialize (Hedge p ltac:(lia) ltac:(lia)) as Hparent.
      destruct (Z.eq_dec j i) as [-> | Hji].
      * rewrite Hnewi, <- Holdp. exact Hparent.
      * rewrite (Hother j) by lia.
        specialize (Hedge j ltac:(lia) Hji). rewrite Hpar_p in Hedge. lia.
  - unfold new, old, v, replace_Znth, Znth.
    apply fruit_swap_nat__heap_up_swap.
    rewrite Zlength_correct in Hi. lia.
Qed.
Lemma fruit_append_last__heap_up_swap (l : list Z) v w :
  replace_Znth (Zlength l) w (l ++ [v]) = l ++ [w].
Proof.
  rewrite replace_Znth_app_r by lia.
  replace (Zlength l - Zlength l) with 0 by lia.
  unfold replace_Znth. rewrite Zlength_correct, Nat2Z.id.
  assert (Hkeep : replace_nth (length l) l w = l).
  { induction l as [|a l IH]; simpl; [reflexivity | now rewrite IH]. }
  now rewrite Hkeep.
Qed.
Lemma fruit_up_append__heap_up_swap l w :
  FruitHeap l -> FruitHeapUp (l ++ [w]) (Zlength l + 1).
Proof.
  intros Hheap. split.
  - intros j Hj Hneq.
    rewrite Zlength_app_cons in Hj.
    assert (Hpar : 1 <= j / 2 < j) by (apply fruit_parent_bounds__heap_up_swap; lia).
    rewrite !app_Znth1 by lia. apply Hheap; lia.
  - intros j Hj Hhole Hpar.
    rewrite Zlength_app_cons in Hj.
    pose proof (fruit_parent_bounds__heap_up_swap j ltac:(lia)). lia.
Qed.
Lemma heap_append__heap_up_boundary : forall before weight,
  FruitHeap before ->
  (1 <= Zlength before ->
    Znth ((Zlength before + 1) / 2 - 1) before 0 <= weight) ->
  FruitHeap (before ++ [weight]).
Proof.
  intros before weight Hheap Hlast.
  unfold FruitHeap in *.
  intros j Hj.
  rewrite Zlength_app_cons in Hj.
  assert (Hparent : 1 <= j / 2 < j).
  { pose proof (Z.div_mod j 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound j 2 ltac:(lia)).
    lia. }
  destruct (Z.eq_dec j (Zlength before + 1)) as [-> | Hlt].
  - rewrite app_Znth1 by lia.
    replace (Zlength before + 1 - 1) with (Zlength before) by lia.
    rewrite app_Znth2 by lia.
    replace (Zlength before - Zlength before) with 0 by lia.
    change (Znth ((Zlength before + 1) / 2 - 1) before 0 <= weight).
    apply Hlast; lia.
  - rewrite !app_Znth1 by lia.
    apply Hheap; lia.
Qed.
Lemma fruit_heap_root_minimum__heap_pop_initial_and_leaf (values : list Z) :
  1 <= Zlength values -> FruitHeap values ->
  min_value_of_subset Z.le (fun w => In w values) (fun w : Z => w) (Znth 0 values 0).
Proof.
  intros Hlength Hheap.
  assert (Hroot : forall j, 1 <= j <= Zlength values ->
    Znth 0 values 0 <= Znth (j - 1) values 0).
  {
    assert (Hstep : forall k : nat, 1 <= Z.of_nat k <= Zlength values ->
      Znth 0 values 0 <= Znth (Z.of_nat k - 1) values 0).
    {
      apply (well_founded_induction lt_wf (fun k : nat =>
        1 <= Z.of_nat k <= Zlength values ->
        Znth 0 values 0 <= Znth (Z.of_nat k - 1) values 0)).
      intros k IH Hk.
      set (j := Z.of_nat k) in *.
      destruct (Z.eq_dec j 1) as [-> | Hneq].
      - reflexivity.
      - pose proof (Z.div_mod j 2 ltac:(lia)) as Hdiv.
        pose proof (Z.mod_pos_bound j 2 ltac:(lia)) as Hmod.
        pose proof (Hheap j ltac:(lia)) as Hedge.
        assert (Hparent : 0 <= j / 2) by lia.
        assert (Hlt : (Z.to_nat (j / 2) < k)%nat) by (unfold j in *; lia).
        specialize (IH (Z.to_nat (j / 2)) Hlt).
        rewrite Z2Nat.id in IH by exact Hparent.
        specialize (IH ltac:(lia)).
        lia.
    }
    intros j Hj.
    specialize (Hstep (Z.to_nat j)).
    rewrite Z2Nat.id in Hstep by lia.
    apply Hstep; exact Hj.
  }
  exists (Znth 0 values 0). split; [|reflexivity].
  split.
  - destruct values as [|x xs].
    + rewrite Zlength_nil in Hlength. lia.
    + left. reflexivity.
  - intros x Hx.
    destruct (In_nth values x 0 Hx) as [k [Hk Hnth]].
    assert (Hj : 1 <= Z.of_nat k + 1 <= Zlength values) by
      (rewrite Zlength_correct; lia).
    specialize (Hroot (Z.of_nat k + 1) Hj).
    replace (Z.of_nat k + 1 - 1) with (Z.of_nat k) in Hroot by lia.
    unfold Znth in Hroot. rewrite Nat2Z.id, Hnth in Hroot.
    exact Hroot.
Qed.
Lemma fruit_heap_initial_permutation__heap_pop_initial_and_leaf (values : list Z) :
  1 <= Zlength values ->
  Permutation values (Znth 0 values 0 ::
    sublist 0 (Zlength values - 1)
      (replace_Znth 0 (Znth (Zlength values - 1) values 0) values)).
Proof.
  intros Hlength.
  destruct values as [|root tail].
  - rewrite Zlength_nil in Hlength. lia.
  - destruct (list_eq_dec Z.eq_dec tail []) as [-> | Htail].
    + cbn. constructor. constructor.
    + destruct (exists_last Htail) as (middle & last & ->).
      change (Znth 0 (root :: middle ++ [last]) 0) with root.
      assert (Hlast : Znth (Zlength (root :: middle ++ [last]) - 1)
        (root :: middle ++ [last]) 0 = last).
      {
        change (root :: middle ++ [last]) with ((root :: middle) ++ [last]).
        rewrite Zlength_app_cons.
        rewrite app_Znth2 by lia.
        replace (Zlength (root :: middle) + 1 - 1 - Zlength (root :: middle))
          with 0 by lia.
        reflexivity.
      }
      rewrite Hlast.
      change (replace_Znth 0 last (root :: middle ++ [last]))
        with ((last :: middle) ++ [last]).
      assert (Hprefix : Zlength (root :: middle ++ [last]) - 1 =
        Zlength (last :: middle)).
      { change (root :: middle ++ [last]) with ((root :: middle) ++ [last]).
        rewrite Zlength_app_cons, !Zlength_cons. lia. }
      rewrite Hprefix, sublist_split_app_l by (pose proof (Zlength_nonneg (last :: middle)); lia).
      rewrite sublist_self by reflexivity.
      apply perm_skip. symmetry. apply Permutation_cons_append.
Qed.
Lemma fruit_heap_initial_down__heap_pop_initial_and_leaf (values : list Z) :
  1 <= Zlength values -> FruitHeap values ->
  FruitHeapDown (sublist 0 (Zlength values - 1)
    (replace_Znth 0 (Znth (Zlength values - 1) values 0) values)) 1.
Proof.
  intros Hlength Hheap.
  set (last := Znth (Zlength values - 1) values 0).
  set (updated := replace_Znth 0 last values).
  assert (Hu : Zlength updated = Zlength values) by
    (unfold updated; apply Zlength_replace_Znth).
  split; [|intros; lia].
  intros j Hj Hparent.
  rewrite Zlength_sublist in Hj by lia.
  pose proof (Z.div_mod j 2 ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound j 2 ltac:(lia)) as Hmod.
  rewrite !Znth_sublist0 by lia.
  unfold updated.
  rewrite !Znth_replace_Znth_Diff by lia.
  apply Hheap. lia.
Qed.
Lemma fruit_heap_leaf_done__heap_pop_initial_and_leaf (values : list Z) (hole size : Z) :
  Zlength values = size - 1 -> hole * 2 >= size ->
  FruitHeapDown values hole -> FruitHeap values.
Proof.
  intros Hlength Hleaf [Hdown _] j Hj.
  apply Hdown; [assumption|].
  pose proof (Z.div_mod j 2 ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound j 2 ltac:(lia)) as Hmod.
  lia.
Qed.
Lemma fruit_heap_down_break__heap_pop_break stored size hole weight :
  Zlength stored = size ->
  1 <= hole < size ->
  (forall child, (child = hole * 2 \/ child = hole * 2 + 1) ->
    child < size -> weight <= Znth (child - 1) stored 0) ->
  FruitHeapDown (sublist 0 (size - 1) (replace_Znth (hole - 1) weight stored)) hole ->
  FruitHeap (sublist 0 (size - 1) (replace_Znth (hole - 1) weight stored)).
Proof.
  intros Hlen Hhole Hchildren [Hordered _] child Hchild.
  destruct (Z.eq_dec (child / 2) hole) as [Hparent | Hparent].
  - rewrite Zlength_sublist in Hchild by (rewrite Zlength_replace_Znth; lia).
    pose proof (Z.div_mod child 2 ltac:(lia)) as Hdiv.
    pose proof (Z.mod_pos_bound child 2 ltac:(lia)) as Hmod.
    assert (Hposition : child = hole * 2 \/ child = hole * 2 + 1) by lia.
    rewrite Hparent, !Znth_sublist0 by lia.
    rewrite Znth_replace_Znth_Same by lia.
    rewrite Znth_replace_Znth_Diff by lia.
    apply Hchildren; [exact Hposition | lia].
  - apply Hordered; assumption.
Qed.
